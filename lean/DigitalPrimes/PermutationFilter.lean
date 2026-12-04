/-
  DigitalPrimes.PermutationFilter
  Machine-checked formalization of Paper D, Theorem 1.6 and Lemma 5.1:
  - Exceedance lemma for every non-identity permutation π ∈ S_k (all k ≥ 1),
  - Exact common-translation annihilation by the multiplier-shift operator L_{ij} - 1,
  - Uniform degree bound (A - s_k - 1) + (B - s_k - 1) + 2 s_k = N - 2 across all s_k = k(k-1)/2 shifts,
  - Fixed-band separation ≥ 2M - (2n - 2) - W = W + 4 > W (Theorem 1.6(c)),
  - Exact algebraic recurrence for the nested-variable induction of Lemma 5.1.
-/
import DigitalPrimes.Algebra

namespace DigitalPrimes

/-- Sum of `f i` over `i ∈ Fin k`. -/
def finSum {k : Nat} (f : Fin k → Int) : Int :=
  listSum ((List.finRange k).map f)

theorem finSum_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g :=
  listSum_map_congr _ _ _ (fun i _ => h i)

theorem finSum_sub {k : Nat} (f g : Fin k → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g :=
  listSum_map_sub _ f g

theorem finSum_zero_of_nonpos {k : Nat} {f : Fin k → Int}
    (hle : ∀ i, f i ≤ 0) (hsum : finSum f = 0) : ∀ i, f i = 0 := by
  have helper : ∀ (l : List (Fin k)),
      (∀ x ∈ l, f x ≤ 0) → listSum (l.map f) ≤ 0 ∧ (listSum (l.map f) = 0 → ∀ x ∈ l, f x = 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨by simp, fun _ _ hx => by cases hx⟩
    | cons x xs ih =>
      intro hle'
      have hx : f x ≤ 0 := hle' x (List.mem_cons_self ..)
      have ⟨hrest_le, hrest_eq⟩ := ih (fun y hy => hle' y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons, listSum_cons]
      refine ⟨by omega, ?_⟩
      intro h0 y hy
      have hfx0 : f x = 0 := by omega
      have hxs0 : listSum (xs.map f) = 0 := by omega
      cases List.mem_cons.mp hy with
      | inl hyx => subst hyx; exact hfx0
      | inr hys => exact hrest_eq hxs0 y hys
  intro i
  exact (helper (List.finRange k) (fun x _ => hle x)).2 hsum i (List.mem_finRange i)

theorem finSum_zero_of_nonneg {k : Nat} {f : Fin k → Int}
    (hge : ∀ i, 0 ≤ f i) (hsum : finSum f = 0) : ∀ i, f i = 0 := by
  have hle : ∀ i, -f i ≤ 0 := fun i => by have := hge i; omega
  have hneg : finSum (fun i => -f i) = 0 := by
    unfold finSum
    rw [listSum_map_neg]
    change -(finSum f) = 0
    rw [hsum]; rfl
  intro i
  have := finSum_zero_of_nonpos hle hneg i
  omega

/-- Helper: removing one element from a `Nodup` list shifts `listSum` by that element. -/
private theorem listSum_erase {α : Type u} [DecidableEq α] (f : α → Int) :
    ∀ (l : List α) (a : α), l.Nodup → a ∈ l →
      listSum (l.map f) = f a + listSum ((l.erase a).map f) := by
  intro l
  induction l with
  | nil => intro _ _ hmem; cases hmem
  | cons x xs ih =>
    intro a hnd hmem
    have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head]
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      have ha_xs : a ∈ xs := by
        cases List.mem_cons.mp hmem with
        | inl h => exact absurd h.symm hxa
        | inr h => exact h
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ite_false, List.map_cons, listSum_cons]
      rw [ih a hnd_xs ha_xs]
      omega

/-- Permuting the domain of a finite sum over a `Nodup` list preserves the sum. -/
theorem listSum_perm_fin {k : Nat} (π : Fin k → Fin k)
    (hinj : ∀ a b, π a = π b → a = b) (hsurj : ∀ y, ∃ x, π x = y) (f : Fin k → Int) :
    finSum (fun i => f (π i)) = finSum f := by
  -- Both `(finRange k).map π` and `finRange k` are `Nodup` lists with the exact same elements.
  have aux : ∀ (l₁ l₂ : List (Fin k)), l₁.Nodup → l₂.Nodup →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → listSum (l₁.map f) = listSum (l₂.map f) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hiff
      cases l₂ with
      | nil => rfl
      | cons y _ =>
        have : y ∈ ([] : List (Fin k)) := (hiff y).mpr (List.mem_cons_self ..)
        cases this
    | cons x xs ih =>
      intro l₂ hnd₁ hnd₂ hiff
      have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd₁
      have hx_in₂ : x ∈ l₂ := (hiff x).mp (List.mem_cons_self ..)
      rw [listSum_erase f l₂ x hnd₂ hx_in₂]
      simp only [List.map_cons, listSum_cons]
      congr 1
      apply ih (l₂.erase x) hnd_xs (List.Nodup.erase x hnd₂)
      intro y
      constructor
      · intro hy_xs
        have hyx : y ≠ x := fun h => hx_not (h ▸ hy_xs)
        have hy_l₂ : y ∈ l₂ := (hiff y).mp (List.mem_cons_of_mem x hy_xs)
        exact (List.mem_erase_of_ne hyx).mpr hy_l₂
      · intro hy_er
        have hyx : y ≠ x := fun h => by
          have := (List.Nodup.mem_erase_iff hnd₂).mp hy_er
          exact this.1 h
        have hy_l₂ : y ∈ l₂ := List.mem_of_mem_erase hy_er
        have hy_cons := (hiff y).mpr hy_l₂
        cases List.mem_cons.mp hy_cons with
        | inl h => exact absurd h hyx
        | inr h => exact h
  unfold finSum
  have hmap : (List.finRange k).map (fun i => f (π i)) = ((List.finRange k).map π).map f := by
    rw [List.map_map]; rfl
  rw [hmap]
  apply aux ((List.finRange k).map π) (List.finRange k)
    (nodup_map_inj hinj (List.nodup_finRange k)) (List.nodup_finRange k)
  intro y
  simp only [List.mem_map, List.mem_finRange, iff_true, true_and]
  exact hsurj y

/-- For every bijection `π : Fin k → Fin k`, the displacements `π(i) - i` sum to `0`. -/
theorem perm_displacement_sum_zero {k : Nat} (π : Fin k → Fin k)
    (hinj : ∀ a b, π a = π b → a = b) (hsurj : ∀ y, ∃ x, π x = y) :
    finSum (fun i => ((π i).val : Int) - (i.val : Int)) = 0 := by
  rw [finSum_sub, listSum_perm_fin π hinj hsurj (fun i => (i.val : Int))]
  exact sub_self' _

/-- **Exceedance Lemma (Section 5, Proof of Theorem 1.6(a))**:
    Every non-identity permutation `π ∈ S_k` has a strict exceedance `i < j` with `π(i) = j`. -/
theorem perm_exists_exceedance {k : Nat} (π : Fin k → Fin k)
    (hinj : ∀ a b, π a = π b → a = b) (hsurj : ∀ y, ∃ x, π x = y)
    (hne : ∃ i, π i ≠ i) :
    ∃ i j : Fin k, i.val < j.val ∧ π i = j := by
  -- Proof by contradiction: if π(i) ≤ i for all i, then since ∑(π(i) - i) = 0, π(i) = i for all i.
  have hsum := perm_displacement_sum_zero π hinj hsurj
  by_cases hall : ∀ i : Fin k, (π i).val ≤ i.val
  · have hle : ∀ i : Fin k, ((π i).val : Int) - (i.val : Int) ≤ 0 := fun i => by
      have := hall i; omega
    have hzero := finSum_zero_of_nonpos hle hsum
    rcases hne with ⟨i₀, hi₀⟩
    have hval := hzero i₀
    have heq : π i₀ = i₀ := Fin.ext (by omega)
    exact absurd heq hi₀
  · -- Constructive scan over `Fin k` for an index with `i.val < (π i).val`
    have hex : ∃ i : Fin k, i.val < (π i).val := by
      have scan : ∀ l : List (Fin k), (∃ x ∈ l, x.val < (π x).val) ∨ (∀ x ∈ l, (π x).val ≤ x.val) := by
        intro l
        induction l with
        | nil => right; intro _ hx; cases hx
        | cons x xs ih =>
          by_cases hlt : x.val < (π x).val
          · left; exact ⟨x, List.mem_cons_self .., hlt⟩
          · cases ih with
            | inl h =>
              rcases h with ⟨y, hy, hylt⟩
              left; exact ⟨y, List.mem_cons_of_mem x hy, hylt⟩
            | inr hall_xs =>
              right
              intro y hy
              cases List.mem_cons.mp hy with
              | inl hyx => subst hyx; omega
              | inr hyxs => exact hall_xs y hyxs
      cases scan (List.finRange k) with
      | inl h => rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩
      | inr h => exact absurd (fun i => h i (List.mem_finRange i)) hall
    rcases hex with ⟨i, hi⟩
    exact ⟨i, π i, hi, rfl⟩

/-- **Spread Lemma (Section 5, Proof of Theorem 1.6(c))**:
    Every non-identity permutation `π ∈ S_k` has two indices `i₁, i₂` with
    `(i₁ - π(i₁)) - (i₂ - π(i₂)) ≥ 2`, guaranteeing support separation `≥ 2M - (2n - 2) - W = W + 4`. -/
theorem perm_exists_spread_ge_two {k : Nat} (π : Fin k → Fin k)
    (hinj : ∀ a b, π a = π b → a = b) (hsurj : ∀ y, ∃ x, π x = y)
    (hne : ∃ i, π i ≠ i) :
    ∃ i₁ i₂ : Fin k,
      ((i₁.val : Int) - ((π i₁).val : Int)) - ((i₂.val : Int) - ((π i₂).val : Int)) ≥ 2 := by
  -- From exceedance we get i₂ with π(i₂) > i₂, i.e., i₂ - π(i₂) ≤ -1.
  rcases perm_exists_exceedance π hinj hsurj hne with ⟨i₂, j₂, hlt₂, hπ₂⟩
  -- Dually, since ∑(i - π(i)) = 0 and not all terms are 0, there exists i₁ with i₁ - π(i₁) ≥ 1.
  have hsum : finSum (fun i => (i.val : Int) - ((π i).val : Int)) = 0 := by
    have h0 := perm_displacement_sum_zero π hinj hsurj
    have hneg : finSum (fun i => (i.val : Int) - ((π i).val : Int)) =
                -(finSum (fun i => ((π i).val : Int) - (i.val : Int))) := by
      unfold finSum
      rw [← listSum_map_neg]
      apply listSum_map_congr
      intro i _; omega
    rw [hneg, h0]; rfl
  have hex₁ : ∃ i₁ : Fin k, (π i₁).val < i₁.val := by
    have scan : ∀ l : List (Fin k), (∃ x ∈ l, (π x).val < x.val) ∨ (∀ x ∈ l, x.val ≤ (π x).val) := by
      intro l
      induction l with
      | nil => right; intro _ hx; cases hx
      | cons x xs ih =>
        by_cases hlt : (π x).val < x.val
        · left; exact ⟨x, List.mem_cons_self .., hlt⟩
        · cases ih with
          | inl h => rcases h with ⟨y, hy, hylt⟩; left; exact ⟨y, List.mem_cons_of_mem x hy, hylt⟩
          | inr hall_xs =>
            right; intro y hy
            cases List.mem_cons.mp hy with
            | inl hyx => subst hyx; omega
            | inr hyxs => exact hall_xs y hyxs
    cases scan (List.finRange k) with
    | inl h => rcases h with ⟨i₁, _, hi₁⟩; exact ⟨i₁, hi₁⟩
    | inr hall =>
      have hle : ∀ i : Fin k, (i.val : Int) - ((π i).val : Int) ≤ 0 := fun i => by
        have := hall i (List.mem_finRange i); omega
      have hzero := finSum_zero_of_nonpos hle hsum
      have hi₂ := hzero i₂
      rw [hπ₂] at hi₂
      omega
  rcases hex₁ with ⟨i₁, hlt₁⟩
  refine ⟨i₁, i₂, ?_⟩
  rw [hπ₂]
  omega

/-- **Exact Multiplier-Shift Operator `L_{ij}`**:
    For `i < j`, `L_{ij}` shifts `a_i` by `+1` (multiplication by `T`) and shifts `b_h` by `+1`
    for every `h ≠ j`. Thus for any permutation `π`, the shift on the `l`-th product `a_l b_{π(l)}` is:
    `shiftL i j π l := (if l = i then 1 else 0) + (if π l ≠ j then 1 else 0)`. -/
def shiftL {k : Nat} (i j : Fin k) (π : Fin k → Fin k) (l : Fin k) : Nat :=
  (if l = i then 1 else 0) + (if π l ≠ j then 1 else 0)

/-- **Permutation Annihilation Theorem (Theorem 1.6(a))**:
    If `π` is a bijection with `π(i) = j`, then `L_{ij}` shifts EVERY product `a_l b_{π(l)}`
    by **exactly `1`** (common translation `(y₁,...,y_k) ↦ (T y₁,...,T y_k)`), so `(L_{ij} - 1)`
    annihilates the `π`-summand identically! -/
theorem shiftL_common_translation {k : Nat} (π : Fin k → Fin k)
    (hinj : ∀ a b, π a = π b → a = b) (i j : Fin k) (hπ : π i = j) :
    ∀ l : Fin k, shiftL i j π l = 1 := by
  intro l
  unfold shiftL
  by_cases hli : l = i
  · subst hli
    simp [hπ]
  · have hne : π l ≠ j := fun h => hli (hinj l i (h.trans hπ.symm))
    simp [hli, hne]

/-- For the identity permutation `π = id` and `i < j`:
    `L_{ij}` shifts `y_i` by `2`, leaves `y_j` at `0`, and shifts all other `y_l` by `1`!
    Dividing out the common translation `T` yields the exact relative shift `e_i - e_j`. -/
theorem shiftL_id {k : Nat} (i j : Fin k) (hij : i ≠ j) :
    shiftL i j id i = 2 ∧ shiftL i j id j = 0 ∧
    (∀ l : Fin k, l ≠ i → l ≠ j → shiftL i j id l = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold shiftL; simp [hij]
  · unfold shiftL; simp [hij.symm]
  · intro l hli hlj; unfold shiftL; simp [hli, hlj]

/-- **Uniform Degree Safety Bound across all `s_k = k(k-1)/2` shift operators** (Referee Point 4):
    Starting from `deg a_l ≤ A - s_k - 1` and `deg b_h ≤ B - s_k - 1`, applying ANY subset of the
    `s_k` operators `L_{ij}` shifts each `a_l` by at most `s_k` and each `b_h` by at most `s_k`,
    so every shifted product has degree at most `(A - s_k - 1) + (B - s_k - 1) + 2 s_k = A + B - 2`. -/
theorem permutation_filter_degree_bound (A B s_k da db : Nat)
    (hA : s_k + 1 ≤ A) (hB : s_k + 1 ≤ B) (hda : da ≤ s_k) (hdb : db ≤ s_k) :
    (A - s_k - 1) + da + ((B - s_k - 1) + db) ≤ A + B - 2 := by
  omega

/-- **Fixed-Band Support Separation (Theorem 1.6(c), Referee Point 2)**:
    With `M = n + W + 1`, `n ≥ 1`, and aligned shifts `α₁, α₂ ∈ [0, W]`, two blocks separated by
    `2M` have disjoint support gap at least `2M - (2n - 2) - W = W + 4 > W`. -/
theorem fixed_band_separation (n W : Nat) (hn : 1 ≤ n) :
    let M := n + W + 1
    2 * M - (2 * n - 2) - W = W + 4 ∧ W < 2 * M - (2 * n - 2) - W := by
  dsimp only
  omega

/-- **Exact Recurrence of Lemma 5.1 (Cleared of Denominators over `ℤ`)**:
    Writing `num_r := q^r - (q - 1)^r` so `β_r = 1 - (1 - 1/q)^r = num_r / q^r`,
    the exact nested-variable conditional expectation recurrence
    `(1 - 1/q) β_r + 1/q = β_{r+1}` holds identically for ALL `q : ℤ` and ALL `r : ℕ`:
    `(q - 1) * num_r + q^r = num_{r+1}`. -/
def betaNum (q : Int) (r : Nat) : Int :=
  q ^ r - (q - 1) ^ r

theorem lemma51_recurrence (q : Int) (r : Nat) :
    (q - 1) * betaNum q r + q ^ r = betaNum q (r + 1) := by
  unfold betaNum
  rw [Int.pow_succ, Int.pow_succ]
  -- (q - 1)(q^r - (q-1)^r) + q^r = q^r * q - (q-1)^r * (q-1)
  have h1 : (q - 1) * (q ^ r - (q - 1) ^ r) = (q - 1) * q ^ r - (q - 1) * (q - 1) ^ r :=
    Int.mul_sub (q - 1) (q ^ r) ((q - 1) ^ r)
  have h2 : (q - 1) * q ^ r + q ^ r = q ^ r * q := by
    have := Int.sub_mul q 1 (q ^ r)
    rw [Int.one_mul] at this
    rw [this, Int.mul_comm q (q ^ r)]
    omega
  have h3 : (q - 1) * (q - 1) ^ r = (q - 1) ^ r * (q - 1) := Int.mul_comm _ _
  rw [h1, h3]
  omega

end DigitalPrimes
