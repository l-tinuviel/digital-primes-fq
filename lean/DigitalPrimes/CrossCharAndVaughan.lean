/-
  DigitalPrimes.CrossCharAndVaughan
  Machine-checked formalization of Paper D, Lemma 2.1 (exact Vaughan & Möbius identities
  in any Dirichlet convolution ring, plus the exact Type II coefficient bound for Λ)
  and Lemma 7.1 (cross-characteristic reciprocal-polynomial convolution shift identity).
-/
import DigitalPrimes.Algebra

namespace DigitalPrimes

/-! ### Part 1: Abstract Dirichlet Convolution Ring & Exact Vaughan / Möbius Identities (Lemma 2.1) -/

/-- Abstract commutative ring with Dirichlet convolution `*`, unit `δ`, constant-1 `one`,
    and degree truncation predicates `truncLe U f`, `truncGt U f`. -/
class DirRing (F : Type u) extends CRing F where
  /-- Degree-cutoff truncation `f_{≤ U}` and complement `f_{> U}` satisfying `f = f_{≤ U} + f_{> U}`. -/
  truncLe : Nat → F → F
  truncGt : Nat → F → F
  trunc_split : ∀ (U : Nat) (f : F), f = truncLe U f + truncGt U f

section VaughanIdentities
variable {F : Type u} [DirRing F]

/-- **Lemma 2.1(a) (Exact Polynomial Vaughan Identity — Algebraically Exact)**:
    In ANY commutative ring of arithmetic functions (in particular Dirichlet convolution on
    monic polynomials over `𝔽_q[T]`), if `Λ * 𝟏 = L` and `μ * 𝟏 = δ` (the multiplicative identity `1`),
    then for ALL cutoffs `U, V`:
    `Λ = Λ_{≤ U} + μ_{≤ V} * L - μ_{≤ V} * Λ_{≤ U} * 𝟏 + μ_{> V} * Λ_{> U} * 𝟏`.
    (Evaluated at any `F` of degree `N > U`, the first term `Λ_{≤ U}(F)` vanishes, yielding (2.1)!) -/
theorem vaughan_identity_exact (Λ μ one L : F) (U V : Nat)
    (hΛ : Λ * one = L)
    (hμ : μ * one = 1) :
    Λ = DirRing.truncLe U Λ
        + DirRing.truncLe V μ * L
        - DirRing.truncLe V μ * DirRing.truncLe U Λ * one
        + DirRing.truncGt V μ * DirRing.truncGt U Λ * one := by
  let μle := DirRing.truncLe V μ
  let μgt := DirRing.truncGt V μ
  let Λle := DirRing.truncLe U Λ
  let Λgt := DirRing.truncGt U Λ
  have hμs : μ = μle + μgt := DirRing.trunc_split V μ
  have hΛs : Λ = Λle + Λgt := DirRing.trunc_split U Λ
  -- Key identity: μ_{>V} * 𝟏 = 1 - μ_{≤V} * 𝟏
  have hμgt_one : μgt * one = 1 - μle * one := by
    have h1 : μle * one + μgt * one = 1 := by
      rw [← CRing.right_distrib, ← hμs, hμ]
    apply add_left_cancel' (a := μle * one)
    rw [h1, AbGroup.add_comm (μle * one) (1 - μle * one), sub_add_cancel']
  -- Step 1: Λ = μ * L (since μ * L = μ * (Λ * 𝟏) = Λ * (μ * 𝟏) = Λ)
  have hΛ_eq : Λ = μ * L := by
    rw [← hΛ, CRing.mul_comm Λ one, ← CRing.mul_assoc, hμ, CRing.one_mul]
  -- Step 2: Expand μ * L = μ_{≤V} * L + μ_{>V} * (Λ_{≤U} + Λ_{>U}) * 𝟏
  calc
    Λ = μ * L := hΛ_eq
    _ = (μle + μgt) * L := by rw [← hμs]
    _ = μle * L + μgt * L := CRing.right_distrib μle μgt L
    _ = μle * L + μgt * ((Λle + Λgt) * one) := by rw [← hΛ, hΛs]
    _ = μle * L + (μgt * (Λle * one) + μgt * (Λgt * one)) := by
          rw [CRing.right_distrib Λle Λgt one, CRing.left_distrib]
    _ = μle * L + (Λle * (μgt * one) + μgt * Λgt * one) := by
          congr 1; congr 1
          · rw [← CRing.mul_assoc, CRing.mul_comm μgt Λle, CRing.mul_assoc]
          · rw [← CRing.mul_assoc]
    _ = μle * L + (Λle * (1 - μle * one) + μgt * Λgt * one) := by rw [hμgt_one]
    _ = μle * L + ((Λle - μle * Λle * one) + μgt * Λgt * one) := by
          congr 1; congr 1
          rw [mul_sub', CRing.mul_one]
          congr 1
          rw [← CRing.mul_assoc, CRing.mul_comm Λle μle]
    _ = Λle + μle * L - μle * Λle * one + μgt * Λgt * one := by
          let A := μle * L
          let B := Λle
          let C := μle * Λle * one
          let E := μgt * Λgt * one
          change A + ((B - C) + E) = B + A - C + E
          rw [← AbGroup.add_assoc A (B - C) E]
          congr 1
          rw [AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg,
              ← AbGroup.add_assoc A B (-C), AbGroup.add_comm A B]

/-- **Lemma 2.1(b) (Exact Polynomial Möbius Identity — Algebraically Exact)**:
    With `m := μ_{≤ U}` and `μ * 𝟏 = 1`, we have identically:
    `μ = 2m - m * m * 𝟏 + (μ - m) * (μ - m) * 𝟏`.
    (Evaluated at any `F` of degree `N > U`, `m(F) = 0`, yielding (2.2)!) -/
theorem mobius_identity_exact (μ one : F) (U : Nat) (hμ : μ * one = 1) :
    let m := DirRing.truncLe U μ
    μ = (m + m) - m * m * one + (μ - m) * (μ - m) * one := by
  intro m
  have hexp : (μ - m) * (μ - m) * one = μ - (m + m) + m * m * one := by
    calc
      (μ - m) * (μ - m) * one
          = ((μ - m) * μ - (μ - m) * m) * one := by rw [mul_sub']
      _ = (μ * μ - m * μ - (μ * m - m * m)) * one := by
            congr 1; rw [sub_mul', sub_mul']
      _ = (μ * μ * one - m * (μ * one)) - (m * (μ * one) - m * m * one) := by
            rw [sub_mul', sub_mul', sub_mul', CRing.mul_assoc m μ one,
                CRing.mul_comm μ m, CRing.mul_assoc m μ one]
      _ = (μ - m) - (m - m * m * one) := by
            have hμμ : μ * μ * one = μ := by
              rw [CRing.mul_assoc, hμ, CRing.mul_one]
            rw [hμμ, hμ, CRing.mul_one]
      _ = μ - (m + m) + m * m * one := by
            rw [AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg,
                AbGroup.sub_eq_add_neg, neg_add', neg_neg', neg_add']
            rw [← AbGroup.add_assoc (μ + -m) (-m) (m * m * one),
                AbGroup.add_assoc μ (-m) (-m)]
  rw [hexp]
  let M2 := m + m
  let Q := m * m * one
  symm
  change (M2 - Q) + (μ - M2 + Q) = μ
  calc
    (M2 - Q) + (μ - M2 + Q)
        = (M2 - Q + Q) + (μ - M2) := by
          rw [AbGroup.add_comm (μ - M2) Q, ← AbGroup.add_assoc (M2 - Q) Q (μ - M2)]
    _ = M2 + (μ - M2) := by rw [sub_add_cancel']
    _ = μ := by rw [AbGroup.add_comm, sub_add_cancel']

end VaughanIdentities

/-- **Exact Type II Bound for `Λ` (Section 2 & Section 5, Referee Point 10)**:
    If `Λ(d) ≥ 0` for all divisors `d`, then `0 ≤ (Λ_{>U} * 𝟏)(b) ≤ (Λ * 𝟏)(b)`. -/
theorem vaughan_lambda_typeII_bound (divs : List Nat) (Λ : Nat → Int) (U : Nat)
    (hnonneg : ∀ d ∈ divs, 0 ≤ Λ d) :
    0 ≤ listSum (divs.map (fun d => if U < d then Λ d else 0)) ∧
    listSum (divs.map (fun d => if U < d then Λ d else 0)) ≤ listSum (divs.map Λ) := by
  induction divs with
  | nil => simp
  | cons d ds ih =>
    have hd : 0 ≤ Λ d := hnonneg d (List.mem_cons_self ..)
    have ⟨ih1, ih2⟩ := ih (fun x hx => hnonneg x (List.mem_cons_of_mem d hx))
    simp only [List.map_cons, listSum_cons]
    by_cases hU : U < d
    · simp only [hU, ite_true]
      exact ⟨by omega, by omega⟩
    · simp only [hU, ite_false]
      exact ⟨by omega, by omega⟩

/-! ### Part 2: Cross-Characteristic Reciprocal-Polynomial Shift Identity (Lemma 7.1) -/

section CrossCharConvolution
variable {R : Type u} [CRing R]

/-- Reciprocal polynomial coefficient `A^*(k) := A(d - k)` for `k ≤ d`, and `0` for `k > d`. -/
def recipCoeff (d : Nat) (A : Nat → R) (k : Nat) : R :=
  if k ≤ d then A (d - k) else 0

/-- Polynomial product coefficient `(A · X)_n = ∑_{m=0}^d A_m X_{n - m}` (using `ℤ`-indexed `X`
    zero-extended to negative indices so boundary shifts need no case splits). -/
def mulByPolyZ (d : Nat) (A : Nat → R) (X : Int → R) (n : Int) : R :=
  listSum ((List.range (d + 1)).map (fun (m : Nat) => A m * X (n - (m : Int))))

/-- Product of `U` (degree `< w`) and `A^*` (degree `≤ d`) at index `s : Nat`:
    `(U · A^*)_s = ∑_{t=0}^{w-1} U_t · A^*(s - t)` (with `A^*` vanishing outside `[0, d]`). -/
def prodUAstar (w d : Nat) (U A : Nat → R) (s : Nat) : R :=
  listSum ((List.range w).map (fun (t : Nat) =>
    if t ≤ s then U t * recipCoeff d A (s - t) else 0))

/-- **Lemma 7.1 Exact Convolution-Reciprocal Identity**:
    For ANY commutative ring `R` (in particular any finite field `𝔽_q`), ANY `w, d ≥ 0`,
    ANY window mask `U` of length `w`, ANY multiplier `A` of degree `≤ d`, ANY sequence `X : ℤ → R`,
    and ANY window position `j : ℤ`:
    `∑_{t=0}^{w-1} U_t (A · X)_{j + t} = ∑_{s=0}^{w + d - 1} X_{j - d + s} · (U · A^*)_s`.
    This exact identity isolates the shifted reciprocal frequency mask `T^{j - d} U(T) A^*(T)`
    driving the cross-characteristic `𝔽̄_ℓ` proof of Theorem 1.8! -/
theorem crossChar_reciprocal_shift_identity (w d : Nat) (U A : Nat → R) (X : Int → R) (j : Int) :
    listSum ((List.range w).map (fun (t : Nat) => U t * mulByPolyZ d A X (j + (t : Int))))
    =
    listSum ((List.range (w + d)).map (fun (s : Nat) =>
      X (j - (d : Int) + (s : Int)) * prodUAstar w d U A s)) := by
  -- Expand LHS as double sum over t < w, m ≤ d
  have hlhs : listSum ((List.range w).map (fun (t : Nat) => U t * mulByPolyZ d A X (j + (t : Int)))) =
      listSum ((List.range w).map (fun (t : Nat) =>
        listSum ((List.range (d + 1)).map (fun (m : Nat) =>
          U t * (A m * X (j + (t : Int) - (m : Int))))))) := by
    apply listSum_map_congr
    intro t _
    unfold mulByPolyZ
    rw [← listSum_map_mul_left]
  -- Expand RHS and swap sums over s < w + d and t < w
  have hrhs : listSum ((List.range (w + d)).map (fun (s : Nat) =>
        X (j - (d : Int) + (s : Int)) * prodUAstar w d U A s)) =
      listSum ((List.range w).map (fun (t : Nat) =>
        listSum ((List.range (w + d)).map (fun (s : Nat) =>
          X (j - (d : Int) + (s : Int)) * (if t ≤ s then U t * recipCoeff d A (s - t) else 0))))) := by
    have h1 : listSum ((List.range (w + d)).map (fun (s : Nat) =>
          X (j - (d : Int) + (s : Int)) * prodUAstar w d U A s)) =
        listSum ((List.range (w + d)).map (fun (s : Nat) =>
          listSum ((List.range w).map (fun (t : Nat) =>
            X (j - (d : Int) + (s : Int)) * (if t ≤ s then U t * recipCoeff d A (s - t) else 0))))) := by
      apply listSum_map_congr
      intro s _
      unfold prodUAstar
      rw [← listSum_map_mul_left]
    rw [h1, listSum_swap]
  rw [hlhs, hrhs]
  -- Now compare inner sums for each fixed t < w via the bijection s = t + (d - m) (i.e. m = d - (s - t))!
  apply listSum_map_congr
  intro t ht
  have htw : t < w := List.mem_range.mp ht
  -- Rewrite the RHS inner sum over s ∈ [0, w + d - 1]: only s ∈ [t, t + d] can be nonzero!
  have hsplit : List.range (w + d) =
      List.range t ++ (List.range (d + 1)).map (fun k => t + k) ++
      (List.range (w - 1 - t)).map (fun k => t + (d + 1) + k) := by
    have hn : w + d = t + (d + 1) + (w - 1 - t) := by omega
    rw [hn, List.range_add, List.range_add]
  rw [hsplit, List.map_append, List.map_append, listSum_append, listSum_append]
  have hleft : listSum ((List.range t).map (fun (s : Nat) =>
      X (j - (d : Int) + (s : Int)) * (if t ≤ s then U t * recipCoeff d A (s - t) else 0))) = 0 := by
    apply listSum_map_zero
    intro s hs
    have hst : ¬ (t ≤ s) := by have := List.mem_range.mp hs; omega
    simp [hst]
  have hright : listSum (((List.range (w - 1 - t)).map (fun k => t + (d + 1) + k)).map (fun (s : Nat) =>
      X (j - (d : Int) + (s : Int)) * (if t ≤ s then U t * recipCoeff d A (s - t) else 0))) = 0 := by
    apply listSum_map_zero
    intro s hs
    rcases List.mem_map.mp hs with ⟨k, _, rfl⟩
    have hgt : ¬ (t + (d + 1) + k - t ≤ d) := by omega
    simp [recipCoeff, hgt]
  rw [hleft, hright, AbGroup.zero_add, AbGroup.add_zero, List.map_map]
  -- Now both sides are sums over k ∈ [0, d], with k ↔ d - m (list reversal preserves listSum!).
  have hrev : ∀ (n : Nat) (g : Nat → R),
      listSum ((List.range n).map g) = listSum ((List.range n).map (fun k => g (n - 1 - k))) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro g
      have hL : listSum ((List.range (n + 1)).map g) = listSum ((List.range n).map g) + g n := by
        rw [List.range_succ, List.map_append, listSum_append, List.map_singleton,
            listSum_cons, listSum_nil, AbGroup.add_zero]
      have hR : listSum ((List.range (n + 1)).map (fun k => g (n + 1 - 1 - k))) =
                g n + listSum ((List.range n).map (fun k => g (n - 1 - k))) := by
        rw [List.range_succ_eq_map, List.map_cons, listSum_cons, List.map_map]
        have h0 : n + 1 - 1 - 0 = n := by omega
        rw [h0]
        congr 1
        apply listSum_map_congr
        intro k hk
        have hkn : k < n := List.mem_range.mp hk
        simp only [Function.comp_apply]
        have hidx : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
        rw [hidx]
      rw [hL, hR, ih g, AbGroup.add_comm]
  rw [hrev (d + 1)]
  apply listSum_map_congr
  intro k hk
  have hkd : k < d + 1 := List.mem_range.mp hk
  simp only [Function.comp_apply]
  have hle1 : t ≤ t + k := by omega
  have hsub : t + k - t = k := by omega
  have hle2 : k ≤ d := by omega
  have hidx_d : d + 1 - 1 - k = d - k := by omega
  have hidx_X : j + (t : Int) - ((d - k : Nat) : Int) = j - (d : Int) + ((t + k : Nat) : Int) := by
    omega
  simp only [hle1, ite_true, hsub, recipCoeff, hle2, hidx_d, hidx_X]
  rw [CRing.mul_comm (X _) (U t * A (d - k)), CRing.mul_assoc]

end CrossCharConvolution

end DigitalPrimes
