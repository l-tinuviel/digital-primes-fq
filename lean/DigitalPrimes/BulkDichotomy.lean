/-
  DigitalPrimes.BulkDichotomy
  Machine-checked formalization of Paper D, Theorem 1.1 (parts a, b), Lemma 3.1,
  Corollary 1.2 (complete subword nonadditivity classification), and the K_01 - K_10
  telescoping coboundary identity — universally for all abelian groups G, A and all W >= 0.
-/
import DigitalPrimes.Algebra

namespace DigitalPrimes

/-- Finitely supported two-sided sequence `x : Int → G` with explicit bounding box `[lo, hi]`. -/
structure FinSupp (G : Type u) [AbGroup G] where
  fn : Int → G
  lo : Int
  hi : Int
  zero_outside : ∀ i : Int, i < lo ∨ hi < i → fn i = 0

namespace FinSupp
variable {G : Type u} [AbGroup G]

def zero : FinSupp G where
  fn := fun _ => 0
  lo := 0
  hi := -1
  zero_outside := fun _ _ => rfl

def add (x y : FinSupp G) : FinSupp G where
  fn := fun i => x.fn i + y.fn i
  lo := min x.lo y.lo
  hi := max x.hi y.hi
  zero_outside := by
    intro i hi
    have hx : x.fn i = 0 := by
      apply x.zero_outside
      omega
    have hy : y.fn i = 0 := by
      apply y.zero_outside
      omega
    rw [hx, hy, AbGroup.add_zero]

instance : Zero (FinSupp G) := ⟨FinSupp.zero⟩
instance : Add (FinSupp G) := ⟨FinSupp.add⟩

@[simp] theorem zero_fn (i : Int) : (0 : FinSupp G).fn i = 0 := rfl
@[simp] theorem add_fn (x y : FinSupp G) (i : Int) : (x + y).fn i = x.fn i + y.fn i := rfl

def single (p : Int) (a : G) : FinSupp G where
  fn := fun i => if i = p then a else 0
  lo := p
  hi := p
  zero_outside := by
    intro i hi
    have hne : i ≠ p := by omega
    simp [hne]

@[simp] theorem single_fn (p : Int) (a : G) (i : Int) :
    (single p a).fn i = if i = p then a else 0 := rfl

def shift (s : Int) (x : FinSupp G) : FinSupp G where
  fn := fun i => x.fn (i - s)
  lo := x.lo + s
  hi := x.hi + s
  zero_outside := by
    intro i hi
    apply x.zero_outside
    omega

@[simp] theorem shift_fn (s : Int) (x : FinSupp G) (i : Int) :
    (shift s x).fn i = x.fn (i - s) := rfl

def restrict (a b : Int) (x : FinSupp G) : FinSupp G where
  fn := fun i => if a ≤ i ∧ i ≤ b then x.fn i else 0
  lo := a
  hi := b
  zero_outside := by
    intro i hi
    have hnot : ¬ (a ≤ i ∧ i ≤ b) := by omega
    simp [hnot]

@[simp] theorem restrict_fn (a b : Int) (x : FinSupp G) (i : Int) :
    (restrict a b x).fn i = if a ≤ i ∧ i ≤ b then x.fn i else 0 := rfl

def totalSum (x : FinSupp G) : G :=
  listSum ((rangeZ x.lo x.hi).map x.fn)

theorem totalSum_eq_range (x : FinSupp G) (a b : Int) (hlo : a ≤ x.lo) (hhi : x.hi ≤ b) :
    totalSum x = listSum ((rangeZ a b).map x.fn) := by
  unfold totalSum
  symm
  exact rangeZ_eq_of_le_sub x.fn hlo hhi x.zero_outside

theorem totalSum_congr {x y : FinSupp G} (h : ∀ i, x.fn i = y.fn i) :
    totalSum x = totalSum y := by
  have h1 := totalSum_eq_range x (min x.lo y.lo) (max x.hi y.hi) (by omega) (by omega)
  have h2 := totalSum_eq_range y (min x.lo y.lo) (max x.hi y.hi) (by omega) (by omega)
  rw [h1, h2]
  exact listSum_map_congr _ _ _ (fun i _ => h i)

theorem totalSum_add (x y : FinSupp G) :
    totalSum (x + y) = totalSum x + totalSum y := by
  have hx := totalSum_eq_range x (min x.lo y.lo) (max x.hi y.hi) (by omega) (by omega)
  have hy := totalSum_eq_range y (min x.lo y.lo) (max x.hi y.hi) (by omega) (by omega)
  rw [hx, hy]
  unfold totalSum
  change listSum ((rangeZ (min x.lo y.lo) (max x.hi y.hi)).map (fun i => x.fn i + y.fn i)) = _
  rw [listSum_map_add]

theorem totalSum_single (p : Int) (a : G) : totalSum (single p a) = a := by
  unfold totalSum
  change listSum ((rangeZ p p).map (fun i => if i = p then a else 0)) = a
  have h1 : rangeZ p p = [p] := by
    unfold rangeZ
    simp
  rw [h1]
  simp

end FinSupp

/-- Length-(W+1) sliding window of `x` starting at integer site `i`. -/
def window {G : Type u} (W : Nat) (x : Int → G) (i : Int) : Fin (W + 1) → G :=
  fun t => x (i + (t.val : Int))

/-- Centered local table `φ₀(w) := φ(w) - φ(0)`. -/
def centeredTable {G : Type u} {A : Type v} [AbGroup G] [AbGroup A] {W : Nat}
    (φ : (Fin (W + 1) → G) → A) (w : Fin (W + 1) → G) : A :=
  φ w - φ (fun _ => 0)

@[simp] theorem centeredTable_zero {G : Type u} {A : Type v} [AbGroup G] [AbGroup A] {W : Nat}
    (φ : (Fin (W + 1) → G) → A) :
    centeredTable φ (fun _ => 0) = 0 :=
  sub_self' _

/-- Centered two-sided bulk function `P^∘(x) = ∑_{i ∈ ℤ} (φ(x_i,...,x_{i+W}) - φ(0))`. -/
def Pcirc {G : Type u} {A : Type v} [AbGroup G] [AbGroup A] {W : Nat}
    (φ : (Fin (W + 1) → G) → A) (x : FinSupp G) : A :=
  listSum ((rangeZ (x.lo - (W : Int)) x.hi).map (fun i => centeredTable φ (window W x.fn i)))

/-- Second discrete difference `Δ_u Δ_v f(x) = f(x+u+v) - f(x+u) - f(x+v) + f(x)`. -/
def secondDiff {G : Type u} {A : Type v} [AbGroup G] [AbGroup A]
    (f : FinSupp G → A) (u v x : FinSupp G) : A :=
  f (x + u + v) - f (x + u) - f (x + v) + f x

section BulkProperties
variable {G : Type u} {A : Type v} [AbGroup G] [AbGroup A] {W : Nat}

theorem window_zero_outside (x : FinSupp G) (i : Int)
    (hi : i < x.lo - (W : Int) ∨ x.hi < i) :
    window W x.fn i = fun _ => 0 := by
  funext t
  unfold window
  apply x.zero_outside
  have ht : t.val ≤ W := Nat.le_of_lt_succ t.isLt
  omega

theorem Pcirc_eq_sum_of_bounds (φ : (Fin (W + 1) → G) → A) (x : FinSupp G)
    (a b : Int) (hlo : a ≤ x.lo - (W : Int)) (hhi : x.hi ≤ b) :
    Pcirc φ x = listSum ((rangeZ a b).map (fun i => centeredTable φ (window W x.fn i))) := by
  unfold Pcirc
  symm
  apply rangeZ_eq_of_le_sub _ hlo hhi
  intro i hi
  rw [window_zero_outside x i hi, centeredTable_zero]

theorem Pcirc_congr (φ : (Fin (W + 1) → G) → A) {x y : FinSupp G}
    (h : ∀ i, x.fn i = y.fn i) : Pcirc φ x = Pcirc φ y := by
  let a := min (x.lo - (W : Int)) (y.lo - (W : Int))
  let b := max x.hi y.hi
  rw [Pcirc_eq_sum_of_bounds φ x a b (by omega) (by omega),
      Pcirc_eq_sum_of_bounds φ y a b (by omega) (by omega)]
  apply listSum_map_congr
  intro i _
  have hw : window W x.fn i = window W y.fn i := by
    funext t; unfold window; exact h _
  rw [hw]

@[simp] theorem Pcirc_zero (φ : (Fin (W + 1) → G) → A) : Pcirc φ (0 : FinSupp G) = 0 := by
  unfold Pcirc
  apply listSum_map_zero
  intro i _
  have hw : window W (0 : FinSupp G).fn i = fun _ => 0 := rfl
  rw [hw, centeredTable_zero]

/-- Exact translation invariance: `P^∘(shift_s x) = P^∘(x)`. -/
theorem Pcirc_shift (φ : (Fin (W + 1) → G) → A) (s : Int) (x : FinSupp G) :
    Pcirc φ (FinSupp.shift s x) = Pcirc φ x := by
  unfold Pcirc
  change listSum ((rangeZ (x.lo + s - (W : Int)) (x.hi + s)).map _) = _
  have hrange : rangeZ (x.lo + s - (W : Int)) (x.hi + s) =
      (rangeZ (x.lo - (W : Int)) x.hi).map (fun i => i + s) := by
    rw [rangeZ_shift]
    have h1 : x.lo - (W : Int) + s = x.lo + s - (W : Int) := by omega
    rw [h1]
  rw [hrange, List.map_map]
  apply listSum_map_congr
  intro i _
  simp only [Function.comp_apply]
  have hw : window W (FinSupp.shift s x).fn (i + s) = window W x.fn i := by
    funext t
    simp only [window, FinSupp.shift_fn]
    have hidx : i + s + (t.val : Int) - s = i + (t.val : Int) := by omega
    rw [hidx]
  rw [hw]

/-- Window-by-window formula for `secondDiff (Pcirc φ)` on any bounding range `[a, b]`. -/
theorem secondDiff_Pcirc_eq_sum (φ : (Fin (W + 1) → G) → A) (u v z : FinSupp G)
    (a b : Int)
    (hlo : a ≤ min (min z.lo u.lo) v.lo - (W : Int))
    (hhi : max (max z.hi u.hi) v.hi ≤ b) :
    secondDiff (Pcirc φ) u v z =
      listSum ((rangeZ a b).map (fun i =>
        centeredTable φ (window W (z + u + v).fn i)
        - centeredTable φ (window W (z + u).fn i)
        - centeredTable φ (window W (z + v).fn i)
        + centeredTable φ (window W z.fn i))) := by
  unfold secondDiff
  rw [Pcirc_eq_sum_of_bounds φ (z + u + v) a b (by change a ≤ min (min z.lo u.lo) v.lo - (W : Int); omega)
                                               (by change max (max z.hi u.hi) v.hi ≤ b; omega),
      Pcirc_eq_sum_of_bounds φ (z + u) a b (by change a ≤ min z.lo u.lo - (W : Int); omega)
                                           (by change max z.hi u.hi ≤ b; omega),
      Pcirc_eq_sum_of_bounds φ (z + v) a b (by change a ≤ min z.lo v.lo - (W : Int); omega)
                                           (by change max z.hi v.hi ≤ b; omega),
      Pcirc_eq_sum_of_bounds φ z a b (by omega) (by omega)]
  rw [← listSum_map_sub, ← listSum_map_sub, ← listSum_map_add]

/-- A single window term of `Δ_{a e_p} Δ_{b e_q} P^∘(z)` vanishes unless the window `[i, i+W]`
    contains BOTH `p` and `q`. -/
theorem window_secondDiff_eq_zero_of_outside (φ : (Fin (W + 1) → G) → A)
    (p q : Int) (a b : G) (z : FinSupp G) (i : Int)
    (hnot : ¬ (i ≤ p ∧ p ≤ i + (W : Int)) ∨ ¬ (i ≤ q ∧ q ≤ i + (W : Int))) :
    centeredTable φ (window W (z + FinSupp.single p a + FinSupp.single q b).fn i)
    - centeredTable φ (window W (z + FinSupp.single p a).fn i)
    - centeredTable φ (window W (z + FinSupp.single q b).fn i)
    + centeredTable φ (window W z.fn i) = 0 := by
  cases hnot with
  | inl hp =>
    have h1 : window W (z + FinSupp.single p a + FinSupp.single q b).fn i =
              window W (z + FinSupp.single q b).fn i := by
      funext t
      simp only [window, FinSupp.add_fn, FinSupp.single_fn]
      have ht : t.val ≤ W := Nat.le_of_lt_succ t.isLt
      have hne : i + (t.val : Int) ≠ p := by omega
      simp [hne]
    have h2 : window W (z + FinSupp.single p a).fn i = window W z.fn i := by
      funext t
      simp only [window, FinSupp.add_fn, FinSupp.single_fn]
      have ht : t.val ≤ W := Nat.le_of_lt_succ t.isLt
      have hne : i + (t.val : Int) ≠ p := by omega
      simp [hne]
    rw [h1, h2]
    exact ab_cancel_xyxy _ _
  | inr hq =>
    have h1 : window W (z + FinSupp.single p a + FinSupp.single q b).fn i =
              window W (z + FinSupp.single p a).fn i := by
      funext t
      simp only [window, FinSupp.add_fn, FinSupp.single_fn]
      have ht : t.val ≤ W := Nat.le_of_lt_succ t.isLt
      have hne : i + (t.val : Int) ≠ q := by omega
      simp [hne]
    have h2 : window W (z + FinSupp.single q b).fn i = window W z.fn i := by
      funext t
      simp only [window, FinSupp.add_fn, FinSupp.single_fn]
      have ht : t.val ≤ W := Nat.le_of_lt_succ t.isLt
      have hne : i + (t.val : Int) ≠ q := by omega
      simp [hne]
    rw [h1, h2, sub_self', zero_sub', AbGroup.neg_add_cancel]

/-- Locality: sites separated by distance `> W` have identically zero second difference. -/
theorem secondDiff_far_zero (φ : (Fin (W + 1) → G) → A) (p q : Int) (a b : G) (z : FinSupp G)
    (hfar : q - p > (W : Int) ∨ p - q > (W : Int)) :
    secondDiff (Pcirc φ) (FinSupp.single p a) (FinSupp.single q b) z = 0 := by
  let lo := min (min z.lo p) q - (W : Int)
  let hi := max (max z.hi p) q
  rw [secondDiff_Pcirc_eq_sum φ _ _ z lo hi (by change lo ≤ min (min z.lo p) q - (W : Int); omega)
                                           (by change max (max z.hi p) q ≤ hi; omega)]
  apply listSum_map_zero
  intro i _
  apply window_secondDiff_eq_zero_of_outside
  by_cases hp : i ≤ p ∧ p ≤ i + (W : Int)
  · right; omega
  · left; exact hp

/-- Exact restriction to at most `2W + 1` sites `[j - W, W]` for `0 ≤ j ≤ W`. -/
theorem secondDiff_restrict_window (φ : (Fin (W + 1) → G) → A)
    (j : Int) (hj0 : 0 ≤ j) (_hjW : j ≤ (W : Int)) (a b : G) (z : FinSupp G) :
    secondDiff (Pcirc φ) (FinSupp.single 0 a) (FinSupp.single j b) z =
    secondDiff (Pcirc φ) (FinSupp.single 0 a) (FinSupp.single j b)
      (FinSupp.restrict (j - (W : Int)) (W : Int) z) := by
  let z' := FinSupp.restrict (j - (W : Int)) (W : Int) z
  let lo := min (min (min z.lo z'.lo) 0) j - (W : Int)
  let hi := max (max (max z.hi z'.hi) 0) j
  rw [secondDiff_Pcirc_eq_sum φ _ _ z lo hi (by change lo ≤ min (min z.lo 0) j - (W : Int); omega)
                                           (by change max (max z.hi 0) j ≤ hi; omega),
      secondDiff_Pcirc_eq_sum φ _ _ z' lo hi (by change lo ≤ min (min z'.lo 0) j - (W : Int); omega)
                                            (by change max (max z'.hi 0) j ≤ hi; omega)]
  apply listSum_map_congr
  intro i _
  by_cases hboth : (i ≤ 0 ∧ 0 ≤ i + (W : Int)) ∧ (i ≤ j ∧ j ≤ i + (W : Int))
  · -- For every window containing both 0 and j, all sites i + t lie inside [j - W, W].
    have hsite : ∀ t : Fin (W + 1), z.fn (i + (t.val : Int)) = z'.fn (i + (t.val : Int)) := by
      intro t
      simp only [z', FinSupp.restrict_fn]
      have ht : t.val ≤ W := Nat.le_of_lt_succ t.isLt
      have hin : j - (W : Int) ≤ i + (t.val : Int) ∧ i + (t.val : Int) ≤ (W : Int) := by omega
      simp [hin]
    have h0 : window W z.fn i = window W z'.fn i := by funext t; exact hsite t
    have h1 : window W (z + FinSupp.single 0 a).fn i = window W (z' + FinSupp.single 0 a).fn i := by
      funext t; simp only [window, FinSupp.add_fn, hsite t]
    have h2 : window W (z + FinSupp.single j b).fn i = window W (z' + FinSupp.single j b).fn i := by
      funext t; simp only [window, FinSupp.add_fn, hsite t]
    have h12 : window W (z + FinSupp.single 0 a + FinSupp.single j b).fn i =
               window W (z' + FinSupp.single 0 a + FinSupp.single j b).fn i := by
      funext t; simp only [window, FinSupp.add_fn, hsite t]
    rw [h0, h1, h2, h12]
  · have hnot : ¬ (i ≤ 0 ∧ 0 ≤ i + (W : Int)) ∨ ¬ (i ≤ j ∧ j ≤ i + (W : Int)) := by
      by_cases h1 : i ≤ 0 ∧ 0 ≤ i + (W : Int)
      · right; intro h2; exact hboth ⟨h1, h2⟩
      · left; exact h1
    rw [window_secondDiff_eq_zero_of_outside φ 0 j a b z i hnot,
        window_secondDiff_eq_zero_of_outside φ 0 j a b z' i hnot]

/-- Symmetry of `secondDiff` in its two increments. -/
theorem secondDiff_comm (φ : (Fin (W + 1) → G) → A) (u v z : FinSupp G) :
    secondDiff (Pcirc φ) u v z = secondDiff (Pcirc φ) v u z := by
  unfold secondDiff
  have hcomm : Pcirc φ (z + u + v) = Pcirc φ (z + v + u) := by
    apply Pcirc_congr
    intro i
    simp only [FinSupp.add_fn]
    rw [AbGroup.add_assoc, AbGroup.add_comm (u.fn i) (v.fn i), ← AbGroup.add_assoc]
  rw [hcomm]
  rw [AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg,
      AbGroup.sub_eq_add_neg]
  congr 1
  rw [AbGroup.add_assoc, AbGroup.add_comm (-(Pcirc φ (z + u))) (-(Pcirc φ (z + v))),
      ← AbGroup.add_assoc]

/-- Shift invariance of `secondDiff (Pcirc φ)`. -/
theorem secondDiff_shift (φ : (Fin (W + 1) → G) → A) (s p q : Int) (a b : G) (z : FinSupp G) :
    secondDiff (Pcirc φ) (FinSupp.single (p + s) a) (FinSupp.single (q + s) b) (FinSupp.shift s z) =
    secondDiff (Pcirc φ) (FinSupp.single p a) (FinSupp.single q b) z := by
  unfold secondDiff
  have hs1 : Pcirc φ (FinSupp.shift s z + FinSupp.single (p + s) a + FinSupp.single (q + s) b) =
             Pcirc φ (z + FinSupp.single p a + FinSupp.single q b) := by
    rw [← Pcirc_shift φ s (z + FinSupp.single p a + FinSupp.single q b)]
    apply Pcirc_congr
    intro i
    simp only [FinSupp.add_fn, FinSupp.shift_fn, FinSupp.single_fn]
    have hp : (i = p + s) ↔ (i - s = p) := by omega
    have hq : (i = q + s) ↔ (i - s = q) := by omega
    simp [hp, hq]
  have hs2 : Pcirc φ (FinSupp.shift s z + FinSupp.single (p + s) a) =
             Pcirc φ (z + FinSupp.single p a) := by
    rw [← Pcirc_shift φ s (z + FinSupp.single p a)]
    apply Pcirc_congr
    intro i
    simp only [FinSupp.add_fn, FinSupp.shift_fn, FinSupp.single_fn]
    have hp : (i = p + s) ↔ (i - s = p) := by omega
    simp [hp]
  have hs3 : Pcirc φ (FinSupp.shift s z + FinSupp.single (q + s) b) =
             Pcirc φ (z + FinSupp.single q b) := by
    rw [← Pcirc_shift φ s (z + FinSupp.single q b)]
    apply Pcirc_congr
    intro i
    simp only [FinSupp.add_fn, FinSupp.shift_fn, FinSupp.single_fn]
    have hq : (i = q + s) ↔ (i - s = q) := by omega
    simp [hq]
  rw [hs1, hs2, hs3, Pcirc_shift]

/-- Helper: decompose any `FinSupp` into a finite sum of `single`s over its bounding range. -/
private theorem peel_step {f : FinSupp G → A}
    (hcongr : ∀ x y, (∀ i, x.fn i = y.fn i) → f x = f y)
    (hstep : ∀ (x : FinSupp G) (p : Int) (a : G), f (x + FinSupp.single p a) = f x + f (FinSupp.single p a)) :
    ∀ (n : Nat) (lo : Int) (x y : FinSupp G),
      (∀ i, i < lo ∨ lo + (n : Int) ≤ i → y.fn i = 0) →
      f (x + y) = f x + listSum ((List.range n).map (fun (k : Nat) => f (FinSupp.single (lo + (k : Int)) (y.fn (lo + (k : Int)))))) := by
  intro n
  induction n with
  | zero =>
    intro lo x y hy
    simp only [List.range_zero, List.map_nil, listSum_nil, AbGroup.add_zero]
    apply hcongr
    intro i
    have hyi : y.fn i = 0 := hy i (by omega)
    simp [hyi]
  | succ n ih =>
    intro lo x y hy
    let p : Int := lo + (n : Int)
    let y' : FinSupp G := {
      fn := fun i => if i = p then 0 else y.fn i
      lo := y.lo
      hi := y.hi
      zero_outside := fun i hi => by
        split
        · rfl
        · exact y.zero_outside i hi
    }
    have hdecomp : ∀ i, (x + y).fn i = (x + y' + FinSupp.single p (y.fn p)).fn i := by
      intro i
      simp only [FinSupp.add_fn, FinSupp.single_fn, y']
      by_cases hip : i = p
      · subst hip; simp
      · simp [hip]
    rw [hcongr _ _ hdecomp, hstep (x + y') p (y.fn p)]
    have hy' : ∀ i, i < lo ∨ lo + (n : Int) ≤ i → y'.fn i = 0 := by
      intro i hi
      simp only [y']
      by_cases hip : i = p
      · simp [hip]
      · simp only [hip, ite_false]
        exact hy i (by omega)
    rw [ih lo x y' hy', List.range_succ, List.map_append, listSum_append,
        List.map_singleton, listSum_cons, listSum_nil, AbGroup.add_zero, AbGroup.add_assoc]
    congr 1
    congr 1
    apply listSum_map_congr
    intro k hk
    have hkn : k < n := List.mem_range.mp hk
    have hne : lo + (k : Int) ≠ p := by omega
    simp [y', hne]

/-- **Theorem 1.1(a) / Lemma 3.1 (Complete 2W+1-Site Bulk Additivity Dichotomy)**:
    The two-sided bulk function `P^∘` is additive on all finitely supported sequences if and only if
    every second difference `Δ_{a e_0} Δ_{b e_j} P^∘(z)` vanishes for `0 ≤ j ≤ W`, `a, b ∈ G`,
    and `z` supported on `[j - W, W]` (at most `2W + 1` sites). -/
theorem bulk_additive_iff_witness (φ : (Fin (W + 1) → G) → A) :
    (∀ x y : FinSupp G, Pcirc φ (x + y) = Pcirc φ x + Pcirc φ y) ↔
    (∀ j : Int, 0 ≤ j → j ≤ (W : Int) → ∀ a b : G, ∀ z : FinSupp G,
      (∀ i : Int, i < j - (W : Int) ∨ (W : Int) < i → z.fn i = 0) →
      secondDiff (Pcirc φ) (FinSupp.single 0 a) (FinSupp.single j b) z = 0) := by
  constructor
  · intro hadd j _ _ a b z _
    unfold secondDiff
    rw [hadd (z + FinSupp.single 0 a) (FinSupp.single j b),
        hadd z (FinSupp.single 0 a),
        hadd z (FinSupp.single j b)]
    let Z := Pcirc φ z
    let U := Pcirc φ (FinSupp.single 0 a)
    let V := Pcirc φ (FinSupp.single j b)
    change (Z + U + V) - (Z + U) - (Z + V) + Z = 0
    rw [add_sub_cancel_left' (Z + U) V]
    calc
      V - (Z + V) + Z = (V + Z) - (Z + V) := by
        rw [AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg,
            AbGroup.add_assoc, AbGroup.add_comm (-(Z + V)) Z, ← AbGroup.add_assoc]
      _ = 0 := by rw [AbGroup.add_comm V Z, sub_self']
  · intro hwit
    -- Step 1: Every pair of sites (p, q) has zero second difference on every z.
    have hall_sd : ∀ (p q : Int) (a b : G) (z : FinSupp G),
        secondDiff (Pcirc φ) (FinSupp.single p a) (FinSupp.single q b) z = 0 := by
      intro p q a b z
      by_cases hfar : q - p > (W : Int) ∨ p - q > (W : Int)
      · exact secondDiff_far_zero φ p q a b z hfar
      · by_cases hpq : p ≤ q
        · have hj0 : 0 ≤ q - p := by omega
          have hjW : q - p ≤ (W : Int) := by omega
          have hsh := secondDiff_shift φ p 0 (q - p) a b (FinSupp.shift (-p) z)
          have hz_back : ∀ i, (FinSupp.shift p (FinSupp.shift (-p) z)).fn i = z.fn i := by
            intro i; simp [FinSupp.shift_fn]
          have hsd_eq : secondDiff (Pcirc φ) (FinSupp.single p a) (FinSupp.single q b) z =
              secondDiff (Pcirc φ) (FinSupp.single 0 a) (FinSupp.single (q - p) b) (FinSupp.shift (-p) z) := by
            rw [← hsh]
            have h0p : (0 : Int) + p = p := by omega
            have hqp : q - p + p = q := by omega
            rw [h0p, hqp]
            unfold secondDiff
            have hc1 := Pcirc_congr φ (x := FinSupp.shift p (FinSupp.shift (-p) z) + FinSupp.single p a + FinSupp.single q b)
                          (y := z + FinSupp.single p a + FinSupp.single q b) (fun i => by simp)
            have hc2 := Pcirc_congr φ (x := FinSupp.shift p (FinSupp.shift (-p) z) + FinSupp.single p a)
                          (y := z + FinSupp.single p a) (fun i => by simp)
            have hc3 := Pcirc_congr φ (x := FinSupp.shift p (FinSupp.shift (-p) z) + FinSupp.single q b)
                          (y := z + FinSupp.single q b) (fun i => by simp)
            have hc4 := Pcirc_congr φ (x := FinSupp.shift p (FinSupp.shift (-p) z)) (y := z) hz_back
            rw [hc1, hc2, hc3, hc4]
          rw [hsd_eq, secondDiff_restrict_window φ (q - p) hj0 hjW a b]
          apply hwit (q - p) hj0 hjW a b
          intro i hi
          simp only [FinSupp.restrict_fn]
          have hnot : ¬ (q - p - (W : Int) ≤ i ∧ i ≤ (W : Int)) := by omega
          simp [hnot]
        · rw [secondDiff_comm]
          have hj0 : 0 ≤ p - q := by omega
          have hjW : p - q ≤ (W : Int) := by omega
          have hsh := secondDiff_shift φ q 0 (p - q) b a (FinSupp.shift (-q) z)
          have hz_back : ∀ i, (FinSupp.shift q (FinSupp.shift (-q) z)).fn i = z.fn i := by
            intro i; simp [FinSupp.shift_fn]
          have hsd_eq : secondDiff (Pcirc φ) (FinSupp.single q b) (FinSupp.single p a) z =
              secondDiff (Pcirc φ) (FinSupp.single 0 b) (FinSupp.single (p - q) a) (FinSupp.shift (-q) z) := by
            rw [← hsh]
            have h0q : (0 : Int) + q = q := by omega
            have hpq' : p - q + q = p := by omega
            rw [h0q, hpq']
            unfold secondDiff
            have hc1 := Pcirc_congr φ (x := FinSupp.shift q (FinSupp.shift (-q) z) + FinSupp.single q b + FinSupp.single p a)
                          (y := z + FinSupp.single q b + FinSupp.single p a) (fun i => by simp)
            have hc2 := Pcirc_congr φ (x := FinSupp.shift q (FinSupp.shift (-q) z) + FinSupp.single q b)
                          (y := z + FinSupp.single q b) (fun i => by simp)
            have hc3 := Pcirc_congr φ (x := FinSupp.shift q (FinSupp.shift (-q) z) + FinSupp.single p a)
                          (y := z + FinSupp.single p a) (fun i => by simp)
            have hc4 := Pcirc_congr φ (x := FinSupp.shift q (FinSupp.shift (-q) z)) (y := z) hz_back
            rw [hc1, hc2, hc3, hc4]
          rw [hsd_eq, secondDiff_restrict_window φ (p - q) hj0 hjW b a]
          apply hwit (p - q) hj0 hjW b a
          intro i hi
          simp only [FinSupp.restrict_fn]
          have hnot : ¬ (p - q - (W : Int) ≤ i ∧ i ≤ (W : Int)) := by omega
          simp [hnot]
    -- Step 2: Single-site first difference Δ_{a e_p} P^∘(z) is independent of z!
    have hdiff_const : ∀ (p : Int) (a : G) (z : FinSupp G),
        Pcirc φ (z + FinSupp.single p a) - Pcirc φ z = Pcirc φ (FinSupp.single p a) := by
      intro p a z
      let D : FinSupp G → A := fun w => Pcirc φ (w + FinSupp.single p a) - Pcirc φ w
      have hD_step : ∀ (w : FinSupp G) (q : Int) (b : G), D (w + FinSupp.single q b) = D w := by
        intro w q b
        have hsd := hall_sd p q a b w
        unfold secondDiff at hsd
        have hcomm : Pcirc φ (w + FinSupp.single p a + FinSupp.single q b) =
                     Pcirc φ (w + FinSupp.single q b + FinSupp.single p a) := by
          apply Pcirc_congr
          intro i
          simp only [FinSupp.add_fn]
          rw [AbGroup.add_assoc, AbGroup.add_comm ((FinSupp.single p a).fn i), ← AbGroup.add_assoc]
        rw [hcomm] at hsd
        -- From (A - B - C + E = 0) deduce A - C = B - E
        have hrearr : (Pcirc φ (w + FinSupp.single q b + FinSupp.single p a) - Pcirc φ (w + FinSupp.single q b))
                    - (Pcirc φ (w + FinSupp.single p a) - Pcirc φ w) = 0 := by
          let X1 := Pcirc φ (w + FinSupp.single q b + FinSupp.single p a)
          let X2 := Pcirc φ (w + FinSupp.single p a)
          let X3 := Pcirc φ (w + FinSupp.single q b)
          let X4 := Pcirc φ w
          have hrel : (X1 - X3) - (X2 - X4) = X1 - X2 - X3 + X4 := by
            rw [AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg,
                AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, neg_add', neg_neg']
            calc
              (X1 + -X3) + (-X2 + X4) = ((X1 + -X3) + -X2) + X4 := by rw [← AbGroup.add_assoc]
              _ = ((X1 + -X2) + -X3) + X4 := by
                congr 1
                rw [AbGroup.add_assoc, AbGroup.add_comm (-X3) (-X2), ← AbGroup.add_assoc]
          exact hrel.trans hsd
        exact sub_eq_zero'.mp hrearr
      have hD_zero : D 0 = Pcirc φ (FinSupp.single p a) := by
        simp only [D, Pcirc_zero, sub_zero']
        apply Pcirc_congr; intro i; simp
      -- Peel off the sites of z one by one from 0
      have hD_peel : ∀ (n : Nat) (lo : Int) (w : FinSupp G),
          (∀ i, i < lo ∨ lo + (n : Int) ≤ i → w.fn i = 0) → D w = D 0 := by
        intro n
        induction n with
        | zero =>
          intro lo w hw
          simp only [D]
          have h1 := Pcirc_congr φ (x := w + FinSupp.single p a) (y := 0 + FinSupp.single p a)
                       (fun i => by simp [hw i (by omega)])
          have h2 := Pcirc_congr φ (x := w) (y := 0) (fun i => by simp [hw i (by omega)])
          rw [h1, h2]
        | succ n ih =>
          intro lo w hw
          let q : Int := lo + (n : Int)
          let w' : FinSupp G := {
            fn := fun i => if i = q then 0 else w.fn i
            lo := w.lo, hi := w.hi
            zero_outside := fun i hi => by
              by_cases h : i = q
              · simp [h]
              · simp [h, w.zero_outside i hi]
          }
          have heq : ∀ i, w.fn i = (w' + FinSupp.single q (w.fn q)).fn i := by
            intro i; simp only [FinSupp.add_fn, FinSupp.single_fn, w']
            by_cases h : i = q
            · subst h; simp
            · simp [h]
          have hDw : D w = D (w' + FinSupp.single q (w.fn q)) := by
            simp only [D]
            have h1 := Pcirc_congr φ (x := w + FinSupp.single p a)
                         (y := w' + FinSupp.single q (w.fn q) + FinSupp.single p a)
                         (fun i => by simp [heq i])
            have h2 := Pcirc_congr φ (x := w) (y := w' + FinSupp.single q (w.fn q)) heq
            rw [h1, h2]
          rw [hDw, hD_step]
          apply ih lo w'
          intro i hi
          simp only [w']
          by_cases h : i = q
          · simp [h]
          · simp only [h, ite_false]; exact hw i (by omega)
      by_cases hle : z.lo ≤ z.hi
      · rw [← hD_zero]
        exact hD_peel ((z.hi - z.lo).toNat + 1) z.lo z (fun i hi => z.zero_outside i (by omega))
      · rw [← hD_zero]
        exact hD_peel 0 z.lo z (fun i _ => z.zero_outside i (by omega))
    -- Step 3: Single-site additivity implies full additivity by peeling y!
    have hstep : ∀ (x : FinSupp G) (p : Int) (a : G),
        Pcirc φ (x + FinSupp.single p a) = Pcirc φ x + Pcirc φ (FinSupp.single p a) := by
      intro x p a
      have h := hdiff_const p a x
      have h1 := congrArg (· + Pcirc φ x) h
      rw [sub_add_cancel', AbGroup.add_comm] at h1
      exact h1
    intro x y
    by_cases hle : y.lo ≤ y.hi
    · let n := (y.hi - y.lo).toNat + 1
      have hy : ∀ i, i < y.lo ∨ y.lo + (n : Int) ≤ i → y.fn i = 0 :=
        fun i hi => y.zero_outside i (by omega)
      have hxy := peel_step (f := Pcirc φ) (fun _ _ h => Pcirc_congr φ h) hstep n y.lo x y hy
      have h0y := peel_step (f := Pcirc φ) (fun _ _ h => Pcirc_congr φ h) hstep n y.lo 0 y hy
      have h0y' : Pcirc φ (0 + y) = Pcirc φ y := Pcirc_congr φ (fun i => by simp)
      rw [h0y', Pcirc_zero, AbGroup.zero_add] at h0y
      rw [hxy, ← h0y]
    · have hy0 : ∀ i, y.fn i = 0 := fun i => y.zero_outside i (by omega)
      have h1 := Pcirc_congr φ (x := x + y) (y := x) (fun i => by simp [hy0 i])
      have h2 := Pcirc_congr φ (x := y) (y := 0) hy0
      rw [h1, h2, Pcirc_zero, AbGroup.add_zero]

/-- **Theorem 1.1(b) (Additive Bulk Factorization)**:
    If `P^∘` is additive, then `P^∘(x) = L(∑ x_i)` where `L(g) := P^∘(g e_0)` is a group
    homomorphism `G → A`. -/
theorem additive_bulk_structure (φ : (Fin (W + 1) → G) → A)
    (hadd : ∀ x y : FinSupp G, Pcirc φ (x + y) = Pcirc φ x + Pcirc φ y) :
    (∀ a b : G, Pcirc φ (FinSupp.single 0 (a + b)) =
                Pcirc φ (FinSupp.single 0 a) + Pcirc φ (FinSupp.single 0 b)) ∧
    (∀ x : FinSupp G, Pcirc φ x = Pcirc φ (FinSupp.single 0 (FinSupp.totalSum x))) := by
  have hL_hom : ∀ a b : G, Pcirc φ (FinSupp.single 0 (a + b)) =
      Pcirc φ (FinSupp.single 0 a) + Pcirc φ (FinSupp.single 0 b) := by
    intro a b
    have heq : ∀ i, (FinSupp.single 0 (a + b)).fn i =
                    (FinSupp.single 0 a + FinSupp.single 0 b).fn i := by
      intro i; simp only [FinSupp.add_fn, FinSupp.single_fn]
      by_cases h : i = 0 <;> simp [h]
    rw [Pcirc_congr φ heq, hadd]
  have hL_zero : Pcirc φ (FinSupp.single 0 (0 : G)) = 0 := by
    rw [Pcirc_congr φ (y := 0) (fun i => by simp [FinSupp.single_fn]), Pcirc_zero]
  have hL_listSum : ∀ l : List G,
      listSum (l.map (fun g => Pcirc φ (FinSupp.single 0 g))) =
      Pcirc φ (FinSupp.single 0 (listSum l)) := by
    intro l
    induction l with
    | nil => simp [hL_zero]
    | cons g gs ih => simp [ih, hL_hom]
  refine ⟨hL_hom, ?_⟩
  intro x
  have hstep : ∀ (w : FinSupp G) (p : Int) (a : G),
      Pcirc φ (w + FinSupp.single p a) = Pcirc φ w + Pcirc φ (FinSupp.single p a) :=
    fun w p a => hadd w (FinSupp.single p a)
  by_cases hle : x.lo ≤ x.hi
  · let n := (x.hi - x.lo).toNat + 1
    have hx : ∀ i, i < x.lo ∨ x.lo + (n : Int) ≤ i → x.fn i = 0 :=
      fun i hi => x.zero_outside i (by omega)
    have h0x := peel_step (f := Pcirc φ) (fun _ _ h => Pcirc_congr φ h) hstep n x.lo 0 x hx
    rw [Pcirc_congr φ (y := x) (fun i => by simp), Pcirc_zero, AbGroup.zero_add] at h0x
    rw [h0x]
    have hshift_single : ∀ p : Int, ∀ g : G,
        Pcirc φ (FinSupp.single p g) = Pcirc φ (FinSupp.single 0 g) := by
      intro p g
      rw [← Pcirc_shift φ p (FinSupp.single 0 g)]
      apply Pcirc_congr; intro i; simp only [FinSupp.shift_fn, FinSupp.single_fn]
      have : (i = p) ↔ (i - p = 0) := by omega
      simp [this]
    have h1 : listSum ((List.range n).map (fun (k : Nat) => Pcirc φ (FinSupp.single (x.lo + (k : Int)) (x.fn (x.lo + (k : Int)))))) =
              listSum (((List.range n).map (fun (k : Nat) => x.fn (x.lo + (k : Int)))).map (fun g => Pcirc φ (FinSupp.single 0 g))) := by
      rw [List.map_map]
      apply listSum_map_congr
      intro (k : Nat) _
      exact hshift_single _ _
    rw [h1, hL_listSum]
    congr 1
    unfold FinSupp.totalSum rangeZ
    simp only [hle, dite_true, List.map_map]
    rfl
  · have hx0 : ∀ i, x.fn i = 0 := fun i => x.zero_outside i (by omega)
    have hts : FinSupp.totalSum x = 0 := by
      unfold FinSupp.totalSum rangeZ; simp [hle]
    rw [Pcirc_congr φ (y := 0) hx0, Pcirc_zero, hts, hL_zero]

end BulkProperties

/-! ### Corollary 1.2: Complete Subword Nonadditivity Classification -/

section SubwordClassification
variable {G : Type u} {A : Type v} [AbGroup G] [DecidableEq G] [AbGroup A]

/-- Word indicator table `φ_{u, α}(w) := α` if `w = u`, else `0`. -/
def wordTable {W : Nat} (u : Fin (W + 1) → G) (α : A) (w : Fin (W + 1) → G) : A :=
  if w = u then α else 0

/-- Sequence matching `u` on `[0, W]` and `0` elsewhere. -/
def wordSeq {W : Nat} (u : Fin (W + 1) → G) : FinSupp G where
  fn := fun i =>
    if h : 0 ≤ i ∧ i ≤ (W : Int) then
      u ⟨i.toNat, by omega⟩
    else 0
  lo := 0
  hi := (W : Int)
  zero_outside := by
    intro i hi
    have hnot : ¬ (0 ≤ i ∧ i ≤ (W : Int)) := by omega
    simp [hnot]

omit [DecidableEq G] in
theorem window_wordSeq_zero {W : Nat} (u : Fin (W + 1) → G) :
    window W (wordSeq u).fn 0 = u := by
  funext t
  simp only [window, wordSeq]
  have ht : t.val ≤ W := Nat.le_of_lt_succ t.isLt
  have hin : (0 : Int) ≤ 0 + (t.val : Int) ∧ 0 + (t.val : Int) ≤ (W : Int) := by omega
  simp only [hin, and_self, dite_true]
  congr 1
  apply Fin.ext
  simp only [Int.zero_add, Int.toNat_natCast]

/-- **Corollary 1.2 (Length `w = W + 1 ≥ 2`)**:
    For ANY nontrivial abelian group `G` (`∃ a ≠ 0`), ANY word `u` of length `≥ 2`
    (including all-zero words!), and ANY `α ≠ 0`, `wordTable u α` has **nonadditive bulk**. -/
theorem word_nonadditive_len_ge_two {W : Nat} (hW : 1 ≤ W)
    (u : Fin (W + 1) → G) {α : A} (hα : α ≠ 0) {a : G} (ha : a ≠ 0) :
    ¬ (∀ x y : FinSupp G, Pcirc (wordTable u α) (x + y) =
                          Pcirc (wordTable u α) x + Pcirc (wordTable u α) y) := by
  intro hadd
  have hsd := (bulk_additive_iff_witness (wordTable u α)).mp hadd
    (W : Int) (by omega) (by omega) a a (wordSeq u)
    (fun i hi => (wordSeq u).zero_outside i (by change i < 0 ∨ (W : Int) < i; omega))
  -- Evaluate secondDiff at j = W: ONLY window i = 0 contains both 0 and W!
  have heval : secondDiff (Pcirc (wordTable u α))
      (FinSupp.single 0 a) (FinSupp.single (W : Int) a) (wordSeq u) = α := by
    let z := wordSeq u
    let lo : Int := -(W : Int)
    let hi : Int := (W : Int)
    rw [secondDiff_Pcirc_eq_sum (wordTable u α) _ _ z lo hi
          (by change lo ≤ min (min 0 0) (W : Int) - (W : Int); omega)
          (by change max (max (W : Int) 0) (W : Int) ≤ hi; omega)]
    rw [listSum_map_single (rangeZ lo hi) _ 0 (nodup_rangeZ lo hi)
          (mem_rangeZ.mpr (by omega))]
    · -- At i = 0, only z matches u; all three perturbed corners fail to match u!
      have hz0 : window W z.fn 0 = u := window_wordSeq_zero u
      have hneq1 : window W (z + FinSupp.single 0 a).fn 0 ≠ u := by
        intro heq
        have h0 := congrFun heq ⟨0, by omega⟩
        simp only [window, FinSupp.add_fn, FinSupp.single_fn, z, wordSeq] at h0
        have : u ⟨0, by omega⟩ + a = u ⟨0, by omega⟩ := by
          simpa using h0
        have ha0 : a = 0 := by
          apply add_left_cancel' (a := u ⟨0, by omega⟩)
          rw [this, AbGroup.add_zero]
        exact ha ha0
      have hneq2 : window W (z + FinSupp.single (W : Int) a).fn 0 ≠ u := by
        intro heq
        have hW' := congrFun heq ⟨W, by omega⟩
        simp only [window, FinSupp.add_fn, FinSupp.single_fn, z, wordSeq] at hW'
        have h0W : (0 : Int) + (W : Int) = (W : Int) := by omega
        have hin : (0 : Int) ≤ (W : Int) ∧ (W : Int) ≤ (W : Int) := by omega
        simp only [h0W, hin, and_self, dite_true, ite_true] at hW'
        have ha0 : a = 0 := by
          apply add_left_cancel' (a := u ⟨W, by omega⟩)
          simpa using hW'
        exact ha ha0
      have hneq12 : window W (z + FinSupp.single 0 a + FinSupp.single (W : Int) a).fn 0 ≠ u := by
        intro heq
        have h0 := congrFun heq ⟨0, by omega⟩
        simp only [window, FinSupp.add_fn, FinSupp.single_fn, z, wordSeq] at h0
        have h0W : (0 : Int) + (0 : Nat) ≠ (W : Int) := by omega
        simp only [h0W, ite_false, AbGroup.add_zero] at h0
        have ha0 : a = 0 := by
          apply add_left_cancel' (a := u ⟨0, by omega⟩)
          simpa using h0
        exact ha ha0
      simp only [centeredTable, wordTable, hz0, hneq1, hneq2, hneq12, ite_true, ite_false]
      let C : A := if (fun _ : Fin (W + 1) => (0 : G)) = u then α else 0
      change (0 - C) - (0 - C) - (0 - C) + (α - C) = α
      calc
        (0 - C) - (0 - C) - (0 - C) + (α - C)
            = 0 - (0 - C) + (α - C) := by rw [sub_self']
        _ = C + (α - C) := by rw [zero_sub', neg_sub', sub_zero']
        _ = α := by rw [AbGroup.add_comm, sub_add_cancel']
    · intro i _ hi0
      apply window_secondDiff_eq_zero_of_outside
      by_cases h1 : i ≤ 0 ∧ 0 ≤ i + (W : Int)
      · right; omega
      · left; exact h1
  rw [heval] at hsd
  exact hα hsd

/-- **Corollary 1.2 (Length `w = 1`, alphabet size `|G| ≥ 3`)**:
    Whenever there exist `a, b ∈ G` with `a ≠ 0`, `b ≠ 0`, and `a + b ≠ 0`,
    every single-digit indicator `wordTable u α` (`α ≠ 0`) has **nonadditive bulk**. -/
theorem word_nonadditive_len_one_ge_three
    (u : Fin 1 → G) {α : A} (hα : α ≠ 0) {a b : G} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    ¬ (∀ x y : FinSupp G, Pcirc (wordTable u α) (x + y) =
                          Pcirc (wordTable u α) x + Pcirc (wordTable u α) y) := by
  intro hadd
  have hsd := (bulk_additive_iff_witness (wordTable u α)).mp hadd
    0 (by omega) (by omega) a b (wordSeq u)
    (fun i hi => (wordSeq u).zero_outside i (by change i < 0 ∨ ((0 : Nat) : Int) < i; omega))
  have heval : secondDiff (Pcirc (wordTable u α))
      (FinSupp.single 0 a) (FinSupp.single 0 b) (wordSeq u) = α := by
    let z := wordSeq u
    rw [secondDiff_Pcirc_eq_sum (wordTable u α) _ _ z 0 0
          (by change (0 : Int) ≤ min (min 0 0) 0 - (0 : Nat); omega)
          (by change max (max (0 : Nat) 0) 0 ≤ (0 : Int); omega)]
    have hr : rangeZ 0 0 = [0] := by unfold rangeZ; simp
    rw [hr, List.map_singleton, listSum_cons, listSum_nil, AbGroup.add_zero]
    have hz0 : window 0 z.fn 0 = u := window_wordSeq_zero u
    have hneq1 : window 0 (z + FinSupp.single 0 a).fn 0 ≠ u := by
      intro heq
      have h0 := congrFun heq ⟨0, by omega⟩
      simp only [window, FinSupp.add_fn, FinSupp.single_fn, z, wordSeq] at h0
      exact ha (add_left_cancel' (a := u ⟨0, by omega⟩) (by simpa using h0))
    have hneq2 : window 0 (z + FinSupp.single 0 b).fn 0 ≠ u := by
      intro heq
      have h0 := congrFun heq ⟨0, by omega⟩
      simp only [window, FinSupp.add_fn, FinSupp.single_fn, z, wordSeq] at h0
      exact hb (add_left_cancel' (a := u ⟨0, by omega⟩) (by simpa using h0))
    have hneq12 : window 0 (z + FinSupp.single 0 a + FinSupp.single 0 b).fn 0 ≠ u := by
      intro heq
      have h0 := congrFun heq ⟨0, by omega⟩
      simp only [window, FinSupp.add_fn, FinSupp.single_fn, z, wordSeq] at h0
      have h0' : u ⟨0, by omega⟩ + (a + b) = u ⟨0, by omega⟩ + 0 := by
        rw [← AbGroup.add_assoc, AbGroup.add_zero]
        simpa using h0
      exact hab (add_left_cancel' h0')
    simp only [centeredTable, wordTable, hz0, hneq1, hneq2, hneq12, ite_true, ite_false]
    let C : A := if (fun _ : Fin 1 => (0 : G)) = u then α else 0
    change (0 - C) - (0 - C) - (0 - C) + (α - C) = α
    calc
      (0 - C) - (0 - C) - (0 - C) + (α - C)
          = 0 - (0 - C) + (α - C) := by rw [sub_self']
      _ = C + (α - C) := by rw [zero_sub', neg_sub', sub_zero']
      _ = α := by rw [AbGroup.add_comm, sub_add_cancel']
  rw [heval] at hsd
  exact hα hsd

/-- Additive group instance for `F_2` (`Bool` under `xor`). -/
instance : AbGroup Bool where
  zero := false
  add := xor
  neg := id
  sub := xor
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  neg_add_cancel := fun a => by cases a <;> rfl
  sub_eq_add_neg := fun _ _ => rfl

/-- **Corollary 1.2 (Exact Binary Single-Bit Resonance)**:
    Over `F_2` (`Bool`), the single-digit word table `wordTable u α` (`W = 0`) is additive
    **if and only if** `α + α = 0` (corresponding to `α ∈ {0, 1/2} mod 1`). -/
theorem word_binary_len_one_additive_iff (u : Fin 1 → Bool) (α : A) :
    (∀ x y : FinSupp Bool, Pcirc (wordTable u α) (x + y) =
                           Pcirc (wordTable u α) x + Pcirc (wordTable u α) y) ↔
    α + α = 0 := by
  rw [bulk_additive_iff_witness]
  constructor
  · intro h
    have hsd := h 0 (by omega) (by omega) true true (wordSeq u)
      (fun i hi => (wordSeq u).zero_outside i (by change i < 0 ∨ ((0 : Nat) : Int) < i; omega))
    have heval : secondDiff (Pcirc (wordTable u α))
        (FinSupp.single 0 true) (FinSupp.single 0 true) (wordSeq u) = α + α := by
      let z := wordSeq u
      rw [secondDiff_Pcirc_eq_sum (wordTable u α) _ _ z 0 0
            (by change (0 : Int) ≤ min (min 0 0) 0 - (0 : Nat); omega)
            (by change max (max (0 : Nat) 0) 0 ≤ (0 : Int); omega)]
      have hr : rangeZ 0 0 = [0] := by unfold rangeZ; simp
      rw [hr, List.map_singleton, listSum_cons, listSum_nil, AbGroup.add_zero]
      have hz0 : window 0 z.fn 0 = u := window_wordSeq_zero u
      have hb_add : ∀ x y : Bool, x + y = xor x y := fun _ _ => rfl
      have hneq1 : window 0 (z + FinSupp.single 0 true).fn 0 ≠ u := by
        intro heq
        have h0 := congrFun heq ⟨0, by omega⟩
        simp only [window, FinSupp.add_fn, FinSupp.single_fn, z, wordSeq] at h0
        have h1 : xor (u ⟨0, by omega⟩) true = u ⟨0, by omega⟩ := by
          rw [← hb_add]; simpa using h0
        cases hval : u ⟨0, by omega⟩ <;> simp at h1
      have heq12 : window 0 (z + FinSupp.single 0 true + FinSupp.single 0 true).fn 0 = u := by
        funext t
        have ht : t = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst ht
        simp only [window, FinSupp.add_fn, FinSupp.single_fn, z, wordSeq]
        have h00 : (0 : Int) + ((0 : Nat) : Int) = 0 := rfl
        have hin : (0 : Int) ≤ 0 ∧ (0 : Int) ≤ ((0 : Nat) : Int) := by omega
        simp only [h00, hin, and_self, dite_true, ite_true, hb_add]
        have hidx : (⟨(0 : Int).toNat, by omega⟩ : Fin 1) = ⟨0, by omega⟩ := by decide
        rw [hidx]
        cases u ⟨0, by omega⟩ <;> rfl
      simp only [centeredTable, wordTable, hz0, hneq1, heq12, ite_true, ite_false]
      let C : A := if (fun _ : Fin 1 => false) = u then α else 0
      change (α - C) - (0 - C) - (0 - C) + (α - C) = α + α
      calc
        (α - C) - (0 - C) - (0 - C) + (α - C)
            = (α - C + C) + C + (α - C) := by
              rw [zero_sub', AbGroup.sub_eq_add_neg (α - C) (-C), neg_neg',
                  AbGroup.sub_eq_add_neg _ (-C), neg_neg']
        _ = α + (C + (α - C)) := by rw [sub_add_cancel', AbGroup.add_assoc]
        _ = α + α := by rw [AbGroup.add_comm C (α - C), sub_add_cancel']
    rw [heval] at hsd
    exact hsd
  · intro h2α j hj0 hjW a b z _
    have hj : j = 0 := by omega
    subst hj
    rw [secondDiff_Pcirc_eq_sum (wordTable u α) _ _ z (min z.lo 0) (max z.hi 0)
          (by change min z.lo 0 ≤ min (min z.lo 0) 0 - (0 : Nat); omega)
          (by change max (max z.hi 0) 0 ≤ max z.hi 0; omega)]
    rw [listSum_map_single _ _ 0 (nodup_rangeZ _ _) (mem_rangeZ.mpr (by omega))]
    · -- Only 2×2×2×2 = 16 Boolean cases on (u 0, z.fn 0, a, b)!
      have hw : ∀ (w : Fin 1 → Bool), (w = u) ↔ (w ⟨0, by omega⟩ = u ⟨0, by omega⟩) := by
        intro w
        constructor
        · intro h; rw [h]
        · intro h; funext t; have ht : t = ⟨0, by omega⟩ := Fin.ext (by omega); subst ht; exact h
      simp only [centeredTable, wordTable, hw, window, FinSupp.add_fn, FinSupp.single_fn]
      have hneg : -α = α := by
        apply add_left_cancel' (a := α)
        rw [add_neg_cancel', h2α]
      have hb_add : ∀ x y : Bool, x + y = xor x y := fun _ _ => rfl
      have hb_zero : (0 : Bool) = false := rfl
      have h00 : (0 : Int) + ((0 : Nat) : Int) = 0 := rfl
      simp only [h00, ite_true, hb_add, hb_zero]
      cases hu : u ⟨0, by omega⟩ <;> cases hz : z.fn 0 <;> cases a <;> cases b <;>
        simp [AbGroup.sub_eq_add_neg, hneg, h2α]
    · intro i _ hi0
      apply window_secondDiff_eq_zero_of_outside
      left; omega

end SubwordClassification

/-! ### Coboundary Identity `K_01(x) - K_10(x) = x_{N-1} - x_0` (Section 8, item 2) -/

def bitInt (b : Bool) : Int := if b then 1 else 0

def count01 : Nat → (Nat → Bool) → Int
  | 0, _ => 0
  | n + 1, x => count01 n x + if (!x n && x (n + 1)) then 1 else 0

def count10 : Nat → (Nat → Bool) → Int
  | 0, _ => 0
  | n + 1, x => count10 n x + if (x n && !x (n + 1)) then 1 else 0

/-- Exact telescoping coboundary identity: for all `m ≥ 0` (string length `N = m + 1`)
    and every binary sequence `x`, `K_01(x) - K_10(x) = x_m - x_0`. -/
theorem coboundary_K01_K10 (m : Nat) (x : Nat → Bool) :
    count01 m x - count10 m x = bitInt (x m) - bitInt (x 0) := by
  induction m with
  | zero => simp [count01, count10]
  | succ k ih =>
    simp only [count01, count10]
    cases hx1 : x k <;> cases hx2 : x (k + 1) <;>
      (simp [bitInt, hx1] at ih ⊢; omega)

end DigitalPrimes
