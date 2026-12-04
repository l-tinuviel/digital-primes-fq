/-
  DigitalPrimes.FourCorner
  Machine-checked formalization of Paper D, Proposition 3.4 & Equation (3.9):
  Four-Corner Two-Sided Low-Degree Differencing, exact high-block truncation,
  and complete cancellation of arbitrary affine additive twists over ANY commutative ring R.
-/
import DigitalPrimes.Algebra

namespace DigitalPrimes

/-- Formal univariate polynomial over a commutative ring `R`, represented by its coefficient
    function `ℕ → R` (standard Cauchy convolution multiplication). -/
def polyAdd {R : Type u} [CRing R] (f g : Nat → R) : Nat → R :=
  fun n => f n + g n

def polySub {R : Type u} [CRing R] (f g : Nat → R) : Nat → R :=
  fun n => f n - g n

def polyMul {R : Type u} [CRing R] (f g : Nat → R) : Nat → R :=
  fun n => listSum ((List.range (n + 1)).map (fun i => f i * g (n - i)))

section PolyLaws
variable {R : Type u} [CRing R]

theorem polyMul_add_left (f₁ f₂ g : Nat → R) (n : Nat) :
    polyMul (polyAdd f₁ f₂) g n = polyMul f₁ g n + polyMul f₂ g n := by
  unfold polyMul polyAdd
  rw [← listSum_map_add]
  apply listSum_map_congr
  intro i _
  exact CRing.right_distrib (f₁ i) (f₂ i) (g (n - i))

theorem polyMul_add_right (f g₁ g₂ : Nat → R) (n : Nat) :
    polyMul f (polyAdd g₁ g₂) n = polyMul f g₁ n + polyMul f g₂ n := by
  unfold polyMul polyAdd
  rw [← listSum_map_add]
  apply listSum_map_congr
  intro i _
  exact CRing.left_distrib (f i) (g₁ (n - i)) (g₂ (n - i))

/-- Exact polynomial degree-support bound: if `f` is supported on `< L₁` and `g` on `< L₂`,
    then `polyMul f g` vanishes at every coefficient `n ≥ L₁ + L₂ - 1` (equivalently `L₁ + L₂ ≤ n + 1`). -/
theorem polyMul_eq_zero_of_support {f g : Nat → R} {L₁ L₂ : Nat}
    (hf : ∀ i, L₁ ≤ i → f i = 0)
    (hg : ∀ j, L₂ ≤ j → g j = 0)
    {n : Nat} (hn : L₁ + L₂ ≤ n + 1) :
    polyMul f g n = 0 := by
  unfold polyMul
  apply listSum_map_zero
  intro i _
  by_cases hi : L₁ ≤ i
  · rw [hf i hi, zero_mul']
  · have hj : L₂ ≤ n - i := by omega
    rw [hg (n - i) hj, mul_zero']

/-- **Four-Corner Bilinear Product Identity** (coefficient-wise exact over every commutative ring `R`):
    `(a + u)(b + v) - (a + u)b - a(b + v) + ab = uv`. -/
theorem fourCorner_product_identity (a u b v : Nat → R) (n : Nat) :
    polyMul (polyAdd a u) (polyAdd b v) n
    - polyMul (polyAdd a u) b n
    - polyMul a (polyAdd b v) n
    + polyMul a b n
    = polyMul u v n := by
  rw [polyMul_add_left, polyMul_add_right, polyMul_add_right, polyMul_add_left]
  exact ab_four_corner_cancel _ _ _ _

/-- **Equation (3.9) Exact High-Block Truncation**:
    If `u` and `v` have degree `< L` (i.e. `u_i = v_i = 0` for `i ≥ L`), then at EVERY
    high-block coefficient `n ≥ 2L - 1` (i.e. `2L ≤ n + 1`), the quadratic cross-term `uv`
    vanishes identically, so the four corner products satisfy:
    - `(a + u)b = ab + ub`,
    - `a(b + v) = ab + av`,
    - `(a + u)(b + v) = ab + ub + av` (with zero `uv` interference!). -/
theorem fourCorner_highBlock_truncation (a u b v : Nat → R) {L : Nat}
    (hu : ∀ i, L ≤ i → u i = 0)
    (hv : ∀ j, L ≤ j → v j = 0)
    {n : Nat} (hn : 2 * L ≤ n + 1) :
    polyMul (polyAdd a u) (polyAdd b v) n
    = polyMul a b n + polyMul u b n + polyMul a v n := by
  have huv : polyMul u v n = 0 := polyMul_eq_zero_of_support hu hv (by omega)
  rw [polyMul_add_left, polyMul_add_right, polyMul_add_right, huv, AbGroup.add_zero]
  rw [AbGroup.add_assoc, AbGroup.add_comm (polyMul a v n) (polyMul u b n), ← AbGroup.add_assoc]

/-- **Exact Affine-Additive Twist Cancellation (Proposition 3.4)**:
    Let `ℓ(F) = c + ℓ₀(F)` be ANY affine additive function into an abelian group `A`
    (with `ℓ₀` additive on polynomials). Then the alternating four-corner sum of `ℓ`
    over `(a+u)(b+v)`, `(a+u)b`, `a(b+v)`, `ab` equals `ℓ₀(uv)`, completely independent
    of `c`, `a`, and `b`!
    In particular, if `ℓ₀` depends only on high-block digits `n ≥ 2L - 1`, then the
    entire four-corner twist cancels to `0` identically! -/
theorem fourCorner_affine_twist_cancellation {A : Type v} [AbGroup A]
    (c : A) (ℓ₀ : (Nat → R) → A)
    (hadd : ∀ f g, ℓ₀ (polyAdd f g) = ℓ₀ f + ℓ₀ g)
    (a u b v : Nat → R) :
    let ℓ : (Nat → R) → A := fun f => c + ℓ₀ f
    ℓ (polyMul (polyAdd a u) (polyAdd b v))
    - ℓ (polyMul (polyAdd a u) b)
    - ℓ (polyMul a (polyAdd b v))
    + ℓ (polyMul a b)
    = ℓ₀ (polyMul u v) := by
  intro ℓ
  -- Express each corner product via `polyAdd`
  have h1 : polyMul (polyAdd a u) (polyAdd b v) =
      polyAdd (polyAdd (polyMul a b) (polyMul a v)) (polyAdd (polyMul u b) (polyMul u v)) := by
    funext n
    simp only [polyAdd]
    rw [polyMul_add_left, polyMul_add_right, polyMul_add_right]
  have h2 : polyMul (polyAdd a u) b = polyAdd (polyMul a b) (polyMul u b) := by
    funext n; exact polyMul_add_left a u b n
  have h3 : polyMul a (polyAdd b v) = polyAdd (polyMul a b) (polyMul a v) := by
    funext n; exact polyMul_add_right a b v n
  simp only [ℓ, h1, h2, h3, hadd]
  have hc1 : ∀ X Y : A, (c + X) - (c + Y) = X - Y := by
    intro X Y
    rw [AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, neg_add',
        AbGroup.add_assoc c X (-c + -Y),
        AbGroup.add_comm X (-c + -Y),
        AbGroup.add_assoc (-c) (-Y) X,
        ← AbGroup.add_assoc c (-c) (-Y + X),
        add_neg_cancel', AbGroup.zero_add, AbGroup.add_comm]
  have hc2 : ∀ X Y Z : A, X - (c + Y) + (c + Z) = X - Y + Z := by
    intro X Y Z
    rw [AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, neg_add',
        AbGroup.add_assoc X (-c + -Y) (c + Z),
        AbGroup.add_assoc (-c) (-Y) (c + Z),
        AbGroup.add_comm (-Y) (c + Z),
        AbGroup.add_assoc c Z (-Y),
        ← AbGroup.add_assoc (-c) c (Z + -Y),
        AbGroup.neg_add_cancel, AbGroup.zero_add,
        AbGroup.add_comm Z (-Y), ← AbGroup.add_assoc]
  rw [hc1, hc2]
  exact ab_four_corner_cancel _ _ _ _

/-- **Corollary (Zero High-Block Twist Residue)**:
    If `ℓ₀` depends only on digits `≥ 2L - 1` (i.e. vanishes on polynomials supported on `< 2L - 1`)
    and `u, v` have degree `< L`, then the four-corner sum of ANY affine twist `ℓ` vanishes identically. -/
theorem fourCorner_highBlock_twist_vanishes {A : Type v} [AbGroup A]
    (c : A) (ℓ₀ : (Nat → R) → A)
    (hadd : ∀ f g, ℓ₀ (polyAdd f g) = ℓ₀ f + ℓ₀ g)
    {L : Nat}
    (hhigh : ∀ f : Nat → R, (∀ n, 2 * L ≤ n + 1 → f n = 0) → ℓ₀ f = 0)
    (a u b v : Nat → R)
    (hu : ∀ i, L ≤ i → u i = 0)
    (hv : ∀ j, L ≤ j → v j = 0) :
    let ℓ : (Nat → R) → A := fun f => c + ℓ₀ f
    ℓ (polyMul (polyAdd a u) (polyAdd b v))
    - ℓ (polyMul (polyAdd a u) b)
    - ℓ (polyMul a (polyAdd b v))
    + ℓ (polyMul a b) = 0 := by
  dsimp only
  rw [fourCorner_affine_twist_cancellation c ℓ₀ hadd a u b v]
  exact hhigh (polyMul u v) (fun n hn => polyMul_eq_zero_of_support hu hv (by omega))

end PolyLaws

end DigitalPrimes
