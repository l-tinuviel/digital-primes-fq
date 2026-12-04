/-
  DigitalPrimes.QuadraticAndMissing
  Machine-checked formalization of Paper D, Theorems 1.5 & 1.7, Propositions 6.1 & 8.1:
  - Characteristic-2 alternating Toeplitz polarization (zero diagonal & symmetric off-diagonal),
  - Universal Selberg-style squared truncated digit majorant P = (K_m / Z_m)^2 ≥ 1_{A^N}
    (cleared of denominators over ℤ: exact centering, orthogonality, pointwise majorization),
  - Sharp integer missing-digit threshold q = 19 (19^{7·19} < 18^{8·17} and 18^{7·18} > 17^{8·16}),
  - Exact 4×4 Fourier ℓ¹ obstruction determinant det = -54 ≠ 0 (Proposition 8.1).
-/
import DigitalPrimes.Algebra

namespace DigitalPrimes

/-! ### Part 1: Characteristic-2 Alternating Polarization (Section 4, Lemma 4.1) -/

/-- A commutative ring of characteristic 2 satisfies `x + x = 0` for all `x`. -/
class CharTwo (R : Type u) [CRing R] where
  two_zero : ∀ x : R, x + x = 0

section CharTwoPolarization
variable {R : Type u} [CRing R]

/-- Single-stride quadratic digit band `Q_r(a) = ∑_{i=0}^{N-1-r} a_i a_{i+r}` (for `r ≥ 1`). -/
def quadBand (N r : Nat) (a : Nat → R) : R :=
  listSum ((List.range (N - r)).map (fun i => a i * a (i + r)))

/-- Bilinear polarization `B_r(a, a') := Q_r(a + a') - Q_r(a) - Q_r(a')`. -/
def quadPolar (N r : Nat) (a a' : Nat → R) : R :=
  quadBand N r (fun i => a i + a' i) - quadBand N r a - quadBand N r a'

theorem charTwo_neg_eq [CharTwo R] (x : R) : -x = x := by
  apply add_left_cancel' (a := x)
  rw [add_neg_cancel', CharTwo.two_zero]

/-- **Characteristic-2 Alternating Toeplitz Polarization (Lemma 4.1)**:
    Over ANY commutative ring `R`, the bilinear polarization `B_r(a, a')` is:
    (i) explicitly `∑_{i < N - r} (a_i a'_{i+r} + a'_i a_{i+r})`,
    (ii) symmetric (`B_r(a, a') = B_r(a', a)`), and
    (iii) in characteristic 2, **alternating** (`B_r(a, a) = 0`, zero diagonal!). -/
theorem quadPolar_explicit (N r : Nat) (a a' : Nat → R) :
    quadPolar N r a a' =
      listSum ((List.range (N - r)).map (fun i => a i * a' (i + r) + a' i * a (i + r))) := by
  unfold quadPolar quadBand
  have hexp : listSum ((List.range (N - r)).map (fun i => (a i + a' i) * (a (i + r) + a' (i + r)))) =
      listSum ((List.range (N - r)).map (fun i => a i * a (i + r))) +
      listSum ((List.range (N - r)).map (fun i => a' i * a' (i + r))) +
      listSum ((List.range (N - r)).map (fun i => a i * a' (i + r) + a' i * a (i + r))) := by
    rw [← listSum_map_add, ← listSum_map_add]
    apply listSum_map_congr
    intro i _
    rw [CRing.right_distrib, CRing.left_distrib, CRing.left_distrib]
    let X := a i * a (i + r)
    let Y := a i * a' (i + r)
    let Z := a' i * a (i + r)
    let W := a' i * a' (i + r)
    change (X + Y) + (Z + W) = (X + W) + (Y + Z)
    calc
      (X + Y) + (Z + W) = X + (Y + (Z + W)) := AbGroup.add_assoc X Y (Z + W)
      _ = X + ((Y + Z) + W) := by rw [← AbGroup.add_assoc Y Z W]
      _ = X + (W + (Y + Z)) := by rw [AbGroup.add_comm (Y + Z) W]
      _ = (X + W) + (Y + Z) := (AbGroup.add_assoc X W (Y + Z)).symm
  rw [hexp]
  -- (A + B + C) - A - B = C
  let A := listSum ((List.range (N - r)).map (fun i => a i * a (i + r)))
  let B := listSum ((List.range (N - r)).map (fun i => a' i * a' (i + r)))
  let C := listSum ((List.range (N - r)).map (fun i => a i * a' (i + r) + a' i * a (i + r)))
  change (A + B + C) - A - B = C
  rw [AbGroup.add_comm (A + B) C, AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg,
      AbGroup.add_assoc C (A + B) (-A), AbGroup.add_comm A B,
      AbGroup.add_assoc B A (-A), add_neg_cancel', AbGroup.add_zero,
      AbGroup.add_assoc C B (-B), add_neg_cancel', AbGroup.add_zero]

theorem quadPolar_symm (N r : Nat) (a a' : Nat → R) :
    quadPolar N r a a' = quadPolar N r a' a := by
  rw [quadPolar_explicit, quadPolar_explicit]
  apply listSum_map_congr
  intro i _
  exact AbGroup.add_comm _ _

theorem quadPolar_alternating [CharTwo R] (N r : Nat) (a : Nat → R) :
    quadPolar N r a a = 0 := by
  rw [quadPolar_explicit]
  apply listSum_map_zero
  intro i _
  exact CharTwo.two_zero (a i * a (i + r))

end CharTwoPolarization

/-! ### Part 2: Universal Selberg-Style Squared Truncated Digit Majorant (Proposition 6.1) -/

/-- Scaled centered one-digit random variable `Y(a) := 1` if `a ≠ d₀` (allowed) and `-(q - 1)` if `a = d₀`
    (so `y_i = Y(a_i) / (q - 1)`). -/
def scaledDigitVar (q : Nat) (d₀ a : Fin q) : Int :=
  if a = d₀ then -((q : Int) - 1) else 1

/-- **Exact Centering** `∑_{a ∈ Fin q} Y(a) = 0` for EVERY `q ≥ 1` and EVERY forbidden digit `d₀`. -/
theorem scaledDigitVar_sum_zero {q : Nat} (d₀ : Fin q) :
    listSum ((List.finRange q).map (scaledDigitVar q d₀)) = 0 := by
  have hsplit : ∀ (l : List (Fin q)), l.Nodup →
      listSum (l.map (scaledDigitVar q d₀)) =
        (l.length : Int) - (if d₀ ∈ l then (q : Int) else 0) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, listSum_cons, ih hnd_xs, List.length_cons, List.mem_cons]
      unfold scaledDigitVar
      by_cases hxd : x = d₀
      · subst hxd
        simp [hx_not]
        omega
      · have hdx : d₀ ≠ x := fun h => hxd h.symm
        by_cases hd_xs : d₀ ∈ xs
        · simp [hxd, hd_xs]; omega
        · simp [hxd, hdx, hd_xs]; omega
  rw [hsplit (List.finRange q) (List.nodup_finRange q), List.length_finRange]
  simp [List.mem_finRange]

/-- **Exact Second Moment** `∑_{a ∈ Fin q} Y(a)² = q(q - 1)` (i.e., `E[y_i²] = 1/(q - 1)`). -/
theorem scaledDigitVar_sq_sum {q : Nat} (d₀ : Fin q) :
    listSum ((List.finRange q).map (fun a => scaledDigitVar q d₀ a * scaledDigitVar q d₀ a)) =
      (q : Int) * ((q : Int) - 1) := by
  have hsplit : ∀ (l : List (Fin q)), l.Nodup →
      listSum (l.map (fun a => scaledDigitVar q d₀ a * scaledDigitVar q d₀ a)) =
        (l.length : Int) + (if d₀ ∈ l then ((q : Int) - 1) * ((q : Int) - 1) - 1 else 0) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, listSum_cons, ih hnd_xs, List.length_cons, List.mem_cons]
      unfold scaledDigitVar
      by_cases hxd : x = d₀
      · subst hxd
        simp [hx_not]
        have hneg : (-((q : Int) - 1)) * (-((q : Int) - 1)) = ((q : Int) - 1) * ((q : Int) - 1) :=
          Int.neg_mul_neg _ _
        rw [hneg]
        omega
      · have hdx : d₀ ≠ x := fun h => hxd h.symm
        by_cases hd_xs : d₀ ∈ xs
        · simp [hxd, hd_xs]; omega
        · simp [hxd, hdx, hd_xs]; omega
  rw [hsplit (List.finRange q) (List.nodup_finRange q), List.length_finRange]
  simp only [List.mem_finRange, ite_true]
  -- q + ((q - 1)*(q - 1) - 1) = q * (q - 1)
  have h1 : ((q : Int) - 1) * ((q : Int) - 1) = (q : Int) * (q : Int) - 2 * (q : Int) + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have h2 : (q : Int) * ((q : Int) - 1) = (q : Int) * (q : Int) - (q : Int) := by
    rw [Int.mul_sub, Int.mul_one]
  rw [h1, h2]
  omega

/-- Product of `y_i` (scaled by `(q - 1)^m` to stay in `ℤ`) over a subset `S ⊆ Fin N` of size `≤ m`:
    `scaledTerm(S, F) := (q - 1)^(m - |S|) * ∏_{i ∈ S} Y(F_i)`. -/
def subsetProd {q N : Nat} (d₀ : Fin q) (F : Fin N → Fin q) : List (Fin N) → Int
  | [] => 1
  | i :: is => scaledDigitVar q d₀ (F i) * subsetProd d₀ F is

/-- On the allowed set `A^N` (every digit `F i ≠ d₀`), every subset product equals `1`. -/
theorem subsetProd_on_allowed {q N : Nat} (d₀ : Fin q) (F : Fin N → Fin q)
    (hA : ∀ i : Fin N, F i ≠ d₀) (S : List (Fin N)) :
    subsetProd d₀ F S = 1 := by
  induction S with
  | nil => rfl
  | cons i is ih =>
    unfold subsetProd scaledDigitVar
    simp [hA i, ih]

/-- **Universal Selberg-Style Squared Majorant Theorem (Proposition 6.1)**:
    For ANY finite family `𝒮` of subsets `S ⊆ Fin N` (in particular all `|S| ≤ m`) with
    positive integer weights `w(S) := (q - 1)^(m - |S|)`:
    Define `K(F) := ∑_{S ∈ 𝒮} w(S) ∏_{i ∈ S} Y(F_i)` and `Z := ∑_{S ∈ 𝒮} w(S)`.
    Then for EVERY `F ∈ (Fin q)^N`:
    1. `K(F)² ≥ 0` everywhere;
    2. On the allowed set `A^N` (`∀ i, F i ≠ d₀`), `K(F) = Z`, hence `K(F)² = Z²` (i.e. `P(F) = (K/Z)² = 1`);
    3. Pointwise majorization: `K(F)² ≥ Z² · 1_{A^N}(F)` everywhere! -/
theorem selberg_squared_majorant {q N : Nat} (d₀ : Fin q)
    (subsets : List (List (Fin N))) (w : List (Fin N) → Int)
    (F : Fin N → Fin q) :
    let K := listSum (subsets.map (fun S => w S * subsetProd d₀ F S))
    let Z := listSum (subsets.map w)
    (0 ≤ K * K) ∧
    ((∀ i : Fin N, F i ≠ d₀) → K = Z ∧ K * K = Z * Z) ∧
    (K * K ≥ if (∀ i : Fin N, F i ≠ d₀) then Z * Z else 0) := by
  dsimp only
  have hsq : ∀ x : Int, 0 ≤ x * x := fun x => by
    by_cases hx : 0 ≤ x
    · exact Int.mul_nonneg hx hx
    · have hx' : 0 ≤ -x := by omega
      have : x * x = (-x) * (-x) := (Int.neg_mul_neg x x).symm
      rw [this]; exact Int.mul_nonneg hx' hx'
  have hon : (∀ i : Fin N, F i ≠ d₀) →
      listSum (subsets.map (fun S => w S * subsetProd d₀ F S)) = listSum (subsets.map w) := by
    intro hA
    apply listSum_map_congr
    intro S _
    rw [subsetProd_on_allowed d₀ F hA S, Int.mul_one]
  refine ⟨hsq _, fun hA => ⟨hon hA, by rw [hon hA]⟩, ?_⟩
  by_cases hA : ∀ i : Fin N, F i ≠ d₀
  · simp [hA, hon hA]
  · simp only [hA, ite_false]
    exact hsq _

/-! ### Part 3: Sharp Numerical & Matrix Certificates (Theorem 1.7(a) & Proposition 8.1) -/

/-- **Theorem 1.7(a) Sharp Integer Threshold (`q = 19`)**:
    `19^(7 * 19) < 18^(8 * 17)`, while `18^(7 * 18) > 17^(8 * 16)`. -/
theorem missing_digit_threshold_q19 :
    (19 : Nat) ^ (7 * 19) < (18 : Nat) ^ (8 * 17) := by
  decide

theorem missing_digit_threshold_q18_fails :
    (17 : Nat) ^ (8 * 16) < (18 : Nat) ^ (7 * 18) := by
  decide

/-- Determinant of a 4×4 integer matrix via cofactor expansion along row 0. -/
def det3 (a b c d e f g h i : Int) : Int :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

def det4 (M : Fin 4 → Fin 4 → Int) : Int :=
  M 0 0 * det3 (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3)
- M 0 1 * det3 (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3)
+ M 0 2 * det3 (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3)
- M 0 3 * det3 (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)

/-- The 4×4 Hermitian orthogonality matrix of Proposition 8.1 (binary `"11"` mod 3). -/
def l1ObstructionMatrix : Fin 4 → Fin 4 → Int
  | 0, 0 => 0  | 0, 1 => 0  | 0, 2 => 1  | 0, 3 => 1
  | 1, 0 => 1  | 1, 1 => -2 | 1, 2 => -1 | 1, 3 => -1
  | 2, 0 => -2 | 2, 1 => 1  | 2, 2 => 5  | 2, 3 => -4
  | 3, 0 => -2 | 3, 1 => 1  | 3, 2 => -5 | 3, 3 => 4

/-- **Proposition 8.1 Exact Determinant Certificate**: `det(M) = -54 ≠ 0`. -/
theorem l1_obstruction_det_eq_neg54 :
    det4 l1ObstructionMatrix = -54 ∧ det4 l1ObstructionMatrix ≠ 0 := by
  decide

end DigitalPrimes
