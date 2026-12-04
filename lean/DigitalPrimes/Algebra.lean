/-
  DigitalPrimes.Algebra
  Minimal zero-dependency algebraic structures and finite sums over Lean 4 core.
-/

namespace DigitalPrimes

/-- Minimal abelian group typeclass (no external Mathlib dependency). -/
class AbGroup (A : Type u) extends Zero A, Add A, Neg A, Sub A where
  add_assoc : ∀ a b c : A, (a + b) + c = a + (b + c)
  zero_add : ∀ a : A, 0 + a = a
  add_zero : ∀ a : A, a + 0 = a
  add_comm : ∀ a b : A, a + b = b + a
  neg_add_cancel : ∀ a : A, (-a) + a = 0
  sub_eq_add_neg : ∀ a b : A, a - b = a + (-b)

/-- Minimal commutative ring typeclass. -/
class CRing (R : Type u) extends AbGroup R, One R, Mul R where
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  mul_one : ∀ a : R, a * 1 = a
  mul_comm : ∀ a b : R, a * b = b * a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c

section AbGroupLemmas
variable {A : Type u} [AbGroup A]

@[simp] theorem add_zero' (a : A) : a + 0 = a := AbGroup.add_zero a
@[simp] theorem zero_add' (a : A) : 0 + a = a := AbGroup.zero_add a
@[simp] theorem neg_add_cancel' (a : A) : (-a) + a = 0 := AbGroup.neg_add_cancel a

@[simp] theorem add_neg_cancel' (a : A) : a + (-a) = 0 := by
  rw [AbGroup.add_comm, AbGroup.neg_add_cancel]

@[simp] theorem sub_self' (a : A) : a - a = 0 := by
  rw [AbGroup.sub_eq_add_neg, add_neg_cancel']

@[simp] theorem neg_zero' : -(0 : A) = 0 := by
  have h := AbGroup.neg_add_cancel (0 : A)
  rw [AbGroup.add_zero] at h
  exact h

@[simp] theorem sub_zero' (a : A) : a - 0 = a := by
  rw [AbGroup.sub_eq_add_neg, neg_zero', AbGroup.add_zero]

@[simp] theorem zero_sub' (a : A) : 0 - a = -a := by
  rw [AbGroup.sub_eq_add_neg, AbGroup.zero_add]

theorem add_left_cancel' {a b c : A} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← AbGroup.add_assoc, ← AbGroup.add_assoc, AbGroup.neg_add_cancel,
      AbGroup.zero_add, AbGroup.zero_add] at h1
  exact h1

theorem add_right_cancel' {a b c : A} (h : a + c = b + c) : a = b := by
  apply add_left_cancel' (a := c)
  rw [AbGroup.add_comm c a, AbGroup.add_comm c b]
  exact h

@[simp] theorem neg_neg' (a : A) : -(-a) = a := by
  apply add_left_cancel' (a := -a)
  rw [add_neg_cancel', AbGroup.neg_add_cancel]

theorem neg_add' (a b : A) : -(a + b) = (-a) + (-b) := by
  apply add_left_cancel' (a := a + b)
  rw [add_neg_cancel']
  symm
  calc
    (a + b) + ((-a) + (-b)) = (a + (-a)) + (b + (-b)) := by
      rw [AbGroup.add_assoc, ← AbGroup.add_assoc b (-a), AbGroup.add_comm b (-a),
          AbGroup.add_assoc (-a) b, ← AbGroup.add_assoc]
    _ = 0 + 0 := by rw [add_neg_cancel', add_neg_cancel']
    _ = 0 := AbGroup.add_zero 0

theorem sub_add_cancel' (a b : A) : (a - b) + b = a := by
  rw [AbGroup.sub_eq_add_neg, AbGroup.add_assoc, AbGroup.neg_add_cancel, AbGroup.add_zero]

theorem add_sub_cancel_right' (a b : A) : (a + b) - b = a := by
  rw [AbGroup.sub_eq_add_neg, AbGroup.add_assoc, add_neg_cancel', AbGroup.add_zero]

theorem add_sub_cancel_left' (a b : A) : (a + b) - a = b := by
  rw [AbGroup.add_comm a b, add_sub_cancel_right']

theorem sub_eq_zero' {a b : A} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (· + b) h
    rw [sub_add_cancel', AbGroup.zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self']

theorem neg_sub' (a b : A) : -(a - b) = b - a := by
  rw [AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, neg_add', neg_neg', AbGroup.add_comm]

theorem sub_add_sub' (a b c d : A) : (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, neg_add']
  rw [AbGroup.add_assoc, ← AbGroup.add_assoc (-b) c, AbGroup.add_comm (-b) c,
      AbGroup.add_assoc c (-b), ← AbGroup.add_assoc]

theorem add_sub_assoc' (a b c : A) : a + (b - c) = (a + b) - c := by
  rw [AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, AbGroup.add_assoc]

theorem sub_sub' (a b c : A) : (a - b) - c = a - (b + c) := by
  rw [AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg,
      neg_add', AbGroup.add_assoc]

theorem add_add_add_comm' (a b c d : A) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [AbGroup.add_assoc, ← AbGroup.add_assoc b c d, AbGroup.add_comm b c,
      AbGroup.add_assoc c b d, ← AbGroup.add_assoc]

theorem ab_cancel_xyxy (x y : A) : x - y - x + y = 0 := by
  calc
    x - y - x + y = (x - x) - y + y := by
      rw [AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg,
          AbGroup.sub_eq_add_neg,
          AbGroup.add_assoc x (-y) (-x), AbGroup.add_comm (-y) (-x),
          ← AbGroup.add_assoc x (-x) (-y)]
    _ = 0 - y + y := by rw [sub_self']
    _ = 0 := by rw [zero_sub', AbGroup.neg_add_cancel]

theorem ab_four_corner_cancel (ab av ub uv : A) :
    (ab + av + (ub + uv)) - (ab + ub) - (ab + av) + ab = uv := by
  calc
    (ab + av + (ub + uv)) - (ab + ub) - (ab + av) + ab
        = ((ab + av) - (ab + av)) + ((ub + uv) - (ab + ub)) + ab := by
          rw [AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg,
              AbGroup.sub_eq_add_neg]
          congr 1
          rw [AbGroup.add_assoc (ab + av) (ub + uv) (-(ab + ub)),
              AbGroup.add_assoc (ab + av) ((ub + uv) + -(ab + ub)) (-(ab + av)),
              AbGroup.add_comm ((ub + uv) + -(ab + ub)) (-(ab + av)),
              ← AbGroup.add_assoc (ab + av) (-(ab + av))]
    _ = 0 + (uv - ab) + ab := by
          rw [sub_self']
          congr 2
          rw [AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, neg_add',
              AbGroup.add_comm ub uv, AbGroup.add_assoc uv ub (-ab + -ub),
              AbGroup.add_comm (-ab) (-ub), ← AbGroup.add_assoc ub (-ub) (-ab),
              add_neg_cancel', AbGroup.zero_add]
    _ = uv := by rw [AbGroup.zero_add, sub_add_cancel']

/-- Constructive `DecidableEq` for functions out of `Fin n`. -/
instance instDecidableEqFinFun {n : Nat} {α : Type u} [DecidableEq α] :
    DecidableEq (Fin n → α) := fun f g =>
  if h : (List.finRange n).all (fun i => decide (f i = g i)) = true then
    isTrue (by
      funext i
      have hall := List.all_eq_true.mp h i (List.mem_finRange i)
      exact of_decide_eq_true hall)
  else
    isFalse (by
      intro hfg
      apply h
      apply List.all_eq_true.mpr
      intro i _
      simp [hfg])

end AbGroupLemmas

section CRingLemmas
variable {R : Type u} [CRing R]

@[simp] theorem mul_zero' (a : R) : a * 0 = 0 := by
  apply add_left_cancel' (a := a * 0)
  rw [← CRing.left_distrib, AbGroup.add_zero, AbGroup.add_zero]

@[simp] theorem zero_mul' (a : R) : 0 * a = 0 := by
  rw [CRing.mul_comm, mul_zero']

theorem neg_mul' (a b : R) : (-a) * b = -(a * b) := by
  apply add_left_cancel' (a := a * b)
  rw [← CRing.right_distrib, add_neg_cancel', zero_mul', add_neg_cancel']

theorem mul_neg' (a b : R) : a * (-b) = -(a * b) := by
  rw [CRing.mul_comm, neg_mul', CRing.mul_comm]

theorem sub_mul' (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [AbGroup.sub_eq_add_neg, CRing.right_distrib, neg_mul', ← AbGroup.sub_eq_add_neg]

theorem mul_sub' (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [AbGroup.sub_eq_add_neg, CRing.left_distrib, mul_neg', ← AbGroup.sub_eq_add_neg]

end CRingLemmas

/-- Standard `Int` instances. -/
instance : AbGroup Int where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  neg_add_cancel := Int.add_left_neg
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg

instance : CRing Int where
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- Finite sum over a list in an abelian group. -/
def listSum {A : Type u} [AbGroup A] : List A → A
  | [] => 0
  | x :: xs => x + listSum xs

section ListSumLemmas
variable {A : Type u} [AbGroup A]

@[simp] theorem listSum_nil : listSum ([] : List A) = 0 := rfl
@[simp] theorem listSum_cons (x : A) (xs : List A) : listSum (x :: xs) = x + listSum xs := rfl

theorem listSum_append (l₁ l₂ : List A) :
    listSum (l₁ ++ l₂) = listSum l₁ + listSum l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, AbGroup.add_assoc]

theorem listSum_map_add {α : Type v} (l : List α) (f g : α → A) :
    listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [ih]
    exact add_add_add_comm' (f x) (g x) (listSum (xs.map f)) (listSum (xs.map g))

theorem listSum_map_neg {α : Type v} (l : List α) (f : α → A) :
    listSum (l.map (fun x => -(f x))) = -(listSum (l.map f)) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, neg_add']

theorem listSum_map_sub {α : Type v} (l : List α) (f g : α → A) :
    listSum (l.map (fun x => f x - g x)) = listSum (l.map f) - listSum (l.map g) := by
  have h1 : l.map (fun x => f x - g x) = l.map (fun x => f x + -(g x)) := by
    apply List.map_congr_left
    intro x _
    exact AbGroup.sub_eq_add_neg (f x) (g x)
  rw [h1, listSum_map_add, listSum_map_neg, ← AbGroup.sub_eq_add_neg]

theorem listSum_map_zero {α : Type v} (l : List α) (f : α → A)
    (h : ∀ x ∈ l, f x = 0) : listSum (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSum_map_congr {α : Type v} (l : List α) (f g : α → A)
    (h : ∀ x ∈ l, f x = g x) : listSum (l.map f) = listSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSum_map_single {α : Type v} (l : List α) (f : α → A) (a : α)
    (hnd : l.Nodup) (hmem : a ∈ l) (hzero : ∀ x ∈ l, x ≠ a → f x = 0) :
    listSum (l.map f) = f a := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    have ⟨hx_not_mem, hnd_xs⟩ := List.nodup_cons.mp hnd
    cases List.mem_cons.mp hmem with
    | inl hxa =>
      subst hxa
      simp only [List.map_cons, listSum_cons]
      have hrest : listSum (xs.map f) = 0 := by
        apply listSum_map_zero
        intro y hy
        apply hzero y (List.mem_cons_of_mem a hy)
        intro hyx
        exact hx_not_mem (hyx ▸ hy)
      rw [hrest, AbGroup.add_zero]
    | inr ha_xs =>
      simp only [List.map_cons, listSum_cons]
      have hfx : f x = 0 := by
        apply hzero x (List.mem_cons_self ..)
        intro hxa
        exact hx_not_mem (hxa ▸ ha_xs)
      rw [hfx, AbGroup.zero_add]
      exact ih hnd_xs ha_xs (fun y hy hya => hzero y (List.mem_cons_of_mem x hy) hya)

theorem listSum_swap {α β : Type v} (l₁ : List α) (l₂ : List β) (f : α → β → A) :
    listSum (l₁.map (fun a => listSum (l₂.map (fun b => f a b)))) =
    listSum (l₂.map (fun b => listSum (l₁.map (fun a => f a b)))) := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, listSum_nil]
    symm
    exact listSum_map_zero l₂ _ (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih]
    rw [← listSum_map_add]

theorem listSum_map_mul_left {R : Type u} [CRing R] {α : Type v}
    (c : R) (l : List α) (f : α → R) :
    listSum (l.map (fun x => c * f x)) = c * listSum (l.map f) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, CRing.left_distrib]

theorem listSum_map_mul_right {R : Type u} [CRing R] {α : Type v}
    (c : R) (l : List α) (f : α → R) :
    listSum (l.map (fun x => f x * c)) = listSum (l.map f) * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, CRing.right_distrib]

end ListSumLemmas

/-- Helper: injective map preserves `List.Nodup`. -/
theorem nodup_map_inj {α : Type u} {β : Type v} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hx ((hf y x hfy) ▸ hy)

/-- Inclusive integer range `[lo, hi]` as a list of `Int`. -/
def rangeZ (lo hi : Int) : List Int :=
  if _ : lo ≤ hi then
    (List.range ((hi - lo).toNat + 1)).map (fun (k : Nat) => lo + (k : Int))
  else
    []

theorem mem_rangeZ {lo hi i : Int} : i ∈ rangeZ lo hi ↔ lo ≤ i ∧ i ≤ hi := by
  unfold rangeZ
  split
  · rename_i hle
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨(i - lo).toNat, ?_, ?_⟩ <;> omega
  · rename_i hnot
    simp only [List.not_mem_nil, false_iff]
    omega

theorem nodup_rangeZ (lo hi : Int) : (rangeZ lo hi).Nodup := by
  unfold rangeZ
  split
  · apply nodup_map_inj
    · intro (a : Nat) (b : Nat) hab
      omega
    · exact List.nodup_range
  · exact List.nodup_nil

theorem rangeZ_shift (lo hi s : Int) :
    (rangeZ lo hi).map (fun i => i + s) = rangeZ (lo + s) (hi + s) := by
  unfold rangeZ
  have hiff : (lo ≤ hi) ↔ (lo + s ≤ hi + s) := by omega
  by_cases h : lo ≤ hi
  · have h' : lo + s ≤ hi + s := hiff.mp h
    simp only [h, h', dite_true, List.map_map]
    have hdiff : (hi + s - (lo + s)).toNat = (hi - lo).toNat := by omega
    rw [hdiff]
    apply List.map_congr_left
    intro (k : Nat) _
    simp only [Function.comp_apply]
    omega
  · have h' : ¬ (lo + s ≤ hi + s) := fun hc => h (hiff.mpr hc)
    simp only [h, h', dite_false, List.map_nil]

theorem rangeZ_eq_of_le_sub {lo hi a b : Int} [AbGroup A] (f : Int → A)
    (hlo : a ≤ lo) (hhi : hi ≤ b)
    (hzero : ∀ i : Int, i < lo ∨ hi < i → f i = 0) :
    listSum ((rangeZ a b).map f) = listSum ((rangeZ lo hi).map f) := by
  by_cases hle : lo ≤ hi
  · have hab : a ≤ b := Int.le_trans hlo (Int.le_trans hle hhi)
    have hsplit : rangeZ a b = rangeZ a (lo - 1) ++ rangeZ lo hi ++ rangeZ (hi + 1) b := by
      unfold rangeZ
      by_cases h_left : a ≤ lo - 1
      · by_cases h_right : hi + 1 ≤ b
        · simp only [hab, hle, h_left, h_right, dite_true]
          have hn : (b - a).toNat + 1 =
              ((lo - 1 - a).toNat + 1) + ((hi - lo).toNat + 1) + ((b - (hi + 1)).toNat + 1) := by
            omega
          rw [hn, List.range_add, List.range_add, List.map_append, List.map_append,
              List.map_map, List.map_map]
          congr 1
          · congr 1
            apply List.map_congr_left
            intro (k : Nat) _; simp only [Function.comp_apply]; omega
          · apply List.map_congr_left
            intro (k : Nat) _; simp only [Function.comp_apply]; omega
        · simp only [hab, hle, h_left, h_right, dite_true, dite_false, List.append_nil]
          have hn : (b - a).toNat + 1 =
              ((lo - 1 - a).toNat + 1) + ((hi - lo).toNat + 1) := by omega
          rw [hn, List.range_add, List.map_append, List.map_map]
          congr 1
          apply List.map_congr_left
          intro (k : Nat) _; simp only [Function.comp_apply]; omega
      · by_cases h_right : hi + 1 ≤ b
        · simp only [hab, hle, h_left, h_right, dite_true, dite_false, List.nil_append]
          have ha_eq : a = lo := by omega
          subst ha_eq
          have hn : (b - a).toNat + 1 =
              ((hi - a).toNat + 1) + ((b - (hi + 1)).toNat + 1) := by omega
          rw [hn, List.range_add, List.map_append, List.map_map]
          congr 1
          apply List.map_congr_left
          intro (k : Nat) _; simp only [Function.comp_apply]; omega
        · simp only [hab, hle, h_left, h_right, dite_true, dite_false, List.nil_append,
                     List.append_nil]
          have ha_eq : a = lo := by omega
          have hb_eq : b = hi := by omega
          subst ha_eq; subst hb_eq; rfl
    rw [hsplit, List.map_append, List.map_append, listSum_append, listSum_append]
    have hl : listSum ((rangeZ a (lo - 1)).map f) = 0 := by
      apply listSum_map_zero
      intro i hi_mem
      have ⟨_, h2⟩ := mem_rangeZ.mp hi_mem
      exact hzero i (Or.inl (by omega))
    have hr : listSum ((rangeZ (hi + 1) b).map f) = 0 := by
      apply listSum_map_zero
      intro i hi_mem
      have ⟨h1, _⟩ := mem_rangeZ.mp hi_mem
      exact hzero i (Or.inr (by omega))
    rw [hl, hr, AbGroup.zero_add, AbGroup.add_zero]
  · have h_empty : rangeZ lo hi = [] := by
      unfold rangeZ; simp [hle]
    rw [h_empty, List.map_nil, listSum_nil]
    apply listSum_map_zero
    intro i _
    exact hzero i (by omega)

end DigitalPrimes
