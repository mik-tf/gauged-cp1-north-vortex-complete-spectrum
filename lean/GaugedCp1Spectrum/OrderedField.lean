/-!
# GaugedCp1Spectrum.OrderedField

Standalone ordered-field abstraction (zero external library dependencies) with
algebraic, division, square, cast, and positivity lemmas, plus an exact
constructive rational model `ExactRat.Q` for concrete non-vacuous witnesses.
-/

namespace GaugedCp1Spectrum

class OrderedField (R : Type) extends Zero R, One R, Add R, Neg R, Mul R, LE R, LT R where
  inv : R → R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_left_neg : ∀ a : R, (-a) + a = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : R, a ≠ 0 → a * inv a = 1
  zero_ne_one : (0 : R) ≠ 1
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : R, a < b ↔ a ≤ b ∧ ¬ (b ≤ a)
  add_le_add_left : ∀ a b c : R, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, (0 : R) ≤ a → (0 : R) ≤ b → (0 : R) ≤ a * b

section Lemmas

variable {R : Type} [OrderedField R]

instance : Sub R := ⟨fun a b => a + (-b)⟩
instance : Div R := ⟨fun a b => a * OrderedField.inv b⟩
instance : Std.Associative (α := R) (· + ·) := ⟨OrderedField.add_assoc⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨OrderedField.add_comm⟩
instance : Std.Associative (α := R) (· * ·) := ⟨OrderedField.mul_assoc⟩
instance : Std.Commutative (α := R) (· * ·) := ⟨OrderedField.mul_comm⟩

def ofNatF : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 1 => ofNatF n + 1

def ofIntF : Int → R
  | Int.ofNat n => ofNatF n
  | Int.negSucc n => -ofNatF (n + 1)

theorem add_zero (a : R) : a + 0 = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem add_right_neg (a : R) : a + (-a) = 0 := by
  rw [OrderedField.add_comm, OrderedField.add_left_neg]

theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← OrderedField.add_assoc, OrderedField.add_comm a b, OrderedField.add_assoc]

theorem add_right_comm (a b c : R) : (a + b) + c = (a + c) + b := by
  rw [OrderedField.add_assoc, OrderedField.add_comm b c, ← OrderedField.add_assoc]

theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← OrderedField.mul_assoc, OrderedField.mul_comm a b, OrderedField.mul_assoc]

theorem mul_right_comm (a b c : R) : (a * b) * c = (a * c) * b := by
  rw [OrderedField.mul_assoc, OrderedField.mul_comm b c, ← OrderedField.mul_assoc]

theorem mul_one (a : R) : a * 1 = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib, OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem div_eq_mul_inv (a b : R) : a / b = a * OrderedField.inv b := rfl

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc, OrderedField.add_left_neg,
    OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← OrderedField.left_distrib, OrderedField.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [OrderedField.mul_comm, mul_zero]

theorem neg_neg (a : R) : -(-a) = a := by
  have h : (-a) + (-(-a)) = (-a) + a := by rw [add_right_neg, OrderedField.add_left_neg]
  exact add_left_cancel h

theorem neg_zero : -(0 : R) = 0 := by
  have h : (0 : R) + (-0) = 0 + 0 := by rw [add_right_neg, add_zero]
  exact add_left_cancel h

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  have e : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
          rw [OrderedField.add_assoc, add_left_comm b (-a) (-b), ← OrderedField.add_assoc]
      _ = 0 + 0 := by rw [add_right_neg, add_right_neg]
      _ = 0 := add_zero 0
  have h : (a + b) + -(a + b) = (a + b) + (-a + -b) := by rw [add_right_neg, e]
  exact add_left_cancel h

theorem sub_self (a : R) : a - a = 0 := add_right_neg a

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = a * b + -(a * b) := by
    rw [← right_distrib, add_right_neg, zero_mul, add_right_neg]
  exact add_left_cancel h

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [OrderedField.mul_comm, neg_mul, OrderedField.mul_comm]

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]; rfl

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]

theorem add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, OrderedField.add_assoc, add_right_neg, add_zero]

theorem inv_mul_cancel {a : R} (ha : a ≠ 0) : OrderedField.inv a * a = 1 := by
  rw [OrderedField.mul_comm]; exact OrderedField.mul_inv_cancel a ha

theorem div_self {a : R} (ha : a ≠ 0) : a / a = 1 :=
  OrderedField.mul_inv_cancel a ha

theorem mul_div_cancel {a b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_eq_mul_inv, OrderedField.mul_assoc, OrderedField.mul_inv_cancel b hb, mul_one]

theorem div_mul_cancel {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, OrderedField.mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_ne_zero {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h1 : (a * b) * (OrderedField.inv b * OrderedField.inv a) = 0 := by rw [hab, zero_mul]
  have h2 : (a * b) * (OrderedField.inv b * OrderedField.inv a) = 1 := by
    rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc b (OrderedField.inv b) _,
        OrderedField.mul_inv_cancel b hb, OrderedField.one_mul, OrderedField.mul_inv_cancel a ha]
  exact OrderedField.zero_ne_one (h1.symm.trans h2)

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrderedField.le_trans (add_le_add_right h1 c) (OrderedField.add_le_add_left c d b h2)

theorem lt_of_le_of_lt {a b c : R} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le] at hbc ⊢
  exact ⟨OrderedField.le_trans hab hbc.1, fun hca => hbc.2 (OrderedField.le_trans hca hab)⟩

theorem lt_of_lt_of_le {a b c : R} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le] at hab ⊢
  exact ⟨OrderedField.le_trans hab.1 hbc, fun hca => hab.2 (OrderedField.le_trans hbc hca)⟩

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (OrderedField.lt_iff_le_not_le _ _ |>.mp h2).1

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b :=
  (OrderedField.lt_iff_le_not_le _ _ |>.mp h).1

theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := by
  intro heq; subst heq
  exact (OrderedField.lt_iff_le_not_le _ _ |>.mp h).2 (OrderedField.le_refl a)

theorem ne_of_gt {a b : R} (h : b < a) : a ≠ b := (ne_of_lt h).symm

theorem lt_irrefl (a : R) : ¬ (a < a) := fun h => ne_of_lt h rfl

theorem not_le_of_gt {a b : R} (h : a < b) : ¬ (b ≤ a) :=
  (OrderedField.lt_iff_le_not_le _ _ |>.mp h).2

theorem lt_of_not_le {a b : R} (h : ¬ (a ≤ b)) : b < a := by
  rcases OrderedField.le_total a b with h1 | h2
  · exact absurd h1 h
  · exact (OrderedField.lt_iff_le_not_le _ _).mpr ⟨h2, h⟩

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := OrderedField.add_le_add_left a b (-a + -b) h
  have l1 : (-a + -b) + a = -b := by
    rw [OrderedField.add_comm (-a) (-b), OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]
  have l2 : (-a + -b) + b = -a := by
    rw [OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]
  rwa [l1, l2] at h1

theorem neg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have := neg_le_neg h; rwa [neg_zero] at this

theorem neg_nonpos_of_nonneg {a : R} (h : 0 ≤ a) : -a ≤ 0 := by
  have := neg_le_neg h; rwa [neg_zero] at this

theorem neg_lt_neg {a b : R} (h : a < b) : -b < -a := by
  rw [OrderedField.lt_iff_le_not_le] at h ⊢
  exact ⟨neg_le_neg h.1, fun hba => h.2 (by have := neg_le_neg hba; rwa [neg_neg, neg_neg] at this)⟩

theorem neg_pos_of_neg {a : R} (h : a < 0) : 0 < -a := by
  have := neg_lt_neg h; rwa [neg_zero] at this

theorem neg_neg_of_pos {a : R} (h : 0 < a) : -a < 0 := by
  have := neg_lt_neg h; rwa [neg_zero] at this

theorem sub_pos_of_lt {a b : R} (h : a < b) : 0 < b - a := by
  rw [OrderedField.lt_iff_le_not_le] at h ⊢
  refine ⟨?_, ?_⟩
  · have := add_le_add_right h.1 (-a); rwa [add_right_neg] at this
  · intro hle
    have := add_le_add_right hle a
    rw [OrderedField.zero_add, sub_add_cancel] at this
    exact h.2 this

theorem lt_of_sub_pos {a b : R} (h : 0 < b - a) : a < b := by
  rw [OrderedField.lt_iff_le_not_le] at h ⊢
  refine ⟨?_, ?_⟩
  · have := add_le_add_right h.1 a; rwa [OrderedField.zero_add, sub_add_cancel] at this
  · intro hle
    have := add_le_add_right hle (-a)
    rw [add_right_neg] at this
    exact h.2 this

theorem sub_nonneg_of_le {a b : R} (h : a ≤ b) : 0 ≤ b - a := by
  have := add_le_add_right h (-a); rwa [add_right_neg] at this

theorem le_of_sub_nonneg {a b : R} (h : 0 ≤ b - a) : a ≤ b := by
  have := add_le_add_right h a
  rwa [OrderedField.zero_add, sub_add_cancel] at this

theorem sub_nonpos_of_le {a b : R} (h : a ≤ b) : a - b ≤ 0 := by
  have := add_le_add_right h (-b); rwa [add_right_neg] at this

theorem add_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 + 0 < a + 0 := by
    rw [OrderedField.lt_iff_le_not_le] at ha ⊢
    refine ⟨add_le_add_right ha.1 0, fun h => ha.2 ?_⟩
    rwa [add_zero, add_zero] at h
  have h2 : a + 0 ≤ a + b := OrderedField.add_le_add_left 0 b a (le_of_lt hb)
  rw [add_zero] at h1
  exact lt_of_lt_of_le h1 h2

theorem add_pos_of_pos_of_nonneg {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h2 : a + 0 ≤ a + b := OrderedField.add_le_add_left 0 b a hb
  rw [add_zero] at h2
  exact lt_of_lt_of_le ha h2

theorem add_pos_of_nonneg_of_pos {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [OrderedField.add_comm]; exact add_pos_of_pos_of_nonneg hb ha

theorem add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h1 := add_le_add ha hb
  rwa [add_zero] at h1

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  have hp := sub_pos_of_lt h
  apply lt_of_sub_pos
  have eq : (c + b) - (c + a) = b - a := by
    calc (c + b) - (c + a)
        = (c + b) + (-c + -a) := by rw [sub_eq_add_neg, neg_add]
      _ = (c + -c) + (b + -a) := by
          rw [OrderedField.add_assoc, add_left_comm b (-c) (-a), ← OrderedField.add_assoc]
      _ = 0 + (b - a) := by rw [add_right_neg]; rfl
      _ = b - a := OrderedField.zero_add _
  rw [eq]; exact hp

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨OrderedField.mul_nonneg (le_of_lt ha) (le_of_lt hb), ?_⟩
  intro hle
  have h0 : a * b = 0 := OrderedField.le_antisymm hle (OrderedField.mul_nonneg (le_of_lt ha) (le_of_lt hb))
  have hne : a * b ≠ 0 := mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)
  exact hne h0

theorem mul_nonpos_of_nonpos_of_nonneg {a b : R} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have h := OrderedField.mul_nonneg (neg_nonneg_of_nonpos ha) hb
  rw [neg_mul] at h
  have := neg_le_neg h
  rwa [neg_zero, neg_neg] at this

theorem mul_nonneg_of_nonpos_of_nonpos {a b : R} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b := by
  have h := OrderedField.mul_nonneg (neg_nonneg_of_nonpos ha) (neg_nonneg_of_nonpos hb)
  rwa [neg_mul_neg] at h

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply lt_of_sub_pos
  have eq : c * b - c * a = c * (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
  rw [eq]
  exact mul_pos hc (sub_pos_of_lt h)

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := OrderedField.mul_nonneg hc (sub_nonneg_of_le h)
  have eq : c * (b - a) = c * b - c * a := by
    rw [sub_eq_add_neg, sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
  rw [eq] at h1
  have h2 := add_le_add_right h1 (c * a)
  rwa [OrderedField.zero_add, sub_add_cancel] at h2

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  rcases OrderedField.le_total 0 a with ha | ha
  · exact OrderedField.mul_nonneg ha ha
  · have hna : 0 ≤ -a := neg_nonneg_of_nonpos ha
    have := OrderedField.mul_nonneg hna hna
    rwa [neg_mul_neg] at this

theorem sq_pos_of_ne_zero {a : R} (ha : a ≠ 0) : 0 < a * a := by
  rcases OrderedField.le_total 0 a with h1 | h2
  · have hp : 0 < a := (OrderedField.lt_iff_le_not_le _ _).mpr ⟨h1, fun h => ha (OrderedField.le_antisymm h h1)⟩
    exact mul_pos hp hp
  · have hn : a < 0 := (OrderedField.lt_iff_le_not_le _ _).mpr ⟨h2, fun h => ha (OrderedField.le_antisymm h2 h)⟩
    have hna : 0 < -a := neg_pos_of_neg hn
    have hp := mul_pos hna hna
    rwa [neg_mul_neg] at hp

theorem zero_lt_one : (0 : R) < 1 := by
  have h1 : (0 : R) ≤ 1 := by simpa [mul_one] using sq_nonneg (1 : R)
  exact (OrderedField.lt_iff_le_not_le _ _).mpr ⟨h1, fun h =>
    OrderedField.zero_ne_one (OrderedField.le_antisymm h1 h)⟩

theorem zero_lt_two : (0 : R) < (1 : R) + 1 := add_pos zero_lt_one zero_lt_one
theorem zero_lt_four : (0 : R) < ((1 : R) + 1) * ((1 : R) + 1) := mul_pos zero_lt_two zero_lt_two

theorem inv_pos {a : R} (ha : 0 < a) : 0 < OrderedField.inv a := by
  apply lt_of_not_le
  intro hle
  have hna : 0 ≤ -OrderedField.inv a := neg_nonneg_of_nonpos hle
  have hprod : 0 ≤ a * (-OrderedField.inv a) := OrderedField.mul_nonneg (le_of_lt ha) hna
  rw [mul_neg, OrderedField.mul_inv_cancel a (ne_of_gt ha)] at hprod
  exact not_le_of_gt zero_lt_one (by
    have := neg_le_neg hprod; rwa [neg_zero, neg_neg] at this)

theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  OrderedField.mul_nonneg ha (le_of_lt (inv_pos hb))

theorem inv_lt_inv_of_pos {a b : R} (ha : 0 < a) (hab : a < b) :
    OrderedField.inv b < OrderedField.inv a := by
  have hb : 0 < b := lt_trans ha hab
  have hia : 0 < OrderedField.inv a := inv_pos ha
  have hib : 0 < OrderedField.inv b := inv_pos hb
  have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hab hia) hib
  have eL : OrderedField.inv b * (a * OrderedField.inv a) = OrderedField.inv b := by
    rw [OrderedField.mul_inv_cancel a (ne_of_gt ha), mul_one]
  have eR : OrderedField.inv b * (b * OrderedField.inv a) = OrderedField.inv a := by
    rw [← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt hb), OrderedField.one_mul]
  rwa [eL, eR] at h1

theorem div_lt_div_of_pos_left {a b c : R} (hc : 0 < c) (ha : 0 < a) (hab : a < b) :
    c / b < c / a := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left (inv_lt_inv_of_pos ha hab) hc

theorem div_lt_div_of_pos_right {a b c : R} (hab : a < b) (hc : 0 < c) :
    a / c < b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hab (inv_pos hc)

theorem div_le_div_of_nonneg_right {a b c : R} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hab (le_of_lt (inv_pos hc))

theorem ofNatF_nonneg (n : Nat) : (0 : R) ≤ ofNatF n := by
  induction n with
  | zero => exact OrderedField.le_refl 0
  | succ k ih =>
    cases k with
    | zero => exact le_of_lt zero_lt_one
    | succ m => exact add_nonneg ih (le_of_lt zero_lt_one)

theorem ofNatF_pos (n : Nat) (hn : 0 < n) : (0 : R) < ofNatF n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    cases k with
    | zero => exact zero_lt_one
    | succ m =>
      have hk : (0 : R) ≤ ofNatF (m + 1) := ofNatF_nonneg (m + 1)
      exact add_pos_of_nonneg_of_pos hk zero_lt_one

theorem ofNatF_succ_ge_one (n : Nat) : (1 : R) ≤ ofNatF (n + 1) := by
  cases n with
  | zero => exact OrderedField.le_refl 1
  | succ m =>
    have h := add_le_add_right (ofNatF_nonneg (m + 1)) (1 : R)
    rwa [OrderedField.zero_add] at h

theorem ofIntF_nonpos {z : Int} (hz : z ≤ 0) : ofIntF z ≤ (0 : R) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact OrderedField.le_refl 0
    | succ k =>
      exfalso
      change (Int.ofNat (k + 1) : Int) ≤ 0 at hz
      have hpos : (0 : Int) < Int.ofNat (k + 1) := Int.ofNat_succ_pos k
      exact Int.lt_irrefl 0 (Int.lt_of_lt_of_le hpos hz)
  | negSucc n =>
    exact neg_nonpos_of_nonneg (ofNatF_nonneg (n + 1))

theorem ofIntF_pos {z : Int} (hz : 0 < z) : (0 : R) < ofIntF z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact absurd hz (Int.lt_irrefl 0)
    | succ k => exact ofNatF_pos (k + 1) (Nat.succ_pos k)
  | negSucc n =>
    exfalso
    have hneg : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    exact Int.lt_irrefl 0 (Int.lt_trans hz hneg)

theorem ofNatF_add (a b : Nat) : ofNatF (R := R) (a + b) = ofNatF a + ofNatF b := by
  induction b with
  | zero => simp [ofNatF, add_zero]
  | succ k ih =>
    cases k with
    | zero =>
      cases a with
      | zero => simp [ofNatF, OrderedField.zero_add]
      | succ m => simp [ofNatF]
    | succ m =>
      show ofNatF (a + (m + 1) + 1) = ofNatF a + (ofNatF (m + 1) + 1)
      rw [← Nat.add_assoc]
      exact (congrArg (· + 1) ih).trans (OrderedField.add_assoc _ _ _)

theorem ofNatF_mul (a b : Nat) : ofNatF (R := R) (a * b) = ofNatF a * ofNatF b := by
  induction b with
  | zero => simp [ofNatF, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNatF_add, ih]
    cases k with
    | zero => simp [ofNatF, mul_zero, OrderedField.zero_add, mul_one]
    | succ m =>
      show ofNatF a * ofNatF (m + 1) + ofNatF a = ofNatF a * (ofNatF (m + 1) + 1)
      rw [OrderedField.left_distrib, mul_one]

theorem inv_mul_eq {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    OrderedField.inv (a * b) = OrderedField.inv a * OrderedField.inv b := by
  have hchk : (a * b) * (OrderedField.inv a * OrderedField.inv b) = 1 := by
    calc (a * b) * (OrderedField.inv a * OrderedField.inv b)
        = (a * OrderedField.inv a) * (b * OrderedField.inv b) := by
            simp [OrderedField.mul_assoc, mul_left_comm]
      _ = 1 * 1 := by rw [OrderedField.mul_inv_cancel a ha, OrderedField.mul_inv_cancel b hb]
      _ = 1 := mul_one 1
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have h := congrArg (OrderedField.inv (a * b) * ·) hchk
  rw [mul_one, ← OrderedField.mul_assoc, inv_mul_cancel hab, OrderedField.one_mul] at h
  exact h.symm

theorem div_eq_div_of_mul {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a / b = c / d := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have h1 : (a / b) * (b * d) = a * d := by
    rw [← OrderedField.mul_assoc, div_mul_cancel hb]
  have h2 : (c / d) * (b * d) = c * b := by
    rw [OrderedField.mul_comm b d, ← OrderedField.mul_assoc, div_mul_cancel hd]
  have heq : (a / b) * (b * d) = (c / d) * (b * d) := by rw [h1, h2, h]
  have heq2 := congrArg (· / (b * d)) heq
  rwa [mul_div_cancel hbd, mul_div_cancel hbd] at heq2

theorem ofNatF_lt_ofNatF {a b : Nat} (h : a < b) : ofNatF (R := R) a < ofNatF b := by
  have hdiff : b = a + (b - a) := (Nat.add_sub_of_le (Nat.le_of_lt h)).symm
  have hp : 0 < b - a := Nat.sub_pos_of_lt h
  rw [hdiff, ofNatF_add]
  have hpos := ofNatF_pos (R := R) (b - a) hp
  have hl := add_lt_add_left hpos (ofNatF a)
  rwa [add_zero] at hl

theorem rat_lt_rat {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    ofNatF (R := R) a / ofNatF b < ofNatF c / ofNatF d := by
  have hb0 : (0 : R) < ofNatF b := ofNatF_pos b hb
  have hd0 : (0 : R) < ofNatF d := ofNatF_pos d hd
  have hbd : (0 : R) < ofNatF b * ofNatF d := mul_pos hb0 hd0
  have h1 : (ofNatF (R := R) a / ofNatF b) * (ofNatF b * ofNatF d) = ofNatF (a * d) := by
    rw [← OrderedField.mul_assoc, div_mul_cancel (ne_of_gt hb0), ← ofNatF_mul]
  have h2 : (ofNatF (R := R) c / ofNatF d) * (ofNatF b * ofNatF d) = ofNatF (c * b) := by
    rw [OrderedField.mul_comm (ofNatF b) (ofNatF d), ← OrderedField.mul_assoc,
        div_mul_cancel (ne_of_gt hd0), ← ofNatF_mul]
  have hlt : ofNatF (R := R) (a * d) < ofNatF (c * b) := ofNatF_lt_ofNatF h
  rw [← h1, ← h2] at hlt
  exact (div_lt_div_of_pos_right hlt hbd) |> fun r => by
    rwa [mul_div_cancel (ne_of_gt hbd), mul_div_cancel (ne_of_gt hbd)] at r

theorem div_mul_div (a b c d : R) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_eq hb hd]
  simp [OrderedField.mul_assoc, mul_left_comm]

theorem div_div_div (a b c d : R) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  have hd_inv : OrderedField.inv d ≠ 0 := by
    intro hinv
    have h1 := congrArg (d * ·) hinv
    rw [OrderedField.mul_inv_cancel d hd, mul_zero] at h1
    exact OrderedField.zero_ne_one h1.symm
  have hcd : c / d ≠ 0 := by
    rw [div_eq_mul_inv]
    exact mul_ne_zero hc hd_inv
  apply div_eq_div_of_mul hcd (mul_ne_zero hb hc)
  calc (a / b) * (b * c) = ((a / b) * b) * c := (OrderedField.mul_assoc _ _ _).symm
    _ = a * c := by rw [div_mul_cancel hb]
    _ = a * (d * (c / d)) := by rw [OrderedField.mul_comm d (c / d), div_mul_cancel hd]
    _ = (a * d) * (c / d) := (OrderedField.mul_assoc _ _ _).symm

theorem div_add_div (a b c d : R) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have h : (a / b + c / d) * (b * d) = a * d + c * b := by
    rw [right_distrib, ← OrderedField.mul_assoc, div_mul_cancel hb,
        OrderedField.mul_comm b d, ← OrderedField.mul_assoc, div_mul_cancel hd]
  have h2 := congrArg (· / (b * d)) h
  rwa [mul_div_cancel hbd] at h2

theorem sub_div (a b c : R) (hc : c ≠ 0) :
    a - b / c = (a * c - b) / c := by
  have h : (a - b / c) * c = a * c - b := by
    rw [sub_eq_add_neg, right_distrib, neg_mul, div_mul_cancel hc]; rfl
  have h2 := congrArg (· / c) h
  rwa [mul_div_cancel hc] at h2

theorem div_div (a b c : R) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_eq hb hc, OrderedField.mul_assoc]

end Lemmas

/-! ## Concrete Exact Rational Model `ExactRat.Q` -/

namespace ExactRat

structure QRaw where
  num : Int
  den : Int
  den_pos : 0 < den

def eqv (a b : QRaw) : Prop := a.num * b.den = b.num * a.den

theorem eqv_refl (a : QRaw) : eqv a a := rfl
theorem eqv_symm {a b : QRaw} (h : eqv a b) : eqv b a := h.symm
theorem eqv_trans {a b c : QRaw} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  unfold eqv at *
  have hbd : b.den ≠ 0 := Int.ne_of_gt b.den_pos
  have h1' : a.num * b.den * c.den = b.num * a.den * c.den := congrArg (· * c.den) h1
  have h2' : b.num * c.den * a.den = c.num * b.den * a.den := congrArg (· * a.den) h2
  have mid : b.num * a.den * c.den = b.num * c.den * a.den := Int.mul_right_comm _ _ _
  have eq3 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := Int.mul_right_comm _ _ _
      _ = b.num * a.den * c.den := h1'
      _ = b.num * c.den * a.den := mid
      _ = c.num * b.den * a.den := h2'
      _ = c.num * a.den * b.den := Int.mul_right_comm _ _ _
  exact Int.eq_of_mul_eq_mul_right hbd eq3

instance instSetoid : Setoid QRaw := ⟨eqv, ⟨eqv_refl, @eqv_symm, @eqv_trans⟩⟩

abbrev Q := Quotient instSetoid

def ofInt (z : Int) : Q := Quotient.mk instSetoid ⟨z, 1, by omega⟩
def mkQ (n d : Int) (hd : 0 < d) : Q := Quotient.mk instSetoid ⟨n, d, hd⟩

private def addRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

private def negRaw (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

private def mulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

private def invRaw (a : QRaw) : QRaw :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, Int.neg_pos_of_neg h2⟩
  else ⟨0, 1, by omega⟩

private def leRaw (a b : QRaw) : Prop := a.num * b.den ≤ b.num * a.den

private theorem add_wd (a₁ a₂ b₁ b₂ : QRaw) (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (addRaw a₁ b₁) (addRaw a₂ b₂) := by
  unfold eqv at *; unfold addRaw; dsimp
  rw [Int.add_mul, Int.add_mul]
  have e1 : a₁.num * b₁.den * (a₂.den * b₂.den) = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  have e2 : b₁.num * a₁.den * (a₂.den * b₂.den) = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  have e3 : a₂.num * b₂.den * (a₁.den * b₁.den) = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  have e4 : b₂.num * a₂.den * (a₁.den * b₁.den) = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2, e3, e4, ha, hb]

private theorem neg_wd (a₁ a₂ : QRaw) (h : eqv a₁ a₂) : eqv (negRaw a₁) (negRaw a₂) := by
  unfold eqv at *; unfold negRaw; dsimp; rw [Int.neg_mul, Int.neg_mul, h]

private theorem mul_wd (a₁ a₂ b₁ b₂ : QRaw) (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (mulRaw a₁ b₁) (mulRaw a₂ b₂) := by
  unfold eqv at *; unfold mulRaw; dsimp
  have e1 : a₁.num * b₁.num * (a₂.den * b₂.den) = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  have e2 : a₂.num * b₂.num * (a₁.den * b₁.den) = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2, ha, hb]

private theorem inv_wd (a₁ a₂ : QRaw) (ha : eqv a₁ a₂) : eqv (invRaw a₁) (invRaw a₂) := by
  unfold eqv at *; unfold invRaw
  by_cases h1 : 0 < a₁.num
  · have h2 : 0 < a₂.num := by
      have hm := Int.mul_pos h1 a₂.den_pos
      rw [ha] at hm
      exact Int.pos_of_mul_pos_left hm a₁.den_pos
    simp only [h1, h2, dite_true]
    rw [Int.mul_comm a₁.den a₂.num, Int.mul_comm a₂.den a₁.num, ha]
  · by_cases h1n : a₁.num < 0
    · have h2n : a₂.num < 0 := by
        have hm := Int.mul_neg_of_neg_of_pos h1n a₂.den_pos
        rw [ha] at hm
        rcases Int.lt_trichotomy a₂.num 0 with hlt | heq | hgt
        · exact hlt
        · rw [heq, Int.zero_mul] at hm; exact absurd hm (Int.lt_irrefl 0)
        · exact absurd (Int.mul_pos hgt a₁.den_pos) (Int.not_lt.mpr (Int.le_of_lt hm))
      have h2p : ¬ (0 < a₂.num) := Int.not_lt.mpr (Int.le_of_lt h2n)
      simp only [h1, h1n, h2p, h2n, dite_false, dite_true]
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [Int.mul_comm a₁.den a₂.num, Int.mul_comm a₂.den a₁.num, ha]
    · have hz1 : a₁.num = 0 := Int.le_antisymm (Int.not_lt.mp h1) (Int.not_lt.mp h1n)
      have hz2 : a₂.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        rcases Int.mul_eq_zero.mp ha.symm with h | h
        · exact h
        · exact absurd h (Int.ne_of_gt a₁.den_pos)
      have h2p : ¬ (0 < a₂.num) := by rw [hz2]; exact Int.lt_irrefl 0
      have h2n : ¬ (a₂.num < 0) := by rw [hz2]; exact Int.lt_irrefl 0
      simp only [h1, h1n, h2p, h2n, dite_false]

private theorem le_wd (a₁ b₁ a₂ b₂ : QRaw) (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    leRaw a₁ b₁ = leRaw a₂ b₂ := by
  unfold eqv at *; unfold leRaw
  apply propext; constructor
  · intro h
    have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) ≤ b₁.num * a₁.den * (a₂.den * b₂.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos a₂.den_pos b₂.den_pos))
    have e1 : a₁.num * b₁.den * (a₂.den * b₂.den) = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have e2 : b₁.num * a₁.den * (a₂.den * b₂.den) = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2, ha, hb] at h1
    have e3 : a₂.num * a₁.den * (b₁.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have e4 : b₂.num * b₁.den * (a₁.den * a₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    rw [e3, e4] at h1
    exact Int.le_of_mul_le_mul_right h1 (Int.mul_pos a₁.den_pos b₁.den_pos)
  · intro h
    have h1 : a₂.num * b₂.den * (a₁.den * b₁.den) ≤ b₂.num * a₂.den * (a₁.den * b₁.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos a₁.den_pos b₁.den_pos))
    have e1 : a₂.num * b₂.den * (a₁.den * b₁.den) = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have e2 : b₂.num * a₂.den * (a₁.den * b₁.den) = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2, ← ha, ← hb] at h1
    have e3 : a₁.num * a₂.den * (b₁.den * b₂.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have e4 : b₁.num * b₂.den * (a₁.den * a₂.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    rw [e3, e4] at h1
    exact Int.le_of_mul_le_mul_right h1 (Int.mul_pos a₂.den_pos b₂.den_pos)

private def qAdd : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk instSetoid (addRaw a b))
  (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (add_wd a₁ a₂ b₁ b₂ ha hb))

private def qNeg : Q → Q := Quotient.lift (fun a => Quotient.mk instSetoid (negRaw a))
  (fun a₁ a₂ h => Quotient.sound (neg_wd a₁ a₂ h))

private def qMul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk instSetoid (mulRaw a b))
  (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (mul_wd a₁ a₂ b₁ b₂ ha hb))

private def qInv : Q → Q := Quotient.lift (fun a => Quotient.mk instSetoid (invRaw a))
  (fun a₁ a₂ h => Quotient.sound (inv_wd a₁ a₂ h))

private def qLe : Q → Q → Prop := Quotient.lift₂ leRaw (fun a₁ b₁ a₂ b₂ ha hb => le_wd a₁ b₁ a₂ b₂ ha hb)

instance : OrderedField Q where
  zero := ofInt 0
  one := ofInt 1
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  le := qLe
  lt a b := qLe a b ∧ ¬ qLe b a
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change eqv (addRaw (addRaw a b) c) (addRaw a (addRaw b c))
    unfold eqv addRaw; dsimp
    have e1 : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
              a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
      rw [Int.add_mul, Int.add_mul]; simp [Int.mul_comm, Int.mul_left_comm, Int.add_assoc]
    have e2 : a.den * b.den * c.den = a.den * (b.den * c.den) := Int.mul_assoc _ _ _
    rw [e1, e2]
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change eqv (addRaw a b) (addRaw b a)
    unfold eqv addRaw; dsimp
    rw [Int.add_comm (a.num * b.den), Int.mul_comm a.den b.den]
  zero_add := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change eqv (addRaw ⟨0, 1, _⟩ a) a
    unfold eqv addRaw; dsimp
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_left_neg := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change eqv (addRaw (negRaw a) a) ⟨0, 1, _⟩
    unfold eqv addRaw negRaw; dsimp
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change eqv (mulRaw (mulRaw a b) c) (mulRaw a (mulRaw b c))
    unfold eqv mulRaw; dsimp
    rw [Int.mul_assoc a.num, Int.mul_assoc a.den]
  mul_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change eqv (mulRaw a b) (mulRaw b a)
    unfold eqv mulRaw; dsimp
    rw [Int.mul_comm a.num b.num, Int.mul_comm a.den b.den]
  one_mul := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change eqv (mulRaw ⟨1, 1, _⟩ a) a
    unfold eqv mulRaw; dsimp
    rw [Int.one_mul, Int.one_mul]
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change eqv (mulRaw a (addRaw b c)) (addRaw (mulRaw a b) (mulRaw a c))
    unfold eqv addRaw mulRaw; dsimp
    rw [Int.mul_add, Int.add_mul, Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]
  mul_inv_cancel := fun x hx => Quotient.inductionOn x (fun a ha => by
    apply Quotient.sound
    change eqv (mulRaw a (invRaw a)) ⟨1, 1, _⟩
    unfold eqv mulRaw invRaw; dsimp
    have hne : a.num ≠ 0 := by
      intro h0; apply ha; apply Quotient.sound; change eqv a ⟨0, 1, _⟩; unfold eqv; dsimp; rw [h0]; simp
    by_cases h1 : 0 < a.num
    · simp [h1, Int.mul_comm]
    · have h2 : a.num < 0 := by omega
      simp [h1, h2, Int.mul_neg, Int.mul_comm]) hx
  zero_ne_one := by
    intro h
    have he : eqv ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩ := Quotient.exact h
    unfold eqv at he; dsimp at he; omega
  le_refl := fun x => Quotient.inductionOn x fun a => Int.le_refl _
  le_trans := fun {x y z} hxy hyz => Quotient.inductionOn₃ x y z (fun a b c h1 h2 => by
    change leRaw a b at h1; change leRaw b c at h2; change leRaw a c
    unfold leRaw at h1 h2 ⊢
    have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.den_pos)
    have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.den_pos)
    have mid : b.num * a.den * c.den = b.num * c.den * a.den := Int.mul_right_comm _ _ _
    have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
      rw [Int.mul_right_comm a.num c.den b.den, Int.mul_right_comm c.num a.den b.den]
      exact Int.le_trans h1' (mid ▸ h2')
    exact Int.le_of_mul_le_mul_right h3 b.den_pos) hxy hyz
  le_antisymm := fun {x y} hxy hyx => Quotient.inductionOn₂ x y (fun a b h1 h2 => by
    apply Quotient.sound; change eqv a b; unfold eqv
    change leRaw a b at h1; change leRaw b a at h2; unfold leRaw at h1 h2
    exact Int.le_antisymm h1 h2) hxy hyx
  le_total := fun x y => Quotient.inductionOn₂ x y fun a b => Int.le_total _ _
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := fun x y z h => Quotient.inductionOn₃ x y z (fun a b c h1 => by
    change leRaw a b at h1; change leRaw (addRaw c a) (addRaw c b)
    unfold leRaw at h1 ⊢; unfold addRaw; dsimp
    have h1' : a.num * b.den * (c.den * c.den) ≤ b.num * a.den * (c.den * c.den) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos c.den_pos c.den_pos))
    have e1 : (c.num * a.den + a.num * c.den) * (c.den * b.den) =
              c.num * a.den * c.den * b.den + a.num * b.den * (c.den * c.den) := by
      rw [Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]
    have e2 : (c.num * b.den + b.num * c.den) * (c.den * a.den) =
              c.num * a.den * c.den * b.den + b.num * a.den * (c.den * c.den) := by
      rw [Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2]
    exact Int.add_le_add_left h1' _) h
  mul_nonneg := fun {x y} hx hy => Quotient.inductionOn₂ x y (fun a b h1 h2 => by
    change leRaw ⟨0, 1, _⟩ a at h1; change leRaw ⟨0, 1, _⟩ b at h2; change leRaw ⟨0, 1, _⟩ (mulRaw a b)
    unfold leRaw at h1 h2 ⊢; unfold mulRaw; dsimp at h1 h2 ⊢
    rw [Int.zero_mul, Int.mul_one] at h1 h2 ⊢
    exact Int.mul_nonneg h1 h2) hx hy

end ExactRat

end GaugedCp1Spectrum
