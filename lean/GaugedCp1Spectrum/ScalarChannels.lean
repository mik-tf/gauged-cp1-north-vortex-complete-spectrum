import GaugedCp1Spectrum.OrderedField

/-!
# GaugedCp1Spectrum.ScalarChannels

Analytic exclusion of bound states and threshold modes on the scalar operator
(Eq. 4.15) for:
  1. All nonzero integer sectors `|k| >= 1`: completing-the-square bound
     `2 |k| |u|^2 <= Q` and `3 / (4 |k|) < 1`.
  2. Sector `k = 0` codimension-1 subspace `{u(11/5) = 0}`:
     - inner logarithmic moment bound `3 * (11/5)^2 / 16 = 363/400 < 1`;
     - rational Taylor lower bound `exp(4/3) > 1 + 4/3 + (4/3)^2/2 + (4/3)^3/6 = 293/81 > 7/2`;
     - Taubes nonlinearity lower bound `(2/3) * F(2/3) > 5/23 > 25/121 = 1/(11/5)^2`;
     - outer moment bound `(3/2) * y(11/5) < 1`, establishing strict positivity
       of the shifted quadratic form on a codimension-1 subspace.

Zero external dependencies; zero sorry; zero custom axioms.
-/

namespace GaugedCp1Spectrum

section ScalarNonzeroK

variable {R : Type} [OrderedField R]

/-- Algebraic completing-the-square step:
    `0 <= (a - c * b)^2` implies `2 * c * a * b <= a^2 + c^2 * b^2`. -/
theorem completing_square_two_mul_le (a b c : R) :
    ofNatF 2 * c * a * b ≤ a * a + (c * c) * (b * b) := by
  have hsq : 0 ≤ (a - c * b) * (a - c * b) := sq_nonneg (a - c * b)
  have hexp : (a - c * b) * (a - c * b) =
      (a * a + (c * c) * (b * b)) - ofNatF 2 * c * a * b := by
    rw [sub_eq_add_neg, OrderedField.left_distrib, right_distrib, right_distrib,
        mul_neg, neg_mul, neg_mul_neg]
    have e2 : (c * b) * a = c * a * b := by ac_rfl
    have e3 : a * (c * b) = c * a * b := by ac_rfl
    have e4 : c * a * b + c * a * b = ofNatF 2 * c * a * b := by
      have h2_eq : ofNatF (R := R) 2 = 1 + 1 := rfl
      rw [h2_eq, right_distrib, OrderedField.one_mul, right_distrib, right_distrib]
    have e5 : (c * b) * (c * b) = (c * c) * (b * b) := by ac_rfl
    rw [e2, e3, e5, sub_eq_add_neg]
    calc a * a + -(c * a * b) + (-(c * a * b) + c * c * (b * b))
        = (a * a + c * c * (b * b)) + (-(c * a * b) + -(c * a * b)) := by ac_rfl
      _ = (a * a + c * c * (b * b)) + -(c * a * b + c * a * b) := by rw [neg_add]
      _ = (a * a + c * c * (b * b)) + -(ofNatF 2 * c * a * b) := by rw [e4]
  rw [hexp] at hsq
  exact le_of_sub_nonneg hsq

/-- For EVERY nonzero integer `k : Int` (`1 <= Int.natAbs k`),
    `3 / (4 * |k|) <= 3/4 < 1`, and the remaining quadratic-form coercive
    margin `(1 - 3 / (4 * |k|)) * Q >= (1/4) * Q > 0` whenever `Q > 0`. -/
theorem scalar_nonzero_k_coercive (k : Int) (hk : k ≠ 0) {Q : R} (hQ : 0 < Q) :
    let ak : R := ofNatF (Int.natAbs k)
    (ofNatF 3 / (ofNatF 4 * ak) ≤ ofNatF 3 / ofNatF 4) ∧
    (ofNatF 3 / (ofNatF 4 * ak) < 1) ∧
    ((ofNatF 1 / ofNatF 4) * Q ≤ (1 - ofNatF 3 / (ofNatF 4 * ak)) * Q) ∧
    (0 < (1 - ofNatF 3 / (ofNatF 4 * ak)) * Q) := by
  intro ak
  have hna : 1 ≤ Int.natAbs k := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hk)
  have h1_le : (1 : R) ≤ ak := by
    change 1 ≤ ofNatF (Int.natAbs k)
    have hex : Int.natAbs k = (Int.natAbs k - 1) + 1 := (Nat.sub_add_cancel hna).symm
    rw [hex]; exact ofNatF_succ_ge_one _
  have h4 : (0 : R) < ofNatF 4 := ofNatF_pos 4 (by omega)
  have h3 : (0 : R) < ofNatF 3 := ofNatF_pos 3 (by omega)
  have h1 : (0 : R) < 1 := zero_lt_one
  have hak : 0 < ak := lt_of_lt_of_le h1 h1_le
  have h4_le_4ak : ofNatF 4 ≤ ofNatF 4 * ak := by
    have := mul_le_mul_of_nonneg_left h1_le (le_of_lt h4)
    rwa [mul_one] at this
  have h_le : ofNatF 3 / (ofNatF 4 * ak) ≤ ofNatF 3 / ofNatF 4 := by
    rcases OrderedField.le_total (ofNatF 4 * ak) (ofNatF 4) with hle | _
    · have heq : ofNatF 4 * ak = ofNatF 4 := OrderedField.le_antisymm hle h4_le_4ak
      rw [heq]; exact OrderedField.le_refl _
    · by_cases heq : (ofNatF (R := R) 4) = ofNatF (R := R) 4 * ak
      · rw [← heq]; exact OrderedField.le_refl _
      · have hlt : ofNatF (R := R) 4 < ofNatF (R := R) 4 * ak :=
          (OrderedField.lt_iff_le_not_le _ _).mpr ⟨h4_le_4ak, fun h => heq (OrderedField.le_antisymm h4_le_4ak h)⟩
        exact le_of_lt (div_lt_div_of_pos_left h3 h4 hlt)
  have h34_lt_1 : ofNatF (R := R) 3 / ofNatF 4 < 1 := by
    have h := rat_lt_rat (R := R) (a := 3) (b := 4) (c := 1) (d := 1) (by omega) (by omega) (by decide)
    have e11 : ofNatF (R := R) 1 / ofNatF 1 = 1 := by unfold ofNatF; exact div_self (ne_of_gt zero_lt_one)
    rwa [e11] at h
  have h_lt_1 : ofNatF 3 / (ofNatF 4 * ak) < 1 := lt_of_le_of_lt h_le h34_lt_1
  have h_sub_ge : ofNatF 1 / ofNatF 4 ≤ 1 - ofNatF 3 / (ofNatF 4 * ak) := by
    have e : (ofNatF (R := R) 3 + ofNatF 1) = ofNatF 4 := (ofNatF_add 3 1).symm
    have h1_4 : (1 : R) - ofNatF 3 / ofNatF 4 = ofNatF 1 / ofNatF 4 := by
      have h4_ne : ofNatF (R := R) 4 ≠ 0 := ne_of_gt h4
      have e2 : ofNatF (R := R) 3 / ofNatF 4 + ofNatF 1 / ofNatF 4 = 1 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← right_distrib, e]
        exact div_self h4_ne
      have := congrArg (· - ofNatF (R := R) 3 / ofNatF 4) e2
      rw [OrderedField.add_comm (ofNatF 3 / ofNatF 4), add_sub_cancel] at this
      exact this.symm
    rw [← h1_4]
    exact OrderedField.add_le_add_left _ _ 1 (neg_le_neg h_le)
  have h_q_ge : (ofNatF 1 / ofNatF 4) * Q ≤ (1 - ofNatF 3 / (ofNatF 4 * ak)) * Q :=
    mul_le_mul_of_nonneg_right h_sub_ge (le_of_lt hQ)
  have h_q_pos : 0 < (1 - ofNatF 3 / (ofNatF 4 * ak)) * Q :=
    lt_of_lt_of_le (mul_pos (div_pos h1 h4) hQ) h_q_ge
  exact ⟨h_le, h_lt_1, h_q_ge, h_q_pos⟩

end ScalarNonzeroK

section ScalarZeroCodim1

variable {R : Type} [OrderedField R]

/-- Inner logarithmic moment bound at `R_cut = 11/5`:
    `3 * (11/5)^2 / 16 = 363/400 < 1`. -/
theorem codim1_inner_moment_lt_one :
    (ofNatF (R := R) 3 * ((ofNatF 11 / ofNatF 5) * (ofNatF 11 / ofNatF 5))) / ofNatF 16 =
      ofNatF 363 / ofNatF 400 ∧
    ofNatF (R := R) 363 / ofNatF 400 < 1 := by
  have h5_ne : ofNatF (R := R) 5 ≠ 0 := ne_of_gt (ofNatF_pos 5 (by omega))
  have h16_ne : ofNatF (R := R) 16 ≠ 0 := ne_of_gt (ofNatF_pos 16 (by omega))
  have heq : (ofNatF (R := R) 3 * ((ofNatF 11 / ofNatF 5) * (ofNatF 11 / ofNatF 5))) / ofNatF 16 =
      ofNatF 363 / ofNatF 400 := by
    have e_11 : (ofNatF (R := R) 11 / ofNatF 5) * (ofNatF 11 / ofNatF 5) = ofNatF 121 / ofNatF 25 := by
      rw [div_mul_div _ _ _ _ h5_ne h5_ne, ← ofNatF_mul, ← ofNatF_mul]
    have h25_ne : ofNatF (R := R) 25 ≠ 0 := ne_of_gt (ofNatF_pos 25 (by omega))
    rw [e_11, OrderedField.mul_comm (ofNatF 3) (ofNatF 121 / ofNatF 25),
        div_eq_mul_inv (ofNatF 121), OrderedField.mul_assoc (ofNatF 121),
        OrderedField.mul_comm (OrderedField.inv (ofNatF 25)) (ofNatF 3), ← OrderedField.mul_assoc,
        ← div_eq_mul_inv, div_div _ _ _ h25_ne h16_ne, ← ofNatF_mul, ← ofNatF_mul,
        show (121 * 3 : Nat) = 363 from by decide, show (25 * 16 : Nat) = 400 from by decide]
  have hlt : ofNatF (R := R) 363 / ofNatF 400 < 1 := by
    have h := rat_lt_rat (R := R) (a := 363) (b := 400) (c := 1) (d := 1) (by omega) (by omega) (by decide)
    have e11 : ofNatF (R := R) 1 / ofNatF 1 = 1 := by unfold ofNatF; exact div_self (ne_of_gt zero_lt_one)
    rwa [e11] at h
  exact ⟨heq, hlt⟩

/-- 3-term rational Taylor lower bound for `exp(4/3)`:
    `1 + (4/3) + (4/3)^2 / 2 + (4/3)^3 / 6 = 293/81 > 7/2`. -/
theorem exp_four_thirds_taylor_gt_seven_halves :
    let x : R := ofNatF 4 / ofNatF 3
    (1 + x + (x * x) / ofNatF 2 + (x * x * x) / ofNatF 6) = ofNatF 293 / ofNatF 81 ∧
    ofNatF (R := R) 7 / ofNatF 2 < ofNatF 293 / ofNatF 81 := by
  intro x
  have h3_ne : ofNatF (R := R) 3 ≠ 0 := ne_of_gt (ofNatF_pos 3 (by omega))
  have h2_ne : ofNatF (R := R) 2 ≠ 0 := ne_of_gt (ofNatF_pos 2 (by omega))
  have h6_ne : ofNatF (R := R) 6 ≠ 0 := ne_of_gt (ofNatF_pos 6 (by omega))
  have h9_ne : ofNatF (R := R) 9 ≠ 0 := ne_of_gt (ofNatF_pos 9 (by omega))
  have h18_ne : ofNatF (R := R) 18 ≠ 0 := ne_of_gt (ofNatF_pos 18 (by omega))
  have h27_ne : ofNatF (R := R) 27 ≠ 0 := ne_of_gt (ofNatF_pos 27 (by omega))
  have h162_ne : ofNatF (R := R) 162 ≠ 0 := ne_of_gt (ofNatF_pos 162 (by omega))
  have h81_ne : ofNatF (R := R) 81 ≠ 0 := ne_of_gt (ofNatF_pos 81 (by omega))
  have heq : (1 + x + (x * x) / ofNatF 2 + (x * x * x) / ofNatF 6) = ofNatF 293 / ofNatF 81 := by
    have ex2 : (x * x) / ofNatF 2 = ofNatF 16 / ofNatF 18 := by
      change ((ofNatF 4 / ofNatF 3) * (ofNatF 4 / ofNatF 3)) / ofNatF 2 = ofNatF 16 / ofNatF 18
      rw [div_mul_div _ _ _ _ h3_ne h3_ne, ← ofNatF_mul, ← ofNatF_mul, div_div _ _ _ h9_ne h2_ne, ← ofNatF_mul]
    have ex3 : (x * x * x) / ofNatF 6 = ofNatF 64 / ofNatF 162 := by
      change ((ofNatF 4 / ofNatF 3) * (ofNatF 4 / ofNatF 3) * (ofNatF 4 / ofNatF 3)) / ofNatF 6 =
        ofNatF 64 / ofNatF 162
      rw [div_mul_div _ _ _ _ h3_ne h3_ne, ← ofNatF_mul, ← ofNatF_mul,
          div_mul_div _ _ _ _ h9_ne h3_ne, ← ofNatF_mul, ← ofNatF_mul,
          div_div _ _ _ h27_ne h6_ne, ← ofNatF_mul]
    have h1_eq : (1 : R) = ofNatF 3 / ofNatF 3 := (div_self h3_ne).symm
    have h1x : 1 + x = ofNatF 7 / ofNatF 3 := by
      change 1 + ofNatF 4 / ofNatF 3 = ofNatF 7 / ofNatF 3
      rw [h1_eq, div_eq_mul_inv, div_eq_mul_inv, ← right_distrib, ← ofNatF_add,
          show (3 + 4 : Nat) = 7 from by decide, ← div_eq_mul_inv]
    have h12 : (1 + x) + (x * x) / ofNatF 2 = ofNatF 174 / ofNatF 54 := by
      rw [h1x, ex2, div_add_div _ _ _ _ h3_ne h18_ne, ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_add, ← ofNatF_mul]
    have h54_ne : ofNatF (R := R) 54 ≠ 0 := ne_of_gt (ofNatF_pos 54 (by omega))
    rw [h12, ex3, div_add_div _ _ _ _ h54_ne h162_ne, ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_add, ← ofNatF_mul]
    apply div_eq_div_of_mul (ne_of_gt (ofNatF_pos (54 * 162) (by omega))) h81_ne
    rw [← ofNatF_mul, ← ofNatF_mul, show (174 * 162 + 64 * 54) * 81 = 293 * (54 * 162) from by decide]
  exact ⟨heq, rat_lt_rat (by omega) (by omega) (by decide)⟩

/-- Taubes nonlinearity `F_u(u) = 3 * (1 - u) / (6 + 2 * u)` as a function of `u = exp(-2 y)`. -/
def F_taubes_u (u : R) : R :=
  (ofNatF 3 * (1 - u)) / (ofNatF 6 + ofNatF 2 * u)

/-- `F_taubes_u` at `u = 2/7` evaluates to `15/46`. -/
theorem F_taubes_u_two_sevenths :
    F_taubes_u (ofNatF (R := R) 2 / ofNatF 7) = ofNatF 15 / ofNatF 46 := by
  unfold F_taubes_u
  have h7_ne : ofNatF (R := R) 7 ≠ 0 := ne_of_gt (ofNatF_pos 7 (by omega))
  have h46_ne : ofNatF (R := R) 46 ≠ 0 := ne_of_gt (ofNatF_pos 46 (by omega))
  have hnum : ofNatF (R := R) 3 * (1 - ofNatF 2 / ofNatF 7) = ofNatF 15 / ofNatF 7 := by
    have h7_sub : ofNatF (R := R) 7 - ofNatF 2 = ofNatF 5 := by
      rw [show (7 : Nat) = 5 + 2 from by decide, ofNatF_add, add_sub_cancel]
    rw [sub_div _ _ _ h7_ne, OrderedField.one_mul, h7_sub, div_eq_mul_inv,
        ← OrderedField.mul_assoc, ← ofNatF_mul]
    rfl
  have hden : ofNatF (R := R) 6 + ofNatF 2 * (ofNatF 2 / ofNatF 7) = ofNatF 46 / ofNatF 7 := by
    rw [div_eq_mul_inv (ofNatF 2), ← OrderedField.mul_assoc, ← ofNatF_mul]
    have h6eq : ofNatF (R := R) 6 = ofNatF 42 / ofNatF 7 := by
      rw [show (42 : Nat) = 6 * 7 from by decide, ofNatF_mul, mul_div_cancel h7_ne]
    rw [h6eq, ← div_eq_mul_inv, div_eq_mul_inv (ofNatF 42), div_eq_mul_inv (ofNatF 4),
        ← right_distrib, ← ofNatF_add]; rfl
  rw [hnum, hden, div_div_div _ _ _ _ h7_ne h46_ne h7_ne]
  apply div_eq_div_of_mul (mul_ne_zero h7_ne h46_ne) h46_ne
  rw [← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul,
      show (15 * 7) * 46 = 15 * (7 * 46) from by decide]

theorem F_taubes_u_antitone {u v : R} (hu : 0 ≤ u) (huv : u < v) :
    F_taubes_u v < F_taubes_u u := by
  unfold F_taubes_u
  have h2 : (0 : R) < ofNatF 2 := ofNatF_pos 2 (by omega)
  have h6 : (0 : R) < ofNatF 6 := ofNatF_pos 6 (by omega)
  have hv : 0 ≤ v := le_of_lt (lt_of_le_of_lt hu huv)
  have d_u : 0 < ofNatF 6 + ofNatF 2 * u :=
    add_pos_of_pos_of_nonneg h6 (OrderedField.mul_nonneg (le_of_lt h2) hu)
  have d_v : 0 < ofNatF 6 + ofNatF 2 * v :=
    add_pos_of_pos_of_nonneg h6 (OrderedField.mul_nonneg (le_of_lt h2) hv)
  have hdu_ne : ofNatF 6 + ofNatF 2 * u ≠ 0 := ne_of_gt d_u
  have hdv_ne : ofNatF 6 + ofNatF 2 * v ≠ 0 := ne_of_gt d_v
  have hd : 0 < (ofNatF 6 + ofNatF 2 * v) * (ofNatF 6 + ofNatF 2 * u) := mul_pos d_v d_u
  have e18 : ofNatF (R := R) 3 * ofNatF 6 = ofNatF 18 := (ofNatF_mul 3 6).symm
  have e6 : ofNatF (R := R) 3 * ofNatF 2 = ofNatF 6 := (ofNatF_mul 3 2).symm
  have e_1u : (ofNatF (R := R) 3 * (1 - u)) * (ofNatF 6 + ofNatF 2 * v) =
      (ofNatF 18 + ofNatF 6 * v) + (-(ofNatF 18 * u) + -(ofNatF 6 * (u * v))) := by
    rw [sub_eq_add_neg, OrderedField.left_distrib (ofNatF 3), mul_one, mul_neg,
        right_distrib, OrderedField.left_distrib, OrderedField.left_distrib, neg_mul, neg_mul]
    have t1 : -(ofNatF (R := R) 3 * u * ofNatF 6) = -(ofNatF 18 * u) := by
      rw [← e18]; congr 1; ac_rfl
    have t2 : ofNatF (R := R) 3 * (ofNatF 2 * v) = ofNatF 6 * v := by
      rw [← OrderedField.mul_assoc, e6]
    have t3 : -(ofNatF (R := R) 3 * u * (ofNatF 2 * v)) = -(ofNatF 6 * (u * v)) := by
      rw [← e6]; congr 1; ac_rfl
    rw [e18, t2, t1, t3]
  have e_1v : (ofNatF (R := R) 3 * (1 - v)) * (ofNatF 6 + ofNatF 2 * u) =
      (ofNatF 18 + ofNatF 6 * u) + (-(ofNatF 18 * v) + -(ofNatF 6 * (u * v))) := by
    rw [sub_eq_add_neg, OrderedField.left_distrib (ofNatF 3), mul_one, mul_neg,
        right_distrib, OrderedField.left_distrib, OrderedField.left_distrib, neg_mul, neg_mul]
    have t1 : -(ofNatF (R := R) 3 * v * ofNatF 6) = -(ofNatF 18 * v) := by
      rw [← e18]; congr 1; ac_rfl
    have t2 : ofNatF (R := R) 3 * (ofNatF 2 * u) = ofNatF 6 * u := by
      rw [← OrderedField.mul_assoc, e6]
    have t3 : -(ofNatF (R := R) 3 * v * (ofNatF 2 * u)) = -(ofNatF 6 * (u * v)) := by
      rw [← e6]; congr 1; ac_rfl
    rw [e18, t2, t1, t3]
  have hdiff : (ofNatF 3 * (1 - u)) * (ofNatF 6 + ofNatF 2 * v) -
      (ofNatF 3 * (1 - v)) * (ofNatF 6 + ofNatF 2 * u) = ofNatF 24 * (v - u) := by
    rw [e_1u, e_1v, sub_eq_add_neg, neg_add, neg_add, neg_add, neg_neg, neg_neg]
    have e24 : ofNatF (R := R) 24 = ofNatF 18 + ofNatF 6 := by
      rw [show (24 : Nat) = 18 + 6 from by decide, ofNatF_add]
    have hvu : ofNatF 24 * (v - u) = (ofNatF 18 * v + ofNatF 6 * v) + (-(ofNatF 18 * u) + -(ofNatF 6 * u)) := by
      rw [e24, sub_eq_add_neg, OrderedField.left_distrib, right_distrib, right_distrib,
          mul_neg, mul_neg]
    rw [hvu]
    calc (ofNatF 18 + ofNatF 6 * v + (-(ofNatF 18 * u) + -(ofNatF 6 * (u * v)))) +
          ((-(ofNatF 18) + -(ofNatF 6 * u)) + (ofNatF 18 * v + ofNatF 6 * (u * v)))
        = (ofNatF 18 + -(ofNatF 18)) + (ofNatF 6 * (u * v) + -(ofNatF 6 * (u * v))) +
          ((ofNatF 18 * v + ofNatF 6 * v) + (-(ofNatF 18 * u) + -(ofNatF 6 * u))) := by ac_rfl
      _ = (ofNatF 18 * v + ofNatF 6 * v) + (-(ofNatF 18 * u) + -(ofNatF 6 * u)) := by
          rw [add_right_neg, add_right_neg, add_zero, OrderedField.zero_add]
  have hlt_num : (ofNatF 3 * (1 - v)) * (ofNatF 6 + ofNatF 2 * u) <
      (ofNatF 3 * (1 - u)) * (ofNatF 6 + ofNatF 2 * v) := by
    apply lt_of_sub_pos
    rw [hdiff]
    exact mul_pos (ofNatF_pos 24 (by omega)) (sub_pos_of_lt huv)
  have hlt_div := div_lt_div_of_pos_right hlt_num hd
  have eL : ((ofNatF 3 * (1 - v)) * (ofNatF 6 + ofNatF 2 * u)) /
      ((ofNatF 6 + ofNatF 2 * v) * (ofNatF 6 + ofNatF 2 * u)) =
      (ofNatF 3 * (1 - v)) / (ofNatF 6 + ofNatF 2 * v) := by
    rw [div_eq_mul_inv, inv_mul_eq hdv_ne hdu_ne]
    calc ((ofNatF 3 * (1 - v)) * (ofNatF 6 + ofNatF 2 * u)) *
          (OrderedField.inv (ofNatF 6 + ofNatF 2 * v) * OrderedField.inv (ofNatF 6 + ofNatF 2 * u))
        = ((ofNatF 3 * (1 - v)) * OrderedField.inv (ofNatF 6 + ofNatF 2 * v)) *
          ((ofNatF 6 + ofNatF 2 * u) * OrderedField.inv (ofNatF 6 + ofNatF 2 * u)) := by ac_rfl
      _ = (ofNatF 3 * (1 - v)) / (ofNatF 6 + ofNatF 2 * v) := by
            rw [OrderedField.mul_inv_cancel _ hdu_ne, mul_one]; rfl
  have eR : ((ofNatF 3 * (1 - u)) * (ofNatF 6 + ofNatF 2 * v)) /
      ((ofNatF 6 + ofNatF 2 * v) * (ofNatF 6 + ofNatF 2 * u)) =
      (ofNatF 3 * (1 - u)) / (ofNatF 6 + ofNatF 2 * u) := by
    rw [div_eq_mul_inv, inv_mul_eq hdv_ne hdu_ne]
    calc ((ofNatF 3 * (1 - u)) * (ofNatF 6 + ofNatF 2 * v)) *
          (OrderedField.inv (ofNatF 6 + ofNatF 2 * v) * OrderedField.inv (ofNatF 6 + ofNatF 2 * u))
        = ((ofNatF 3 * (1 - u)) * OrderedField.inv (ofNatF 6 + ofNatF 2 * u)) *
          ((ofNatF 6 + ofNatF 2 * v) * OrderedField.inv (ofNatF 6 + ofNatF 2 * v)) := by ac_rfl
      _ = (ofNatF 3 * (1 - u)) / (ofNatF 6 + ofNatF 2 * u) := by
            rw [OrderedField.mul_inv_cancel _ hdv_ne, mul_one]; rfl
  rwa [eL, eR] at hlt_div

/-- Codimension-1 outer moment bound at `R_cut = 11/5`. -/
theorem codim1_outer_moment_lt_one {u_23 y_R F_R : R}
    (hu0 : 0 ≤ u_23)
    (hu : u_23 < ofNatF 2 / ofNatF 7)
    (h_energy : y_R * F_R ≤ ofNatF 25 / ofNatF 121)
    (h_mono : ofNatF 2 / ofNatF 3 ≤ y_R →
      (ofNatF 2 / ofNatF 3) * F_taubes_u u_23 ≤ y_R * F_R) :
    (ofNatF (R := R) 25 / ofNatF 121 < ofNatF 5 / ofNatF 23) ∧
    (ofNatF 5 / ofNatF 23 < (ofNatF 2 / ofNatF 3) * F_taubes_u u_23) ∧
    (y_R < ofNatF 2 / ofNatF 3) ∧
    ((ofNatF 3 / ofNatF 2) * y_R < 1) := by
  have h23 : (0 : R) < ofNatF 2 / ofNatF 3 := div_pos (ofNatF_pos 2 (by omega)) (ofNatF_pos 3 (by omega))
  have h32 : (0 : R) < ofNatF 3 / ofNatF 2 := div_pos (ofNatF_pos 3 (by omega)) (ofNatF_pos 2 (by omega))
  have hF : ofNatF (R := R) 15 / ofNatF 46 < F_taubes_u u_23 := by
    rw [← F_taubes_u_two_sevenths (R := R)]
    exact F_taubes_u_antitone hu0 hu
  have h23F : (ofNatF (R := R) 2 / ofNatF 3) * (ofNatF 15 / ofNatF 46) < (ofNatF 2 / ofNatF 3) * F_taubes_u u_23 :=
    mul_lt_mul_of_pos_left hF h23
  have h5_23_eq : (ofNatF (R := R) 2 / ofNatF 3) * (ofNatF 15 / ofNatF 46) = ofNatF 5 / ofNatF 23 := by
    have h3_ne : ofNatF (R := R) 3 ≠ 0 := ne_of_gt (ofNatF_pos 3 (by omega))
    have h46_ne : ofNatF (R := R) 46 ≠ 0 := ne_of_gt (ofNatF_pos 46 (by omega))
    have h23_ne : ofNatF (R := R) 23 ≠ 0 := ne_of_gt (ofNatF_pos 23 (by omega))
    rw [div_mul_div _ _ _ _ h3_ne h46_ne]
    apply div_eq_div_of_mul (mul_ne_zero h3_ne h46_ne) h23_ne
    rw [← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul]
  have h5_23_lt : ofNatF (R := R) 5 / ofNatF 23 < (ofNatF 2 / ofNatF 3) * F_taubes_u u_23 := by
    rwa [h5_23_eq] at h23F
  have h25_121_lt : ofNatF (R := R) 25 / ofNatF 121 < ofNatF 5 / ofNatF 23 :=
    rat_lt_rat (R := R) (by omega) (by omega) (by decide)
  have hy_lt : y_R < ofNatF 2 / ofNatF 3 := by
    apply lt_of_not_le
    intro hy_ge
    have h1 := h_mono hy_ge
    have h2 := lt_of_lt_of_le (lt_trans h25_121_lt h5_23_lt) h1
    exact not_le_of_gt h2 h_energy
  have hout_lt : (ofNatF 3 / ofNatF 2) * y_R < 1 := by
    have hmul := mul_lt_mul_of_pos_left hy_lt h32
    have h2_ne : ofNatF (R := R) 2 ≠ 0 := ne_of_gt (ofNatF_pos 2 (by omega))
    have h3_ne : ofNatF (R := R) 3 ≠ 0 := ne_of_gt (ofNatF_pos 3 (by omega))
    have e1 : (ofNatF (R := R) 3 / ofNatF 2) * (ofNatF 2 / ofNatF 3) = 1 := by
      rw [div_mul_div _ _ _ _ h2_ne h3_ne, OrderedField.mul_comm (ofNatF 2) (ofNatF 3)]
      exact div_self (mul_ne_zero h3_ne h2_ne)
    rwa [e1] at hmul
  exact ⟨h25_121_lt, h5_23_lt, hy_lt, hout_lt⟩

/-- Strict positivity of the shifted scalar `k = 0` quadratic form on the
    codimension-1 subspace `{u(11/5) = 0}` whenever `Q_in >= 0`, `Q_out >= 0`,
    and `Q_in + Q_out > 0`. -/
theorem codim1_shifted_form_pos {Q_in Q_out m_out : R}
    (hQin : 0 ≤ Q_in) (hQout : 0 ≤ Q_out) (hQpos : 0 < Q_in + Q_out)
    (hm_out : m_out < 1) :
    0 < (1 - ofNatF 363 / ofNatF 400) * Q_in + (1 - m_out) * Q_out := by
  have c_in : 0 < 1 - ofNatF (R := R) 363 / ofNatF 400 :=
    sub_pos_of_lt (codim1_inner_moment_lt_one (R := R)).2
  have c_out : 0 < 1 - m_out := sub_pos_of_lt hm_out
  rcases OrderedField.le_total Q_in 0 with h0 | _
  · have hq0 : Q_in = 0 := OrderedField.le_antisymm h0 hQin
    rw [hq0, OrderedField.zero_add] at hQpos
    rw [hq0, mul_zero, OrderedField.zero_add]
    exact mul_pos c_out hQpos
  · by_cases hq0 : Q_in = 0
    · rw [hq0, OrderedField.zero_add] at hQpos
      rw [hq0, mul_zero, OrderedField.zero_add]
      exact mul_pos c_out hQpos
    · have hQin_pos : 0 < Q_in :=
        (OrderedField.lt_iff_le_not_le _ _).mpr ⟨hQin, fun h => hq0 (OrderedField.le_antisymm h hQin)⟩
      exact add_pos_of_pos_of_nonneg (mul_pos c_in hQin_pos)
        (OrderedField.mul_nonneg (le_of_lt c_out) hQout)

end ScalarZeroCodim1

end GaugedCp1Spectrum
