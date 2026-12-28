import GaugedCp1Spectrum.OrderedField

/-!
# GaugedCp1Spectrum.PartnerChannel

Exact algebraic Bogomolny factorization for the partner operator (Eq. 4.14) across
ALL integer Fourier sectors `k : Int`, plus the certified pointwise potential
counterexample `V_t(-1)(2.4) < 3/4` at `r = 2.4 = 12/5`.

Zero external dependencies; zero sorry; zero custom axioms.
-/

namespace GaugedCp1Spectrum

section PartnerOperator

variable {R : Type} [OrderedField R]

def P_partner (m h c : R) : R :=
  m * m + (ofNatF 2 * m * h) * c + h * h

def B_partner (k : Int) (h : R) : R :=
  if k + 1 ≤ 0 then ofIntF (k + 1) + h else h

theorem partner_diff_nonpos_id (m h c : R) :
    P_partner m h c - (m + h) * (m + h) = (ofNatF 2 * m * h) * (c - 1) := by
  unfold P_partner
  have h2_eq : ofNatF (R := R) 2 = 1 + 1 := rfl
  have h1 : (m + h) * (m + h) = (m * m + ofNatF 2 * m * h) + h * h := by
    have e_mh : h * m = m * h := OrderedField.mul_comm h m
    have e2 : m * h + m * h = ofNatF 2 * m * h := by
      rw [h2_eq, right_distrib, OrderedField.one_mul, right_distrib]
    rw [OrderedField.left_distrib, right_distrib, right_distrib, e_mh]
    calc (m * m + m * h) + (m * h + h * h)
        = (m * m + (m * h + m * h)) + h * h := by ac_rfl
      _ = (m * m + ofNatF 2 * m * h) + h * h := by rw [e2]
  have h2 : (ofNatF 2 * m * h) * (c - 1) = (ofNatF 2 * m * h) * c - (ofNatF 2 * m * h) := by
    rw [sub_eq_add_neg, OrderedField.left_distrib, mul_neg, mul_one]; rfl
  rw [h1, h2]
  calc (m * m + (ofNatF 2 * m * h) * c + h * h) - ((m * m + ofNatF 2 * m * h) + h * h)
      = ((m * m + h * h) + (ofNatF 2 * m * h) * c) + (-(m * m) + -(h * h) + -(ofNatF 2 * m * h)) := by
          rw [sub_eq_add_neg, neg_add, neg_add]; ac_rfl
    _ = ((m * m + h * h) + (-(m * m) + -(h * h))) + ((ofNatF 2 * m * h) * c - ofNatF 2 * m * h) := by
          rw [sub_eq_add_neg]; ac_rfl
    _ = ((m * m + h * h) + -(m * m + h * h)) + ((ofNatF 2 * m * h) * c - ofNatF 2 * m * h) := by
          rw [neg_add]
    _ = (ofNatF 2 * m * h) * c - ofNatF 2 * m * h := by
          rw [add_right_neg, OrderedField.zero_add]

theorem partner_diff_pos_id (m h c : R) :
    P_partner m h c - h * h = m * m + (ofNatF 2 * m * h) * c := by
  unfold P_partner
  rw [add_sub_cancel]

theorem partner_diff_nonpos_nonneg {m h c : R}
    (hm : m ≤ 0) (hh : 0 ≤ h) (hc : c ≤ 1) :
    0 ≤ P_partner m h c - (m + h) * (m + h) := by
  rw [partner_diff_nonpos_id]
  have h2m : ofNatF (R := R) 2 * m ≤ 0 := by
    rw [OrderedField.mul_comm]
    exact mul_nonpos_of_nonpos_of_nonneg hm (ofNatF_nonneg 2)
  have h2mh : (ofNatF (R := R) 2 * m) * h ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2m hh
  have hc1 : c - 1 ≤ 0 := sub_nonpos_of_le hc
  exact mul_nonneg_of_nonpos_of_nonpos h2mh hc1

theorem partner_diff_pos_ge_sq {m h c : R}
    (hm : 0 ≤ m) (hh : 0 ≤ h) (hc : 0 ≤ c) :
    m * m ≤ P_partner m h c - h * h := by
  rw [partner_diff_pos_id]
  have h2m : (0 : R) ≤ ofNatF 2 * m := OrderedField.mul_nonneg (ofNatF_nonneg 2) hm
  have h2mhc : (0 : R) ≤ (ofNatF 2 * m * h) * c :=
    OrderedField.mul_nonneg (OrderedField.mul_nonneg h2m hh) hc
  have hsum := OrderedField.add_le_add_left 0 ((ofNatF 2 * m * h) * c) (m * m) h2mhc
  rwa [add_zero] at hsum

theorem partner_all_k_diff_nonneg (k : Int) {h c : R}
    (hh : 0 ≤ h) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ P_partner (ofIntF (k + 1)) h c - B_partner k h * B_partner k h := by
  unfold B_partner
  by_cases hk : k + 1 ≤ 0
  · simp only [hk, ite_true]
    exact partner_diff_nonpos_nonneg (ofIntF_nonpos hk) hh hc1
  · simp only [hk, ite_false]
    have hpos : (0 : R) < ofIntF (k + 1) := ofIntF_pos (by omega)
    exact OrderedField.le_trans (sq_nonneg (ofIntF (k + 1)))
      (partner_diff_pos_ge_sq (le_of_lt hpos) hh hc0)

/-- Exact pointwise Bogomolny integration-by-parts identity for the partner operator (4.14). -/
theorem bogomolny_integrand_identity {r u up B P D : R} (hr : r ≠ 0) :
    r * ((up - (B / r) * u) * (up - (B / r) * u))
      + ((P - B * B) / r) * (u * u)
      + ((r * D) / ofNatF 2) * (u * u)
      + ((-r * D) * (u * u) + ofNatF 2 * B * u * up)
    = r * (up * up) + (P / r - (r * D) / ofNatF 2) * (u * u) := by
  have h2ne : ofNatF (R := R) 2 ≠ 0 := ne_of_gt (ofNatF_pos 2 (by omega))
  have hr2 : r * ((B / r) * u) = B * u := by
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm r (B / r), div_mul_cancel hr]
  have hr_sq : r * (((B / r) * u) * ((B / r) * u)) = ((B * B) / r) * (u * u) := by
    have e2 : r * (B / r) = B := by rw [OrderedField.mul_comm, div_mul_cancel hr]
    have e3 : B * (B / r) = (B * B) / r := by
      rw [div_eq_mul_inv, div_eq_mul_inv, OrderedField.mul_assoc]
    calc r * (((B / r) * u) * ((B / r) * u))
        = (r * (B / r)) * (B / r) * (u * u) := by ac_rfl
      _ = (B * (B / r)) * (u * u) := by rw [e2]
      _ = ((B * B) / r) * (u * u) := by rw [e3]
  have hsq_exp : r * ((up - (B / r) * u) * (up - (B / r) * u)) =
      r * (up * up) - ofNatF 2 * B * u * up + ((B * B) / r) * (u * u) := by
    have e_sub : (up - (B / r) * u) * (up - (B / r) * u) =
        up * up - ofNatF 2 * up * ((B / r) * u) + ((B / r) * u) * ((B / r) * u) := by
      rw [sub_eq_add_neg, OrderedField.left_distrib, right_distrib, right_distrib,
          mul_neg, neg_mul, neg_mul_neg]
      have h2_eq : ofNatF (R := R) 2 = 1 + 1 := rfl
      have e2 : ofNatF 2 * up * ((B / r) * u) = up * ((B / r) * u) + up * ((B / r) * u) := by
        rw [h2_eq, right_distrib, OrderedField.one_mul, right_distrib]
      have e_comm : ((B / r) * u) * up = up * ((B / r) * u) := OrderedField.mul_comm _ _
      rw [e_comm, sub_eq_add_neg, e2, neg_add]; ac_rfl
    rw [e_sub, sub_eq_add_neg, OrderedField.left_distrib, OrderedField.left_distrib, mul_neg]
    have e2B : r * (ofNatF 2 * up * ((B / r) * u)) = ofNatF 2 * B * u * up := by
      calc r * (ofNatF 2 * up * ((B / r) * u))
          = ofNatF 2 * up * (r * ((B / r) * u)) := by ac_rfl
        _ = ofNatF 2 * up * (B * u) := by rw [hr2]
        _ = ofNatF 2 * B * u * up := by ac_rfl
    rw [e2B, hr_sq]; rfl
  have hP_split : ((P - B * B) / r) * (u * u) + ((B * B) / r) * (u * u) = (P / r) * (u * u) := by
    rw [← right_distrib, div_eq_mul_inv, div_eq_mul_inv, ← right_distrib, sub_add_cancel]; rfl
  have hD_half : ((r * D) / ofNatF 2) * (u * u) + (-r * D) * (u * u) = -(((r * D) / ofNatF 2) * (u * u)) := by
    have e_half2 : (r * D) / ofNatF 2 + (r * D) / ofNatF 2 = r * D := by
      have h12 : (r * D) / ofNatF 2 = (r * D) * (1 / ofNatF 2) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, OrderedField.one_mul]
      have e11 : (1 : R) / ofNatF 2 + 1 / ofNatF 2 = ofNatF 2 / ofNatF 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← right_distrib]; rfl
      calc (r * D) / ofNatF 2 + (r * D) / ofNatF 2
          = (r * D) * (1 / ofNatF 2) + (r * D) * (1 / ofNatF 2) := by rw [h12]
        _ = (r * D) * ((1 : R) / ofNatF 2 + 1 / ofNatF 2) := (OrderedField.left_distrib _ _ _).symm
        _ = (r * D) * (ofNatF 2 / ofNatF 2) := by rw [e11]
        _ = r * D := by rw [div_self h2ne, mul_one]
    have e_neg : (-r * D) * (u * u) = -(r * D * (u * u)) := by rw [neg_mul, neg_mul]
    rw [e_neg]
    calc ((r * D) / ofNatF 2) * (u * u) + -(r * D * (u * u))
        = ((r * D) / ofNatF 2) * (u * u) + -(((r * D) / ofNatF 2 + (r * D) / ofNatF 2) * (u * u)) := by
            rw [e_half2]
      _ = ((r * D) / ofNatF 2) * (u * u) + (-(((r * D) / ofNatF 2) * (u * u)) + -(((r * D) / ofNatF 2) * (u * u))) := by
            rw [right_distrib, neg_add]
      _ = ((((r * D) / ofNatF 2) * (u * u)) + -(((r * D) / ofNatF 2) * (u * u))) + -(((r * D) / ofNatF 2) * (u * u)) := by ac_rfl
      _ = -(((r * D) / ofNatF 2) * (u * u)) := by rw [add_right_neg, OrderedField.zero_add]
  have h_cancel_2B : (r * (up * up) - ofNatF 2 * B * u * up) + (ofNatF 2 * B * u * up) = r * (up * up) :=
    sub_add_cancel _ _
  calc r * ((up - (B / r) * u) * (up - (B / r) * u))
        + ((P - B * B) / r) * (u * u)
        + ((r * D) / ofNatF 2) * (u * u)
        + ((-r * D) * (u * u) + ofNatF 2 * B * u * up)
      = ((r * (up * up) - ofNatF 2 * B * u * up) + (ofNatF 2 * B * u * up))
        + (((P - B * B) / r) * (u * u) + ((B * B) / r) * (u * u))
        + (((r * D) / ofNatF 2) * (u * u) + (-r * D) * (u * u)) := by
          rw [hsq_exp]; ac_rfl
    _ = r * (up * up) + ((P / r) * (u * u) - ((r * D) / ofNatF 2) * (u * u)) := by
          rw [h_cancel_2B, hP_split, hD_half, OrderedField.add_assoc]; rfl
    _ = r * (up * up) + (P / r - (r * D) / ofNatF 2) * (u * u) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, neg_mul]

/-- Strict positivity of the Bogomolny partner integrand for EVERY `k : Int`
    whenever `r > 0`, `h >= 0`, `1/2 < c <= 1`, `D = c - 1/2 > 0`, and `u ≠ 0`. -/
theorem partner_all_k_integrand_pos (k : Int) {r u up h c D : R}
    (hr : 0 < r) (hu : u ≠ 0) (hh : 0 ≤ h)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hD : 0 < D) :
    0 < r * ((up - (B_partner k h / r) * u) * (up - (B_partner k h / r) * u))
      + ((P_partner (ofIntF (k + 1)) h c - B_partner k h * B_partner k h) / r) * (u * u)
      + ((r * D) / ofNatF 2) * (u * u) := by
  have hu2 : 0 < u * u := sq_pos_of_ne_zero hu
  have ht1 : 0 ≤ r * ((up - (B_partner k h / r) * u) * (up - (B_partner k h / r) * u)) :=
    OrderedField.mul_nonneg (le_of_lt hr) (sq_nonneg _)
  have hPB : 0 ≤ P_partner (ofIntF (k + 1)) h c - B_partner k h * B_partner k h :=
    partner_all_k_diff_nonneg k hh hc0 hc1
  have ht2 : 0 ≤ ((P_partner (ofIntF (k + 1)) h c - B_partner k h * B_partner k h) / r) * (u * u) :=
    OrderedField.mul_nonneg (div_nonneg hPB hr) (le_of_lt hu2)
  have ht3 : 0 < ((r * D) / ofNatF 2) * (u * u) :=
    mul_pos (div_pos (mul_pos hr hD) (ofNatF_pos 2 (by omega))) hu2
  exact add_pos_of_nonneg_of_pos (add_nonneg ht1 ht2) ht3

end PartnerOperator

section Counterexample

variable {R : Type} [OrderedField R]

def Vt_minus1 (r h c : R) : R :=
  (h * h) / (r * r) + (1 - c / ofNatF 2)

/-- Algebraic counterexample bound at `r = 12/5 = 2.4`:
    `0 <= h < 37/100` and `59/100 < c` imply `V_t(-1)(12/5) < 3/4`. -/
theorem vt_counterexample_lt_three_quarters {h c : R}
    (hh0 : 0 ≤ h)
    (hh : h < ofNatF 37 / ofNatF 100)
    (hc : ofNatF 59 / ofNatF 100 < c) :
    Vt_minus1 (ofNatF 12 / ofNatF 5) h c < ofNatF 3 / ofNatF 4 := by
  unfold Vt_minus1
  have h100 : (0 : R) < ofNatF 100 := ofNatF_pos 100 (by omega)
  have h5 : (0 : R) < ofNatF 5 := ofNatF_pos 5 (by omega)
  have h12 : (0 : R) < ofNatF 12 := ofNatF_pos 12 (by omega)
  have h2 : (0 : R) < ofNatF 2 := ofNatF_pos 2 (by omega)
  have hr : (0 : R) < ofNatF 12 / ofNatF 5 := div_pos h12 h5
  have hr2 : (0 : R) < (ofNatF 12 / ofNatF 5) * (ofNatF 12 / ofNatF 5) := mul_pos hr hr
  have hh_sq : h * h < (ofNatF 37 / ofNatF 100) * (ofNatF 37 / ofNatF 100) := by
    have h37 : (0 : R) < ofNatF 37 / ofNatF 100 := div_pos (ofNatF_pos 37 (by omega)) h100
    have hle := mul_le_mul_of_nonneg_left (le_of_lt hh) hh0
    have hlt := mul_lt_mul_of_pos_right hh h37
    exact lt_of_le_of_lt hle hlt
  have ht1 : (h * h) / ((ofNatF 12 / ofNatF 5) * (ofNatF 12 / ofNatF 5)) <
      ((ofNatF 37 / ofNatF 100) * (ofNatF 37 / ofNatF 100)) /
      ((ofNatF 12 / ofNatF 5) * (ofNatF 12 / ofNatF 5)) :=
    div_lt_div_of_pos_right hh_sq hr2
  have ht2 : 1 - c / ofNatF 2 < 1 - (ofNatF 59 / ofNatF 100) / ofNatF 2 := by
    have hcd := div_lt_div_of_pos_right hc h2
    exact add_lt_add_left (neg_lt_neg hcd) 1
  have hsum : (h * h) / ((ofNatF 12 / ofNatF 5) * (ofNatF 12 / ofNatF 5)) + (1 - c / ofNatF 2) <
      ((ofNatF 37 / ofNatF 100) * (ofNatF 37 / ofNatF 100)) /
      ((ofNatF 12 / ofNatF 5) * (ofNatF 12 / ofNatF 5)) +
      (1 - (ofNatF 59 / ofNatF 100) / ofNatF 2) := by
    have a1 := add_lt_add_left ht2 ((h * h) / ((ofNatF 12 / ofNatF 5) * (ofNatF 12 / ofNatF 5)))
    have a2 := add_lt_add_left ht1 (1 - (ofNatF 59 / ofNatF 100) / ofNatF 2)
    rw [OrderedField.add_comm (1 - (ofNatF 59 / ofNatF 100) / ofNatF 2)] at a2
    rw [OrderedField.add_comm (1 - (ofNatF 59 / ofNatF 100) / ofNatF 2)] at a2
    exact lt_trans a1 a2
  have h100_ne : ofNatF (R := R) 100 ≠ 0 := ne_of_gt h100
  have h5_ne : ofNatF (R := R) 5 ≠ 0 := ne_of_gt h5
  have h2_ne : ofNatF (R := R) 2 ≠ 0 := ne_of_gt h2
  have h144_ne : ofNatF (R := R) 144 ≠ 0 := ne_of_gt (ofNatF_pos 144 (by omega))
  have h25_ne : ofNatF (R := R) 25 ≠ 0 := ne_of_gt (ofNatF_pos 25 (by omega))
  have h10000_ne : ofNatF (R := R) 10000 ≠ 0 := ne_of_gt (ofNatF_pos 10000 (by omega))
  have h200_ne : ofNatF (R := R) 200 ≠ 0 := ne_of_gt (ofNatF_pos 200 (by omega))
  have h57600_ne : ofNatF (R := R) 57600 ≠ 0 := ne_of_gt (ofNatF_pos 57600 (by omega))
  have ed : (ofNatF (R := R) 12 / ofNatF 5) * (ofNatF 12 / ofNatF 5) = ofNatF 144 / ofNatF 25 := by
    rw [div_mul_div _ _ _ _ h5_ne h5_ne,
        show (144 : Nat) = 12 * 12 from by decide, show (25 : Nat) = 5 * 5 from by decide,
        ofNatF_mul, ofNatF_mul]
  have en : (ofNatF (R := R) 37 / ofNatF 100) * (ofNatF 37 / ofNatF 100) = ofNatF 1369 / ofNatF 10000 := by
    rw [div_mul_div _ _ _ _ h100_ne h100_ne,
        show (1369 : Nat) = 37 * 37 from by decide, show (10000 : Nat) = 100 * 100 from by decide,
        ofNatF_mul, ofNatF_mul]
  have et1 : (ofNatF (R := R) 1369 / ofNatF 10000) / (ofNatF 144 / ofNatF 25) = ofNatF 1369 / ofNatF 57600 := by
    rw [div_div_div _ _ _ _ h10000_ne h144_ne h25_ne]
    apply div_eq_div_of_mul (mul_ne_zero h10000_ne h144_ne) h57600_ne
    rw [← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul,
        show (1369 * 25) * 57600 = 1369 * (10000 * 144) from by decide]
  have et2 : 1 - (ofNatF (R := R) 59 / ofNatF 100) / ofNatF 2 = ofNatF 141 / ofNatF 200 := by
    have h200_sub : ofNatF (R := R) 200 - ofNatF 59 = ofNatF 141 := by
      rw [show (200 : Nat) = 141 + 59 from by decide, ofNatF_add, add_sub_cancel]
    rw [div_div _ _ _ h100_ne h2_ne, ← ofNatF_mul, show (100 * 2 : Nat) = 200 from by decide,
        sub_div _ _ _ h200_ne, OrderedField.one_mul, h200_sub]
  have h_rhs_lt : ofNatF (R := R) 1369 / ofNatF 57600 + ofNatF 141 / ofNatF 200 < ofNatF 3 / ofNatF 4 := by
    rw [div_add_div _ _ _ _ h57600_ne h200_ne]
    rw [← ofNatF_mul, ← ofNatF_mul, ← ofNatF_add, ← ofNatF_mul]
    exact rat_lt_rat (by omega) (by omega) (by decide)
  have h_rhs_eq : ((ofNatF (R := R) 37 / ofNatF 100) * (ofNatF 37 / ofNatF 100)) /
      ((ofNatF 12 / ofNatF 5) * (ofNatF 12 / ofNatF 5)) +
      (1 - (ofNatF 59 / ofNatF 100) / ofNatF 2) = ofNatF 1369 / ofNatF 57600 + ofNatF 141 / ofNatF 200 := by
    rw [ed, en, et1, et2]
  rw [h_rhs_eq] at hsum
  exact lt_trans hsum h_rhs_lt

end Counterexample

end GaugedCp1Spectrum
