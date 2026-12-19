import OMAStatements.S_mo_211815

open Finset OMA.S_mo_211815
open scoped BigOperators

namespace HarrisBlocks

theorem edgeFlux (p q : ℝ) (hnorm : p + q = 1)
    (w : ℕ → ℝ) (h : Balance p q w) : ∀ n, q * w (n + 1) = p * w n := by
  intro n
  induction n with
  | zero =>
      have h0 := h.1
      linear_combination -h0 - w 0 * hnorm
  | succ n ih =>
      have hm := h.2 n
      linear_combination -hm + ih - w (n + 1) * hnorm

theorem geometric_form (p q : ℝ) (hq : 0 < q) (hnorm : p + q = 1)
    (w : ℕ → ℝ) (h : Balance p q w) :
    ∀ n, w n = (p / q) ^ n * w 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have he : w (n + 1) = (p / q) * w n := by
        rw [div_mul_eq_mul_div]
        apply (eq_div_iff hq.ne').2
        simpa [mul_comm] using edgeFlux p q hnorm w h n
      rw [he, ih, pow_succ]
      ring

theorem cannot_normalize (p q : ℝ) (hq : 0 < q) (hnorm : p + q = 1)
    (hpq : q ≤ p) (w : ℕ → ℝ) (h : Balance p q w) (hnn : ∀ n, 0 ≤ w n) :
    ¬ HasSum w 1 := by
  intro hs
  have hgeo := geometric_form p q hq hnorm w h
  have h1 : 1 ≤ p / q := (le_div_iff₀ hq).2 (by simpa using hpq)
  have h0 : 0 < w 0 := by
    by_contra! hzero
    have hzero' : w 0 = 0 := le_antisymm hzero (hnn 0)
    have hw : w = 0 := funext fun n => by simp [hgeo n, hzero']
    rw [hw] at hs
    have hv := hs.tsum_eq
    simp at hv
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / w 0)
  have hlarge : (1 : ℝ) < (n : ℝ) * w 0 := (div_lt_iff₀ h0).1 hn
  have hsum := hs.summable.sum_le_tsum (range n) (fun i _ => hnn i)
  rw [hs.tsum_eq] at hsum
  have hLower : (n : ℝ) * w 0 ≤ ∑ i ∈ range n, w i := by
    calc
      _ = ∑ _i ∈ range n, w 0 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        rw [hgeo i]
        simpa using (mul_le_mul_of_nonneg_right (one_le_pow₀ h1) h0.le :
          1 * w 0 ≤ (p / q) ^ i * w 0)
  exact (not_lt_of_ge (hLower.trans hsum)) hlarge

theorem normalized_geometric (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q)
    (hnorm : p + q = 1) (hpq : p < q) :
    let w := fun n : ℕ => (1 - p / q) * (p / q) ^ n
    (∀ n, 0 ≤ w n) ∧ Balance p q w ∧ HasSum w 1 := by
  dsimp only
  let r := p / q
  have hr0 : 0 ≤ r := div_nonneg hp hq.le
  have hr1 : r < 1 := (div_lt_iff₀ hq).2 (by simpa using hpq)
  have hprod : q * r = p := by
    dsimp [r]
    field_simp
  have hflux (n : ℕ) : q * ((1 - r) * r ^ (n + 1)) = p * ((1 - r) * r ^ n) := by
    rw [pow_succ]
    calc
      _ = (q * r) * ((1 - r) * r ^ n) := by ring
      _ = _ := by rw [hprod]
  refine ⟨fun n => mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr0 n), ⟨?_, ?_⟩, ?_⟩
  · change _ = q * ((1 - r) * r ^ 0 + (1 - r) * r ^ 1)
    linear_combination -(hflux 0) - ((1 - r) * r ^ 0) * hnorm
  · intro n
    change (1 - r) * r ^ (n + 1) = p * ((1 - r) * r ^ n) + q * ((1 - r) * r ^ (n + 2))
    linear_combination hflux n - hflux (n + 1) - ((1 - r) * r ^ (n + 1)) * hnorm
  · have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (1 - r)
    simpa [mul_inv_cancel₀ (sub_ne_zero.mpr hr1.ne.symm)] using hgeom

theorem unique_geometric (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q)
    (hnorm : p + q = 1) (hpq : p < q) (w : ℕ → ℝ) (h : Balance p q w)
    (hs : HasSum w 1) :
    ∀ n, w n = (1 - p / q) * (p / q) ^ n := by
  let r := p / q
  have hr0 : 0 ≤ r := div_nonneg hp hq.le
  have hr1 : r < 1 := (div_lt_iff₀ hq).2 (by simpa using hpq)
  have hz : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne.symm
  have hw := funext (geometric_form p q hq hnorm w h)
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_right (w 0)
  change HasSum (fun n => r ^ n * w 0) ((1 - r)⁻¹ * w 0) at hgeom
  rw [← hw] at hgeom
  have he := hgeom.tsum_eq.symm.trans hs.tsum_eq
  have hw0 : w 0 = 1 - r := by
    calc
      _ = (1 - r) * ((1 - r)⁻¹ * w 0) := by
        rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
      _ = _ := by rw [he, mul_one]
  intro n
  rw [geometric_form p q hq hnorm w h n, hw0, mul_comm]

theorem midpoint_hit_formula (K : ℕ) (hK : 0 < K) (a : ℕ → ℝ)
    (h0 : a 0 = 1) (hEnd : a K = 0)
    (hstep : ∀ n, n + 1 < K → 2 * a (n + 1) = a n + a (n + 2)) :
    ∀ i ≤ K, a i = 1 - (i : ℝ) / K := by
  have hdiff : ∀ n < K, a (n + 1) - a n = a 1 - a 0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
        intro hn
        have hp := ih (by omega)
        have hw := hstep n hn
        linarith
  have hline : ∀ n ≤ K, a n = a 0 + (n : ℝ) * (a 1 - a 0) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
        intro hn
        have hp := ih (by omega)
        have hw := hdiff n (by omega)
        push_cast
        linarith
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hSlope : a 1 - a 0 = -(1 : ℝ) / K := by
    apply (eq_div_iff hK'.ne').2
    have hEdge := hline K le_rfl
    rw [h0, hEnd] at hEdge
    rw [h0]
    linarith
  intro i hi
  rw [hline i hi, hSlope, h0]
  ring


end HarrisBlocks

open HarrisBlocks

theorem OMA.solution : type_of% @OMA.S_mo_211815.main := by
  exact ⟨geometric_form, cannot_normalize, normalized_geometric,
    unique_geometric, midpoint_hit_formula⟩
