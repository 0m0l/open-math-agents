import OMAStatements.S_arxiv_2508_18895
import Mathlib

namespace OMA.P_arxiv_2508_18895

open OMA.S_arxiv_2508_18895

lemma cw_iff (p q a b r s : ℤ) (hp : 0 < p) (hq : 0 < q) :
    conformalWeight p q a b = conformalWeight p q r s ↔
      (q * a - p * b) ^ 2 = (q * r - p * s) ^ 2 := by
  unfold conformalWeight
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hd : (4 * (p : ℚ) * (q : ℚ)) ≠ 0 := by positivity
  rw [div_left_inj' hd, sub_left_inj]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

lemma uniq_aux (p q : ℤ) (hq : 0 < q) (hpq : IsCoprime p q)
    (b1 b2 c1 c2 : ℤ) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ q) (hc2 : 1 ≤ c2) (hc2' : c2 ≤ q)
    (h : q * b1 - p * b2 = q * c1 - p * c2) : b1 = c1 ∧ b2 = c2 := by
  have hd : q ∣ p * (b2 - c2) := ⟨b1 - c1, by linarith⟩
  have hd2 : q ∣ b2 - c2 := hpq.symm.dvd_of_dvd_mul_left hd
  have hlt : |b2 - c2| < q := by
    rw [abs_lt]
    constructor <;> linarith
  have h0 := Int.eq_zero_of_abs_lt_dvd hd2 hlt
  have e2 : b2 = c2 := by linarith
  refine ⟨?_, e2⟩
  subst e2
  have : q * b1 = q * c1 := by linarith
  exact mul_left_cancel₀ hq.ne' this

theorem solution_main : type_of% @OMA.S_arxiv_2508_18895.main := by
  intro p q hp hq hpq r s _ _
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨u, v, huv⟩ := hpq
  set m : ℤ := |q * r - p * s| with hm
  have hm0 : 0 ≤ m := abs_nonneg _
  set k : ℤ := (-m * u - 1) / q with hk
  have hdiv := Int.mul_ediv_add_emod (-m * u - 1) q
  have hmod0 : 0 ≤ (-m * u - 1) % q := Int.emod_nonneg _ hq0.ne'
  have hmodlt : (-m * u - 1) % q < q := Int.emod_lt_of_pos _ hq0
  set a2 : ℤ := (-m * u - 1) % q + 1 with ha2
  have ha2' : a2 = -m * u - q * k := by rw [ha2]; linarith
  set a1 : ℤ := m * v - p * k with ha1
  have hkey : q * a1 - p * a2 = m := by
    rw [ha2', ha1]
    linear_combination m * huv
  have hsq : (q * a1 - p * a2) ^ 2 = (q * r - p * s) ^ 2 := by
    rw [hkey, hm, sq_abs]
  have h12 : 1 ≤ a2 := by rw [ha2]; linarith
  have h22 : a2 ≤ q := by rw [ha2]; linarith
  have h11 : 1 ≤ a1 := by
    by_contra hcon
    rw [not_le] at hcon
    have : q * a1 ≤ 0 := by nlinarith
    nlinarith
  refine ⟨(a1, a2), ⟨h11, h12, h22, by simp only; linarith, ?_⟩, ?_⟩
  · exact (cw_iff p q a1 a2 r s hp0 hq0).2 hsq
  · rintro ⟨b1, b2⟩ ⟨hb1, hb2, hb2', hle, hcw⟩
    simp only at hb1 hb2 hb2' hle hcw
    have hs := (cw_iff p q b1 b2 r s hp0 hq0).1 hcw
    rw [sq_eq_sq_iff_abs_eq_abs] at hs
    have hnn : 0 ≤ q * b1 - p * b2 := by linarith
    rw [abs_of_nonneg hnn] at hs
    have heq : q * b1 - p * b2 = q * a1 - p * a2 := by rw [hkey, hs]
    obtain ⟨e1, e2⟩ := uniq_aux p q hq0 ⟨u, v, huv⟩ b1 b2 a1 a2 hb2 hb2' h12 h22 heq
    rw [e1, e2]

end OMA.P_arxiv_2508_18895

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_18895.main :=
  OMA.P_arxiv_2508_18895.solution_main
