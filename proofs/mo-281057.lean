import OMAStatements.S_mo_281057
import Mathlib

open OMA.S_mo_281057 in
theorem OMA.solution : type_of% @OMA.S_mo_281057.main := by
  rintro Z _ hZ ⟨x, hp, hpp⟩ ⟨y, hq, hqp⟩ a b ha hb hab
  intro n
  have hpp' : (0 : ℝ) < hp := hpp
  have hqp' : (0 : ℝ) < hq := hqp
  set d := dist x y with hd
  have hK : K (x, ⟨hp, hpp⟩) (y, ⟨hq, hqp⟩) = (d ^ 2 + hp ^ 2 + hq ^ 2) / (2 * hp * hq) := rfl
  have hKnn : 0 ≤ (d ^ 2 + hp ^ 2 + hq ^ 2) / (2 * hp * hq) := by positivity
  have hs : 0 < a * hq + b * hp := by
    rcases lt_or_eq_of_le ha with ha' | ha'
    · have := mul_pos ha' hqp'
      nlinarith [mul_nonneg hb hpp'.le]
    · subst ha'
      have hb' : 0 < b := by linarith
      nlinarith [mul_pos hb' hpp']
  have hin : 0 < a ^ 2 + 2 * a * b * ((d ^ 2 + hp ^ 2 + hq ^ 2) / (2 * hp * hq)) + b ^ 2 := by
    have h1 : 0 < a ^ 2 + b ^ 2 := by
      rcases lt_or_eq_of_le ha with ha' | ha'
      · nlinarith [sq_nonneg b]
      · subst ha'; nlinarith
    have h2 : 0 ≤ 2 * a * b * ((d ^ 2 + hp ^ 2 + hq ^ 2) / (2 * hp * hq)) := by positivity
    linarith
  have hn2 : n ^ 2 = a ^ 2 + 2 * a * b * ((d ^ 2 + hp ^ 2 + hq ^ 2) / (2 * hp * hq)) + b ^ 2 := by
    show Real.sqrt _ ^ 2 = _
    rw [hK]
    exact Real.sq_sqrt hin.le
  have hnpos : 0 < n := by
    show 0 < Real.sqrt _
    rw [hK]
    exact Real.sqrt_pos.2 hin
  set s := a * hq + b * hp with hsdef
  set t := b * hp / s with htdef
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [htdef, div_le_one hs]
    nlinarith [mul_nonneg ha hqp'.le]
  obtain ⟨mz, hm1, hm2, hm3⟩ := hZ x y t ht0 ht1
  set hm := n * hp * hq / s with hmdef
  have hmpos : 0 < hm := by positivity
  have claim : ∀ (D1 D2 hr : ℝ), 0 < hr →
      ((1 - t) * D1 + t * D2 - t * (1 - t) * d ^ 2 + hr ^ 2 + hm ^ 2) / (2 * hr * hm) =
        (a * ((D1 + hr ^ 2 + hp ^ 2) / (2 * hr * hp)) +
          b * ((D2 + hr ^ 2 + hq ^ 2) / (2 * hr * hq))) / n := by
    intro D1 D2 hr hrp
    have hmsq : hm ^ 2 = (a ^ 2 + 2 * a * b * ((d ^ 2 + hp ^ 2 + hq ^ 2) / (2 * hp * hq)) + b ^ 2)
        * hp ^ 2 * hq ^ 2 / s ^ 2 := by
      rw [← hn2, hmdef]
      field_simp
    rw [hmsq, hmdef, htdef]
    field_simp
    ring
  refine ⟨(mz, ⟨hm, hmpos⟩), ?_, ?_, ?_⟩
  · show (dist x mz ^ 2 + hp ^ 2 + hm ^ 2) / (2 * hp * hm) =
      (a + b * K (x, ⟨hp, hpp⟩) (y, ⟨hq, hqp⟩)) / n
    rw [hm1, hK]
    have e : (t * d) ^ 2 = (1 - t) * 0 + t * d ^ 2 - t * (1 - t) * d ^ 2 := by ring
    rw [e, claim 0 (d ^ 2) hp hpp']
    congr 1
    field_simp
    ring
  · show (dist y mz ^ 2 + hq ^ 2 + hm ^ 2) / (2 * hq * hm) =
      (a * K (x, ⟨hp, hpp⟩) (y, ⟨hq, hqp⟩) + b) / n
    rw [hm2, hK]
    have e : ((1 - t) * d) ^ 2 = (1 - t) * d ^ 2 + t * 0 - t * (1 - t) * d ^ 2 := by ring
    rw [e, claim (d ^ 2) 0 hq hqp']
    congr 1
    field_simp
    ring
  · rintro ⟨z, hr, hrp⟩
    have hrp' : (0 : ℝ) < hr := hrp
    show (dist z mz ^ 2 + hr ^ 2 + hm ^ 2) / (2 * hr * hm) ≤
      (a * ((dist z x ^ 2 + hr ^ 2 + hp ^ 2) / (2 * hr * hp)) +
        b * ((dist z y ^ 2 + hr ^ 2 + hq ^ 2) / (2 * hr * hq))) / n
    rw [← claim (dist z x ^ 2) (dist z y ^ 2) hr hrp']
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [hm3 z]
