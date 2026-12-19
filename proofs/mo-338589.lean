import OMAStatements.S_mo_338589
import Mathlib

open MeasureTheory Set
open OMA.S_mo_338589

private theorem line_length (x v : ℝ × ℝ) :
    (¬ IntegrableOn (fun t : ℝ => Real.exp ((x.1 + t * v.1) - (x.2 + t * v.2)^2)) (Ici 0)) ↔
      v.2 = 0 ∧ 0 ≤ v.1 := by
  refine ⟨fun hn => ?_, ?_⟩
  · by_cases hy : v.2 = 0
    · refine ⟨hy, le_of_not_gt fun ha => hn ?_⟩
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi ha 0).const_mul (Real.exp (x.1 - x.2 ^ 2))) (fun t _ => ?_) measurableSet_Ioi
      rw [hy]
      simp only [mul_zero, add_zero, ← Real.exp_add]
      ring_nf
    · refine (hn (((integrable_cexp_quadratic' (b := ((-v.2 ^ 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; exact neg_neg_of_pos (sq_pos_of_ne_zero hy)) ((v.1 - 2 * x.2 * v.2 : ℝ) : ℂ) ((x.1 - x.2 ^ 2 : ℝ) : ℂ)).norm.congr (.of_forall fun t => ?_)).integrableOn)).elim
      simp only [Complex.norm_exp]
      norm_cast
      ring_nf
  · rintro ⟨hy,hx⟩ h
    have hlow : IntegrableOn (fun _ : ℝ => Real.exp (x.1 - x.2 ^ 2)) (Ici 0) := by
      apply h.mono' stronglyMeasurable_const.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      rw [hy, mul_zero, add_zero]
      linarith [mul_nonneg (show 0 ≤ t from ht) hx]
    have hh := (integrableOn_const_iff).mp hlow
    simp [Real.volume_Ici, Real.exp_ne_zero] at hh

theorem OMA.solution : type_of% @OMA.S_mo_338589.main := by
  constructor
  · intro n hn he
    obtain ⟨e,hc,⟨hi,hs⟩,hm⟩ := he
    have hcomm (a b : (Fin (n-1) → ℝ) × ℝ) : halfMul n a b = halfMul n b a := by
      obtain ⟨u,rfl⟩ := hs a
      obtain ⟨v,rfl⟩ := hs b
      rw [← hm, ← hm, add_comm]
    by_cases hn1 : n = 1
    · subst n
      let q : (ℝ × ℝ) →+ ℝ := AddMonoidHom.mk' (fun p => (e p).2) (fun a b => by simpa [halfMul] using congrArg Prod.snd (hm a b))
      have hq : Continuous q := hc.snd
      let L := q.toRealLinearMap hq
      have hL : Function.Injective L.toLinearMap := by
        intro a b h
        apply hi
        apply Prod.ext _ h
        funext i
        have hi' := i.isLt
        omega
      have h := LinearMap.finrank_le_finrank_of_injective hL
      norm_num [Module.finrank_prod] at h
    · have hn2 : 2 ≤ n := by omega
      let i : Fin (n-1) := ⟨0, by omega⟩
      have h := congrArg (fun z : (Fin (n-1) → ℝ) × ℝ => z.1 i)
        (hcomm (fun _ => 0, 1) (fun _ => 1, 0))
      have hexp : Real.exp 1 = 1 := by simpa [halfMul] using h
      exact (ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)) hexp
  · intro B hs hp
    let f := fun p : ℝ × ℝ => Real.exp (p.1 - p.2 ^ 2)
    refine ⟨f, by unfold f; fun_prop, fun _ => Real.exp_pos _, ?_⟩
    intro x
    let u : ℝ × ℝ := (1,0)
    have hu : 0 < B u u := hp u (by norm_num [u])
    let r := Real.sqrt (B u u)
    have hr : 0 < r := Real.sqrt_pos.2 hu
    have hr2 : r ^ 2 = B u u := Real.sq_sqrt hu.le
    have hb (s : ℝ) : B (s • u) (s • u) = s ^ 2 * B u u := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hf (v : ℝ × ℝ) : (¬ IntegrableOn (fun t : ℝ => f (x + t • v)) (Ici 0)) ↔ v.2 = 0 ∧ 0 ≤ v.1 := line_length x v
    refine ⟨r⁻¹ • u, ⟨?_, (hf _).mpr ⟨by simp [u], by simpa [u] using inv_nonneg.mpr hr.le⟩⟩, ?_⟩
    · rw [hb, ← hr2]
      field_simp
    · intro v hv
      obtain ⟨hy,hx⟩ := (hf v).mp hv.2
      have he : v = v.1 • u := by ext <;> simp [u,hy]
      have hh := hv.1
      rw [he, hb, ← hr2] at hh
      have hprod : v.1 * r = 1 := by
        have hnn := mul_nonneg hx hr.le
        have hsq : (v.1 * r)^2 = 1 := by rw [mul_pow, hh]
        nlinarith
      have hv1 : v.1 = r⁻¹ := by simpa using (eq_div_iff hr.ne').mpr hprod
      rw [he, hv1]
