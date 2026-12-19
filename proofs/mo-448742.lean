import OMAStatements.S_mo_448742
import Mathlib

open OMA.S_mo_448742

theorem OMA.solution : type_of% @OMA.S_mo_448742.main := by
  classical
  intro E I _ _ hi D r hex
  let i := Classical.choice hi
  let P : Submodule ℂ D := { carrier := {u | ∀ j, r u j = r u i}
                             zero_mem' := by simp
                             add_mem' := by intro a b ha hb j; simpa using congrArg₂ (· + ·) (ha j) (hb j)
                             smul_mem' := by intro c a ha j; simpa using congrArg (c • ·) (ha j) }
  let m := sInf (cutoffNorm r)
  obtain ⟨a, ha⟩ := hex
  have hm : 0 ≤ m := le_csInf ⟨‖a‖, a, ha, rfl⟩ (by rintro t ⟨u, _, rfl⟩; exact norm_nonneg _)
  let f : P →ₗ[ℂ] ℂ := (m : ℂ) • (((LinearMap.proj i).comp r).comp P.subtype)
  have hf (v : P) : ‖f v‖ ≤ 1 * ‖v‖ := by
    change ‖(m : ℂ) * r v.val i‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm, one_mul]
    by_cases h : r v.val i = 0
    · simp [h]
    have hv : ∀ j, r v.val j = r v.val i := v.property
    have hb : m ≤ ‖(r v.val i)⁻¹ • v.val‖ := csInf_le (a := ‖(r v.val i)⁻¹ • v.val‖) (s := cutoffNorm r) ⟨0, by rintro t ⟨u, _, rfl⟩; exact norm_nonneg _⟩ ⟨(r v.val i)⁻¹ • v.val, by intro j; simp [hv j, h], rfl⟩
    rw [norm_smul, norm_inv] at hb
    exact (le_div_iff₀ (norm_pos_iff.mpr h)).mp (by simpa [div_eq_inv_mul] using hb)
  let g := f.mkContinuous 1 hf
  obtain ⟨k, hk, hkn⟩ := exists_extension_norm_eq P g
  obtain ⟨L, hL, hn⟩ := exists_extension_norm_eq D k
  refine ⟨L, hn.trans_le (hkn.trans_le (f.mkContinuous_norm_le zero_le_one hf)), ?_⟩
  intro u hu
  let v : P := ⟨u, fun j => (hu j).trans (hu i).symm⟩
  rw [hL, show k u = g v from hk v]
  change (m : ℂ) * r u i = _
  simp [hu, m]
