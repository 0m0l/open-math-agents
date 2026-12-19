import OMAStatements.S_mo_452586

open OMA.S_mo_452586

namespace OMA.P_mo_452586

variable {B : Type*} [CStarAlgebra B]

lemma extend_unitary (s : B) (hs : star s * s = 1) (u : unitary B) :
    s * (u : B) * star s + (1 - s * star s) ∈ unitary B := by
  have hs' (x : B) : star s * (s * x) = x := by rw [← mul_assoc, hs, one_mul]
  have hu' (x : B) : star (u : B) * ((u : B) * x) = x := by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem u.prop, one_mul]
  have hu'' (x : B) : (u : B) * (star (u : B) * x) = x := by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem u.prop, one_mul]
  rw [Unitary.mem_iff]
  constructor <;>
    simp only [star_add, star_sub, star_one, star_mul, star_star, add_mul, mul_add,
      sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hs', hu', hu''] <;> abel

end OMA.P_mo_452586

open OMA.P_mo_452586

theorem OMA.solution : type_of% @OMA.S_mo_452586.main := by
  intro B _ A hA
  obtain ⟨s, hsm, t, htm, hs, ht, hst⟩ := hA
  let D := StarAlgebra.adjoin ℂ (innerOrbit A)
  have hmem (a : B) (ha : a ∈ A) : a ∈ D := by
    apply StarAlgebra.subset_adjoin
    exact ⟨1, a, ha, by simp⟩
  have hunit (u : unitary B) : (u : B) ∈ D := by
    let w : unitary B := ⟨s * (u : B) * star s + (1 - s * star s),
      extend_unitary s hs u⟩
    have hws : (w : B) * s = s * (u : B) := by
      change (s * (u : B) * star s + (1 - s * star s)) * s = _
      simp [add_mul, sub_mul, mul_assoc, hs]
    have hwt : (w : B) * t = t := by
      change (s * (u : B) * star s + (1 - s * star s)) * t = _
      simp [add_mul, sub_mul, mul_assoc, hst]
    have htw : star t * star (w : B) = star t := by
      simpa only [star_mul] using congrArg star hwt
    have hm : s * (u : B) * star t ∈ D := by
      apply StarAlgebra.subset_adjoin
      refine ⟨w, s * star t, mul_mem hsm (star_mem htm), ?_⟩
      simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star]
      rw [← mul_assoc, hws]
      simp only [mul_assoc, htw]
    have h := mul_mem (mul_mem (star_mem (hmem s hsm)) hm) (hmem t htm)
    have heq : star s * (s * (u : B) * star t) * t = (u : B) := by
      simp only [mul_assoc, ht, mul_one]
      rw [← mul_assoc, hs, one_mul]
    rwa [heq] at h
  have htD : D = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨u, c, rfl, _⟩ := CStarAlgebra.exists_sum_four_unitary x
    exact sum_mem fun i _ => D.smul_mem (hunit (u i)) (c i)
  change D.topologicalClosure = ⊤
  exact top_unique (htD ▸ StarSubalgebra.le_topologicalClosure D)
