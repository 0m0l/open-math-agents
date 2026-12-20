import OMAStatements.S_mo_321684
open OMA.S_mo_321684 Set
namespace OriginShear
/- Complex triangular variant of the shear constructions indexed by wiki
#32646 (GenericCoords.shear_equiv) and #897260 (OMA.S_mo_477263.shear). -/
private noncomputable def shear (x : U) : V ≃ₗ[ℂ] V where
  toFun v := (v.1 + (x.val)⁻¹*v.2,v.2)
  invFun v := (v.1 - (x.val)⁻¹*v.2,v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by ext <;> simp [mul_add] <;> ring
  map_smul' c v := by ext <;> simp [smul_eq_mul,mul_add] <;> ring
end OriginShear
open OriginShear in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321684.main) := by
  intro H
  have hrec : Continuous (fun p : U × V => (p.1.val)⁻¹) :=
    (continuous_subtype_val.comp continuous_fst).inv₀ fun p => p.1.property
  obtain ⟨a,b,ha,hb,hπ,hglue⟩ := H shear
    ((continuous_snd.fst.add (hrec.mul continuous_snd.snd)).prodMk continuous_snd.snd)
    ((continuous_snd.fst.sub (hrec.mul continuous_snd.snd)).prodMk continuous_snd.snd)
    (fun x z => by simp [shear]) (fun x v => rfl)
  let A (x : ℂ) := (a x 1).1
  let B (x : ℂ) := (b x 1).1
  have hA : Continuous A := (ha.comp (continuous_id.prodMk (continuous_const (y := (1:ℂ))))).fst
  have hB : Continuous B := (hb.comp (continuous_id.prodMk (continuous_const (y := (1:ℂ))))).fst
  have he : (fun x : ℂ => x*(B x-A x)) = fun _ => (1:ℂ) := by
    apply Continuous.ext_on (dense_compl_singleton (0:ℂ)) (continuous_id.mul (hB.sub hA)) continuous_const
    intro x hx
    have hne : x ≠ 0 := hx
    have h := congrArg Prod.fst (hglue ⟨x,hne⟩ 1)
    change A x + x⁻¹*(a x 1).2 = B x at h
    rw [(hπ x 1).1,mul_one] at h
    change x*(B x - A x) = 1
    rw [← h]
    field_simp
    ring
  simpa using congrFun he 0
