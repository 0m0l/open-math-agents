import OMAStatements.S_mo_419161
import Mathlib
-- Credit: @pankajarm
namespace OMA.X217w8F

def zEnd (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
    [DistribMulAction G V] [SMulCommClass k G V] (z : G) : V →ₗ[k] V where
  toFun v := z • v
  map_add' := smul_add z
  map_smul' c v := (smul_comm c z v).symm

theorem zEnd_apply (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
    [DistribMulAction G V] [SMulCommClass k G V] (z : G) (v : V) :
    zEnd k G V z v = z • v := rfl

end OMA.X217w8F

theorem OMA.solution : type_of% @OMA.S_mo_419161.main := by
  intro k G V _ _ _ _ _ _ _ _ _ hirr z hz
  rw [Semigroup.mem_center_iff] at hz
  set T := OMA.X217w8F.zEnd k G V z with hT
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have hstab : ∀ (g : G) (x : Module.End.eigenspace T c), g • (x : V) ∈ Module.End.eigenspace T c := by
    intro g x
    have hx : z • (x : V) = c • (x : V) := Module.End.mem_eigenspace_iff.mp x.2
    rw [Module.End.mem_eigenspace_iff]
    change z • g • (x : V) = _
    rw [← mul_smul, ← hz g, mul_smul, hx, (smul_comm c g (x : V)).symm]
  have hall : ∀ v : V, z • v = c • v := by
    rcases hirr _ hstab with h | h
    · have h1 : w ∈ Module.End.eigenspace T c :=
        Module.End.mem_eigenspace_iff.mpr hw.apply_eq_smul
      rw [h, Submodule.mem_bot] at h1
      exact absurd h1 hw.2
    · intro v
      have hv : v ∈ Module.End.eigenspace T c := h ▸ Submodule.mem_top
      exact (Module.End.mem_eigenspace_iff.mp hv : _)
  refine ⟨c, ?_, hall, ?_⟩
  · rintro rfl
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply hv
    have h0 : z • v = 0 := by rw [hall, zero_smul]
    calc v = z⁻¹ • z • v := by rw [inv_smul_smul]
      _ = 0 := by rw [h0, smul_zero]
  · intro v
    rw [hall]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
