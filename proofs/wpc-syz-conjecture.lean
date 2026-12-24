import OMAStatements.S_wpc_syz_conjecture
import Mathlib
-- Credit: @pankajarm

namespace OMA.SYZAux
open OMA.S_wpc_syz_conjecture Manifold
open scoped Manifold ContDiff

abbrev Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * 1 + 1))) 1

instance sphCompact : CompactSpace Sph := Metric.sphere.compactSpace _ _

instance sphManifold : IsManifold (𝓡 (2 * 1)) ∞ Sph := IsManifold.of_le (n := ω) le_top

def rot : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![-v 1, v 0]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp

lemma sq_pos_of_ne (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) : 0 < v 0 * v 0 + v 1 * v 1 := by
  by_contra h
  apply hv
  have h0 : v 0 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
  ext i; fin_cases i <;> simp [h0, h1]

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def om (v w : E2) : ℝ := v 0 * w 1 - v 1 * w 0

noncomputable def volf (vs : Fin 1 → E2) : ℂ := by
  classical exact if vs 0 = 0 then 1 else -1

lemma volf_zero : volf (fun _ => 0) = 1 := by simp [volf]

lemma volf_ne (v : E2) (hv : v ≠ 0) : volf (fun _ => v) = -1 := by simp [volf, hv]

lemma om_symp : IsSymplecticForm om := by
  refine ⟨fun v w => by simp only [om]; ring, fun v hv => ⟨rot v, ?_⟩⟩
  have := sq_pos_of_ne v hv
  simp [rot, om]; nlinarith

lemma om_kahler : IsKahlerCompatible om rot := by
  refine ⟨fun v => ?_, fun v w => ?_, fun v hv => ?_⟩
  · ext i; fin_cases i <;> simp [rot]
  · simp [rot, om]; ring
  · have := sq_pos_of_ne v hv
    simp [rot, om]; nlinarith

noncomputable def cy : CalabiYau 1 Sph where
  omega _ := om
  J _ := rot
  vol _ := volf
  symplectic _ := om_symp
  kahler _ := om_kahler
  volume_ne_zero _ := ⟨fun _ => (0 : E2), by rw [volf_zero]; simp⟩

end OMA.SYZAux

open OMA.SYZAux Manifold in
open scoped Manifold ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_syz_conjecture.main) := by
  intro h
  obtain ⟨F, -⟩ := h 1 Sph cy
  let _ := F.topB
  let _ := F.chartB
  let _ := F.manB
  let x : Sph := ⟨EuclideanSpace.single 0 1, by simp⟩
  let f : E2 →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv (𝓡 (2 * 1)) (𝓡 1) F.π x
  have hker : LinearMap.ker (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have h1 := F.special (F.π x) x rfl (fun _ => (0 : E2)) (fun _ => map_zero f) (by simp only [cy]; rw [volf_zero]; simp)
  have h2 := F.special (F.π x) x rfl (fun _ => v) (fun _ => LinearMap.mem_ker.mp hv) (by simp only [cy]; rw [volf_ne v hv0]; simp)
  simp only [cy] at h1 h2
  rw [volf_zero] at h1
  rw [volf_ne v hv0] at h2
  simp at h1 h2
  rw [← h1] at h2
  exact Real.pi_ne_zero h2
