import OMAStatements.S_mo_352366
import Mathlib
open OMA.S_mo_352366 in
theorem OMA.solution : type_of% @OMA.S_mo_352366.main := by
  intro V E _ _ _ _ src tgt w
  classical
  let G : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E :=
    { toFun := fun φ => WithLp.toLp 2 (grad src tgt φ)
      map_add' := by
        intro a b; ext e; simp [grad]; ring
      map_smul' := by
        intro c a; ext e; simp [grad]; ring }
  let K := LinearMap.range G
  let w' : EuclideanSpace ℝ E := WithLp.toLp 2 w
  obtain ⟨φ, hφ⟩ := K.starProjection_apply_mem w'
  have horth := K.sub_starProjection_mem_orthogonal w'
  rw [← hφ] at horth
  refine ⟨fun e => w e - grad src tgt φ e, grad src tgt φ, ?_, ⟨φ, rfl⟩, by funext e; simp⟩
  intro x
  have h0 := (Submodule.mem_orthogonal' K _).1 horth (G (Pi.single x 1)) ⟨_, rfl⟩
  have e1 : ∀ e, grad src tgt (Pi.single x (1 : ℝ)) e =
      (if tgt e = x then 1 else 0) - (if src e = x then 1 else 0) := by
    intro e; simp [grad, Pi.single_apply]
  rw [← h0]
  simp only [G, w', LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, WithLp.ofLp_sub,
    Pi.sub_apply, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  simp only [div, e1]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring
