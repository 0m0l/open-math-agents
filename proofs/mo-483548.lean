import OMAStatements.S_mo_483548
namespace OMA.P_mo_483548
open OMA.S_mo_483548

lemma unit_two {x : ZMod 2} (h : IsUnit x) : x = 1 := by
  revert h; revert x; decide

lemma one_unit : IsUnit (1 : ZMod 2) := isUnit_one

lemma comp_mem_torus : companion (ZMod 2) ∈ torusPoints (ZMod 2) := by
  refine ⟨?_, rfl⟩
  have : (companion (ZMod 2)).det = 1 := by decide
  rw [this]; exact isUnit_one

lemma comp_mem_cent : companion (ZMod 2) ∈ centralizerPoints (ZMod 2) := by
  refine ⟨comp_mem_torus.1, ?_⟩
  intro B _ f Y hY
  have : (companion (ZMod 2)).map f = companion B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [companion]
  rw [this]; exact hY.2.symm

lemma key : ∀ (P : Mat₂ (ZMod 2)) (a b : ZMod 2), P.det = 1 →
    companion (ZMod 2) * P = P * !![a, 0; 0, b] → False := by
  unfold companion; decide

end OMA.P_mo_483548

open OMA.S_mo_483548 OMA.P_mo_483548

/-- Over F₂ the companion matrix C centralizes the torus but is not conjugate to a unit diagonal
matrix (only the identity), and the unipotent [[1,1],[0,1]] is invertible but fails to commute with C. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483548.main) := by
  intro h
  rcases h with h1 | ⟨P, hP, h2⟩
  · have hX : (!![1, 1; 0, 1] : Mat₂ (ZMod 2)) ∈ centralizerPoints (ZMod 2) := by
      rw [h1 (ZMod 2) (RingHom.id _)]
      have : (!![1, 1; 0, 1] : Mat₂ (ZMod 2)).det = 1 := by decide
      rw [this]; exact isUnit_one
    have := hX.2 (ZMod 2) (RingHom.id _) _ comp_mem_torus
    simp only [RingHom.coe_id, Matrix.map_id] at this
    revert this; unfold companion; decide
  · obtain ⟨_, a, b, hab⟩ := (h2 (ZMod 2) (RingHom.id _) _).1 comp_mem_cent
    simp only [RingHom.coe_id, Matrix.map_id] at hab
    exact key P a b (unit_two hP) hab
