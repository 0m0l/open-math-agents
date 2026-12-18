import OMAStatements.S_mo_68330

open OMA.S_mo_68330

namespace OMA.P_mo_68330

def permutationRepresentation :
    Representation ℤ (Equiv.Perm (Fin 3)) (Fin 3 → ℤ) where
  toFun g :=
    { toFun := fun f i => f (g⁻¹ i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext i
    change f ((g * h)⁻¹ i) = f (h⁻¹ (g⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

def cycle : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

lemma cycle_cube : cycle ^ 3 = 1 := by
  ext i
  fin_cases i <;> decide

def witness (i : Fin 3) : ℤ :=
  if i = 0 then 1 else 0

lemma cycle_moves_witness : permutationRepresentation cycle witness ≠ witness := by
  intro h
  have h0 : (0 : ℤ) = 1 := congrFun h 0
  omega

lemma det_eq_one_of_cube {G : Type} [Group G] {d : ℕ}
    (V : Representation ℝ G (Fin d → ℝ)) (g : G) (hg : g ^ 3 = 1) :
    LinearMap.det (V g) = 1 := by
  let detRep : G →* ℝ := LinearMap.det.comp V
  change detRep g = 1
  have hc : detRep g ^ 3 = 1 := by rw [← map_pow, hg, map_one]
  apply (Odd.pow_injective (show Odd 3 from ⟨1, rfl⟩))
  simpa only [one_pow] using hc

end OMA.P_mo_68330

open OMA.P_mo_68330

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68330.main) := by
  intro h
  obtain ⟨d, V, W, A, e, he⟩ :=
    h (Equiv.Perm (Fin 3)) (Fin 3 → ℤ) permutationRepresentation
  have hV := det_eq_one_of_cube V cycle cycle_cube
  have hW := det_eq_one_of_cube W cycle cycle_cube
  apply cycle_moves_witness
  simpa [orientationAction, hV, hW] using he cycle witness
