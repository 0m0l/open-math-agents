import OMAStatements.S_mo_316555
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_316555

namespace OMA.S_mo_316555

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev Mat (R : Type) := Fin 4 → R

private def determinant {R : Type} [CommRing R] (x : Mat R) : R :=
  x 0 * x 3 - x 1 * x 2

private def pairing {R : Type} [CommRing R] (u x : Mat R) : R :=
  u 0 * x 3 + x 0 * u 3 - (u 1 * x 2 + x 1 * u 2)

private noncomputable def detForm : QuadraticForm ℚ_[2] (Mat ℚ_[2]) :=
  QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 3) -
    QuadraticMap.linMulLin (LinearMap.proj 1) (LinearMap.proj 2)

private theorem detForm_apply (x : Mat ℚ_[2]) : detForm x = determinant x := rfl

private theorem detForm_polar (x y : Mat ℚ_[2]) :
    QuadraticMap.polar detForm x y = pairing x y := by
  simp only [QuadraticMap.polar, detForm_apply, determinant, pairing, Pi.add_apply]
  ring

private theorem pairing_nondegenerate {R : Type} [CommRing R] (x : Mat R)
    (h : ∀ y, pairing x y = 0) : x = 0 := by
  funext i
  fin_cases i
  · simpa [pairing] using h ![0, 0, 0, 1]
  · simpa [pairing] using h ![0, 0, 1, 0]
  · simpa [pairing] using h ![0, 1, 0, 0]
  · simpa [pairing] using h ![1, 0, 0, 0]

/-- Left multiplication by the determinant-one matrix with rows (0, -1), (1, 0). -/
private noncomputable def turn : Mat ℚ_[2] ≃ₗ[ℚ_[2]] Mat ℚ_[2] where
  toFun x := ![-x 2, -x 3, x 0, x 1]
  invFun x := ![x 2, x 3, -x 0, -x 1]
  left_inv x := by
    funext i
    fin_cases i <;> simp
  right_inv x := by
    funext i
    fin_cases i <;> simp
  map_add' x y := by
    funext i
    fin_cases i <;> simp [add_comm]
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [mul_neg]

private theorem turn_isometry (x : Mat ℚ_[2]) : detForm (turn x) = detForm x := by
  simp [turn, detForm_apply, determinant]
  ring

private theorem turn_integral (x : Mat ℚ_[2]) : InLattice (turn x) ↔ InLattice x := by
  constructor
  · intro h i
    fin_cases i
    · simpa [turn] using h 2
    · simpa [turn] using h 3
    · simpa [turn] using h 0
    · simpa [turn] using h 1
  · intro h i
    fin_cases i
    · simpa [turn] using h 2
    · simpa [turn] using h 3
    · simpa [turn] using h 0
    · simpa [turn] using h 1

private def mapEntries {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : Mat R) : Mat S := fun i => f (x i)

private theorem map_determinant {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : Mat R) : f (determinant x) = determinant (mapEntries f x) := by
  simp [determinant, mapEntries]

private theorem map_pairing {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x y : Mat R) : f (pairing x y) = pairing (mapEntries f x) (mapEntries f y) := by
  simp [pairing, mapEntries]

private noncomputable abbrev embed := mapEntries (PadicInt.Coe.ringHom (p := 2))
private noncomputable abbrev residue := mapEntries (PadicInt.toZMod (p := 2))

private theorem embed_integral (x : Mat ℤ_[2]) : InLattice (embed x) :=
  fun i => (x i).2

private theorem residue_surjective : Function.Surjective residue := by
  intro x
  have h : Function.Surjective (PadicInt.toZMod (p := 2)) := ZMod.ringHom_surjective _
  exact ⟨fun i => (h (x i)).choose, funext fun i => (h (x i)).choose_spec⟩

/-- Divide a nonzero direction by an entry of greatest norm. -/
private theorem normalize_direction (u : Mat ℚ_[2]) (hu : u ≠ 0) :
    ∃ (v : Mat ℤ_[2]) (k : Fin 4) (a : ℚ_[2]), v k = 1 ∧ a ≠ 0 ∧ u = a • embed v := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => ‖u i‖)
    Finset.univ_nonempty
  have hnorm (i : Fin 4) : ‖u i‖ ≤ ‖u k‖ := hk i (Finset.mem_univ i)
  have hk0 : u k ≠ 0 := by
    intro h
    apply hu
    funext i
    exact norm_le_zero_iff.mp (by simpa [h] using hnorm i)
  let v (i : Fin 4) : ℤ_[2] :=
    ⟨u i / u k, by rw [norm_div, div_le_one (norm_pos_iff.mpr hk0)]; exact hnorm i⟩
  refine ⟨v, k, u k, ?_, hk0, ?_⟩
  · apply Subtype.val_injective
    change u k / u k = 1
    exact div_self hk0
  · funext i
    change u i = u k * (u i / u k)
    field_simp

private theorem symmetry_smul (u : Mat ℚ_[2]) (hu : detForm u ≠ 0)
    (a : ℚ_[2]) (ha : a ≠ 0) :
    symmetry detForm (a • u) = symmetry detForm u := by
  funext x i
  simp only [symmetry, QuadraticMap.polar_smul_left, QuadraticMap.map_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The change in a coordinate equal to one recovers the integral reflection coefficient. -/
private theorem integral_action (u : Mat ℤ_[2]) (k : Fin 4) (hk : u k = 1)
    (hu : detForm (embed u) ≠ 0)
    (h : ∀ x, InLattice x → InLattice (symmetry detForm (embed u) x))
    (x : Mat ℤ_[2]) :
    ∃ (y : Mat ℤ_[2]) (a : ℤ_[2]),
      embed y = symmetry detForm (embed u) (embed x) ∧
      determinant u * a = pairing u x ∧ ∀ i, y i = x i - a * u i := by
  let image := symmetry detForm (embed u) (embed x)
  let y (i : Fin 4) : ℤ_[2] := ⟨image i, h (embed x) (embed_integral x) i⟩
  let a := x k - y k
  have ha : (a : ℚ_[2]) = pairing (embed u) (embed x) / determinant (embed u) := by
    change PadicInt.Coe.ringHom (x k) - image k = _
    simp [image, symmetry, detForm_apply, detForm_polar, mapEntries, hk]
  refine ⟨y, a, rfl, ?_, ?_⟩
  · apply Subtype.val_injective
    change PadicInt.Coe.ringHom (determinant u * a) = PadicInt.Coe.ringHom (pairing u x)
    rw [map_mul, map_determinant, map_pairing]
    change determinant (embed u) * (a : ℚ_[2]) = pairing (embed u) (embed x)
    rw [ha]
    rw [detForm_apply] at hu
    field_simp
  · intro i
    apply Subtype.val_injective
    change image i = PadicInt.Coe.ringHom (x i) - (a : ℚ_[2]) * PadicInt.Coe.ringHom (u i)
    simp [image, symmetry, detForm_apply, detForm_polar, ha, mapEntries]

private theorem residue_action (u : Mat ℤ_[2]) (k : Fin 4) (hk : u k = 1)
    (hu : detForm (embed u) ≠ 0)
    (h : ∀ x, InLattice x → InLattice (symmetry detForm (embed u) x))
    (x : Mat ℤ_[2]) :
    ∃ (y : Mat ℤ_[2]) (a : ZMod 2),
      embed y = symmetry detForm (embed u) (embed x) ∧
      determinant (residue u) * a = pairing (residue u) (residue x) ∧
      residue y = residue x - a • residue u := by
  obtain ⟨y, a, hy, ha, he⟩ := integral_action u k hk hu h x
  let f := PadicInt.toZMod (p := 2)
  refine ⟨y, f a, hy, ?_, ?_⟩
  · simpa only [map_mul, map_determinant, map_pairing] using congrArg f ha
  · funext i
    simpa [mapEntries] using congrArg f (he i)

private theorem residue_direction_nonsingular (u : Mat ℤ_[2]) (k : Fin 4) (hk : u k = 1)
    (hu : detForm (embed u) ≠ 0)
    (h : ∀ x, InLattice x → InLattice (symmetry detForm (embed u) x)) :
    determinant (residue u) ≠ 0 := by
  intro hzero
  have hp : ∀ z, pairing (residue u) z = 0 := by
    intro z
    obtain ⟨x, rfl⟩ := residue_surjective z
    obtain ⟨_, a, _, ha, _⟩ := residue_action u k hk hu h x
    simpa [hzero] using ha.symm
  have he := congrFun (pairing_nondegenerate (residue u) hp) k
  simp [mapEntries, hk] at he

/-- The three even permutations of the nonzero vectors of (ZMod 2)², viewed as matrices. -/
private def evenMatrix (x : Mat (ZMod 2)) : Prop :=
  x = ![1, 0, 0, 1] ∨ x = ![0, 1, 1, 1] ∨ x = ![1, 1, 1, 0]

private theorem finite_symmetry_preserves_even :
    ∀ (u x : Mat (ZMod 2)) (a : ZMod 2), determinant u ≠ 0 →
      determinant u * a = pairing u x → evenMatrix x → evenMatrix (x - a • u) := by
  unfold evenMatrix
  decide

private theorem symmetry_preserves_even (u : Mat ℚ_[2]) (hu : detForm u ≠ 0)
    (h : ∀ x, InLattice x → InLattice (symmetry detForm u x))
    (x : Mat ℤ_[2]) (hx : evenMatrix (residue x)) :
    ∃ y : Mat ℤ_[2], embed y = symmetry detForm u (embed x) ∧ evenMatrix (residue y) := by
  have hu0 : u ≠ 0 := by
    intro hzero
    exact hu (by simp [hzero])
  obtain ⟨v, k, a, hk, ha, he⟩ := normalize_direction u hu0
  have hv : detForm (embed v) ≠ 0 := by
    intro hzero
    apply hu
    rw [he, QuadraticMap.map_smul, hzero, smul_zero]
  have hsym : symmetry detForm u = symmetry detForm (embed v) := by
    rw [he, symmetry_smul (embed v) hv a ha]
  rw [hsym] at h ⊢
  obtain ⟨y, b, hy, hb, hr⟩ := residue_action v k hk hv h x
  refine ⟨y, hy, ?_⟩
  rw [hr]
  exact finite_symmetry_preserves_even _ _ b (residue_direction_nonsingular v k hk hv h) hb hx

private theorem product_preserves_even (directions : List (Mat ℚ_[2]))
    (h : ∀ u ∈ directions, detForm u ≠ 0 ∧
      ∀ x, InLattice (symmetry detForm u x) ↔ InLattice x)
    (x : Mat ℤ_[2]) (hx : evenMatrix (residue x)) :
    ∃ y : Mat ℤ_[2], embed y = directions.foldr (symmetry detForm) (embed x) ∧
      evenMatrix (residue y) := by
  induction directions with
  | nil => exact ⟨x, rfl, hx⟩
  | cons u rest ih =>
    obtain ⟨z, hz, hzEven⟩ := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    obtain ⟨hu, hpres⟩ := h u (List.mem_cons_self)
    obtain ⟨y, hy, hyEven⟩ :=
      symmetry_preserves_even u hu (fun v hv => (hpres v).mpr hv) z hzEven
    exact ⟨y, by rw [List.foldr_cons, ← hz, hy], hyEven⟩

private noncomputable def identityMatrix : Mat ℤ_[2] := ![1, 0, 0, 1]
private noncomputable def turnedIdentity : Mat ℤ_[2] := ![0, -1, 1, 0]

private theorem identity_even : evenMatrix (residue identityMatrix) := by
  left
  funext i
  fin_cases i <;> simp [mapEntries, identityMatrix]

private theorem turned_identity :
    turn (embed identityMatrix) = embed turnedIdentity := by
  funext i
  fin_cases i <;> simp [turn, mapEntries, identityMatrix, turnedIdentity]

private theorem turned_identity_not_even : ¬ evenMatrix (residue turnedIdentity) := by
  have hr : residue turnedIdentity = ![0, 1, 1, 0] := by
    funext i
    fin_cases i <;> simp [mapEntries, turnedIdentity]
  rw [hr]
  unfold evenMatrix
  decide

private theorem turn_not_product (directions : List (Mat ℚ_[2]))
    (hintegral : ∀ u ∈ directions, detForm u ≠ 0 ∧
      ∀ x, InLattice (symmetry detForm u x) ↔ InLattice x) :
    ¬ (∀ x, turn x = directions.foldr (symmetry detForm) x) := by
  intro hproduct
  obtain ⟨y, hy, hyEven⟩ := product_preserves_even directions hintegral identityMatrix identity_even
  have he : y = turnedIdentity := by
    funext i
    apply Subtype.val_injective
    exact congrFun (hy.trans ((hproduct (embed identityMatrix)).symm.trans turned_identity)) i
  exact turned_identity_not_even (he ▸ hyEven)

end OMA.S_mo_316555

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316555.main) := by
  intro h
  have hd : ‖(2 : ℚ_[2])‖ < 1 := Padic.norm_p_lt_one
  obtain ⟨directions, _, hintegral, hproduct⟩ :=
    h ℚ_[2] hd 4 detForm (fun x hx =>
      pairing_nondegenerate x (fun y => detForm_polar x y ▸ hx y))
      turn turn_isometry turn_integral
  exact turn_not_product directions hintegral hproduct
