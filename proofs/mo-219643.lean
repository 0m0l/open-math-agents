import OMAStatements.S_mo_219643
import Mathlib

-- Problem: On the Magnus Representation of Free Metabelian Group
-- Statement: statements/mo-219643.lean (declaration OMA.S_mo_219643.main)
-- Credit: @mjkang-estrella

namespace OMA.S_mo_219643

open scoped Matrix

abbrev Word := FreeGroup (Fin 2)

noncomputable def vertexEquiv : Additive (Abelianization Word) ≃+ Exponents :=
  (FreeAbelianGroup.equivFinsupp (Fin 2)).trans Finsupp.addEquivFunOnFinite

noncomputable def vertex (w : Word) : Exponents :=
  vertexEquiv (Additive.ofMul (Abelianization.of w))

@[simp] lemma vertex_one : vertex 1 = 0 := by
  simp only [vertex, map_one]
  exact map_zero vertexEquiv

@[simp] lemma vertex_mul (x y : Word) : vertex (x * y) = vertex x + vertex y := by
  simp only [vertex, map_mul]
  exact map_add vertexEquiv _ _

@[simp] lemma vertex_inv (w : Word) : vertex w⁻¹ = -vertex w := by
  simp only [vertex, map_inv]
  exact map_neg vertexEquiv _

@[simp] lemma vertex_of (i : Fin 2) : vertex (FreeGroup.of i) = direction i := by
  change vertexEquiv (FreeAbelianGroup.of i) = _
  funext j
  change (FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of i)) j = direction i j
  simp [direction, Pi.single_apply, Finsupp.single_apply, eq_comm]

lemma vertex_surjective : Function.Surjective vertex := by
  intro v
  obtain ⟨a, ha⟩ := vertexEquiv.surjective v
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  exact ⟨w, (congrArg (fun x => vertexEquiv (Additive.ofMul x)) hw).trans ha⟩

lemma vertex_eq_zero (w : Word) : vertex w = 0 ↔ w ∈ commutator Word := by
  rw [← Abelianization.ker_of Word, MonoidHom.mem_ker]
  change vertexEquiv (Additive.ofMul (Abelianization.of w)) = 0 ↔ _
  rw [← map_zero vertexEquiv, vertexEquiv.injective.eq_iff]
  rfl

noncomputable def diagonal (v : Exponents) : LaurentRing :=
  AddMonoidAlgebra.single (v, 0) 1

@[simp] lemma diagonal_zero : diagonal 0 = 1 :=
  (AddMonoidAlgebra.one_def).symm

lemma diagonal_add (u v : Exponents) : diagonal (u + v) = diagonal u * diagonal v := by
  simp [diagonal, AddMonoidAlgebra.single_mul_single]

lemma diagonal_injective : Function.Injective diagonal := by
  intro u v h
  have huv : (u, (0 : Exponents)) = (v, 0) :=
    AddMonoidAlgebra.of_injective (R := ℤ) (M := Exponents × Exponents) h
  exact congrArg Prod.fst huv

noncomputable def triangle (v : Exponents) (a : LaurentRing) :
    Matrix.GeneralLinearGroup (Fin 2) LaurentRing :=
  Matrix.GeneralLinearGroup.mk'' !![diagonal v, a; 0, 1] (by
    rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    exact (monomialUnit (v, 0)).isUnit)

@[simp] lemma triangle_coe (v : Exponents) (a : LaurentRing) :
    (triangle v a : Matrix (Fin 2) (Fin 2) LaurentRing) = !![diagonal v, a; 0, 1] :=
  rfl

@[simp] lemma triangle_zero : triangle 0 0 = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

lemma triangle_mul (u v : Exponents) (a b : LaurentRing) :
    triangle u a * triangle v b = triangle (u + v) (a + diagonal u * b) := by
  apply Units.ext
  simp only [Matrix.GeneralLinearGroup.coe_mul, triangle_coe, Matrix.mul_fin_two,
    mul_zero, add_zero, mul_one, zero_mul, zero_add, diagonal_add, add_comm a]

lemma triangle_inv (v : Exponents) (a : LaurentRing) :
    (triangle v a)⁻¹ = triangle (-v) (-(diagonal (-v) * a)) := by
  apply inv_eq_of_mul_eq_one_left
  rw [triangle_mul, neg_add_cancel, neg_add_cancel, triangle_zero]

noncomputable def corner (w : Word) : LaurentRing :=
  (rho w : Matrix (Fin 2) (Fin 2) LaurentRing) 0 1

@[simp] lemma triangle_corner (v : Exponents) (a : LaurentRing) :
    (triangle v a : Matrix (Fin 2) (Fin 2) LaurentRing) 0 1 = a := rfl

@[simp] lemma corner_one : corner 1 = 0 := by
  simp [corner]

@[simp] lemma rho_of (i : Fin 2) :
    rho (FreeGroup.of i) = triangle (direction i) (AddMonoidAlgebra.single (0, direction i) 1) := by
  rw [rho, FreeGroup.lift_apply_of]
  exact Units.ext rfl

@[simp] lemma corner_of (i : Fin 2) :
    corner (FreeGroup.of i) = AddMonoidAlgebra.single (0, direction i) 1 := by
  simp [corner]

lemma rho_triangle (w : Word) : rho w = triangle (vertex w) (corner w) := by
  have shape : ∃ a, rho w = triangle (vertex w) a := by
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨0, by simp⟩
    | of i => exact ⟨_, by rw [vertex_of, rho_of]⟩
    | inv_of i ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨_, by rw [map_inv, ha, triangle_inv, vertex_inv]⟩
    | mul x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨_, by rw [map_mul, ha, hb, triangle_mul, vertex_mul]⟩
  obtain ⟨a, ha⟩ := shape
  have hc : corner w = a := by simp [corner, ha]
  rw [ha, hc]

lemma corner_mul (x y : Word) :
    corner (x * y) = corner x + diagonal (vertex x) * corner y := by
  change (↑(rho (x * y)) : Matrix (Fin 2) (Fin 2) LaurentRing) 0 1 = _
  rw [map_mul, rho_triangle x, rho_triangle y, triangle_mul, triangle_corner]

/-- A path from the origin to each lattice vertex, normalized at the origin. -/
noncomputable def path (v : Exponents) : Word := by
  classical
  exact if v = 0 then 1 else Classical.choose (vertex_surjective v)

@[simp] lemma path_zero : path 0 = 1 := by
  simp [path]

@[simp] lemma vertex_path (v : Exponents) : vertex (path v) = v := by
  classical
  unfold path
  split_ifs with h
  · simp [h]
  · exact Classical.choose_spec (vertex_surjective v)

/-- Close the translated word into a loop by using the paths to its endpoints. -/
noncomputable def loopWord (v : Exponents) (w : Word) : commutator Word :=
  ⟨path v * w * (path (v + vertex w))⁻¹, (vertex_eq_zero _).mp (by simp)⟩

abbrev LoopQuotient := Additive (Abelianization (commutator Word))

noncomputable def loopClass (v : Exponents) (w : Word) : LoopQuotient :=
  Additive.ofMul (Abelianization.of (loopWord v w))

@[simp] lemma loopClass_one (v : Exponents) : loopClass v 1 = 0 := by
  have h : loopWord v 1 = 1 := by
    apply Subtype.ext
    change path v * 1 * (path (v + vertex 1))⁻¹ = 1
    simp
  simp only [loopClass, h, map_one]
  rfl

lemma loopClass_mul (v : Exponents) (x y : Word) :
    loopClass v (x * y) = loopClass v x + loopClass (v + vertex x) y := by
  have h : loopWord v (x * y) = loopWord v x * loopWord (v + vertex x) y := by
    apply Subtype.ext
    change path v * (x * y) * (path (v + vertex (x * y)))⁻¹ =
      (path v * x * (path (v + vertex x))⁻¹) *
        (path (v + vertex x) * y * (path (v + vertex x + vertex y))⁻¹)
    rw [vertex_mul, ← add_assoc]
    group
  simp only [loopClass, h, map_mul]
  rfl

lemma direction_zero_ne_one : direction 0 ≠ direction 1 := by
  intro h
  have h0 := congrFun h 0
  norm_num [direction, Pi.single_apply] at h0

/-- Send each monomial marking an edge to the corresponding class of loops. -/
noncomputable def edgeClass (a : Exponents × Exponents) : LoopQuotient := by
  classical
  exact ∑ i : Fin 2, if a.2 = direction i then loopClass a.1 (FreeGroup.of i) else 0

lemma edgeClass_direction (v : Exponents) (i : Fin 2) :
    edgeClass (v, direction i) = loopClass v (FreeGroup.of i) := by
  fin_cases i <;>
    simp [edgeClass, Fin.sum_univ_two, direction_zero_ne_one, direction_zero_ne_one.symm]

/-- Extend the edge assignment by integer linearity in the Laurent coefficients. -/
noncomputable def recover : LaurentRing →+ LoopQuotient :=
  (Finsupp.liftAddHom fun a => (smulAddHom ℤ LoopQuotient).flip (edgeClass a)).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

lemma recover_edge (v : Exponents) (i : Fin 2) :
    recover (AddMonoidAlgebra.single (v, direction i) 1) = loopClass v (FreeGroup.of i) := by
  change (Finsupp.liftAddHom fun a => (smulAddHom ℤ LoopQuotient).flip (edgeClass a))
    (Finsupp.single (v, direction i) 1) = _
  rw [Finsupp.liftAddHom_apply_single]
  simp [edgeClass_direction]

noncomputable def countedPath (v : Exponents) (w : Word) : LoopQuotient :=
  recover (diagonal v * corner w)

@[simp] lemma countedPath_one (v : Exponents) : countedPath v 1 = 0 := by
  simp [countedPath]

lemma countedPath_of (v : Exponents) (i : Fin 2) :
    countedPath v (FreeGroup.of i) = loopClass v (FreeGroup.of i) := by
  simpa [countedPath, diagonal, AddMonoidAlgebra.single_mul_single] using recover_edge v i

lemma countedPath_mul (v : Exponents) (x y : Word) :
    countedPath v (x * y) = countedPath v x + countedPath (v + vertex x) y := by
  simp only [countedPath, corner_mul, mul_add, map_add, ← mul_assoc, ← diagonal_add]

/-- Signed edge counts recover the class of a word after closing its endpoints. -/
lemma countedPath_eq_loopClass (w : Word) (v : Exponents) :
    countedPath v w = loopClass v w := by
  induction w using FreeGroup.induction_on generalizing v with
  | C1 => simp
  | of i => exact countedPath_of v i
  | inv_of i ih =>
    let x : Word := FreeGroup.of i
    let u := v + vertex x⁻¹
    have hu : u + vertex x = v := by simp [u, add_assoc]
    have hc := countedPath_mul u x x⁻¹
    have hl := loopClass_mul u x x⁻¹
    rw [mul_inv_cancel, countedPath_one, hu] at hc
    rw [mul_inv_cancel, loopClass_one, hu] at hl
    apply add_left_cancel (a := countedPath u x)
    calc
      _ = 0 := hc.symm
      _ = _ := by
        rw [ih u]
        exact hl
  | mul x y hx hy => rw [countedPath_mul, loopClass_mul, hx, hy]

theorem main_proof : rho.ker = derivedSeries Word 2 := by
  rw [derivedSeries_succ Word 1, derivedSeries_one]
  apply le_antisymm
  · intro w hw
    have hr : rho w = 1 := MonoidHom.mem_ker.mp hw
    have hc : corner w = 0 := by simp [corner, hr]
    have hv : vertex w = 0 := by
      apply diagonal_injective
      have he := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) LaurentRing =>
        (g : Matrix (Fin 2) (Fin 2) LaurentRing) 0 0) (rho_triangle w).symm
      simpa [hr] using he
    let w' : commutator Word := ⟨w, (vertex_eq_zero w).mp hv⟩
    have hloop : loopWord 0 w = w' := by
      apply Subtype.ext
      change path 0 * w * (path (0 + vertex w))⁻¹ = w
      simp [hv]
    have hp : loopClass 0 w = 0 := by
      rw [← countedPath_eq_loopClass]
      simp [countedPath, hc]
    have hw' : w' ∈ commutator (commutator Word) := by
      rw [← Abelianization.ker_of (commutator Word), MonoidHom.mem_ker]
      change (Additive.ofMul (Abelianization.of w') : LoopQuotient) = 0
      simpa only [loopClass, hloop] using hp
    rw [← Subgroup.map_subtype_commutator]
    exact ⟨w', hw', rfl⟩
  · rw [Subgroup.commutator_le]
    intro x hx y hy
    apply MonoidHom.mem_ker.mpr
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    rw [rho_triangle x, rho_triangle y, (vertex_eq_zero x).mpr hx,
      (vertex_eq_zero y).mpr hy]
    simp only [triangle_mul, diagonal_zero, one_mul, add_comm]

end OMA.S_mo_219643

theorem OMA.solution : type_of% @OMA.S_mo_219643.main :=
  OMA.S_mo_219643.main_proof
