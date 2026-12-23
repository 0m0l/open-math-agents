import OMAStatements.S_mo_469530

namespace OMA.P_mo_469530

open OMA.S_mo_469530

abbrev Mat (K : Type) := Matrix (Fin 8) (Fin 8) K

/-- The simple reflections on an eight-dimensional module. The rows of
`weights` give the joint dot eigenvalues in the same basis. -/
def reflections : Fin 3 → Mat ℚ :=
  ![!![-1/2, 0, 3/2, 0, 0, 0, 0, 0;
       0, -1/2, 0, 3/2, 0, 0, 0, 0;
       1/2, 0, 1/2, 0, 0, 0, 0, 0;
       0, 1/2, 0, 1/2, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 0, -1, 0;
       0, 0, 0, 0, 0, 0, 0, -1],
    !![1, 0, 0, 0, 0, 0, 0, 0;
       0, -1, 0, 0, 0, 0, 0, 0;
       0, 0, -1, 0, 2, 0, 0, 0;
       0, 0, 0, -1/3, 0, 0, 4/3, 0;
       0, 0, 0, 0, 1, 0, 0, 0;
       0, 0, 0, 0, 0, -1/2, 0, 3/2;
       0, 0, 0, 2/3, 0, 0, 1/3, 0;
       0, 0, 0, 0, 0, 1/2, 0, 1/2],
    !![-1/2, 3/2, 0, 0, 0, 0, 0, 0;
       1/2, 1/2, 0, 0, 0, 0, 0, 0;
       0, 0, -1/2, 3/2, 0, 0, 0, 0;
       0, 0, 1/2, 1/2, 0, 0, 0, 0;
       0, 0, 0, 0, -1/3, 4/3, 0, 0;
       0, 0, 0, 0, 2/3, 1/3, 0, 0;
       0, 0, 0, 0, 0, 0, -1, 2;
       0, 0, 0, 0, 0, 0, 0, 1]]

def weights : Fin 8 → Fin 4 → ℚ :=
  ![![0,2,1,3], ![0,2,3,1], ![2,0,1,3], ![2,0,3,1],
    ![2,1,0,3], ![2,1,3,0], ![2,3,0,1], ![2,3,1,0]]

def dots (i : Fin 4) : Mat ℚ := Matrix.diagonal fun j => weights j i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem rationalHecke : IsHecke reflections dots where
  dots := by decide +kernel
  square := by decide +kernel
  braid := by decide +kernel
  distant := by decide +kernel
  cross := by decide +kernel

def low : Shape 3 := ![2,1,1,0]
def mid : Shape 3 := ![2,2,0,0]
def high : Shape 3 := ![3,1,0,0]

def tabT : Tableau 3 := ![(0,0),(1,0),(2,0),(0,1)]
def tabS : Tableau 3 := ![(0,0),(1,0),(0,1),(1,1)]
def tabR : Tableau 3 := ![(0,0),(0,1),(0,2),(1,0)]

theorem lowPart : IsPartition low := by unfold IsPartition; decide +kernel
theorem midPart : IsPartition mid := by unfold IsPartition; decide +kernel
theorem highPart : IsPartition high := by unfold IsPartition; decide +kernel

theorem tabTValid : IsTableau low tabT := by unfold IsTableau; decide +kernel
theorem tabSValid : IsTableau mid tabS := by unfold IsTableau; decide +kernel
theorem tabRValid : IsTableau high tabR := by unfold IsTableau; decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem loCover : Covers low mid := by
  unfold Covers DomLT IsPartition
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem hiCover : Covers mid high := by
  unfold Covers DomLT IsPartition
  decide +kernel

noncomputable def liftQ : Mat ℚ →+* Mat ℂ := (Rat.castHom ℂ).mapMatrix

noncomputable def cReflections (i : Fin 3) := liftQ (reflections i)
noncomputable def cDots (i : Fin 4) := liftQ (dots i)

theorem liftCross (i : Fin 3) (j : Fin 4) :
    liftQ (crossTerm i j) = (crossTerm i j : Mat ℂ) := by
  unfold crossTerm
  split <;> simp
  split <;> simp

theorem complexHecke : IsHecke cReflections cDots where
  dots i j := by simpa [cDots] using congrArg liftQ (rationalHecke.dots i j)
  square i := by simpa [cReflections] using congrArg liftQ (rationalHecke.square i)
  braid i j h := by simpa [cReflections] using congrArg liftQ (rationalHecke.braid i j h)
  distant i j h := by simpa [cReflections] using congrArg liftQ (rationalHecke.distant i j h)
  cross i j := by
    simpa [cReflections, cDots, liftCross] using congrArg liftQ (rationalHecke.cross i j)

theorem liftScalar (a : ℤ) :
    liftQ (algebraMap ℚ (Mat ℚ) ((a : ℚ)⁻¹)) =
    algebraMap ℂ (Mat ℂ) ((a : ℂ)⁻¹) := by
  simp [liftQ, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_map]

theorem liftJucys (i : ℕ) : liftQ (jucys reflections i) = jucys cReflections i := by
  induction i with
  | zero => simp [jucys]
  | succ i ih =>
    by_cases h : i < 3 <;> simp [jucys, h, ih, cReflections]

theorem liftYoung (T : Tableau 3) :
    liftQ (young (K := ℚ) reflections T) = young (K := ℂ) cReflections T := by
  unfold young
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply, map_mul, map_sub, map_intCast, liftJucys, liftScalar]

noncomputable def E (T : Tableau 3) : Mat ℚ := young (K := ℚ) reflections T

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem vanishes : ∀ k : Fin 8, E tabT 1 k * E tabR k 4 = 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sandwich :
    (E tabT * dots 0 * E tabS * dots 0 * E tabR) 1 4 = -1/6 := by
  decide +kernel

theorem diagonalMem (F : Algebra.adjoin ℂ (Set.range cDots)) :
    ∃ d : Fin 8 → ℂ, (F : Mat ℂ) = Matrix.diagonal d := by
  have h : Algebra.adjoin ℂ (Set.range cDots) ≤
      (Matrix.diagonalAlgHom ℂ).range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact ⟨fun j => (weights j i : ℂ), by
      simp [cDots, liftQ, dots, Matrix.diagonal_map]⟩
  obtain ⟨d, hd⟩ := h F.property
  exact ⟨d, hd.symm⟩

theorem diagonalVanishes (d : Fin 8 → ℂ) :
    (liftQ (E tabT) * Matrix.diagonal d * liftQ (E tabR)) 1 4 = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.mul_diagonal]
  have h := congrArg (Rat.castHom ℂ) (vanishes k)
  simp only [map_mul, map_zero] at h
  change ((Rat.castHom ℂ (E tabT 1 k)) * d k) * Rat.castHom ℂ (E tabR k 4) = 0
  rw [mul_right_comm, h, zero_mul]

end OMA.P_mo_469530

open OMA.S_mo_469530 OMA.P_mo_469530 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469530.main) := by
  intro h
  let p : Algebra.adjoin ℂ (Set.range cDots) :=
    ⟨cDots 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩
  obtain ⟨F, eq⟩ := h 3 (Mat ℂ) cReflections cDots complexHecke low mid high
    tabT tabS tabR lowPart midPart highPart tabTValid tabSValid tabRValid loCover hiCover p p
  obtain ⟨d, hd⟩ := diagonalMem F
  change young (K := ℂ) cReflections tabT * cDots 0 *
      young (K := ℂ) cReflections tabS * cDots 0 * young (K := ℂ) cReflections tabR =
    young (K := ℂ) cReflections tabT * (F : Mat ℂ) * young (K := ℂ) cReflections tabR at eq
  rw [← liftYoung, ← liftYoung, ← liftYoung, hd] at eq
  have entry := congrArg (fun M : Mat ℂ => M 1 4) eq
  change (liftQ (E tabT) * cDots 0 * liftQ (E tabS) * cDots 0 * liftQ (E tabR)) 1 4 =
    (liftQ (E tabT) * Matrix.diagonal d * liftQ (E tabR)) 1 4 at entry
  rw [diagonalVanishes] at entry
  simp only [cDots, ← map_mul] at entry
  change Rat.castHom ℂ ((E tabT * dots 0 * E tabS * dots 0 * E tabR) 1 4) = 0 at entry
  rw [sandwich] at entry
  norm_num at entry
