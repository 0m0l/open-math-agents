import OMAStatements.S_mo_281070

open OMA.S_mo_281070
open scoped BigOperators

namespace OMA.P_mo_281070

abbrev Index := Fin 9
abbrev Table := Index → Index → Index → ℤ
abbrev Operation := Cochains →ₗ[ℚ] Cochains →ₗ[ℚ] Cochains

def wedge : Table :=
  fun i j k => wedgeCoeff (monomialMask i) (monomialMask j) (monomialMask k)

def bigBracket : Table :=
  fun i j k => bracketCoeff (monomialMask i) (monomialMask j) (monomialMask k)

def tableValue (t : Table) (x y : Cochains) : Cochains :=
  fun k => ∑ i, ∑ j, x i * y j * (t i j k : ℚ)

def tableMap (t : Table) : Operation :=
  LinearMap.mk₂ ℚ (tableValue t)
    (by
      intro x x' y
      funext k
      simp only [tableValue, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by
      intro a x y
      funext k
      simp only [tableValue, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (by
      intro x y y'
      funext k
      simp only [tableValue, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (by
      intro a x y
      funext k
      simp only [tableValue, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring)

def basisVector (i : Index) : Cochains := Pi.single i 1

theorem expand_basis (x : Cochains) :
    (∑ i, x i • basisVector i) = x := by
  funext k
  simp [basisVector, Pi.single_apply, mul_ite]

theorem tableMap_right (t : Table) (x : Cochains) (j k : Index) :
    tableMap t x (basisVector j) k = ∑ i, x i * (t i j k : ℚ) := by
  simp [tableMap, tableValue, basisVector, Pi.single_apply, mul_ite, ite_mul]

theorem tableMap_left (t : Table) (i : Index) (y : Cochains) (k : Index) :
    tableMap t (basisVector i) y k = ∑ j, y j * (t i j k : ℚ) := by
  simp only [tableMap, LinearMap.mk₂_apply, tableValue, basisVector, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp

@[simp]
theorem tableMap_basis (t : Table) (i j k : Index) :
    tableMap t (basisVector i) (basisVector j) k = (t i j k : ℚ) := by
  rw [tableMap_right]
  simp [basisVector, Pi.single_apply, ite_mul]

def extend₂ (f : Index → Index → Cochains) (x y : Cochains) : Cochains :=
  ∑ i, ∑ j, (x i * y j) • f i j

def extend₃ (f : Index → Index → Index → Cochains) (x y z : Cochains) : Cochains :=
  ∑ i, ∑ j, ∑ k, (x i * (y j * z k)) • f i j k

theorem expand₂ (f : Operation) (x y : Cochains) :
    f x y = extend₂ (fun i j => f (basisVector i) (basisVector j)) x y := by
  conv_lhs => rw [← expand_basis x, ← expand_basis y]
  simp only [extend₂, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem sum_reverse (f : Index → Index → Index → Cochains) :
    (∑ k, ∑ j, ∑ i, f i j k) = ∑ i, ∑ j, ∑ k, f i j k := by
  calc
    _ = ∑ k, ∑ i, ∑ j, f i j k := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, f i j k := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

theorem expand_left (f g : Operation) (x y z : Cochains) :
    f (g x y) z =
      extend₃ (fun i j k => f (g (basisVector i) (basisVector j)) (basisVector k)) x y z := by
  conv_lhs => rw [← expand_basis x, ← expand_basis y, ← expand_basis z]
  simp only [extend₃, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [sum_reverse]
  simp only [mul_left_comm, mul_comm]

theorem expand_right (f g : Operation) (x y z : Cochains) :
    f x (g y z) =
      extend₃ (fun i j k => f (basisVector i) (g (basisVector j) (basisVector k))) x y z := by
  conv_lhs => rw [← expand_basis x, ← expand_basis y, ← expand_basis z]
  simp only [extend₃, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [sum_reverse]
  simp only [mul_comm]

theorem extend₂_swap (f : Index → Index → Cochains) (x y : Cochains) :
    extend₂ f y x = extend₂ (fun i j => f j i) x y := by
  unfold extend₂
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem extend₃_swap (f : Index → Index → Index → Cochains) (x y z : Cochains) :
    extend₃ f y x z = extend₃ (fun i j k => f j i k) x y z := by
  unfold extend₃
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem extend₂_smul (a : ℚ) (f : Index → Index → Cochains) (x y : Cochains) :
    a • extend₂ f x y = extend₂ (fun i j => a • f i j) x y := by
  unfold extend₂
  simp only [Finset.smul_sum, smul_smul, mul_comm]

theorem extend₂_neg (f : Index → Index → Cochains) (x y : Cochains) :
    -extend₂ f x y = extend₂ (fun i j => -f i j) x y := by
  simp [extend₂, Finset.sum_neg_distrib]

theorem extend₃_smul (a : ℚ) (f : Index → Index → Index → Cochains) (x y z : Cochains) :
    a • extend₃ f x y z = extend₃ (fun i j k => a • f i j k) x y z := by
  unfold extend₃
  simp only [Finset.smul_sum, smul_smul, mul_comm]

theorem extend₃_add (f g : Index → Index → Index → Cochains) (x y z : Cochains) :
    extend₃ f x y z + extend₃ g x y z =
      extend₃ (fun i j k => f i j k + g i j k) x y z := by
  simp only [extend₃, smul_add, Finset.sum_add_distrib]

theorem extend₂_homogeneous {p q : ℤ} {x y : Cochains}
    (hx : Homogeneous p x) (hy : Homogeneous q y)
    {f g : Index → Index → Cochains}
    (h : ∀ i j, degree i = p → degree j = q → f i j = g i j) :
    extend₂ f x y = extend₂ g x y := by
  unfold extend₂
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : degree i = p
  · by_cases hj : degree j = q
    · rw [h i j hi hj]
    · simp [hy j hj]
  · simp [hx i hi]

theorem extend₃_homogeneous {p q : ℤ} {x y : Cochains} (z : Cochains)
    (hx : Homogeneous p x) (hy : Homogeneous q y)
    {f g : Index → Index → Index → Cochains}
    (h : ∀ i j k, degree i = p → degree j = q → f i j k = g i j k) :
    extend₃ f x y z = extend₃ g x y z := by
  unfold extend₃
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : degree i = p
  · by_cases hj : degree j = q
    · rw [h i j k hi hj]
    · simp [hy j hj]
  · simp [hx i hi]

def leftCoeff (f g : Table) (i j k l : Index) : ℤ :=
  ∑ t, g i j t * f t k l

def rightCoeff (f g : Table) (i j k l : Index) : ℤ :=
  ∑ t, g j k t * f i t l

theorem left_apply (f g : Table) (i j k l : Index) :
    tableMap f (tableMap g (basisVector i) (basisVector j)) (basisVector k) l =
      (leftCoeff f g i j k l : ℚ) := by
  rw [tableMap_right]
  simp [leftCoeff]

theorem right_apply (f g : Table) (i j k l : Index) :
    tableMap f (basisVector i) (tableMap g (basisVector j) (basisVector k)) l =
      (rightCoeff f g i j k l : ℚ) := by
  rw [tableMap_left]
  simp [rightCoeff]

def degreeSign (i j : Index) : ℤ :=
  if (degree i * degree j) % 2 = 0 then 1 else -1

theorem degreeSign_cast (i j : Index) :
    (degreeSign i j : ℚ) = koszulSign (degree i) (degree j) := by
  simp [degreeSign, koszulSign]

def HasDegree (t : Table) (shift : ℤ) : Prop :=
  ∀ i j k, degree k ≠ degree i + degree j - shift → t i j k = 0

theorem map_degree {t : Table} {shift p q : ℤ} (ht : HasDegree t shift)
    {x y : Cochains} (hx : Homogeneous p x) (hy : Homogeneous q y) :
    Homogeneous (p + q - shift) (tableMap t x y) := by
  intro k hk
  change tableValue t x y k = 0
  unfold tableValue
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hi : degree i = p
  · by_cases hj : degree j = q
    · have hz := ht i j k (by simpa [hi, hj] using hk)
      simp [hz]
    · simp [hy j hj]
  · simp [hx i hi]

abbrev SparseTable := Index → Index → List (Index × ℤ)

-- Each entry lists the nonzero terms of one product of basis monomials.
def wedgeTerms : SparseTable :=
  ![![[], [], [], [], [(8, -1)], [], [], [], []],
    ![[], [], [], [(8, 1)], [], [], [], [], []],
    ![[], [], [], [], [], [], [], [], []],
    ![[], [(8, 1)], [], [], [], [], [], [], []],
    ![[(8, -1)], [], [], [], [], [], [], [], []],
    ![[], [], [], [], [], [], [], [], []],
    ![[], [], [], [], [], [], [], [], []],
    ![[], [], [], [], [], [], [], [], []],
    ![[], [], [], [], [], [], [], [], []]]

def bracketTerms : SparseTable :=
  ![![[], [(1, -1)], [], [(3, 1)], [], [(5, 1)], [], [(7, -1)], []],
    ![[(1, 1)], [], [], [(0, -1), (4, 1)], [(1, -1)], [(2, -1)], [(7, 1)], [], []],
    ![[], [], [], [(5, 1)], [(2, -1)], [], [], [], []],
    ![[(3, -1)], [(0, 1), (4, -1)], [(5, -1)], [], [(3, 1)], [], [], [(6, 1)], []],
    ![[], [(1, 1)], [(2, 1)], [(3, -1)], [], [], [(6, -1)], [], []],
    ![[(5, -1)], [(2, 1)], [], [], [], [], [], [], []],
    ![[], [(7, -1)], [], [], [(6, 1)], [], [], [], []],
    ![[(7, 1)], [], [], [(6, -1)], [], [], [], [], []],
    ![[], [], [], [], [], [], [], [], []]]

def sparseCoeff (terms : List (Index × ℤ)) (k : Index) : ℤ :=
  (terms.map fun (i, c) => if i = k then c else 0).sum

def dense (s : SparseTable) : Table :=
  fun i j k => sparseCoeff (s i j) k

def sparseSum (terms : List (Index × ℤ)) (f : Index → ℤ) : ℤ :=
  (terms.map fun (i, c) => c * f i).sum

theorem sum_sparse (terms : List (Index × ℤ)) (f : Index → ℤ) :
    (∑ i, sparseCoeff terms i * f i) = sparseSum terms f := by
  induction terms with
  | nil => simp [sparseCoeff, sparseSum]
  | cons head tail ih =>
    obtain ⟨j, c⟩ := head
    simp only [sparseCoeff, List.map_cons, List.sum_cons, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [show (∑ i : Index, (if j = i then c * f i else 0)) = c * f j by simp]
    exact congrArg (c * f j + ·) ih

def sparseLeft (f g : SparseTable) (i j k l : Index) : ℤ :=
  sparseSum (g i j) fun t => dense f t k l

def sparseRight (f g : SparseTable) (i j k l : Index) : ℤ :=
  sparseSum (g j k) fun t => dense f i t l

@[simp]
theorem left_dense (f g : SparseTable) (i j k l : Index) :
    leftCoeff (dense f) (dense g) i j k l = sparseLeft f g i j k l :=
  sum_sparse _ _

@[simp]
theorem right_dense (f g : SparseTable) (i j k l : Index) :
    rightCoeff (dense f) (dense g) i j k l = sparseRight f g i j k l :=
  sum_sparse _ _

def allIndices (f : Index → Bool) : Bool :=
  (List.finRange 9).all f

theorem all_at {f : Index → Bool} (h : allIndices f = true) (i : Index) :
    f i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

theorem check₃ (p : Index → Index → Index → Prop)
    [∀ i j k, Decidable (p i j k)]
    (h : allIndices (fun i => allIndices (fun j => allIndices (fun k => decide (p i j k)))) =
      true) :
    ∀ i j k, p i j k :=
  fun i j k => of_decide_eq_true (all_at (all_at (all_at h i) j) k)

theorem check₄ (p : Index → Index → Index → Index → Prop)
    [∀ i j k l, Decidable (p i j k l)]
    (h : allIndices (fun i => allIndices (fun j => allIndices (fun k =>
      allIndices (fun l => decide (p i j k l))))) = true) :
    ∀ i j k l, p i j k l :=
  fun i j k l => of_decide_eq_true (all_at (all_at (all_at (all_at h i) j) k) l)

set_option maxRecDepth 4096 in
theorem wedge_table : wedge = dense wedgeTerms := by
  funext i j k
  exact check₃ (fun i j k => wedge i j k = dense wedgeTerms i j k) (by decide +kernel) i j k

set_option maxRecDepth 4096 in
theorem bracket_table : bigBracket = dense bracketTerms := by
  funext i j k
  exact check₃ (fun i j k => bigBracket i j k = dense bracketTerms i j k)
    (by decide +kernel) i j k

set_option maxRecDepth 4096 in
theorem wedge_degree : ∀ i j k : Index,
    degree k ≠ degree i + degree j - 0 → wedge i j k = 0 := by
  rw [wedge_table]
  exact check₃ _ (by decide +kernel)

set_option maxRecDepth 4096 in
theorem bracket_degree : ∀ i j k : Index,
    degree k ≠ degree i + degree j - 2 → bigBracket i j k = 0 := by
  rw [bracket_table]
  exact check₃ _ (by decide +kernel)

set_option maxRecDepth 4096 in
theorem comm_coeff : ∀ i j k : Index,
    wedge i j k = degreeSign i j * wedge j i k := by
  rw [wedge_table]
  exact check₃ _ (by decide +kernel)

set_option maxRecDepth 4096 in
theorem skew_coeff : ∀ i j k : Index,
    bigBracket i j k = -(degreeSign i j * bigBracket j i k) := by
  rw [bracket_table]
  exact check₃ _ (by decide +kernel)

set_option maxRecDepth 4096 in
theorem assoc_coeff : ∀ i j k l : Index,
    leftCoeff wedge wedge i j k l = rightCoeff wedge wedge i j k l := by
  rw [wedge_table]
  simp only [left_dense, right_dense]
  exact check₄ _ (by decide +kernel)

set_option maxRecDepth 4096 in
theorem jacobi_coeff : ∀ i j k l : Index,
    rightCoeff bigBracket bigBracket i j k l =
      leftCoeff bigBracket bigBracket i j k l +
        degreeSign i j * rightCoeff bigBracket bigBracket j i k l := by
  rw [bracket_table]
  simp only [left_dense, right_dense]
  exact check₄ _ (by decide +kernel)

set_option maxRecDepth 4096 in
theorem leibniz_coeff : ∀ i j k l : Index,
    rightCoeff bigBracket wedge i j k l =
      leftCoeff wedge bigBracket i j k l +
        degreeSign i j * rightCoeff wedge bigBracket j i k l := by
  rw [wedge_table, bracket_table]
  simp only [left_dense, right_dense]
  exact check₄ _ (by decide +kernel)

abbrev mul := tableMap wedge
abbrev br := tableMap bigBracket

theorem comm {p q : ℤ} {x y : Cochains}
    (hx : Homogeneous p x) (hy : Homogeneous q y) :
    mul x y = koszulSign p q • mul y x := by
  rw [expand₂ mul x y, expand₂ mul y x, extend₂_swap _ x y, extend₂_smul]
  apply extend₂_homogeneous hx hy
  intro i j hi hj
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, mul, tableMap_basis]
  rw [comm_coeff i j k, Int.cast_mul, degreeSign_cast, hi, hj]

theorem skew {p q : ℤ} {x y : Cochains}
    (hx : Homogeneous p x) (hy : Homogeneous q y) :
    br x y = -(koszulSign p q • br y x) := by
  rw [expand₂ br x y, expand₂ br y x, extend₂_swap _ x y, extend₂_smul, extend₂_neg]
  apply extend₂_homogeneous hx hy
  intro i j hi hj
  funext k
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, br, tableMap_basis]
  rw [skew_coeff i j k, Int.cast_neg, Int.cast_mul, degreeSign_cast, hi, hj]

theorem assoc (x y z : Cochains) : mul (mul x y) z = mul x (mul y z) := by
  rw [expand_left mul mul x y z, expand_right mul mul x y z]
  congr 1
  funext i j k l
  simp only [mul, left_apply, right_apply, assoc_coeff]

theorem jacobi {p q : ℤ} {x y z : Cochains}
    (hx : Homogeneous p x) (hy : Homogeneous q y) :
    br x (br y z) = br (br x y) z + koszulSign p q • br y (br x z) := by
  rw [expand_right br br x y z, expand_left br br x y z, expand_right br br y x z,
    extend₃_swap _ x y z, extend₃_smul, extend₃_add]
  apply extend₃_homogeneous z hx hy
  intro i j k hi hj
  funext l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, br, left_apply, right_apply]
  rw [jacobi_coeff i j k l, Int.cast_add, Int.cast_mul, degreeSign_cast, hi, hj]

theorem leibniz {p q : ℤ} {x y z : Cochains}
    (hx : Homogeneous p x) (hy : Homogeneous q y) :
    br x (mul y z) = mul (br x y) z + koszulSign p q • mul y (br x z) := by
  rw [expand_right br mul x y z, expand_left mul br x y z, expand_right mul br y x z,
    extend₃_swap _ x y z, extend₃_smul, extend₃_add]
  apply extend₃_homogeneous z hx hy
  intro i j k hi hj
  funext l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, br, mul, left_apply, right_apply]
  rw [leibniz_coeff i j k l, Int.cast_add, Int.cast_mul, degreeSign_cast, hi, hj]

def onCohomology (f : Operation) : Cohomology →ₗ[ℚ] Cohomology →ₗ[ℚ] Cohomology :=
  LinearMap.mk₂ ℚ (fun x y => coordinates.symm (f (coordinates x) (coordinates y)))
    (by intros; simp)
    (by intros; simp)
    (by intros; simp)
    (by intros; simp)

@[simp]
theorem coordinates_on (f : Operation) (x y : Cohomology) :
    coordinates (onCohomology f x y) = f (coordinates x) (coordinates y) := by
  simp [onCohomology]

theorem cohomology_laws : IsThreeGerstenhaber (onCohomology mul) (onCohomology br) := by
  constructor
  · intro p q x y hx hy
    simpa using map_degree wedge_degree hx hy
  · intro p q x y hx hy
    simpa using map_degree bracket_degree hx hy
  · intro p q x y hx hy
    apply coordinates.injective
    simpa using comm hx hy
  · intro x y z
    apply coordinates.injective
    simpa using assoc (coordinates x) (coordinates y) (coordinates z)
  · intro p q x y hx hy
    apply coordinates.injective
    simpa using skew hx hy
  · intro p q r x y z hx hy _
    apply coordinates.injective
    simpa using jacobi (z := coordinates z) hx hy
  · intro p q r x y z hx hy _
    apply coordinates.injective
    simpa using leibniz (z := coordinates z) hx hy

theorem nonzero_on (t : Table) (i j k : Index) (h : t i j k ≠ 0) :
    ∃ x y, onCohomology (tableMap t) x y ≠ 0 := by
  refine ⟨coordinates.symm (basisVector i), coordinates.symm (basisVector j), ?_⟩
  intro hz
  have he := congrArg (fun x : Cohomology => coordinates x k) hz
  exact h (by exact_mod_cast (show (t i j k : ℚ) = 0 by simpa using he))

end OMA.P_mo_281070

open OMA.P_mo_281070 in
theorem OMA.solution : type_of% @OMA.S_mo_281070.main := by
  refine ⟨onCohomology mul, onCohomology br, cohomology_laws, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [coordinates_on]
    rfl
  · intro x y
    rw [coordinates_on]
    rfl
  · exact nonzero_on wedge 0 4 8 (by decide)
  · exact nonzero_on bigBracket 0 1 1 (by decide)
