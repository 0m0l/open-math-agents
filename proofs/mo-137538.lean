import OMAStatements.S_mo_137538

namespace Mo137538Suspension

open scoped unitInterval ComplexOrder

noncomputable section

variable {k A B : Type*} [Fintype k] [DecidableEq k]

@[simp]
theorem entryMap_apply [CStarAlgebra A] [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B)
    (M : CStarMatrix k k A) (i j : k) :
    entryMap φ M i j = φ (M i j) := rfl

@[simp]
theorem scalarMatrices_apply [CStarAlgebra B] (M : CStarMatrix k k ℂ) (i j : k) :
    scalarMatrices M i j = algebraMap ℂ B (M i j) := rfl

theorem scalarMatrices_injective [CStarAlgebra B] [Nontrivial B] :
    Function.Injective (scalarMatrices (k := k) (B := B)) :=
  CStarMatrix.map_injective (FaithfulSMul.algebraMap_injective ℂ B)

section Paths

variable (k B) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

@[simp]
theorem evalPath_apply (t : I) (f : MatrixPaths k B) : evalPath k B t f = f t := rfl

theorem mem_boundary_iff (f : MatrixPaths k B) :
    f ∈ boundary k B ↔
      f 0 = f 1 ∧ ∃ M : CStarMatrix k k ℂ, scalarMatrices M = f 0 :=
  Iff.rfl

theorem isClosed_boundary : IsClosed (boundary k B : Set (MatrixPaths k B)) := by
  let : FiniteDimensional ℂ (CStarMatrix k k ℂ) :=
    inferInstanceAs (FiniteDimensional ℂ (Matrix k k ℂ))
  have hr : IsClosed (Set.range (scalarMatrices (k := k) (B := B))) := by
    change IsClosed (((scalarMatrices (k := k) (B := B)).toAlgHom.toLinearMap.range : Submodule ℂ
      (CStarMatrix k k B)) : Set (CStarMatrix k k B))
    exact Submodule.closed_of_finiteDimensional _
  exact (isClosed_eq (continuous_eval_const 0)
    (continuous_eval_const 1)).inter
      (hr.preimage (continuous_eval_const 0))

instance : CStarAlgebra (Boundary k B) :=
  letI : IsClosed (boundary k B : Set (MatrixPaths k B)) := isClosed_boundary k B
  StarSubalgebra.cstarAlgebra _

theorem endpoints_eq (f : Boundary k B) :
    (f : MatrixPaths k B) 0 = (f : MatrixPaths k B) 1 :=
  (mem_boundary_iff k B f).mp f.property |>.1

theorem endpoint_scalar (f : Boundary k B) :
    ∃ M : CStarMatrix k k ℂ, scalarMatrices M = (f : MatrixPaths k B) 0 :=
  (mem_boundary_iff k B f).mp f.property |>.2

end Paths

section NonUnital

variable (k A) [NonUnitalCStarAlgebra A]

@[simp]
theorem scalarPart_apply (M : CStarMatrix k k (Unitization ℂ A)) (i j : k) :
    scalarPart k A M i j = (M i j).fst := rfl

theorem mem_nonunitalBoundary_iff (f : MatrixPaths k (Unitization ℂ A)) :
    f ∈ nonunitalBoundary k A ↔
      (f 0 = f 1 ∧ ∃ M : CStarMatrix k k ℂ, scalarMatrices M = f 0) ∧
        ∀ t : I, scalarPart k A (f t) = scalarPart k A (f 0) := by
  simp only [nonunitalBoundary, StarSubalgebra.mem_inf, StarSubalgebra.mem_iInf,
    StarAlgHom.mem_equalizer, StarAlgHom.comp_apply, evalPath_apply, mem_boundary_iff]

/-- The scalar matrix is constant, and the part belonging to the original algebra vanishes
at both ends. This characterizes the usual matrix algebra over the unitized suspension. -/
theorem mem_nonunitalBoundary_components (f : MatrixPaths k (Unitization ℂ A)) :
    f ∈ nonunitalBoundary k A ↔
      (∀ t : I, ∀ i j : k, (f t i j).fst = (f 0 i j).fst) ∧
        (∀ i j : k, (f 0 i j).snd = 0) ∧
        (∀ i j : k, (f 1 i j).snd = 0) := by
  rw [mem_nonunitalBoundary_iff]
  constructor
  · rintro ⟨⟨heq, M, hM⟩, hconst⟩
    have h₀ (i j : k) : (f 0 i j).snd = 0 := by
      have h := congrArg (fun x : CStarMatrix k k (Unitization ℂ A) => (x i j).snd) hM
      simpa [Unitization.algebraMap_eq_inl] using h.symm
    refine ⟨fun t i j => ?_, h₀, fun i j => ?_⟩
    · simpa only [scalarPart_apply] using
        congrArg (fun x : CStarMatrix k k ℂ => x i j) (hconst t)
    · simpa only [← heq] using h₀ i j
  · rintro ⟨hconst, h₀, h₁⟩
    refine ⟨⟨?_, scalarPart k A (f 0), ?_⟩, ?_⟩
    · apply CStarMatrix.ext
      intro i j
      exact Unitization.ext (hconst 1 i j).symm ((h₀ i j).trans (h₁ i j).symm)
    · apply CStarMatrix.ext
      intro i j
      apply Unitization.ext
      · simp [Unitization.algebraMap_eq_inl]
      · simpa [Unitization.algebraMap_eq_inl] using (h₀ i j).symm
    · intro t
      refine CStarMatrix.ext fun i j => ?_
      simpa only [scalarPart_apply] using hconst t i j

theorem isClosed_nonunitalBoundary :
    IsClosed (nonunitalBoundary k A : Set (MatrixPaths k (Unitization ℂ A))) := by
  have hc : Continuous (scalarPart k A) := by
    change Continuous (CStarMatrix.ofMatrixL (m := k) (n := k) (A := ℂ) ∘
      (fun M : CStarMatrix k k (Unitization ℂ A) => Matrix.of fun i j => (M i j).fst))
    refine (CStarMatrix.ofMatrixL (m := k) (n := k) (A := ℂ)).continuous.comp
      (continuous_matrix fun i j => Unitization.continuous_fst.comp ?_)
    exact (CStarMatrix.ofMatrixL (m := k) (n := k) (A := Unitization ℂ A)).symm.continuous
      |>.matrix_elem i j
  let E : Set (MatrixPaths k (Unitization ℂ A)) := ⋂ t : I,
    {f | scalarPart k A (f t) = scalarPart k A (f 0)}
  have hE : IsClosed E := isClosed_iInter fun t =>
    isClosed_eq (hc.comp (continuous_eval_const t))
      (hc.comp (continuous_eval_const 0))
  convert (isClosed_boundary k (Unitization ℂ A)).inter hE using 1
  ext f
  simp [E, mem_nonunitalBoundary_iff, mem_boundary_iff]

instance : CStarAlgebra (NonunitalBoundary k A) :=
  letI : IsClosed (nonunitalBoundary k A : Set (MatrixPaths k (Unitization ℂ A))) :=
    isClosed_nonunitalBoundary k A
  StarSubalgebra.cstarAlgebra _

end NonUnital

end

end Mo137538Suspension

open Filter Set Topology
open scoped CStarAlgebra ComplexStarModule

/-- A norm perturbation of size less than one can be undone by a unitary. -/
private theorem omaProjectionNearbyIntertwiner {B : Type*} [CStarAlgebra B]
    {p q : B} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : ‖p - q‖ < 1) : ∃ u : unitary B, (u : B) * p = q * (u : B) := by
  letI := CStarAlgebra.spectralOrder B
  letI := CStarAlgebra.spectralOrderedRing B
  let s : B := p + q - 1
  let d : B := s * s
  have hpp : p * p = p := hp.isIdempotentElem
  have hqq : q * q = q := hq.isIdempotentElem
  have hs : star s = s := by
    simp [s, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
  have hsp : s * p = q * s := by
    dsimp [s]
    noncomm_ring [hpp, hqq]
  have hsq : s * q = p * s := by
    dsimp [s]
    noncomm_ring [hpp, hqq]
  have hpd : Commute p d := by
    change p * (s * s) = (s * s) * p
    calc
      p * (s * s) = (p * s) * s := (mul_assoc _ _ _).symm
      _ = (s * q) * s := by rw [hsq]
      _ = s * (q * s) := mul_assoc _ _ _
      _ = s * (s * p) := by rw [hsp]
      _ = (s * s) * p := (mul_assoc _ _ _).symm
  have hsd : Commute s d := (mul_assoc s s s).symm
  have hd_norm : ‖(p - q) * (p - q)‖ < 1 := by
    calc
      ‖(p - q) * (p - q)‖ ≤ ‖p - q‖ * ‖p - q‖ := norm_mul_le _ _
      _ ≤ 1 * ‖p - q‖ := mul_le_mul_of_nonneg_right h.le (norm_nonneg _)
      _ < 1 := by simpa only [one_mul] using h
  have hd_eq : d = 1 - (p - q) * (p - q) := by
    dsimp [d, s]
    noncomm_ring [hpp, hqq]
  have hd_unit : IsUnit d := by
    rw [hd_eq]
    exact isUnit_one_sub_of_norm_lt_one hd_norm
  have hd_pos : 0 ≤ d := by
    change 0 ≤ s * s
    simpa only [hs] using (star_mul_self_nonneg s)
  let k := d ^ (-(1 / 2) : ℝ)
  have hk_star : star k = k :=
    (CFC.rpow_nonneg (a := d) (y := -(1 / 2))).star_eq
  have hcs : Commute k s := by
    dsimp [k]
    rw [CFC.rpow_eq_cfc_real hd_pos]
    exact hsd.symm.cfc_real _
  have hcp : Commute k p := by
    dsimp [k]
    rw [CFC.rpow_eq_cfc_real hd_pos]
    exact hpd.symm.cfc_real _
  have hkk : k * k * d = 1 := by
    calc
      k * k * d = d ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) * d ^ (1 : ℝ) := by
        rw [CFC.rpow_add hd_unit, CFC.rpow_one d hd_pos]
      _ = 1 := by
        rw [← CFC.rpow_add hd_unit, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) + 1 = 0 by norm_num,
          CFC.rpow_zero d hd_pos]
  have hu_star : star (s * k) = s * k := by
    rw [star_mul, hs, hk_star, hcs.eq]
  have hu_sq : s * k * (s * k) = 1 := by
    calc
      s * k * (s * k) = (k * s) * (k * s) := by rw [hcs.eq]
      _ = k * (s * k) * s := by simp only [mul_assoc]
      _ = (k * k) * d := by rw [← hcs.eq]; simp only [d, mul_assoc]
      _ = 1 := hkk
  let u : unitary B := ⟨s * k, Unitary.mem_iff.mpr ⟨by rwa [hu_star], by rwa [hu_star]⟩⟩
  refine ⟨u, ?_⟩
  change s * k * p = q * (s * k)
  rw [mul_assoc, hcp.eq, ← mul_assoc, hsp, mul_assoc]

/-- A norm-continuous path of star projections puts its endpoints in one unitary orbit. -/
theorem omaProjectionPathUnitary {B : Type*} [CStarAlgebra B] {p q : B}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (γ : Path (⟨p, hp⟩ : {x : B // IsStarProjection x}) ⟨q, hq⟩) :
    ∃ u : unitary B, (u : B) * p * star (u : B) = q := by
  let S : Set unitInterval := {t | ∃ u : unitary B, (u : B) * p = (γ t : B) * (u : B)}
  have hγ : Continuous (fun t : unitInterval => (γ t : B)) :=
    continuous_subtype_val.comp γ.continuous
  have hnear (t : unitInterval) :
      ∀ᶠ t' in 𝓝 t, ‖(γ t : B) - (γ t' : B)‖ < 1 := by
    have hh : Continuous (fun t' : unitInterval => ‖(γ t : B) - (γ t' : B)‖) :=
      (continuous_const.sub hγ).norm
    have ht : ‖(γ t : B) - (γ t : B)‖ < 1 := by simp
    exact hh.continuousAt.eventually_mem (gt_mem_nhds ht)
  have htransfer {t t' : unitInterval}
      (h : ‖(γ t : B) - (γ t' : B)‖ < 1) (ht : t ∈ S) : t' ∈ S := by
    obtain ⟨u, hu⟩ := ht
    obtain ⟨v, hv⟩ := omaProjectionNearbyIntertwiner (γ t).property (γ t').property h
    refine ⟨v * u, ?_⟩
    change ((v : B) * (u : B)) * p = (γ t' : B) * ((v : B) * (u : B))
    rw [mul_assoc, hu, ← mul_assoc, hv, mul_assoc]
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [hnear t] with t' ht'
    exact htransfer ht' ht
  have hSc : IsClosed S := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [hnear t] with t' ht'
    intro hmem
    apply ht
    apply htransfer _ hmem
    rwa [norm_sub_rev]
  have h0 : (0 : unitInterval) ∈ S := by
    refine ⟨1, ?_⟩
    simp
  have hS : S = univ := (show IsClopen S from ⟨hSc, hSo⟩).eq_univ ⟨0, h0⟩
  have h1 : (1 : unitInterval) ∈ S := by simp [hS]
  obtain ⟨u, hu⟩ := h1
  have hv : (u : B) * p = q * (u : B) := by simpa using hu
  refine ⟨u, ?_⟩
  rw [hv, mul_assoc, Unitary.mul_star_self_of_mem u.property, mul_one]

namespace Mo137538Suspension

open scoped unitInterval

noncomputable section

section Unital

variable {k B : Type*} [Fintype k] [DecidableEq k]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private theorem continuous_cstarMatrixOf {m n X : Type*} [Fintype m] [Fintype n]
    [TopologicalSpace X] (f : X → m → n → B)
    (h : ∀ i j, Continuous fun x => f x i j) :
    Continuous fun x => CStarMatrix.ofMatrix (Matrix.of (f x)) := by
  exact (CStarMatrix.ofMatrixL (m := m) (n := n) (A := B)).continuous.comp
    (continuous_matrix h)

private theorem continuous_entry {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) : Continuous fun M : CStarMatrix m n B => M i j :=
  (CStarMatrix.ofMatrixL (m := m) (n := n) (A := B)).symm.continuous.matrix_elem i j

/-- Assemble a matrix of one-by-one paths into a path of matrices. -/
def packPaths (M : Matrix k k (MatrixPaths Unit B)) : MatrixPaths k B where
  toFun t := CStarMatrix.ofMatrix (Matrix.of fun i j => M i j t () ())
  continuous_toFun := continuous_cstarMatrixOf _ fun i j =>
    (continuous_entry () ()).comp (M i j).continuous

/-- Obtain the one-by-one path of the specified entry of a matrix path. -/
def unpackPath (f : MatrixPaths k B) (i j : k) : MatrixPaths Unit B where
  toFun t := CStarMatrix.ofMatrix (Matrix.of fun _ _ => f t i j)
  continuous_toFun := continuous_cstarMatrixOf _ fun _ _ =>
    (continuous_entry i j).comp f.continuous

@[simp] theorem packPaths_apply (M : Matrix k k (MatrixPaths Unit B)) (t : I) (i j : k) :
    packPaths M t i j = M i j t () () := rfl

@[simp] theorem unpackPath_apply (f : MatrixPaths k B) (i j : k) (t : I) (a b : Unit) :
    unpackPath f i j t a b = f t i j := rfl

theorem continuous_packPaths : Continuous (packPaths (k := k) (B := B)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_cstarMatrixOf _ fun i j => (continuous_entry () ()).comp
    (((continuous_apply_apply i j).comp continuous_fst).eval continuous_snd)

theorem continuous_unpackPath (i j : k) :
    Continuous fun f : MatrixPaths k B => unpackPath f i j := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_cstarMatrixOf _ fun _ _ =>
    (continuous_entry i j).comp (continuous_fst.eval continuous_snd)

theorem packPaths_mem_boundary (M : Matrix k k (MatrixPaths Unit B))
    (hM : ∀ i j, M i j ∈ boundary Unit B) : packPaths M ∈ boundary k B := by
  rw [mem_boundary_iff]
  have hs : ∀ i j, ∃ c : ℂ, algebraMap ℂ B c = M i j 0 () () := by
    intro i j
    obtain ⟨-, N, hN⟩ := (mem_boundary_iff Unit B _).mp (hM i j)
    exact ⟨N () (), congrArg (fun x : CStarMatrix Unit Unit B => x () ()) hN⟩
  refine ⟨CStarMatrix.ext fun i j => ?_, ?_⟩
  · exact congrArg (fun x : CStarMatrix Unit Unit B => x () ())
      ((mem_boundary_iff Unit B _).mp (hM i j)).1
  · let N : CStarMatrix k k ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun i j => Classical.choose (hs i j))
    exact ⟨N, CStarMatrix.ext fun i j => Classical.choose_spec (hs i j)⟩

theorem unpackPath_mem_boundary (f : MatrixPaths k B) (hf : f ∈ boundary k B) (i j : k) :
    unpackPath f i j ∈ boundary Unit B := by
  obtain ⟨heq, N, hN⟩ := (mem_boundary_iff k B f).mp hf
  rw [mem_boundary_iff]
  refine ⟨CStarMatrix.ext fun _ _ => ?_, ?_⟩
  · exact congrArg (fun x : CStarMatrix k k B => x i j) heq
  · let n : CStarMatrix Unit Unit ℂ := CStarMatrix.ofMatrix (Matrix.of fun _ _ => N i j)
    exact ⟨n, CStarMatrix.ext fun _ _ =>
      congrArg (fun x : CStarMatrix k k B => x i j) hN⟩

/-- The entry-by-entry identification of matrices over the scalar-boundary algebra with
the matrix-valued scalar-boundary path model. Continuity uses the compact-open topology. -/
def boundaryCurrying : Matrix k k (Boundary Unit B) ≃ₜ Boundary k B where
  toFun M := ⟨packPaths (Matrix.of fun i j => (M i j : MatrixPaths Unit B)),
    packPaths_mem_boundary _ fun i j => (M i j).property⟩
  invFun f := Matrix.of fun i j =>
    ⟨unpackPath (f : MatrixPaths k B) i j, unpackPath_mem_boundary _ f.property i j⟩
  left_inv M := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    refine CStarMatrix.ext fun a b => ?_
    cases a
    cases b
    rfl
  right_inv f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    exact CStarMatrix.ext fun i j => rfl
  continuous_toFun := (continuous_packPaths.comp <| continuous_matrix fun i j =>
    continuous_subtype_val.comp (continuous_apply_apply i j)).subtype_mk _
  continuous_invFun := continuous_matrix fun i j =>
    ((continuous_unpackPath i j).comp continuous_subtype_val).subtype_mk _

@[simp] theorem boundaryCurrying_apply (M : Matrix k k (Boundary Unit B)) (t : I) (i j : k) :
    ((boundaryCurrying M : Boundary k B) : MatrixPaths k B) t i j =
      (M i j : MatrixPaths Unit B) t () () := rfl

private def entryEval (S : StarSubalgebra ℂ (MatrixPaths Unit B)) (t : I) :
    S →⋆ₐ[ℂ] B :=
  ((CStarMatrix.toOneByOne Unit ℂ B).symm.toStarAlgHom.comp (evalPath Unit B t)).comp S.subtype

private def starCurrying
    {S : StarSubalgebra ℂ (MatrixPaths Unit B)} {T : StarSubalgebra ℂ (MatrixPaths k B)}
    (e : Matrix k k S ≃ T)
    (he : ∀ (M : Matrix k k S) (t : I) (i j : k),
      (e M : MatrixPaths k B) t i j = (M i j : MatrixPaths Unit B) t () ()) :
    Matrix k k S ≃⋆ₐ[ℂ] T where
  toEquiv := e
  map_mul' M N := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply CStarMatrix.ext
    intro i j
    change (e (M * N) : MatrixPaths k B) t i j =
      ((e M : MatrixPaths k B) t * (e N : MatrixPaths k B) t) i j
    simp only [CStarMatrix.mul_apply, he]
    change entryEval S t ((M * N) i j) = ∑ l, entryEval S t (M i l) * entryEval S t (N l j)
    simp only [Matrix.mul_apply, map_sum, map_mul]
  map_add' M N := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply CStarMatrix.ext
    intro i j
    change (e (M + N) : MatrixPaths k B) t i j =
      (e M : MatrixPaths k B) t i j + (e N : MatrixPaths k B) t i j
    simp only [he, Matrix.add_apply] <;> rfl
  map_star' M := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply CStarMatrix.ext
    intro i j
    change (e (star M) : MatrixPaths k B) t i j = star ((e M : MatrixPaths k B) t j i)
    simp only [he, Matrix.star_apply] <;> rfl
  map_smul' c M := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply CStarMatrix.ext
    intro i j
    change (e (c • M) : MatrixPaths k B) t i j = c • (e M : MatrixPaths k B) t i j
    simp only [he, Matrix.smul_apply] <;> rfl

/-- The same correspondence as a complex star algebra equivalence. -/
def boundaryStarCurrying : Matrix k k (Boundary Unit B) ≃⋆ₐ[ℂ] Boundary k B :=
  starCurrying boundaryCurrying.toEquiv boundaryCurrying_apply

end Unital

section NonUnital

variable {k A : Type*} [Fintype k] [DecidableEq k] [NonUnitalCStarAlgebra A]

theorem packPaths_mem_nonunitalBoundary (M : Matrix k k (MatrixPaths Unit (Unitization ℂ A)))
    (hM : ∀ i j, M i j ∈ nonunitalBoundary Unit A) :
    packPaths M ∈ nonunitalBoundary k A := by
  rw [mem_nonunitalBoundary_components]
  exact ⟨fun t i j =>
    ((mem_nonunitalBoundary_components Unit A _).mp (hM i j)).1 t () (),
    fun i j => ((mem_nonunitalBoundary_components Unit A _).mp (hM i j)).2.1 () (),
    fun i j => ((mem_nonunitalBoundary_components Unit A _).mp (hM i j)).2.2 () ()⟩

theorem unpackPath_mem_nonunitalBoundary (f : MatrixPaths k (Unitization ℂ A))
    (hf : f ∈ nonunitalBoundary k A) (i j : k) :
    unpackPath f i j ∈ nonunitalBoundary Unit A := by
  rw [mem_nonunitalBoundary_components]
  obtain ⟨hfst, h₀, h₁⟩ := (mem_nonunitalBoundary_components k A f).mp hf
  exact ⟨fun t _ _ => hfst t i j, fun _ _ => h₀ i j, fun _ _ => h₁ i j⟩

/-- Entry-by-entry identification for matrices over the unitized nonunital suspension. -/
def nonunitalBoundaryCurrying : Matrix k k (NonunitalBoundary Unit A) ≃ₜ NonunitalBoundary k A where
  toFun M := ⟨packPaths (Matrix.of fun i j => (M i j : MatrixPaths Unit (Unitization ℂ A))),
    packPaths_mem_nonunitalBoundary _ fun i j => (M i j).property⟩
  invFun f := Matrix.of fun i j =>
    ⟨unpackPath (f : MatrixPaths k (Unitization ℂ A)) i j,
      unpackPath_mem_nonunitalBoundary _ f.property i j⟩
  left_inv M := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    refine CStarMatrix.ext fun a b => ?_
    cases a
    cases b
    rfl
  right_inv f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    exact CStarMatrix.ext fun i j => rfl
  continuous_toFun := (continuous_packPaths.comp <| continuous_matrix fun i j =>
    continuous_subtype_val.comp (continuous_apply_apply i j)).subtype_mk _
  continuous_invFun := continuous_matrix fun i j =>
    ((continuous_unpackPath i j).comp continuous_subtype_val).subtype_mk _

@[simp] theorem nonunitalBoundaryCurrying_apply (M : Matrix k k (NonunitalBoundary Unit A))
    (t : I) (i j : k) :
    ((nonunitalBoundaryCurrying M : NonunitalBoundary k A) :
      MatrixPaths k (Unitization ℂ A)) t i j =
      (M i j : MatrixPaths Unit (Unitization ℂ A)) t () () := rfl

/-- The nonunital-suspension correspondence preserves the star algebra operations. -/
def nonunitalBoundaryStarCurrying :
    Matrix k k (NonunitalBoundary Unit A) ≃⋆ₐ[ℂ] NonunitalBoundary k A :=
  starCurrying nonunitalBoundaryCurrying.toEquiv nonunitalBoundaryCurrying_apply

end NonUnital

end

end Mo137538Suspension

open Complex selfAdjoint Unitary
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Mo137538Rotation

/-- A finite spectrum admits a logarithm on the spectrum by continuous functional calculus. -/
theorem joined_one_of_finite_spectrum {A : Type*} [CStarAlgebra A] (u : unitary A)
    (hfin : (spectrum ℂ (u : A)).Finite) : Joined 1 u := by
  suffices expUnitary (argSelfAdjoint u) = u by
    rw [← this]
    exact selfAdjoint.joined_one_expUnitary _
  ext
  have : ContinuousOn arg (spectrum ℂ (u : A)) := hfin.continuousOn arg
  rw [expUnitary_coe, argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
    ← cfc_comp_smul .., ← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ (u : A)]
  refine cfc_congr fun y hy ↦ ?_
  have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hy
  have hlog : Complex.I * (y.arg : ℂ) = log y :=
    Complex.ext (by simp [log_re, hy₁]) (by simp [log_im])
  simpa [← exp_eq_exp_ℂ, hlog] using exp_log (by aesop)

/-- Every unitary complex matrix can be joined to the identity by unitaries. -/
theorem joined_one_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (u : unitary (Matrix n n ℂ)) : Joined 1 u :=
  joined_one_of_finite_spectrum u (u : Matrix n n ℂ).finite_spectrum

/-- The same path result for the C⋆-matrix copy with its module operator norm. -/
theorem joined_one_cstarMatrix_complex {n : Type*} [Fintype n] [DecidableEq n]
    (u : unitary (CStarMatrix n n ℂ)) : Joined 1 u := by
  apply joined_one_of_finite_spectrum u
  let e : Matrix n n ℂ ≃ₐ[ℂ] CStarMatrix n n ℂ := CStarMatrix.ofMatrixStarAlgEquiv.toAlgEquiv
  rw [← AlgEquiv.spectrum_eq e.symm (u : CStarMatrix n n ℂ)]
  exact Matrix.finite_spectrum (e.symm (u : CStarMatrix n n ℂ))

section BlockRotation

open Matrix

variable {D n : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [Fintype n] [DecidableEq n]

private abbrev Square (n D : Type*) := CStarMatrix n n D

/-- Four blocks interpreted as a matrix in the C⋆-norm. -/
def blocks (a b c d : Square n D) : Square (n ⊕ n) D :=
  CStarMatrix.ofMatrix (fromBlocks a b c d)

@[simp] theorem blocks_one : blocks (1 : Square n D) 0 0 1 = 1 :=
  Matrix.fromBlocks_one

@[simp] theorem blocks_star (a b c d : Square n D) :
    star (blocks a b c d) = blocks (star a) (star c) (star b) (star d) :=
  Matrix.fromBlocks_conjTranspose _ _ _ _

theorem blocks_mul (a b c d e f g h : Square n D) :
    blocks a b c d * blocks e f g h =
      blocks (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) :=
  Matrix.fromBlocks_multiply _ _ _ _ _ _ _ _

/-- The scalar rotation, with angle `θ`, of two copies of the free module. -/
noncomputable def rotation (θ : ℝ) : Square (n ⊕ n) D :=
  blocks (Real.cos θ • 1) (Real.sin θ • 1) ((-Real.sin θ) • 1) (Real.cos θ • 1)

theorem rotation_mem (θ : ℝ) : rotation (n := n) (D := D) θ ∈ unitary _ := by
  have hs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    simpa [pow_two] using Real.cos_sq_add_sin_sq θ
  have hs' : Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ = 1 := by
    rwa [add_comm]
  have hc : Real.cos θ * Real.sin θ = Real.sin θ * Real.cos θ := mul_comm _ _
  rw [Unitary.mem_iff]
  constructor <;>
    simp [rotation, blocks_mul, star_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← add_smul, hs, hs', hc, mul_neg, neg_mul, neg_mul_neg]

theorem rotation_continuous : Continuous (rotation (n := n) (D := D)) := by
  rw [show rotation (n := n) (D := D) = fun θ : ℝ ↦ CStarMatrix.ofMatrix
        (fromBlocks (Real.cos θ • 1) (Real.sin θ • 1) ((-Real.sin θ) • 1)
          (Real.cos θ • 1)) from rfl, CStarMatrix.ofMatrix_eq_ofMatrixL]
  apply (CStarMatrix.ofMatrixL (m := n ⊕ n) (n := n ⊕ n) (A := D)).continuous.comp
  refine continuous_matrix fun i j ↦ ?_
  cases i <;> cases j <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply] <;> fun_prop

/-- The product whose endpoints are the identity and the block diagonal unitary. -/
noncomputable def rotationHomotopy (u : Square n D) (θ : ℝ) : Square (n ⊕ n) D :=
  blocks u 0 0 1 * rotation θ * blocks 1 0 0 (star u) * star (rotation θ)

/-- The path from the identity to the block diagonal product of a unitary and its adjoint. -/
noncomputable def rotationPath (u : unitary (Square n D)) :
    Path (1 : Square (n ⊕ n) D) (blocks (u : Square n D) 0 0 (star (u : Square n D))) where
  toFun t := rotationHomotopy ↑u ((1 - (t : ℝ)) * (Real.pi / 2))
  continuous_toFun := by
    have hr : Continuous (fun t : unitInterval ↦
        rotation (n := n) (D := D) ((1 - (t : ℝ)) * (Real.pi / 2))) :=
      rotation_continuous.comp (by fun_prop)
    exact ((continuous_const.mul hr).mul continuous_const).mul hr.star
  source' := by
    have h₂ : (u : Square n D) * star (u : Square n D) = 1 := Unitary.coe_mul_star_self u
    change rotationHomotopy (u : Square n D) ((1 - (0 : ℝ)) * (Real.pi / 2)) = 1
    simp only [rotationHomotopy, rotation, sub_zero, one_mul,
      Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, neg_smul, blocks_star,
      star_zero, star_one, star_neg, blocks_mul, mul_zero, zero_mul, one_mul, mul_one, mul_neg,
      neg_mul, neg_neg, zero_add, add_zero, h₂, blocks_one]
  target' := by
    change rotationHomotopy (u : Square n D) ((1 - (1 : ℝ)) * (Real.pi / 2)) = _
    simp only [rotationHomotopy, rotation, sub_self, zero_mul,
      Real.cos_zero, Real.sin_zero, zero_smul, one_smul, neg_zero, blocks_one, mul_one, one_mul,
      star_one, blocks_mul, mul_zero, zero_add, add_zero]

@[simp] theorem rotationPath_apply (u : unitary (Square n D)) (t : unitInterval) :
    rotationPath u t = rotationHomotopy ↑u ((1 - (t : ℝ)) * (Real.pi / 2)) := rfl

theorem rotationPath_mem (u : unitary (Square n D)) (t : unitInterval) :
    rotationPath u t ∈ unitary _ := by
  have h₁ : star (u : Square n D) * (u : Square n D) = 1 := Unitary.coe_star_mul_self u
  have h₂ : (u : Square n D) * star (u : Square n D) = 1 := Unitary.coe_mul_star_self u
  have ha : blocks (u : Square n D) 0 0 1 ∈ unitary _ := by
    simp [Unitary.mem_iff, blocks_mul, h₁, h₂]
  have hb : blocks 1 0 0 (star (u : Square n D)) ∈ unitary _ := by
    simp [Unitary.mem_iff, blocks_mul, h₁, h₂]
  let θ : ℝ := (1 - (t : ℝ)) * (Real.pi / 2)
  exact (unitary _).mul_mem ((unitary _).mul_mem ((unitary _).mul_mem ha
    (rotation_mem θ)) hb) ((Unitary.star_mem_iff).2 (rotation_mem θ))

/-- The block diagonal unitary is in the identity component. -/
theorem joined_one_blocks (u : unitary (Square n D)) :
    ∃ p : Path (1 : Square (n ⊕ n) D) (blocks (u : Square n D) 0 0 (star (u : Square n D))),
      ∀ t, p t ∈ unitary _ :=
  ⟨rotationPath u, rotationPath_mem u⟩

section ScalarQuotient

variable {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]

private noncomputable abbrev matrixMap (f : D →⋆ₐ[ℂ] E) (n : Type*) [Fintype n] :=
  CStarMatrix.mapₙₐ (n := n) f.toNonUnitalStarAlgHom

private theorem matrixMap_blocks (f : D →⋆ₐ[ℂ] E) (a b c d : Square n D) :
    matrixMap f (n ⊕ n) (blocks a b c d) =
      blocks (matrixMap f n a) (matrixMap f n b) (matrixMap f n c) (matrixMap f n d) :=
  Matrix.fromBlocks_map _ _ _ _ _

private theorem matrixMap_one (f : D →⋆ₐ[ℂ] E) : matrixMap f n (1 : Square n D) = 1 :=
  Matrix.map_one f (map_zero f) (map_one f)

private theorem matrixMap_smul (f : D →⋆ₐ[ℂ] E) (r : ℝ) (a : Square n D) :
    matrixMap f n (r • a) = r • matrixMap f n a := by
  refine CStarMatrix.ext fun i j ↦ ?_
  change f (r • a i j) = r • f (a i j)
  exact f.toAlgHom.map_smul_of_tower r (a i j)

private theorem matrixMap_rotation (f : D →⋆ₐ[ℂ] E) (θ : ℝ) :
    matrixMap f (n ⊕ n) (rotation (n := n) (D := D) θ) = rotation (n := n) (D := E) θ := by
  simp only [rotation, matrixMap_blocks, matrixMap_smul, matrixMap_one]

/-- Passing to a quotient in which the unitary is the identity makes the entire path constant. -/
theorem matrixMap_rotationHomotopy (f : D →⋆ₐ[ℂ] E) (u : Square n D)
    (hu : (CStarMatrix.ofMatrix.symm u).map f = 1) (θ : ℝ) :
    matrixMap f (n ⊕ n) (rotationHomotopy u θ) = 1 := by
  have hu' : matrixMap f n u = 1 := hu
  simp only [rotationHomotopy, map_mul, map_star, matrixMap_blocks, matrixMap_rotation,
    matrixMap_one, map_zero, hu', star_one, blocks_one, one_mul, mul_one]
  exact Unitary.mul_star_self_of_mem (rotation_mem (n := n) (D := E) θ)

end ScalarQuotient

end BlockRotation

end Mo137538Rotation

open scoped Matrix unitInterval
open Matrix


namespace MO137538

variable {i j B : Type*} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  [CStarAlgebra B]

@[simp] theorem upperBlock_diagonal (a : Mat i B) (b : Mat j B) :
    upperBlock (diagonalBlocks a b) = a := rfl

@[simp] theorem upperBlock_one : upperBlock (1 : Mat (i ⊕ j) B) = 1 := by
  classical
  change Matrix.toBlocks₁₁ (1 : Matrix (i ⊕ j) (i ⊕ j) B) = _
  rw [← Matrix.fromBlocks_one]
  rfl

@[simp] theorem upperBlock_star (a : Mat (i ⊕ j) B) :
    upperBlock (star a) = star (upperBlock a) := rfl

@[simp] theorem diagonalBlocks_star (a : Mat i B) (b : Mat j B) :
    star (diagonalBlocks a b) = diagonalBlocks (star a) (star b) := by
  change (Matrix.fromBlocks _ 0 0 _)ᴴ = Matrix.fromBlocks _ 0 0 _
  rw [Matrix.fromBlocks_conjTranspose]
  rw [Matrix.conjTranspose_zero, Matrix.conjTranspose_zero]
  rfl

theorem continuous_upperBlock : Continuous (upperBlock : Mat (i ⊕ j) B → Mat i B) := by
  change Continuous (fun a : i ⊕ j → i ⊕ j → B => fun s t => a (.inl s) (.inl t))
  exact continuous_pi fun s => continuous_pi fun t =>
    (continuous_apply (Sum.inl t : i ⊕ j)).comp (continuous_apply (Sum.inl s : i ⊕ j))

private theorem lowerLeft_eq_zero {a : Mat (i ⊕ j) B}
    (h : Commute a cornerProjection) : Matrix.toBlocks₂₁ a = 0 := by
  let x : Matrix (i ⊕ j) (i ⊕ j) B := a
  let e := Matrix.fromBlocks (1 : Matrix i i B) 0 0 (0 : Matrix j j B)
  have hx : x * e = e * x := h.eq
  nth_rw 1 2 [← Matrix.fromBlocks_toBlocks x] at hx
  change Matrix.toBlocks₂₁ x = 0
  simpa only [e, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁,
    Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] using
    congrArg Matrix.toBlocks₂₁ hx

theorem upperBlock_mul {a b : Mat (i ⊕ j) B} (hb : Commute b cornerProjection) :
    upperBlock (a*b) = upperBlock a * upperBlock b := by
  have hbl := lowerLeft_eq_zero hb
  change Matrix.toBlocks₁₁ (CStarMatrix.ofMatrix.symm a * CStarMatrix.ofMatrix.symm b) =
    Matrix.toBlocks₁₁ (CStarMatrix.ofMatrix.symm a) *
      Matrix.toBlocks₁₁ (CStarMatrix.ofMatrix.symm b)
  conv_lhs =>
    rw [← Matrix.fromBlocks_toBlocks (CStarMatrix.ofMatrix.symm a),
      ← Matrix.fromBlocks_toBlocks (CStarMatrix.ofMatrix.symm b)]
  change Matrix.toBlocks₂₁ (CStarMatrix.ofMatrix.symm b) = 0 at hbl
  simp [Matrix.fromBlocks_multiply, hbl]

theorem diagonalBlocks_commute_corner (a : Mat i B) (b : Mat j B) :
    Commute (diagonalBlocks a b) cornerProjection := by
  let x := Matrix.fromBlocks (CStarMatrix.ofMatrix.symm a) 0 0 (CStarMatrix.ofMatrix.symm b)
  let e := Matrix.fromBlocks (1 : Matrix i i B) 0 0 (0 : Matrix j j B)
  show x * e = e * x
  dsimp [x, e]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem cornerProjection_isStarProjection : IsStarProjection (cornerProjection : Mat (i ⊕ j) B) := by
  constructor
  · let e := Matrix.fromBlocks (1 : Matrix i i B) 0 0 (0 : Matrix j j B)
    show e * e = e
    simp [e, Matrix.fromBlocks_multiply]
  · show star (diagonalBlocks (1 : Mat i B) (0 : Mat j B)) = diagonalBlocks 1 0
    rw [diagonalBlocks_star, star_one, star_zero]

theorem upperBlock_unitary (a : unitary (Mat (i ⊕ j) B))
    (ha : Commute (a : Mat (i ⊕ j) B) cornerProjection) : upperBlock (a : Mat (i ⊕ j) B) ∈
      unitary (Mat i B) := by
  have hc : Commute (star (a : Mat (i ⊕ j) B)) cornerProjection := by
    have hh := congrArg star ha.eq
    change star _ * cornerProjection = cornerProjection * star _
    simpa only [star_mul, cornerProjection_isStarProjection.isSelfAdjoint.star_eq] using hh.symm
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · rw [← upperBlock_star, ← upperBlock_mul ha, Unitary.star_mul_self_of_mem a.prop, upperBlock_one]
  · rw [← upperBlock_star, ← upperBlock_mul hc, Unitary.mul_star_self_of_mem a.prop, upperBlock_one]

/-- Transport of the corner after trivialising the two families of projections. -/
theorem transportedCorner_commutes {u v g : unitary (Mat (i ⊕ j) B)}
    (h : (g : Mat (i ⊕ j) B) * ((u : Mat (i ⊕ j) B) * cornerProjection * star (u : Mat (i ⊕ j) B)) *
      star (g : Mat (i ⊕ j) B) =
      (v : Mat (i ⊕ j) B) * cornerProjection * star (v : Mat (i ⊕ j) B)) :
    Commute ((star (v : Mat (i ⊕ j) B)) * g * u) cornerProjection := by
  have cancel (q : unitary (Mat (i ⊕ j) B)) (x : Mat (i ⊕ j) B) :
      star (q : Mat (i ⊕ j) B) * ((q : Mat (i ⊕ j) B) * x) = x := by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem q.prop, one_mul]
  have hh := congrArg
    (fun x : Mat (i ⊕ j) B => star (v : Mat (i ⊕ j) B) * x * g * u) h
  change ((star (v : Mat (i ⊕ j) B)) * (g : Mat (i ⊕ j) B) * (u : Mat (i ⊕ j) B)) * cornerProjection =
      cornerProjection * ((star (v : Mat (i ⊕ j) B)) * (g : Mat (i ⊕ j) B) * (u : Mat (i ⊕ j) B))
  simpa only [mul_assoc, cancel, Unitary.star_mul_self_of_mem u.prop, mul_one] using hh

theorem cornerPath
    (wu wv g : C(unitInterval, unitary (Mat (i ⊕ j) B)))
    (u v d : unitary (Mat i B)) (u' v' : Mat j B)
    (wu₀ : wu 0 = 1) (wv₀ : wv 0 = 1)
    (wu₁ : (wu 1 : Mat (i ⊕ j) B) = diagonalBlocks (u : Mat i B) u')
    (wv₁ : (wv 1 : Mat (i ⊕ j) B) = diagonalBlocks (v : Mat i B) v')
    (hg₀ : upperBlock (g 0 : Mat (i ⊕ j) B) = (d : Mat i B))
    (hg₁ : g 1 = g 0)
    (hTransport : ∀ t,
      (g t : Mat (i ⊕ j) B) *
        ((wu t : Mat (i ⊕ j) B) * cornerProjection * star (wu t : Mat (i ⊕ j) B)) *
          star (g t : Mat (i ⊕ j) B) =
        (wv t : Mat (i ⊕ j) B) * cornerProjection * star (wv t : Mat (i ⊕ j) B)) :
    Joined d (star v * d * u) := by
  have hC (t : unitInterval) :
      Commute (star (wv t : Mat (i ⊕ j) B) * (g t : Mat (i ⊕ j) B) * (wu t : Mat (i ⊕ j) B))
        cornerProjection := transportedCorner_commutes (hTransport t)
  let transported (t : unitInterval) := star (wv t) * g t * wu t
  let f (t : unitInterval) : unitary (Mat i B) :=
    ⟨upperBlock (transported t : Mat (i ⊕ j) B), upperBlock_unitary (transported t) (hC t)⟩
  have hF : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_upperBlock.comp
      ((((continuous_subtype_val.comp wv.continuous).star).mul
          (continuous_subtype_val.comp g.continuous)).mul
          (continuous_subtype_val.comp wu.continuous))
  refine ⟨⟨⟨f, hF⟩, ?_, ?_⟩⟩
  · apply Subtype.ext
    change upperBlock (star (wv 0 : Mat (i ⊕ j) B) * (g 0 : Mat (i ⊕ j) B) *
      (wu 0 : Mat (i ⊕ j) B)) = _
    rw [wu₀, wv₀]
    simpa only [OneMemClass.coe_one, star_one, one_mul, mul_one] using hg₀
  · apply Subtype.ext
    change upperBlock (star (wv 1 : Mat (i ⊕ j) B) * (g 1 : Mat (i ⊕ j) B) *
        (wu 1 : Mat (i ⊕ j) B)) = star (v : Mat i B) * (d : Mat i B) * (u : Mat i B)
    have hG : Commute (g 0 : Mat (i ⊕ j) B) cornerProjection := by
      simpa only [wu₀, wv₀, OneMemClass.coe_one, star_one, one_mul, mul_one] using hC 0
    rw [wu₁, wv₁, hg₁, upperBlock_mul (diagonalBlocks_commute_corner ..),
      upperBlock_mul hG, upperBlock_star, upperBlock_diagonal, upperBlock_diagonal, hg₀]

theorem joined_of_cornerPath (u v d : unitary (Mat i B))
    (hd : Joined 1 d) (h : Joined d (star v * d * u)) : Joined u v := by
  have h₁ := hd.map (f := fun z => star z * v * z)
    ((continuous_star.mul continuous_const).mul continuous_id)
  have h₂ := h.map (f := fun z => star d * v * z)
    (continuous_const.mul continuous_id)
  have join₁ : Joined v (star d * v * d) := by simpa using h₁
  have target : star d * v * (star v * d * u) = u := by
    change d⁻¹ * v * (v⁻¹ * d * u) = u
    group
  have join₂ : Joined (star d * v * d) u := by
    change Joined (star d * v * d) (star d * v * (star v * d * u)) at h₂
    rwa [target] at h₂
  exact (join₁.trans join₂).symm

end MO137538

open scoped Matrix unitInterval
open Matrix

namespace MO137538

noncomputable section

variable {i j k B : Type*} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  [Fintype k] [DecidableEq k] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

@[simp] theorem reindexStar_apply (e : i ≃ j) (x : Mat i B) (a b : j) :
    reindexStar e x a b = x (e.symm a) (e.symm b) := rfl

@[simp] theorem diagonalBlocks_mul (a c : Mat i B) (b d : Mat j B) :
    diagonalBlocks a b * diagonalBlocks c d = diagonalBlocks (a * c) (b * d) := by
  change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm a) 0 0 (CStarMatrix.ofMatrix.symm b) *
    Matrix.fromBlocks (CStarMatrix.ofMatrix.symm c) 0 0 (CStarMatrix.ofMatrix.symm d) =
    Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (a*c)) 0 0 (CStarMatrix.ofMatrix.symm (b*d))
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rfl

@[simp] theorem diagonalBlocks_one : diagonalBlocks (1 : Mat i B) (1 : Mat j B) = 1 :=
  Matrix.fromBlocks_one

@[simp] theorem diagonalBlocks_zero : diagonalBlocks (0 : Mat i B) (0 : Mat j B) = 0 :=
  Matrix.fromBlocks_zero

theorem continuous_diagonalBlocks_one :
    Continuous (fun a : Mat i B => diagonalBlocks a (1 : Mat j B)) := by
  change Continuous (fun a : i → i → B => fun s t : i ⊕ j =>
    Matrix.fromBlocks (Matrix.of a) 0 0 (1 : Matrix j j B) s t)
  refine continuous_pi fun s => continuous_pi fun t => ?_
  rcases s with s | s <;> rcases t with t | t
  · change Continuous (fun a : i → i → B => a s t)
    exact (continuous_apply t).comp (continuous_apply s)
  all_goals exact continuous_const

theorem continuous_reindexStar (e : i ≃ j) : Continuous (reindexStar (B := B) e) := by
  change Continuous (fun x : i → i → B => fun a b : j => x (e.symm a) (e.symm b))
  exact continuous_pi fun a => continuous_pi fun b =>
    (continuous_apply (e.symm b)).comp (continuous_apply (e.symm a))

/-- Add identity on the unused coordinates of a frame. -/
def padFrame (w : Mat (i ⊕ i) B) : Mat (i ⊕ (i ⊕ k)) B :=
  reindexStar (Equiv.sumAssoc i i k) (diagonalBlocks w 1)

@[simp] theorem padFrame_one : (padFrame (k := k) (1 : Mat (i ⊕ i) B)) = 1 := by
  simp [padFrame]

@[simp] theorem padFrame_diagonal (u v : Mat i B) :
    padFrame (k := k) (diagonalBlocks u v) = diagonalBlocks u (diagonalBlocks v 1) := by
  apply CStarMatrix.ext
  rintro (x | (x | x)) (y | (y | y)) <;> rfl

@[simp] theorem padProjection_corner :
    (padProjection (k := k) (cornerProjection : Mat (i ⊕ i) B)) = cornerProjection := by
  apply CStarMatrix.ext
  rintro (x | (x | x)) (y | (y | y)) <;> rfl

theorem padFrame_mem_unitary {w : Mat (i ⊕ i) B} (hw : w ∈ unitary _) :
    padFrame (k := k) w ∈ unitary _ := by
  obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.mp hw
  simp [padFrame, Unitary.mem_iff, ← map_mul, ← map_star, h₁, h₂]

theorem padProjection_conjugate (w : Mat (i ⊕ i) B) :
    padProjection (k := k) (w * cornerProjection * star w) =
      padFrame w * cornerProjection * star (padFrame (k := k) w) := by
  rw [← padProjection_corner]
  simp [padProjection, padFrame, ← map_mul, ← map_star]

def paddedUnitaryPath (w : C(I, unitary (Mat (i ⊕ i) B))) :
    C(I, unitary (Mat (i ⊕ (i ⊕ k)) B)) where
  toFun t := ⟨padFrame (w t : Mat (i ⊕ i) B), padFrame_mem_unitary (w t).prop⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_reindexStar _).comp (continuous_diagonalBlocks_one.comp
      (continuous_subtype_val.comp w.continuous))) _

end

end MO137538

open scoped unitInterval
open Mo137538Suspension

namespace MO137538

noncomputable section

abbrev Sq (i B : Type*) := CStarMatrix i i B

variable {i j B : Type*} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private theorem continuous_scalarMatrices {k : Type*} [Fintype k] [DecidableEq k] :
    Continuous (scalarMatrices (k := k) (B := B)) := by
  change Continuous (fun m : k → k → ℂ => fun i j => algebraMap ℂ B (m i j))
  exact continuous_pi fun i => continuous_pi fun j =>
    (algebraMapCLM ℂ B).continuous.comp ((continuous_apply j).comp (continuous_apply i))

/-- Evaluation of a unitary of the unitized suspension is a continuous path of unitaries. -/
def evalBoundaryUnitary (G : unitary (Boundary (i ⊕ j) B)) :
    C(I, unitary (Sq (i ⊕ j) B)) where
  toFun t :=
    ⟨((G : Boundary (i ⊕ j) B) : MatrixPaths (i ⊕ j) B) t, Unitary.mem_iff.mpr
      ⟨congrArg (fun x : Boundary (i ⊕ j) B => (x : MatrixPaths (i ⊕ j) B) t)
        (Unitary.star_mul_self_of_mem G.prop),
       congrArg (fun x : Boundary (i ⊕ j) B => (x : MatrixPaths (i ⊕ j) B) t)
        (Unitary.mul_star_self_of_mem G.prop)⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk ((G : Boundary (i ⊕ j) B) : MatrixPaths (i ⊕ j) B).continuous _

theorem boundaryConjugacy_implies_joined [Nontrivial B]
    (wu wv : C(I, unitary (Sq (i ⊕ j) B))) (u v : unitary (Sq i B))
    (u' v' : Sq j B)
    (wu₀ : wu 0 = 1) (wv₀ : wv 0 = 1)
    (wu₁ : (wu 1 : Sq (i ⊕ j) B) = diagonalBlocks (u : Sq i B) u')
    (wv₁ : (wv 1 : Sq (i ⊕ j) B) = diagonalBlocks (v : Sq i B) v')
    (G : unitary (Boundary (i ⊕ j) B))
    (hTransport : ∀ t,
      (evalBoundaryUnitary G t : Sq (i ⊕ j) B) *
        ((wu t : Sq (i ⊕ j) B) * cornerProjection * star (wu t : Sq (i ⊕ j) B)) *
          star (evalBoundaryUnitary G t : Sq (i ⊕ j) B) =
        (wv t : Sq (i ⊕ j) B) * cornerProjection * star (wv t : Sq (i ⊕ j) B)) :
    Joined u v := by
  let g := evalBoundaryUnitary G
  obtain ⟨S, hS⟩ := endpoint_scalar (i ⊕ j) B (G : Boundary (i ⊕ j) B)
  have hS₀ : scalarMatrices S = (g 0 : Sq (i ⊕ j) B) := hS
  have hg₁ : g 1 = g 0 := Subtype.ext (endpoints_eq _ _ (G : Boundary (i ⊕ j) B)).symm
  have hG : Commute (g 0 : Sq (i ⊕ j) B) cornerProjection := by
    have hComm := transportedCorner_commutes (hTransport 0)
    simpa only [wu₀, wv₀, OneMemClass.coe_one, star_one, one_mul, mul_one] using hComm
  let d : unitary (Sq i B) := ⟨upperBlock (g 0 : Sq (i ⊕ j) B), upperBlock_unitary _ hG⟩
  have hLift : scalarMatrices (upperBlock S) = (d : Sq i B) := by
    change scalarMatrices (upperBlock S) = upperBlock (g 0 : Sq (i ⊕ j) B)
    rw [← hS₀]
    rfl
  have hinj : Function.Injective (scalarMatrices (k := i) (B := B)) :=
    CStarMatrix.map_injective (FaithfulSMul.algebraMap_injective ℂ B)
  have hdu : upperBlock S ∈ unitary (Sq i ℂ) := by
    obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.mp d.prop
    apply Unitary.mem_iff.mpr
    exact ⟨hinj (by simpa only [map_mul, map_star, map_one, hLift] using h₁),
      hinj (by simpa only [map_mul, map_star, map_one, hLift] using h₂)⟩
  let d₀ : unitary (Sq i ℂ) := ⟨upperBlock S, hdu⟩
  let sc : Sq i ℂ →⋆* Sq i B :=
    { toMonoidHom := (scalarMatrices (k := i) (B := B)).toAlgHom.toMonoidHom
      map_star' := fun x => map_star (scalarMatrices (k := i) (B := B)) x }
  let m := Unitary.map sc
  have hm : Continuous m :=
    Continuous.subtype_mk (continuous_scalarMatrices.comp continuous_subtype_val) _
  have hd := (Mo137538Rotation.joined_one_cstarMatrix_complex d₀).map hm
  have hd_eq : m d₀ = d := Subtype.ext hLift
  rw [show m 1 = 1 from map_one _, hd_eq] at hd
  exact joined_of_cornerPath u v d hd
    (cornerPath wu wv g u v d u' v' wu₀ wv₀ wu₁ wv₁ rfl hg₁ hTransport)

end

end MO137538

open scoped Matrix unitInterval MO137538
open Mo137538Suspension

namespace MO137538

noncomputable section

variable {i k B : Type*} [Fintype i] [DecidableEq i] [Fintype k] [DecidableEq k]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def rotationFrame (u : unitary (Mat i B)) : ClutchFrame u where
  path :=
    { toFun := fun t => ⟨Mo137538Rotation.rotationPath u t, Mo137538Rotation.rotationPath_mem u t⟩
      continuous_toFun := Continuous.subtype_mk (Mo137538Rotation.rotationPath u).continuous _ }
  source := Subtype.ext (Mo137538Rotation.rotationPath u).source
  target := (Mo137538Rotation.rotationPath u).target

private theorem projection_orbit {l : Type*} [Fintype l] [DecidableEq l]
    (w : C(I, unitary (Mat (i ⊕ l) B))) (t : I) :
    IsStarProjection (frameOrbit w t) := by
  rw [isStarProjection_iff']
  have hx : star (w t : Mat (i ⊕ l) B) * (w t : Mat (i ⊕ l) B) = 1 :=
    Unitary.star_mul_self_of_mem (w t).prop
  have he : cornerProjection (i := i) (j := l) (B := B) * cornerProjection = cornerProjection :=
    cornerProjection_isStarProjection.isIdempotentElem
  change _ * _ = _ ∧ star _ = _
  constructor
  · change (((w t : Mat (i ⊕ l) B) * cornerProjection * star (w t : Mat (i ⊕ l) B)) *
        ((w t : Mat (i ⊕ l) B) * cornerProjection * star (w t : Mat (i ⊕ l) B))) = _
    calc
      _ = (w t : Mat (i ⊕ l) B) *
          (cornerProjection * (star (w t : Mat (i ⊕ l) B) * (w t : Mat (i ⊕ l) B)) *
           cornerProjection) * star (w t : Mat (i ⊕ l) B) := by simp only [mul_assoc]
      _ = _ := by simp only [hx, mul_one, he]; rfl
  · change star ((w t : Mat (i ⊕ l) B) * cornerProjection * star (w t : Mat (i ⊕ l) B)) = _
    simp only [star_mul, star_star, cornerProjection_isStarProjection.isSelfAdjoint.star_eq,
      mul_assoc, frameOrbit, ContinuousMap.coe_mk]

theorem scalar_corner {l : Type*} [Fintype l] [DecidableEq l] :
    scalarMatrices (B := B) (cornerProjection (i := i) (j := l) (B := ℂ)) =
      cornerProjection (i := i) (j := l) (B := B) := by
  apply CStarMatrix.ext
  rintro (a | a) (b | b)
  all_goals simp [cornerProjection, diagonalBlocks]
  by_cases h : a = b <;> simp [CStarMatrix.one_apply, h]

def Padded (u : unitary (Mat i B)) (F : ClutchFrame u) :
    {p : Boundary (i ⊕ (i ⊕ k)) B // IsStarProjection p} := by
  let w := paddedUnitaryPath (k := k) F.path
  let p := frameOrbit w
  have h₀ : p 0 = cornerProjection := by
    change padFrame (k := k) (F.path 0 : Mat (i ⊕ i) B) * cornerProjection *
      star (padFrame (k := k) (F.path 0 : Mat (i ⊕ i) B)) = cornerProjection
    rw [F.source]
    simp
  have hw : Commute (w 1 : Mat (i ⊕ (i ⊕ k)) B) cornerProjection := by
    change Commute (padFrame (k := k) (F.path 1 : Mat (i ⊕ i) B)) cornerProjection
    rw [F.target, padFrame_diagonal]
    exact diagonalBlocks_commute_corner _ _
  have h₁ : p 1 = cornerProjection := by
    change (w 1 : Mat (i ⊕ (i ⊕ k)) B) * cornerProjection *
        star (w 1 : Mat (i ⊕ (i ⊕ k)) B) = cornerProjection
    rw [hw.eq, mul_assoc, Unitary.mul_star_self_of_mem (w 1).prop, mul_one]
  let bp : Boundary (i ⊕ (i ⊕ k)) B :=
    ⟨p, (mem_boundary_iff _ _ _).mpr ⟨h₀.trans h₁.symm, cornerProjection, scalar_corner.trans h₀.symm⟩⟩
  refine ⟨bp, (isStarProjection_iff' (p := bp)).2 ⟨Subtype.ext (ContinuousMap.ext ?_),
    Subtype.ext (ContinuousMap.ext ?_)⟩⟩
  · intro t
    exact (projection_orbit w t).isIdempotentElem
  · intro t
    exact (projection_orbit w t).isSelfAdjoint.star_eq

theorem paddedTracksJoined [Nontrivial B] {u v : unitary (Mat i B)}
    (F : ClutchFrame u) (G : ClutchFrame v)
    (h : Joined (Padded (k := k) u F) (Padded (k := k) v G)) : Joined u v := by
  let p := Padded (k := k) u F
  let q := Padded (k := k) v G
  obtain ⟨g, hg⟩ := omaProjectionPathUnitary p.prop q.prop h.somePath
  let fu := paddedUnitaryPath (k := k) F.path
  let fv := paddedUnitaryPath (k := k) G.path
  have hsource {z : unitary (Mat i B)} (T : ClutchFrame z) :
      paddedUnitaryPath (k := k) T.path 0 = 1 := by
    apply Subtype.ext
    change padFrame (k := k) (T.path 0 : Mat (i ⊕ i) B) = 1
    rw [T.source]
    exact padFrame_one
  have htarget {z : unitary (Mat i B)} (T : ClutchFrame z) :
      (paddedUnitaryPath (k := k) T.path 1 : Mat (i ⊕ (i ⊕ k)) B) =
        diagonalBlocks (z : Mat i B) (diagonalBlocks (star (z : Mat i B)) (1 : Mat k B)) := by
    change padFrame (k := k) (T.path 1 : Mat (i ⊕ i) B) = _
    rw [T.target, padFrame_diagonal]
  apply boundaryConjugacy_implies_joined fu fv u v _ _ (hsource F) (hsource G) (htarget F) (htarget G) g
  intro t
  have hh := congrArg (fun f : Boundary (i ⊕ (i ⊕ k)) B =>
    (f : MatrixPaths (i ⊕ (i ⊕ k)) B) t) hg
  exact hh

end

end MO137538

namespace MO137538

open Mo137538Rotation Mo137538Suspension
open scoped unitInterval ComplexOrder

noncomputable section

variable {i A : Type*} [Fintype i] [DecidableEq i] [NonUnitalCStarAlgebra A]

private abbrev UMat (i A : Type*) := Mat i (Unitization ℂ A)

private def diagUnitary (a b : unitary (UMat i A)) : unitary (UMat (i ⊕ i) A) :=
  ⟨blocks ↑a 0 0 ↑b, by
    rw [Unitary.mem_iff]
    constructor <;> simp [blocks_mul, Unitary.coe_star_mul_self, Unitary.coe_mul_star_self]⟩

private theorem diagonalConjugatesCorner (a b : unitary (UMat i A)) :
    (diagUnitary a b : UMat (i ⊕ i) A) * cornerProjection *
      star (diagUnitary a b : UMat (i ⊕ i) A) = cornerProjection := by
  have hcomm : Commute (diagUnitary a b : UMat (i ⊕ i) A) cornerProjection :=
    diagonalBlocks_commute_corner (a : UMat i A) (b : UMat i A)
  rw [hcomm.eq, mul_assoc, Unitary.mul_star_self_of_mem (diagUnitary a b).prop, mul_one]

private theorem continuous_diagUnitary :
    Continuous (fun p : unitary (UMat i A) × unitary (UMat i A) ↦ diagUnitary p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : unitary (UMat i A) × unitary (UMat i A) ↦
    CStarMatrix.ofMatrix (Matrix.fromBlocks (↑p.1 : UMat i A) 0 0 (↑p.2 : UMat i A)))
  rw [CStarMatrix.ofMatrix_eq_ofMatrixL]
  apply (CStarMatrix.ofMatrixL (m := i ⊕ i) (n := i ⊕ i)
    (A := Unitization ℂ A)).continuous.comp
  refine continuous_matrix fun a b ↦ ?_
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change Continuous (fun p : unitary (UMat i A) × unitary (UMat i A) ↦ (p.1 : UMat i A) a b)
      have h : Continuous (fun M : UMat i A ↦ M a b) :=
        (CStarMatrix.ofMatrixL (m := i) (n := i) (A := Unitization ℂ A)).symm.continuous.matrix_elem a b
      exact h.comp (continuous_subtype_val.comp continuous_fst)
    | inr b => exact continuous_const
  | inr a =>
    cases b with
    | inl b => exact continuous_const
    | inr b =>
      change Continuous (fun p : unitary (UMat i A) × unitary (UMat i A) ↦ (p.2 : UMat i A) a b)
      have h : Continuous (fun M : UMat i A ↦ M a b) :=
        (CStarMatrix.ofMatrixL (m := i) (n := i) (A := Unitization ℂ A)).symm.continuous.matrix_elem a b
      exact h.comp (continuous_subtype_val.comp continuous_snd)

private theorem scalarPart_corner :
    scalarPart (i ⊕ i) A (cornerProjection : UMat (i ⊕ i) A) =
      (cornerProjection : Mat (i ⊕ i) ℂ) := by
  refine CStarMatrix.ext fun a b ↦ ?_
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change ((1 : UMat i A) a b).fst = (1 : Mat i ℂ) a b
      simp only [CStarMatrix.one_apply]
      split_ifs <;> rfl
    | inr b => rfl
  | inr a => cases b <;> rfl

/-- Every unitary in the unitization admits a clutching frame whose corner projection has
constant scalar part. -/
theorem existsNonunitalFrame (u : unitary (UMat i A)) :
    ∃ w : C(I, unitary (UMat (i ⊕ i) A)),
      w 0 = 1 ∧
      (w 1 : UMat (i ⊕ i) A) = diagonalBlocks (u : UMat i A) (star (u : UMat i A)) ∧
      ∀ t, scalarPart (i ⊕ i) A ((w t : UMat (i ⊕ i) A) * cornerProjection *
        star (w t : UMat (i ⊕ i) A)) = (cornerProjection : Mat (i ⊕ i) ℂ) := by
  let z := Unitary.map (StarMonoidHom.ofClass (scalarPart i A)) u
  let lift := Unitary.map (StarMonoidHom.ofClass (scalarMatrices (k := i) (B := Unitization ℂ A)))
  have hlift (x : Mat i ℂ) : scalarPart i A (scalarMatrices x) = x := by
    refine CStarMatrix.ext fun a b ↦ ?_
    simp [Unitization.algebraMap_eq_inl, Unitization.fst_inl]
  have hscalarMatrices_cont : Continuous (scalarMatrices (k := i) (B := Unitization ℂ A)) := by
    change Continuous (fun m : i → i → ℂ ↦ fun a b ↦ algebraMap ℂ (Unitization ℂ A) (m a b))
    exact continuous_pi fun a ↦ continuous_pi fun b ↦
      (algebraMapCLM ℂ (Unitization ℂ A)).continuous.comp ((continuous_apply b).comp (continuous_apply a))
  have hlift_cont : Continuous lift :=
    Continuous.subtype_mk (hscalarMatrices_cont.comp continuous_subtype_val) _
  obtain ⟨q⟩ := joined_one_cstarMatrix_complex z
  let a (t : I) := lift (q t)
  have ha_cont : Continuous a := hlift_cont.comp q.continuous
  let u₀ := u * star (lift z)
  have hu₀ : scalarPart i A (u₀ : UMat i A) = 1 := by
    change scalarPart i A ((u : UMat i A) * star (scalarMatrices (z : Mat i ℂ))) = 1
    rw [map_mul, map_star, hlift]
    exact Unitary.coe_mul_star_self z
  let r : C(I, unitary (UMat (i ⊕ i) A)) :=
    ⟨fun t ↦ ⟨rotationPath u₀ t, rotationPath_mem u₀ t⟩,
      Continuous.subtype_mk (rotationPath u₀).continuous _⟩
  let d : C(I, unitary (UMat (i ⊕ i) A)) :=
    ⟨fun t ↦ diagUnitary (a t) (u₀ * star (a t) * star u₀),
      continuous_diagUnitary.comp
        (ha_cont.prodMk ((continuous_const.mul ha_cont.star).mul continuous_const))⟩
  let w : C(I, unitary (UMat (i ⊕ i) A)) := r * d
  have hr₀ : r 0 = 1 := Subtype.ext (rotationPath u₀).source
  have ha₀ : a 0 = 1 := by simp only [a, q.source, map_one]
  have hd₀ : d 0 = 1 := by
    apply Subtype.ext
    change blocks (↑(a 0) : UMat i A) 0 0 (↑(u₀ * star (a 0) * star u₀) : UMat i A) = 1
    simp [ha₀, Unitary.mul_star_self]
  have ha₁ : a 1 = lift z := congrArg lift q.target
  have hu₁ : u₀ * a 1 = u := by rw [ha₁]; simp [u₀, mul_assoc]
  have hv₁ : star u₀ * (u₀ * star (a 1) * star u₀) = star u := by
    calc
      _ = (star u₀ * u₀) * star (a 1) * star u₀ := by simp only [mul_assoc]
      _ = star (a 1) * star u₀ := by rw [Unitary.star_mul_self, one_mul]
      _ = star (u₀ * a 1) := (star_mul u₀ (a 1)).symm
      _ = star u := congrArg star hu₁
  have hr₁ : (r 1 : UMat (i ⊕ i) A) = blocks (u₀ : UMat i A) 0 0 (star (u₀ : UMat i A)) :=
    (rotationPath u₀).target
  refine ⟨w, ?_, ?_, ?_⟩
  · change r 0 * d 0 = 1
    rw [hr₀, hd₀, mul_one]
  · change (r 1 : UMat (i ⊕ i) A) * blocks (↑(a 1) : UMat i A) 0 0
      (↑(u₀ * star (a 1) * star u₀) : UMat i A) = blocks (u : UMat i A) 0 0 (star (u : UMat i A))
    have hUpper := congrArg (fun x : unitary (UMat i A) ↦ (x : UMat i A)) hu₁
    have hLower := congrArg (fun x : unitary (UMat i A) ↦ (x : UMat i A)) hv₁
    simp only [Submonoid.coe_mul, Unitary.coe_star] at hUpper hLower
    simp [hr₁, blocks_mul, hUpper, hLower]
  · intro t
    let φ : Unitization ℂ A →⋆ₐ[ℂ] ℂ :=
      { toAlgHom := Unitization.fstHom ℂ A, map_star' := fun _ ↦ rfl }
    have hφ : (CStarMatrix.ofMatrix.symm (u₀ : UMat i A)).map φ = 1 := hu₀
    have hr_scalar : scalarPart (i ⊕ i) A (r t : UMat (i ⊕ i) A) = 1 := by
      change scalarPart (i ⊕ i) A (rotationPath u₀ t) = 1
      rw [rotationPath_apply]
      exact matrixMap_rotationHomotopy φ (u₀ : UMat i A) hφ _
    have hd_corner : (d t : UMat (i ⊕ i) A) * cornerProjection * star (d t : UMat (i ⊕ i) A) =
        (cornerProjection : UMat (i ⊕ i) A) := diagonalConjugatesCorner _ _
    have hw_conj : (w t : UMat (i ⊕ i) A) * cornerProjection * star (w t : UMat (i ⊕ i) A) =
        (r t : UMat (i ⊕ i) A) * cornerProjection * star (r t : UMat (i ⊕ i) A) := by
      change ((r t : UMat (i ⊕ i) A) * (d t : UMat (i ⊕ i) A)) * cornerProjection *
        star ((r t : UMat (i ⊕ i) A) * (d t : UMat (i ⊕ i) A)) = _
      rw [star_mul]
      calc
        _ = (r t : UMat (i ⊕ i) A) *
            ((d t : UMat (i ⊕ i) A) * cornerProjection * star (d t : UMat (i ⊕ i) A)) *
            star (r t : UMat (i ⊕ i) A) := by simp only [mul_assoc]
        _ = _ := by rw [hd_corner]
    simp only [hw_conj, map_mul, map_star, hr_scalar, one_mul, star_one, mul_one, scalarPart_corner]

/-- An admissible clutching frame packaged for the finite-stage construction. -/
theorem existsNonunitalClutchFrame (u : unitary (UMat i A)) :
    ∃ F : ClutchFrame u, ∀ t, scalarPart (i ⊕ i) A (frameOrbit F.path t) =
      (cornerProjection : Mat (i ⊕ i) ℂ) := by
  obtain ⟨w, h₀, h₁, hscalar⟩ := existsNonunitalFrame u
  exact ⟨⟨w, h₀, h₁⟩, hscalar⟩

end

end MO137538

open scoped unitInterval MO137538
open Mo137538Suspension

namespace MO137538

noncomputable section

variable {i k A : Type*} [Fintype i] [DecidableEq i] [Fintype k] [DecidableEq k]
  [NonUnitalCStarAlgebra A]

abbrev UA := Unitization ℂ A

/-- A frame for a nonunital algebra has constant scalar projection along the interval. -/
def admissibleFrame {u : unitary (Mat i (UA (A := A)))} (F : ClutchFrame u) : Prop :=
  ∀ t : I, scalarPart (i ⊕ i) A (frameOrbit F.path t) = cornerProjection

lemma pad_scalarPart (p : Mat (i ⊕ i) (UA (A := A))) :
    scalarPart (i ⊕ (i ⊕ k)) A (padProjection (k := k) p) =
      padProjection (scalarPart (i ⊕ i) A p) := by
  apply CStarMatrix.ext
  rintro (x | (x | x)) (y | (y | y)) <;> rfl

def PaddedNonunital (u : unitary (Mat i (UA (A := A)))) (F : ClutchFrame u)
    (h : admissibleFrame F) :
    {p : NonunitalBoundary (i ⊕ (i ⊕ k)) A // IsStarProjection p} := by
  let p := Padded (k := k) u F
  let f : MatrixPaths (i ⊕ (i ⊕ k)) (UA (A := A)) := p.val.val
  have hf (t : I) : f t = padProjection (frameOrbit F.path t) :=
    (padProjection_conjugate (k := k) (F.path t : Mat (i ⊕ i) (UA (A := A)))).symm
  let p' : NonunitalBoundary (i ⊕ (i ⊕ k)) A :=
    ⟨f, (mem_nonunitalBoundary_iff _ _ _).mpr ⟨
      (mem_boundary_iff _ _ _).mp p.val.prop, fun t => by
        rw [hf t, hf 0, pad_scalarPart, pad_scalarPart, h t, h 0]⟩⟩
  have hp := (isStarProjection_iff' (p := p.val)).mp p.prop
  refine ⟨p', (isStarProjection_iff' (p := p')).2 ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · exact congrArg (fun x : Boundary (i ⊕ (i ⊕ k)) (UA (A := A)) => x.val) hp.1
  · exact congrArg (fun x : Boundary (i ⊕ (i ⊕ k)) (UA (A := A)) => x.val) hp.2

private def projectNonunital (p : NonunitalBoundary (i ⊕ (i ⊕ k)) A) :
    Boundary (i ⊕ (i ⊕ k)) (UA (A := A)) :=
  ⟨p.val, p.prop.1⟩

private def mapNonunitalProjection
    (p : {p : NonunitalBoundary (i ⊕ (i ⊕ k)) A // IsStarProjection p}) :
    {p : Boundary (i ⊕ (i ⊕ k)) (UA (A := A)) // IsStarProjection p} := by
  have hp := (isStarProjection_iff' (p := p.val)).mp p.prop
  refine ⟨projectNonunital p.val, (isStarProjection_iff').2 ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · exact congrArg (fun x : NonunitalBoundary (i ⊕ (i ⊕ k)) A => x.val) hp.1
  · exact congrArg (fun x : NonunitalBoundary (i ⊕ (i ⊕ k)) A => x.val) hp.2

theorem continuous_mapNonunitalProjection :
    Continuous (mapNonunitalProjection (i := i) (k := k) (A := A)) := by
  have hp : Continuous (projectNonunital (i := i) (k := k) (A := A)) := by
    change Continuous (fun x : NonunitalBoundary (i ⊕ (i ⊕ k)) A =>
      (⟨x.val, x.prop.1⟩ : Boundary (i ⊕ (i ⊕ k)) (UA (A := A))))
    exact Continuous.subtype_mk continuous_subtype_val _
  change Continuous (fun x : {p : NonunitalBoundary (i ⊕ (i ⊕ k)) A // IsStarProjection p} =>
    (⟨projectNonunital x.val, (mapNonunitalProjection x).prop⟩ :
      {p : Boundary (i ⊕ (i ⊕ k)) (UA (A := A)) // IsStarProjection p}))
  exact Continuous.subtype_mk (hp.comp continuous_subtype_val) _

theorem admissible_frame_exists (u : unitary (Mat i (UA (A := A)))) :
    ∃ F : ClutchFrame u, admissibleFrame F := by
  obtain ⟨w, h₀, h₁, hs⟩ := existsNonunitalFrame u
  exact ⟨⟨w, h₀, h₁⟩, hs⟩

end

end MO137538

open scoped unitInterval MO137538
open Mo137538Suspension

namespace MO137538

noncomputable section

universe u

private theorem realizes_padded {B : Type u} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {n k : ℕ} {a : unitary (Mat (Fin n) B)} (F : ClutchFrame a) :
    Realizes (k := k) F (Padded a F).val.val := by
  intro t
  exact (padProjection_conjugate (F.path t : Mat (Fin n ⊕ Fin n) B)).symm

private theorem unitalClutching_proof (B : Type u) [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] : UnitalClutching B := by
  intro n k
  constructor
  · intro a
    exact ⟨rotationFrame a, Padded a (rotationFrame a), realizes_padded (rotationFrame a)⟩
  · intro a b F G p q hp hq h
    rcases subsingleton_or_nontrivial B with hB | hB
    · letI := hB
      exact Subsingleton.elim a b ▸ Joined.refl b
    · letI := hB
      have identify {a : unitary (Mat (Fin n) B)} (F : ClutchFrame a)
          (p : {p : Boundary (Fin n ⊕ (Fin n ⊕ Fin k)) B // IsStarProjection p})
          (hp : Realizes F p.val.val) : p = Padded a F := by
        apply Subtype.ext
        apply Subtype.ext
        apply ContinuousMap.ext
        intro t
        exact (hp t).trans ((realizes_padded F t).symm)
      rw [identify F p hp, identify G q hq] at h
      exact paddedTracksJoined F G h

private theorem nonunitalClutching_proof (A : Type u) [NonUnitalCStarAlgebra A] :
    NonunitalClutching A := by
  intro n k
  constructor
  · intro a
    obtain ⟨F, hF⟩ := admissible_frame_exists a
    exact ⟨F, PaddedNonunital a F hF, realizes_padded F⟩
  · intro a b F G p q hp hq h
    have hc := continuous_mapNonunitalProjection (i := Fin n) (k := Fin k) (A := A)
    exact (unitalClutching_proof (Unitization ℂ A) n k).2 a b F G
      (mapNonunitalProjection p) (mapNonunitalProjection q) hp hq (h.map hc)

/-- The clutching construction is injective before stabilization of the input unitary. -/
theorem full_answer :
    (∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], UnitalClutching B) ∧
    (∀ (A : Type u) [NonUnitalCStarAlgebra A], NonunitalClutching A) :=
  ⟨unitalClutching_proof, nonunitalClutching_proof⟩

end

end MO137538


theorem OMA.solution : type_of% @OMA.S_mo_137538.main := @MO137538.full_answer
