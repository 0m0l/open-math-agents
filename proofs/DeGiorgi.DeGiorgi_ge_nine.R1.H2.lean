import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1

/-!
# Proof of `DeGiorgi.DeGiorgi_ge_nine.R1.H2`

Cylindrical dimension-lifting for De Giorgi's conjecture: if `DeGiorgi_conclusion (m + 1)` holds,
then `DeGiorgi_conclusion m` also holds.

Given a bounded classical solution `u : ℝ^m → ℝ` of `Δu + u - u^3 = 0` with `∂₁u > 0`, define
`v := u ∘ π : ℝ^(m + 1) → ℝ` where `π` drops the last coordinate. Then `v` is `C^2`, bounded,
satisfies `Δv(x) = Δu(π x)` (hence `Δv + v - v^3 = 0`), and `∂₁v(x) = ∂₁u(π x) > 0`.
If every level set `v⁻¹ {y}` is an affine hyperplane `S ⊆ ℝ^(m + 1)` of dimension `m`, then `S`
is translation-invariant along `e_last`, so `e_last ∈ S.direction \ range ι`. Hence
`S.direction ⊔ range ι = ⊤`, and by Grassmann's formula `S.direction ⊓ range ι` has dimension
`m - 1`. Pulling back `S` along the section `ι : ℝ^m → ℝ^(m + 1)` gives an affine subspace
`T = S.comap ι` equal to `u⁻¹ {y}` with `finrank T.direction = m - 1`.
-/

open ContDiff Set InnerProductSpace EuclideanGeometry
open scoped Laplacian

private noncomputable def q1 (m : ℕ) : ℝ^(m + 1) →L[ℝ] ℝ^m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc)
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }

private noncomputable def q2 (m : ℕ) : ℝ^m →L[ℝ] ℝ^(m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (Fin.snoc (fun i : Fin m => y i) (0 : ℝ))
      map_add' := fun x y => by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      map_smul' := fun c x => by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc] }

private lemma q3 (m : ℕ) (y : ℝ^m) : q1 m (q2 m y) = y := by
  ext i
  simp [q1, q2, Fin.snoc_castSucc]

private lemma q4 (m : ℕ) (i : Fin m) :
    q1 m (EuclideanSpace.single i.castSucc (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp only [q1, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : j.castSucc ≠ i.castSucc := fun hc => h (Fin.castSucc_injective m hc)
    simp [h, h']

private lemma q5 (m : ℕ) :
    q1 m (EuclideanSpace.single (Fin.last m) (1 : ℝ)) = 0 := by
  ext j
  simp only [q1, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.zero_apply, PiLp.single_apply]
  have h : j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j
  simp [h]

private lemma q6 (m : ℕ) [NeZero m] :
    q1 m (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin m) (1 : ℝ) := by
  have h0 : (0 : Fin (m + 1)) = (0 : Fin m).castSucc := by
    ext
    simp
  rw [h0]
  exact q4 m 0

private lemma q7 {m : ℕ} {u : ℝ^m → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ^(m + 1)) :
    (Δ (u ∘ q1 m) x) = Δ u (q1 m x) := by
  have z2 := laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ q1 m)
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)
  have z3 := laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin m) ℝ)
  rw [congrFun z2 x, congrFun z3 (q1 m x)]
  have z0 : ∀ w : Fin 2 → ℝ^(m + 1),
      iteratedFDeriv ℝ 2 (u ∘ q1 m) x w =
        iteratedFDeriv ℝ 2 u (q1 m x) (q1 m ∘ w) := by
    intro w
    have h := (q1 m).iteratedFDeriv_comp_right (i := 2) hu x (by norm_num)
    simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def] using congrFun (congrArg DFunLike.coe h) w
  simp_rw [z0]
  rw [Fin.sum_univ_castSucc]
  have z1 : iteratedFDeriv ℝ 2 u (q1 m x)
      (q1 m ∘ ![EuclideanSpace.basisFun (Fin (m + 1)) ℝ (Fin.last m),
        EuclideanSpace.basisFun (Fin (m + 1)) ℝ (Fin.last m)]) = 0 := by
    refine ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) ?_
    simp [EuclideanSpace.basisFun_apply, q5]
  rw [z1, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext k
  fin_cases k <;> simp [EuclideanSpace.basisFun_apply, q4]

theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1.H2 := by
  intro m z32 _ z22 z21
  apply z22
  intro u ⟨z2, z12⟩
  let π := q1 m
  let ι := q2 m
  let v : ℝ^(m + 1) → ℝ := u ∘ π
  have z16 : DeGiorgi.IsBoundedSolution v := by
    refine ⟨z2.regular.comp π.contDiff, ?_, ?_⟩
    · obtain ⟨C, hC⟩ := z2.bounded
      exact ⟨C, fun x => hC (π x)⟩
    · intro x
      dsimp only [v]
      rw [q7 z2.regular x]
      exact z2.solution (π x)
  have z15 : DeGiorgi.HasPositiveDeriv v := by
    intro x
    have z13 : DifferentiableAt ℝ u (π x) :=
      (z2.regular.differentiable (by norm_num)) (π x)
    have z31 : DifferentiableAt ℝ v x := z13.comp x π.differentiableAt
    rw [z31.lineDeriv_eq_fderiv]
    have z28 : fderiv ℝ v x = (fderiv ℝ u (π x)).comp π := by
      have := HasFDerivAt.comp x z13.hasFDerivAt π.hasFDerivAt
      exact this.fderiv
    rw [z28, ContinuousLinearMap.comp_apply, q6 m,
      ← z13.lineDeriv_eq_fderiv]
    exact z12 (π x)
  have z14 : DeGiorgi.HasHyperplaneLevelSets v := z21 v ⟨z16, z15⟩
  intro y hy
  obtain ⟨x₀, rfl⟩ := Set.mem_range.mp hy
  have z23 : u x₀ ∈ Set.range v := ⟨ι x₀, by simp [v, π, ι, q3]⟩
  obtain ⟨S, hS_eq, hS_dim⟩ := z14 (u x₀) z23
  let T : AffineSubspace ℝ (ℝ^m) := S.comap ι.toLinearMap.toAffineMap
  have z4 : ∀ z : ℝ^m, z ∈ T ↔ ι z ∈ S := fun z => Iff.rfl
  have z6 : u ⁻¹' {u x₀} = (T : Set (ℝ^m)) := by
    ext z
    change u z = u x₀ ↔ z ∈ T
    rw [z4]
    change u z = u x₀ ↔ ι z ∈ (S : Set (ℝ^(m + 1)))
    rw [← hS_eq]
    simp [v, π, ι, q3]
  refine ⟨T, z6, ?_⟩
  have z18 : x₀ ∈ T := by
    change x₀ ∈ (T : Set (ℝ^m))
    rw [← z6]
    rfl
  have z17 : ι x₀ ∈ S := (z4 x₀).mp z18
  have z10 : T.direction = S.direction.comap ι.toLinearMap := by
    ext w
    rw [Submodule.mem_comap, ← AffineSubspace.vadd_mem_iff_mem_direction w z18,
      ← AffineSubspace.vadd_mem_iff_mem_direction (ι.toLinearMap w) z17, z4]
    simp [vadd_eq_add, map_add]
  have z19 : Function.Injective ι.toLinearMap := by
    intro a b h
    have := congrArg π h
    simpa [π, ι, q3] using this
  let z1 : ℝ^(m + 1) := EuclideanSpace.single (Fin.last m) (1 : ℝ)
  have z7 : z1 +ᵥ ι x₀ ∈ S := by
    change z1 +ᵥ ι x₀ ∈ (S : Set (ℝ^(m + 1)))
    rw [← hS_eq]
    simp [v, π, ι, z1, vadd_eq_add, map_add, q5, q3]
  have z8 : z1 ∈ S.direction := by
    have := AffineSubspace.vsub_mem_direction z7 z17
    simpa [vadd_vsub] using this
  have z3 : z1 ∉ LinearMap.range ι.toLinearMap := by
    rintro ⟨a, ha⟩
    have z11 := congrArg (fun z : ℝ^(m + 1) => z (Fin.last m)) ha
    simp [ι, q2, z1, Fin.snoc_last] at z11
  have z20 : Module.finrank ℝ ↥(LinearMap.range ι.toLinearMap) = m := by
    rw [LinearMap.finrank_range_of_inj z19, finrank_euclideanSpace_fin]
  have z30 : LinearMap.range ι.toLinearMap < S.direction ⊔ LinearMap.range ι.toLinearMap := by
    refine lt_of_le_of_ne le_sup_right ?_
    intro z27
    have : z1 ∈ LinearMap.range ι.toLinearMap := by
      rw [z27]; exact Submodule.mem_sup_left z8
    exact z3 this
  have z25 : m < Module.finrank ℝ ↥(S.direction ⊔ LinearMap.range ι.toLinearMap) := by
    have h := Submodule.finrank_lt_finrank_of_lt z30
    omega
  have z26 : Module.finrank ℝ ↥(S.direction ⊔ LinearMap.range ι.toLinearMap) ≤ m + 1 := by
    have := Submodule.finrank_le (S.direction ⊔ LinearMap.range ι.toLinearMap)
    rwa [finrank_euclideanSpace_fin] at this
  have z24 : Module.finrank ℝ ↥(S.direction ⊔ LinearMap.range ι.toLinearMap) = m + 1 := by omega
  have z29 := Submodule.finrank_sup_add_finrank_inf_eq S.direction (LinearMap.range ι.toLinearMap)
  have z9 : Module.finrank ℝ ↥(S.direction ⊓ LinearMap.range ι.toLinearMap) = m - 1 := by
    simp only [Nat.add_sub_cancel] at hS_dim
    omega
  have z0 : ∀ z ∈ LinearMap.range ι.toLinearMap, ι (π z) = z := by
    rintro z ⟨a, rfl⟩
    change ι (π (ι a)) = ι a
    rw [q3]
  let e : ↥(S.direction.comap ι.toLinearMap) ≃ₗ[ℝ]
      ↥(S.direction ⊓ LinearMap.range ι.toLinearMap) :=
    { toFun := fun w => ⟨ι w.1, w.2, w.1, rfl⟩
      invFun := fun z => ⟨π z.1, by
        show ι (π z.1) ∈ S.direction
        rw [z0 z.1 z.2.2]
        exact z.2.1⟩
      map_add' := fun a b => by ext; simp [map_add]
      map_smul' := fun c a => by ext; simp [map_smul]
      left_inv := fun w => Subtype.ext (q3 m w.1)
      right_inv := fun z => by
        apply Subtype.ext
        exact z0 z.1 z.2.2 }
  have z5 : Module.finrank ℝ ↥(S.direction.comap ι.toLinearMap) =
      Module.finrank ℝ ↥(S.direction ⊓ LinearMap.range ι.toLinearMap) :=
    e.finrank_eq
  rw [z10, z5, z9]
