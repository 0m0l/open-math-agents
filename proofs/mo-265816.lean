import OMAStatements.S_mo_265816

namespace OMA.S_mo_265816

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private theorem central_image {θ θ' : Aut L} (F : Aut L)
    (h : ∀ x, θ' (F x) = F (θ x)) {z : L} (hz : CompactCentral θ z) :
    CompactCentral θ' (F z) := by
  refine ⟨(h z).trans (congrArg F hz.1), ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := F.surjective x
  have hy : θ y = y := F.injective ((h y).symm.trans hx)
  change ⁅F z, F y⁆ = 0
  rw [← F.map_lie, hz.2 y hy, map_zero]

private theorem cancel_scale {a : ℝ} (ha : a ≠ 0) :
    Function.Injective (fun x : L => a • x) := by
  intro x y h
  have h' := congrArg (fun v : L => a⁻¹ • v) h
  simpa [smul_smul, ha] using h'

private theorem scale_sign (τ : Aut L) {v w : L} {a r : ℝ}
    (hv : v = a • w) (hn : v ≠ 0) : τ v = r • v ↔ τ w = r • w := by
  have ha : a ≠ 0 := by
    intro h
    exact hn (by simp [hv, h])
  subst v
  rw [map_smul, smul_comm r a w]
  exact (cancel_scale (L := L) ha).eq_iff

private theorem diagonal_coord {ι : Type*} (b : Module.Basis ι ℝ L)
    (A : L →ₗ[ℝ] L) (a : ι → ℝ) (h : ∀ i, A (b i) = a i • b i)
    (i : ι) (x : L) : b.coord i (A x) = a i * b.coord i x := by
  classical
  have hm : (b.coord i).comp A = a i • b.coord i := by
    apply b.ext
    intro j
    change b.coord i (A (b j)) = a i * b.coord i (b j)
    rw [h j, map_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst j
      rfl
    · simp [Module.Basis.coord, hij]
  exact DFunLike.congr_fun hm x

private theorem cartan_intertwiner [FiniteDimensional ℝ L] (θ θ' τ : Aut L)
    (hθ : Cartan θ) (hθ' : Cartan θ')
    (hc : ∀ x, τ (θ x) = θ (τ x)) (hc' : ∀ x, τ (θ' x) = θ' (τ x)) :
    ∃ S : Aut L, (∀ x, θ (S x) = S (θ' x)) ∧ (∀ x, τ (S x) = S (τ x)) := by
  classical
  let B := killingForm ℝ L
  let H (e : Aut L) (x y : L) := -B (e x) y
  have hmove (e : Aut L) (he : Cartan e) (x y : L) :
      B (e x) y = B x (e y) := by
    have h : B (e x) (e (e y)) = B x (e y) :=
      LieAlgebra.killingForm_of_equiv_apply e x (e y)
    rwa [he.1 y] at h
  have hsym (e : Aut L) (he : Cartan e) (x y : L) : H e x y = H e y x := by
    change -B (e x) y = -B (e y) x
    rw [hmove e he x y, LieModule.traceForm_comm ℝ L L x (e y)]
  have hpos (e : Aut L) (he : Cartan e) (x : L) (hx : x ≠ 0) : 0 < H e x x := by
    change 0 < -B (e x) x
    rw [hmove e he x x]
    exact he.2 x hx
  let core : InnerProductSpace.Core ℝ L :=
    { inner := H θ
      conj_inner_symm := fun x y => by simpa using hsym θ hθ y x
      re_inner_nonneg := fun x => by
        by_cases hx : x = 0
        · simp [hx, H]
        · exact (hpos θ hθ x hx).le
      add_left := fun x y z => by
        change -B (θ (x + y)) z = -B (θ x) z + -B (θ y) z
        rw [map_add, map_add, LinearMap.add_apply, neg_add]
      smul_left := fun x y r => by
        change -B (θ (r • x)) y = r * -B (θ x) y
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_neg]
      definite := fun x hx => by
        by_contra hn
        exact (ne_of_gt (hpos θ hθ x hn)) hx }
  let : InnerProductSpace.Core ℝ L := core
  let : NormedAddCommGroup L := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ L :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
  -- The product of the two involutions turns the first inner product into the second.
  let P : Aut L := θ'.trans θ
  let A : L →ₗ[ℝ] L := P.toLinearEquiv.toLinearMap
  have hp (x : L) : P x = θ (θ' x) := rfl
  have hform (x y : L) : H θ (P x) y = H θ' x y := by
    change -B (θ (θ (θ' x))) y = -B (θ' x) y
    rw [hθ.1]
  have hA : A.IsSymmetric := by
    intro x y
    change H θ (P x) y = H θ x (P y)
    rw [hform, hsym θ hθ x (P y), hform, hsym θ' hθ' x y]
  let ι := Fin (Module.finrank ℝ L)
  let b : Module.Basis ι ℝ L :=
    (hA.eigenvectorBasis (n := Module.finrank ℝ L) rfl).toBasis
  let a : ι → ℝ := hA.eigenvalues (n := Module.finrank ℝ L) rfl
  have ha (i : ι) : A (b i) = a i • b i := hA.apply_eigenvectorBasis rfl i
  have hap (i : ι) : 0 < a i := by
    have h := hpos θ' hθ' (b i) (b.ne_zero i)
    rw [← hform] at h
    change 0 < H θ (A (b i)) (b i) at h
    rw [ha] at h
    change 0 < -B (θ (a i • b i)) (b i) at h
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_neg] at h
    exact pos_of_mul_pos_left h (hpos θ hθ (b i) (b.ne_zero i)).le
  let T : L →ₗ[ℝ] L := b.constr ℝ (fun i => Real.sqrt (a i) • b i)
  have ht (i : ι) : T (b i) = Real.sqrt (a i) • b i := b.constr_basis ℝ _ i
  have root_eigen {x : L} {r : ℝ} (hx : A x = r • x) :
      T x = Real.sqrt r • x := by
    apply b.repr.injective
    ext i
    change b.coord i (T x) = b.coord i (Real.sqrt r • x)
    rw [diagonal_coord b T _ ht, map_smul, smul_eq_mul]
    have hi := diagonal_coord b A a ha i x
    rw [hx, map_smul, smul_eq_mul] at hi
    by_cases hz : b.coord i x = 0
    · simp [hz]
    · rw [← mul_right_cancel₀ hz hi]
  have hsqmap : T.comp T = A := by
    apply b.ext
    intro i
    change T (T (b i)) = A (b i)
    conv_lhs => rw [ht, map_smul, ht, smul_smul, ← sq, Real.sq_sqrt (hap i).le]
    exact (ha i).symm
  have hsq (x : L) : T (T x) = P x := DFunLike.congr_fun hsqmap x
  have hbij : Function.Bijective T := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply P.injective
      change P x = P y
      rw [← hsq, ← hsq, hxy]
    · intro x
      exact ⟨T (P.symm x), (hsq _).trans (P.apply_symm_apply x)⟩
  -- Brackets of eigenvectors have the product eigenvalue, so taking square roots preserves them.
  have hLieBasis (i j : ι) : T ⁅b i, b j⁆ = ⁅T (b i), T (b j)⁆ := by
    have he : A ⁅b i, b j⁆ = (a i * a j) • ⁅b i, b j⁆ := by
      change P ⁅b i, b j⁆ = _
      rw [P.map_lie]
      change ⁅A (b i), A (b j)⁆ = _
      rw [ha, ha, smul_lie, lie_smul, smul_smul]
    rw [root_eigen he, ht, ht, smul_lie, lie_smul, smul_smul, Real.sqrt_mul (hap i).le]
  let bracket : L →ₗ[ℝ] L →ₗ[ℝ] L :=
    { toFun := fun x =>
        { toFun := fun y => ⁅x, y⁆
          map_add' := fun y z => lie_add x y z
          map_smul' := fun r y => lie_smul r x y }
      map_add' := fun x y => LinearMap.ext fun z => add_lie x y z
      map_smul' := fun r x => LinearMap.ext fun z => smul_lie r x z }
  have hLieLeft (i : ι) (y : L) : T ⁅b i, y⁆ = ⁅T (b i), T y⁆ := by
    have h : T.comp (bracket (b i)) = (bracket (T (b i))).comp T :=
      b.ext (hLieBasis i)
    exact DFunLike.congr_fun h y
  have hLie (x y : L) : T ⁅x, y⁆ = ⁅T x, T y⁆ := by
    have h : T.comp (bracket.flip y) = (bracket.flip (T y)).comp T :=
      b.ext fun i => hLieLeft i y
    exact DFunLike.congr_fun h x
  let S : Aut L :=
    { LinearEquiv.ofBijective T hbij with map_lie' := hLie _ _ }
  refine ⟨S, ?_, ?_⟩
  · have hint : θ.toLinearEquiv.toLinearMap.comp T =
        T.comp θ'.toLinearEquiv.toLinearMap := by
      apply b.ext
      intro i
      change θ (T (b i)) = T (θ' (b i))
      have hp' : P (b i) = a i • b i := ha i
      have hc₁ : θ' (b i) = a i • θ (b i) := by
        calc
          θ' (b i) = θ (P (b i)) := by rw [hp, hθ.1]
          _ = a i • θ (b i) := by rw [hp', map_smul]
      have hc₂ : A (θ (b i)) = (a i)⁻¹ • θ (b i) := by
        apply cancel_scale (L := L) (ne_of_gt (hap i))
        calc
          a i • A (θ (b i)) = A (θ' (b i)) := by rw [hc₁, map_smul]
          _ = θ (b i) := by change θ (θ' (θ' (b i))) = _; rw [hθ'.1]
          _ = a i • ((a i)⁻¹ • θ (b i)) := by simp [smul_smul, ne_of_gt (hap i)]
      have hs : a i * Real.sqrt ((a i)⁻¹) = Real.sqrt (a i) := by
        rw [Real.sqrt_inv]
        have hn : Real.sqrt (a i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hap i))
        calc
          a i * (Real.sqrt (a i))⁻¹ = (Real.sqrt (a i)) ^ 2 * (Real.sqrt (a i))⁻¹ := by
            rw [Real.sq_sqrt (hap i).le]
          _ = Real.sqrt (a i) := by field_simp
      rw [ht, map_smul, hc₁, map_smul, root_eigen hc₂, smul_smul, hs]
    exact fun x => DFunLike.congr_fun hint x
  · have hcomm : τ.toLinearEquiv.toLinearMap.comp T =
        T.comp τ.toLinearEquiv.toLinearMap := by
      apply b.ext
      intro i
      change τ (T (b i)) = T (τ (b i))
      have he : A (τ (b i)) = a i • τ (b i) := by
        calc
          A (τ (b i)) = τ (A (b i)) := by
            change θ (θ' (τ (b i))) = τ (θ (θ' (b i)))
            rw [← hc', ← hc]
          _ = a i • τ (b i) := by rw [ha, map_smul]
      rw [ht, map_smul, root_eigen he]
    exact fun x => DFunLike.congr_fun hcomm x

end OMA.S_mo_265816

open OMA.S_mo_265816

theorem OMA.solution : type_of% @OMA.S_mo_265816.main := by
  intro L _ _ _ θ θ' τ z z' hθ hθ' _ hc hc' hz hz'
  obtain ⟨S, hS, hτS⟩ := cartan_intertwiner θ θ' τ hθ hθ' hc hc'
  have hzC : CompactCentral θ z := (hz.2 z).2 ⟨1, by simp⟩
  have hz'C : CompactCentral θ' z' := (hz'.2 z').2 ⟨1, by simp⟩
  obtain ⟨a, ha⟩ := (hz.2 (S z')).1 (central_image S hS hz'C)
  have hSz' : S z' ≠ 0 := by
    intro h
    exact hz'.1 (S.injective (by simpa using h))
  have signs (r : ℝ) : τ z = r • z ↔ τ z' = r • z' := by
    calc
      τ z = r • z ↔ τ (S z') = r • S z' := (scale_sign τ ha hSz').symm
      _ ↔ τ z' = r • z' := by
        rw [hτS, ← map_smul]
        exact S.injective.eq_iff
  refine ⟨signs, ?_⟩
  intro C D hC hD
  obtain ⟨r, hr⟩ := (hz.2 (τ z)).1
    (central_image τ (fun x => (hc x).symm) hzC)
  obtain ⟨c, hcz⟩ := (hz'.2 (C z)).1 (central_image C hC hzC)
  have hCz : C z ≠ 0 := by
    intro h
    exact hz.1 (C.injective (by simpa using h))
  have hrn : r ≠ 0 := by
    intro hr0
    exact hz.1 (τ.injective (by simp [hr, hr0]))
  have hCτ : τ (C z) = C (τ z) := by
    calc
      τ (C z) = r • C z := (scale_sign τ hcz hCz).2 ((signs r).1 hr)
      _ = C (τ z) := by rw [hr, map_smul]
  have hEq : D z = C z := by
    apply cancel_scale (L := L) hrn
    simpa only [hr, map_smul] using (hD z).symm.trans hCτ
  exact ⟨by rw [hEq, C.symm_apply_apply], hCτ⟩
