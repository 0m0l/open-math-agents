import OMAStatements.S_mo_462489

open Matrix Set Submodule WithLp
open scoped unitInterval Polynomial InnerProductSpace

namespace OMA.S_mo_462489

noncomputable section

private theorem relative_mul {G H P : Type*} [Group G] [Group H] [Group P]
    {act : G →* H} {start finish : P →* H} {a b c d : G}
    (hab : RelativeHomotopic act start finish a b)
    (hcd : RelativeHomotopic act start finish c d) :
    RelativeHomotopic act start finish (a * c) (b * d) := by
  obtain ⟨p, hp₀, hp₁⟩ := hab
  obtain ⟨q, hq₀, hq₁⟩ := hcd
  exact ⟨p * q, by simp [hp₀, hq₀], by simp [hp₁, hq₁]⟩

private theorem relative_equivalence {G H P : Type*} [Group G] [Group H] [Group P]
    (act : G →* H) (start finish : P →* H)
    (constant : ∀ h : H, ∃ p, start p = h ∧ finish p = h) :
    Equivalence (RelativeHomotopic act start finish) := by
  constructor
  · intro a
    exact constant (act a)
  · rintro a b ⟨p, hp₀, hp₁⟩
    obtain ⟨q, hq₀, hq₁⟩ := constant (act a)
    obtain ⟨r, hr₀, hr₁⟩ := constant (act b)
    exact ⟨r * p⁻¹ * q, by simp [hp₀, hq₀, hr₀, mul_assoc],
      by simp [hp₁, hq₁, hr₁]⟩
  · rintro a b c ⟨p, hp₀, hp₁⟩ ⟨q, hq₀, hq₁⟩
    obtain ⟨r, hr₀, hr₁⟩ := constant (act b)
    exact ⟨p * r⁻¹ * q, by simp [hp₀, hq₀, hr₀, mul_assoc],
      by simp [hp₁, hq₁, hr₁]⟩

private abbrev OrthRel (n : ℕ) :=
  RelativeHomotopic (MonoidHom.id (Orthogonal n)) (orthogonalEval n 0) (orthogonalEval n 1)

private theorem orth_refl {n : ℕ} (a : Orthogonal n) : OrthRel n a a :=
  ⟨ContinuousMap.const I a, rfl, rfl⟩

private theorem continuous_orth_iff {n : ℕ} (f : I → Orthogonal n) :
    Continuous f ↔ ∀ x : Fin n → ℝ, Continuous (fun t => (f t).val.mulVec x) := by
  constructor
  · intro hf x
    apply continuous_pi
    intro i
    change Continuous (fun t => ∑ j : Fin n, (f t).val i j * x j)
    have hval : Continuous (fun t => (f t).val) := continuous_subtype_val.comp hf
    exact continuous_finsetSum _ fun j _ => (hval.matrix_elem i j).mul continuous_const
  · intro h
    apply continuous_induced_rng.mpr
    apply continuous_matrix
    intro i j
    have hc := (continuous_apply i).comp (h (Pi.single j 1))
    simpa [Function.comp_def, Matrix.mulVec_single] using hc

private theorem orth_det_sq {n : ℕ} (a : Orthogonal n) : a.val.det ^ 2 = 1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp a.property)
  simpa [Matrix.det_mul, Matrix.det_transpose, pow_two] using h

private theorem orth_det_congr {n : ℕ} {a b : Orthogonal n} (hab : OrthRel n a b) :
    a.val.det = b.val.det := by
  obtain ⟨f, h₀, h₁⟩ := hab
  change f 0 = a at h₀
  change f 1 = b at h₁
  have hc : Continuous (fun t : I => (f t).val.det) := by fun_prop
  have hp : IsPreconnected (Set.univ : Set I) := isPreconnected_univ
  have he := hp.eq_of_sq_eq hc.continuousOn
    (g := fun _ => (f 0).val.det) continuousOn_const
    (fun t _ => (orth_det_sq (f t)).trans (orth_det_sq (f 0)).symm)
    (fun _ h => by simpa [h] using orth_det_sq (f 0))
    (y := 0) (mem_univ _) rfl (mem_univ (1 : I))
  simpa [h₀, h₁] using he.symm

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- The matrix representation and the reflection entry formula follow the
-- orthogonal density argument in OMA's Davies rotation proof for Erdős 704.
private def matrixRep (n : ℕ) : (E n ≃ₗᵢ[ℝ] E n) ≃* Orthogonal n :=
  let h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm
  let s : (E n →L[ℝ] E n) ≃⋆* Matrix (Fin n) (Fin n) ℝ :=
    { h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star' := fun x => h.map_star' x }
  Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv s).toMulEquiv

private theorem matrixRep_apply {n : ℕ} (u : E n ≃ₗᵢ[ℝ] E n) (x : E n) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixRep n u).val x = u x := by
  let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
  change h (h.symm _) x = _
  rw [StarAlgEquiv.apply_symm_apply]
  rfl

private def mirror {n : ℕ} (v : E n) : Orthogonal n :=
  matrixRep n ((ℝ ∙ v)ᗮ.reflection)

private theorem mirror_sq {n : ℕ} (v : E n) : mirror v ^ 2 = 1 := by
  rw [pow_two, mirror, ← map_mul, reflection_mul_reflection, map_one]

private theorem mirror_zero (n : ℕ) : mirror (0 : E n) = 1 := by
  unfold mirror
  rw [show ((ℝ ∙ (0 : E n))ᗮ.reflection) = 1 by
    simp only [span_zero_singleton, bot_orthogonal_eq_top]
    exact LinearIsometryEquiv.ext fun x => reflection_mem_subspace_eq_self (by simp), map_one]

private theorem mirror_det {n : ℕ} {v : E n} (hv : v ≠ 0) : (mirror v).val.det = -1 := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hlin : Matrix.toEuclideanLin (mirror v).val = ((ℝ ∙ v)ᗮ.reflection).toLinearMap := by
    apply LinearMap.ext
    intro x
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact matrixRep_apply ((ℝ ∙ v)ᗮ.reflection) x
  have hdet := LinearMap.det_toMatrix b (Matrix.toEuclideanLin (mirror v).val)
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] at hdet
  rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal] at hdet
  rw [hdet, hlin, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hv, pow_one]

private theorem mirror_entry {n : ℕ} (v : E n) (i j : Fin n) :
    (mirror v).val i j = (if i = j then 1 else 0) - 2 * v i * v j / (∑ k, (v k)^2) := by
  have q := congrArg (fun y : E n => y i)
    (matrixRep_apply ((ℝ ∙ v)ᗮ.reflection) (EuclideanSpace.single j 1))
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply] at q
  simp only [Matrix.ofLp_toEuclideanCLM, EuclideanSpace.single, PiLp.ofLp_single,
    Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, PiLp.neg_apply,
    PiLp.sub_apply, PiLp.single_apply, EuclideanSpace.inner_single_right, one_mul,
    RCLike.ofReal_real_eq_id, id_eq, starRingEnd_apply, star_trivial, EuclideanSpace.real_norm_sq_eq,
    two_nsmul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at q
  change _ = _ at q
  rw [mirror, q]
  ring

private theorem mirror_path {n : ℕ} (hn : 1 < n) {v w : E n} (hv : v ≠ 0) (hw : w ≠ 0) :
    OrthRel n (mirror v) (mirror w) := by
  have hr : 1 < Module.rank ℝ (E n) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simpa [E, finrank_euclideanSpace_fin] using hn
  obtain ⟨p, hp⟩ := (isPathConnected_compl_singleton_of_one_lt_rank hr 0).joinedIn
    v (by simpa using hv) w (by simpa using hw)
  have hc (i : Fin n) : Continuous (fun t : I => p t i) := by fun_prop
  have hcont : Continuous (fun t : I => mirror (p t)) := by
    apply continuous_induced_rng.mpr
    apply continuous_matrix
    intro i j
    simp only [Function.comp_def, mirror_entry]
    apply continuous_const.sub
    apply ((continuous_const.mul (hc i)).mul (hc j)).div
    · exact continuous_finsetSum _ fun k _ => (hc k).pow 2
    · intro t
      rw [← EuclideanSpace.real_norm_sq_eq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (by simpa using hp t))
  exact ⟨⟨fun t => mirror (p t), hcont⟩, congrArg mirror p.source, congrArg mirror p.target⟩

private theorem orth_path_of_det {n : ℕ} (a : Orthogonal n) (ha : a.val.det = 1) :
    OrthRel n 1 a := by
  classical
  by_cases hn : 1 < n
  · let e : E n := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he : e ≠ 0 := by
      intro hz
      have := congrArg (fun x : E n => x ⟨0, by omega⟩) hz
      simp [e, EuclideanSpace.single] at this
    obtain ⟨u, rfl⟩ := (matrixRep n).surjective a
    obtain ⟨L, _, rfl⟩ := u.reflections_generate_dim
    rw [map_list_prod, List.map_map] at ha ⊢
    change (L.map mirror).prod.val.det = 1 at ha
    change OrthRel n 1 (L.map mirror).prod
    have paths : ∀ l : List (E n), ∃ b : Orthogonal n,
        (b = 1 ∨ b = mirror e) ∧ OrthRel n b (l.map mirror).prod := by
      intro l
      induction l with
      | nil => exact ⟨1, Or.inl rfl, orth_refl 1⟩
      | cons v l ih =>
        obtain ⟨b, hb, hbl⟩ := ih
        by_cases hv : v = 0
        · subst v
          exact ⟨b, hb, by simpa [mirror_zero] using hbl⟩
        · refine ⟨mirror e * b, ?_, by simpa using relative_mul (mirror_path hn he hv) hbl⟩
          rcases hb with rfl | rfl
          · exact Or.inr (mul_one _)
          · exact Or.inl (by simpa [pow_two] using mirror_sq e)
    obtain ⟨b, hb, hba⟩ := paths L
    rcases hb with rfl | rfl
    · exact hba
    · have h := orth_det_congr hba
      rw [mirror_det he, ha] at h
      norm_num at h
  · have hsmall : n = 0 ∨ n = 1 := by omega
    have ha1 : a = 1 := by
      rcases hsmall with rfl | rfl
      · exact Matrix.UnitaryGroup.ext _ _ fun i => Fin.elim0 i
      · apply Matrix.UnitaryGroup.ext
        intro i j
        fin_cases i
        fin_cases j
        simpa [Matrix.det_fin_one, Matrix.one_apply] using ha
    rw [ha1]
    exact orth_refl 1

private theorem orth_special (n : ℕ) (a : Orthogonal n) : OrthRel n 1 a ↔
    a.val ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, and_iff_right a.property]
  exact ⟨fun h => by simpa using (orth_det_congr h).symm, orth_path_of_det a⟩

private abbrev PolyRel (F : Type*) [Field F] (n : ℕ) :=
  RelativeHomotopic (MonoidHom.id (Matrix.GeneralLinearGroup (Fin n) F))
    (polynomialEval n (0 : F)) (polynomialEval n (1 : F))

private theorem poly_det_congr {F : Type*} [Field F] {n : ℕ}
    {a b : Matrix.GeneralLinearGroup (Fin n) F} (hab : PolyRel F n a b) :
    Matrix.GeneralLinearGroup.det a = Matrix.GeneralLinearGroup.det b := by
  obtain ⟨p, h₀, h₁⟩ := hab
  change polynomialEval n 0 p = a at h₀
  change polynomialEval n 1 p = b at h₁
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp (Matrix.GeneralLinearGroup.det p).isUnit
  have he (r : F) : (Matrix.GeneralLinearGroup.det (polynomialEval n r p)).val = c := by
    unfold polynomialEval
    rw [Matrix.GeneralLinearGroup.map_det]
    change Polynomial.eval r (Matrix.GeneralLinearGroup.det p).val = _
    rw [← hc, Polynomial.eval_C]
  exact Units.ext <| (h₀ ▸ he 0).trans (h₁ ▸ he 1).symm

private theorem poly_transvection {F : Type*} [Field F] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (a : F) :
    PolyRel F n 1 (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hij a)) := by
  let p : Matrix.SpecialLinearGroup (Fin n) F[X] :=
    Matrix.SpecialLinearGroup.transvection hij (Polynomial.C a * Polynomial.X)
  refine ⟨Matrix.SpecialLinearGroup.toGL p, ?_, ?_⟩
  · apply Units.ext
    ext k l
    change Polynomial.eval 0 (p.val k l) = (1 : Matrix (Fin n) (Fin n) F) k l
    simp only [p, Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, Polynomial.eval_add]
    split_ifs <;> simp
  · apply Units.ext
    ext k l
    change Polynomial.eval 1 (p.val k l) =
      (Matrix.SpecialLinearGroup.transvection hij a).val k l
    simp only [p, Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, Polynomial.eval_add]
    split_ifs <;> simp

private theorem diagonal_pair_product {F : Type*} [Field F] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    Matrix.SpecialLinearGroup.diag2n hij a ha =
      Matrix.SpecialLinearGroup.transvection hij (a - 1) *
      Matrix.SpecialLinearGroup.transvection hij.symm (1 : F) *
      Matrix.SpecialLinearGroup.transvection hij (a⁻¹ - 1) *
      Matrix.SpecialLinearGroup.transvection hij.symm (-a) := by
  ext k l
  change (Matrix.SpecialLinearGroup.diag2n hij a ha).val k l =
    (Matrix.transvection i j (a - 1) * Matrix.transvection j i 1 *
      Matrix.transvection i j (a⁻¹ - 1) * Matrix.transvection j i (-a) : Matrix (Fin n) (Fin n) F) k l
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    by_cases hli : l = i <;> by_cases hlj : l = j <;> by_cases hkl : k = l <;>
    simp_all [Matrix.SpecialLinearGroup.diag2n_coe, Matrix.transvection,
      Matrix.single_apply, Matrix.add_mul, Matrix.mul_add, eq_comm] <;>
    field_simp <;> (try ring)
  have hil : i ≠ l := by grind
  simp [hil, hil.symm, mul_inv_cancel₀ ha]

private theorem poly_special (F : Type*) [Field F] (n : ℕ)
    (a : Matrix.GeneralLinearGroup (Fin n) F) :
    PolyRel F n 1 a ↔ Matrix.GeneralLinearGroup.det a = 1 := by
  constructor
  · intro h
    simpa using (poly_det_congr h).symm
  · intro ha
    let b : Matrix.SpecialLinearGroup (Fin n) F := ⟨a.val, congrArg Units.val ha⟩
    have hb : Matrix.SpecialLinearGroup.toGL b = a := Units.ext rfl
    rw [← hb]
    let P := fun g : Matrix.SpecialLinearGroup (Fin n) F =>
      PolyRel F n 1 (Matrix.SpecialLinearGroup.toGL g)
    change P b
    have hmul (g h : Matrix.SpecialLinearGroup (Fin n) F) (hg : P g) (hh : P h) : P (g * h) := by
      simpa [P] using relative_mul hg hh
    rcases subsingleton_or_nontrivial (Fin n) with hs | hn
    · let _ := hs
      rw [Subsingleton.elim b 1]
      exact ⟨1, by simp [polynomialEval], by simp [polynomialEval]⟩
    · let _ := hn
      refine Matrix.SpecialLinearGroup.diagonal_transvection_induction' P b ?_
        (fun i j h c => poly_transvection h c) hmul
      intro i j hij c hc
      rw [diagonal_pair_product hij c hc]
      exact hmul _ _ (hmul _ _ (hmul _ _ (poly_transvection hij _) (poly_transvection hij.symm _))
        (poly_transvection hij _)) (poly_transvection hij.symm _)

private theorem permutation_alternating (n : ℕ) (p : Equiv.Perm (Fin n)) :
    RelativeHomotopic (permutationAction n) (orthogonalEval n 0) (orthogonalEval n 1) 1 p ↔
    p ∈ alternatingGroup (Fin n) := by
  change OrthRel n (permutationAction n 1) (permutationAction n p) ↔ _
  rw [map_one, orth_special, Matrix.mem_specialOrthogonalGroup_iff,
    and_iff_right (permutationAction n p).property, Equiv.Perm.mem_alternatingGroup]
  change (p⁻¹.permMatrix ℝ).det = 1 ↔ _
  rw [Matrix.det_permutation, map_inv]
  constructor
  · intro h
    have h' : ((↑((Equiv.Perm.sign p)⁻¹) : ℤ)) = 1 := by exact_mod_cast h
    exact inv_eq_one.mp (Units.ext h')
  · intro h
    simp [h]

end

end OMA.S_mo_462489

open OMA.S_mo_462489 in
theorem OMA.solution : type_of% @OMA.S_mo_462489.main := by
  refine ⟨?_, ?_, orth_special, poly_special, permutation_alternating⟩
  · intro G H P _ _ _ act start finish constant
    refine ⟨relative_equivalence act start finish constant, ?_, ?_⟩
    · intro a b c d hab hcd
      exact relative_mul hab hcd
    · intro g
      simp only [identityClass, Subgroup.mem_comap, Subgroup.mem_map, MonoidHom.mem_ker,
        RelativeHomotopic, map_one]
  · intro n a b
    constructor
    · rintro ⟨f, h₀, h₁⟩
      exact ⟨f, h₀, h₁, (continuous_orth_iff f).mp f.continuous⟩
    · rintro ⟨f, h₀, h₁, hc⟩
      exact ⟨⟨f, (continuous_orth_iff f).mpr hc⟩, h₀, h₁⟩
