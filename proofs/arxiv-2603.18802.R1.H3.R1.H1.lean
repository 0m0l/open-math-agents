import OMAReductions.R_arxiv_2603_18802_R1_H3_R1

namespace OMA.P_arxiv_2603_18802_R1_H3_R1_H1

open OMA.S_arxiv_2603_18802 Polynomial NumberField Module
open scoped NumberField

section CubicModel

private theorem irr (m : ℤ) : Irreducible (shanksPoly m) := by
  let pZ : ℤ[X] := (⟨1, -m, -(m + 3), -1⟩ : Cubic ℤ).toPoly
  have hm : pZ.Monic := Cubic.monic_of_a_eq_one' ..
  have heq : shanksPoly m = pZ.map (algebraMap ℤ ℚ) := by
    simp [pZ, Cubic.toPoly, shanksPoly, sub_eq_add_neg, map_ofNat]
    ring
  rw [heq]
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ hm
  let p2 : (ZMod 2)[X] :=
    (⟨1, -((Int.castRingHom (ZMod 2)) m), -((Int.castRingHom (ZMod 2)) m + 3), -1⟩ :
      Cubic (ZMod 2)).toPoly
  have hmap2 : pZ.map (Int.castRingHom (ZMod 2)) = p2 := by
    simp only [pZ, p2, Cubic.toPoly, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_neg, Polynomial.map_one, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_add, map_neg, map_one, map_ofNat]
  rw [hmap2]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [show p2.natDegree = 3 from Cubic.natDegree_of_a_ne_zero' one_ne_zero]
    decide
  · dsimp only [p2]
    generalize (Int.castRingHom (ZMod 2)) m = t
    intro x
    simp only [Polynomial.IsRoot, Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    revert x t
    decide

private theorem mapped (parameter : ℤ) (field : Type*) [Field field] [Algebra ℚ field] :
    (shanksPoly parameter).map (algebraMap ℚ field) =
      X ^ 3 - C (parameter : field) * X ^ 2 - C ((parameter : field) + 3) * X - 1 := by
  simp [shanksPoly]

private theorem shanks_natDegree (m : ℤ) : (shanksPoly m).natDegree = 3 := by
  have form : shanksPoly m = (⟨1, -(m : ℚ), -((m : ℚ) + 3), -1⟩ : Cubic ℚ).toPoly := by
    simp [Cubic.toPoly, shanksPoly, sub_eq_add_neg]; ring
  rw [form]
  exact Cubic.natDegree_of_a_ne_zero' (one_ne_zero : (1 : ℚ) ≠ 0)

private theorem has_root (parameter : ℤ) : ∃ root : L parameter,
    root ^ 3 - (parameter : L parameter) * root ^ 2 -
      ((parameter : L parameter) + 3) * root - 1 = 0 := by
  have nonconstant : ((shanksPoly parameter).map (algebraMap ℚ (L parameter))).natDegree ≠ 0 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ (L parameter)).injective, shanks_natDegree]
    decide
  obtain ⟨root, found⟩ := (SplittingField.splits (shanksPoly parameter)).exists_eval_eq_zero
    (degree_ne_of_natDegree_ne nonconstant)
  rw [mapped] at found
  exact ⟨root, by simpa only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] using found⟩

private theorem splits_from_root {field : Type*} [Field field] [Algebra ℚ field]
    (parameter : ℤ) (root : field)
    (relation : root ^ 3 - (parameter : field) * root ^ 2 -
      ((parameter : field) + 3) * root - 1 = 0) :
    ((shanksPoly parameter).map (algebraMap ℚ field)).Splits := by
  let next := -root ^ 2 + (parameter : field) * root + (parameter : field) + 2
  let last := root ^ 2 - ((parameter : field) + 1) * root - 2
  have trace : root + next + last = (parameter : field) := by dsimp [next, last]; ring
  have pairs : root * next + root * last + next * last = -((parameter : field) + 3) := by
    dsimp [next, last]; linear_combination ((parameter : field) + 1 - root) * relation
  have prod : root * next * last = 1 := by
    dsimp [next, last]; linear_combination (root * ((parameter : field) + 1 - root) + 1) * relation
  have factors : (shanksPoly parameter).map (algebraMap ℚ field) =
      (X - C root) * (X - C next) * (X - C last) := by
    calc
      _ = X ^ 3 - C (root + next + last) * X ^ 2 +
          C (root * next + root * last + next * last) * X - C (root * next * last) := by
            rw [trace, pairs, prod, mapped]; simp [sub_eq_add_neg]; ring
      _ = _ := by simp only [map_add, map_mul]; ring
  rw [factors]
  exact ((Splits.X_sub_C root).mul (Splits.X_sub_C next)).mul (Splits.X_sub_C last)

private theorem power_model (m : ℤ) :
    ∃ (x : L m) (e : AdjoinRoot (shanksPoly m) ≃ₐ[ℚ] L m) (b : Basis (Fin 3) ℚ (L m)),
      e (AdjoinRoot.root (shanksPoly m)) = x ∧
      (∀ i : Fin 3, b i = x ^ (i : ℕ)) ∧
      x ^ 3 - (m : L m) * x ^ 2 - ((m : L m) + 3) * x - 1 = 0 := by
  let f := shanksPoly m
  have hi : Fact (Irreducible f) := ⟨irr m⟩
  have hd : f.natDegree = 3 := shanks_natDegree m
  obtain ⟨x, hx⟩ := has_root m
  have hx' : aeval x f = 0 := by simpa [f, shanksPoly] using hx
  let φ := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (L m)) x (by simpa [aeval_def] using hx')
  let r := AdjoinRoot.root f
  have hr : aeval r f = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  have hr' : r ^ 3 - (m : AdjoinRoot f) * r ^ 2 - ((m : AdjoinRoot f) + 3) * r - 1 = 0 := by
    change aeval r (shanksPoly m) = 0 at hr
    simp only [shanksPoly, map_sub, map_mul, map_pow, aeval_X, map_one, map_add, map_intCast,
      map_ofNat] at hr
    exact hr
  let ψ := SplittingField.lift f (splits_from_root m r hr')
  have surj : Function.Surjective φ := by
    intro y
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective (f := (φ.comp ψ).toLinearMap)
      (φ.comp ψ).injective y
    exact ⟨ψ z, hz⟩
  let e := AlgEquiv.ofBijective φ ⟨φ.injective, surj⟩
  let pb := AdjoinRoot.powerBasis (irr m).ne_zero
  have he_root : e (AdjoinRoot.root f) = x := by
    change φ (AdjoinRoot.root f) = x
    exact AdjoinRoot.liftAlgHom_root ..
  refine ⟨x, e, (pb.basis.map e.toLinearEquiv).reindex (finCongr hd), he_root, ?_, hx⟩
  intro i
  simp only [Basis.reindex_apply, Basis.map_apply, PowerBasis.basis_eq_pow, pb,
    AdjoinRoot.powerBasis_gen, AlgEquiv.toLinearEquiv_apply, map_pow]
  rw [he_root]
  rfl

private theorem finrank_L (m : ℤ) : finrank ℚ (L m) = 3 := by
  obtain ⟨_, _, b, _, _, _⟩ := power_model m
  simpa using finrank_eq_card_basis b

private theorem shanks_aut (m : ℤ) :
    ∃ σ : L m ≃ₐ[ℚ] L m,
      (∀ z : L m, σ (σ (σ z)) = z) ∧
      (∀ z : L m, σ z = z → ∃ q : ℚ, z = algebraMap ℚ (L m) q) := by
  obtain ⟨x, e, b, he_root, hb, hx⟩ := power_model m
  let f := shanksPoly m
  have hi : Fact (Irreducible f) := ⟨irr m⟩
  let next : L m := -x ^ 2 + (m : L m) * x + (m : L m) + 2
  let last : L m := x ^ 2 - ((m : L m) + 1) * x - 2
  have hnext : next ^ 3 - (m : L m) * next ^ 2 - ((m : L m) + 3) * next - 1 = 0 := by
    dsimp [next]
    linear_combination (-x ^ 3 + 2 * (m : L m) * x ^ 2 +
      (3 + (m : L m) - (m : L m) ^ 2) * x + (-1 - 3 * (m : L m) - (m : L m) ^ 2)) * hx
  have hnext_aeval : aeval next f = 0 := by
    simpa [f, shanksPoly] using hnext
  let φ : AdjoinRoot f →ₐ[ℚ] L m :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (L m)) next (by simpa [aeval_def] using hnext_aeval)
  let σ_hom : L m →ₐ[ℚ] L m := φ.comp e.symm.toAlgHom
  have hσx : σ_hom x = next := by
    change φ (e.symm x) = next
    rw [← he_root, AlgEquiv.symm_apply_apply]
    exact AdjoinRoot.liftAlgHom_root ..
  have hσnext : σ_hom next = last := by
    dsimp [next, last]
    simp only [map_add, map_neg, map_mul, map_pow, map_intCast, map_ofNat, hσx]
    dsimp [next]
    linear_combination ((m : L m) - x) * hx
  have hσlast : σ_hom last = x := by
    dsimp [last]
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_ofNat, map_one, hσx]
    dsimp [next]
    linear_combination (x - (m : L m)) * hx
  have hσ3x : σ_hom (σ_hom (σ_hom x)) = x := by
    rw [hσx, hσnext, hσlast]
  have hσ3 : ∀ z : L m, σ_hom (σ_hom (σ_hom z)) = z := by
    intro z
    have hcomp : ((σ_hom.comp (σ_hom.comp σ_hom)).comp e.toAlgHom) = e.toAlgHom := by
      apply AdjoinRoot.algHom_ext
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, he_root, hσ3x]
    have h1 := AlgHom.congr_fun hcomp (e.symm z)
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using h1
  let σ : L m ≃ₐ[ℚ] L m :=
    { σ_hom with
      invFun := fun z => σ_hom (σ_hom z)
      left_inv := fun z => hσ3 z
      right_inv := fun z => hσ3 z }
  refine ⟨σ, fun z => hσ3 z, ?_⟩
  intro z hz
  have hsum0 : b 0 + σ (b 0) + σ (σ (b 0)) = algebraMap ℚ (L m) 3 := by
    have hb0 : b 0 = 1 := by simpa using hb 0
    rw [hb0, map_one, map_one]
    simp [map_ofNat]
    ring
  have hsum1 : b 1 + σ (b 1) + σ (σ (b 1)) = algebraMap ℚ (L m) (m : ℚ) := by
    have hb1 : b 1 = x := by simpa using hb 1
    rw [hb1]
    change x + σ_hom x + σ_hom (σ_hom x) = algebraMap ℚ (L m) (m : ℚ)
    rw [hσx, hσnext]
    dsimp [next, last]
    simp [map_intCast]
    ring
  have hsum2 : b 2 + σ (b 2) + σ (σ (b 2)) =
      algebraMap ℚ (L m) ((m : ℚ) ^ 2 + 2 * (m : ℚ) + 6) := by
    have hb2 : b 2 = x ^ 2 := by simpa using hb 2
    rw [hb2]
    change x ^ 2 + σ_hom (x ^ 2) + σ_hom (σ_hom (x ^ 2)) = _
    simp only [map_pow, hσx, hσnext]
    dsimp [next, last]
    simp only [map_add, map_mul, map_pow, map_intCast, map_ofNat]
    linear_combination (2 * x - 2 * (m : L m) - 2) * hx
  have hdecomp : z = b.repr z 0 • b 0 + b.repr z 1 • b 1 + b.repr z 2 • b 2 := by
    have := (b.sum_repr z).symm
    rw [Fin.sum_univ_three] at this
    exact this
  let t : ℚ := 3 * b.repr z 0 + (m : ℚ) * b.repr z 1 +
    ((m : ℚ) ^ 2 + 2 * (m : ℚ) + 6) * b.repr z 2
  have hσ_smul : ∀ (c : ℚ) (v : L m), σ (c • v) = c • σ v := fun c v => σ.toLinearMap.map_smul c v
  have hsum_z : z + σ z + σ (σ z) = algebraMap ℚ (L m) t := by
    conv_lhs => rw [hdecomp]
    simp only [map_add, hσ_smul]
    have hrw :
        (b.repr z 0 • b 0 + b.repr z 1 • b 1 + b.repr z 2 • b 2) +
        (b.repr z 0 • σ (b 0) + b.repr z 1 • σ (b 1) + b.repr z 2 • σ (b 2)) +
        (b.repr z 0 • σ (σ (b 0)) + b.repr z 1 • σ (σ (b 1)) + b.repr z 2 • σ (σ (b 2))) =
        b.repr z 0 • (b 0 + σ (b 0) + σ (σ (b 0))) +
        b.repr z 1 • (b 1 + σ (b 1) + σ (σ (b 1))) +
        b.repr z 2 • (b 2 + σ (b 2) + σ (σ (b 2))) := by
      module
    rw [hrw, hsum0, hsum1, hsum2]
    simp only [Algebra.smul_def, t, map_add, map_mul, map_pow, map_intCast, map_ofNat]
    ring
  refine ⟨t / 3, ?_⟩
  have h3z : (3 : L m) * z = algebraMap ℚ (L m) t := by
    rw [← hsum_z, hz, hz]
    ring
  rw [map_div₀, map_ofNat, ← h3z]
  have h3ne : (3 : L m) ≠ 0 := by norm_num
  field_simp [h3ne]

private noncomputable def autRingOfIntegers {m : ℤ} (σ : L m ≃ₐ[ℚ] L m) : 𝓞 (L m) ≃+* 𝓞 (L m) where
  toFun a := ⟨σ a.1, a.2.map σ⟩
  invFun a := ⟨σ.symm a.1, a.2.map σ.symm⟩
  left_inv a := Subtype.ext (σ.symm_apply_apply a.1)
  right_inv a := Subtype.ext (σ.apply_symm_apply a.1)
  map_mul' a b := Subtype.ext (map_mul σ a.1 b.1)
  map_add' a b := Subtype.ext (map_add σ a.1 b.1)

private theorem fixed_ringOfIntegers {m : ℤ} (σ : L m ≃ₐ[ℚ] L m)
    (hfix : ∀ z : L m, σ z = z → ∃ q : ℚ, z = algebraMap ℚ (L m) q)
    (a : 𝓞 (L m)) (ha : autRingOfIntegers σ a = a) :
    ∃ n : ℤ, a = (n : 𝓞 (L m)) := by
  have haL : σ a.1 = a.1 := congrArg Subtype.val ha
  obtain ⟨q, hq⟩ := hfix a.1 haL
  have hint : IsIntegral ℤ q := by
    have h1 : IsIntegral ℤ (algebraMap ℚ (L m) q) := hq ▸ a.2
    exact (isIntegral_algebraMap_iff (algebraMap ℚ (L m)).injective).mp h1
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨n, Subtype.ext ?_⟩
  change a.1 = ((n : 𝓞 (L m)) : L m)
  rw [hq, ← hn]
  simp

private theorem fixed_unit {m : ℤ} (σ : L m ≃ₐ[ℚ] L m)
    (hfix : ∀ z : L m, σ z = z → ∃ q : ℚ, z = algebraMap ℚ (L m) q)
    (u : (𝓞 (L m))ˣ) (hu : Units.map (autRingOfIntegers σ).toMonoidHom u = u) :
    u = 1 ∨ u = -1 := by
  have hu1 : autRingOfIntegers σ u.1 = u.1 := congrArg Units.val hu
  have hu2 : autRingOfIntegers σ (u⁻¹).1 = (u⁻¹).1 := by
    have := congrArg (fun x : (𝓞 (L m))ˣ => (x⁻¹).1) hu
    simpa [Units.map] using this
  obtain ⟨n, hn⟩ := fixed_ringOfIntegers σ hfix u.1 hu1
  obtain ⟨k, hk⟩ := fixed_ringOfIntegers σ hfix (u⁻¹).1 hu2
  have hmul : (n : 𝓞 (L m)) * (k : 𝓞 (L m)) = 1 := by
    rw [← hn, ← hk]
    exact u.mul_inv
  have hnk : n * k = 1 := by
    have hcast : ((n * k : ℤ) : 𝓞 (L m)) = (1 : 𝓞 (L m)) := by
      simpa [Int.cast_mul] using hmul
    exact Int.cast_injective hcast
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hnk with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · left
    exact Units.ext (by simpa using hn)
  · right
    exact Units.ext (by simpa using hn)

end CubicModel

section TotallyReal

private theorem three_real_roots (m : ℤ) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      eval r₁ ((shanksPoly m).map (algebraMap ℚ ℝ)) = 0 ∧
      eval r₂ ((shanksPoly m).map (algebraMap ℚ ℝ)) = 0 ∧
      eval r₃ ((shanksPoly m).map (algebraMap ℚ ℝ)) = 0 := by
  let g : ℝ → ℝ := fun t => eval t ((shanksPoly m).map (algebraMap ℚ ℝ))
  have hg : ∀ t : ℝ, g t = t ^ 3 - (m : ℝ) * t ^ 2 - ((m : ℝ) + 3) * t - 1 := by
    intro t
    dsimp [g]
    rw [mapped]
    simp [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
  have hcont : Continuous g := Polynomial.continuous _
  let M : ℝ := |(m : ℝ)| + 3
  have hM3 : 3 ≤ M := by
    dsimp [M]
    linarith [abs_nonneg (m : ℝ)]
  have hm_le : (m : ℝ) ≤ M - 3 := by
    dsimp [M]
    linarith [le_abs_self (m : ℝ)]
  have hnegm_le : -(m : ℝ) ≤ M - 3 := by
    dsimp [M]
    linarith [neg_le_abs (m : ℝ)]
  have hg_negM : g (-M) < 0 := by
    rw [hg]
    have h1 : 3 ≤ M + (m : ℝ) := by linarith
    have h2 : (m : ℝ) + 3 ≤ M := by linarith
    have h3 : 0 ≤ M ^ 2 := sq_nonneg M
    nlinarith
  have hg_neg1 : g (-1) = 1 := by rw [hg]; ring
  have hg_0 : g 0 = -1 := by rw [hg]; ring
  have hg_M : 0 < g M := by
    rw [hg]
    have h1 : 3 ≤ M - (m : ℝ) := by linarith
    have h2 : (m : ℝ) + 3 ≤ M := by linarith
    nlinarith
  have hI1 : (0 : ℝ) ∈ Set.Icc (g (-M)) (g (-1)) := ⟨hg_negM.le, by linarith [hg_neg1]⟩
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc (by linarith : -M ≤ -1)
    hcont.continuousOn hI1
  have hI2 : (0 : ℝ) ∈ Set.Icc (g 0) (g (-1)) := ⟨by linarith [hg_0], by linarith [hg_neg1]⟩
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0)
    hcont.continuousOn hI2
  have hI3 : (0 : ℝ) ∈ Set.Icc (g 0) (g M) := ⟨by linarith [hg_0], hg_M.le⟩
  obtain ⟨r₃, hr₃_mem, hr₃_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ M)
    hcont.continuousOn hI3
  have hr₁_lt : r₁ < -1 := by
    rcases lt_or_eq_of_le hr₁_mem.2 with hlt | heq
    · exact hlt
    · rw [heq, hg_neg1] at hr₁_eq; norm_num at hr₁_eq
  have hr₂_gt : -1 < r₂ := by
    rcases lt_or_eq_of_le hr₂_mem.1 with hlt | heq
    · exact hlt
    · rw [← heq, hg_neg1] at hr₂_eq; norm_num at hr₂_eq
  have hr₂_lt : r₂ < 0 := by
    rcases lt_or_eq_of_le hr₂_mem.2 with hlt | heq
    · exact hlt
    · rw [heq, hg_0] at hr₂_eq; norm_num at hr₂_eq
  have hr₃_gt : 0 < r₃ := by
    rcases lt_or_eq_of_le hr₃_mem.1 with hlt | heq
    · exact hlt
    · rw [← heq, hg_0] at hr₃_eq; norm_num at hr₃_eq
  exact ⟨r₁, r₂, r₃, by linarith, by linarith, hr₁_eq, hr₂_eq, hr₃_eq⟩

private theorem shanks_unit_rank_and_torsion (m : ℤ) :
    NumberField.Units.rank (L m) = 2 ∧
    (∀ u : (𝓞 (L m))ˣ, u ∈ NumberField.Units.torsion (L m) → u = 1 ∨ u = -1) := by
  classical
  obtain ⟨x, e, _, he_root, _, _⟩ := power_model m
  obtain ⟨r₁, r₂, r₃, h12, h23, hr₁, hr₂, hr₃⟩ := three_real_roots m
  let mkRealHom : ∀ r : ℝ, eval r ((shanksPoly m).map (algebraMap ℚ ℝ)) = 0 → (L m →+* ℝ) :=
    fun r hr =>
      ((AdjoinRoot.liftAlgHom (shanksPoly m) (Algebra.ofId ℚ ℝ) r
        (by simpa [aeval_def] using hr)).comp e.symm.toAlgHom).toRingHom
  have hmkReal_x : ∀ (r : ℝ) (hr : eval r ((shanksPoly m).map (algebraMap ℚ ℝ)) = 0),
      mkRealHom r hr x = r := by
    intro r hr
    dsimp [mkRealHom]
    rw [← he_root, AlgEquiv.symm_apply_apply]
    exact AdjoinRoot.liftAlgHom_root ..
  let φ₁ : L m →+* ℝ := mkRealHom r₁ hr₁
  let φ₂ : L m →+* ℝ := mkRealHom r₂ hr₂
  let φ₃ : L m →+* ℝ := mkRealHom r₃ hr₃
  let ψ : Fin 3 → { φ : L m →+* ℂ // NumberField.ComplexEmbedding.IsReal φ } := fun i =>
    match i with
    | 0 => ⟨Complex.ofRealHom.comp φ₁, by
        rw [NumberField.ComplexEmbedding.isReal_iff]
        ext z; simp [NumberField.ComplexEmbedding.conjugate]⟩
    | 1 => ⟨Complex.ofRealHom.comp φ₂, by
        rw [NumberField.ComplexEmbedding.isReal_iff]
        ext z; simp [NumberField.ComplexEmbedding.conjugate]⟩
    | 2 => ⟨Complex.ofRealHom.comp φ₃, by
        rw [NumberField.ComplexEmbedding.isReal_iff]
        ext z; simp [NumberField.ComplexEmbedding.conjugate]⟩
  have hψ_inj : Function.Injective ψ := by
    intro i j hij
    have hx_eq : ((ψ i).1 x) = ((ψ j).1 x) := congrArg (fun f => f.1 x) hij
    fin_cases i <;> fin_cases j <;>
      simp only [ψ, RingHom.comp_apply, Complex.ofRealHom_eq_coe] at hx_eq
    all_goals try rfl
    all_goals
      have hreal := Complex.ofReal_injective hx_eq
      simp only [φ₁, φ₂, φ₃, hmkReal_x] at hreal
      linarith
  have hcard_ge : 3 ≤ NumberField.InfinitePlace.nrRealPlaces (L m) := by
    rw [← NumberField.InfinitePlace.card_real_embeddings]
    simpa using Fintype.card_le_of_injective ψ hψ_inj
  have hsum := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (L m)
  rw [finrank_L m] at hsum
  have hreal3 : NumberField.InfinitePlace.nrRealPlaces (L m) = 3 := by omega
  have hcplx0 : NumberField.InfinitePlace.nrComplexPlaces (L m) = 0 := by omega
  have hrank : NumberField.Units.rank (L m) = 2 := by
    rw [NumberField.Units.rank,
      NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hreal3, hcplx0]
  refine ⟨hrank, ?_⟩
  intro u hu
  have hw := (NumberField.Units.mem_torsion (L m)).mp hu
    (NumberField.InfinitePlace.mk (Complex.ofRealHom.comp φ₁))
  rw [NumberField.InfinitePlace.apply] at hw
  have habs : |φ₁ ((algebraMap (𝓞 (L m)) (L m)) u.1)| = 1 := by
    simpa [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real] using hw
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | hneg1
  · left
    apply Units.ext
    apply Subtype.ext
    change (u.1 : L m) = 1
    exact φ₁.injective (by rw [map_one]; exact h1)
  · right
    apply Units.ext
    apply Subtype.ext
    change (u.1 : L m) = -1
    exact φ₁.injective (by rw [map_neg, map_one]; exact hneg1)

end TotallyReal

section Ramification

private theorem charP_quot_span_prime {m : ℤ} {p : ℕ} (hp : p.Prime) :
    CharP (𝓞 (L m) ⧸ Ideal.span {(p : 𝓞 (L m))}) p := by
  refine ⟨fun n => ?_⟩
  let I : Ideal (𝓞 (L m)) := Ideal.span {(p : 𝓞 (L m))}
  change Ideal.Quotient.mk I (n : 𝓞 (L m)) = 0 ↔ p ∣ n
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    have hrL : ((r : 𝓞 (L m)) : L m) = algebraMap ℚ (L m) ((n : ℚ) / (p : ℚ)) := by
      have hp0 : (p : L m) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have h1 : (n : L m) = (p : L m) * (r : L m) := by
        have := congrArg (algebraMap (𝓞 (L m)) (L m)) hr
        simpa [map_mul, map_natCast] using this
      rw [map_div₀, map_natCast, map_natCast, h1, mul_div_cancel_left₀ _ hp0]
    have hint : IsIntegral ℤ ((n : ℚ) / (p : ℚ)) := by
      have h1 : IsIntegral ℤ (algebraMap ℚ (L m) ((n : ℚ) / (p : ℚ))) := hrL ▸ r.2
      exact (isIntegral_algebraMap_iff (algebraMap ℚ (L m)).injective).mp h1
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hnk : (n : ℤ) = (p : ℤ) * k := by
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hq : (n : ℚ) = (p : ℚ) * (k : ℚ) := by
        have := congrArg (fun t : ℚ => (p : ℚ) * t) hk.symm
        dsimp at this
        rw [mul_div_cancel₀ _ hpQ] at this
        exact this
      exact_mod_cast hq
    exact Int.natCast_dvd_natCast.mp ⟨k, hnk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k : 𝓞 (L m)), by push_cast; rfl⟩

private theorem discr_quot_mod_p_eq_zero {m : ℤ} {p : ℕ} (hp : p.Prime)
    (hpD : (p : ℤ) ∣ discr (L m)) :
    let _ : CharP (𝓞 (L m) ⧸ Ideal.span {(p : 𝓞 (L m))}) p := charP_quot_span_prime hp
    let _ : Algebra (ZMod p) (𝓞 (L m) ⧸ Ideal.span {(p : 𝓞 (L m))}) :=
      ZMod.algebra (𝓞 (L m) ⧸ Ideal.span {(p : 𝓞 (L m))}) p
    ∃ bMod : Basis (Fin 3) (ZMod p) (𝓞 (L m) ⧸ Ideal.span {(p : 𝓞 (L m))}),
      Algebra.discr (ZMod p) bMod = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let R := 𝓞 (L m)
  let I : Ideal R := Ideal.span {(p : R)}
  let A := R ⧸ I
  let _ : CharP A p := charP_quot_span_prime hp
  let _ : Algebra (ZMod p) A := ZMod.algebra A p
  let q : R →+* A := Ideal.Quotient.mk I
  have hrZ : finrank ℤ R = 3 := (RingOfIntegers.rank (K := L m)).trans (finrank_L m)
  let bZ : Basis (Fin 3) ℤ R := (Module.Free.chooseBasis ℤ R).reindex
    (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_chooseBasisIndex ..).symm.trans hrZ))
  have hsmul_q : ∀ (c : ℤ) (r : R), q (c • r) = ((c : ZMod p)) • q r := by
    intro c r
    rw [zsmul_eq_mul, map_mul, map_intCast, Algebra.smul_def, map_intCast]
  have hli : LinearIndependent (ZMod p) (fun i : Fin 3 => q (bZ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let gZ : Fin 3 → ℤ := fun j => (g j).val
    have hgZ_cast : ∀ j, ((gZ j : ℤ) : ZMod p) = g j := fun j => by
      simp [gZ]
    have hmem : (∑ j : Fin 3, gZ j • bZ j) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change q (∑ j : Fin 3, gZ j • bZ j) = 0
      rw [map_sum]
      simp only [hsmul_q, hgZ_cast]
      exact hg
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨r, hr⟩ := hmem
    have hrepr := congrArg (fun y => bZ.repr y i) hr
    have hlhs : bZ.repr (∑ j : Fin 3, gZ j • bZ j) i = gZ i := by
      rw [map_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hrhs : bZ.repr ((p : R) * r) i = (p : ℤ) * bZ.repr r i := by
      rw [show (p : R) * r = (p : ℤ) • r by simp [zsmul_eq_mul], map_smul]
      simp
    rw [hlhs, hrhs] at hrepr
    rw [← hgZ_cast i, hrepr]
    simp
  have hspan : ⊤ ≤ Submodule.span (ZMod p) (Set.range (fun i : Fin 3 => q (bZ i))) := by
    intro y _
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hdecomp : r = ∑ i : Fin 3, bZ.repr r i • bZ i := (bZ.sum_repr r).symm
    have hy : q r = ∑ i : Fin 3, ((bZ.repr r i : ℤ) : ZMod p) • q (bZ i) := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => hsmul_q _ _
    rw [hy]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bMod : Basis (Fin 3) (ZMod p) A := Basis.mk hli hspan
  have hbMod_apply : ∀ i : Fin 3, bMod i = q (bZ i) := fun i => Basis.mk_apply hli hspan i
  have hleftMul : ∀ r : R,
      Algebra.leftMulMatrix bMod (q r) =
        (Int.castRingHom (ZMod p)).mapMatrix (Algebra.leftMulMatrix bZ r) := by
    intro r
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    have hmul : r * bZ j = ∑ k : Fin 3, (Algebra.leftMulMatrix bZ r k j) • bZ k := by
      conv_lhs => rw [← bZ.sum_repr (r * bZ j)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.leftMulMatrix_eq_repr_mul]
    have hmulA : q r * bMod j =
        ∑ k : Fin 3, ((Algebra.leftMulMatrix bZ r k j : ℤ) : ZMod p) • bMod k := by
      rw [hbMod_apply j, ← map_mul, hmul, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsmul_q, hbMod_apply k]
    rw [hmulA, map_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have htr : ∀ r : R, Algebra.trace (ZMod p) A (q r) = ((Algebra.trace ℤ R r : ℤ) : ZMod p) := by
    intro r
    rw [Algebra.trace_eq_matrix_trace bMod, Algebra.trace_eq_matrix_trace bZ, hleftMul r]
    simp [Matrix.trace]
  have hTM : Algebra.traceMatrix (ZMod p) bMod =
      (Int.castRingHom (ZMod p)).mapMatrix (Algebra.traceMatrix ℤ bZ) := by
    ext i j
    change Algebra.trace (ZMod p) A (bMod i * bMod j) =
      ((Algebra.trace ℤ R (bZ i * bZ j) : ℤ) : ZMod p)
    rw [hbMod_apply i, hbMod_apply j, ← map_mul, htr]
  refine ⟨bMod, ?_⟩
  rw [Algebra.discr_def, hTM, ← RingHom.map_det]
  have hdet : (Algebra.traceMatrix ℤ bZ).det = discr (L m) := by
    rw [← Algebra.discr_def, NumberField.discr_eq_discr]
  rw [hdet]
  obtain ⟨k, hk⟩ := hpD
  rw [hk]
  simp

private theorem ramified_prime_cube {m : ℤ} (σ : L m ≃ₐ[ℚ] L m)
    (hσ3 : ∀ z : L m, σ (σ (σ z)) = z)
    (hfix : ∀ z : L m, σ z = z → ∃ q : ℚ, z = algebraMap ℚ (L m) q)
    {p : ℕ} (hp : p.Prime) (hpD : (p : ℤ) ∣ discr (L m)) :
    ∃ P : Ideal (𝓞 (L m)), P.IsMaximal ∧
      P.map (autRingOfIntegers σ).toRingHom = P ∧
      P ^ 3 = Ideal.span {(p : 𝓞 (L m))} := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let R := 𝓞 (L m)
  let σ_O : R ≃+* R := autRingOfIntegers σ
  have hσ_O3 : ∀ a : R, σ_O (σ_O (σ_O a)) = a := fun a => Subtype.ext (hσ3 a.1)
  let I : Ideal R := Ideal.span {(p : R)}
  have hrZ : finrank ℤ R = 3 := (RingOfIntegers.rank (K := L m)).trans (finrank_L m)
  have hI_norm : Ideal.absNorm I = p ^ 3 := by
    rw [Ideal.absNorm_span_singleton]
    have hnorm : Algebra.norm ℤ (p : R) = (p : ℤ) ^ 3 := by
      have hcast : (p : R) = algebraMap ℤ R (p : ℤ) := by simp
      rw [hcast, Algebra.norm_algebraMap, hrZ]
    rw [hnorm]
    norm_cast
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    have h0 : Ideal.absNorm I = 0 := Ideal.absNorm_eq_zero_iff.mpr hbot
    rw [hI_norm] at h0
    exact pow_ne_zero 3 hp.ne_zero h0
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : Ideal.absNorm I = 1 := Ideal.absNorm_eq_one_iff.mpr htop
    rw [hI_norm] at h1
    have hle : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
    omega
  have hI_map : I.map σ_O.toRingHom = I := by
    simp only [I, Ideal.map_span, Set.image_singleton]
    congr 2
    exact map_natCast σ_O p
  obtain ⟨P, hP_max, hIP⟩ := Ideal.exists_le_maximal I hI_ne_top
  have hP_prime : P.IsPrime := hP_max.isPrime
  have hP_ne_bot : P ≠ ⊥ := fun h => hI_ne_bot (le_bot_iff.mp (h ▸ hIP))
  let P₁ : Ideal R := P.map σ_O.toRingHom
  let P₂ : Ideal R := P₁.map σ_O.toRingHom
  have hP₁_max : P₁.IsMaximal := Ideal.map_isMaximal_of_equiv σ_O
  have hP₂_max : P₂.IsMaximal := Ideal.map_isMaximal_of_equiv σ_O
  have hP₂_map : P₂.map σ_O.toRingHom = P := by
    dsimp [P₂, P₁]
    rw [Ideal.map_map, Ideal.map_map]
    have hcomp_id : (σ_O.toRingHom.comp σ_O.toRingHom).comp σ_O.toRingHom = RingHom.id R :=
      RingHom.ext fun a => hσ_O3 a
    change Ideal.map ((σ_O.toRingHom.comp σ_O.toRingHom).comp σ_O.toRingHom) P = P
    rw [hcomp_id, Ideal.map_id]
  -- Galois transitivity on primes above p
  have htrans : ∀ Q : Ideal R, Q.IsPrime → I ≤ Q → Q = P ∨ Q = P₁ ∨ Q = P₂ := by
    intro Q hQ_prime hIQ
    by_contra hnot
    push Not at hnot
    have hQ_ne_bot : Q ≠ ⊥ := fun h => hI_ne_bot (le_bot_iff.mp (h ▸ hIQ))
    have hQ_max : Q.IsMaximal := hQ_prime.isMaximal hQ_ne_bot
    have hnot_le : ¬ Q ≤ P ∧ ¬ Q ≤ P₁ ∧ ¬ Q ≤ P₂ :=
      ⟨fun h => hnot.1 (hQ_max.eq_of_le hP_max.ne_top h),
       fun h => hnot.2.1 (hQ_max.eq_of_le hP₁_max.ne_top h),
       fun h => hnot.2.2 (hQ_max.eq_of_le hP₂_max.ne_top h)⟩
    let f : Fin 3 → Ideal R := ![P, P₁, P₂]
    have hnot_sub : ¬ (↑Q : Set R) ⊆ ⋃ i ∈ (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)), (↑(f i) : Set R) := by
      rw [Ideal.subset_union_prime (0 : Fin 3) (1 : Fin 3)]
      · rintro ⟨i, _, hi⟩
        fin_cases i
        · exact hnot_le.1 hi
        · exact hnot_le.2.1 hi
        · exact hnot_le.2.2 hi
      · intro i _ hi0 hi1
        fin_cases i
        · contradiction
        · contradiction
        · exact hP₂_max.isPrime
    rw [Set.not_subset] at hnot_sub
    obtain ⟨a, haQ, ha_not⟩ := hnot_sub
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_univ, exists_prop, true_and,
      not_exists] at ha_not
    have ha0 : a ∉ P := ha_not 0
    have ha1 : a ∉ P₁ := ha_not 1
    have ha2 : a ∉ P₂ := ha_not 2
    let b : R := a * σ_O a * σ_O (σ_O a)
    have hb_fix : σ_O b = b := by
      dsimp [b]
      simp only [map_mul, hσ_O3]
      ring
    obtain ⟨n, hn⟩ := fixed_ringOfIntegers σ hfix b hb_fix
    have hbQ : b ∈ Q := by
      dsimp [b]
      rw [mul_assoc]
      exact Q.mul_mem_right _ haQ
    have hpQ : (p : R) ∈ Q := hIQ (Ideal.subset_span (Set.mem_singleton _))
    have hnQ : (n : R) ∈ Q := hn ▸ hbQ
    have hpdvd : (p : ℤ) ∣ n := by
      by_contra hndvd
      have hcop : IsCoprime (p : ℤ) n :=
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hndvd
      obtain ⟨u, v, huv⟩ := hcop
      have h1Q : (1 : R) ∈ Q := by
        have h1 : (1 : R) = (u : R) * (p : R) + (v : R) * (n : R) := by
          rw [← Int.cast_natCast p, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, huv,
            Int.cast_one]
        rw [h1]
        exact Q.add_mem (Q.mul_mem_left _ hpQ) (Q.mul_mem_left _ hnQ)
      exact hQ_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1Q isUnit_one)
    have hbP : b ∈ P := by
      obtain ⟨k, hk⟩ := hpdvd
      apply hIP
      rw [hn, hk, Int.cast_mul, Int.cast_natCast]
      exact Ideal.mul_mem_right _ I (Ideal.subset_span (Set.mem_singleton _))
    have hmem : a ∈ P ∨ σ_O a ∈ P ∨ σ_O (σ_O a) ∈ P := by
      rcases hP_prime.mem_or_mem hbP with h12 | h3
      · rcases hP_prime.mem_or_mem h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    rcases hmem with h1 | h2 | h3
    · exact ha0 h1
    · apply ha2
      have : σ_O (σ_O (σ_O a)) ∈ P₂ :=
        Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ h2)
      rwa [hσ_O3] at this
    · apply ha1
      have : σ_O (σ_O (σ_O a)) ∈ P₁ :=
        Ideal.mem_map_of_mem _ h3
      rwa [hσ_O3] at this
  -- Obtain the mod p basis with vanishing discriminant
  let A := R ⧸ I
  let _ : CharP A p := charP_quot_span_prime hp
  let _ : Algebra (ZMod p) A := ZMod.algebra A p
  obtain ⟨bMod, hbMod_discr⟩ := discr_quot_mod_p_eq_zero hp hpD
  -- Case split on whether the automorphism fixes `P`
  by_cases hP_fix : P₁ = P
  · -- Case 2: `P` is the unique prime dividing `I`, so `I = P ^ e` with `e` in `{1, 3}`
    let nf := UniqueFactorizationMonoid.normalizedFactors I
    have hnf_eq : ∀ Q ∈ nf, Q = P := by
      intro Q hQ
      have hQ' := (Ideal.mem_normalizedFactors_iff hI_ne_bot).mp hQ
      rcases htrans Q hQ'.1 hQ'.2 with rfl | rfl | rfl
      · rfl
      · exact hP_fix
      · dsimp [P₂]; rw [hP_fix]; exact hP_fix
    have hI_pow : I = P ^ nf.card := by
      have hrep : nf = Multiset.replicate nf.card P :=
        Multiset.eq_replicate.mpr ⟨rfl, hnf_eq⟩
      have hprod : nf.prod = P ^ nf.card := by
        conv_lhs => rw [hrep]
        exact Multiset.prod_replicate nf.card P
      rw [← Ideal.prod_normalizedFactors_eq_self hI_ne_bot]
      exact hprod
    have hnorm_pow : Ideal.absNorm P ^ nf.card = p ^ 3 := by
      rw [← map_pow, ← hI_pow, hI_norm]
    have hP_norm_gt1 : 1 < Ideal.absNorm P := by
      have hne0 : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hP_ne_bot
      have hne1 : Ideal.absNorm P ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp hP_max.ne_top
      omega
    have hP_norm_dvd : Ideal.absNorm P ∣ p ^ 3 := by
      have h1 : P ∣ I := Ideal.dvd_iff_le.mpr hIP
      rw [← hI_norm]
      exact map_dvd Ideal.absNorm h1
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hP_norm_dvd
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk_eq
      omega
    have hpow_eq : p ^ (k * nf.card) = p ^ 3 := by
      rw [pow_mul, ← hk_eq, hnorm_pow]
    have hkeq : k * nf.card = 3 := Nat.pow_right_injective hp.two_le hpow_eq
    have hcard_cases : nf.card = 1 ∨ nf.card = 3 := by
      have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    rcases hcard_cases with hcard1 | hcard3
    · -- Subcase 2a: I = P is maximal, so A = R ⧸ I is a finite field over ZMod p, separable!
      exfalso
      have hIP_eq : I = P := by rw [hI_pow, hcard1, pow_one]
      have : I.IsMaximal := hIP_eq ▸ hP_max
      let _ : Field A := Ideal.Quotient.field I
      have : Module.Finite (ZMod p) A := Module.Finite.of_basis bMod
      have : Algebra.IsSeparable (ZMod p) A := inferInstance
      exact Algebra.discr_not_zero_of_basis (ZMod p) bMod hbMod_discr
    · -- Subcase 2b: I = P^3, done!
      exact ⟨P, hP_max, hP_fix, by rw [← hcard3, ← hI_pow]⟩
  · -- Case 1: P, P₁, P₂ are pairwise distinct, so A ≃ (Fin 3 → ZMod p) has discr = 1 ≠ 0!
    exfalso
    have hP_ne_P₁ : P ≠ P₁ := Ne.symm hP_fix
    have hP_ne_P₂ : P ≠ P₂ := by
      intro h
      apply hP_fix
      have := congrArg (fun J : Ideal R => J.map σ_O.toRingHom) h
      change P₁ = P₂.map σ_O.toRingHom at this
      rw [hP₂_map] at this
      exact this
    have hP₁_ne_P₂ : P₁ ≠ P₂ := by
      intro h
      apply hP_ne_P₂
      have := congrArg (fun J : Ideal R => J.map σ_O.toRingHom) h
      change P₂ = P₂.map σ_O.toRingHom at this
      rw [hP₂_map] at this
      exact this.symm
    let Ps : Fin 3 → Ideal R := ![P, P₁, P₂]
    have hPs_max : ∀ i : Fin 3, (Ps i).IsMaximal := by
      intro i; fin_cases i
      · exact hP_max
      · exact hP₁_max
      · exact hP₂_max
    have hPs_ne : ∀ i j : Fin 3, i ≠ j → Ps i ≠ Ps j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [Ps] at hij ⊢
      · exact hP_ne_P₁
      · exact hP_ne_P₂
      · exact hP_ne_P₁.symm
      · exact hP₁_ne_P₂
      · exact hP_ne_P₂.symm
      · exact hP₁_ne_P₂.symm
    have hPs_coprime : Pairwise (Function.onFun IsCoprime Ps) := by
      intro i j hij
      dsimp [Function.onFun]
      rw [Ideal.isCoprime_iff_sup_eq]
      exact (hPs_max i).coprime_of_ne (hPs_max j) (hPs_ne i j hij)
    have hIPs : ∀ i : Fin 3, I ≤ Ps i := by
      intro i
      fin_cases i
      · exact hIP
      · rw [← hI_map]; exact Ideal.map_mono hIP
      · rw [← hI_map, ← hI_map]; exact Ideal.map_mono (Ideal.map_mono hIP)
    have hI_le_inf : I ≤ ⨅ i : Fin 3, Ps i := le_iInf hIPs
    have hinf_eq_prod : (⨅ i : Fin 3, Ps i) = P * P₁ * P₂ := by
      have hinf3 : (⨅ i : Fin 3, Ps i) = P ⊓ P₁ ⊓ P₂ := by
        apply le_antisymm
        · exact le_inf (le_inf (iInf_le Ps 0) (iInf_le Ps 1)) (iInf_le Ps 2)
        · refine le_iInf fun i => ?_
          fin_cases i
          · exact inf_le_of_left_le inf_le_left
          · exact inf_le_of_left_le inf_le_right
          · exact inf_le_right
      rw [hinf3]
      have hc01 : IsCoprime P P₁ := by
        simpa [Ps, Function.onFun] using hPs_coprime (by decide : (0 : Fin 3) ≠ 1)
      have hc02 : IsCoprime P P₂ := by
        simpa [Ps, Function.onFun] using hPs_coprime (by decide : (0 : Fin 3) ≠ 2)
      have hc12 : IsCoprime P₁ P₂ := by
        simpa [Ps, Function.onFun] using hPs_coprime (by decide : (1 : Fin 3) ≠ 2)
      rw [Ideal.mul_eq_inf_of_isCoprime hc01]
      have hc01_2 : IsCoprime (P ⊓ P₁) P₂ := by
        rw [← Ideal.mul_eq_inf_of_isCoprime hc01]
        exact hc02.mul_left hc12
      rw [Ideal.mul_eq_inf_of_isCoprime hc01_2]
    have hnorm_ge : ∀ i : Fin 3, p ≤ Ideal.absNorm (Ps i) := by
      intro i
      have hne0 : Ideal.absNorm (Ps i) ≠ 0 :=
        mt Ideal.absNorm_eq_zero_iff.mp (fun h => hI_ne_bot (le_bot_iff.mp (h ▸ hIPs i)))
      have hne1 : Ideal.absNorm (Ps i) ≠ 1 :=
        mt Ideal.absNorm_eq_one_iff.mp (hPs_max i).ne_top
      have hdvd : Ideal.absNorm (Ps i) ∣ p ^ 3 := by
        rw [← hI_norm]
        exact map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr (hIPs i))
      obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero] at hk_eq; omega
      rw [hk_eq]
      exact le_self_pow₀ hp.one_lt.le hk_pos.ne'
    have hinf_norm_dvd : Ideal.absNorm (⨅ i : Fin 3, Ps i) ∣ p ^ 3 := by
      rw [← hI_norm]
      exact map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hI_le_inf)
    have hinf_norm_ge : p ^ 3 ≤ Ideal.absNorm (⨅ i : Fin 3, Ps i) := by
      rw [hinf_eq_prod, map_mul, map_mul]
      have h0 : p ≤ Ideal.absNorm P := by simpa [Ps] using hnorm_ge 0
      have h1 : p ≤ Ideal.absNorm P₁ := by simpa [Ps] using hnorm_ge 1
      have h2 : p ≤ Ideal.absNorm P₂ := by simpa [Ps] using hnorm_ge 2
      have h01 : p * p ≤ Ideal.absNorm P * Ideal.absNorm P₁ := Nat.mul_le_mul h0 h1
      calc
        p ^ 3 = (p * p) * p := by ring
        _ ≤ (Ideal.absNorm P * Ideal.absNorm P₁) * Ideal.absNorm P₂ := Nat.mul_le_mul h01 h2
    have hinf_norm_eq : Ideal.absNorm (⨅ i : Fin 3, Ps i) = p ^ 3 :=
      Nat.le_antisymm (Nat.le_of_dvd (pow_pos hp.pos 3) hinf_norm_dvd) hinf_norm_ge
    have hI_eq_inf : I = ⨅ i : Fin 3, Ps i := by
      obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr hI_le_inf
      have hK_norm : Ideal.absNorm K = 1 := by
        have h1 : p ^ 3 = p ^ 3 * Ideal.absNorm K := by
          calc
            p ^ 3 = Ideal.absNorm I := hI_norm.symm
            _ = Ideal.absNorm ((⨅ i : Fin 3, Ps i) * K) := by rw [hK]
            _ = Ideal.absNorm (⨅ i : Fin 3, Ps i) * Ideal.absNorm K := map_mul _ _ _
            _ = p ^ 3 * Ideal.absNorm K := by rw [hinf_norm_eq]
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) (by linarith)
      have hK_top : K = ⊤ := Ideal.absNorm_eq_one_iff.mp hK_norm
      rw [hK, hK_top, Ideal.mul_top]
    have hPs_norm : ∀ i : Fin 3, Ideal.absNorm (Ps i) = p := by
      have hprod : Ideal.absNorm P * Ideal.absNorm P₁ * Ideal.absNorm P₂ = p * p * p := by
        rw [← map_mul, ← map_mul, ← hinf_eq_prod, hinf_norm_eq]; ring
      have h0 : p ≤ Ideal.absNorm P := by simpa [Ps] using hnorm_ge 0
      have h1 : p ≤ Ideal.absNorm P₁ := by simpa [Ps] using hnorm_ge 1
      have h2 : p ≤ Ideal.absNorm P₂ := by simpa [Ps] using hnorm_ge 2
      have hp_pos := hp.pos
      have heq0 : Ideal.absNorm P = p := by
        by_contra hne
        have hgt : p + 1 ≤ Ideal.absNorm P := by omega
        have hstep1 : (p + 1) * p ≤ Ideal.absNorm P * Ideal.absNorm P₁ := Nat.mul_le_mul hgt h1
        have hstep2 : (p + 1) * p * p ≤ Ideal.absNorm P * Ideal.absNorm P₁ * Ideal.absNorm P₂ :=
          Nat.mul_le_mul hstep1 h2
        nlinarith
      have heq1 : Ideal.absNorm P₁ = p := by
        by_contra hne
        have hgt : p + 1 ≤ Ideal.absNorm P₁ := by omega
        have hstep1 : p * (p + 1) ≤ Ideal.absNorm P * Ideal.absNorm P₁ := Nat.mul_le_mul h0 hgt
        have hstep2 : p * (p + 1) * p ≤ Ideal.absNorm P * Ideal.absNorm P₁ * Ideal.absNorm P₂ :=
          Nat.mul_le_mul hstep1 h2
        nlinarith
      have heq2 : Ideal.absNorm P₂ = p := by
        by_contra hne
        have hgt : p + 1 ≤ Ideal.absNorm P₂ := by omega
        have hstep1 : p * p ≤ Ideal.absNorm P * Ideal.absNorm P₁ := Nat.mul_le_mul h0 h1
        have hstep2 : p * p * (p + 1) ≤ Ideal.absNorm P * Ideal.absNorm P₁ * Ideal.absNorm P₂ :=
          Nat.mul_le_mul hstep1 hgt
        nlinarith
      intro i
      fin_cases i
      · exact heq0
      · exact heq1
      · exact heq2
    -- Build ring equivalence from `A` to `Fin 3 → ZMod p`
    have hquot_equiv : ∀ i : Fin 3, (R ⧸ Ps i) ≃+* ZMod p := by
      intro i
      have : (Ps i).IsMaximal := hPs_max i
      let _ : Field (R ⧸ Ps i) := Ideal.Quotient.field (Ps i)
      have hp_zero : (p : R ⧸ Ps i) = 0 := by
        change Ideal.Quotient.mk (Ps i) (p : R) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact hIPs i (Ideal.subset_span (Set.mem_singleton _))
      let _ : CharP (R ⧸ Ps i) p := by
        refine ⟨fun n => ⟨fun hn => ?_, fun ⟨k, hk⟩ => by rw [hk, Nat.cast_mul, hp_zero, zero_mul]⟩⟩
        by_contra hndvd
        have hcop : IsCoprime (p : ℤ) (n : ℤ) :=
          Nat.Coprime.isCoprime (hp.coprime_iff_not_dvd.mpr hndvd)
        obtain ⟨u, v, huv⟩ := hcop
        have h1 : (1 : R ⧸ Ps i) =
            (u : R ⧸ Ps i) * (p : R ⧸ Ps i) + (v : R ⧸ Ps i) * (n : R ⧸ Ps i) := by
          have := congrArg (Int.cast : ℤ → R ⧸ Ps i) huv.symm
          simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using this
        rw [hp_zero, hn, mul_zero, mul_zero, add_zero] at h1
        exact one_ne_zero h1
      let _ : Algebra (ZMod p) (R ⧸ Ps i) := ZMod.algebra (R ⧸ Ps i) p
      let f_i : ZMod p →+* R ⧸ Ps i := algebraMap (ZMod p) (R ⧸ Ps i)
      have hcard_i : Nat.card (R ⧸ Ps i) = p := by
        change Submodule.cardQuot (Ps i) = p
        rw [← Ideal.absNorm_apply, hPs_norm i]
      have hfin_i : Finite (R ⧸ Ps i) := Nat.finite_of_card_ne_zero (hcard_i ▸ hp.ne_zero)
      have : Fintype (R ⧸ Ps i) := Fintype.ofFinite _
      have hft_card : Fintype.card (R ⧸ Ps i) = Fintype.card (ZMod p) := by
        rw [← Nat.card_eq_fintype_card, hcard_i, ZMod.card]
      have hbij : Function.Bijective f_i :=
        (Fintype.bijective_iff_injective_and_card f_i).mpr ⟨f_i.injective, hft_card.symm⟩
      exact (RingEquiv.ofBijective f_i hbij).symm
    let e_crt : A ≃+* ((i : Fin 3) → R ⧸ Ps i) :=
      (Ideal.quotEquivOfEq hI_eq_inf).trans (Ideal.quotientInfRingEquivPiQuotient Ps hPs_coprime)
    let e_pi : ((i : Fin 3) → R ⧸ Ps i) ≃+* (Fin 3 → ZMod p) :=
      RingEquiv.piCongrRight hquot_equiv
    let e_ring : A ≃+* (Fin 3 → ZMod p) := e_crt.trans e_pi
    let e_alg : A ≃ₐ[ZMod p] (Fin 3 → ZMod p) :=
      { e_ring with
        commutes' := fun z => by
          obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod p) = z := ⟨z.val, ZMod.natCast_zmod_val z⟩
          change e_ring (algebraMap (ZMod p) A (k : ZMod p)) =
            algebraMap (ZMod p) (Fin 3 → ZMod p) (k : ZMod p)
          rw [map_natCast, map_natCast, map_natCast] }
    let c : Basis (Fin 3) (ZMod p) A := (Pi.basisFun (ZMod p) (Fin 3)).map e_alg.symm.toLinearEquiv
    have hc_discr : Algebra.discr (ZMod p) c = 1 := by
      rw [Algebra.discr_def]
      have hM : Algebra.traceMatrix (ZMod p) c = 1 := by
        ext i j
        change Algebra.trace (ZMod p) A (c i * c j) = (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) i j
        have htr_eq : Algebra.trace (ZMod p) A (c i * c j) =
            Algebra.trace (ZMod p) (Fin 3 → ZMod p)
              (Pi.basisFun (ZMod p) (Fin 3) i * Pi.basisFun (ZMod p) (Fin 3) j) := by
          rw [Algebra.trace_eq_matrix_trace c,
            Algebra.trace_eq_matrix_trace (Pi.basisFun (ZMod p) (Fin 3))]
          congr 1
          ext r s
          rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
          simp [c, ← map_mul]
        rw [htr_eq, Algebra.trace_eq_matrix_trace (Pi.basisFun (ZMod p) (Fin 3))]
        simp only [Matrix.trace, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
          Pi.basisFun_repr, Pi.basisFun_apply, Pi.mul_apply, Matrix.one_apply]
        fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]
      rw [hM, Matrix.det_one]
    have hchange : Algebra.discr (ZMod p) c =
        (bMod.toMatrix c).det ^ 2 * Algebra.discr (ZMod p) bMod := by
      conv_lhs => rw [← bMod.toMatrix_map_vecMul c, Algebra.discr_of_matrix_vecMul]
    rw [hc_discr, hbMod_discr, mul_zero] at hchange
    exact one_ne_zero hchange

end Ramification

section UnitCollision

private theorem pigeonhole_mod_three (S_mod : Submodule (ZMod 3) (Fin 2 → ZMod 3))
    (hS_ne_bot : S_mod ≠ ⊥) (vp vq : Fin 2 → ZMod 3) :
    ∃ (a₁ b₁ a₂ b₂ : Fin 3), (a₁, b₁) ≠ (a₂, b₂) ∧
      ((a₁.val : ZMod 3) • vp + (b₁.val : ZMod 3) • vq) -
        ((a₂.val : ZMod 3) • vp + (b₂.val : ZMod 3) • vq) ∈ S_mod := by
  classical
  have h1 : Fintype.card (Fin 2 → ZMod 3) = 9 := by
    simp [Fintype.card_pi, ZMod.card]
  have h2 : Fintype.card (Fin 3 × Fin 3) = 9 := by
    simp [Fintype.card_prod]
  have hmul := Submodule.card_eq_card_quotient_mul_card S_mod
  have hS_gt1 : 1 < Fintype.card S_mod := by
    rw [Fintype.one_lt_card_iff]
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne_bot
    exact ⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩
  have hcard_lt : Fintype.card ((Fin 2 → ZMod 3) ⧸ S_mod) < Fintype.card (Fin 3 × Fin 3) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmul
    rw [h1] at hmul
    rw [h2]
    nlinarith
  let F : Fin 3 × Fin 3 → (Fin 2 → ZMod 3) ⧸ S_mod := fun ab =>
    Submodule.Quotient.mk ((ab.1.val : ZMod 3) • vp + (ab.2.val : ZMod 3) • vq)
  obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, hne, hFeq⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard_lt
  refine ⟨a₁, b₁, a₂, b₂, hne, ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
  change F (a₁, b₁) - F (a₂, b₂) = 0
  rw [hFeq, sub_self]

private theorem unit_collision {m : ℤ} (σ : L m ≃ₐ[ℚ] L m)
    (hσ3 : ∀ z : L m, σ (σ (σ z)) = z)
    (hfix : ∀ z : L m, σ z = z → ∃ q : ℚ, z = algebraMap ℚ (L m) q)
    (u_p u_q : (𝓞 (L m))ˣ)
    (hNp : u_p * Units.map (autRingOfIntegers σ).toMonoidHom u_p *
      Units.map (autRingOfIntegers σ).toMonoidHom
        (Units.map (autRingOfIntegers σ).toMonoidHom u_p) = 1)
    (hNq : u_q * Units.map (autRingOfIntegers σ).toMonoidHom u_q *
      Units.map (autRingOfIntegers σ).toMonoidHom
        (Units.map (autRingOfIntegers σ).toMonoidHom u_q) = 1) :
    ∃ (a₁ b₁ a₂ b₂ : Fin 3) (w : (𝓞 (L m))ˣ),
      (a₁, b₁) ≠ (a₂, b₂) ∧
      u_p ^ (a₁ : ℕ) * u_q ^ (b₁ : ℕ) * w =
        u_p ^ (a₂ : ℕ) * u_q ^ (b₂ : ℕ) * Units.map (autRingOfIntegers σ).toMonoidHom w := by
  classical
  obtain ⟨hrank, htors⟩ := shanks_unit_rank_and_torsion m
  let σ_U : (𝓞 (L m))ˣ ≃* (𝓞 (L m))ˣ := Units.mapEquiv (autRingOfIntegers σ).toMulEquiv
  have hσ_U3 : ∀ u, σ_U (σ_U (σ_U u)) = u := fun u => by
    apply Units.ext; apply Subtype.ext; exact hσ3 u.1.1
  have hσ_U_neg1 : σ_U (-1) = -1 := by
    apply Units.ext; apply Subtype.ext; change σ (-1) = -1; rw [map_neg, map_one]
  let e_fin : Fin 2 ≃ Fin (NumberField.Units.rank (L m)) := finCongr hrank.symm
  let ε : Fin 2 → (𝓞 (L m))ˣ := fun i => NumberField.Units.fundSystem (L m) (e_fin i)
  have hex_uniq : ∀ u : (𝓞 (L m))ˣ,
      ∃! p : NumberField.Units.torsion (L m) × (Fin 2 → ℤ),
        u = (p.1 : (𝓞 (L m))ˣ) * ∏ i : Fin 2, ε i ^ p.2 i := by
    intro u
    obtain ⟨⟨ζ, v⟩, huv, huniq⟩ := NumberField.Units.exist_unique_eq_mul_prod (L m) u
    refine ⟨⟨ζ, fun i => v (e_fin i)⟩, ?_, ?_⟩
    · dsimp
      rw [huv]
      congr 1
      exact (Fintype.prod_equiv e_fin _ _ (fun _ => rfl)).symm
    · rintro ⟨ζ', v'⟩ huv'
      have h1 : (⟨ζ', fun j => v' (e_fin.symm j)⟩ :
          NumberField.Units.torsion (L m) × (Fin (NumberField.Units.rank (L m)) → ℤ)) = ⟨ζ, v⟩ := by
        apply huniq
        dsimp
        rw [huv']
        congr 1
        refine Fintype.prod_equiv e_fin _ _ (fun i => ?_)
        simp [ε]
      rcases Prod.mk.inj h1 with ⟨rfl, hv'⟩
      refine Prod.ext rfl (funext fun i => ?_)
      have := congrFun hv' (e_fin i)
      simpa using this
  let val : (𝓞 (L m))ˣ → (Fin 2 → ℤ) := fun u => (hex_uniq u).choose.2
  have hval_spec : ∀ u : (𝓞 (L m))ˣ,
      ∃ ζ ∈ NumberField.Units.torsion (L m), u = ζ * ∏ i : Fin 2, ε i ^ val u i := fun u =>
    ⟨(hex_uniq u).choose.1.1, (hex_uniq u).choose.1.2, (hex_uniq u).choose_spec.1⟩
  have hval_eq : ∀ (u : (𝓞 (L m))ˣ) (ζ : NumberField.Units.torsion (L m)) (v : Fin 2 → ℤ),
      u = (ζ : (𝓞 (L m))ˣ) * ∏ i : Fin 2, ε i ^ v i → val u = v := by
    intro u ζ v huv
    have h := (hex_uniq u).choose_spec.2 ⟨ζ, v⟩ huv
    exact congrArg Prod.snd h.symm
  have hval_mul : ∀ u v : (𝓞 (L m))ˣ, val (u * v) = val u + val v := by
    intro u v
    obtain ⟨ζ₁, hζ₁, hu⟩ := hval_spec u
    obtain ⟨ζ₂, hζ₂, hv⟩ := hval_spec v
    apply hval_eq (u * v) ⟨ζ₁ * ζ₂, Subgroup.mul_mem _ hζ₁ hζ₂⟩ (val u + val v)
    calc
      u * v = (ζ₁ * ∏ i, ε i ^ val u i) * (ζ₂ * ∏ i, ε i ^ val v i) := by
            conv_lhs => rw [hu, hv]
      _ = (ζ₁ * ζ₂) * ((∏ i, ε i ^ val u i) * (∏ i, ε i ^ val v i)) := by
            simp only [mul_assoc, mul_left_comm]
      _ = (ζ₁ * ζ₂) * ∏ i, ε i ^ (val u i + val v i) := by
            rw [← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun i _ => (zpow_add (ε i) _ _).symm
  have hval_one : val 1 = 0 := by
    apply hval_eq 1 1 0
    simp
  have hval_tors : ∀ ζ : (𝓞 (L m))ˣ, ζ ∈ NumberField.Units.torsion (L m) → val ζ = 0 := by
    intro ζ hζ
    apply hval_eq ζ ⟨ζ, hζ⟩ 0
    simp
  have hval_prod : ∀ v : Fin 2 → ℤ, val (∏ i : Fin 2, ε i ^ v i) = v := by
    intro v
    apply hval_eq _ 1 v
    simp
  have hval_pow : ∀ (u : (𝓞 (L m))ˣ) (n : ℕ), val (u ^ n) = (n : ℤ) • val u := by
    intro u n
    induction n with
    | zero => simp [hval_one]
    | succ k ih =>
      rw [pow_succ, hval_mul, ih]
      ext i; simp; ring
  have hval_inv : ∀ u : (𝓞 (L m))ˣ, val u⁻¹ = -val u := by
    intro u
    have h := hval_mul u u⁻¹
    rw [mul_inv_cancel, hval_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hval_zero_iff : ∀ u : (𝓞 (L m))ˣ, val u = 0 ↔ u ∈ NumberField.Units.torsion (L m) := by
    intro u
    constructor
    · intro h0
      obtain ⟨ζ, hζ, hu⟩ := hval_spec u
      rw [h0] at hu
      simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at hu
      exact hu ▸ hζ
    · exact hval_tors u
  -- Induced endomorphism T on Fin 2 → ℤ
  let mkUnit : (Fin 2 → ℤ) → (𝓞 (L m))ˣ := fun v => ∏ i : Fin 2, ε i ^ v i
  have hmkUnit_add : ∀ v₁ v₂, mkUnit (v₁ + v₂) = mkUnit v₁ * mkUnit v₂ := by
    intro v₁ v₂
    dsimp [mkUnit]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => zpow_add (ε i) _ _
  have hmkUnit_smul : ∀ (c : ℤ) (v : Fin 2 → ℤ), mkUnit (c • v) = (mkUnit v) ^ c := by
    intro c v
    dsimp [mkUnit]
    rw [← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun i _ => ?_
    change ε i ^ (c * v i) = (ε i ^ v i) ^ c
    rw [mul_comm, zpow_mul]
  let T : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun v => val (σ_U (mkUnit v))
      map_add' := fun v₁ v₂ => by
        rw [hmkUnit_add, map_mul, hval_mul]
      map_smul' := fun c v => by
        rw [hmkUnit_smul, map_zpow]
        have hzpow : ∀ (u : (𝓞 (L m))ˣ) (k : ℤ), val (u ^ k) = k • val u := by
          intro u k
          cases k with
          | ofNat n => simpa using hval_pow u n
          | negSucc n =>
            rw [zpow_negSucc, hval_inv, hval_pow]
            ext i
            simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Int.negSucc_eq]
            push_cast
            ring
        exact hzpow _ c }
  have hT_val : ∀ u : (𝓞 (L m))ˣ, val (σ_U u) = T (val u) := by
    intro u
    obtain ⟨ζ, hζ, hu⟩ := hval_spec u
    have hσζ : σ_U ζ ∈ NumberField.Units.torsion (L m) := by
      rcases htors ζ hζ with rfl | rfl
      · simp
      · rw [hσ_U_neg1]; exact hζ
    conv_lhs => rw [hu, map_mul, hval_mul, hval_tors _ hσζ, zero_add]
    rfl
  have hT_norm : ∀ v : Fin 2 → ℤ, v + T v + T (T v) = 0 := by
    intro v
    let u := mkUnit v
    let w := u * σ_U u * σ_U (σ_U u)
    have hw_fix : σ_U w = w := by
      dsimp [w]
      simp only [map_mul, hσ_U3]
      ac_rfl
    have hw_pm : w = 1 ∨ w = -1 := fixed_unit σ hfix w hw_fix
    have hw_tors : w ∈ NumberField.Units.torsion (L m) := by
      rcases hw_pm with h1 | hneg1
      · rw [h1]; exact Subgroup.one_mem _
      · rw [hneg1, NumberField.Units.mem_torsion]
        intro pl
        change pl (-1 : L m) = 1
        rw [← NumberField.InfinitePlace.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]
    have hval_w : val w = 0 := hval_tors w hw_tors
    dsimp [w] at hval_w
    rw [hval_mul, hval_mul, hT_val, hT_val, hT_val, hval_prod] at hval_w
    exact hval_w
  -- Show ∃ v, ¬ (3 ∣ (v - T v) 0 ∧ 3 ∣ (v - T v) 1)
  have hnot_div3 : ∃ v : Fin 2 → ℤ, ∃ i : Fin 2, ¬ ((3 : ℤ) ∣ (v - T v) i) := by
    by_contra hall
    push Not at hall
    have hdiv : ∀ v : Fin 2 → ℤ, ∃ w : Fin 2 → ℤ, v - T v = (3 : ℤ) • w := by
      intro v
      refine ⟨fun i => (v - T v) i / 3, ?_⟩
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (Int.mul_ediv_cancel' (hall v i)).symm
    let v : Fin 2 → ℤ := ![1, 0]
    obtain ⟨w, hw⟩ := hdiv v
    obtain ⟨z, hz⟩ := hdiv w
    have hTv : T v = v - (3 : ℤ) • w := by
      ext i; have := congrFun hw i; simp at this ⊢; linarith
    have hTw : T w = w - (3 : ℤ) • z := by
      ext i; have := congrFun hz i; simp at this ⊢; linarith
    have hT2v : T (T v) = v - (6 : ℤ) • w + (9 : ℤ) • z := by
      rw [hTv, map_sub, map_smul, hTv, hTw]
      ext i; simp; ring
    have h0 := congrFun (hT_norm v) 0
    rw [hT2v, hTv] at h0
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
      Matrix.cons_val_zero] at h0
    omega
  -- Reduce to Fin 2 → ZMod 3
  let red : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ZMod 3) :=
    { toFun := fun v i => (v i : ZMod 3)
      map_add' := fun u v => by ext i; simp
      map_smul' := fun c v => by ext i; simp }
  let S_mod : Submodule (ZMod 3) (Fin 2 → ZMod 3) :=
    Submodule.span (ZMod 3) (Set.range (fun v : Fin 2 → ℤ => red (v - T v)))
  have hS_ne_bot : S_mod ≠ ⊥ := by
    obtain ⟨v, i, hi⟩ := hnot_div3
    intro hbot
    have hmem : red (v - T v) ∈ S_mod := Submodule.subset_span ⟨v, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 : ((v - T v) i : ZMod 3) = 0 := congrFun hmem i
    exact hi ((ZMod.intCast_zmod_eq_zero_iff_dvd ((v - T v) i) 3).mp h0)
  obtain ⟨a₁, b₁, a₂, b₂, hne, hdiff_mod⟩ :=
    pigeonhole_mod_three S_mod hS_ne_bot (red (val u_p)) (red (val u_q))
  have hdiff_mem : red (((a₁ : ℤ) - (a₂ : ℤ)) • val u_p + ((b₁ : ℤ) - (b₂ : ℤ)) • val u_q) ∈ S_mod := by
    have heq : ((a₁.val : ZMod 3) • red (val u_p) + (b₁.val : ZMod 3) • red (val u_q)) -
        ((a₂.val : ZMod 3) • red (val u_p) + (b₂.val : ZMod 3) • red (val u_q)) =
        red (((a₁ : ℤ) - (a₂ : ℤ)) • val u_p + ((b₁ : ℤ) - (b₂ : ℤ)) • val u_q) := by
      ext i; simp [red]; ring
    rwa [← heq]
  -- Every element of `S_mod` lies in the image of `id - T` mod 3
  have hS_eq_range : ∀ y ∈ S_mod, ∃ w₀ : Fin 2 → ℤ, y = red (w₀ - T w₀) := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨v, rfl⟩
      exact ⟨v, rfl⟩
    · exact ⟨0, by ext i; simp [red]⟩
    · rintro _ _ _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
      exact ⟨v₁ + v₂, by
        ext i
        simp only [red, LinearMap.coe_mk, AddHom.coe_mk, map_add, Pi.add_apply, Pi.sub_apply,
          Int.cast_add, Int.cast_sub]
        ring⟩
    · rintro c _ _ ⟨v, rfl⟩
      refine ⟨(c.val : ℤ) • v, ?_⟩
      ext i
      simp only [red, LinearMap.coe_mk, AddHom.coe_mk, map_smul, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
  obtain ⟨w₀, hw₀⟩ := hS_eq_range _ hdiff_mem
  let target : Fin 2 → ℤ := ((a₁ : ℤ) - (a₂ : ℤ)) • val u_p + ((b₁ : ℤ) - (b₂ : ℤ)) • val u_q
  have h3dvd : ∀ i : Fin 2, ((3 : ℕ) : ℤ) ∣ (target - (w₀ - T w₀)) i := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hi := congrFun hw₀ i
    simp only [red, LinearMap.coe_mk, AddHom.coe_mk, target, Pi.sub_apply, Int.cast_sub] at hi ⊢
    rw [hi, sub_self]
  let r : Fin 2 → ℤ := fun i => (target - (w₀ - T w₀)) i / 3
  have htarget_eq : target = (w₀ - T w₀) + (3 : ℤ) • r := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r]
    have hdiv := Int.mul_ediv_cancel' (h3dvd i)
    simp only [Nat.cast_ofNat, Pi.sub_apply] at hdiv ⊢
    linarith
  -- Use 3 • r = (r - T^2 r) - T (r - T^2 r)
  have h3r : (3 : ℤ) • r = (r - T (T r)) - T (r - T (T r)) := by
    have hT3r : T (T (T r)) = r := by
      have h1 : T (T (T r)) = val (σ_U (σ_U (σ_U (mkUnit r)))) := by
        rw [hT_val, hT_val, hT_val, hval_prod]
      rw [hσ_U3, hval_prod] at h1
      exact h1
    have hnr := hT_norm r
    rw [map_sub, hT3r]
    ext i
    have hi := congrFun hnr i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  let w₁ : Fin 2 → ℤ := w₀ + (r - T (T r))
  have htarget_S : target = w₁ - T w₁ := by
    rw [htarget_eq, h3r]
    dsimp [w₁]
    rw [map_add]
    ext i; simp; ring
  let w : (𝓞 (L m))ˣ := mkUnit (-w₁)
  let ratio : (𝓞 (L m))ˣ :=
    (u_p ^ (a₁ : ℕ) * u_q ^ (b₁ : ℕ) * w) * (u_p ^ (a₂ : ℕ) * u_q ^ (b₂ : ℕ) * σ_U w)⁻¹
  have hval_ratio : val ratio = 0 := by
    dsimp [ratio]
    rw [hval_mul, hval_inv, hval_mul, hval_mul, hval_mul, hval_mul,
      hval_pow, hval_pow, hval_pow, hval_pow, hT_val]
    have hw_val : val w = -w₁ := hval_prod (-w₁)
    rw [hw_val, map_neg]
    ext i
    have hi := congrFun htarget_S i
    simp only [target, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hi ⊢
    linarith
  have hratio_pm : ratio = 1 ∨ ratio = -1 := htors ratio ((hval_zero_iff ratio).mp hval_ratio)
  let normU : (𝓞 (L m))ˣ →* (𝓞 (L m))ˣ :=
    { toFun := fun x => x * σ_U x * σ_U (σ_U x)
      map_one' := by simp
      map_mul' := fun x y => by simp only [map_mul]; ac_rfl }
  have hN_ratio : normU ratio = 1 := by
    have hNw : normU (w * (σ_U w)⁻¹) = 1 := by
      dsimp [normU]
      simp only [map_mul, map_inv, hσ_U3]
      calc
        w * (σ_U w)⁻¹ * (σ_U w * (σ_U (σ_U w))⁻¹) * (σ_U (σ_U w) * w⁻¹)
            = (w * w⁻¹) * ((σ_U w)⁻¹ * σ_U w) * ((σ_U (σ_U w))⁻¹ * σ_U (σ_U w)) := by ac_rfl
        _ = 1 := by simp
    have hratio_rearr : ratio =
        (u_p ^ (a₁ : ℕ) * u_q ^ (b₁ : ℕ)) * (u_p ^ (a₂ : ℕ) * u_q ^ (b₂ : ℕ))⁻¹ *
          (w * (σ_U w)⁻¹) := by
      dsimp [ratio]
      rw [mul_inv (u_p ^ (a₂ : ℕ) * u_q ^ (b₂ : ℕ)) (σ_U w)]
      ac_rfl
    have hNp' : normU u_p = 1 := hNp
    have hNq' : normU u_q = 1 := hNq
    rw [hratio_rearr, map_mul, map_mul, hNw, mul_one, map_inv, map_mul, map_mul,
      map_pow, map_pow, map_pow, map_pow, hNp', hNq']
    simp
  have hratio_one : ratio = 1 := by
    rcases hratio_pm with h1 | hneg1
    · exact h1
    · exfalso
      rw [hneg1] at hN_ratio
      dsimp [normU] at hN_ratio
      rw [hσ_U_neg1, hσ_U_neg1] at hN_ratio
      have h1 : (-1 : 𝓞 (L m)) = 1 := by
        have := congrArg Units.val hN_ratio
        simpa using this
      have h2 : (-1 : ℤ) = 1 := Int.cast_injective (by simpa using h1)
      omega
  refine ⟨a₁, b₁, a₂, b₂, w, hne, ?_⟩
  exact mul_inv_eq_one.mp hratio_one

end UnitCollision

section IdealCount

private theorem count_normalizedFactors_int {m : ℤ} {p : ℕ} (hp : p.Prime)
    {P : Ideal (𝓞 (L m))} (hP_max : P.IsMaximal)
    (hP_cube : P ^ 3 = Ideal.span {(p : 𝓞 (L m))})
    {n : ℤ} (hn : n ≠ 0) :
    3 ∣ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span {(n : 𝓞 (L m))})) := by
  classical
  let R := 𝓞 (L m)
  have hP_prime : P.IsPrime := hP_max.isPrime
  have hP_ne_bot : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.bot_pow (by decide : 3 ≠ 0)] at hP_cube
    have hp0 : (p : R) = 0 := Ideal.span_singleton_eq_bot.mp hP_cube.symm
    exact hp.ne_zero (Nat.cast_eq_zero.mp hp0)
  have hP_irred : Irreducible P := (Ideal.prime_of_isPrime hP_ne_bot hP_prime).irreducible
  have hP_norm : normalize P = P := normalize_eq P
  -- Write `N = p ^ k * t` with `t` not divisible by `p`
  let N : ℕ := n.natAbs
  have hN_pos : 0 < N := Int.natAbs_pos.mpr hn
  have hspan_abs : Ideal.span {(n : R)} = Ideal.span {(N : R)} := by
    rcases Int.natAbs_eq n with hpos | hneg
    · conv_lhs => rw [hpos]
      simp [N]
    · conv_lhs => rw [hneg]
      simp [N, Ideal.span_singleton_neg]
  let k : ℕ := N.factorization p
  have hpk_dvd : p ^ k ∣ N := Nat.ordProj_dvd N p
  obtain ⟨t, ht⟩ := hpk_dvd
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, mul_zero] at ht; omega
  have hp_not_dvd_t : ¬ p ∣ t := by
    intro hpt
    have h1 : p ^ (k + 1) ∣ N := by
      obtain ⟨s, rfl⟩ := hpt
      exact ⟨s, by rw [ht, pow_succ]; ring⟩
    have h2 : k + 1 ≤ N.factorization p :=
      (hp.pow_dvd_iff_le_factorization hN_pos.ne').mp h1
    omega
  have hspan_split : Ideal.span {(N : R)} = P ^ (3 * k) * Ideal.span {(t : R)} := by
    rw [ht, Nat.cast_mul, Nat.cast_pow, ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_pow, ← hP_cube, pow_mul]
  have hPk_ne_bot : P ^ (3 * k) ≠ ⊥ := pow_ne_zero _ hP_ne_bot
  have ht_ne_bot : Ideal.span {(t : R)} ≠ ⊥ := by
    intro h
    have ht0 : (t : R) = 0 := Ideal.span_singleton_eq_bot.mp h
    exact ht_pos.ne' (Nat.cast_eq_zero.mp ht0)
  rw [hspan_abs, hspan_split,
    UniqueFactorizationMonoid.normalizedFactors_mul hPk_ne_bot ht_ne_bot,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    Multiset.count_add, Multiset.count_nsmul,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hP_irred, hP_norm,
    Multiset.count_singleton_self, mul_one]
  have hcount_t : Multiset.count P
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(t : R)})) = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    have hle : Ideal.span {(t : R)} ≤ P :=
      ((Ideal.mem_normalizedFactors_iff ht_ne_bot).mp hmem).2
    have htP : (t : R) ∈ P := hle (Ideal.subset_span (Set.mem_singleton _))
    have hpP : (p : R) ∈ P := by
      have : Ideal.span {(p : R)} ≤ P := by
        rw [← hP_cube]
        exact Ideal.pow_le_self (by decide : 3 ≠ 0)
      exact this (Ideal.subset_span (Set.mem_singleton _))
    have hcop : IsCoprime (p : ℤ) (t : ℤ) :=
      Nat.Coprime.isCoprime ((hp.coprime_iff_not_dvd).mpr hp_not_dvd_t)
    obtain ⟨u, v, huv⟩ := hcop
    have h1P : (1 : R) ∈ P := by
      have h1 : (1 : R) = (u : R) * (p : R) + (v : R) * (t : R) := by
        rw [← Int.cast_natCast p, ← Int.cast_natCast t, ← Int.cast_mul, ← Int.cast_mul,
          ← Int.cast_add, huv, Int.cast_one]
      rw [h1]
      exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ htP)
    exact hP_max.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
  rw [hcount_t, add_zero]
  exact dvd_mul_right 3 k

end IdealCount

theorem main : OMA.R_arxiv_2603_18802_R1_H3_R1.H1 := by
  classical
  intro m p q hp hq hpq hpD hqD
  have hpos : 0 < classNumber (L m) := NumberField.classNumber_pos (L m)
  by_contra hnot
  have h1 : classNumber (L m) = 1 := by omega
  have : IsPrincipalIdealRing (𝓞 (L m)) := NumberField.classNumber_eq_one_iff.mp h1
  obtain ⟨σ, hσ3, hfix⟩ := shanks_aut m
  let σ_O : 𝓞 (L m) ≃+* 𝓞 (L m) := autRingOfIntegers σ
  obtain ⟨P_p, hPp_max, hPp_fix, hPp_cube⟩ := ramified_prime_cube σ hσ3 hfix hp hpD
  obtain ⟨P_q, hPq_max, hPq_fix, hPq_cube⟩ := ramified_prime_cube σ hσ3 hfix hq hqD
  have hPp_ne_Pq : P_p ≠ P_q := by
    intro heq
    have hpP : (p : 𝓞 (L m)) ∈ P_p := by
      have : Ideal.span {(p : 𝓞 (L m))} ≤ P_p := by
        rw [← hPp_cube]; exact Ideal.pow_le_self (by decide : 3 ≠ 0)
      exact this (Ideal.subset_span (Set.mem_singleton _))
    have hqP : (q : 𝓞 (L m)) ∈ P_p := by
      rw [heq]
      have : Ideal.span {(q : 𝓞 (L m))} ≤ P_q := by
        rw [← hPq_cube]; exact Ideal.pow_le_self (by decide : 3 ≠ 0)
      exact this (Ideal.subset_span (Set.mem_singleton _))
    have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
      Nat.Coprime.isCoprime ((Nat.coprime_primes hp hq).mpr hpq)
    obtain ⟨u, v, huv⟩ := hcop
    have h1P : (1 : 𝓞 (L m)) ∈ P_p := by
      have h1 : (1 : 𝓞 (L m)) = (u : 𝓞 (L m)) * (p : 𝓞 (L m)) + (v : 𝓞 (L m)) * (q : 𝓞 (L m)) := by
        rw [← Int.cast_natCast p, ← Int.cast_natCast q, ← Int.cast_mul, ← Int.cast_mul,
          ← Int.cast_add, huv, Int.cast_one]
      rw [h1]
      exact P_p.add_mem (P_p.mul_mem_left _ hpP) (P_p.mul_mem_left _ hqP)
    exact hPp_max.ne_top (Ideal.eq_top_of_isUnit_mem P_p h1P isUnit_one)
  -- Principal generators for `P_p` and `P_q`
  obtain ⟨π_p, hπ_p⟩ := Submodule.IsPrincipal.principal P_p
  obtain ⟨π_q, hπ_q⟩ := Submodule.IsPrincipal.principal P_q
  have hPp_ne_bot : P_p ≠ ⊥ := by
    intro h
    rw [h, Ideal.bot_pow (by decide : 3 ≠ 0)] at hPp_cube
    exact hp.ne_zero (Nat.cast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp hPp_cube.symm))
  have hPq_ne_bot : P_q ≠ ⊥ := by
    intro h
    rw [h, Ideal.bot_pow (by decide : 3 ≠ 0)] at hPq_cube
    exact hq.ne_zero (Nat.cast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp hPq_cube.symm))
  have hπp_ne : π_p ≠ 0 := by
    intro h0; apply hPp_ne_bot; rw [hπ_p, h0, Ideal.span_singleton_eq_bot]
  have hπq_ne : π_q ≠ 0 := by
    intro h0; apply hPq_ne_bot; rw [hπ_q, h0, Ideal.span_singleton_eq_bot]
  -- Extract units `v_p` and `v_q` giving the Galois action on the generators
  change P_p = Ideal.span {π_p} at hπ_p
  change P_q = Ideal.span {π_q} at hπ_q
  have hspan_p : Ideal.span {σ_O π_p} = Ideal.span {π_p} := by
    calc
      Ideal.span {σ_O π_p} = Ideal.span (σ_O.toRingHom '' {π_p}) := by
        rw [Set.image_singleton]; rfl
      _ = P_p.map σ_O.toRingHom := by rw [← Ideal.map_span, ← hπ_p]
      _ = Ideal.span {π_p} := hPp_fix.trans hπ_p
  have hspan_q : Ideal.span {σ_O π_q} = Ideal.span {π_q} := by
    calc
      Ideal.span {σ_O π_q} = Ideal.span (σ_O.toRingHom '' {π_q}) := by
        rw [Set.image_singleton]; rfl
      _ = P_q.map σ_O.toRingHom := by rw [← Ideal.map_span, ← hπ_q]
      _ = Ideal.span {π_q} := hPq_fix.trans hπ_q
  obtain ⟨u_p, hu_p⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_p
  obtain ⟨u_q, hu_q⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_q
  let v_p : (𝓞 (L m))ˣ := u_p⁻¹
  let v_q : (𝓞 (L m))ˣ := u_q⁻¹
  have hv_p : σ_O π_p = (v_p : 𝓞 (L m)) * π_p := by
    have h1 : σ_O π_p * (u_p : 𝓞 (L m)) = π_p := hu_p
    calc
      σ_O π_p = σ_O π_p * (u_p : 𝓞 (L m)) * (v_p : 𝓞 (L m)) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (v_p : 𝓞 (L m)) * π_p := by rw [h1, mul_comm]
  have hv_q : σ_O π_q = (v_q : 𝓞 (L m)) * π_q := by
    have h1 : σ_O π_q * (u_q : 𝓞 (L m)) = π_q := hu_q
    calc
      σ_O π_q = σ_O π_q * (u_q : 𝓞 (L m)) * (v_q : 𝓞 (L m)) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (v_q : 𝓞 (L m)) * π_q := by rw [h1, mul_comm]
  have hσ_O3 : ∀ a : 𝓞 (L m), σ_O (σ_O (σ_O a)) = a := fun a => Subtype.ext (hσ3 a.1)
  have hNp : v_p * Units.map σ_O.toMonoidHom v_p *
      Units.map σ_O.toMonoidHom (Units.map σ_O.toMonoidHom v_p) = 1 := by
    apply Units.ext
    have h3 : σ_O (σ_O (σ_O π_p)) =
        ((v_p * Units.map σ_O.toMonoidHom v_p *
          Units.map σ_O.toMonoidHom (Units.map σ_O.toMonoidHom v_p) : (𝓞 (L m))ˣ) : 𝓞 (L m)) * π_p := by
      simp only [hv_p, map_mul, Units.val_mul, Units.coe_map]
      change σ_O (σ_O (v_p : 𝓞 (L m))) * (σ_O (v_p : 𝓞 (L m)) * ((v_p : 𝓞 (L m)) * π_p)) =
        ((v_p : 𝓞 (L m)) * σ_O (v_p : 𝓞 (L m)) * σ_O (σ_O (v_p : 𝓞 (L m)))) * π_p
      ring
    rw [hσ_O3] at h3
    exact mul_right_cancel₀ hπp_ne (by simpa using h3.symm)
  have hNq : v_q * Units.map σ_O.toMonoidHom v_q *
      Units.map σ_O.toMonoidHom (Units.map σ_O.toMonoidHom v_q) = 1 := by
    apply Units.ext
    have h3 : σ_O (σ_O (σ_O π_q)) =
        ((v_q * Units.map σ_O.toMonoidHom v_q *
          Units.map σ_O.toMonoidHom (Units.map σ_O.toMonoidHom v_q) : (𝓞 (L m))ˣ) : 𝓞 (L m)) * π_q := by
      simp only [hv_q, map_mul, Units.val_mul, Units.coe_map]
      change σ_O (σ_O (v_q : 𝓞 (L m))) * (σ_O (v_q : 𝓞 (L m)) * ((v_q : 𝓞 (L m)) * π_q)) =
        ((v_q : 𝓞 (L m)) * σ_O (v_q : 𝓞 (L m)) * σ_O (σ_O (v_q : 𝓞 (L m)))) * π_q
      ring
    rw [hσ_O3] at h3
    exact mul_right_cancel₀ hπq_ne (by simpa using h3.symm)
  -- Apply `unit_collision`
  obtain ⟨a₁, b₁, a₂, b₂, w, hne, hw_eq⟩ := unit_collision σ hσ3 hfix v_p v_q hNp hNq
  -- Form the σ-invariant element z ∈ L m
  let num_O : 𝓞 (L m) := π_p ^ (a₁ : ℕ) * π_q ^ (b₁ : ℕ)
  let den_O : 𝓞 (L m) := π_p ^ (a₂ : ℕ) * π_q ^ (b₂ : ℕ) * (w : 𝓞 (L m))
  have hnum_ne : (num_O : L m) ≠ 0 := by
    have : num_O ≠ 0 := mul_ne_zero (pow_ne_zero _ hπp_ne) (pow_ne_zero _ hπq_ne)
    exact fun h => this (Subtype.ext h)
  have hden_ne : (den_O : L m) ≠ 0 := by
    have : den_O ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hπp_ne) (pow_ne_zero _ hπq_ne)) w.ne_zero
    exact fun h => this (Subtype.ext h)
  let z : L m := (num_O : L m) / (den_O : L m)
  have hz_fix : σ z = z := by
    dsimp [z]
    rw [map_div₀]
    have hσ_num : σ (num_O : L m) =
        ((v_p ^ (a₁ : ℕ) * v_q ^ (b₁ : ℕ) : (𝓞 (L m))ˣ) : 𝓞 (L m)) * (num_O : L m) := by
      change (σ_O num_O : L m) = _
      have : σ_O num_O = ((v_p ^ (a₁ : ℕ) * v_q ^ (b₁ : ℕ) : (𝓞 (L m))ˣ) : 𝓞 (L m)) * num_O := by
        dsimp [num_O]
        simp only [map_mul, map_pow, hv_p, hv_q]
        change ((v_p : 𝓞 (L m)) * π_p) ^ (a₁ : ℕ) * ((v_q : 𝓞 (L m)) * π_q) ^ (b₁ : ℕ) =
          (v_p : 𝓞 (L m)) ^ (a₁ : ℕ) * (v_q : 𝓞 (L m)) ^ (b₁ : ℕ) * (π_p ^ (a₁ : ℕ) * π_q ^ (b₁ : ℕ))
        ring
      rw [this]
      rfl
    have hσ_den : σ (den_O : L m) =
        ((v_p ^ (a₂ : ℕ) * v_q ^ (b₂ : ℕ) * Units.map σ_O.toMonoidHom w : (𝓞 (L m))ˣ) : 𝓞 (L m)) *
          ((π_p ^ (a₂ : ℕ) * π_q ^ (b₂ : ℕ) : 𝓞 (L m)) : L m) := by
      change (σ_O den_O : L m) = _
      have : σ_O den_O =
          ((v_p ^ (a₂ : ℕ) * v_q ^ (b₂ : ℕ) * Units.map σ_O.toMonoidHom w : (𝓞 (L m))ˣ) : 𝓞 (L m)) *
            (π_p ^ (a₂ : ℕ) * π_q ^ (b₂ : ℕ)) := by
        dsimp [den_O]
        simp only [map_mul, map_pow, hv_p, hv_q]
        change (((v_p : 𝓞 (L m)) * π_p) ^ (a₂ : ℕ) * ((v_q : 𝓞 (L m)) * π_q) ^ (b₂ : ℕ)) *
            σ_O (w : 𝓞 (L m)) =
          (v_p : 𝓞 (L m)) ^ (a₂ : ℕ) * (v_q : 𝓞 (L m)) ^ (b₂ : ℕ) * σ_O (w : 𝓞 (L m)) *
            (π_p ^ (a₂ : ℕ) * π_q ^ (b₂ : ℕ))
        ring
      rw [this]
      rfl
    rw [hσ_num, hσ_den, ← hw_eq]
    have hden_rw :
        ((v_p ^ (a₁ : ℕ) * v_q ^ (b₁ : ℕ) * w : (𝓞 (L m))ˣ) : 𝓞 (L m)) *
          ((π_p ^ (a₂ : ℕ) * π_q ^ (b₂ : ℕ) : 𝓞 (L m)) : L m) =
        ((v_p ^ (a₁ : ℕ) * v_q ^ (b₁ : ℕ) : (𝓞 (L m))ˣ) : 𝓞 (L m)) * (den_O : L m) := by
      dsimp [den_O]
      push_cast
      ring
    rw [hden_rw]
    have hunit_ne : (((v_p ^ (a₁ : ℕ) * v_q ^ (b₁ : ℕ) : (𝓞 (L m))ˣ) : 𝓞 (L m)) : L m) ≠ 0 := by
      intro h
      exact (v_p ^ (a₁ : ℕ) * v_q ^ (b₁ : ℕ)).ne_zero (Subtype.ext h)
    exact mul_div_mul_left _ _ hunit_ne
  obtain ⟨r, hr⟩ := hfix z hz_fix
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hr
    exact div_ne_zero hnum_ne hden_ne hr
  have hr_num_ne : r.num ≠ 0 := Rat.num_ne_zero.mpr hr_ne
  have hr_den_ne : (r.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  -- Clear denominators in 𝓞 (L m)
  have hO_eq : ((r.den : ℤ) : 𝓞 (L m)) * num_O = (r.num : 𝓞 (L m)) * den_O := by
    apply Subtype.ext
    have hr_rat : (r : ℚ) = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    have hL : (num_O : L m) / (den_O : L m) = ((r.num : L m) / (r.den : L m)) := by
      change z = _
      conv_lhs => rw [hr, hr_rat, map_div₀, map_intCast, map_natCast]
    have hdenQ : (r.den : L m) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hcross : (r.den : L m) * (num_O : L m) = (r.num : L m) * (den_O : L m) := by
      field_simp [hden_ne, hdenQ] at hL
      rw [mul_comm (r.den : L m), mul_comm (r.num : L m)]
      exact hL
    change (((((r.den : ℤ) : 𝓞 (L m)) * num_O : 𝓞 (L m)) : L m)) =
      (((r.num : 𝓞 (L m)) * den_O : 𝓞 (L m)) : L m)
    push_cast
    exact hcross
  -- Take Ideal.span on both sides
  have hI_eq :
      Ideal.span {((r.den : ℤ) : 𝓞 (L m))} * P_p ^ (a₁ : ℕ) * P_q ^ (b₁ : ℕ) =
      Ideal.span {(r.num : 𝓞 (L m))} * P_p ^ (a₂ : ℕ) * P_q ^ (b₂ : ℕ) := by
    have h1 : Ideal.span {((r.den : ℤ) : 𝓞 (L m)) * num_O} =
        Ideal.span {(r.num : 𝓞 (L m)) * den_O} :=
      congrArg (fun x => Ideal.span {x}) hO_eq
    have hw_top : Ideal.span {(w : 𝓞 (L m))} = ⊤ :=
      Ideal.span_singleton_eq_top.mpr w.isUnit
    dsimp [num_O, den_O] at h1
    simp only [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
      ← hπ_p, ← hπ_q, hw_top, Ideal.mul_top] at h1
    simpa only [mul_assoc] using h1
  -- Compare multiplicities of `P_p` and `P_q` modulo 3
  have hcount_eq : ∀ (P Q : Ideal (𝓞 (L m))) (c₁ d₁ c₂ d₂ : ℕ),
      P.IsMaximal → Q.IsMaximal → P ≠ Q → P ≠ ⊥ → Q ≠ ⊥ →
      Ideal.span {((r.den : ℤ) : 𝓞 (L m))} * P ^ c₁ * Q ^ d₁ =
        Ideal.span {(r.num : 𝓞 (L m))} * P ^ c₂ * Q ^ d₂ →
      3 ∣ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors
            (Ideal.span {((r.den : ℤ) : 𝓞 (L m))})) →
      3 ∣ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors
            (Ideal.span {(r.num : 𝓞 (L m))})) →
      c₁ < 3 → c₂ < 3 → c₁ = c₂ := by
    intro P Q c₁ d₁ c₂ d₂ hP_max hQ_max hPQ hP_bot hQ_bot hEq h3den h3num hc₁ hc₂
    have hP_irred : Irreducible P := (Ideal.prime_of_isPrime hP_bot hP_max.isPrime).irreducible
    have hQ_irred : Irreducible Q := (Ideal.prime_of_isPrime hQ_bot hQ_max.isPrime).irreducible
    have hP_norm : normalize P = P := normalize_eq P
    have hQ_norm : normalize Q = Q := normalize_eq Q
    have hden_bot : Ideal.span {((r.den : ℤ) : 𝓞 (L m))} ≠ ⊥ := by
      intro h; exact hr_den_ne (Int.cast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp h))
    have hnum_bot : Ideal.span {(r.num : 𝓞 (L m))} ≠ ⊥ := by
      intro h; exact hr_num_ne (Int.cast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp h))
    have hnf := congrArg (fun J => Multiset.count P
      (UniqueFactorizationMonoid.normalizedFactors J)) hEq
    rw [UniqueFactorizationMonoid.normalizedFactors_mul
          (mul_ne_zero hden_bot (pow_ne_zero _ hP_bot)) (pow_ne_zero _ hQ_bot),
        UniqueFactorizationMonoid.normalizedFactors_mul hden_bot (pow_ne_zero _ hP_bot),
        UniqueFactorizationMonoid.normalizedFactors_mul
          (mul_ne_zero hnum_bot (pow_ne_zero _ hP_bot)) (pow_ne_zero _ hQ_bot),
        UniqueFactorizationMonoid.normalizedFactors_mul hnum_bot (pow_ne_zero _ hP_bot),
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hP_irred, hP_norm,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hQ_irred, hQ_norm] at hnf
    simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self,
      Multiset.count_singleton, if_neg hPQ, mul_one, mul_zero, add_zero] at hnf
    obtain ⟨k₁, hk₁⟩ := h3den
    obtain ⟨k₂, hk₂⟩ := h3num
    rw [hk₁, hk₂] at hnf
    omega
  have ha_eq : (a₁ : ℕ) = (a₂ : ℕ) :=
    hcount_eq P_p P_q a₁ b₁ a₂ b₂ hPp_max hPq_max hPp_ne_Pq hPp_ne_bot hPq_ne_bot hI_eq
      (count_normalizedFactors_int hp hPp_max hPp_cube hr_den_ne)
      (count_normalizedFactors_int hp hPp_max hPp_cube hr_num_ne) a₁.2 a₂.2
  have hI_eq_swap :
      Ideal.span {((r.den : ℤ) : 𝓞 (L m))} * P_q ^ (b₁ : ℕ) * P_p ^ (a₁ : ℕ) =
      Ideal.span {(r.num : 𝓞 (L m))} * P_q ^ (b₂ : ℕ) * P_p ^ (a₂ : ℕ) := by
    calc
      Ideal.span {((r.den : ℤ) : 𝓞 (L m))} * P_q ^ (b₁ : ℕ) * P_p ^ (a₁ : ℕ)
          = Ideal.span {((r.den : ℤ) : 𝓞 (L m))} * P_p ^ (a₁ : ℕ) * P_q ^ (b₁ : ℕ) := by ring
      _ = Ideal.span {(r.num : 𝓞 (L m))} * P_p ^ (a₂ : ℕ) * P_q ^ (b₂ : ℕ) := hI_eq
      _ = Ideal.span {(r.num : 𝓞 (L m))} * P_q ^ (b₂ : ℕ) * P_p ^ (a₂ : ℕ) := by ring
  have hb_eq : (b₁ : ℕ) = (b₂ : ℕ) :=
    hcount_eq P_q P_p b₁ a₁ b₂ a₂ hPq_max hPp_max hPp_ne_Pq.symm hPq_ne_bot hPp_ne_bot hI_eq_swap
      (count_normalizedFactors_int hq hPq_max hPq_cube hr_den_ne)
      (count_normalizedFactors_int hq hPq_max hPq_cube hr_num_ne) b₁.2 b₂.2
  exact hne (Prod.ext (Fin.ext ha_eq) (Fin.ext hb_eq))

end OMA.P_arxiv_2603_18802_R1_H3_R1_H1

theorem OMA.solution : OMA.R_arxiv_2603_18802_R1_H3_R1.H1 :=
  OMA.P_arxiv_2603_18802_R1_H3_R1_H1.main
