import OMAStatements.S_mo_401658
import Mathlib

namespace OMA.Mo401658Proof

open OMA.S_mo_401658

section MapCoeffs

variable {G : Type} [Group G]

/-- Ring homomorphism on `MonoidAlgebra` induced by a ring homomorphism on coefficients. -/
noncomputable def mapCoeffs {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    MonoidAlgebra R G →+* MonoidAlgebra S G :=
  MonoidAlgebra.mapRingHom G f

lemma mapCoeffs_single {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (g : G) (r : R) :
    mapCoeffs f (MonoidAlgebra.single g r) = MonoidAlgebra.single g (f r) := by
  simp [mapCoeffs]

lemma mapCoeffs_coeff {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (x : MonoidAlgebra R G) (g : G) :
    (mapCoeffs f x).coeff g = f (x.coeff g) := by
  simp [mapCoeffs]

lemma mapCoeffs_injective {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S}
    (hf : Function.Injective f) :
    Function.Injective (mapCoeffs (G := G) f) := by
  intro x y hxy
  ext g
  apply hf
  have := congr_arg (fun z : MonoidAlgebra S G => z.coeff g) hxy
  simpa [mapCoeffs_coeff] using this

lemma mapCoeffs_comp {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    (g : S →+* T) (f : R →+* S) (x : MonoidAlgebra R G) :
    mapCoeffs (g.comp f) x = mapCoeffs g (mapCoeffs f x) := by
  ext a
  simp [mapCoeffs_coeff]

lemma mapCoeffs_smul {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (r : R) (x : MonoidAlgebra R G) :
    mapCoeffs f (r • x) = f r • mapCoeffs f x := by
  ext a
  simp [mapCoeffs_coeff]

lemma mapCoeffs_aeval_rat {R S : Type*} [Field R] [Field S] [CharZero R] [CharZero S]
    (f : R →+* S) (x : MonoidAlgebra R G) (p : Polynomial ℚ) :
    mapCoeffs f (Polynomial.aeval x p) = Polynomial.aeval (mapCoeffs f x) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  apply RingHom.ext
  intro q
  have h1 : algebraMap ℚ (MonoidAlgebra R G) q = MonoidAlgebra.single (1 : G) (q : R) := by
    simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def]
  have h2 : algebraMap ℚ (MonoidAlgebra S G) q = MonoidAlgebra.single (1 : G) (q : S) := by
    simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def]
  change mapCoeffs f (algebraMap ℚ (MonoidAlgebra R G) q) = algebraMap ℚ (MonoidAlgebra S G) q
  rw [h1, h2, mapCoeffs_single, map_ratCast]

end MapCoeffs

section CharIdempotents

variable {G : Type} [Group G]

/-- Character idempotent associated to a 1-dimensional character of a finite subgroup. -/
noncomputable def charIdempotent {K : Type} [Field K] (H : Subgroup G) [Fintype H]
    (χ : H →* Kˣ) : MonoidAlgebra K G :=
  ((Fintype.card H : K)⁻¹) •
    ∑ h : H, ((χ h⁻¹ : Kˣ) : K) • MonoidAlgebra.single (h : G) (1 : K)

lemma charIdempotent_coeff {K : Type} [Field K] (H : Subgroup G) [Fintype H]
    [DecidablePred (· ∈ H)] (χ : H →* Kˣ) (g : G) :
    (charIdempotent H χ).coeff g =
      if hg : g ∈ H then (Fintype.card H : K)⁻¹ * ((χ ⟨g, hg⟩⁻¹ : Kˣ) : K) else 0 := by
  classical
  have hsum : (∑ h : H, ((χ h⁻¹ : Kˣ) : K) • MonoidAlgebra.single (h : G) (1 : K)).coeff g =
      ∑ h : H, ((χ h⁻¹ : Kˣ) : K) * (if (h : G) = g then (1 : K) else 0) := by
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [charIdempotent, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, hsum]
  by_cases hg : g ∈ H
  · rw [dif_pos hg, Finset.sum_eq_single (⟨g, hg⟩ : H)]
    · simp
    · intro b _ hb
      have hne : (b : G) ≠ g := fun h => hb (Subtype.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hg]
    have hzero : ∀ b : H, ((χ b⁻¹ : Kˣ) : K) * (if (b : G) = g then (1 : K) else 0) = 0 := by
      intro b
      have hne : (b : G) ≠ g := fun h => hg (h ▸ b.2)
      simp [hne]
    rw [Finset.sum_eq_zero (fun b _ => hzero b), mul_zero]

lemma charIdempotent_mem_subgroupSubalgebra {K : Type} [Field K] (H : Subgroup G) [Fintype H]
    (χ : H →* Kˣ) :
    charIdempotent H χ ∈ subgroupSubalgebra K H := by
  classical
  rw [charIdempotent]
  apply Subalgebra.smul_mem
  apply Subalgebra.sum_mem
  intro h _
  apply Subalgebra.smul_mem
  refine ⟨MonoidAlgebra.single h (1 : K), trivial, ?_⟩
  simp [MonoidAlgebra.mapDomainAlgHom]

lemma single_mul_charIdempotent {K : Type} [Field K] (H : Subgroup G) [Fintype H]
    (χ : H →* Kˣ) (b : H) :
    MonoidAlgebra.single (b : G) (1 : K) * charIdempotent H χ =
      ((χ b : Kˣ) : K) • charIdempotent H χ := by
  classical
  simp only [charIdempotent, mul_smul_comm, Finset.mul_sum]
  rw [smul_comm ((χ b : Kˣ) : K) ((Fintype.card H : K)⁻¹)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ (fun h => ?_)
  simp only [Equiv.coe_mulLeft, MonoidAlgebra.single_mul_single, one_mul,
    smul_smul, Subgroup.coe_mul]
  congr 1
  have : ((χ (b * h)⁻¹ : Kˣ) : K) = ((χ h⁻¹ : Kˣ) : K) * ((χ b⁻¹ : Kˣ) : K) := by
    rw [mul_inv_rev, map_mul, Units.val_mul]
  rw [this, mul_comm ((χ h⁻¹ : Kˣ) : K), ← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel,
    map_one, Units.val_one, one_mul]

lemma mem_subgroupSubalgebra_mul_charIdempotent {K : Type} [Field K] (H : Subgroup G) [Fintype H]
    (χ : H →* Kˣ) {y : MonoidAlgebra K G} (hy : y ∈ subgroupSubalgebra K H) :
    ∃ c : K, y * charIdempotent H χ = c • charIdempotent H χ := by
  rcases hy with ⟨z, -, rfl⟩
  let φ : MonoidAlgebra K H →ₐ[K] MonoidAlgebra K G := MonoidAlgebra.mapDomainAlgHom K K H.subtype
  change ∃ c : K, φ z * charIdempotent H χ = c • charIdempotent H χ
  induction z using MonoidAlgebra.induction_on with
  | of h =>
    refine ⟨((χ h : Kˣ) : K), ?_⟩
    simpa [φ, MonoidAlgebra.mapDomainAlgHom, MonoidAlgebra.of_apply] using
      single_mul_charIdempotent H χ h
  | add u v hu hv =>
    rcases hu with ⟨c₁, hc₁⟩
    rcases hv with ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, ?_⟩
    rw [map_add, add_mul, hc₁, hc₂, add_smul]
  | smul r u hu =>
    rcases hu with ⟨c, hc⟩
    refine ⟨r * c, ?_⟩
    rw [map_smul, smul_mul_assoc, hc, smul_smul]

lemma charIdempotent_mul_self {K : Type} [Field K] [CharZero K] (H : Subgroup G) [Fintype H]
    (χ : H →* Kˣ) :
    charIdempotent H χ * charIdempotent H χ = charIdempotent H χ := by
  classical
  conv_lhs => arg 1; rw [charIdempotent]
  rw [smul_mul_assoc, Finset.sum_mul]
  have hterm : ∀ h : H,
      (((χ h⁻¹ : Kˣ) : K) • MonoidAlgebra.single (h : G) (1 : K)) * charIdempotent H χ =
        charIdempotent H χ := by
    intro h
    rw [smul_mul_assoc, single_mul_charIdempotent, smul_smul, ← Units.val_mul, ← map_mul,
      inv_mul_cancel, map_one, Units.val_one, one_smul]
  have hsum : (∑ h : H, (((χ h⁻¹ : Kˣ) : K) • MonoidAlgebra.single (h : G) (1 : K)) *
      charIdempotent H χ) = ∑ _h : H, charIdempotent H χ :=
    Finset.sum_congr rfl (fun h _ => hterm h)
  rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul]
  have hcard : (Fintype.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hcard, one_smul]

lemma charIdempotent_ne_zero {K : Type} [Field K] [CharZero K] (H : Subgroup G) [Fintype H]
    (χ : H →* Kˣ) :
    charIdempotent H χ ≠ 0 := by
  classical
  intro h0
  have h1 := congr_arg (fun z : MonoidAlgebra K G => z.coeff 1) h0
  rw [charIdempotent_coeff, dif_pos H.one_mem] at h1
  have hcard : (Fintype.card H : K)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hone : (⟨(1 : G), H.one_mem⟩ : H) = 1 := rfl
  rw [hone, inv_one, map_one, Units.val_one, mul_one] at h1
  exact hcard h1

lemma charIdempotent_mem_primitiveIdempotents {K : Type} [Field K] [CharZero K]
    (H : Subgroup G) [Fintype H] (χ : H →* Kˣ) :
    charIdempotent H χ ∈ primitiveIdempotents K H := by
  refine ⟨⟨charIdempotent H χ, charIdempotent_mem_subgroupSubalgebra H χ⟩, ?_, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    exact charIdempotent_ne_zero H χ (congr_arg Subtype.val h0)
  · exact Subtype.ext (charIdempotent_mul_self H χ)
  · intro e₁ e₂ he₁ _ h12 _ hsum
    have hmul : (e₁ : MonoidAlgebra K G) * charIdempotent H χ = (e₁ : MonoidAlgebra K G) := by
      have h1 : e₁ * (e₁ + e₂) = e₁ := by rw [mul_add, he₁, h12, add_zero]
      have h2 := congr_arg Subtype.val h1
      have h3 := congr_arg Subtype.val hsum
      simpa [← h3] using h2
    rcases mem_subgroupSubalgebra_mul_charIdempotent H χ e₁.2 with ⟨c, hc⟩
    have he1_eq : (e₁ : MonoidAlgebra K G) = c • charIdempotent H χ := hmul.symm.trans hc
    have hc2 : (c * c) • charIdempotent H χ = c • charIdempotent H χ := by
      calc (c * c) • charIdempotent H χ
          = (c • charIdempotent H χ) * (c • charIdempotent H χ) := by
              rw [smul_mul_smul_comm, charIdempotent_mul_self]
        _ = (e₁ : MonoidAlgebra K G) * (e₁ : MonoidAlgebra K G) := by rw [← he1_eq]
        _ = (e₁ : MonoidAlgebra K G) := congr_arg Subtype.val he₁
        _ = c • charIdempotent H χ := he1_eq
    have hc_sub : (c * c - c) • charIdempotent H χ = 0 := by
      rw [sub_smul, hc2, sub_self]
    rcases smul_eq_zero.mp hc_sub with hcc | hzero
    · have hfac : c * (c - 1) = 0 := by linear_combination hcc
      rcases mul_eq_zero.mp hfac with rfl | hc1
      · left
        exact Subtype.ext (by simpa using he1_eq)
      · right
        have hc1' : c = 1 := sub_eq_zero.mp hc1
        have he1_full : (e₁ : MonoidAlgebra K G) = charIdempotent H χ := by
          simpa [hc1'] using he1_eq
        have hsum_val : charIdempotent H χ = (e₁ : MonoidAlgebra K G) + (e₂ : MonoidAlgebra K G) :=
          congr_arg Subtype.val hsum
        exact Subtype.ext (by
          rw [he1_full] at hsum_val
          exact add_eq_left.mp hsum_val.symm)
    · exact absurd hzero (charIdempotent_ne_zero H χ)

lemma mapCoeffs_charIdempotent {K : Type} [Field K] (σ : K →+* ℂ) (H : Subgroup G) [Fintype H]
    (χ : H →* Kˣ) :
    mapCoeffs σ (charIdempotent H χ) =
      charIdempotent H ((Units.map σ.toMonoidHom).comp χ) := by
  simp only [charIdempotent, mapCoeffs_smul, map_inv₀, map_natCast, map_sum, mapCoeffs_single,
    map_one, MonoidHom.comp_apply, Units.coe_map]
  rfl

/-- Pull a complex character back along an embedding `σ : K →+* ℂ` when all its values lie in the
range of `σ`. -/
noncomputable def pullbackChar {K : Type} [Field K] (σ : K →+* ℂ) (H : Subgroup G)
    (χ : H →* ℂˣ) (hχ : ∀ a : H, (χ a : ℂ) ∈ Set.range σ) : H →* Kˣ :=
  let f : H → K := fun a => Classical.choose (hχ a)
  have hf : ∀ a : H, σ (f a) = (χ a : ℂ) := fun a => Classical.choose_spec (hχ a)
  have hf_ne : ∀ a : H, f a ≠ 0 := fun a h0 => by
    have := hf a
    rw [h0, map_zero] at this
    exact (χ a).ne_zero this.symm
  { toFun := fun a => Units.mk0 (f a) (hf_ne a)
    map_one' := Units.ext <| σ.injective <| by
      simp only [Units.val_mk0, Units.val_one, map_one, hf]
    map_mul' := fun a b => Units.ext <| σ.injective <| by
      simp only [Units.val_mul, Units.val_mk0, map_mul, hf] }

lemma pullbackChar_spec {K : Type} [Field K] (σ : K →+* ℂ) (H : Subgroup G)
    (χ : H →* ℂˣ) (hχ : ∀ a : H, (χ a : ℂ) ∈ Set.range σ) :
    (Units.map σ.toMonoidHom).comp (pullbackChar σ H χ hχ) = χ := by
  ext a
  exact Classical.choose_spec (hχ a)

end CharIdempotents

section SpectralAlgebra

variable {G : Type} [Group G]

lemma exists_eigenvector_of_prod_mul_eq_zero {Ω : Type*} [Field Ω]
    (x : MonoidAlgebra Ω G) (m : Multiset Ω) :
    ∀ y : MonoidAlgebra Ω G, y ≠ 0 →
      Polynomial.aeval x ((m.map (fun μ => Polynomial.X - Polynomial.C μ)).prod) * y = 0 →
      ∃ μ ∈ m, ∃ v : MonoidAlgebra Ω G, v ≠ 0 ∧ x * v = μ • v := by
  induction m using Multiset.induction_on with
  | empty =>
    intro y hy hmul
    simp at hmul
    exact absurd hmul hy
  | cons μ m' ih =>
    intro y hy hmul
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C] at hmul
    set w : MonoidAlgebra Ω G :=
      Polynomial.aeval x ((m'.map (fun μ => Polynomial.X - Polynomial.C μ)).prod) * y
    by_cases hw : w = 0
    · rcases ih y hy hw with ⟨μ', hμ', v, hv, heig⟩
      exact ⟨μ', Multiset.mem_cons_of_mem hμ', v, hv, heig⟩
    · refine ⟨μ, Multiset.mem_cons_self μ m', w, hw, ?_⟩
      have hmul' : (x - algebraMap Ω (MonoidAlgebra Ω G) μ) * w = 0 := by
        simpa [w, mul_assoc] using hmul
      rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sub_eq_zero] at hmul'
      exact hmul'

lemma exists_embedding_eigenvalue {K : Type} [Field K] [NumberField K]
    (x : MonoidAlgebra K G) (hx : IsIntegral ℚ x) (lam : ℂ)
    (hlam : Polynomial.aeval lam (minpoly ℚ x) = 0) :
    ∃ (σ : K →+* ℂ) (v : MonoidAlgebra ℂ G), v ≠ 0 ∧ mapCoeffs σ x * v = lam • v := by
  have hlam_int : IsIntegral ℚ lam := ⟨minpoly ℚ x, minpoly.monic hx, hlam⟩
  set r : Polynomial ℚ := minpoly ℚ lam
  have hr_monic : r.Monic := minpoly.monic hlam_int
  have hr_irr : Irreducible r := minpoly.irreducible hlam_int
  have hr_dvd : r ∣ minpoly ℚ x := minpoly.dvd ℚ lam hlam
  rcases hr_dvd with ⟨s, hs⟩
  have hq_ne : minpoly ℚ x ≠ 0 := minpoly.ne_zero hx
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, mul_zero] at hs
    exact hq_ne hs
  have hr_deg_pos : 0 < r.natDegree := minpoly.natDegree_pos hlam_int
  have hs_deg : s.natDegree < (minpoly ℚ x).natDegree := by
    rw [hs, Polynomial.natDegree_mul hr_monic.ne_zero hs_ne]
    omega
  set y : MonoidAlgebra K G := Polynomial.aeval x s
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hdvd : minpoly ℚ x ∣ s := minpoly.dvd ℚ x hy0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hs_ne
    omega
  have hry : Polynomial.aeval x r * y = 0 := by
    change Polynomial.aeval x r * Polynomial.aeval x s = 0
    rw [← map_mul, ← hs, minpoly.aeval]
  let Ω := AlgebraicClosure K
  let i : K →+* Ω := algebraMap K Ω
  have hi_inj : Function.Injective i := i.injective
  let xΩ : MonoidAlgebra Ω G := mapCoeffs i x
  let yΩ : MonoidAlgebra Ω G := mapCoeffs i y
  have hyΩ_ne : yΩ ≠ 0 := fun h0 => hy_ne (mapCoeffs_injective hi_inj (by simpa [yΩ] using h0))
  have hryΩ : Polynomial.aeval xΩ r * yΩ = 0 := by
    have := congr_arg (mapCoeffs (G := G) i) hry
    simpa [xΩ, yΩ, mapCoeffs_aeval_rat] using this
  let rΩ : Polynomial Ω := r.map (algebraMap ℚ Ω)
  have hrΩ_monic : rΩ.Monic := hr_monic.map (algebraMap ℚ Ω)
  have hrΩ_splits : rΩ.Splits := IsAlgClosed.splits rΩ
  have hrΩ_prod : rΩ = (rΩ.roots.map (fun μ => Polynomial.X - Polynomial.C μ)).prod := by
    have h := hrΩ_splits.eq_prod_roots
    rw [hrΩ_monic.leadingCoeff, map_one, one_mul] at h
    exact h
  have hryΩ_prod :
      Polynomial.aeval xΩ ((rΩ.roots.map (fun μ => Polynomial.X - Polynomial.C μ)).prod) * yΩ = 0 := by
    rw [← hrΩ_prod]
    have haeval : Polynomial.aeval xΩ rΩ = Polynomial.aeval xΩ r := by
      simp [rΩ, Polynomial.aeval_map_algebraMap]
    rw [haeval]
    exact hryΩ
  rcases exists_eigenvector_of_prod_mul_eq_zero xΩ rΩ.roots yΩ hyΩ_ne hryΩ_prod with
    ⟨μ, hμ_mem, vΩ, hvΩ_ne, heigΩ⟩
  have hμ_root : Polynomial.aeval μ r = 0 := by
    have h1 : rΩ.IsRoot μ := Polynomial.isRoot_of_mem_roots hμ_mem
    simpa [rΩ, Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using h1
  have hμ_int : IsIntegral ℚ μ := ⟨r, hr_monic, hμ_root⟩
  have hmin_μ : minpoly ℚ μ = r :=
    (minpoly.eq_of_irreducible_of_monic hr_irr hμ_root hr_monic).symm
  let F : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ ({μ} : Set Ω)
  let pb : PowerBasis ℚ F := IntermediateField.adjoin.powerBasis hμ_int
  have hpb_val : (pb.gen : Ω) = μ := by
    rw [IntermediateField.adjoin.powerBasis_gen hμ_int]
    rfl
  have hpb_root : Polynomial.aeval lam (minpoly ℚ pb.gen) = 0 := by
    have hgen : minpoly ℚ pb.gen = minpoly ℚ μ := by
      have h1 : minpoly ℚ (algebraMap F Ω pb.gen) = minpoly ℚ pb.gen :=
        minpoly.algebraMap_eq (algebraMap F Ω).injective pb.gen
      simpa [hpb_val] using h1.symm
    rw [hgen, hmin_μ]
    exact minpoly.aeval ℚ lam
  let φ₀ : F →ₐ[ℚ] ℂ := pb.lift lam hpb_root
  let _ : Algebra F ℂ := φ₀.toRingHom.toAlgebra
  have _ : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have _ : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ_alg : Ω →ₐ[F] ℂ := IsAlgClosed.lift
  let φ : Ω →+* ℂ := φ_alg.toRingHom
  have hφ_μ : φ μ = lam := by
    have h1 : φ (algebraMap F Ω pb.gen) = algebraMap F ℂ pb.gen := φ_alg.commutes pb.gen
    have h2 : algebraMap F ℂ pb.gen = φ₀ pb.gen := rfl
    have h3 : φ₀ pb.gen = lam := pb.lift_gen lam hpb_root
    simpa [hpb_val, h2, h3] using h1
  refine ⟨φ.comp i, mapCoeffs φ vΩ, ?_, ?_⟩
  · intro h0
    exact hvΩ_ne (mapCoeffs_injective φ.injective (by simpa using h0))
  · have := congr_arg (mapCoeffs (G := G) φ) heigΩ
    rw [map_mul, ← mapCoeffs_comp, mapCoeffs_smul, hφ_μ] at this
    exact this

end SpectralAlgebra

section InnerProductBasic

variable {G : Type} [Fintype G]

/-- Standard Hermitian inner product on the complex group algebra `ℂ[G]`. -/
noncomputable def cip (u w : MonoidAlgebra ℂ G) : ℂ :=
  ∑ g : G, starRingEnd ℂ (u.coeff g) * w.coeff g

lemma cip_self_eq_sum_normSq (u : MonoidAlgebra ℂ G) :
    cip u u = ∑ g : G, (Complex.normSq (u.coeff g) : ℂ) := by
  simp only [cip]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [mul_comm, Complex.mul_conj]

lemma cip_self_eq_zero_iff (u : MonoidAlgebra ℂ G) :
    cip u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [cip_self_eq_sum_normSq, ← Complex.ofReal_sum] at h
    have hreal : ∑ g : G, Complex.normSq (u.coeff g) = 0 := Complex.ofReal_eq_zero.mp h
    have hzero :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => Complex.normSq_nonneg (u.coeff g))).mp hreal
    ext g
    exact Complex.normSq_eq_zero.mp (hzero g (Finset.mem_univ g))
  · rintro rfl
    simp [cip]

lemma cip_smul_right (c : ℂ) (u w : MonoidAlgebra ℂ G) :
    cip u (c • w) = c * cip u w := by
  simp only [cip, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  ring

lemma cip_sub_left (u₁ u₂ w : MonoidAlgebra ℂ G) :
    cip (u₁ - u₂) w = cip u₁ w - cip u₂ w := by
  simp only [cip, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, map_sub, sub_mul,
    Finset.sum_sub_distrib]

lemma cip_sub_right (u w₁ w₂ : MonoidAlgebra ℂ G) :
    cip u (w₁ - w₂) = cip u w₁ - cip u w₂ := by
  simp only [cip, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma cip_add_right (u w₁ w₂ : MonoidAlgebra ℂ G) :
    cip u (w₁ + w₂) = cip u w₁ + cip u w₂ := by
  simp only [cip, MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

lemma cip_sum_right {ι : Type*} (s : Finset ι) (u : MonoidAlgebra ℂ G)
    (w : ι → MonoidAlgebra ℂ G) :
    cip u (∑ i ∈ s, w i) = ∑ i ∈ s, cip u (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cip]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, cip_add_right, ih, Finset.sum_insert ha]

lemma cip_add_left (u₁ u₂ w : MonoidAlgebra ℂ G) :
    cip (u₁ + u₂) w = cip u₁ w + cip u₂ w := by
  simp only [cip, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]

lemma cip_sum_left {ι : Type*} (s : Finset ι) (u : ι → MonoidAlgebra ℂ G)
    (w : MonoidAlgebra ℂ G) :
    cip (∑ i ∈ s, u i) w = ∑ i ∈ s, cip (u i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cip]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, cip_add_left, ih, Finset.sum_insert ha]

lemma cip_smul_left (c : ℂ) (u w : MonoidAlgebra ℂ G) :
    cip (c • u) w = starRingEnd ℂ c * cip u w := by
  simp only [cip, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  ring

end InnerProductBasic

section InnerProduct

variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
lemma single_mul_coeff {R : Type*} [CommSemiring R] (a : G) (w : MonoidAlgebra R G) (g : G) :
    (MonoidAlgebra.single a (1 : R) * w).coeff g = w.coeff (a⁻¹ * g) := by
  classical
  induction w using MonoidAlgebra.induction_on with
  | of b =>
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have : a * b = g ↔ b = a⁻¹ * g := ⟨fun h => by rw [← h, inv_mul_cancel_left],
      fun h => by rw [h, mul_inv_cancel_left]⟩
    simp [this]
  | add x y hx hy =>
    simp [mul_add, hx, hy]
  | smul r x hx =>
    rw [mul_smul_comm, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, hx]

lemma cip_single_mul_right (a : G) (u w : MonoidAlgebra ℂ G) :
    cip u (MonoidAlgebra.single a (1 : ℂ) * w) =
      cip (MonoidAlgebra.single a⁻¹ (1 : ℂ) * u) w := by
  simp only [cip, single_mul_coeff, inv_inv]
  refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ (fun g => ?_)
  simp [Equiv.coe_mulLeft]

omit [Fintype G] in
lemma star_char_eq_inv {H : Subgroup G} [Fintype H] (χ : H →* ℂˣ) (h : H) :
    starRingEnd ℂ ((χ h : ℂˣ) : ℂ) = ((χ h⁻¹ : ℂˣ) : ℂ) := by
  have hpow : ((χ h : ℂˣ) : ℂ) ^ Fintype.card H = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  have hnorm_pow : ‖((χ h : ℂˣ) : ℂ)‖ ^ Fintype.card H = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnorm : ‖((χ h : ℂˣ) : ℂ)‖ = 1 := by
    have hpos : 0 ≤ ‖((χ h : ℂˣ) : ℂ)‖ := norm_nonneg _
    have hcard_pos : 0 < Fintype.card H := Fintype.card_pos
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖((χ h : ℂˣ) : ℂ)‖ ^ Fintype.card H < 1 ^ Fintype.card H :=
        pow_lt_pow_left₀ hlt hpos (Nat.ne_of_gt hcard_pos)
      rw [one_pow, hnorm_pow] at this
      exact lt_irrefl 1 this
    · have : (1 : ℝ) ^ Fintype.card H < ‖((χ h : ℂˣ) : ℂ)‖ ^ Fintype.card H :=
        pow_lt_pow_left₀ hgt zero_le_one (Nat.ne_of_gt hcard_pos)
      rw [one_pow, hnorm_pow] at this
      exact lt_irrefl 1 this
  have hmul : starRingEnd ℂ ((χ h : ℂˣ) : ℂ) * ((χ h : ℂˣ) : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hinv : ((χ h : ℂˣ) : ℂ) * ((χ h⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  calc starRingEnd ℂ ((χ h : ℂˣ) : ℂ)
      = starRingEnd ℂ ((χ h : ℂˣ) : ℂ) * (((χ h : ℂˣ) : ℂ) * ((χ h⁻¹ : ℂˣ) : ℂ)) := by
          rw [hinv, mul_one]
    _ = (starRingEnd ℂ ((χ h : ℂˣ) : ℂ) * ((χ h : ℂˣ) : ℂ)) * ((χ h⁻¹ : ℂˣ) : ℂ) := by
          rw [mul_assoc]
    _ = ((χ h⁻¹ : ℂˣ) : ℂ) := by rw [hmul, one_mul]

/-- An element `a ∈ ℂ[G]` is self-adjoint for `cip` if left multiplication by `a` is symmetric. -/
def IsSelfAdjointElem (a : MonoidAlgebra ℂ G) : Prop :=
  ∀ u w : MonoidAlgebra ℂ G, cip u (a * w) = cip (a * u) w

lemma charIdempotent_isSelfAdjoint (H : Subgroup G) [Fintype H] (χ : H →* ℂˣ) :
    IsSelfAdjointElem (charIdempotent H χ) := by
  intro u w
  simp only [charIdempotent, smul_mul_assoc, Finset.sum_mul, cip_smul_right, cip_sum_right,
    cip_smul_left, cip_sum_left, map_inv₀, map_natCast]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv H) _ _ (fun h => ?_)
  simp only [Equiv.inv_apply, Subgroup.coe_inv]
  rw [cip_single_mul_right, star_char_eq_inv, inv_inv]

lemma eigenvalue_of_proj_mul_in_unit_interval {e f : MonoidAlgebra ℂ G}
    (he_sa : IsSelfAdjointElem e) (he_id : e * e = e)
    (hf_sa : IsSelfAdjointElem f) (hf_id : f * f = f)
    {lam : ℂ} {v : MonoidAlgebra ℂ G} (hv : v ≠ 0) (heig : (e * f) * v = lam • v) :
    ∃ r : ℝ, lam = r ∧ 0 ≤ r ∧ r ≤ 1 := by
  by_cases h0 : lam = 0
  · exact ⟨0, by simp [h0], le_refl 0, zero_le_one⟩
  · have hev : e * v = v := by
      have h1 : lam • (e * v) = lam • v := by
        calc lam • (e * v) = e * (lam • v) := (mul_smul_comm lam e v).symm
          _ = e * ((e * f) * v) := by rw [← heig]
          _ = ((e * e) * f) * v := by simp only [mul_assoc]
          _ = (e * f) * v := by rw [he_id]
          _ = lam • v := heig
      have h2 : lam • (e * v - v) = 0 := by rw [smul_sub, h1, sub_self]
      rcases smul_eq_zero.mp h2 with hlam0 | hsub0
      · exact absurd hlam0 h0
      · exact sub_eq_zero.mp hsub0
    have hlam_eq : lam * cip v v = cip (f * v) (f * v) := by
      calc lam * cip v v = cip v (lam • v) := (cip_smul_right lam v v).symm
        _ = cip v (e * (f * v)) := by rw [← heig, mul_assoc]
        _ = cip (e * v) (f * v) := he_sa v (f * v)
        _ = cip v (f * v) := by rw [hev]
        _ = cip v (f * (f * v)) := by rw [← mul_assoc, hf_id]
        _ = cip (f * v) (f * v) := hf_sa v (f * v)
    have hvv_ne : cip v v ≠ 0 := mt (cip_self_eq_zero_iff v).mp hv
    set nv : ℝ := ∑ g : G, Complex.normSq (v.coeff g)
    set nfv : ℝ := ∑ g : G, Complex.normSq ((f * v).coeff g)
    have hnv_eq : cip v v = (nv : ℂ) := by
      rw [cip_self_eq_sum_normSq, Complex.ofReal_sum]
    have hnfv_eq : cip (f * v) (f * v) = (nfv : ℂ) := by
      rw [cip_self_eq_sum_normSq, Complex.ofReal_sum]
    have hnv_pos : 0 < nv := by
      have hnn : 0 ≤ nv := Finset.sum_nonneg (fun g _ => Complex.normSq_nonneg _)
      have hne : nv ≠ 0 := fun h => hvv_ne (by rw [hnv_eq, h, Complex.ofReal_zero])
      exact lt_of_le_of_ne hnn hne.symm
    have hnfv_nn : 0 ≤ nfv := Finset.sum_nonneg (fun g _ => Complex.normSq_nonneg _)
    have hdiff : cip (v - f * v) (v - f * v) = cip v v - cip (f * v) (f * v) := by
      have h1 : cip v (f * v) = cip (f * v) (f * v) := by
        calc cip v (f * v) = cip v (f * (f * v)) := by rw [← mul_assoc, hf_id]
          _ = cip (f * v) (f * v) := hf_sa v (f * v)
      have h2 : cip (f * v) v = cip (f * v) (f * v) := by
        calc cip (f * v) v = cip (f * (f * v)) v := by rw [← mul_assoc, hf_id]
          _ = cip (f * v) (f * v) := (hf_sa (f * v) v).symm
      rw [cip_sub_left, cip_sub_right, cip_sub_right, h1, h2]
      ring
    have hle : nfv ≤ nv := by
      have hnn_diff : 0 ≤ ∑ g : G, Complex.normSq ((v - f * v).coeff g) :=
        Finset.sum_nonneg (fun g _ => Complex.normSq_nonneg _)
      have hcast :
          ((∑ g : G, Complex.normSq ((v - f * v).coeff g) : ℝ) : ℂ) = ((nv - nfv : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, ← cip_self_eq_sum_normSq, hdiff, hnv_eq, hnfv_eq, Complex.ofReal_sub]
      have hreal := Complex.ofReal_injective hcast
      linarith
    refine ⟨nfv / nv, ?_, div_nonneg hnfv_nn (le_of_lt hnv_pos), (div_le_one hnv_pos).mpr hle⟩
    rw [hnv_eq, hnfv_eq] at hlam_eq
    have hnv_c_ne : (nv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnv_pos)
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq hnv_c_ne hlam_eq

lemma self_adjoint_pow_eq_zero {z : MonoidAlgebra ℂ G} (hz : IsSelfAdjointElem z) :
    ∀ k : ℕ, 1 ≤ k → z ^ k = 0 → z = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1 hzk
    by_cases hk : k = 1
    · simpa [hk] using hzk
    · have hk2 : 2 ≤ k := by omega
      set m := (k + 1) / 2
      have hm1 : 1 ≤ m := by omega
      have hmk : m < k := by omega
      have h2m : k ≤ m + m := by omega
      have hz2m : z ^ m * z ^ m = 0 := by
        rw [← pow_add]
        have : m + m = k + (m + m - k) := by omega
        rw [this, pow_add, hzk, zero_mul]
      have hzm_sa : IsSelfAdjointElem (z ^ m) := by
        clear ih hzk hz2m
        induction m with
        | zero =>
          intro u w
          simp
        | succ n ihn =>
          intro u w
          rw [pow_succ', mul_assoc, hz, ihn, ← mul_assoc, ← pow_succ, pow_succ']
      have hzm : z ^ m = 0 := by
        have hcip : cip (z ^ m * 1) (z ^ m * 1) = 0 := by
          rw [← hzm_sa, ← mul_assoc, hz2m, zero_mul]
          simp [cip]
        have := (cip_self_eq_zero_iff _).mp hcip
        simpa using this
      exact ih m hmk hm1 hzm

omit [Fintype G] in
lemma sub_one_pow_mul_idem {e f : MonoidAlgebra ℂ G} (he : e * e = e) :
    ∀ b : ℕ, (e * f - 1) ^ b * e = e * (e * f * e - 1) ^ b := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, pow_succ']
    have hstep : (e * f - 1) * e = e * (e * f * e - 1) := by
      rw [sub_mul, one_mul, mul_sub, mul_one]
      have : e * (e * f * e) = e * f * e := by
        rw [← mul_assoc, ← mul_assoc, he]
      rw [this]
    rw [hstep, mul_assoc]

lemma proj_commute_of_annihilator {e f : MonoidAlgebra ℂ G}
    (he_sa : IsSelfAdjointElem e) (he_id : e * e = e)
    (hf_sa : IsSelfAdjointElem f) (hf_id : f * f = f)
    (a b : ℕ) (hann : (e * f) ^ a * (e * f - 1) ^ b = 0) :
    e * f = f * e := by
  set h : MonoidAlgebra ℂ G := e * f * e
  have hh_sa : IsSelfAdjointElem h := by
    intro u w
    simp only [h, mul_assoc]
    rw [he_sa, hf_sa, he_sa]
  have hpow_h : ∀ n : ℕ, 1 ≤ n → (e * f) ^ n * e = h ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simp [h]
      · have hn1 : 1 ≤ n := by omega
        calc (e * f) ^ (n + 1) * e
            = ((e * f) ^ n * (e * f)) * e := by rw [pow_succ]
          _ = ((e * f) ^ n * ((e * e) * f)) * e := by rw [he_id]
          _ = ((e * f) ^ n * e) * (e * f * e) := by simp only [mul_assoc]
          _ = h ^ n * h := by rw [ih hn1]
          _ = h ^ (n + 1) := by rw [pow_succ]
  have hh_ann : h ^ (a + 1) * (h - 1) ^ b = 0 := by
    have h1 : (e * f) ^ a * ((e * f - 1) ^ b * e) = 0 := by
      rw [← mul_assoc, hann, zero_mul]
    rw [sub_one_pow_mul_idem he_id] at h1
    rw [← mul_assoc] at h1
    by_cases ha : a = 0
    · subst ha
      simp only [pow_zero, one_mul, zero_add, pow_one] at h1 ⊢
      have heh : h * e = h := by simp only [h, mul_assoc, he_id]
      calc h * (h - 1) ^ b = (h * e) * (h - 1) ^ b := by rw [heh]
        _ = h * (e * (h - 1) ^ b) := by rw [mul_assoc]
        _ = 0 := by rw [h1, mul_zero]
    · have ha1 : 1 ≤ a := by omega
      rw [hpow_h a ha1] at h1
      rw [pow_succ', mul_assoc, h1, mul_zero]
  set z : MonoidAlgebra ℂ G := h * (h - 1)
  have hz_sa : IsSelfAdjointElem z := by
    intro u w
    have hmul : z = h * h - h := by
      change h * (h - 1) = h * h - h
      rw [mul_sub, mul_one]
    rw [hmul, sub_mul, sub_mul, cip_sub_right, cip_sub_left]
    rw [mul_assoc, hh_sa, hh_sa, ← mul_assoc, hh_sa]
  set k : ℕ := max (a + 1) b
  have hk1 : 1 ≤ k := le_trans (Nat.succ_le_succ (Nat.zero_le a)) (le_max_left (a + 1) b)
  have hcomm : Commute h (h - 1) := by
    simp [Commute, SemiconjBy, mul_sub, sub_mul]
  have hzk : z ^ k = 0 := by
    rw [hcomm.mul_pow]
    have hka : k - (a + 1) + (a + 1) = k := Nat.sub_add_cancel (le_max_left (a + 1) b)
    have hkb : b + (k - b) = k := Nat.add_sub_of_le (le_max_right (a + 1) b)
    calc h ^ k * (h - 1) ^ k
        = h ^ (k - (a + 1) + (a + 1)) * (h - 1) ^ (b + (k - b)) :=
            congr_arg₂ (· * ·) (congr_arg (h ^ ·) hka.symm) (congr_arg ((h - 1) ^ ·) hkb.symm)
      _ = (h ^ (k - (a + 1)) * h ^ (a + 1)) * ((h - 1) ^ b * (h - 1) ^ (k - b)) :=
            congr_arg₂ (· * ·) (pow_add h (k - (a + 1)) (a + 1)) (pow_add (h - 1) b (k - b))
      _ = h ^ (k - (a + 1)) * (h ^ (a + 1) * (h - 1) ^ b) * (h - 1) ^ (k - b) := by
            simp only [mul_assoc]
      _ = 0 := by rw [hh_ann, mul_zero, zero_mul]
  have hz0 : z = 0 := self_adjoint_pow_eq_zero hz_sa k hk1 hzk
  have hh_id : h * h = h := by
    have : h * h - h = 0 := by simpa [z, mul_sub, mul_one] using hz0
    exact sub_eq_zero.mp this
  set t : MonoidAlgebra ℂ G := e * f * (1 - e)
  set ts : MonoidAlgebra ℂ G := (1 - e) * f * e
  have hts_adj : ∀ u w : MonoidAlgebra ℂ G, cip u (t * w) = cip (ts * u) w := by
    intro u w
    have h1e_sa : IsSelfAdjointElem (1 - e) := by
      intro x y
      rw [sub_mul, one_mul, sub_mul, one_mul, cip_sub_right, cip_sub_left, he_sa]
    simp only [t, ts, mul_assoc]
    rw [he_sa, hf_sa, h1e_sa]
  have htts : t * ts = 0 := by
    have h1e_id : (1 - e) * (1 - e) = 1 - e := by
      rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one, he_id]
      abel
    have hhh : h * h = e * f * e * f * e := by
      calc h * h = e * f * (e * e) * f * e := by simp only [h, mul_assoc]
        _ = e * f * e * f * e := by rw [he_id]
    calc t * ts
        = e * f * ((1 - e) * (1 - e)) * f * e := by simp only [t, ts, mul_assoc]
      _ = e * f * (1 - e) * f * e := by rw [h1e_id]
      _ = e * (f * f) * e - e * f * e * f * e := by
            simp only [mul_sub, sub_mul, mul_one, mul_assoc]
      _ = h - h * h := by rw [hf_id, hhh]
      _ = 0 := by rw [hh_id, sub_self]
  have hts0 : ts = 0 := by
    have hcip : cip (ts * 1) (ts * 1) = 0 := by
      rw [← hts_adj, ← mul_assoc, htts, zero_mul]
      simp [cip]
    have := (cip_self_eq_zero_iff _).mp hcip
    simpa using this
  have hfe : f * e = h := by
    have : f * e - h = 0 := by
      simpa [ts, sub_mul, one_mul, mul_assoc, h] using hts0
    exact sub_eq_zero.mp this
  have hef : e * f = h := by
    have hcip : cip (e * f - h) (e * f - h) = 0 := by
      have hadj : ∀ u w : MonoidAlgebra ℂ G, cip u ((e * f - h) * w) = cip ((f * e - h) * u) w := by
        intro u w
        rw [sub_mul, sub_mul, cip_sub_right, cip_sub_left, mul_assoc, he_sa, hf_sa, ← mul_assoc,
          hh_sa]
      have h1 := hadj (e * f - h) 1
      rw [hfe, sub_self, zero_mul, mul_one] at h1
      have hzero : cip (0 : MonoidAlgebra ℂ G) 1 = 0 := by simp [cip]
      rw [hzero] at h1
      exact h1
    exact sub_eq_zero.mp ((cip_self_eq_zero_iff _).mp hcip)
  rw [hef, hfe]

end InnerProduct

section RootRigidity

private lemma norm_multiset_prod_complex (m : Multiset ℂ) :
    ‖m.prod‖ = (m.map norm).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

private lemma multiset_prod_le_one_real (m : Multiset ℝ) (hm : ∀ x ∈ m, 0 ≤ x ∧ x ≤ 1) :
    m.prod ≤ 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have ha := hm a (Multiset.mem_cons_self a s)
    have hs := ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx))
    have hs_nn : 0 ≤ s.prod := Multiset.prod_nonneg (fun x hx => (hm x (Multiset.mem_cons_of_mem hx)).1)
    nlinarith

lemma eval₂_map_intCast_rat {A : Type*} [Ring A] [Algebra ℚ A] (x : A) (P : Polynomial ℤ) :
    Polynomial.eval₂ (algebraMap ℚ A) x (P.map (algebraMap ℤ ℚ)) =
      Polynomial.eval₂ (algebraMap ℤ A) x P := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

lemma root_eq_zero_or_one_of_integral {K : Type} [Field K] [NumberField K]
    {G : Type} [Group G] (x : MonoidAlgebra K G) (hx_int : IsIntegral ℤ x)
    (hroots : ∀ μ : ℂ, Polynomial.aeval μ (minpoly ℚ x) = 0 →
      ∃ r : ℝ, μ = r ∧ 0 ≤ r ∧ r ≤ 1)
    (lam : ℂ) (hlam : Polynomial.aeval lam (minpoly ℚ x) = 0) :
    lam = 0 ∨ lam = 1 := by
  by_cases h0 : lam = 0
  · exact Or.inl h0
  · right
    rcases hx_int with ⟨P, hP_monic, hP_eval⟩
    have hP_eval_q : Polynomial.aeval x (P.map (algebraMap ℤ ℚ)) = 0 := by
      rw [Polynomial.aeval_def, eval₂_map_intCast_rat]
      exact hP_eval
    have hx_q : IsIntegral ℚ x := ⟨P.map (algebraMap ℤ ℚ), hP_monic.map _, by
      simpa [Polynomial.aeval_def] using hP_eval_q⟩
    have hq_dvd : minpoly ℚ x ∣ P.map (algebraMap ℤ ℚ) :=
      minpoly.dvd ℚ x hP_eval_q
    have hP_lam : Polynomial.aeval lam P = 0 := by
      rcases hq_dvd with ⟨t, ht⟩
      have h1 := congr_arg (Polynomial.aeval lam) ht
      rw [map_mul, hlam, zero_mul, Polynomial.aeval_def, eval₂_map_intCast_rat] at h1
      simpa [Polynomial.aeval_def] using h1
    have hlam_int_Z : IsIntegral ℤ lam := ⟨P, hP_monic, hP_lam⟩
    have hlam_int_Q : IsIntegral ℚ lam := ⟨minpoly ℚ x, minpoly.monic hx_q, hlam⟩
    set R : Polynomial ℤ := minpoly ℤ lam
    have hR_monic : R.Monic := minpoly.monic hlam_int_Z
    have hR_map : R.map (algebraMap ℤ ℚ) = minpoly ℚ lam :=
      (minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℂ hlam_int_Z).symm
    have hR0_ne : R.eval 0 ≠ 0 := by
      intro hR0
      have hR_coeff0 : R.coeff 0 = 0 := by
        rwa [Polynomial.coeff_zero_eq_eval_zero]
      have hq0 : (minpoly ℚ lam).coeff 0 = 0 := by
        rw [← hR_map, Polynomial.coeff_map, hR_coeff0, map_zero]
      have hX_dvd : Polynomial.X ∣ minpoly ℚ lam := Polynomial.X_dvd_iff.mpr hq0
      have hirr : Irreducible (minpoly ℚ lam) := minpoly.irreducible hlam_int_Q
      have hX_ne_unit : ¬ IsUnit (Polynomial.X : Polynomial ℚ) := Polynomial.not_isUnit_X
      rcases hX_dvd with ⟨u, hu⟩
      have hu_unit : IsUnit u := (hirr.isUnit_or_isUnit hu).resolve_left hX_ne_unit
      rcases Polynomial.isUnit_iff.mp hu_unit with ⟨c, _, hc_eq⟩
      have hlead : (minpoly ℚ lam).leadingCoeff = 1 := (minpoly.monic hlam_int_Q).leadingCoeff
      rw [hu, ← hc_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul,
        Polynomial.leadingCoeff_C] at hlead
      have hmin_eq : minpoly ℚ lam = Polynomial.X := by
        rw [hu, ← hc_eq, hlead, map_one, mul_one]
      have hlam_zero : Polynomial.aeval lam (Polynomial.X : Polynomial ℚ) = 0 := by
        rw [← hmin_eq]
        exact minpoly.aeval ℚ lam
      exact h0 (by simpa using hlam_zero)
    set Rℂ : Polynomial ℂ := R.map (algebraMap ℤ ℂ)
    have hRℂ_monic : Rℂ.Monic := hR_monic.map (algebraMap ℤ ℂ)
    have hRℂ_prod : Rℂ = (Rℂ.roots.map (fun μ => Polynomial.X - Polynomial.C μ)).prod := by
      have h := (IsAlgClosed.splits Rℂ).eq_prod_roots
      rw [hRℂ_monic.leadingCoeff, map_one, one_mul] at h
      exact h
    have hprod_eval0 :
        ((R.eval 0 : ℤ) : ℂ) = (Rℂ.roots.map (fun μ => -μ)).prod := by
      have h1 : Rℂ.eval 0 = ((R.eval 0 : ℤ) : ℂ) := by
        simp [Rℂ, Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
      rw [← h1]
      conv_lhs => rw [hRℂ_prod]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1
      ext μ
      simp
    have hnorm_prod : (|(R.eval 0 : ℤ)| : ℝ) = (Rℂ.roots.map (fun μ => ‖μ‖)).prod := by
      have h1 := congr_arg norm hprod_eval0
      rw [Complex.norm_intCast, norm_multiset_prod_complex, Multiset.map_map] at h1
      simpa using h1
    have hge1 : (1 : ℝ) ≤ (Rℂ.roots.map (fun μ => ‖μ‖)).prod := by
      rw [← hnorm_prod]
      have : (1 : ℤ) ≤ |R.eval 0| := Int.one_le_abs hR0_ne
      exact_mod_cast this
    have hroot_bound : ∀ μ ∈ Rℂ.roots, ∃ r : ℝ, μ = r ∧ 0 ≤ r ∧ r ≤ 1 := by
      intro μ hμ
      have hRℂ_root : Rℂ.IsRoot μ := Polynomial.isRoot_of_mem_roots hμ
      have hmin_root : Polynomial.aeval μ (minpoly ℚ lam) = 0 := by
        rw [← hR_map, Polynomial.aeval_def, eval₂_map_intCast_rat]
        simpa [Rℂ, Polynomial.IsRoot, Polynomial.eval_map] using hRℂ_root
      have hdvd : minpoly ℚ lam ∣ minpoly ℚ x := minpoly.dvd ℚ lam hlam
      rcases hdvd with ⟨u, hu⟩
      have hq_root : Polynomial.aeval μ (minpoly ℚ x) = 0 := by
        rw [hu, map_mul, hmin_root, zero_mul]
      exact hroots μ hq_root
    have hlam_mem : lam ∈ Rℂ.roots := by
      rw [Polynomial.mem_roots hRℂ_monic.ne_zero]
      have := minpoly.aeval ℤ lam
      simpa [Rℂ, R, Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using this
    rcases hroot_bound lam hlam_mem with ⟨r, hr_eq, hr0, hr1⟩
    have hr_eq1 : r = 1 := by
      by_contra hne
      have hlt : r < 1 := lt_of_le_of_ne hr1 hne
      have hnorm_lam : ‖lam‖ = r := by rw [hr_eq, Complex.norm_real, Real.norm_of_nonneg hr0]
      have hprod_le : (Rℂ.roots.map (fun μ => ‖μ‖)).prod ≤ ‖lam‖ := by
        rcases Multiset.exists_cons_of_mem hlam_mem with ⟨rest, hrest⟩
        rw [hrest, Multiset.map_cons, Multiset.prod_cons]
        have hrest_le : (rest.map (fun μ => ‖μ‖)).prod ≤ 1 := by
          apply multiset_prod_le_one_real
          intro t ht
          rcases Multiset.mem_map.mp ht with ⟨μ, hμ, rfl⟩
          have hμ' : μ ∈ Rℂ.roots := by rw [hrest]; exact Multiset.mem_cons_of_mem hμ
          rcases hroot_bound μ hμ' with ⟨r', hr'eq, hr'0, hr'1⟩
          refine ⟨norm_nonneg μ, ?_⟩
          rw [hr'eq, Complex.norm_real, Real.norm_of_nonneg hr'0]
          exact hr'1
        calc ‖lam‖ * (rest.map (fun μ => ‖μ‖)).prod ≤ ‖lam‖ * 1 :=
              mul_le_mul_of_nonneg_left hrest_le (norm_nonneg lam)
          _ = ‖lam‖ := mul_one _
      linarith
    rw [hr_eq, hr_eq1, Complex.ofReal_one]

lemma poly_eq_X_pow_mul_X_sub_one_pow (p : Polynomial ℂ) (hp : p.Monic)
    (hroots : ∀ μ ∈ p.roots, μ = 0 ∨ μ = 1) :
    ∃ a b : ℕ, p = Polynomial.X ^ a * (Polynomial.X - 1) ^ b := by
  have hprod : p = (p.roots.map (fun μ => Polynomial.X - Polynomial.C μ)).prod := by
    have h := (IsAlgClosed.splits p).eq_prod_roots
    rw [hp.leadingCoeff, map_one, one_mul] at h
    exact h
  rw [hprod]
  have haux : ∀ m : Multiset ℂ, (∀ μ ∈ m, μ = 0 ∨ μ = 1) →
      ∃ a b : ℕ, (m.map (fun μ => Polynomial.X - Polynomial.C μ)).prod =
        Polynomial.X ^ a * (Polynomial.X - 1) ^ b := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; exact ⟨0, 0, by simp⟩
    | cons μ m' ih =>
      intro hm
      rcases ih (fun ν hν => hm ν (Multiset.mem_cons_of_mem hν)) with ⟨a, b, hab⟩
      rw [Multiset.map_cons, Multiset.prod_cons, hab]
      rcases hm μ (Multiset.mem_cons_self μ m') with rfl | rfl
      · refine ⟨a + 1, b, ?_⟩
        simp only [map_zero, sub_zero, pow_succ']
        ring
      · refine ⟨a, b + 1, ?_⟩
        simp only [map_one, pow_succ']
        ring
  exact haux p.roots hroots

end RootRigidity

section AbelianCharacters

lemma exists_char_ne_one {A : Type} [CommGroup A] [Fintype A] {c : A} (hc : c ≠ 1) :
    ∃ χ : A →* ℂˣ, χ c ≠ 1 := by
  classical
  rcases AddCommGroup.equiv_directSum_zmod_of_finite (Additive A) with
    ⟨ι, _, p, hp, e, ⟨φ⟩⟩
  have hc_add : Additive.ofMul c ≠ 0 := by
    intro h0
    exact hc (Additive.ofMul.injective h0)
  have hφc : φ (Additive.ofMul c) ≠ 0 := by
    intro h0
    exact hc_add (φ.injective (by simpa using h0))
  have hex_i : ∃ i : ι, φ (Additive.ofMul c) i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hφc
    ext i
    exact hall i
  rcases hex_i with ⟨i, hi⟩
  set m : ℕ := p i ^ e i
  have hm_pos : 0 < m := pow_pos (hp i).pos (e i)
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  let zmodToUnit : ZMod m →+ Additive ℂˣ :=
    { toFun := fun x => Additive.ofMul <|
        Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (m : ℂ)))
          (Complex.exp_ne_zero _)
      map_zero' := by
        apply Additive.ofMul.injective
        apply Units.ext
        simp
      map_add' := fun x y => by
        change Additive.ofMul _ = Additive.ofMul (_ * _)
        apply congr_arg Additive.ofMul
        apply Units.ext
        simp only [toMul_ofMul, Units.val_mul, Units.val_mk0]
        rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
        have hval : ((x + y).val : ℕ) = (x.val + y.val) % m := ZMod.val_add x y
        let q : ℕ := (x.val + y.val) / m
        have hdiv : (x + y).val + m * q = x.val + y.val := by
          rw [hval]
          exact Nat.mod_add_div (x.val + y.val) m
        refine ⟨-(q : ℤ), ?_⟩
        have hdivC : ((x + y).val : ℂ) + (m : ℂ) * (q : ℂ) = (x.val : ℂ) + (y.val : ℂ) := by
          exact_mod_cast hdiv
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
        rw [Int.cast_neg, Int.cast_natCast]
        calc 2 * Real.pi * Complex.I * ((x + y).val : ℂ) / (m : ℂ)
            = 2 * Real.pi * Complex.I * ((x.val : ℂ) + (y.val : ℂ) - (m : ℂ) * (q : ℂ)) / (m : ℂ) := by
                congr 2
                linear_combination hdivC
          _ = 2 * Real.pi * Complex.I * (x.val : ℂ) / (m : ℂ) +
                2 * Real.pi * Complex.I * (y.val : ℂ) / (m : ℂ) +
                -(q : ℂ) * (2 * Real.pi * Complex.I) := by
                field_simp [hmC]
                ring }
  let proj : DirectSum ι (fun j => ZMod (p j ^ e j)) →+ ZMod m :=
    DirectSum.component ℕ ι (fun j => ZMod (p j ^ e j)) i
  let addHom : Additive A →+ Additive ℂˣ := (zmodToUnit.comp proj).comp φ.toAddMonoidHom
  let χ : A →* ℂˣ := AddMonoidHom.toMultiplicative addHom
  refine ⟨χ, ?_⟩
  intro hχ1
  have hval_eq :
      Complex.exp (2 * Real.pi * Complex.I * ((φ (Additive.ofMul c) i).val : ℂ) / (m : ℂ)) = 1 :=
    congr_arg Units.val hχ1
  rw [Complex.exp_eq_one_iff] at hval_eq
  rcases hval_eq with ⟨k, hk⟩
  have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  have hdiv : ((φ (Additive.ofMul c) i).val : ℂ) = (k : ℂ) * (m : ℂ) := by
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) * ((φ (Additive.ofMul c) i).val : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) * (m : ℂ)) := by
      have hmul := congr_arg (· * (m : ℂ)) hk
      have hsimp :
          (2 * (Real.pi : ℂ) * Complex.I * ((φ (Additive.ofMul c) i).val : ℂ) / (m : ℂ)) * (m : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * ((φ (Additive.ofMul c) i).val : ℂ) :=
        div_mul_cancel₀ _ hmC
      rw [hsimp] at hmul
      linear_combination hmul
    exact mul_left_cancel₀ hpiI h2
  have hdivZ : ((φ (Additive.ofMul c) i).val : ℤ) = k * (m : ℤ) := by
    exact_mod_cast hdiv
  have hlt : ((φ (Additive.ofMul c) i).val : ℤ) < (m : ℤ) := by
    exact_mod_cast ZMod.val_lt (φ (Additive.ofMul c) i)
  have hge : (0 : ℤ) ≤ ((φ (Additive.ofMul c) i).val : ℤ) := Nat.cast_nonneg _
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
  have hk0 : k = 0 := by nlinarith
  have hval0 : (φ (Additive.ofMul c) i).val = 0 := by
    have : ((φ (Additive.ofMul c) i).val : ℤ) = 0 := by simp [hdivZ, hk0]
    exact_mod_cast this
  exact hi ((ZMod.val_eq_zero _).mp hval0)

lemma finite_complex_chars (A : Type) [CommGroup A] [Fintype A] :
    Finite (A →* ℂˣ) := by
  let S : Set ℂ := {z : ℂ | z ^ Fintype.card A = 1}
  have hS_fin : S.Finite := by
    have hp : (Polynomial.X ^ Fintype.card A - 1 : Polynomial ℂ) ≠ 0 := by
      intro h0
      have := congr_arg (fun q : Polynomial ℂ => q.coeff (Fintype.card A)) h0
      have hcard : Fintype.card A ≠ 0 := Fintype.card_ne_zero
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hcard] at this
    have hsub : S ⊆ ((Polynomial.X ^ Fintype.card A - 1 : Polynomial ℂ).roots.toFinset : Set ℂ) := by
      intro z hz
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp,
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, sub_eq_zero]
      exact hz
    exact ((Polynomial.X ^ Fintype.card A - 1 : Polynomial ℂ).roots.toFinset.finite_toSet).subset hsub
  have : Finite S := hS_fin.to_subtype
  let f : (A →* ℂˣ) → (A → S) := fun χ a => ⟨(χ a : ℂ), by
    change ((χ a : ℂˣ) : ℂ) ^ Fintype.card A = 1
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]⟩
  have hf_inj : Function.Injective f := by
    intro χ₁ χ₂ h
    ext a
    have := congr_fun h a
    exact congr_arg Subtype.val this
  exact Finite.of_injective f hf_inj

lemma sum_char_eq_zero_of_ne_one {A : Type} [CommGroup A] [Fintype A] [Fintype (A →* ℂˣ)]
    {c : A} (hc : c ≠ 1) :
    ∑ χ : A →* ℂˣ, ((χ c : ℂˣ) : ℂ) = 0 := by
  rcases exists_char_ne_one hc with ⟨χ₀, hχ₀⟩
  have hmul : ((χ₀ c : ℂˣ) : ℂ) * ∑ χ : A →* ℂˣ, ((χ c : ℂˣ) : ℂ) =
      ∑ χ : A →* ℂˣ, ((χ c : ℂˣ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ (fun χ => ?_)
    simp [Equiv.coe_mulLeft]
  have hsub : (((χ₀ c : ℂˣ) : ℂ) - 1) * ∑ χ : A →* ℂˣ, ((χ c : ℂˣ) : ℂ) = 0 := by
    linear_combination hmul
  have hne : ((χ₀ c : ℂˣ) : ℂ) - 1 ≠ 0 := by
    intro h0
    exact hχ₀ (Units.ext (sub_eq_zero.mp h0))
  exact (mul_eq_zero.mp hsub).resolve_left hne

lemma sum_char_smul_charIdempotent {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] (hH_ab : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
    [Fintype (H →* ℂˣ)] (a : H) :
    ∑ χ : H →* ℂˣ, ((χ a : ℂˣ) : ℂ) • charIdempotent H χ =
      (((Fintype.card (H →* ℂˣ) : ℂ) / (Fintype.card H : ℂ))) •
        MonoidAlgebra.single (a : G) (1 : ℂ) := by
  classical
  let _ : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun x y => Subtype.ext (hH_ab x x.2 y y.2) }
  ext g
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hsum_eq : (∑ χ : H →* ℂˣ, (((χ a : ℂˣ) : ℂ) • charIdempotent H χ).coeff g) =
      ∑ χ : H →* ℂˣ, ((χ a : ℂˣ) : ℂ) * (charIdempotent H χ).coeff g := by
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    simp [MonoidAlgebra.coeff_smul]
  rw [hsum_eq]
  simp only [charIdempotent_coeff]
  by_cases hg : g ∈ H
  · simp only [dif_pos hg]
    have hrew :
        ∑ χ : H →* ℂˣ, ((χ a : ℂˣ) : ℂ) * ((Fintype.card H : ℂ)⁻¹ * ((χ ⟨g, hg⟩⁻¹ : ℂˣ) : ℂ)) =
          (Fintype.card H : ℂ)⁻¹ * ∑ χ : H →* ℂˣ, ((χ (a * ⟨g, hg⟩⁻¹) : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun χ _ => ?_)
      rw [map_mul, Units.val_mul]
      ring
    rw [hrew]
    by_cases hag : (a : G) = g
    · have haeq : a = ⟨g, hg⟩ := Subtype.ext hag
      rw [if_pos hag, haeq, mul_inv_cancel]
      simp [div_eq_inv_mul]
    · have hne : a * ⟨g, hg⟩⁻¹ ≠ 1 := by
        intro h1
        have : a = ⟨g, hg⟩ := eq_of_mul_inv_eq_one h1
        exact hag (congr_arg Subtype.val this)
      rw [if_neg hag, mul_zero, sum_char_eq_zero_of_ne_one hne, mul_zero]
  · have hne : (a : G) ≠ g := fun h => hg (h ▸ a.2)
    simp [dif_neg hg, hne]

end AbelianCharacters

end OMA.Mo401658Proof

theorem OMA.solution : type_of% @OMA.S_mo_401658.main := by
  classical
  intro G _ _ A B hA_ab hB_ab K _ _ hA_chars hB_chars hFin a ha b hb
  open OMA.Mo401658Proof in
  let σ₀ : K →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := K)).toRingHom
  let S := Algebra.adjoin (NumberField.RingOfIntegers K)
    (OMA.S_mo_401658.primitiveIdempotents K A ∪ OMA.S_mo_401658.primitiveIdempotents K B)
  have : Module.Finite (NumberField.RingOfIntegers K) S := hFin
  have : Module.Finite ℤ S := Module.Finite.trans (NumberField.RingOfIntegers K) S
  have : Algebra.IsIntegral ℤ S := Algebra.IsIntegral.of_finite ℤ S
  have hcomm_idemp : ∀ (χ : A →* ℂˣ) (ψ : B →* ℂˣ),
      charIdempotent A χ * charIdempotent B ψ = charIdempotent B ψ * charIdempotent A χ := by
    intro χ ψ
    let χK : A →* Kˣ := pullbackChar σ₀ A χ (hA_chars σ₀ χ)
    let ψK : B →* Kˣ := pullbackChar σ₀ B ψ (hB_chars σ₀ ψ)
    let eK : MonoidAlgebra K G := charIdempotent A χK
    let fK : MonoidAlgebra K G := charIdempotent B ψK
    let x : MonoidAlgebra K G := eK * fK
    have heK_mem : eK ∈ S := Algebra.subset_adjoin (Or.inl (charIdempotent_mem_primitiveIdempotents A χK))
    have hfK_mem : fK ∈ S := Algebra.subset_adjoin (Or.inr (charIdempotent_mem_primitiveIdempotents B ψK))
    have hx_mem : x ∈ S := Subalgebra.mul_mem S heK_mem hfK_mem
    have hx_int : IsIntegral ℤ x := by
      rcases Algebra.IsIntegral.isIntegral (R := ℤ) (⟨x, hx_mem⟩ : S) with ⟨P, hPm, hPe⟩
      refine ⟨P, hPm, ?_⟩
      have h1 := congr_arg S.val.toRingHom hPe
      rw [Polynomial.hom_eval₂, map_zero] at h1
      have h2 : S.val.toRingHom.comp (algebraMap ℤ S) = algebraMap ℤ (MonoidAlgebra K G) :=
        RingHom.ext_int _ _
      rwa [h2] at h1
    have hx_q : IsIntegral ℚ x := by
      rcases hx_int with ⟨P, hPm, hPe⟩
      refine ⟨P.map (algebraMap ℤ ℚ), hPm.map _, ?_⟩
      rw [eval₂_map_intCast_rat]
      exact hPe
    have hroots_unit : ∀ μ : ℂ, Polynomial.aeval μ (minpoly ℚ x) = 0 →
        ∃ r : ℝ, μ = r ∧ 0 ≤ r ∧ r ≤ 1 := by
      intro μ hμ
      rcases exists_embedding_eigenvalue x hx_q μ hμ with ⟨σ, v, hv_ne, heig⟩
      have heig' :
          (charIdempotent A ((Units.map σ.toMonoidHom).comp χK) *
            charIdempotent B ((Units.map σ.toMonoidHom).comp ψK)) * v = μ • v := by
        simpa [x, eK, fK, map_mul, mapCoeffs_charIdempotent] using heig
      exact eigenvalue_of_proj_mul_in_unit_interval
        (charIdempotent_isSelfAdjoint A _)
        (charIdempotent_mul_self A _)
        (charIdempotent_isSelfAdjoint B _)
        (charIdempotent_mul_self B _)
        hv_ne heig'
    set qℂ : Polynomial ℂ := (minpoly ℚ x).map (algebraMap ℚ ℂ)
    have hqℂ_monic : qℂ.Monic := (minpoly.monic hx_q).map (algebraMap ℚ ℂ)
    have hqℂ_roots : ∀ μ ∈ qℂ.roots, μ = 0 ∨ μ = 1 := by
      intro μ hμ
      have hroot : Polynomial.aeval μ (minpoly ℚ x) = 0 := by
        have := Polynomial.isRoot_of_mem_roots hμ
        simpa [qℂ, Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using this
      exact root_eq_zero_or_one_of_integral x hx_int hroots_unit μ hroot
    rcases poly_eq_X_pow_mul_X_sub_one_pow qℂ hqℂ_monic hqℂ_roots with ⟨m, n, hmn⟩
    have hann_K : Polynomial.aeval x (minpoly ℚ x) = 0 := minpoly.aeval ℚ x
    have hann_C : Polynomial.aeval (mapCoeffs σ₀ x) qℂ = 0 := by
      have h1 := congr_arg (mapCoeffs (G := G) σ₀) hann_K
      rw [mapCoeffs_aeval_rat, map_zero] at h1
      simpa [qℂ, Polynomial.aeval_map_algebraMap] using h1
    rw [hmn, map_mul, map_pow, map_pow, map_sub, Polynomial.aeval_X, map_one] at hann_C
    have hx_σ₀ : mapCoeffs σ₀ x = charIdempotent A χ * charIdempotent B ψ := by
      dsimp only [x, eK, fK, χK, ψK]
      rw [map_mul, mapCoeffs_charIdempotent, mapCoeffs_charIdempotent, pullbackChar_spec,
        pullbackChar_spec]
    rw [hx_σ₀] at hann_C
    exact proj_commute_of_annihilator
      (charIdempotent_isSelfAdjoint A χ)
      (charIdempotent_mul_self A χ)
      (charIdempotent_isSelfAdjoint B ψ)
      (charIdempotent_mul_self B ψ)
      m n hann_C
  let _ : CommGroup A :=
    { (inferInstance : Group A) with
      mul_comm := fun x y => Subtype.ext (hA_ab x x.2 y y.2) }
  let _ : CommGroup B :=
    { (inferInstance : Group B) with
      mul_comm := fun x y => Subtype.ext (hB_ab x x.2 y y.2) }
  have : Finite (A →* ℂˣ) := finite_complex_chars A
  have : Finite (B →* ℂˣ) := finite_complex_chars B
  let _ : Fintype (A →* ℂˣ) := Fintype.ofFinite (A →* ℂˣ)
  let _ : Fintype (B →* ℂˣ) := Fintype.ofFinite (B →* ℂˣ)
  let cA : ℂ := (Fintype.card (A →* ℂˣ) : ℂ) / (Fintype.card A : ℂ)
  let cB : ℂ := (Fintype.card (B →* ℂˣ) : ℂ) / (Fintype.card B : ℂ)
  have hcA_ne : cA ≠ 0 := div_ne_zero
    (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne')
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hcB_ne : cB ≠ 0 := div_ne_zero
    (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne')
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hA_eq := sum_char_smul_charIdempotent A hA_ab ⟨a, ha⟩
  have hB_eq := sum_char_smul_charIdempotent B hB_ab ⟨b, hb⟩
  have hmul_comm :
      (cA • MonoidAlgebra.single a (1 : ℂ)) * (cB • MonoidAlgebra.single b (1 : ℂ)) =
        (cB • MonoidAlgebra.single b (1 : ℂ)) * (cA • MonoidAlgebra.single a (1 : ℂ)) := by
    rw [← hA_eq, ← hB_eq, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ψ _ => Finset.sum_congr rfl (fun χ _ => ?_))
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((χ ⟨a, ha⟩ : ℂˣ) : ℂ), hcomm_idemp χ ψ]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm cB cA,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul] at hmul_comm
  have hsub : (cA * cB) • (MonoidAlgebra.single (a * b) (1 : ℂ) -
      MonoidAlgebra.single (b * a) (1 : ℂ)) = 0 := by
    rw [smul_sub, hmul_comm, sub_self]
  have hsingle : MonoidAlgebra.single (a * b) (1 : ℂ) = MonoidAlgebra.single (b * a) (1 : ℂ) :=
    sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (mul_ne_zero hcA_ne hcB_ne))
  have hval := congr_arg (fun z : MonoidAlgebra ℂ G => z.coeff (a * b)) hsingle
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hval
  by_contra hne
  have hne' : b * a ≠ a * b := fun h => hne h.symm
  simp [hne'] at hval
