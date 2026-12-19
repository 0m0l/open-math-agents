import OMAStatements.S_mo_267199
import Mathlib

namespace MO267199Proof

open scoped MonoidAlgebra Matrix
open CategoryTheory

private lemma matrix_center_eq_scalar {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ B : Matrix (Fin m) (Fin m) ℂ, A * B = B * A) :
    ∃ c : ℂ, A = c • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  refine ⟨A 0 0, ?_⟩
  ext p q
  by_cases hpq : p = q
  · subst hpq
    have h1 := congr_fun (congr_fun (hA (Matrix.single (0 : Fin m) p (1 : ℂ))) 0) p
    simp [Matrix.mul_apply, Matrix.single] at h1
    simp [h1]
  · have h1 := congr_fun (congr_fun (hA (Matrix.single q q (1 : ℂ))) p) q
    simp [Matrix.mul_apply, Matrix.single] at h1
    have h0 : (∑ j : Fin m, if q = p ∧ q = j then A j q else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Ne.symm hpq]
    rw [h0] at h1
    simp [hpq, h1]

private lemma trace_toLin'_eq_matrix_trace {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    LinearMap.trace ℂ (Fin m → ℂ) (Matrix.toLin' A) = Matrix.trace A := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin m))]
  congr 1
  ext i j
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma trace_inv_eq_star_trace {G : Type} [Group G] [Fintype G] {m : ℕ}
    (M : G →* Matrix (Fin m) (Fin m) ℂ) (g : G) :
    Matrix.trace (M g⁻¹) = star (Matrix.trace (M g)) := by
  let P : Matrix (Fin m) (Fin m) ℂ := ∑ h : G, (M h)ᴴ * M h
  have hPinj : Function.Injective (Matrix.toLin' P) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hdot : dotProduct (star v) (P *ᵥ v) = 0 := by
      rw [show P *ᵥ v = 0 from hv, dotProduct_zero]
    have hsum : dotProduct (star v) (P *ᵥ v) =
        ∑ h : G, ∑ j : Fin m, (((‖(M h *ᵥ v) j‖ ^ 2 : ℝ) : ℂ)) := by
      simp only [P, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hstar : star v ᵥ* (M h)ᴴ = star (M h *ᵥ v) := by
        ext j
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      rw [hstar]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hsum] at hdot
    have hre : (∑ h : G, ∑ j : Fin m, ‖(M h *ᵥ v) j‖ ^ 2) = 0 := by
      have := congr_arg Complex.re hdot
      simpa only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using this
    have hall : ∀ h : G, ∑ j : Fin m, ‖(M h *ᵥ v) j‖ ^ 2 = 0 := fun h =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hre h (Finset.mem_univ h)
    have h1 := hall 1
    have hvj : ∀ j : Fin m, ‖(M 1 *ᵥ v) j‖ ^ 2 = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1 j (Finset.mem_univ j)
    ext j
    have hj := hvj j
    rw [map_one, Matrix.one_mulVec] at hj
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  have hPbij : Function.Bijective (Matrix.toLin' P) :=
    ⟨hPinj, LinearMap.injective_iff_surjective.mp hPinj⟩
  let eP : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) := LinearEquiv.ofBijective (Matrix.toLin' P) hPbij
  let Q : Matrix (Fin m) (Fin m) ℂ := LinearMap.toMatrix' eP.symm.toLinearMap
  have hQP : Q * P = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, show Matrix.toLin' Q = eP.symm.toLinearMap from
      Matrix.toLin'_toMatrix' _]
    apply LinearMap.ext
    intro v
    exact eP.symm_apply_apply v
  have hPQ : P * Q = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, show Matrix.toLin' Q = eP.symm.toLinearMap from
      Matrix.toLin'_toMatrix' _]
    apply LinearMap.ext
    intro v
    exact eP.apply_symm_apply v
  have hinv : (M g)ᴴ * P * M g = P := by
    simp only [P, Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_bijective (· * g) (Group.mulRight_bijective g) _ _ fun h => ?_
    simp only [map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hMg_inv : M g⁻¹ = Q * (M g)ᴴ * P := by
    have h1 : (Q * (M g)ᴴ * P) * M g = 1 := by
      calc (Q * (M g)ᴴ * P) * M g
          = Q * ((M g)ᴴ * P * M g) := by simp [Matrix.mul_assoc]
        _ = Q * P := by rw [hinv]
        _ = 1 := hQP
    calc M g⁻¹ = 1 * M g⁻¹ := (Matrix.one_mul _).symm
      _ = ((Q * (M g)ᴴ * P) * M g) * M g⁻¹ := by rw [h1]
      _ = (Q * (M g)ᴴ * P) * (M g * M g⁻¹) := by rw [Matrix.mul_assoc]
      _ = (Q * (M g)ᴴ * P) * 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      _ = Q * (M g)ᴴ * P := Matrix.mul_one _
  rw [hMg_inv, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul,
    Matrix.trace_conjTranspose]

private lemma monoidAlgebra_sum_repr {G : Type} [Group G] [Fintype G] (u : MonoidAlgebra ℂ G) :
    ∑ h : G, u.coeff h • MonoidAlgebra.single h (1 : ℂ) = u := by
  simpa [MonoidAlgebra.basis_apply, MonoidAlgebra.basis] using
    (MonoidAlgebra.basis G ℂ).sum_repr u

private lemma trace_mulLeft_monoidAlgebra {G : Type} [Group G] [Fintype G]
    (u : MonoidAlgebra ℂ G) :
    LinearMap.trace ℂ (MonoidAlgebra ℂ G) (LinearMap.mulLeft ℂ u) =
      (Fintype.card G : ℂ) * u.coeff 1 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply,
    LinearMap.mulLeft_apply]
  have hterm : ∀ h : G,
      ((MonoidAlgebra.basis G ℂ).repr (u * MonoidAlgebra.single h (1 : ℂ))) h = u.coeff 1 := by
    intro h
    change (u * MonoidAlgebra.single h (1 : ℂ)).coeff h = u.coeff 1
    conv_lhs => rw [← monoidAlgebra_sum_repr u]
    rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (1 : G)]
    · simp [MonoidAlgebra.single_mul_single]
    · intro a _ ha
      simp only [Algebra.smul_mul_assoc, MonoidAlgebra.single_mul_single, one_mul,
        MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        MonoidAlgebra.coeff_single]
      have hne : a * h ≠ h := by
        intro heq
        exact ha (mul_right_cancel (heq.trans (one_mul h).symm))
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
    · intro h1; exact (h1 (Finset.mem_univ 1)).elim
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma trace_mulLeft_pi_matrix {n : ℕ} (d : Fin n → ℕ)
    (a : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    LinearMap.trace ℂ (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ) (LinearMap.mulLeft ℂ a) =
      ∑ i : Fin n, (d i : ℂ) * Matrix.trace (a i) := by
  let ι := Σ i : Fin n, Fin (d i) × Fin (d i)
  let e : (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun f x => f x.1 x.2.1 x.2.2
      invFun := fun g i r c => g ⟨i, r, c⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← LinearMap.trace_conj' (LinearMap.mulLeft ℂ a) e]
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.mulLeft_apply]
  have hterm : ∀ x : ι, e (a * e.symm (Pi.single x (1 : ℂ))) x = a x.1 x.2.1 x.2.1 := by
    rintro ⟨i, r, c⟩
    have hsymm : (e.symm (Pi.single (⟨i, r, c⟩ : ι) (1 : ℂ))) i =
        Matrix.single r c (1 : ℂ) := by
      ext r' c'
      change (Pi.single (M := fun _ : ι => ℂ) ⟨i, (r, c)⟩ (1 : ℂ)) ⟨i, (r', c')⟩ =
        Matrix.single r c (1 : ℂ) r' c'
      simp only [Pi.single_apply, Matrix.single, Matrix.of_apply]
      have hiff : (⟨i, (r', c')⟩ : ι) = ⟨i, (r, c)⟩ ↔ r = r' ∧ c = c' := by
        simp [eq_comm]
      simp [hiff]
    change (a i * (e.symm (Pi.single (⟨i, r, c⟩ : ι) (1 : ℂ))) i) r c = a i r r
    rw [hsymm]
    simp [Matrix.mul_apply, Matrix.single]
  simp_rw [hterm]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]

private lemma exists_conj_comm_iff {G : Type} [Group G] (x g : G) :
    (∃ y : G, IsConj g (x⁻¹ * y⁻¹ * x * y)) ↔
      ∃ a b : G, IsConj a x⁻¹ ∧ IsConj b x ∧ a * b = g := by
  constructor
  · rintro ⟨y, hconj⟩
    obtain ⟨c, hc⟩ := isConj_iff.mp hconj
    refine ⟨c⁻¹ * x⁻¹ * c, (c⁻¹ * y⁻¹) * x * (c⁻¹ * y⁻¹)⁻¹, ?_, ?_, ?_⟩
    · exact (isConj_iff.mpr ⟨c⁻¹, by simp⟩).symm
    · exact (isConj_iff.mpr ⟨c⁻¹ * y⁻¹, by simp⟩).symm
    · have hg : g = c⁻¹ * (x⁻¹ * y⁻¹ * x * y) * c := by
        rw [← hc]; group
      rw [hg]; group
  · rintro ⟨a, b, ha, hb, hab⟩
    obtain ⟨u, hu⟩ := isConj_iff.mp ha.symm
    obtain ⟨v, hv⟩ := isConj_iff.mp hb.symm
    refine ⟨v⁻¹ * u, ?_⟩
    rw [isConj_iff]
    refine ⟨u⁻¹, ?_⟩
    rw [← hab, ← hu, ← hv]
    group

private lemma exists_comm_iff_exists_conj_comm {G : Type} [Group G] (g : G) :
    (∃ x y : G, g = x⁻¹ * y⁻¹ * x * y) ↔
      ∃ x y : G, IsConj g (x⁻¹ * y⁻¹ * x * y) := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨x, y, IsConj.refl _⟩
  · rintro ⟨x, y, hconj⟩
    obtain ⟨c, hc⟩ := isConj_iff.mp hconj
    refine ⟨c⁻¹ * x * c, c⁻¹ * y * c, ?_⟩
    have hg : g = c⁻¹ * (x⁻¹ * y⁻¹ * x * y) * c := by
      rw [← hc]; group
    rw [hg]; group

private theorem main_proof (G : Type) [Group G] [Fintype G] (g : G) :
    (∀ x : G,
      (∃ y : G, IsConj g (x⁻¹ * y⁻¹ * x * y)) ↔
        (∑ᶠ χ : OMA.S_mo_267199.irrCharacters G,
          ((‖χ.1 x‖ : ℂ) ^ 2 * star (χ.1 g)) / χ.1 1) ≠ 0) ∧
    ((∃ x y : G, g = x⁻¹ * y⁻¹ * x * y) ↔
      (∑ᶠ χ : OMA.S_mo_267199.irrCharacters G, χ.1 g / χ.1 1) ≠ 0) := by
  classical
  have : NeZero (Nat.card G : ℂ) := ⟨by
    rw [Nat.cast_ne_zero]
    exact Nat.ne_of_gt Nat.card_pos⟩
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
  have : FiniteDimensional ℂ (MonoidAlgebra ℂ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  -- Define the n irreducible matrix representations from Wedderburn-Artin
  let M : ∀ i : Fin n, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ := fun i =>
    { toFun := fun h => e (MonoidAlgebra.single h 1) i
      map_one' := by
        have h1 : (MonoidAlgebra.single (1 : G) (1 : ℂ) : MonoidAlgebra ℂ G) = 1 := rfl
        rw [h1, map_one]; rfl
      map_mul' := fun a b => by
        have hmul : MonoidAlgebra.single (a * b) (1 : ℂ) =
            MonoidAlgebra.single a (1 : ℂ) * MonoidAlgebra.single b (1 : ℂ) := by
          rw [MonoidAlgebra.single_mul_single, one_mul]
        rw [hmul, map_mul]; rfl }
  let ρ : ∀ i : Fin n, Representation ℂ G (Fin (d i) → ℂ) := fun i =>
    { toFun := fun h => Matrix.toLin' (M i h)
      map_one' := by rw [map_one, Matrix.toLin'_one]; rfl
      map_mul' := fun a b => by rw [map_mul, Matrix.toLin'_mul]; rfl }
  let V : Fin n → FDRep ℂ G := fun i => FDRep.of (ρ i)
  have hchar : ∀ (i : Fin n) (h : G), (V i).character h = Matrix.trace (M i h) := by
    intro i h
    exact trace_toLin'_eq_matrix_trace (M i h)
  have hchar_one : ∀ i : Fin n, (V i).character 1 = (d i : ℂ) := by
    intro i
    rw [hchar, map_one, Matrix.trace_one, Fintype.card_fin]
  have hchar_inv : ∀ (i : Fin n) (h : G), (V i).character h⁻¹ = star ((V i).character h) := by
    intro i h
    rw [hchar, hchar]
    exact trace_inv_eq_star_trace (M i) h
  have hρ_alg : ∀ (i : Fin n) (u : MonoidAlgebra ℂ G),
      Representation.asAlgebraHom (V i).ρ u = Matrix.toLin' (e u i) := by
    intro i u
    rw [← monoidAlgebra_sum_repr u, map_sum, map_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [map_smul, Representation.asAlgebraHom_single_one, map_smul]
    change u.coeff h • Matrix.toLin' (M i h) = Matrix.toLin' (u.coeff h • M i h)
    rw [map_smul]
  -- Each V i is simple
  have hsimple : ∀ i : Fin n, Simple (V i) := by
    intro i
    have : NeZero (d i) := hd i
    rw [FDRep.simple_iff_end_is_rank_one]
    have hne : (𝟙 (V i) : V i ⟶ V i) ≠ 0 := by
      intro h0
      have hv : (𝟙 (V i) : V i ⟶ V i).hom.hom.hom (Pi.single (0 : Fin (d i)) (1 : ℂ)) = 0 := by
        rw [h0]; rfl
      have h1 : (Pi.single (0 : Fin (d i)) (1 : ℂ) : Fin (d i) → ℂ) 0 = 0 :=
        congr_fun hv 0
      simp at h1
    rw [finrank_eq_one_iff_of_nonzero' (𝟙 (V i)) hne]
    intro f
    let A : Matrix (Fin (d i)) (Fin (d i)) ℂ := LinearMap.toMatrix' f.hom.hom.hom
    have hcomm_G : ∀ h : G, A * M i h = M i h * A := by
      intro h
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, show Matrix.toLin' A = f.hom.hom.hom from
        Matrix.toLin'_toMatrix' _]
      exact congr_arg (fun φ => φ.hom.hom) (f.comm h)
    have hcomm_alg : ∀ u : MonoidAlgebra ℂ G, A * e u i = e u i * A := by
      intro u
      rw [← monoidAlgebra_sum_repr u, map_sum, Finset.sum_apply, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_smul]
      change A * (u.coeff h • M i h) = (u.coeff h • M i h) * A
      rw [Matrix.mul_smul, Matrix.smul_mul, hcomm_G h]
    have hcomm_all : ∀ B : Matrix (Fin (d i)) (Fin (d i)) ℂ, A * B = B * A := by
      intro B
      let u := e.symm (Pi.single i B)
      have hu : e u i = B := by simp [u]
      rw [← hu]
      exact hcomm_alg u
    obtain ⟨c, hc⟩ := matrix_center_eq_scalar A hcomm_all
    refine ⟨c, ?_⟩
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    have hlin : f.hom.hom.hom = c • LinearMap.id := by
      rw [← Matrix.toLin'_toMatrix' f.hom.hom.hom]
      change Matrix.toLin' A = c • LinearMap.id
      rw [hc, map_smul, Matrix.toLin'_one]
    exact hlin.symm
  -- Distinct indices give non-isomorphic representations, hence distinct characters
  have hchar_inj : Function.Injective (fun i : Fin n => (V i).character) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have : Simple (V i) := hsimple i
    have : Simple (V j) := hsimple j
    have horth := FDRep.char_orthonormal (V i) (V j)
    have horth_ii := FDRep.char_orthonormal (V i) (V i)
    rw [← hij] at horth
    rw [horth_ii] at horth
    simp only [Nonempty.intro (Iso.refl (V i)), ↓reduceIte] at horth
    have hiso : Nonempty (V i ≅ V j) := by
      by_contra hno
      simp [hno] at horth
    obtain ⟨φ⟩ := hiso
    let f_lin : (Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d j) → ℂ) := φ.hom.hom.hom.hom
    let z : MonoidAlgebra ℂ G := e.symm (Pi.single i (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ))
    have hφ_alg : ∀ u : MonoidAlgebra ℂ G,
        f_lin ∘ₗ Representation.asAlgebraHom (V i).ρ u =
          Representation.asAlgebraHom (V j).ρ u ∘ₗ f_lin := by
      intro u
      apply LinearMap.ext
      intro v
      rw [← monoidAlgebra_sum_repr u, map_sum, map_sum]
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_smul, map_smul, Representation.asAlgebraHom_single_one,
        Representation.asAlgebraHom_single_one]
      simp only [LinearMap.smul_apply, map_smul]
      congr 1
      have hfc := congr_arg (fun ψ => ψ.hom.hom v) (φ.hom.comm h)
      exact hfc
    have hzi : e z i = 1 := by simp [z]
    have hzj : e z j = 0 := by simp [z, Pi.single_eq_of_ne (Ne.symm hne)]
    have hz_eq := hφ_alg z
    rw [hρ_alg i z, hρ_alg j z, hzi, hzj, Matrix.toLin'_one, map_zero, LinearMap.comp_id,
      LinearMap.zero_comp] at hz_eq
    have : NeZero (d i) := hd i
    let v0 : Fin (d i) → ℂ := Pi.single 0 1
    have h0 : f_lin v0 = 0 := by
      have := congr_arg (fun l => l v0) hz_eq
      simp at this
      exact this
    have hv0 : v0 = 0 := by
      have hinv := congr_arg (fun ψ => ψ.hom.hom.hom v0) φ.hom_inv_id
      have h1 : φ.inv.hom.hom.hom (f_lin v0) = v0 := hinv
      rw [h0, map_zero] at h1
      exact h1.symm
    have : (1 : ℂ) = 0 := by
      have := congr_fun hv0 0
      simp [v0] at this
    exact one_ne_zero this
  -- Every simple FDRep ℂ G has character equal to (V i).character for some i
  have hchar_surj : ∀ (W : FDRep ℂ G), Simple W → ∃ i : Fin n, W.character = (V i).character := by
    intro W hW
    have hW_ne : ∃ w : W, w ≠ 0 := by
      by_contra hsub
      push Not at hsub
      have h0 : (𝟙 W : W ⟶ W) = 0 := by
        apply Action.Hom.ext
        apply FGModuleCat.hom_ext
        apply LinearMap.ext
        intro w
        exact hsub w
      have hne0 : (𝟙 W : W ⟶ W) ≠ 0 := by
        intro hz
        have := (FDRep.simple_iff_end_is_rank_one W).mp hW
        have hsubEnd : Subsingleton (W ⟶ W) := ⟨fun a b => by
          rw [← Category.comp_id a, ← Category.comp_id b, hz]; simp⟩
        rw [Module.finrank_zero_of_subsingleton] at this
        exact zero_ne_one this
      exact hne0 h0
    obtain ⟨w0, hw0⟩ := hW_ne
    -- Sum of all matrix units equals 1
    have hsum_one : ∑ i : Fin n, ∑ r : Fin (d i),
        e.symm (Pi.single i (Matrix.single r r (1 : ℂ))) = (1 : MonoidAlgebra ℂ G) := by
      simp_rw [← map_sum]
      apply e.injective
      rw [AlgEquiv.apply_symm_apply, map_one]
      ext i r c
      simp only [Finset.sum_apply, Pi.one_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, Matrix.sum_apply, Matrix.single, Matrix.of_apply]
        by_cases hrc : r = c
        · subst hrc
          rw [Finset.sum_eq_single r]
          · simp
          · intro b _ hb; simp [hb]
          · intro hr; exact (hr (Finset.mem_univ r)).elim
        · simp [hrc]
      · intro j _ hji
        simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hex : ∃ (i : Fin n) (r : Fin (d i)),
        Representation.asAlgebraHom W.ρ
          (e.symm (Pi.single i (Matrix.single r r (1 : ℂ)))) w0 ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 : Representation.asAlgebraHom W.ρ (1 : MonoidAlgebra ℂ G) w0 = 0 := by
        rw [← hsum_one, map_sum]
        simp only [LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_sum, LinearMap.sum_apply]
        exact Finset.sum_eq_zero fun r _ => hall i r
      rw [map_one] at h1
      exact hw0 h1
    obtain ⟨i, r, hir⟩ := hex
    let u_mat : Fin (d i) → MonoidAlgebra ℂ G := fun k =>
      e.symm (Pi.single i (Matrix.single k r (1 : ℂ)))
    let φ_lin : (Fin (d i) → ℂ) →ₗ[ℂ] W :=
      { toFun := fun v => ∑ k : Fin (d i), v k • (Representation.asAlgebraHom W.ρ (u_mat k) w0)
        map_add' := fun v1 v2 => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
    have hφ_comm : ∀ h : G, φ_lin ∘ₗ (V i).ρ h = W.ρ h ∘ₗ φ_lin := by
      intro h
      ext k
      simp only [LinearMap.comp_apply, LinearMap.single_apply]
      have hbasis_mul : MonoidAlgebra.single h (1 : ℂ) * u_mat k =
          ∑ l : Fin (d i), (M i h l k) • u_mat l := by
        apply e.injective
        rw [map_mul, map_sum]
        ext j a b
        simp only [Pi.mul_apply, Finset.sum_apply, map_smul, Pi.smul_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul]
        by_cases hji : j = i
        · subst hji
          simp only [u_mat, AlgEquiv.apply_symm_apply, Pi.single_eq_same, Matrix.mul_apply,
            Matrix.single, Matrix.of_apply]
          have hL : ∑ x : Fin (d j), e (MonoidAlgebra.single h 1) j a x *
              (if k = x ∧ r = b then (1 : ℂ) else 0) =
              if r = b then M j h a k else 0 := by
            by_cases hrb : r = b
            · subst hrb
              rw [Finset.sum_eq_single k]
              · simp [M]
              · intro x _ hxk; simp [Ne.symm hxk]
              · intro hk; exact (hk (Finset.mem_univ k)).elim
            · simp [hrb]
          have hR : ∑ l : Fin (d j), M j h l k * (if l = a ∧ r = b then (1 : ℂ) else 0) =
              if r = b then M j h a k else 0 := by
            by_cases hrb : r = b
            · subst hrb
              rw [Finset.sum_eq_single a]
              · simp
              · intro l _ hla; simp [hla]
              · intro ha; exact (ha (Finset.mem_univ a)).elim
            · simp [hrb]
          rw [hL, hR]
        · simp [u_mat, Pi.single_eq_of_ne hji]
      change φ_lin (M i h *ᵥ Pi.single k (1 : ℂ)) = W.ρ h (φ_lin (Pi.single k (1 : ℂ)))
      have hLHS : φ_lin (M i h *ᵥ Pi.single k (1 : ℂ)) =
          ∑ l : Fin (d i), M i h l k • Representation.asAlgebraHom W.ρ (u_mat l) w0 := by
        simp only [φ_lin, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hRHS : W.ρ h (φ_lin (Pi.single k (1 : ℂ))) =
          ∑ l : Fin (d i), M i h l k • Representation.asAlgebraHom W.ρ (u_mat l) w0 := by
        have hk : φ_lin (Pi.single k (1 : ℂ)) = Representation.asAlgebraHom W.ρ (u_mat k) w0 := by
          simp only [φ_lin, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk; simp [Pi.single_eq_of_ne hlk]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        rw [hk, ← Representation.asAlgebraHom_single_one W.ρ h]
        change (Representation.asAlgebraHom W.ρ (MonoidAlgebra.single h 1) *
          Representation.asAlgebraHom W.ρ (u_mat k)) w0 = _
        rw [← map_mul, hbasis_mul, map_sum]
        simp [LinearMap.sum_apply]
      rw [hLHS, hRHS]
    let φ : V i ⟶ W :=
      { hom := FGModuleCat.ofHom φ_lin
        comm := fun h => by
          apply FGModuleCat.hom_ext
          exact hφ_comm h }
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have hv : φ.hom.hom.hom (Pi.single r (1 : ℂ)) = 0 := by rw [h0]; rfl
      have hval : φ.hom.hom.hom (Pi.single r (1 : ℂ)) =
          Representation.asAlgebraHom W.ρ (u_mat r) w0 := by
        change φ_lin (Pi.single r (1 : ℂ)) = _
        simp only [φ_lin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hkr; simp [Pi.single_eq_of_ne hkr]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      rw [hval] at hv
      exact hir hv
    have : Simple (V i) := hsimple i
    have : IsIso φ := isIso_of_hom_simple hφ_ne
    exact ⟨i, (FDRep.char_iso (asIso φ)).symm⟩
  -- Bijection between Fin n and irrCharacters G
  let irrEquiv : Fin n ≃ OMA.S_mo_267199.irrCharacters G :=
    Equiv.ofBijective
      (fun i => ⟨(V i).character, ⟨V i, hsimple i, rfl⟩⟩)
      ⟨fun i j h => hchar_inj (congr_arg Subtype.val h),
       fun ⟨χ, W, hW, hWχ⟩ => by
         obtain ⟨i, hi⟩ := hchar_surj W hW
         exact ⟨i, Subtype.ext (hi.symm.trans hWχ)⟩⟩
  have : Fintype (OMA.S_mo_267199.irrCharacters G) := Fintype.ofEquiv (Fin n) irrEquiv
  have hfinsum_eq : ∀ f : (G → ℂ) → ℂ,
      (∑ᶠ χ : OMA.S_mo_267199.irrCharacters G, f χ.1) = ∑ i : Fin n, f ((V i).character) := by
    intro f
    rw [finsum_eq_sum_of_fintype]
    exact Fintype.sum_equiv irrEquiv.symm _ _ fun χ => by
      congr 1
      exact (congr_arg Subtype.val (irrEquiv.apply_symm_apply χ)).symm
  -- Now prove the exact Frobenius trace identity for every x : G
  let C : G → Finset G := fun z => Finset.univ.filter (fun w => IsConj w z)
  let K : G → MonoidAlgebra ℂ G := fun z => ∑ w ∈ C z, MonoidAlgebra.single w (1 : ℂ)
  have hC_card_inv : ∀ z : G, (C z⁻¹).card = (C z).card := by
    intro z
    refine Finset.card_bij (fun w _ => w⁻¹) ?_ ?_ ?_
    · intro w hw
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      obtain ⟨c, hc⟩ := isConj_iff.mp hw
      rw [isConj_iff]
      refine ⟨c, ?_⟩
      calc c * w⁻¹ * c⁻¹ = (c * w * c⁻¹)⁻¹ := by group
        _ = (z⁻¹)⁻¹ := by rw [hc]
        _ = z := inv_inv z
    · intro a _ b _ hab; exact inv_injective hab
    · intro w hw
      refine ⟨w⁻¹, ?_, inv_inv w⟩
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      obtain ⟨c, hc⟩ := isConj_iff.mp hw
      rw [isConj_iff]
      refine ⟨c, ?_⟩
      calc c * w⁻¹ * c⁻¹ = (c * w * c⁻¹)⁻¹ := by group
        _ = z⁻¹ := by rw [hc]
  have hC_pos : ∀ z : G, 0 < (C z).card := fun z =>
    Finset.card_pos.mpr ⟨z, by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact IsConj.refl z⟩
  have hK_scalar : ∀ (z : G) (i : Fin n),
      e (K z) i = (((C z).card : ℂ) * (V i).character z / (d i : ℂ)) •
        (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
    intro z i
    have : NeZero (d i) := hd i
    have hK_comm_G : ∀ h : G, MonoidAlgebra.single h (1 : ℂ) * K z =
        K z * MonoidAlgebra.single h (1 : ℂ) := by
      intro h
      simp only [K, Finset.mul_sum, Finset.sum_mul, MonoidAlgebra.single_mul_single, one_mul]
      refine Finset.sum_bij (fun w _ => h * w * h⁻¹) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact (isConj_iff.mpr ⟨h, rfl⟩).symm.trans hw
      · intro a _ b _ hab
        have := congr_arg (fun t => h⁻¹ * t * h) hab
        simpa [mul_assoc] using this
      · intro w hw
        refine ⟨h⁻¹ * w * h, ?_, by group⟩
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact (isConj_iff.mpr ⟨h⁻¹, by simp [mul_assoc]⟩).symm.trans hw
      · intro w _
        simp [mul_assoc]
    have hK_comm_all : ∀ B : Matrix (Fin (d i)) (Fin (d i)) ℂ, e (K z) i * B = B * e (K z) i := by
      intro B
      let u := e.symm (Pi.single i B)
      have hu : e u i = B := by simp [u]
      rw [← hu]
      have hKu : K z * u = u * K z := by
        rw [← monoidAlgebra_sum_repr u, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hK_comm_G h]
      have := congr_fun (congr_arg e hKu) i
      simpa using this
    obtain ⟨c, hc⟩ := matrix_center_eq_scalar (e (K z) i) hK_comm_all
    have htr : Matrix.trace (e (K z) i) = ((C z).card : ℂ) * (V i).character z := by
      simp only [K, map_sum, Finset.sum_apply, Matrix.trace_sum]
      have hterm : ∀ w ∈ C z, Matrix.trace (e (MonoidAlgebra.single w 1) i) = (V i).character z := by
        intro w hw
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨h, hh⟩ := isConj_iff.mp hw
        rw [show Matrix.trace (e (MonoidAlgebra.single w 1) i) = (V i).character w from
          (hchar i w).symm, ← hh, FDRep.char_conj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have htr2 : Matrix.trace (e (K z) i) = c * (d i : ℂ) := by
      rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hdi : (d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (d i))
    have hc_eq : c = ((C z).card : ℂ) * (V i).character z / (d i : ℂ) := by
      rw [eq_div_iff hdi, ← htr2, htr]
    rw [hc, hc_eq]
  -- Exact count N(x) = #{(a, b) ∈ C x⁻¹ × C x | a * b = g}
  let N : G → ℕ := fun x => ((C x⁻¹ ×ˢ C x).filter (fun p => p.1 * p.2 = g)).card
  have hFrob : ∀ x : G,
      (Fintype.card G : ℂ) * (N x : ℂ) =
        ((C x).card : ℂ) ^ 2 *
          ∑ i : Fin n, ((‖(V i).character x‖ : ℂ) ^ 2 * star ((V i).character g)) /
            (V i).character 1 := by
    intro x
    let u : MonoidAlgebra ℂ G := K x⁻¹ * K x * MonoidAlgebra.single g⁻¹ (1 : ℂ)
    have hside1 : LinearMap.trace ℂ (MonoidAlgebra ℂ G) (LinearMap.mulLeft ℂ u) =
        (Fintype.card G : ℂ) * (N x : ℂ) := by
      rw [trace_mulLeft_monoidAlgebra u]
      congr 1
      have hu1 : u.coeff 1 = (N x : ℂ) := by
        simp only [u, K, Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul,
          MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        have hsum_prod : (∑ a ∈ C x⁻¹, ∑ b ∈ C x, if a * b * g⁻¹ = 1 then (1 : ℂ) else 0) =
            ∑ p ∈ C x⁻¹ ×ˢ C x, if p.1 * p.2 = g then (1 : ℂ) else 0 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hiff : a * b * g⁻¹ = 1 ↔ a * b = g := by
            constructor
            · intro h; calc a * b = a * b * g⁻¹ * g := by group
                _ = 1 * g := by rw [h]
                _ = g := one_mul g
            · intro h; rw [h, mul_inv_cancel]
          simp [hiff]
        rw [Finset.sum_comm, hsum_prod, Finset.sum_boole]
      exact hu1
    have hside2 : LinearMap.trace ℂ (MonoidAlgebra ℂ G) (LinearMap.mulLeft ℂ u) =
        ((C x).card : ℂ) ^ 2 *
          ∑ i : Fin n, ((‖(V i).character x‖ : ℂ) ^ 2 * star ((V i).character g)) /
            (V i).character 1 := by
      have hconj : e.toLinearEquiv.conj (LinearMap.mulLeft ℂ u) = LinearMap.mulLeft ℂ (e u) := by
        ext a
        simp [LinearEquiv.conj_apply]
      rw [← LinearMap.trace_conj' (LinearMap.mulLeft ℂ u) e.toLinearEquiv, hconj,
        trace_mulLeft_pi_matrix d (e u), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : NeZero (d i) := hd i
      have hdi : (d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (d i))
      have heu : e u i =
          ((((C x⁻¹).card : ℂ) * (V i).character x⁻¹ / (d i : ℂ)) *
            (((C x).card : ℂ) * (V i).character x / (d i : ℂ))) • M i g⁻¹ := by
        simp only [u, map_mul, Pi.mul_apply, hK_scalar x⁻¹ i, hK_scalar x i]
        change (_ • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) *
            (_ • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) * M i g⁻¹ = _
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        rw [mul_comm]
      rw [heu, Matrix.trace_smul, smul_eq_mul, ← hchar i g⁻¹, hchar_inv i g, hchar_inv i x,
        hchar_one i, hC_card_inv x]
      have hnorm : star ((V i).character x) * (V i).character x = (‖(V i).character x‖ : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul']
      field_simp [hdi]
      rw [← hnorm]
      ring
    rw [← hside1, hside2]
  have hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Part (A)
  have hA : ∀ x : G,
      (∃ y : G, IsConj g (x⁻¹ * y⁻¹ * x * y)) ↔
        (∑ᶠ χ : OMA.S_mo_267199.irrCharacters G,
          ((‖χ.1 x‖ : ℂ) ^ 2 * star (χ.1 g)) / χ.1 1) ≠ 0 := by
    intro x
    rw [hfinsum_eq (fun χ => ((‖χ x‖ : ℂ) ^ 2 * star (χ g)) / χ 1), exists_conj_comm_iff]
    have hCx_ne : ((C x).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hC_pos x))
    have hN_iff : (∃ a b : G, IsConj a x⁻¹ ∧ IsConj b x ∧ a * b = g) ↔ N x ≠ 0 := by
      simp only [N, ne_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
        Finset.mem_filter, Finset.mem_product, C, Finset.mem_univ, true_and]
      push Not
      constructor
      · rintro ⟨a, b, ha, hb, hab⟩; exact ⟨(a, b), ⟨ha, hb⟩, hab⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩; exact ⟨a, b, ha, hb, hab⟩
    rw [hN_iff]
    have hF := hFrob x
    constructor
    · intro hN hsum
      rw [hsum, mul_zero] at hF
      rcases mul_eq_zero.mp hF with h1 | h2
      · exact hG_ne h1
      · exact hN (Nat.cast_eq_zero.mp h2)
    · intro hsum hN
      rw [hN, Nat.cast_zero, mul_zero] at hF
      rcases mul_eq_zero.mp hF.symm with h1 | h2
      · exact hCx_ne (eq_zero_of_pow_eq_zero h1)
      · exact hsum h2
  -- Part (B)
  have hB : (∃ x y : G, g = x⁻¹ * y⁻¹ * x * y) ↔
      (∑ᶠ χ : OMA.S_mo_267199.irrCharacters G, χ.1 g / χ.1 1) ≠ 0 := by
    rw [hfinsum_eq (fun χ => χ g / χ 1), exists_comm_iff_exists_conj_comm]
    -- Sum N x / |C x|^2 over all x : G
    have hsum_B : ((∑ x : G, (N x : ℝ) / ((C x).card : ℝ) ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin n, star ((V i).character g) / (V i).character 1 := by
      push_cast
      have hterm : ∀ x : G, (N x : ℂ) / ((C x).card : ℂ) ^ 2 =
          (Fintype.card G : ℂ)⁻¹ *
            ∑ i : Fin n, ((‖(V i).character x‖ : ℂ) ^ 2 * star ((V i).character g)) /
              (V i).character 1 := by
        intro x
        have hCx_ne : ((C x).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hC_pos x))
        have hF := hFrob x
        field_simp [hG_ne, hCx_ne]
        linear_combination hF
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : Simple (V i) := hsimple i
      have horth := FDRep.char_orthonormal (V i) (V i)
      simp only [Nonempty.intro (Iso.refl (V i)), ↓reduceIte] at horth
      have horth' : (Fintype.card G : ℂ)⁻¹ * ∑ x : G, (‖(V i).character x‖ : ℂ) ^ 2 = 1 := by
        rw [Fintype.card_eq_nat_card]
        convert horth using 2
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hchar_inv i x, Complex.star_def, Complex.mul_conj']
      have hfac : (Fintype.card G : ℂ)⁻¹ *
          ∑ x : G, ((‖(V i).character x‖ : ℂ) ^ 2 * star ((V i).character g)) / (V i).character 1 =
          ((Fintype.card G : ℂ)⁻¹ * ∑ x : G, (‖(V i).character x‖ : ℂ) ^ 2) *
            (star ((V i).character g) / (V i).character 1) := by
        simp_rw [mul_div_assoc, ← Finset.sum_mul, mul_assoc]
      rw [hfac, horth', one_mul]
    have hstar : star (∑ i : Fin n, star ((V i).character g) / (V i).character 1) =
        ∑ i : Fin n, (V i).character g / (V i).character 1 := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_div₀, star_star, hchar_one i, Complex.star_def, Complex.conj_natCast]
    have hnonneg : ∀ x : G, 0 ≤ (N x : ℝ) / ((C x).card : ℝ) ^ 2 := fun x =>
      div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hiff_real : (∑ x : G, (N x : ℝ) / ((C x).card : ℝ) ^ 2) ≠ 0 ↔ ∃ x : G, N x ≠ 0 := by
      rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnonneg x)]
      push Not
      constructor
      · rintro ⟨x, _, hx⟩
        refine ⟨x, fun hNx => hx ?_⟩
        simp [hNx]
      · rintro ⟨x, hNx⟩
        refine ⟨x, Finset.mem_univ x, ?_⟩
        exact div_ne_zero (Nat.cast_ne_zero.mpr hNx)
          (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hC_pos x))))
    have hex_iff : (∃ x y : G, IsConj g (x⁻¹ * y⁻¹ * x * y)) ↔ ∃ x : G, N x ≠ 0 := by
      constructor
      · rintro ⟨x, y, hy⟩
        have hx := (exists_conj_comm_iff x g).mp ⟨y, hy⟩
        refine ⟨x, ?_⟩
        simp only [N, ne_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
          Finset.mem_filter, Finset.mem_product, C, Finset.mem_univ, true_and]
        push Not
        obtain ⟨a, b, ha, hb, hab⟩ := hx
        exact ⟨(a, b), ⟨ha, hb⟩, hab⟩
      · rintro ⟨x, hNx⟩
        simp only [N, ne_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
          Finset.mem_filter, Finset.mem_product, C, Finset.mem_univ, true_and] at hNx
        push Not at hNx
        obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hNx
        obtain ⟨y, hy⟩ := (exists_conj_comm_iff x g).mpr ⟨a, b, ha, hb, hab⟩
        exact ⟨x, y, hy⟩
    rw [hex_iff, ← hiff_real, ← Complex.ofReal_ne_zero, hsum_B, ← star_ne_zero, hstar]
  exact ⟨hA, hB⟩

end MO267199Proof

theorem OMA.solution : type_of% @OMA.S_mo_267199.main :=
  MO267199Proof.main_proof
