import OMAReductions.R_arxiv_1902_02008_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Gauss genus theory bound for the 2-torsion of class groups of quadratic number fields

We prove `OMA.R_arxiv_1902_02008_R1.H1`: for every ε > 0 there exists C > 0 such that
every quadratic number field K satisfies |Cl(K)[2]| ≤ C * |discr K| ^ ε.

The proof combines:
1. Direct construction of the nontrivial quadratic conjugation automorphism σ on K and
   its restriction σ_O on 𝓞 K, with x + σ x = Tr(x) and x * σ x = N(x).
2. The exact 2x2 discriminant identity discr K = (x * σ_O y - y * σ_O x) ^ 2 in 𝓞 K.
3. Elementary classification of every nonzero prime ideal P of 𝓞 K into inert, ramified
   (with p dividing discr K), or split (with conjIdeal P ≠ P and P * conjIdeal P = (p)).
4. Bound |S| ≤ 2 ^ ω(|discr K|) on the set S of classes represented by σ_O-invariant
   nonzero integral ideals, proved by strong induction on ideal norm.
5. Integral Hilbert 90 step showing |Cl(K)[2]| ≤ 2 * |S|, hence
   |Cl(K)[2]| ≤ 2 * 2 ^ ω(|discr K|).
6. Elementary divisor bound 2 ^ ω(m) ≤ C_ε * m ^ ε for all m ≥ 1.
-/

namespace OMA.GaussGenus

open scoped NumberField nonZeroDivisors

section Conjugation

private lemma exists_notMem_range_algebraMap
    (K : Type) [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2) :
    ∃ θ : K, ∀ q : ℚ, algebraMap ℚ K q ≠ θ := by
  by_contra hall
  push Not at hall
  have hle : (⊤ : Submodule ℚ K) ≤ Submodule.span ℚ ({(1 : K)} : Set K) := by
    intro x _
    obtain ⟨q, rfl⟩ := hall x
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ q (Submodule.subset_span (Set.mem_singleton 1))
  have hfin1 : Module.finrank ℚ K ≤ Module.finrank ℚ (Submodule.span ℚ ({(1 : K)} : Set K)) := by
    calc Module.finrank ℚ K
        = Module.finrank ℚ (⊤ : Submodule ℚ K) := (finrank_top ℚ K).symm
      _ ≤ Module.finrank ℚ (Submodule.span ℚ ({(1 : K)} : Set K)) := Submodule.finrank_mono hle
  have hfin2 : Module.finrank ℚ (Submodule.span ℚ ({(1 : K)} : Set K)) ≤ 1 := by
    have hcard := finrank_span_le_card (R := ℚ) ({(1 : K)} : Set K)
    simpa using hcard
  omega

private lemma exists_quadratic_conj
    (K : Type) [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2) :
    ∃ σ : K ≃ₐ[ℚ] K,
      (∀ x : K, σ (σ x) = x) ∧
      (∃ x : K, σ x ≠ x) ∧
      (∀ x : K, x + σ x = algebraMap ℚ K (Algebra.trace ℚ K x)) ∧
      (∀ x : K, x * σ x = algebraMap ℚ K (Algebra.norm ℚ x)) := by
  obtain ⟨θ, hθ⟩ := exists_notMem_range_algebraMap K hdeg
  let v : Fin 2 → K := ![1, θ]
  have hv_ind : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hθeq : θ = algebraMap ℚ K (-g 0 / g 1) := by
        rw [Algebra.algebraMap_eq_smul_one]
        have hstep : g 1 • θ = (-g 0) • (1 : K) := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hg
        have hmul : (g 1)⁻¹ • (g 1 • θ) = (g 1)⁻¹ • ((-g 0) • (1 : K)) :=
          congrArg ((g 1)⁻¹ • ·) hstep
        rw [inv_smul_smul₀ h1, smul_smul, inv_mul_eq_div] at hmul
        exact hmul
      exact hθ (-g 0 / g 1) hθeq.symm
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hg
      rw [← Algebra.algebraMap_eq_smul_one] at hg
      exact (algebraMap ℚ K).injective (by simpa using hg)
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  let B : Module.Basis (Fin 2) ℚ K :=
    basisOfLinearIndependentOfCardEqFinrank hv_ind (by rw [Fintype.card_fin, hdeg])
  have hB0 : B 0 = 1 := by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank, v]
  have hB1 : B 1 = θ := by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank, v]
  have hrepr_eq : ∀ x : K, x = B.repr x 0 • (1 : K) + B.repr x 1 • θ := by
    intro x
    have h := (B.sum_repr x).symm
    rw [Fin.sum_univ_two, hB0, hB1] at h
    exact h
  have hrepr_lin : ∀ a b : ℚ,
      B.repr (a • (1 : K) + b • θ) 0 = a ∧ B.repr (a • (1 : K) + b • θ) 1 = b := by
    intro a b
    rw [← hB0, ← hB1]
    simp
  let c₀ : ℚ := B.repr (θ * θ) 0
  let c₁ : ℚ := B.repr (θ * θ) 1
  have hθ_sq : θ * θ = c₀ • (1 : K) + c₁ • θ := hrepr_eq (θ * θ)
  let f : K → K := fun x => (B.repr x 0 + B.repr x 1 * c₁) • (1 : K) + (-B.repr x 1) • θ
  have hf_lin : ∀ a b : ℚ, f (a • (1 : K) + b • θ) = (a + b * c₁) • (1 : K) + (-b) • θ := by
    intro a b
    dsimp only [f]
    rw [(hrepr_lin a b).1, (hrepr_lin a b).2]
  have hf_invol : ∀ x : K, f (f x) = x := by
    intro x
    have h1 : f x = (B.repr x 0 + B.repr x 1 * c₁) • (1 : K) + (-B.repr x 1) • θ := rfl
    rw [h1, hf_lin]
    have h2 : B.repr x 0 + B.repr x 1 * c₁ + -B.repr x 1 * c₁ = B.repr x 0 := by ring
    rw [h2, neg_neg]
    exact (hrepr_eq x).symm
  have hf_add : ∀ x y : K, f (x + y) = f x + f y := by
    intro x y
    dsimp only [f]
    simp only [map_add, Finsupp.add_apply, Algebra.smul_def, mul_one, map_mul, map_neg]
    ring
  have hmul_expand : ∀ a₁ b₁ a₂ b₂ : ℚ,
      (a₁ • (1 : K) + b₁ • θ) * (a₂ • (1 : K) + b₂ • θ) =
        (a₁ * a₂ + b₁ * b₂ * c₀) • (1 : K) + (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * c₁) • θ := by
    intro a₁ b₁ a₂ b₂
    simp only [Algebra.smul_def, mul_one]
    have hθ_sq' : θ * θ = algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * θ := by
      simpa [Algebra.smul_def] using hθ_sq
    calc (algebraMap ℚ K a₁ + algebraMap ℚ K b₁ * θ) *
          (algebraMap ℚ K a₂ + algebraMap ℚ K b₂ * θ)
        = algebraMap ℚ K a₁ * algebraMap ℚ K a₂ +
          (algebraMap ℚ K a₁ * algebraMap ℚ K b₂ + algebraMap ℚ K b₁ * algebraMap ℚ K a₂) * θ +
          algebraMap ℚ K b₁ * algebraMap ℚ K b₂ * (θ * θ) := by ring
      _ = algebraMap ℚ K a₁ * algebraMap ℚ K a₂ +
          (algebraMap ℚ K a₁ * algebraMap ℚ K b₂ + algebraMap ℚ K b₁ * algebraMap ℚ K a₂) * θ +
          algebraMap ℚ K b₁ * algebraMap ℚ K b₂ * (algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * θ) := by
            rw [hθ_sq']
      _ = algebraMap ℚ K (a₁ * a₂ + b₁ * b₂ * c₀) +
          algebraMap ℚ K (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * c₁) * θ := by
            simp only [map_add, map_mul]
            ring
  have hf_mul : ∀ x y : K, f (x * y) = f x * f y := by
    intro x y
    have hx := hrepr_eq x
    have hy := hrepr_eq y
    set a₁ := B.repr x 0
    set b₁ := B.repr x 1
    set a₂ := B.repr y 0
    set b₂ := B.repr y 1
    rw [hx, hy, hmul_expand, hf_lin, hf_lin, hf_lin, hmul_expand]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hf_commutes : ∀ q : ℚ, f (algebraMap ℚ K q) = algebraMap ℚ K q := by
    intro q
    rw [Algebra.algebraMap_eq_smul_one]
    have hq : q • (1 : K) = q • (1 : K) + (0 : ℚ) • θ := by simp
    rw [hq, hf_lin]
    simp
  let σ : K ≃ₐ[ℚ] K :=
    { toFun := f
      invFun := f
      left_inv := hf_invol
      right_inv := hf_invol
      map_mul' := hf_mul
      map_add' := hf_add
      commutes' := hf_commutes }
  refine ⟨σ, hf_invol, ?_, ?_, ?_⟩
  · refine ⟨θ, ?_⟩
    intro hfix
    have hθf : f θ = c₁ • (1 : K) + (-1 : ℚ) • θ := by
      have h1 : θ = (0 : ℚ) • (1 : K) + (1 : ℚ) • θ := by simp
      rw [h1, hf_lin]
      simp
    have hfix' : c₁ • (1 : K) + (-1 : ℚ) • θ = θ := hθf.symm.trans hfix
    have h2θ : (2 : ℚ) • θ = c₁ • (1 : K) := by
      have hstep : θ + θ = c₁ • (1 : K) := by
        calc θ + θ = (c₁ • (1 : K) + (-1 : ℚ) • θ) + θ := by rw [hfix']
          _ = c₁ • (1 : K) := by rw [neg_smul, one_smul]; abel
      rw [two_smul]
      exact hstep
    have hθq : algebraMap ℚ K (c₁ / 2) = θ := by
      rw [Algebra.algebraMap_eq_smul_one]
      have hmul : (2 : ℚ)⁻¹ • ((2 : ℚ) • θ) = (2 : ℚ)⁻¹ • (c₁ • (1 : K)) :=
        congrArg ((2 : ℚ)⁻¹ • ·) h2θ
      rw [inv_smul_smul₀ (by norm_num : (2 : ℚ) ≠ 0), smul_smul, inv_mul_eq_div] at hmul
      exact hmul.symm
    exact hθ (c₁ / 2) hθq
  · intro x
    have hx := hrepr_eq x
    set a := B.repr x 0
    set b := B.repr x 1
    have h00 : Algebra.leftMulMatrix B x 0 0 = a := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hB0, mul_one]
    have h11 : Algebra.leftMulMatrix B x 1 1 = a + b * c₁ := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hB1, hx]
      have hmul : (a • (1 : K) + b • θ) * θ = (b * c₀) • (1 : K) + (a + b * c₁) • θ := by
        have h1 := hmul_expand a b 0 1
        simpa using h1
      rw [hmul, (hrepr_lin (b * c₀) (a + b * c₁)).2]
    have htr : Algebra.trace ℚ K x = 2 * a + b * c₁ := by
      rw [Algebra.trace_eq_matrix_trace B x, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
        Matrix.diag_apply, h00, h11]
      ring
    rw [htr, Algebra.algebraMap_eq_smul_one]
    change x + f x = (2 * a + b * c₁) • (1 : K)
    rw [hx, hf_lin]
    rw [show (2 * a + b * c₁) • (1 : K) = a • (1 : K) + (a + b * c₁) • (1 : K) by
      rw [← add_smul]; congr 1; ring]
    rw [neg_smul]
    abel
  · intro x
    have hx := hrepr_eq x
    set a := B.repr x 0
    set b := B.repr x 1
    have h00 : Algebra.leftMulMatrix B x 0 0 = a := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hB0, mul_one]
    have h10 : Algebra.leftMulMatrix B x 1 0 = b := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hB0, mul_one]
    have hxθ : (a • (1 : K) + b • θ) * θ = (b * c₀) • (1 : K) + (a + b * c₁) • θ := by
      have h1 := hmul_expand a b 0 1
      simpa using h1
    have h01 : Algebra.leftMulMatrix B x 0 1 = b * c₀ := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hB1, hx, hxθ, (hrepr_lin (b * c₀) (a + b * c₁)).1]
    have h11 : Algebra.leftMulMatrix B x 1 1 = a + b * c₁ := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hB1, hx, hxθ, (hrepr_lin (b * c₀) (a + b * c₁)).2]
    have hnm : Algebra.norm ℚ x = a * (a + b * c₁) - b * c₀ * b := by
      rw [Algebra.norm_eq_matrix_det B x, Matrix.det_fin_two, h00, h11, h01, h10]
    rw [hnm, Algebra.algebraMap_eq_smul_one]
    change x * f x = (a * (a + b * c₁) - b * c₀ * b) • (1 : K)
    rw [hx, hf_lin, hmul_expand]
    have hcoeff1 : a * (a + b * c₁) + b * -b * c₀ = a * (a + b * c₁) - b * c₀ * b := by ring
    have hcoeff2 : a * -b + b * (a + b * c₁) + b * -b * c₁ = 0 := by ring
    rw [hcoeff1, hcoeff2, zero_smul, add_zero]

private lemma exists_ringOfIntegers_conj
    (K : Type) [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2) :
    ∃ σ_O : 𝓞 K ≃+* 𝓞 K,
      (∀ x : 𝓞 K, σ_O (σ_O x) = x) ∧
      (∃ t : 𝓞 K, σ_O t ≠ t) ∧
      (∀ x : 𝓞 K, x + σ_O x = (Algebra.trace ℤ (𝓞 K) x : 𝓞 K)) ∧
      (∀ x : 𝓞 K, x * σ_O x = (Algebra.norm ℤ x : 𝓞 K)) := by
  obtain ⟨σ, hσ_invol, ⟨θ, hθ_ne⟩, hσ_add, hσ_mul⟩ := exists_quadratic_conj K hdeg
  let σ_O : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hcoe : ∀ x : 𝓞 K, (σ_O x : K) = σ (x : K) := fun x => rfl
  refine ⟨σ_O, ?_, ?_, ?_, ?_⟩
  · intro x
    apply NumberField.RingOfIntegers.ext
    rw [hcoe, hcoe, hσ_invol]
  · obtain ⟨a, b, hb, hθ_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) θ
    by_cases ha : σ_O a ≠ a
    · exact ⟨a, ha⟩
    · push Not at ha
      refine ⟨b, ?_⟩
      intro hb_fix
      apply hθ_ne
      have haK : σ (a : K) = (a : K) := by rw [← hcoe, ha]
      have hbK : σ (b : K) = (b : K) := by rw [← hcoe, hb_fix]
      rw [← hθ_eq, map_div₀, haK, hbK]
  · intro x
    apply NumberField.RingOfIntegers.ext
    change (x : K) + (σ_O x : K) = ((Algebra.trace ℤ (𝓞 K) x : 𝓞 K) : K)
    rw [hcoe, hσ_add (x : K), ← Algebra.coe_trace_int x]
    simp
  · intro x
    apply NumberField.RingOfIntegers.ext
    change (x : K) * (σ_O x : K) = ((Algebra.norm ℤ x : 𝓞 K) : K)
    rw [hcoe, hσ_mul (x : K), ← Algebra.coe_norm_int x]
    simp

private lemma exists_discr_eq_sq
    (K : Type) [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2)
    (σ_O : 𝓞 K ≃+* 𝓞 K)
    (hσ_add : ∀ x : 𝓞 K, x + σ_O x = (Algebra.trace ℤ (𝓞 K) x : 𝓞 K)) :
    ∃ x y : 𝓞 K, (NumberField.discr K : 𝓞 K) = (x * σ_O y - y * σ_O x) ^ 2 := by
  let b₀ := NumberField.RingOfIntegers.basis K
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← Module.finrank_eq_card_basis b₀, NumberField.RingOfIntegers.rank, hdeg]
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let b : Module.Basis (Fin 2) ℤ (𝓞 K) := b₀.reindex e
  have hdiscr : NumberField.discr K = Algebra.discr ℤ b :=
    (NumberField.discr_eq_discr K b).symm
  refine ⟨b 0, b 1, ?_⟩
  have hdet : NumberField.discr K =
      Algebra.trace ℤ (𝓞 K) (b 0 * b 0) * Algebra.trace ℤ (𝓞 K) (b 1 * b 1) -
      Algebra.trace ℤ (𝓞 K) (b 0 * b 1) * Algebra.trace ℤ (𝓞 K) (b 1 * b 0) := by
    rw [hdiscr, Algebra.discr_def, Matrix.det_fin_two]
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  have hcast : (NumberField.discr K : 𝓞 K) =
      (Algebra.trace ℤ (𝓞 K) (b 0 * b 0) : 𝓞 K) * (Algebra.trace ℤ (𝓞 K) (b 1 * b 1) : 𝓞 K) -
      (Algebra.trace ℤ (𝓞 K) (b 0 * b 1) : 𝓞 K) * (Algebra.trace ℤ (𝓞 K) (b 1 * b 0) : 𝓞 K) := by
    exact_mod_cast hdet
  rw [hcast, ← hσ_add, ← hσ_add, ← hσ_add, ← hσ_add]
  simp only [map_mul]
  ring

end Conjugation

section IdealConjugation

private def conjIdeal {R : Type*} [CommRing R] (σ : R ≃+* R) (I : Ideal R) : Ideal R :=
  Ideal.map σ.toRingHom I

private lemma conjIdeal_eq_comap {R : Type*} [CommRing R] (σ : R ≃+* R)
    (hσ : ∀ x, σ (σ x) = x) (I : Ideal R) :
    conjIdeal σ I = Ideal.comap σ.toRingHom I := by
  apply le_antisymm
  · rw [conjIdeal, Ideal.map_le_iff_le_comap]
    intro x hx
    change σ (σ x) ∈ I
    rw [hσ]
    exact hx
  · intro x hx
    have hmem : σ x ∈ I := hx
    have hmap := Ideal.mem_map_of_mem σ.toRingHom hmem
    rw [conjIdeal]
    simpa [hσ x] using hmap

private lemma mem_conjIdeal {R : Type*} [CommRing R] (σ : R ≃+* R)
    (hσ : ∀ x, σ (σ x) = x) (I : Ideal R) (x : R) :
    x ∈ conjIdeal σ I ↔ σ x ∈ I := by
  rw [conjIdeal_eq_comap σ hσ I]
  rfl

private lemma conjIdeal_invol {R : Type*} [CommRing R] (σ : R ≃+* R)
    (hσ : ∀ x, σ (σ x) = x) (I : Ideal R) :
    conjIdeal σ (conjIdeal σ I) = I := by
  ext x
  rw [mem_conjIdeal σ hσ, mem_conjIdeal σ hσ, hσ]

private lemma conjIdeal_mul {R : Type*} [CommRing R] (σ : R ≃+* R) (I J : Ideal R) :
    conjIdeal σ (I * J) = conjIdeal σ I * conjIdeal σ J :=
  Ideal.map_mul σ.toRingHom I J

private lemma conjIdeal_top {R : Type*} [CommRing R] (σ : R ≃+* R) :
    conjIdeal σ ⊤ = ⊤ :=
  Ideal.map_top σ.toRingHom

private lemma conjIdeal_bot {R : Type*} [CommRing R] (σ : R ≃+* R) :
    conjIdeal σ ⊥ = ⊥ :=
  Ideal.map_bot

private lemma conjIdeal_span_singleton {R : Type*} [CommRing R] (σ : R ≃+* R) (x : R) :
    conjIdeal σ (Ideal.span {x}) = Ideal.span {σ x} := by
  simp [conjIdeal, Ideal.map_span]

private lemma conjIdeal_span_natCast {R : Type*} [CommRing R] (σ : R ≃+* R) (n : ℕ) :
    conjIdeal σ (Ideal.span {(n : R)}) = Ideal.span {(n : R)} := by
  rw [conjIdeal_span_singleton, map_natCast]

private lemma conjIdeal_ne_bot {R : Type*} [CommRing R] (σ : R ≃+* R)
    (hσ : ∀ x, σ (σ x) = x) {I : Ideal R} (hI : I ≠ ⊥) :
    conjIdeal σ I ≠ ⊥ := by
  intro hbot
  apply hI
  rw [← conjIdeal_invol σ hσ I, hbot, conjIdeal_bot]

private lemma conjIdeal_isPrime {R : Type*} [CommRing R] (σ : R ≃+* R)
    (hσ : ∀ x, σ (σ x) = x) {P : Ideal R} (hP : P.IsPrime) :
    (conjIdeal σ P).IsPrime := by
  rw [conjIdeal_eq_comap σ hσ P]
  exact Ideal.IsPrime.comap σ.toRingHom

private lemma conjIdeal_dvd_conjIdeal {R : Type*} [CommRing R] (σ : R ≃+* R)
    {I J : Ideal R} (h : I ∣ J) : conjIdeal σ I ∣ conjIdeal σ J := by
  rcases h with ⟨K, rfl⟩
  exact ⟨conjIdeal σ K, conjIdeal_mul σ I K⟩

private lemma ideal_mul_left_cancel {K : Type} [Field K] [NumberField K]
    {I J₁ J₂ : Ideal (𝓞 K)} (hI : I ≠ ⊥) (h : I * J₁ = I * J₂) : J₁ = J₂ := by
  exact mul_left_cancel₀ (by simpa [Ideal.zero_eq_bot] using hI) h

private lemma ideal_mul_right_cancel {K : Type} [Field K] [NumberField K]
    {I J₁ J₂ : Ideal (𝓞 K)} (hI : I ≠ ⊥) (h : J₁ * I = J₂ * I) : J₁ = J₂ := by
  exact mul_right_cancel₀ (by simpa [Ideal.zero_eq_bot] using hI) h

end IdealConjugation

section PrimeClassification

private lemma prime_ideal_dichotomy
    (K : Type) [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2)
    (σ_O : 𝓞 K ≃+* 𝓞 K)
    (hσ_invol : ∀ x, σ_O (σ_O x) = x)
    (hσ_mul : ∀ x, x * σ_O x = (Algebra.norm ℤ x : 𝓞 K))
    (hdiscr : ∃ x y : 𝓞 K, (NumberField.discr K : 𝓞 K) = (x * σ_O y - y * σ_O x) ^ 2)
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧
      ((P = Ideal.span {(p : 𝓞 K)} ∧ conjIdeal σ_O P = P) ∨
       (P ^ 2 = Ideal.span {(p : 𝓞 K)} ∧ conjIdeal σ_O P = P ∧
         p ∈ (NumberField.discr K).natAbs.primeFactors) ∨
       (conjIdeal σ_O P ≠ P ∧ P * conjIdeal σ_O P = Ideal.span {(p : 𝓞 K)})) := by
  have hPmax : P.IsMaximal := hP.isMaximal hP0
  obtain ⟨p, n, hn_pos, hpP, hp_prime, hP_norm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hspan_norm : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ 2 := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hdeg]
  have hPdvd : P ∣ Ideal.span {(p : 𝓞 K)} := Ideal.dvd_span_singleton.mpr hpP
  obtain ⟨Q, hPQ⟩ := hPdvd
  have hnorm_eq : p ^ 2 = p ^ n * Q.absNorm := by
    calc p ^ 2 = (Ideal.span {(p : 𝓞 K)}).absNorm := hspan_norm.symm
      _ = (P * Q).absNorm := by rw [hPQ]
      _ = P.absNorm * Q.absNorm := map_mul Ideal.absNorm P Q
      _ = p ^ n * Q.absNorm := by rw [hP_norm]
  have hn_le : n ≤ 2 :=
    (Nat.pow_dvd_pow_iff_le_right hp_prime.one_lt).mp ⟨Q.absNorm, hnorm_eq⟩
  have hn_cases : n = 1 ∨ n = 2 := by omega
  rcases hn_cases with rfl | rfl
  · rw [pow_one] at hP_norm hnorm_eq
    have hQ_norm : Q.absNorm = p := by
      have hmul : p * Q.absNorm = p * p := by
        simpa [sq] using hnorm_eq.symm
      exact Nat.eq_of_mul_eq_mul_left hp_prime.pos hmul
    have hQ_prime : Q.IsPrime :=
      Ideal.isPrime_of_irreducible_absNorm
        (by rw [hQ_norm]; exact (Nat.irreducible_iff_nat_prime p).mpr hp_prime)
    have hQ0 : Q ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.absNorm_bot] at hQ_norm
      exact hp_prime.ne_zero hQ_norm.symm
    have hQmax : Q.IsMaximal := hQ_prime.isMaximal hQ0
    let P' : Ideal (𝓞 K) := conjIdeal σ_O P
    have hP'_prime : P'.IsPrime := conjIdeal_isPrime σ_O hσ_invol hP
    have hP'0 : P' ≠ ⊥ := conjIdeal_ne_bot σ_O hσ_invol hP0
    have hP'_mul : P' * conjIdeal σ_O Q = P * Q := by
      calc P' * conjIdeal σ_O Q
          = conjIdeal σ_O (P * Q) := (conjIdeal_mul σ_O P Q).symm
        _ = conjIdeal σ_O (Ideal.span {(p : 𝓞 K)}) := by rw [← hPQ]
        _ = Ideal.span {(p : 𝓞 K)} := conjIdeal_span_natCast σ_O p
        _ = P * Q := hPQ
    have hP'_dvd : P' ∣ P * Q := ⟨conjIdeal σ_O Q, hP'_mul.symm⟩
    have hP'_cases : P' = P ∨ P' = Q := by
      rcases (Ideal.prime_of_isPrime hP'0 hP'_prime).dvd_or_dvd hP'_dvd with hdvdP | hdvdQ
      · left
        exact (hPmax.eq_of_le hP'_prime.ne_top (Ideal.dvd_iff_le.mp hdvdP)).symm
      · right
        exact (hQmax.eq_of_le hP'_prime.ne_top (Ideal.dvd_iff_le.mp hdvdQ)).symm
    by_cases hPQ_eq : P = Q
    · refine ⟨p, hp_prime, Or.inr (Or.inl ⟨?_, ?_, ?_⟩)⟩
      · rw [sq]
        rw [← hPQ_eq] at hPQ
        exact hPQ.symm
      · rcases hP'_cases with h | h
        · exact h
        · exact h.trans hPQ_eq.symm
      · have hP'_eq : conjIdeal σ_O P = P := by
          rcases hP'_cases with h | h
          · exact h
          · exact h.trans hPQ_eq.symm
        have hfin : Finite (𝓞 K ⧸ P) :=
          (Ideal.absNorm_ne_zero_iff P).mp (by rw [hP_norm]; exact hp_prime.ne_zero)
        have : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
        have hcard : Fintype.card (𝓞 K ⧸ P) = p := by
          rw [← Nat.card_eq_fintype_card]
          exact hP_norm
        let qmap : Fin p → 𝓞 K ⧸ P := fun k => Ideal.Quotient.mk P (k.val : 𝓞 K)
        have hqmap_inj : Function.Injective qmap := by
          have hlt_absurd : ∀ {a b : ℕ}, a < b → b < p →
              Ideal.Quotient.mk P (a : 𝓞 K) = Ideal.Quotient.mk P (b : 𝓞 K) → False := by
            intro a b hab hbp heq
            have hsub : ((b : 𝓞 K) - (a : 𝓞 K)) ∈ P :=
              Ideal.Quotient.eq.mp heq.symm
            have hcast : ((b - a : ℕ) : 𝓞 K) ∈ P := by
              rwa [Nat.cast_sub (le_of_lt hab)]
            have hd_pos : 0 < b - a := by omega
            have hd_lt : b - a < p := by omega
            have hcop : Nat.Coprime (b - a) p :=
              (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
            have hbez : (1 : ℤ) = (b - a : ℕ) * Nat.gcdA (b - a) p + p * Nat.gcdB (b - a) p := by
              have h := Nat.gcd_eq_gcd_ab (b - a) p
              rw [hcop.gcd_eq_one] at h
              exact_mod_cast h
            have hone : (1 : 𝓞 K) =
                ((b - a : ℕ) : 𝓞 K) * (Nat.gcdA (b - a) p : 𝓞 K) +
                (p : 𝓞 K) * (Nat.gcdB (b - a) p : 𝓞 K) := by
              exact_mod_cast hbez
            have hone_mem : (1 : 𝓞 K) ∈ P := by
              rw [hone]
              exact P.add_mem (P.mul_mem_right _ hcast) (P.mul_mem_right _ hpP)
            exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hone_mem isUnit_one)
          intro a b hab
          by_contra hne
          have hval_ne : a.val ≠ b.val := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · exact hlt_absurd hlt b.isLt hab
          · exact hlt_absurd hgt a.isLt hab.symm
        have hqmap_surj : Function.Surjective qmap :=
          ((Fintype.bijective_iff_injective_and_card qmap).mpr
            ⟨hqmap_inj, by rw [Fintype.card_fin, hcard]⟩).2
        have hconj_sub : ∀ z : 𝓞 K, σ_O z - z ∈ P := by
          intro z
          obtain ⟨k, hk⟩ := hqmap_surj (Ideal.Quotient.mk P z)
          have hzP : z - (k.val : 𝓞 K) ∈ P := Ideal.Quotient.eq.mp hk.symm
          have hσzP : σ_O (z - (k.val : 𝓞 K)) ∈ P := by
            have : z - (k.val : 𝓞 K) ∈ conjIdeal σ_O P := by rwa [hP'_eq]
            exact (mem_conjIdeal σ_O hσ_invol P _).mp this
          rw [map_sub, map_natCast] at hσzP
          have hdiff : (σ_O z - (k.val : 𝓞 K)) - (z - (k.val : 𝓞 K)) ∈ P :=
            P.sub_mem hσzP hzP
          convert hdiff using 1
          ring
        obtain ⟨x, y, hxy⟩ := hdiscr
        have hinner : x * σ_O y - y * σ_O x ∈ P := by
          have h1 : x * (σ_O y - y) - y * (σ_O x - x) ∈ P :=
            P.sub_mem (P.mul_mem_left x (hconj_sub y)) (P.mul_mem_left y (hconj_sub x))
          convert h1 using 1
          ring
        have hdiscr_mem : (NumberField.discr K : 𝓞 K) ∈ P := by
          rw [hxy, sq]
          exact P.mul_mem_left _ hinner
        have hnatAbs_mem : ((NumberField.discr K).natAbs : 𝓞 K) ∈ P := by
          rcases Int.natAbs_eq (NumberField.discr K) with hpos | hneg
          · have : ((NumberField.discr K).natAbs : 𝓞 K) = (NumberField.discr K : 𝓞 K) := by
              rw [← Int.cast_natCast, ← hpos]
            rwa [this]
          · have hcast : (NumberField.discr K : 𝓞 K) = -((NumberField.discr K).natAbs : 𝓞 K) := by
              calc (NumberField.discr K : 𝓞 K)
                  = ((-((NumberField.discr K).natAbs : ℤ) : ℤ) : 𝓞 K) := congrArg Int.cast hneg
                _ = -((NumberField.discr K).natAbs : 𝓞 K) := by rw [Int.cast_neg, Int.cast_natCast]
            have : ((NumberField.discr K).natAbs : 𝓞 K) = -(NumberField.discr K : 𝓞 K) := by
              rw [hcast, neg_neg]
            rw [this]
            exact P.neg_mem hdiscr_mem
        have hdvd_sq : p ∣ (NumberField.discr K).natAbs ^ 2 := by
          have hle : Ideal.span {((NumberField.discr K).natAbs : 𝓞 K)} ≤ P :=
            Ideal.span_singleton_le_iff_mem P |>.mpr hnatAbs_mem
          have hdiv := Ideal.absNorm_dvd_absNorm_of_le hle
          rw [hP_norm, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hdeg] at hdiv
          exact hdiv
        have hp_dvd_discr : p ∣ (NumberField.discr K).natAbs :=
          hp_prime.dvd_of_dvd_pow hdvd_sq
        exact Nat.mem_primeFactors.mpr
          ⟨hp_prime, hp_dvd_discr, Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)⟩
    · have hP'_ne : P' ≠ P := by
        intro hP'_eq
        have hnotle : ¬ Q ≤ P := by
          intro hle
          exact hPQ_eq (hQmax.eq_of_le hP.ne_top hle).symm
        obtain ⟨x, hxQ, hxP⟩ := SetLike.not_le_iff_exists.mp hnotle
        have hdvd_norm : (p : ℤ) ∣ Algebra.norm ℤ x := by
          simpa [hQ_norm] using Ideal.absNorm_dvd_norm_of_mem hxQ
        obtain ⟨m, hm⟩ := hdvd_norm
        have hprod_mem : x * σ_O x ∈ P := by
          rw [hσ_mul x]
          have hcast : (Algebra.norm ℤ x : 𝓞 K) = (p : 𝓞 K) * (m : 𝓞 K) := by
            exact_mod_cast hm
          rw [hcast]
          exact P.mul_mem_right _ hpP
        have hσxP : σ_O x ∈ P := (hP.mem_or_mem hprod_mem).resolve_left hxP
        have hxP' : x ∈ P' := (mem_conjIdeal σ_O hσ_invol P x).mpr hσxP
        exact hxP (hP'_eq ▸ hxP')
      have hP'_eq_Q : P' = Q := hP'_cases.resolve_left hP'_ne
      refine ⟨p, hp_prime, Or.inr (Or.inr ⟨hP'_ne, ?_⟩)⟩
      change P * P' = Ideal.span {(p : 𝓞 K)}
      rw [hP'_eq_Q, ← hPQ]
  · have hQ_norm : Q.absNorm = 1 := by
      have hmul : p ^ 2 * Q.absNorm = p ^ 2 * 1 := by
        simpa using hnorm_eq.symm
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_prime.pos 2) hmul
    have hQ_top : Q = ⊤ := Ideal.absNorm_eq_one_iff.mp hQ_norm
    have hP_eq : P = Ideal.span {(p : 𝓞 K)} := by
      rw [hQ_top, Ideal.mul_top] at hPQ
      exact hPQ.symm
    refine ⟨p, hp_prime, Or.inl ⟨hP_eq, ?_⟩⟩
    rw [hP_eq, conjIdeal_span_natCast]

private lemma mul_conjIdeal_isPrincipal
    (K : Type) [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2)
    (σ_O : 𝓞 K ≃+* 𝓞 K)
    (hσ_invol : ∀ x, σ_O (σ_O x) = x)
    (hσ_mul : ∀ x, x * σ_O x = (Algebra.norm ℤ x : 𝓞 K))
    (hdiscr : ∃ x y : 𝓞 K, (NumberField.discr K : 𝓞 K) = (x * σ_O y - y * σ_O x) ^ 2) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ a : 𝓞 K, a ≠ 0 ∧ I * conjIdeal σ_O I = Ideal.span {a} := by
  intro I
  induction hN : I.absNorm using Nat.strong_induction_on generalizing I with
  | h N ih =>
    intro hI0
    by_cases hItop : I = ⊤
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [hItop, conjIdeal_top, Ideal.mul_top, Ideal.span_singleton_one]
    · obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal I hItop
      have hP : P.IsPrime := hPmax.isPrime
      have hP0 : P ≠ ⊥ := by
        intro hbot
        apply hI0
        exact le_bot_iff.mp (hbot ▸ hIP)
      obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hIP
      have hJ0 : J ≠ ⊥ := by
        intro hbot
        apply hI0
        rw [hIJ, hbot, Ideal.mul_bot]
      have hPnorm_gt : 1 < P.absNorm := by
        have hne0 : P.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hP0
        have hne1 : P.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp hPmax.ne_top
        omega
      have hJnorm_pos : 0 < J.absNorm :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ0)
      have hJnorm_lt : J.absNorm < N := by
        rw [← hN, hIJ, map_mul]
        exact lt_mul_of_one_lt_left hJnorm_pos hPnorm_gt
      obtain ⟨b, hb0, hb_eq⟩ := ih J.absNorm hJnorm_lt J rfl hJ0
      obtain ⟨p, hp_prime, hcases⟩ :=
        prime_ideal_dichotomy K hdeg σ_O hσ_invol hσ_mul hdiscr P hP hP0
      have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      have hP_princ : ∃ a : 𝓞 K, a ≠ 0 ∧ P * conjIdeal σ_O P = Ideal.span {a} := by
        rcases hcases with ⟨hPeq, hPconj⟩ | ⟨hPsq, hPconj, _⟩ | ⟨_, hPmul⟩
        · refine ⟨(p : 𝓞 K) * (p : 𝓞 K), mul_ne_zero hp0 hp0, ?_⟩
          rw [hPconj, hPeq, Ideal.span_singleton_mul_span_singleton]
        · refine ⟨(p : 𝓞 K), hp0, ?_⟩
          rw [hPconj, ← sq, hPsq]
        · exact ⟨(p : 𝓞 K), hp0, hPmul⟩
      obtain ⟨a, ha0, ha_eq⟩ := hP_princ
      refine ⟨a * b, mul_ne_zero ha0 hb0, ?_⟩
      calc I * conjIdeal σ_O I
          = (P * J) * (conjIdeal σ_O P * conjIdeal σ_O J) := by
              rw [hIJ, conjIdeal_mul]
        _ = (P * conjIdeal σ_O P) * (J * conjIdeal σ_O J) := by ring
        _ = Ideal.span {a} * Ideal.span {b} := by rw [ha_eq, hb_eq]
        _ = Ideal.span {a * b} := Ideal.span_singleton_mul_span_singleton a b

end PrimeClassification

section AmbiguousSubgroup

private noncomputable def ramIdeal (K : Type) [Field K] [NumberField K] (p : ℕ) :
    (Ideal (𝓞 K))⁰ := by
  classical
  exact if h : ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ P ^ 2 = Ideal.span {(p : 𝓞 K)} then
    ⟨Classical.choose h, mem_nonZeroDivisors_iff_ne_zero.mpr (Classical.choose_spec h).2.1⟩
  else 1

private lemma ramIdeal_eq_of_sq_eq (K : Type) [Field K] [NumberField K] {p : ℕ}
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hPsq : P ^ 2 = Ideal.span {(p : 𝓞 K)}) :
    ramIdeal K p = ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩ := by
  classical
  have hex : ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q ≠ ⊥ ∧ Q ^ 2 = Ideal.span {(p : 𝓞 K)} :=
    ⟨P, hP, hP0, hPsq⟩
  dsimp only [ramIdeal]
  rw [dif_pos hex]
  apply Subtype.ext
  set Q := Classical.choose hex
  obtain ⟨hQ, hQ0, hQsq⟩ := Classical.choose_spec hex
  have hQdvd : Q ∣ P * P := by
    rw [← sq, hPsq, ← hQsq, sq]
    exact dvd_mul_right Q Q
  have hQdvdP : Q ∣ P := by
    rcases (Ideal.prime_of_isPrime hQ0 hQ).dvd_or_dvd hQdvd with h | h <;> exact h
  have hPmax : P.IsMaximal := hP.isMaximal hP0
  exact (hPmax.eq_of_le hQ.ne_top (Ideal.dvd_iff_le.mp hQdvdP)).symm

private lemma classGroup_mk0_span_singleton {K : Type} [Field K] [NumberField K]
    {a : 𝓞 K} (ha : a ≠ 0) :
    ClassGroup.mk0
      (⟨Ideal.span {a}, mem_nonZeroDivisors_iff_ne_zero.mpr
        (mt Ideal.span_singleton_eq_bot.mp ha)⟩ : (Ideal (𝓞 K))⁰) = 1 := by
  rw [ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨a, rfl⟩⟩

private lemma ambiguous_mem_image
    (K : Type) [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2)
    (σ_O : 𝓞 K ≃+* 𝓞 K)
    (hσ_invol : ∀ x, σ_O (σ_O x) = x)
    (hσ_mul : ∀ x, x * σ_O x = (Algebra.norm ℤ x : 𝓞 K))
    (hdiscr : ∃ x y : 𝓞 K, (NumberField.discr K : 𝓞 K) = (x * σ_O y - y * σ_O x) ^ 2) :
    ∀ I : (Ideal (𝓞 K))⁰, conjIdeal σ_O I.1 = I.1 →
      ∃ s ⊆ (NumberField.discr K).natAbs.primeFactors,
        ClassGroup.mk0 I = ∏ p ∈ s, ClassGroup.mk0 (ramIdeal K p) := by
  intro I
  induction hN : I.1.absNorm using Nat.strong_induction_on generalizing I with
  | h N ih =>
    intro hIconj
    have hI0 : I.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
    by_cases hItop : I.1 = ⊤
    · refine ⟨∅, Finset.empty_subset _, ?_⟩
      have hI1 : I = 1 := Subtype.ext (hItop.trans Ideal.one_eq_top.symm)
      rw [hI1, map_one, Finset.prod_empty]
    · obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal I.1 hItop
      have hP : P.IsPrime := hPmax.isPrime
      have hP0 : P ≠ ⊥ := by
        intro hbot
        apply hI0
        exact le_bot_iff.mp (hbot ▸ hIP)
      have hPnorm_gt : 1 < P.absNorm := by
        have hne0 : P.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hP0
        have hne1 : P.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp hPmax.ne_top
        omega
      obtain ⟨p, hp_prime, hcases⟩ :=
        prime_ideal_dichotomy K hdeg σ_O hσ_invol hσ_mul hdiscr P hP hP0
      have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      rcases hcases with ⟨hPeq, hPconj⟩ | ⟨hPsq, hPconj, hp_mem⟩ | ⟨hPne, hPmul⟩
      · obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hIP
        have hJ0 : J ≠ ⊥ := by
          intro hbot
          apply hI0
          rw [hIJ, hbot, Ideal.mul_bot]
        have hJconj : conjIdeal σ_O J = J := by
          apply ideal_mul_left_cancel hP0
          calc P * conjIdeal σ_O J
              = conjIdeal σ_O P * conjIdeal σ_O J := by rw [hPconj]
            _ = conjIdeal σ_O (P * J) := (conjIdeal_mul σ_O P J).symm
            _ = conjIdeal σ_O I.1 := by rw [← hIJ]
            _ = I.1 := hIconj
            _ = P * J := hIJ
        have hJnorm_lt : J.absNorm < N := by
          rw [← hN, hIJ, map_mul]
          exact lt_mul_of_one_lt_left
            (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ0)) hPnorm_gt
        let J0 : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩
        let P0 : (Ideal (𝓞 K))⁰ := ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩
        obtain ⟨s, hs_sub, hs_eq⟩ := ih J.absNorm hJnorm_lt J0 rfl hJconj
        refine ⟨s, hs_sub, ?_⟩
        have hI_eq : I = P0 * J0 := Subtype.ext hIJ
        have hP0_one : ClassGroup.mk0 P0 = 1 := by
          have : P0 = ⟨Ideal.span {(p : 𝓞 K)}, mem_nonZeroDivisors_iff_ne_zero.mpr
              (mt Ideal.span_singleton_eq_bot.mp hp0)⟩ := Subtype.ext hPeq
          rw [this]
          exact classGroup_mk0_span_singleton hp0
        rw [hI_eq, map_mul, hP0_one, one_mul, hs_eq]
      · obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hIP
        have hJ0 : J ≠ ⊥ := by
          intro hbot
          apply hI0
          rw [hIJ, hbot, Ideal.mul_bot]
        have hJconj : conjIdeal σ_O J = J := by
          apply ideal_mul_left_cancel hP0
          calc P * conjIdeal σ_O J
              = conjIdeal σ_O P * conjIdeal σ_O J := by rw [hPconj]
            _ = conjIdeal σ_O (P * J) := (conjIdeal_mul σ_O P J).symm
            _ = conjIdeal σ_O I.1 := by rw [← hIJ]
            _ = I.1 := hIconj
            _ = P * J := hIJ
        have hJnorm_lt : J.absNorm < N := by
          rw [← hN, hIJ, map_mul]
          exact lt_mul_of_one_lt_left
            (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ0)) hPnorm_gt
        let J0 : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩
        let P0 : (Ideal (𝓞 K))⁰ := ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩
        obtain ⟨s, hs_sub, hs_eq⟩ := ih J.absNorm hJnorm_lt J0 rfl hJconj
        have hram : ramIdeal K p = P0 := ramIdeal_eq_of_sq_eq K hP hP0 hPsq
        have hI_eq : I = P0 * J0 := Subtype.ext hIJ
        have hP0_sq : ClassGroup.mk0 P0 * ClassGroup.mk0 P0 = 1 := by
          rw [← map_mul]
          have hmul_eq : P0 * P0 = ⟨Ideal.span {(p : 𝓞 K)}, mem_nonZeroDivisors_iff_ne_zero.mpr
              (mt Ideal.span_singleton_eq_bot.mp hp0)⟩ := by
            apply Subtype.ext
            change P * P = Ideal.span {(p : 𝓞 K)}
            rw [← sq, hPsq]
          rw [hmul_eq]
          exact classGroup_mk0_span_singleton hp0
        classical
        by_cases hps : p ∈ s
        · refine ⟨s.erase p, (Finset.erase_subset p s).trans hs_sub, ?_⟩
          rw [hI_eq, map_mul, hs_eq, ← Finset.mul_prod_erase s _ hps, hram, ← mul_assoc,
            hP0_sq, one_mul]
        · refine ⟨insert p s, Finset.insert_subset_iff.mpr ⟨hp_mem, hs_sub⟩, ?_⟩
          rw [hI_eq, map_mul, hs_eq, Finset.prod_insert hps, hram]
      · obtain ⟨J₁, hIJ₁⟩ := Ideal.dvd_iff_le.mpr hIP
        have hP'dvdI : conjIdeal σ_O P ∣ P * J₁ := by
          rw [← hIJ₁, ← hIconj]
          exact conjIdeal_dvd_conjIdeal σ_O (Ideal.dvd_iff_le.mpr hIP)
        have hP'_prime : (conjIdeal σ_O P).IsPrime := conjIdeal_isPrime σ_O hσ_invol hP
        have hP'0 : conjIdeal σ_O P ≠ ⊥ := conjIdeal_ne_bot σ_O hσ_invol hP0
        have hP'_not_dvd_P : ¬ conjIdeal σ_O P ∣ P := by
          intro hdvd
          exact hPne (hPmax.eq_of_le hP'_prime.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm
        have hP'dvdJ₁ : conjIdeal σ_O P ∣ J₁ :=
          ((Ideal.prime_of_isPrime hP'0 hP'_prime).dvd_or_dvd hP'dvdI).resolve_left hP'_not_dvd_P
        obtain ⟨J, hJ₁eq⟩ := hP'dvdJ₁
        have hI_split : I.1 = Ideal.span {(p : 𝓞 K)} * J := by
          rw [hIJ₁, hJ₁eq, ← mul_assoc, hPmul]
        have hJ0 : J ≠ ⊥ := by
          intro hbot
          apply hI0
          rw [hI_split, hbot, Ideal.mul_bot]
        have hspan0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hp0
        have hJconj : conjIdeal σ_O J = J := by
          apply ideal_mul_left_cancel hspan0
          calc Ideal.span {(p : 𝓞 K)} * conjIdeal σ_O J
              = conjIdeal σ_O (Ideal.span {(p : 𝓞 K)}) * conjIdeal σ_O J := by
                  rw [conjIdeal_span_natCast]
            _ = conjIdeal σ_O (Ideal.span {(p : 𝓞 K)} * J) := (conjIdeal_mul σ_O _ _).symm
            _ = conjIdeal σ_O I.1 := by rw [← hI_split]
            _ = I.1 := hIconj
            _ = Ideal.span {(p : 𝓞 K)} * J := hI_split
        have hspan_norm_gt : 1 < (Ideal.span {(p : 𝓞 K)}).absNorm := by
          rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hdeg]
          have := hp_prime.two_le
          nlinarith
        have hJnorm_lt : J.absNorm < N := by
          rw [← hN, hI_split, map_mul]
          exact lt_mul_of_one_lt_left
            (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ0)) hspan_norm_gt
        let J0 : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩
        let S0 : (Ideal (𝓞 K))⁰ := ⟨Ideal.span {(p : 𝓞 K)},
          mem_nonZeroDivisors_iff_ne_zero.mpr hspan0⟩
        obtain ⟨s, hs_sub, hs_eq⟩ := ih J.absNorm hJnorm_lt J0 rfl hJconj
        refine ⟨s, hs_sub, ?_⟩
        have hI_eq : I = S0 * J0 := Subtype.ext hI_split
        rw [hI_eq, map_mul, classGroup_mk0_span_singleton hp0, one_mul, hs_eq]

end AmbiguousSubgroup

section Hilbert90AndGenusBound

private lemma norm_eq_or_neg_of_span_mul_eq
    (K : Type) [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2)
    (σ_O : 𝓞 K ≃+* 𝓞 K) (hσ_invol : ∀ x, σ_O (σ_O x) = x)
    (hσ_mul : ∀ x, x * σ_O x = (Algebra.norm ℤ x : 𝓞 K))
    {I : Ideal (𝓞 K)} (hI0 : I ≠ ⊥) {x y : 𝓞 K}
    (hxy : Ideal.span {x} * I = Ideal.span {y} * conjIdeal σ_O I) :
    x * σ_O x = y * σ_O y ∨ x * σ_O x = -(y * σ_O y) := by
  have hxy_conj : Ideal.span {σ_O x} * conjIdeal σ_O I = Ideal.span {σ_O y} * I := by
    calc Ideal.span {σ_O x} * conjIdeal σ_O I
        = conjIdeal σ_O (Ideal.span {x} * I) := by
            rw [conjIdeal_mul, conjIdeal_span_singleton]
      _ = conjIdeal σ_O (Ideal.span {y} * conjIdeal σ_O I) := by rw [hxy]
      _ = Ideal.span {σ_O y} * I := by
            rw [conjIdeal_mul, conjIdeal_span_singleton, conjIdeal_invol σ_O hσ_invol]
  have h1 : Ideal.span {x * σ_O x} * I = Ideal.span {y * σ_O y} * I := by
    calc Ideal.span {x * σ_O x} * I
        = Ideal.span {σ_O x} * (Ideal.span {x} * I) := by
            rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, mul_comm (σ_O x) x]
      _ = Ideal.span {σ_O x} * (Ideal.span {y} * conjIdeal σ_O I) := by rw [hxy]
      _ = Ideal.span {y} * (Ideal.span {σ_O x} * conjIdeal σ_O I) := by rw [mul_left_comm]
      _ = Ideal.span {y} * (Ideal.span {σ_O y} * I) := by rw [hxy_conj]
      _ = Ideal.span {y * σ_O y} * I := by
            rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton]
  have h2 : Ideal.span {x * σ_O x} = Ideal.span {y * σ_O y} :=
    ideal_mul_right_cancel hI0 h1
  rw [hσ_mul x, hσ_mul y] at h2
  have h3 : (Ideal.span {(Algebra.norm ℤ x : 𝓞 K)}).absNorm =
      (Ideal.span {(Algebra.norm ℤ y : 𝓞 K)}).absNorm := congrArg Ideal.absNorm h2
  have habs_int : ∀ m : ℤ, (Ideal.span {(m : 𝓞 K)}).absNorm = m.natAbs ^ 2 := by
    intro m
    rw [Ideal.absNorm_span_singleton]
    have hm : (m : 𝓞 K) = algebraMap ℤ (𝓞 K) m := rfl
    rw [hm, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, hdeg, Int.natAbs_pow]
  rw [habs_int, habs_int] at h3
  have hnatAbs : (Algebra.norm ℤ x).natAbs = (Algebra.norm ℤ y).natAbs :=
    Nat.pow_left_injective (by norm_num : 2 ≠ 0) h3
  rcases Int.natAbs_eq_natAbs_iff.mp hnatAbs with heq | hneg
  · left
    rw [hσ_mul x, hσ_mul y, heq]
  · right
    rw [hσ_mul x, hσ_mul y, hneg, Int.cast_neg]

private lemma mem_ambiguous_of_eq_norm
    (K : Type) [Field K] [NumberField K]
    (σ_O : 𝓞 K ≃+* 𝓞 K) (hσ_invol : ∀ x, σ_O (σ_O x) = x)
    (hσ_ne : ∃ t : 𝓞 K, σ_O t ≠ t)
    (I : (Ideal (𝓞 K))⁰) {x y : 𝓞 K} (hy : y ≠ 0)
    (hxy : Ideal.span {x} * (I : Ideal (𝓞 K)) = Ideal.span {y} * conjIdeal σ_O I)
    (hnorm : x * σ_O x = y * σ_O y) :
    ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = ClassGroup.mk0 I ∧ conjIdeal σ_O J.1 = J.1 := by
  have hz_ex : ∃ z : 𝓞 K, z ≠ 0 ∧ σ_O z * x = z * y := by
    by_cases hsum : x + σ_O y ≠ 0
    · refine ⟨x + σ_O y, hsum, ?_⟩
      rw [map_add, hσ_invol]
      calc (σ_O x + y) * x = x * σ_O x + x * y := by ring
        _ = y * σ_O y + x * y := by rw [hnorm]
        _ = (x + σ_O y) * y := by ring
    · push Not at hsum
      have hx_eq : x = -(σ_O y) := eq_neg_of_add_eq_zero_left hsum
      obtain ⟨t, ht⟩ := hσ_ne
      let w : 𝓞 K := t - σ_O t
      have hw0 : w ≠ 0 := sub_ne_zero.mpr ht.symm
      have hw_conj : σ_O w = -w := by
        dsimp only [w]
        rw [map_sub, hσ_invol, neg_sub]
      have hσy0 : σ_O y ≠ 0 := by
        intro h0
        apply hy
        rw [← hσ_invol y, h0, map_zero]
      refine ⟨w * σ_O y, mul_ne_zero hw0 hσy0, ?_⟩
      rw [map_mul, hw_conj, hσ_invol, hx_eq]
      ring
  obtain ⟨z, hz0, hz_eq⟩ := hz_ex
  let Z0 : (Ideal (𝓞 K))⁰ := ⟨Ideal.span {z},
    mem_nonZeroDivisors_iff_ne_zero.mpr (mt Ideal.span_singleton_eq_bot.mp hz0)⟩
  let J : (Ideal (𝓞 K))⁰ := Z0 * I
  refine ⟨J, ?_, ?_⟩
  · rw [map_mul, classGroup_mk0_span_singleton hz0, one_mul]
  · have hy_span : Ideal.span {y} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hy
    apply ideal_mul_left_cancel hy_span
    calc Ideal.span {y} * conjIdeal σ_O J.1
        = Ideal.span {y} * (Ideal.span {σ_O z} * conjIdeal σ_O I.1) := by
            change Ideal.span {y} * conjIdeal σ_O (Ideal.span {z} * I.1) = _
            rw [conjIdeal_mul, conjIdeal_span_singleton]
      _ = Ideal.span {σ_O z} * (Ideal.span {y} * conjIdeal σ_O I.1) := by rw [mul_left_comm]
      _ = Ideal.span {σ_O z} * (Ideal.span {x} * I.1) := by rw [hxy]
      _ = Ideal.span {σ_O z * x} * I.1 := by
            rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton]
      _ = Ideal.span {z * y} * I.1 := by rw [hz_eq]
      _ = Ideal.span {y} * J.1 := by
            change _ = Ideal.span {y} * (Ideal.span {z} * I.1)
            rw [mul_comm z y, ← Ideal.span_singleton_mul_span_singleton, mul_assoc]

private lemma card_two_torsion_le_genus_bound
    (K : Type) [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2) :
    Nat.card {a : ClassGroup (𝓞 K) // a ^ 2 = 1} ≤
      2 * 2 ^ (NumberField.discr K).natAbs.primeFactors.card := by
  classical
  obtain ⟨σ_O, hσ_invol, hσ_ne, hσ_add, hσ_mul⟩ := exists_ringOfIntegers_conj K hdeg
  have hdiscr := exists_discr_eq_sq K hdeg σ_O hσ_add
  have hconj_inv : ∀ I : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0
        (⟨conjIdeal σ_O I.1,
          mem_nonZeroDivisors_iff_ne_zero.mpr
            (conjIdeal_ne_bot σ_O hσ_invol (mem_nonZeroDivisors_iff_ne_zero.mp I.2))⟩ :
          (Ideal (𝓞 K))⁰) = (ClassGroup.mk0 I)⁻¹ := by
    intro I
    have hI0 : I.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
    obtain ⟨a, ha0, ha_eq⟩ := mul_conjIdeal_isPrincipal K hdeg σ_O hσ_invol hσ_mul hdiscr I.1 hI0
    rw [ClassGroup.mk0_eq_mk0_inv_iff]
    refine ⟨a, ha0, ?_⟩
    change conjIdeal σ_O I.1 * I.1 = Ideal.span {a}
    rw [mul_comm, ha_eq]
  let S : Set (ClassGroup (𝓞 K)) :=
    {c | ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = c ∧ conjIdeal σ_O I.1 = I.1}
  have hS_card : Nat.card S ≤ 2 ^ (NumberField.discr K).natAbs.primeFactors.card := by
    let D := (NumberField.discr K).natAbs
    let ψ : Finset ℕ → ClassGroup (𝓞 K) := fun s => ∏ p ∈ s, ClassGroup.mk0 (ramIdeal K p)
    let img : Finset (ClassGroup (𝓞 K)) := D.primeFactors.powerset.image ψ
    have hsub : Finset.univ.filter (· ∈ S) ⊆ img := by
      intro c hc
      obtain ⟨I, rfl, hIconj⟩ := (Finset.mem_filter.mp hc).2
      obtain ⟨s, hs_sub, hs_eq⟩ :=
        ambiguous_mem_image K hdeg σ_O hσ_invol hσ_mul hdiscr I hIconj
      exact Finset.mem_image.mpr ⟨s, Finset.mem_powerset.mpr hs_sub, hs_eq.symm⟩
    have hcard_eq : Nat.card S = (Finset.univ.filter (· ∈ S)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc Nat.card S
        = (Finset.univ.filter (· ∈ S)).card := hcard_eq
      _ ≤ img.card := Finset.card_le_card hsub
      _ ≤ D.primeFactors.powerset.card := Finset.card_image_le
      _ = 2 ^ D.primeFactors.card := Finset.card_powerset _
  have hrep_two_torsion : ∀ a : ClassGroup (𝓞 K), a ^ 2 = 1 → a ∉ S →
      ∃ (I : (Ideal (𝓞 K))⁰) (x y : 𝓞 K),
        ClassGroup.mk0 I = a ∧ x ≠ 0 ∧ y ≠ 0 ∧
        Ideal.span {x} * I.1 = Ideal.span {y} * conjIdeal σ_O I.1 ∧
        x * σ_O x = -(y * σ_O y) := by
    intro a ha2 haS
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective a
    let I' : (Ideal (𝓞 K))⁰ :=
      ⟨conjIdeal σ_O I.1,
        mem_nonZeroDivisors_iff_ne_zero.mpr
          (conjIdeal_ne_bot σ_O hσ_invol (mem_nonZeroDivisors_iff_ne_zero.mp I.2))⟩
    have hmk_eq : ClassGroup.mk0 I = ClassGroup.mk0 I' := by
      rw [hconj_inv I]
      exact eq_inv_of_mul_eq_one_left (by simpa [sq] using ha2)
    obtain ⟨x, y, hx0, hy0, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp hmk_eq
    have hI0 : I.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
    rcases norm_eq_or_neg_of_span_mul_eq K hdeg σ_O hσ_invol hσ_mul hI0 hxy with hpos | hneg
    · exfalso
      exact haS (mem_ambiguous_of_eq_norm K σ_O hσ_invol hσ_ne I hy0 hxy hpos)
    · exact ⟨I, x, y, rfl, hx0, hy0, hxy, hneg⟩
  have hprod_mem_S : ∀ a₁ a₂ : ClassGroup (𝓞 K),
      a₁ ^ 2 = 1 → a₂ ^ 2 = 1 → a₁ ∉ S → a₂ ∉ S → a₁ * a₂ ∈ S := by
    intro a₁ a₂ h1 h2 h1S h2S
    obtain ⟨I₁, x₁, y₁, rfl, hx₁, hy₁, hxy₁, hn₁⟩ := hrep_two_torsion a₁ h1 h1S
    obtain ⟨I₂, x₂, y₂, rfl, hx₂, hy₂, hxy₂, hn₂⟩ := hrep_two_torsion a₂ h2 h2S
    have hxy_mul : Ideal.span {x₁ * x₂} * (I₁ * I₂ : (Ideal (𝓞 K))⁰).1 =
        Ideal.span {y₁ * y₂} * conjIdeal σ_O (I₁ * I₂ : (Ideal (𝓞 K))⁰).1 := by
      change Ideal.span {x₁ * x₂} * (I₁.1 * I₂.1) =
        Ideal.span {y₁ * y₂} * conjIdeal σ_O (I₁.1 * I₂.1)
      rw [conjIdeal_mul, ← Ideal.span_singleton_mul_span_singleton,
        ← Ideal.span_singleton_mul_span_singleton]
      calc (Ideal.span {x₁} * Ideal.span {x₂}) * (I₁.1 * I₂.1)
          = (Ideal.span {x₁} * I₁.1) * (Ideal.span {x₂} * I₂.1) := by ring
        _ = (Ideal.span {y₁} * conjIdeal σ_O I₁.1) * (Ideal.span {y₂} * conjIdeal σ_O I₂.1) := by
              rw [hxy₁, hxy₂]
        _ = (Ideal.span {y₁} * Ideal.span {y₂}) * (conjIdeal σ_O I₁.1 * conjIdeal σ_O I₂.1) := by
              ring
    have hnorm_mul : (x₁ * x₂) * σ_O (x₁ * x₂) = (y₁ * y₂) * σ_O (y₁ * y₂) := by
      rw [map_mul, map_mul]
      calc (x₁ * x₂) * (σ_O x₁ * σ_O x₂)
          = (x₁ * σ_O x₁) * (x₂ * σ_O x₂) := by ring
        _ = (-(y₁ * σ_O y₁)) * (-(y₂ * σ_O y₂)) := by rw [hn₁, hn₂]
        _ = (y₁ * y₂) * (σ_O y₁ * σ_O y₂) := by ring
    obtain ⟨J, hJeq, hJconj⟩ :=
      mem_ambiguous_of_eq_norm K σ_O hσ_invol hσ_ne (I₁ * I₂) (mul_ne_zero hy₁ hy₂)
        hxy_mul hnorm_mul
    exact ⟨J, by rw [hJeq, map_mul], hJconj⟩
  have hT_le_2S : Nat.card {a : ClassGroup (𝓞 K) // a ^ 2 = 1} ≤ 2 * Nat.card S := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    by_cases hex : ∃ a₀ : {a : ClassGroup (𝓞 K) // a ^ 2 = 1}, a₀.1 ∉ S
    · obtain ⟨a₀, ha₀S⟩ := hex
      let f : {a : ClassGroup (𝓞 K) // a ^ 2 = 1} → Bool × S := fun a =>
        if h : a.1 ∈ S then (false, ⟨a.1, h⟩)
        else (true, ⟨a.1 * a₀.1, hprod_mem_S a.1 a₀.1 a.2 a₀.2 h ha₀S⟩)
      have hf_inj : Function.Injective f := by
        intro a₁ a₂ heq
        dsimp only [f] at heq
        by_cases h₁ : a₁.1 ∈ S <;> by_cases h₂ : a₂.1 ∈ S
        · simp only [dif_pos h₁, dif_pos h₂, Prod.mk.injEq, Subtype.mk.injEq] at heq
          exact Subtype.ext heq.2
        · simp only [dif_pos h₁, dif_neg h₂, Prod.mk.injEq] at heq
          exact absurd heq.1 (by decide)
        · simp only [dif_neg h₁, dif_pos h₂, Prod.mk.injEq] at heq
          exact absurd heq.1 (by decide)
        · simp only [dif_neg h₁, dif_neg h₂, Prod.mk.injEq, Subtype.mk.injEq] at heq
          exact Subtype.ext (mul_right_cancel heq.2)
      have hcard_le := Fintype.card_le_of_injective f hf_inj
      simpa [Fintype.card_prod, Fintype.card_bool] using hcard_le
    · push Not at hex
      let f : {a : ClassGroup (𝓞 K) // a ^ 2 = 1} → S := fun a => ⟨a.1, hex a⟩
      have hf_inj : Function.Injective f := fun a₁ a₂ h =>
        Subtype.ext (congrArg (Subtype.val : S → ClassGroup (𝓞 K)) h)
      have hcard_le := Fintype.card_le_of_injective f hf_inj
      omega
  exact hT_le_2S.trans (Nat.mul_le_mul_left 2 hS_card)

end Hilbert90AndGenusBound

section DivisorBound

private lemma two_pow_omega_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (2 : ℝ) * (2 : ℝ) ^ m.primeFactors.card ≤ C * (m : ℝ) ^ ε := by
  let N : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε))
  let P : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
  refine ⟨2 * (2 : ℝ) ^ P.card, by positivity, ?_⟩
  intro m hm
  have hprod_le_m : ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  have hprod_rpow_le : ∏ p ∈ m.primeFactors, (p : ℝ) ^ ε ≤ (m : ℝ) ^ ε := by
    have hrpow :
        ∏ p ∈ m.primeFactors, (p : ℝ) ^ ε = (∏ p ∈ m.primeFactors, (p : ℝ)) ^ ε := by
      rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
    rw [hrpow, ← Nat.cast_prod]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hprod_le_m (le_of_lt hε)
  let A : Finset ℕ := m.primeFactors.filter (· ∈ P)
  let B : Finset ℕ := m.primeFactors.filter (· ∉ P)
  have hcard_split : m.primeFactors.card = A.card + B.card :=
    (Finset.card_filter_add_card_filter_not (s := m.primeFactors) (· ∈ P)).symm
  have hprod_split :
      ∏ p ∈ m.primeFactors, (p : ℝ) ^ ε =
        (∏ p ∈ A, (p : ℝ) ^ ε) * (∏ p ∈ B, (p : ℝ) ^ ε) :=
    (Finset.prod_filter_mul_prod_filter_not m.primeFactors (· ∈ P) (fun p => (p : ℝ) ^ ε)).symm
  have hA_sub : A ⊆ P := fun p hp => (Finset.mem_filter.mp hp).2
  have hA_card : (2 : ℝ) ^ A.card ≤ (2 : ℝ) ^ P.card :=
    pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hA_sub)
  have hA_prod : (1 : ℝ) ≤ ∏ p ∈ A, (p : ℝ) ^ ε := by
    refine Finset.one_le_prod (fun p hp => ?_)
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
    exact Real.one_le_rpow hp1 (le_of_lt hε)
  have hB_prod : (2 : ℝ) ^ B.card ≤ ∏ p ∈ B, (p : ℝ) ^ ε := by
    have hconst : (2 : ℝ) ^ B.card = ∏ _p ∈ B, (2 : ℝ) := by simp
    rw [hconst]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) (fun p hp => ?_)
    have hp_mem : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
    have hp_notP : p ∉ P := (Finset.mem_filter.mp hp).2
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hp_not_range : p ∉ Finset.range (N + 1) := fun hr =>
      hp_notP (Finset.mem_filter.mpr ⟨hr, hp_prime⟩)
    have hN_le_p : (N : ℝ) ≤ (p : ℝ) := by
      have : N + 1 ≤ p := by
        rw [Finset.mem_range] at hp_not_range
        omega
      exact_mod_cast (show N ≤ p by omega)
    have h2_le_p : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) :=
      (Nat.le_ceil ((2 : ℝ) ^ (1 / ε))).trans hN_le_p
    have hstep : ((2 : ℝ) ^ (1 / ε)) ^ ε ≤ (p : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) h2_le_p (le_of_lt hε)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne',
      Real.rpow_one] at hstep
    exact hstep
  have hmain_bound : (2 : ℝ) ^ m.primeFactors.card ≤ (2 : ℝ) ^ P.card * (m : ℝ) ^ ε := by
    calc (2 : ℝ) ^ m.primeFactors.card
        = (2 : ℝ) ^ A.card * (2 : ℝ) ^ B.card := by rw [hcard_split, pow_add]
      _ ≤ (2 : ℝ) ^ P.card * (∏ p ∈ B, (p : ℝ) ^ ε) :=
          mul_le_mul hA_card hB_prod (by positivity) (by positivity)
      _ = (2 : ℝ) ^ P.card * (1 * ∏ p ∈ B, (p : ℝ) ^ ε) := by rw [one_mul]
      _ ≤ (2 : ℝ) ^ P.card * ((∏ p ∈ A, (p : ℝ) ^ ε) * (∏ p ∈ B, (p : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hA_prod
              (Finset.prod_nonneg (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)))
            (by positivity)
      _ = (2 : ℝ) ^ P.card * (∏ p ∈ m.primeFactors, (p : ℝ) ^ ε) := by rw [hprod_split]
      _ ≤ (2 : ℝ) ^ P.card * (m : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hprod_rpow_le (by positivity)
  calc (2 : ℝ) * (2 : ℝ) ^ m.primeFactors.card
      ≤ 2 * ((2 : ℝ) ^ P.card * (m : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
    _ = 2 * (2 : ℝ) ^ P.card * (m : ℝ) ^ ε := by ring

end DivisorBound

end OMA.GaussGenus

theorem OMA.solution : OMA.R_arxiv_1902_02008_R1.H1 := by
  intro ε hε
  obtain ⟨C, hC, hdiv⟩ := OMA.GaussGenus.two_pow_omega_le_rpow ε hε
  refine ⟨C, hC, ?_⟩
  intro K _ _ hdeg
  have hgenus :
      (Nat.card {a : ClassGroup (NumberField.RingOfIntegers K) // a ^ 2 = 1} : ℝ) ≤
        (2 : ℝ) * (2 : ℝ) ^ (NumberField.discr K).natAbs.primeFactors.card := by
    exact_mod_cast OMA.GaussGenus.card_two_torsion_le_genus_bound K hdeg
  have hd_pos : 1 ≤ (NumberField.discr K).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  exact hgenus.trans (hdiv (NumberField.discr K).natAbs hd_pos)
