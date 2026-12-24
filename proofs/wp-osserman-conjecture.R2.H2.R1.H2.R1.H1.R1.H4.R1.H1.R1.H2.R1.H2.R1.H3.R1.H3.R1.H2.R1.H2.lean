import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-
Quaternionic structure of real Clifford maps on R^(8c+4).

1. The generators f i = l(e0)^T l(e(i+1)) are 8c+3 anticommuting complex matrices with square -1, and they
   commute with complex conjugation.
2. Induction on pairs of generators a, b: the +1 eigenspace of i a b carries the other generators and the
   antilinear operator a K. The type (delta, epsilon) of the antilinear operator has period 4 in the number
   of pairs, and 4c+1 pairs change type (1, 1) to type (-1, -1).
3. For one generator with type (-1, -1) the eigenspaces are quaternionic, so they have even dimension and
   the commutant has two anticommuting involutions X, Y. These lift back through the induction.
4. The +1 eigenspace of X and its image under Y give the double.
-/
-- Credit: @bigdegenenergy

open Matrix

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2

/-- complex conjugate of the entries -/
noncomputable abbrev cj {α β : Type} (M : Matrix α β ℂ) : Matrix α β ℂ := M.map (starRingEnd ℂ)

lemma cj_mul {α β γ : Type} [Fintype β] (M : Matrix α β ℂ) (N : Matrix β γ ℂ) : cj (M * N) = cj M * cj N :=
  Matrix.map_mul
lemma cj_one {α : Type} [DecidableEq α] : cj (1 : Matrix α α ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [cj, Matrix.one_apply, h]
lemma cj_smul {α β : Type} (z : ℂ) (M : Matrix α β ℂ) : cj (z • M) = (starRingEnd ℂ z) • cj M := by
  ext i j; simp [cj]
lemma cj_add {α β : Type} (M N : Matrix α β ℂ) : cj (M + N) = cj M + cj N := by
  ext i j; simp [cj]
lemma cj_sub {α β : Type} (M N : Matrix α β ℂ) : cj (M - N) = cj M - cj N := by
  ext i j; simp [cj]

lemma half : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by simp [Complex.ext_iff]

/-- an idempotent matrix splits -/
lemma split {ι : Type} [Fintype ι] [DecidableEq ι] (e : Matrix ι ι ℂ) (he : e * e = e) :
    ∃ (r : ℕ) (E : Matrix ι (Fin r) ℂ) (E' : Matrix (Fin r) ι ℂ), E' * E = 1 ∧ E * E' = e := by
  let p : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := Matrix.toLin' e
  have hp : ∀ x, p (p x) = p x := fun x => by
    simp only [p, Matrix.toLin'_apply, Matrix.mulVec_mulVec, he]
  let b := Module.finBasis ℂ (LinearMap.range p)
  let A : (Fin (Module.finrank ℂ (LinearMap.range p)) → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    (LinearMap.range p).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let A' : (ι → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ (LinearMap.range p)) → ℂ) :=
    b.equivFun.toLinearMap ∘ₗ p.rangeRestrict
  refine ⟨_, LinearMap.toMatrix' A, LinearMap.toMatrix' A', ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun x => ?_
    have h : p.rangeRestrict ((b.equivFun.symm x : LinearMap.range p) : ι → ℂ) = b.equivFun.symm x := by
      apply Subtype.ext
      obtain ⟨y, hy⟩ := (b.equivFun.symm x).2
      change p _ = _
      rw [← hy, hp]
    change b.equivFun (p.rangeRestrict ((b.equivFun.symm x : LinearMap.range p) : ι → ℂ)) = x
    rw [h, LinearEquiv.apply_symm_apply]
  · rw [← LinearMap.toMatrix'_comp]
    have : A ∘ₗ A' = p := by
      refine LinearMap.ext fun x => ?_
      change ((b.equivFun.symm (b.equivFun (p.rangeRestrict x)) : LinearMap.range p) : ι → ℂ) = p x
      rw [LinearEquiv.symm_apply_apply]
      rfl
    rw [this, LinearMap.toMatrix'_toLin']

/-- a quaternionic structure forces even dimension -/
lemma even_of {r : ℕ} (K : Matrix (Fin r) (Fin r) ℂ) (h : K * cj K = -1) : Even r := by
  by_contra ho
  rw [Nat.not_even_iff_odd] at ho
  have h1 := congrArg det h
  have h2 : det (cj K) = (starRingEnd ℂ) (det K) := ((starRingEnd ℂ).map_det K).symm
  rw [det_mul, h2, Complex.mul_conj, det_neg, det_one, Fintype.card_fin, ho.neg_one_pow] at h1
  have h3 : Complex.normSq (det K) = -1 := by
    have := congrArg Complex.re h1
    simpa using this
  linarith [Complex.normSq_nonneg (det K)]

/-- two anticommuting involutions in even dimension -/
lemma pauli {r : ℕ} (h : Even r) : ∃ X Y : Matrix (Fin r) (Fin r) ℂ, X * X = 1 ∧ Y * Y = 1 ∧ X * Y = -(Y * X) := by
  obtain ⟨s, rfl⟩ := h
  let φ : Fin (s + s) ≃ Fin s ⊕ Fin s := finSumFinEquiv.symm
  refine ⟨(fromBlocks 1 0 0 (-1) : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ).submatrix φ φ,
    (fromBlocks 0 1 1 0 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ).submatrix φ φ, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp [fromBlocks_one]
  · rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp [fromBlocks_one]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, fromBlocks_multiply, fromBlocks_multiply]
    have h : (fromBlocks (1 * 0 + 0 * 1) (1 * 1 + 0 * 0) (0 * 0 + -1 * 1) (0 * 1 + -1 * 0) :
        Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ) =
        -(fromBlocks (0 * 1 + 1 * 0) (0 * 0 + 1 * -1) (1 * 1 + 0 * 0) (1 * 0 + 0 * -1)) := by
      rw [fromBlocks_neg]; simp
    rw [h]
    rfl

/-- Clifford family of 2 N + 1 generators with an antilinear operator of type (δ, ε) commutes with two
anticommuting involutions. -/
def P (N : ℕ) (δ ε : ℂ) : Prop :=
  ∀ (r : ℕ) (f : ℕ → Matrix (Fin r) (Fin r) ℂ) (K : Matrix (Fin r) (Fin r) ℂ),
    (∀ i < 2 * N + 1, f i * f i = -1) →
    (∀ i < 2 * N + 1, ∀ j < 2 * N + 1, i ≠ j → f i * f j = -(f j * f i)) →
    (∀ i < 2 * N + 1, K * cj (f i) = δ • (f i * K)) →
    K * cj K = ε • 1 →
    ∃ X Y : Matrix (Fin r) (Fin r) ℂ, X * X = 1 ∧ Y * Y = 1 ∧ X * Y = -(Y * X) ∧
      ∀ i < 2 * N + 1, f i * X = X * f i ∧ f i * Y = Y * f i

lemma eig {r : ℕ} (e K : Matrix (Fin r) (Fin r) ℂ) (he : e * e = e) (hK : K * cj e = e * K)
    (hq : K * cj K = -1) : ∃ (s : ℕ) (E : Matrix (Fin r) (Fin s) ℂ) (E' : Matrix (Fin s) (Fin r) ℂ)
      (X Y : Matrix (Fin s) (Fin s) ℂ), E' * E = 1 ∧ E * E' = e ∧ X * X = 1 ∧ Y * Y = 1 ∧ X * Y = -(Y * X) := by
  obtain ⟨s, E, E', h1, h2⟩ := split e he
  have h3 : e * E = E := by rw [← h2, Matrix.mul_assoc, h1, Matrix.mul_one]
  have h : (E' * K * cj E) * cj (E' * K * cj E) = -1 := by
    have hcc : cj (cj E) = E := by ext i j; simp [cj]
    calc _ = E' * (K * cj (E * E')) * cj K * E := by
          simp only [cj_mul, hcc, Matrix.mul_assoc]
      _ = E' * (E * E') * (K * cj K) * E := by
          rw [h2, hK]; simp only [Matrix.mul_assoc]
      _ = -1 := by
          rw [hq, ← Matrix.mul_assoc E' E E', h1]; simp [h1]
  obtain ⟨X, Y, a, b, c⟩ := pauli (even_of _ h)
  exact ⟨s, E, E', X, Y, h1, h2, a, b, c⟩

lemma base : P 0 (-1) (-1) := by
  intro r f K h1 _ h3 h4
  have hf := h1 0 (by norm_num)
  have hK := h3 0 (by norm_num)
  set g := f 0 with hg
  have hq : K * cj K = -1 := by rw [h4]; simp
  obtain ⟨T, hT⟩ : ∃ T, T = Complex.I • g := ⟨_, rfl⟩
  have hTT : T * T = 1 := by
    rw [hT, smul_mul_smul_comm, hf, Complex.I_mul_I]; simp
  have hKT : K * cj T = T * K := by
    rw [hT, cj_smul, Matrix.mul_smul, hK, Complex.conj_I]; simp
  have hgT : g = (-Complex.I) • T := by rw [hT, smul_smul]; simp
  obtain ⟨s, E, E', X, Y, a1, a2, a3, a4, a5⟩ := eig ((1 / 2 : ℂ) • (1 + T)) K
    (by rw [smul_mul_smul_comm, mul_add, add_mul, add_mul, hTT]; simp; module)
    (by rw [cj_smul, half, cj_add, cj_one, Matrix.mul_smul, Matrix.mul_add, hKT, Matrix.smul_mul, Matrix.add_mul]; simp) hq
  obtain ⟨t, F, F', X', Y', b1, b2, b3, b4, b5⟩ := eig ((1 / 2 : ℂ) • (1 - T)) K
    (by rw [smul_mul_smul_comm, mul_sub, sub_mul, sub_mul, hTT]; simp; module)
    (by rw [cj_smul, half, cj_sub, cj_one, Matrix.mul_smul, Matrix.mul_sub, hKT, Matrix.smul_mul, Matrix.sub_mul]; simp) hq
  have hs : E * E' + F * F' = 1 := by rw [a2, b2]; module
  have hTe : T = E * E' - F * F' := by rw [a2, b2]; module
  have z0 : (E * E') * (F * F') = 0 := by
    rw [a2, b2, smul_mul_smul_comm, mul_sub, add_mul, add_mul, hTT]; simp; abel
  have z0' : (F * F') * (E * E') = 0 := by
    rw [a2, b2, smul_mul_smul_comm, mul_add, sub_mul, sub_mul, hTT]; simp
  have z1 : E' * F = 0 := by
    calc E' * F = (E' * E) * E' * F * (F' * F) := by rw [a1, b1]; simp
      _ = E' * ((E * E') * (F * F')) * F := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [z0]; simp
  have z2 : F' * E = 0 := by
    calc F' * E = (F' * F) * F' * E * (E' * E) := by rw [a1, b1]; simp
      _ = F' * ((F * F') * (E * E')) * E := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [z0']; simp
  have mm : ∀ (A B : Matrix (Fin s) (Fin s) ℂ) (C D : Matrix (Fin t) (Fin t) ℂ),
      (E * A * E' + F * C * F') * (E * B * E' + F * D * F') = E * (A * B) * E' + F * (C * D) * F' := by
    intro A B C D
    calc _ = E * A * (E' * E) * B * E' + E * A * (E' * F) * D * F' + F * C * (F' * E) * B * E' +
          F * C * (F' * F) * D * F' := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = _ := by rw [a1, b1, z1, z2]; simp [Matrix.mul_assoc]
  have mT : T = E * (1 : Matrix (Fin s) (Fin s) ℂ) * E' + F * (-1 : Matrix (Fin t) (Fin t) ℂ) * F' := by rw [hTe]; simp [sub_eq_add_neg]
  refine ⟨E * X * E' + F * X' * F', E * Y * E' + F * Y' * F', ?_, ?_, ?_, ?_⟩
  · rw [mm, a3, b3]; simpa using hs
  · rw [mm, a4, b4]; simpa using hs
  · rw [mm, mm, a5, b5]; simp; abel
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [← hg, hgT, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    constructor
    · congr 1
      rw [mT, mm, mm]; simp
    · congr 1
      rw [mT, mm, mm]; simp


lemma step (N : ℕ) (δ ε : ℂ) (hδ : δ * δ = 1) (H : P N δ ε) : P (N + 1) (-δ) (δ * ε) := by
  intro r f K h1 h2 h3 h4
  obtain ⟨a, ha⟩ : ∃ a, a = f (2 * N + 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = f (2 * N + 2) := ⟨_, rfl⟩
  have haa : a * a = -1 := by rw [ha]; exact h1 _ (by omega)
  have hbb : b * b = -1 := by rw [hb]; exact h1 _ (by omega)
  have hba : b * a = -(a * b) := by rw [ha, hb]; exact h2 _ (by omega) _ (by omega) (by omega)
  have hKa : K * cj a = (-δ) • (a * K) := by rw [ha]; exact h3 _ (by omega)
  have hKb : K * cj b = (-δ) • (b * K) := by rw [hb]; exact h3 _ (by omega)
  have hfa : ∀ i < 2 * N + 1, f i * a = -(a * f i) := fun i hi => by
    rw [ha]; exact h2 _ (by omega) _ (by omega) (by omega)
  have hfb : ∀ i < 2 * N + 1, f i * b = -(b * f i) := fun i hi => by
    rw [hb]; exact h2 _ (by omega) _ (by omega) (by omega)
  obtain ⟨T, hT⟩ : ∃ T, T = Complex.I • (a * b) := ⟨_, rfl⟩
  have hTT : T * T = 1 := by
    have : a * b * (a * b) = -1 := by
      calc a * b * (a * b) = a * (b * a) * b := by noncomm_ring
        _ = -((a * a) * (b * b)) := by rw [hba]; noncomm_ring
        _ = -1 := by rw [haa, hbb]; noncomm_ring
    rw [hT, smul_mul_smul_comm, this, Complex.I_mul_I]; simp
  have haT : a * T = -(T * a) := by
    rw [hT, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
    congr 1
    calc a * (a * b) = -(a * (-(a * b))) := by noncomm_ring
      _ = -(a * b * a) := by rw [← hba]; noncomm_ring
  have hfT : ∀ i < 2 * N + 1, f i * T = T * f i := fun i hi => by
    rw [hT, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc f i * (a * b) = (f i * a) * b := by noncomm_ring
      _ = -(a * (f i * b)) := by rw [hfa i hi]; noncomm_ring
      _ = a * b * f i := by rw [hfb i hi]; noncomm_ring
  have hKT : K * cj T = -(T * K) := by
    have : K * cj (a * b) = a * b * K := by
      calc K * cj (a * b) = (K * cj a) * cj b := by rw [cj_mul, Matrix.mul_assoc]
        _ = (-δ) • (a * (K * cj b)) := by rw [hKa, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (δ * δ) • (a * b * K) := by
          rw [hKb, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]; congr 1; ring
        _ = _ := by rw [hδ, one_smul]
    rw [hT, cj_smul, Matrix.mul_smul, this, Complex.conj_I, Matrix.smul_mul, neg_smul]
  have hbT : b = Complex.I • (a * T) := by
    rw [hT, Matrix.mul_smul, smul_smul, Complex.I_mul_I, ← Matrix.mul_assoc, haa]; simp
  obtain ⟨e, he⟩ : ∃ e : Matrix (Fin r) (Fin r) ℂ, e = (1 / 2 : ℂ) • (1 + T) := ⟨_, rfl⟩
  have hTe : T = e + e - 1 := by rw [he]; module
  have hee : e * e = e := by
    rw [he, smul_mul_smul_comm, mul_add, add_mul, add_mul, hTT]; simp; module
  have hae : a * e = (1 - e) * a := by
    rw [he, Matrix.mul_smul, Matrix.mul_add, haT, Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul]; simp; module
  have hfe : ∀ i < 2 * N + 1, e * f i = f i * e := fun i hi => by
    rw [he, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hfT i hi]; simp
  have hKe : K * cj e = (1 - e) * K := by
    rw [he, cj_smul, half, cj_add, cj_one, Matrix.mul_smul, Matrix.mul_add, hKT, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.add_mul]
    simp; module
  obtain ⟨s, E, E', g1, g2⟩ := split e hee
  have eE : e * E = E := by rw [← g2, Matrix.mul_assoc, g1, Matrix.mul_one]
  have Ee : E' * e = E' := by rw [← g2, ← Matrix.mul_assoc, g1, Matrix.one_mul]
  have cc : ∀ {α β : Type} (M : Matrix α β ℂ), cj (cj M) = M := fun M => by ext i j; simp [cj]
  -- compressions multiply when the middle factor is absorbed
  have sw : ∀ X Y : Matrix (Fin r) (Fin r) ℂ, e * Y = Y * e → (E' * X * E) * (E' * Y * E) = E' * (X * Y) * E := by
    intro X Y h
    calc _ = E' * X * ((E * E') * Y) * E := by simp only [Matrix.mul_assoc]
      _ = E' * X * Y * (e * E) := by rw [g2, h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [eE]; simp only [Matrix.mul_assoc]
  have hL : e * (a * K) = a * K * cj e := by
    rw [Matrix.mul_assoc a K, hKe, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_sub, hae]
    simp only [Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]; abel
  obtain ⟨X, Y, x1, x2, x3, x4⟩ := H s (fun i => E' * f i * E) (E' * (a * K) * cj E)
    (fun i hi => by
      change (E' * f i * E) * (E' * f i * E) = -1
      rw [sw _ _ (hfe i hi), h1 i (by omega)]; simp [g1])
    (fun i hi j hj hij => by
      change (E' * f i * E) * (E' * f j * E) = -((E' * f j * E) * (E' * f i * E))
      rw [sw _ _ (hfe i hi), sw _ _ (hfe j hj), h2 i (by omega) j (by omega) hij]; simp)
    (fun i hi => by
      change (E' * (a * K) * cj E) * cj (E' * f i * E) = δ • ((E' * f i * E) * (E' * (a * K) * cj E))
      have e1 : (a * K) * cj (f i) = δ • (f i * (a * K)) := by
        calc (a * K) * cj (f i) = a * (K * cj (f i)) := by rw [Matrix.mul_assoc]
          _ = (-δ) • ((a * f i) * K) := by rw [h3 i (by omega), Matrix.mul_smul, Matrix.mul_assoc]
          _ = δ • (f i * (a * K)) := by
            rw [← Matrix.mul_assoc (f i), hfa i hi, Matrix.neg_mul, smul_neg, neg_smul]
      calc _ = E' * ((a * K) * cj (E * E')) * cj (f i) * cj E := by simp only [cj_mul, Matrix.mul_assoc]
        _ = (E' * e) * ((a * K) * cj (f i)) * cj E := by rw [g2, ← hL]; simp only [Matrix.mul_assoc]
        _ = δ • (E' * f i * (a * K) * cj E) := by
          rw [Ee, e1, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
        _ = δ • ((E' * e) * f i * (a * K) * cj E) := by rw [Ee]
        _ = δ • (E' * f i * (E * E') * (a * K) * cj E) := by
          rw [Matrix.mul_assoc E' e, hfe i hi, g2]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc])
    (by
      calc _ = E' * ((a * K) * cj (E * E')) * cj (a * K) * E := by simp only [cj_mul, cc, Matrix.mul_assoc]
        _ = (E' * e) * (a * (K * cj a) * cj K) * E := by
          rw [g2, ← hL]; simp only [cj_mul, Matrix.mul_assoc]
        _ = (-δ) • (E' * ((a * a) * (K * cj K)) * E) := by
          rw [Ee, hKa]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (δ * (δ * ε)) • (E' * E) := by
          rw [haa, h4]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, Matrix.mul_neg, Matrix.neg_mul,
            smul_neg, neg_mul, neg_smul, neg_neg]
        _ = ε • 1 := by rw [g1, ← mul_assoc, hδ, one_mul])
  -- the lift
  have z : E' * a * E = 0 := by
    calc E' * a * E = E' * (a * e) * E := by rw [Matrix.mul_assoc E' (a * e), Matrix.mul_assoc a, eE, Matrix.mul_assoc]
      _ = (E' - E' * e) * a * E := by
        rw [hae, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
      _ = 0 := by rw [Ee]; simp
  have lm : ∀ U V : Matrix (Fin s) (Fin s) ℂ, (E * U * E' - a * E * U * E' * a) * (E * V * E' - a * E * V * E' * a) =
      E * (U * V) * E' - a * E * (U * V) * E' * a := by
    intro U V
    calc _ = E * U * (E' * E) * V * E' - E * U * (E' * a * E) * V * E' * a - a * E * U * (E' * a * E) * V * E' +
          a * E * U * (E' * (a * a) * E) * V * E' * a := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = _ := by rw [z, haa, g1]; simp [Matrix.mul_assoc, g1, ← sub_eq_add_neg]
  have l1 : E * (1 : Matrix (Fin s) (Fin s) ℂ) * E' - a * E * (1 : Matrix (Fin s) (Fin s) ℂ) * E' * a = 1 := by
    calc _ = E * E' - a * (E * E') * a := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = e - (1 - e) * (a * a) := by rw [g2, hae, Matrix.mul_assoc]
      _ = 1 := by rw [haa]; simp
  have la : ∀ U : Matrix (Fin s) (Fin s) ℂ, a * (E * U * E' - a * E * U * E' * a) = (E * U * E' - a * E * U * E' * a) * a := by
    intro U
    calc _ = a * E * U * E' - (a * a) * E * U * E' * a := by simp only [Matrix.mul_sub, Matrix.mul_assoc]
      _ = E * U * E' * a - a * E * U * E' * (a * a) := by rw [haa]; simp; abel
      _ = _ := by simp only [Matrix.sub_mul, Matrix.mul_assoc]
  have eaE : e * a * E = 0 := by rw [← g2]; simp only [Matrix.mul_assoc] at z ⊢; rw [z]; simp
  have Eae : E' * a * e = 0 := by rw [← g2, ← Matrix.mul_assoc, z]; simp
  have le : ∀ U : Matrix (Fin s) (Fin s) ℂ, e * (E * U * E' - a * E * U * E' * a) = (E * U * E' - a * E * U * E' * a) * e := by
    intro U
    calc _ = (e * E) * U * E' - (e * a * E) * U * E' * a := by simp only [Matrix.mul_sub, Matrix.mul_assoc]
      _ = E * U * (E' * e) - a * E * U * (E' * a * e) := by rw [eE, Ee, eaE, Eae]; simp
      _ = _ := by simp only [Matrix.sub_mul, Matrix.mul_assoc]
  have lb : ∀ U : Matrix (Fin s) (Fin s) ℂ, b * (E * U * E' - a * E * U * E' * a) = (E * U * E' - a * E * U * E' * a) * b := by
    intro U
    have hA := la U
    have hE := le U
    generalize E * U * E' - a * E * U * E' * a = Z at hA hE ⊢
    have hZ : T * Z = Z * T := by rw [hTe]; simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, hE]; simp
    rw [hbT, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hZ, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  have lf : ∀ U : Matrix (Fin s) (Fin s) ℂ, ∀ i < 2 * N + 1, (E' * f i * E) * U = U * (E' * f i * E) →
      f i * (E * U * E' - a * E * U * E' * a) = (E * U * E' - a * E * U * E' * a) * f i := by
    intro U i hi hU
    have q1 : f i * E = E * (E' * f i * E) := by
      calc f i * E = f i * (e * E) := by rw [eE]
        _ = (E * E') * f i * E := by rw [g2, hfe i hi, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have q2 : E' * f i = (E' * f i * E) * E' := by
      calc E' * f i = (E' * e) * f i := by rw [Ee]
        _ = E' * f i * (E * E') := by rw [g2, Matrix.mul_assoc, hfe i hi, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have q3 : f i * (E * U * E') = (E * U * E') * f i := by
      calc _ = (f i * E) * U * E' := by simp only [Matrix.mul_assoc]
        _ = E * ((E' * f i * E) * U) * E' := by rw [q1]; simp only [Matrix.mul_assoc]
        _ = E * U * ((E' * f i * E) * E') := by rw [hU]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← q2]; simp only [Matrix.mul_assoc]
    have q4 : a * E * U * E' * a = a * (E * U * E') * a := by simp only [Matrix.mul_assoc]
    rw [q4, Matrix.mul_sub, Matrix.sub_mul, q3]
    congr 1
    generalize E * U * E' = Z at q3 ⊢
    have ha' : a * f i = -(f i * a) := by rw [hfa i hi]; simp
    calc f i * (a * Z * a) = (f i * a) * Z * a := by noncomm_ring
      _ = -(a * (f i * Z) * a) := by rw [hfa i hi]; noncomm_ring
      _ = -(a * Z * (f i * a)) := by rw [q3]; noncomm_ring
      _ = _ := by rw [hfa i hi]; noncomm_ring
  have all : ∀ U : Matrix (Fin s) (Fin s) ℂ, (∀ i < 2 * N + 1, (E' * f i * E) * U = U * (E' * f i * E)) →
      ∀ i < 2 * (N + 1) + 1, f i * (E * U * E' - a * E * U * E' * a) = (E * U * E' - a * E * U * E' * a) * f i := by
    intro U hU i hi
    rcases (by omega : i < 2 * N + 1 ∨ i = 2 * N + 1 ∨ i = 2 * N + 2) with h | h | h
    · exact lf U i h (hU i h)
    · rw [h, ← ha]; exact la U
    · rw [h, ← hb]; exact lb U
  refine ⟨E * X * E' - a * E * X * E' * a, E * Y * E' - a * E * Y * E' * a, ?_, ?_, ?_, fun i hi => ⟨?_, ?_⟩⟩
  · rw [lm, x1, l1]
  · rw [lm, x2, l1]
  · rw [lm, lm, x3]; simp; abel
  · exact all X (fun i hi => (x4 i hi).1) i hi
  · exact all Y (fun i hi => (x4 i hi).2) i hi

lemma four (N : ℕ) (H : P N (-1) (-1)) : P (N + 1) 1 1 ∧ P (N + 4) (-1) (-1) := by
  have a1 := step N (-1) (-1) (by norm_num) H
  norm_num at a1
  have a2 := step _ _ _ (by norm_num) a1
  norm_num at a2
  have a3 := step _ _ _ (by norm_num) a2
  norm_num at a3
  have a4 := step _ _ _ (by norm_num) a3
  norm_num at a4
  exact ⟨a1, a4⟩

lemma main (c : ℕ) : P (4 * c + 1) 1 1 := by
  have : ∀ c : ℕ, P (4 * c) (-1) (-1) := fun c => by
    induction c with
    | zero => exact base
    | succ c ih => exact (four _ ih).2
  exact (four _ (this c)).1


lemma cx_mul {α β γ : Type} [Fintype β] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (M * N).map (fun y : ℝ => (y : ℂ)) = M.map (fun y : ℝ => (y : ℂ)) * N.map (fun y : ℝ => (y : ℂ)) := by
  ext i j
  simp [Matrix.mul_apply]

lemma cx_one {α : Type} [DecidableEq α] : (1 : Matrix α α ℝ).map (fun y : ℝ => (y : ℂ)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma cx_neg {α β : Type} (M : Matrix α β ℝ) :
    (-M).map (fun y : ℝ => (y : ℂ)) = -(M.map (fun y : ℝ => (y : ℂ))) := by
  ext i j; simp

lemma cj_cx {α β : Type} (M : Matrix α β ℝ) :
    cj (M.map (fun y : ℝ => (y : ℂ))) = M.map (fun y : ℝ => (y : ℂ)) := by
  ext i j; simp [cj]

/-- polarization -/
lemma polar {n m : ℕ} (l : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ a, l a * (l a)ᵀ = (dotProduct a a) • 1 ∧ (l a)ᵀ * l a = (dotProduct a a) • 1) (a b : Fin n → ℝ)
    (hab : dotProduct a b = 0) : l a * (l b)ᵀ = -(l b * (l a)ᵀ) ∧ (l a)ᵀ * l b = -((l b)ᵀ * l a) := by
  have hba : dotProduct b a = 0 := by rw [dotProduct_comm, hab]
  have h1 := h (a + b)
  simp only [map_add, transpose_add, Matrix.add_mul, Matrix.mul_add, add_dotProduct, dotProduct_add, hab, hba,
    (h a).1, (h a).2, (h b).1, (h b).2, add_smul, zero_smul, add_zero, zero_add] at h1
  constructor
  · rw [eq_neg_iff_add_eq_zero]
    have := h1.1
    rw [← sub_eq_zero] at this
    rw [← this]; abel
  · rw [eq_neg_iff_add_eq_zero]
    have := h1.2
    rw [← sub_eq_zero] at this
    rw [← this]; abel

/-- two anticommuting involutions in the commutant split the space as a double -/
lemma double {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) (hX : X * X = 1) (hY : Y * Y = 1) (hXY : X * Y = -(Y * X)) :
    ∃ (k : ℕ) (E : Matrix (Fin m) (Fin k) ℂ) (E' : Matrix (Fin k) (Fin m) ℂ)
      (R : Matrix (Fin m) (Fin k ⊕ Fin k) ℂ) (R' : Matrix (Fin k ⊕ Fin k) (Fin m) ℂ),
      R' * R = 1 ∧ R * R' = 1 ∧
      ∀ g : Matrix (Fin m) (Fin m) ℂ, g * X = X * g → g * Y = Y * g →
        R' * g * R = fromBlocks (E' * g * E) 0 0 (E' * g * E) := by
  obtain ⟨e, he⟩ : ∃ e : Matrix (Fin m) (Fin m) ℂ, e = (1 / 2 : ℂ) • (1 + X) := ⟨_, rfl⟩
  have hee : e * e = e := by
    rw [he, smul_mul_smul_comm, mul_add, add_mul, add_mul, hX]; simp; module
  have hYe : Y * e = (1 - e) * Y := by
    rw [he, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hXY]; simp; module
  obtain ⟨k, E, E', g1, g2⟩ := split e hee
  have eE : e * E = E := by rw [← g2, Matrix.mul_assoc, g1, Matrix.mul_one]
  have Ee : E' * e = E' := by rw [← g2, ← Matrix.mul_assoc, g1, Matrix.one_mul]
  -- an operator that commutes with X and Y has no off-diagonal part
  have z : ∀ g : Matrix (Fin m) (Fin m) ℂ, g * X = X * g → E' * (g * Y) * E = 0 := by
    intro g hg
    have hge : g * e = e * g := by
      rw [he, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hg]; simp
    calc E' * (g * Y) * E = E' * g * (Y * e) * E := by
          simp only [Matrix.mul_assoc]; rw [eE]
      _ = (E' * g - E' * (g * e)) * Y * E := by
          rw [hYe]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.one_mul]
      _ = (E' * g - (E' * e) * g) * Y * E := by rw [hge, Matrix.mul_assoc E' e g]
      _ = 0 := by rw [Ee]; simp
  have key : ∀ g : Matrix (Fin m) (Fin m) ℂ, g * X = X * g → g * Y = Y * g →
      fromRows E' (E' * Y) * g * fromCols E (Y * E) = fromBlocks (E' * g * E) 0 0 (E' * g * E) := by
    intro g hX' hY'
    rw [fromRows_mul, fromRows_mul_fromCols]
    congr 1
    · rw [← z g hX']; simp only [Matrix.mul_assoc]
    · rw [← z g hX', hY']; simp only [Matrix.mul_assoc]
    · calc E' * Y * g * (Y * E) = E' * (Y * (g * Y)) * E := by simp only [Matrix.mul_assoc]
        _ = E' * ((Y * Y) * g) * E := by rw [hY', Matrix.mul_assoc Y Y g]
        _ = _ := by rw [hY, Matrix.one_mul]
  refine ⟨k, E, E', fromCols E (Y * E), fromRows E' (E' * Y), ?_, ?_, key⟩
  · have := key 1 (by simp) (by simp)
    rw [Matrix.mul_one, Matrix.mul_one, g1, fromBlocks_one] at this
    exact this
  · rw [fromCols_mul_fromRows]
    calc E * E' + Y * E * (E' * Y) = E * E' + Y * (E * E') * Y := by simp only [Matrix.mul_assoc]
      _ = e + (1 - e) * (Y * Y) := by rw [g2, hYe, Matrix.mul_assoc]
      _ = 1 := by rw [hY]; simp

theorem final (c m : ℕ) (l : (Fin (8 * c + 4) → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ a, l a * (l a)ᵀ = (dotProduct a a) • 1 ∧ (l a)ᵀ * l a = (dotProduct a a) • 1) :
    ∃ (k : ℕ) (u : (Fin (8 * c + 4) → ℝ) →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ)
      (P Q' : Matrix (Fin k ⊕ Fin k) (Fin m) ℂ) (P' Q : Matrix (Fin m) (Fin k ⊕ Fin k) ℂ),
      P * P' = 1 ∧ P' * P = 1 ∧ Q * Q' = 1 ∧ Q' * Q = 1 ∧
      ∀ a, P * (l a).map (fun y : ℝ => (y : ℂ)) * Q = fromBlocks (u a) 0 0 (u a) := by
  let C : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℂ := fun M => M.map (fun y : ℝ => (y : ℂ))
  let v : ℕ → Fin (8 * c + 4) → ℝ := fun i => if hi : i < 8 * c + 4 then Pi.single ⟨i, hi⟩ 1 else 0
  have v1 : ∀ i < 8 * c + 4, dotProduct (v i) (v i) = 1 := fun i hi => by simp [v, hi]
  have v2 : ∀ i < 8 * c + 4, ∀ j < 8 * c + 4, i ≠ j → dotProduct (v i) (v j) = 0 := fun i hi j hj hij => by
    simp [v, hi, hj, hij]
  have w1 : ∀ i < 8 * c + 4, l (v i) * (l (v i))ᵀ = 1 ∧ (l (v i))ᵀ * l (v i) = 1 := fun i hi => by
    have := h (v i); rwa [v1 i hi, one_smul] at this
  have h0 : 0 < 8 * c + 4 := by omega
  let g : ℕ → Matrix (Fin m) (Fin m) ℝ := fun i => (l (v 0))ᵀ * l (v (i + 1))
  -- products of generators
  have gg : ∀ i < 8 * c + 3, ∀ j, g i * g j = -((l (v (i + 1)))ᵀ * l (v (j + 1))) := by
    intro i hi j
    have p := (polar l h (v (i + 1)) (v 0) (v2 _ (by omega) _ h0 (by omega))).1
    calc g i * g j = (l (v 0))ᵀ * (l (v (i + 1)) * (l (v 0))ᵀ) * l (v (j + 1)) := by
          simp only [g, Matrix.mul_assoc]
      _ = -(((l (v 0))ᵀ * l (v 0)) * (l (v (i + 1)))ᵀ * l (v (j + 1))) := by
          rw [p]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = _ := by rw [(w1 0 h0).2, Matrix.one_mul]
  have e3 : 2 * (4 * c + 1) + 1 = 8 * c + 3 := by ring
  obtain ⟨X, Y, x1, x2, x3, x4⟩ := main c m (fun i => C (g i)) 1
    (fun i hi => by
      rw [e3] at hi
      change C (g i) * C (g i) = -1
      rw [← cx_mul, gg i hi, (w1 _ (by omega)).2, cx_neg, cx_one])
    (fun i hi j hj hij => by
      rw [e3] at hi hj
      change C (g i) * C (g j) = -(C (g j) * C (g i))
      rw [← cx_mul, ← cx_mul, gg i hi, gg j hj, ← cx_neg,
        (polar l h (v (i + 1)) (v (j + 1)) (v2 _ (by omega) _ (by omega) (by omega))).2])
    (fun i hi => by
      change 1 * cj (C (g i)) = (1 : ℂ) • (C (g i) * 1)
      rw [cj_cx]; simp [C])
    (by rw [cj_one]; simp)
  obtain ⟨k, E, E', R, R', r1, r2, r3⟩ := double X Y x1 x2 x3
  -- commutation for all vectors
  have cl : ∀ Z : Matrix (Fin m) (Fin m) ℂ, (∀ i < 8 * c + 3, C (g i) * Z = Z * C (g i)) →
      ∀ a, C ((l (v 0))ᵀ * l a) * Z = Z * C ((l (v 0))ᵀ * l a) := by
    intro Z hZ a
    let D : (Fin (8 * c + 4) → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ :=
      { toFun := fun a => C ((l (v 0))ᵀ * l a) * Z - Z * C ((l (v 0))ᵀ * l a)
        map_add' := fun a b => by
          have : C ((l (v 0))ᵀ * l (a + b)) = C ((l (v 0))ᵀ * l a) + C ((l (v 0))ᵀ * l b) := by
            rw [map_add, Matrix.mul_add]; ext i j; simp [C]
          rw [this, Matrix.add_mul, Matrix.mul_add]; abel
        map_smul' := fun t a => by
          have : C ((l (v 0))ᵀ * l (t • a)) = t • C ((l (v 0))ᵀ * l a) := by
            rw [map_smul, Matrix.mul_smul]; ext i j; simp [C]
          rw [this, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]; rfl }
    have hD : D = 0 := by
      refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      change C ((l (v 0))ᵀ * l (Pi.single i 1)) * Z - Z * C ((l (v 0))ᵀ * l (Pi.single i 1)) = 0
      have hv : (Pi.single i 1 : Fin (8 * c + 4) → ℝ) = v i.val := by simp [v]
      rw [hv, sub_eq_zero]
      rcases Nat.eq_zero_or_pos i.val with hi | hi
      · rw [hi, (w1 0 h0).2]
        change (1 : Matrix (Fin m) (Fin m) ℝ).map _ * Z = Z * (1 : Matrix (Fin m) (Fin m) ℝ).map _
        rw [cx_one]; simp
      · have := hZ (i.val - 1) (by omega)
        have e : i.val - 1 + 1 = i.val := by omega
        simp only [g, e] at this
        exact this
    exact sub_eq_zero.1 (LinearMap.congr_fun hD a)
  refine ⟨k, { toFun := fun a => E' * C ((l (v 0))ᵀ * l a) * E
               map_add' := fun a b => ?_
               map_smul' := fun t a => ?_ }, R' * C (l (v 0))ᵀ, R', C (l (v 0)) * R, R, ?_, ?_, r2, r1, fun a => ?_⟩
  · have : C ((l (v 0))ᵀ * l (a + b)) = C ((l (v 0))ᵀ * l a) + C ((l (v 0))ᵀ * l b) := by
      rw [map_add, Matrix.mul_add]; ext i j; simp [C]
    rw [this, Matrix.mul_add, Matrix.add_mul]
  · have : C ((l (v 0))ᵀ * l (t • a)) = t • C ((l (v 0))ᵀ * l a) := by
      rw [map_smul, Matrix.mul_smul]; ext i j; simp [C]
    rw [this, Matrix.mul_smul, Matrix.smul_mul]; rfl
  · calc _ = R' * (C (l (v 0))ᵀ * C (l (v 0))) * R := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [← cx_mul, (w1 0 h0).2, cx_one, Matrix.mul_one, r1]
  · calc _ = C (l (v 0)) * (R * R') * C (l (v 0))ᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [r2, Matrix.mul_one, ← cx_mul, (w1 0 h0).1, cx_one]
  · have := r3 (C ((l (v 0))ᵀ * l a)) (cl X (fun i hi => (x4 i (by omega)).1) a)
      (cl Y (fun i hi => (x4 i (by omega)).2) a)
    change R' * C (l (v 0))ᵀ * C (l a) * R = fromBlocks (E' * C ((l (v 0))ᵀ * l a) * E) 0 0 (E' * C ((l (v 0))ᵀ * l a) * E)
    rw [← this, Matrix.mul_assoc R', ← cx_mul]

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2.final
