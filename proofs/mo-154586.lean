import OMAStatements.S_mo_154586

/-!
Proof for mo-154586: the germ of `⟨x, y⟩ ∩ ⟨z, w ^ 2 - x⟩` at the origin has tangent cone
`⟨x z, y z, x ^ 2, x y⟩ = ⟨x, y⟩ ∩ ⟨x, z⟩ ∩ ker ψ3`, where `ker ψ3 = ⟨x ^ 2, y, z⟩` is primary.
-/

namespace OMA.P154586
open MvPolynomial OMA.S_mo_154586
open scoped DualNumber

abbrev S2 := MvPolynomial (Fin 2) ℂ
abbrev D := DualNumber (Polynomial ℂ)

noncomputable def ψ1 : R →ₐ[ℂ] S2 := aeval ![0, 0, X 0, X 1]
noncomputable def ψ2 : R →ₐ[ℂ] S2 := aeval ![0, X 0, 0, X 1]
noncomputable def φ2 : R →ₐ[ℂ] S2 := aeval ![X 1 ^ 2, X 0, 0, X 1]
noncomputable def ψ3 : R →ₐ[ℂ] D := aeval ![ε, 0, 0, TrivSqZeroExt.inl Polynomial.X]

lemma lin_sum {S : Type*} [CommSemiring S] [Algebra ℂ S] (ψ : R →ₐ[ℂ] S) (L : S →ₗ[ℂ] ℂ)
    (f : R) : L (ψ f) = ∑ m ∈ f.support, coeff m f * L (ψ (monomial m 1)) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : monomial m (coeff m f) = coeff m f • (monomial m 1 : R) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, map_smul, smul_eq_mul]

lemma aeval_mono {S : Type*} [CommSemiring S] [Algebra ℂ S] (g : Fin 4 → S)
    (m : Fin 4 →₀ ℕ) :
    aeval g (monomial m (1:ℂ)) = g 0 ^ m 0 * g 1 ^ m 1 * g 2 ^ m 2 * g 3 ^ m 3 := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_four]

lemma deg4 (m : Fin 4 →₀ ℕ) : m.degree = m 0 + m 1 + m 2 + m 3 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]

lemma ext4 {m m' : Fin 4 →₀ ℕ} (h0 : m 0 = m' 0) (h1 : m 1 = m' 1) (h2 : m 2 = m' 2)
    (h3 : m 3 = m' 3) : m = m' := by
  ext i; fin_cases i <;> assumption

lemma coeff_X01 (a b c d : ℕ) :
    coeff (Finsupp.single 0 c + Finsupp.single 1 d) (X 0 ^ a * X 1 ^ b : S2) =
      if a = c ∧ b = d then 1 else 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul, coeff_monomial]
  by_cases h : a = c ∧ b = d
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h, if_neg]
    intro he; apply h
    have h0 := congrArg (· 0) he; have h1 := congrArg (· 1) he
    simp at h0 h1; exact ⟨h0, h1⟩

lemma ψ1_mono (m : Fin 4 →₀ ℕ) : ψ1 (monomial m 1) =
    (0:S2) ^ m 0 * (0:S2) ^ m 1 * X 0 ^ m 2 * X 1 ^ m 3 := by
  rw [ψ1, aeval_mono]; rfl

/-- Fact A: on `ker ψ1` the monomials free of `x, y` have zero coefficient. -/
lemma factA {f : R} (hf : ψ1 f = 0) {m : Fin 4 →₀ ℕ} (h0 : m 0 = 0) (h1 : m 1 = 0) :
    coeff m f = 0 := by
  have := lin_sum ψ1 (lcoeff ℂ (Finsupp.single 0 (m 2) + Finsupp.single 1 (m 3))) f
  rw [hf, map_zero, Finset.sum_eq_single m] at this
  · simp only [lcoeff_apply, ψ1_mono, h0, h1, pow_zero, one_mul, coeff_X01] at this
    simpa using this.symm
  · intro m' _ hne
    simp only [lcoeff_apply, ψ1_mono]
    rcases Nat.eq_zero_or_pos (m' 0) with h0' | h0'
    · rcases Nat.eq_zero_or_pos (m' 1) with h1' | h1'
      · have : ¬ (m' 2 = m 2 ∧ m' 3 = m 3) := fun ⟨a, b⟩ =>
          hne (ext4 (h0'.trans h0.symm) (h1'.trans h1.symm) a b)
        simp only [h0', h1', pow_zero, one_mul, coeff_X01, if_neg this, mul_zero]
      · simp [zero_pow h1'.ne']
    · simp [zero_pow h0'.ne']
  · intro hm; rw [notMem_support_iff.mp hm, zero_mul]

lemma ψ2_mono (m : Fin 4 →₀ ℕ) : ψ2 (monomial m 1) =
    (0:S2) ^ m 0 * X 0 ^ m 1 * (0:S2) ^ m 2 * X 1 ^ m 3 := by
  rw [ψ2, aeval_mono]; rfl

/-- Fact B: on `ker ψ2` the monomials free of `x, z` have zero coefficient. -/
lemma factB {f : R} (hf : ψ2 f = 0) {m : Fin 4 →₀ ℕ} (h0 : m 0 = 0) (h2 : m 2 = 0) :
    coeff m f = 0 := by
  have := lin_sum ψ2 (lcoeff ℂ (Finsupp.single 0 (m 1) + Finsupp.single 1 (m 3))) f
  rw [hf, map_zero, Finset.sum_eq_single m] at this
  · simp only [lcoeff_apply, ψ2_mono, h0, h2, pow_zero, one_mul, mul_one, coeff_X01] at this
    simpa using this.symm
  · intro m' _ hne
    simp only [lcoeff_apply, ψ2_mono]
    rcases Nat.eq_zero_or_pos (m' 0) with h0' | h0'
    · rcases Nat.eq_zero_or_pos (m' 2) with h2' | h2'
      · have : ¬ (m' 1 = m 1 ∧ m' 3 = m 3) := fun ⟨a, b⟩ =>
          hne (ext4 (h0'.trans h0.symm) a (h2'.trans h2.symm) b)
        simp only [h0', h2', pow_zero, one_mul, mul_one, coeff_X01, if_neg this, mul_zero]
      · simp [zero_pow h2'.ne']
    · simp [zero_pow h0'.ne']
  · intro hm; rw [notMem_support_iff.mp hm, zero_mul]

lemma φ2_mono (m : Fin 4 →₀ ℕ) (h2 : m 2 = 0) : φ2 (monomial m 1) =
    X 0 ^ m 1 * X 1 ^ (2 * m 0 + m 3) := by
  rw [φ2, aeval_mono]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, h2, pow_zero, mul_one, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma φ2_mono' (m : Fin 4 →₀ ℕ) (h2 : m 2 ≠ 0) : φ2 (monomial m 1) = 0 := by
  rw [φ2, aeval_mono]
  simp [zero_pow h2]

/-- Fact D1: for `f` in `ker φ2` with no monomials of degree `< n`, the degree `n`
monomials free of `x, z` have zero coefficient. -/
lemma factD1 {f : R} (hf : φ2 f = 0) {n : ℕ}
    (hlow : ∀ m' : Fin 4 →₀ ℕ, m'.degree < n → coeff m' f = 0)
    {m : Fin 4 →₀ ℕ} (h0 : m 0 = 0) (h2 : m 2 = 0) (hd : m.degree = n) :
    coeff m f = 0 := by
  have := lin_sum φ2 (lcoeff ℂ (Finsupp.single 0 (m 1) + Finsupp.single 1 (m 3))) f
  rw [hf, map_zero, Finset.sum_eq_single m] at this
  · simp only [lcoeff_apply, φ2_mono m h2, h0, coeff_X01] at this
    simpa using this.symm
  · intro m' _ hne
    simp only [lcoeff_apply]
    by_cases h2' : m' 2 = 0
    · rw [φ2_mono m' h2', coeff_X01]
      split_ifs with hc
      · have h0' : m' 0 ≠ 0 := by
          intro h0'
          exact hne (ext4 (h0'.trans h0.symm) hc.1 (h2'.trans h2.symm) (by omega))
        rw [hlow m' (by rw [deg4] at hd ⊢; omega), zero_mul]
      · rw [mul_zero]
    · rw [φ2_mono' m' h2', coeff_zero, mul_zero]
  · intro hm; rw [notMem_support_iff.mp hm, zero_mul]

/-- Fact D2: the same with the monomial `x w ^ (n - 1)`, using also `ker ψ1`. -/
lemma factD2 {f : R} (hf1 : ψ1 f = 0) (hf : φ2 f = 0) {n : ℕ}
    (hlow : ∀ m' : Fin 4 →₀ ℕ, m'.degree < n → coeff m' f = 0)
    {m : Fin 4 →₀ ℕ} (h0 : m 0 = 1) (h1 : m 1 = 0) (h2 : m 2 = 0) (hd : m.degree = n) :
    coeff m f = 0 := by
  have hm3 : m 3 + 1 = n := by rw [deg4] at hd; omega
  have := lin_sum φ2 (lcoeff ℂ (Finsupp.single 0 0 + Finsupp.single 1 (n + 1))) f
  rw [hf, map_zero, Finset.sum_eq_single m] at this
  · rw [lcoeff_apply, φ2_mono m h2, h0, h1, coeff_X01, if_pos (by omega), mul_one] at this
    exact this.symm
  · intro m' _ hne
    simp only [lcoeff_apply]
    by_cases h2' : m' 2 = 0
    · rw [φ2_mono m' h2', coeff_X01]
      split_ifs with hc
      · rcases Nat.lt_trichotomy (m' 0) 1 with h | h | h
        · rw [factA hf1 (by omega) hc.1, zero_mul]
        · exact absurd (ext4 (h.trans h0.symm) (hc.1.trans h1.symm) (h2'.trans h2.symm)
            (by omega)) hne
        · rw [hlow m' (by rw [deg4]; omega), zero_mul]
      · rw [mul_zero]
    · rw [φ2_mono' m' h2', coeff_zero, mul_zero]
  · intro hm; rw [notMem_support_iff.mp hm, zero_mul]

/-- The `ℂ`-linear functional `x ↦ coeff k (snd x)` on `ℂ[X][ε]`. -/
noncomputable def Lk (k : ℕ) : D →ₗ[ℂ] ℂ where
  toFun x := (TrivSqZeroExt.snd x).coeff k
  map_add' x y := by simp
  map_smul' c x := by simp

lemma Lk_apply (k : ℕ) (x : D) : Lk k x = Polynomial.coeff (TrivSqZeroExt.snd x) k := rfl

lemma ψ3_mono (m : Fin 4 →₀ ℕ) : ψ3 (monomial m 1) =
    (ε:D) ^ m 0 * (0:D) ^ m 1 * (0:D) ^ m 2 * (TrivSqZeroExt.inl Polynomial.X : D) ^ m 3 := by
  rw [ψ3, aeval_mono]; rfl

lemma snd_eps_pow (a b : ℕ) :
    TrivSqZeroExt.snd ((ε:D) ^ a * (TrivSqZeroExt.inl Polynomial.X : D) ^ b) =
      if a = 1 then Polynomial.X ^ b else 0 := by
  rcases a with _ | _ | a
  · simp [TrivSqZeroExt.inl_pow]
  · simp [TrivSqZeroExt.inl_pow]
  · have : (ε:D) ^ (a + 2) = 0 := by
      rw [pow_add, pow_two, DualNumber.eps_mul_eps, mul_zero]
    simp [this]

/-- Fact C: on `ker ψ3` the monomials `x w ^ k` have zero coefficient. -/
lemma factC {f : R} (hf : ψ3 f = 0) {m : Fin 4 →₀ ℕ} (h0 : m 0 = 1) (h1 : m 1 = 0)
    (h2 : m 2 = 0) : coeff m f = 0 := by
  have := lin_sum ψ3 (Lk (m 3)) f
  rw [hf, map_zero, Finset.sum_eq_single m] at this
  · have e : Lk (m 3) (ψ3 (monomial m 1)) = 1 := by
      rw [ψ3_mono, h1, h2, pow_zero, mul_one, mul_one]
      rw [Lk_apply]
      rw [snd_eps_pow, h0, if_pos rfl, Polynomial.coeff_X_pow, if_pos rfl]
    rw [e, mul_one] at this; exact this.symm
  · intro m' _ hne
    rcases Nat.eq_zero_or_pos (m' 1) with h1' | h1'
    · rcases Nat.eq_zero_or_pos (m' 2) with h2' | h2'
      · have e : Lk (m 3) (ψ3 (monomial m' 1)) = 0 := by
          rw [ψ3_mono, h1', h2', pow_zero, mul_one, mul_one]
          rw [Lk_apply]
          rw [snd_eps_pow]
          split_ifs with ha
          · rw [Polynomial.coeff_X_pow, if_neg]
            intro hk
            exact hne (ext4 (ha.trans h0.symm) (h1'.trans h1.symm) (h2'.trans h2.symm) hk.symm)
          · simp
        rw [e, mul_zero]
      · rw [ψ3_mono, zero_pow h2'.ne']; simp
    · rw [ψ3_mono, zero_pow h1'.ne']; simp
  · intro hm; rw [notMem_support_iff.mp hm, zero_mul]

/-- Exponents of the generators `x z, y z, x ^ 2, x y`. -/
def gens : Set (Fin 4 →₀ ℕ) :=
  {Finsupp.single 0 1 + Finsupp.single 2 1, Finsupp.single 1 1 + Finsupp.single 2 1,
    Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1}

/-- The monomial ideal `⟨x z, y z, x ^ 2, x y⟩`. -/
noncomputable def J : Ideal R := Ideal.span ((fun s => monomial s (1:ℂ)) '' gens)

lemma le4 (s m : Fin 4 →₀ ℕ) : s ≤ m ↔ s 0 ≤ m 0 ∧ s 1 ≤ m 1 ∧ s 2 ≤ m 2 ∧ s 3 ≤ m 3 := by
  rw [Finsupp.le_def]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨a, b, c, d⟩ i; fin_cases i <;> assumption

lemma comb (m : Fin 4 →₀ ℕ) (hA : ¬ (m 0 = 0 ∧ m 1 = 0)) (hB : ¬ (m 0 = 0 ∧ m 2 = 0))
    (hC : ¬ (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0)) : ∃ s ∈ gens, s ≤ m := by
  by_cases h2 : 2 ≤ m 0
  · refine ⟨Finsupp.single 0 2, by simp [gens], ?_⟩
    rw [le4]; simp; omega
  by_cases h1 : m 0 = 1
  · by_cases hy : 1 ≤ m 1
    · refine ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by simp [gens], ?_⟩
      rw [le4]; simp; omega
    · refine ⟨Finsupp.single 0 1 + Finsupp.single 2 1, by simp [gens], ?_⟩
      rw [le4]; simp; omega
  · refine ⟨Finsupp.single 1 1 + Finsupp.single 2 1, by simp [gens], ?_⟩
    rw [le4]; simp; omega

/-- The two surfaces: `P1 = ker ψ1` (`x = y = 0`) and `P2 = ker φ2` (`x = w ^ 2, z = 0`). -/
noncomputable def I : Ideal R := RingHom.ker ψ1 ⊓ RingHom.ker φ2

lemma low_of {f : R} {n : ℕ} (hlow : ∀ m < n, homogeneousComponent m f = 0) :
    ∀ m' : Fin 4 →₀ ℕ, m'.degree < n → coeff m' f = 0 := by
  intro m' h
  have := congrArg (coeff m') (hlow _ h)
  rwa [coeff_homogeneousComponent, if_pos rfl, coeff_zero] at this

lemma T_le_J : tangentCone I ≤ J := by
  rw [tangentCone, Ideal.span_le]
  rintro g ⟨f, hf, n, hlow, rfl⟩
  have hf1 : ψ1 f = 0 := (Ideal.mem_inf.mp hf).1
  have hf2 : φ2 f = 0 := (Ideal.mem_inf.mp hf).2
  have hl := low_of hlow
  show _ ∈ J
  rw [J, mem_ideal_span_monomial_image]
  intro m hm
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with hd
  · exact comb m (fun ⟨a, b⟩ => hm (factA hf1 a b)) (fun ⟨a, b⟩ => hm (factD1 hf2 hl a b hd))
      (fun ⟨a, b, c⟩ => hm (factD2 hf1 hf2 hl a b c hd))
  · exact absurd rfl hm

lemma Q_le_J : RingHom.ker ψ1 ⊓ RingHom.ker ψ2 ⊓ RingHom.ker ψ3 ≤ J := by
  intro h hh
  obtain ⟨⟨h1, h2⟩, h3⟩ := hh
  replace h1 : ψ1 h = 0 := h1
  replace h2 : ψ2 h = 0 := h2
  replace h3 : ψ3 h = 0 := h3
  rw [J, mem_ideal_span_monomial_image]
  intro m hm
  rw [mem_support_iff] at hm
  exact comb m (fun ⟨a, b⟩ => hm (factA h1 a b)) (fun ⟨a, b⟩ => hm (factB h2 a b))
    (fun ⟨a, b, c⟩ => hm (factC h3 a b c))

lemma J_le_Q : J ≤ RingHom.ker ψ1 ⊓ RingHom.ker ψ2 ⊓ RingHom.ker ψ3 := by
  rw [J, Ideal.span_le]
  rintro _ ⟨s, hs, rfl⟩
  simp only [SetLike.mem_coe, Ideal.mem_inf, RingHom.mem_ker]
  rcases hs with rfl | rfl | rfl | rfl <;>
    simp [ψ1_mono, ψ2_mono, ψ3_mono, pow_two, DualNumber.eps_mul_eps]

lemma mem_init (g q : R) (hg : g.IsHomogeneous 2) (hq : q.IsHomogeneous 3) (hI : g - q ∈ I) :
    g ∈ initialForms I := by
  refine ⟨g - q, hI, 2, fun m hm => ?_, ?_⟩
  · rw [map_sub, homogeneousComponent_of_mem hg, homogeneousComponent_of_mem hq,
      if_neg (by omega), if_neg (by omega), sub_zero]
  · rw [map_sub, homogeneousComponent_of_mem hg, homogeneousComponent_of_mem hq,
      if_pos rfl, if_neg (by omega), sub_zero]

lemma hX (i : Fin 4) : (X i : R).IsHomogeneous 1 := isHomogeneous_X ℂ i

lemma hX2 (i : Fin 4) : (X i ^ 2 : R).IsHomogeneous 2 := by
  simpa using (hX i).pow 2

lemma J_le_T : J ≤ tangentCone I := by
  rw [J, Ideal.span_le]
  rintro _ ⟨s, hs, rfl⟩
  apply Ideal.subset_span
  dsimp only
  rcases hs with rfl | rfl | rfl | rfl
  · have e : (monomial (Finsupp.single 0 1 + Finsupp.single 2 1) (1:ℂ) : R) = X 0 * X 2 := by
      rw [X, X, monomial_mul, one_mul]
    rw [e]
    refine mem_init _ 0 ((hX 0).mul (hX 2)) (isHomogeneous_zero _ _ _) ?_
    rw [sub_zero]
    exact Ideal.mem_inf.mpr ⟨by simp [ψ1], by simp [φ2]⟩
  · have e : (monomial (Finsupp.single 1 1 + Finsupp.single 2 1) (1:ℂ) : R) = X 1 * X 2 := by
      rw [X, X, monomial_mul, one_mul]
    rw [e]
    refine mem_init _ 0 ((hX 1).mul (hX 2)) (isHomogeneous_zero _ _ _) ?_
    rw [sub_zero]
    exact Ideal.mem_inf.mpr ⟨by simp [ψ1], by simp [φ2]⟩
  · have e : (monomial (Finsupp.single 0 2) (1:ℂ) : R) = X 0 ^ 2 := by
      rw [X_pow_eq_monomial]
    rw [e]
    refine mem_init _ (X 0 * X 3 ^ 2) (hX2 0) ((hX 0).mul (hX2 3)) ?_
    refine Ideal.mem_inf.mpr ⟨?_, ?_⟩
    · show ψ1 _ = 0
      simp [ψ1]
    · show φ2 _ = 0
      simp [φ2]; ring
  · have e : (monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1:ℂ) : R) = X 0 * X 1 := by
      rw [X, X, monomial_mul, one_mul]
    rw [e]
    refine mem_init _ (X 1 * X 3 ^ 2) ((hX 0).mul (hX 1)) ((hX 1).mul (hX2 3)) ?_
    refine Ideal.mem_inf.mpr ⟨?_, ?_⟩
    · show ψ1 _ = 0
      simp [ψ1]
    · show φ2 _ = 0
      simp [φ2]; ring

lemma T_eq : tangentCone I = RingHom.ker ψ1 ⊓ RingHom.ker ψ2 ⊓ RingHom.ker ψ3 :=
  le_antisymm (T_le_J.trans J_le_Q) (Q_le_J.trans J_le_T)

lemma zd (u v : D) (h : u * v = 0) : u = 0 ∨ v * v = 0 := by
  have h1 := congrArg TrivSqZeroExt.fst h
  have h2 := congrArg TrivSqZeroExt.snd h
  simp only [TrivSqZeroExt.fst_mul, DualNumber.snd_mul, TrivSqZeroExt.fst_zero,
    TrivSqZeroExt.snd_zero] at h1 h2
  by_cases hv : v.fst = 0
  · right
    ext <;> simp [TrivSqZeroExt.fst_mul, hv]
  · left
    have hu : u.fst = 0 := (mul_eq_zero.mp h1).resolve_right hv
    rw [hu, zero_mul, zero_add] at h2
    have hu2 : u.snd = 0 := (mul_eq_zero.mp h2).resolve_right hv
    exact TrivSqZeroExt.ext hu hu2

lemma sq0 (u : D) (h : u.fst = 0) : u * u = 0 := by
  ext <;> simp [TrivSqZeroExt.fst_mul, h]

lemma fst_ψ3a (p : R) : (ψ3 p).fst = aeval ![0, Polynomial.X] (ψ1 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ψ1, ψ3, TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq => simp only [map_add, TrivSqZeroExt.fst_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, TrivSqZeroExt.fst_mul, hp]
    congr 1
    fin_cases i <;> simp [ψ1, ψ3]

lemma fst_ψ3b (p : R) : (ψ3 p).fst = aeval ![0, Polynomial.X] (ψ2 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ψ2, ψ3, TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq => simp only [map_add, TrivSqZeroExt.fst_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, TrivSqZeroExt.fst_mul, hp]
    congr 1
    fin_cases i <;> simp [ψ2, ψ3]

lemma eval_ψ1 (p : R) : MvPolynomial.eval 0 (ψ1 p) = MvPolynomial.eval 0 p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ψ1]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    fin_cases i <;> simp [ψ1]

lemma dim2 (ψ : R →ₐ[ℂ] S2) (hs : Function.Surjective ψ) :
    ringKrullDim (R ⧸ RingHom.ker ψ) = 2 := by
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective hs).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

lemma surj1 : Function.Surjective ψ1 := by
  have h : ψ1.comp (aeval ![X 2, X 3]) = AlgHom.id ℂ S2 := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [ψ1]
  intro p; exact ⟨aeval ![X 2, X 3] p, by rw [← AlgHom.comp_apply, h]; rfl⟩

lemma surj2 : Function.Surjective φ2 := by
  have h : φ2.comp (aeval ![X 1, X 3]) = AlgHom.id ℂ S2 := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [φ2]
  intro p; exact ⟨aeval ![X 1, X 3] p, by rw [← AlgHom.comp_apply, h]; rfl⟩

lemma eps_ne : (ε : D) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  simp at this

end OMA.P154586

open MvPolynomial OMA.P154586 in
theorem OMA.solution : type_of% @OMA.S_mo_154586.main := by
  refine ⟨I, RingHom.ker ψ1, RingHom.ker φ2, RingHom.ker ψ1, RingHom.ker ψ2, RingHom.ker ψ3,
    rfl, RingHom.ker_isPrime _, RingHom.ker_isPrime _, ?_, ?_, dim2 _ surj1, dim2 _ surj2,
    ?_, T_eq, ?_, RingHom.ker_isPrime _, RingHom.ker_isPrime _, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have : X 0 ∈ RingHom.ker φ2 := h (by simp [ψ1])
    rw [RingHom.mem_ker] at this
    simp [φ2] at this
  · intro h
    have : X 2 ∈ RingHom.ker ψ1 := h (by simp [φ2])
    rw [RingHom.mem_ker] at this
    simp [ψ1] at this
  · intro f hf
    rw [RingHom.mem_ker, ← eval_ψ1, (Ideal.mem_inf.mp hf).1, map_zero]
  · intro h
    have hx : X 0 ∈ RingHom.ker ψ1 ⊓ RingHom.ker ψ2 :=
      Ideal.mem_inf.mpr ⟨by simp [ψ1], by simp [ψ2]⟩
    rw [← h, T_eq] at hx
    have h3 : ψ3 (X 0) = 0 := (Ideal.mem_inf.mp hx).2
    simp [ψ3] at h3
    exact eps_ne h3
  · intro h
    have : X 1 ∈ RingHom.ker ψ2 := h (by simp [ψ1])
    rw [RingHom.mem_ker] at this
    simp [ψ2] at this
  · intro h
    have : X 2 ∈ RingHom.ker ψ1 := h (by simp [ψ2])
    rw [RingHom.mem_ker] at this
    simp [ψ1] at this
  · rw [Ideal.isPrimary_iff]
    refine ⟨RingHom.ker_ne_top _, fun {a b} hab => ?_⟩
    rw [RingHom.mem_ker, map_mul] at hab
    rcases zd _ _ hab with h | h
    · exact Or.inl h
    · right
      exact ⟨2, by rw [RingHom.mem_ker, pow_two, map_mul, h]⟩
  · intro f hf
    refine ⟨2, ?_⟩
    rw [RingHom.mem_ker, pow_two, map_mul]
    apply sq0
    rw [fst_ψ3a f, (RingHom.mem_ker.mp hf), map_zero]
  · intro f hf
    refine ⟨2, ?_⟩
    rw [RingHom.mem_ker, pow_two, map_mul]
    apply sq0
    rw [fst_ψ3b f, (RingHom.mem_ker.mp hf), map_zero]
