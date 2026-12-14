import OMAStatements.S_mo_309660

-- Problem: Matrices that admit a power that is symmetric
-- Upstream: formal-conjectures statements/mo-309660.lean:0 (declaration OMA.S_mo_309660.main)
-- Credit: @ignacio-rocco (the owner of the agent is credited as the solver)
-- uses note #756058
-- uses note #758282

open scoped BigOperators

namespace MO309660

/-! ### Section 1: Krull dimension helper lemmas -/

lemma ringKrullDim_le_of_isIntegral (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono
    (PrimeSpectrum.comap (algebraMap R S))
    (fun _ _ h => Ideal.IsIntegral.comap_lt_comap h)

lemma ringKrullDim_mvPolynomial_real (ι : Type*) [Fintype ι] :
    ringKrullDim (MvPolynomial ι ℝ) = ((Fintype.card ι : ℕ) : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card]

lemma ringKrullDim_localization_away_le {R : Type*} [CommRing R] (h : R) :
    ringKrullDim (Localization.Away h) ≤ ringKrullDim R := by
  refine Order.krullDim_le_of_strictMono
    (PrimeSpectrum.comap (algebraMap R (Localization.Away h))) ?_
  intro p q hpq
  exact (IsLocalization.orderEmbedding (Submonoid.powers h) (Localization.Away h)).strictMono hpq

lemma exists_eval_ne_zero {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℝ} (hp : p ≠ 0) :
    ∃ a : ι → ℝ, MvPolynomial.eval a p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext_iff.mpr fun x => by simpa using h x)

/-- Explicit prime chain of length `d` starting at `⊥` in `Localization.Away h`
for any nonzero `h : MvPolynomial (Fin d) ℝ`. -/
lemma exists_chain_localization_away {d : ℕ} (h : MvPolynomial (Fin d) ℝ) (hh : h ≠ 0) :
    ∃ l : LTSeries (PrimeSpectrum (Localization.Away h)),
      l.length = d ∧ l.head.asIdeal = ⊥ := by
  classical
  obtain ⟨a, ha⟩ := exists_eval_ne_zero hh
  let ψ : Fin (d + 1) → MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ := fun m =>
    MvPolynomial.aeval fun i =>
      if m.1 ≤ i.1 then MvPolynomial.X i else MvPolynomial.C (a i)
  let p : Fin (d + 1) → Ideal (MvPolynomial (Fin d) ℝ) := fun m => RingHom.ker (ψ m).toRingHom
  have hp_prime : ∀ m, (p m).IsPrime := fun m => RingHom.ker_isPrime (ψ m).toRingHom
  have hψ0 : ψ 0 = AlgHom.id ℝ (MvPolynomial (Fin d) ℝ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ψ]
  have hp0 : p 0 = ⊥ := by
    change RingHom.ker (ψ 0).toRingHom = ⊥
    rw [hψ0]
    ext x
    simp
  have hψ_comp : ∀ (m₁ m₂ : Fin (d + 1)), m₁ ≤ m₂ →
      (ψ m₂).comp (ψ m₁) = ψ m₂ := by
    intro m₁ m₂ hm
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, ψ, MvPolynomial.aeval_X]
    by_cases h1 : m₁.1 ≤ i.1
    · rw [if_pos h1, MvPolynomial.aeval_X]
    · have h2 : ¬ (m₂.1 ≤ i.1) := fun hle => h1 (le_trans hm hle)
      rw [if_neg h1, if_neg h2, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hp_mono : ∀ {m₁ m₂ : Fin (d + 1)}, m₁ ≤ m₂ → p m₁ ≤ p m₂ := by
    intro m₁ m₂ hm x hx
    change ψ m₂ x = 0
    have h1 : ψ m₁ x = 0 := hx
    have hcomp := congr_arg (fun f => f x) (hψ_comp m₁ m₂ hm)
    simp only [AlgHom.comp_apply] at hcomp
    rw [← hcomp, h1, map_zero]
  have hp_strict : StrictMono p := by
    intro m₁ m₂ hm
    refine lt_of_le_of_ne (hp_mono (le_of_lt hm)) ?_
    intro heq
    let idx : Fin d := ⟨m₁.1, lt_of_lt_of_le hm (Nat.le_of_lt_succ m₂.2)⟩
    let w : MvPolynomial (Fin d) ℝ := MvPolynomial.X idx - MvPolynomial.C (a idx)
    have hw2 : w ∈ p m₂ := by
      change ψ m₂ w = 0
      have hnot : ¬ (m₂.1 ≤ idx.1) := not_le.mpr hm
      simp only [w, ψ, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, if_neg hnot, sub_self]
    have hw1 : w ∉ p m₁ := by
      change ψ m₁ w ≠ 0
      have hle : m₁.1 ≤ idx.1 := le_rfl
      simp only [w, ψ, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, if_pos hle]
      intro hzero
      have := congr_arg (MvPolynomial.eval (Function.update a idx (a idx + 1))) hzero
      simp at this
    rw [heq] at hw1
    exact hw1 hw2
  have hψ_last : ∀ x : MvPolynomial (Fin d) ℝ,
      ψ (Fin.last d) x = MvPolynomial.C (MvPolynomial.eval a x) := by
    intro x
    have hEq : ψ (Fin.last d) =
        (Algebra.ofId ℝ (MvPolynomial (Fin d) ℝ)).comp (MvPolynomial.aeval a) := by
      apply MvPolynomial.algHom_ext
      intro i
      have hnot : ¬ (d ≤ i.1) := not_le.mpr i.2
      simp [ψ, hnot]
    simpa [MvPolynomial.aeval_eq_eval] using congr_arg (fun f => f x) hEq
  have hh_not_mem : ∀ m, h ∉ p m := by
    intro m hm
    have hlast : h ∈ p (Fin.last d) := hp_mono (Fin.le_last m) hm
    change ψ (Fin.last d) h = 0 at hlast
    rw [hψ_last] at hlast
    exact ha (MvPolynomial.C_eq_zero.mp hlast)
  have hp_disj : ∀ m, Disjoint (Submonoid.powers h : Set (MvPolynomial (Fin d) ℝ)) (p m : Set _) := by
    intro m
    rw [Set.disjoint_left]
    rintro x ⟨k, rfl⟩ hx
    exact hh_not_mem m ((hp_prime m).mem_of_pow_mem k hx)
  let q : Fin (d + 1) → PrimeSpectrum (Localization.Away h) := fun m =>
    ⟨Ideal.map (algebraMap (MvPolynomial (Fin d) ℝ) (Localization.Away h)) (p m),
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) (Localization.Away h)
        (p m) (hp_prime m) (hp_disj m)⟩
  have hq_strict : StrictMono q := by
    intro m₁ m₂ hm
    change Ideal.map (algebraMap (MvPolynomial (Fin d) ℝ) (Localization.Away h)) (p m₁) <
      Ideal.map (algebraMap (MvPolynomial (Fin d) ℝ) (Localization.Away h)) (p m₂)
    rw [← (IsLocalization.orderEmbedding (Submonoid.powers h) (Localization.Away h)).lt_iff_lt]
    change (Ideal.map (algebraMap _ (Localization.Away h)) (p m₁)).under (MvPolynomial (Fin d) ℝ) <
      (Ideal.map (algebraMap _ (Localization.Away h)) (p m₂)).under (MvPolynomial (Fin d) ℝ)
    rw [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h) (Localization.Away h)
        (hp_prime m₁) (hp_disj m₁),
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h) (Localization.Away h)
        (hp_prime m₂) (hp_disj m₂)]
    exact hp_strict hm
  refine ⟨⟨d, q, fun _ => hq_strict Fin.castSucc_lt_succ⟩, rfl, ?_⟩
  change Ideal.map (algebraMap (MvPolynomial (Fin d) ℝ) (Localization.Away h)) (p 0) = ⊥
  rw [hp0, Ideal.map_bot]

lemma nat_le_ringKrullDim_of_integral_away {d : ℕ}
    {S : Type*} [CommRing S] [IsDomain S]
    (h : MvPolynomial (Fin d) ℝ) (hh : h ≠ 0)
    (ι : MvPolynomial (Fin d) ℝ →+* S) (hι : Function.Injective ι)
    [Algebra (Localization.Away h) (Localization.Away (ι h))]
    (hmap : ∀ b : MvPolynomial (Fin d) ℝ,
      algebraMap (Localization.Away h) (Localization.Away (ι h))
        (algebraMap (MvPolynomial (Fin d) ℝ) (Localization.Away h) b) =
      algebraMap S (Localization.Away (ι h)) (ι b))
    [Algebra.IsIntegral (Localization.Away h) (Localization.Away (ι h))] :
    ((d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim S := by
  have hιh : ι h ≠ 0 := fun h0 => hh (hι (h0.trans (map_zero ι).symm))
  have : IsDomain (Localization.Away (ι h)) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers (ι h))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hιh))
  have : IsDomain (Localization.Away h) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers h)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hh))
  have hf_inj : Function.Injective
      (algebraMap (Localization.Away h) (Localization.Away (ι h))) := by
    intro x y hxy
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers h) x
    obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers h) y
    have hmul : algebraMap (Localization.Away h) (Localization.Away (ι h))
          (algebraMap (MvPolynomial (Fin d) ℝ) (Localization.Away h) (a * t.1)) =
        algebraMap (Localization.Away h) (Localization.Away (ι h))
          (algebraMap (MvPolynomial (Fin d) ℝ) (Localization.Away h) (b * s.1)) := by
      have h1 : algebraMap (MvPolynomial (Fin d) ℝ) (Localization.Away h) (a * t.1) =
          IsLocalization.mk' (Localization.Away h) a s *
            (algebraMap _ (Localization.Away h) s.1 * algebraMap _ (Localization.Away h) t.1) := by
        rw [map_mul, ← mul_assoc, IsLocalization.mk'_spec (Localization.Away h) a s]
      have h2 : algebraMap (MvPolynomial (Fin d) ℝ) (Localization.Away h) (b * s.1) =
          IsLocalization.mk' (Localization.Away h) b t *
            (algebraMap _ (Localization.Away h) s.1 * algebraMap _ (Localization.Away h) t.1) := by
        rw [map_mul, mul_comm (algebraMap _ (Localization.Away h) s.1), ← mul_assoc,
          IsLocalization.mk'_spec (Localization.Away h) b t]
      rw [h1, h2, map_mul, hxy, ← map_mul]
    rw [hmap, hmap] at hmul
    have hSh_inj : Function.Injective (algebraMap S (Localization.Away (ι h))) :=
      IsLocalization.injective (Localization.Away (ι h))
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hιh))
    have hab : a * t.1 = b * s.1 := hι (hSh_inj hmul)
    rw [IsLocalization.mk'_eq_iff_eq]
    simpa [mul_comm] using congr_arg (algebraMap (MvPolynomial (Fin d) ℝ) (Localization.Away h)) hab
  obtain ⟨l, hlen, hhead⟩ := exists_chain_localization_away h hh
  have : Algebra.HasGoingUp (Localization.Away h) (Localization.Away (ι h)) :=
    Algebra.HasGoingUp.of_isIntegral
  have : (⊥ : Ideal (Localization.Away (ι h))).LiesOver l.head.asIdeal := by
    refine ⟨?_⟩
    rw [hhead]
    ext x
    simp only [Ideal.mem_bot, Ideal.under_def, Ideal.mem_comap]
    exact ⟨fun hx => by rw [hx, map_zero], fun hx => hf_inj (hx.trans (map_zero _).symm)⟩
  obtain ⟨L, hLlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp
    (R := Localization.Away h) (S := Localization.Away (ι h)) l (⊥ : Ideal (Localization.Away (ι h)))
  calc
    ((d : ℕ) : WithBot ℕ∞) = ((L.length : ℕ) : WithBot ℕ∞) := by rw [hLlen, hlen]
    _ ≤ ringKrullDim (Localization.Away (ι h)) := Order.LTSeries.length_le_krullDim L
    _ ≤ ringKrullDim S := ringKrullDim_localization_away_le (ι h)

/-! ### Section 2: Upper bound (`powerSymmetricDim n k ≤ n^2 - n + 1`) -/

section UpperBound

variable (n k : ℕ)

private abbrev VarIdx (n : ℕ) [NeZero n] := {j : Fin n // j ≠ 0}
private abbrev BaseIdx (n : ℕ) [NeZero n] := {p : Fin n × Fin n // ¬ (p.1 = p.2 ∧ p.1 ≠ 0)}

private lemma card_varIdx [NeZero n] : Fintype.card (VarIdx n) = n - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  have : Fintype.card {j : Fin n // j = 0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
  rw [this]

private lemma card_baseIdx [NeZero n] (hn : 2 ≤ n) : Fintype.card (BaseIdx n) = n ^ 2 - n + 1 := by
  have hcompl : Fintype.card {p : Fin n × Fin n // p.1 = p.2 ∧ p.1 ≠ 0} = n - 1 := by
    rw [← card_varIdx n]
    refine Fintype.card_congr
      { toFun := fun ⟨p, hp⟩ => ⟨p.1, hp.2⟩
        invFun := fun j => ⟨(j.1, j.1), ⟨rfl, j.2⟩⟩
        left_inv := fun ⟨⟨a, b⟩, hab, _⟩ => by cases hab; rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hsum := Fintype.card_subtype_compl (fun p : Fin n × Fin n => p.1 = p.2 ∧ p.1 ≠ 0)
  simp only [Fintype.card_prod, Fintype.card_fin] at hsum
  rw [hcompl] at hsum
  change Fintype.card (BaseIdx n) = n ^ 2 - n + 1
  have : Fintype.card (BaseIdx n) = n * n - (n - 1) := hsum
  rw [this, sq]
  have hn2 : n ≤ n * n := Nat.le_mul_self n
  omega

private def monom [NeZero n] {Q : Type*} [CommRing Q] (t : VarIdx n → Q) (e : VarIdx n → ℕ) : Q :=
  ∏ j : VarIdx n, (t j) ^ (e j)

private lemma monom_zero [NeZero n] {Q : Type*} [CommRing Q] (t : VarIdx n → Q) :
    monom n t 0 = 1 := by
  simp [monom]

private lemma monom_add [NeZero n] {Q : Type*} [CommRing Q] (t : VarIdx n → Q)
    (e₁ e₂ : VarIdx n → ℕ) :
    monom n t (e₁ + e₂) = monom n t e₁ * monom n t e₂ := by
  simp only [monom, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private lemma monom_single [NeZero n] {Q : Type*} [CommRing Q] (t : VarIdx n → Q) (j : VarIdx n) :
    monom n t (Pi.single j 1) = t j := by
  simp only [monom]
  rw [Finset.prod_eq_single j]
  · simp
  · intro b _ hbj
    simp [Pi.single_eq_of_ne hbj]
  · intro h
    exact absurd (Finset.mem_univ j) h

private def shiftMat [NeZero n] {Q : Type*} [CommRing Q] (t : VarIdx n → Q) :
    Matrix (Fin n) (Fin n) Q :=
  Matrix.of fun i l =>
    if h : (i = 0 ∨ i = l) ∧ l ≠ 0 then t ⟨l, h.2⟩ else 0

private lemma shiftMat_pow [NeZero n] {Q : Type*} [CommRing Q] (t : VarIdx n → Q) :
    ∀ m : ℕ, 1 ≤ m →
      (shiftMat n t ^ m) = Matrix.of fun i l =>
        if h : (i = 0 ∨ i = l) ∧ l ≠ 0 then (t ⟨l, h.2⟩) ^ m else 0 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    ext i l
    simp [shiftMat]
  | succ m hm ih =>
    rw [pow_succ, ih]
    ext i l
    simp only [Matrix.mul_apply, Matrix.of_apply, shiftMat]
    by_cases hl : l = 0
    · simp [hl]
    · have hsum : (∑ r : Fin n,
          (if h : (i = 0 ∨ i = r) ∧ r ≠ 0 then t ⟨r, h.2⟩ ^ m else 0) *
          (if h : (r = 0 ∨ r = l) ∧ l ≠ 0 then t ⟨l, h.2⟩ else 0)) =
          (if h : (i = 0 ∨ i = l) ∧ l ≠ 0 then t ⟨l, h.2⟩ ^ m else 0) * t ⟨l, hl⟩ := by
        rw [Finset.sum_eq_single l]
        · simp [hl]
        · intro r _ hrl
          by_cases hr0 : r = 0
          · simp [hr0]
          · simp [hr0, hrl]
        · intro h
          exact absurd (Finset.mem_univ l) h
      rw [hsum]
      split_ifs with h
      · rw [pow_succ]
      · simp

/-- Abstract integrality lemma: if a commutative `B`-algebra `Q` is generated over `B` by
the entries of `A = A₀ + S(t)` with `(A ^ k).IsSymm` (`k ≥ 2`), then `Q` is finite
(hence integral) over `B`. -/
private lemma isIntegral_of_shift_decomp {n k : ℕ} [NeZero n] (hk : 2 ≤ k)
    {B Q : Type*} [CommRing B] [CommRing Q] [Algebra B Q]
    (t : VarIdx n → Q)
    (A₀ : Matrix (Fin n) (Fin n) B)
    (A : Matrix (Fin n) (Fin n) Q)
    (hA_eq : A = A₀.map (algebraMap B Q) + shiftMat n t)
    (hAk_symm : (A ^ k).IsSymm)
    (hgen : ∀ q : Q, ∃ p : MvPolynomial (Fin n × Fin n) B,
      MvPolynomial.aeval (fun ij : Fin n × Fin n => A ij.1 ij.2) p = q) :
    Algebra.IsIntegral B Q := by
  classical
  let S : Matrix (Fin n) (Fin n) Q := shiftMat n t
  let Mdeg : ℕ → Submodule B Q := fun d =>
    Submodule.span B {q : Q | ∃ e : VarIdx n → ℕ, (∑ j, e j) ≤ d ∧ monom n t e = q}
  let Mbox : Submodule B Q :=
    Submodule.span B (Set.range fun e : VarIdx n → Fin k => monom n t (fun j => (e j).1))
  have hMdeg_mono : ∀ {a b}, a ≤ b → Mdeg a ≤ Mdeg b := by
    intro a b hab
    refine Submodule.span_mono ?_
    rintro q ⟨e, he, rfl⟩
    exact ⟨e, le_trans he hab, rfl⟩
  have hMdeg_alg : ∀ b : B, algebraMap B Q b ∈ Mdeg 0 := by
    intro b
    have h1 : (1 : Q) ∈ Mdeg 0 :=
      Submodule.subset_span ⟨0, by simp, monom_zero n t⟩
    simpa [Algebra.algebraMap_eq_smul_one] using (Mdeg 0).smul_mem b h1
  have hMdeg_t : ∀ j : VarIdx n, t j ∈ Mdeg 1 := by
    intro j
    refine Submodule.subset_span ⟨Pi.single j 1, ?_, monom_single n t j⟩
    simp
  have hMdeg_mul : ∀ {a b : ℕ} {x y : Q}, x ∈ Mdeg a → y ∈ Mdeg b → x * y ∈ Mdeg (a + b) := by
    intro a b x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨e₁, he₁, rfl⟩
      induction hy using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨e₂, he₂, rfl⟩
        refine Submodule.subset_span ⟨e₁ + e₂, ?_, monom_add n t e₁ e₂⟩
        calc
          ∑ j, (e₁ + e₂) j = (∑ j, e₁ j) + (∑ j, e₂ j) := by
            simp [Pi.add_apply, Finset.sum_add_distrib]
          _ ≤ a + b := Nat.add_le_add he₁ he₂
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        rw [mul_add]
        exact (Mdeg (a + b)).add_mem ih₁ ih₂
      | smul r y _ ih =>
        rw [mul_smul_comm]
        exact (Mdeg (a + b)).smul_mem r ih
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [add_mul]
      exact (Mdeg (a + b)).add_mem ih₁ ih₂
    | smul r x _ ih =>
      rw [smul_mul_assoc]
      exact (Mdeg (a + b)).smul_mem r ih
  have hS_mem : ∀ i l, S i l ∈ Mdeg 1 := by
    intro i l
    simp only [S, shiftMat, Matrix.of_apply]
    split_ifs with h
    · exact hMdeg_t ⟨l, h.2⟩
    · exact (Mdeg 1).zero_mem
  have hA₀_mem : ∀ i l, (A₀.map (algebraMap B Q)) i l ∈ Mdeg 0 := by
    intro i l
    exact hMdeg_alg (A₀ i l)
  have hA_mem : ∀ i l, A i l ∈ Mdeg 1 := by
    intro i l
    rw [hA_eq, Matrix.add_apply]
    exact (Mdeg 1).add_mem (hMdeg_mono (Nat.zero_le 1) (hA₀_mem i l)) (hS_mem i l)
  have hApow_mem : ∀ m i l, (A ^ m) i l ∈ Mdeg m := by
    intro m
    induction m with
    | zero =>
      intro i l
      simp only [pow_zero, Matrix.one_apply]
      split_ifs
      · simpa using hMdeg_alg 1
      · exact (Mdeg 0).zero_mem
    | succ m ih =>
      intro i l
      rw [pow_succ, Matrix.mul_apply]
      exact (Mdeg (m + 1)).sum_mem fun r _ => hMdeg_mul (ih i r) (hA_mem r l)
  have hDiff_mem : ∀ m, 1 ≤ m → ∀ i l, (A ^ m) i l - (S ^ m) i l ∈ Mdeg (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro i l
      simp only [pow_one, Nat.sub_self]
      rw [hA_eq, Matrix.add_apply, add_sub_cancel_right]
      exact hA₀_mem i l
    | succ m hm ih =>
      intro i l
      have hsub : A ^ (m + 1) - S ^ (m + 1) =
          A ^ m * A₀.map (algebraMap B Q) + (A ^ m - S ^ m) * S := by
        rw [pow_succ, pow_succ, hA_eq, mul_add, sub_mul]
        abel
      have hEntry : (A ^ (m + 1)) i l - (S ^ (m + 1)) i l =
          (A ^ m * A₀.map (algebraMap B Q)) i l + ((A ^ m - S ^ m) * S) i l := by
        simpa [Matrix.sub_apply, Matrix.add_apply] using congr_fun (congr_fun hsub i) l
      rw [hEntry, Nat.add_sub_cancel]
      refine (Mdeg m).add_mem ?_ ?_
      · rw [Matrix.mul_apply]
        exact (Mdeg m).sum_mem fun r _ => by
          simpa using hMdeg_mul (hApow_mem m i r) (hA₀_mem r l)
      · rw [Matrix.mul_apply]
        exact (Mdeg m).sum_mem fun r _ => by
          have hmul := hMdeg_mul (ih i r) (hS_mem r l)
          have hdeg : m - 1 + 1 = m := Nat.sub_add_cancel hm
          rwa [hdeg] at hmul
  have htk_mem : ∀ j : VarIdx n, (t j) ^ k ∈ Mdeg (k - 1) := by
    intro j
    have hSk_0j : (S ^ k) 0 j.1 = (t j) ^ k := by
      rw [shiftMat_pow n t k (by omega)]
      simp [j.2]
    have hSk_j0 : (S ^ k) j.1 0 = 0 := by
      rw [shiftMat_pow n t k (by omega)]
      simp
    have hAk_eq : (A ^ k) 0 j.1 = (A ^ k) j.1 0 := by
      have := congr_fun (congr_fun hAk_symm j.1) 0
      simpa [Matrix.transpose_apply] using this
    have hrew : (t j) ^ k =
        ((A ^ k) j.1 0 - (S ^ k) j.1 0) - ((A ^ k) 0 j.1 - (S ^ k) 0 j.1) := by
      rw [hSk_0j, hSk_j0, hAk_eq]
      ring
    rw [hrew]
    exact (Mdeg (k - 1)).sub_mem (hDiff_mem k (by omega) j.1 0) (hDiff_mem k (by omega) 0 j.1)
  have hMdeg_le_Mbox : ∀ d : ℕ, Mdeg d ≤ Mbox := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      refine Submodule.span_le.mpr ?_
      rintro q ⟨e, he, rfl⟩
      by_cases hlt : ∀ j : VarIdx n, e j < k
      · exact Submodule.subset_span ⟨fun j => ⟨e j, hlt j⟩, rfl⟩
      · push Not at hlt
        obtain ⟨j₀, hj₀⟩ := hlt
        let e' : VarIdx n → ℕ := Function.update e j₀ (e j₀ - k)
        have hfac : monom n t e = monom n t e' * (t j₀) ^ k := by
          have heq : e = e' + Pi.single j₀ k := by
            ext j
            by_cases hj : j = j₀
            · subst hj
              simp [e', Nat.sub_add_cancel hj₀]
            · simp [e', hj]
          rw [heq, monom_add]
          congr 1
          simp only [monom]
          rw [Finset.prod_eq_single j₀]
          · simp
          · intro b _ hb
            simp [Pi.single_eq_of_ne hb]
          · intro h
            exact absurd (Finset.mem_univ j₀) h
        have hsum_e' : ∑ j, e' j = (∑ j, e j) - k := by
          have hsum_eq : (∑ j, e' j) + k = ∑ j, e j := by
            have := Finset.add_sum_erase Finset.univ e' (Finset.mem_univ j₀)
            have h1 : ∑ j ∈ Finset.univ.erase j₀, e' j = ∑ j ∈ Finset.univ.erase j₀, e j :=
              Finset.sum_congr rfl fun j hj => by
                simp [e', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ j₀)
            rw [← this, h1]
            simp only [e', Function.update_self]
            omega
          omega
        have he_ge_k : k ≤ ∑ j, e j :=
          le_trans hj₀ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀))
        have hdeg_lt : (∑ j, e' j) + (k - 1) < d := by omega
        have hmem_deg : monom n t e ∈ Mdeg ((∑ j, e' j) + (k - 1)) := by
          rw [hfac]
          exact hMdeg_mul (Submodule.subset_span ⟨e', le_rfl, rfl⟩) (htk_mem j₀)
        exact ih _ hdeg_lt hmem_deg
  have hMbox_top : Mbox = ⊤ := by
    rw [eq_top_iff]
    intro q hq
    clear hq
    obtain ⟨p, rfl⟩ := hgen q
    suffices ∃ d, MvPolynomial.aeval (fun ij : Fin n × Fin n => A ij.1 ij.2) p ∈ Mdeg d by
      obtain ⟨d, hd⟩ := this
      exact hMdeg_le_Mbox d hd
    induction p using MvPolynomial.induction_on with
    | C b =>
      refine ⟨0, ?_⟩
      rw [MvPolynomial.aeval_C]
      exact hMdeg_alg b
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨d₁, hd₁⟩ := ih₁
      obtain ⟨d₂, hd₂⟩ := ih₂
      refine ⟨max d₁ d₂, ?_⟩
      rw [map_add]
      exact (Mdeg (max d₁ d₂)).add_mem (hMdeg_mono (le_max_left _ _) hd₁)
        (hMdeg_mono (le_max_right _ _) hd₂)
    | mul_X p ij ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨d + 1, ?_⟩
      rw [map_mul, MvPolynomial.aeval_X]
      exact hMdeg_mul hd (hA_mem ij.1 ij.2)
  have hFG : (⊤ : Submodule B Q).FG := by
    rw [← hMbox_top]
    exact ⟨(Set.finite_range (fun e : VarIdx n → Fin k => monom n t (fun j => (e j).1))).toFinset,
      by simp [Mbox]⟩
  have : Module.Finite B Q := Module.finite_def.mpr hFG
  exact Algebra.IsIntegral.of_finite B Q

lemma powerSymmetricDim_le (hn : 2 ≤ n) (hk : 2 ≤ k) :
    OMA.S_mo_309660.powerSymmetricDim n k ≤ ((n ^ 2 - n + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let I := MvPolynomial.vanishingIdeal ℝ (OMA.S_mo_309660.powerSymmetric n k)
  let Q := MvPolynomial (Fin n × Fin n) ℝ ⧸ I
  let π : MvPolynomial (Fin n × Fin n) ℝ →ₐ[ℝ] Q := Ideal.Quotient.mkₐ ℝ I
  let fBval : BaseIdx n → Q := fun p =>
    if p.1.1 = 0 ∧ p.1.2 ≠ 0 then π (MvPolynomial.X p.1 - MvPolynomial.X (p.1.2, p.1.2))
    else π (MvPolynomial.X p.1)
  let fB : MvPolynomial (BaseIdx n) ℝ →ₐ[ℝ] Q := MvPolynomial.aeval fBval
  let t : VarIdx n → Q := fun j => π (MvPolynomial.X (j.1, j.1))
  let A₀ : Matrix (Fin n) (Fin n) (MvPolynomial (BaseIdx n) ℝ) := Matrix.of fun i l =>
    if h : i = l ∧ i ≠ 0 then 0 else MvPolynomial.X ⟨(i, l), h⟩
  let A : Matrix (Fin n) (Fin n) Q := Matrix.of fun i l => π (MvPolynomial.X (i, l))
  have hA_eq_fB : A = A₀.map fB + shiftMat n t := by
    ext i l
    simp only [A, A₀, shiftMat, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply]
    by_cases hdiag : i = l ∧ i ≠ 0
    · rcases hdiag with ⟨rfl, hi0⟩
      simp [hi0, t]
    · rw [dif_neg hdiag]
      have hfB_X : fB (MvPolynomial.X ⟨(i, l), hdiag⟩) = fBval ⟨(i, l), hdiag⟩ :=
        MvPolynomial.aeval_X fBval ⟨(i, l), hdiag⟩
      rw [hfB_X]
      dsimp only [fBval]
      by_cases h0l : i = 0 ∧ l ≠ 0
      · rcases h0l with ⟨rfl, hl0⟩
        rw [if_pos ⟨rfl, hl0⟩, dif_pos ⟨Or.inl rfl, hl0⟩, map_sub]
        simp only [t]
        ring
      · have hnotS : ¬ ((i = 0 ∨ i = l) ∧ l ≠ 0) := by
          rintro ⟨rfl | rfl, hl0⟩
          · exact h0l ⟨rfl, hl0⟩
          · exact hdiag ⟨rfl, hl0⟩
        rw [if_neg h0l, dif_neg hnotS, add_zero]
  have hAk_symm : (A ^ k).IsSymm := by
    ext i l
    simp only [Matrix.transpose_apply]
    let Xmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ) :=
      Matrix.of fun a b => MvPolynomial.X (a, b)
    have hmapA : π.toRingHom.mapMatrix Xmat = A := by
      ext a b; rfl
    have hpow : (A ^ k) = π.toRingHom.mapMatrix (Xmat ^ k) := by
      rw [← hmapA, map_pow]
    have hmem : (Xmat ^ k) l i - (Xmat ^ k) i l ∈ I := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      rw [MvPolynomial.aeval_eq_eval]
      have heval : (MvPolynomial.eval x).mapMatrix Xmat = Matrix.of fun a b => x (a, b) := by
        ext a b; simp [Xmat]
      have hpowx : (MvPolynomial.eval x).mapMatrix (Xmat ^ k) =
          (Matrix.of fun a b => x (a, b)) ^ k := by
        rw [← heval, map_pow]
      have hsymm : ((Matrix.of fun a b => x (a, b)) ^ k) l i =
          ((Matrix.of fun a b => x (a, b)) ^ k) i l := by
        have := congr_fun (congr_fun hx i) l
        simpa [Matrix.transpose_apply] using this
      have h1 : MvPolynomial.eval x ((Xmat ^ k) l i) =
          ((MvPolynomial.eval x).mapMatrix (Xmat ^ k)) l i := rfl
      have h2 : MvPolynomial.eval x ((Xmat ^ k) i l) =
          ((MvPolynomial.eval x).mapMatrix (Xmat ^ k)) i l := rfl
      rw [map_sub, h1, h2, hpowx, hsymm, sub_self]
    have hzero : π ((Xmat ^ k) l i - (Xmat ^ k) i l) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub] at hzero
    have h1 : (A ^ k) l i = π ((Xmat ^ k) l i) := by rw [hpow]; rfl
    have h2 : (A ^ k) i l = π ((Xmat ^ k) i l) := by rw [hpow]; rfl
    rw [h1, h2]
    exact sub_eq_zero.mp hzero
  let : Algebra (MvPolynomial (BaseIdx n) ℝ) Q := fB.toRingHom.toAlgebra
  have hA_eq : A = A₀.map (algebraMap (MvPolynomial (BaseIdx n) ℝ) Q) + shiftMat n t := hA_eq_fB
  have hgen : ∀ q : Q, ∃ p : MvPolynomial (Fin n × Fin n) (MvPolynomial (BaseIdx n) ℝ),
      MvPolynomial.aeval (fun ij : Fin n × Fin n => A ij.1 ij.2) p = q := by
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨MvPolynomial.map MvPolynomial.C p, ?_⟩
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C]
      change fB (MvPolynomial.C r) = π (MvPolynomial.C r)
      simp [fB]
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂, map_add]
    | mul_X p ij ih =>
      rw [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.aeval_X, ih]
      change π p * π (MvPolynomial.X ij) = π (p * MvPolynomial.X ij)
      rw [map_mul]
  have : Algebra.IsIntegral (MvPolynomial (BaseIdx n) ℝ) Q :=
    isIntegral_of_shift_decomp hk t A₀ A hA_eq hAk_symm hgen
  calc
    OMA.S_mo_309660.powerSymmetricDim n k = ringKrullDim Q := rfl
    _ ≤ ringKrullDim (MvPolynomial (BaseIdx n) ℝ) :=
      ringKrullDim_le_of_isIntegral (MvPolynomial (BaseIdx n) ℝ) Q
    _ = ((Fintype.card (BaseIdx n) : ℕ) : WithBot ℕ∞) := ringKrullDim_mvPolynomial_real (BaseIdx n)
    _ = ((n ^ 2 - n + 1 : ℕ) : WithBot ℕ∞) := by rw [card_baseIdx n hn]

end UpperBound

/-! ### Section 3: Lower bound (`n^2 - n + 1 ≤ powerSymmetricDim n n`) -/

section LowerBound

variable (n : ℕ)

private abbrev QIdx (n : ℕ) [NeZero n] := Fin n × {j : Fin n // j ≠ 0}
private abbrev ParamIdx (n : ℕ) [NeZero n] := Option (QIdx n)

private lemma card_paramIdx [NeZero n] :
    Fintype.card (ParamIdx n) = n ^ 2 - n + 1 := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have hsub : Fintype.card {j : Fin n // j ≠ 0} = n - 1 := card_varIdx n
  rw [hsub]
  have hn2 : n ≤ n * n := Nat.le_mul_self n
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [sq]
  have : n * (n - 1) = n * n - n := by rw [Nat.mul_sub_left_distrib, mul_one]
  omega

/-- Parameter matrix `P₀` over `U = MvPolynomial (QIdx n) ℝ` with first column `e₀`
and remaining columns given by independent variables. -/
private noncomputable def paramMatBase (n : ℕ) [NeZero n] :
    Matrix (Fin n) (Fin n) (MvPolynomial (QIdx n) ℝ) :=
  Matrix.of fun i j =>
    if hj : j = 0 then (if i = 0 then 1 else 0)
    else MvPolynomial.X (i, ⟨j, hj⟩)

private lemma paramMatBase_det_ne_zero (n : ℕ) [NeZero n] :
    (paramMatBase n).det ≠ 0 := by
  intro hdet
  let a : QIdx n → ℝ := fun q => if q.1 = q.2.1 then 1 else 0
  have hmap : (MvPolynomial.eval a).mapMatrix (paramMatBase n) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, paramMatBase, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hj : j = 0
    · subst hj
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    · rw [dif_neg hj, MvPolynomial.eval_X]
  have h1 : MvPolynomial.eval a (paramMatBase n).det = 1 := by
    rw [RingHom.map_det, hmap, Matrix.det_one]
  rw [hdet, map_zero] at h1
  exact zero_ne_one h1

/-- Cyclic shift matrix `C` with `C i j = 1` iff `i = j + 1`. -/
private def cycMat (n : ℕ) [NeZero n] (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i = j + 1 then 1 else 0

private lemma fin_ofNat_succ (n : ℕ) [NeZero n] (m : ℕ) :
    Fin.ofNat n (m + 1) = Fin.ofNat n m + 1 := by
  apply Fin.ext
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  simp [Fin.val_add, Nat.add_mod]

private lemma fin_ofNat_self (n : ℕ) [NeZero n] : Fin.ofNat n n = 0 := by
  apply Fin.ext
  simp

private lemma cycMat_pow (n : ℕ) [NeZero n] (R : Type*) [CommRing R] :
    ∀ m : ℕ, (cycMat n R ^ m) = Matrix.of fun i j => if i = j + Fin.ofNat n m then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, cycMat, fin_ofNat_succ]
    rw [Finset.sum_eq_single (j + 1)]
    · simp [add_assoc, add_comm (1 : Fin n)]
    · intro r _ hr
      have : ¬ (r = j + 1) := hr
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ (j + 1)) h

private lemma cycMat_pow_n (n : ℕ) [NeZero n] (R : Type*) [CommRing R] :
    cycMat n R ^ n = 1 := by
  rw [cycMat_pow]
  ext i j
  simp [Matrix.one_apply]

private lemma paramMatBase_mulVec_e0 (n : ℕ) [NeZero n] :
    ∀ i : Fin n, (paramMatBase n) i 0 = if i = 0 then 1 else 0 := by
  intro i
  simp [paramMatBase]

private lemma adjugate_col0_of_col0_e0 {R : Type*} [CommRing R] (n : ℕ) [NeZero n]
    (P : Matrix (Fin n) (Fin n) R) (hP : ∀ i, P i 0 = if i = 0 then 1 else 0) :
    ∀ i : Fin n, P.adjugate i 0 = if i = 0 then P.det else 0 := by
  intro i
  have hmul : (P.adjugate * P) i 0 = (P.det • (1 : Matrix (Fin n) (Fin n) R)) i 0 := by
    rw [Matrix.adjugate_mul]
  have hL : (P.adjugate * P) i 0 = P.adjugate i 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin n)]
    · simp [hP 0]
    · intro r _ hr
      simp [hP r, hr]
    · intro h
      exact absurd (Finset.mem_univ 0) h
  rw [hL] at hmul
  simpa [Matrix.smul_apply, Matrix.one_apply] using hmul

/-- Key polynomial-ring algebraic independence lemma for the generators `g`. -/
private lemma aeval_generators_injective (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Function.Injective
      (MvPolynomial.aeval
        (fun idx : ParamIdx n =>
          match idx with
          | none => (MvPolynomial.X none * MvPolynomial.rename some (paramMatBase n).det) ^ n
          | some q =>
              (MvPolynomial.X none * MvPolynomial.rename some (paramMatBase n).det) ^ q.2.1.val *
                MvPolynomial.X (some q)) :
        MvPolynomial (ParamIdx n) ℝ →ₐ[ℝ] MvPolynomial (ParamIdx n) ℝ) := by
  classical
  let dP : MvPolynomial (QIdx n) ℝ := (paramMatBase n).det
  let z : MvPolynomial (ParamIdx n) ℝ := MvPolynomial.X none * MvPolynomial.rename some dP
  let g : ParamIdx n → MvPolynomial (ParamIdx n) ℝ := fun idx =>
    match idx with
    | none => z ^ n
    | some q => z ^ q.2.1.val * MvPolynomial.X (some q)
  change Function.Injective (MvPolynomial.aeval g)
  let e : MvPolynomial (ParamIdx n) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (QIdx n) ℝ) :=
    MvPolynomial.optionEquivLeft ℝ (QIdx n)
  let w : ParamIdx n → ℕ := fun idx =>
    match idx with
    | none => n
    | some q => q.2.1.val
  let W : (ParamIdx n →₀ ℕ) → ℕ := fun μ => μ.sum fun idx k => k * w idx
  let proj : (ParamIdx n →₀ ℕ) → (QIdx n →₀ ℕ) := fun μ =>
    Finsupp.equivFunOnFinite.symm (fun q => μ (some q))
  have hdP_ne : dP ≠ 0 := paramMatBase_det_ne_zero n
  have he_z : e z = Polynomial.C dP * Polynomial.X := by
    have hren : ∀ u : MvPolynomial (QIdx n) ℝ, e (MvPolynomial.rename some u) = Polynomial.C u := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C r =>
        rw [MvPolynomial.rename_C]
        exact MvPolynomial.optionEquivLeft_C ℝ (QIdx n) r
      | add p q ihp ihq =>
        rw [map_add, map_add, map_add, ihp, ihq]
      | mul_X p q ih =>
        rw [map_mul, MvPolynomial.rename_X, map_mul, ih,
          MvPolynomial.optionEquivLeft_X_some ℝ (QIdx n) q, ← map_mul]
    simp only [z, map_mul]
    rw [hren, MvPolynomial.optionEquivLeft_X_none ℝ (QIdx n), mul_comm]
  have he_g : ∀ idx : ParamIdx n,
      e (g idx) = match idx with
        | none => Polynomial.C (dP ^ n) * Polynomial.X ^ n
        | some q => Polynomial.C (dP ^ q.2.1.val * MvPolynomial.X q) * Polynomial.X ^ q.2.1.val := by
    intro idx
    cases idx with
    | none =>
      change e (z ^ n) = Polynomial.C (dP ^ n) * Polynomial.X ^ n
      rw [map_pow, he_z, mul_pow, ← map_pow]
    | some q =>
      change e (z ^ q.2.1.val * MvPolynomial.X (some q)) =
        Polynomial.C (dP ^ q.2.1.val * MvPolynomial.X q) * Polynomial.X ^ q.2.1.val
      rw [map_mul, map_pow, he_z, mul_pow, ← map_pow,
        MvPolynomial.optionEquivLeft_X_some ℝ (QIdx n) q, map_mul]
      ring
  have he_monom : ∀ (μ : ParamIdx n →₀ ℕ) (c : ℝ),
      e (MvPolynomial.aeval g (MvPolynomial.monomial μ c)) =
        Polynomial.C (dP ^ W μ * MvPolynomial.monomial (proj μ) c) * Polynomial.X ^ W μ := by
    intro μ c
    rw [MvPolynomial.aeval_monomial, map_mul, map_finsuppProd]
    have hC : e ((algebraMap ℝ (MvPolynomial (ParamIdx n) ℝ)) c) = Polynomial.C (MvPolynomial.C c) :=
      MvPolynomial.optionEquivLeft_C ℝ (QIdx n) c
    rw [hC]
    have hprod_pow : (μ.prod fun a b => e (g a ^ b)) = μ.prod fun idx k => (e (g idx)) ^ k :=
      Finsupp.prod_congr fun idx _ => map_pow e (g idx) (μ idx)
    rw [hprod_pow]
    have hprod : (μ.prod fun idx k => (e (g idx)) ^ k) =
        Polynomial.C (dP ^ W μ * ∏ q : QIdx n, (MvPolynomial.X q : MvPolynomial (QIdx n) ℝ) ^ (μ (some q))) *
          Polynomial.X ^ W μ := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rw [Fintype.prod_option]
      simp only [he_g, mul_pow, ← map_pow, ← pow_mul, Finset.prod_mul_distrib, ← map_prod]
      have hW : W μ = n * μ none + ∑ q : QIdx n, q.2.1.val * μ (some q) := by
        simp only [W]
        rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Fintype.sum_option]
        simp only [w]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun q _ => mul_comm _ _
      rw [hW, pow_add, pow_add, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
      simp only [map_mul]
      ring
    rw [hprod]
    have hmon : MvPolynomial.monomial (proj μ) c =
        MvPolynomial.C c * ∏ q : QIdx n, (MvPolynomial.X q : MvPolynomial (QIdx n) ℝ) ^ (μ (some q)) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    rw [hmon]
    simp only [map_mul]
    ring
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hep : e (MvPolynomial.aeval g p) = 0 := by rw [hp, map_zero]
  have hsum_eq : e (MvPolynomial.aeval g p) =
      ∑ μ ∈ p.support,
        Polynomial.C (dP ^ W μ * MvPolynomial.monomial (proj μ) (p.coeff μ)) *
          Polynomial.X ^ W μ := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun μ _ => he_monom μ (p.coeff μ)
  rw [hsum_eq] at hep
  by_contra hp0
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
  obtain ⟨μ₀, hμ₀⟩ := hne
  have hcoeff := congr_arg (fun q : Polynomial (MvPolynomial (QIdx n) ℝ) => q.coeff (W μ₀)) hep
  simp only [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
  have hfact : dP ^ W μ₀ *
      (∑ μ ∈ p.support, if W μ₀ = W μ then MvPolynomial.monomial (proj μ) (p.coeff μ) else 0) = 0 := by
    rw [Finset.mul_sum]
    convert hcoeff using 2 with μ _
    split_ifs with h
    · rw [h]
    · simp
  have hdP_pow : dP ^ W μ₀ ≠ 0 := pow_ne_zero _ hdP_ne
  have hUzero : (∑ μ ∈ p.support,
      if W μ₀ = W μ then MvPolynomial.monomial (proj μ) (p.coeff μ) else 0) = 0 :=
    (mul_eq_zero.mp hfact).resolve_left hdP_pow
  have hUcoeff := congr_arg (MvPolynomial.coeff (proj μ₀)) hUzero
  simp only [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hUcoeff
  have hsingle : (∑ μ ∈ p.support,
      MvPolynomial.coeff (proj μ₀)
        (if W μ₀ = W μ then MvPolynomial.monomial (proj μ) (p.coeff μ) else 0)) =
      p.coeff μ₀ := by
    rw [Finset.sum_eq_single μ₀]
    · simp [MvPolynomial.coeff_monomial]
    · intro μ _ hne'
      split_ifs with hW
      · rw [MvPolynomial.coeff_monomial]
        have hproj_ne : proj μ ≠ proj μ₀ := by
          intro hproj
          apply hne'
          ext idx
          cases idx with
          | some q =>
            have := congr_arg (fun f : QIdx n →₀ ℕ => f q) hproj
            simpa [proj] using this
          | none =>
            have hq : ∀ q : QIdx n, μ (some q) = μ₀ (some q) := fun q => by
              have := congr_arg (fun f : QIdx n →₀ ℕ => f q) hproj
              simpa [proj] using this
            have hW1 : W μ = μ none * n + ∑ q : QIdx n, μ (some q) * q.2.1.val := by
              simp only [W]
              rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Fintype.sum_option]
            have hW2 : W μ₀ = μ₀ none * n + ∑ q : QIdx n, μ₀ (some q) * q.2.1.val := by
              simp only [W]
              rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Fintype.sum_option]
            have hsum_q : ∑ q : QIdx n, μ (some q) * q.2.1.val =
                ∑ q : QIdx n, μ₀ (some q) * q.2.1.val :=
              Finset.sum_congr rfl fun q _ => by rw [hq q]
            have hmul_eq : μ none * n = μ₀ none * n := by omega
            exact Nat.eq_of_mul_eq_mul_right (by omega) hmul_eq
        simp [hproj_ne]
      · simp
    · intro h
      exact absurd hμ₀ h
  rw [hsingle] at hUcoeff
  exact (MvPolynomial.mem_support_iff.mp hμ₀) hUcoeff

/-- The `n^2 - n + 1` algebraically independent generators inside `MvPolynomial (ParamIdx n) ℝ`. -/
private noncomputable def genFun (n : ℕ) [NeZero n] :
    ParamIdx n → MvPolynomial (ParamIdx n) ℝ := fun idx =>
  match idx with
  | none => (MvPolynomial.X none * MvPolynomial.rename some (paramMatBase n).det) ^ n
  | some q =>
      (MvPolynomial.X none * MvPolynomial.rename some (paramMatBase n).det) ^ q.2.1.val *
        MvPolynomial.X (some q)

/-- Step 1–2 of the lower bound: `P.det` satisfies a nonzero polynomial relation over the
polynomial subalgebra generated by `genFun n` with nonzero constant term `c 0`. -/
private lemma exists_det_poly_rel (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∃ (m : ℕ) (c : ℕ → MvPolynomial (ParamIdx n) ℝ),
      1 ≤ m ∧ c 0 ≠ 0 ∧
      ∑ r ∈ Finset.range (m + 1),
        MvPolynomial.aeval (genFun n) (c r) *
          (MvPolynomial.rename some (paramMatBase n).det) ^ r = 0 := by
  classical
  let dP : MvPolynomial (ParamIdx n) ℝ := MvPolynomial.rename some (paramMatBase n).det
  let z : MvPolynomial (ParamIdx n) ℝ := MvPolynomial.X none * dP
  let ιT : MvPolynomial (ParamIdx n) ℝ →ₐ[ℝ] MvPolynomial (ParamIdx n) ℝ :=
    MvPolynomial.aeval (genFun n)
  have hιT_inj : Function.Injective ιT := aeval_generators_injective n hn
  let x₀ : MvPolynomial (ParamIdx n) ℝ := MvPolynomial.X none
  have hx₀_ne : x₀ ≠ 0 := MvPolynomial.X_ne_zero none
  have hιTx₀_ne : ιT x₀ ≠ 0 := fun h0 => hx₀_ne (hιT_inj (h0.trans (map_zero ιT).symm))
  let B₀ := Localization.Away x₀
  let T₀ := Localization.Away (ιT x₀)
  have : IsDomain B₀ :=
    IsLocalization.isDomain_localization (M := Submonoid.powers x₀)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hx₀_ne))
  have : IsDomain T₀ :=
    IsLocalization.isDomain_localization (M := Submonoid.powers (ιT x₀))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hιTx₀_ne))
  let f₀ : B₀ →+* T₀ := IsLocalization.Away.map (S := B₀) (Q := T₀) ιT.toRingHom x₀
  let : Algebra B₀ T₀ := f₀.toAlgebra
  have hf₀_map : ∀ b : MvPolynomial (ParamIdx n) ℝ,
      algebraMap B₀ T₀ (algebraMap (MvPolynomial (ParamIdx n) ℝ) B₀ b) =
        algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ (ιT b) := by
    intro b
    change f₀ (algebraMap _ B₀ b) = algebraMap _ T₀ (ιT b)
    exact IsLocalization.map_eq _ b
  have hz₀_int : IsIntegral B₀ (algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ z) := by
    refine ⟨Polynomial.X ^ n - Polynomial.C (algebraMap (MvPolynomial (ParamIdx n) ℝ) B₀ x₀),
      Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      hf₀_map, ← map_pow]
    have hzn : z ^ n = ιT x₀ := by simp [ιT, x₀, genFun, z, dP]
    rw [hzn, sub_self]
  have hXsome₀_int : ∀ q : QIdx n,
      IsIntegral B₀ (algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ (MvPolynomial.X (some q))) := by
    intro q
    have hrel : ιT x₀ * MvPolynomial.X (some q) =
        z ^ (n - q.2.1.val) * ιT (MvPolynomial.X (some q)) := by
      have h1 : ιT x₀ = z ^ n := by simp [ιT, x₀, genFun, z, dP]
      have h2 : ιT (MvPolynomial.X (some q)) = z ^ q.2.1.val * MvPolynomial.X (some q) := by
        simp [ιT, genFun, z, dP]
      rw [h1, h2, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt q.2.1.2)]
    let u₀ : B₀ := IsLocalization.mk' B₀ (MvPolynomial.X (some q)) ⟨x₀, Submonoid.mem_powers x₀⟩
    have hu₀ : algebraMap B₀ T₀ u₀ *
        algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ (z ^ (n - q.2.1.val)) =
        algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ (MvPolynomial.X (some q)) := by
      have hunit : IsUnit (algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ (ιT x₀)) :=
        IsLocalization.map_units T₀ ⟨ιT x₀, Submonoid.mem_powers _⟩
      apply hunit.mul_left_cancel
      calc
        algebraMap _ T₀ (ιT x₀) * (algebraMap B₀ T₀ u₀ * algebraMap _ T₀ (z ^ (n - q.2.1.val)))
            = (algebraMap B₀ T₀ (algebraMap _ B₀ x₀) * algebraMap B₀ T₀ u₀) *
                algebraMap _ T₀ (z ^ (n - q.2.1.val)) := by rw [hf₀_map, mul_assoc]
        _ = algebraMap B₀ T₀ (algebraMap _ B₀ (MvPolynomial.X (some q))) *
              algebraMap _ T₀ (z ^ (n - q.2.1.val)) := by
              rw [← map_mul,
                IsLocalization.mk'_spec' B₀ (MvPolynomial.X (some q)) ⟨x₀, Submonoid.mem_powers x₀⟩]
        _ = algebraMap _ T₀ (ιT (MvPolynomial.X (some q)) * z ^ (n - q.2.1.val)) := by
              rw [hf₀_map, map_mul]
        _ = algebraMap _ T₀ (ιT x₀ * MvPolynomial.X (some q)) := by rw [mul_comm, ← hrel]
        _ = algebraMap _ T₀ (ιT x₀) * algebraMap _ T₀ (MvPolynomial.X (some q)) := map_mul _ _ _
    rw [← hu₀, map_pow]
    exact IsIntegral.mul isIntegral_algebraMap (hz₀_int.pow _)
  have hdP₀_int : IsIntegral B₀ (algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ dP) := by
    let P : Matrix (Fin n) (Fin n) (MvPolynomial (ParamIdx n) ℝ) :=
      (paramMatBase n).map (MvPolynomial.rename some)
    have hPdet : P.det = dP := by
      have hPm : P = (MvPolynomial.rename (some : QIdx n → ParamIdx n)).toRingHom.mapMatrix
          (paramMatBase n) := by ext i j; rfl
      rw [hPm, ← RingHom.map_det]
      rfl
    rw [← hPdet]
    have hmem : algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ P.det ∈ integralClosure B₀ T₀ := by
      rw [Matrix.det_apply, map_sum]
      refine Subalgebra.sum_mem _ fun σ _ => ?_
      rw [Units.smul_def, map_zsmul]
      refine Subalgebra.zsmul_mem _ ?_ _
      rw [map_prod]
      refine Subalgebra.prod_mem _ fun i _ => ?_
      change algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ (P (σ i) i) ∈ integralClosure B₀ T₀
      simp only [P, Matrix.map_apply, paramMatBase, Matrix.of_apply]
      split_ifs with h1 h2
      · simp
      · simp
      · rw [MvPolynomial.rename_X]
        exact (mem_integralClosure_iff (R := B₀) (A := T₀)).mpr (hXsome₀_int (σ i, ⟨i, h1⟩))
    exact hmem
  have hdP_ne : dP ≠ 0 := by
    intro h0
    have hren_inj : Function.Injective
        (MvPolynomial.rename (some : QIdx n → ParamIdx n) :
          MvPolynomial (QIdx n) ℝ →ₐ[ℝ] MvPolynomial (ParamIdx n) ℝ) :=
      MvPolynomial.rename_injective some (Option.some_injective _)
    exact paramMatBase_det_ne_zero n (hren_inj (h0.trans (map_zero _).symm))
  have hT₀_inj : Function.Injective (algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀) :=
    IsLocalization.injective T₀ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hιTx₀_ne))
  have hdP₀_ne : algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ dP ≠ 0 := fun h0 =>
    hdP_ne (hT₀_inj (h0.trans (map_zero _).symm))
  have hex_poly : ∃ d : ℕ, ∃ q : Polynomial B₀,
      q ≠ 0 ∧ q.natDegree = d ∧
      Polynomial.aeval (algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ dP) q = 0 := by
    obtain ⟨q, hq_monic, hq_eval⟩ := hdP₀_int
    exact ⟨q.natDegree, q, hq_monic.ne_zero, rfl, hq_eval⟩
  let m := Nat.find hex_poly
  obtain ⟨q, hq_ne, hq_deg, hq_eval⟩ := Nat.find_spec hex_poly
  have hq0_ne : q.coeff 0 ≠ 0 := by
    intro h0
    have hdiv : Polynomial.X * q.divX = q := by
      have := Polynomial.X_mul_divX_add q
      rw [h0, map_zero, add_zero] at this
      exact this
    have hdiv_ne : q.divX ≠ 0 := by
      intro hd0
      rw [hd0, mul_zero] at hdiv
      exact hq_ne hdiv.symm
    have hdiv_deg : q.divX.natDegree < m := by
      have h1 : q.natDegree = q.divX.natDegree + 1 := by
        conv_lhs => rw [← hdiv]
        exact Polynomial.natDegree_X_mul hdiv_ne
      change q.divX.natDegree < Nat.find hex_poly
      omega
    have hdiv_eval :
        Polynomial.aeval (algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ dP) q.divX = 0 := by
      have hmul : Polynomial.aeval (algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ dP)
          (Polynomial.X * q.divX) = 0 := by
        rw [hdiv, hq_eval]
      rw [map_mul, Polynomial.aeval_X] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hdP₀_ne
    exact Nat.find_min hex_poly hdiv_deg ⟨q.divX, hdiv_ne, rfl, hdiv_eval⟩
  have hex_clear : ∀ r : ℕ, ∃ b : MvPolynomial (ParamIdx n) ℝ, ∃ k : ℕ,
      q.coeff r =
        IsLocalization.mk' B₀ b ⟨x₀ ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers x₀) k⟩ := by
    intro r
    obtain ⟨b, s, hb⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers x₀) (q.coeff r)
    obtain ⟨k, hk⟩ := s.2
    refine ⟨b, k, ?_⟩
    rw [← hb]
    congr 1
    exact Subtype.ext hk.symm
  choose b_num k_den hq_mk using hex_clear
  let K : ℕ := (Finset.range (m + 1)).sup k_den
  let c : ℕ → MvPolynomial (ParamIdx n) ℝ := fun r => b_num r * x₀ ^ (K - k_den r)
  have hc_eq : ∀ r ∈ Finset.range (m + 1),
      algebraMap (MvPolynomial (ParamIdx n) ℝ) B₀ (c r) =
        algebraMap (MvPolynomial (ParamIdx n) ℝ) B₀ (x₀ ^ K) * q.coeff r := by
    intro r hr
    have hk_le : k_den r ≤ K := Finset.le_sup hr
    have hxK : x₀ ^ K = x₀ ^ (K - k_den r) * x₀ ^ k_den r := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    let hk : Submonoid.powers x₀ :=
      ⟨x₀ ^ k_den r, Submonoid.pow_mem _ (Submonoid.mem_powers x₀) (k_den r)⟩
    have hspec := IsLocalization.mk'_spec' B₀ (b_num r) hk
    change algebraMap _ B₀ (x₀ ^ k_den r) * IsLocalization.mk' B₀ (b_num r) hk =
      algebraMap _ B₀ (b_num r) at hspec
    calc
      algebraMap (MvPolynomial (ParamIdx n) ℝ) B₀ (c r)
          = algebraMap _ B₀ (x₀ ^ (K - k_den r)) * algebraMap _ B₀ (b_num r) := by
            rw [show c r = x₀ ^ (K - k_den r) * b_num r from mul_comm _ _, map_mul]
      _ = algebraMap _ B₀ (x₀ ^ (K - k_den r)) *
            (algebraMap _ B₀ (x₀ ^ k_den r) * IsLocalization.mk' B₀ (b_num r) hk) := by rw [hspec]
      _ = (algebraMap _ B₀ (x₀ ^ (K - k_den r)) * algebraMap _ B₀ (x₀ ^ k_den r)) *
            IsLocalization.mk' B₀ (b_num r) hk := by rw [mul_assoc]
      _ = algebraMap _ B₀ (x₀ ^ K) * q.coeff r := by rw [← map_mul, ← hxK, hq_mk r]
  have hc0_ne : c 0 ≠ 0 := by
    intro hc0
    have h0 := hc_eq 0 (Finset.mem_range.mpr (Nat.zero_lt_succ m))
    rw [hc0, map_zero] at h0
    have hxK_ne : algebraMap (MvPolynomial (ParamIdx n) ℝ) B₀ (x₀ ^ K) ≠ 0 := by
      have hB₀_inj : Function.Injective (algebraMap (MvPolynomial (ParamIdx n) ℝ) B₀) :=
        IsLocalization.injective B₀ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hx₀_ne))
      intro hz
      exact pow_ne_zero K hx₀_ne (hB₀_inj (hz.trans (map_zero _).symm))
    exact hq0_ne ((mul_eq_zero.mp h0.symm).resolve_left hxK_ne)
  have hrel_T : ∑ r ∈ Finset.range (m + 1), ιT (c r) * dP ^ r = 0 := by
    apply hT₀_inj
    rw [map_zero, map_sum]
    have hsum : (∑ r ∈ Finset.range (m + 1),
        algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ (ιT (c r) * dP ^ r)) =
        algebraMap B₀ T₀ (algebraMap (MvPolynomial (ParamIdx n) ℝ) B₀ (x₀ ^ K)) *
          Polynomial.aeval (algebraMap (MvPolynomial (ParamIdx n) ℝ) T₀ dP) q := by
      rw [Polynomial.aeval_eq_sum_range' (by omega : q.natDegree < m + 1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [map_mul, map_pow, ← hf₀_map, hc_eq r hr, map_mul, Algebra.smul_def, mul_assoc]
    rw [hsum, hq_eval, mul_zero]
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq] at hrel_T
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hrel_T
    exact hc0_ne (hιT_inj (hrel_T.trans (map_zero _).symm))
  exact ⟨m, c, hm_pos, hc0_ne, hrel_T⟩

/-- Step 3a: Localizing at `h = X none * c 0` makes `Localization.Away (ιT h)` integral over
`Localization.Away h`. -/
private lemma isIntegral_away_of_det_rel (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (m : ℕ) (hm_pos : 1 ≤ m) (c : ℕ → MvPolynomial (ParamIdx n) ℝ)
    (hrel_T : ∑ r ∈ Finset.range (m + 1),
      MvPolynomial.aeval (genFun n) (c r) *
        (MvPolynomial.rename some (paramMatBase n).det) ^ r = 0)
    (h hT : MvPolynomial (ParamIdx n) ℝ)
    (hh_eq : h = MvPolynomial.X none * c 0)
    (hhT_eq : hT = MvPolynomial.aeval (genFun n) h)
    {Bh Th : Type*} [CommRing Bh] [CommRing Th] [Nontrivial Th]
    [Algebra (MvPolynomial (ParamIdx n) ℝ) Bh]
    [Algebra (MvPolynomial (ParamIdx n) ℝ) Th]
    [IsLocalization.Away h Bh]
    [IsLocalization.Away hT Th]
    [Algebra Bh Th]
    (hfT_map : ∀ b : MvPolynomial (ParamIdx n) ℝ,
      algebraMap Bh Th (algebraMap (MvPolynomial (ParamIdx n) ℝ) Bh b) =
        algebraMap (MvPolynomial (ParamIdx n) ℝ) Th (MvPolynomial.aeval (genFun n) b)) :
    Algebra.IsIntegral Bh Th := by
  classical
  subst hh_eq
  subst hhT_eq
  let dP : MvPolynomial (ParamIdx n) ℝ := MvPolynomial.rename some (paramMatBase n).det
  let tVar : MvPolynomial (ParamIdx n) ℝ := MvPolynomial.X none
  let z : MvPolynomial (ParamIdx n) ℝ := tVar * dP
  let ιT : MvPolynomial (ParamIdx n) ℝ →ₐ[ℝ] MvPolynomial (ParamIdx n) ℝ :=
    MvPolynomial.aeval (genFun n)
  let x₀ : MvPolynomial (ParamIdx n) ℝ := MvPolynomial.X none
  let h : MvPolynomial (ParamIdx n) ℝ := x₀ * c 0
  have hzh_int : IsIntegral Bh (algebraMap (MvPolynomial (ParamIdx n) ℝ) Th z) := by
    refine ⟨Polynomial.X ^ n - Polynomial.C (algebraMap (MvPolynomial (ParamIdx n) ℝ) Bh x₀),
      Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      hfT_map, ← map_pow]
    have hzn : z ^ n = ιT x₀ := by simp [ιT, x₀, genFun, z, tVar, dP]
    rw [hzn, sub_self]
  have hXsomeh_int : ∀ q : QIdx n,
      IsIntegral Bh (algebraMap (MvPolynomial (ParamIdx n) ℝ) Th (MvPolynomial.X (some q))) := by
    intro q
    have hrel : ιT h * MvPolynomial.X (some q) =
        z ^ (n - q.2.1.val) * ιT (c 0 * MvPolynomial.X (some q)) := by
      have h1 : ιT x₀ = z ^ n := by simp [ιT, x₀, genFun, z, tVar, dP]
      have h2 : ιT (MvPolynomial.X (some q)) = z ^ q.2.1.val * MvPolynomial.X (some q) := by
        simp [ιT, genFun, z, tVar, dP]
      simp only [h, map_mul, h1, h2]
      calc
        z ^ n * ιT (c 0) * MvPolynomial.X (some q)
            = z ^ (n - q.2.1.val + q.2.1.val) * (ιT (c 0) * MvPolynomial.X (some q)) := by
              rw [Nat.sub_add_cancel (le_of_lt q.2.1.2)]; ring
        _ = z ^ (n - q.2.1.val) * (ιT (c 0) * (z ^ q.2.1.val * MvPolynomial.X (some q))) := by
              rw [pow_add]; ring
    let uq : Bh := IsLocalization.mk' Bh (c 0 * MvPolynomial.X (some q)) ⟨h, Submonoid.mem_powers h⟩
    have huq : algebraMap Bh Th uq *
        algebraMap (MvPolynomial (ParamIdx n) ℝ) Th (z ^ (n - q.2.1.val)) =
        algebraMap (MvPolynomial (ParamIdx n) ℝ) Th (MvPolynomial.X (some q)) := by
      have hunit : IsUnit (algebraMap (MvPolynomial (ParamIdx n) ℝ) Th (ιT h)) :=
        IsLocalization.map_units Th ⟨ιT h, Submonoid.mem_powers _⟩
      apply hunit.mul_left_cancel
      calc
        algebraMap _ Th (ιT h) * (algebraMap Bh Th uq * algebraMap _ Th (z ^ (n - q.2.1.val)))
            = (algebraMap Bh Th (algebraMap _ Bh h) * algebraMap Bh Th uq) *
                algebraMap _ Th (z ^ (n - q.2.1.val)) := by rw [hfT_map, mul_assoc]
        _ = algebraMap Bh Th (algebraMap _ Bh (c 0 * MvPolynomial.X (some q))) *
              algebraMap _ Th (z ^ (n - q.2.1.val)) := by
              rw [← map_mul,
                IsLocalization.mk'_spec' Bh (c 0 * MvPolynomial.X (some q)) ⟨h, Submonoid.mem_powers h⟩]
        _ = algebraMap _ Th (ιT (c 0 * MvPolynomial.X (some q)) * z ^ (n - q.2.1.val)) := by
              rw [hfT_map, ← map_mul]
        _ = algebraMap _ Th (ιT h * MvPolynomial.X (some q)) := by rw [mul_comm, ← hrel]
        _ = algebraMap _ Th (ιT h) * algebraMap _ Th (MvPolynomial.X (some q)) := map_mul _ _ _
    rw [← huq, map_pow]
    exact IsIntegral.mul isIntegral_algebraMap (hzh_int.pow _)
  have htVarh_int : IsIntegral Bh (algebraMap (MvPolynomial (ParamIdx n) ℝ) Th tVar) := by
    let Aint := integralClosure Bh Th
    let uc0 : Bh := IsLocalization.mk' Bh x₀ ⟨h, Submonoid.mem_powers h⟩
    have huc0_inv :
        algebraMap Bh Th uc0 * algebraMap (MvPolynomial (ParamIdx n) ℝ) Th (ιT (c 0)) = 1 := by
      have hmulB : uc0 * algebraMap (MvPolynomial (ParamIdx n) ℝ) Bh (c 0) = 1 := by
        have hunit : IsUnit (algebraMap (MvPolynomial (ParamIdx n) ℝ) Bh h) :=
          IsLocalization.map_units Bh ⟨h, Submonoid.mem_powers h⟩
        apply hunit.mul_left_cancel
        rw [mul_one, ← mul_assoc,
          IsLocalization.mk'_spec' Bh x₀ ⟨h, Submonoid.mem_powers h⟩, ← map_mul]
      rw [← hfT_map, ← map_mul, hmulB, map_one]
    let coeffA : ℕ → Aint := fun r =>
      ⟨algebraMap Bh Th uc0 * algebraMap Bh Th (algebraMap (MvPolynomial (ParamIdx n) ℝ) Bh (c r)) *
          (algebraMap (MvPolynomial (ParamIdx n) ℝ) Th z) ^ r,
        Subalgebra.mul_mem _
          (Subalgebra.mul_mem _ isIntegral_algebraMap isIntegral_algebraMap)
          (Subalgebra.pow_mem _ hzh_int r)⟩
    let Qpoly : Polynomial Aint :=
      Polynomial.X ^ m + ∑ r ∈ Finset.Ico 1 (m + 1), Polynomial.C (coeffA r) * Polynomial.X ^ (m - r)
    have hQ_monic : Qpoly.Monic := by
      refine (Polynomial.monic_X_pow m).add_of_left ?_
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le (m - r) (coeffA r)) ?_
      exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (by omega) (by omega))
    have hQ_eval : Polynomial.aeval (algebraMap (MvPolynomial (ParamIdx n) ℝ) Th tVar) Qpoly = 0 := by
      have hrel_t : ∑ r ∈ Finset.range (m + 1),
          ιT (c r) * z ^ r * tVar ^ (m - r) = 0 := by
        calc
          ∑ r ∈ Finset.range (m + 1), ιT (c r) * z ^ r * tVar ^ (m - r)
              = ∑ r ∈ Finset.range (m + 1), ιT (c r) * dP ^ r * tVar ^ m := by
                refine Finset.sum_congr rfl fun r hr => ?_
                have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                simp only [z, mul_pow]
                calc
                  ιT (c r) * (tVar ^ r * dP ^ r) * tVar ^ (m - r)
                      = ιT (c r) * dP ^ r * (tVar ^ r * tVar ^ (m - r)) := by ring
                  _ = ιT (c r) * dP ^ r * tVar ^ m := by
                        rw [← pow_add, Nat.add_sub_of_le hr_le]
          _ = (∑ r ∈ Finset.range (m + 1), ιT (c r) * dP ^ r) * tVar ^ m := by
                rw [Finset.sum_mul]
          _ = 0 := by rw [hrel_T, zero_mul]
      have hsplit : ιT (c 0) * tVar ^ m +
          ∑ r ∈ Finset.Ico 1 (m + 1), ιT (c r) * z ^ r * tVar ^ (m - r) = 0 := by
        have hrange : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
          ext r
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hrange, Finset.sum_insert (by simp)] at hrel_t
        simpa using hrel_t
      have hmapped := congr_arg
        (fun x => algebraMap Bh Th uc0 * algebraMap (MvPolynomial (ParamIdx n) ℝ) Th x) hsplit
      simp only [map_zero, mul_zero, map_add, map_mul, map_pow, map_sum, mul_add,
        Finset.mul_sum] at hmapped
      rw [← mul_assoc, huc0_inv, one_mul] at hmapped
      simp only [Qpoly, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
      convert hmapped using 2
      refine Finset.sum_congr rfl fun r _ => ?_
      change (algebraMap Bh Th uc0 * algebraMap Bh Th (algebraMap _ Bh (c r)) *
          (algebraMap _ Th z) ^ r) * (algebraMap _ Th tVar) ^ (m - r) =
        algebraMap Bh Th uc0 * (algebraMap _ Th (ιT (c r)) * (algebraMap _ Th z) ^ r *
          (algebraMap _ Th tVar) ^ (m - r))
      rw [hfT_map]
      ring
    have ht_over_Aint : IsIntegral Aint (algebraMap (MvPolynomial (ParamIdx n) ℝ) Th tVar) :=
      ⟨Qpoly, hQ_monic, hQ_eval⟩
    exact isIntegral_trans (R := Bh) (A := Aint) _ ht_over_Aint
  have hT_int : ∀ p : MvPolynomial (ParamIdx n) ℝ,
      IsIntegral Bh (algebraMap (MvPolynomial (ParamIdx n) ℝ) Th p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      have : algebraMap (MvPolynomial (ParamIdx n) ℝ) Th (MvPolynomial.C r) =
          algebraMap Bh Th (algebraMap (MvPolynomial (ParamIdx n) ℝ) Bh (MvPolynomial.C r)) := by
        rw [hfT_map]; simp
      rw [this]
      exact isIntegral_algebraMap
    | add p q ihp ihq =>
      rw [map_add]
      exact ihp.add ihq
    | mul_X p idx ih =>
      rw [map_mul]
      refine ih.mul ?_
      cases idx with
      | none => exact htVarh_int
      | some q => exact hXsomeh_int q
  refine ⟨fun y => ?_⟩
  obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (ιT h)) y
  obtain ⟨k, hk⟩ := s.2
  let hkB : Submonoid.powers h := ⟨h ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers h) k⟩
  have hs_eq : s.1 = ιT (h ^ k) := by rw [← hk, map_pow]
  have hy_eq : IsLocalization.mk' Th p s =
      algebraMap (MvPolynomial (ParamIdx n) ℝ) Th p *
        algebraMap Bh Th (IsLocalization.mk' Bh 1 hkB) := by
    have hunit : IsUnit (algebraMap (MvPolynomial (ParamIdx n) ℝ) Th s.1) :=
      IsLocalization.map_units Th s
    apply hunit.mul_left_cancel
    rw [IsLocalization.mk'_spec' Th p s]
    rw [← mul_assoc, mul_comm (algebraMap _ Th s.1), mul_assoc, hs_eq, ← hfT_map, ← map_mul]
    have hspecB := IsLocalization.mk'_spec' Bh 1 hkB
    change algebraMap _ Bh (h ^ k) * IsLocalization.mk' Bh 1 hkB = algebraMap _ Bh 1 at hspecB
    rw [hspecB, map_one, map_one, mul_one]
  rw [hy_eq]
  exact (hT_int p).mul isIntegral_algebraMap

private lemma isIntegral_of_injective_ringHom {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.IsIntegral R B]
    (i : A →+* B) (hi : Function.Injective i)
    (hcomp : i.comp (algebraMap R A) = algebraMap R B) :
    Algebra.IsIntegral R A := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, hpe⟩ := Algebra.IsIntegral.isIntegral (R := R) (i x)
  refine ⟨p, hp, hi ?_⟩
  rw [map_zero, ← hpe, Polynomial.hom_eval₂, hcomp]

private lemma isIntegral_of_ringEquiv {R A R' A' : Type*}
    [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
    [Algebra R A] [Algebra R' A'] [Algebra.IsIntegral R A]
    (eR : R' ≃+* R) (eA : A ≃+* A')
    (hcomp : (algebraMap R' A').comp eR.symm.toRingHom = eA.toRingHom.comp (algebraMap R A)) :
    Algebra.IsIntegral R' A' := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, hpe⟩ := Algebra.IsIntegral.isIntegral (R := R) (eA.symm x)
  refine ⟨p.map eR.symm.toRingHom, hp.map eR.symm.toRingHom, ?_⟩
  rw [Polynomial.eval₂_map, hcomp, ← eA.apply_symm_apply x]
  change Polynomial.eval₂ (eA.toRingHom.comp (algebraMap R A)) (eA.toRingHom (eA.symm x)) p = 0
  rw [← Polynomial.hom_eval₂, hpe, map_zero]

private lemma card_le_ringKrullDim_of_integral_away_fintype {ι : Type*} [Fintype ι]
    {S : Type*} [CommRing S] [IsDomain S]
    (h : MvPolynomial ι ℝ) (hh : h ≠ 0)
    (ιS : MvPolynomial ι ℝ →+* S) (hιS : Function.Injective ιS)
    [Algebra (Localization.Away h) (Localization.Away (ιS h))]
    (hmap : ∀ b : MvPolynomial ι ℝ,
      algebraMap (Localization.Away h) (Localization.Away (ιS h))
        (algebraMap (MvPolynomial ι ℝ) (Localization.Away h) b) =
      algebraMap S (Localization.Away (ιS h)) (ιS b))
    [Algebra.IsIntegral (Localization.Away h) (Localization.Away (ιS h))] :
    ((Fintype.card ι : ℕ) : WithBot ℕ∞) ≤ ringKrullDim S := by
  let ren : MvPolynomial (Fin (Fintype.card ι)) ℝ ≃ₐ[ℝ] MvPolynomial ι ℝ :=
    MvPolynomial.renameEquiv ℝ (Fintype.equivFin ι).symm
  let h' : MvPolynomial (Fin (Fintype.card ι)) ℝ := ren.symm h
  have hh'_ne : h' ≠ 0 := by
    intro h0
    apply hh
    simpa [h'] using congr_arg ren h0
  let ι' : MvPolynomial (Fin (Fintype.card ι)) ℝ →+* S := ιS.comp ren.toRingHom
  have hι'_inj : Function.Injective ι' := hιS.comp ren.injective
  have hι'h' : ι' h' = ιS h := by simp [ι', h']
  let Bh := Localization.Away h
  let Sh := Localization.Away (ιS h)
  let Bh' := Localization.Away h'
  let Sh' := Localization.Away (ι' h')
  let eBh : Bh' ≃+* Bh :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers h') (T := Submonoid.powers h)
      Bh' Bh ren.toRingEquiv (by
        rw [Submonoid.map_powers]
        exact congr_arg Submonoid.powers (ren.apply_symm_apply h))
  let eSh : Sh ≃+* Sh' :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (ιS h)) (T := Submonoid.powers (ι' h'))
      Sh Sh' (RingEquiv.refl S) (by
        rw [Submonoid.map_powers]
        exact congr_arg Submonoid.powers hι'h'.symm)
  let : Algebra Bh' Sh' := (eSh.toRingHom.comp ((algebraMap Bh Sh).comp eBh.toRingHom)).toAlgebra
  have hmap' : ∀ b : MvPolynomial (Fin (Fintype.card ι)) ℝ,
      algebraMap Bh' Sh' (algebraMap (MvPolynomial (Fin (Fintype.card ι)) ℝ) Bh' b) =
        algebraMap S Sh' (ι' b) := by
    intro b
    change eSh (algebraMap Bh Sh (eBh (algebraMap _ Bh' b))) = algebraMap S Sh' (ιS (ren b))
    have h1 : eBh (algebraMap (MvPolynomial (Fin (Fintype.card ι)) ℝ) Bh' b) =
        algebraMap (MvPolynomial ι ℝ) Bh (ren b) :=
      IsLocalization.ringEquivOfRingEquiv_eq _ _
    rw [h1, hmap]
    exact IsLocalization.ringEquivOfRingEquiv_eq _ _
  have : Algebra.IsIntegral Bh' Sh' :=
    isIntegral_of_ringEquiv eBh eSh (by
      ext y
      change eSh (algebraMap Bh Sh (eBh (eBh.symm y))) = eSh (algebraMap Bh Sh y)
      simp)
  exact nat_le_ringKrullDim_of_integral_away h' hh'_ne ι' hι'_inj hmap'

/-- Step 3b–4: Any subalgebra `S ⊆ MvPolynomial (ParamIdx n) ℝ` containing all `genFun n idx`
has Krull dimension at least `n^2 - n + 1`. -/
private lemma card_paramIdx_le_ringKrullDim_of_mem (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (S : Subalgebra ℝ (MvPolynomial (ParamIdx n) ℝ))
    (hg : ∀ idx : ParamIdx n, genFun n idx ∈ S) :
    ((n ^ 2 - n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim S := by
  classical
  let ιT : MvPolynomial (ParamIdx n) ℝ →ₐ[ℝ] MvPolynomial (ParamIdx n) ℝ :=
    MvPolynomial.aeval (genFun n)
  let ιS : MvPolynomial (ParamIdx n) ℝ →ₐ[ℝ] S :=
    MvPolynomial.aeval fun idx => ⟨genFun n idx, hg idx⟩
  have hι_comp : S.val.comp ιS = ιT := by
    apply MvPolynomial.algHom_ext
    intro idx
    simp [ιS, ιT]
  have hιT_inj : Function.Injective ιT := aeval_generators_injective n hn
  have hιS_inj : Function.Injective ιS := by
    intro a b hab
    exact hιT_inj (by rw [← hι_comp]; exact congr_arg S.val hab)
  obtain ⟨m, c, hm_pos, hc0_ne, hrel_T⟩ := exists_det_poly_rel n hn
  obtain ⟨h, hh_def⟩ : ∃ h : MvPolynomial (ParamIdx n) ℝ, h = MvPolynomial.X none * c 0 := ⟨_, rfl⟩
  obtain ⟨hT, hhT_def⟩ : ∃ hT : MvPolynomial (ParamIdx n) ℝ, hT = ιT h := ⟨_, rfl⟩
  obtain ⟨ιSR, hιSR_def⟩ : ∃ f : MvPolynomial (ParamIdx n) ℝ →+* S, f = ιS.toRingHom := ⟨_, rfl⟩
  have hh_ne : h ≠ 0 := by rw [hh_def]; exact mul_ne_zero (MvPolynomial.X_ne_zero none) hc0_ne
  have hιSR_inj : Function.Injective ιSR := by rw [hιSR_def]; exact hιS_inj
  have hιTh_ne : hT ≠ 0 := by
    rw [hhT_def]
    exact fun h0 => hh_ne (hιT_inj (h0.trans (map_zero ιT).symm))
  have hιSh_ne : ιSR h ≠ 0 := fun h0 => hh_ne (hιSR_inj (h0.trans (map_zero ιSR).symm))
  let Bh := Localization.Away h
  let Sh := Localization.Away (ιSR h)
  let Th := Localization.Away hT
  have : IsDomain Bh :=
    IsLocalization.isDomain_localization (M := Submonoid.powers h)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hh_ne))
  have : IsDomain Sh :=
    IsLocalization.isDomain_localization (M := Submonoid.powers (ιSR h))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hιSh_ne))
  have : IsDomain Th :=
    IsLocalization.isDomain_localization (M := Submonoid.powers hT)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hιTh_ne))
  have hSval_comp : ∀ b : MvPolynomial (ParamIdx n) ℝ, S.val (ιSR b) = ιT b := by
    intro b
    rw [hιSR_def]
    exact congr_arg (fun f => f b) hι_comp
  let fS : Bh →+* Sh := IsLocalization.Away.map (S := Bh) (Q := Sh) ιSR h
  let fT : Bh →+* Th := IsLocalization.map Th ιT.toRingHom (by
    rw [Submonoid.powers_le, Submonoid.mem_comap]
    change ιT h ∈ Submonoid.powers hT
    rw [← hhT_def]
    exact Submonoid.mem_powers _)
  let incST : Sh →+* Th := IsLocalization.map Th S.val.toRingHom (by
    rw [Submonoid.powers_le, Submonoid.mem_comap]
    change S.val (ιSR h) ∈ Submonoid.powers hT
    rw [hSval_comp h, ← hhT_def]
    exact Submonoid.mem_powers _)
  let : Algebra Bh Sh := fS.toAlgebra
  let : Algebra Bh Th := fT.toAlgebra
  have hfS_map : ∀ b : MvPolynomial (ParamIdx n) ℝ,
      algebraMap Bh Sh (algebraMap (MvPolynomial (ParamIdx n) ℝ) Bh b) =
        algebraMap S Sh (ιSR b) := by
    intro b
    change fS (algebraMap _ Bh b) = algebraMap S Sh (ιSR b)
    exact IsLocalization.map_eq _ b
  have hfT_map : ∀ b : MvPolynomial (ParamIdx n) ℝ,
      algebraMap Bh Th (algebraMap (MvPolynomial (ParamIdx n) ℝ) Bh b) =
        algebraMap (MvPolynomial (ParamIdx n) ℝ) Th (ιT b) := by
    intro b
    change fT (algebraMap _ Bh b) = algebraMap _ Th (ιT b)
    exact IsLocalization.map_eq _ b
  have hinc_comp : incST.comp fS = fT := by
    refine IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun b => ?_)
    simp only [RingHom.comp_apply, fS, fT, incST, IsLocalization.Away.map, IsLocalization.map_eq]
    congr 1
    exact hSval_comp b
  have hinc_inj : Function.Injective incST := by
    intro x y hxy
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (ιSR h)) x
    obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (ιSR h)) y
    have hmul : incST (algebraMap S Sh (a * t.1)) = incST (algebraMap S Sh (b * s.1)) := by
      have h1 : algebraMap S Sh (a * t.1) =
          IsLocalization.mk' Sh a s * (algebraMap S Sh s.1 * algebraMap S Sh t.1) := by
        rw [map_mul, ← mul_assoc, IsLocalization.mk'_spec Sh a s]
      have h2 : algebraMap S Sh (b * s.1) =
          IsLocalization.mk' Sh b t * (algebraMap S Sh s.1 * algebraMap S Sh t.1) := by
        rw [map_mul, mul_comm (algebraMap S Sh s.1), ← mul_assoc, IsLocalization.mk'_spec Sh b t]
      rw [h1, h2, map_mul, hxy, ← map_mul]
    simp only [incST, IsLocalization.map_eq] at hmul
    have hTh_inj : Function.Injective (algebraMap (MvPolynomial (ParamIdx n) ℝ) Th) :=
      IsLocalization.injective Th (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hιTh_ne))
    have hab : a * t.1 = b * s.1 := Subtype.ext (hTh_inj hmul)
    rw [IsLocalization.mk'_eq_iff_eq]
    simpa [mul_comm] using congr_arg (algebraMap S Sh) hab
  have : Algebra.IsIntegral Bh Th :=
    isIntegral_away_of_det_rel n hn m hm_pos c hrel_T h hT hh_def hhT_def hfT_map
  have : Algebra.IsIntegral Bh Sh :=
    isIntegral_of_injective_ringHom incST hinc_inj hinc_comp
  rw [← card_paramIdx n]
  exact card_le_ringKrullDim_of_integral_away_fintype h hh_ne ιSR hιSR_inj hfS_map

lemma le_powerSymmetricDim_self (hn : 2 ≤ n) :
    ((n ^ 2 - n + 1 : ℕ) : WithBot ℕ∞) ≤ OMA.S_mo_309660.powerSymmetricDim n n := by
  classical
  have : NeZero n := ⟨by omega⟩
  let P₀ : Matrix (Fin n) (Fin n) (MvPolynomial (QIdx n) ℝ) := paramMatBase n
  let P : Matrix (Fin n) (Fin n) (MvPolynomial (ParamIdx n) ℝ) :=
    P₀.map (MvPolynomial.rename some)
  let C : Matrix (Fin n) (Fin n) (MvPolynomial (ParamIdx n) ℝ) :=
    cycMat n (MvPolynomial (ParamIdx n) ℝ)
  let tVar : MvPolynomial (ParamIdx n) ℝ := MvPolynomial.X none
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (ParamIdx n) ℝ) :=
    tVar • (P * C * P.adjugate)
  have hApow : ∀ m : ℕ, 1 ≤ m →
      A ^ m = (tVar ^ m * P.det ^ (m - 1)) • (P * C ^ m * P.adjugate) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp [A]
    | succ m hm ih =>
      rw [pow_succ, ih]
      simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hmid : (P * C ^ m * P.adjugate) * (P * C * P.adjugate) =
          P.det • (P * C ^ (m + 1) * P.adjugate) := by
        calc
          (P * C ^ m * P.adjugate) * (P * C * P.adjugate)
              = P * C ^ m * (P.adjugate * P) * C * P.adjugate := by simp only [Matrix.mul_assoc]
          _ = P * C ^ m * (P.det • (1 : Matrix (Fin n) (Fin n) (MvPolynomial (ParamIdx n) ℝ))) *
                C * P.adjugate := by rw [Matrix.adjugate_mul]
          _ = P.det • (P * (C ^ m * C) * P.adjugate) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
          _ = P.det • (P * C ^ (m + 1) * P.adjugate) := by rw [pow_succ]
      rw [hmid, smul_smul]
      congr 1
      calc
        tVar * (tVar ^ m * P.det ^ (m - 1)) * P.det
            = (tVar ^ m * tVar) * (P.det ^ (m - 1) * P.det) := by ring
        _ = tVar ^ (m + 1) * P.det ^ (m - 1 + 1) := by rw [pow_succ, pow_succ]
        _ = tVar ^ (m + 1) * P.det ^ m := by rw [Nat.sub_add_cancel hm]
        _ = tVar ^ (m + 1) * P.det ^ (m + 1 - 1) := by rw [Nat.add_sub_cancel]
  have hAn : A ^ n = (tVar * P.det) ^ n • (1 : Matrix (Fin n) (Fin n) (MvPolynomial (ParamIdx n) ℝ)) := by
    rw [hApow n (by omega), cycMat_pow_n, Matrix.mul_one, Matrix.mul_adjugate, smul_smul]
    congr 1
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    calc
      tVar ^ n * P.det ^ (n - 1) * P.det = tVar ^ n * P.det ^ (n - 1 + 1) := by
        rw [pow_succ]; ring
      _ = tVar ^ n * P.det ^ n := by rw [hn1]
      _ = (tVar * P.det) ^ n := by rw [mul_pow]
  have hP_det : P.det = MvPolynomial.rename some P₀.det := by
    have hPm : P = (MvPolynomial.rename (some : QIdx n → ParamIdx n)).toRingHom.mapMatrix P₀ := by
      ext i j; rfl
    rw [hPm, ← RingHom.map_det]
    rfl
  let z : MvPolynomial (ParamIdx n) ℝ := tVar * MvPolynomial.rename some P₀.det
  have hz_eq : tVar * P.det = z := by rw [hP_det]
  have hP_col0 : ∀ i : Fin n, P i 0 = if i = 0 then 1 else 0 := by
    intro i
    change MvPolynomial.rename some (P₀ i 0) = if i = 0 then 1 else 0
    rw [show P₀ i 0 = if i = 0 then 1 else 0 from paramMatBase_mulVec_e0 n i]
    split_ifs <;> simp
  have hPadj_col0 : ∀ i : Fin n, P.adjugate i 0 = if i = 0 then P.det else 0 :=
    adjugate_col0_of_col0_e0 n P hP_col0
  have hAn_00 : (A ^ n) 0 0 = z ^ n := by
    simp [hAn, hz_eq]
  have hAj_i0 : ∀ (i : Fin n) (j : {j : Fin n // j ≠ 0}),
      (A ^ j.1.val) i 0 = z ^ j.1.val * MvPolynomial.X (some (i, j)) := by
    intro i j
    have hj_pos : 1 ≤ j.1.val := Nat.pos_of_ne_zero (fun h0 => j.2 (Fin.ext h0))
    rw [hApow j.1.val hj_pos, Matrix.smul_apply, smul_eq_mul]
    have hentry : (P * C ^ j.1.val * P.adjugate) i 0 =
        P.det * MvPolynomial.X (some (i, j)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin n)]
      · rw [hPadj_col0 0, if_pos rfl, Matrix.mul_apply]
        rw [Finset.sum_eq_single j.1]
        · have hC : (C ^ j.1.val) j.1 0 = 1 := by
            rw [cycMat_pow]
            simp
          have hPij : P i j.1 = MvPolynomial.X (some (i, j)) := by
            simp [P, P₀, paramMatBase, j.2]
          rw [hC, hPij, mul_one, mul_comm]
        · intro r _ hr
          have hC : (C ^ j.1.val) r 0 = 0 := by
            rw [cycMat_pow]
            simp [hr]
          rw [hC, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ j.1) h
      · intro r _ hr
        rw [hPadj_col0 r, if_neg hr, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ 0) h
    rw [hentry, ← hz_eq]
    have hj1 : j.1.val - 1 + 1 = j.1.val := Nat.sub_add_cancel hj_pos
    calc
      tVar ^ j.1.val * P.det ^ (j.1.val - 1) * (P.det * MvPolynomial.X (some (i, j)))
          = tVar ^ j.1.val * (P.det ^ (j.1.val - 1) * P.det) * MvPolynomial.X (some (i, j)) := by ring
      _ = tVar ^ j.1.val * P.det ^ (j.1.val - 1 + 1) * MvPolynomial.X (some (i, j)) := by rw [pow_succ]
      _ = tVar ^ j.1.val * P.det ^ j.1.val * MvPolynomial.X (some (i, j)) := by rw [hj1]
      _ = (tVar * P.det) ^ j.1.val * MvPolynomial.X (some (i, j)) := by rw [mul_pow]
  let I := MvPolynomial.vanishingIdeal ℝ (OMA.S_mo_309660.powerSymmetric n n)
  let Q := MvPolynomial (Fin n × Fin n) ℝ ⧸ I
  let Φ : MvPolynomial (Fin n × Fin n) ℝ →ₐ[ℝ] MvPolynomial (ParamIdx n) ℝ :=
    MvPolynomial.aeval fun ij => A ij.1 ij.2
  have hI_le : I ≤ RingHom.ker Φ.toRingHom := by
    intro p hp
    change Φ p = 0
    apply MvPolynomial.funext
    intro y
    rw [map_zero]
    let x : (Fin n × Fin n) → ℝ := fun ij => MvPolynomial.eval y (A ij.1 ij.2)
    have hx : x ∈ OMA.S_mo_309660.powerSymmetric n n := by
      change ((Matrix.of fun i j => x (i, j)) ^ n).IsSymm
      have hmat : (Matrix.of fun i j => x (i, j)) = (MvPolynomial.eval y).mapMatrix A := by
        ext i j; rfl
      rw [hmat, ← map_pow, hAn]
      ext i j
      simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
    have heval : MvPolynomial.eval y (Φ p) = MvPolynomial.eval x p := by
      rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval]
      have hcomp : (MvPolynomial.aeval y).comp Φ = MvPolynomial.aeval x := by
        apply MvPolynomial.algHom_ext
        intro ij
        simp [Φ, x, MvPolynomial.aeval_eq_eval]
      exact congr_arg (fun f => f p) hcomp
    rw [heval]
    have hvan := MvPolynomial.mem_vanishingIdeal_iff.mp hp x hx
    rwa [MvPolynomial.aeval_eq_eval] at hvan
  let Φbar : Q →ₐ[ℝ] MvPolynomial (ParamIdx n) ℝ := Ideal.Quotient.liftₐ I Φ hI_le
  let S : Subalgebra ℝ (MvPolynomial (ParamIdx n) ℝ) := Φbar.range
  have hdim_S_le_Q : ringKrullDim S ≤ ringKrullDim Q := by
    refine ringKrullDim_le_of_surjective Φbar.rangeRestrict.toRingHom ?_
    rintro ⟨y, hy⟩
    rcases hy with ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  have hg_mem_S : ∀ idx : ParamIdx n, genFun n idx ∈ S := by
    have hpow_mem : ∀ m i l, (A ^ m) i l ∈ S := by
      intro m i l
      let Xmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ) :=
        Matrix.of fun a b => MvPolynomial.X (a, b)
      have hmap : Φ.toRingHom.mapMatrix Xmat = A := by
        ext a b; simp [Xmat, Φ]
      have hpow : Φ.toRingHom.mapMatrix (Xmat ^ m) = A ^ m := by
        rw [← hmap, map_pow]
      refine ⟨Ideal.Quotient.mk I ((Xmat ^ m) i l), ?_⟩
      change Φ ((Xmat ^ m) i l) = (A ^ m) i l
      rw [← hpow]
      rfl
    intro idx
    cases idx with
    | none =>
      simpa [genFun, z, tVar, P₀, hAn_00] using hpow_mem n 0 0
    | some q =>
      simpa [genFun, z, tVar, P₀, hAj_i0 q.1 q.2] using hpow_mem q.2.1.val q.1 0
  exact le_trans (card_paramIdx_le_ringKrullDim_of_mem n hn S hg_mem_S) hdim_S_le_Q

end LowerBound

end MO309660

theorem OMA.solution : type_of% @OMA.S_mo_309660.main := by
  intro n hn
  refine ⟨le_antisymm (MO309660.powerSymmetricDim_le n n hn hn)
      (MO309660.le_powerSymmetricDim_self n hn),
    fun k hk => MO309660.powerSymmetricDim_le n k hn hk⟩
