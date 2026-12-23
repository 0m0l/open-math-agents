import OMAStatements.S_mo_491169

open OMA.S_mo_491169

namespace OMA.P_mo_491169

open AlgebraicGeometry CategoryTheory

abbrev A : Type := MvPolynomial ℕ ℤ

noncomputable def xA : A := MvPolynomial.X 0
noncomputable def yA : A := MvPolynomial.X 1
noncomputable def wA (n : ℕ) : A := MvPolynomial.X (n + 2)

def RPred (p : A) : Prop :=
  ∀ m ∈ p.support, (∃ n : ℕ, m (n + 2) ≠ 0) → 2 ≤ m 0 ∨ 2 ≤ m 1

noncomputable def RSubring : Subring A where
  carrier := { p : A | RPred p }
  zero_mem' := by
    intro m hm
    simp at hm
  one_mem' := by
    intro m hm h
    have hm0 : m = 0 := by
      have h1 : (1 : A) = MvPolynomial.monomial 0 1 := rfl
      rw [h1, MvPolynomial.support_monomial] at hm
      split_ifs at hm with h0
      · simp at hm
      · simpa using hm
    subst hm0
    rcases h with ⟨n, hn⟩
    simp at hn
  add_mem' {p q} hp hq := by
    intro m hm h
    have hsub := MvPolynomial.support_add (p := p) (q := q) hm
    rcases Finset.mem_union.mp hsub with hmp | hmq
    · exact hp m hmp h
    · exact hq m hmq h
  neg_mem' {p} hp := by
    intro m hm h
    rw [MvPolynomial.support_neg] at hm
    exact hp m hm h
  mul_mem' {p q} hp hq := by
    intro m hm ⟨n, hn⟩
    have hnz : (p * q).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_mul] at hnz
    obtain ⟨⟨m₁, m₂⟩, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have hsum : m₁ + m₂ = m := by simpa using hmem
    subst hsum
    have hm₁ : m₁ ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hterm)
    have hm₂ : m₂ ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hterm)
    have h12 : m₁ (n + 2) ≠ 0 ∨ m₂ (n + 2) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hn
      simp [hcon.1, hcon.2]
    rcases h12 with h1 | h2
    · rcases hp m₁ hm₁ ⟨n, h1⟩ with h0 | h1'
      · left; exact le_trans h0 (Nat.le_add_right _ _)
      · right; exact le_trans h1' (Nat.le_add_right _ _)
    · rcases hq m₂ hm₂ ⟨n, h2⟩ with h0 | h1'
      · left; exact le_trans h0 (Nat.le_add_left _ _)
      · right; exact le_trans h1' (Nat.le_add_left _ _)

abbrev R : Type := RSubring

lemma xA_mem : xA ∈ RSubring := by
  intro m hm ⟨n, hn⟩
  have hm0 : m = Finsupp.single 0 1 := by
    change m ∈ (MvPolynomial.X 0 : A).support at hm
    rw [MvPolynomial.support_X] at hm
    simpa using hm
  subst hm0
  simp at hn

lemma yA_mem : yA ∈ RSubring := by
  intro m hm ⟨n, hn⟩
  have hm0 : m = Finsupp.single 1 1 := by
    change m ∈ (MvPolynomial.X 1 : A).support at hm
    rw [MvPolynomial.support_X] at hm
    simpa using hm
  subst hm0
  simp at hn

lemma x2wA_mem (n : ℕ) : xA ^ 2 * wA n ∈ RSubring := by
  intro m hm _
  have hEq : xA ^ 2 * wA n = MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single (n + 2) 1) 1 := by
    rw [xA, wA, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  rw [hEq, MvPolynomial.support_monomial] at hm
  split_ifs at hm with h0
  · simp at hm
  · have hm' : m = Finsupp.single 0 2 + Finsupp.single (n + 2) 1 := by simpa using hm
    subst hm'
    left
    simp

lemma y2wA_mem (n : ℕ) : yA ^ 2 * wA n ∈ RSubring := by
  intro m hm _
  have hEq : yA ^ 2 * wA n = MvPolynomial.monomial (Finsupp.single 1 2 + Finsupp.single (n + 2) 1) 1 := by
    rw [yA, wA, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  rw [hEq, MvPolynomial.support_monomial] at hm
  split_ifs at hm with h0
  · simp at hm
  · have hm' : m = Finsupp.single 1 2 + Finsupp.single (n + 2) 1 := by simpa using hm
    subst hm'
    right
    simp

noncomputable def xR : R := ⟨xA, xA_mem⟩
noncomputable def yR : R := ⟨yA, yA_mem⟩
noncomputable def x2wR (n : ℕ) : R := ⟨xA ^ 2 * wA n, x2wA_mem n⟩
noncomputable def y2wR (n : ℕ) : R := ⟨yA ^ 2 * wA n, y2wA_mem n⟩

noncomputable def I : Ideal R := Ideal.span {xR, yR}

lemma I_fg : I.FG := ⟨{xR, yR}, by simp [I]⟩

lemma xR_mem_I : xR ∈ I := Ideal.subset_span (by simp)
lemma yR_mem_I : yR ∈ I := Ideal.subset_span (by simp)

lemma xA_ne_zero : xA ≠ 0 := MvPolynomial.X_ne_zero 0
lemma yA_ne_zero : yA ≠ 0 := MvPolynomial.X_ne_zero 1
lemma xR_ne_zero : xR ≠ 0 := fun h => xA_ne_zero (congrArg Subtype.val h)
lemma yR_ne_zero : yR ≠ 0 := fun h => yA_ne_zero (congrArg Subtype.val h)

lemma coeff_mul_monomial_one (p : A) (d m : ℕ →₀ ℕ) :
    (p * MvPolynomial.monomial d 1).coeff (m + d) = p.coeff m := by
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (m, d)]
  · simp [MvPolynomial.coeff_monomial]
  · intro x hx hne
    rcases x with ⟨m₁, m₂⟩
    have hsum : m₁ + m₂ = m + d := by simpa using hx
    by_cases hm₂ : m₂ = d
    · subst hm₂
      exfalso
      apply hne
      have : m₁ = m := add_right_cancel hsum
      simp [this]
    · simp [MvPolynomial.coeff_monomial, Ne.symm hm₂]
  · intro hnot
    exfalso
    exact hnot (by simp)

lemma xA_pow_dvd_of_mul_yA_pow {a b : A} {k l : ℕ} (h : a * yA ^ l = b * xA ^ k) :
    ∃ c : A, a = xA ^ k * c := by
  have hle : ∀ m ∈ a.support, Finsupp.single 0 k ≤ m := by
    intro m hm
    have hnz : (a * yA ^ l).coeff (m + Finsupp.single 1 l) ≠ 0 := by
      have hy : yA ^ l = MvPolynomial.monomial (Finsupp.single 1 l) 1 := by
        simp [yA, MvPolynomial.X_pow_eq_monomial]
      rw [hy, coeff_mul_monomial_one]
      exact MvPolynomial.mem_support_iff.mp hm
    rw [h, MvPolynomial.coeff_mul] at hnz
    obtain ⟨⟨m₁, m₂⟩, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have heq : m₁ + m₂ = m + Finsupp.single 1 l := by simpa using hmem
    have hm₂ : m₂ ∈ (xA ^ k).support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hterm)
    have hx : xA ^ k = MvPolynomial.monomial (Finsupp.single 0 k) 1 := by
      simp [xA, MvPolynomial.X_pow_eq_monomial]
    rw [hx, MvPolynomial.support_monomial] at hm₂
    split_ifs at hm₂ with h0
    · simp at hm₂
    · have hm₂' : m₂ = Finsupp.single 0 k := by simpa using hm₂
      subst hm₂'
      intro i
      by_cases hi : i = 0
      · subst hi
        have h0' := congrArg (fun f : ℕ →₀ ℕ => f 0) heq
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : ℕ) ≠ 1), add_zero] at h0'
        rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hi]
        exact Nat.zero_le _
  refine ⟨∑ m ∈ a.support, MvPolynomial.monomial (m - Finsupp.single 0 k) (a.coeff m), ?_⟩
  have hx : xA ^ k = MvPolynomial.monomial (Finsupp.single 0 k) 1 := by
    simp [xA, MvPolynomial.X_pow_eq_monomial]
  rw [Finset.mul_sum]
  calc
    a = ∑ m ∈ a.support, MvPolynomial.monomial m (a.coeff m) := (MvPolynomial.as_sum a)
    _ = ∑ m ∈ a.support, xA ^ k * MvPolynomial.monomial (m - Finsupp.single 0 k) (a.coeff m) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hx, MvPolynomial.monomial_mul, one_mul, add_tsub_cancel_of_le (hle m hm)]

noncomputable def mN (N : ℕ) : ℕ →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single (N + 2) 1

lemma coeff_xyw_mul_eq_zero (r : R) (g : A) (N : ℕ) (hg : N + 2 ∉ g.vars) :
    ((r : A) * g).coeff (mN N) = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rcases x with ⟨m₁, m₂⟩
  have hsum : m₁ + m₂ = mN N := by simpa using hx
  by_cases hm₁ : m₁ ∈ (r : A).support
  · by_cases hm₂ : m₂ ∈ g.support
    · exfalso
      have hm₂N : m₂ (N + 2) = 0 := by
        by_contra hne
        apply hg
        rw [MvPolynomial.mem_vars]
        exact ⟨m₂, hm₂, Finsupp.mem_support_iff.mpr hne⟩
      have hm₁N : m₁ (N + 2) ≠ 0 := by
        have h := congrArg (fun f : ℕ →₀ ℕ => f (N + 2)) hsum
        simp [mN, hm₂N] at h
        omega
      rcases r.2 m₁ hm₁ ⟨N, hm₁N⟩ with h0 | h1
      · have h := congrArg (fun f : ℕ →₀ ℕ => f 0) hsum
        simp [mN] at h
        omega
      · have h := congrArg (fun f : ℕ →₀ ℕ => f 1) hsum
        simp [mN] at h
        omega
    · rw [MvPolynomial.notMem_support_iff.mp hm₂, mul_zero]
  · rw [MvPolynomial.notMem_support_iff.mp hm₁, zero_mul]

lemma coeff_mN_xyw (N : ℕ) : (xA * yA * wA N).coeff (mN N) = 1 := by
  have h : xA * yA * wA N = MvPolynomial.monomial (mN N) 1 := by
    simp [xA, yA, wA, mN, MvPolynomial.X, MvPolynomial.monomial_mul]
  rw [h, MvPolynomial.coeff_monomial, if_pos rfl]

noncomputable def reesMonomial1 (r : R) (hr : r ∈ I) : reesPiece I 1 :=
  ⟨⟨Polynomial.monomial 1 r, reesAlgebra.monomial_mem.mpr (by simpa using hr)⟩,
    fun m hm => by simp [Polynomial.coeff_monomial, hm.symm]⟩

noncomputable def xt : reesPiece I 1 := reesMonomial1 xR xR_mem_I
noncomputable def yt : reesPiece I 1 := reesMonomial1 yR yR_mem_I

noncomputable def un (n : ℕ) : reesPiece I 1 :=
  reesMonomial1 (yR * x2wR n) (Ideal.mul_mem_right _ I yR_mem_I)

noncomputable def vn (n : ℕ) : reesPiece I 1 :=
  reesMonomial1 (xR * y2wR n) (Ideal.mul_mem_right _ I xR_mem_I)

lemma un_mul_yt_eq_vn_mul_xt (n : ℕ) :
    (un n : reesAlgebra I) * (yt : reesAlgebra I) = (vn n : reesAlgebra I) * (xt : reesAlgebra I) := by
  ext1
  change Polynomial.monomial 1 (yR * x2wR n) * Polynomial.monomial 1 yR =
    Polynomial.monomial 1 (xR * y2wR n) * Polynomial.monomial 1 xR
  rw [Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial]
  congr 1
  ext1
  change yA * (xA ^ 2 * wA n) * yA = xA * (yA ^ 2 * wA n) * xA
  ring

lemma xt_ne_zero : (xt : reesAlgebra I) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : reesAlgebra I => (p : Polynomial R).coeff 1) h
  simp [xt, reesMonomial1] at h1
  exact xR_ne_zero h1

lemma yt_ne_zero : (yt : reesAlgebra I) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : reesAlgebra I => (p : Polynomial R).coeff 1) h
  simp [yt, reesMonomial1] at h1
  exact yR_ne_zero h1

lemma reesPiece1_mem_irrelevant (p : reesPiece I 1) :
    (p : reesAlgebra I) ∈ HomogeneousIdeal.irrelevant (reesPiece I) := by
  change (DirectSum.decompose (reesPiece I) (p : reesAlgebra I) 0 : reesAlgebra I) = 0
  rw [DirectSum.decompose_of_mem_ne (reesPiece I) p.2 (by decide : (1 : ℕ) ≠ 0)]

noncomputable def eta : ProjectiveSpectrum (reesPiece I) where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.bot_prime
  not_irrelevant_le h := xt_ne_zero (h (reesPiece1_mem_irrelevant xt))

lemma xt_mem_eta_primeCompl : (xt : reesAlgebra I) ∈ eta.asHomogeneousIdeal.toIdeal.primeCompl :=
  fun h => xt_ne_zero h

lemma yt_mem_eta_primeCompl : (yt : reesAlgebra I) ∈ eta.asHomogeneousIdeal.toIdeal.primeCompl :=
  fun h => yt_ne_zero h

lemma eta_mem_basicOpen_xt : eta ∈ Proj.basicOpen (reesPiece I) (xt : reesAlgebra I) :=
  xt_ne_zero

lemma eta_mem_basicOpen_yt : eta ∈ Proj.basicOpen (reesPiece I) (yt : reesAlgebra I) :=
  yt_ne_zero

lemma monomial_succ_mem_of_xt_yt (J : Ideal (reesAlgebra I))
    (hxt : (xt : reesAlgebra I) ∈ J) (hyt : (yt : reesAlgebra I) ∈ J)
    (k : ℕ) (r : R) (hr : r ∈ I ^ (k + 1)) :
    (⟨Polynomial.monomial (k + 1) r, reesAlgebra.monomial_mem.mpr hr⟩ : reesAlgebra I) ∈ J := by
  have hr' : r ∈ I ^ k * I := by rwa [pow_succ] at hr
  have hex : ∃ h : r ∈ I ^ (k + 1),
      (⟨Polynomial.monomial (k + 1) r, reesAlgebra.monomial_mem.mpr h⟩ : reesAlgebra I) ∈ J := by
    refine Submodule.mul_induction_on hr' ?_ ?_
    · intro b hb c hc
      have hbc : b * c ∈ I ^ (k + 1) := by rw [pow_succ]; exact Ideal.mul_mem_mul hb hc
      refine ⟨hbc, ?_⟩
      have hc' : c ∈ Ideal.span {xR, yR} := hc
      rcases Ideal.mem_span_pair.mp hc' with ⟨r₁, r₂, hrc⟩
      let p₁ : reesAlgebra I :=
        ⟨Polynomial.monomial k (b * r₁), reesAlgebra.monomial_mem.mpr (Ideal.mul_mem_right _ _ hb)⟩
      let p₂ : reesAlgebra I :=
        ⟨Polynomial.monomial k (b * r₂), reesAlgebra.monomial_mem.mpr (Ideal.mul_mem_right _ _ hb)⟩
      have heq : (⟨Polynomial.monomial (k + 1) (b * c),
          reesAlgebra.monomial_mem.mpr hbc⟩ : reesAlgebra I) =
          p₁ * (xt : reesAlgebra I) + p₂ * (yt : reesAlgebra I) := by
        ext1
        change Polynomial.monomial (k + 1) (b * c) =
          Polynomial.monomial k (b * r₁) * Polynomial.monomial 1 xR +
          Polynomial.monomial k (b * r₂) * Polynomial.monomial 1 yR
        rw [Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, ← map_add]
        congr 1
        rw [← hrc]
        ring
      rw [heq]
      exact J.add_mem (J.mul_mem_left p₁ hxt) (J.mul_mem_left p₂ hyt)
    · rintro r₁ r₂ ⟨h₁, hm₁⟩ ⟨h₂, hm₂⟩
      have h12 : r₁ + r₂ ∈ I ^ (k + 1) := Ideal.add_mem _ h₁ h₂
      refine ⟨h12, ?_⟩
      have heq : (⟨Polynomial.monomial (k + 1) (r₁ + r₂),
          reesAlgebra.monomial_mem.mpr h12⟩ : reesAlgebra I) =
          ⟨Polynomial.monomial (k + 1) r₁, reesAlgebra.monomial_mem.mpr h₁⟩ +
          ⟨Polynomial.monomial (k + 1) r₂, reesAlgebra.monomial_mem.mpr h₂⟩ := by
        ext1
        exact map_add (Polynomial.monomial (k + 1)) r₁ r₂
      rw [heq]
      exact J.add_mem hm₁ hm₂
  rcases hex with ⟨_, hmem⟩
  exact hmem

lemma not_mem_xt_or_yt (p : ProjectiveSpectrum (reesPiece I)) :
    (xt : reesAlgebra I) ∉ p.asHomogeneousIdeal ∨ (yt : reesAlgebra I) ∉ p.asHomogeneousIdeal := by
  classical
  by_contra h
  push_neg at h
  rcases h with ⟨hxt, hyt⟩
  apply p.not_irrelevant_le
  intro f hf
  have h0 : DirectSum.decompose (reesPiece I) f 0 = 0 := Subtype.ext hf
  rw [← DirectSum.sum_support_decompose (reesPiece I) f]
  refine Ideal.sum_mem p.asHomogeneousIdeal.toIdeal fun k hk => ?_
  have hk0 : k ≠ 0 := by
    intro hkz
    subst hkz
    exact (DFinsupp.mem_support_iff.mp hk) h0
  rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨m, rfl⟩
  let g : reesPiece I (m + 1) := DirectSum.decompose (reesPiece I) f (m + 1)
  have hg_eq : (g : reesAlgebra I) =
      ⟨Polynomial.monomial (m + 1) ((g : reesAlgebra I).1.coeff (m + 1)),
        reesAlgebra.monomial_mem.mpr ((mem_reesAlgebra_iff I (g : reesAlgebra I).1).mp g.1.2 (m + 1))⟩ := by
    ext1
    ext d
    by_cases hd : d = m + 1
    · subst hd; simp
    · simp [g.2 d hd, Polynomial.coeff_monomial, Ne.symm hd]
  rw [hg_eq]
  exact monomial_succ_mem_of_xt_yt p.asHomogeneousIdeal.toIdeal hxt hyt m _
    ((mem_reesAlgebra_iff I (g : reesAlgebra I).1).mp g.1.2 (m + 1))

noncomputable def secNFun (n : ℕ)
    (p : (⊤ : TopologicalSpace.Opens (ProjectiveSpectrum.top (reesPiece I)))) :
    letI : p.1.asHomogeneousIdeal.toIdeal.IsPrime := p.1.isPrime
    HomogeneousLocalization.AtPrime (reesPiece I) p.1.asHomogeneousIdeal.toIdeal := by
  classical
  letI : p.1.asHomogeneousIdeal.toIdeal.IsPrime := p.1.isPrime
  exact if hx : (xt : reesAlgebra I) ∉ p.1.asHomogeneousIdeal then
    HomogeneousLocalization.mk ⟨1, un n, xt,
      show (xt : reesAlgebra I) ∈ p.1.asHomogeneousIdeal.toIdeal.primeCompl from hx⟩
  else
    HomogeneousLocalization.mk ⟨1, vn n, yt,
      show (yt : reesAlgebra I) ∈ p.1.asHomogeneousIdeal.toIdeal.primeCompl from
        (not_mem_xt_or_yt p.1).resolve_left hx⟩

set_option maxHeartbeats 800000 in
noncomputable def secN (n : ℕ) : ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat) :=
  ⟨secNFun n, by
    intro p
    by_cases hx : (xt : reesAlgebra I) ∉ p.1.asHomogeneousIdeal
    · refine ⟨Proj.basicOpen (reesPiece I) (xt : reesAlgebra I), hx,
        homOfLE le_top, 1, un n, xt, fun y => y.2, fun y => ?_⟩
      dsimp only [secNFun]
      exact dif_pos y.2
    · have hy : (yt : reesAlgebra I) ∉ p.1.asHomogeneousIdeal := (not_mem_xt_or_yt p.1).resolve_left hx
      refine ⟨Proj.basicOpen (reesPiece I) (yt : reesAlgebra I), hy,
        homOfLE le_top, 1, vn n, yt, fun y => y.2, fun y => ?_⟩
      dsimp only [secNFun]
      by_cases hx' : (xt : reesAlgebra I) ∉ y.1.asHomogeneousIdeal
      · refine (dif_pos hx').trans ?_
        apply HomogeneousLocalization.val_injective
        simp only [HomogeneousLocalization.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [Submonoid.coe_one, one_mul]
        rw [mul_comm (yt : reesAlgebra I), mul_comm (xt : reesAlgebra I), un_mul_yt_eq_vn_mul_xt]
      · exact dif_neg hx'⟩

lemma secN_at_eta (n : ℕ) :
    (secN n).1 ⟨eta, trivial⟩ =
      HomogeneousLocalization.mk ⟨1, un n, xt, xt_mem_eta_primeCompl⟩ := by
  dsimp only [secN, secNFun]
  exact dif_pos xt_ne_zero

noncomputable def toAwayX :
    (Γ(Proj (reesPiece I), ⊤) : CommRingCat) ⟶
      CommRingCat.of (HomogeneousLocalization.Away (reesPiece I) (xt : reesAlgebra I)) :=
  (Proj (reesPiece I)).presheaf.map (homOfLE le_top).op ≫
    (Proj.basicOpenIsoAway (reesPiece I) (xt : reesAlgebra I) xt.2 one_pos).inv

noncomputable def toAwayY :
    (Γ(Proj (reesPiece I), ⊤) : CommRingCat) ⟶
      CommRingCat.of (HomogeneousLocalization.Away (reesPiece I) (yt : reesAlgebra I)) :=
  (Proj (reesPiece I)).presheaf.map (homOfLE le_top).op ≫
    (Proj.basicOpenIsoAway (reesPiece I) (yt : reesAlgebra I) yt.2 one_pos).inv

lemma at_eta_eq_mapId_toAwayX (s : ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat)) :
    s.1 ⟨eta, trivial⟩ =
      HomogeneousLocalization.mapId (reesPiece I)
        (Submonoid.powers_le.mpr eta_mem_basicOpen_xt) (toAwayX s) := by
  have hcomp : toAwayX ≫ (Proj.basicOpenIsoAway (reesPiece I) (xt : reesAlgebra I) xt.2 one_pos).hom =
      (Proj (reesPiece I)).presheaf.map (homOfLE le_top).op := by
    simp [toAwayX]
  have hs := congrArg (fun (φ : (Γ(Proj (reesPiece I), ⊤) : CommRingCat) ⟶
      Γ(Proj (reesPiece I), Proj.basicOpen (reesPiece I) (xt : reesAlgebra I))) =>
      (φ s).1 ⟨eta, eta_mem_basicOpen_xt⟩) hcomp
  exact hs.symm

lemma at_eta_eq_mapId_toAwayY (s : ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat)) :
    s.1 ⟨eta, trivial⟩ =
      HomogeneousLocalization.mapId (reesPiece I)
        (Submonoid.powers_le.mpr eta_mem_basicOpen_yt) (toAwayY s) := by
  have hcomp : toAwayY ≫ (Proj.basicOpenIsoAway (reesPiece I) (yt : reesAlgebra I) yt.2 one_pos).hom =
      (Proj (reesPiece I)).presheaf.map (homOfLE le_top).op := by
    simp [toAwayY]
  have hs := congrArg (fun (φ : (Γ(Proj (reesPiece I), ⊤) : CommRingCat) ⟶
      Γ(Proj (reesPiece I), Proj.basicOpen (reesPiece I) (yt : reesAlgebra I))) =>
      (φ s).1 ⟨eta, eta_mem_basicOpen_yt⟩) hcomp
  exact hs.symm

lemma toAwayX_eq_awayι :
    toAwayX = (Proj.awayι (reesPiece I) (xt : reesAlgebra I) xt.2 one_pos).appTop ≫
      (Scheme.ΓSpecIso _).hom := by
  have hinv : (Proj.basicOpenIsoSpec (reesPiece I) (xt : reesAlgebra I) xt.2 one_pos).hom.appTop ≫
      (Proj.basicOpenIsoSpec (reesPiece I) (xt : reesAlgebra I) xt.2 one_pos).inv.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  have hlhs : (Proj.basicOpenIsoSpec (reesPiece I) (xt : reesAlgebra I) xt.2 one_pos).hom.appTop =
      (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (reesPiece I) (xt : reesAlgebra I) ≫
        (Proj.basicOpen (reesPiece I) (xt : reesAlgebra I)).topIso.inv :=
    Proj.basicOpenToSpec_app_top (reesPiece I) (xt : reesAlgebra I)
  have h1 : toAwayX ≫ (Scheme.ΓSpecIso _).inv ≫
      (Proj.basicOpenIsoSpec (reesPiece I) (xt : reesAlgebra I) xt.2 one_pos).hom.appTop =
      (Proj.basicOpen (reesPiece I) (xt : reesAlgebra I)).ι.appTop := by
    rw [hlhs]
    simp only [toAwayX, Category.assoc, Iso.inv_hom_id_assoc]
    have hcancel : (Proj.basicOpenIsoAway (reesPiece I) (xt : reesAlgebra I) xt.2 one_pos).inv ≫
        Proj.awayToSection (reesPiece I) (xt : reesAlgebra I) = 𝟙 _ :=
      (Proj.basicOpenIsoAway (reesPiece I) (xt : reesAlgebra I) xt.2 one_pos).inv_hom_id
    rw [reassoc_of% hcancel]
    rfl
  calc
    toAwayX = toAwayX ≫ (Scheme.ΓSpecIso _).inv ≫
        (Proj.basicOpenIsoSpec (reesPiece I) (xt : reesAlgebra I) xt.2 one_pos).hom.appTop ≫
        (Proj.basicOpenIsoSpec (reesPiece I) (xt : reesAlgebra I) xt.2 one_pos).inv.appTop ≫
        (Scheme.ΓSpecIso _).hom := by
      rw [reassoc_of% hinv, Iso.inv_hom_id, Category.comp_id]
    _ = ((Proj.basicOpen (reesPiece I) (xt : reesAlgebra I)).ι.appTop ≫
        (Proj.basicOpenIsoSpec (reesPiece I) (xt : reesAlgebra I) xt.2 one_pos).inv.appTop) ≫
        (Scheme.ΓSpecIso _).hom := by
      simp only [← Category.assoc, h1]
    _ = (Proj.awayι (reesPiece I) (xt : reesAlgebra I) xt.2 one_pos).appTop ≫
        (Scheme.ΓSpecIso _).hom := by
      rw [← Scheme.Hom.comp_appTop]
      rfl

lemma toAwayX_blowupGlobalRingHom (r : R) :
    toAwayX (blowupGlobalRingHom I r) =
      HomogeneousLocalization.fromZeroRingHom (reesPiece I) _ (reesZeroRingEquiv I r) := by
  have hmor : Proj.awayι (reesPiece I) (xt : reesAlgebra I) xt.2 one_pos ≫ blowupMor I =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom (reesPiece I) _).comp
          (reesZeroRingEquiv I).toRingHom)) := by
    unfold blowupMor
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  have happ : ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (blowupMor I).appTop) ≫ toAwayX =
      CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom (reesPiece I) _).comp
          (reesZeroRingEquiv I).toRingHom) := by
    rw [toAwayX_eq_awayι, Category.assoc, ← Category.assoc (blowupMor I).appTop,
      ← Scheme.Hom.comp_appTop, hmor]
    rw [← Category.assoc, (Scheme.ΓSpecIso_inv_naturality _).symm, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  exact congrArg (fun φ => φ.hom r) happ

lemma blowupGlobalRingHom_at_eta (r : R) :
    (blowupGlobalRingHom I r).1 ⟨eta, trivial⟩ =
      HomogeneousLocalization.mk ⟨0, reesZeroRingEquiv I r, 1,
        (Submonoid.one_mem _)⟩ := by
  rw [at_eta_eq_mapId_toAwayX, toAwayX_blowupGlobalRingHom]
  rfl

lemma reesPiece_pow_xt_coeff (k : ℕ) :
    (((xt : reesAlgebra I) ^ k : reesAlgebra I) : Polynomial R).coeff k = xR ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change ((((xt : reesAlgebra I) ^ k : reesAlgebra I) : Polynomial R) *
      Polynomial.monomial 1 xR).coeff (k + 1) = xR ^ k * xR
    rw [Polynomial.coeff_mul_monomial, ih]

lemma reesPiece_pow_yt_coeff (k : ℕ) :
    (((yt : reesAlgebra I) ^ k : reesAlgebra I) : Polynomial R).coeff k = yR ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change ((((yt : reesAlgebra I) ^ k : reesAlgebra I) : Polynomial R) *
      Polynomial.monomial 1 yR).coeff (k + 1) = yR ^ k * yR
    rw [Polynomial.coeff_mul_monomial, ih]

lemma reesPiece_deg_eq_of_pow_xt {d k : ℕ} (h : (xt : reesAlgebra I) ^ k ∈ reesPiece I d) :
    d = k := by
  by_contra hne
  have h0 := h k (Ne.symm hne)
  rw [reesPiece_pow_xt_coeff] at h0
  exact pow_ne_zero k xR_ne_zero h0

lemma reesPiece_deg_eq_of_pow_yt {d k : ℕ} (h : (yt : reesAlgebra I) ^ k ∈ reesPiece I d) :
    d = k := by
  by_contra hne
  have h0 := h k (Ne.symm hne)
  rw [reesPiece_pow_yt_coeff] at h0
  exact pow_ne_zero k yR_ne_zero h0

lemma reesPiece_mul_coeff {d₁ d₂ : ℕ} (p : reesPiece I d₁) (q : reesPiece I d₂) :
    (((p : reesAlgebra I) * (q : reesAlgebra I) : reesAlgebra I) : Polynomial R).coeff (d₁ + d₂) =
      ((p : reesAlgebra I) : Polynomial R).coeff d₁ *
      ((q : reesAlgebra I) : Polynomial R).coeff d₂ := by
  change (((p : reesAlgebra I) : Polynomial R) * ((q : reesAlgebra I) : Polynomial R)).coeff (d₁ + d₂) = _
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
  · intro x hx hne
    rcases x with ⟨a, b⟩
    have hsum : a + b = d₁ + d₂ := by simpa using hx
    by_cases ha : a = d₁
    · subst ha
      have hb : b ≠ d₂ := fun hb => hne (by simp [hb])
      simp [q.2 b hb]
    · simp [p.2 a ha]
  · intro hnot
    exfalso
    exact hnot (by simp)

lemma exists_evalA (s : ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat)) :
    ∃ c : A, ∀ (z : HomogeneousLocalization.NumDenSameDeg (reesPiece I)
      eta.asHomogeneousIdeal.toIdeal.primeCompl),
      s.1 ⟨eta, trivial⟩ = HomogeneousLocalization.mk z →
      (((z.num : reesAlgebra I) : Polynomial R).coeff z.deg : A) =
        (((z.den : reesAlgebra I) : Polynomial R).coeff z.deg : A) * c := by
  obtain ⟨zx, hzx⟩ := HomogeneousLocalization.mk_surjective (toAwayX s)
  obtain ⟨zy, hzy⟩ := HomogeneousLocalization.mk_surjective (toAwayY s)
  obtain ⟨k, hk⟩ := zx.den_mem
  obtain ⟨l, hl⟩ := zy.den_mem
  have hk' : (xt : reesAlgebra I) ^ k = (zx.den : reesAlgebra I) := hk
  have hl' : (yt : reesAlgebra I) ^ l = (zy.den : reesAlgebra I) := hl
  have hdk : zx.deg = k := reesPiece_deg_eq_of_pow_xt (hk' ▸ zx.den.2)
  have hdl : zy.deg = l := reesPiece_deg_eq_of_pow_yt (hl' ▸ zy.den.2)
  have heq_eta : HomogeneousLocalization.mapId (reesPiece I)
      (Submonoid.powers_le.mpr xt_mem_eta_primeCompl)
      (HomogeneousLocalization.mk zx) =
      HomogeneousLocalization.mapId (reesPiece I)
        (Submonoid.powers_le.mpr yt_mem_eta_primeCompl)
        (HomogeneousLocalization.mk zy) := by
    rw [hzx, hzy, ← at_eta_eq_mapId_toAwayX, ← at_eta_eq_mapId_toAwayY]
  have hval : Localization.mk (zx.num : reesAlgebra I)
      ⟨zx.den, Submonoid.powers_le.mpr xt_mem_eta_primeCompl zx.den_mem⟩ =
      Localization.mk (zy.num : reesAlgebra I)
      ⟨zy.den, Submonoid.powers_le.mpr yt_mem_eta_primeCompl zy.den_mem⟩ :=
    congrArg HomogeneousLocalization.val heq_eta
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
  rcases hval with ⟨⟨t, ht⟩, hmul⟩
  have ht_ne : t ≠ 0 := ht
  have hmul' : (zy.den : reesAlgebra I) * (zx.num : reesAlgebra I) =
      (zx.den : reesAlgebra I) * (zy.num : reesAlgebra I) :=
    mul_left_cancel₀ ht_ne hmul
  have hcoeff := congrArg (fun p : reesAlgebra I => ((p : Polynomial R).coeff (zy.deg + zx.deg) : A)) hmul'
  rw [reesPiece_mul_coeff zy.den zx.num] at hcoeff
  have hmul_rhs : (((zx.den : reesAlgebra I) * (zy.num : reesAlgebra I) : reesAlgebra I) : Polynomial R).coeff
      (zy.deg + zx.deg) =
      ((zx.den : reesAlgebra I) : Polynomial R).coeff zx.deg *
      ((zy.num : reesAlgebra I) : Polynomial R).coeff zy.deg := by
    rw [add_comm zy.deg zx.deg]
    exact reesPiece_mul_coeff zx.den zy.num
  rw [hmul_rhs] at hcoeff
  have hdenx : (((zx.den : reesAlgebra I) : Polynomial R).coeff zx.deg : A) = xA ^ k := by
    have : (zx.den : reesAlgebra I) = (xt : reesAlgebra I) ^ k := hk.symm
    rw [this, hdk, reesPiece_pow_xt_coeff]
    rfl
  have hdeny : (((zy.den : reesAlgebra I) : Polynomial R).coeff zy.deg : A) = yA ^ l := by
    have : (zy.den : reesAlgebra I) = (yt : reesAlgebra I) ^ l := hl.symm
    rw [this, hdl, reesPiece_pow_yt_coeff]
    rfl
  have hcoeff' : (((zx.num : reesAlgebra I) : Polynomial R).coeff zx.deg : A) * yA ^ l =
      (((zy.num : reesAlgebra I) : Polynomial R).coeff zy.deg : A) * xA ^ k := by
    change (((zy.den : reesAlgebra I) : Polynomial R).coeff zy.deg : A) *
      (((zx.num : reesAlgebra I) : Polynomial R).coeff zx.deg : A) =
      (((zx.den : reesAlgebra I) : Polynomial R).coeff zx.deg : A) *
      (((zy.num : reesAlgebra I) : Polynomial R).coeff zy.deg : A) at hcoeff
    rw [hdenx, hdeny, mul_comm (yA ^ l), mul_comm (xA ^ k)] at hcoeff
    exact hcoeff
  obtain ⟨c, hc⟩ := xA_pow_dvd_of_mul_yA_pow hcoeff'
  refine ⟨c, fun z hz => ?_⟩
  have heq_z : HomogeneousLocalization.mk z =
      HomogeneousLocalization.mapId (reesPiece I)
        (Submonoid.powers_le.mpr xt_mem_eta_primeCompl)
        (HomogeneousLocalization.mk zx) := by
    rw [← hz, hzx, at_eta_eq_mapId_toAwayX]
  have hvalz : Localization.mk (z.num : reesAlgebra I) ⟨z.den, z.den_mem⟩ =
      Localization.mk (zx.num : reesAlgebra I)
      ⟨zx.den, Submonoid.powers_le.mpr xt_mem_eta_primeCompl zx.den_mem⟩ :=
    congrArg HomogeneousLocalization.val heq_z
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hvalz
  rcases hvalz with ⟨⟨t', ht'⟩, hmulz⟩
  have ht'_ne : t' ≠ 0 := ht'
  have hmulz' : (zx.den : reesAlgebra I) * (z.num : reesAlgebra I) =
      (z.den : reesAlgebra I) * (zx.num : reesAlgebra I) :=
    mul_left_cancel₀ ht'_ne hmulz
  have hcz := congrArg (fun p : reesAlgebra I => ((p : Polynomial R).coeff (zx.deg + z.deg) : A)) hmulz'
  rw [reesPiece_mul_coeff zx.den z.num] at hcz
  have hmulz_rhs : (((z.den : reesAlgebra I) * (zx.num : reesAlgebra I) : reesAlgebra I) : Polynomial R).coeff
      (zx.deg + z.deg) =
      ((z.den : reesAlgebra I) : Polynomial R).coeff z.deg *
      ((zx.num : reesAlgebra I) : Polynomial R).coeff zx.deg := by
    rw [add_comm zx.deg z.deg]
    exact reesPiece_mul_coeff z.den zx.num
  rw [hmulz_rhs] at hcz
  change (((zx.den : reesAlgebra I) : Polynomial R).coeff zx.deg : A) *
    (((z.num : reesAlgebra I) : Polynomial R).coeff z.deg : A) =
    (((z.den : reesAlgebra I) : Polynomial R).coeff z.deg : A) *
    (((zx.num : reesAlgebra I) : Polynomial R).coeff zx.deg : A) at hcz
  rw [hdenx, hc] at hcz
  have hxpow_ne : xA ^ k ≠ 0 := pow_ne_zero k xA_ne_zero
  apply mul_left_cancel₀ hxpow_ne
  calc
    xA ^ k * (((z.num : reesAlgebra I) : Polynomial R).coeff z.deg : A)
        = (((z.den : reesAlgebra I) : Polynomial R).coeff z.deg : A) * (xA ^ k * c) := hcz
    _ = xA ^ k * ((((z.den : reesAlgebra I) : Polynomial R).coeff z.deg : A) * c) := by ring

noncomputable def evalA (s : ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat)) : A :=
  Classical.choose (exists_evalA s)

lemma evalA_spec (s : ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat))
    (z : HomogeneousLocalization.NumDenSameDeg (reesPiece I)
      eta.asHomogeneousIdeal.toIdeal.primeCompl)
    (hz : s.1 ⟨eta, trivial⟩ = HomogeneousLocalization.mk z) :
    (((z.num : reesAlgebra I) : Polynomial R).coeff z.deg : A) =
      (((z.den : reesAlgebra I) : Polynomial R).coeff z.deg : A) * evalA s :=
  Classical.choose_spec (exists_evalA s) z hz

lemma coeff_den_ne_zero
    (z : HomogeneousLocalization.NumDenSameDeg (reesPiece I)
      eta.asHomogeneousIdeal.toIdeal.primeCompl) :
    (((z.den : reesAlgebra I) : Polynomial R).coeff z.deg : A) ≠ 0 := by
  intro h0
  have hR0 : ((z.den : reesAlgebra I) : Polynomial R).coeff z.deg = 0 := Subtype.ext h0
  apply z.den_mem
  apply Subtype.ext
  apply Polynomial.ext
  intro m
  by_cases hm : m = z.deg
  · subst hm; simpa using hR0
  · simpa using z.den.2 m hm

set_option maxHeartbeats 800000 in
lemma evalA_add (s₁ s₂ : ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat)) :
    evalA (s₁ + s₂) = evalA s₁ + evalA s₂ := by
  obtain ⟨z₁, hz₁⟩ := HomogeneousLocalization.mk_surjective (s₁.1 ⟨eta, trivial⟩)
  obtain ⟨z₂, hz₂⟩ := HomogeneousLocalization.mk_surjective (s₂.1 ⟨eta, trivial⟩)
  let p₁ : reesAlgebra I := (z₂.den : reesAlgebra I) * (z₁.num : reesAlgebra I)
  let p₂ : reesAlgebra I := (z₁.den : reesAlgebra I) * (z₂.num : reesAlgebra I)
  let q : reesAlgebra I := (z₁.den : reesAlgebra I) * (z₂.den : reesAlgebra I)
  let z : HomogeneousLocalization.NumDenSameDeg (reesPiece I)
      eta.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨z₁.deg + z₂.deg,
      ⟨p₁ + p₂,
        add_mem (add_comm z₂.deg z₁.deg ▸ SetLike.mul_mem_graded z₂.den.2 z₁.num.2)
          (SetLike.mul_mem_graded z₁.den.2 z₂.num.2)⟩,
      ⟨q, SetLike.mul_mem_graded z₁.den.2 z₂.den.2⟩,
      eta.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem z₁.den_mem z₂.den_mem⟩
  have hsum : (s₁ + s₂).1 ⟨eta, trivial⟩ = HomogeneousLocalization.mk z := by
    have hadd : (s₁ + s₂).1 ⟨eta, trivial⟩ = s₁.1 ⟨eta, trivial⟩ + s₂.1 ⟨eta, trivial⟩ := rfl
    rw [hadd, ← hz₁, ← hz₂]
    apply HomogeneousLocalization.val_injective
    simp only [z, p₁, p₂, q, HomogeneousLocalization.val_add, HomogeneousLocalization.val_mk,
      Localization.add_mk, add_comm]
    rfl
  have h1 := evalA_spec s₁ z₁ hz₁.symm
  have h2 := evalA_spec s₂ z₂ hz₂.symm
  have h12 := evalA_spec (s₁ + s₂) z hsum
  have hcoe : ((p₁ + p₂ : reesAlgebra I) : Polynomial R) = (p₁ : Polynomial R) + (p₂ : Polynomial R) := rfl
  have hp₁ : ((p₁ : reesAlgebra I) : Polynomial R).coeff (z₁.deg + z₂.deg) =
      ((z₂.den : reesAlgebra I) : Polynomial R).coeff z₂.deg *
      ((z₁.num : reesAlgebra I) : Polynomial R).coeff z₁.deg := by
    have hcomm : z₁.deg + z₂.deg = z₂.deg + z₁.deg := add_comm _ _
    rw [hcomm]
    exact reesPiece_mul_coeff z₂.den z₁.num
  have hp₂ : ((p₂ : reesAlgebra I) : Polynomial R).coeff (z₁.deg + z₂.deg) =
      ((z₁.den : reesAlgebra I) : Polynomial R).coeff z₁.deg *
      ((z₂.num : reesAlgebra I) : Polynomial R).coeff z₂.deg :=
    reesPiece_mul_coeff z₁.den z₂.num
  have hq : ((q : reesAlgebra I) : Polynomial R).coeff (z₁.deg + z₂.deg) =
      ((z₁.den : reesAlgebra I) : Polynomial R).coeff z₁.deg *
      ((z₂.den : reesAlgebra I) : Polynomial R).coeff z₂.deg :=
    reesPiece_mul_coeff z₁.den z₂.den
  have hnum_R : ((z.num : reesAlgebra I) : Polynomial R).coeff z.deg =
      ((z₂.den : reesAlgebra I) : Polynomial R).coeff z₂.deg *
        ((z₁.num : reesAlgebra I) : Polynomial R).coeff z₁.deg +
      ((z₁.den : reesAlgebra I) : Polynomial R).coeff z₁.deg *
        ((z₂.num : reesAlgebra I) : Polynomial R).coeff z₂.deg := by
    change ((p₁ + p₂ : reesAlgebra I) : Polynomial R).coeff (z₁.deg + z₂.deg) = _
    rw [hcoe, Polynomial.coeff_add, hp₁, hp₂]
  have hden_R : ((z.den : reesAlgebra I) : Polynomial R).coeff z.deg =
      ((z₁.den : reesAlgebra I) : Polynomial R).coeff z₁.deg *
        ((z₂.den : reesAlgebra I) : Polynomial R).coeff z₂.deg := hq
  have hnum : (((z.num : reesAlgebra I) : Polynomial R).coeff z.deg : A) =
      (((z₂.den : reesAlgebra I) : Polynomial R).coeff z₂.deg : A) *
        (((z₁.num : reesAlgebra I) : Polynomial R).coeff z₁.deg : A) +
      (((z₁.den : reesAlgebra I) : Polynomial R).coeff z₁.deg : A) *
        (((z₂.num : reesAlgebra I) : Polynomial R).coeff z₂.deg : A) := by
    rw [hnum_R]; rfl
  have hden : (((z.den : reesAlgebra I) : Polynomial R).coeff z.deg : A) =
      (((z₁.den : reesAlgebra I) : Polynomial R).coeff z₁.deg : A) *
        (((z₂.den : reesAlgebra I) : Polynomial R).coeff z₂.deg : A) := by
    rw [hden_R]; rfl
  have hden_ne : (((z.den : reesAlgebra I) : Polynomial R).coeff z.deg : A) ≠ 0 :=
    coeff_den_ne_zero z
  apply mul_left_cancel₀ hden_ne
  rw [← h12, hnum, hden, h1, h2]
  ring

set_option maxHeartbeats 800000 in
lemma evalA_mul (s₁ s₂ : ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat)) :
    evalA (s₁ * s₂) = evalA s₁ * evalA s₂ := by
  obtain ⟨z₁, hz₁⟩ := HomogeneousLocalization.mk_surjective (s₁.1 ⟨eta, trivial⟩)
  obtain ⟨z₂, hz₂⟩ := HomogeneousLocalization.mk_surjective (s₂.1 ⟨eta, trivial⟩)
  let z : HomogeneousLocalization.NumDenSameDeg (reesPiece I)
      eta.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨z₁.deg + z₂.deg,
      ⟨(z₁.num : reesAlgebra I) * (z₂.num : reesAlgebra I),
        SetLike.mul_mem_graded z₁.num.2 z₂.num.2⟩,
      ⟨(z₁.den : reesAlgebra I) * (z₂.den : reesAlgebra I),
        SetLike.mul_mem_graded z₁.den.2 z₂.den.2⟩,
      eta.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem z₁.den_mem z₂.den_mem⟩
  have hmul : (s₁ * s₂).1 ⟨eta, trivial⟩ = HomogeneousLocalization.mk z := by
    have hm : (s₁ * s₂).1 ⟨eta, trivial⟩ = s₁.1 ⟨eta, trivial⟩ * s₂.1 ⟨eta, trivial⟩ := rfl
    rw [hm, ← hz₁, ← hz₂]
    apply HomogeneousLocalization.val_injective
    simp only [z, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk,
      Localization.mk_mul]
    rfl
  have h1 := evalA_spec s₁ z₁ hz₁.symm
  have h2 := evalA_spec s₂ z₂ hz₂.symm
  have h12 := evalA_spec (s₁ * s₂) z hmul
  have hnum_R : ((z.num : reesAlgebra I) : Polynomial R).coeff z.deg =
      ((z₁.num : reesAlgebra I) : Polynomial R).coeff z₁.deg *
        ((z₂.num : reesAlgebra I) : Polynomial R).coeff z₂.deg :=
    reesPiece_mul_coeff z₁.num z₂.num
  have hden_R : ((z.den : reesAlgebra I) : Polynomial R).coeff z.deg =
      ((z₁.den : reesAlgebra I) : Polynomial R).coeff z₁.deg *
        ((z₂.den : reesAlgebra I) : Polynomial R).coeff z₂.deg :=
    reesPiece_mul_coeff z₁.den z₂.den
  have hnum : (((z.num : reesAlgebra I) : Polynomial R).coeff z.deg : A) =
      (((z₁.num : reesAlgebra I) : Polynomial R).coeff z₁.deg : A) *
        (((z₂.num : reesAlgebra I) : Polynomial R).coeff z₂.deg : A) := by
    rw [hnum_R]; rfl
  have hden : (((z.den : reesAlgebra I) : Polynomial R).coeff z.deg : A) =
      (((z₁.den : reesAlgebra I) : Polynomial R).coeff z₁.deg : A) *
        (((z₂.den : reesAlgebra I) : Polynomial R).coeff z₂.deg : A) := by
    rw [hden_R]; rfl
  have hden_ne : (((z.den : reesAlgebra I) : Polynomial R).coeff z.deg : A) ≠ 0 :=
    coeff_den_ne_zero z
  apply mul_left_cancel₀ hden_ne
  rw [← h12, hnum, hden, h1, h2]
  ring

lemma evalA_zero : evalA 0 = 0 := by
  have h := evalA_add 0 0
  simp at h
  exact h

lemma evalA_blowupGlobalRingHom (r : R) : evalA (blowupGlobalRingHom I r) = (r : A) := by
  have h := evalA_spec (blowupGlobalRingHom I r)
    ⟨0, reesZeroRingEquiv I r, 1, Submonoid.one_mem _⟩
    (blowupGlobalRingHom_at_eta r)
  have hnum : ((((reesZeroRingEquiv I r : reesAlgebra I) : Polynomial R).coeff 0) : A) = (r : A) := by
    simp [reesZeroRingEquiv]
  have hden : ((((1 : reesPiece I 0) : reesAlgebra I) : Polynomial R).coeff 0 : A) = 1 := by
    change (((1 : Polynomial R).coeff 0) : A) = 1
    simp
  rw [hnum, hden, one_mul] at h
  exact h.symm

lemma evalA_secN (n : ℕ) : evalA (secN n) = xA * yA * wA n := by
  have h := evalA_spec (secN n) ⟨1, un n, xt, xt_mem_eta_primeCompl⟩ (secN_at_eta n)
  have hnum : ((((un n : reesAlgebra I) : Polynomial R).coeff 1) : A) = yA * (xA ^ 2 * wA n) := by
    simp [un, reesMonomial1, yR, x2wR]
  have hden : ((((xt : reesAlgebra I) : Polynomial R).coeff 1) : A) = xA := by
    simp [xt, reesMonomial1, xR]
  rw [hnum, hden] at h
  apply mul_left_cancel₀ xA_ne_zero
  rw [← h]
  ring

lemma evalA_sum {ι : Type*} (s : Finset ι) (f : ι → ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat)) :
    evalA (∑ i ∈ s, f i) = ∑ i ∈ s, evalA (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalA_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalA_add, ih]

lemma not_module_finite_blowup :
    ¬ @Module.Finite R _ _ _ (RingHom.toAlgebra (blowupGlobalRingHom I)).toModule := by
  letI : Algebra R ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat) :=
    RingHom.toAlgebra (blowupGlobalRingHom I)
  intro hfin
  obtain ⟨S, hS⟩ := hfin.fg_top
  let usedVars : Finset ℕ := S.biUnion (fun g => (evalA g).vars)
  let N : ℕ := usedVars.sup id + 1
  have hN_notMem : ∀ g ∈ S, N + 2 ∉ (evalA g).vars := by
    intro g hg hmem
    have hmemU : N + 2 ∈ usedVars := Finset.mem_biUnion.mpr ⟨g, hg, hmem⟩
    have hle : N + 2 ≤ usedVars.sup id := Finset.le_sup (f := id) hmemU
    omega
  have hmem : secN N ∈ Submodule.span R (S : Set ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat)) := by
    rw [hS]
    trivial
  rw [Submodule.mem_span_finset] at hmem
  rcases hmem with ⟨c, hc⟩
  have heval : evalA (secN N) = ∑ g ∈ S, (c g : A) * evalA g := by
    rw [← hc.2, evalA_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    change evalA (blowupGlobalRingHom I (c g) * g) = (c g : A) * evalA g
    rw [evalA_mul, evalA_blowupGlobalRingHom]
  rw [evalA_secN] at heval
  have hcoeff := congrArg (fun p : A => p.coeff (mN N)) heval
  rw [coeff_mN_xyw, MvPolynomial.coeff_sum] at hcoeff
  have hrhs : ∑ g ∈ S, ((c g : A) * evalA g).coeff (mN N) = 0 :=
    Finset.sum_eq_zero fun g hg => coeff_xyw_mul_eq_zero (c g) (evalA g) N (hN_notMem g hg)
  rw [hrhs] at hcoeff
  exact one_ne_zero hcoeff

end OMA.P_mo_491169

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491169.main) := by
  intro h
  exact OMA.P_mo_491169.not_module_finite_blowup (h.1 OMA.P_mo_491169.R OMA.P_mo_491169.I OMA.P_mo_491169.I_fg)
