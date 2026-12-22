-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2507_05732_R1

/-!
Complete proof of hypothesis `H1` of reduction `R1` for arxiv-2507.05732:
for every algebraically closed field `K`, every degree `d ≥ 2`, and every
`1 ≤ r < Nat.choose (d + 1) 1`, the largest finite projective zero locus of `r`
linearly independent homogeneous degree-`d` binary forms on `P^1` has
cardinality `d + 1 - r`, attained by `(d + 1 - r)` distinct linear factors
times all degree-`(r - 1)` binary monomials, and bounded above via
dehomogenization and a dimension count in `Polynomial.degreeLT`.
-/

namespace OMA.Proof_arxiv_2507_05732_R1_H1

private def p1Exp (d r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    OMA.S_arxiv_2507_05732.Exponents d 1 :=
  fun i => if i = 0 then ⟨d + 1 - r, by omega⟩ else ⟨r - 1, by omega⟩

private lemma p1Exp_allowed (d r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    OMA.S_arxiv_2507_05732.allowed (p1Exp d r hr1 hrd) := by
  refine ⟨?_, fun i hi0 hi1 => by omega⟩
  rw [Fin.sum_univ_two]
  dsimp [p1Exp]
  omega

private lemma p1Exp_predicted (d r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    OMA.S_arxiv_2507_05732.predicted (p1Exp d r hr1 hrd) = d + 1 - r := by
  unfold OMA.S_arxiv_2507_05732.predicted
  rw [Fin.sum_univ_one]
  dsimp [p1Exp]
  simp

private lemma p1Exp_rank (d r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    OMA.S_arxiv_2507_05732.rank (p1Exp d r hr1 hrd) = r - (1 - 1) := by
  classical
  unfold OMA.S_arxiv_2507_05732.rank
  let f : Fin (r - 1) → OMA.S_arxiv_2507_05732.Exponents d 1 :=
    fun j i => if i = 0 then ⟨d - j.val, by omega⟩ else ⟨j.val, by omega⟩
  have hf_inj : Function.Injective f := by
    intro j1 j2 h
    have h1 := congrArg (fun g => (g 1).val) h
    dsimp [f] at h1
    exact Fin.ext h1
  have hfilt : (Finset.univ : Finset (OMA.S_arxiv_2507_05732.Exponents d 1)).filter
      (fun b => OMA.S_arxiv_2507_05732.allowed b ∧
        OMA.S_arxiv_2507_05732.lexLt (p1Exp d r hr1 hrd) b) =
      Finset.univ.image f := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hb, ⟨i, hi, hlt⟩⟩
      have hsum : (b 0).val + (b 1).val = d := by
        simpa [Fin.sum_univ_two] using hb.1
      have hi0 : i = 0 := by
        fin_cases i
        · rfl
        · have h0 := hlt 0 (by decide)
          have hb0 : (b 0).val = d + 1 - r := by
            have := congrArg Fin.val h0
            dsimp [p1Exp] at this
            simpa using this.symm
          have hb1 : (b 1).val = r - 1 := by omega
          have hlt1 : r - 1 < (b 1).val := by
            change (p1Exp d r hr1 hrd 1).val < (b 1).val at hi
            dsimp [p1Exp] at hi
            exact hi
          omega
      subst hi0
      have hb0_gt : d + 1 - r < (b 0).val := by
        change (p1Exp d r hr1 hrd 0).val < (b 0).val at hi
        dsimp [p1Exp] at hi
        exact hi
      have hb1_lt : (b 1).val < r - 1 := by omega
      refine ⟨⟨(b 1).val, hb1_lt⟩, ?_⟩
      ext t
      fin_cases t
      · dsimp [f]
        omega
      · dsimp [f]
    · rintro ⟨j, rfl⟩
      refine ⟨⟨?_, fun i hi0 hi1 => by omega⟩, ⟨0, ?_, fun t ht => absurd ht (Fin.not_lt_zero t)⟩⟩
      · rw [Fin.sum_univ_two]
        dsimp [f]
        omega
      · change (p1Exp d r hr1 hrd 0).val < (f j 0).val
        dsimp [p1Exp, f]
        have hj : j.val < r - 1 := j.isLt
        omega
  rw [hfilt, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  omega

private lemma p1_attain (K : Type) [Field K] [IsAlgClosed K]
    (d r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    ∃ forms : Fin r → OMA.S_arxiv_2507_05732.Form K 1,
      OMA.S_arxiv_2507_05732.system d forms ∧
      (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard = d + 1 - r := by
  let k : ℕ := d + 1 - r
  let emb : ℕ ↪ K := Infinite.natEmbedding K
  let c : Fin k → K := fun j => emb j.val
  have hc_inj : Function.Injective c := fun j1 j2 h => Fin.ext (emb.injective h)
  let G : OMA.S_arxiv_2507_05732.Form K 1 :=
    ∏ j : Fin k, (MvPolynomial.X 1 - MvPolynomial.C (c j) * MvPolynomial.X 0)
  have hG_hom : G.IsHomogeneous k := by
    have hfac : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        (MvPolynomial.X 1 - MvPolynomial.C (c j) * MvPolynomial.X 0 :
          OMA.S_arxiv_2507_05732.Form K 1).IsHomogeneous 1 := by
      intro j _
      rw [← MvPolynomial.mem_homogeneousSubmodule]
      refine (MvPolynomial.homogeneousSubmodule (Fin 2) K 1).sub_mem ?_ ?_
      · rw [MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_X K 1
      · rw [MvPolynomial.mem_homogeneousSubmodule]
        exact (MvPolynomial.isHomogeneous_X K 0).C_mul (c j)
    have hprod := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun j : Fin k => (MvPolynomial.X 1 - MvPolynomial.C (c j) * MvPolynomial.X 0 :
        OMA.S_arxiv_2507_05732.Form K 1))
      (fun _ => 1) hfac
    simpa [G, k] using hprod
  have hG_eval01 : MvPolynomial.eval (![0, 1] : Fin 2 → K) G = 1 := by
    simp [G, map_prod]
  have hG_ne : G ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hG_eval01
    exact zero_ne_one hG_eval01
  let forms : Fin r → OMA.S_arxiv_2507_05732.Form K 1 :=
    fun i => G * (MvPolynomial.X 0) ^ i.val * (MvPolynomial.X 1) ^ (r - 1 - i.val)
  have hhom : ∀ i : Fin r, (forms i).IsHomogeneous d := by
    intro i
    have h1 : ((MvPolynomial.X 0 : OMA.S_arxiv_2507_05732.Form K 1) ^ i.val).IsHomogeneous i.val := by
      simpa using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow i.val
    have h2 : ((MvPolynomial.X 1 : OMA.S_arxiv_2507_05732.Form K 1) ^ (r - 1 - i.val)).IsHomogeneous
        (r - 1 - i.val) := by
      simpa using (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).pow (r - 1 - i.val)
    have hmul := (hG_hom.mul h1).mul h2
    have hdeg : k + i.val + (r - 1 - i.val) = d := by
      have hi : i.val < r := i.isLt
      dsimp [k]
      omega
    rwa [hdeg] at hmul
  have hli : LinearIndependent K forms := by
    rw [Fintype.linearIndependent_iff]
    intro α hα i0
    have hfact : (∑ i : Fin r, α i • forms i) =
        G * ∑ i : Fin r, MvPolynomial.C (α i) *
          ((MvPolynomial.X 0) ^ i.val * (MvPolynomial.X 1) ^ (r - 1 - i.val)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [forms]
      rw [MvPolynomial.smul_eq_C_mul]
      ring
    rw [hfact] at hα
    have hsum0 : (∑ i : Fin r, MvPolynomial.C (α i) *
        ((MvPolynomial.X 0 : OMA.S_arxiv_2507_05732.Form K 1) ^ i.val *
          (MvPolynomial.X 1) ^ (r - 1 - i.val))) = 0 :=
      (mul_eq_zero.mp hα).resolve_left hG_ne
    have hmon : ∀ (a b : ℕ),
        (MvPolynomial.X 0 : OMA.S_arxiv_2507_05732.Form K 1) ^ a * (MvPolynomial.X 1) ^ b =
          MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) (1 : K) := by
      intro a b
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, mul_one]
    have hcoeff := congrArg
      (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) i0.val + Finsupp.single 1 (r - 1 - i0.val)))
      hsum0
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single i0] at hcoeff
    · rw [hmon, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_pos rfl, mul_one] at hcoeff
      exact hcoeff
    · intro i _ hi
      rw [hmon, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_neg, mul_zero]
      intro heq
      have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
      simp at h0
      exact hi (Fin.ext h0)
    · intro h
      exact absurd (Finset.mem_univ i0) h
  let pts : Fin k → (Fin 2 → K) := fun j => ![1, c j]
  have hpts_inj : Function.Injective pts := by
    intro j1 j2 h
    have h1 := congrArg (fun x => x 1) h
    exact hc_inj (by simpa [pts] using h1)
  have hlocus : OMA.S_arxiv_2507_05732.finiteLocus forms = Set.range pts := by
    ext x
    simp only [OMA.S_arxiv_2507_05732.finiteLocus, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨⟨idx, hidx1, hidx0⟩, hzero⟩
      fin_cases idx
      · have hx_eq : x = ![1, x 1] := by
          ext t
          fin_cases t
          · simpa using hidx1
          · rfl
        let ilast : Fin r := ⟨r - 1, by omega⟩
        have hzl := hzero ilast
        rw [hx_eq] at hzl
        have hsub0 : r - 1 - ilast.val = 0 := by dsimp [ilast]; omega
        dsimp [forms] at hzl
        rw [hsub0] at hzl
        simp only [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
          one_pow, pow_zero, mul_one] at hzl
        have hGval : MvPolynomial.eval (![1, x 1] : Fin 2 → K) G = ∏ j : Fin k, (x 1 - c j) := by
          simp [G, map_prod]
        rw [hGval] at hzl
        obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hzl
        refine ⟨j, ?_⟩
        rw [hx_eq]
        have hx1 : x 1 = c j := sub_eq_zero.mp hj
        ext t
        fin_cases t <;> simp [pts, hx1]
      · have hx0 : x 0 = 0 := hidx0 0 (by decide)
        have hx_eq : x = ![0, 1] := by
          ext t
          fin_cases t
          · simpa using hx0
          · simpa using hidx1
        let i0 : Fin r := ⟨0, by omega⟩
        have hz0 := hzero i0
        rw [hx_eq] at hz0
        dsimp [forms, i0] at hz0
        simp only [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, pow_zero, one_pow, mul_one, hG_eval01] at hz0
        exact absurd hz0 one_ne_zero
    · rintro ⟨j, rfl⟩
      refine ⟨⟨0, by simp [pts], fun t ht => absurd ht (Fin.not_lt_zero t)⟩, fun i => ?_⟩
      have hG0 : MvPolynomial.eval (pts j) G = 0 := by
        have hGval : MvPolynomial.eval (pts j) G = ∏ t : Fin k, (c j - c t) := by
          simp [G, pts, map_prod]
        rw [hGval]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (c j))
      dsimp [forms]
      simp [map_mul, hG0]
  refine ⟨forms, ⟨hhom, hli, ?_⟩, ?_⟩
  · rw [hlocus]
    exact Set.finite_range pts
  · rw [hlocus, Set.ncard_range_of_injective hpts_inj, Nat.card_fin]

private noncomputable def dehom (K : Type) [Field K] :
    OMA.S_arxiv_2507_05732.Form K 1 →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![1, Polynomial.X]

private lemma dehom_eval (K : Type) [Field K] (P : OMA.S_arxiv_2507_05732.Form K 1) (t : K) :
    Polynomial.eval t (dehom K P) = MvPolynomial.eval (![1, t] : Fin 2 → K) P := by
  have hcomp : (Polynomial.aeval t).comp (dehom K) = MvPolynomial.aeval (![1, t] : Fin 2 → K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [dehom]
  have hP := AlgHom.congr_fun hcomp P
  simpa [Polynomial.aeval_def, MvPolynomial.aeval_def] using hP

private lemma dehom_monomial (K : Type) [Field K] (s : Fin 2 →₀ ℕ) (a : K) :
    dehom K (MvPolynomial.monomial s a) = Polynomial.monomial (s 1) a := by
  rw [dehom, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp [Polynomial.C_mul_X_pow_eq_monomial]

private lemma weight_one_fin2 (s : Fin 2 →₀ ℕ) :
    (Finsupp.weight (1 : Fin 2 → ℕ)) s = s 0 + s 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
  simp

private lemma dehom_coeff_of_hom_gt (K : Type) [Field K] (d : ℕ)
    (P : OMA.S_arxiv_2507_05732.Form K 1) (hP : P.IsHomogeneous d) (j : ℕ) (hj : d < j) :
    (dehom K P).coeff j = 0 := by
  conv_lhs => rw [P.as_sum, map_sum]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [dehom_monomial, Polynomial.coeff_monomial, if_neg]
  have hsum : s 0 + s 1 = d := by
    have hw := hP (MvPolynomial.mem_support_iff.mp hs)
    rwa [weight_one_fin2] at hw
  omega

private lemma dehom_coeff_of_hom_le (K : Type) [Field K] (d : ℕ)
    (P : OMA.S_arxiv_2507_05732.Form K 1) (hP : P.IsHomogeneous d) (j : ℕ) (hj : j ≤ d) :
    (dehom K P).coeff j = P.coeff (Finsupp.single 0 (d - j) + Finsupp.single 1 j) := by
  let s0 : Fin 2 →₀ ℕ := Finsupp.single 0 (d - j) + Finsupp.single 1 j
  conv_lhs => rw [P.as_sum, map_sum]
  rw [Polynomial.finsetSum_coeff]
  by_cases hs0 : s0 ∈ P.support
  · rw [Finset.sum_eq_single s0]
    · rw [dehom_monomial, Polynomial.coeff_monomial, if_pos]
      simp [s0]
    · intro s hs hne
      rw [dehom_monomial, Polynomial.coeff_monomial, if_neg]
      intro hs1
      apply hne
      have hsum : s 0 + s 1 = d := by
        have hw := hP (MvPolynomial.mem_support_iff.mp hs)
        rwa [weight_one_fin2] at hw
      ext t
      fin_cases t
      · simp [s0]
        omega
      · simp [s0, hs1]
    · intro h
      exact absurd hs0 h
  · have hp0 : P.coeff s0 = 0 := by
      by_contra hne
      exact hs0 (MvPolynomial.mem_support_iff.mpr hne)
    rw [hp0]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [dehom_monomial, Polynomial.coeff_monomial, if_neg]
    intro hs1
    apply hs0
    have hsum : s 0 + s 1 = d := by
      have hw := hP (MvPolynomial.mem_support_iff.mp hs)
      rwa [weight_one_fin2] at hw
    have hseq : s0 = s := by
      ext t
      fin_cases t
      · simp [s0]
        omega
      · simp [s0, hs1]
    rwa [hseq]

private lemma dehom_eq_zero_of_hom (K : Type) [Field K] (d : ℕ)
    (P : OMA.S_arxiv_2507_05732.Form K 1) (hP : P.IsHomogeneous d) (h0 : dehom K P = 0) :
    P = 0 := by
  ext s
  rw [MvPolynomial.coeff_zero]
  by_cases hs : s 0 + s 1 = d
  · have hle : s 1 ≤ d := by omega
    have hseq : s = Finsupp.single 0 (d - s 1) + Finsupp.single 1 (s 1) := by
      ext t
      fin_cases t
      · simp
        omega
      · simp
    rw [hseq, ← dehom_coeff_of_hom_le K d P hP (s 1) hle, h0, Polynomial.coeff_zero]
  · by_contra hne
    have hw := hP hne
    rw [weight_one_fin2] at hw
    exact hs hw

private lemma eval_zero_one_eq_coeff_dehom (K : Type) [Field K] (d : ℕ)
    (P : OMA.S_arxiv_2507_05732.Form K 1) (hP : P.IsHomogeneous d) :
    MvPolynomial.eval (![0, 1] : Fin 2 → K) P = (dehom K P).coeff d := by
  rw [dehom_coeff_of_hom_le K d P hP d (le_refl d)]
  let s0 : Fin 2 →₀ ℕ := Finsupp.single 0 (d - d) + Finsupp.single 1 d
  conv_lhs => rw [P.as_sum, map_sum]
  by_cases hs0 : s0 ∈ P.support
  · rw [Finset.sum_eq_single s0]
    · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp [s0]
    · intro s hs hne
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      have hsum : s 0 + s 1 = d := by
        have hw := hP (MvPolynomial.mem_support_iff.mp hs)
        rwa [weight_one_fin2] at hw
      have hs0_ne : s 0 ≠ 0 := by
        intro h0
        apply hne
        ext t
        fin_cases t
        · simp [s0, h0]
        · simp [s0]
          omega
      simp [zero_pow hs0_ne]
    · intro h
      exact absurd hs0 h
  · have hp0 : P.coeff s0 = 0 := by
      by_contra hne
      exact hs0 (MvPolynomial.mem_support_iff.mpr hne)
    rw [hp0]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    have hsum : s 0 + s 1 = d := by
      have hw := hP (MvPolynomial.mem_support_iff.mp hs)
      rwa [weight_one_fin2] at hw
    have hs0_ne : s 0 ≠ 0 := by
      intro h0
      apply hs0
      have hseq : s0 = s := by
        ext t
        fin_cases t
        · simp [s0, h0]
        · simp [s0]
          omega
      rwa [hseq]
    simp [zero_pow hs0_ne]

private lemma p1_upper (K : Type) [Field K]
    (d r : ℕ) (hd : 2 ≤ d) (hr1 : 1 ≤ r)
    (forms : Fin r → OMA.S_arxiv_2507_05732.Form K 1)
    (hsys : OMA.S_arxiv_2507_05732.system d forms) :
    (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard ≤ d + 1 - r := by
  classical
  rcases hsys with ⟨hhom, hli, hfin⟩
  let F : Finset (Fin 2 → K) := hfin.toFinset
  let F1 : Finset (Fin 2 → K) := F.filter (fun x => x 0 = 1)
  let F0 : Finset (Fin 2 → K) := F.filter (fun x => ¬ x 0 = 1)
  let S : Finset K := F1.image (fun x => x 1)
  let k0 : ℕ := S.card
  let δ : ℕ := if (![0, 1] : Fin 2 → K) ∈ OMA.S_arxiv_2507_05732.finiteLocus forms then 1 else 0
  have hF1_inj : Set.InjOn (fun x : Fin 2 → K => x 1) (F1 : Set (Fin 2 → K)) := by
    intro x hx y hy hxy
    have hx0 : x 0 = 1 := (Finset.mem_filter.mp hx).2
    have hy0 : y 0 = 1 := (Finset.mem_filter.mp hy).2
    ext t
    fin_cases t
    · exact hx0.trans hy0.symm
    · exact hxy
  have hF1_card : F1.card = k0 := by
    dsimp [k0, S]
    exact (Finset.card_image_of_injOn hF1_inj).symm
  have hF0_card : F0.card = δ := by
    by_cases hinf : (![0, 1] : Fin 2 → K) ∈ OMA.S_arxiv_2507_05732.finiteLocus forms
    · have hF0_eq : F0 = {![0, 1]} := by
        ext x
        simp only [F0, F, Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hx0_ne⟩
          rcases hx.1 with ⟨idx, hidx1, hidx0⟩
          fin_cases idx
          · exact absurd hidx1 hx0_ne
          · ext t
            fin_cases t
            · simpa using hidx0 0 (by decide)
            · simpa using hidx1
        · rintro rfl
          exact ⟨hinf, by simp⟩
      rw [hF0_eq, Finset.card_singleton]
      simp [δ, hinf]
    · have hF0_eq : F0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxm := Finset.mem_filter.mp hx
        have hloc : x ∈ OMA.S_arxiv_2507_05732.finiteLocus forms := hfin.mem_toFinset.mp hxm.1
        rcases hloc.1 with ⟨idx, hidx1, hidx0⟩
        fin_cases idx
        · exact hxm.2 hidx1
        · have hxeq : x = ![0, 1] := by
            ext t
            fin_cases t
            · simpa using hidx0 0 (by decide)
            · simpa using hidx1
          rw [hxeq] at hloc
          exact hinf hloc
      rw [hF0_eq, Finset.card_empty]
      simp [δ, hinf]
  have hncard : (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard = k0 + δ := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    change F.card = k0 + δ
    have hdisj : Disjoint F1 F0 := Finset.disjoint_filter.mpr fun _ _ h1 h0 => h0 h1
    have hunion : F1 ∪ F0 = F := by
      ext x
      simp only [F1, F0, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hF1_card, hF0_card]
  let Q : Polynomial K := ∏ c ∈ S, (Polynomial.X - Polynomial.C c)
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic S _ (fun c _ => Polynomial.monic_X_sub_C c)
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hQ_deg : Q.natDegree = k0 := by
    rw [Polynomial.natDegree_prod_of_monic S _ (fun c _ => Polynomial.monic_X_sub_C c)]
    simp [k0]
  have hQ_dvd : ∀ i : Fin r, Q ∣ dehom K (forms i) := by
    intro i
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr hab))
    · intro c hc
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, dehom_eval]
      rcases Finset.mem_image.mp hc with ⟨x, hxF1, rfl⟩
      have hxm := Finset.mem_filter.mp hxF1
      have hloc : x ∈ OMA.S_arxiv_2507_05732.finiteLocus forms := hfin.mem_toFinset.mp hxm.1
      have hxeq : (![1, x 1] : Fin 2 → K) = x := by
        ext t
        fin_cases t
        · simpa using hxm.2.symm
        · rfl
      rw [hxeq]
      exact hloc.2 i
  choose g hg using hQ_dvd
  have hdehom_coeff_zero : ∀ (i : Fin r) (j : ℕ), d + 1 - δ ≤ j →
      (dehom K (forms i)).coeff j = 0 := by
    intro i j hj
    by_cases hinf : (![0, 1] : Fin 2 → K) ∈ OMA.S_arxiv_2507_05732.finiteLocus forms
    · have hδ : δ = 1 := if_pos hinf
      have hdj : d ≤ j := by omega
      rcases lt_or_eq_of_le hdj with hlt | rfl
      · exact dehom_coeff_of_hom_gt K d (forms i) (hhom i) j hlt
      · rw [← eval_zero_one_eq_coeff_dehom K d (forms i) (hhom i)]
        exact hinf.2 i
    · have hδ : δ = 0 := if_neg hinf
      exact dehom_coeff_of_hom_gt K d (forms i) (hhom i) j (by omega)
  have hdehom_lt : ∀ i : Fin r, dehom K (forms i) ≠ 0 →
      (dehom K (forms i)).natDegree < d + 1 - δ := by
    intro i hne
    by_contra hge
    push Not at hge
    have hlc : (dehom K (forms i)).leadingCoeff = 0 := hdehom_coeff_zero i _ hge
    exact hne (Polynomial.leadingCoeff_eq_zero.mp hlc)
  have hkδ_le : k0 + δ ≤ d := by
    let i0 : Fin r := ⟨0, by omega⟩
    have hf0 : forms i0 ≠ 0 := hli.ne_zero i0
    have hd0 : dehom K (forms i0) ≠ 0 := fun h =>
      hf0 (dehom_eq_zero_of_hom K d (forms i0) (hhom i0) h)
    have hg0 : g i0 ≠ 0 := by
      intro h0
      have hgi0 := hg i0
      rw [h0, mul_zero] at hgi0
      exact hd0 hgi0
    have hdeg_mul : (dehom K (forms i0)).natDegree = k0 + (g i0).natDegree := by
      rw [hg i0, Polynomial.natDegree_mul hQ_ne hg0, hQ_deg]
    have hlt := hdehom_lt i0 hd0
    have hδ_le : δ ≤ 1 := by dsimp [δ]; split_ifs <;> omega
    omega
  let m0 : ℕ := d + 1 - δ - k0
  have hg_mem : ∀ i : Fin r, g i ∈ Polynomial.degreeLT K m0 := by
    intro i
    rw [Polynomial.mem_degreeLT]
    by_cases hgi : g i = 0
    · rw [hgi, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe m0
    · have hd_ne : dehom K (forms i) ≠ 0 := by
        rw [hg i]
        exact mul_ne_zero hQ_ne hgi
      have hdeg_mul : (dehom K (forms i)).natDegree = k0 + (g i).natDegree := by
        rw [hg i, Polynomial.natDegree_mul hQ_ne hgi, hQ_deg]
      have hlt := hdehom_lt i hd_ne
      rw [Polynomial.degree_eq_natDegree hgi]
      exact WithBot.coe_lt_coe.mpr (by dsimp [m0]; omega)
  let gSub : Fin r → Polynomial.degreeLT K m0 := fun i => ⟨g i, hg_mem i⟩
  have hgSub_li : LinearIndependent K gSub := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hsum_poly : (∑ i : Fin r, α i • g i) = 0 := by
      have hval := congrArg Subtype.val hα
      simpa [gSub] using hval
    have hmul0 : Q * (∑ i : Fin r, α i • g i) = 0 := by
      rw [hsum_poly, mul_zero]
    have hdehom0 : dehom K (∑ i : Fin r, α i • forms i) = 0 := by
      rw [map_sum]
      calc (∑ i : Fin r, dehom K (α i • forms i))
          = ∑ i : Fin r, α i • dehom K (forms i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              exact map_smul (dehom K) (α i) (forms i)
        _ = ∑ i : Fin r, α i • (Q * g i) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hg i]
        _ = Q * (∑ i : Fin r, α i • g i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              exact (mul_smul_comm (α i) Q (g i)).symm
        _ = 0 := hmul0
    have hcomb_hom : (∑ i : Fin r, α i • forms i).IsHomogeneous d := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
      rw [← MvPolynomial.mem_homogeneousSubmodule]
      exact (MvPolynomial.homogeneousSubmodule (Fin 2) K d).smul_mem (α i)
        ((MvPolynomial.mem_homogeneousSubmodule d (forms i)).mpr (hhom i))
    have hcomb0 : (∑ i : Fin r, α i • forms i) = 0 :=
      dehom_eq_zero_of_hom K d _ hcomb_hom hdehom0
    exact Fintype.linearIndependent_iff.mp hli α hcomb0
  have hcard_le : r ≤ m0 := by
    have h1 := hgSub_li.fintype_card_le_finrank
    rw [Fintype.card_fin, (Polynomial.degreeLTEquiv K m0).finrank_eq, Module.finrank_fin_fun] at h1
    exact h1
  rw [hncard]
  dsimp [m0] at hcard_le
  omega

end OMA.Proof_arxiv_2507_05732_R1_H1

theorem OMA.solution : OMA.R_arxiv_2507_05732_R1.H1 := by
  intro K _ _ d r hd hr1 hrlt
  have hch : Nat.choose (d + 1) 1 = d + 1 := Nat.choose_one_right (d + 1)
  have hrd : r ≤ d := by omega
  refine ⟨OMA.Proof_arxiv_2507_05732_R1_H1.p1Exp d r hr1 hrd,
    OMA.Proof_arxiv_2507_05732_R1_H1.p1Exp_allowed d r hr1 hrd,
    OMA.Proof_arxiv_2507_05732_R1_H1.p1Exp_rank d r hr1 hrd, ?_, ?_⟩
  · rw [OMA.Proof_arxiv_2507_05732_R1_H1.p1Exp_predicted]
    exact OMA.Proof_arxiv_2507_05732_R1_H1.p1_attain K d r hr1 hrd
  · intro forms hsys
    rw [OMA.Proof_arxiv_2507_05732_R1_H1.p1Exp_predicted]
    exact OMA.Proof_arxiv_2507_05732_R1_H1.p1_upper K d r hd hr1 forms hsys
