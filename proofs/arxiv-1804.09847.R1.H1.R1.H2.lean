import OMAReductions.R_arxiv_1804_09847_R1_H1_R1

open scoped Classical

namespace OMA.H2Proof

open OMA.S_arxiv_1804_09847 Polynomial

lemma mem_monicOfDegree_iff {K : Type} [Field K] [Fintype K] (d : ℕ) (f : K[X]) :
    f ∈ monicOfDegree K d ↔ f.Monic ∧ f.natDegree = d := by
  constructor
  · intro hf
    unfold monicOfDegree at hf
    rw [Finset.mem_image] at hf
    rcases hf with ⟨c, _, rfl⟩
    rcases eq_or_ne d 0 with rfl | hd
    · simp [monic_one]
    · have hdeg : (∑ i : Fin d, C (c i) * X ^ (i : ℕ)).natDegree < d := by
        refine (natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨Nat.pos_of_ne_zero hd, fun i _ => ?_⟩
        calc (C (c i) * X ^ (i : ℕ)).natDegree
            ≤ (C (c i)).natDegree + (X ^ (i : ℕ)).natDegree := natDegree_mul_le
          _ ≤ 0 + (i : ℕ) := by simp [natDegree_C]
          _ < d := by omega
      have hlt : (∑ i : Fin d, C (c i) * X ^ (i : ℕ)).degree < (X ^ d : K[X]).degree := by
        rw [degree_X_pow]
        rcases eq_or_ne (∑ i : Fin d, C (c i) * X ^ (i : ℕ)) 0 with h0 | h0
        · simp [h0]
        · rw [degree_eq_natDegree h0]
          exact_mod_cast hdeg
      refine ⟨(monic_X_pow d).add_of_left hlt, ?_⟩
      rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  · rintro ⟨hm, hdeg⟩
    exact OMA.R_arxiv_1804_09847_R1.mem_monicOfDegree hm hdeg

lemma dvd_X_pow_card_pow_sub_X_iff {K : Type} [Field K] [Fintype K]
    {P : K[X]} (hP : Irreducible P) (m : ℕ) :
    P ∣ X ^ (Fintype.card K ^ m) - X ↔ P.natDegree ∣ m := by
  have : Fact (Irreducible P) := ⟨hP⟩
  let L := AdjoinRoot P
  have : Module.Finite K L := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have : Finite L := Module.finite_of_finite K
  rw [← AdjoinRoot.mk_eq_zero (f := P), ← AdjoinRoot.aeval_eq]
  simp only [map_sub, map_pow, aeval_X, sub_eq_zero]
  have hL : ∀ x : L, (FiniteField.frobeniusAlgHom K L ^ m) x = x ^ (Fintype.card K ^ m) := by
    intro x
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  have hiff : (AdjoinRoot.root P) ^ (Fintype.card K ^ m) = AdjoinRoot.root P ↔
      FiniteField.frobeniusAlgHom K L ^ m = 1 := by
    constructor
    · intro h
      apply AdjoinRoot.algHom_ext
      rw [hL, h, AlgHom.one_apply]
    · intro h
      have h1 := DFunLike.congr_fun h (AdjoinRoot.root P)
      rwa [hL, AlgHom.one_apply] at h1
  rw [hiff, ← orderOf_dvd_iff_pow_eq_one, FiniteField.orderOf_frobeniusAlgHom,
    (AdjoinRoot.powerBasis hP.ne_zero).finrank, AdjoinRoot.powerBasis_dim]

lemma squarefree_X_pow_card_pow_sub_X {K : Type} [Field K] [Fintype K]
    {m : ℕ} (hm : 0 < m) :
    (X ^ (Fintype.card K ^ m) - X : K[X]).Monic ∧
    (X ^ (Fintype.card K ^ m) - X : K[X]).natDegree = Fintype.card K ^ m ∧
    Squarefree (X ^ (Fintype.card K ^ m) - X : K[X]) := by
  set q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hqm : 1 < q ^ m := one_lt_pow₀ hq hm.ne'
  have hlt : (X : K[X]).degree < (X ^ (q ^ m) : K[X]).degree := by
    rw [degree_X, degree_X_pow]
    exact_mod_cast hqm
  have hltNeg : (-X : K[X]).degree < (X ^ (q ^ m) : K[X]).degree := by
    rwa [degree_neg]
  have hmonic : (X ^ (q ^ m) - X : K[X]).Monic := by
    rw [sub_eq_add_neg]
    exact (monic_X_pow (q ^ m)).add_of_left hltNeg
  have hdeg : (X ^ (q ^ m) - X : K[X]).natDegree = q ^ m := by
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt hltNeg, natDegree_X_pow]
  have hderiv : derivative (X ^ (q ^ m) - X : K[X]) = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X]
    have hq0 : ((q ^ m : ℕ) : K) = 0 := by
      rw [Nat.cast_pow, FiniteField.cast_card_eq_zero, zero_pow hm.ne']
    simp [hq0]
  have hsep : Separable (X ^ (q ^ m) - X : K[X]) := by
    refine ⟨0, -1, ?_⟩
    rw [hderiv]
    ring
  exact ⟨hmonic, hdeg, hsep.squarefree⟩

lemma sum_divisors_mul_card_irreducible {K : Type} [Field K] [Fintype K]
    {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, d * ((monicOfDegree K d).filter Irreducible).card = Fintype.card K ^ m := by
  set q := Fintype.card K
  set F : K[X] := X ^ (q ^ m) - X
  obtain ⟨hmonic, hdeg, hsq⟩ := squarefree_X_pow_card_pow_sub_X (K := K) hm
  have hF0 : F ≠ 0 := hmonic.ne_zero
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors F).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hF0).1 hsq
  have hprod : (UniqueFactorizationMonoid.normalizedFactors F).prod = F := by
    have h := Polynomial.leadingCoeff_mul_prod_normalizedFactors F
    rwa [hmonic.leadingCoeff, map_one, one_mul] at h
  have hmem_iff : ∀ P : K[X], P ∈ (UniqueFactorizationMonoid.normalizedFactors F).toFinset ↔
      P ∈ m.divisors.biUnion (fun d => (monicOfDegree K d).filter Irreducible) := by
    intro P
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hF0, Finset.mem_biUnion]
    constructor
    · rintro ⟨hPirr, hPmonic, hPdvd⟩
      refine ⟨P.natDegree,
        Nat.mem_divisors.2 ⟨(dvd_X_pow_card_pow_sub_X_iff hPirr m).1 hPdvd, hm.ne'⟩, ?_⟩
      rw [Finset.mem_filter, mem_monicOfDegree_iff]
      exact ⟨⟨hPmonic, rfl⟩, hPirr⟩
    · rintro ⟨d, hd, hP⟩
      rw [Finset.mem_filter, mem_monicOfDegree_iff] at hP
      rcases hP with ⟨⟨hPmonic, hPdeg⟩, hPirr⟩
      refine ⟨hPirr, hPmonic, (dvd_X_pow_card_pow_sub_X_iff hPirr m).2 ?_⟩
      rw [hPdeg]
      exact (Nat.mem_divisors.1 hd).1
  have hfinset : (UniqueFactorizationMonoid.normalizedFactors F).toFinset =
      m.divisors.biUnion (fun d => (monicOfDegree K d).filter Irreducible) :=
    Finset.ext hmem_iff
  have hdisj : Set.PairwiseDisjoint (m.divisors : Set ℕ)
      (fun d => (monicOfDegree K d).filter Irreducible) := by
    intro d _ d' _ hne
    change Disjoint ((monicOfDegree K d).filter Irreducible)
      ((monicOfDegree K d').filter Irreducible)
    rw [Finset.disjoint_left]
    intro P hP hP'
    rw [Finset.mem_filter, mem_monicOfDegree_iff] at hP hP'
    exact hne (hP.1.2.symm.trans hP'.1.2)
  have h0_not_mem : (0 : K[X]) ∉ UniqueFactorizationMonoid.normalizedFactors F :=
    UniqueFactorizationMonoid.zero_notMem_normalizedFactors F
  calc ∑ d ∈ m.divisors, d * ((monicOfDegree K d).filter Irreducible).card
      = ∑ d ∈ m.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible, P.natDegree := by
        refine Finset.sum_congr rfl fun d _ => ?_
        calc d * ((monicOfDegree K d).filter Irreducible).card
            = ∑ _P ∈ (monicOfDegree K d).filter Irreducible, d := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ P ∈ (monicOfDegree K d).filter Irreducible, P.natDegree := by
              refine Finset.sum_congr rfl fun P hP => ?_
              rw [Finset.mem_filter, mem_monicOfDegree_iff] at hP
              exact hP.1.2.symm
    _ = ∑ P ∈ m.divisors.biUnion (fun d => (monicOfDegree K d).filter Irreducible), P.natDegree :=
        (Finset.sum_biUnion hdisj).symm
    _ = ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors F).toFinset, P.natDegree := by
        rw [hfinset]
    _ = ((UniqueFactorizationMonoid.normalizedFactors F).map natDegree).sum := by
        change (((UniqueFactorizationMonoid.normalizedFactors F).toFinset.val).map natDegree).sum = _
        rw [Multiset.toFinset_val, hnodup.dedup]
    _ = (UniqueFactorizationMonoid.normalizedFactors F).prod.natDegree :=
        (natDegree_multiset_prod _ h0_not_mem).symm
    _ = F.natDegree := by rw [hprod]
    _ = q ^ m := hdeg

lemma neg_log_one_sub_bounds (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (N : ℕ) :
    0 ≤ -Real.log (1 - x) - ∑ k ∈ Finset.Icc 1 N, x ^ k / k ∧
    -Real.log (1 - x) - ∑ k ∈ Finset.Icc 1 N, x ^ k / k ≤ x ^ (N + 1) / ((N + 1 : ℝ) * (1 - x)) := by
  let S : ℝ → ℝ := fun t => ∑ k ∈ Finset.range N, t ^ (k + 1) / (k + 1 : ℝ)
  have hS_eq : ∀ t : ℝ, ∑ k ∈ Finset.Icc 1 N, t ^ k / k = S t := by
    intro t
    rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from rfl, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [add_comm]
  rw [hS_eq]
  let g1 : ℝ → ℝ := fun t => -Real.log (1 - t) - S t
  let g2 : ℝ → ℝ := fun t => t ^ (N + 1) / ((N + 1 : ℝ) * (1 - x)) - g1 t
  have hg1_deriv : ∀ t : ℝ, t < 1 → HasDerivAt g1 (t ^ N / (1 - t)) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := sub_ne_zero.2 ht.ne'
    have hlog : HasDerivAt (fun s => -Real.log (1 - s)) (1 - t)⁻¹ t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 := ((Real.hasDerivAt_log ht1).comp t h1).neg
      have hderiv_eq : -((1 - t)⁻¹ * (-1)) = (1 - t)⁻¹ := by ring
      rw [hderiv_eq] at h2
      exact h2
    have hS : HasDerivAt S (∑ k ∈ Finset.range N, t ^ k) t := by
      have hterm : ∀ k : ℕ,
          HasDerivAt (fun s : ℝ => s ^ (k + 1) / (k + 1 : ℝ)) (t ^ k) t := by
        intro k
        have hk : (k + 1 : ℝ) ≠ 0 := by positivity
        have hd := (hasDerivAt_pow (k + 1) t).div_const (k + 1 : ℝ)
        have heq : (↑(k + 1) : ℝ) * t ^ (k + 1 - 1) / (k + 1 : ℝ) = t ^ k := by
          push_cast
          field_simp [hk]
        rwa [heq] at hd
      suffices ∀ n : ℕ, HasDerivAt (fun s => ∑ k ∈ Finset.range n, s ^ (k + 1) / (k + 1 : ℝ))
          (∑ k ∈ Finset.range n, t ^ k) t from this N
      intro n
      induction n with
      | zero => simp [hasDerivAt_const]
      | succ n ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (hterm n)
    have hsub := hlog.sub hS
    have hgeom : (1 - t) * ∑ k ∈ Finset.range N, t ^ k = 1 - t ^ N := by
      have hg := mul_geom_sum t N
      linarith
    have heq : (1 - t)⁻¹ - ∑ k ∈ Finset.range N, t ^ k = t ^ N / (1 - t) := by
      field_simp [ht1]
      linarith [hgeom]
    rwa [heq] at hsub
  have hg1_cont : ContinuousOn g1 (Set.Icc 0 x) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.neg (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) ?_)
      intro t ht
      exact ne_of_gt (by linarith [ht.2, hx1])
    · exact Continuous.continuousOn (by continuity)
  have hg2_cont : ContinuousOn g2 (Set.Icc 0 x) :=
    (Continuous.continuousOn (by continuity)).sub hg1_cont
  have hint : interior (Set.Icc 0 x) = Set.Ioo 0 x := interior_Icc
  have hg1_mono : MonotoneOn g1 (Set.Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t ^ N / (1 - t))
      (convex_Icc 0 x) hg1_cont ?_ ?_
    · intro t ht
      rw [hint] at ht
      exact (hg1_deriv t (ht.2.trans hx1)).hasDerivWithinAt
    · intro t ht
      rw [hint] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : 0 < 1 - t := sub_pos.2 (ht.2.trans hx1)
      positivity
  have hg2_mono : MonotoneOn g2 (Set.Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t ^ N / (1 - x) - t ^ N / (1 - t))
      (convex_Icc 0 x) hg2_cont ?_ ?_
    · intro t ht
      rw [hint] at ht
      have hpow : HasDerivAt (fun s : ℝ => s ^ (N + 1) / ((N + 1 : ℝ) * (1 - x)))
          (t ^ N / (1 - x)) t := by
        have hN : (N + 1 : ℝ) ≠ 0 := by positivity
        have hx1' : 1 - x ≠ 0 := sub_ne_zero.2 hx1.ne'
        have hd := (hasDerivAt_pow (N + 1) t).div_const ((N + 1 : ℝ) * (1 - x))
        have heq : (↑(N + 1) : ℝ) * t ^ (N + 1 - 1) / ((N + 1 : ℝ) * (1 - x)) = t ^ N / (1 - x) := by
          push_cast
          field_simp [hN, hx1']
        rwa [heq] at hd
      exact (hpow.sub (hg1_deriv t (ht.2.trans hx1))).hasDerivWithinAt
    · intro t ht
      rw [hint] at ht
      have ht0 : 0 ≤ t ^ N := pow_nonneg ht.1.le N
      have h1x : 0 < 1 - x := sub_pos.2 hx1
      have h1t : 1 - x ≤ 1 - t := by linarith [ht.2]
      have hdiv : t ^ N / (1 - t) ≤ t ^ N / (1 - x) :=
        div_le_div_of_nonneg_left ht0 h1x h1t
      linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 x := ⟨le_rfl, hx0.le⟩
  have hx_mem : x ∈ Set.Icc 0 x := ⟨hx0.le, le_rfl⟩
  have hg1_0 : g1 0 = 0 := by simp [g1, S]
  have hg2_0 : g2 0 = 0 := by simp [g2, hg1_0]
  constructor
  · have h := hg1_mono h0_mem hx_mem hx0.le
    rw [hg1_0] at h
    exact h
  · have h := hg2_mono h0_mem hx_mem hx0.le
    rw [hg2_0] at h
    exact sub_nonneg.1 h

lemma sum_inv_two_pow_le_one (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ d ≤ 1 := by
  have h : ∀ n : ℕ, ∑ d ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ d = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
      ring
  rw [h M]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M]

end OMA.H2Proof

theorem OMA.solution : OMA.R_arxiv_1804_09847_R1_H1_R1.H2 := by
  intro K _ _
  refine ⟨3, fun M hM => ?_⟩
  set q := Fintype.card K
  have hq_nat : 2 ≤ q := Fintype.one_lt_card
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast hq_nat
  have hq_pos : (0 : ℝ) < q := by linarith
  let pi : ℕ → ℕ := fun d => ((OMA.S_arxiv_1804_09847.monicOfDegree K d).filter Irreducible).card
  let mainTerm : ℕ → ℕ → ℝ := fun d k => (pi d : ℝ) * (((q : ℝ) ^ d)⁻¹ ^ k / k)
  let tailTerm : ℕ → ℝ := fun d =>
    (pi d : ℝ) * (-Real.log (1 - ((q : ℝ) ^ d)⁻¹) -
      ∑ k ∈ Finset.Icc 1 (M / d), ((q : ℝ) ^ d)⁻¹ ^ k / k)
  have hsplit : ∑ d ∈ Finset.Icc 1 M, (pi d : ℝ) * -Real.log (1 - ((q : ℝ) ^ d)⁻¹) =
      (∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (M / d), mainTerm d k) +
      ∑ d ∈ Finset.Icc 1 M, tailTerm d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [mainTerm, tailTerm, ← Finset.mul_sum]
    ring
  have hmain_eq : ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (M / d), mainTerm d k =
      (harmonic M : ℝ) := by
    have hsig : ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (M / d), mainTerm d k =
        ∑ p ∈ (Finset.Icc 1 M).sigma (fun d => Finset.Icc 1 (M / d)), mainTerm p.1 p.2 :=
      Finset.sum_sigma' (Finset.Icc 1 M) (fun d => Finset.Icc 1 (M / d)) mainTerm
    rw [hsig]
    have hbij : ∑ p ∈ (Finset.Icc 1 M).sigma (fun d => Finset.Icc 1 (M / d)), mainTerm p.1 p.2 =
        ∑ p ∈ (Finset.Icc 1 M).sigma (fun m => m.divisors),
          ((p.2 : ℝ) * (pi p.2 : ℝ)) / ((p.1 : ℝ) * (q : ℝ) ^ p.1) := by
      refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma, Finset.mem_Icc] at hp
        rcases hp with ⟨⟨hd1, hdM⟩, hp2⟩
        rw [Finset.mem_Icc] at hp2
        rcases hp2 with ⟨hk1, hkM⟩
        rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        refine ⟨⟨Nat.mul_pos hd1 hk1, ?_⟩, ⟨dvd_mul_right _ _, (Nat.mul_pos hd1 hk1).ne'⟩⟩
        calc p.1 * p.2 ≤ p.1 * (M / p.1) := Nat.mul_le_mul_left p.1 hkM
          _ ≤ M := Nat.mul_div_le M p.1
      · intro p hp
        rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
        rcases hp with ⟨⟨hm1, hmM⟩, ⟨hdvd, hm0⟩⟩
        have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdvd hm1
        have hd_le_m : p.2 ≤ p.1 := Nat.le_of_dvd hm1 hdvd
        have hdiv_pos : 0 < p.1 / p.2 := Nat.div_pos hd_le_m hd_pos
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨hd_pos, hd_le_m.trans hmM⟩, ⟨hdiv_pos, Nat.div_le_div_right hmM⟩⟩
      · intro p hp
        rw [Finset.mem_sigma, Finset.mem_Icc] at hp
        exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 hp.1.1))
      · intro p hp
        rw [Finset.mem_sigma, Nat.mem_divisors] at hp
        exact Sigma.ext (Nat.mul_div_cancel' hp.2.1) (heq_of_eq rfl)
      · intro p hp
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp
        have hd_pos : 0 < p.1 := hp.1.1
        have hk_pos : 0 < p.2 := hp.2.1
        have hd0 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hk0 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
        have hqm0 : (q : ℝ) ^ (p.1 * p.2) ≠ 0 := pow_ne_zero _ hq_pos.ne'
        have hpow : ((q : ℝ) ^ p.1)⁻¹ ^ p.2 = ((q : ℝ) ^ (p.1 * p.2))⁻¹ := by
          rw [← inv_pow, ← pow_mul, inv_pow]
        simp only [mainTerm, hpow, Nat.cast_mul]
        field_simp [hd0, hk0, hqm0]
    have hsig2 : ∑ p ∈ (Finset.Icc 1 M).sigma (fun m => m.divisors),
          ((p.2 : ℝ) * (pi p.2 : ℝ)) / ((p.1 : ℝ) * (q : ℝ) ^ p.1) =
        ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors,
          ((d : ℝ) * (pi d : ℝ)) / ((m : ℝ) * (q : ℝ) ^ m) :=
      (Finset.sum_sigma' (Finset.Icc 1 M) (fun m => m.divisors)
        (fun m d => ((d : ℝ) * (pi d : ℝ)) / ((m : ℝ) * (q : ℝ) ^ m))).symm
    rw [hbij, hsig2]
    have hsum_m : ∀ m ∈ Finset.Icc 1 M,
        (∑ d ∈ m.divisors, ((d : ℝ) * (pi d : ℝ)) / ((m : ℝ) * (q : ℝ) ^ m)) = (m : ℝ)⁻¹ := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [← Finset.sum_div]
      have hcnt : ∑ d ∈ m.divisors, (d : ℝ) * (pi d : ℝ) = (q : ℝ) ^ m := by
        exact_mod_cast OMA.H2Proof.sum_divisors_mul_card_irreducible (K := K) hm.1
      rw [hcnt]
      have hm_pos : 0 < m := hm.1
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      have hqm0 : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m hq_pos.ne'
      field_simp [hm0, hqm0]
    rw [Finset.sum_congr rfl hsum_m, harmonic_eq_sum_Icc, Rat.cast_sum]
    simp
  have htail_nonneg : 0 ≤ ∑ d ∈ Finset.Icc 1 M, tailTerm d := by
    refine Finset.sum_nonneg fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    have hd_pos : 0 < d := hd.1
    have hqd_gt1 : (1 : ℝ) < (q : ℝ) ^ d := one_lt_pow₀ (by linarith) hd_pos.ne'
    have hx0 : 0 < ((q : ℝ) ^ d)⁻¹ := inv_pos.2 (by positivity)
    have hx1 : ((q : ℝ) ^ d)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqd_gt1
    exact mul_nonneg (Nat.cast_nonneg _)
      (OMA.H2Proof.neg_log_one_sub_bounds _ hx0 hx1 (M / d)).1
  have htail_le : ∑ d ∈ Finset.Icc 1 M, tailTerm d ≤ 2 / (M : ℝ) := by
    have hterm_le : ∀ d ∈ Finset.Icc 1 M,
        tailTerm d ≤ (2 / (M : ℝ)) * (1 / 2 : ℝ) ^ d := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd_pos : 0 < d := hd.1
      have hqd_gt1 : (1 : ℝ) < (q : ℝ) ^ d := one_lt_pow₀ (by linarith) hd_pos.ne'
      have hqd_ge2 : (2 : ℝ) ^ d ≤ (q : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) hq d
      have hx_le_half : ((q : ℝ) ^ d)⁻¹ ≤ (1 / 2 : ℝ) ^ d := by
        rw [one_div, inv_pow]
        exact inv_anti₀ (by positivity) hqd_ge2
      have hx0 : 0 < ((q : ℝ) ^ d)⁻¹ := inv_pos.2 (by positivity)
      have hx1 : ((q : ℝ) ^ d)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqd_gt1
      have hlog_ub := (OMA.H2Proof.neg_log_one_sub_bounds _ hx0 hx1 (M / d)).2
      have h1x_ge : (1 / 2 : ℝ) ≤ 1 - ((q : ℝ) ^ d)⁻¹ := by
        have hhalf : (1 / 2 : ℝ) ^ d ≤ 1 / 2 := by
          simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hd_pos
        linarith
      have hpi_le : (pi d : ℝ) ≤ (q : ℝ) ^ d / d := by
        have hsum := OMA.H2Proof.sum_divisors_mul_card_irreducible (K := K) hd_pos
        have hsingle : d * pi d ≤ ∑ e ∈ d.divisors, e * pi e :=
          Finset.single_le_sum (f := fun e => e * pi e) (fun _ _ => Nat.zero_le _)
            (Nat.mem_divisors.2 ⟨dvd_rfl, hd_pos.ne'⟩)
        have hle_nat : d * pi d ≤ q ^ d := hsingle.trans_eq hsum
        have hle_real : (d : ℝ) * (pi d : ℝ) ≤ (q : ℝ) ^ d := by exact_mod_cast hle_nat
        exact (le_div_iff₀ (by exact_mod_cast hd_pos)).2 (by linarith)
      have hN_ge1 : 1 ≤ M / d := Nat.div_pos hd.2 hd_pos
      have hN_mul : M < (M / d + 1) * d := by
        linarith [Nat.lt_div_mul_add (a := M) hd_pos]
      have hN_mul_r : (M : ℝ) < ((M / d : ℕ) + 1 : ℝ) * (d : ℝ) := by exact_mod_cast hN_mul
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
      have hinvN_le : ((M / d : ℕ) + 1 : ℝ)⁻¹ ≤ (d : ℝ) / M := by
        rw [le_div_iff₀ hM_pos, inv_mul_le_iff₀ (by positivity)]
        linarith
      have hpow_split : ((q : ℝ) ^ d)⁻¹ ^ (M / d + 1) =
          ((q : ℝ) ^ d)⁻¹ * ((q : ℝ) ^ (M / d * d))⁻¹ := by
        simp only [inv_pow, ← pow_mul]
        rw [← mul_inv, ← pow_add]
        congr 2
        ring
      have hpow_le : ((q : ℝ) ^ (M / d * d))⁻¹ ≤ ((q : ℝ) ^ d)⁻¹ := by
        refine inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) ?_)
        exact Nat.le_mul_of_pos_left d hN_ge1
      have h1x_inv_le : (1 - ((q : ℝ) ^ d)⁻¹)⁻¹ ≤ 2 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1x_ge
        simpa using this
      calc tailTerm d
          ≤ (pi d : ℝ) * (((q : ℝ) ^ d)⁻¹ ^ (M / d + 1) /
              (((M / d : ℕ) + 1 : ℝ) * (1 - ((q : ℝ) ^ d)⁻¹))) := by
            exact mul_le_mul_of_nonneg_left hlog_ub (Nat.cast_nonneg _)
        _ = (pi d : ℝ) * (((q : ℝ) ^ d)⁻¹ ^ (M / d + 1) *
              (((M / d : ℕ) + 1 : ℝ)⁻¹ * (1 - ((q : ℝ) ^ d)⁻¹)⁻¹)) := by
            rw [div_eq_mul_inv, mul_inv]
        _ ≤ ((q : ℝ) ^ d / d) * ((((q : ℝ) ^ d)⁻¹ * ((q : ℝ) ^ d)⁻¹) *
              (((d : ℝ) / M) * 2)) := by
            gcongr
            · rw [hpow_split]
              gcongr
        _ = (2 / (M : ℝ)) * ((q : ℝ) ^ d)⁻¹ := by
            have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
            have hqd0 : (q : ℝ) ^ d ≠ 0 := pow_ne_zero d hq_pos.ne'
            field_simp [hd0, hqd0]
        _ ≤ (2 / (M : ℝ)) * (1 / 2 : ℝ) ^ d := by
            gcongr
    calc ∑ d ∈ Finset.Icc 1 M, tailTerm d
        ≤ ∑ d ∈ Finset.Icc 1 M, (2 / (M : ℝ)) * (1 / 2 : ℝ) ^ d := Finset.sum_le_sum hterm_le
      _ = (2 / (M : ℝ)) * ∑ d ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ d := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / (M : ℝ)) * 1 := by
          gcongr
          exact OMA.H2Proof.sum_inv_two_pow_le_one M
      _ = 2 / (M : ℝ) := mul_one _
  have hharm_lo : 0 ≤ (harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant := by
    have hlt := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' M
    simp only [Real.eulerMascheroniSeq', hM.ne', if_false] at hlt
    linarith
  have hharm_hi : (harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant ≤ 1 / (M : ℝ) := by
    have hlt := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant M
    rw [Real.eulerMascheroniSeq] at hlt
    have hlog_le : Real.log ((M : ℝ) + 1) - Real.log M ≤ 1 / (M : ℝ) := by
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
      rw [← Real.log_div (by positivity) hM_pos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
      field_simp [hM_pos.ne']
      ring
    linarith
  have hgoal_eq :
      (∑ d ∈ Finset.Icc 1 M,
        (((OMA.S_arxiv_1804_09847.monicOfDegree K d).filter Irreducible).card : ℝ) *
          -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) =
      (harmonic M : ℝ) + ∑ d ∈ Finset.Icc 1 M, tailTerm d :=
    hsplit.trans (congrArg (· + _) hmain_eq)
  rw [hgoal_eq, abs_le]
  have h3 : (1 : ℝ) / M + 2 / M = 3 / M := by ring
  constructor
  · linarith [show (0 : ℝ) ≤ 3 / (M : ℝ) by positivity]
  · linarith
