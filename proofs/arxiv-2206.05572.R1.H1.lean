import OMAReductions.R_arxiv_2206_05572_R1

-- Credit: @dynamicwebpaige
-- Complete proof of OMA.R_arxiv_2206_05572_R1.H1:
-- For every field K of characteristic 0, every m >= 3, every d >= 4, and every homogeneous
-- degree-d form F in r = m + (m + d - 2).choose (d - 1) variables with derivativeRank F 1 = r
-- that admits a set S of N = (m + d - 2).choose (d - 1) variables in which all second partial
-- derivatives vanish, we prove the exact lower bound
--   perazzoEntry m d i <= derivativeRank F i
-- for all 2 <= i <= d - 2 (hence equality whenever derivativeRank F i <= perazzoEntry m d i).
--
-- Proof outline:
--   1. Let T = S^c (|T| = m >= 3). Every S-partial d_a F lies in Homog_{d-1}(T), whose
--      dimension is (m + d - 2).choose (d - 1) = N. Since V_1(F) has dimension m + N and
--      splits into the spans of S-partials (<= N) and T-partials (<= m), the S-partials span
--      all of Homog_{d-1}(T).
--   2. Differentiating Homog_{d-1}(T) (i - 1) times with respect to a fixed variable t0 in T
--      shows that U_1 = Homog_{d-i}(T) is contained in V_i(F).
--   3. The linear map Phi : Homog_i(T) -> V_i(F) sending g to the differential operator D_g(F)
--      satisfies: if Phi(g) in U_1, then D_g annihilates every S-partial d_a F, hence every
--      element of Homog_{d-1}(T). Testing on X^alpha * X_{t0}^{d-1-i} extracts coeff alpha g = 0
--      via falling factorials in characteristic 0, so g = 0. Thus Phi is injective and
--      range(Phi) is disjoint from U_1.
--   4. Therefore perazzoEntry m d i = dim U_1 + dim range(Phi) = dim (U_1 sup range(Phi)) <= dim V_i(F).

namespace PerazzoH1

open scoped BigOperators

private lemma pderiv_comm {K : Type} [CommSemiring K] {r : ℕ} (a b : Fin r)
    (P : MvPolynomial (Fin r) K) :
    MvPolynomial.pderiv a (MvPolynomial.pderiv b P) =
      MvPolynomial.pderiv b (MvPolynomial.pderiv a P) := by
  by_cases hab : a = b
  · subst hab
    rfl
  · ext m
    simp only [MvPolynomial.coeff_pderiv]
    have h1 : (m + Finsupp.single a (1 : ℕ)) b = m b := by
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hab, add_zero]
    have h2 : (m + Finsupp.single b (1 : ℕ)) a = m a := by
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hab), add_zero]
    rw [h1, h2, add_right_comm m (Finsupp.single a 1) (Finsupp.single b 1)]
    ring

private noncomputable def iterPderiv {K : Type} [CommSemiring K] {r : ℕ} :
    List (Fin r) → MvPolynomial (Fin r) K →ₗ[K] MvPolynomial (Fin r) K
  | [] => LinearMap.id
  | j :: L => (iterPderiv L).comp (MvPolynomial.pderiv j).toLinearMap

private lemma iterPderiv_eq_foldl {K : Type} [CommSemiring K] {r : ℕ}
    (L : List (Fin r)) (P : MvPolynomial (Fin r) K) :
    iterPderiv L P = L.foldl (fun f j => MvPolynomial.pderiv j f) P := by
  induction L generalizing P with
  | nil => rfl
  | cons j L ih =>
    simp only [iterPderiv, LinearMap.comp_apply, List.foldl_cons, ih]
    rfl

private lemma iterPderiv_append {K : Type} [CommSemiring K] {r : ℕ}
    (L₁ L₂ : List (Fin r)) (P : MvPolynomial (Fin r) K) :
    iterPderiv (L₁ ++ L₂) P = iterPderiv L₂ (iterPderiv L₁ P) := by
  simp only [iterPderiv_eq_foldl, List.foldl_append]

private lemma pderiv_iterPderiv_comm {K : Type} [CommSemiring K] {r : ℕ}
    (a : Fin r) (L : List (Fin r)) (P : MvPolynomial (Fin r) K) :
    MvPolynomial.pderiv a (iterPderiv L P) = iterPderiv L (MvPolynomial.pderiv a P) := by
  induction L generalizing P with
  | nil => rfl
  | cons j L ih =>
    simp only [iterPderiv_eq_foldl, List.foldl_cons] at ih ⊢
    rw [ih, pderiv_comm]

private lemma descFactorial_succ_succ (n k : ℕ) :
    (n + 1).descFactorial (k + 1) = (n + 1) * n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, ih, Nat.descFactorial_succ, Nat.succ_sub_succ]
    ring

private lemma iterPderiv_replicate_monomial {K : Type} [CommSemiring K] {r : ℕ}
    (j : Fin r) (k : ℕ) (s : Fin r →₀ ℕ) (c : K) :
    iterPderiv (List.replicate k j) (MvPolynomial.monomial s c) =
      MvPolynomial.monomial (s - Finsupp.single j k) (c * (Nat.descFactorial (s j) k : K)) := by
  induction k generalizing s c with
  | zero =>
    simp [iterPderiv]
  | succ k ih =>
    rw [List.replicate_succ, iterPderiv_eq_foldl, List.foldl_cons, ← iterPderiv_eq_foldl,
      MvPolynomial.pderiv_monomial, ih]
    cases hsj : s j with
    | zero =>
      have hzero : Nat.descFactorial 0 (k + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.succ_pos k)
      simp only [hzero, Nat.cast_zero, mul_zero, zero_mul, MvPolynomial.monomial_zero]
    | succ n =>
      have hsub_val : (s - Finsupp.single j (1 : ℕ)) j = n := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same, hsj, Nat.add_sub_cancel]
      have hsub_eq :
          s - Finsupp.single j (1 : ℕ) - Finsupp.single j k = s - Finsupp.single j (k + 1) := by
        ext t
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [hsub_val, hsub_eq, mul_assoc, ← Nat.cast_mul, ← descFactorial_succ_succ]

private def listOfFinsupp {r : ℕ} (α : Fin r →₀ ℕ) : List (Fin r) :=
  (List.finRange r).flatMap (fun j => List.replicate (α j) j)

private lemma listOfFinsupp_length {r : ℕ} (α : Fin r →₀ ℕ) :
    (listOfFinsupp α).length = α.sum (fun _ n => n) := by
  have hflat : ∀ L : List (Fin r),
      (L.flatMap (fun j => List.replicate (α j) j)).length = (L.map α).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons j L ih => simp [List.flatMap_cons, ih]
  rw [listOfFinsupp, hflat]
  have hsum : ((List.finRange r).map α).sum = ∑ j : Fin r, α j := by
    rw [← Fin.sum_univ_def]
  rw [hsum, Finsupp.sum_fintype _ _ (fun _ => rfl)]

private lemma iterPderiv_flatMap_monomial {K : Type} [CommSemiring K] {r : ℕ}
    (L : List (Fin r)) (hL : L.Nodup) (α s : Fin r →₀ ℕ) (c : K) :
    iterPderiv (L.flatMap (fun j => List.replicate (α j) j)) (MvPolynomial.monomial s c) =
      MvPolynomial.monomial (s - ∑ j ∈ L.toFinset, Finsupp.single j (α j))
        (c * ∏ j ∈ L.toFinset, (Nat.descFactorial (s j) (α j) : K)) := by
  induction L generalizing s c with
  | nil =>
    simp [iterPderiv]
  | cons j L ih =>
    rw [List.nodup_cons] at hL
    rcases hL with ⟨hj, hL'⟩
    have hjfin : j ∉ L.toFinset := by
      simpa [List.mem_toFinset] using hj
    rw [List.flatMap_cons, iterPderiv_append, iterPderiv_replicate_monomial, ih hL']
    have hsub_eq :
        s - Finsupp.single j (α j) - ∑ t ∈ L.toFinset, Finsupp.single t (α t) =
          s - ∑ t ∈ (j :: L).toFinset, Finsupp.single t (α t) := by
      rw [List.toFinset_cons, Finset.sum_insert hjfin]
      ext t
      simp only [Finsupp.tsub_apply, Finsupp.add_apply]
      omega
    have hprod_eq :
        ∏ t ∈ L.toFinset, (Nat.descFactorial ((s - Finsupp.single j (α j)) t) (α t) : K) =
          ∏ t ∈ L.toFinset, (Nat.descFactorial (s t) (α t) : K) := by
      apply Finset.prod_congr rfl
      intro t ht
      have hne : t ≠ j := fun h => hjfin (h ▸ ht)
      have hval : (s - Finsupp.single j (α j)) t = s t := by
        simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hne), Nat.sub_zero]
      rw [hval]
    rw [hsub_eq, hprod_eq, mul_assoc, List.toFinset_cons, Finset.prod_insert hjfin]

private lemma iterPderiv_listOfFinsupp_monomial {K : Type} [CommSemiring K] {r : ℕ}
    (α s : Fin r →₀ ℕ) (c : K) :
    iterPderiv (listOfFinsupp α) (MvPolynomial.monomial s c) =
      MvPolynomial.monomial (s - α) (c * ∏ j : Fin r, (Nat.descFactorial (s j) (α j) : K)) := by
  rw [listOfFinsupp, iterPderiv_flatMap_monomial _ (List.nodup_finRange r)]
  have hfinset : (List.finRange r).toFinset = Finset.univ := by
    ext j
    simp
  have hsum_single : ∑ j : Fin r, Finsupp.single j (α j) = α := by
    ext t
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hfinset, hsum_single]

private def homogSubmodule (K : Type) [Field K] {r : ℕ} (T : Finset (Fin r)) (k : ℕ) :
    Submodule K (MvPolynomial (Fin r) K) where
  carrier := {P | ∀ α ∈ P.support, α.support ⊆ T ∧ α.sum (fun _ n => n) = k}
  add_mem' {P Q} hP hQ α hα := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add] at hα
    by_cases hp : MvPolynomial.coeff α P = 0
    · rw [hp, zero_add] at hα
      exact hQ α (MvPolynomial.mem_support_iff.mpr hα)
    · exact hP α (MvPolynomial.mem_support_iff.mpr hp)
  zero_mem' α hα := by simp at hα
  smul_mem' c P hP α hα := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hα
    exact hP α (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hα))

private lemma sum_count_eq_card {α : Type} [DecidableEq α] [Fintype α] (m : Multiset α) :
    ∑ a : α, m.count a = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib, ih]
    have hone : ∑ a : α, (if a = x then 1 else 0) = 1 := by
      simp
    rw [hone]

private lemma sum_single_apply {r : ℕ} (T : Finset (Fin r)) (f : T → ℕ) (j : Fin r) :
    (∑ t : T, Finsupp.single t.1 (f t)) j = if h : j ∈ T then f ⟨j, h⟩ else 0 := by
  classical
  rw [Finsupp.finsetSum_apply]
  by_cases hj : j ∈ T
  · rw [dif_pos hj]
    trans ∑ t : T, if t = ⟨j, hj⟩ then f t else 0
    · apply Finset.sum_congr rfl
      intro t _
      rw [Finsupp.single_apply]
      by_cases ht : t = ⟨j, hj⟩
      · subst ht
        simp
      · have hne : t.1 ≠ j := fun h => ht (Subtype.ext h)
        simp [ht, hne]
    · simp
  · rw [dif_neg hj]
    apply Finset.sum_eq_zero
    intro t _
    have hne : t.1 ≠ j := fun h => hj (h ▸ t.2)
    simp [hne]

private noncomputable def symEquivExps {r : ℕ} (T : Finset (Fin r)) (k : ℕ) :
    Sym T k ≃ {α : Fin r →₀ ℕ // α.support ⊆ T ∧ α.sum (fun _ n => n) = k} := by
  classical
  refine
    { toFun := fun ⟨m, hm⟩ =>
        ⟨∑ t : T, Finsupp.single t.1 (m.count t), by
          constructor
          · intro j hj
            rw [Finsupp.mem_support_iff, sum_single_apply] at hj
            by_contra hnot
            exact hj (dif_neg hnot)
          · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            simp_rw [sum_single_apply]
            have h1 : (∑ j : Fin r, if h : j ∈ T then m.count ⟨j, h⟩ else 0) =
                ∑ t : T, m.count t := by
              calc (∑ j : Fin r, if h : j ∈ T then m.count ⟨j, h⟩ else 0)
                  = ∑ j ∈ T, if h : j ∈ T then m.count ⟨j, h⟩ else 0 := by
                      symm
                      apply Finset.sum_subset (Finset.subset_univ T)
                      intro j _ hj
                      exact dif_neg hj
                _ = ∑ t ∈ T.attach, if h : t.1 ∈ T then m.count ⟨t.1, h⟩ else 0 :=
                      (Finset.sum_attach T (fun j => if h : j ∈ T then m.count ⟨j, h⟩ else 0)).symm
                _ = ∑ t : T, m.count t := by
                      apply Finset.sum_congr rfl
                      intro t _
                      exact dif_pos t.2
            rw [h1, sum_count_eq_card, hm]⟩
      invFun := fun ⟨α, hsub, hsum⟩ =>
        ⟨∑ t : T, Multiset.replicate (α t.1) t, by
          rw [Multiset.card_sum]
          simp only [Multiset.card_replicate]
          have h1 : (∑ t : T, α t.1) = ∑ j ∈ T, α j := by
            rw [← Finset.sum_attach T (fun j => α j)]
            rfl
          rw [h1, ← Finset.sum_subset hsub]
          · exact hsum
          · intro j _ hj
            exact Finsupp.notMem_support_iff.mp hj⟩
      left_inv := fun ⟨m, hm⟩ => by
        apply Subtype.ext
        ext t
        rw [Multiset.count_sum']
        simp_rw [Multiset.count_replicate, sum_single_apply]
        have h : (∑ x : T, if x = t then (if h : x.1 ∈ T then m.count ⟨x.1, h⟩ else 0) else 0) =
            if h : t.1 ∈ T then m.count ⟨t.1, h⟩ else 0 := by
          simp
        rw [h, dif_pos t.2]
      right_inv := fun ⟨α, hsub, hsum⟩ => by
        apply Subtype.ext
        ext j
        rw [sum_single_apply]
        by_cases hj : j ∈ T
        · rw [dif_pos hj, Multiset.count_sum']
          simp only [Multiset.count_replicate]
          have h : (∑ x : T, if x = ⟨j, hj⟩ then α x.1 else 0) = α j := by
            rw [Finset.sum_ite_eq']
            simp
          exact h
        · rw [dif_neg hj]
          have hnot : j ∉ α.support := fun h => hj (hsub h)
          exact (Finsupp.notMem_support_iff.mp hnot).symm }

private lemma homogSubmodule_eq_span (K : Type) [Field K] {r : ℕ} (T : Finset (Fin r)) (k : ℕ) :
    homogSubmodule K T k =
      Submodule.span K (Set.range (fun x : Sym T k =>
        MvPolynomial.monomial ((symEquivExps T k x).1) (1 : K))) := by
  let e := symEquivExps T k
  apply le_antisymm
  · intro P hP
    rw [MvPolynomial.as_sum P]
    apply Submodule.sum_mem
    intro α hα
    have hα' : α.support ⊆ T ∧ α.sum (fun _ n => n) = k := hP α hα
    have hmon : MvPolynomial.monomial α (MvPolynomial.coeff α P) =
        MvPolynomial.coeff α P • MvPolynomial.monomial α (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨e.symm ⟨α, hα'⟩, ?_⟩
    simp [e]
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩ α hα
    have hαeq : α = (e x).1 := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hα
      by_contra hne
      exact hα (if_neg (Ne.symm hne))
    rw [hαeq]
    exact (e x).2

private lemma homogSubmodule_basis_linearIndependent (K : Type) [Field K] {r : ℕ}
    (T : Finset (Fin r)) (k : ℕ) :
    LinearIndependent K (fun x : Sym T k =>
      MvPolynomial.monomial ((symEquivExps T k x).1) (1 : K)) := by
  let e := symEquivExps T k
  rw [Fintype.linearIndependent_iff]
  intro c hc x₀
  have h := congr_arg (MvPolynomial.coeff (e x₀).1) hc
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at h
  have hsum :
      (∑ x : Sym T k, MvPolynomial.coeff (e x₀).1 (c x • MvPolynomial.monomial (e x).1 (1 : K))) =
        c x₀ := by
    trans ∑ x : Sym T k, if x = x₀ then c x else 0
    · apply Finset.sum_congr rfl
      intro x _
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
      by_cases hx : x = x₀
      · subst hx
        simp
      · have hne : (e x).1 ≠ (e x₀).1 := fun hval => hx (e.injective (Subtype.ext hval))
        simp [hx, hne]
    · simp
  rw [hsum] at h
  exact h

private lemma finiteDimensional_homogSubmodule (K : Type) [Field K] {r : ℕ}
    (T : Finset (Fin r)) (k : ℕ) :
    FiniteDimensional K (homogSubmodule K T k) := by
  rw [homogSubmodule_eq_span]
  exact FiniteDimensional.span_of_finite K (Set.finite_range _)

private lemma finrank_homogSubmodule (K : Type) [Field K] {r : ℕ}
    (T : Finset (Fin r)) (k : ℕ) :
    Module.finrank K (homogSubmodule K T k) = (T.card + k - 1).choose k := by
  rw [homogSubmodule_eq_span, finrank_span_eq_card (homogSubmodule_basis_linearIndependent K T k),
    Sym.card_sym_eq_choose, Fintype.card_coe]

private noncomputable def derivSpan {K : Type} [Field K] {r : ℕ}
    (F : MvPolynomial (Fin r) K) (i : ℕ) : Submodule K (MvPolynomial (Fin r) K) :=
  Submodule.span K
    {P : MvPolynomial (Fin r) K |
      ∃ indices : List (Fin r), indices.length = i ∧
        P = indices.foldl (fun f j => MvPolynomial.pderiv j f) F}

private lemma derivSpan_finiteDimensional {K : Type} [Field K] {r : ℕ}
    (F : MvPolynomial (Fin r) K) (i : ℕ) :
    FiniteDimensional K (derivSpan F i) := by
  apply FiniteDimensional.span_of_finite
  refine (Set.finite_range (fun f : Fin i → Fin r =>
    (List.ofFn f).foldl (fun p j => MvPolynomial.pderiv j p) F)).subset ?_
  rintro P ⟨indices, hlen, rfl⟩
  refine ⟨fun k => indices.get (k.cast hlen.symm), ?_⟩
  have hof : List.ofFn (fun k : Fin i => indices.get (k.cast hlen.symm)) = indices := by
    apply List.ext_get
    · simp [hlen]
    · intro n hn₁ hn₂
      simp
  dsimp only
  rw [hof]

private lemma pderiv_mem_homogSubmodule {K : Type} [Field K] [CharZero K] {r d : ℕ}
    {F : MvPolynomial (Fin r) K} (hFhom : F.IsHomogeneous d)
    {S : Finset (Fin r)} (hS2 : ∀ a ∈ S, ∀ b ∈ S, MvPolynomial.pderiv a (MvPolynomial.pderiv b F) = 0)
    {a : Fin r} (ha : a ∈ S) :
    MvPolynomial.pderiv a F ∈ homogSubmodule K Sᶜ (d - 1) := by
  have hhom : (MvPolynomial.pderiv a F).IsHomogeneous (d - 1) := hFhom.pderiv
  intro α hα
  constructor
  · intro b hb
    rw [Finset.mem_compl]
    intro hbS
    have hαb : α b ≠ 0 := Finsupp.mem_support_iff.mp hb
    let α' : Fin r →₀ ℕ := α - Finsupp.single b 1
    have hadd : α' + Finsupp.single b 1 = α := by
      ext t
      simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with ht
      · subst ht
        omega
      · omega
    have hval : (α' b : K) + 1 = (α b : K) := by
      have hnat : α' b + 1 = α b := by
        simpa [Finsupp.add_apply, Finsupp.single_apply] using congr_fun (congr_arg DFunLike.coe hadd) b
      exact_mod_cast hnat
    have hcoeff0 : MvPolynomial.coeff α' (MvPolynomial.pderiv b (MvPolynomial.pderiv a F)) = 0 := by
      rw [hS2 b hbS a ha, MvPolynomial.coeff_zero]
    rw [MvPolynomial.coeff_pderiv, hadd, hval] at hcoeff0
    have hca : MvPolynomial.coeff α (MvPolynomial.pderiv a F) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hα
    have hcb : (α b : K) ≠ 0 := Nat.cast_ne_zero.mpr hαb
    exact mul_ne_zero hca hcb hcoeff0
  · have hdeg := hhom (MvPolynomial.mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hdeg

private lemma finrank_span_image_le_card {K : Type} [Field K] {r : ℕ}
    (A : Finset (Fin r)) (f : Fin r → MvPolynomial (Fin r) K) :
    Module.finrank K (Submodule.span K (f '' (A : Set (Fin r)))) ≤ A.card := by
  classical
  let ψ : (A → K) →ₗ[K] MvPolynomial (Fin r) K :=
    { toFun := fun c => ∑ a : A, c a • f a.1
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hle : Submodule.span K (f '' (A : Set (Fin r))) ≤ LinearMap.range ψ := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨fun b : A => if b = ⟨a, ha⟩ then (1 : K) else 0, ?_⟩
    show ∑ b : A, (if b = ⟨a, ha⟩ then (1 : K) else 0) • f b.1 = f a
    trans ∑ b : A, if b = ⟨a, ha⟩ then f b.1 else 0
    · apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp
    · simp
  have h1 : Module.finrank K (Submodule.span K (f '' (A : Set (Fin r)))) ≤
      Module.finrank K (LinearMap.range ψ) := Submodule.finrank_mono hle
  have h2 : Module.finrank K (LinearMap.range ψ) ≤ Module.finrank K (A → K) :=
    LinearMap.finrank_range_le ψ
  have h3 : Module.finrank K (A → K) = A.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  omega

private lemma span_S_pderivs_eq_homog {K : Type} [Field K] [CharZero K] {m d : ℕ}
    (hm : 3 ≤ m) (hd : 4 ≤ d)
    {F : MvPolynomial (Fin (m + (m + d - 2).choose (d - 1))) K}
    (hFhom : F.IsHomogeneous d)
    (hV1 : Module.finrank K (derivSpan F 1) = m + (m + d - 2).choose (d - 1))
    {S : Finset (Fin (m + (m + d - 2).choose (d - 1)))}
    (hScard : S.card = (m + d - 2).choose (d - 1))
    (hS2 : ∀ a ∈ S, ∀ b ∈ S, MvPolynomial.pderiv a (MvPolynomial.pderiv b F) = 0) :
    Submodule.span K ((fun a => MvPolynomial.pderiv a F) '' (S : Set _)) =
      homogSubmodule K Sᶜ (d - 1) := by
  let r := m + (m + d - 2).choose (d - 1)
  let N := (m + d - 2).choose (d - 1)
  let W_S : Submodule K (MvPolynomial (Fin r) K) :=
    Submodule.span K ((fun a => MvPolynomial.pderiv a F) '' (S : Set (Fin r)))
  let W_T : Submodule K (MvPolynomial (Fin r) K) :=
    Submodule.span K ((fun t => MvPolynomial.pderiv t F) '' ((Sᶜ : Finset (Fin r)) : Set (Fin r)))
  have hTcard : Sᶜ.card = m := by
    have hsum := Finset.card_add_card_compl S
    rw [Fintype.card_fin, hScard] at hsum
    omega
  have hWS_le : W_S ≤ homogSubmodule K Sᶜ (d - 1) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact pderiv_mem_homogSubmodule hFhom hS2 ha
  have hV1_eq : derivSpan F 1 = W_S ⊔ W_T := by
    unfold derivSpan
    rw [← Submodule.span_union]
    congr 1
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_compl]
    constructor
    · rintro ⟨indices, hlen, rfl⟩
      cases indices with
      | nil => simp at hlen
      | cons j tail =>
        cases tail with
        | nil =>
          simp only [List.foldl_cons, List.foldl_nil]
          by_cases hj : j ∈ S
          · exact Or.inl ⟨j, hj, rfl⟩
          · exact Or.inr ⟨j, hj, rfl⟩
        | cons _ _ => simp at hlen
    · rintro (⟨a, _, rfl⟩ | ⟨t, _, rfl⟩)
      · exact ⟨[a], rfl, rfl⟩
      · exact ⟨[t], rfl, rfl⟩
  have hfin_WS : FiniteDimensional K W_S :=
    FiniteDimensional.span_of_finite K (S.finite_toSet.image _)
  have hfin_WT : FiniteDimensional K W_T :=
    FiniteDimensional.span_of_finite K (Sᶜ.finite_toSet.image _)
  have hWS_le_N : Module.finrank K W_S ≤ N := by
    have hle := finrank_span_image_le_card S (fun a => MvPolynomial.pderiv a F)
    rw [hScard] at hle
    exact hle
  have hWT_le_m : Module.finrank K W_T ≤ m := by
    have hle := finrank_span_image_le_card Sᶜ (fun t => MvPolynomial.pderiv t F)
    rw [hTcard] at hle
    exact hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W_S W_T
  rw [← hV1_eq, hV1] at hsup
  have hWS_eq_N : Module.finrank K W_S = N := by omega
  have hhom_dim : Module.finrank K (homogSubmodule K Sᶜ (d - 1)) = N := by
    rw [finrank_homogSubmodule, hTcard]
    have hnat : m + (d - 1) - 1 = m + d - 2 := by omega
    rw [hnat]
  have : FiniteDimensional K (homogSubmodule K Sᶜ (d - 1)) :=
    finiteDimensional_homogSubmodule K Sᶜ (d - 1)
  exact Submodule.eq_of_le_of_finrank_eq hWS_le (hWS_eq_N.trans hhom_dim.symm)

private lemma homog_le_derivSpan {K : Type} [Field K] [CharZero K] {r d i : ℕ}
    {F : MvPolynomial (Fin r) K} {S : Finset (Fin r)}
    (hspan : Submodule.span K ((fun a => MvPolynomial.pderiv a F) '' (S : Set (Fin r))) =
      homogSubmodule K Sᶜ (d - 1))
    {t₀ : Fin r} (ht₀ : t₀ ∈ Sᶜ) (hi1 : 2 ≤ i) (hi2 : i ≤ d - 2) :
    homogSubmodule K Sᶜ (d - i) ≤ derivSpan F i := by
  have hmap_WS : ∀ P ∈ Submodule.span K ((fun a => MvPolynomial.pderiv a F) '' (S : Set (Fin r))),
      iterPderiv (List.replicate (i - 1) t₀) P ∈ derivSpan F i := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨a, _, rfl⟩
      apply Submodule.subset_span
      refine ⟨a :: List.replicate (i - 1) t₀, ?_, ?_⟩
      · simp
        omega
      · rw [List.foldl_cons, ← iterPderiv_eq_foldl]
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  rw [homogSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  let β := (symEquivExps Sᶜ (d - i) x).1
  have hβsub : β.support ⊆ Sᶜ := (symEquivExps Sᶜ (d - i) x).2.1
  have hβsum : β.sum (fun _ n => n) = d - i := (symEquivExps Sᶜ (d - i) x).2.2
  let γ : Fin r →₀ ℕ := β + Finsupp.single t₀ (i - 1)
  have hγ_mem : MvPolynomial.monomial γ (1 : K) ∈ homogSubmodule K Sᶜ (d - 1) := by
    intro α hα
    have hαeq : α = γ := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hα
      by_contra hne
      exact hα (if_neg (Ne.symm hne))
    subst hαeq
    constructor
    · intro j hj
      rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hj
      by_cases hβj : β j = 0
      · rw [hβj, zero_add, Finsupp.single_apply] at hj
        by_cases hjt : t₀ = j
        · subst hjt
          exact ht₀
        · exact absurd (if_neg hjt) hj
      · exact hβsub (Finsupp.mem_support_iff.mpr hβj)
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hβsum,
        Finsupp.sum_single_index rfl]
      omega
  have hmem_Vi : iterPderiv (List.replicate (i - 1) t₀) (MvPolynomial.monomial γ (1 : K)) ∈
      derivSpan F i := by
    apply hmap_WS
    rw [hspan]
    exact hγ_mem
  rw [iterPderiv_replicate_monomial] at hmem_Vi
  have hγsub : γ - Finsupp.single t₀ (i - 1) = β := by
    ext t
    simp only [γ, Finsupp.tsub_apply, Finsupp.add_apply]
    omega
  have hγval : γ t₀ = β t₀ + (i - 1) := by
    simp [γ]
  rw [hγsub, hγval, one_mul] at hmem_Vi
  have hpos : 0 < Nat.descFactorial (β t₀ + (i - 1)) (i - 1) :=
    Nat.descFactorial_pos.mpr (Nat.le_add_left _ _)
  have hne : ((Nat.descFactorial (β t₀ + (i - 1)) (i - 1) : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos.ne'
  have hsmul : ((Nat.descFactorial (β t₀ + (i - 1)) (i - 1) : ℕ) : K)⁻¹ •
      MvPolynomial.monomial β ((Nat.descFactorial (β t₀ + (i - 1)) (i - 1) : ℕ) : K) =
      MvPolynomial.monomial β (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, inv_mul_cancel₀ hne]
  change MvPolynomial.monomial β (1 : K) ∈ derivSpan F i
  rw [← hsmul]
  exact Submodule.smul_mem _ _ hmem_Vi

private noncomputable def diffOp {K : Type} [CommSemiring K] {r : ℕ}
    (g : MvPolynomial (Fin r) K) :
    MvPolynomial (Fin r) K →ₗ[K] MvPolynomial (Fin r) K :=
  ∑ β ∈ g.support, g.coeff β • iterPderiv (listOfFinsupp β)

private lemma diffOp_eq_sum_of_support_subset {K : Type} [CommSemiring K] {r : ℕ}
    (g : MvPolynomial (Fin r) K) {U : Finset (Fin r →₀ ℕ)} (hU : g.support ⊆ U) :
    diffOp g = ∑ β ∈ U, g.coeff β • iterPderiv (listOfFinsupp β) := by
  unfold diffOp
  apply Finset.sum_subset hU
  intro β _ hβ
  rw [MvPolynomial.notMem_support_iff.mp hβ, zero_smul]

private lemma diffOp_add {K : Type} [CommSemiring K] {r : ℕ}
    (g₁ g₂ : MvPolynomial (Fin r) K) :
    diffOp (g₁ + g₂) = diffOp g₁ + diffOp g₂ := by
  classical
  let U := g₁.support ∪ g₂.support
  have h12 : (g₁ + g₂).support ⊆ U := by
    intro β hβ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add] at hβ
    rw [Finset.mem_union]
    by_cases h1 : MvPolynomial.coeff β g₁ = 0
    · rw [h1, zero_add] at hβ
      exact Or.inr (MvPolynomial.mem_support_iff.mpr hβ)
    · exact Or.inl (MvPolynomial.mem_support_iff.mpr h1)
  rw [diffOp_eq_sum_of_support_subset (g₁ + g₂) h12,
    diffOp_eq_sum_of_support_subset g₁ Finset.subset_union_left,
    diffOp_eq_sum_of_support_subset g₂ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro β _
  rw [MvPolynomial.coeff_add, add_smul]

private lemma diffOp_smul {K : Type} [CommSemiring K] {r : ℕ}
    (c : K) (g : MvPolynomial (Fin r) K) :
    diffOp (c • g) = c • diffOp g := by
  have hsub : (c • g).support ⊆ g.support := by
    intro β hβ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hβ
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hβ)
  rw [diffOp_eq_sum_of_support_subset (c • g) hsub]
  unfold diffOp
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private lemma sum_lm_apply {K : Type} [CommSemiring K] {ι M N : Type}
    [AddCommMonoid M] [AddCommMonoid N] [Module K M] [Module K N]
    (s : Finset ι) (f : ι → M →ₗ[K] N) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma diffOp_apply {K : Type} [CommSemiring K] {r : ℕ}
    (g P : MvPolynomial (Fin r) K) :
    diffOp g P = ∑ β ∈ g.support, g.coeff β • iterPderiv (listOfFinsupp β) P := by
  unfold diffOp
  rw [sum_lm_apply]
  apply Finset.sum_congr rfl
  intro β _
  rfl

private lemma pderiv_diffOp_comm {K : Type} [CommSemiring K] {r : ℕ}
    (a : Fin r) (g P : MvPolynomial (Fin r) K) :
    MvPolynomial.pderiv a (diffOp g P) = diffOp g (MvPolynomial.pderiv a P) := by
  rw [diffOp_apply, diffOp_apply, map_sum]
  apply Finset.sum_congr rfl
  intro β _
  have hsmul : MvPolynomial.pderiv a (g.coeff β • iterPderiv (listOfFinsupp β) P) =
      g.coeff β • MvPolynomial.pderiv a (iterPderiv (listOfFinsupp β) P) :=
    (MvPolynomial.pderiv a).toLinearMap.map_smul _ _
  rw [hsmul, pderiv_iterPderiv_comm]

private lemma diffOp_mem_derivSpan {K : Type} [Field K] {r i : ℕ}
    {F : MvPolynomial (Fin r) K} {T : Finset (Fin r)}
    {g : MvPolynomial (Fin r) K} (hg : g ∈ homogSubmodule K T i) :
    diffOp g F ∈ derivSpan F i := by
  rw [diffOp_apply]
  apply Submodule.sum_mem
  intro β hβ
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨listOfFinsupp β, ?_, iterPderiv_eq_foldl _ _⟩
  rw [listOfFinsupp_length]
  exact (hg β hβ).2

private lemma pderiv_eq_zero_of_mem_homogSubmodule {K : Type} [Field K] {r k : ℕ}
    {S : Finset (Fin r)} {P : MvPolynomial (Fin r) K}
    (hP : P ∈ homogSubmodule K Sᶜ k) {a : Fin r} (ha : a ∈ S) :
    MvPolynomial.pderiv a P = 0 := by
  ext m
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
  have hnot : m + Finsupp.single a 1 ∉ P.support := by
    intro hmem
    have hsub := (hP (m + Finsupp.single a 1) hmem).1
    have ha_supp : a ∈ (m + Finsupp.single a 1).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    have ha_compl := hsub ha_supp
    rw [Finset.mem_compl] at ha_compl
    exact ha_compl ha
  rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]

private lemma eq_zero_of_diffOp_mem_homog {K : Type} [Field K] [CharZero K] {r d i : ℕ}
    {F : MvPolynomial (Fin r) K} {S : Finset (Fin r)}
    (hspan : Submodule.span K ((fun a => MvPolynomial.pderiv a F) '' (S : Set (Fin r))) =
      homogSubmodule K Sᶜ (d - 1))
    {t₀ : Fin r} (ht₀ : t₀ ∈ Sᶜ) (hi2 : i ≤ d - 1)
    {g : MvPolynomial (Fin r) K} (hg : g ∈ homogSubmodule K Sᶜ i)
    (himg : diffOp g F ∈ homogSubmodule K Sᶜ (d - i)) :
    g = 0 := by
  have hann_WS : ∀ P ∈ Submodule.span K ((fun a => MvPolynomial.pderiv a F) '' (S : Set (Fin r))),
      diffOp g P = 0 := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨a, ha, rfl⟩
      rw [← pderiv_diffOp_comm]
      exact pderiv_eq_zero_of_mem_homogSubmodule himg ha
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  have hann_homog : ∀ P ∈ homogSubmodule K Sᶜ (d - 1), diffOp g P = 0 := by
    intro P hP
    rw [← hspan] at hP
    exact hann_WS P hP
  ext α
  rw [MvPolynomial.coeff_zero]
  by_cases hα : α ∈ g.support
  · have hαsub : α.support ⊆ Sᶜ := (hg α hα).1
    have hαsum : α.sum (fun _ n => n) = i := (hg α hα).2
    let k := d - 1 - i
    let s : Fin r →₀ ℕ := α + Finsupp.single t₀ k
    have hs_mem : MvPolynomial.monomial s (1 : K) ∈ homogSubmodule K Sᶜ (d - 1) := by
      intro γ hγ
      have hγeq : γ = s := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hγ
        by_contra hne
        exact hγ (if_neg (Ne.symm hne))
      subst hγeq
      constructor
      · intro j hj
        rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hj
        by_cases hαj : α j = 0
        · rw [hαj, zero_add, Finsupp.single_apply] at hj
          by_cases hjt : t₀ = j
          · subst hjt
            exact ht₀
          · exact absurd (if_neg hjt) hj
        · exact hαsub (Finsupp.mem_support_iff.mpr hαj)
      · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hαsum,
          Finsupp.sum_single_index rfl]
        omega
    have hzero : diffOp g (MvPolynomial.monomial s (1 : K)) = 0 := hann_homog _ hs_mem
    have hcoeff := congr_arg (MvPolynomial.coeff (Finsupp.single t₀ k)) hzero
    rw [diffOp_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcoeff
    have hterm : ∀ β ∈ g.support,
        MvPolynomial.coeff (Finsupp.single t₀ k)
          (g.coeff β • iterPderiv (listOfFinsupp β) (MvPolynomial.monomial s (1 : K))) =
        if β = α then g.coeff α * ∏ j : Fin r, (Nat.descFactorial (s j) (α j) : K) else 0 := by
      intro β _
      rw [iterPderiv_listOfFinsupp_monomial, one_mul, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_monomial, smul_eq_mul]
      by_cases hβα : β = α
      · subst hβα
        have hs_sub : s - β = Finsupp.single t₀ k := by
          ext t
          simp only [s, Finsupp.tsub_apply, Finsupp.add_apply]
          omega
        rw [if_pos rfl, if_pos hs_sub]
      · rw [if_neg hβα]
        by_cases hle : ∀ j : Fin r, β j ≤ s j
        · have hne_sub : s - β ≠ Finsupp.single t₀ k := by
            intro heq
            apply hβα
            ext t
            have ht1 := congr_fun (congr_arg DFunLike.coe heq) t
            simp only [s, Finsupp.tsub_apply, Finsupp.add_apply] at ht1
            have ht2 := hle t
            simp only [s, Finsupp.add_apply] at ht2
            omega
          rw [if_neg hne_sub, mul_zero]
        · push Not at hle
          obtain ⟨j₀, hj₀⟩ := hle
          have hdesc0 : (Nat.descFactorial (s j₀) (β j₀) : K) = 0 := by
            rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj₀, Nat.cast_zero]
          have hprod0 : (∏ j : Fin r, (Nat.descFactorial (s j) (β j) : K)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) hdesc0
          rw [hprod0]
          split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm] at hcoeff
    simp only [Finset.sum_ite_eq', hα, ↓reduceIte] at hcoeff
    have hprod_ne : (∏ j : Fin r, (Nat.descFactorial (s j) (α j) : K)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      have hjle : α j ≤ s j := by
        simp [s]
      exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hjle).ne'
    exact (mul_eq_zero.mp hcoeff).resolve_right hprod_ne
  · exact MvPolynomial.notMem_support_iff.mp hα

private lemma perazzo_lower_bound {K : Type} [Field K] [CharZero K] {m d : ℕ}
    (hm : 3 ≤ m) (hd : 4 ≤ d)
    {F : MvPolynomial (Fin (m + (m + d - 2).choose (d - 1))) K}
    (hFhom : F.IsHomogeneous d)
    (hV1 : Module.finrank K (derivSpan F 1) = m + (m + d - 2).choose (d - 1))
    {S : Finset (Fin (m + (m + d - 2).choose (d - 1)))}
    (hScard : S.card = (m + d - 2).choose (d - 1))
    (hS2 : ∀ a ∈ S, ∀ b ∈ S, MvPolynomial.pderiv a (MvPolynomial.pderiv b F) = 0)
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ d - 2) :
    (m + i - 1).choose i + (m + (d - i) - 1).choose (d - i) ≤
      Module.finrank K (derivSpan F i) := by
  let r := m + (m + d - 2).choose (d - 1)
  have hTcard : Sᶜ.card = m := by
    have hsum := Finset.card_add_card_compl S
    rw [Fintype.card_fin, hScard] at hsum
    omega
  have hTne : Sᶜ.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t₀, ht₀⟩ := hTne
  have hspan : Submodule.span K ((fun a => MvPolynomial.pderiv a F) '' (S : Set (Fin r))) =
      homogSubmodule K Sᶜ (d - 1) :=
    span_S_pderivs_eq_homog hm hd hFhom hV1 hScard hS2
  let U₁ : Submodule K (MvPolynomial (Fin r) K) := homogSubmodule K Sᶜ (d - i)
  have hU₁_le : U₁ ≤ derivSpan F i := homog_le_derivSpan hspan ht₀ hi1 hi2
  let Φ : homogSubmodule K Sᶜ i →ₗ[K] MvPolynomial (Fin r) K :=
    { toFun := fun g => diffOp g.1 F
      map_add' := fun g₁ g₂ => by
        show diffOp (g₁.1 + g₂.1) F = diffOp g₁.1 F + diffOp g₂.1 F
        rw [diffOp_add, LinearMap.add_apply]
      map_smul' := fun c g => by
        show diffOp (c • g.1) F = c • diffOp g.1 F
        rw [diffOp_smul, LinearMap.smul_apply] }
  let U₂ : Submodule K (MvPolynomial (Fin r) K) := LinearMap.range Φ
  have hU₂_le : U₂ ≤ derivSpan F i := by
    rintro _ ⟨g, rfl⟩
    exact diffOp_mem_derivSpan g.2
  have hkey : ∀ g : homogSubmodule K Sᶜ i, Φ g ∈ U₁ → g = 0 := by
    intro g hg
    apply Subtype.ext
    exact eq_zero_of_diffOp_mem_homog hspan ht₀ (by omega) g.2 hg
  have hΦ_inj : Function.Injective Φ := by
    intro g₁ g₂ heq
    have hsub : Φ (g₁ - g₂) = 0 := by
      rw [map_sub, heq, sub_self]
    have hzero : g₁ - g₂ = 0 := hkey (g₁ - g₂) (by rw [hsub]; exact Submodule.zero_mem _)
    exact sub_eq_zero.mp hzero
  have hinf : U₁ ⊓ U₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx1, ⟨g, rfl⟩⟩
    have hg0 : g = 0 := hkey g hx1
    rw [hg0, map_zero]
    exact Submodule.zero_mem ⊥
  have : FiniteDimensional K U₁ := finiteDimensional_homogSubmodule K Sᶜ (d - i)
  have : FiniteDimensional K (homogSubmodule K Sᶜ i) := finiteDimensional_homogSubmodule K Sᶜ i
  have : FiniteDimensional K U₂ :=
    Module.Finite.equiv (LinearEquiv.ofInjective Φ hΦ_inj)
  have : FiniteDimensional K (derivSpan F i) := derivSpan_finiteDimensional F i
  have hdim_U₁ : Module.finrank K U₁ = (m + (d - i) - 1).choose (d - i) := by
    rw [finrank_homogSubmodule, hTcard]
  have hdim_U₂ : Module.finrank K U₂ = (m + i - 1).choose i := by
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofInjective Φ hΦ_inj),
      finrank_homogSubmodule, hTcard]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  rw [hinf, finrank_bot, add_zero, hdim_U₁, hdim_U₂] at hsup
  have hmono : Module.finrank K ↥(U₁ ⊔ U₂) ≤ Module.finrank K (derivSpan F i) :=
    Submodule.finrank_mono (sup_le hU₁_le hU₂_le)
  omega

end PerazzoH1

theorem OMA.solution : OMA.R_arxiv_2206_05572_R1.H1 := by
  intro K _ _ m d hm hd r rank entry F _ hFhom hV1 hle hPer i hi1 hi2
  obtain ⟨S, hScard, hS2⟩ := hPer
  exact le_antisymm (hle i hi1 hi2)
    (PerazzoH1.perazzo_lower_bound hm hd hFhom hV1 hScard hS2 hi1 hi2)
