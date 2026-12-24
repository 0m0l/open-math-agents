import OMAStatements.S_mo_492423
import Mathlib

namespace OMA.P_mo_492423

open OMA.S_mo_492423

private lemma univ_mem {Ω : Type*} (P : FinAddProb Ω) : Set.univ ∈ P.𝒜 := by
  simpa using P.compl_mem P.empty_mem

private lemma inter_mem {Ω : Type*} (P : FinAddProb Ω) {A B : Set Ω}
    (hA : A ∈ P.𝒜) (hB : B ∈ P.𝒜) : A ∩ B ∈ P.𝒜 := by
  have : A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ := by rw [Set.compl_union, compl_compl, compl_compl]
  rw [this]
  exact P.compl_mem (P.union_mem (P.compl_mem hA) (P.compl_mem hB))

private lemma diff_mem {Ω : Type*} (P : FinAddProb Ω) {A B : Set Ω}
    (hA : A ∈ P.𝒜) (hB : B ∈ P.𝒜) : A \ B ∈ P.𝒜 := by
  rw [Set.sdiff_eq]
  exact inter_mem P hA (P.compl_mem hB)

private lemma biUnion_mem {Ω ι : Type*} (P : FinAddProb Ω) (S : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ S, A i ∈ P.𝒜) : (⋃ i ∈ S, A i) ∈ P.𝒜 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using P.empty_mem
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact P.union_mem (hA a (Finset.mem_insert_self a s))
      (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

private lemma biInter_mem {Ω ι : Type*} (P : FinAddProb Ω) (S : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ S, A i ∈ P.𝒜) : (⋂ i ∈ S, A i) ∈ P.𝒜 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using univ_mem P
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact inter_mem P (hA a (Finset.mem_insert_self a s))
      (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

private lemma prob_mono {Ω : Type*} (P : FinAddProb Ω) {A B : Set Ω}
    (hA : A ∈ P.𝒜) (hB : B ∈ P.𝒜) (hsub : A ⊆ B) : P.prob A ≤ P.prob B := by
  have hunion : B = A ∪ (B \ A) := (Set.union_sdiff_cancel hsub).symm
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hBA : B \ A ∈ P.𝒜 := diff_mem P hB hA
  rw [hunion, P.prob_union hA hBA hdisj]
  linarith [P.prob_nonneg hBA]

private lemma prob_union_le {Ω : Type*} (P : FinAddProb Ω) {A B : Set Ω}
    (hA : A ∈ P.𝒜) (hB : B ∈ P.𝒜) : P.prob (A ∪ B) ≤ P.prob A + P.prob B := by
  have hunion : A ∪ B = A ∪ (B \ A) := (Set.union_sdiff_self).symm
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hBA : B \ A ∈ P.𝒜 := diff_mem P hB hA
  rw [hunion, P.prob_union hA hBA hdisj]
  linarith [prob_mono P hBA hB Set.sdiff_subset]

private lemma prob_biUnion_le {Ω ι : Type*} (P : FinAddProb Ω) (S : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ S, A i ∈ P.𝒜) : P.prob (⋃ i ∈ S, A i) ≤ ∑ i ∈ S, P.prob (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [P.prob_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have h1 := prob_union_le P (hA a (Finset.mem_insert_self a s))
      (biUnion_mem P s A fun i hi => hA i (Finset.mem_insert_of_mem hi))
    have h2 := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    linarith

private lemma prob_biUnion_eq {Ω ι : Type*} (P : FinAddProb Ω) (S : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ S, A i ∈ P.𝒜) (hdisj : (S : Set ι).PairwiseDisjoint A) :
    P.prob (⋃ i ∈ S, A i) = ∑ i ∈ S, P.prob (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [P.prob_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (A a) (⋃ i ∈ s, A i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h => ha (h ▸ hi))
    rw [P.prob_union (hA a (Finset.mem_insert_self a s))
      (biUnion_mem P s A fun i hi => hA i (Finset.mem_insert_of_mem hi)) hdisj_a]
    rw [ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
      (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

private lemma simpleFun_isMeasurable {Ω : Type*} (P : FinAddProb Ω) (s : SimpleFun P.𝒜) :
    IsMeasurable P.𝒜 s.eval := by
  classical
  intro I _
  let atom : (Fin s.n → Bool) → Set Ω :=
    fun b => ⋂ i ∈ (Finset.univ : Finset (Fin s.n)), if b i then s.set i else (s.set i)ᶜ
  let valB : (Fin s.n → Bool) → ℝ := fun b => ∑ i : Fin s.n, if b i then s.val i else 0
  have hatom_mem : ∀ b, atom b ∈ P.𝒜 := fun b =>
    biInter_mem P Finset.univ _ fun i _ => by
      split_ifs
      · exact s.mem i
      · exact P.compl_mem (s.mem i)
  have hpre : s.eval ⁻¹' I = ⋃ b ∈ (Finset.univ.filter fun b => valB b ∈ I), atom b := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      atom, Set.mem_iInter]
    constructor
    · intro hω
      let b : Fin s.n → Bool := fun i => decide (ω ∈ s.set i)
      refine ⟨b, ?_, fun i _ => by by_cases hi : ω ∈ s.set i <;> simp [b, hi]⟩
      have hev : valB b = s.eval ω := by
        unfold SimpleFun.eval
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : ω ∈ s.set i <;> simp [b, hi]
      rwa [hev]
    · rintro ⟨b, hbI, hω⟩
      have hev : s.eval ω = valB b := by
        unfold SimpleFun.eval
        refine Finset.sum_congr rfl fun i _ => ?_
        have hωi := hω i trivial
        cases hbi : b i
        · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hωi ⊢
          exact Set.indicator_of_notMem hωi _
        · simp only [hbi, ↓reduceIte] at hωi ⊢
          exact Set.indicator_of_mem hωi _
      rwa [hev]
  rw [hpre]
  exact biUnion_mem P _ atom fun b _ => hatom_mem b

private lemma simpleFun_integral_nonneg {Ω : Type*} (P : FinAddProb Ω) (s : SimpleFun P.𝒜)
    (hs : ∀ ω, 0 ≤ s.eval ω) : 0 ≤ s.integral P := by
  classical
  let atom : (Fin s.n → Bool) → Set Ω :=
    fun b => ⋂ i ∈ (Finset.univ : Finset (Fin s.n)), if b i then s.set i else (s.set i)ᶜ
  have hatom_mem : ∀ b, atom b ∈ P.𝒜 := fun b =>
    biInter_mem P Finset.univ _ fun i _ => by
      split_ifs
      · exact s.mem i
      · exact P.compl_mem (s.mem i)
  have hatom_disj : (Set.univ : Set (Fin s.n → Bool)).PairwiseDisjoint atom := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have hex : ∃ i, b₁ i ≠ b₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    simp only [atom, Set.mem_iInter, Finset.mem_univ, forall_true_left] at h1 h2
    have h1i := h1 i
    have h2i := h2 i
    cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all
  have hset_eq : ∀ i : Fin s.n,
      s.set i = ⋃ b ∈ (Finset.univ : Finset (Fin s.n → Bool)).filter (fun b => b i = true), atom b := by
    intro i
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, atom, Set.mem_iInter]
    constructor
    · intro hω
      refine ⟨fun j => decide (ω ∈ s.set j), by simp [hω], fun j _ => ?_⟩
      by_cases hj : ω ∈ s.set j <;> simp [hj]
    · rintro ⟨b, hbi, hb⟩
      have := hb i trivial
      simpa [hbi] using this
  have hprob_set : ∀ i : Fin s.n,
      P.prob (s.set i) = ∑ b : Fin s.n → Bool, if b i = true then P.prob (atom b) else 0 := by
    intro i
    rw [hset_eq i, prob_biUnion_eq P _ atom (fun b _ => hatom_mem b)
      (hatom_disj.subset (Set.subset_univ _)), Finset.sum_filter]
  have hint_eq : s.integral P =
      ∑ b : Fin s.n → Bool, (∑ i : Fin s.n, if b i = true then s.val i else 0) * P.prob (atom b) := by
    unfold SimpleFun.integral
    simp_rw [hprob_set, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [hint_eq]
  apply Finset.sum_nonneg
  intro b _
  by_cases hne : (atom b).Nonempty
  · rcases hne with ⟨ω, hω⟩
    have hsum_eq : (∑ i : Fin s.n, if b i = true then s.val i else 0) = s.eval ω := by
      unfold SimpleFun.eval
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [atom, Set.mem_iInter, Finset.mem_univ, forall_true_left] at hω
      have hωi := hω i
      cases hbi : b i
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hωi ⊢
        rw [Set.indicator_of_notMem hωi]
      · simp only [hbi, ↓reduceIte] at hωi ⊢
        rw [Set.indicator_of_mem hωi]
    rw [hsum_eq]
    exact mul_nonneg (hs ω) (P.prob_nonneg (hatom_mem b))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, P.prob_empty, mul_zero]

private def simpleConst {Ω : Type*} (P : FinAddProb Ω) (c : ℝ) : SimpleFun P.𝒜 where
  n := 1
  val := fun _ => c
  set := fun _ => Set.univ
  mem := fun _ => univ_mem P

private lemma simpleConst_eval {Ω : Type*} (P : FinAddProb Ω) (c : ℝ) (ω : Ω) :
    (simpleConst P c).eval ω = c := by
  unfold simpleConst SimpleFun.eval
  rw [Fin.sum_univ_one]
  simp

private lemma simpleConst_integral {Ω : Type*} (P : FinAddProb Ω) (c : ℝ) :
    (simpleConst P c).integral P = c := by
  unfold simpleConst SimpleFun.integral
  rw [Fin.sum_univ_one]
  simp [P.prob_univ]

private def simpleSub {Ω : Type*} {𝒜 : Set (Set Ω)} (s₁ s₂ : SimpleFun 𝒜) : SimpleFun 𝒜 where
  n := s₁.n + s₂.n
  val := Fin.append s₁.val (fun i => -s₂.val i)
  set := Fin.append s₁.set s₂.set
  mem := fun i => by
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa [Fin.append_left] using s₁.mem j
    · intro j; simpa [Fin.append_right] using s₂.mem j

private lemma simpleSub_eval {Ω : Type*} {𝒜 : Set (Set Ω)} (s₁ s₂ : SimpleFun 𝒜) (ω : Ω) :
    (simpleSub s₁ s₂).eval ω = s₁.eval ω - s₂.eval ω := by
  unfold SimpleFun.eval simpleSub
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Set.indicator_neg, Finset.sum_neg_distrib]
  ring

private lemma simpleSub_integral {Ω : Type*} (P : FinAddProb Ω) (s₁ s₂ : SimpleFun P.𝒜) :
    (simpleSub s₁ s₂).integral P = s₁.integral P - s₂.integral P := by
  unfold SimpleFun.integral simpleSub
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib]
  ring

private def simpleAdd {Ω : Type*} {𝒜 : Set (Set Ω)} (s₁ s₂ : SimpleFun 𝒜) : SimpleFun 𝒜 where
  n := s₁.n + s₂.n
  val := Fin.append s₁.val s₂.val
  set := Fin.append s₁.set s₂.set
  mem := fun i => by
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa [Fin.append_left] using s₁.mem j
    · intro j; simpa [Fin.append_right] using s₂.mem j

private lemma simpleAdd_eval {Ω : Type*} {𝒜 : Set (Set Ω)} (s₁ s₂ : SimpleFun 𝒜) (ω : Ω) :
    (simpleAdd s₁ s₂).eval ω = s₁.eval ω + s₂.eval ω := by
  unfold SimpleFun.eval simpleAdd
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private lemma simpleAdd_integral {Ω : Type*} (P : FinAddProb Ω) (s₁ s₂ : SimpleFun P.𝒜) :
    (simpleAdd s₁ s₂).integral P = s₁.integral P + s₂.integral P := by
  unfold SimpleFun.integral simpleAdd
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private lemma simpleFun_integral_mono {Ω : Type*} (P : FinAddProb Ω) (s₁ s₂ : SimpleFun P.𝒜)
    (h : ∀ ω, s₁.eval ω ≤ s₂.eval ω) : s₁.integral P ≤ s₂.integral P := by
  have hnn : 0 ≤ (simpleSub s₂ s₁).integral P :=
    simpleFun_integral_nonneg P (simpleSub s₂ s₁) fun ω => by rw [simpleSub_eval]; linarith [h ω]
  rw [simpleSub_integral] at hnn
  linarith

private lemma bddIntegral_set_nonempty {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsBounded f) :
    {r : ℝ | ∃ s : SimpleFun P.𝒜, (∀ ω, s.eval ω ≤ f ω) ∧ r = s.integral P}.Nonempty := by
  rcases hf with ⟨C, hC⟩
  exact ⟨-C, simpleConst P (-C),
    fun ω => by rw [simpleConst_eval]; linarith [(abs_le.mp (hC ω)).1],
    (simpleConst_integral P (-C)).symm⟩

private lemma bddIntegral_set_bddAbove {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsBounded f) :
    BddAbove {r : ℝ | ∃ s : SimpleFun P.𝒜, (∀ ω, s.eval ω ≤ f ω) ∧ r = s.integral P} := by
  rcases hf with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  rintro r ⟨s, hs, rfl⟩
  have hle := simpleFun_integral_mono P s (simpleConst P C) fun ω => by
    rw [simpleConst_eval]; exact (hs ω).trans (abs_le.mp (hC ω)).2
  rwa [simpleConst_integral] at hle

private lemma simple_le_bddIntegral {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsBounded f) (s : SimpleFun P.𝒜) (hs : ∀ ω, s.eval ω ≤ f ω) :
    s.integral P ≤ bddIntegral P f :=
  le_csSup (bddIntegral_set_bddAbove P hf) ⟨s, hs, rfl⟩

private lemma bddIntegral_le_simple {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsBounded f) (s : SimpleFun P.𝒜) (hs : ∀ ω, f ω ≤ s.eval ω) :
    bddIntegral P f ≤ s.integral P := by
  refine csSup_le (bddIntegral_set_nonempty P hf) ?_
  rintro r ⟨s', hs', rfl⟩
  exact simpleFun_integral_mono P s' s fun ω => (hs' ω).trans (hs ω)

private lemma bddIntegral_eq_simple {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsBounded f) (s : SimpleFun P.𝒜) (hs : ∀ ω, s.eval ω = f ω) :
    bddIntegral P f = s.integral P :=
  le_antisymm
    (bddIntegral_le_simple P hf s fun ω => le_of_eq (hs ω).symm)
    (simple_le_bddIntegral P hf s fun ω => le_of_eq (hs ω))

private lemma bddIntegral_abs_sub_le {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsBounded f) (s : SimpleFun P.𝒜) {δ : ℝ} (hδ : ∀ ω, |f ω - s.eval ω| ≤ δ) :
    |bddIntegral P f - s.integral P| ≤ δ := by
  rw [abs_le]
  constructor
  · have hlow := simple_le_bddIntegral P hf (simpleSub s (simpleConst P δ)) fun ω => by
      rw [simpleSub_eval, simpleConst_eval]
      linarith [(abs_le.mp (hδ ω)).1]
    rw [simpleSub_integral, simpleConst_integral] at hlow
    linarith
  · have hhi := bddIntegral_le_simple P hf (simpleAdd s (simpleConst P δ)) fun ω => by
      rw [simpleAdd_eval, simpleConst_eval]
      linarith [(abs_le.mp (hδ ω)).2]
    rw [simpleAdd_integral, simpleConst_integral] at hhi
    linarith

private lemma isMeasurable_max_zero {Ω : Type*} {𝒜 : Set (Set Ω)} {f : Ω → ℝ}
    (hf : IsMeasurable 𝒜 f) : IsMeasurable 𝒜 (fun ω => max (f ω) 0) := by
  intro I hI
  by_cases h0I : (0 : ℝ) ∈ I
  · have hpre : (fun ω => max (f ω) 0) ⁻¹' I = f ⁻¹' (I ∪ Set.Iic 0) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_Iic]
      by_cases h : f ω ≤ 0
      · simp [h0I, h]
      · push Not at h
        simp [max_eq_left (le_of_lt h), not_le.mpr h]
    rw [hpre]
    apply hf
    rw [Set.ordConnected_iff]
    intro x hx y hy hxy z hz
    rcases hy with hyI | hy0
    · rcases hx with hxI | hx0
      · exact Or.inl (hI.out hxI hyI hz)
      · by_cases hz0 : z ≤ 0
        · exact Or.inr hz0
        · push Not at hz0
          exact Or.inl (hI.out h0I hyI ⟨le_of_lt hz0, hz.2⟩)
    · exact Or.inr (hz.2.trans hy0)
  · have hpre : (fun ω => max (f ω) 0) ⁻¹' I = f ⁻¹' (I ∩ Set.Ioi 0) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi]
      by_cases h : 0 < f ω
      · simp [max_eq_left (le_of_lt h), h]
      · push Not at h
        simp [max_eq_right h, h0I, not_lt.mpr h]
    rw [hpre]
    exact hf _ (hI.inter Set.ordConnected_Ioi)

private lemma isMeasurable_neg {Ω : Type*} {𝒜 : Set (Set Ω)} {f : Ω → ℝ}
    (hf : IsMeasurable 𝒜 f) : IsMeasurable 𝒜 (fun ω => -f ω) := by
  intro I hI
  have hpre : (fun ω => -f ω) ⁻¹' I = f ⁻¹' (Neg.neg ⁻¹' I) := rfl
  rw [hpre]
  apply hf
  rw [Set.ordConnected_iff]
  intro x hx y hy hxy z hz
  exact hI.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩

private lemma isMeasurable_abs {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) : IsMeasurable P.𝒜 (fun ω => |f ω|) := by
  intro I hI
  have hpre : (fun ω => |f ω|) ⁻¹' I =
      (f ⁻¹' (I ∩ Set.Ici 0)) ∪ (f ⁻¹' (Neg.neg ⁻¹' (I ∩ Set.Ici 0))) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_Ici]
    by_cases h : 0 ≤ f ω
    · rw [abs_of_nonneg h]
      constructor
      · intro hI'; exact Or.inl ⟨hI', h⟩
      · rintro (⟨hI', _⟩ | ⟨hI', hneg⟩)
        · exact hI'
        · have hf0 : f ω = 0 := by linarith
          simpa [hf0] using hI'
    · push Not at h
      rw [abs_of_neg h]
      constructor
      · intro hI'; exact Or.inr ⟨hI', by linarith⟩
      · rintro (⟨_, hge⟩ | ⟨hI', _⟩)
        · linarith
        · exact hI'
  rw [hpre]
  have hord : (I ∩ Set.Ici 0).OrdConnected := hI.inter Set.ordConnected_Ici
  exact P.union_mem (hf _ hord) (isMeasurable_neg hf _ hord)

private lemma isMeasurable_trunc_nn {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) (M : ℝ) :
    IsMeasurable P.𝒜 (fun ω => if f ω ≤ M then f ω else 0) := by
  intro I hI
  by_cases h0I : (0 : ℝ) ∈ I
  · have hpre : (fun ω => if f ω ≤ M then f ω else 0) ⁻¹' I =
        (f ⁻¹' (I ∩ Set.Iic M)) ∪ (f ⁻¹' Set.Ioi M) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
      by_cases h : f ω ≤ M
      · simp [h, not_lt.mpr h]
      · simp [h, h0I, lt_of_not_ge h]
    rw [hpre]
    exact P.union_mem (hf _ (hI.inter Set.ordConnected_Iic)) (hf _ Set.ordConnected_Ioi)
  · have hpre : (fun ω => if f ω ≤ M then f ω else 0) ⁻¹' I = f ⁻¹' (I ∩ Set.Iic M) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Iic]
      by_cases h : f ω ≤ M
      · simp [h]
      · simp [h, h0I]
    rw [hpre]
    exact hf _ (hI.inter Set.ordConnected_Iic)

private lemma nnLowerSet_nonempty {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hnn : ∀ ω, 0 ≤ f ω) : (nnLowerSet P f).Nonempty := by
  refine ⟨0, fun _ => 0, ?_, ⟨0, fun _ => by simp⟩, fun ω => ⟨le_rfl, hnn ω⟩, ?_⟩
  · intro I _
    by_cases h : (0 : ℝ) ∈ I
    · convert univ_mem P; ext ω; simp [h]
    · convert P.empty_mem; ext ω; simp [h]
  · symm
    have h0 := bddIntegral_eq_simple P (f := fun _ => (0 : ℝ)) ⟨0, fun _ => by simp⟩
      (simpleConst P 0) (fun ω => simpleConst_eval P 0 ω)
    rw [h0, simpleConst_integral]

private lemma bddAbove_nnLowerSet_of_le {Ω : Type*} (P : FinAddProb Ω) {f g : Ω → ℝ}
    (hfg : ∀ ω, f ω ≤ g ω) (hg : BddAbove (nnLowerSet P g)) : BddAbove (nnLowerSet P f) := by
  rcases hg with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rintro r ⟨h, hM, hBdd, h0, rfl⟩
  exact hB ⟨h, hM, hBdd, fun ω => ⟨(h0 ω).1, (h0 ω).2.trans (hfg ω)⟩, rfl⟩

private lemma sum_tail_le_nnIntegral {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) (hnn : ∀ ω, 0 ≤ f ω) (hbdd : BddAbove (nnLowerSet P f)) (N : ℕ) :
    ∑ k ∈ Finset.range N, P.prob {ω | ((k + 1 : ℕ) : ℝ) < f ω} ≤ nnIntegral P f := by
  classical
  let s : SimpleFun P.𝒜 :=
    { n := N
      val := fun _ => 1
      set := fun i => f ⁻¹' Set.Ioi ((i.1 + 1 : ℕ) : ℝ)
      mem := fun i => hf _ Set.ordConnected_Ioi }
  have hs_le : ∀ ω, 0 ≤ s.eval ω ∧ s.eval ω ≤ f ω := by
    intro ω
    have hev : s.eval ω = ((Finset.univ.filter (fun i : Fin N => ((i.1 + 1 : ℕ) : ℝ) < f ω)).card : ℝ) := by
      unfold SimpleFun.eval
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [s]
      by_cases h : ((i.1 + 1 : ℕ) : ℝ) < f ω
      · rw [Set.indicator_of_mem (show ω ∈ f ⁻¹' Set.Ioi ((i.1 + 1 : ℕ) : ℝ) from h), if_pos h]
      · rw [Set.indicator_of_notMem (show ω ∉ f ⁻¹' Set.Ioi ((i.1 + 1 : ℕ) : ℝ) from h), if_neg h]
    rw [hev]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    set S := Finset.univ.filter (fun i : Fin N => ((i.1 + 1 : ℕ) : ℝ) < f ω)
    by_cases hS : S.Nonempty
    · let m := S.max' hS
      have hm_lt : ((m.1 + 1 : ℕ) : ℝ) < f ω := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      have hcard_le : S.card ≤ m.1 + 1 := by
        have hsub : S.image Fin.val ⊆ Finset.range (m.1 + 1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rw [Finset.mem_range]
          exact Nat.lt_succ_of_le (Finset.le_max' S j hj)
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective S Fin.val_injective, Finset.card_range] at h1
        exact h1
      have hcast : (S.card : ℝ) ≤ ((m.1 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      simp [hS, hnn ω]
  have hs_bdd : IsBounded s.eval := by
    refine ⟨N, fun ω => ?_⟩
    rw [abs_of_nonneg (hs_le ω).1]
    unfold SimpleFun.eval
    calc
      ∑ i : Fin N, (s.set i).indicator (fun _ => (1 : ℝ)) ω
        ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          by_cases h : ω ∈ s.set i <;> simp [h]
      _ = N := by simp
  have hint_eq : s.integral P = ∑ k ∈ Finset.range N, P.prob {ω | ((k + 1 : ℕ) : ℝ) < f ω} := by
    unfold SimpleFun.integral
    simp only [s, one_mul]
    rw [← Fin.sum_univ_eq_sum_range (fun k => P.prob {ω | ((k + 1 : ℕ) : ℝ) < f ω}) N]
    rfl
  rw [← hint_eq, ← bddIntegral_eq_simple P hs_bdd s (fun _ => rfl)]
  exact le_csSup hbdd ⟨s.eval, simpleFun_isMeasurable P s, hs_bdd, hs_le, rfl⟩

private lemma tail_summable {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) (hnn : ∀ ω, 0 ≤ f ω) (hbdd : BddAbove (nnLowerSet P f)) :
    Summable (fun k : ℕ => P.prob {ω | (k : ℝ) < f ω}) := by
  have hs1 : Summable (fun k : ℕ => P.prob {ω | ((k + 1 : ℕ) : ℝ) < f ω}) :=
    summable_of_sum_range_le
      (fun k => P.prob_nonneg (hf _ Set.ordConnected_Ioi))
      (sum_tail_le_nnIntegral P hf hnn hbdd)
  exact (summable_nat_add_iff 1).mp hs1

private lemma tail_mul_small {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) (hnn : ∀ ω, 0 ≤ f ω) (hbdd : BddAbove (nnLowerSet P f))
    {α : ℝ} (hα : 0 < α) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → (n : ℝ) * P.prob {ω | (n : ℝ) < f ω} ≤ α := by
  let t : ℕ → ℝ := fun k => P.prob {ω | (k : ℝ) < f ω}
  have hsum : Summable t := tail_summable P hf hnn hbdd
  have hanti : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → t k₂ ≤ t k₁ := fun k₁ k₂ hle =>
    prob_mono P (hf _ Set.ordConnected_Ioi) (hf _ Set.ordConnected_Ioi) fun ω hω => by
      change (k₁ : ℝ) < f ω
      exact lt_of_le_of_lt (Nat.cast_le.mpr hle) hω
  have htend := hsum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  rcases htend (α / 2) (by linarith) with ⟨N₀, hN₀⟩
  refine ⟨2 * N₀ + 2, fun n hn => ?_⟩
  let m := n / 2
  have hm : N₀ ≤ m := by omega
  have h1 := hN₀ m hm
  rw [Real.dist_eq, abs_lt] at h1
  have hsum_le_tsum : ∑ k ∈ Finset.range n, t k ≤ ∑' k, t k :=
    hsum.sum_le_tsum (Finset.range n) (fun k _ => P.prob_nonneg (hf _ Set.ordConnected_Ioi))
  have hico : ∑ k ∈ Finset.Ico m n, t k = (∑ k ∈ Finset.range n, t k) - (∑ k ∈ Finset.range m, t k) := by
    have hsplit : Finset.range m ∪ Finset.Ico m n = Finset.range n := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m n) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
    rw [← hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  have hico_lt : ∑ k ∈ Finset.Ico m n, t k < α / 2 := by
    rw [hico]; linarith
  have hlow : ((n - m : ℕ) : ℝ) * t n ≤ ∑ k ∈ Finset.Ico m n, t k := by
    calc
      ((n - m : ℕ) : ℝ) * t n = ∑ _ ∈ Finset.Ico m n, t n := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico m n, t k := Finset.sum_le_sum fun k hk =>
        hanti k n (le_of_lt (Finset.mem_Ico.mp hk).2)
  have htn_nn : 0 ≤ t n := P.prob_nonneg (hf _ Set.ordConnected_Ioi)
  have h2nm : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - m) := by omega
    exact_mod_cast this
  have hmul : (n : ℝ) * t n ≤ 2 * (((n - m : ℕ) : ℝ) * t n) := by nlinarith
  linarith

private lemma tail_cesaro_small {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) (hnn : ∀ ω, 0 ≤ f ω) (hbdd : BddAbove (nnLowerSet P f))
    {α : ℝ} (hα : 0 < α) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → 1 ≤ n →
      (∑ k ∈ Finset.range n, ((2 * k + 3 : ℕ) : ℝ) * P.prob {ω | (k : ℝ) < f ω}) / (n : ℝ) ≤ α := by
  let t : ℕ → ℝ := fun k => P.prob {ω | (k : ℝ) < f ω}
  have hsum : Summable t := tail_summable P hf hnn hbdd
  have htend := hsum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  rcases htend (α / 6) (by linarith) with ⟨M, hM⟩
  let C : ℝ := ∑ k ∈ Finset.range M, ((2 * k + 3 : ℕ) : ℝ) * t k
  rcases exists_nat_gt (2 * C / α) with ⟨N₁, hN₁⟩
  refine ⟨max (max M 3) N₁, fun n hn hn1 => ?_⟩
  have hMn : M ≤ n := (le_max_left M 3).trans ((le_max_left _ N₁).trans hn)
  have h3n : 3 ≤ n := (le_max_right M 3).trans ((le_max_left _ N₁).trans hn)
  have hN1n : N₁ ≤ n := (le_max_right _ N₁).trans hn
  have hsplit : Finset.range n = Finset.range M ∪ Finset.Ico M n := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range M) (Finset.Ico M n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail_lt : ∑ k ∈ Finset.Ico M n, t k < α / 6 := by
    have h1 := hM M le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    have hle : ∑ k ∈ Finset.range n, t k ≤ ∑' k, t k :=
      hsum.sum_le_tsum (Finset.range n) (fun k _ => P.prob_nonneg (hf _ Set.ordConnected_Ioi))
    have hico : ∑ k ∈ Finset.Ico M n, t k = (∑ k ∈ Finset.range n, t k) - ∑ k ∈ Finset.range M, t k := by
      rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    linarith
  have h2 : ∑ k ∈ Finset.Ico M n, ((2 * k + 3 : ℕ) : ℝ) * t k ≤ (3 * (n : ℝ)) * ∑ k ∈ Finset.Ico M n, t k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkn : k < n := (Finset.mem_Ico.mp hk).2
    have hcoeff : ((2 * k + 3 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
      have : 2 * k + 3 ≤ 3 * n := by omega
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hcoeff (P.prob_nonneg (hf _ Set.ordConnected_Ioi))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_div : C / (n : ℝ) ≤ α / 2 := by
    have hgt : 2 * C / α < (n : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN1n)
    have hmul : 2 * C < (n : ℝ) * α := (div_lt_iff₀ hα).mp hgt
    rw [div_le_iff₀ hn_pos]
    linarith
  rw [add_div]
  have h3 : (∑ k ∈ Finset.Ico M n, ((2 * k + 3 : ℕ) : ℝ) * t k) / (n : ℝ) ≤ α / 2 := by
    rw [div_le_iff₀ hn_pos]
    nlinarith
  linarith

private lemma nnIntegral_trunc_approx {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) (hnn : ∀ ω, 0 ≤ f ω) (hbdd : BddAbove (nnLowerSet P f))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      nnIntegral P f - γ ≤ bddIntegral P (fun ω => if f ω ≤ (n : ℝ) then f ω else 0) ∧
      bddIntegral P (fun ω => if f ω ≤ (n : ℝ) then f ω else 0) ≤ nnIntegral P f := by
  have hlt : nnIntegral P f - γ / 3 < sSup (nnLowerSet P f) := by unfold nnIntegral; linarith
  rcases exists_lt_of_lt_csSup (nnLowerSet_nonempty P hnn) hlt with
    ⟨r, ⟨g, hgM, ⟨C, hC⟩, hg0, rfl⟩, hr⟩
  rcases tail_mul_small P hf hnn hbdd (α := γ / 3) (by linarith) with ⟨N₁, hN₁⟩
  rcases exists_nat_ge (max C 0) with ⟨N₂, hN₂⟩
  refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hnN1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have hnN2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have hn1 : 1 ≤ n := (le_max_right _ 1).trans hn
  let fn : Ω → ℝ := fun ω => if f ω ≤ (n : ℝ) then f ω else 0
  have hfn_le : ∀ ω, 0 ≤ fn ω ∧ fn ω ≤ f ω := fun ω => by
    dsimp only [fn]; split_ifs
    · exact ⟨hnn ω, le_rfl⟩
    · exact ⟨le_rfl, hnn ω⟩
  have hfn_bdd : IsBounded fn := ⟨n, fun ω => by
    rw [abs_of_nonneg (hfn_le ω).1]
    dsimp only [fn]; split_ifs with h
    · exact h
    · exact Nat.cast_nonneg n⟩
  have hupper : bddIntegral P fn ≤ nnIntegral P f :=
    le_csSup hbdd ⟨fn, isMeasurable_trunc_nn P hf (n : ℝ), hfn_bdd, hfn_le, rfl⟩
  refine ⟨?_, hupper⟩
  rcases exists_nat_gt ((n : ℝ) / (γ / 3)) with ⟨K, hK⟩
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) < (n : ℝ) / (γ / 3) := by positivity
    have : (0 : ℝ) < (K : ℝ) := lt_trans this hK
    have : 0 < K := Nat.cast_pos.mp this
    omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : (n : ℝ) / (K : ℝ) ≤ γ / 3 := by
    have h1 : (n : ℝ) < (K : ℝ) * (γ / 3) := (div_lt_iff₀ (by linarith : (0 : ℝ) < γ / 3)).mp hK
    rw [div_le_iff₀ hK_pos]
    linarith
  let u : SimpleFun P.𝒜 :=
    { n := K
      val := fun j => (((j.1 + 1 : ℕ) : ℝ) * (n : ℝ)) / (K : ℝ)
      set := fun j =>
        if j.1 + 1 = K then f ⁻¹' Set.Icc (((j.1 : ℕ) : ℝ) * (n : ℝ) / (K : ℝ)) (n : ℝ)
        else f ⁻¹' Set.Ico (((j.1 : ℕ) : ℝ) * (n : ℝ) / (K : ℝ))
          ((((j.1 + 1 : ℕ) : ℝ) * (n : ℝ)) / (K : ℝ))
      mem := fun j => by
        split_ifs
        · exact hf _ Set.ordConnected_Icc
        · exact hf _ Set.ordConnected_Ico }
  have hu_bound : ∀ ω, fn ω ≤ u.eval ω ∧ u.eval ω ≤ fn ω + γ / 3 := by
    intro ω
    by_cases hfn_pos : f ω ≤ (n : ℝ)
    · have hnonneg : 0 ≤ f ω := hnn ω
      let idx : ℕ := min (K - 1) ⌊f ω * (K : ℝ) / (n : ℝ)⌋₊
      have hidx_lt : idx < K := by omega
      let j₀ : Fin K := ⟨idx, hidx_lt⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj₀_mem : ω ∈ u.set j₀ := by
        dsimp only [u, j₀]
        by_cases hlast : idx + 1 = K
        · simp only [hlast, ↓reduceIte, Set.mem_preimage, Set.mem_Icc]
          refine ⟨?_, hfn_pos⟩
          have hle_fl : idx ≤ ⌊f ω * (K : ℝ) / (n : ℝ)⌋₊ := Nat.min_le_right _ _
          have h1 : (idx : ℝ) ≤ f ω * (K : ℝ) / (n : ℝ) :=
            (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le (by positivity))
          rw [div_le_iff₀ hK_pos]
          have h2 := (le_div_iff₀ hn_pos).mp h1
          linarith
        · simp only [hlast, ↓reduceIte, Set.mem_preimage, Set.mem_Ico]
          have hidx_eq : idx = ⌊f ω * (K : ℝ) / (n : ℝ)⌋₊ := by
            have hlt : min (K - 1) ⌊f ω * (K : ℝ) / (n : ℝ)⌋₊ < K - 1 := by omega
            exact Nat.min_eq_right (by omega)
          constructor
          · have h1 : (idx : ℝ) ≤ f ω * (K : ℝ) / (n : ℝ) := by
              rw [hidx_eq]; exact Nat.floor_le (by positivity)
            rw [div_le_iff₀ hK_pos]
            have h2 := (le_div_iff₀ hn_pos).mp h1
            linarith
          · have h1 : f ω * (K : ℝ) / (n : ℝ) < ((idx + 1 : ℕ) : ℝ) := by
              rw [hidx_eq]; push_cast; exact Nat.lt_floor_add_one _
            rw [lt_div_iff₀ hK_pos]
            have h2 := (div_lt_iff₀ hn_pos).mp h1
            linarith
      have hunique : ∀ j : Fin K, ω ∈ u.set j → j = j₀ := by
        intro j hj
        by_contra hne
        have hval_ne : j.1 ≠ j₀.1 := fun h => hne (Fin.ext h)
        have hlt_or : j.1 < j₀.1 ∨ j₀.1 < j.1 := Nat.lt_or_gt_of_ne hval_ne
        rcases hlt_or with hlt | hlt
        · have hj_not_last : j.1 + 1 ≠ K := by omega
          simp only [u, hj_not_last, ↓reduceIte, Set.mem_preimage, Set.mem_Ico] at hj
          have hj₀_lo : ((j₀.1 : ℕ) : ℝ) * (n : ℝ) / (K : ℝ) ≤ f ω := by
            dsimp only [u] at hj₀_mem
            split_ifs at hj₀_mem <;> exact hj₀_mem.1
          have hcmp : (((j.1 + 1 : ℕ) : ℝ) * (n : ℝ)) / (K : ℝ) ≤ ((j₀.1 : ℕ) : ℝ) * (n : ℝ) / (K : ℝ) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hK_pos)
            apply mul_le_mul_of_nonneg_right _ (le_of_lt hn_pos)
            exact Nat.cast_le.mpr (by omega)
          linarith [hj.2]
        · have hj₀_not_last : j₀.1 + 1 ≠ K := by omega
          simp only [u, hj₀_not_last, ↓reduceIte, Set.mem_preimage, Set.mem_Ico] at hj₀_mem
          have hj_lo : ((j.1 : ℕ) : ℝ) * (n : ℝ) / (K : ℝ) ≤ f ω := by
            dsimp only [u] at hj
            split_ifs at hj <;> exact hj.1
          have hcmp : (((j₀.1 + 1 : ℕ) : ℝ) * (n : ℝ)) / (K : ℝ) ≤ ((j.1 : ℕ) : ℝ) * (n : ℝ) / (K : ℝ) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hK_pos)
            apply mul_le_mul_of_nonneg_right _ (le_of_lt hn_pos)
            exact Nat.cast_le.mpr (by omega)
          linarith [hj₀_mem.2]
      have hev : u.eval ω = u.val j₀ := by
        unfold SimpleFun.eval
        rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem hj₀_mem _
        · intro j _ hne
          exact Set.indicator_of_notMem (fun h => hne (hunique j h)) _
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hev]
      have hfn_eq : fn ω = f ω := if_pos hfn_pos
      rw [hfn_eq]
      have hlo : ((j₀.1 : ℕ) : ℝ) * (n : ℝ) / (K : ℝ) ≤ f ω := by
        dsimp only [u] at hj₀_mem
        split_ifs at hj₀_mem <;> exact hj₀_mem.1
      have hhi : f ω ≤ (((j₀.1 + 1 : ℕ) : ℝ) * (n : ℝ)) / (K : ℝ) := by
        dsimp only [u] at hj₀_mem
        split_ifs at hj₀_mem with hlast
        · have hKeq : ((j₀.1 + 1 : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast hlast
          rw [hKeq, mul_div_cancel_left₀ _ (ne_of_gt hK_pos)]
          exact hj₀_mem.2
        · exact le_of_lt hj₀_mem.2
      have hdiff : (((j₀.1 + 1 : ℕ) : ℝ) * (n : ℝ)) / (K : ℝ) -
          ((j₀.1 : ℕ) : ℝ) * (n : ℝ) / (K : ℝ) = (n : ℝ) / (K : ℝ) := by
        push_cast; ring
      exact ⟨hhi, by linarith⟩
    · have hfn_eq : fn ω = 0 := if_neg hfn_pos
      have hu0 : u.eval ω = 0 := by
        unfold SimpleFun.eval
        apply Finset.sum_eq_zero
        intro j _
        apply Set.indicator_of_notMem
        intro hmem
        have hjlt : j.1 < K := j.2
        dsimp only [u] at hmem
        split_ifs at hmem with hlast
        · exact hfn_pos hmem.2
        · have hjle : (((j.1 + 1 : ℕ) : ℝ) * (n : ℝ)) / (K : ℝ) ≤ (n : ℝ) := by
            rw [div_le_iff₀ hK_pos]
            have : ((j.1 + 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (by omega)
            nlinarith
          exact hfn_pos (le_of_lt (lt_of_lt_of_le hmem.2 hjle))
      rw [hfn_eq, hu0]
      exact ⟨le_rfl, by linarith⟩
  let tailFun : SimpleFun P.𝒜 :=
    { n := 1
      val := fun _ => (n : ℝ)
      set := fun _ => f ⁻¹' Set.Ioi (n : ℝ)
      mem := fun _ => hf _ Set.ordConnected_Ioi }
  have hg_le : ∀ ω, g ω ≤ (simpleAdd u tailFun).eval ω := by
    intro ω
    rw [simpleAdd_eval]
    have ht : tailFun.eval ω = (f ⁻¹' Set.Ioi (n : ℝ)).indicator (fun _ => (n : ℝ)) ω := by
      simp [tailFun, SimpleFun.eval]
    rw [ht]
    by_cases hfn_pos : f ω ≤ (n : ℝ)
    · have h1 : g ω ≤ fn ω := by dsimp only [fn]; rw [if_pos hfn_pos]; exact (hg0 ω).2
      have h2 : 0 ≤ (f ⁻¹' Set.Ioi (n : ℝ)).indicator (fun _ => (n : ℝ)) ω := by
        by_cases h : ω ∈ f ⁻¹' Set.Ioi (n : ℝ) <;> simp [h]
      linarith [(hu_bound ω).1]
    · have hgt : (n : ℝ) < f ω := lt_of_not_ge hfn_pos
      have h1 : g ω ≤ (n : ℝ) := by
        have hC_le : C ≤ (n : ℝ) :=
          (le_max_left C 0).trans (hN₂.trans (Nat.cast_le.mpr hnN2))
        exact (abs_le.mp (hC ω)).2.trans hC_le
      have h2 : (f ⁻¹' Set.Ioi (n : ℝ)).indicator (fun _ => (n : ℝ)) ω = (n : ℝ) :=
        Set.indicator_of_mem (show ω ∈ f ⁻¹' Set.Ioi (n : ℝ) from hgt) _
      have h3 : 0 ≤ u.eval ω := (hfn_le ω).1.trans (hu_bound ω).1
      linarith
  have hbg_le : bddIntegral P g ≤ u.integral P + (n : ℝ) * P.prob {ω | (n : ℝ) < f ω} := by
    have h := bddIntegral_le_simple P ⟨C, hC⟩ (simpleAdd u tailFun) hg_le
    rw [simpleAdd_integral] at h
    have ht_int : tailFun.integral P = (n : ℝ) * P.prob {ω | (n : ℝ) < f ω} := by
      unfold SimpleFun.integral tailFun
      rw [Fin.sum_univ_one]
      rfl
    linarith
  have hu_le_fn : u.integral P - γ / 3 ≤ bddIntegral P fn := by
    have h := simple_le_bddIntegral P hfn_bdd (simpleSub u (simpleConst P (γ / 3))) fun ω => by
      rw [simpleSub_eval, simpleConst_eval]
      linarith [(hu_bound ω).2]
    rw [simpleSub_integral, simpleConst_integral] at h
    exact h
  have htail_le : (n : ℝ) * P.prob {ω | (n : ℝ) < f ω} ≤ γ / 3 := hN₁ n hnN1
  linarith

private lemma algebraic_chebyshev {n M : ℕ} (hn : 1 ≤ n)
    (v p : Fin M → ℝ) (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : Fin M, p a = 1)
    {η : ℝ} (hη : 0 < η) :
    let m := ∑ a : Fin M, v a * p a
    let Bad : Finset (Fin n → Fin M) :=
      Finset.univ.filter (fun c => η ≤ |(∑ i : Fin n, v (c i)) / (n : ℝ) - m|)
    ∑ c ∈ Bad, (∏ i : Fin n, p (c i)) ≤
      (∑ a : Fin M, (v a - m) ^ 2 * p a) / ((n : ℝ) * η ^ 2) := by
  intro m Bad
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmean0 : ∑ a : Fin M, (v a - m) * p a = 0 := by
    have : ∑ a : Fin M, (v a - m) * p a = (∑ a : Fin M, v a * p a) - m * (∑ a : Fin M, p a) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [this, hp_sum, mul_one, sub_self]
  let d : Fin M → ℝ := fun a => v a - m
  have hmarkov : η ^ 2 * ∑ c ∈ Bad, (∏ i : Fin n, p (c i)) ≤
      ∑ c : Fin n → Fin M, ((∑ i : Fin n, d (c i)) / (n : ℝ)) ^ 2 * (∏ i : Fin n, p (c i)) := by
    rw [Finset.mul_sum]
    calc
      ∑ c ∈ Bad, η ^ 2 * (∏ i : Fin n, p (c i))
        ≤ ∑ c ∈ Bad, ((∑ i : Fin n, d (c i)) / (n : ℝ)) ^ 2 * (∏ i : Fin n, p (c i)) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hprob_nn : 0 ≤ ∏ i : Fin n, p (c i) := Finset.prod_nonneg fun i _ => hp_nn (c i)
          apply mul_le_mul_of_nonneg_right _ hprob_nn
          have hc_ge : η ≤ |(∑ i : Fin n, v (c i)) / (n : ℝ) - m| := (Finset.mem_filter.mp hc).2
          have hrew : (∑ i : Fin n, v (c i)) / (n : ℝ) - m = (∑ i : Fin n, d (c i)) / (n : ℝ) := by
            simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            field_simp
          rw [hrew] at hc_ge
          have hsq : η ^ 2 ≤ |(∑ i : Fin n, d (c i)) / (n : ℝ)| ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hη) hc_ge 2
          rwa [sq_abs] at hsq
      _ ≤ ∑ c : Fin n → Fin M, ((∑ i : Fin n, d (c i)) / (n : ℝ)) ^ 2 * (∏ i : Fin n, p (c i)) :=
          Finset.sum_le_univ_sum_of_nonneg fun c =>
            mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => hp_nn (c i))
  have hvar : ∑ c : Fin n → Fin M, ((∑ i : Fin n, d (c i)) / (n : ℝ)) ^ 2 * (∏ i : Fin n, p (c i)) =
      (∑ a : Fin M, d a ^ 2 * p a) / (n : ℝ) := by
    have hfactor : ∀ c : Fin n → Fin M,
        ((∑ i : Fin n, d (c i)) / (n : ℝ)) ^ 2 * (∏ k : Fin n, p (c k)) =
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
          (d (c i) * d (c j) * ∏ k : Fin n, p (c k)) := by
      intro c
      rw [div_pow, sq (∑ i : Fin n, d (c i)), Finset.sum_mul_sum]
      simp_rw [← Finset.sum_mul]
      ring
    simp_rw [hfactor, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ i : Fin n,
        ∑ c : Fin n → Fin M, ∑ j : Fin n, (d (c i) * d (c j) * ∏ k : Fin n, p (c k)) =
        ∑ j : Fin n, ∑ c : Fin n → Fin M, (d (c i) * d (c j) * ∏ k : Fin n, p (c k)) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    have hpair : ∀ i j : Fin n,
        ∑ c : Fin n → Fin M, (d (c i) * d (c j) * ∏ k : Fin n, p (c k)) =
        if i = j then ∑ a : Fin M, d a ^ 2 * p a else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        let f : Fin n → Fin M → ℝ := fun k a => if k = i then d a ^ 2 * p a else p a
        have hterm : ∀ c : Fin n → Fin M,
            d (c i) * d (c i) * ∏ k : Fin n, p (c k) = ∏ k : Fin n, f k (c k) := by
          intro c
          dsimp only [f]
          have h1 := (Finset.mul_prod_erase Finset.univ (fun k => p (c k)) (Finset.mem_univ i)).symm
          have h2 := (Finset.mul_prod_erase Finset.univ
            (fun k => if k = i then d (c k) ^ 2 * p (c k) else p (c k)) (Finset.mem_univ i)).symm
          have herase : ∏ k ∈ Finset.univ.erase i, (if k = i then d (c k) ^ 2 * p (c k) else p (c k)) =
              ∏ k ∈ Finset.univ.erase i, p (c k) :=
            Finset.prod_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
          rw [h1, h2, herase, if_pos rfl]
          ring
        simp_rw [hterm]
        rw [← Fintype.prod_sum f, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest : ∏ k ∈ Finset.univ.erase i, ∑ a : Fin M, f k a = 1 :=
          Finset.prod_eq_one fun k hk => by simp [f, Finset.ne_of_mem_erase hk, hp_sum]
        rw [hrest, mul_one]
        simp [f]
      · rw [if_neg hij]
        let f : Fin n → Fin M → ℝ := fun k a =>
          if k = i then d a * p a else if k = j then d a * p a else p a
        have hterm : ∀ c : Fin n → Fin M,
            d (c i) * d (c j) * ∏ k : Fin n, p (c k) = ∏ k : Fin n, f k (c k) := by
          intro c
          dsimp only [f]
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          have h1 : ∏ k : Fin n, p (c k) =
              p (c i) * (p (c j) * ∏ k ∈ (Finset.univ.erase i).erase j, p (c k)) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun k => p (c k)) (Finset.mem_univ i),
                ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => p (c k)) hj_mem]
          have h2 : ∏ k : Fin n, (if k = i then d (c k) * p (c k)
              else if k = j then d (c k) * p (c k) else p (c k)) =
              (d (c i) * p (c i)) * ((d (c j) * p (c j)) *
                ∏ k ∈ (Finset.univ.erase i).erase j, p (c k)) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
            have herase : ∏ k ∈ (Finset.univ.erase i).erase j,
                (if k = i then d (c k) * p (c k) else if k = j then d (c k) * p (c k) else p (c k)) =
                ∏ k ∈ (Finset.univ.erase i).erase j, p (c k) := by
              refine Finset.prod_congr rfl fun k hk => ?_
              have hkj : k ≠ j := Finset.ne_of_mem_erase hk
              have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
              rw [if_neg hki, if_neg hkj]
            rw [herase, if_pos rfl, if_neg (Ne.symm hij), if_pos rfl]
          rw [h1, h2]
          ring
        simp_rw [hterm]
        rw [← Fintype.prod_sum f]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [f, d, hmean0]
    simp only [hpair, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hvar] at hmarkov
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  rw [le_div_iff₀ (mul_pos hn_pos hη2)]
  have h1 := (le_div_iff₀ hn_pos).mp hmarkov
  have hmul_eq : (∑ c ∈ Bad, ∏ i : Fin n, p (c i)) * ((n : ℝ) * η ^ 2) =
      η ^ 2 * (∑ c ∈ Bad, ∏ i : Fin n, p (c i)) * (n : ℝ) := by ring
  rw [hmul_eq]
  exact h1

private noncomputable def gridA (n L : ℕ) (j : Fin (2 * n * L + 2)) : ℝ :=
  -(n : ℝ) + (j.1 : ℝ) / (L : ℝ)

private noncomputable def gridB (n L : ℕ) (j : Fin (2 * n * L + 2)) : ℝ :=
  -(n : ℝ) + ((j.1 + 1 : ℕ) : ℝ) / (L : ℝ)

private def gridI (n L : ℕ) (j : Fin (2 * n * L + 2)) : Set ℝ :=
  if j.1 < 2 * n * L then
    (if j.1 + 1 = 2 * n * L then Set.Icc (gridA n L j) (gridB n L j)
     else Set.Ico (gridA n L j) (gridB n L j))
  else if j.1 = 2 * n * L then Set.Iio (-(n : ℝ))
  else Set.Ioi (n : ℝ)

private noncomputable def gridV (n L : ℕ) (j : Fin (2 * n * L + 2)) : ℝ :=
  if j.1 < 2 * n * L then gridA n L j else 0

private lemma gridI_ord (n L : ℕ) (j : Fin (2 * n * L + 2)) : (gridI n L j).OrdConnected := by
  unfold gridI
  split_ifs
  · exact Set.ordConnected_Icc
  · exact Set.ordConnected_Ico
  · exact Set.ordConnected_Iio
  · exact Set.ordConnected_Ioi

private lemma gridB_last (n L : ℕ) (hL : 1 ≤ L) (j : Fin (2 * n * L + 2))
    (hj : j.1 + 1 = 2 * n * L) : gridB n L j = (n : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold gridB
  have hKcast : ((j.1 + 1 : ℕ) : ℝ) = 2 * (n : ℝ) * (L : ℝ) := by
    rw [hj]; push_cast; ring
  rw [hKcast, mul_div_cancel_right₀ _ (ne_of_gt hL_pos)]
  ring

private lemma gridI_disj (n L : ℕ) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    Pairwise (fun j₁ j₂ : Fin (2 * n * L + 2) => Disjoint (gridI n L j₁) (gridI n L j₂)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos_nat : 1 ≤ 2 * n * L := by nlinarith
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  intro x h1 h2
  have hne_val : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
  have hbound : ∀ j : Fin (2 * n * L + 2), j.1 < 2 * n * L → x ∈ gridI n L j →
      -(n : ℝ) ≤ x ∧ x ≤ (n : ℝ) := by
    intro j hj hmem
    unfold gridI at hmem
    rw [if_pos hj] at hmem
    have ha_ge : -(n : ℝ) ≤ gridA n L j := by
      unfold gridA
      have hnn_div : (0 : ℝ) ≤ (j.1 : ℝ) / (L : ℝ) := by positivity
      linarith
    have hb_le : gridB n L j ≤ (n : ℝ) := by
      unfold gridB
      have : ((j.1 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) * (L : ℝ) := by
        have : j.1 + 1 ≤ 2 * n * L := by omega
        exact_mod_cast this
      have : ((j.1 + 1 : ℕ) : ℝ) / (L : ℝ) ≤ 2 * (n : ℝ) := by
        rw [div_le_iff₀ hL_pos]; linarith
      linarith
    split_ifs at hmem with hlast
    · exact ⟨ha_ge.trans hmem.1, hmem.2.trans hb_le⟩
    · exact ⟨ha_ge.trans hmem.1, (le_of_lt hmem.2).trans hb_le⟩
  by_cases h1K : j₁.1 < 2 * n * L <;> by_cases h2K : j₂.1 < 2 * n * L
  · unfold gridI at h1 h2
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hlt
    · have h1notlast : j₁.1 + 1 ≠ 2 * n * L := by omega
      rw [if_pos h1K, if_neg h1notlast] at h1
      rw [if_pos h2K] at h2
      have h2lo : gridA n L j₂ ≤ x := by split_ifs at h2 <;> exact h2.1
      have hba : gridB n L j₁ ≤ gridA n L j₂ := by
        unfold gridA gridB
        have : ((j₁.1 + 1 : ℕ) : ℝ) ≤ (j₂.1 : ℝ) := Nat.cast_le.mpr (by omega)
        linarith [div_le_div_of_nonneg_right this (le_of_lt hL_pos)]
      linarith [h1.2]
    · have h2notlast : j₂.1 + 1 ≠ 2 * n * L := by omega
      rw [if_pos h2K, if_neg h2notlast] at h2
      rw [if_pos h1K] at h1
      have h1lo : gridA n L j₁ ≤ x := by split_ifs at h1 <;> exact h1.1
      have hba : gridB n L j₂ ≤ gridA n L j₁ := by
        unfold gridA gridB
        have : ((j₂.1 + 1 : ℕ) : ℝ) ≤ (j₁.1 : ℝ) := Nat.cast_le.mpr (by omega)
        linarith [div_le_div_of_nonneg_right this (le_of_lt hL_pos)]
      linarith [h2.2]
  · have hb1 := hbound j₁ h1K h1
    unfold gridI at h2
    rw [if_neg h2K] at h2
    split_ifs at h2 with h2eq
    · exact not_lt_of_ge hb1.1 h2
    · exact not_lt_of_ge hb1.2 h2
  · have hb2 := hbound j₂ h2K h2
    unfold gridI at h1
    rw [if_neg h1K] at h1
    split_ifs at h1 with h1eq
    · exact not_lt_of_ge hb2.1 h1
    · exact not_lt_of_ge hb2.2 h1
  · unfold gridI at h1 h2
    rw [if_neg h1K] at h1
    rw [if_neg h2K] at h2
    have hcases : (j₁.1 = 2 * n * L ∧ j₂.1 = 2 * n * L + 1) ∨
        (j₁.1 = 2 * n * L + 1 ∧ j₂.1 = 2 * n * L) := by omega
    rcases hcases with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · simp only [r1, ↓reduceIte, Set.mem_Iio] at h1
      have h2ne : j₂.1 ≠ 2 * n * L := by omega
      simp only [h2ne, ↓reduceIte, Set.mem_Ioi] at h2
      linarith
    · simp only [r2, ↓reduceIte, Set.mem_Iio] at h2
      have h1ne : j₁.1 ≠ 2 * n * L := by omega
      simp only [h1ne, ↓reduceIte, Set.mem_Ioi] at h1
      linarith

private lemma gridI_cover (n L : ℕ) (hn : 1 ≤ n) (hL : 1 ≤ L) (x : ℝ) :
    ∃ j : Fin (2 * n * L + 2), x ∈ gridI n L j := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos_nat : 1 ≤ 2 * n * L := by nlinarith
  by_cases hlo : x < -(n : ℝ)
  · refine ⟨⟨2 * n * L, by omega⟩, ?_⟩
    simp [gridI, hlo]
  · by_cases hhi : (n : ℝ) < x
    · refine ⟨⟨2 * n * L + 1, by omega⟩, ?_⟩
      simp [gridI, hhi]
    · push Not at hlo hhi
      let idx : ℕ := min (2 * n * L - 1) ⌊(x + (n : ℝ)) * (L : ℝ)⌋₊
      have hidx_lt : idx < 2 * n * L := by omega
      refine ⟨⟨idx, by omega⟩, ?_⟩
      unfold gridI
      rw [if_pos hidx_lt]
      by_cases hlast : idx + 1 = 2 * n * L
      · rw [if_pos hlast]
        refine ⟨?_, ?_⟩
        · unfold gridA
          have hle : idx ≤ ⌊(x + (n : ℝ)) * (L : ℝ)⌋₊ := Nat.min_le_right _ _
          have h1 : (idx : ℝ) ≤ (x + (n : ℝ)) * (L : ℝ) :=
            (Nat.cast_le.mpr hle).trans (Nat.floor_le (by nlinarith))
          have h2 := (div_le_iff₀ hL_pos).mpr h1
          linarith
        · rw [gridB_last n L hL ⟨idx, by omega⟩ hlast]; exact hhi
      · rw [if_neg hlast]
        have hidx_eq : idx = ⌊(x + (n : ℝ)) * (L : ℝ)⌋₊ := by
          have hlt : min (2 * n * L - 1) ⌊(x + (n : ℝ)) * (L : ℝ)⌋₊ < 2 * n * L - 1 := by omega
          exact Nat.min_eq_right (by omega)
        refine ⟨?_, ?_⟩
        · unfold gridA
          have h1 : (idx : ℝ) ≤ (x + (n : ℝ)) * (L : ℝ) := by
            rw [hidx_eq]; exact Nat.floor_le (by nlinarith)
          have h2 := (div_le_iff₀ hL_pos).mpr h1
          linarith
        · unfold gridB
          have h1 : (x + (n : ℝ)) * (L : ℝ) < ((idx + 1 : ℕ) : ℝ) := by
            rw [hidx_eq]; push_cast; exact Nat.lt_floor_add_one _
          have h2 := (lt_div_iff₀ hL_pos).mpr h1
          linarith

private lemma gridV_in (n L : ℕ) (hL : 1 ≤ L) (j : Fin (2 * n * L + 2)) (x : ℝ)
    (hj : j.1 < 2 * n * L) (hx : x ∈ gridI n L j) :
    gridV n L j ≤ x ∧ x ≤ gridV n L j + 1 / (L : ℝ) ∧ |x| ≤ (n : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv_eq : gridV n L j = gridA n L j := if_pos hj
  unfold gridI at hx
  rw [if_pos hj] at hx
  have hba : gridB n L j = gridA n L j + 1 / (L : ℝ) := by
    unfold gridA gridB; push_cast; ring
  have ha_ge : -(n : ℝ) ≤ gridA n L j := by
    unfold gridA
    have hnn_div : (0 : ℝ) ≤ (j.1 : ℝ) / (L : ℝ) := by positivity
    linarith
  have hb_le : gridB n L j ≤ (n : ℝ) := by
    unfold gridB
    have : ((j.1 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) * (L : ℝ) := by
      have : j.1 + 1 ≤ 2 * n * L := by omega
      exact_mod_cast this
    have : ((j.1 + 1 : ℕ) : ℝ) / (L : ℝ) ≤ 2 * (n : ℝ) := by
      rw [div_le_iff₀ hL_pos]; linarith
    linarith
  rw [hv_eq]
  split_ifs at hx with hlast
  · exact ⟨hx.1, by linarith [hx.2, hba], abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  · exact ⟨hx.1, by linarith [hx.2, hba], abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

private lemma gridV_sign (n L : ℕ) (_hn : 1 ≤ n) (hL : 1 ≤ L) (j : Fin (2 * n * L + 2)) (x : ℝ)
    (hj : j.1 < 2 * n * L) (hx : x ∈ gridI n L j) : (0 ≤ x ↔ 0 ≤ gridV n L j) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvn : gridV n L j = gridA n L j := if_pos hj
  rw [hvn]
  have h_a_nn : 0 ≤ gridA n L j ↔ n * L ≤ j.1 := by
    unfold gridA
    constructor
    · intro h
      have h1 : (n : ℝ) * (L : ℝ) ≤ (j.1 : ℝ) := (le_div_iff₀ hL_pos).mp (by linarith)
      have : (n * L : ℕ) ≤ j.1 := by exact_mod_cast h1
      exact this
    · intro h
      have h1 : (n : ℝ) * (L : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast h
      have h2 := (le_div_iff₀ hL_pos).mpr h1
      linarith
  rw [h_a_nn]
  have hbounds := gridV_in n L hL j x hj hx
  rw [hvn] at hbounds
  constructor
  · intro hx0
    by_contra hlt
    push Not at hlt
    have hle : j.1 + 1 ≤ n * L := by omega
    have hb_le0 : gridB n L j ≤ 0 := by
      unfold gridB
      have h1 : ((j.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (L : ℝ) := by exact_mod_cast hle
      have h2 := (div_le_iff₀ hL_pos).mpr h1
      linarith
    have hnotlast : j.1 + 1 ≠ 2 * n * L := by nlinarith
    unfold gridI at hx
    rw [if_pos hj, if_neg hnotlast] at hx
    linarith [hx.2]
  · intro hge
    have ha0 : 0 ≤ gridA n L j := h_a_nn.mpr hge
    linarith [hbounds.1]

lemma main_proof : type_of% @OMA.S_mo_492423.main := by
  intro Ω P X hM hMSum hID hInd hInt ε hε
  rw [Metric.tendsto_atTop]
  intro η hη
  have hM0 : IsMeasurable P.𝒜 (X 0) := hM 0
  have hMabs : IsMeasurable P.𝒜 (fun ω => |X 0 ω|) := isMeasurable_abs P hM0
  have hMpos : IsMeasurable P.𝒜 (fun ω => max (X 0 ω) 0) := isMeasurable_max_zero hM0
  have hMneg : IsMeasurable P.𝒜 (fun ω => max (-X 0 ω) 0) :=
    isMeasurable_max_zero (isMeasurable_neg hM0)
  have hbdd_abs : BddAbove (nnLowerSet P (fun ω => |X 0 ω|)) := hInt.2
  have hbdd_pos : BddAbove (nnLowerSet P (fun ω => max (X 0 ω) 0)) :=
    bddAbove_nnLowerSet_of_le P (fun ω => max_le (le_abs_self _) (abs_nonneg _)) hbdd_abs
  have hbdd_neg : BddAbove (nnLowerSet P (fun ω => max (-X 0 ω) 0)) :=
    bddAbove_nnLowerSet_of_le P (fun ω => max_le (neg_le_abs _) (abs_nonneg _)) hbdd_abs
  rcases exists_nat_gt (8 / ε) with ⟨L₀, hL₀⟩
  let L : ℕ := max L₀ 2
  have hL2 : 2 ≤ L := le_max_right L₀ 2
  have hL1 : 1 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_inv : 1 / (L : ℝ) ≤ ε / 8 := by
    have hgt : 8 / ε < (L : ℝ) := lt_of_lt_of_le hL₀ (Nat.cast_le.mpr (le_max_left L₀ 2))
    have hmul : 8 < (L : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hgt; linarith
    rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hL_inv_half : 1 / (L : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL2
    linarith
  rcases nnIntegral_trunc_approx P hMpos (fun ω => le_max_right _ _) hbdd_pos
    (γ := ε / 8) (by linarith) with ⟨N_pos, hN_pos⟩
  rcases nnIntegral_trunc_approx P hMneg (fun ω => le_max_right _ _) hbdd_neg
    (γ := ε / 8) (by linarith) with ⟨N_neg, hN_neg⟩
  rcases tail_mul_small P hMabs (fun ω => abs_nonneg _) hbdd_abs
    (α := η / 3) (by linarith) with ⟨N_tail, hN_tail⟩
  let β : ℝ := (η / 3) * (ε ^ 2 / 16)
  have hβ : 0 < β := by positivity
  rcases tail_cesaro_small P hMabs (fun ω => abs_nonneg _) hbdd_abs
    (α := β / 2) (by linarith) with ⟨N_ces, hN_ces⟩
  rcases exists_nat_gt (2 / β) with ⟨N_one, hN_one⟩
  let N := max (max (max N_pos N_neg) (max N_tail N_ces)) (max N_one 1)
  refine ⟨N, fun n hn => ?_⟩
  have hn_pos : N_pos ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hn_neg : N_neg ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hn_tail : N_tail ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hn_ces : N_ces ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hn_one : N_one ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let μ : ℝ := faIntegral P (X 0)
  let E : Set Ω := {ω | ε ≤ |(∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - μ|}
  have hE_mem : E ∈ P.𝒜 := by
    have hE_eq : E = ((fun ω => ∑ i ∈ Finset.range n, X i ω) ⁻¹' Set.Ici ((μ + ε) * (n : ℝ))) ∪
        ((fun ω => ∑ i ∈ Finset.range n, X i ω) ⁻¹' Set.Iic ((μ - ε) * (n : ℝ))) := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_Ici, Set.mem_Iic,
        le_abs]
      constructor
      · rintro (h | h)
        · left; have := (le_div_iff₀ hn_real_pos).mp (by linarith : μ + ε ≤ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)); linarith
        · right; have := (div_le_iff₀ hn_real_pos).mp (by linarith : (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ≤ μ - ε); linarith
      · rintro (h | h)
        · left; have := (le_div_iff₀ hn_real_pos).mpr (by linarith : (μ + ε) * (n : ℝ) ≤ ∑ i ∈ Finset.range n, X i ω); linarith
        · right; have := (div_le_iff₀ hn_real_pos).mpr (by linarith : ∑ i ∈ Finset.range n, X i ω ≤ (μ - ε) * (n : ℝ)); linarith
    rw [hE_eq]
    exact P.union_mem (hMSum n _ Set.ordConnected_Ici) (hMSum n _ Set.ordConnected_Iic)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (P.prob_nonneg hE_mem)]
  let K : ℕ := 2 * n * L
  let M : ℕ := 2 * n * L + 2
  let I : Fin M → Set ℝ := gridI n L
  let v : Fin M → ℝ := gridV n L
  have hI_ord : ∀ j : Fin M, (I j).OrdConnected := gridI_ord n L
  have hI_disj : Pairwise (fun j₁ j₂ : Fin M => Disjoint (I j₁) (I j₂)) := gridI_disj n L hn1 hL1
  have hI_cover : ∀ x : ℝ, ∃ j : Fin M, x ∈ I j := gridI_cover n L hn1 hL1
  have hv_in : ∀ (j : Fin M) (x : ℝ), j.1 < K → x ∈ I j →
      v j ≤ x ∧ x ≤ v j + 1 / (L : ℝ) ∧ |x| ≤ (n : ℝ) := gridV_in n L hL1
  have hv_sign : ∀ (j : Fin M) (x : ℝ), j.1 < K → x ∈ I j → (0 ≤ x ↔ 0 ≤ v j) :=
    gridV_sign n L hn1 hL1
  let p : Fin M → ℝ := fun j => P.prob (X 0 ⁻¹' I j)
  have hp_nn : ∀ j : Fin M, 0 ≤ p j := fun j => P.prob_nonneg (hM0 _ (hI_ord j))
  have hp_sum : ∑ j : Fin M, p j = 1 := by
    have huniv : (⋃ j ∈ (Finset.univ : Finset (Fin M)), X 0 ⁻¹' I j) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_preimage, Set.mem_univ, iff_true]
      rcases hI_cover (X 0 ω) with ⟨j, hj⟩
      exact ⟨j, trivial, hj⟩
    have hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint (fun j => X 0 ⁻¹' I j) :=
      fun j₁ _ j₂ _ hne => (hI_disj hne).preimage (X 0)
    rw [← prob_biUnion_eq P Finset.univ (fun j => X 0 ⁻¹' I j) (fun j _ => hM0 _ (hI_ord j)) hdisj,
      huniv, P.prob_univ]
  let m : ℝ := ∑ j : Fin M, v j * p j
  have hm_close : |m - μ| ≤ ε / 2 := by
    let fpos_n : Ω → ℝ := fun ω => if max (X 0 ω) 0 ≤ (n : ℝ) then max (X 0 ω) 0 else 0
    let fneg_n : Ω → ℝ := fun ω => if max (-X 0 ω) 0 ≤ (n : ℝ) then max (-X 0 ω) 0 else 0
    let spos : SimpleFun P.𝒜 :=
      { n := M, val := fun j => max (v j) 0, set := fun j => X 0 ⁻¹' I j,
        mem := fun j => hM0 _ (hI_ord j) }
    let sneg : SimpleFun P.𝒜 :=
      { n := M, val := fun j => max (-v j) 0, set := fun j => X 0 ⁻¹' I j,
        mem := fun j => hM0 _ (hI_ord j) }
    have hspos_close : ∀ ω, |fpos_n ω - spos.eval ω| ≤ 1 / (L : ℝ) := by
      intro ω
      rcases hI_cover (X 0 ω) with ⟨j₀, hj₀⟩
      have hev : spos.eval ω = max (v j₀) 0 := by
        unfold SimpleFun.eval
        rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem (show ω ∈ spos.set j₀ from hj₀) _
        · intro j _ hne
          exact Set.indicator_of_notMem (show ω ∉ spos.set j from fun h => Set.disjoint_left.mp (hI_disj hne) h hj₀) _
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hev]
      by_cases hjK : j₀.1 < K
      · have hb := hv_in j₀ (X 0 ω) hjK hj₀
        have hle_n : max (X 0 ω) 0 ≤ (n : ℝ) :=
          max_le (abs_le.mp hb.2.2).2 (Nat.cast_nonneg n)
        have hfp : fpos_n ω = max (X 0 ω) 0 := if_pos hle_n
        rw [hfp]
        have hsgn := hv_sign j₀ (X 0 ω) hjK hj₀
        by_cases hx0 : 0 ≤ X 0 ω
        · have hv0 : 0 ≤ v j₀ := hsgn.mp hx0
          rw [max_eq_left hx0, max_eq_left hv0, abs_of_nonneg (by linarith [hb.1])]
          linarith [hb.2.1]
        · push Not at hx0
          have hv0 : v j₀ < 0 := lt_of_not_ge (fun h => not_lt_of_ge (hsgn.mpr h) hx0)
          rw [max_eq_right (le_of_lt hx0), max_eq_right (le_of_lt hv0), sub_self, abs_zero]
          positivity
      · have hv0 : v j₀ = 0 := by unfold v gridV; exact if_neg hjK
        rw [hv0, max_self]
        unfold I gridI at hj₀
        rw [if_neg hjK] at hj₀
        split_ifs at hj₀ with hjEq
        · have hxneg : X 0 ω < -(n : ℝ) := hj₀
          have hle0 : X 0 ω ≤ 0 := by linarith
          have hmax0 : max (X 0 ω) 0 = 0 := max_eq_right hle0
          have hfp : fpos_n ω = 0 := by dsimp only [fpos_n]; rw [hmax0, if_pos (Nat.cast_nonneg n)]
          rw [hfp, sub_self, abs_zero]; positivity
        · have hxgt : (n : ℝ) < X 0 ω := hj₀
          have hmax_gt : ¬ (max (X 0 ω) 0 ≤ (n : ℝ)) := by
            rw [max_eq_left (by linarith)]; linarith
          have hfp : fpos_n ω = 0 := if_neg hmax_gt
          rw [hfp, sub_self, abs_zero]; positivity
    have hsneg_close : ∀ ω, |fneg_n ω - sneg.eval ω| ≤ 1 / (L : ℝ) := by
      intro ω
      rcases hI_cover (X 0 ω) with ⟨j₀, hj₀⟩
      have hev : sneg.eval ω = max (-v j₀) 0 := by
        unfold SimpleFun.eval
        rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem (show ω ∈ sneg.set j₀ from hj₀) _
        · intro j _ hne
          exact Set.indicator_of_notMem (show ω ∉ sneg.set j from fun h => Set.disjoint_left.mp (hI_disj hne) h hj₀) _
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hev]
      by_cases hjK : j₀.1 < K
      · have hb := hv_in j₀ (X 0 ω) hjK hj₀
        have hle_n : max (-X 0 ω) 0 ≤ (n : ℝ) :=
          max_le (by linarith [(abs_le.mp hb.2.2).1]) (Nat.cast_nonneg n)
        have hfn : fneg_n ω = max (-X 0 ω) 0 := if_pos hle_n
        rw [hfn]
        have hsgn := hv_sign j₀ (X 0 ω) hjK hj₀
        by_cases hx0 : 0 ≤ X 0 ω
        · have hv0 : 0 ≤ v j₀ := hsgn.mp hx0
          rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, abs_zero]
          positivity
        · push Not at hx0
          have hv0 : v j₀ < 0 := lt_of_not_ge (fun h => not_lt_of_ge (hsgn.mpr h) hx0)
          rw [max_eq_left (by linarith), max_eq_left (by linarith), abs_le]
          constructor <;> linarith [hb.1, hb.2.1]
      · have hv0 : v j₀ = 0 := by unfold v gridV; exact if_neg hjK
        rw [hv0, neg_zero, max_self]
        unfold I gridI at hj₀
        rw [if_neg hjK] at hj₀
        split_ifs at hj₀ with hjEq
        · have hxneg : X 0 ω < -(n : ℝ) := hj₀
          have hmax_gt : ¬ (max (-X 0 ω) 0 ≤ (n : ℝ)) := by
            rw [max_eq_left (by linarith)]; linarith
          have hfn : fneg_n ω = 0 := if_neg hmax_gt
          rw [hfn, sub_self, abs_zero]; positivity
        · have hxgt : (n : ℝ) < X 0 ω := hj₀
          have hmax0 : max (-X 0 ω) 0 = 0 := max_eq_right (by linarith)
          have hfn : fneg_n ω = 0 := by dsimp only [fneg_n]; rw [hmax0, if_pos (Nat.cast_nonneg n)]
          rw [hfn, sub_self, abs_zero]; positivity
    have hfpos_bdd : IsBounded fpos_n := ⟨n, fun ω => by
      dsimp only [fpos_n]; split_ifs with h
      · rw [abs_of_nonneg (le_max_right _ _)]; exact h
      · simp⟩
    have hfneg_bdd : IsBounded fneg_n := ⟨n, fun ω => by
      dsimp only [fneg_n]; split_ifs with h
      · rw [abs_of_nonneg (le_max_right _ _)]; exact h
      · simp⟩
    have h1 := bddIntegral_abs_sub_le P hfpos_bdd spos hspos_close
    have h2 := bddIntegral_abs_sub_le P hfneg_bdd sneg hsneg_close
    have h3 := hN_pos n hn_pos
    have h4 := hN_neg n hn_neg
    have hm_decomp : m = spos.integral P - sneg.integral P := by
      dsimp only [m, spos, sneg, SimpleFun.integral]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
    rw [hm_decomp]
    dsimp only [μ, faIntegral]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hvar_le : (∑ j : Fin M, (v j - m) ^ 2 * p j) / (n : ℝ) ≤ β := by
    have hvar_sq : ∑ j : Fin M, (v j - m) ^ 2 * p j ≤ ∑ j : Fin M, v j ^ 2 * p j := by
      have hexp : ∑ j : Fin M, (v j - m) ^ 2 * p j = (∑ j : Fin M, v j ^ 2 * p j) - m ^ 2 := by
        calc
          ∑ j : Fin M, (v j - m) ^ 2 * p j
            = ∑ j : Fin M, (v j ^ 2 * p j - 2 * m * (v j * p j) + m ^ 2 * p j) :=
              Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ j : Fin M, v j ^ 2 * p j) - 2 * m * (∑ j : Fin M, v j * p j) +
                m ^ 2 * (∑ j : Fin M, p j) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = (∑ j : Fin M, v j ^ 2 * p j) - m ^ 2 := by rw [hp_sum]; dsimp only [m]; ring
      rw [hexp]; linarith [sq_nonneg m]
    have hsq_bound : ∀ j : Fin M,
        v j ^ 2 ≤ 1 + ∑ k ∈ Finset.range n, if k < ⌊|v j|⌋₊ then ((2 * k + 3 : ℕ) : ℝ) else 0 := by
      intro j
      by_cases hjK : j.1 < K
      · let r := ⌊|v j|⌋₊
        have hvn : |v j| ≤ (n : ℝ) := by
          unfold v gridV; rw [if_pos hjK]; unfold gridA; rw [abs_le]
          have h1 : (0 : ℝ) ≤ (j.1 : ℝ) / (L : ℝ) := by positivity
          have h2 : (j.1 : ℝ) / (L : ℝ) ≤ 2 * (n : ℝ) := by
            rw [div_le_iff₀ hL_pos]
            have : j.1 ≤ 2 * n * L := by omega
            exact_mod_cast this
          constructor <;> linarith
        have hr_le : r ≤ n := Nat.floor_le_of_le hvn
        have hsum_id : ∀ s : ℕ, 1 + ∑ k ∈ Finset.range s, ((2 * k + 3 : ℕ) : ℝ) = ((s + 1 : ℕ) : ℝ) ^ 2 := by
          intro s
          induction s with
          | zero => norm_num
          | succ s ih =>
            rw [Finset.sum_range_succ, ← add_assoc, ih]
            push_cast; ring
        have hfilt : (∑ k ∈ Finset.range n, if k < r then ((2 * k + 3 : ℕ) : ℝ) else 0) =
            ∑ k ∈ Finset.range r, ((2 * k + 3 : ℕ) : ℝ) := by
          rw [← Finset.sum_filter]
          congr 1
          ext k
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hfilt, hsum_id r]
        have hlt : |v j| < ((r + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one |v j|
        have hsq : |v j| ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hlt) 2
        rwa [sq_abs] at hsq
      · have hv0 : v j = 0 := by unfold v gridV; exact if_neg hjK
        rw [hv0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero,
          Nat.floor_zero, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero]
        norm_num
    have hmom2 : ∑ j : Fin M, v j ^ 2 * p j ≤
        1 + ∑ k ∈ Finset.range n, ((2 * k + 3 : ℕ) : ℝ) * P.prob {ω | (k : ℝ) < |X 0 ω|} := by
      calc
        ∑ j : Fin M, v j ^ 2 * p j
          ≤ ∑ j : Fin M, (1 + ∑ k ∈ Finset.range n, if k < ⌊|v j|⌋₊ then ((2 * k + 3 : ℕ) : ℝ) else 0) * p j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hsq_bound j) (hp_nn j)
        _ = 1 + ∑ k ∈ Finset.range n, ((2 * k + 3 : ℕ) : ℝ) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin M => k < ⌊|v j|⌋₊), p j) := by
            simp_rw [add_mul, one_mul, Finset.sum_add_distrib, hp_sum]
            congr 1
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
        _ ≤ 1 + ∑ k ∈ Finset.range n, ((2 * k + 3 : ℕ) : ℝ) * P.prob {ω | (k : ℝ) < |X 0 ω|} := by
            gcongr with k _
            let S_k := Finset.univ.filter (fun j : Fin M => k < ⌊|v j|⌋₊)
            have hdisj : (S_k : Set (Fin M)).PairwiseDisjoint (fun j => X 0 ⁻¹' I j) :=
              fun j₁ _ j₂ _ hne => (hI_disj hne).preimage (X 0)
            rw [← prob_biUnion_eq P S_k (fun j => X 0 ⁻¹' I j) (fun j _ => hM0 _ (hI_ord j)) hdisj]
            refine prob_mono P (biUnion_mem P S_k _ fun j _ => hM0 _ (hI_ord j))
              (hMabs _ Set.ordConnected_Ioi) ?_
            intro ω hω
            simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              Set.mem_preimage, S_k] at hω
            rcases hω with ⟨j, hkj, hjω⟩
            have hjK : j.1 < K := by
              by_contra hnot
              have hv0 : v j = 0 := by unfold v gridV; exact if_neg hnot
              rw [hv0] at hkj
              simp at hkj
            have hb := hv_in j (X 0 ω) hjK hjω
            have h1 : ((k + 1 : ℕ) : ℝ) ≤ |v j| :=
              (Nat.cast_le.mpr (by omega : k + 1 ≤ ⌊|v j|⌋₊)).trans (Nat.floor_le (abs_nonneg _))
            have h2 : |v j| - |X 0 ω| ≤ |X 0 ω - v j| := by
              have := abs_sub_abs_le_abs_sub (v j) (X 0 ω)
              rwa [abs_sub_comm] at this
            have h3 : |X 0 ω - v j| ≤ 1 / (L : ℝ) := by
              rw [abs_of_nonneg (by linarith [hb.1])]; linarith [hb.2.1]
            simp only [Set.mem_ofPred_eq]
            push_cast at h1
            linarith
    have hdiv1 : (1 : ℝ) / (n : ℝ) ≤ β / 2 := by
      have hgt : 2 / β < (n : ℝ) := lt_of_lt_of_le hN_one (Nat.cast_le.mpr hn_one)
      have hmul : 2 < (n : ℝ) * β := by have := (div_lt_iff₀ hβ).mp hgt; linarith
      rw [div_le_iff₀ hn_real_pos]
      linarith
    have hdiv2 := hN_ces n hn_ces hn1
    have hcomb : (∑ j : Fin M, v j ^ 2 * p j) / (n : ℝ) ≤ β := by
      calc
        (∑ j : Fin M, v j ^ 2 * p j) / (n : ℝ)
          ≤ (1 + ∑ k ∈ Finset.range n, ((2 * k + 3 : ℕ) : ℝ) * P.prob {ω | (k : ℝ) < |X 0 ω|}) / (n : ℝ) :=
            div_le_div_of_nonneg_right hmom2 (le_of_lt hn_real_pos)
        _ = 1 / (n : ℝ) + (∑ k ∈ Finset.range n, ((2 * k + 3 : ℕ) : ℝ) * P.prob {ω | (k : ℝ) < |X 0 ω|}) / (n : ℝ) :=
            add_div _ _ _
        _ ≤ β / 2 + β / 2 := add_le_add hdiv1 hdiv2
        _ = β := by ring
    exact (div_le_div_of_nonneg_right hvar_sq (le_of_lt hn_real_pos)).trans hcomb
  let B_n : Set Ω := ⋃ i ∈ Finset.range n, {ω | (n : ℝ) < |X i ω|}
  have hB_elem : ∀ i : ℕ, {ω | (n : ℝ) < |X i ω|} ∈ P.𝒜 := fun i =>
    isMeasurable_abs P (hM i) _ Set.ordConnected_Ioi
  have hB_mem : B_n ∈ P.𝒜 := biUnion_mem P (Finset.range n) _ fun i _ => hB_elem i
  have hB_prob : P.prob B_n ≤ η / 3 := by
    have h1 := prob_biUnion_le P (Finset.range n) (fun i => {ω | (n : ℝ) < |X i ω|})
      fun i _ => hB_elem i
    have hid_tail : ∀ i : ℕ, P.prob {ω | (n : ℝ) < |X i ω|} = P.prob {ω | (n : ℝ) < |X 0 ω|} := by
      intro i
      have hdecomp : ∀ k : ℕ, {ω | (n : ℝ) < |X k ω|} =
          (X k ⁻¹' Set.Ioi (n : ℝ)) ∪ (X k ⁻¹' Set.Iio (-(n : ℝ))) := by
        intro k; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage,
          Set.mem_Ioi, Set.mem_Iio, lt_abs]; constructor
        · rintro (h | h); exact Or.inl h; exact Or.inr (by linarith)
        · rintro (h | h); exact Or.inl h; exact Or.inr (by linarith)
      have hdisj : ∀ k : ℕ, Disjoint (X k ⁻¹' Set.Ioi (n : ℝ)) (X k ⁻¹' Set.Iio (-(n : ℝ))) := by
        intro k; rw [Set.disjoint_left]; intro ω h1 h2
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio] at h1 h2; linarith
      rw [hdecomp i, hdecomp 0,
        P.prob_union (hM i _ Set.ordConnected_Ioi) (hM i _ Set.ordConnected_Iio) (hdisj i),
        P.prob_union (hM 0 _ Set.ordConnected_Ioi) (hM 0 _ Set.ordConnected_Iio) (hdisj 0),
        hID i _ Set.ordConnected_Ioi, hID i _ Set.ordConnected_Iio]
    simp_rw [hid_tail, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    exact h1.trans (hN_tail n hn_tail)
  let Rect : (Fin n → Fin M) → Set Ω :=
    fun c => ⋂ i ∈ (Finset.univ : Finset (Fin n)), X i.1 ⁻¹' I (c i)
  have hRect_mem : ∀ c, Rect c ∈ P.𝒜 := fun c =>
    biInter_mem P Finset.univ _ fun i _ => hM i.1 _ (hI_ord (c i))
  have hRect_disj : ((Finset.univ : Finset (Fin n → Fin M)) : Set (Fin n → Fin M)).PairwiseDisjoint Rect := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have hex : ∃ i : Fin n, c₁ i ≠ c₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    simp only [Rect, Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_preimage] at h1 h2
    exact Set.disjoint_left.mp (hI_disj hi) (h1 i) (h2 i)
  have hRect_prob : ∀ c : Fin n → Fin M, P.prob (Rect c) = ∏ i : Fin n, p (c i) := by
    intro c
    let J : ℕ → Set ℝ := fun k => if h : k < n then I (c ⟨k, h⟩) else Set.univ
    have hRect_eq : Rect c = ⋂ k ∈ Finset.range n, X k ⁻¹' J k := by
      ext ω
      simp only [Rect, Set.mem_iInter, Finset.mem_univ, forall_true_left, Finset.mem_range,
        Set.mem_preimage, J]
      constructor
      · intro h k hk; simpa [hk] using h ⟨k, hk⟩
      · intro h i; simpa [i.2] using h i.1 i.2
    rw [hRect_eq, hInd (Finset.range n) J (fun k hk => by
      simp only [J, Finset.mem_range.mp hk, ↓reduceDIte]; exact hI_ord _)]
    rw [← Fin.prod_univ_eq_prod_range (fun k => P.prob (X k ⁻¹' J k)) n]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [J, i.2, ↓reduceDIte]
    exact hID i.1 _ (hI_ord (c i))
  let Bad : Finset (Fin n → Fin M) :=
    Finset.univ.filter (fun c => ε / 4 ≤ |(∑ i : Fin n, v (c i)) / (n : ℝ) - m|)
  have hBad_mem : (⋃ c ∈ Bad, Rect c) ∈ P.𝒜 := biUnion_mem P Bad Rect fun c _ => hRect_mem c
  have hE_sub : E ⊆ B_n ∪ (⋃ c ∈ Bad, Rect c) := by
    intro ω hω
    by_cases hB : ω ∈ B_n
    · exact Or.inl hB
    · right
      have hall_le : ∀ i : Fin n, |X i.1 ω| ≤ (n : ℝ) := by
        intro i
        by_contra hgt
        push Not at hgt
        apply hB
        exact Set.mem_iUnion₂.mpr ⟨i.1, Finset.mem_range.mpr i.2, hgt⟩
      let c : Fin n → Fin M := fun i => Classical.choose (hI_cover (X i.1 ω))
      have hc_mem : ∀ i : Fin n, X i.1 ω ∈ I (c i) := fun i =>
        Classical.choose_spec (hI_cover (X i.1 ω))
      have hω_rect : ω ∈ Rect c := by
        simp only [Rect, Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_preimage]
        exact hc_mem
      have hclose_i : ∀ i : Fin n, |X i.1 ω - v (c i)| ≤ 1 / (L : ℝ) := by
        intro i
        have hci := hc_mem i
        have hltK : (c i).1 < K := by
          by_contra hnot
          unfold I gridI at hci
          rw [if_neg hnot] at hci
          have hle := hall_le i
          rw [abs_le] at hle
          split_ifs at hci with hEq
          · exact not_lt_of_ge hle.1 hci
          · exact not_lt_of_ge hle.2 hci
        have hb := hv_in (c i) (X i.1 ω) hltK hci
        rw [abs_of_nonneg (by linarith [hb.1])]
        linarith [hb.2.1]
      have hsum_diff : |(∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - (∑ i : Fin n, v (c i)) / (n : ℝ)| ≤
          1 / (L : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => X i ω) n, ← sub_div, ← Finset.sum_sub_distrib,
          abs_div, abs_of_pos hn_real_pos, div_le_iff₀ hn_real_pos]
        calc
          |∑ i : Fin n, (X i.1 ω - v (c i))|
            ≤ ∑ i : Fin n, |X i.1 ω - v (c i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin n, (1 / (L : ℝ)) := Finset.sum_le_sum fun i _ => hclose_i i
          _ = (n : ℝ) * (1 / (L : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = 1 / (L : ℝ) * (n : ℝ) := mul_comm _ _
      have hc_bad : c ∈ Bad := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ c, ?_⟩
        have htri1 := abs_sub_le ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))
          ((∑ i : Fin n, v (c i)) / (n : ℝ)) μ
        have htri2 := abs_sub_le ((∑ i : Fin n, v (c i)) / (n : ℝ)) m μ
        have hε_le : ε ≤ |(∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - μ| := hω
        linarith
      exact Set.mem_iUnion₂.mpr ⟨c, hc_bad, hω_rect⟩
  have hBad_prob : P.prob (⋃ c ∈ Bad, Rect c) ≤ η / 3 := by
    rw [prob_biUnion_eq P Bad Rect (fun c _ => hRect_mem c)
      (hRect_disj.subset (by intro x _; exact Finset.mem_coe.mpr (Finset.mem_univ x)))]
    simp_rw [hRect_prob]
    have hcheb := algebraic_chebyshev hn1 v p hp_nn hp_sum (η := ε / 4) (by linarith)
    dsimp only at hcheb
    have hcheb' : (∑ c ∈ Bad, ∏ i : Fin n, p (c i)) ≤
        ((∑ a : Fin M, (v a - m) ^ 2 * p a) / (n : ℝ)) / ((ε / 4) ^ 2) := by
      have heq : (∑ a : Fin M, (v a - m) ^ 2 * p a) / ((n : ℝ) * (ε / 4) ^ 2) =
          ((∑ a : Fin M, (v a - m) ^ 2 * p a) / (n : ℝ)) / ((ε / 4) ^ 2) := by ring
      rwa [heq] at hcheb
    calc
      ∑ c ∈ Bad, ∏ i : Fin n, p (c i)
        ≤ ((∑ a : Fin M, (v a - m) ^ 2 * p a) / (n : ℝ)) / ((ε / 4) ^ 2) := hcheb'
      _ ≤ β / ((ε / 4) ^ 2) := div_le_div_of_nonneg_right hvar_le (by positivity)
      _ = η / 3 := by dsimp only [β]; field_simp; ring
  have hE_le : P.prob E ≤ P.prob B_n + P.prob (⋃ c ∈ Bad, Rect c) :=
    (prob_mono P hE_mem (P.union_mem hB_mem hBad_mem) hE_sub).trans
      (prob_union_le P hB_mem hBad_mem)
  linarith

end OMA.P_mo_492423

theorem OMA.solution : type_of% @OMA.S_mo_492423.main := OMA.P_mo_492423.main_proof

