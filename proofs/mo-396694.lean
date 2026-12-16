import OMAStatements.S_mo_396694

open OMA.S_mo_396694 MeasureTheory Filter Topology

namespace OMA.P_mo_396694

abbrev Baire := ℕ → ℕ

def takeFn (f : Baire) (n : ℕ) : List ℕ :=
  List.ofFn fun i : Fin n => f i.1

lemma takeFn_length (f : Baire) (n : ℕ) : (takeFn f n).length = n := by
  simp [takeFn]

def suslin {α : Type*} (E : List ℕ → Set α) : Set α :=
  ⋃ f : Baire, ⋂ n : ℕ, E (takeFn f n)

lemma continuous_takeFn (n : ℕ) : Continuous (fun x : Baire => takeFn x n) := by
  rw [continuous_discrete_rng]
  intro s
  have : (fun x : Baire => takeFn x n) ⁻¹' {s} =
      if h : s.length = n then ⋂ i : Fin n, {x : Baire | x i.1 = s[i.1]'(h ▸ i.2)} else ∅ := by
    split_ifs with h
    · ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
      constructor
      · intro hx i
        have := congrArg (fun l : List ℕ => l[i.1]?) hx
        simpa [takeFn, h, i.2] using this
      · intro hx
        apply List.ext_getElem
        · simp [takeFn, h]
        · intro i h1 h2
          simp only [takeFn, List.getElem_ofFn]
          exact hx ⟨i, by simpa [takeFn] using h1⟩
    · ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact h (by rw [← hx, takeFn_length])
  rw [this]
  split_ifs with h
  · exact isOpen_iInter_of_finite fun i => by
      simpa [Set.preimage] using
        (isOpen_discrete ({s[i.1]'(h ▸ i.2)} : Set ℕ)).preimage
          (continuous_apply (A := fun _ : ℕ => ℕ) i.1)
  · exact isOpen_empty

/-! ### Part 1: Closure of null-measurable sets under the Suslin operation -/

def suslinApprox {α : Type*} (E : List ℕ → Set α) (b : ℕ → ℕ) (N : ℕ) : Set α :=
  ⋃ s : (i : Fin N) → Fin (b i.1 + 1),
    ⋂ j : Fin (N + 1),
      E (List.ofFn fun i : Fin j.1 =>
        (s ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ j.2)⟩).1)

lemma nullMeasurableSet_suslinApprox {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : List ℕ → Set α) (hE : ∀ s, NullMeasurableSet (E s) μ) (b : ℕ → ℕ) (N : ℕ) :
    NullMeasurableSet (suslinApprox E b N) μ := by
  refine NullMeasurableSet.iUnion fun s => ?_
  refine NullMeasurableSet.iInter fun j => ?_
  exact hE _

lemma antitone_suslinApprox {α : Type*} (E : List ℕ → Set α) (b : ℕ → ℕ) :
    Antitone (suslinApprox E b) := by
  intro N M hNM x hx
  simp only [suslinApprox, Set.mem_iUnion, Set.mem_iInter] at hx ⊢
  rcases hx with ⟨s, hs⟩
  refine ⟨fun i => s ⟨i.1, lt_of_lt_of_le i.2 hNM⟩, fun j => ?_⟩
  exact hs ⟨j.1, lt_of_lt_of_le j.2 (Nat.add_le_add_right hNM 1)⟩

lemma iInter_suslinApprox_subset {α : Type*} (E : List ℕ → Set α) (b : ℕ → ℕ) :
    (⋂ N, suslinApprox E b N) ⊆ suslin E := by
  intro x hx
  let K := (n : ℕ) → Fin (b n + 1)
  let C : ℕ → Set K := fun N =>
    ⋂ j : Fin (N + 1),
      {g : K | x ∈ E (List.ofFn fun i : Fin j.1 => (g i.1).1)}
  have hC_closed : ∀ N, IsClosed (C N) := by
    intro N
    refine isClosed_iInter fun j => ?_
    let proj : K → (Fin j.1 → ℕ) := fun g i => (g i.1).1
    have hproj : Continuous proj :=
      continuous_pi fun i => continuous_of_discreteTopology.comp (continuous_apply i.1)
    have hpre : {g : K | x ∈ E (List.ofFn fun i : Fin j.1 => (g i.1).1)} =
        proj ⁻¹' {v : Fin j.1 → ℕ | x ∈ E (List.ofFn v)} := rfl
    rw [hpre]
    exact (isClosed_discrete _).preimage hproj
  have hC_anti : Antitone C := by
    intro N M hNM g hg
    simp only [C, Set.mem_iInter, Set.mem_setOf_eq] at hg ⊢
    intro j
    exact hg ⟨j.1, lt_of_lt_of_le j.2 (Nat.add_le_add_right hNM 1)⟩
  have hC_ne : ∀ N, (C N).Nonempty := by
    intro N
    have hxN := Set.mem_iInter.mp hx N
    simp only [suslinApprox, Set.mem_iUnion, Set.mem_iInter] at hxN
    rcases hxN with ⟨s, hs⟩
    refine ⟨fun n => if h : n < N then s ⟨n, h⟩ else ⟨0, Nat.succ_pos _⟩, ?_⟩
    simp only [C, Set.mem_iInter, Set.mem_setOf_eq]
    intro j
    have hEq : (List.ofFn fun i : Fin j.1 =>
        (if h : i.1 < N then s ⟨i.1, h⟩ else (⟨0, Nat.succ_pos _⟩ : Fin (b i.1 + 1))).1) =
        List.ofFn fun i : Fin j.1 =>
          (s ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ j.2)⟩).1 := by
      congr 1
      funext i
      have hi : i.1 < N := Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ j.2)
      simp [hi]
    rw [hEq]
    exact hs j
  have hne : (⋂ N, C N).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun N => hC_anti (Nat.le_succ N)) hC_ne (hC_closed 0).isCompact hC_closed
  rcases hne with ⟨g, hg⟩
  refine Set.mem_iUnion.mpr ⟨fun n => (g n).1, ?_⟩
  refine Set.mem_iInter.mpr fun n => ?_
  have hgn := Set.mem_iInter.mp hg n
  simp only [C, Set.mem_iInter, Set.mem_setOf_eq] at hgn
  exact hgn ⟨n, Nat.lt_succ_self n⟩

def suslinRestricted {α : Type*} (E : List ℕ → Set α) (bs : List ℕ) : Set α :=
  ⋃ (f : Baire) (_ : ∀ i : Fin bs.length, f i.1 ≤ bs[i.1]), ⋂ n : ℕ, E (takeFn f n)

lemma suslinRestricted_nil {α : Type*} (E : List ℕ → Set α) :
    suslinRestricted E [] = suslin E := by
  ext x
  simp [suslinRestricted, suslin]

lemma suslinRestricted_eq_iUnion {α : Type*} (E : List ℕ → Set α) (bs : List ℕ) :
    suslinRestricted E bs = ⋃ m : ℕ, suslinRestricted E (bs ++ [m]) := by
  ext x
  simp only [suslinRestricted, Set.mem_iUnion, Set.mem_iInter]
  constructor
  · rintro ⟨f, hf, hfx⟩
    refine ⟨f bs.length, f, ?_, hfx⟩
    intro i
    by_cases hi : i.1 < bs.length
    · simpa [List.getElem_append_left hi] using hf ⟨i.1, hi⟩
    · have hi' : i.1 = bs.length := by
        have hlt := i.2
        simp only [List.length_append, List.length_singleton] at hlt
        omega
      simp [hi']
  · rintro ⟨m, f, hf, hfx⟩
    refine ⟨f, ?_, hfx⟩
    intro i
    have hi : i.1 < (bs ++ [m]).length := by simp [Nat.lt_succ_of_lt i.2]
    simpa [List.getElem_append_left i.2] using hf ⟨i.1, hi⟩

lemma monotone_suslinRestricted_append {α : Type*} (E : List ℕ → Set α) (bs : List ℕ) :
    Monotone (fun m : ℕ => suslinRestricted E (bs ++ [m])) := by
  intro m₁ m₂ hm x hx
  simp only [suslinRestricted, Set.mem_iUnion, Set.mem_iInter] at hx ⊢
  rcases hx with ⟨f, hf, hfx⟩
  refine ⟨f, ?_, hfx⟩
  intro i
  by_cases hi : i.1 < bs.length
  · have hi1 : i.1 < (bs ++ [m₁]).length := by simp; omega
    simpa [List.getElem_append_left hi] using hf ⟨i.1, hi1⟩
  · have hi' : i.1 = bs.length := by
      have hlt := i.2
      simp only [List.length_append, List.length_singleton] at hlt
      omega
    have hi1 : bs.length < (bs ++ [m₁]).length := by simp
    have h1 := hf ⟨bs.length, hi1⟩
    simp only [hi', List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton] at h1 ⊢
    exact le_trans h1 hm

lemma exists_step_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (E : List ℕ → Set α) (bs : List ℕ) (δ : ENNReal) (hδ : 0 < δ) :
    ∃ m : ℕ, μ (suslinRestricted E bs) ≤ μ (suslinRestricted E (bs ++ [m])) + δ := by
  have hsup : μ (suslinRestricted E bs) = ⨆ m : ℕ, μ (suslinRestricted E (bs ++ [m])) := by
    rw [suslinRestricted_eq_iUnion E bs]
    exact (monotone_suslinRestricted_append E bs).measure_iUnion
  by_cases h0 : μ (suslinRestricted E bs) = 0
  · exact ⟨0, by rw [h0]; exact zero_le'⟩
  · have hfin : μ (suslinRestricted E bs) ≠ ⊤ := measure_ne_top μ _
    have hlt : μ (suslinRestricted E bs) - δ < ⨆ m : ℕ, μ (suslinRestricted E (bs ++ [m])) := by
      rw [← hsup]
      exact ENNReal.sub_lt_self hfin h0 hδ.ne'
    rw [lt_iSup_iff] at hlt
    rcases hlt with ⟨m, hm⟩
    exact ⟨m, tsub_le_iff_right.mp (le_of_lt hm)⟩

lemma nullMeasurableSet_suslin {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (E : List ℕ → Set α) (hE : ∀ s, NullMeasurableSet (E s) μ) :
    NullMeasurableSet (suslin E) μ := by
  have happrox : ∀ k : ℕ, ∃ B : Set α, B ⊆ suslin E ∧ NullMeasurableSet B μ ∧
      μ (suslin E) ≤ μ B + ((k : ENNReal) + 1)⁻¹ := by
    intro k
    let ε : ENNReal := ((k : ENNReal) + 1)⁻¹
    have hε_pos : ∀ n : ℕ, (0 : ENNReal) < ε / 2 ^ (n + 1) := by
      intro n
      apply ENNReal.div_pos
      · exact ENNReal.inv_ne_zero.mpr (by simp [ENNReal.add_eq_top])
      · exact ENNReal.pow_ne_top (by norm_num)
    let step : ℕ → List ℕ → ℕ := fun n bs =>
      Classical.choose (exists_step_bound μ E bs (ε / 2 ^ (n + 1)) (hε_pos n))
    have hstep : ∀ n bs, μ (suslinRestricted E bs) ≤
        μ (suslinRestricted E (bs ++ [step n bs])) + ε / 2 ^ (n + 1) :=
      fun n bs => Classical.choose_spec (exists_step_bound μ E bs (ε / 2 ^ (n + 1)) (hε_pos n))
    let seq : ℕ → List ℕ := Nat.rec [] (fun n bs => bs ++ [step n bs])
    have hseq_len : ∀ n, (seq n).length = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [seq, ih]
    have hseq_prefix : ∀ n m (hnm : n ≤ m) (i : ℕ) (hi : i < n),
        (seq n)[i]'(by rw [hseq_len]; exact hi) =
        (seq m)[i]'(by rw [hseq_len]; exact lt_of_lt_of_le hi hnm) := by
      intro n m hnm
      induction hnm with
      | refl => intro i hi; rfl
      | @step m' hnm ih =>
        intro i hi
        rw [ih i hi]
        have hi' : i < (seq m').length := by rw [hseq_len]; exact lt_of_lt_of_le hi hnm
        simp [seq, List.getElem_append_left hi']
    let b : ℕ → ℕ := fun i =>
      (seq (i + 1))[i]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self i) (hseq_len (i + 1)).symm)
    have hsub : ∀ N, suslinRestricted E (seq N) ⊆ suslinApprox E b N := by
      intro N x hx
      simp only [suslinRestricted, Set.mem_iUnion, Set.mem_iInter] at hx
      rcases hx with ⟨f, hf, hfx⟩
      simp only [suslinApprox, Set.mem_iUnion, Set.mem_iInter]
      have hfb : ∀ i : Fin N, f i.1 < b i.1 + 1 := by
        intro i
        have h1 := hf ⟨i.1, by rw [hseq_len]; exact i.2⟩
        have h2 : (seq N)[i.1]'(by rw [hseq_len]; exact i.2) = b i.1 := by
          simpa [b] using (hseq_prefix (i.1 + 1) N i.2 i.1 (Nat.lt_succ_self i.1)).symm
        rw [h2] at h1
        exact Nat.lt_succ_of_le h1
      refine ⟨fun i => ⟨f i.1, hfb i⟩, fun j => ?_⟩
      simpa [takeFn] using hfx j.1
    have hbound : ∀ N, μ (suslin E) ≤ μ (suslinRestricted E (seq N)) +
        ∑ i ∈ Finset.range N, ε / 2 ^ (i + 1) := by
      intro N
      induction N with
      | zero => simp [seq, suslinRestricted_nil]
      | succ N ih =>
        calc μ (suslin E)
            ≤ μ (suslinRestricted E (seq N)) + ∑ i ∈ Finset.range N, ε / 2 ^ (i + 1) := ih
          _ ≤ (μ (suslinRestricted E (seq (N + 1))) + ε / 2 ^ (N + 1)) +
              ∑ i ∈ Finset.range N, ε / 2 ^ (i + 1) := by
                gcongr
                exact hstep N (seq N)
          _ = μ (suslinRestricted E (seq (N + 1))) +
              ∑ i ∈ Finset.range (N + 1), ε / 2 ^ (i + 1) := by
                rw [Finset.sum_range_succ, add_assoc, add_comm (ε / 2 ^ (N + 1))]
    have hsum_le : ∀ N, ∑ i ∈ Finset.range N, ε / 2 ^ (i + 1) ≤ ε := by
      intro N
      have hgeom : ∀ M : ℕ, ∑ i ∈ Finset.range M, (1 : ENNReal) / 2 ^ (i + 1) ≤ 1 := by
        intro M
        have h1 : ∀ M : ℕ, (∑ i ∈ Finset.range M, (1 : ENNReal) / 2 ^ (i + 1)) +
            (1 : ENNReal) / 2 ^ M = 1 := by
          intro M
          induction M with
          | zero => simp
          | succ M ih =>
            rw [Finset.sum_range_succ, add_assoc]
            have hhalf : (1 : ENNReal) / 2 ^ (M + 1) + (1 : ENNReal) / 2 ^ (M + 1) =
                (1 : ENNReal) / 2 ^ M := by
              rw [← two_mul, mul_one_div, pow_succ, mul_comm (2 ^ M) 2]
              simpa [mul_one] using
                ENNReal.mul_div_mul_left (1 : ENNReal) (2 ^ M) (c := 2) (by norm_num) (by norm_num)
            rw [hhalf, ih]
        exact le_trans le_self_add (le_of_eq (h1 M))
      calc ∑ i ∈ Finset.range N, ε / 2 ^ (i + 1)
          = ∑ i ∈ Finset.range N, ε * ((1 : ENNReal) / 2 ^ (i + 1)) := by
              congr 1; funext i; rw [mul_one_div]
        _ = ε * ∑ i ∈ Finset.range N, (1 : ENNReal) / 2 ^ (i + 1) := by
              rw [Finset.mul_sum]
        _ ≤ ε * 1 := by gcongr; exact hgeom N
        _ = ε := mul_one ε
    refine ⟨⋂ N, suslinApprox E b N, iInter_suslinApprox_subset E b,
      NullMeasurableSet.iInter fun N => nullMeasurableSet_suslinApprox μ E hE b N, ?_⟩
    have hInter_eq : μ (⋂ N, suslinApprox E b N) = ⨅ N, μ (suslinApprox E b N) :=
      (antitone_suslinApprox E b).measure_iInter
        (fun N => nullMeasurableSet_suslinApprox μ E hE b N)
        ⟨0, measure_ne_top μ _⟩
    rw [hInter_eq, ENNReal.iInf_add]
    refine le_iInf fun N => ?_
    calc μ (suslin E)
        ≤ μ (suslinRestricted E (seq N)) + ∑ i ∈ Finset.range N, ε / 2 ^ (i + 1) := hbound N
      _ ≤ μ (suslinApprox E b N) + ε := add_le_add (measure_mono (hsub N)) (hsum_le N)
  choose B hB_sub hB_meas hB_le using happrox
  let B' := ⋃ k : ℕ, B k
  have hB'_sub : B' ⊆ suslin E := Set.iUnion_subset hB_sub
  have hB'_meas : NullMeasurableSet B' μ := NullMeasurableSet.iUnion hB_meas
  have hB'_eq : μ B' = μ (suslin E) := by
    refine le_antisymm (measure_mono hB'_sub) ?_
    have hle : ∀ k : ℕ, μ (suslin E) ≤ μ B' + ((k : ENNReal) + 1)⁻¹ := fun k =>
      le_trans (hB_le k) (add_le_add (measure_mono (Set.subset_iUnion B k)) le_rfl)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (ε⁻¹ : NNReal)
    have h1 : ((k : ENNReal) + 1)⁻¹ ≤ (ε : ENNReal) := by
      have hk' : (ε : ENNReal)⁻¹ ≤ (k : ENNReal) + 1 := by
        calc (ε : ENNReal)⁻¹ = ((ε⁻¹ : NNReal) : ENNReal) := (ENNReal.coe_inv hε.ne').symm
          _ ≤ (k : ENNReal) := by
              rw [← ENNReal.coe_natCast k]
              exact ENNReal.coe_le_coe.mpr hk.le
          _ ≤ (k : ENNReal) + 1 := le_self_add
      simpa using ENNReal.inv_le_inv.mpr hk'
    exact le_trans (hle k) (add_le_add le_rfl h1)
  let M := toMeasurable μ (suslin E)
  have hBM : B' ⊆ M := hB'_sub.trans (subset_toMeasurable μ (suslin E))
  have hdiff0 : μ (M \ B') = 0 := by
    rw [measure_diff hBM hB'_meas (measure_ne_top μ B'), measure_toMeasurable, hB'_eq, tsub_self]
  have hSdiff0 : μ (suslin E \ B') = 0 :=
    measure_mono_null (Set.diff_subset_diff_left (subset_toMeasurable μ (suslin E))) hdiff0
  have hEq : suslin E = B' ∪ (suslin E \ B') := (Set.union_diff_cancel hB'_sub).symm
  rw [hEq]
  exact hB'_meas.union_null hSdiff0

abbrev universalCompletionBaire : MeasurableSpace Baire :=
  { MeasurableSet' := fun s => ∀ μ : Measure Baire, IsFiniteMeasure μ → NullMeasurableSet s μ
    measurableSet_empty := fun _ _ => nullMeasurableSet_empty
    measurableSet_compl := fun _ h μ hμ => (h μ hμ).compl
    measurableSet_iUnion := fun _ h μ hμ => NullMeasurableSet.iUnion fun n => h n μ hμ }

lemma universalCompletion_suslin
    (E : List ℕ → Set Baire)
    (hE : ∀ s, MeasurableSet[universalCompletionBaire] (E s)) :
    MeasurableSet[universalCompletionBaire] (suslin E) :=
  fun μ hμ => nullMeasurableSet_suslin μ E (fun s => hE s μ hμ)

/-! ### Part 2: Universal analytic set on Baire space -/

noncomputable def encPair : List ℕ × List ℕ ≃ ℕ :=
  Denumerable.eqv (List ℕ × List ℕ)

def univAnalytic (c : Baire) : Set Baire :=
  {x | ∃ y : Baire, ∀ n : ℕ, c (encPair (takeFn x n, takeFn y n)) = 0}

lemma univAnalytic_universal (A : Set Baire) (hA : AnalyticSet A) :
    ∃ c : Baire, univAnalytic c = A := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf_cont, hf_range⟩
  · refine ⟨fun _ => 1, ?_⟩
    ext x
    simp [univAnalytic]
  · classical
    let c : Baire := fun k =>
      if ∃ y : Baire,
          takeFn (f y) (encPair.symm k).1.length = (encPair.symm k).1 ∧
          takeFn y (encPair.symm k).2.length = (encPair.symm k).2
      then 0 else 1
    refine ⟨c, ?_⟩
    rw [← hf_range]
    ext x
    constructor
    · rintro ⟨y, hy⟩
      have hex : ∀ n : ℕ, ∃ yn : Baire, takeFn (f yn) n = takeFn x n ∧ takeFn yn n = takeFn y n := by
        intro n
        have hn := hy n
        simp only [c, Equiv.symm_apply_apply, takeFn_length] at hn
        split_ifs at hn with h
        exact h
      choose yn hyn_f hyn_y using hex
      have hy_tend : Tendsto yn atTop (𝓝 y) := by
        rw [tendsto_pi_nhds]
        intro i
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop i] with n hn
        have := congrArg (fun l : List ℕ => l[i]?) (hyn_y n)
        simpa [takeFn, hn] using this.symm
      have hfy_tend : Tendsto (fun n => f (yn n)) atTop (𝓝 (f y)) :=
        (hf_cont.tendsto y).comp hy_tend
      have hx_tend : Tendsto (fun n => f (yn n)) atTop (𝓝 x) := by
        rw [tendsto_pi_nhds]
        intro i
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop i] with n hn
        have := congrArg (fun l : List ℕ => l[i]?) (hyn_f n)
        simpa [takeFn, hn] using this.symm
      exact ⟨y, tendsto_nhds_unique hfy_tend hx_tend⟩
    · rintro ⟨y, rfl⟩
      refine ⟨y, fun n => ?_⟩
      simp only [c, Equiv.symm_apply_apply, takeFn_length]
      rw [if_pos ⟨y, rfl, rfl⟩]

lemma universalCompletion_preimage_univAnalytic (g : Baire → Baire) (hg : Continuous g) :
    MeasurableSet[universalCompletionBaire] {x : Baire | x ∈ univAnalytic (g x)} := by
  have hEq : {x : Baire | x ∈ univAnalytic (g x)} =
      suslin (fun v => {x : Baire | g x (encPair (takeFn x v.length, v)) = 0}) := by
    ext x
    simp [univAnalytic, suslin, takeFn_length]
  rw [hEq]
  refine universalCompletion_suslin _ fun v => ?_
  have hopen : IsOpen {x : Baire | g x (encPair (takeFn x v.length, v)) = 0} := by
    let h : Baire → ℕ := fun x => encPair (takeFn x v.length, v)
    have hh : Continuous h :=
      continuous_of_discreteTopology.comp ((continuous_takeFn v.length).prodMk continuous_const)
    have hU : {x : Baire | g x (h x) = 0} =
        ⋃ k : ℕ, (h ⁻¹' {k}) ∩ ((fun x => g x k) ⁻¹' {0}) := by
      ext x
      simp [Set.mem_iUnion]
    rw [hU]
    refine isOpen_iUnion fun k => IsOpen.inter ?_ ?_
    · exact (isOpen_discrete _).preimage hh
    · exact (isOpen_discrete _).preimage ((continuous_apply k).comp hg)
  intro μ _
  exact hopen.measurableSet.nullMeasurableSet

/-! ### Part 3: Well-founded NOR codes and game representation -/

inductive WFCode
  | leaf (c : Baire)
  | nor (f : ℕ → WFCode)

def WFCode.eval : WFCode → Set Baire
  | leaf c => univAnalytic c
  | nor f => (⋃ k : ℕ, (f k).eval)ᶜ

lemma exists_wfCode_of_generateFrom (A : Set Baire)
    (hA : MeasurableSet[MeasurableSpace.generateFrom {s : Set Baire | AnalyticSet s}] A) :
    ∃ t : WFCode, t.eval = A := by
  induction hA with
  | basic s hs =>
    rcases univAnalytic_universal s hs with ⟨c, hc⟩
    exact ⟨WFCode.leaf c, hc⟩
  | empty =>
    rcases univAnalytic_universal ∅ analyticSet_empty with ⟨c, hc⟩
    exact ⟨WFCode.leaf c, hc⟩
  | compl s _ ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨WFCode.nor (fun _ => t), ?_⟩
    simp [WFCode.eval, ht, Set.iInter_const]
  | iUnion f _ ih =>
    choose t ht using ih
    refine ⟨WFCode.nor (fun _ => WFCode.nor t), ?_⟩
    simp [WFCode.eval, ht, Set.iInter_const]

def WFCode.atNode : WFCode → List ℕ → Option WFCode
  | t, [] => some t
  | leaf _, _ :: _ => none
  | nor f, k :: rest => (f k).atNode rest

noncomputable def encNode : List ℕ × Option ℕ ≃ ℕ :=
  Denumerable.eqv (List ℕ × Option ℕ)

noncomputable def isLeaf (e : Baire) (s : List ℕ) : Bool :=
  e (encNode (s, none)) == 0

noncomputable def leafCode (e : Baire) (s : List ℕ) : Baire :=
  fun m => e (encNode (s, some m))

noncomputable def firstLeaf (e : Baire) (s : List ℕ) : Bool :=
  isLeaf e s && (List.range s.length).all (fun i => !isLeaf e (s.take i))

lemma continuous_isLeaf (s : List ℕ) : Continuous (fun e : Baire => isLeaf e s) := by
  show Continuous ((fun n : ℕ => n == 0) ∘ fun e : Baire => e (encNode (s, none)))
  exact continuous_of_discreteTopology.comp (continuous_apply (encNode (s, none)))

lemma continuous_leafCode (s : List ℕ) : Continuous (fun e : Baire => leafCode e s) :=
  continuous_pi fun m => continuous_apply (encNode (s, some m))

lemma continuous_firstLeaf (s : List ℕ) : Continuous (fun e : Baire => firstLeaf e s) := by
  rw [continuous_discrete_rng]
  intro b
  have h1 : IsOpen {e : Baire | firstLeaf e s = b} := by
    let proj : Baire → (Fin (s.length + 1) → Bool) := fun e i =>
      if h : i.1 < s.length then isLeaf e (s.take i.1) else isLeaf e s
    have hproj : Continuous proj := continuous_pi fun i => by
      by_cases h : i.1 < s.length
      · simp only [proj, dif_pos h]; exact continuous_isLeaf _
      · simp only [proj, dif_neg h]; exact continuous_isLeaf _
    let pred : (Fin (s.length + 1) → Bool) → Bool := fun v =>
      v ⟨s.length, Nat.lt_succ_self _⟩ &&
        (List.range s.length).all (fun i => if h : i < s.length then !v ⟨i, Nat.lt_succ_of_lt h⟩ else true)
    have hEq : ∀ e : Baire, firstLeaf e s = pred (proj e) := by
      intro e
      simp only [firstLeaf, pred, proj, lt_irrefl, ↓reduceDIte]
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true, List.all_eq_true]
      constructor
      · intro h i hi
        have hlt : i < s.length := List.mem_range.mp hi
        simpa [hlt] using h i hi
      · intro h i hi
        have hlt : i < s.length := List.mem_range.mp hi
        simpa [hlt] using h i hi
    have hpre : {e : Baire | firstLeaf e s = b} = proj ⁻¹' {v | pred v = b} := by
      ext e; simp [hEq]
    rw [hpre]
    exact (isOpen_discrete _).preimage hproj
  exact h1

noncomputable def encodeCode (t : WFCode) : Baire := fun n =>
  match encNode.symm n with
  | (s, none) =>
    match t.atNode s with
    | some (WFCode.nor _) => 1
    | _ => 0
  | (s, some m) =>
    match t.atNode s with
    | some (WFCode.leaf c) => c m
    | _ => 0

lemma isLeaf_encodeCode_leaf (c : Baire) (s : List ℕ) :
    isLeaf (encodeCode (WFCode.leaf c)) s = true := by
  cases s with
  | nil => simp [isLeaf, encodeCode, WFCode.atNode]
  | cons k rest => simp [isLeaf, encodeCode, WFCode.atNode]

lemma firstLeaf_encodeCode_leaf (c : Baire) (s : List ℕ) :
    firstLeaf (encodeCode (WFCode.leaf c)) s = true ↔ s = [] := by
  cases s with
  | nil => simp [firstLeaf, isLeaf_encodeCode_leaf]
  | cons k rest =>
    simp only [firstLeaf, isLeaf_encodeCode_leaf, Bool.true_and, List.all_eq_true,
      List.mem_range, Bool.not_eq_true', List.length_cons, reduceCtorEq, iff_false, not_forall]
    refine ⟨0, Nat.succ_pos _, ?_⟩
    simp [isLeaf_encodeCode_leaf]

lemma leafCode_encodeCode_leaf_nil (c : Baire) :
    leafCode (encodeCode (WFCode.leaf c)) [] = c := by
  funext m
  simp [leafCode, encodeCode, WFCode.atNode]

lemma isLeaf_encodeCode_nor_nil (f : ℕ → WFCode) :
    isLeaf (encodeCode (WFCode.nor f)) [] = false := by
  simp [isLeaf, encodeCode, WFCode.atNode]

lemma isLeaf_encodeCode_nor_cons (f : ℕ → WFCode) (k : ℕ) (s : List ℕ) :
    isLeaf (encodeCode (WFCode.nor f)) (k :: s) = isLeaf (encodeCode (f k)) s := by
  simp [isLeaf, encodeCode, WFCode.atNode]

lemma firstLeaf_encodeCode_nor_nil (f : ℕ → WFCode) :
    firstLeaf (encodeCode (WFCode.nor f)) [] = false := by
  simp [firstLeaf, isLeaf_encodeCode_nor_nil]

lemma firstLeaf_encodeCode_nor_cons (f : ℕ → WFCode) (k : ℕ) (s : List ℕ) :
    firstLeaf (encodeCode (WFCode.nor f)) (k :: s) = firstLeaf (encodeCode (f k)) s := by
  simp only [firstLeaf, isLeaf_encodeCode_nor_cons, List.length_cons]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · intro h i hi
    have := h (i + 1) (Nat.succ_lt_succ hi)
    simpa [List.take_succ_cons, isLeaf_encodeCode_nor_cons] using this
  · intro h i hi
    cases i with
    | zero => simp [isLeaf_encodeCode_nor_nil]
    | succ i =>
      simpa [List.take_succ_cons, isLeaf_encodeCode_nor_cons] using h i (Nat.lt_of_succ_lt_succ hi)

lemma leafCode_encodeCode_nor_cons (f : ℕ → WFCode) (k : ℕ) (s : List ℕ) :
    leafCode (encodeCode (WFCode.nor f)) (k :: s) = leafCode (encodeCode (f k)) s := by
  funext m
  simp [leafCode, encodeCode, WFCode.atNode]

def consistentAt (parity : ℕ) (σ : List ℕ → ℕ) (s : List ℕ) : Prop :=
  ∀ i (hi : i < s.length), i % 2 = parity → s[i] = σ (s.take i)

lemma consistentAt_nil (parity : ℕ) (σ : List ℕ → ℕ) : consistentAt parity σ [] := by
  intro i hi; exact absurd hi (Nat.not_lt_zero i)

lemma consistentAt_one_cons (σ : List ℕ → ℕ) (k : ℕ) (s : List ℕ) :
    consistentAt 1 σ (k :: s) ↔ consistentAt 0 (fun t => σ (k :: t)) s := by
  constructor
  · intro h i hi hmod
    have := h (i + 1) (Nat.succ_lt_succ hi) (by omega)
    simpa [List.take_succ_cons] using this
  · intro h i hi hmod
    cases i with
    | zero => omega
    | succ i =>
      have := h i (Nat.lt_of_succ_lt_succ hi) (by omega)
      simpa [List.take_succ_cons] using this

lemma consistentAt_zero_cons (σ : List ℕ → ℕ) (k : ℕ) (s : List ℕ) :
    consistentAt 0 σ (k :: s) ↔ k = σ [] ∧ consistentAt 1 (fun t => σ (k :: t)) s := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (Nat.succ_pos _) rfl, ?_⟩
    intro i hi hmod
    have := h (i + 1) (Nat.succ_lt_succ hi) (by omega)
    simpa [List.take_succ_cons] using this
  · rintro ⟨hk, h⟩ i hi hmod
    cases i with
    | zero => simpa using hk
    | succ i =>
      have := h i (Nat.lt_of_succ_lt_succ hi) (by omega)
      simpa [List.take_succ_cons] using this

def winGame (parity : ℕ) (e x : Baire) (σ : List ℕ → ℕ) : Prop :=
  ∀ s : List ℕ, consistentAt parity σ s → firstLeaf e s = true →
    if (s.length + parity) % 2 = 1 then x ∈ univAnalytic (leafCode e s)
    else x ∉ univAnalytic (leafCode e s)

lemma wfCode_eval_iff_winGame (t : WFCode) (x : Baire) :
    (x ∈ t.eval ↔ ∃ σ, winGame 1 (encodeCode t) x σ) ∧
    (x ∉ t.eval ↔ ∃ σ, winGame 0 (encodeCode t) x σ) := by
  induction t with
  | leaf c =>
    constructor
    · constructor
      · intro hx
        refine ⟨fun _ => 0, fun s _ hfl => ?_⟩
        rw [firstLeaf_encodeCode_leaf] at hfl
        subst hfl
        simpa [WFCode.eval, leafCode_encodeCode_leaf_nil] using hx
      · rintro ⟨σ, hσ⟩
        have := hσ [] (consistentAt_nil 1 σ) ((firstLeaf_encodeCode_leaf c []).mpr rfl)
        simpa [WFCode.eval, leafCode_encodeCode_leaf_nil] using this
    · constructor
      · intro hx
        refine ⟨fun _ => 0, fun s _ hfl => ?_⟩
        rw [firstLeaf_encodeCode_leaf] at hfl
        subst hfl
        simpa [WFCode.eval, leafCode_encodeCode_leaf_nil] using hx
      · rintro ⟨σ, hσ⟩
        have := hσ [] (consistentAt_nil 0 σ) ((firstLeaf_encodeCode_leaf c []).mpr rfl)
        simpa [WFCode.eval, leafCode_encodeCode_leaf_nil] using this
  | nor f ih =>
    constructor
    · simp only [WFCode.eval, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      constructor
      · intro hx
        have h1 : ∀ k, ∃ σ, winGame 0 (encodeCode (f k)) x σ := fun k => (ih k).2.mp (hx k)
        choose σk hσk using h1
        refine ⟨fun s => match s with | [] => 0 | k :: rest => σk k rest, ?_⟩
        intro s hcons hfl
        cases s with
        | nil => simp [firstLeaf_encodeCode_nor_nil] at hfl
        | cons k rest =>
          rw [consistentAt_one_cons] at hcons
          rw [firstLeaf_encodeCode_nor_cons] at hfl
          have := hσk k rest hcons hfl
          have hmod : ((k :: rest).length + 1) % 2 = (rest.length + 0) % 2 := by
            simp; omega
          rw [hmod, leafCode_encodeCode_nor_cons]
          exact this
      · rintro ⟨σ, hσ⟩ k
        apply (ih k).2.mpr
        refine ⟨fun rest => σ (k :: rest), fun rest hcons hfl => ?_⟩
        have hcons' : consistentAt 1 σ (k :: rest) := (consistentAt_one_cons σ k rest).mpr hcons
        have hfl' : firstLeaf (encodeCode (WFCode.nor f)) (k :: rest) = true := by
          rwa [firstLeaf_encodeCode_nor_cons]
        have := hσ (k :: rest) hcons' hfl'
        have hmod : ((k :: rest).length + 1) % 2 = (rest.length + 0) % 2 := by
          simp; omega
        rw [hmod, leafCode_encodeCode_nor_cons] at this
        exact this
    · simp only [WFCode.eval, Set.mem_compl_iff, not_not, Set.mem_iUnion]
      constructor
      · rintro ⟨k, hx⟩
        rcases (ih k).1.mp hx with ⟨σ', hσ'⟩
        refine ⟨fun s => match s with | [] => k | _ :: rest => σ' rest, ?_⟩
        intro s hcons hfl
        cases s with
        | nil => simp [firstLeaf_encodeCode_nor_nil] at hfl
        | cons k' rest =>
          rw [consistentAt_zero_cons] at hcons
          rcases hcons with ⟨hk', hcons⟩
          rw [hk'] at hfl ⊢
          rw [firstLeaf_encodeCode_nor_cons] at hfl
          have := hσ' rest hcons hfl
          have hmod : ((k :: rest).length + 0) % 2 = (rest.length + 1) % 2 := by
            simp
          rw [hmod, leafCode_encodeCode_nor_cons]
          exact this
      · rintro ⟨σ, hσ⟩
        refine ⟨σ [], (ih (σ [])).1.mpr ⟨fun rest => σ (σ [] :: rest), ?_⟩⟩
        intro rest hcons hfl
        have hcons' : consistentAt 0 σ (σ [] :: rest) :=
          (consistentAt_zero_cons σ (σ []) rest).mpr ⟨rfl, hcons⟩
        have hfl' : firstLeaf (encodeCode (WFCode.nor f)) (σ [] :: rest) = true := by
          rwa [firstLeaf_encodeCode_nor_cons]
        have := hσ (σ [] :: rest) hcons' hfl'
        have hmod : ((σ [] :: rest).length + 0) % 2 = (rest.length + 1) % 2 := by
          simp
        rw [hmod, leafCode_encodeCode_nor_cons] at this
        exact this

/-! ### Part 4: Suslin representation of the diagonal on Baire space -/

noncomputable def eList : ℕ ≃ List ℕ :=
  (Denumerable.eqv (List ℕ)).symm

def covered (n : ℕ) (s : List ℕ) : Prop :=
  ∀ i, i < s.length → i % 2 = 1 → eList.symm (s.take i) < n

def consistentList (u : List ℕ) (s : List ℕ) : Prop :=
  ∀ i (hi : i < s.length), i % 2 = 1 → (hu : eList.symm (s.take i) < u.length) →
    s[i] = u[eList.symm (s.take i)]

noncomputable def diagFamily (u : List ℕ) : Set Baire :=
  ⋂ k : Fin u.length,
    {x : Baire |
      covered u.length (eList k.1) →
      consistentList u (eList k.1) →
      firstLeaf x (eList k.1) = true →
      if ((eList k.1).length + 1) % 2 = 1 then x ∈ univAnalytic (leafCode x (eList k.1))
      else x ∉ univAnalytic (leafCode x (eList k.1))}

lemma universalCompletion_firstLeaf (s : List ℕ) :
    MeasurableSet[universalCompletionBaire] {x : Baire | firstLeaf x s = true} := by
  intro μ _
  exact ((isOpen_discrete ({true} : Set Bool)).preimage
    (continuous_firstLeaf s)).measurableSet.nullMeasurableSet

lemma universalCompletion_diagFamily (u : List ℕ) :
    MeasurableSet[universalCompletionBaire] (diagFamily u) := by
  let _ : MeasurableSpace Baire := universalCompletionBaire
  refine MeasurableSet.iInter fun k => ?_
  let s := eList k.1
  have h1 : MeasurableSet[universalCompletionBaire] {x : Baire | firstLeaf x s = true} :=
    universalCompletion_firstLeaf s
  have h2 : MeasurableSet[universalCompletionBaire]
      {x : Baire | if (s.length + 1) % 2 = 1 then x ∈ univAnalytic (leafCode x s)
        else x ∉ univAnalytic (leafCode x s)} := by
    split_ifs
    · exact universalCompletion_preimage_univAnalytic (fun x => leafCode x s) (continuous_leafCode s)
    · exact (universalCompletion_preimage_univAnalytic (fun x => leafCode x s)
        (continuous_leafCode s)).compl
  by_cases hcov : covered u.length s ∧ consistentList u s
  · have hEq : {x : Baire | covered u.length s → consistentList u s → firstLeaf x s = true →
        if (s.length + 1) % 2 = 1 then x ∈ univAnalytic (leafCode x s)
        else x ∉ univAnalytic (leafCode x s)} =
        {x : Baire | firstLeaf x s = true}ᶜ ∪
        {x : Baire | if (s.length + 1) % 2 = 1 then x ∈ univAnalytic (leafCode x s)
          else x ∉ univAnalytic (leafCode x s)} := by
      ext x
      simp [hcov.1, hcov.2, imp_iff_not_or]
    rw [hEq]
    exact h1.compl.union h2
  · have hEq : {x : Baire | covered u.length s → consistentList u s → firstLeaf x s = true →
        if (s.length + 1) % 2 = 1 then x ∈ univAnalytic (leafCode x s)
        else x ∉ univAnalytic (leafCode x s)} = Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro hc1 hc2
      exact absurd ⟨hc1, hc2⟩ hcov
    rw [hEq]
    exact MeasurableSet.univ

lemma mem_suslin_diagFamily_iff (x : Baire) :
    x ∈ suslin diagFamily ↔ ∃ σ : List ℕ → ℕ, winGame 1 x x σ := by
  constructor
  · intro hx
    simp only [suslin, Set.mem_iUnion, Set.mem_iInter] at hx
    rcases hx with ⟨α, hα⟩
    refine ⟨fun t => α (eList.symm t), fun s hcons hfl => ?_⟩
    let N := max (eList.symm s + 1)
      ((Finset.range s.length).sup (fun i => eList.symm (s.take i) + 1))
    have hN_s : eList.symm s < N := Nat.lt_of_succ_le (le_max_left _ _)
    have hcov : covered (takeFn α N).length s := by
      rw [takeFn_length]
      intro i hi _
      have : eList.symm (s.take i) + 1 ≤ N :=
        le_trans (Finset.le_sup (f := fun i => eList.symm (s.take i) + 1) (Finset.mem_range.mpr hi))
          (le_max_right _ _)
      omega
    have hcl : consistentList (takeFn α N) s := by
      intro i hi hmod hu
      simp only [takeFn, List.getElem_ofFn]
      exact hcons i hi hmod
    have hmem := hα N
    simp only [diagFamily, Set.mem_iInter, Set.mem_setOf_eq] at hmem
    have hspec := hmem ⟨eList.symm s, by rw [takeFn_length]; exact hN_s⟩
    simp only [Equiv.apply_symm_apply] at hspec
    exact hspec hcov hcl hfl
  · rintro ⟨σ, hσ⟩
    refine Set.mem_iUnion.mpr ⟨fun n => σ (eList n), Set.mem_iInter.mpr fun N => ?_⟩
    simp only [diagFamily, Set.mem_iInter, Set.mem_setOf_eq]
    intro k hcov hcl hfl
    have hcons : consistentAt 1 σ (eList k.1) := by
      intro i hi hmod
      have hu : eList.symm ((eList k.1).take i) < (takeFn (fun n => σ (eList n)) N).length :=
        hcov i hi hmod
      have h1 := hcl i hi hmod hu
      simpa [takeFn] using h1
    exact hσ (eList k.1) hcons hfl

noncomputable def baireCounterexample : Set Baire :=
  (suslin diagFamily)ᶜ

lemma baireCounterexample_um :
    ∀ μ : Measure Baire, IsFiniteMeasure μ → NullMeasurableSet baireCounterexample μ :=
  (universalCompletion_suslin diagFamily universalCompletion_diagFamily).compl

lemma baireCounterexample_not_analyticallyMeasurable :
    ¬ MeasurableSet[MeasurableSpace.generateFrom {s : Set Baire | AnalyticSet s}]
      baireCounterexample := by
  intro hD
  rcases exists_wfCode_of_generateFrom baireCounterexample hD with ⟨t, ht⟩
  let e := encodeCode t
  have h1 : e ∈ baireCounterexample ↔ e ∈ suslin diagFamily := by
    rw [← ht, (wfCode_eval_iff_winGame t e).1, mem_suslin_diagFamily_iff]
  have h2 : e ∈ baireCounterexample ↔ e ∉ suslin diagFamily := Iff.rfl
  exact iff_not_self (h1.symm.trans h2)

/-! ### Part 5: Transfer from Baire space to ℝ via Borel isomorphism -/

lemma not_countable_baire : ¬ Countable Baire := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat Baire
  let g : Baire := fun n => f n n + 1
  obtain ⟨k, hk⟩ := hf g
  have hkk : f k k = g k := congrFun hk k
  simp [g] at hkk

lemma not_countable_real : ¬ Countable ℝ := fun _ =>
  Cardinal.not_countable_real (Set.to_countable Set.univ)

noncomputable def baireEquivReal : Baire ≃ᵐ ℝ :=
  PolishSpace.measurableEquivOfNotCountable not_countable_baire not_countable_real

lemma analyticSet_preimage_baireEquivReal {t : Set ℝ} (ht : AnalyticSet t) :
    AnalyticSet (baireEquivReal ⁻¹' t) := by
  rw [AnalyticSet] at ht
  rcases ht with rfl | ⟨f, hf_cont, hf_range⟩
  · simp [analyticSet_empty]
  · have hEq : baireEquivReal ⁻¹' t = (baireEquivReal.symm ∘ f) '' Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.image_univ, Set.mem_range, Function.comp_apply]
      rw [← hf_range]
      simp only [Set.mem_range]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨y, by rw [hy, baireEquivReal.symm_apply_apply]⟩
      · rintro ⟨y, hy⟩
        exact ⟨y, by rw [← hy, baireEquivReal.apply_symm_apply]⟩
    rw [hEq]
    exact MeasurableSet.univ.analyticSet_image
      (baireEquivReal.symm.measurable.comp hf_cont.measurable)

lemma measurable_baireEquivReal_analytic :
    @Measurable Baire ℝ
      (MeasurableSpace.generateFrom {s : Set Baire | AnalyticSet s})
      (MeasurableSpace.generateFrom {t : Set ℝ | AnalyticSet t})
      baireEquivReal := by
  letI : MeasurableSpace Baire :=
    MeasurableSpace.generateFrom {s : Set Baire | AnalyticSet s}
  refine measurable_generateFrom fun t ht => ?_
  exact MeasurableSpace.measurableSet_generateFrom (analyticSet_preimage_baireEquivReal ht)

end OMA.P_mo_396694

theorem OMA.solution : type_of% @OMA.S_mo_396694.main := by
  let s : Set ℝ := OMA.P_mo_396694.baireEquivReal '' OMA.P_mo_396694.baireCounterexample
  refine ⟨s, ?_, ?_⟩
  · intro μ hμ
    have hfin : MeasureTheory.IsFiniteMeasure (μ.map OMA.P_mo_396694.baireEquivReal.symm) :=
      MeasureTheory.Measure.isFiniteMeasure_map μ OMA.P_mo_396694.baireEquivReal.symm
    have h1 : MeasureTheory.NullMeasurableSet OMA.P_mo_396694.baireCounterexample
        (μ.map OMA.P_mo_396694.baireEquivReal.symm) :=
      OMA.P_mo_396694.baireCounterexample_um _ hfin
    have h2 : MeasureTheory.NullMeasurableSet
        (OMA.P_mo_396694.baireEquivReal.symm ⁻¹' OMA.P_mo_396694.baireCounterexample) μ :=
      h1.preimage (OMA.P_mo_396694.baireEquivReal.symm.measurable.quasiMeasurePreserving μ)
    have hEq : s = OMA.P_mo_396694.baireEquivReal.symm ⁻¹' OMA.P_mo_396694.baireCounterexample := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨OMA.P_mo_396694.baireEquivReal.symm x, hx, by simp⟩
    rwa [hEq]
  · intro hs
    apply OMA.P_mo_396694.baireCounterexample_not_analyticallyMeasurable
    have hpre : OMA.P_mo_396694.baireEquivReal ⁻¹' s = OMA.P_mo_396694.baireCounterexample :=
      OMA.P_mo_396694.baireEquivReal.preimage_image _
    rw [← hpre]
    exact hs.preimage OMA.P_mo_396694.measurable_baireEquivReal_analytic
