import OMAReductions.R_arxiv_2407_06734_R1

open Set Filter Finset MeasureTheory
open scoped ENNReal

namespace OMA.StepVariation

private def transfer (p q : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (min (p (i+1)) (q (j+1)) - min (p i) (q (j+1))) -
  (min (p (i+1)) (q j) - min (p i) (q j))

private lemma min_diff {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    min b t - min a t = max 0 (min (b-a) (t-a)) := by
  rcases le_total t a with h | h
  · rw [min_eq_right (h.trans hab), min_eq_right h, sub_self,
      max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))]
  · rw [min_eq_left h, max_eq_right (le_min (sub_nonneg.mpr hab) (sub_nonneg.mpr h))]
    rcases le_total t b with h' | h'
    · rw [min_eq_right h', min_eq_right (sub_le_sub_right h' _)]
    · rw [min_eq_left h', min_eq_left (sub_le_sub_right h' _)]

private lemma transfer_nonneg {p q : ℕ → ℝ} (hp : Monotone p) (hq : Monotone q) (i j : ℕ) :
    0 ≤ transfer p q i j := by
  apply sub_nonneg.mpr
  rw [min_diff (hp (Nat.le_succ i)), min_diff (hp (Nat.le_succ i))]
  exact max_le_max le_rfl (min_le_min_left _ (sub_le_sub_right (hq (Nat.le_succ j)) _))

private lemma transfer_prefix {p q : ℕ → ℝ} (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (s t : ℕ) :
    (∑ i ∈ range s, ∑ j ∈ range t, transfer p q i j) = min (p s) (q t) := by
  have row (i : ℕ) : (∑ j ∈ range t, transfer p q i j) = min (p (i+1)) (q t) - min (p i) (q t) := by
    simpa [transfer, hq0, hp] using
      (sum_range_sub (fun k => min (p (i+1)) (q k) - min (p i) (q k)) t)
  simp_rw [row]
  rw [sum_range_sub (fun i => min (p i) (q t))]
  simp [hp0, hq]

private lemma sum_before {s n : ℕ} (h : s ≤ n) (f : ℕ → ℝ) :
    (∑ i ∈ range n, if i < s then f i else 0) = ∑ i ∈ range s, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, Finset.mem_range]
  omega

private lemma sum_after {s n : ℕ} (h : s ≤ n) (f : ℕ → ℝ) :
    (∑ i ∈ range n, if s ≤ i then f i else 0) = (∑ i ∈ range n, f i) - ∑ i ∈ range s, f i := by
  rw [← sum_before h f, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : s ≤ i
  · simp [hi, not_lt_of_ge hi]
  · simp [hi, lt_of_not_ge hi]

private lemma transfer_cell {p q : ℕ → ℝ} (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hm : Monotone p)
    {t n : ℕ} (ht : t ≤ n) (hpn : p n = q n) (hpt : q t ≤ p t) :
    (∑ i ∈ range n, ∑ j ∈ range n, if i < t ∧ t ≤ j then transfer p q i j else 0) = p t - q t := by
  have hrow (i : ℕ) : (∑ j ∈ range n, if i < t ∧ t ≤ j then transfer p q i j else 0) =
      if i < t then (∑ j ∈ range n, transfer p q i j) - (∑ j ∈ range t, transfer p q i j) else 0 := by
    by_cases hi : i < t
    · simpa only [hi, true_and, if_true] using sum_after ht (transfer p q i)
    · simp [hi]
  simp_rw [hrow]
  rw [sum_before ht, sum_sub_distrib, transfer_prefix hp0 hq0 hp hq,
    transfer_prefix hp0 hq0 hp hq, min_eq_right hpt, ← hpn, min_eq_left (hm ht)]

-- Match the positive and negative jumps in order of their cumulative mass.
private lemma decompose (n : ℕ) (a : ℕ → ℝ) (h0 : a 0 = 0) (hn : a n = 0)
    (ha : ∀ i, 0 ≤ a i) :
    ∃ w : ℕ → ℕ → ℝ, (∀ i j, 0 ≤ w i j) ∧ (∀ i j, j < i → w i j = 0) ∧
      2 * (∑ i ∈ range n, ∑ j ∈ range n, w i j) = ∑ i ∈ range n, |a (i+1) - a i| ∧
      ∀ t ≤ n, (∑ i ∈ range n, ∑ j ∈ range n, if i < t ∧ t ≤ j then w i j else 0) = a t := by
  let d (i : ℕ) := a (i+1) - a i
  let p (k : ℕ) := ∑ i ∈ range k, max (d i) 0
  let q (k : ℕ) := ∑ i ∈ range k, max (-d i) 0
  have hp0 : p 0 = 0 := by simp [p]
  have hq0 : q 0 = 0 := by simp [q]
  have hp : Monotone p := monotone_nat_of_le_succ fun i => by
    rw [show p (i+1) = p i + max (d i) 0 from sum_range_succ ..]
    exact le_add_of_nonneg_right (le_max_right _ _)
  have hq : Monotone q := monotone_nat_of_le_succ fun i => by
    rw [show q (i+1) = q i + max (-d i) 0 from sum_range_succ ..]
    exact le_add_of_nonneg_right (le_max_right _ _)
  have hp' (i : ℕ) : 0 ≤ p i := hp0 ▸ hp (Nat.zero_le i)
  have hq' (i : ℕ) : 0 ≤ q i := hq0 ▸ hq (Nat.zero_le i)
  have hnet (t : ℕ) : p t - q t = a t := by
    have hs : (∑ i ∈ range t, d i) = a t := by
      dsimp [d]
      rw [sum_range_sub, h0, sub_zero]
    dsimp [p,q]
    rw [← sum_sub_distrib, ← hs]
    apply sum_congr rfl
    intro i _
    change max (d i) 0 - max (-d i) 0 = d i
    rcases le_total 0 (d i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hle (t : ℕ) : q t ≤ p t := sub_nonneg.mp ((hnet t).symm ▸ ha t)
  have heq : p n = q n := sub_eq_zero.mp ((hnet n).trans hn)
  refine ⟨transfer p q, transfer_nonneg hp hq, ?_, ?_, ?_⟩
  · intro i j hij
    have hb : q (j+1) ≤ p i := (hle _).trans (hp (by omega))
    have hb' : q j ≤ p i := (hq (Nat.le_succ j)).trans hb
    have hc := hp (Nat.le_succ i)
    simp [transfer, min_eq_right hb, min_eq_right hb', min_eq_right (hb.trans hc), min_eq_right (hb'.trans hc)]
  · rw [transfer_prefix hp0 hq0 hp' hq', ← heq, min_self, two_mul]
    conv_lhs => arg 2; rw [heq]
    dsimp [p,q]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change max (d i) 0 + max (-d i) 0 = |d i|
    rcases le_total 0 (d i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
  · intro t ht
    exact (transfer_cell hp0 hq0 hp' hq' hp ht heq (hle t)).trans (hnet t)

-- One increasing sequence of samples visits every interval between the cuts.
private lemma samples {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ) (hb : StrictMono b)
    (M : ℝ) (hlo : ∀ i, -M < b i) (hhi : ∀ i, b i < M) :
    ∃ s : ℕ → ℝ, s 0 = -M ∧ s n = M ∧ Monotone s ∧
      ∀ i : Fin n, s i.val < b i ∧ b i < s (i.val+1) := by
  let s (j : ℕ) : ℝ := if j = 0 then -M
    else if h : j < n then (b ⟨j-1, by omega⟩ + b ⟨j,h⟩) / 2 else M
  have sep (i : Fin n) : s i.val < b i ∧ b i < s (i.val+1) := by
    constructor
    · by_cases hi : i.val = 0
      · simpa only [s, hi, if_true] using hlo i
      · have ht : b ⟨i.val-1, by have := i.isLt; omega⟩ < b i := hb (by
          change i.val-1 < i.val
          omega)
        simp only [s, hi, if_false, dif_pos i.isLt]
        linarith
    · by_cases hi : i.val+1 < n
      · have ht : b i < b ⟨i.val+1, hi⟩ := hb (by exact Nat.lt_succ_self _)
        simp only [s, Nat.add_one_ne_zero, if_false, dif_pos hi, Nat.add_sub_cancel]
        linarith
      · simpa only [s, Nat.add_one_ne_zero, if_false, dif_neg hi] using hhi i
  refine ⟨s, by simp [s], by simp [s, hn.ne'], ?_, sep⟩
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < n
  · exact ((sep ⟨i,hi⟩).1.trans (sep ⟨i,hi⟩).2).le
  · have hi0 : i ≠ 0 := by omega
    have hi' : ¬ i+1 < n := by omega
    simp [s, hi, hi', hi0]

private lemma find_cell {n : ℕ} (b : Fin n → ℝ) (hb : Monotone b) (s : ℕ → ℝ) (hs : Monotone s)
    (hsep : ∀ i : Fin n, s i.val < b i ∧ b i < s (i.val+1)) {y : ℝ} (hy : y ∉ Set.range b) :
    ∃ t ≤ n, (∀ i : Fin n, i.val < t → b i < y ∧ b i < s t) ∧
             (∀ i : Fin n, t ≤ i.val → y < b i ∧ s t < b i) := by
  classical
  let good (j : ℕ) : Prop := ∀ i : Fin n, i.val = j → y < b i
  have hn : good n := fun i hi => (i.isLt.ne hi).elim
  let t := Nat.find (show ∃ j, good j from ⟨n, hn⟩)
  have ht : t ≤ n := Nat.find_min' _ hn
  have hgood : good t := Nat.find_spec _
  refine ⟨t, ht, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, (hsep i).2.trans_le (hs (by omega))⟩
    apply lt_of_le_of_ne _ (fun he => hy ⟨i, he⟩)
    by_contra! hiy
    apply Nat.find_min (show ∃ j, good j from ⟨n, hn⟩) hi
    intro j hj
    exact (show j = i from Fin.ext hj).symm ▸ hiy
  · intro i hi
    have htn : t < n := hi.trans_lt i.isLt
    exact ⟨(hgood ⟨t,htn⟩ rfl).trans_le (hb hi), (hs hi).trans_lt (hsep i).1⟩

private lemma sum_fin_pair (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, f i.val j.val) = ∑ i ∈ range n, ∑ j ∈ range n, f i j := by
  calc
    _ = ∑ i : Fin n, ∑ j ∈ range n, f i.val j := by
      apply sum_congr rfl
      intro i _
      exact Fin.sum_univ_eq_sum_range (f i.val) n
    _ = _ := Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, f i j) n

private lemma step_representation {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hbv : BoundedVariationOn g univ)
    (hsupp : ∃ R : ℝ, ∀ x ∉ Icc (-R) R, g x = 0)
    (hstep : ∃ cuts : Finset ℝ, ∀ x y : ℝ, x ≤ y → Disjoint (Icc x y) (cuts : Set ℝ) → g x = g y) :
    ∃ (n : ℕ) (b : Fin n → ℝ) (w : Fin n × Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ 2 * ∑ i, w i ≤ (eVariationOn g univ).toReal ∧
      ∀ᵐ y ∂(volume : Measure ℝ),
        g y = ∑ i, (Ioc (b i.1) (max (b i.1) (b i.2))).indicator (fun _ => w i) y := by
  classical
  obtain ⟨R,hR⟩ := hsupp
  obtain ⟨cuts₀,hcuts⟩ := hstep
  let cuts := insert (0 : ℝ) cuts₀
  let n := cuts.card
  have hn : 0 < n := card_pos.mpr ⟨0, mem_insert_self ..⟩
  let b := cuts.orderEmbOfFin (k := n) rfl
  have hb : StrictMono b := b.strictMono
  have hbc : Set.range b = cuts := cuts.range_orderEmbOfFin rfl
  have hmem (i : Fin n) : b i ∈ (cuts : Set ℝ) := hbc ▸ ⟨i,rfl⟩
  obtain ⟨B,hB⟩ := cuts.finite_toSet.bddAbove
  obtain ⟨A,hA⟩ := cuts.finite_toSet.bddBelow
  let M := max R (max B (-A)) + 1
  have hRM : R < M := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hAM : -M < A := by
    have hbnd := (le_max_right B (-A)).trans (le_max_right R (max B (-A)))
    dsimp [M]
    linarith
  have hBM : B < M :=
    lt_add_of_le_of_pos ((le_max_left B (-A)).trans (le_max_right R (max B (-A)))) zero_lt_one
  obtain ⟨s,hs0,hsn,hsm,hsep⟩ := samples hn b hb M
    (fun i => hAM.trans_le (hA (hmem i))) (fun i => (hB (hmem i)).trans_lt hBM)
  let a (j : ℕ) := g (s j)
  have ha0 : a 0 = 0 := by
    dsimp [a]
    rw [hs0]
    exact hR _ (fun h => (not_le_of_gt (neg_lt_neg hRM)) h.1)
  have han : a n = 0 := by
    dsimp [a]
    rw [hsn]
    exact hR _ (fun h => (not_le_of_gt hRM) h.2)
  obtain ⟨w, hw, hwzero, hwvar, hwcell⟩ := decompose n a ha0 han (fun j => hg (s j))
  have hedist := eVariationOn.sum_le (f := g) (s := univ) (n := n) hsm (fun _ => mem_univ _)
  have hreal := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hbv hedist) hbv).mpr hedist
  have hvar : (∑ i ∈ range n, |a (i+1) - a i|) ≤ (eVariationOn g univ).toReal := by
    rw [ENNReal.toReal_sum] at hreal
    · simpa only [← dist_edist, Real.dist_eq, a] using hreal
    · simp
  refine ⟨n, b, fun i => w i.1.val i.2.val, fun _ => hw _ _, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    change 2 * (∑ i : Fin n, ∑ j : Fin n, w i.val j.val) ≤ _
    rw [sum_fin_pair n w, hwvar]
    exact hvar
  have havoid : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ Set.range b := by
    rw [hbc, ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using cuts.finite_toSet.measure_zero (volume : Measure ℝ)
  filter_upwards [havoid] with y hy
  obtain ⟨t,ht,below,above⟩ := find_cell b hb.monotone s hsm hsep hy
  have hdis : Disjoint (uIcc y (s t)) (cuts₀ : Set ℝ) := by
    apply Set.disjoint_left.mpr
    intro c hc hc₀
    have hcall : c ∈ (cuts : Set ℝ) := mem_insert_of_mem hc₀
    obtain ⟨i,rfl⟩ := hbc.symm ▸ hcall
    rcases lt_or_ge i.val t with h | h
    · exact (not_le_of_gt (lt_min (below i h).1 (below i h).2)) hc.1
    · exact (not_le_of_gt (max_lt (above i h).1 (above i h).2)) hc.2
  have hgy : g y = a t := by
    rcases le_total y (s t) with h | h
    · exact hcuts _ _ h (by simpa [uIcc_of_le h] using hdis)
    · exact (hcuts _ _ h (by simpa [uIcc_comm y (s t), uIcc_of_le h] using hdis)).symm
  rw [hgy, Fintype.sum_prod_type, ← hwcell t ht]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, if i.val<t ∧ t≤j.val then w i.val j.val else 0 :=
      (sum_fin_pair n (fun i j => if i < t ∧ t ≤ j then w i j else 0)).symm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases hij : i ≤ j
      · rw [max_eq_right (hb.monotone hij)]
        have hmem : y ∈ Ioc (b i) (b j) ↔ i.val < t ∧ t ≤ j.val := by
          constructor
          · intro h
            constructor
            · by_contra! hi
              exact (not_lt_of_gt (above i hi).1) h.1
            · by_contra! hj
              exact (not_le_of_gt (below j hj).1) h.2
          · rintro ⟨hi,hj⟩
            exact ⟨(below i hi).1,(above j hj).1.le⟩
        simp only [indicator_apply, hmem]
      · have hz := hwzero i.val j.val (lt_of_not_ge hij)
        simp [hz]

private lemma indicator_integral (a b l h c : ℝ) (hab : a ≤ b) :
    (∫ y in a..b, (Ioc l h).indicator (fun _ => c) y) =
      c * max 0 (min b h - max a l) := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc, setIntegral_const]
  simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal', max_comm l a, min_comm h b,
    smul_eq_mul, mul_comm, max_comm (min b h - max a l) 0]

private lemma averages {ι : Type*} [Fintype ι] (g : ℝ → ℝ) (hg : ∀ y, 0 ≤ g y)
    (l h c : ι → ℝ)
    (hf : ∀ᵐ y ∂(volume : Measure ℝ), g y = ∑ i, (Ioc (l i) (h i)).indicator (fun _ => c i) y)
    (x r : ℝ) (hr : 0 < r) :
    (1 / (2*r)) * (∫ y in (x-r)..(x+r), |g y|) =
      ∑ i, c i * (max 0 (min (x+r) (h i) - max (x-r) (l i)) / (2*r)) := by
  have hle : x-r ≤ x+r := by linarith
  have hcong : (∫ y in (x-r)..(x+r), |g y|) =
      ∫ y in (x-r)..(x+r), ∑ i, (Ioc (l i) (h i)).indicator (fun _ => c i) y := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf] with y hy _
    rwa [abs_of_nonneg (hg y)]
  rw [hcong, intervalIntegral.integral_finsetSum, mul_sum]
  · apply sum_congr rfl
    intro i _
    rw [indicator_integral _ _ _ _ _ hle]
    ring
  · intro i _
    exact ((integrableOn_const (C := c i) (by simp [Real.volume_Ioc])).integrable_indicator
      measurableSet_Ioc).intervalIntegrable

end OMA.StepVariation

theorem OMA.solution : OMA.R_arxiv_2407_06734_R1.H3 := by
  intro g hg hbv hsupp hstep
  obtain ⟨n,b,w,hw,hvar,hrep⟩ := OMA.StepVariation.step_representation hg hbv hsupp hstep
  let e := (Fintype.equivFin (Fin n × Fin n)).symm
  let l (j : Fin n × Fin n) := b j.1
  let h (j : Fin n × Fin n) := max (b j.1) (b j.2)
  refine ⟨_, fun i => l (e i), fun i => h (e i), fun i => w (e i),
    fun _ => le_max_left .., fun _ => hw _, ?_, ?_⟩
  · rwa [e.sum_comp w]
  · intro x r hr
    rw [e.sum_comp (fun j => w j * (max 0 (min (x+r) (h j) - max (x-r) (l j)) / (2*r)))]
    exact OMA.StepVariation.averages g hg l h w hrep x r hr
