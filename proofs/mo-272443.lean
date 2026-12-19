import OMAStatements.S_mo_272443

open Filter Set OMA.S_mo_272443
open scoped BigOperators Topology

namespace SupportedRearrangements

theorem mem_of_fixed_complement {S : Set ℕ} {σ : ℕ ≃ ℕ}
    (hfix : ∀ n, n ∉ S → σ n = n) (n : ℕ) : σ n ∈ S ↔ n ∈ S := by
  by_cases hn : n ∈ S
  · refine ⟨fun _ => hn, fun _ => ?_⟩
    by_contra hσ
    have heq : σ n = n := σ.injective (hfix _ hσ)
    apply hσ
    rwa [heq]
  · rw [hfix _ hn]

theorem hasSum_difference_zero {a : ℕ → ℝ} {S : Set ℕ} {σ : ℕ ≃ ℕ}
    (hfix : ∀ n, n ∉ S → σ n = n)
    (hs : Summable (fun n => ‖S.indicator a n‖)) :
    HasSum (fun n => a (σ n) - a n) 0 := by
  have h := hs.of_norm.hasSum
  have hp : HasSum (fun n => S.indicator a (σ n)) (∑' n, S.indicator a n) :=
    (σ.hasSum_iff).2 h
  have hd := hp.sub h
  rw [sub_self] at hd
  have heq : (fun n => S.indicator a (σ n) - S.indicator a n) =
      (fun n => a (σ n) - a n) := by
    funext n
    by_cases hn : n ∈ S
    · have hσ := (mem_of_fixed_complement hfix n).2 hn
      simp [indicator_of_mem hn, indicator_of_mem hσ]
    · simp [hfix _ hn]
  rwa [heq] at hd

theorem tendsto_difference_zero {a : ℕ → ℝ} {S : Set ℕ} {σ : ℕ ≃ ℕ}
    (hfix : ∀ n, n ∉ S → σ n = n)
    (hs : Summable (fun n => ‖S.indicator a n‖)) :
    Tendsto (fun N => (∑ n ∈ Finset.range N, a (σ n)) - (∑ n ∈ Finset.range N, a n))
      atTop (𝓝 0) := by
  simpa only [Finset.sum_sub_distrib] using (hasSum_difference_zero hfix hs).tendsto_sum_nat

theorem tendsto_rearranged_partial_sums {a : ℕ → ℝ} {S : Set ℕ} {σ : ℕ ≃ ℕ} {L : ℝ}
    (hfix : ∀ n, n ∉ S → σ n = n)
    (hs : Summable (fun n => ‖S.indicator a n‖))
    (hL : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 L)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, a (σ n)) atTop (𝓝 L) := by
  simpa only [sub_add_cancel, zero_add] using (tendsto_difference_zero hfix hs).add hL

open Finset

private noncomputable def pairedSwap (P Q : Finset ℕ) (e : P ≃ Q) (x : ℕ) : ℕ :=
  if hx : x ∈ P then (e ⟨x, hx⟩).val
  else if hx : x ∈ Q then (e.symm ⟨x, hx⟩).val else x

private theorem pairedSwap_involutive {P Q : Finset ℕ} (e : P ≃ Q)
    (hd : Disjoint P Q) : Function.Involutive (pairedSwap P Q e) := by
  intro x
  by_cases hx : x ∈ P
  · let y : Q := e ⟨x, hx⟩
    have hy : (y : ℕ) ∈ Q := y.property
    have hy' : (y : ℕ) ∉ P := fun H => Finset.disjoint_left.mp hd H hy
    have ht : pairedSwap P Q e x = (y : ℕ) := by simp [pairedSwap, hx, y]
    rw [ht]
    simp [pairedSwap, hy', hy, y]
  · by_cases hx' : x ∈ Q
    · let y : P := e.symm ⟨x, hx'⟩
      have hy : (y : ℕ) ∈ P := y.property
      have ht : pairedSwap P Q e x = (y : ℕ) := by simp [pairedSwap, hx, hx', y]
      rw [ht]
      simp [pairedSwap, hy, y]
    · simp [pairedSwap, hx, hx']

private theorem exists_finite_positive_mass {a : ℕ → ℝ} {S : Set ℕ}
    (h : ¬ Summable (S.indicator (fun x => max (a x) 0))) (lo : ℕ) :
    ∃ (mid : ℕ) (P : Finset ℕ), lo < mid ∧
      (∀ x ∈ P, x ∈ S ∧ lo ≤ x ∧ x < mid) ∧ 2 ≤ ∑ x ∈ P, a x := by
  classical
  let g := S.indicator (fun x => max (a x) 0)
  have hg (x : ℕ) : 0 ≤ g x := by
    by_cases hx : x ∈ S <;> simp [g, hx]
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg hg).1 h
  have hlarge := (tendsto_atTop.1 hdiv) (2 + ∑ x ∈ range lo, g x)
  obtain ⟨mid, hmid, hmass⟩ :=
    ((eventually_gt_atTop lo).and hlarge).exists
  let P := (Finset.Ico lo mid).filter (fun x => x ∈ S ∧ 0 < a x)
  refine ⟨mid, P, hmid, ?_, ?_⟩
  · intro x hx
    have hm := Finset.mem_filter.mp hx
    exact ⟨hm.2.1, (Finset.mem_Ico.mp hm.1).1, (Finset.mem_Ico.mp hm.1).2⟩
  · have hs : ∑ x ∈ P, a x = ∑ x ∈ Finset.Ico lo mid, g x := by
      rw [show P = (Finset.Ico lo mid).filter (fun x => x ∈ S ∧ 0 < a x) from rfl, sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ S <;> by_cases hp : 0 < a x
      · simp [g, hx, hp, max_eq_left hp.le]
      · simp [g, hx, hp, max_eq_right (not_lt.mp hp)]
      · simp [g, hx]
      · simp [g, hx]
    rw [hs]
    rw [← sum_range_add_sum_Ico g hmid.le] at hmass
    linarith

private structure SwapBlock (a : ℕ → ℝ) (S : Set ℕ) (lo : ℕ) where
  mid : ℕ
  hi : ℕ
  lo_lt : lo < mid
  mid_lt : mid < hi
  f : ℕ → ℕ
  involutive : Function.Involutive f
  ordered : OrderedTranspositions f
  fixed : ∀ x, x ∉ S ∨ x < lo ∨ hi ≤ x → f x = x
  stays : ∀ x, lo ≤ x → x < hi → lo ≤ f x ∧ f x < hi
  gap : 1 ≤ ∑ x ∈ Finset.Ico lo mid, (a x - a (f x))

private theorem exists_swapBlock {a : ℕ → ℝ} {S : Set ℕ}
    (h : ¬ Summable (S.indicator (fun x => max (a x) 0)))
    (ha : Tendsto a atTop (𝓝 0)) (lo : ℕ) : Nonempty (SwapBlock a S lo) := by
  classical
  have hS : S.Infinite := by
    intro hs
    apply h
    apply summable_of_hasFiniteSupport
    apply hs.subset
    intro x hx
    by_contra hn
    apply Function.mem_support.mp hx
    simp [hn]
  obtain ⟨mid, P, hmid, hP, hmass⟩ := exists_finite_positive_mass h lo
  let ε : ℝ := ((P.card : ℝ) + 1)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : ∀ᶠ n in atTop, |a n| < ε := by
    simpa [Real.norm_eq_abs] using (tendsto_order.1 ha.norm).2 ε (by simpa using hε)
  obtain ⟨bound, hbound⟩ := eventually_atTop.1 hsmall
  let S' := S \ (Finset.range (max mid bound) : Set ℕ)
  have hS' : S'.Infinite := hS.sdiff (Finset.range (max mid bound)).finite_toSet
  obtain ⟨Q, hQ, hcard⟩ := hS'.exists_subset_card_eq P.card
  have hQ' : ∀ x ∈ Q, x ∈ S ∧ mid ≤ x ∧ |a x| < ε := by
    intro x hx
    have hmem : x ∈ S' := hQ hx
    have hmax : max mid bound ≤ x := by
      have hh := hmem.2
      simpa only [Finset.mem_coe, Finset.mem_range, not_lt] using hh
    exact ⟨hmem.1, (le_max_left _ _).trans hmax, hbound x ((le_max_right _ _).trans hmax)⟩
  let hi := max (mid + 1) (Q.sup id + 1)
  have hhi : mid < hi := (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have hQi : ∀ x ∈ Q, x < hi := fun x hx =>
    ((show x ≤ Q.sup id from Finset.le_sup (f := id) hx).trans_lt (Nat.lt_succ_self _)).trans_le
      (le_max_right _ _)
  have hd : Disjoint P Q := Finset.disjoint_left.mpr fun x hp hq =>
    (not_lt_of_ge (hQ' x hq).2.1) (hP x hp).2.2
  let e' : P ≃o Q := (P.orderIsoOfFin rfl).symm.trans (Q.orderIsoOfFin hcard)
  let e : P ≃ Q := e'.toEquiv
  let f := pairedSwap P Q e
  refine ⟨⟨mid, hi, hmid, hhi, f, pairedSwap_involutive e hd, ?_, ?_, ?_, ?_⟩⟩
  · have hleft (x : ℕ) (hx : x < f x) : x ∈ P := by
      by_contra hp
      by_cases hq : x ∈ Q
      · have hy := (hP _ (e.symm ⟨x, hq⟩).property).2.2
        have hfx : f x < mid := by simpa only [f, pairedSwap, dif_neg hp, dif_pos hq] using hy
        exact (not_lt_of_ge (hfx.le.trans (hQ' x hq).2.1)) hx
      · have heq : f x = x := by simp [f, pairedSwap, hp, hq]
        rw [heq] at hx
        exact (lt_irrefl x) hx
    intro i j hij hi' hj'
    have hip := hleft i hi'
    have hjp := hleft j hj'
    have he := e'.strictMono (show (⟨i, hip⟩ : P) < ⟨j, hjp⟩ from hij)
    simpa only [f, pairedSwap, dif_pos hip, dif_pos hjp] using
      (show (e ⟨i, hip⟩ : ℕ) < (e ⟨j, hjp⟩ : ℕ) from he)
  · intro x hx
    have hp : x ∉ P := fun hmem => by
      obtain ⟨h₁, h₂, h₃⟩ := hP x hmem
      rcases hx with hs | hl | hh
      · exact hs h₁
      · exact (not_lt_of_ge h₂) hl
      · exact (not_lt_of_ge hh) (h₃.trans hhi)
    have hq : x ∉ Q := fun hmem => by
      obtain ⟨h₁, h₂, _⟩ := hQ' x hmem
      rcases hx with hs | hl | hh
      · exact hs h₁
      · exact (not_lt_of_ge (hmid.le.trans h₂)) hl
      · exact (not_lt_of_ge hh) (hQi x hmem)
    simp [f, pairedSwap, hp, hq]
  · intro x h₁ h₂
    by_cases hp : x ∈ P
    · have hq := (e ⟨x, hp⟩).property
      simpa only [f, pairedSwap, dif_pos hp] using
        And.intro (hmid.le.trans (hQ' _ hq).2.1) (hQi _ hq)
    · by_cases hq : x ∈ Q
      · have hm := hP _ (e.symm ⟨x, hq⟩).property
        simpa only [f, pairedSwap, dif_neg hp, dif_pos hq] using
          And.intro hm.2.1 (hm.2.2.trans hhi)
      · simpa only [f, pairedSwap, dif_neg hp, dif_neg hq] using And.intro h₁ h₂
  · have hsum : ∑ x ∈ Finset.Ico lo mid, (a x - a (f x)) = ∑ x ∈ P, (a x - a (f x)) := by
      symm
      apply Finset.sum_subset (fun x hx => Finset.mem_Ico.mpr (hP x hx).2)
      intro x hx hp
      have nq : x ∉ Q := fun hh => (not_lt_of_ge (hQ' x hh).2.1) (Finset.mem_Ico.mp hx).2
      simp [f, pairedSwap, hp, nq]
    rw [hsum, sum_sub_distrib]
    have hab : ∑ x ∈ P, a (f x) ≤ (P.card : ℝ) * ε := by
      calc
        _ ≤ ∑ x ∈ P, ε := by
          apply sum_le_sum
          intro x hx
          have hsmall' := (hQ' _ (e ⟨x, hx⟩).property).2.2
          simpa only [f, pairedSwap, dif_pos hx] using (le_abs_self _).trans hsmall'.le
        _ = _ := by simp
    have hc : (P.card : ℝ) * ε ≤ 1 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity : 0 < (P.card : ℝ) + 1), one_mul]
      linarith
    linarith

private def InBlock (cuts : ℕ → ℕ) (n x : ℕ) : Prop :=
  cuts n ≤ x ∧ x < cuts (n + 1)

private theorem unique_block {cuts : ℕ → ℕ} (hc : StrictMono cuts) {n m x : ℕ}
    (hn : InBlock cuts n x) (hm : InBlock cuts m x) : n = m := by
  by_contra he
  rcases lt_or_gt_of_ne he with h | h
  · exact (not_lt_of_ge ((hc.monotone (Nat.succ_le_of_lt h)).trans hm.1)) hn.2
  · exact (not_lt_of_ge ((hc.monotone (Nat.succ_le_of_lt h)).trans hn.1)) hm.2

private noncomputable def glued (cuts : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (x : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, InBlock cuts n x then f h.choose x else x

private theorem glued_eq {cuts : ℕ → ℕ} (hc : StrictMono cuts) (f : ℕ → ℕ → ℕ) {n x : ℕ}
    (hx : InBlock cuts n x) : glued cuts f x = f n x := by
  classical
  unfold glued
  have h : ∃ m, InBlock cuts m x := ⟨n, hx⟩
  rw [dif_pos h, unique_block hc h.choose_spec hx]

private theorem glued_involutive {cuts : ℕ → ℕ} (hc : StrictMono cuts) {f : ℕ → ℕ → ℕ}
    (hf : ∀ n, Function.Involutive (f n))
    (hmap : ∀ n x, InBlock cuts n x → InBlock cuts n (f n x)) :
    Function.Involutive (glued cuts f) := by
  classical
  intro x
  by_cases hx : ∃ n, InBlock cuts n x
  · obtain ⟨n, hn⟩ := hx
    rw [glued_eq hc _ hn, glued_eq hc _ (hmap n x hn), hf n x]
  · have hfix : glued cuts f x = x := by simp [glued, hx]
    rw [hfix, hfix]

private theorem glued_lt_boundary {cuts : ℕ → ℕ} (hc : StrictMono cuts) {f : ℕ → ℕ → ℕ}
    (hmap : ∀ n x, InBlock cuts n x → InBlock cuts n (f n x)) {n x : ℕ}
    (hx : x < cuts n) : glued cuts f x < cuts n := by
  classical
  by_cases h : ∃ m, InBlock cuts m x
  · obtain ⟨m, hm⟩ := h
    have hmn : m < n := by
      by_contra hmn
      exact (not_lt_of_ge ((hc.monotone (le_of_not_gt hmn)).trans hm.1)) hx
    rw [glued_eq hc _ hm]
    exact (hmap m x hm).2.trans_le (hc.monotone (Nat.succ_le_of_lt hmn))
  · simpa [glued, h] using hx

private theorem glued_ordered {cuts : ℕ → ℕ} (hc : StrictMono cuts) {f : ℕ → ℕ → ℕ}
    (hf : ∀ n, OrderedTranspositions (f n))
    (hmap : ∀ n x, InBlock cuts n x → InBlock cuts n (f n x)) :
    OrderedTranspositions (glued cuts f) := by
  classical
  have hmem (x : ℕ) (hx : x < glued cuts f x) : ∃ n, InBlock cuts n x := by
    by_contra h
    simp [glued, h] at hx
  intro i j hij hi hj
  obtain ⟨n, hn⟩ := hmem i hi
  obtain ⟨m, hm⟩ := hmem j hj
  have hnm : n ≤ m := by
    by_contra h
    have hle := hc.monotone (Nat.succ_le_of_lt (lt_of_not_ge h))
    exact (not_lt_of_ge (hle.trans hn.1)) (hij.trans hm.2)
  rw [glued_eq hc _ hn] at hi ⊢
  rw [glued_eq hc _ hm] at hj ⊢
  rcases Nat.lt_or_eq_of_le hnm with h | heq
  · exact (hmap n i hn).2.trans_le ((hc.monotone (Nat.succ_le_of_lt h)).trans (hmap m j hm).1)
  · subst m
    exact hf n i j hij hi hj

private theorem exists_involution_of_positive_mass {a : ℕ → ℝ} {S : Set ℕ}
    (ha : Tendsto a atTop (𝓝 0))
    (h : ¬ Summable (S.indicator (fun x => max (a x) 0))) :
    ∃ σ : Equiv.Perm ℕ, Function.Involutive σ ∧ OrderedTranspositions σ ∧ (∀ n, n ∉ S → σ n = n) ∧
      ¬ Tendsto (fun N => ∑ n ∈ Finset.range N, (a n - a (σ n))) atTop (𝓝 0) := by
  classical
  let b (m : ℕ) : SwapBlock a S m := Classical.choice (exists_swapBlock h ha m)
  let cuts : ℕ → ℕ := Nat.rec 0 (fun _ m => (b m).hi)
  let blocks (n : ℕ) : SwapBlock a S (cuts n) := b (cuts n)
  let f (n : ℕ) := (blocks n).f
  have hhi (n : ℕ) : cuts (n+1) = (blocks n).hi := rfl
  have hstep (n : ℕ) : cuts n < cuts (n+1) := by
    rw [hhi]
    exact (blocks n).lo_lt.trans (blocks n).mid_lt
  have hc : StrictMono cuts := strictMono_nat_of_lt_succ hstep
  have hmap (n x : ℕ) (hx : InBlock cuts n x) : InBlock cuts n (f n x) := by
    have hlt : x < (blocks n).hi := hhi n ▸ hx.2
    have hh := (blocks n).stays x hx.1 hlt
    exact ⟨hh.1, by rw [hhi]; exact hh.2⟩
  have hinv := glued_involutive hc (fun n => (blocks n).involutive) hmap
  let σ : Equiv.Perm ℕ :=
    { toFun := glued cuts f
      invFun := glued cuts f
      left_inv := hinv
      right_inv := hinv }
  have hσ (x : ℕ) : σ x = glued cuts f x := rfl
  refine ⟨σ, hinv, glued_ordered hc (fun n => (blocks n).ordered) hmap, ?_, ?_⟩
  · intro x hx
    rw [hσ]
    by_cases hblk : ∃ n, InBlock cuts n x
    · obtain ⟨n, hn⟩ := hblk
      rw [glued_eq hc _ hn]
      exact (blocks n).fixed x (Or.inl hx)
    · simp [glued, hblk]
  · intro hlim
    have hs (n : ℕ) : ∑ x ∈ Finset.range (cuts n), (a x - a (σ x)) = 0 := by
      have hv (x : ℕ) (hx : x ∈ Finset.range (cuts n)) : σ x ∈ Finset.range (cuts n) := by
        rw [Finset.mem_range, hσ]
        exact glued_lt_boundary hc hmap (Finset.mem_range.mp hx)
      rw [sum_sub_distrib, sub_eq_zero]
      symm
      exact Finset.sum_nbij' σ σ hv hv (fun x _ => hinv x) (fun x _ => hinv x) (fun x _ => rfl)
    have hlarge (n : ℕ) : 1 ≤ ∑ x ∈ Finset.range (blocks n).mid, (a x - a (σ x)) := by
      rw [← sum_range_add_sum_Ico _ (blocks n).lo_lt.le, hs n, zero_add]
      have hsum : ∑ x ∈ Finset.Ico (cuts n) (blocks n).mid, (a x - a (σ x)) =
          ∑ x ∈ Finset.Ico (cuts n) (blocks n).mid, (a x - a (f n x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hmem := Finset.mem_Ico.mp hx
        have hb : InBlock cuts n x := ⟨hmem.1, by rw [hhi]; exact hmem.2.trans (blocks n).mid_lt⟩
        rw [hσ, glued_eq hc _ hb]
      rw [hsum]
      exact (blocks n).gap
    have hge (n : ℕ) : n ≤ cuts n := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hstep n))
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 1 (by norm_num))
    exact (not_lt_of_ge (hlarge N)) (hN (blocks N).mid ((hge N).trans (blocks N).lo_lt.le))

theorem summable_on_iff_involutions_gap_zero {a : ℕ → ℝ} {S : Set ℕ}
    (ha : Tendsto a atTop (𝓝 0)) :
    Summable (fun n => ‖S.indicator a n‖) ↔
      ∀ σ : Equiv.Perm ℕ, Function.Involutive σ → OrderedTranspositions σ →
        (∀ n, n ∉ S → σ n = n) →
        Tendsto (fun N => ∑ n ∈ Finset.range N, (a n - a (σ n))) atTop (𝓝 0) := by
  classical
  constructor
  · intro hs σ _ _ hfix
    simpa only [Finset.sum_sub_distrib, neg_sub, neg_zero] using (tendsto_difference_zero hfix hs).neg
  · intro hg
    have hp : Summable (S.indicator (fun n => max (a n) 0)) := by
      by_contra hn
      obtain ⟨σ, hinv, hord, hfix, hbad⟩ := exists_involution_of_positive_mass ha hn
      exact hbad (hg σ hinv hord hfix)
    have hm : Summable (S.indicator (fun n => max (-a n) 0)) := by
      by_contra hn
      obtain ⟨σ, hinv, hord, hfix, hbad⟩ :=
        exists_involution_of_positive_mass (by simpa only [neg_zero] using ha.neg) hn
      apply hbad
      simpa only [Finset.sum_sub_distrib, neg_sub, neg_sub_neg, neg_zero] using (hg σ hinv hord hfix).neg
    have hsum : (fun n => S.indicator (fun x => max (a x) 0) n +
        S.indicator (fun x => max (-a x) 0) n) = (fun n => ‖S.indicator a n‖) := by
      funext n
      by_cases hn : n ∈ S
      · rcases le_total 0 (a n) with h | h
        · simp [hn, Real.norm_eq_abs, abs_of_nonneg h, max_eq_left h,
            max_eq_right (neg_nonpos.mpr h)]
        · simp [hn, Real.norm_eq_abs, abs_of_nonpos h, max_eq_right h,
            max_eq_left (neg_nonneg.mpr h)]
      · simp [hn]
    simpa only [hsum] using hp.add hm

theorem summable_on_iff_involutions_preserve {a : ℕ → ℝ} {S : Set ℕ} {L : ℝ}
    (hL : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 L)) :
    Summable (fun n => ‖S.indicator a n‖) ↔
      ∀ σ : Equiv.Perm ℕ, Function.Involutive σ → OrderedTranspositions σ →
        (∀ n, n ∉ S → σ n = n) →
        Tendsto (fun N => ∑ n ∈ Finset.range N, a (σ n)) atTop (𝓝 L) := by
  constructor
  · exact fun hs _ _ _ hfix => tendsto_rearranged_partial_sums hfix hs hL
  · intro h
    have ha : Tendsto a atTop (𝓝 0) := by
      have h' := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
      simpa only [Function.comp_apply, Finset.sum_range_succ, add_sub_cancel_left, sub_self] using h'
    apply (summable_on_iff_involutions_gap_zero ha).2
    intro σ hi ho hf
    simpa only [Finset.sum_sub_distrib, sub_self] using hL.sub (h σ hi ho hf)

theorem supportFamily_involutions_iff_permutations {a : ℕ → ℝ} {L : ℝ} (I : Set (Set ℕ))
    (hL : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 L)) :
    (∀ S ∈ I, ∀ σ : Equiv.Perm ℕ, Function.Involutive σ → OrderedTranspositions σ →
        (∀ n, n ∉ S → σ n = n) →
        Tendsto (fun N => ∑ n ∈ Finset.range N, a (σ n)) atTop (𝓝 L)) ↔
    (∀ S ∈ I, ∀ σ : Equiv.Perm ℕ, (∀ n, n ∉ S → σ n = n) →
        Tendsto (fun N => ∑ n ∈ Finset.range N, a (σ n)) atTop (𝓝 L)) := by
  constructor
  · intro h S hS σ hfix
    exact tendsto_rearranged_partial_sums hfix ((summable_on_iff_involutions_preserve hL).2 (h S hS)) hL
  · exact fun h S hS σ _ _ hfix => h S hS σ hfix

private noncomputable def balance (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => if 0 ≤ balance w n then balance w n - w n else balance w n + w n

private noncomputable def signedWeight (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 0 ≤ balance w n then -w n else w n

private theorem balance_eq_sum (w : ℕ → ℝ) (n : ℕ) :
    balance w n = ∑ i ∈ Finset.range n, signedWeight w i := by
  induction n with
  | zero => simp [balance]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases h : 0 ≤ balance w n <;> simp [balance, signedWeight, h, sub_eq_add_neg]

private theorem abs_signedWeight {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    |signedWeight w n| = w n := by
  unfold signedWeight
  split <;> simp [abs_of_nonneg (hw n)]

private theorem abs_balance_succ (w : ℕ → ℝ) (n : ℕ) :
    |balance w (n+1)| = abs (|balance w n| - w n) := by
  by_cases h : 0 ≤ balance w n
  · simp [balance, h, abs_of_nonneg h]
  · rw [balance, if_neg h, abs_of_nonpos (le_of_not_ge h)]
    rw [show -balance w n - w n = -(balance w n + w n) by ring, abs_neg]

private theorem balance_tendsto_zero {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hnull : Tendsto w atTop (𝓝 0)) (hdiv : ¬ Summable w) :
    Tendsto (balance w) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hnull).2 ε hε)
  have henter : ∃ n, N ≤ n ∧ |balance w n| < ε := by
    by_contra! hstay
    have hrec (n : ℕ) (hn : N ≤ n) :
        |balance w (n+1)| = |balance w n| - w n := by
      rw [abs_balance_succ, abs_of_nonneg]
      exact sub_nonneg.mpr ((hN n hn).le.trans (hstay n hn))
    have htail (k : ℕ) : |balance w (N+k)| + ∑ i ∈ Finset.Ico N (N+k), w i = |balance w N| := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show N + (k+1) = (N+k)+1 by omega, hrec (N+k) (by omega),
          Finset.sum_Ico_succ_top (show N ≤ N+k by omega)]
        linarith
    have hlarge := (tendsto_atTop.1 ((not_summable_iff_tendsto_nat_atTop_of_nonneg hw).1 hdiv))
      (|balance w N| + 1 + ∑ i ∈ Finset.range N, w i)
    obtain ⟨m, hNm, hmass⟩ := ((eventually_ge_atTop N).and hlarge).exists
    have he := htail (m-N)
    rw [Nat.add_sub_of_le hNm] at he
    rw [← sum_range_add_sum_Ico w hNm] at hmass
    linarith [abs_nonneg (balance w m)]
  obtain ⟨m, hm, hsmall⟩ := henter
  refine ⟨m, fun n hn => ?_⟩
  have hstable (k : ℕ) : |balance w (m+k)| < ε := by
    induction k with
    | zero => simpa using hsmall
    | succ k ih =>
      rw [show m + (k+1) = (m+k)+1 by omega, abs_balance_succ, abs_lt]
      have h := hN (m+k) (by omega)
      constructor
      · linarith [abs_nonneg (balance w (m+k))]
      · linarith [hw (m+k)]
  have he := hstable (n-m)
  rw [Nat.add_sub_of_le hn] at he
  simpa [Real.dist_eq] using he

theorem ordered_support_classes_iff (I : Set (Set ℕ)) :
    (∀ (a : ℕ → ℝ) (L : ℝ),
      Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 L) →
      (∀ S ∈ I, ∀ σ : Equiv.Perm ℕ, Function.Involutive σ → OrderedTranspositions σ →
        (∀ n, n ∉ S → σ n = n) →
        Tendsto (fun N => ∑ n ∈ Finset.range N, a (σ n)) atTop (𝓝 L)) →
      ∀ σ : Equiv.Perm ℕ, Tendsto (fun N => ∑ n ∈ Finset.range N, a (σ n)) atTop (𝓝 L)) ↔
    (∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) → Tendsto w atTop (𝓝 0) → ¬ Summable w →
      ∃ S ∈ I, ¬ Summable (S.indicator w)) := by
  classical
  have hcut (a : ℕ → ℝ) (S : Set ℕ) :
      S.indicator (fun n => ‖a n‖) = (fun n => ‖S.indicator a n‖) := by
    funext n
    by_cases hn : n ∈ S <;> simp [hn]
  constructor
  · intro h w hw hnull hdiv
    by_contra! hS
    let a := signedWeight w
    have hnorm (n : ℕ) : ‖a n‖ = w n := by simpa [Real.norm_eq_abs, a] using abs_signedWeight hw n
    have hlim : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 0) := by
      change Tendsto (fun N => ∑ n ∈ Finset.range N, signedWeight w n) atTop (𝓝 0)
      rw [← funext (balance_eq_sum w)]
      exact balance_tendsto_zero hw hnull hdiv
    have habs (S : Set ℕ) (hSi : S ∈ I) : Summable (fun n => ‖S.indicator a n‖) := by
      rw [← hcut, funext hnorm]
      exact hS S hSi
    have hall := h a 0 hlim (fun S hSi σ _ _ hfix =>
      tendsto_rearranged_partial_sums hfix (habs S hSi) hlim)
    have huniv : Summable (fun n => ‖(univ : Set ℕ).indicator a n‖) :=
      (summable_on_iff_involutions_preserve hlim).2 (fun σ _ _ _ => hall σ)
    apply hdiv
    simpa [hnorm] using huniv
  · intro h a L hlim ht
    have habs : Summable (fun n => ‖a n‖) := by
      by_contra hn
      have ha : Tendsto a atTop (𝓝 0) := by
        have h' := (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
        simpa only [Function.comp_apply, Finset.sum_range_succ, add_sub_cancel_left, sub_self] using h'
      have hnull : Tendsto (fun n => ‖a n‖) atTop (𝓝 0) := by simpa using ha.norm
      obtain ⟨S, hSi, hbad⟩ := h _ (fun n => norm_nonneg _) hnull hn
      rw [hcut] at hbad
      exact hbad ((summable_on_iff_involutions_preserve hlim).2 (ht S hSi))
    intro σ
    apply tendsto_rearranged_partial_sums (S := univ) (fun n hn => (hn (mem_univ n)).elim) _ hlim
    simpa using habs

end SupportedRearrangements

theorem OMA.solution : type_of% @OMA.S_mo_272443.main := by
  intro I
  exact SupportedRearrangements.ordered_support_classes_iff I
