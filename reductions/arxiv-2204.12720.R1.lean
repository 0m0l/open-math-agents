import OMAStatements.S_arxiv_2204_12720
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for the Erdos similarity conjecture (arxiv-2204.12720)

Any infinite unbounded set of real numbers has no nontrivial affine copy inside `[0, 1]`.
For an infinite bounded set `A`, Bolzano-Weierstrass yields a strictly decreasing positive
sequence `a : ℕ → ℝ` converging to `0` together with an affine image `L + s * a n ∈ A`
(`s ≠ 0`). Avoiding all nontrivial affine copies of `Set.range a` therefore implies
avoiding all nontrivial affine copies of `A`.

This reduces the conjecture to strictly decreasing positive sequences `a n → 0`, split into:
- `H1`: slowly decaying sequences with `a (n + 1) / a n → 1` (resolved by Falconer 1984 /
  Eigen 1985 via periodic open strips);
- `H2`: sequences whose consecutive ratio does not converge to `1`.
-/

namespace OMA.R_arxiv_2204_12720_R1

private lemma case_unbounded (A : Set ℝ) (hA : ¬ Bornology.IsBounded A) :
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ ((fun y : ℝ => x + t * y) '' A ⊆ E) := by
  refine ⟨Set.Icc (0 : ℝ) 1, measurableSet_Icc, ?_, ?_⟩
  · rw [Real.volume_Icc]
    norm_num
  · intro x t ht hsub
    apply hA
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := (1 + |x|) / |t|)).subset ?_
    intro y hy
    have hmem : x + t * y ∈ Set.Icc (0 : ℝ) 1 := hsub ⟨y, hy, rfl⟩
    have hxy : |x + t * y| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
    have hty : |t| * |y| ≤ 1 + |x| := by
      calc |t| * |y| = |t * y| := (abs_mul t y).symm
        _ = |(x + t * y) - x| := by ring_nf
        _ ≤ |x + t * y| + |x| := abs_sub (x + t * y) x
        _ ≤ 1 + |x| := by linarith
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have htpos : 0 < |t| := abs_pos.mpr ht
    exact (le_div_iff₀ htpos).mpr (by linarith)

private lemma exists_strictAnti_subseq_pos (w : ℕ → ℝ)
    (hw_lim : Filter.Tendsto w Filter.atTop (nhds 0))
    (hw_inf : {k : ℕ | 0 < w k}.Infinite) :
    ∃ ψ : ℕ → ℕ, (∀ n, 0 < w (ψ n)) ∧ StrictAnti (w ∘ ψ) ∧
      Filter.Tendsto (w ∘ ψ) Filter.atTop (nhds 0) := by
  have h0 : ∃ k : ℕ, 0 < w k := hw_inf.nonempty
  have hstep : ∀ p : {k : ℕ // 0 < w k},
      ∃ q : {k : ℕ // 0 < w k}, p.1 < q.1 ∧ w q.1 < w p.1 := by
    intro ⟨k, hk⟩
    have hev : ∀ᶠ m in Filter.atTop, w m < w k :=
      hw_lim.eventually (Iio_mem_nhds hk)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    obtain ⟨m, hm_pos, hm_gt⟩ := hw_inf.exists_gt (max k N)
    refine ⟨⟨m, hm_pos⟩, lt_of_le_of_lt (le_max_left k N) hm_gt, ?_⟩
    exact hN m (le_of_lt (lt_of_le_of_lt (le_max_right k N) hm_gt))
  let g : ℕ → {k : ℕ // 0 < w k} :=
    Nat.rec ⟨Classical.choose h0, Classical.choose_spec h0⟩
      (fun _ p => Classical.choose (hstep p))
  have hg_lt : ∀ n, (g n).1 < (g (n + 1)).1 := fun n =>
    (Classical.choose_spec (hstep (g n))).1
  have hg_w : ∀ n, w (g (n + 1)).1 < w (g n).1 := fun n =>
    (Classical.choose_spec (hstep (g n))).2
  refine ⟨fun n => (g n).1, fun n => (g n).2, ?_, ?_⟩
  · exact strictAnti_nat_of_succ_lt hg_w
  · exact hw_lim.comp (strictMono_nat_of_lt_succ hg_lt).tendsto_atTop

private lemma exists_strictAnti_tendsto_zero (A : Set ℝ)
    (hinf : A.Infinite) (hbdd : Bornology.IsBounded A) :
    ∃ L s : ℝ, s ≠ 0 ∧ ∃ a : ℕ → ℝ,
      (∀ n, 0 < a n) ∧ StrictAnti a ∧ Filter.Tendsto a Filter.atTop (nhds 0) ∧
      ∀ n, L + s * a n ∈ A := by
  have : Infinite A := hinf.to_subtype
  let f : ℕ ↪ A := Infinite.natEmbedding A
  let u : ℕ → ℝ := fun n => (f n : ℝ)
  have hu_inj : Function.Injective u := Subtype.val_injective.comp f.injective
  have hu_mem : ∀ n, u n ∈ A := fun n => (f n).2
  obtain ⟨M, hAM⟩ := hbdd.subset_closedBall (0 : ℝ)
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ℝ) M).tendsto_subseq (fun n => hAM (hu_mem n))
  let v : ℕ → ℝ := u ∘ φ
  have hv_inj : Function.Injective v := hu_inj.comp hφ_mono.injective
  have hv_mem : ∀ n, v n ∈ A := fun n => hu_mem (φ n)
  have hEq_fin : ({k : ℕ | v k = L}).Finite := by
    refine Set.Subsingleton.finite ?_
    intro i hi j hj
    exact hv_inj (hi.trans hj.symm)
  have huniv : ({k : ℕ | L < v k} ∪ {k : ℕ | v k < L} ∪ {k : ℕ | v k = L}) = Set.univ := by
    ext k
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy L (v k) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  have hne_inf : ({k : ℕ | L < v k} ∪ {k : ℕ | v k < L}).Infinite := by
    intro hfin
    have htot : (Set.univ : Set ℕ).Finite := by
      rw [← huniv]
      exact hfin.union hEq_fin
    exact Set.infinite_univ htot
  rcases Set.infinite_union.mp hne_inf with hgt_inf | hlt_inf
  · have hw_lim : Filter.Tendsto (fun k => v k - L) Filter.atTop (nhds 0) := by
      simpa [v] using hφ_lim.sub (tendsto_const_nhds (x := L))
    have hw_inf : {k : ℕ | 0 < v k - L}.Infinite := by
      convert hgt_inf using 1
      ext k
      simp [sub_pos]
    obtain ⟨ψ, hpos, hanti, hlim⟩ := exists_strictAnti_subseq_pos (fun k => v k - L) hw_lim hw_inf
    refine ⟨L, 1, one_ne_zero, (fun k => v k - L) ∘ ψ, hpos, hanti, hlim, ?_⟩
    intro n
    dsimp only [Function.comp_apply]
    have hcalc : L + 1 * (v (ψ n) - L) = v (ψ n) := by ring
    rw [hcalc]
    exact hv_mem (ψ n)
  · have hw_lim : Filter.Tendsto (fun k => L - v k) Filter.atTop (nhds 0) := by
      simpa [v] using (tendsto_const_nhds (x := L)).sub hφ_lim
    have hw_inf : {k : ℕ | 0 < L - v k}.Infinite := by
      convert hlt_inf using 1
      ext k
      simp [sub_pos]
    obtain ⟨ψ, hpos, hanti, hlim⟩ := exists_strictAnti_subseq_pos (fun k => L - v k) hw_lim hw_inf
    refine ⟨L, -1, by norm_num, (fun k => L - v k) ∘ ψ, hpos, hanti, hlim, ?_⟩
    intro n
    dsimp only [Function.comp_apply]
    have hcalc : L + -1 * (L - v (ψ n)) = v (ψ n) := by ring
    rw [hcalc]
    exact hv_mem (ψ n)

def H1 : Prop :=
  ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → StrictAnti a →
    Filter.Tendsto a Filter.atTop (nhds 0) →
    Filter.Tendsto (fun n => a (n + 1) / a n) Filter.atTop (nhds 1) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ ((fun y : ℝ => x + t * y) '' Set.range a ⊆ E)

def H2 : Prop :=
  ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → StrictAnti a →
    Filter.Tendsto a Filter.atTop (nhds 0) →
    ¬ Filter.Tendsto (fun n => a (n + 1) / a n) Filter.atTop (nhds 1) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ ((fun y : ℝ => x + t * y) '' Set.range a ⊆ E)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2204_12720.main := by
  intro h1 h2 A hinf
  by_cases hbdd : Bornology.IsBounded A
  · obtain ⟨L, s, hs, a, hpos, hanti, hlim, hmem⟩ := exists_strictAnti_tendsto_zero A hinf hbdd
    have hE : ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
        ∀ x t : ℝ, t ≠ 0 → ¬ ((fun y : ℝ => x + t * y) '' Set.range a ⊆ E) := by
      by_cases hrat : Filter.Tendsto (fun n => a (n + 1) / a n) Filter.atTop (nhds 1)
      · exact h1 a hpos hanti hlim hrat
      · exact h2 a hpos hanti hlim hrat
    obtain ⟨E, hEm, hEv, hEavoid⟩ := hE
    refine ⟨E, hEm, hEv, ?_⟩
    intro x t ht hsub
    apply hEavoid (x + t * L) (t * s) (mul_ne_zero ht hs)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    dsimp only
    have heq : x + t * L + t * s * a n = x + t * (L + s * a n) := by ring
    rw [heq]
    exact hsub ⟨L + s * a n, hmem n, rfl⟩
  · exact case_unbounded A hbdd

end OMA.R_arxiv_2204_12720_R1
