/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Sudharsan Rajendiran (@SudharsanAnimations) with Claude Opus 5.5, statement commit 4cc3f648a6ffcbbba2df9e19ce7d408cb36c79e6, based on the MathOverflow question by Tomasz Kania (https://mathoverflow.net/questions/177806).
Proof adapted from Michael Siebert (@xor2k), lefttosolve2/open-math-agents PR #182307.
Source: https://github.com/xor2k/open-math-agents/blob/717a94a72eff0f111e33f79aeefd9a70bb8f37d5/proofs/mo-177806.lean
Source commit: 717a94a72eff0f111e33f79aeefd9a70bb8f37d5
Changes: added attribution and normalized line endings.
-/

import OMAStatements.S_mo_177806

namespace OMA.P_mo_177806

open OMA.S_mo_177806
open Set Function Filter
open scoped ENNReal Topology Cardinal

noncomputable section

private abbrev EC := ellInftyC
private abbrev BoundedFunctions (X : Type) := lp (fun _ : X => ℝ) (⊤ : ENNReal)

variable {X : Type}

private def coord (f : EC X) : X → ℝ := f.val

private theorem coord_injective : Injective (coord (X := X)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

private theorem support_coord (f : EC X) : (support (coord f)).Countable := f.property

private theorem norm_coord_le (f : EC X) (x : X) : ‖coord f x‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f.val x

private theorem norm_le_of_coord {f : EC X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖coord f x‖ ≤ C) : ‖f‖ ≤ C :=
  lp.norm_le_of_forall_le hC h

@[simp] private theorem coord_zero (x : X) : coord (0 : EC X) x = 0 := rfl
@[simp] private theorem coord_add (f g : EC X) (x : X) :
    coord (f + g) x = coord f x + coord g x := rfl
@[simp] private theorem coord_sub (f g : EC X) (x : X) :
    coord (f - g) x = coord f x - coord g x := rfl
@[simp] private theorem coord_smul (c : ℝ) (f : EC X) (x : X) :
    coord (c • f) x = c * coord f x := rfl
@[simp] private theorem coord_neg (f : EC X) (x : X) :
    coord (-f) x = -coord f x := rfl

private def vector (f : X → ℝ) (hc : (support f).Countable)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : EC X :=
  ⟨⟨f, memℓp_infty ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩⟩, hc⟩

private def single (x : X) : EC X := by
  classical
  refine ⟨lp.single ⊤ x 1, (countable_singleton x).mono ?_⟩
  intro y hy
  by_contra h
  exact hy (lp.single_apply_ne ⊤ x 1 h)

open scoped Classical in
private theorem coord_single (x y : X) : coord (single x) y = if y = x then 1 else 0 := by
  by_cases h : y = x
  · subst y
    rw [if_pos rfl]
    exact lp.single_apply_self ⊤ x 1
  · rw [if_neg h]
    exact lp.single_apply_ne ⊤ x 1 h

private theorem support_single (x : X) : support (coord (single x)) = {x} := by
  classical
  ext y
  by_cases h : y = x <;> simp [coord_single, h]

private theorem norm_single (x : X) : ‖single x‖ = 1 := by
  classical
  change ‖lp.single (E := fun _ : X => ℝ) ⊤ x 1‖ = 1
  rw [lp.norm_single (by simp)]
  simp

private def mask (s : Set X) (f : EC X) : EC X := by
  classical
  refine vector (s.indicator (coord f)) ((support_coord f).mono ?_) ‖f‖ ?_
  · intro x hx
    by_contra h
    exact hx (indicator_apply_eq_zero.mpr fun _ => not_not.mp h)
  · intro x
    by_cases h : x ∈ s
    · simpa only [indicator_of_mem h] using norm_coord_le f x
    · simp [h]

@[simp] private theorem coord_mask (s : Set X) (f : EC X) (x : X) :
    coord (mask s f) x = s.indicator (coord f) x := rfl

private theorem support_mask (s : Set X) (f : EC X) :
    support (coord (mask s f)) = s ∩ support (coord f) := by
  classical
  ext x
  by_cases h : x ∈ s <;> simp [h, mem_support]

private theorem norm_mask_le (s : Set X) (f : EC X) : ‖mask s f‖ ≤ ‖f‖ := by
  classical
  refine norm_le_of_coord (norm_nonneg _) fun x => ?_
  by_cases h : x ∈ s
  · simpa only [coord_mask, indicator_of_mem h] using norm_coord_le f x
  · simp [h]

private theorem mask_add_compl (s : Set X) (f : EC X) : mask s f + mask sᶜ f = f := by
  apply coord_injective
  funext x
  by_cases h : x ∈ s <;> simp [h]

private theorem completeSpace_ellInftyC (X : Type) : CompleteSpace (EC X) := by
  have hclosed : IsClosed (EC X : Set (BoundedFunctions X)) := by
    refine IsSeqClosed.isClosed fun f g hf hg => ?_
    change (support (g : X → ℝ)).Countable
    refine (countable_iUnion (fun n => (hf n : (support (f n : X → ℝ)).Countable))).mono ?_
    intro x hx
    by_contra hn
    have hzero : (fun n => f n x) = fun _ => (0 : ℝ) := by
      funext n
      by_contra hne
      exact hn (mem_iUnion.mpr ⟨n, hne⟩)
    have ht := ((lp.evalCLM ℝ (fun _ : X => ℝ) ⊤ x).continuous.tendsto g).comp hg
    change Tendsto (fun n => f n x) atTop (𝓝 (g x)) at ht
    rw [hzero] at ht
    exact hx (tendsto_nhds_unique ht tendsto_const_nhds)
  exact hclosed.completeSpace_coe

private def evaluate (x : X) : EC X →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : X => ℝ) ⊤ x).comp (ellInftyC X).subtypeL

private theorem norm_add_le_one {f g : EC X} (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (hd : Disjoint (support (coord f)) (support (coord g))) : ‖f + g‖ ≤ 1 := by
  refine norm_le_of_coord zero_le_one fun x => ?_
  rw [coord_add]
  by_cases h : coord f x = 0
  · rw [h, zero_add]
    exact (norm_coord_le g x).trans hg
  · have hz : coord g x = 0 := not_not.mp fun h' => Set.disjoint_left.mp hd h h'
    rw [hz, add_zero]
    exact (norm_coord_le f x).trans hf

private theorem norm_sum_le_one {f : ℕ → EC X} (s : Finset ℕ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (hd : Pairwise fun i j => Disjoint (support (coord (f i))) (support (coord (f j)))) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  refine norm_le_of_coord zero_le_one fun x => ?_
  change ‖evaluate x (∑ i ∈ s, f i)‖ ≤ 1
  rw [map_sum]
  by_cases h : ∃ i ∈ s, coord (f i) x ≠ 0
  · obtain ⟨i, hi, hix⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact (norm_coord_le (f i) x).trans (hf i)
    · intro j _ hji
      exact not_not.mp fun hjx => Set.disjoint_left.mp (hd hji) hjx hix
  · have hz (i : ℕ) (hi : i ∈ s) : evaluate x (f i) = 0 :=
      not_not.mp fun hix => h ⟨i, hi, hix⟩
    rw [Finset.sum_eq_zero hz, norm_zero]
    exact zero_le_one

/-- A one-sided bound on the unit ball gives a norm bound on all vectors supported in the set. -/
private theorem functional_bound (φ : EC X →L[ℝ] ℝ) (s : Set X) (C : ℝ)
    (h : ∀ f : EC X, support (coord f) ⊆ s → ‖f‖ ≤ 1 → φ f ≤ C)
    (f : EC X) (hf : support (coord f) ⊆ s) : ‖φ f‖ ≤ C * ‖f‖ := by
  by_cases hz : f = 0
  · simp [hz]
  let g := ‖f‖⁻¹ • f
  have hp : 0 < ‖f‖ := norm_pos_iff.mpr hz
  have hg : ‖g‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  have hs : support (coord g) ⊆ s := by
    intro x hx
    apply hf
    intro hzero
    exact hx (by simp [g, hzero])
  have hs' : support (coord (-g)) ⊆ s := by
    intro x hx
    exact hs (fun hzero => hx (by simp [hzero]))
  have h₁ := h g hs hg.le
  have h₂ := h (-g) hs' (by simp [hg])
  have hnorm : ‖φ g‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by simpa using neg_le_neg h₂, h₁⟩
  have heq : ‖f‖ • g = f := by
    change ‖f‖ • (‖f‖⁻¹ • f) = f
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  calc
    ‖φ f‖ = ‖f‖ * ‖φ g‖ := by
      conv_lhs => rw [← heq, map_smul, norm_smul, norm_norm]
    _ ≤ C * ‖f‖ := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left hnorm hp.le

/-- Every bounded functional depends on a countable set of coordinates. -/
private theorem functional_support (φ : EC X →L[ℝ] ℝ) :
    ∃ s : Set X, s.Countable ∧ ∀ f : EC X, support (coord f) ⊆ sᶜ → φ f = 0 := by
  classical
  have approx (n : ℕ) : ∃ f : EC X, ‖f‖ ≤ 1 ∧ ‖φ‖ - 1 / (n + 1 : ℝ) < φ f := by
    let C := ‖φ‖ - 1 / (n + 1 : ℝ)
    by_contra! h
    change ∀ f : EC X, ‖f‖ ≤ 1 → φ f ≤ C at h
    have hC : 0 ≤ C := by simpa using h 0 (by simp)
    have hbound : ‖φ‖ ≤ C := φ.opNorm_le_bound hC fun f =>
      functional_bound φ univ C (fun g _ hg => h g hg) f (subset_univ _)
    have hpos : 0 < 1 / (n + 1 : ℝ) := by positivity
    dsimp [C] at hbound
    linarith
  choose v hv happrox using approx
  let s := ⋃ n, support (coord (v n))
  refine ⟨s, countable_iUnion (fun n => support_coord (v n)), fun f hf => ?_⟩
  have hunit (g : EC X) (hg : support (coord g) ⊆ sᶜ) (hng : ‖g‖ ≤ 1) : φ g ≤ 0 := by
    by_contra! hpg
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpg
    have hd : Disjoint (support (coord (v n))) (support (coord g)) :=
      disjoint_left.mpr fun x hx hx' => hg hx' (mem_iUnion.mpr ⟨n, hx⟩)
    have hle : φ (v n + g) ≤ ‖φ‖ :=
      (le_abs_self _).trans (φ.unit_le_opNorm _ (norm_add_le_one (hv n) hng hd))
    rw [map_add] at hle
    linarith [happrox n]
  exact norm_le_zero_iff.mp (by simpa using functional_bound φ sᶜ 0 hunit f hf)

/-- In a disjoint sequence of coordinate sets, some set has arbitrarily small restricted norm. -/
private theorem exists_small_piece (φ : EC X →L[ℝ] ℝ) (s : ℕ → Set X)
    (hd : Pairwise fun i j => Disjoint (s i) (s j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ f : EC X, support (coord f) ⊆ s n → ‖φ f‖ ≤ ε * ‖f‖ := by
  classical
  suffices ∃ n, ∀ f : EC X, support (coord f) ⊆ s n → ‖f‖ ≤ 1 → φ f ≤ ε by
    obtain ⟨n, hn⟩ := this
    exact ⟨n, functional_bound φ (s n) ε hn⟩
  by_contra! h
  choose f hs hf hval using h
  obtain ⟨n, hn⟩ := exists_nat_gt (‖φ‖ / ε)
  have hn' : ‖φ‖ < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  have hdis : Pairwise fun i j => Disjoint (support (coord (f i))) (support (coord (f j))) :=
    fun i j hij => (hd hij).mono (hs i) (hs j)
  let t := Finset.range n
  have hle : φ (∑ i ∈ t, f i) ≤ ‖φ‖ :=
    (le_abs_self _).trans (φ.unit_le_opNorm _ (norm_sum_le_one t hf hdis))
  have hsum : (n : ℝ) * ε ≤ ∑ i ∈ t, φ (f i) := by
    simpa [t, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := t) fun i _ => (hval i).le)
  rw [map_sum] at hle
  linarith

/-- Choose diagonal entries so that each selected row ignores every later selected column. -/
private theorem select_coordinates {I : Type} [LinearOrder I] [WellFoundedLT I]
    [Uncountable X] (hI : ∀ i : I, (Iio i).Countable)
    (T : EC X →L[ℝ] EC X) (B : X → Set X) (hB : ∀ x, (B x).Countable)
    (hz : ∀ x (f : EC X), support (coord f) ⊆ (B x)ᶜ → coord (T f) x = 0)
    {δ : ℝ} (hδ : 0 < δ) (hdiag : ∀ a, ∃ b, δ < ‖coord (T (single a)) b‖) :
    ∃ a b : I → X, Injective a ∧ Injective b ∧
      (∀ i, δ < ‖coord (T (single (a i))) (b i)‖) ∧
      ∀ ⦃i j⦄, i < j → a j ∉ B (b i) := by
  classical
  have next (i : I) (p : ∀ j, j < i → X × X) :
      ∃ q : X × X, δ < ‖coord (T (single q.1)) q.2‖ ∧
        ∀ j (hj : j < i), q.1 ∉ insert (p j hj).1 (B (p j hj).2) := by
    have : Countable (Iio i) := hI i
    let forbidden := ⋃ j : Iio i, insert (p j.val j.property).1 (B (p j.val j.property).2)
    have hcount : forbidden.Countable := countable_iUnion fun j => (hB _).insert _
    have hex : ∃ a, a ∉ forbidden := by
      by_contra! h
      exact not_countable_univ (hcount.mono fun a _ => h a)
    obtain ⟨a, ha⟩ := hex
    obtain ⟨b, hb⟩ := hdiag a
    exact ⟨(a, b), hb, fun j hj hj' => ha (mem_iUnion.mpr ⟨⟨j, hj⟩, hj'⟩)⟩
  let step (i : I) (p : ∀ j, j < i → X × X) := (next i p).choose
  let q := wellFounded_lt.fix step
  have hq (i : I) : δ < ‖coord (T (single (q i).1)) (q i).2‖ ∧
      ∀ j, j < i → (q i).1 ∉ insert (q j).1 (B (q j).2) := by
    have hstep : q i = step i (fun j _ => q j) := WellFounded.fix_eq wellFounded_lt step i
    rw [hstep]
    exact (next i (fun j _ => q j)).choose_spec
  have ha (i j : I) (h : i < j) : (q i).1 ≠ (q j).1 :=
    fun heq => (hq j).2 i h (mem_insert_iff.mpr (Or.inl heq.symm))
  have hfuture (i j : I) (h : i < j) : (q j).1 ∉ B (q i).2 :=
    fun hm => (hq j).2 i h (mem_insert_iff.mpr (Or.inr hm))
  have hb (i j : I) (h : i < j) : (q i).2 ≠ (q j).2 := by
    intro heq
    have hs : support (coord (single (q j).1)) ⊆ (B (q i).2)ᶜ := by
      rw [support_single, singleton_subset_iff]
      exact hfuture i j h
    have hzero := hz (q i).2 (single (q j).1) hs
    have hpos := (hq j).1
    rw [heq] at hzero
    rw [hzero, norm_zero] at hpos
    exact (not_lt_of_ge hδ.le) hpos
  refine ⟨fun i => (q i).1, fun i => (q i).2, ?_, ?_, fun i => (hq i).1,
    fun i j h => hfuture i j h⟩
  · intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ha i j hij h
    · exact ha j i hji h.symm
  · intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hb i j hij h
    · exact hb j i hji h.symm

/-- Assign each column a color whose earlier columns have small norm for its corresponding row. -/
private theorem select_colors {I : Type} [LinearOrder I] [WellFoundedLT I]
    (a : I → X) (ha : Injective a) (φ : I → EC X →L[ℝ] ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : I → ℕ, ∀ i (f : EC X),
      support (coord f) ⊆ {x | ∃ j, j < i ∧ c j = c i ∧ a j = x} →
      ‖φ i f‖ ≤ ε * ‖f‖ := by
  let pieces (i : I) (p : ∀ j, j < i → ℕ) (n : ℕ) : Set X :=
    {x | ∃ (j : I) (hj : j < i), p j hj = n ∧ a j = x}
  have next (i : I) (p : ∀ j, j < i → ℕ) :
      ∃ n, ∀ f : EC X, support (coord f) ⊆ pieces i p n → ‖φ i f‖ ≤ ε * ‖f‖ := by
    refine exists_small_piece (φ i) (pieces i p) (fun n m hnm => ?_) hε
    refine disjoint_left.mpr ?_
    rintro x ⟨j, hj, hjn, rfl⟩ ⟨k, hk, hkm, hkx⟩
    obtain rfl := ha hkx
    exact hnm (hjn.symm.trans hkm)
  let step (i : I) (p : ∀ j, j < i → ℕ) := (next i p).choose
  let c := wellFounded_lt.fix step
  refine ⟨c, fun i f hf => ?_⟩
  apply (next i (fun j _ => c j)).choose_spec f
  change support (coord f) ⊆ pieces i (fun j _ => c j) (step i (fun j _ => c j))
  have hstep : c i = step i (fun j _ => c j) := WellFounded.fix_eq wellFounded_lt step i
  rw [← hstep]
  intro x hx
  obtain ⟨j, hj, hjc, hjx⟩ := hf hx
  exact ⟨j, hj, hjc, hjx⟩

/-- A uniformly nonzero family of entries yields an uncountable, almost diagonal restriction. -/
private theorem almost_diagonal (hX : Cardinal.mk X = ℵ₁) (T : EC X →L[ℝ] EC X)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hdiag : ∀ a, ∃ b, δ < ‖coord (T (single a)) b‖) :
    ∃ a b : X → X, Injective a ∧ Injective b ∧
      (∀ x, δ < ‖coord (T (single (a x))) (b x)‖) ∧
      ∀ x (f : EC X), support (coord f) ⊆ range a \ {a x} →
        ‖coord (T f) (b x)‖ ≤ ε * ‖f‖ := by
  classical
  have : Uncountable X := Cardinal.aleph0_lt_mk_iff.mp
    (hX ▸ Cardinal.aleph0_lt_aleph_one)
  let I := (ℵ₁ : Cardinal).ord.ToType
  have hcard : Cardinal.mk I = ℵ₁ := Cardinal.mk_ord_toType _
  have : Uncountable I := Cardinal.aleph0_lt_mk_iff.mp
    (hcard ▸ Cardinal.aleph0_lt_aleph_one)
  have hI (i : I) : (Iio i).Countable := by
    apply Cardinal.le_aleph0_iff_set_countable.mp
    apply Cardinal.lt_aleph_one_iff.mp
    exact (Cardinal.mk_Iio_lt i (by simp [I])).trans_eq hcard
  let row (x : X) := (evaluate x).comp T
  choose B hB hz using fun x => functional_support (row x)
  obtain ⟨a, b, ha, hb, hlarge, hfuture⟩ := select_coordinates hI T B hB hz hδ hdiag
  obtain ⟨c, hc⟩ := select_colors a ha (fun i => row (b i)) hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Uncountable (c ⁻¹' {n}) :=
    Cardinal.exists_uncountable_fiber c (by simpa only [hcard, Cardinal.mk_nat] using
      Cardinal.aleph0_lt_aleph_one)
  let J := c ⁻¹' {n}
  have hJ : Cardinal.mk J = ℵ₁ := by
    apply le_antisymm
    · rw [← hcard]
      exact Cardinal.mk_le_of_injective (f := Subtype.val) Subtype.val_injective
    · exact Cardinal.aleph_one_le_iff.mpr (Cardinal.aleph0_lt_mk_iff.mpr hn)
  obtain ⟨e⟩ := Cardinal.eq.mp (hX.trans hJ.symm)
  let j : X → I := fun x => (e x).val
  have hj : Injective j := Subtype.val_injective.comp e.injective
  refine ⟨a ∘ j, b ∘ j, ha.comp hj, hb.comp hj, fun x => hlarge (j x), fun x f hf => ?_⟩
  let i := j x
  let s := B (b i)
  have hs : support (coord (mask s f)) ⊆ {y | ∃ k, k < i ∧ c k = c i ∧ a k = y} := by
    intro y hy
    rw [support_mask] at hy
    obtain ⟨z, rfl⟩ := (hf hy.2).1
    have hne : j z ≠ i := by
      intro heq
      exact (hf hy.2).2 (mem_singleton_iff.mpr (congrArg a heq))
    have hlt : j z < i := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · exact False.elim (hfuture hgt hy.1)
    have hcz : c (j z) = n := (e z).property
    have hcx : c i = n := (e x).property
    exact ⟨j z, hlt, hcz.trans hcx.symm, rfl⟩
  have hzero : row (b i) (mask sᶜ f) = 0 := hz _ _ (by rw [support_mask]; exact inter_subset_left)
  change ‖row (b i) f‖ ≤ ε * ‖f‖
  calc
    ‖row (b i) f‖ = ‖row (b i) (mask s f)‖ := by
      conv_lhs => rw [← mask_add_compl s f, map_add, hzero, add_zero]
    _ ≤ ε * ‖mask s f‖ := hc i _ hs
    _ ≤ ε * ‖f‖ := mul_le_mul_of_nonneg_left (norm_mask_le s f) hε.le

/-- Move coordinates along an injection, extending by zero outside its range. -/
private def extendCoordinates (a : X → X) (ha : Injective a) : EC X →L[ℝ] EC X := by
  let ext (f : EC X) := Function.extend a (coord f) 0
  have happ (f : EC X) (x : X) : ext f (a x) = coord f x :=
    ha.extend_apply _ _ _
  have hout (f : EC X) (x : X) (hx : x ∉ range a) : ext f x = 0 :=
    Function.extend_apply' _ _ _ hx
  have hcount (f : EC X) : (support (ext f)).Countable := by
    refine ((support_coord f).image a).mono ?_
    intro x hx
    by_cases hr : x ∈ range a
    · obtain ⟨y, rfl⟩ := hr
      exact ⟨y, fun h => hx ((happ f y).trans h), rfl⟩
    · exact (hx (hout f x hr)).elim
  have hbound (f : EC X) (x : X) : ‖ext f x‖ ≤ ‖f‖ := by
    by_cases hr : x ∈ range a
    · obtain ⟨y, rfl⟩ := hr
      rw [happ]
      exact norm_coord_le f y
    · rw [hout f x hr, norm_zero]
      exact norm_nonneg f
  let v (f : EC X) := vector (ext f) (hcount f) ‖f‖ (hbound f)
  refine LinearMap.mkContinuous
    { toFun := v
      map_add' := fun f g => ?_
      map_smul' := fun c f => ?_ } 1 (fun f => ?_)
  · apply coord_injective
    funext x
    change ext (f + g) x = ext f x + ext g x
    by_cases hr : x ∈ range a
    · obtain ⟨y, rfl⟩ := hr
      simp only [happ, coord_add]
    · simp [hout, hr]
  · apply coord_injective
    funext x
    change ext (c • f) x = c * ext f x
    by_cases hr : x ∈ range a
    · obtain ⟨y, rfl⟩ := hr
      simp only [happ, coord_smul]
    · simp [hout, hr]
  · rw [one_mul]
    exact norm_le_of_coord (norm_nonneg f) (hbound f)

private theorem norm_extendCoordinates (a : X → X) (ha : Injective a) (f : EC X) :
    ‖extendCoordinates a ha f‖ ≤ ‖f‖ := by
  refine norm_le_of_coord (norm_nonneg f) fun x => ?_
  change ‖Function.extend a (coord f) 0 x‖ ≤ ‖f‖
  by_cases h : x ∈ range a
  · obtain ⟨y, rfl⟩ := h
    rw [ha.extend_apply]
    exact norm_coord_le f y
  · rw [Function.extend_apply' _ _ _ h]
    simpa only [Pi.zero_apply, norm_zero] using norm_nonneg f

private theorem coord_extendCoordinates (a : X → X) (ha : Injective a) (f : EC X) (x : X) :
    coord (extendCoordinates a ha f) (a x) = coord f x :=
  ha.extend_apply _ _ _

private theorem support_extendCoordinates (a : X → X) (ha : Injective a) (f : EC X) :
    support (coord (extendCoordinates a ha f)) ⊆ range a := by
  intro x hx
  by_contra h
  exact hx (Function.extend_apply' _ _ _ h)

private def weightedPull (b : X → X) (hb : Injective b) (w : X → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ x, ‖w x‖ ≤ C) : EC X →L[ℝ] EC X := by
  let p (f : EC X) (x : X) := w x * coord f (b x)
  have hc (f : EC X) : (support (p f)).Countable := by
    refine ((support_coord f).preimage hb).mono ?_
    intro x hx hzero
    exact hx (mul_eq_zero.mpr (Or.inr hzero))
  have hbound (f : EC X) (x : X) : ‖p f x‖ ≤ C * ‖f‖ := by
    rw [norm_mul]
    exact mul_le_mul (hw x) (norm_coord_le f (b x)) (norm_nonneg _) hC
  let v (f : EC X) := vector (p f) (hc f) (C * ‖f‖) (hbound f)
  refine LinearMap.mkContinuous
    { toFun := v
      map_add' := fun f g => ?_
      map_smul' := fun c f => ?_ } C (fun f => ?_)
  · apply coord_injective
    funext x
    change w x * coord (f + g) (b x) = w x * coord f (b x) + w x * coord g (b x)
    rw [coord_add, mul_add]
  · apply coord_injective
    funext x
    change w x * coord (c • f) (b x) = c * (w x * coord f (b x))
    rw [coord_smul, mul_left_comm]
  · exact norm_le_of_coord (mul_nonneg hC (norm_nonneg _)) (hbound f)

private theorem coord_weightedPull (b : X → X) (hb : Injective b) (w : X → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ x, ‖w x‖ ≤ C) (f : EC X) (x : X) :
    coord (weightedPull b hb w hC hw f) x = w x * coord f (b x) := rfl

private theorem mask_singleton (f : EC X) (x : X) : mask {x} f = coord f x • single x := by
  classical
  apply coord_injective
  funext y
  by_cases h : y = x
  · subst y
    simp [coord_single]
  · simp [h, coord_single]

/-- A compression within unit distance of the identity gives a bounded left inverse. -/
private theorem exists_leftInverse_of_near_id {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : F →L[ℝ] G) (R : G →L[ℝ] F) (h : ‖1 - R.comp U‖ < 1) :
    ∃ L : G →L[ℝ] F, LeftInverse L U := by
  let u := Units.oneSub (1 - R.comp U) h
  have hu : (u : F →L[ℝ] F) = R.comp U := sub_sub_cancel 1 _
  refine ⟨(↑u⁻¹ : F →L[ℝ] F).comp R, fun f => ?_⟩
  change (↑u⁻¹ : F →L[ℝ] F) ((R.comp U) f) = f
  rw [← hu]
  have hmul : (↑u⁻¹ : F →L[ℝ] F) * (u : F →L[ℝ] F) = 1 := u.inv_val
  exact DFunLike.congr_fun hmul f

theorem complementedCopy (hX : Cardinal.mk X = ℵ₁) (Y : Submodule ℝ (EC X))
    (e : Y ≃L[ℝ] EC X) :
    ∃ Z : Submodule ℝ (EC X), Z ≤ Y ∧ Nonempty (Z ≃L[ℝ] EC X) ∧ Z.ClosedComplemented := by
  classical
  have : CompleteSpace (EC X) := completeSpace_ellInftyC X
  let T : EC X →L[ℝ] EC X := Y.subtypeL.comp e.symm.toContinuousLinearMap
  have hcont : ContinuousAt e (0 : Y) := e.continuous.continuousAt
  obtain ⟨η, hη, hηbound⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let δ := η / 2
  have hδ : 0 < δ := half_pos hη
  have hdiag (a : X) : ∃ b, δ < ‖coord (T (single a)) b‖ := by
    by_contra! h
    have hbound : ‖T (single a)‖ ≤ δ := norm_le_of_coord hδ.le h
    have hdist : dist (e.symm (single a)) (0 : Y) < η := by
      rw [dist_zero_right]
      change ‖T (single a)‖ < η
      exact hbound.trans_lt (half_lt_self hη)
    have hlt := hηbound hdist
    rw [e.apply_symm_apply, e.map_zero, dist_zero_right, norm_single] at hlt
    exact (lt_irrefl 1) hlt
  obtain ⟨a, b, ha, hb, hd, hoff⟩ := almost_diagonal hX T hδ (half_pos hδ) hdiag
  let d (x : X) := coord (T (single (a x))) (b x)
  have hdne (x : X) : d x ≠ 0 := by
    intro hz
    have h := hd x
    change δ < ‖d x‖ at h
    rw [hz, norm_zero] at h
    exact hδ.not_gt h
  have hw (x : X) : ‖(d x)⁻¹‖ ≤ δ⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hδ (hd x).le
  let R := weightedPull b hb (fun x => (d x)⁻¹) (inv_nonneg.mpr hδ.le) hw
  let A := extendCoordinates a ha
  let U := T.comp A
  have hperturb : ‖1 - R.comp U‖ ≤ (1 / 2 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f =>
      norm_le_of_coord (mul_nonneg (by norm_num) (norm_nonneg f)) fun x => ?_
    let v := A f
    let r := mask ({a x}ᶜ : Set X) v
    have hr : support (coord r) ⊆ range a \ {a x} := by
      intro y hy
      rw [support_mask] at hy
      exact ⟨support_extendCoordinates a ha f hy.2, hy.1⟩
    have hrnorm : ‖r‖ ≤ ‖f‖ :=
      (norm_mask_le _ v).trans (norm_extendCoordinates a ha f)
    have hsplit : v = coord f x • single (a x) + r := by
      conv_lhs => rw [← mask_add_compl ({a x} : Set X) v, mask_singleton]
      rw [coord_extendCoordinates]
    have heq : coord ((1 - R.comp U) f) x = -((d x)⁻¹ * coord (T r) (b x)) := by
      change coord f x - (d x)⁻¹ * coord (T v) (b x) = _
      rw [hsplit, map_add, map_smul, coord_add, coord_smul]
      change coord f x - (d x)⁻¹ * (coord f x * d x + coord (T r) (b x)) = _
      field_simp [hdne x]
      ring
    rw [heq, norm_neg, norm_mul]
    have hrow := (hoff x r hr).trans (mul_le_mul_of_nonneg_left hrnorm (half_pos hδ).le)
    calc
      ‖(d x)⁻¹‖ * ‖coord (T r) (b x)‖ ≤ δ⁻¹ * (δ / 2 * ‖f‖) :=
        mul_le_mul (hw x) hrow (norm_nonneg _) (inv_nonneg.mpr hδ.le)
      _ = (δ⁻¹ * δ) * ((1 / 2) * ‖f‖) := by ring
      _ = (1 / 2) * ‖f‖ := by rw [inv_mul_cancel₀ hδ.ne', one_mul]
  obtain ⟨L, hleft⟩ := exists_leftInverse_of_near_id U R (hperturb.trans_lt (by norm_num))
  have hcompl := U.closedComplemented_range_of_leftInverse L hleft
  refine ⟨U.range, ?_, ⟨(U.equivRange hleft.injective hcompl.isClosed).symm⟩, hcompl⟩
  rintro _ ⟨f, rfl⟩
  exact (e.symm (A f)).property

end

end OMA.P_mo_177806

theorem OMA.solution : type_of% @OMA.S_mo_177806.main := by
  rintro X hX Y ⟨e⟩
  exact OMA.P_mo_177806.complementedCopy hX Y e
