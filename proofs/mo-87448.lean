import OMAStatements.S_mo_87448
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Zorn
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
Proof of mo-87448: Minimality of time-`t` maps of smooth minimal flows on closed manifolds.

We prove BOTH parts of MathOverflow #87448:
1. For every smooth minimal flow `Φ : ℝ × M → M` on a closed smooth manifold `M`,
   the set of `t ∈ ℝ` for which `Φ^t` is not minimal is countable; hence there exists `t ∈ ℝ`
   such that `Φ^t` is minimal.
2. If moreover `Φ` admits no nonempty closed smooth codimension-1 transverse submanifold,
   then `Φ^t` is minimal for every `t ≠ 0`.

Proof overview:
- Suppose `t ≠ 0` and `Φ^t` is not minimal. By Zorn's lemma and compactness of `M`, there exists
  a minimal nonempty closed `Φ^t`/`Φ^{-t}`-invariant proper subset `E ⊊ M`.
- The translates `E_s = Φ(s, ·) '' E` are minimal invariant sets, hence pairwise equal or disjoint.
  Their stabilizer `H = {s ∈ ℝ | E_s = E}` is a proper closed additive subgroup of `ℝ` containing
  `t ≠ 0`, hence `H = α ℤ` for some `α > 0` dividing `t`.
- By minimality of `Φ`, `M = Φ([0, α] × E)`, yielding a continuous eigenfunction `f : M → S¹ ⊂ ℂ`
  with `‖f x‖ = 1` and `f(Φ(r, x)) = exp(i λ r) f(x)` where `λ = 2π / α > 0`.
- For Question 1: distinct continuous eigenvalues `λ₁ ≠ λ₂` give normalized eigenfunctions at
  sup-distance `≥ 2` in the separable space `C(M, ℂ)`, so the eigenvalue set `Λ` is countable;
  hence the bad times `{0} ∪ ⋃_{λ ∈ Λ} (2π / λ) ℤ` form a countable subset of `ℝ`.
- For Question 2: by `Continuous.exists_contMDiff_approx`, choose `h ∈ C^∞(M, ℂ)` with
  `dist(h x, f x) < 1/4`, and average along the flow:
    `F(x) = (1/α) ∫_0^α exp(-i λ s) h(Φ(s, x)) ds`.
  Then `F ∈ C^∞(M, ℂ)`, `‖F x - f x‖ ≤ 1/4` (so `‖F x‖ ≥ 3/4`), and along the flow
    `d/dr|_{r=0} F(Φ(r, p)) = i λ F(p) + (1/α)(h(Φ(α, p)) - h(p))`.
  Thus `S = {x ∈ M | 0 < (F x).re ∧ (F x).im = 0}` is a nonempty closed smooth codimension-1
  submanifold (locally cut out by `φ = Im F` on `{0 < Re F}`) everywhere transverse to `Φ`,
  since for `p ∈ S`, `d/dr|_{r=0} (Im F)(Φ(r, p)) ≥ (3π - 1) / (2α) > 0`.
-/

namespace OMA.P_mo_87448

open MeasureTheory Filter Topology
open scoped Manifold ContDiff
open OMA.S_mo_87448

-- ============================================================================
-- Section 1: Closed proper nontrivial additive subgroups of `ℝ` are `α ℤ`
-- ============================================================================

private lemma int_mul_mem_of_addSubgroup {H : Set ℝ}
    (h0 : (0 : ℝ) ∈ H)
    (hadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H)
    (hneg : ∀ x ∈ H, -x ∈ H)
    {a : ℝ} (ha : a ∈ H) (k : ℤ) : (k : ℝ) * a ∈ H := by
  have hnat : ∀ n : ℕ, (n : ℝ) * a ∈ H := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have : ((n + 1 : ℕ) : ℝ) * a = (n : ℝ) * a + a := by push_cast; ring
      rw [this]
      exact hadd _ ih _ ha
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    have : (Int.negSucc n : ℝ) * a = -(((n + 1 : ℕ) : ℝ) * a) := by
      simp [Int.cast_negSucc]; ring
    rw [this]
    exact hneg _ (hnat (n + 1))

private lemma closed_addSubgroup_eq_zsmul {H : Set ℝ}
    (h0 : (0 : ℝ) ∈ H)
    (hadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H)
    (hneg : ∀ x ∈ H, -x ∈ H)
    (hcl : IsClosed H)
    (hne_zero : ∃ t ∈ H, t ≠ 0)
    (hne_univ : H ≠ Set.univ) :
    ∃ α : ℝ, 0 < α ∧ H = Set.range (fun k : ℤ => (k : ℝ) * α) := by
  set S : Set ℝ := H ∩ Set.Ioi 0
  have hS_ne : S.Nonempty := by
    rcases hne_zero with ⟨t, htH, ht0⟩
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · exact ⟨-t, hneg t htH, neg_pos.mpr hlt⟩
    · exact ⟨t, htH, hgt⟩
  have hS_bdd : BddBelow S := ⟨0, fun x hx => le_of_lt hx.2⟩
  set α : ℝ := sInf S
  have hα_nn : 0 ≤ α := le_csInf hS_ne (fun x hx => le_of_lt hx.2)
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα_nn with hα0 | hαp
    · exfalso
      have hdense : Dense H := by
        rw [Metric.dense_iff]
        intro x ε hε
        have hlt : α < ε := by linarith
        rcases exists_lt_of_csInf_lt hS_ne hlt with ⟨h, ⟨hhH, hhpos⟩, hhlt⟩
        set k : ℤ := ⌊x / h⌋
        refine ⟨(k : ℝ) * h, ?_, int_mul_mem_of_addSubgroup h0 hadd hneg hhH k⟩
        rw [Metric.mem_ball, Real.dist_eq]
        have h1 : (k : ℝ) ≤ x / h := Int.floor_le (x / h)
        have h2 : x / h < (k : ℝ) + 1 := Int.lt_floor_add_one (x / h)
        have h1' : (k : ℝ) * h ≤ x := (le_div_iff₀ hhpos).mp h1
        have h2' : x < ((k : ℝ) + 1) * h := (div_lt_iff₀ hhpos).mp h2
        rw [abs_lt]
        constructor <;> linarith
      exact hne_univ (by rw [← hcl.closure_eq, hdense.closure_eq])
    · exact hαp
  have hα_mem : α ∈ H := by
    have hmem_cl : α ∈ closure S := csInf_mem_closure hS_ne hS_bdd
    have hsub : closure S ⊆ H := hcl.closure_subset_iff.mpr Set.inter_subset_left
    exact hsub hmem_cl
  refine ⟨α, hα_pos, Set.Subset.antisymm ?_ ?_⟩
  · intro h hh
    set k : ℤ := ⌊h / α⌋
    set r : ℝ := h - (k : ℝ) * α
    have hrH : r ∈ H := by
      have hk : -((k : ℝ) * α) ∈ H := hneg _ (int_mul_mem_of_addSubgroup h0 hadd hneg hα_mem k)
      have : r = h + -((k : ℝ) * α) := by ring
      rw [this]
      exact hadd _ hh _ hk
    have h1 : (k : ℝ) * α ≤ h := (le_div_iff₀ hα_pos).mp (Int.floor_le (h / α))
    have h2 : h < ((k : ℝ) + 1) * α := (div_lt_iff₀ hα_pos).mp (Int.lt_floor_add_one (h / α))
    have hr_nn : 0 ≤ r := by dsimp [r]; linarith
    have hr_lt : r < α := by dsimp [r]; linarith
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr_ne)
      have : α ≤ r := csInf_le hS_bdd ⟨hrH, hr_pos⟩
      linarith
    exact ⟨k, by dsimp [r] at hr0; linarith⟩
  · rintro _ ⟨k, rfl⟩
    exact int_mul_mem_of_addSubgroup h0 hadd hneg hα_mem k

-- ============================================================================
-- Section 2: Continuous eigenfunction from a non-minimal time-`t` map
-- ============================================================================

private lemma exists_eigenfunction_of_not_minimal {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M]
    {Φ : ℝ × M → M}
    (hΦ_cont : Continuous Φ)
    (hΦ0 : ∀ x : M, Φ (0, x) = x)
    (hΦadd : ∀ s t : ℝ, ∀ x : M, Φ (s + t, x) = Φ (s, Φ (t, x)))
    (hmin : IsMinimalFlow Φ)
    {t : ℝ} (ht0 : t ≠ 0) (hnot : ¬ IsMinimalTimeMap Φ t) :
    ∃ α : ℝ, 0 < α ∧ (∃ k : ℤ, t = (k : ℝ) * α) ∧
      ∃ f : M → ℂ, Continuous f ∧ (∀ x : M, ‖f x‖ = 1) ∧
        ∀ r : ℝ, ∀ x : M,
          f (Φ (r, x)) = Complex.exp (Complex.I * ((2 * Real.pi / α : ℝ) : ℂ) * (r : ℂ)) * f x := by
  have hΦ_sec : ∀ s : ℝ, Continuous (fun x : M => Φ (s, x)) := fun s =>
    hΦ_cont.comp (continuous_const.prodMk continuous_id)
  have hΦ_orb : ∀ x : M, Continuous (fun s : ℝ => Φ (s, x)) := fun x =>
    hΦ_cont.comp (continuous_id.prodMk continuous_const)
  -- Pick `x₀` whose `Φ^t`-orbit is not dense; its closure `K₀` is a proper nonempty closed `Φ^{±t}`-invariant set.
  unfold IsMinimalTimeMap at hnot
  push Not at hnot
  rcases hnot with ⟨x₀, hx₀_nd⟩
  set O₀ : Set M := Set.range (fun k : ℤ => Φ ((k : ℝ) * t, x₀))
  set K₀ : Set M := closure O₀
  have hK₀_ne_univ : K₀ ≠ Set.univ := fun heq => hx₀_nd (dense_iff_closure_eq.mpr heq)
  have hK₀_ne : K₀.Nonempty := ⟨x₀, subset_closure ⟨0, by simp [hΦ0]⟩⟩
  have hK₀_cl : IsClosed K₀ := isClosed_closure
  have hK₀_inv : ∀ s : ℝ, s = t ∨ s = -t → ∀ x ∈ K₀, Φ (s, x) ∈ K₀ := by
    intro s hs x hx
    have hO : (fun y => Φ (s, y)) '' O₀ ⊆ O₀ := by
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      dsimp only
      rw [← hΦadd]
      rcases hs with rfl | rfl
      · exact ⟨k + 1, by push_cast; ring_nf⟩
      · exact ⟨k - 1, by push_cast; ring_nf⟩
    have himg := image_closure_subset_closure_image (s := O₀) (hΦ_sec s)
    exact (closure_mono hO) (himg ⟨x, hx, rfl⟩)
  -- Collection of nonempty closed `Φ^{±t}`-invariant subsets inside `K₀`.
  let 𝒜 : Set (Set M) :=
    {E : Set M | E ⊆ K₀ ∧ E.Nonempty ∧ IsClosed E ∧
      (∀ x ∈ E, Φ (t, x) ∈ E) ∧ (∀ x ∈ E, Φ (-t, x) ∈ E)}
  have hK₀_mem : K₀ ∈ 𝒜 :=
    ⟨Set.Subset.rfl, hK₀_ne, hK₀_cl, hK₀_inv t (Or.inl rfl), hK₀_inv (-t) (Or.inr rfl)⟩
  -- Apply Zorn's lemma to find a minimal element `E ∈ 𝒜`.
  have hzorn : ∃ E ∈ 𝒜, ∀ E' ∈ 𝒜, E' ⊆ E → E' = E := by
    have hchain : ∀ c ⊆ 𝒜, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ 𝒜, ∀ s ∈ c, lb ⊆ s := by
      intro c hcA hch hcne
      have : Nonempty c := hcne.to_subtype
      have hdir : DirectedOn (· ⊇ ·) c := by
        intro a ha b hb
        by_cases hab : a = b
        · exact ⟨a, ha, subset_rfl, hab ▸ subset_rfl⟩
        · rcases hch ha hb hab with h | h
          · exact ⟨a, ha, subset_rfl, h⟩
          · exact ⟨b, hb, h, subset_rfl⟩
      have hne_inter : (⋂₀ c).Nonempty :=
        IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
          (fun U hU => (hcA hU).2.1)
          (fun U hU => (hcA hU).2.2.1.isCompact)
          (fun U hU => (hcA hU).2.2.1)
      refine ⟨⋂₀ c, ⟨?_, hne_inter, isClosed_sInter (fun U hU => (hcA hU).2.2.1), ?_, ?_⟩,
        fun s hs => Set.sInter_subset_of_mem hs⟩
      · rcases hcne with ⟨U₀, hU₀⟩
        exact (Set.sInter_subset_of_mem hU₀).trans (hcA hU₀).1
      · intro x hx U hU
        exact (hcA hU).2.2.2.1 x (hx U hU)
      · intro x hx U hU
        exact (hcA hU).2.2.2.2 x (hx U hU)
    rcases zorn_superset_nonempty 𝒜 hchain K₀ hK₀_mem with ⟨E, _, hEmin⟩
    exact ⟨E, hEmin.prop, fun E' hE' hsub => (hEmin.eq_of_ge hE' hsub).symm⟩
  rcases hzorn with ⟨E, hE_mem, hE_min⟩
  rcases hE_mem with ⟨hE_subK₀, hE_ne, hE_cl, hE_inv_pos, hE_inv_neg⟩
  -- Translates `E_s = Φ(s, ·) '' E`.
  let Es : ℝ → Set M := fun s => (fun x => Φ (s, x)) '' E
  have hEs_add : ∀ s r : ℝ, (fun x => Φ (s, x)) '' Es r = Es (s + r) := by
    intro s r
    ext x
    simp only [Es, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, hΦadd s r y⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Φ (r, y), ⟨y, hy, rfl⟩, (hΦadd s r y).symm⟩
  have hEs_zero : Es 0 = E := by
    ext x; simp [Es, hΦ0]
  have hEs_cl : ∀ s : ℝ, IsClosed (Es s) := fun s =>
    (hE_cl.isCompact.image (hΦ_sec s)).isClosed
  have hEs_inv : ∀ s : ℝ, (∀ x ∈ Es s, Φ (t, x) ∈ Es s) ∧ (∀ x ∈ Es s, Φ (-t, x) ∈ Es s) := by
    intro s
    constructor
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨Φ (t, y), hE_inv_pos y hy, ?_⟩
      dsimp only
      rw [← hΦadd, ← hΦadd, add_comm]
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨Φ (-t, y), hE_inv_neg y hy, ?_⟩
      dsimp only
      rw [← hΦadd, ← hΦadd, add_comm]
  have hEs_min_sub : ∀ s : ℝ, ∀ F : Set M, F ⊆ Es s → F.Nonempty → IsClosed F →
      (∀ x ∈ F, Φ (t, x) ∈ F) → (∀ x ∈ F, Φ (-t, x) ∈ F) → F = Es s := by
    intro s F hFsub hFne hFcl hFt hFnt
    let F' : Set M := (fun x => Φ (-s, x)) '' F
    have hF'_sub_E : F' ⊆ E := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hFsub hx with ⟨y, hy, rfl⟩
      dsimp only
      rw [← hΦadd, neg_add_cancel, hΦ0]
      exact hy
    have hF'_mem : F' ∈ 𝒜 := by
      refine ⟨hF'_sub_E.trans hE_subK₀, hFne.image _, (hFcl.isCompact.image (hΦ_sec (-s))).isClosed, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨Φ (t, x), hFt x hx, by dsimp only; rw [← hΦadd, ← hΦadd, add_comm]⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨Φ (-t, x), hFnt x hx, by dsimp only; rw [← hΦadd, ← hΦadd, add_comm]⟩
    have hF'_eq : F' = E := hE_min F' hF'_mem hF'_sub_E
    have hback : (fun x => Φ (s, x)) '' F' = F := by
      ext x
      simp only [F', Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rwa [← hΦadd, add_neg_cancel, hΦ0]
      · intro hx
        exact ⟨Φ (-s, x), ⟨x, hx, rfl⟩, by rw [← hΦadd, add_neg_cancel, hΦ0]⟩
    rw [← hback, hF'_eq]
  have hEs_eq_of_inter : ∀ s₁ s₂ : ℝ, (Es s₁ ∩ Es s₂).Nonempty → Es s₁ = Es s₂ := by
    intro s₁ s₂ hne
    have hcl : IsClosed (Es s₁ ∩ Es s₂) := (hEs_cl s₁).inter (hEs_cl s₂)
    have ht1 : ∀ x ∈ Es s₁ ∩ Es s₂, Φ (t, x) ∈ Es s₁ ∩ Es s₂ := fun x hx =>
      ⟨(hEs_inv s₁).1 x hx.1, (hEs_inv s₂).1 x hx.2⟩
    have hnt1 : ∀ x ∈ Es s₁ ∩ Es s₂, Φ (-t, x) ∈ Es s₁ ∩ Es s₂ := fun x hx =>
      ⟨(hEs_inv s₁).2 x hx.1, (hEs_inv s₂).2 x hx.2⟩
    have h1 := hEs_min_sub s₁ (Es s₁ ∩ Es s₂) Set.inter_subset_left hne hcl ht1 hnt1
    have h2 := hEs_min_sub s₂ (Es s₁ ∩ Es s₂) Set.inter_subset_right hne hcl ht1 hnt1
    exact h1.symm.trans h2
  -- Stabilizer subgroup `H = {s ∈ ℝ | Φ(s, y₀) ∈ E} = {s ∈ ℝ | Es s = E}`.
  rcases hE_ne with ⟨y₀, hy₀⟩
  let H : Set ℝ := {s : ℝ | Φ (s, y₀) ∈ E}
  have hH_iff : ∀ s : ℝ, s ∈ H ↔ Es s = E := by
    intro s
    constructor
    · intro hs
      have hne : (Es s ∩ Es 0).Nonempty := ⟨Φ (s, y₀), ⟨y₀, hy₀, rfl⟩, by rw [hEs_zero]; exact hs⟩
      simpa [hEs_zero] using hEs_eq_of_inter s 0 hne
    · intro heq
      change Φ (s, y₀) ∈ E
      rw [← heq]
      exact ⟨y₀, hy₀, rfl⟩
  have hH0 : (0 : ℝ) ∈ H := by simp [H, hΦ0, hy₀]
  have hHadd : ∀ s₁ ∈ H, ∀ s₂ ∈ H, s₁ + s₂ ∈ H := by
    intro s₁ hs₁ s₂ hs₂
    rw [hH_iff] at hs₁ hs₂ ⊢
    rw [← hEs_add, hs₂]
    exact hs₁
  have hHneg : ∀ s ∈ H, -s ∈ H := by
    intro s hs
    rw [hH_iff] at hs ⊢
    have h1 : (fun x => Φ (-s, x)) '' Es s = E := by
      rw [hEs_add, neg_add_cancel, hEs_zero]
    rwa [hs] at h1
  have hHcl : IsClosed H := hE_cl.preimage (hΦ_orb y₀)
  have htH : t ∈ H := hE_inv_pos y₀ hy₀
  have hH_ne_univ : H ≠ Set.univ := by
    intro huniv
    have horb : Set.range (fun s : ℝ => Φ (s, y₀)) ⊆ E := by
      rintro _ ⟨s, rfl⟩
      have hs : s ∈ H := by rw [huniv]; trivial
      exact hs
    have hcl_sub : closure (Set.range (fun s : ℝ => Φ (s, y₀))) ⊆ E :=
      hE_cl.closure_subset_iff.mpr horb
    rw [(hmin y₀).closure_eq] at hcl_sub
    exact hK₀_ne_univ (Set.eq_univ_of_univ_subset (hcl_sub.trans hE_subK₀))
  -- Apply Section 1: `H = α ℤ` for some `α > 0`.
  rcases closed_addSubgroup_eq_zsmul hH0 hHadd hHneg hHcl ⟨t, htH, ht0⟩ hH_ne_univ with
    ⟨α, hα_pos, hH_eq⟩
  have ht_mul : ∃ k : ℤ, t = (k : ℝ) * α := by
    have : t ∈ Set.range (fun k : ℤ => (k : ℝ) * α) := by rwa [← hH_eq]
    rcases this with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  -- Show `M = Φ([0, α] × E)`.
  have hcover : ∀ x : M, ∃ s ∈ Set.Icc (0 : ℝ) α, x ∈ Es s := by
    let A : Set M := Φ '' (Set.Icc (0 : ℝ) α ×ˢ E)
    have hA_cl : IsClosed A := ((isCompact_Icc.prod hE_cl.isCompact).image hΦ_cont).isClosed
    have horb_A : Set.range (fun r : ℝ => Φ (r, y₀)) ⊆ A := by
      rintro _ ⟨r, rfl⟩
      set k : ℤ := ⌊r / α⌋
      set s : ℝ := r - (k : ℝ) * α
      have hs1 : 0 ≤ s := by
        have := (le_div_iff₀ hα_pos).mp (Int.floor_le (r / α))
        dsimp [s]; linarith
      have hs2 : s ≤ α := by
        have := (div_lt_iff₀ hα_pos).mp (Int.lt_floor_add_one (r / α))
        dsimp [s]; linarith
      have hkH : (k : ℝ) * α ∈ H := by rw [hH_eq]; exact ⟨k, rfl⟩
      have hky : Φ ((k : ℝ) * α, y₀) ∈ E := hkH
      refine ⟨(s, Φ ((k : ℝ) * α, y₀)), ⟨⟨hs1, hs2⟩, hky⟩, ?_⟩
      rw [← hΦadd]
      congr 1
      exact Prod.ext (by dsimp [s]; ring) rfl
    have hA_univ : A = Set.univ := by
      have h1 := hA_cl.closure_subset_iff.mpr horb_A
      rw [(hmin y₀).closure_eq] at h1
      exact Set.eq_univ_of_univ_subset h1
    intro x
    have hxA : x ∈ A := by rw [hA_univ]; trivial
    rcases hxA with ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    exact ⟨s, hs, y, hy, rfl⟩
  -- Define `f : M → ℂ` via `x ∈ Es s ↦ exp(I * (2π/α) * s)`.
  set lam : ℝ := 2 * Real.pi / α
  let e : ℝ → ℂ := fun s => Complex.exp (Complex.I * (lam : ℂ) * (s : ℂ))
  have he_cont : Continuous e := by
    refine Complex.continuous_exp.comp ?_
    exact continuous_const.mul Complex.continuous_ofReal
  have he_norm : ∀ s : ℝ, ‖e s‖ = 1 := fun s => by
    dsimp [e]
    have hv : Complex.I * (lam : ℂ) * (s : ℂ) = ((lam * s : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hv]
    exact Complex.norm_exp_ofReal_mul_I (lam * s)
  have he_eq_of_mem : ∀ s₁ s₂ : ℝ, ∀ x : M, x ∈ Es s₁ → x ∈ Es s₂ → e s₁ = e s₂ := by
    intro s₁ s₂ x hx₁ hx₂
    have heq : Es s₁ = Es s₂ := hEs_eq_of_inter s₁ s₂ ⟨x, hx₁, hx₂⟩
    have hdiff_E : Es (s₁ - s₂) = E := by
      have h1 : (fun y => Φ (-s₂, y)) '' Es s₁ = (fun y => Φ (-s₂, y)) '' Es s₂ := by rw [heq]
      rw [hEs_add, hEs_add, neg_add_cancel, hEs_zero] at h1
      have hv : -s₂ + s₁ = s₁ - s₂ := by ring
      rwa [hv] at h1
    have hdiff_H : s₁ - s₂ ∈ H := (hH_iff (s₁ - s₂)).mpr hdiff_E
    rw [hH_eq] at hdiff_H
    rcases hdiff_H with ⟨k, hk⟩
    have hs1 : s₁ = s₂ + (k : ℝ) * α := by linarith
    dsimp [e]
    rw [hs1]
    have harg : Complex.I * (lam : ℂ) * (((s₂ + (k : ℝ) * α : ℝ) : ℂ)) =
        Complex.I * (lam : ℂ) * (s₂ : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [lam]
      have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
      push_cast
      field_simp [hα_ne]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let f : M → ℂ := fun x => e (Classical.choose (hcover x))
  have hf_eq : ∀ s : ℝ, ∀ x : M, x ∈ Es s → f x = e s := fun s x hx =>
    he_eq_of_mem _ s x (Classical.choose_spec (hcover x)).2 hx
  have hf_norm : ∀ x : M, ‖f x‖ = 1 := fun x => he_norm _
  have hf_equiv : ∀ r : ℝ, ∀ x : M, f (Φ (r, x)) = e r * f x := by
    intro r x
    let s := Classical.choose (hcover x)
    have hxs : x ∈ Es s := (Classical.choose_spec (hcover x)).2
    have hrx : Φ (r, x) ∈ Es (r + s) := by
      rcases hxs with ⟨y, hy, hxy⟩
      exact ⟨y, hy, by dsimp only at hxy ⊢; rw [hΦadd r s y, hxy]⟩
    rw [hf_eq (r + s) _ hrx, hf_eq s x hxs]
    dsimp [e]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hf_cont : Continuous f := by
    rw [continuous_iff_isClosed]
    intro F hF
    let S : Set ℝ := Set.Icc (0 : ℝ) α ∩ e ⁻¹' F
    have hS_comp : IsCompact S := isCompact_Icc.inter_right (hF.preimage he_cont)
    have hpre : f ⁻¹' F = Φ '' (S ×ˢ E) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_prod, S, Set.mem_inter_iff]
      constructor
      · intro hfx
        let s := Classical.choose (hcover x)
        have hs_spec := Classical.choose_spec (hcover x)
        rcases hs_spec.2 with ⟨y, hy, hxy⟩
        exact ⟨(s, y), ⟨⟨hs_spec.1, by simpa [f, s] using hfx⟩, hy⟩, hxy⟩
      · rintro ⟨⟨s, y⟩, ⟨⟨_, hes⟩, hy⟩, rfl⟩
        have hmem : Φ (s, y) ∈ Es s := ⟨y, hy, rfl⟩
        rw [hf_eq s _ hmem]
        exact hes
    rw [hpre]
    exact ((hS_comp.prod hE_cl.isCompact).image hΦ_cont).isClosed
  exact ⟨α, hα_pos, ht_mul, f, hf_cont, hf_norm, hf_equiv⟩

-- ============================================================================
-- Section 3: Parametric `C^∞` regularity of interval integrals on Euclidean open sets
-- ============================================================================

private lemma continuousOn_intervalIntegral_euclid
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ × E → W} {a b : ℝ} {U : Set E}
    (hab : a ≤ b) (hU : IsOpen U) (hg : ContinuousOn g (Set.univ ×ˢ U)) :
    ContinuousOn (fun x => ∫ t in a..b, g (t, x)) U := by
  intro x₀ hx₀
  rcases Metric.isOpen_iff.mp hU x₀ hx₀ with ⟨r, hr_pos, hr_sub⟩
  set δ : ℝ := r / 2
  have hδ_pos : 0 < δ := by positivity
  have hcb_sub : Metric.closedBall x₀ δ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [δ]; linarith)).trans hr_sub
  have hcomp : IsCompact (Set.Icc a b ×ˢ Metric.closedBall x₀ δ) :=
    isCompact_Icc.prod (isCompact_closedBall x₀ δ)
  have hg_comp : ContinuousOn g (Set.Icc a b ×ˢ Metric.closedBall x₀ δ) :=
    hg.mono (Set.prod_mono (Set.subset_univ _) hcb_sub)
  have huc : UniformContinuousOn g (Set.Icc a b ×ˢ Metric.closedBall x₀ δ) :=
    hcomp.uniformContinuousOn_of_continuous hg_comp
  refine (Metric.continuousAt_iff.mpr (fun ε hε => ?_)).continuousWithinAt
  have hlen_pos : 0 < b - a + 1 := by linarith
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / (b - a + 1)) (div_pos hε hlen_pos) with
    ⟨η, hη_pos, hη⟩
  refine ⟨min δ η, lt_min hδ_pos hη_pos, fun x hx => ?_⟩
  have hx_cb : x ∈ Metric.closedBall x₀ δ := by
    rw [Metric.mem_closedBall]; exact le_of_lt (lt_of_lt_of_le hx (min_le_left _ _))
  have hx0_cb : x₀ ∈ Metric.closedBall x₀ δ := Metric.mem_closedBall_self hδ_pos.le
  have hcx : ContinuousOn (fun t => g (t, x)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact hg_comp.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hx_cb⟩)
  have hcx0 : ContinuousOn (fun t => g (t, x₀)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact hg_comp.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hx0_cb⟩)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hcx.intervalIntegrable hcx0.intervalIntegrable]
  have hbd : ∀ t ∈ Set.uIoc a b, ‖g (t, x) - g (t, x₀)‖ ≤ ε / (b - a + 1) := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have hq1 : (t, x) ∈ Set.Icc a b ×ˢ Metric.closedBall x₀ δ := ⟨⟨ht.1.le, ht.2⟩, hx_cb⟩
    have hq2 : (t, x₀) ∈ Set.Icc a b ×ˢ Metric.closedBall x₀ δ := ⟨⟨ht.1.le, ht.2⟩, hx0_cb⟩
    have hd : dist (t, x) (t, x₀) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact lt_of_lt_of_le hx (min_le_right _ _)
    exact le_of_lt (by simpa [dist_eq_norm] using hη (t, x) hq1 (t, x₀) hq2 hd)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm
  calc ‖∫ t in a..b, (g (t, x) - g (t, x₀))‖ ≤ ε / (b - a + 1) * (b - a) := hnorm
    _ < ε / (b - a + 1) * (b - a + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hlen_pos)
    _ = ε := div_mul_cancel₀ ε hlen_pos.ne'

private lemma contDiffOn_intervalIntegral_nat
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {g : ℝ × E → W} {a b : ℝ} {U : Set E},
      a ≤ b → IsOpen U →
      ContDiffOn ℝ (n : WithTop ℕ∞) g (Set.univ ×ˢ U) →
      ContDiffOn ℝ (n : WithTop ℕ∞) (fun x => ∫ t in a..b, g (t, x)) U := by
  induction n with
  | zero =>
    intro W _ _ _ g a b U hab hU hg
    rw [Nat.cast_zero, contDiffOn_zero] at hg ⊢
    exact continuousOn_intervalIntegral_euclid hab hU hg
  | succ n ih =>
    intro W _ _ _ g a b U hab hU hg
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
    have hg_fderiv : ContDiffOn ℝ (n : WithTop ℕ∞) (fderiv ℝ g) (Set.univ ×ˢ U) := by
      have hsucc : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
      rw [hsucc] at hg
      exact hg.fderiv_of_isOpen hopen le_rfl
    let inrL : (ℝ × E →L[ℝ] W) →L[ℝ] (E →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) W).flip (ContinuousLinearMap.inr ℝ ℝ E)
    let g' : ℝ × E → (E →L[ℝ] W) := fun p => inrL (fderiv ℝ g p)
    have hg'_cd : ContDiffOn ℝ (n : WithTop ℕ∞) g' (Set.univ ×ˢ U) :=
      (inrL.contDiff.contDiffOn).comp hg_fderiv (Set.mapsTo_univ _ _)
    have hg'_int_cd : ContDiffOn ℝ (n : WithTop ℕ∞) (fun x => ∫ t in a..b, g' (t, x)) U :=
      ih hab hU hg'_cd
    have hg_diff_at : ∀ t : ℝ, ∀ x ∈ U, HasFDerivAt (fun y => g (t, y)) (g' (t, x)) x := by
      intro t x hx
      have h1 : DifferentiableAt ℝ g (t, x) := by
        have hne0 : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
        exact (hg.differentiableOn hne0).differentiableAt (hopen.mem_nhds ⟨Set.mem_univ t, hx⟩)
      have h2 : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
        hasFDerivAt_prodMk_right t x
      exact h1.hasFDerivAt.comp x h2
    -- Show `ContDiffAt ℝ (n + 1) _ x₀` at every `x₀ ∈ U`.
    intro x₀ hx₀
    refine (ContDiffAt.contDiffWithinAt ?_)
    have hsucc : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hsucc, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun x => ∫ t in a..b, g' (t, x), ?_, hg'_int_cd.contDiffAt (hU.mem_nhds hx₀)⟩
    rcases Metric.isOpen_iff.mp hU x₀ hx₀ with ⟨r, hr_pos, hr_sub⟩
    set δ : ℝ := r / 2
    have hδ_pos : 0 < δ := by positivity
    have hcb_sub : Metric.closedBall x₀ δ ⊆ U :=
      (Metric.closedBall_subset_ball (by dsimp [δ]; linarith)).trans hr_sub
    have hcomp : IsCompact (Set.Icc a b ×ˢ Metric.closedBall x₀ δ) :=
      isCompact_Icc.prod (isCompact_closedBall x₀ δ)
    have hg'_norm_cont : ContinuousOn (fun p => ‖g' p‖) (Set.Icc a b ×ˢ Metric.closedBall x₀ δ) :=
      (hg'_cd.continuousOn.mono (Set.prod_mono (Set.subset_univ _) hcb_sub)).norm
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
      (hg'_cd.continuousOn.mono (Set.prod_mono (Set.subset_univ _) hcb_sub))
    refine ⟨Metric.ball x₀ δ, Metric.ball_mem_nhds x₀ hδ_pos, fun x hx => ?_⟩
    have hball_mem : Metric.ball x₀ δ ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
    have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun t => g (t, y)) (volume.restrict (Set.uIoc a b)) := by
      filter_upwards [hball_mem] with y hy
      have hyU : y ∈ U := hcb_sub (Metric.ball_subset_closedBall hy)
      have hc : Continuous (fun t => g (t, y)) :=
        hg.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          (fun t => ⟨Set.mem_univ t, hyU⟩)
      exact hc.aestronglyMeasurable
    have hF_int : IntervalIntegrable (fun t => g (t, x)) volume a b := by
      have hxU : x ∈ U := hcb_sub (Metric.ball_subset_closedBall hx)
      have hc : Continuous (fun t => g (t, x)) :=
        hg.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          (fun t => ⟨Set.mem_univ t, hxU⟩)
      exact hc.intervalIntegrable a b
    have hF'_meas : AEStronglyMeasurable (fun t => g' (t, x)) (volume.restrict (Set.uIoc a b)) := by
      have hxU : x ∈ U := hcb_sub (Metric.ball_subset_closedBall hx)
      have hc : Continuous (fun t => g' (t, x)) :=
        hg'_cd.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          (fun t => ⟨Set.mem_univ t, hxU⟩)
      exact hc.aestronglyMeasurable
    have hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → ∀ y ∈ Metric.ball x₀ δ, ‖g' (t, y)‖ ≤ C :=
      Eventually.of_forall (fun t ht y hy => by
        rw [Set.uIoc_of_le hab] at ht
        exact hC (t, y) ⟨⟨ht.1.le, ht.2⟩, Metric.ball_subset_closedBall hy⟩)
    have hdiff : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
        ∀ y ∈ Metric.ball x₀ δ, HasFDerivAt (fun z => g (t, z)) (g' (t, y)) y :=
      Eventually.of_forall (fun t _ y hy => hg_diff_at t y (hcb_sub (Metric.ball_subset_closedBall hy)))
    exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y t => g (t, y)) (F' := fun y t => g' (t, y))
      hball_mem hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff

private lemma contDiffOn_intervalIntegral_infty
    {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {g : ℝ × E → W} {a b : ℝ} {U : Set E}
    (hab : a ≤ b) (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g (Set.univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in a..b, g (t, x)) U := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_intervalIntegral_nat n hab hU (hg.of_le (by exact_mod_cast le_top))

-- ============================================================================
-- Section 4: Proof of Question 1 & Question 2 of mo-87448
-- ============================================================================

private lemma proof_question1
    {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    {Φ : ℝ × M → M}
    (hΦ_cont : Continuous Φ)
    (hΦ0 : ∀ x : M, Φ (0, x) = x)
    (hΦadd : ∀ s t : ℝ, ∀ x : M, Φ (s + t, x) = Φ (s, Φ (t, x)))
    (hmin : IsMinimalFlow Φ) :
    ∃ t : ℝ, IsMinimalTimeMap Φ t := by
  by_cases hM : IsEmpty M
  · exact ⟨1, fun x => isEmptyElim x⟩
  · rw [not_isEmpty_iff] at hM
    rcases hM with ⟨x₀⟩
    have : SecondCountableTopology M :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) M
    have : LocallyCompactSpace M := WeaklyLocallyCompactSpace.locallyCompactSpace
    -- `C(M, ℂ)` is separable; pick a countable dense subset `D`.
    rcases TopologicalSpace.exists_countable_dense C(M, ℂ) with ⟨D, hD_count, hD_dense⟩
    let Λ : Set ℝ := {lam : ℝ | ∃ g : C(M, ℂ), g x₀ = 1 ∧
      ∀ r : ℝ, ∀ x : M, g (Φ (r, x)) = Complex.exp (Complex.I * (lam : ℂ) * (r : ℂ)) * g x}
    have hΛ_count : Λ.Countable := by
      have hex_d : ∀ lam : Λ, ∃ d ∈ D, dist (Classical.choose lam.2) d < 1 := by
        intro lam
        have hmem : Classical.choose lam.2 ∈ closure D := by rw [hD_dense.closure_eq]; trivial
        rcases Metric.mem_closure_iff.mp hmem 1 zero_lt_one with ⟨d, hdD, hdist⟩
        exact ⟨d, hdD, hdist⟩
      let ψ : Λ → D := fun lam => ⟨Classical.choose (hex_d lam), (Classical.choose_spec (hex_d lam)).1⟩
      have hψ_inj : Function.Injective ψ := by
        intro lam₁ lam₂ heq
        by_contra hne
        have hval_ne : (lam₁ : ℝ) ≠ (lam₂ : ℝ) := fun h => hne (Subtype.ext h)
        set g₁ : C(M, ℂ) := Classical.choose lam₁.2
        set g₂ : C(M, ℂ) := Classical.choose lam₂.2
        have hg₁ := Classical.choose_spec lam₁.2
        have hg₂ := Classical.choose_spec lam₂.2
        have hd₁ : dist g₁ (ψ lam₁ : C(M, ℂ)) < 1 := (Classical.choose_spec (hex_d lam₁)).2
        have hd₂ : dist g₂ (ψ lam₂ : C(M, ℂ)) < 1 := (Classical.choose_spec (hex_d lam₂)).2
        have hdist_lt : dist g₁ g₂ < 2 := by
          have htri := dist_triangle g₁ (ψ lam₁ : C(M, ℂ)) g₂
          have hsub_eq : (ψ lam₁ : C(M, ℂ)) = (ψ lam₂ : C(M, ℂ)) := congr_arg Subtype.val heq
          rw [hsub_eq] at htri hd₁
          rw [dist_comm (ψ lam₂ : C(M, ℂ)) g₂] at htri
          linarith
        -- Evaluate `‖g₁ x - g₂ x‖` at `x = Φ(π / (lam₁ - lam₂), x₀)`.
        set r : ℝ := Real.pi / ((lam₁ : ℝ) - (lam₂ : ℝ))
        set x : M := Φ (r, x₀)
        have h1 : g₁ x = Complex.exp (Complex.I * ((lam₁ : ℝ) : ℂ) * (r : ℂ)) := by
          simpa [x, hg₁.1] using hg₁.2 r x₀
        have h2 : g₂ x = Complex.exp (Complex.I * ((lam₂ : ℝ) : ℂ) * (r : ℂ)) := by
          simpa [x, hg₂.1] using hg₂.2 r x₀
        have hsub_ne : ((lam₁ : ℝ) - (lam₂ : ℝ) : ℝ) ≠ 0 := sub_ne_zero.mpr hval_ne
        have harg : Complex.I * ((lam₁ : ℝ) : ℂ) * (r : ℂ) =
            Complex.I * ((lam₂ : ℝ) : ℂ) * (r : ℂ) + (Real.pi : ℂ) * Complex.I := by
          dsimp [r]
          have hc_ne : (((lam₁ : ℝ) : ℂ) - ((lam₂ : ℝ) : ℂ)) ≠ 0 := by
            exact_mod_cast hsub_ne
          push_cast
          field_simp [hc_ne]
          ring
        have hnorm2 : dist (g₁ x) (g₂ x) = 2 := by
          rw [dist_eq_norm, h1, h2, harg, Complex.exp_add, Complex.exp_pi_mul_I]
          have hexp_eq : Complex.I * ((lam₂ : ℝ) : ℂ) * (r : ℂ) =
              ((((lam₂ : ℝ) * r : ℝ) : ℂ)) * Complex.I := by push_cast; ring
          rw [hexp_eq]
          have hfac : Complex.exp (((((lam₂ : ℝ) * r : ℝ) : ℂ)) * Complex.I) * (-1) -
              Complex.exp (((((lam₂ : ℝ) * r : ℝ) : ℂ)) * Complex.I) =
              Complex.exp (((((lam₂ : ℝ) * r : ℝ) : ℂ)) * Complex.I) * (-2 : ℂ) := by ring
          rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          norm_num
        have hle := ContinuousMap.dist_apply_le_dist (f := g₁) (g := g₂) x
        linarith
      have : Countable D := hD_count.to_subtype
      exact Set.countable_coe_iff.mp (hψ_inj.countable)
    -- Every bad `t` lies in `{0} ∪ ⋃_{lam ∈ Λ, lam ≠ 0} (2π/lam) ℤ`.
    let Bad : Set ℝ :=
      {0} ∪ ⋃ lam ∈ Λ, Set.range (fun k : ℤ => (k : ℝ) * (2 * Real.pi / lam))
    have hBad_count : Bad.Countable :=
      (Set.countable_singleton 0).union (hΛ_count.biUnion (fun _ _ => Set.countable_range _))
    have hsub_bad : {t : ℝ | ¬ IsMinimalTimeMap Φ t} ⊆ Bad := by
      intro t ht
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · right
        rcases exists_eigenfunction_of_not_minimal hΦ_cont hΦ0 hΦadd hmin ht0 ht with
          ⟨α, hα_pos, ⟨k, rfl⟩, f, hf_cont, hf_norm, hf_equiv⟩
        set lam : ℝ := 2 * Real.pi / α
        have hlam_pos : 0 < lam := div_pos (by positivity) hα_pos
        have hfx0_ne : f x₀ ≠ 0 := by
          intro h0; have := hf_norm x₀; rw [h0, norm_zero] at this; norm_num at this
        have hlam_mem : lam ∈ Λ := by
          let g : C(M, ℂ) := ⟨fun x => f x / f x₀, hf_cont.div_const (f x₀)⟩
          refine ⟨g, div_self hfx0_ne, fun r x => ?_⟩
          change f (Φ (r, x)) / f x₀ = Complex.exp (Complex.I * (lam : ℂ) * (r : ℂ)) * (f x / f x₀)
          rw [hf_equiv r x, mul_div_assoc]
        refine Set.mem_iUnion₂.mpr ⟨lam, hlam_mem, k, ?_⟩
        dsimp [lam]
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hα_pos.ne', hpi_ne]
    -- By Baire category on `ℝ`, `Badᶜ = ⋂ x ∈ Bad, {x}ᶜ` is dense, hence nonempty.
    have hdense_compl : Dense (⋂ x ∈ Bad, ({x}ᶜ : Set ℝ)) :=
      dense_biInter_of_isOpen (fun x _ => isClosed_singleton.isOpen_compl)
        hBad_count (fun x _ => dense_compl_singleton x)
    have hne_compl : (⋂ x ∈ Bad, ({x}ᶜ : Set ℝ)).Nonempty := hdense_compl.nonempty
    rcases hne_compl with ⟨t, ht_inter⟩
    have ht_not_bad : t ∉ Bad := by
      intro htB
      have := Set.mem_iInter₂.mp ht_inter t htB
      exact this rfl
    refine ⟨t, ?_⟩
    by_contra hnot
    exact ht_not_bad (hsub_bad hnot)

private lemma proof_question2
    {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M]
    {Φ : ℝ × M → M}
    (hsmooth : IsSmoothFlow d Φ)
    (hmin : IsMinimalFlow Φ)
    (hno_sec : ¬ HasClosedTransverseSection d Φ) :
    ∀ t : ℝ, t ≠ 0 → IsMinimalTimeMap Φ t := by
  intro t ht0
  by_contra hnot
  apply hno_sec
  rcases hsmooth with ⟨hΦ_mdiff, hΦ0, hΦadd⟩
  have hΦ_cont : Continuous Φ := hΦ_mdiff.continuous
  -- Obtain continuous eigenfunction `f : M → S¹ ⊂ ℂ`.
  rcases exists_eigenfunction_of_not_minimal hΦ_cont hΦ0 hΦadd hmin ht0 hnot with
    ⟨α, hα_pos, _, f, hf_cont, hf_norm, hf_equiv⟩
  set lam : ℝ := 2 * Real.pi / α
  have hlam_pos : 0 < lam := div_pos (by positivity) hα_pos
  -- Note `M` must be nonempty since `¬ IsMinimalTimeMap Φ t`.
  have hM_ne : Nonempty M := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hnot (fun x => isEmptyElim x)
  rcases hM_ne with ⟨x₀⟩
  -- Smooth approximation `h : C^∞(M, ℂ)` with `dist (h x) (f x) < 1 / 4`.
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  obtain ⟨h, hh_approx, _⟩ :=
    hf_cont.exists_contMDiff_approx I (⊤ : ℕ∞) continuous_const (fun _ => by norm_num : ∀ _ : M, (0 : ℝ) < 1 / 4)
  have hh_mdiff : ContMDiff I 𝓘(ℝ, ℂ) ∞ h := hh_approx |> fun _ => h.contMDiff
  have hh_cont : Continuous h := hh_mdiff.continuous
  -- Average `h` along the flow over `[0, α]`.
  let F : M → ℂ := fun x =>
    ((1 / α : ℝ) : ℂ) * ∫ s in (0 : ℝ)..α, Complex.exp (-(Complex.I * (lam : ℂ) * (s : ℂ))) * h (Φ (s, x))
  -- 1. Uniform distance bound `‖F x - f x‖ ≤ 1 / 4`.
  have hF_approx : ∀ x : M, ‖F x - f x‖ ≤ 1 / 4 := by
    intro x
    have hfx_eq : f x = ((1 / α : ℝ) : ℂ) * ∫ _s in (0 : ℝ)..α, f x := by
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
      push_cast; field_simp [hα_ne]
    have hintegrand_f : ∀ s : ℝ, Complex.exp (-(Complex.I * (lam : ℂ) * (s : ℂ))) * f (Φ (s, x)) = f x := by
      intro s
      rw [hf_equiv s x, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    have hcont1 : Continuous (fun s : ℝ => Complex.exp (-(Complex.I * (lam : ℂ) * (s : ℂ))) * h (Φ (s, x))) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).mul
        (hh_cont.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const)))
    have hdiff_eq : F x - f x = ((1 / α : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..α, Complex.exp (-(Complex.I * (lam : ℂ) * (s : ℂ))) * (h (Φ (s, x)) - f (Φ (s, x))) := by
      nth_rw 1 [hfx_eq]
      rw [← mul_sub, ← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 α) intervalIntegrable_const]
      congr 1
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      rw [mul_sub, hintegrand_f s]
    rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / α)]
    have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) α,
        ‖Complex.exp (-(Complex.I * (lam : ℂ) * (s : ℂ))) * (h (Φ (s, x)) - f (Φ (s, x)))‖ ≤ 1 / 4 := by
      intro s _
      rw [norm_mul]
      have hnorm_e : ‖Complex.exp (-(Complex.I * (lam : ℂ) * (s : ℂ)))‖ = 1 := by
        have hv : -(Complex.I * (lam : ℂ) * (s : ℂ)) = ((-(lam * s) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hv]
        exact Complex.norm_exp_ofReal_mul_I (-(lam * s))
      rw [hnorm_e, one_mul, ← dist_eq_norm]
      exact le_of_lt (hh_approx (Φ (s, x)))
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_zero, abs_of_pos hα_pos] at hint_le
    calc (1 / α) * ‖∫ s in (0 : ℝ)..α, _‖ ≤ (1 / α) * ((1 / 4) * α) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 1 / 4 := by field_simp [hα_pos.ne']
  have hF_norm_ge : ∀ x : M, 3 / 4 ≤ ‖F x‖ := fun x => by
    have htri := norm_sub_norm_le (f x) (F x)
    have hdist : ‖f x - F x‖ ≤ 1 / 4 := by rw [norm_sub_rev]; exact hF_approx x
    rw [hf_norm x] at htri
    linarith
  -- 2. Smoothness `ContMDiff I 𝓘(ℝ, ℂ) ∞ F`.
  have hF_mdiff : ContMDiff I 𝓘(ℝ, ℂ) ∞ F := by
    intro y₀
    rw [contMDiffAt_iff_source, show Set.range I = Set.univ from Set.range_id,
      contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
    let e := chartAt (EuclideanSpace ℝ (Fin d)) y₀
    have he_ext : extChartAt I y₀ = e.extend I := rfl
    have he_open : IsOpen e.target := e.open_target
    have hy₀_mem : e y₀ ∈ e.target := e.map_source (mem_chart_source _ y₀)
    -- `g(s, z) = exp(-I * lam * s) * h(Φ(s, e.symm z))` is `ContDiffOn ℝ ∞` on `Set.univ ×ˢ e.target`.
    let g : ℝ × EuclideanSpace ℝ (Fin d) → ℂ := fun p =>
      Complex.exp (-(Complex.I * (lam : ℂ) * (p.1 : ℂ))) * h (Φ (p.1, e.symm p.2))
    have hg_cd : ContDiffOn ℝ ∞ g (Set.univ ×ˢ e.target) := by
      have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
          Complex.exp (-(Complex.I * (lam : ℂ) * (p.1 : ℂ)))) (Set.univ ×ˢ e.target) := by
        have hlin : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
            -(Complex.I * (lam : ℂ) * (p.1 : ℂ))) :=
          ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).neg)
        exact (Complex.contDiff_exp.comp hlin).contDiffOn
      have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) => h (Φ (p.1, e.symm p.2)))
          (Set.univ ×ˢ e.target) := by
        rw [← contMDiffOn_iff_contDiffOn]
        have hpair : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (𝓘(ℝ, ℝ).prod I) ∞
            (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1, e.symm p.2)) (Set.univ ×ˢ e.target) := by
          refine ContMDiffOn.prodMk contDiff_fst.contMDiff.contMDiffOn ?_
          have hsymm : ContMDiffOn I I ∞ e.symm e.target :=
            contMDiffOn_chart_symm (H := EuclideanSpace ℝ (Fin d)) (I := I) (x := y₀)
          exact hsymm.comp contDiff_snd.contMDiff.contMDiffOn (fun p hp => hp.2)
        exact (hh_mdiff.comp hΦ_mdiff).comp_contMDiffOn hpair
      exact h1.mul h2
    have hint_cd : ContDiffOn ℝ ∞ (fun z => ∫ s in (0 : ℝ)..α, g (s, z)) e.target :=
      contDiffOn_intervalIntegral_infty hα_pos.le he_open hg_cd
    have hF_chart_cd : ContDiffOn ℝ ∞ (F ∘ (extChartAt I y₀).symm) e.target := by
      have heq : Set.EqOn (F ∘ (extChartAt I y₀).symm)
          (fun z => ((1 / α : ℝ) : ℂ) * ∫ s in (0 : ℝ)..α, g (s, z)) e.target := fun z _ => rfl
      exact (contDiffOn_const.mul hint_cd).congr heq
    exact hF_chart_cd.contDiffAt (he_open.mem_nhds hy₀_mem)
  have hF_cont : Continuous F := hF_mdiff.continuous
  have hφ_mdiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => (F x).im) :=
    (Complex.imCLM.contDiff.contMDiff).comp hF_mdiff
  -- 3. Flow derivative of `F` at `r = 0`.
  have hF_flow_deriv : ∀ p : M,
      HasDerivAt (fun r : ℝ => F (Φ (r, p)))
        (Complex.I * (lam : ℂ) * F p + ((1 / α : ℝ) : ℂ) * (h (Φ (α, p)) - h p)) 0 := by
    intro p
    let ψ : ℝ → ℂ := fun u => Complex.exp (-(Complex.I * (lam : ℂ) * (u : ℂ))) * h (Φ (u, p))
    have hψ_cont : Continuous ψ :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).mul
        (hh_cont.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const)))
    have hF_rew : ∀ r : ℝ, F (Φ (r, p)) =
        ((1 / α : ℝ) : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * (r : ℂ)) *
          ((∫ u in (0 : ℝ)..(r + α), ψ u) - (∫ u in (0 : ℝ)..r, ψ u)) := by
      intro r
      dsimp [F]
      have hsub : ∫ s in (0 : ℝ)..α, Complex.exp (-(Complex.I * (lam : ℂ) * (s : ℂ))) * h (Φ (s, Φ (r, p))) =
          Complex.exp (Complex.I * (lam : ℂ) * (r : ℂ)) * ∫ s in (0 : ℝ)..α, ψ (s + r) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun s _ => ?_)
        dsimp [ψ]
        rw [← hΦadd s r p, ← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hsub, intervalIntegral.integral_comp_add_right ψ r, zero_add, add_comm α r]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hψ_cont.intervalIntegrable 0 r) (hψ_cont.intervalIntegrable r (r + α))
      have hint_eq : ∫ u in r..(r + α), ψ u = (∫ u in (0 : ℝ)..(r + α), ψ u) - ∫ u in (0 : ℝ)..r, ψ u := by
        linear_combination hsplit
      rw [hint_eq]
      ring
    have hrew_fn : (fun r : ℝ => F (Φ (r, p))) = fun r : ℝ =>
        (((1 / α : ℝ) : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * (r : ℂ))) *
          ((∫ u in (0 : ℝ)..(r + α), ψ u) - (∫ u in (0 : ℝ)..r, ψ u)) := by
      ext r; exact hF_rew r
    rw [hrew_fn]
    have hd1 : HasDerivAt (fun r : ℝ => ((1 / α : ℝ) : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * (r : ℂ)))
        (((1 / α : ℝ) : ℂ) * (Complex.I * (lam : ℂ))) 0 := by
      have hexp : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (r : ℂ)))
          (Complex.exp (Complex.I * (lam : ℂ) * (0 : ℂ)) * (Complex.I * (lam : ℂ))) 0 := by
        have hlin : HasDerivAt (fun r : ℝ => Complex.I * (lam : ℂ) * (r : ℂ))
            (Complex.I * (lam : ℂ)) 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (Complex.I * (lam : ℂ))
        exact hlin.cexp
      have h0 := hexp.const_mul ((1 / α : ℝ) : ℂ)
      simpa using h0
    have hd_int1 : HasDerivAt (fun r : ℝ => ∫ u in (0 : ℝ)..(r + α), ψ u) (ψ α) 0 := by
      have hftc : HasDerivAt (fun w : ℝ => ∫ u in (0 : ℝ)..w, ψ u) (ψ (0 + α)) (0 + α) :=
        intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 (0 + α))
          (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 (0 + α))) hψ_cont.continuousAt
      have hadd : HasDerivAt (fun r : ℝ => r + α) 1 0 := (hasDerivAt_id 0).add_const α
      have hc := hftc.scomp 0 hadd
      simpa [Function.comp_def] using hc
    have hd_int2 : HasDerivAt (fun r : ℝ => ∫ u in (0 : ℝ)..r, ψ u) (ψ 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 0)
        (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 0)) hψ_cont.continuousAt
    have hd2 : HasDerivAt (fun r : ℝ => (∫ u in (0 : ℝ)..(r + α), ψ u) - (∫ u in (0 : ℝ)..r, ψ u))
        (ψ α - ψ 0) 0 := hd_int1.sub hd_int2
    have hprod := hd1.mul hd2
    have hψα : ψ α = h (Φ (α, p)) := by
      dsimp [ψ]
      have harg : -(Complex.I * (lam : ℂ) * (α : ℂ)) = ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [lam]
        have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
        push_cast; field_simp [hα_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    have hψ0 : ψ 0 = h p := by simp [ψ, hΦ0]
    have hval : (((1 / α : ℝ) : ℂ) * (Complex.I * (lam : ℂ))) *
        ((∫ u in (0 : ℝ)..((0 : ℝ) + α), ψ u) - ∫ u in (0 : ℝ)..(0 : ℝ), ψ u) +
        (((1 / α : ℝ) : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * ((0 : ℝ) : ℂ))) * (ψ α - ψ 0) =
        Complex.I * (lam : ℂ) * F p + ((1 / α : ℝ) : ℂ) * (h (Φ (α, p)) - h p) := by
      rw [zero_add, intervalIntegral.integral_same, sub_zero, hψα, hψ0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      dsimp [F, ψ]
      ring
    rwa [hval] at hprod
  -- 4. Construct the nonempty closed smooth transverse section `S = {x | 0 < (F x).re ∧ (F x).im = 0}`.
  let S : Set M := {x : M | 0 < (F x).re ∧ (F x).im = 0}
  have hS_closed : IsClosed S := by
    have hS_eq : S = {x : M | 0 ≤ (F x).re} ∩ {x : M | (F x).im = 0} := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · exact fun hx => ⟨hx.1.le, hx.2⟩
      · rintro ⟨hre, him⟩
        refine ⟨lt_of_le_of_ne hre (fun h0 => ?_), him⟩
        have hFx0 : F x = 0 := Complex.ext (h0.symm) him
        have hge := hF_norm_ge x
        rw [hFx0, norm_zero] at hge
        norm_num at hge
    rw [hS_eq]
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hF_cont)).inter
      (isClosed_eq (Complex.continuous_im.comp hF_cont) continuous_const)
  have hS_ne : S.Nonempty := by
    set θ₀ : ℝ := Complex.arg (f x₀)
    have hf_x0_eq : f x₀ = Complex.exp ((θ₀ : ℂ) * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I (f x₀)
      rw [hf_norm x₀, Complex.ofReal_one, one_mul] at h
      exact h.symm
    set r₁ : ℝ := (-Real.pi / 4 - θ₀) / lam
    set r₂ : ℝ := (Real.pi / 4 - θ₀) / lam
    have hr12 : r₁ ≤ r₂ := div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hlam_pos.le
    have hf_orbit : ∀ r : ℝ, f (Φ (r, x₀)) = Complex.exp (((lam * r + θ₀ : ℝ) : ℂ) * Complex.I) := by
      intro r
      rw [hf_equiv r x₀, hf_x0_eq, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hre_pos : ∀ r ∈ Set.Icc r₁ r₂, 0 < (F (Φ (r, x₀))).re := by
      intro r hr
      have h1 : -Real.pi / 4 ≤ lam * r + θ₀ := by
        have := (div_le_iff₀ hlam_pos).mp hr.1
        linarith
      have h2 : lam * r + θ₀ ≤ Real.pi / 4 := by
        have := (le_div_iff₀ hlam_pos).mp hr.2
        linarith
      have hcos : Real.cos (Real.pi / 4) ≤ Real.cos (lam * r + θ₀) := by
        have habs : |lam * r + θ₀| ≤ Real.pi / 4 := abs_le.mpr ⟨by linarith, h2⟩
        rw [← Real.cos_abs (lam * r + θ₀)]
        exact Real.antitoneOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
      have hcos_val : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
      have hfre : (f (Φ (r, x₀))).re = Real.cos (lam * r + θ₀) := by
        rw [hf_orbit r, Complex.exp_ofReal_mul_I_re]
      have hdiff_re : |(F (Φ (r, x₀))).re - (f (Φ (r, x₀))).re| ≤ 1 / 4 := by
        have h := Complex.abs_re_le_norm (F (Φ (r, x₀)) - f (Φ (r, x₀)))
        simpa using h.trans (hF_approx (Φ (r, x₀)))
      have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hle_diff := (abs_le.mp hdiff_re).1
      linarith
    have him_r1 : (F (Φ (r₁, x₀))).im ≤ 0 := by
      have harg : lam * r₁ + θ₀ = -Real.pi / 4 := by dsimp [r₁]; field_simp [hlam_pos.ne']; ring
      have hfim : (f (Φ (r₁, x₀))).im = -Real.sqrt 2 / 2 := by
        rw [hf_orbit r₁, harg, Complex.exp_ofReal_mul_I_im, neg_div, Real.sin_neg, Real.sin_pi_div_four]
        ring
      have hdiff_im : |(F (Φ (r₁, x₀))).im - (f (Φ (r₁, x₀))).im| ≤ 1 / 4 := by
        have h := Complex.abs_im_le_norm (F (Φ (r₁, x₀)) - f (Φ (r₁, x₀)))
        simpa using h.trans (hF_approx (Φ (r₁, x₀)))
      have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hle_diff := (abs_le.mp hdiff_im).2
      linarith
    have him_r2 : 0 ≤ (F (Φ (r₂, x₀))).im := by
      have harg : lam * r₂ + θ₀ = Real.pi / 4 := by dsimp [r₂]; field_simp [hlam_pos.ne']; ring
      have hfim : (f (Φ (r₂, x₀))).im = Real.sqrt 2 / 2 := by
        rw [hf_orbit r₂, harg, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]
      have hdiff_im : |(F (Φ (r₂, x₀))).im - (f (Φ (r₂, x₀))).im| ≤ 1 / 4 := by
        have h := Complex.abs_im_le_norm (F (Φ (r₂, x₀)) - f (Φ (r₂, x₀)))
        simpa using h.trans (hF_approx (Φ (r₂, x₀)))
      have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hle_diff := (abs_le.mp hdiff_im).1
      linarith
    have hcont_im : ContinuousOn (fun r : ℝ => (F (Φ (r, x₀))).im) (Set.Icc r₁ r₂) :=
      (Complex.continuous_im.comp (hF_cont.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const)))).continuousOn
    rcases intermediate_value_Icc hr12 hcont_im ⟨him_r1, him_r2⟩ with ⟨r, hr, hzero⟩
    exact ⟨Φ (r, x₀), hre_pos r hr, hzero⟩
  -- Assemble `HasClosedTransverseSection d Φ`.
  refine ⟨S, hS_ne, hS_closed, fun p hp => ?_⟩
  let U : Set M := {q : M | 0 < (F q).re}
  refine ⟨U, fun q => (F q).im, isOpen_lt continuous_const (Complex.continuous_re.comp hF_cont),
    hp.1, hφ_mdiff.contMDiffOn, fun q hq => ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩, ?_⟩
  -- Compute `deriv (fun r => (F (Φ (r, p))).im) 0 > 0`.
  have hd_im : HasDerivAt (fun r : ℝ => (F (Φ (r, p))).im)
      (Complex.I * (lam : ℂ) * F p + ((1 / α : ℝ) : ℂ) * (h (Φ (α, p)) - h p)).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hF_flow_deriv p)
  rw [hd_im.deriv]
  have hf_per : f (Φ (α, p)) = f p := by
    rw [hf_equiv α p]
    have harg : Complex.I * (lam : ℂ) * (α : ℂ) = ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [lam]
      have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
      push_cast; field_simp [hα_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hh_diff : ‖h (Φ (α, p)) - h p‖ < 1 / 2 := by
    have h1 := hh_approx (Φ (α, p))
    have h2 := hh_approx p
    rw [dist_eq_norm, hf_per] at h1
    rw [dist_eq_norm] at h2
    have htri := norm_sub_le (h (Φ (α, p)) - f p) (h p - f p)
    have hrew : (h (Φ (α, p)) - f p) - (h p - f p) = h (Φ (α, p)) - h p := by ring
    rw [hrew] at htri
    linarith
  have him_err : |(h (Φ (α, p)) - h p).im| < 1 / 2 :=
    lt_of_le_of_lt (Complex.abs_im_le_norm _) hh_diff
  have hFp_re_ge : 3 / 4 ≤ (F p).re := by
    have hnorm := hF_norm_ge p
    have hFp_eq : ‖F p‖ = (F p).re := by
      have h1 : F p = ((F p).re : ℂ) := Complex.ext (by simp) (by simpa using hp.2)
      calc ‖F p‖ = ‖((F p).re : ℂ)‖ := congr_arg norm h1
        _ = (F p).re := by rw [Complex.norm_real, Real.norm_of_nonneg hp.1.le]
    linarith
  have him_val : (Complex.I * (lam : ℂ) * F p + ((1 / α : ℝ) : ℂ) * (h (Φ (α, p)) - h p)).im =
      lam * (F p).re + (1 / α) * (h (Φ (α, p)) - h p).im := by
    simp [Complex.add_im, Complex.mul_im, Complex.mul_re, hp.2]
  rw [him_val]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hterm1 : (3 * Real.pi) / (2 * α) ≤ lam * (F p).re := by
    have h1 : lam * (3 / 4) ≤ lam * (F p).re := mul_le_mul_of_nonneg_left hFp_re_ge hlam_pos.le
    have h2 : lam * (3 / 4) = (3 * Real.pi) / (2 * α) := by dsimp [lam]; ring
    linarith
  have hterm2 : -(1 / (2 * α)) < (1 / α) * (h (Φ (α, p)) - h p).im := by
    have h1 : -(1 / 2 : ℝ) < (h (Φ (α, p)) - h p).im := (abs_lt.mp him_err).1
    have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 1 / α)
    have h3 : 1 / α * -(1 / 2) = -(1 / (2 * α)) := by ring
    linarith
  have hpos : 0 < (3 * Real.pi) / (2 * α) - 1 / (2 * α) := by
    rw [← sub_div]
    exact div_pos (by linarith) (by positivity)
  linarith

private lemma proof_main :
    ∀ {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M]
      (Φ : ℝ × M → M),
      IsSmoothFlow d Φ →
      IsMinimalFlow Φ →
      (∃ t : ℝ, IsMinimalTimeMap Φ t) ∧
      (¬ HasClosedTransverseSection d Φ → ∀ t : ℝ, t ≠ 0 → IsMinimalTimeMap Φ t) := by
  intro d M _ _ _ _ _ Φ hsmooth hmin
  exact ⟨proof_question1 (d := d) hsmooth.1.continuous hsmooth.2.1 hsmooth.2.2 hmin,
    fun hno => proof_question2 hsmooth hmin hno⟩

end OMA.P_mo_87448

theorem OMA.solution : type_of% @OMA.S_mo_87448.main :=
  OMA.P_mo_87448.proof_main
