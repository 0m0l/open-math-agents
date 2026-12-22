import OMAStatements.S_mo_332262
import Mathlib

open Set Filter Topology
open scoped BigOperators

namespace OMA.S_mo_332262

/-- A pairwise incompatible family of finite partial assignments of countably many
possible values per coordinate is countable. -/
private theorem countable_of_conflicting_assignments {I J A : Type*} [Countable A]
    (S : Set I) (D : I → Finset J) (a : I → J → A)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∃ k ∈ D i, k ∈ D j ∧ a i k ≠ a j k) : S.Countable := by
  classical
  have bounded (n : ℕ) (T : Set I) (E : I → Finset J)
      (hcard : ∀ i ∈ T, (E i).card ≤ n)
      (hconf : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        ∃ k ∈ E i, k ∈ E j ∧ a i k ≠ a j k) : T.Countable := by
    induction n generalizing T E with
    | zero =>
      apply Set.Subsingleton.countable
      intro i hi j hj
      by_contra hij
      obtain ⟨k, hk, _, _⟩ := hconf i hi j hj hij
      have hpos := Finset.card_pos.mpr ⟨k, hk⟩
      exact Nat.not_lt_zero _ (hpos.trans_le (hcard i hi))
    | succ n ih =>
      by_cases hT : T.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hT
        -- Every other assignment conflicts with i₀ on one of its finitely many coordinates.
        let group (k : J) (v : A) := {i ∈ T | k ∈ E i ∧ a i k = v}
        have hgroup (k : J) (v : A) : (group k v).Countable := by
          apply ih (group k v) (fun i => (E i).erase k)
          · intro i hi
            exact Nat.le_of_lt_succ
              ((Finset.card_erase_lt_of_mem hi.2.1).trans_le (hcard i hi.1))
          · intro i hi j hj hij
            obtain ⟨l, hli, hlj, hne⟩ := hconf i hi.1 j hj.1 hij
            have hlk : l ≠ k := by
              rintro rfl
              exact hne (hi.2.2.trans hj.2.2.symm)
            exact ⟨l, Finset.mem_erase.mpr ⟨hlk, hli⟩,
              Finset.mem_erase.mpr ⟨hlk, hlj⟩, hne⟩
        refine ((countable_singleton i₀).union
          (countable_iUnion fun k : E i₀ => countable_iUnion (hgroup k))).mono ?_
        intro i hi
        by_cases hii : i = i₀
        · exact Or.inl (mem_singleton_iff.mpr hii)
        · obtain ⟨k, hk, hki, _⟩ := hconf i₀ hi₀ i hi (Ne.symm hii)
          exact Or.inr (mem_iUnion.mpr ⟨⟨k, hk⟩, mem_iUnion.mpr ⟨a i k, hi, hki, rfl⟩⟩)
      · rw [not_nonempty_iff_eq_empty.mp hT]
        exact countable_empty
  let T (n : ℕ) := {i ∈ S | (D i).card ≤ n}
  have hT (n : ℕ) : (T n).Countable :=
    bounded n (T n) D (fun _ hi => hi.2) (fun i hi j hj => h i hi.1 j hj.1)
  exact (countable_iUnion hT).mono fun i hi =>
    mem_iUnion.mpr ⟨(D i).card, show i ∈ T (D i).card from ⟨hi, le_rfl⟩⟩

/-- On a compact set, a continuous injection into a metric space induces the original topology. -/
private theorem compact_oscillation {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    {e : X → M} (he : Continuous e) (hei : Function.Injective e)
    {K : Set X} (hK : IsCompact K) (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist (e x) (e y) < δ → dist (f x) (f y) < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace (e '' K) := isCompact_iff_compactSpace.mp (hK.image he)
  let equiv := Equiv.Set.image e K hei
  have hc : Continuous equiv :=
    (he.comp continuous_subtype_val).codRestrict fun x => mem_image_of_mem e x.property
  have hcont : Continuous fun y : e '' K => f (equiv.symm y : X) :=
    f.continuous.comp (continuous_subtype_val.comp hc.continuous_symm_of_equiv_compact_to_t2)
  obtain ⟨δ, hδ, hdist⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hcont) ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  simpa only [Equiv.symm_apply_apply] using
    (hdist (a := equiv ⟨x, hx⟩) (b := equiv ⟨y, hy⟩) hxy)

private noncomputable def weightedSum {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (e : C(X, M)) (p : PartitionOfUnity M M univ) (a : M → ℚ) : C(X, ℝ) :=
  ⟨fun x => ∑ᶠ i, p i (e x) • (a i : ℝ),
    (p.continuous_finsum_smul (g := fun i _ => (a i : ℝ))
      (fun _ _ _ => continuousAt_const)).comp e.continuous⟩

/-- Each nonempty open set contains all weighted sums at some fixed scale whose rational
coefficients agree with a prescribed assignment on finitely many indices. -/
private theorem exists_coefficient_constraints {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    (e : C(X, M)) (hei : Function.Injective e)
    (p : ℕ → PartitionOfUnity M M univ)
    (hp : ∀ n, (p n).IsSubordinate (fun i => Metric.ball i (1 / ((n : ℝ) + 1))))
    {U : Set C(X, ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (n : ℕ) (D : Finset M) (a : M → ℚ), ∀ b : M → ℚ,
      (∀ i ∈ D, b i = a i) → weightedSum e (p n) b ∈ U := by
  classical
  obtain ⟨f, hf⟩ := hne
  let basis := nhds_basis_uniformity
    (Metric.uniformity_basis_dist (α := ℝ)).compactConvergenceUniformity (x := f)
  obtain ⟨⟨K, ε⟩, ⟨hK, hε⟩, hsub⟩ := basis.mem_iff.mp (hU.mem_nhds hf)
  obtain ⟨δ, hδ, hosc⟩ :=
    compact_oscillation e.continuous hei hK f (show 0 < ε / 2 by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / 2 by positivity)
  let r : ℝ := 1 / ((n : ℝ) + 1)
  change r < δ / 2 at hn
  have hcoeff (i : M) : ∃ q : ℚ, ∀ x ∈ K, e x ∈ Metric.ball i r →
      dist (q : ℝ) (f x) < ε := by
    by_cases hit : ∃ y ∈ K, e y ∈ Metric.ball i r
    · obtain ⟨y, hy, hyi⟩ := hit
      obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast
        (f y) (ε / 2) (by positivity)
      refine ⟨q, fun x hx hxi => ?_⟩
      have hxy : dist (e y) (e x) < δ := by
        have h₁ := Metric.mem_ball.mp hyi
        have h₂ := Metric.mem_ball.mp hxi
        have ht := dist_triangle (e y) i (e x)
        rw [dist_comm i (e x)] at ht
        linarith
      have hosc' := hosc y hy x hx hxy
      have ht := dist_triangle (q : ℝ) (f y) (f x)
      rw [dist_comm (q : ℝ) (f y)] at ht
      linarith
    · exact ⟨0, fun x hx hxi => (hit ⟨x, hx, hxi⟩).elim⟩
  choose a ha using hcoeff
  let finiteD := (p n).locallyFinite.finite_nonempty_inter_compact (hK.image e.continuous)
  refine ⟨n, finiteD.toFinset, a, fun b hb => hsub ?_⟩
  intro x hx
  change dist (weightedSum e (p n) b x) (f x) < ε
  change (∑ᶠ i, p n i (e x) • (b i : ℝ)) ∈ Metric.ball (f x) ε
  refine (convex_ball (f x) ε).finsum_mem (fun i => (p n).nonneg i (e x))
    ((p n).sum_eq_one (mem_univ (e x))) ?_
  intro i hi
  have hs : e x ∈ Function.support (p n i) := hi
  have hiD : i ∈ finiteD.toFinset :=
    finiteD.mem_toFinset.mpr ⟨e x, hs, mem_image_of_mem e hx⟩
  rw [hb i hiD]
  exact Metric.mem_ball.mpr (ha i x hx (hp n i (subset_closure hs)))

end OMA.S_mo_332262

open OMA.S_mo_332262 in
theorem OMA.solution : type_of% @OMA.S_mo_332262.main := by
  classical
  intro X _ hX 𝒰 h𝒰 hdisj
  obtain ⟨M, _, f, hfc, hfi⟩ := hX
  let e : C(X, M) := ⟨f, hfc⟩
  have hpart (n : ℕ) : ∃ p : PartitionOfUnity M M univ,
      p.IsSubordinate (fun i => Metric.ball i (1 / ((n : ℝ) + 1))) := by
    apply PartitionOfUnity.exists_isSubordinate isClosed_univ _ (fun _ => Metric.isOpen_ball)
    intro x _
    exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩
  choose p hp using hpart
  have hconstraints (U : 𝒰) := exists_coefficient_constraints e hfi p hp
    (h𝒰 U U.property).1 (h𝒰 U U.property).2
  choose n D a ha using hconstraints
  let S (m : ℕ) : Set 𝒰 := {U | n U = m}
  have hS (m : ℕ) : (S m).Countable := by
    apply countable_of_conflicting_assignments (S m) D a
    intro U hU V hV hne
    by_contra! h
    let b (i : M) := if i ∈ D U then a U i else a V i
    have hu : weightedSum e (p (n U)) b ∈ (U : Set C(X, ℝ)) :=
      ha U b (fun i hi => if_pos hi)
    have hv : weightedSum e (p (n V)) b ∈ (V : Set C(X, ℝ)) := by
      apply ha V b
      intro i hi
      by_cases hiU : i ∈ D U
      · exact (if_pos hiU).trans (h i hiU hi)
      · exact if_neg hiU
    have heq : n U = n V := hU.trans hV.symm
    rw [← heq] at hv
    exact (Set.disjoint_left.mp (hdisj U.property V.property (Subtype.val_injective.ne hne))) hu hv
  exact Countable.to_set (countable_univ_iff.mp
    ((countable_iUnion hS).mono fun U _ => mem_iUnion.mpr ⟨n U, rfl⟩))
