import OMAStatements.S_mo_409299
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.UniformConvergence
open Bool renaming and_eq_true → 𝓑,or_eq_true → 𝓙,or_comm → 𝔷
open Complex renaming exp → 𝒩,continuous_ofReal → 𝒲,norm_real → 𝒶,norm_exp_ofReal_mul_I → 𝓆,continuous_exp → 𝓌,isCoveringMap_exp → 𝓐,exp_eq_exp_iff_exists_int → 𝓲,exp_two_pi_mul_I → 𝓽,ofReal_zero → 𝔄,ofReal_one → 𝔇,mul_im → 𝔐,ofReal_re → 𝔚,ofReal_im → 𝔛,ofReal_exp → 𝔜,exp_ne_zero → 𝔞,exp_add → 𝔟,continuous_im → 𝔡
open Filter renaming mem_of_superset → 𝓪,inter_mem → 𝔎,eventually_atTop → 𝔱
open Finset renaming mem_univ → 𝒜,sum_insert → 𝒪,sum_le_sum_of_subset_of_nonneg → 𝒯,mem_filter → 𝒱,sum_singleton → 𝒳,univ → 𝒵,subset_univ → 𝒷,card_insert_of_notMem → 𝒻,single_le_sum → 𝒾,mem_singleton → 𝒿,mem_insert → 𝓀,sum_add_distrib → 𝓇,mul_sum → 𝓍,sum_eq_single → 𝓎,sum_ite_eq' → 𝓓,sum_subset → 𝓦,card_singleton → 𝓭,sum_mul → 𝓯,sum_le_sum → 𝓳,sum_eq_add → 𝓴,sum_congr → 𝓵,eq_of_subset_of_card_le → 𝓶,inf'_le → 𝓹,mem_singleton_self → 𝓼,mem_cons_of_mem → 𝓾,sum_erase_add → 𝔁,mem_cons_self → 𝔂,card_eq_three → 𝔃,sum_lt_sum → 𝔊,le_sup' → 𝔑,sup'_le_iff → 𝔣,sup'_cons → 𝔤,sum_pos' → 𝔥,sum_nonneg → 𝔦,sum_eq_zero → 𝔧,not_subset → 𝔨,not_nonempty_iff_eq_empty → 𝔩,mem_insert_self → 𝔪,mem_insert_of_mem → 𝔫,mem_erase → 𝔬,lt_inf'_iff → 𝔭,insert_nonempty → 𝔮,inf'_cons → 𝔯,exists_mem_eq_inf' → 𝔰
open Finset.Nonempty renaming cons_induction → 𝓮
open Function renaming Surjective → 𝓏,Injective → 𝓰,surjective_id → 𝔙
open Int renaming floor_nonneg → 𝒥,toNat_of_nonneg → 𝒬,lt_floor_add_one → 𝒴,floor_le → 𝓈,toNat → 𝓊,fract → 𝓋,floor_lt → 𝓒,floor_eq_iff → 𝓫,cast_natCast → 𝓸,cast_zero → 𝔗
open List renaming mem_finRange → 𝒹,finRange → 𝓁,all_eq_true → 𝓃,mem_toFinset → 𝓗,any_eq_true → 𝓩,mem_map → 𝓬,not_mem_nil → 𝔴,mem_flatMap → 𝔵,mem_cons → 𝔶
open Nat renaming mod_eq_of_lt → 𝒞,mod_lt → 𝒢,mod_self → 𝒽,lt_of_lt_of_le → 𝓅,add_mod → 𝓉,sub_add_cancel → 𝓔,add_le_add_right → 𝓘,add_sub_cancel' → 𝓚,cast_sub → 𝓛,cast_one → 𝓜,unpair → 𝓢,pos_of_ne_zero → 𝓣,mod_eq_sub_mod → 𝓥,mod_mod → 𝓧,pair → 𝓱,add_mod_left → 𝓷,div_add_mod → 𝓻,cast_zero → 𝓿,floor → 𝔀,zero_add → 𝔅,lt_floor_add_one → 𝔉,mul_le_mul_left → 𝔍,unpair_pair → 𝔔,add_assoc → 𝔖,floor_le → 𝔘
open Real renaming norm_eq_abs → 𝒸,dist_eq → 𝓖,log → 𝔈,exp_log → 𝔳
open Set renaming univ → 𝒰,disjoint_left → 𝓂,range → 𝓠,not_nonempty_iff_eq_empty → 𝓺,disjoint_right → 𝔏,OrdConnected → 𝔒


-- Problem: Does absolute retract imply convex structure?
-- Upstream: formal-conjectures statements/mo-409299.lean:0 (declaration OMA.S_mo_409299.main)
-- Credit: @TeranUpchurch (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_409299

open Set Topology Filter unitInterval
open OMA.S_mo_409299

universe u

/-! ### Phase A: From VanDeVelConvexity to near-identity non-surjective self-maps -/

section VanDeVelSelection

variable {X : Type u} [MetricSpace X] [CompactSpace X]

private lemma hull_mem (V : VanDeVelConvexity X) (A : Set X) :
    hull V.convexSets A ∈ V.convexSets :=
  V.sInter_mem _ (fun _ hB => hB.1)

private lemma subset_hull (V : VanDeVelConvexity X) (A : Set X) :
    A ⊆ hull V.convexSets A :=
  Set.subset_sInter (fun _ hB => hB.2)

private lemma hull_mono (V : VanDeVelConvexity X) {A B : Set X} (h : A ⊆ B) :
    hull V.convexSets A ⊆ hull V.convexSets B :=
  Set.sInter_subset_sInter (fun _ hC => ⟨hC.1, h.trans hC.2⟩)

private lemma hull_eq_self (V : VanDeVelConvexity X) {A : Set X} (hA : A ∈ V.convexSets) :
    hull V.convexSets A = A :=
  le_antisymm (Set.sInter_subset_of_mem ⟨hA, Subset.rfl⟩) (subset_hull V A)

private lemma closure_subset_thickening (A : Set X) {δ : ℝ} (hδ : 0 < δ) :
    closure A ⊆ Metric.thickening δ A := by
  intro x hx
  rw [Metric.mem_thickening_iff]
  exact Metric.mem_closure_iff.mp hx δ hδ

private lemma closure_thickening_subset (A : Set X) {ε : ℝ} (hε : 0 < ε) :
    closure (Metric.thickening (ε / 2) A) ⊆ Metric.thickening ε A := by
  intro x hx
  rw [Metric.mem_thickening_iff]
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  rw [Metric.mem_thickening_iff] at hy
  obtain ⟨a, ha, hya⟩ := hy
  exact ⟨a, ha, lt_of_le_of_lt (dist_triangle x y a) (by linarith)⟩

private lemma closure_mem (V : VanDeVelConvexity X) {A : Set X} (hA : A ∈ V.convexSets) :
    closure A ∈ V.convexSets := by
  have hsub : hull V.convexSets (closure A) ⊆ closure A := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hcomp⟩ := V.compatible ε hε
    have hx' : x ∈ Metric.thickening ε A :=
      hcomp A hA (hull_mono V (closure_subset_thickening A hδ) hx)
    rwa [Metric.mem_thickening_iff] at hx'
  have heq : hull V.convexSets (closure A) = closure A :=
    le_antisymm hsub (subset_hull V (closure A))
  rw [← heq]
  exact hull_mem V (closure A)

private def chull (V : VanDeVelConvexity X) (A : Set X) : Set X :=
  closure (hull V.convexSets A)

private lemma isClosed_chull (V : VanDeVelConvexity X) (A : Set X) :
    IsClosed (chull V A) := isClosed_closure

private lemma chull_mem (V : VanDeVelConvexity X) (A : Set X) :
    chull V A ∈ V.convexSets := closure_mem V (hull_mem V A)

private lemma subset_chull (V : VanDeVelConvexity X) (A : Set X) :
    A ⊆ chull V A := (subset_hull V A).trans subset_closure

private lemma chull_mono (V : VanDeVelConvexity X) {A B : Set X} (h : A ⊆ B) :
    chull V A ⊆ chull V B := closure_mono (hull_mono V h)

private lemma chull_eq_self (V : VanDeVelConvexity X) {A : Set X}
    (hAc : IsClosed A) (hA : A ∈ V.convexSets) : chull V A = A := by
  rw [chull, hull_eq_self V hA, hAc.closure_eq]

private lemma chull_thickening (V : VanDeVelConvexity X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A ∈ V.convexSets,
      chull V (Metric.thickening δ A) ⊆ Metric.thickening ε A := by
  obtain ⟨δ, hδ, hcomp⟩ := V.compatible (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun A hA => ?_⟩
  exact (closure_mono (hcomp A hA)).trans (closure_thickening_subset A hε)

private lemma exists_thickening_disjoint_of_isClosed {A B : Set X}
    (hAc : IsClosed A) (hBc : IsClosed B) (hAB : Disjoint A B) :
    ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.thickening r A) (Metric.thickening r B) := by
  by_cases hAne : A.Nonempty
  · by_cases hBne : B.Nonempty
    · have hA_comp : IsCompact A := hAc.isCompact
      have hB_comp : IsCompact B := hBc.isCompact
      have hpos : ∀ a ∈ A, 0 < Metric.infDist a B := by
        intro a ha
        have hna : a ∉ B := 𝓂.mp                 hAB ha
        exact (hBc.notMem_iff_infDist_pos hBne).mp hna
      have hcont : Continuous (fun a : X => Metric.infDist a B) := Metric.continuous_infDist_pt B
      obtain ⟨a₀, ha₀, hmin⟩ := hA_comp.exists_isMinOn hAne hcont.continuousOn
      set d := Metric.infDist a₀ B
      have hd : 0 < d := hpos a₀ ha₀
      refine ⟨d / 2, half_pos hd, 𝓂.mpr                 ?_⟩
      intro x hxA hxB
      rw [Metric.mem_thickening_iff] at hxA hxB
      obtain ⟨a, ha, hxa⟩ := hxA
      obtain ⟨b, hb, hxb⟩ := hxB
      have hab : dist a b < d := by
        calc dist a b ≤ dist a x + dist x b := dist_triangle a x b
        _ = dist x a + dist x b := by rw [dist_comm]
        _ < d / 2 + d / 2 := add_lt_add hxa hxb
        _ = d := add_halves d
      have hle : d ≤ Metric.infDist a B := hmin ha
      have hle2 : Metric.infDist a B ≤ dist a b := Metric.infDist_le_dist_of_mem hb
      linarith
    · rw [𝓺                            ] at hBne
      refine ⟨1, zero_lt_one, ?_⟩
      simp [hBne]
  · rw [𝓺                            ] at hAne
    refine ⟨1, zero_lt_one, ?_⟩
    simp [hAne]

private lemma separate_closed (V : VanDeVelConvexity X) {A B : Set X}
    (hAc : IsClosed A) (hA : A ∈ V.convexSets)
    (hBc : IsClosed B) (hB : B ∈ V.convexSets) (hAB : Disjoint A B) :
    ∃ P R : Set X, IsClosed P ∧ P ∈ V.convexSets ∧ IsClosed R ∧ R ∈ V.convexSets ∧
      P ∪ R = 𝒰        ∧ Disjoint A R ∧ Disjoint P B := by
  obtain ⟨r, hr, hdisj⟩ := exists_thickening_disjoint_of_isClosed hAc hBc hAB
  obtain ⟨δ, hδ, hcomp⟩ := V.compatible r hr
  have hA' : hull V.convexSets (Metric.thickening δ A) ⊆ Metric.thickening r A := hcomp A hA
  have hB' : hull V.convexSets (Metric.thickening δ B) ⊆ Metric.thickening r B := hcomp B hB
  have hdisj' : Disjoint (hull V.convexSets (Metric.thickening δ A))
      (hull V.convexSets (Metric.thickening δ B)) := hdisj.mono hA' hB'
  obtain ⟨Q, hQ, hQc, hAQ, hBQc⟩ :=
    V.separate _ (hull_mem V _) _ (hull_mem V _) hdisj'
  refine ⟨closure Q, closure Qᶜ, isClosed_closure, closure_mem V hQ,
    isClosed_closure, closure_mem V hQc, ?_, ?_, ?_⟩
  · rw [← closure_union, Set.union_compl_self, closure_univ]
  · refine 𝓂.mpr                 fun a ha haR => ?_
    obtain ⟨q, hq, haq⟩ := Metric.mem_closure_iff.mp haR δ hδ
    have hqQ : q ∈ Q := hAQ (subset_hull V _ (Metric.mem_thickening_iff.mpr ⟨a, ha, by rwa [dist_comm]⟩))
    exact hq hqQ
  · refine 𝓂.mpr                 fun b hbP hb => ?_
    obtain ⟨q, hq, hbq⟩ := Metric.mem_closure_iff.mp hbP δ hδ
    have hqQc : q ∈ Qᶜ := hBQc (subset_hull V _ (Metric.mem_thickening_iff.mpr ⟨b, hb, by rwa [dist_comm]⟩))
    exact hqQc hq

private structure DyadicLevel (V : VanDeVelConvexity X) (n : ℕ) where
  P : ℕ → Set X
  R : ℕ → Set X
  P_closed : ∀ k, IsClosed (P k)
  P_conv : ∀ k, P k ∈ V.convexSets
  R_closed : ∀ k, IsClosed (R k)
  R_conv : ∀ k, R k ∈ V.convexSets
  cover : ∀ k, P k ∪ R k = 𝒰       
  disj : ∀ j k, j < k → k ≤ 2 ^ n → Disjoint (P j) (R k)

private lemma DyadicLevel.P_mono {V : VanDeVelConvexity X} {n : ℕ} (L : DyadicLevel V n)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ 2 ^ n) : L.P j ⊆ L.P k := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact Subset.rfl
  · intro x hx
    have hnotR : x ∉ L.R k := 𝓂.mp                 (L.disj j k hlt hk) hx
    have hmem : x ∈ L.P k ∪ L.R k := by rw [L.cover k]; trivial
    exact hmem.resolve_right hnotR

private lemma DyadicLevel.R_anti {V : VanDeVelConvexity X} {n : ℕ} (L : DyadicLevel V n)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ 2 ^ n) : L.R k ⊆ L.R j := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact Subset.rfl
  · intro x hx
    have hnotP : x ∉ L.P j := 𝔏.mp                  (L.disj j k hlt hk) hx
    have hmem : x ∈ L.P j ∪ L.R j := by rw [L.cover j]; trivial
    exact hmem.resolve_left hnotP

private noncomputable def dyadicNext (V : VanDeVelConvexity X) {n : ℕ} (L : DyadicLevel V n) :
    DyadicLevel V (n + 1) := by
  classical
  have hmid : ∀ j : ℕ, j < 2 ^ n →
      ∃ P' R' : Set X, IsClosed P' ∧ P' ∈ V.convexSets ∧ IsClosed R' ∧ R' ∈ V.convexSets ∧
        P' ∪ R' = 𝒰        ∧ Disjoint (L.P j) R' ∧ Disjoint P' (L.R (j + 1)) := by
    intro j hj
    exact separate_closed V (L.P_closed j) (L.P_conv j) (L.R_closed (j + 1)) (L.R_conv (j + 1))
      (L.disj j (j + 1) (Nat.lt_succ_self j) hj)
  let midP : ℕ → Set X := fun j =>
    if hj : j < 2 ^ n then (hmid j hj).choose else 𝒰       
  let midR : ℕ → Set X := fun j =>
    if hj : j < 2 ^ n then (hmid j hj).choose_spec.choose else ∅
  have hmid_spec : ∀ j (hj : j < 2 ^ n),
      IsClosed (midP j) ∧ midP j ∈ V.convexSets ∧ IsClosed (midR j) ∧ midR j ∈ V.convexSets ∧
      midP j ∪ midR j = 𝒰        ∧ Disjoint (L.P j) (midR j) ∧ Disjoint (midP j) (L.R (j + 1)) := by
    intro j hj
    dsimp only [midP, midR]
    rw [dif_pos hj, dif_pos hj]
    exact (hmid j hj).choose_spec.choose_spec
  let P' : ℕ → Set X := fun k => if k % 2 = 0 then L.P (k / 2) else midP (k / 2)
  let R' : ℕ → Set X := fun k => if k % 2 = 0 then L.R (k / 2) else midR (k / 2)
  refine ⟨P', R', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; dsimp only [P']; split_ifs with h
    · exact L.P_closed _
    · by_cases hj : k / 2 < 2 ^ n
      · exact (hmid_spec _ hj).1
      · simp [midP, hj]
  · intro k; dsimp only [P']; split_ifs with h
    · exact L.P_conv _
    · by_cases hj : k / 2 < 2 ^ n
      · exact (hmid_spec _ hj).2.1
      · simp [midP, hj, V.univ_mem]
  · intro k; dsimp only [R']; split_ifs with h
    · exact L.R_closed _
    · by_cases hj : k / 2 < 2 ^ n
      · exact (hmid_spec _ hj).2.2.1
      · simp [midR, hj]
  · intro k; dsimp only [R']; split_ifs with h
    · exact L.R_conv _
    · by_cases hj : k / 2 < 2 ^ n
      · exact (hmid_spec _ hj).2.2.2.1
      · simp [midR, hj, V.empty_mem]
  · intro k; dsimp only [P', R']; split_ifs with h
    · exact L.cover _
    · by_cases hj : k / 2 < 2 ^ n
      · exact (hmid_spec _ hj).2.2.2.2.1
      · simp [midP, midR, hj]
  · intro j k hjk hk
    have hk2 : k ≤ 2 * 2 ^ n := by simpa [pow_succ'] using hk
    dsimp only [P', R']
    split_ifs with hj_even hk_even
    · exact L.disj (j / 2) (k / 2) (by omega) (by omega)
    · have hklt : k / 2 < 2 ^ n := by omega
      have hdis := (hmid_spec (k / 2) hklt).2.2.2.2.2.1
      have hsub : L.P (j / 2) ⊆ L.P (k / 2) := L.P_mono (by omega) (by omega)
      exact hdis.mono_left hsub
    · have hjlt : j / 2 < 2 ^ n := by omega
      have hdis := (hmid_spec (j / 2) hjlt).2.2.2.2.2.2
      have hsub : L.R (k / 2) ⊆ L.R (j / 2 + 1) := L.R_anti (by omega) (by omega)
      exact hdis.mono_right hsub
    · have hjlt : j / 2 < 2 ^ n := by omega
      have hklt : k / 2 < 2 ^ n := by omega
      have hsubP : midP (j / 2) ⊆ L.P (j / 2 + 1) := by
        intro x hx
        have hnotR : x ∉ L.R (j / 2 + 1) :=
          𝓂.mp                 (hmid_spec (j / 2) hjlt).2.2.2.2.2.2 hx
        have hmem : x ∈ L.P (j / 2 + 1) ∪ L.R (j / 2 + 1) := by rw [L.cover]; trivial
        exact hmem.resolve_right hnotR
      have hsubP2 : L.P (j / 2 + 1) ⊆ L.P (k / 2) := L.P_mono (by omega) (by omega)
      exact (hmid_spec (k / 2) hklt).2.2.2.2.2.1.mono_left (hsubP.trans hsubP2)

private noncomputable def dyadicTower (V : VanDeVelConvexity X) {A B : Set X}
    (hAc : IsClosed A) (hA : A ∈ V.convexSets)
    (hBc : IsClosed B) (hB : B ∈ V.convexSets) (hAB : Disjoint A B) :
    ∀ n : ℕ, DyadicLevel V n
  | 0 =>
    { P := fun k => if k = 0 then A else 𝒰       
      R := fun k => if k = 0 then 𝒰        else B
      P_closed := fun k => by split_ifs <;> [exact hAc; exact isClosed_univ]
      P_conv := fun k => by split_ifs <;> [exact hA; exact V.univ_mem]
      R_closed := fun k => by split_ifs <;> [exact isClosed_univ; exact hBc]
      R_conv := fun k => by split_ifs <;> [exact V.univ_mem; exact hB]
      cover := fun k => by split_ifs <;> [exact Set.union_univ _; exact Set.univ_union _]
      disj := fun j k hjk hk => by
        have hj0 : j = 0 := by omega
        have hk1 : k = 1 := by omega
        subst hj0; subst hk1; simpa using hAB }
  | n + 1 => dyadicNext V (dyadicTower V hAc hA hBc hB hAB n)

private lemma dyadicTower_even (V : VanDeVelConvexity X) {A B : Set X}
    (hAc : IsClosed A) (hA : A ∈ V.convexSets)
    (hBc : IsClosed B) (hB : B ∈ V.convexSets) (hAB : Disjoint A B) (n k : ℕ) :
    (dyadicTower V hAc hA hBc hB hAB (n + 1)).P (2 * k) =
      (dyadicTower V hAc hA hBc hB hAB n).P k ∧
    (dyadicTower V hAc hA hBc hB hAB (n + 1)).R (2 * k) =
      (dyadicTower V hAc hA hBc hB hAB n).R k := by
  simp [dyadicTower, dyadicNext]

private lemma dyadicTower_scale (V : VanDeVelConvexity X) {A B : Set X}
    (hAc : IsClosed A) (hA : A ∈ V.convexSets)
    (hBc : IsClosed B) (hB : B ∈ V.convexSets) (hAB : Disjoint A B) (n m k : ℕ) :
    (dyadicTower V hAc hA hBc hB hAB (n + m)).P (2 ^ m * k) =
      (dyadicTower V hAc hA hBc hB hAB n).P k ∧
    (dyadicTower V hAc hA hBc hB hAB (n + m)).R (2 ^ m * k) =
      (dyadicTower V hAc hA hBc hB hAB n).R k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := dyadicTower_even V hAc hA hBc hB hAB (n + m) (2 ^ m * k)
    have hmul : 2 ^ (m + 1) * k = 2 * (2 ^ m * k) := by ring
    rw [← 𝔖            , hmul]
    exact ⟨h1.1.trans ih.1, h1.2.trans ih.2⟩

private lemma convex_urysohn (V : VanDeVelConvexity X) {A B : Set X}
    (hAc : IsClosed A) (hA : A ∈ V.convexSets)
    (hBc : IsClosed B) (hB : B ∈ V.convexSets) (hAB : Disjoint A B) :
    ∃ u : X → ℝ, Continuous u ∧
      (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
      (∀ x ∈ A, u x = 0) ∧
      (∀ x ∈ B, u x = 1) ∧
      (∀ t : ℝ, {x | u x ≤ t} ∈ V.convexSets) ∧
      (∀ t : ℝ, {x | t ≤ u x} ∈ V.convexSets) := by
  let T := dyadicTower V hAc hA hBc hB hAB
  have hTP_cast : ∀ {n₁ n₂ : ℕ}, n₁ = n₂ → ∀ k, (T n₁).P k = (T n₂).P k := by
    rintro n _ rfl k; rfl
  have hTR_cast : ∀ {n₁ n₂ : ℕ}, n₁ = n₂ → ∀ k, (T n₁).R k = (T n₂).R k := by
    rintro n _ rfl k; rfl
  have hT0 : ∀ n, (T n).P 0 = A := by
    intro n
    have h := (dyadicTower_scale V hAc hA hBc hB hAB 0 n 0).1
    rw [hTP_cast (𝔅            n), mul_zero] at h
    simpa [T, dyadicTower] using h
  have hT1 : ∀ n, (T n).P (2 ^ n) = 𝒰        ∧ (T n).R (2 ^ n) = B := by
    intro n
    have h := dyadicTower_scale V hAc hA hBc hB hAB 0 n 1
    rw [hTP_cast (𝔅            n), hTR_cast (𝔅            n), mul_one] at h
    simpa [T, dyadicTower] using h
  have hT0P1 : (T 0).P 1 = 𝒰        := by simpa using (hT1 0).1
  have hT0R1 : (T 0).R 1 = B := by simpa using (hT1 0).2
  have hscale_mul : ∀ (m n k : ℕ), n ≤ m →
      ((2 ^ (m - n) * k : ℕ) : ℝ) = (2 ^ m : ℝ) * ((k : ℝ) / (2 ^ n : ℝ)) := by
    intro m n k hnm
    have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hpow : (2 : ℝ) ^ (m - n) * (2 : ℝ) ^ n = (2 : ℝ) ^ m := by
      rw [← pow_add, 𝓔                  hnm]
    push_cast
    rw [← mul_div_assoc, eq_div_iff hpos.ne']
    calc (2 : ℝ) ^ (m - n) * (k : ℝ) * (2 : ℝ) ^ n
      = (k : ℝ) * ((2 : ℝ) ^ (m - n) * (2 : ℝ) ^ n) := by ring
    _ = (k : ℝ) * (2 : ℝ) ^ m := by rw [hpow]
    _ = (2 : ℝ) ^ m * (k : ℝ) := by ring
  have hdisj_cross : ∀ (n₁ k₁ n₂ k₂ : ℕ), k₁ ≤ 2 ^ n₁ → k₂ ≤ 2 ^ n₂ →
      (k₁ : ℝ) / (2 ^ n₁ : ℝ) < (k₂ : ℝ) / (2 ^ n₂ : ℝ) →
      Disjoint ((T n₁).P k₁) ((T n₂).R k₂) := by
    intro n₁ k₁ n₂ k₂ hk₁ hk₂ hlt
    let m := max n₁ n₂
    have h1 : (T m).P (2 ^ (m - n₁) * k₁) = (T n₁).P k₁ := by
      have h := (dyadicTower_scale V hAc hA hBc hB hAB n₁ (m - n₁) k₁).1
      rwa [hTP_cast (𝓚                   (le_max_left n₁ n₂))] at h
    have h2 : (T m).R (2 ^ (m - n₂) * k₂) = (T n₂).R k₂ := by
      have h := (dyadicTower_scale V hAc hA hBc hB hAB n₂ (m - n₂) k₂).2
      rwa [hTR_cast (𝓚                   (le_max_right n₁ n₂))] at h
    rw [← h1, ← h2]
    apply (T m).disj
    · have hposm : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have hcast : ((2 ^ (m - n₁) * k₁ : ℕ) : ℝ) < ((2 ^ (m - n₂) * k₂ : ℕ) : ℝ) := by
        rw [hscale_mul m n₁ k₁ (le_max_left n₁ n₂), hscale_mul m n₂ k₂ (le_max_right n₁ n₂)]
        exact mul_lt_mul_of_pos_left hlt hposm
      exact_mod_cast hcast
    · have hm2 : 2 ^ (m - n₂) * 2 ^ n₂ = 2 ^ m := by
        rw [← pow_add, 𝓔                  (le_max_right n₁ n₂)]
      calc 2 ^ (m - n₂) * k₂ ≤ 2 ^ (m - n₂) * 2 ^ n₂ := 𝔍                   _ hk₂
      _ = 2 ^ m := hm2
  have hP_mono_cross : ∀ (n₁ k₁ n₂ k₂ : ℕ), k₁ ≤ 2 ^ n₁ → k₂ ≤ 2 ^ n₂ →
      (k₁ : ℝ) / (2 ^ n₁ : ℝ) ≤ (k₂ : ℝ) / (2 ^ n₂ : ℝ) →
      (T n₁).P k₁ ⊆ (T n₂).P k₂ := by
    intro n₁ k₁ n₂ k₂ hk₁ hk₂ hle
    let m := max n₁ n₂
    have h1 : (T m).P (2 ^ (m - n₁) * k₁) = (T n₁).P k₁ := by
      have h := (dyadicTower_scale V hAc hA hBc hB hAB n₁ (m - n₁) k₁).1
      rwa [hTP_cast (𝓚                   (le_max_left n₁ n₂))] at h
    have h2 : (T m).P (2 ^ (m - n₂) * k₂) = (T n₂).P k₂ := by
      have h := (dyadicTower_scale V hAc hA hBc hB hAB n₂ (m - n₂) k₂).1
      rwa [hTP_cast (𝓚                   (le_max_right n₁ n₂))] at h
    rw [← h1, ← h2]
    apply (T m).P_mono
    · have hposm : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have hcast : ((2 ^ (m - n₁) * k₁ : ℕ) : ℝ) ≤ ((2 ^ (m - n₂) * k₂ : ℕ) : ℝ) := by
        rw [hscale_mul m n₁ k₁ (le_max_left n₁ n₂), hscale_mul m n₂ k₂ (le_max_right n₁ n₂)]
        exact mul_le_mul_of_nonneg_left hle hposm.le
      exact_mod_cast hcast
    · have hm2 : 2 ^ (m - n₂) * 2 ^ n₂ = 2 ^ m := by
        rw [← pow_add, 𝓔                  (le_max_right n₁ n₂)]
      calc 2 ^ (m - n₂) * k₂ ≤ 2 ^ (m - n₂) * 2 ^ n₂ := 𝔍                   _ hk₂
      _ = 2 ^ m := hm2
  let S : X → Set ℝ := fun x =>
    {q : ℝ | ∃ (n k : ℕ), k ≤ 2 ^ n ∧ q = (k : ℝ) / (2 ^ n : ℝ) ∧ x ∈ (T n).P k}
  have hS_ne : ∀ x, (S x).Nonempty := fun x =>
    ⟨1, 0, 1, by simp, by simp, by rw [hT0P1]; trivial⟩
  have hS_bdd : ∀ x, BddBelow (S x) := fun x =>
    ⟨0, by rintro q ⟨n, k, _, rfl, _⟩; positivity⟩
  let u : X → ℝ := fun x => sInf (S x)
  have hu_le_one : ∀ y, u y ≤ 1 := fun y =>
    csInf_le (hS_bdd y) ⟨0, 1, by simp, by simp, by rw [hT0P1]; trivial⟩
  have hu_nonneg : ∀ y, 0 ≤ u y := fun y =>
    le_csInf (hS_ne y) (by rintro q ⟨n, k, _, rfl, _⟩; positivity)
  have hu_le : ∀ x (n k : ℕ), k ≤ 2 ^ n → x ∈ (T n).P k → u x ≤ (k : ℝ) / (2 ^ n : ℝ) :=
    fun x n k hk hx => csInf_le (hS_bdd x) ⟨n, k, hk, rfl, hx⟩
  have hu_ge : ∀ x (n k : ℕ), k ≤ 2 ^ n → x ∉ (T n).P k → (k : ℝ) / (2 ^ n : ℝ) ≤ u x := by
    intro x n k hk hx
    apply le_csInf (hS_ne x)
    rintro q ⟨n', k', hk', rfl, hx'⟩
    by_contra hlt
    push_neg at hlt
    exact hx (hP_mono_cross n' k' n k hk' hk hlt.le hx')
  have hdyadic_between : ∀ {a b : ℝ}, a < b → 0 ≤ a → b ≤ 1 →
      ∃ n k : ℕ, k ≤ 2 ^ n ∧ a < (k : ℝ) / (2 ^ n : ℝ) ∧ (k : ℝ) / (2 ^ n : ℝ) < b := by
    intro a b hab ha hb
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (b - a))
    have h2n : (1 : ℝ) / (b - a) < (2 ^ n : ℝ) :=
      lt_of_lt_of_le hn (by exact_mod_cast Nat.lt_two_pow_self.le)
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hgap : (1 : ℝ) < (b - a) * (2 ^ n : ℝ) := by
      rw [div_lt_iff₀ (sub_pos.mpr hab)] at h2n
      linarith
    let k : ℕ := 𝔀         (a * (2 ^ n : ℝ)) + 1
    have hka : a * (2 ^ n : ℝ) < (k : ℝ) := by
      simpa [k] using 𝔉                    (a * (2 ^ n : ℝ))
    have hkb : (k : ℝ) < b * (2 ^ n : ℝ) := by
      have hfl : (𝔀         (a * (2 ^ n : ℝ)) : ℝ) ≤ a * (2 ^ n : ℝ) :=
        𝔘            (mul_nonneg ha h2pos.le)
      have hkcast : (k : ℝ) = (𝔀         (a * (2 ^ n : ℝ)) : ℝ) + 1 := by simp [k]
      linarith
    have hk_le : k ≤ 2 ^ n := by
      have hle1 : (k : ℝ) ≤ (2 ^ n : ℝ) := by
        calc (k : ℝ) ≤ b * (2 ^ n : ℝ) := hkb.le
        _ ≤ 1 * (2 ^ n : ℝ) := mul_le_mul_of_nonneg_right hb h2pos.le
        _ = (2 ^ n : ℝ) := one_mul _
      exact_mod_cast hle1
    exact ⟨n, k, hk_le, (lt_div_iff₀ h2pos).mpr hka, (div_lt_iff₀ h2pos).mpr hkb⟩
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Continuous u
    have hu_range : ∀ y, 0 ≤ u y ∧ u y ≤ 1 := fun y => ⟨hu_nonneg y, hu_le_one y⟩
    have hlt_open : ∀ t : ℝ, IsOpen {y : X | u y < t} := by
      intro t
      by_cases ht1 : 1 < t
      · have : {y : X | u y < t} = 𝒰        := by
          ext y; simp only [mem_setOf_eq, mem_univ, iff_true]; exact lt_of_le_of_lt (hu_range y).2 ht1
        rw [this]; exact isOpen_univ
      · by_cases ht0 : t ≤ 0
        · have : {y : X | u y < t} = ∅ := by
            ext y; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
            exact le_trans ht0 (hu_range y).1
          rw [this]; exact isOpen_empty
        · push_neg at ht1 ht0
          have heq : {y : X | u y < t} =
              ⋃ (n : ℕ) (k : ℕ) (_ : k ≤ 2 ^ n) (_ : (k : ℝ) / (2 ^ n : ℝ) < t), ((T n).R k)ᶜ := by
            ext y
            simp only [mem_setOf_eq, mem_iUnion, mem_compl_iff]
            constructor
            · intro hy
              obtain ⟨q, ⟨n₁, k₁, hk₁, rfl, hy₁⟩, hqt⟩ := (csInf_lt_iff (hS_bdd y) (hS_ne y)).mp hy
              obtain ⟨n₂, k₂, hk₂, hq12, hq2t⟩ := hdyadic_between hqt (by positivity) ht1
              have hdis := hdisj_cross n₁ k₁ n₂ k₂ hk₁ hk₂ hq12
              exact ⟨n₂, k₂, hk₂, hq2t, 𝓂.mp                 hdis hy₁⟩
            · rintro ⟨n, k, hk, hkt, hyR⟩
              have hyP : y ∈ (T n).P k := by
                have hmem : y ∈ (T n).P k ∪ (T n).R k := by rw [(T n).cover]; trivial
                exact hmem.resolve_right hyR
              exact lt_of_le_of_lt (hu_le y n k hk hyP) hkt
          rw [heq]
          exact isOpen_iUnion fun n => isOpen_iUnion fun k => isOpen_iUnion fun _ =>
            isOpen_iUnion fun _ => ((T n).R_closed k).isOpen_compl
    have hgt_open : ∀ t : ℝ, IsOpen {y : X | t < u y} := by
      intro t
      by_cases ht0 : t < 0
      · have : {y : X | t < u y} = 𝒰        := by
          ext y; simp only [mem_setOf_eq, mem_univ, iff_true]; exact lt_of_lt_of_le ht0 (hu_range y).1
        rw [this]; exact isOpen_univ
      · by_cases ht1 : 1 ≤ t
        · have : {y : X | t < u y} = ∅ := by
            ext y; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
            exact le_trans (hu_range y).2 ht1
          rw [this]; exact isOpen_empty
        · push_neg at ht0 ht1
          have heq : {y : X | t < u y} =
              ⋃ (n : ℕ) (k : ℕ) (_ : k ≤ 2 ^ n) (_ : t < (k : ℝ) / (2 ^ n : ℝ)), ((T n).P k)ᶜ := by
            ext y
            simp only [mem_setOf_eq, mem_iUnion, mem_compl_iff]
            constructor
            · intro hy
              obtain ⟨n, k, hk, htk, hku⟩ := hdyadic_between hy ht0 (hu_range y).2
              exact ⟨n, k, hk, htk, fun hyP => absurd (hu_le y n k hk hyP) (not_le.mpr hku)⟩
            · rintro ⟨n, k, hk, htk, hyP⟩
              exact lt_of_lt_of_le htk (hu_ge y n k hk hyP)
          rw [heq]
          exact isOpen_iUnion fun n => isOpen_iUnion fun k => isOpen_iUnion fun _ =>
            isOpen_iUnion fun _ => ((T n).P_closed k).isOpen_compl
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hU : IsOpen ({y : X | u x - ε < u y} ∩ {y : X | u y < u x + ε}) :=
      (hgt_open _).inter (hlt_open _)
    have hxU : x ∈ {y : X | u x - ε < u y} ∩ {y : X | u y < u x + ε} :=
      ⟨show u x - ε < u x by linarith, show u x < u x + ε by linarith⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hyU := hball hy
    have h1 : u x - ε < u y := hyU.1
    have h2 : u y < u x + ε := hyU.2
    rw [𝓖           , abs_lt]
    exact ⟨by linarith, by linarith⟩
  · intro x
    exact ⟨hu_nonneg x, hu_le_one x⟩
  · intro x hx
    apply le_antisymm
    · have := hu_le x 0 0 (by simp) (by rw [hT0 0]; exact hx)
      simpa using this
    · exact hu_nonneg x
  · intro x hx
    apply le_antisymm
    · exact hu_le_one x
    · apply le_csInf (hS_ne x)
      rintro q ⟨n, k, hk, rfl, hxP⟩
      by_contra hlt
      push_neg at hlt
      have hlt' : (k : ℝ) / (2 ^ n : ℝ) < ((1 : ℕ) : ℝ) / (2 ^ 0 : ℝ) := by simpa using hlt
      have hdis := hdisj_cross n k 0 1 hk (by simp) hlt'
      have hxR : x ∈ (T 0).R 1 := by rw [hT0R1]; exact hx
      exact 𝓂.mp                 hdis hxP hxR
  · -- {x | u x ≤ t} ∈ V.convexSets
    intro t
    by_cases ht1 : 1 ≤ t
    · have : {x : X | u x ≤ t} = 𝒰        := by
        ext x; simp only [mem_setOf_eq, mem_univ, iff_true]
        exact le_trans (hu_le_one x) ht1
      rw [this]; exact V.univ_mem
    · by_cases ht0 : t < 0
      · have : {x : X | u x ≤ t} = ∅ := by
          ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
          exact lt_of_lt_of_le ht0 (hu_nonneg x)
        rw [this]; exact V.empty_mem
      · push_neg at ht1 ht0
        let F : Set (Set X) := {S' | ∃ (n k : ℕ), k ≤ 2 ^ n ∧ t < (k : ℝ) / (2 ^ n : ℝ) ∧ S' = (T n).P k}
        have hFsub : F ⊆ V.convexSets := by
          rintro _ ⟨n, k, _, _, rfl⟩; exact (T n).P_conv k
        have heq : {x : X | u x ≤ t} = ⋂₀ F := by
          ext x
          simp only [mem_setOf_eq, mem_sInter, F]
          constructor
          · rintro hx _ ⟨n, k, hk, htk, rfl⟩
            by_contra hxP
            have hge := hu_ge x n k hk hxP
            linarith
          · intro hx
            by_contra hgt
            push_neg at hgt
            obtain ⟨n, k, hk, htk, hku⟩ := hdyadic_between hgt ht0 (hu_le_one x)
            have hxP : x ∈ (T n).P k := hx _ ⟨n, k, hk, htk, rfl⟩
            have hle := hu_le x n k hk hxP
            linarith
        rw [heq]; exact V.sInter_mem F hFsub
  · -- {x | t ≤ u x} ∈ V.convexSets
    intro t
    by_cases ht0 : t ≤ 0
    · have : {x : X | t ≤ u x} = 𝒰        := by
        ext x; simp only [mem_setOf_eq, mem_univ, iff_true]
        exact le_trans ht0 (hu_nonneg x)
      rw [this]; exact V.univ_mem
    · by_cases ht1 : 1 < t
      · have : {x : X | t ≤ u x} = ∅ := by
          ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
          exact lt_of_le_of_lt (hu_le_one x) ht1
        rw [this]; exact V.empty_mem
      · push_neg at ht0 ht1
        let F : Set (Set X) := {S' | ∃ (n k : ℕ), k ≤ 2 ^ n ∧ (k : ℝ) / (2 ^ n : ℝ) < t ∧ S' = (T n).R k}
        have hFsub : F ⊆ V.convexSets := by
          rintro _ ⟨n, k, _, _, rfl⟩; exact (T n).R_conv k
        have heq : {x : X | t ≤ u x} = ⋂₀ F := by
          ext x
          simp only [mem_setOf_eq, mem_sInter, F]
          constructor
          · rintro hx _ ⟨n, k, hk, hkt, rfl⟩
            have hxnotP : x ∉ (T n).P k := fun hxP => by
              have := hu_le x n k hk hxP; linarith
            have hmem : x ∈ (T n).P k ∪ (T n).R k := by rw [(T n).cover]; trivial
            exact hmem.resolve_left hxnotP
          · intro hx
            by_contra hlt
            push_neg at hlt
            obtain ⟨n₁, k₁, hk₁, hu_lt_q1, hq1_lt_t⟩ := hdyadic_between hlt (hu_nonneg x) ht1
            obtain ⟨n₂, k₂, hk₂, hq1_lt_q2, hq2_lt_t⟩ := hdyadic_between hq1_lt_t (by positivity) ht1
            have hxR2 : x ∈ (T n₂).R k₂ := hx _ ⟨n₂, k₂, hk₂, hq2_lt_t, rfl⟩
            have hxnotP1 : x ∉ (T n₁).P k₁ :=
              𝔏.mp                  (hdisj_cross n₁ k₁ n₂ k₂ hk₁ hk₂ hq1_lt_q2) hxR2
            have hge := hu_ge x n₁ k₁ hk₁ hxnotP1
            linarith
        rw [heq]; exact V.sInter_mem F hFsub

private lemma inter_mem (V : VanDeVelConvexity X) {A B : Set X}
    (hA : A ∈ V.convexSets) (hB : B ∈ V.convexSets) : A ∩ B ∈ V.convexSets := by
  have heq : A ∩ B = ⋂₀ ({A, B} : Set (Set X)) := by
    ext x; simp
  rw [heq]
  apply V.sInter_mem
  rintro S (rfl | rfl) <;> assumption

private lemma open_interval_preimage_mem (V : VanDeVelConvexity X) {u : X → ℝ}
    (hle : ∀ t : ℝ, {x | u x ≤ t} ∈ V.convexSets)
    (hge : ∀ t : ℝ, {x | t ≤ u x} ∈ V.convexSets) (a b : ℝ) :
    {x | a < u x ∧ u x < b} ∈ V.convexSets := by
  have h1 : {x | a < u x} ∈ V.convexSets := by
    let F : Set (Set X) := 𝓠         (fun n : ℕ => {x : X | a + 1 / ((n : ℝ) + 1) ≤ u x})
    have hFsub : F ⊆ V.convexSets := by
      rintro _ ⟨n, rfl⟩; exact hge _
    have hFdir : DirectedOn (· ⊆ ·) F := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      let k := max m n
      refine ⟨{x : X | a + 1 / ((k : ℝ) + 1) ≤ u x}, ⟨k, rfl⟩, ?_, ?_⟩
      · intro x hx
        have hx' : a + 1 / ((m : ℝ) + 1) ≤ u x := hx
        have hle' : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast 𝓘                    (le_max_left m n) 1)
        show a + 1 / ((k : ℝ) + 1) ≤ u x
        linarith
      · intro x hx
        have hx' : a + 1 / ((n : ℝ) + 1) ≤ u x := hx
        have hle' : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast 𝓘                    (le_max_right m n) 1)
        show a + 1 / ((k : ℝ) + 1) ≤ u x
        linarith
    have heq : {x | a < u x} = ⋃₀ F := by
      ext x
      simp only [mem_setOf_eq, mem_sUnion, F, mem_range, exists_exists_eq_and]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hx⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [heq]; exact V.sUnion_mem F hFsub hFdir
  have h2 : {x | u x < b} ∈ V.convexSets := by
    let F : Set (Set X) := 𝓠         (fun n : ℕ => {x : X | u x ≤ b - 1 / ((n : ℝ) + 1)})
    have hFsub : F ⊆ V.convexSets := by
      rintro _ ⟨n, rfl⟩; exact hle _
    have hFdir : DirectedOn (· ⊆ ·) F := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      let k := max m n
      refine ⟨{x : X | u x ≤ b - 1 / ((k : ℝ) + 1)}, ⟨k, rfl⟩, ?_, ?_⟩
      · intro x hx
        have hx' : u x ≤ b - 1 / ((m : ℝ) + 1) := hx
        have hle' : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast 𝓘                    (le_max_left m n) 1)
        show u x ≤ b - 1 / ((k : ℝ) + 1)
        linarith
      · intro x hx
        have hx' : u x ≤ b - 1 / ((n : ℝ) + 1) := hx
        have hle' : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast 𝓘                    (le_max_right m n) 1)
        show u x ≤ b - 1 / ((k : ℝ) + 1)
        linarith
    have heq : {x | u x < b} = ⋃₀ F := by
      ext x
      simp only [mem_setOf_eq, mem_sUnion, F, mem_range, exists_exists_eq_and]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hx⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [heq]; exact V.sUnion_mem F hFsub hFdir
  exact inter_mem V h1 h2

private structure CPMap (V : VanDeVelConvexity X) where
  toFun : X → ℝ
  continuous_toFun : Continuous toFun
  range_mem : ∀ x, 0 ≤ toFun x ∧ toFun x ≤ 1
  sublevel_mem : ∀ t : ℝ, {x | toFun x ≤ t} ∈ V.convexSets
  superlevel_mem : ∀ t : ℝ, {x | t ≤ toFun x} ∈ V.convexSets

private lemma exists_separating_cp_seq [Nonempty X] (V : VanDeVelConvexity X) :
    ∃ u : ℕ → CPMap V, ∀ x y : X, x ≠ y → ∃ k : ℕ, (u k).toFun x ≠ (u k).toFun y := by
  classical
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq X
  let mkCP : ℕ → CPMap V := fun n =>
    let p1 := 𝓢          n
    let p2 := 𝓢          p1.2
    let i := p1.1
    let j := p2.1
    let r := p2.2
    let A := chull V (Metric.ball (q i) (1 / ((r : ℝ) + 1)))
    let B := chull V (Metric.ball (q j) (1 / ((r : ℝ) + 1)))
    if hdisj : Disjoint A B then
      let h := convex_urysohn V (isClosed_chull V _) (chull_mem V _) (isClosed_chull V _) (chull_mem V _) hdisj
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.2.2.1, h.choose_spec.2.2.2.2.2⟩
    else
      ⟨fun _ => 0, continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩,
        fun t => by
          by_cases ht : 0 ≤ t
          · convert V.univ_mem; ext; simp [ht]
          · convert V.empty_mem; ext; simp [ht],
        fun t => by
          by_cases ht : t ≤ 0
          · convert V.univ_mem; ext; simp [ht]
          · convert V.empty_mem; ext; simp [ht]⟩
  refine ⟨mkCP, fun x y hxy => ?_⟩
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  set d := dist x y / 3
  have hd : 0 < d := by positivity
  obtain ⟨δ, hδ, hcomp⟩ := chull_thickening V hd
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt (half_pos hδ)
  have hrpos : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hq x (1 / ((r : ℝ) + 1)) hrpos
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hq y (1 / ((r : ℝ) + 1)) hrpos
  let A := chull V (Metric.ball (q i) (1 / ((r : ℝ) + 1)))
  let B := chull V (Metric.ball (q j) (1 / ((r : ℝ) + 1)))
  have hAx : x ∈ A := subset_chull V _ (by simpa [Metric.mem_ball, dist_comm] using hi)
  have hBy : y ∈ B := subset_chull V _ (by simpa [Metric.mem_ball, dist_comm] using hj)
  have hAsub : A ⊆ Metric.thickening d {x} := by
    have hb : Metric.ball (q i) (1 / ((r : ℝ) + 1)) ⊆ Metric.thickening δ {x} := by
      intro z hz
      rw [Metric.mem_thickening_iff]
      refine ⟨x, rfl, ?_⟩
      calc dist z x ≤ dist z (q i) + dist (q i) x := dist_triangle z (q i) x
      _ < 1 / ((r : ℝ) + 1) + 1 / ((r : ℝ) + 1) := add_lt_add hz (by rwa [dist_comm])
      _ < δ := by linarith
    exact (chull_mono V hb).trans (hcomp {x} (V.singleton_mem x))
  have hBsub : B ⊆ Metric.thickening d {y} := by
    have hb : Metric.ball (q j) (1 / ((r : ℝ) + 1)) ⊆ Metric.thickening δ {y} := by
      intro z hz
      rw [Metric.mem_thickening_iff]
      refine ⟨y, rfl, ?_⟩
      calc dist z y ≤ dist z (q j) + dist (q j) y := dist_triangle z (q j) y
      _ < 1 / ((r : ℝ) + 1) + 1 / ((r : ℝ) + 1) := add_lt_add hz (by rwa [dist_comm])
      _ < δ := by linarith
    exact (chull_mono V hb).trans (hcomp {y} (V.singleton_mem y))
  have hdisj : Disjoint A B := by
    refine 𝓂.mpr                 fun z hzA hzB => ?_
    obtain ⟨w₁, hw₁, hzx⟩ := Metric.mem_thickening_iff.mp (hAsub hzA)
    obtain ⟨w₂, hw₂, hzy⟩ := Metric.mem_thickening_iff.mp (hBsub hzB)
    rw [mem_singleton_iff] at hw₁ hw₂
    rw [hw₁] at hzx; rw [hw₂] at hzy
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [dist_comm x z] at htri
    dsimp only [d] at hzx hzy
    linarith
  let n := 𝓱        i (𝓱        j r)
  refine ⟨n, ?_⟩
  have hspec : (mkCP n).toFun x = 0 ∧ (mkCP n).toFun y = 1 := by
    dsimp only [mkCP, n]
    simp only [𝔔              ]
    rw [dif_pos hdisj]
    have hh := (convex_urysohn V (isClosed_chull V (Metric.ball (q i) (1 / ((r : ℝ) + 1))))
      (chull_mem V _) (isClosed_chull V (Metric.ball (q j) (1 / ((r : ℝ) + 1))))
      (chull_mem V _) hdisj).choose_spec
    exact ⟨hh.2.2.1 x hAx, hh.2.2.2.1 y hBy⟩
  linarith [hspec.1, hspec.2]

private def IsLSC {Y : Type*} [TopologicalSpace Y] (F : Y → Set X) : Prop :=
  ∀ y : Y, ∀ U : Set X, IsOpen U → (F y ∩ U).Nonempty →
    ∃ W ∈ 𝓝 y, ∀ y' ∈ W, (F y' ∩ U).Nonempty

private lemma lsc_approx_interp {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {a b : Y → ℝ} (hab : ∀ y, a y ≤ b y)
    (ha_usc : ∀ y c, a y < c → ∃ W ∈ 𝓝 y, ∀ y' ∈ W, a y' < c)
    (hb_lsc : ∀ y c, c < b y → ∃ W ∈ 𝓝 y, ∀ y' ∈ W, c < b y')
    {η : ℝ} (hη : 0 < η) :
    ∃ g : Y → ℝ, Continuous g ∧ ∀ y, a y - η / 2 < g y ∧ g y < b y + η / 2 := by
  classical
  have hcov : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∀ y' ∈ U, a y' - η / 2 < a y ∧ a y < b y' + η / 2 := by
    intro y
    obtain ⟨W₁, hW₁, h1⟩ := ha_usc y (a y + η / 2) (by linarith)
    obtain ⟨W₂, hW₂, h2⟩ := hb_lsc y (a y - η / 2) (by linarith [hab y])
    obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_nhds_iff.mp (𝔎                hW₁ hW₂)
    exact ⟨U, hUopen, hyU, fun y' hy' => ⟨by linarith [h1 y' (hUsub hy').1], by linarith [h2 y' (hUsub hy').2]⟩⟩
  choose U hU_open hyU hU_prop using hcov
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover U hU_open (fun y _ => mem_iUnion.mpr ⟨y, hyU y⟩)
  by_cases hfull : ∃ i ∈ S, U i = 𝒰       
  · obtain ⟨i, _, hi⟩ := hfull
    refine ⟨fun _ => a i, continuous_const, fun y => ?_⟩
    exact hU_prop i y (by rw [hi]; trivial)
  · push_neg at hfull
    have hne : ∀ i ∈ S, (U i)ᶜ.Nonempty := fun i hi =>
      Set.nonempty_compl.mpr (hfull i hi)
    let φ : Y → Y → ℝ := fun i y => Metric.infDist y (U i)ᶜ
    have hφ_cont : ∀ i, Continuous (φ i) := fun i => Metric.continuous_infDist_pt (U i)ᶜ
    have hφ_nonneg : ∀ i y, 0 ≤ φ i y := fun i y => Metric.infDist_nonneg
    have hφ_pos : ∀ i ∈ S, ∀ y, 0 < φ i y ↔ y ∈ U i := by
      intro i hi y
      have hcl : IsClosed (U i)ᶜ := (hU_open i).isClosed_compl
      simpa using (hcl.notMem_iff_infDist_pos (hne i hi)).symm
    let denom : Y → ℝ := fun y => ∑ i ∈ S, φ i y
    have hdenom_pos : ∀ y, 0 < denom y := by
      intro y
      have hy : y ∈ ⋃ i ∈ S, U i := hScov (mem_univ y)
      simp only [mem_iUnion] at hy
      obtain ⟨i₀, hi₀, hyi₀⟩ := hy
      exact 𝔥               (fun i _ => hφ_nonneg i y) ⟨i₀, hi₀, (hφ_pos i₀ hi₀ y).mpr hyi₀⟩
    let g : Y → ℝ := fun y => (∑ i ∈ S, φ i y * a i) / denom y
    refine ⟨g, Continuous.div (continuous_finset_sum S fun i _ => (hφ_cont i).mul continuous_const)
      (continuous_finset_sum S fun i _ => hφ_cont i) (fun y => (hdenom_pos y).ne'), fun y => ?_⟩
    have hy : y ∈ ⋃ i ∈ S, U i := hScov (mem_univ y)
    simp only [mem_iUnion] at hy
    obtain ⟨i₀, hi₀, hyi₀⟩ := hy
    have hpos₀ : 0 < φ i₀ y := (hφ_pos i₀ hi₀ y).mpr hyi₀
    constructor
    · rw [lt_div_iff₀ (hdenom_pos y)]
      have hmul : (a y - η / 2) * denom y = ∑ i ∈ S, φ i y * (a y - η / 2) := by
        dsimp only [denom]; rw [𝓍             ]; refine 𝓵                rfl fun i _ => mul_comm _ _
      rw [hmul]
      apply 𝔊                
      · intro i hi
        by_cases hyi : y ∈ U i
        · exact mul_le_mul_of_nonneg_left (hU_prop i y hyi).1.le (hφ_nonneg i y)
        · have h0 : φ i y = 0 := le_antisymm (not_lt.mp (fun h => hyi ((hφ_pos i hi y).mp h))) (hφ_nonneg i y)
          simp [h0]
      · exact ⟨i₀, hi₀, mul_lt_mul_of_pos_left (hU_prop i₀ y hyi₀).1 hpos₀⟩
    · rw [div_lt_iff₀ (hdenom_pos y)]
      have hmul : (b y + η / 2) * denom y = ∑ i ∈ S, φ i y * (b y + η / 2) := by
        dsimp only [denom]; rw [𝓍             ]; refine 𝓵                rfl fun i _ => mul_comm _ _
      rw [hmul]
      apply 𝔊                
      · intro i hi
        by_cases hyi : y ∈ U i
        · exact mul_le_mul_of_nonneg_left (hU_prop i y hyi).2.le (hφ_nonneg i y)
        · have h0 : φ i y = 0 := le_antisymm (not_lt.mp (fun h => hyi ((hφ_pos i hi y).mp h))) (hφ_nonneg i y)
          simp [h0]
      · exact ⟨i₀, hi₀, mul_lt_mul_of_pos_left (hU_prop i₀ y hyi₀).2 hpos₀⟩

private lemma lsc_refine_step {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (V : VanDeVelConvexity X) {F : Y → Set X}
    (hF_ne : ∀ y, (F y).Nonempty)
    (hF_cl : ∀ y, IsClosed (F y))
    (hF_cv : ∀ y, F y ∈ V.convexSets)
    (hF_lsc : IsLSC F)
    (u : CPMap V) {η : ℝ} (hη : 0 < η) :
    ∃ (g : Y → ℝ) (F' : Y → Set X),
      Continuous g ∧
      (∀ y, (F' y).Nonempty) ∧
      (∀ y, IsClosed (F' y)) ∧
      (∀ y, F' y ∈ V.convexSets) ∧
      IsLSC F' ∧
      (∀ y, F' y ⊆ F y) ∧
      (∀ y, ∀ x ∈ F' y, |u.toFun x - g y| ≤ η) := by
  let a : Y → ℝ := fun y => sInf (u.toFun '' F y)
  let b : Y → ℝ := fun y => sSup (u.toFun '' F y)
  have hb_below : ∀ y, BddBelow (u.toFun '' F y) := fun y =>
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact (u.range_mem x).1⟩
  have hb_above : ∀ y, BddAbove (u.toFun '' F y) := fun y =>
    ⟨1, by rintro _ ⟨x, _, rfl⟩; exact (u.range_mem x).2⟩
  have hab : ∀ y, a y ≤ b y := fun y => by
    obtain ⟨x, hx⟩ := hF_ne y
    exact le_trans (csInf_le (hb_below y) ⟨x, hx, rfl⟩) (le_csSup (hb_above y) ⟨x, hx, rfl⟩)
  have ha_usc : ∀ y c, a y < c → ∃ W ∈ 𝓝 y, ∀ y' ∈ W, a y' < c := by
    intro y c hac
    obtain ⟨_, ⟨x, hx, rfl⟩, hxc⟩ := (csInf_lt_iff (hb_below y) ((hF_ne y).image _)).mp hac
    have hU : IsOpen (u.toFun ⁻¹' Set.Iio c) := isOpen_Iio.preimage u.continuous_toFun
    obtain ⟨W, hW, hWprop⟩ := hF_lsc y _ hU ⟨x, hx, hxc⟩
    refine ⟨W, hW, fun y' hy' => ?_⟩
    obtain ⟨x', hx', hx'c⟩ := hWprop y' hy'
    exact lt_of_le_of_lt (csInf_le (hb_below y') ⟨x', hx', rfl⟩) hx'c
  have hb_lsc : ∀ y c, c < b y → ∃ W ∈ 𝓝 y, ∀ y' ∈ W, c < b y' := by
    intro y c hcb
    obtain ⟨_, ⟨x, hx, rfl⟩, hcx⟩ := (lt_csSup_iff (hb_above y) ((hF_ne y).image _)).mp hcb
    have hU : IsOpen (u.toFun ⁻¹' Set.Ioi c) := isOpen_Ioi.preimage u.continuous_toFun
    obtain ⟨W, hW, hWprop⟩ := hF_lsc y _ hU ⟨x, hx, hcx⟩
    refine ⟨W, hW, fun y' hy' => ?_⟩
    obtain ⟨x', hx', hcx'⟩ := hWprop y' hy'
    exact lt_of_lt_of_le hcx' (le_csSup (hb_above y') ⟨x', hx', rfl⟩)
  obtain ⟨g, hg_cont, hg_bounds⟩ := lsc_approx_interp hab ha_usc hb_lsc hη
  let Ψ : Y → Set X := fun y => F y ∩ {x | g y - η < u.toFun x ∧ u.toFun x < g y + η}
  let F' : Y → Set X := fun y => closure (Ψ y)
  have hΨ_ne : ∀ y, (Ψ y).Nonempty := by
    intro y
    have hlt : a y < g y + η := by linarith [(hg_bounds y).1]
    have hgt : g y - η < b y := by linarith [(hg_bounds y).2]
    obtain ⟨_, ⟨x₁, hx₁, rfl⟩, h1⟩ := (csInf_lt_iff (hb_below y) ((hF_ne y).image _)).mp hlt
    obtain ⟨_, ⟨x₂, hx₂, rfl⟩, h2⟩ := (lt_csSup_iff (hb_above y) ((hF_ne y).image _)).mp hgt
    by_cases h1' : g y - η < u.toFun x₁
    · exact ⟨x₁, hx₁, h1', h1⟩
    · by_cases h2' : u.toFun x₂ < g y + η
      · exact ⟨x₂, hx₂, h2, h2'⟩
      · push_neg at h1' h2'
        have hconn : IsPreconnected (u.toFun '' F y) :=
          (V.preconnected (F y) (hF_cv y)).image u.toFun u.continuous_toFun.continuousOn
        have hord : 𝔒                (u.toFun '' F y) := hconn.ordConnected
        have hmem : g y ∈ u.toFun '' F y :=
          hord.out ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ ⟨by linarith, by linarith⟩
        obtain ⟨x₃, hx₃, hx₃eq⟩ := hmem
        exact ⟨x₃, hx₃, by linarith, by linarith⟩
  have hF'_sub : ∀ y, F' y ⊆ F y := fun y =>
    (closure_mono Set.inter_subset_left).trans (hF_cl y).closure_eq.subset
  have hF'_osc : ∀ y, ∀ x ∈ F' y, |u.toFun x - g y| ≤ η := by
    intro y x hx
    have hcl : IsClosed {z : X | g y - η ≤ u.toFun z ∧ u.toFun z ≤ g y + η} :=
      (isClosed_le continuous_const u.continuous_toFun).inter
        (isClosed_le u.continuous_toFun continuous_const)
    have hsub : Ψ y ⊆ {z : X | g y - η ≤ u.toFun z ∧ u.toFun z ≤ g y + η} :=
      fun z hz => ⟨hz.2.1.le, hz.2.2.le⟩
    have hx' : x ∈ {z : X | g y - η ≤ u.toFun z ∧ u.toFun z ≤ g y + η} :=
      closure_minimal hsub hcl hx
    exact abs_le.mpr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hF'_lsc : IsLSC F' := by
    intro y₀ U hU ⟨x_cl, hx_cl, hxU⟩
    obtain ⟨x₀, hx₀U, hx₀Ψ⟩ := mem_closure_iff.mp hx_cl U hU hxU
    have hx₀F : x₀ ∈ F y₀ := hx₀Ψ.1
    have hlo : g y₀ - η < u.toFun x₀ := hx₀Ψ.2.1
    have hhi : u.toFun x₀ < g y₀ + η := hx₀Ψ.2.2
    set ρ := min (u.toFun x₀ - (g y₀ - η)) ((g y₀ + η) - u.toFun x₀)
    have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
    let U' := U ∩ (u.toFun ⁻¹' Set.Ioo (u.toFun x₀ - ρ / 2) (u.toFun x₀ + ρ / 2))
    have hU'open : IsOpen U' := hU.inter (isOpen_Ioo.preimage u.continuous_toFun)
    have hx₀U' : x₀ ∈ U' := ⟨hx₀U, by linarith, by linarith⟩
    obtain ⟨W₁, hW₁, hW₁prop⟩ := hF_lsc y₀ U' hU'open ⟨x₀, hx₀F, hx₀U'⟩
    have hW₂ : {y | |g y - g y₀| < ρ / 2} ∈ 𝓝 y₀ := by
      have hopen : IsOpen (g ⁻¹' Metric.ball (g y₀) (ρ / 2)) :=
        Metric.isOpen_ball.preimage hg_cont
      have hmem : y₀ ∈ g ⁻¹' Metric.ball (g y₀) (ρ / 2) := by simp [half_pos hρ]
      exact 𝓪                      (hopen.mem_nhds hmem) fun y hy => by
        simpa [Metric.mem_ball, 𝓖           ] using hy
    refine ⟨W₁ ∩ {y | |g y - g y₀| < ρ / 2}, 𝔎                hW₁ hW₂, fun y hy => ?_⟩
    obtain ⟨x, hxF, hxU'⟩ := hW₁prop y hy.1
    have hgdiff : |g y - g y₀| < ρ / 2 := hy.2
    have hlo_ρ : ρ ≤ u.toFun x₀ - (g y₀ - η) := min_le_left _ _
    have hhi_ρ : ρ ≤ (g y₀ + η) - u.toFun x₀ := min_le_right _ _
    have hxΨ : x ∈ Ψ y := by
      refine ⟨hxF, ?_, ?_⟩
      · linarith [hxU'.2.1, (abs_lt.mp hgdiff).2]
      · linarith [hxU'.2.2, (abs_lt.mp hgdiff).1]
    exact ⟨x, subset_closure hxΨ, hxU'.1⟩
  refine ⟨g, F', hg_cont, fun y => (hΨ_ne y).mono subset_closure, fun _ => isClosed_closure,
    fun y => closure_mem V (inter_mem V (hF_cv y) (open_interval_preimage_mem V u.sublevel_mem u.superlevel_mem _ _)),
    hF'_lsc, hF'_sub, hF'_osc⟩

private structure RefineState {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (V : VanDeVelConvexity X) where
  F : Y → Set X
  ne : ∀ y, (F y).Nonempty
  cl : ∀ y, IsClosed (F y)
  cv : ∀ y, F y ∈ V.convexSets
  lsc : IsLSC F

private lemma vanDeVel_selection [Nonempty X] {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (V : VanDeVelConvexity X) {F₀ : Y → Set X}
    (hF_ne : ∀ y, (F₀ y).Nonempty)
    (hF_cl : ∀ y, IsClosed (F₀ y))
    (hF_cv : ∀ y, F₀ y ∈ V.convexSets)
    (hF_lsc : IsLSC F₀) :
    ∃ s : Y → X, Continuous s ∧ ∀ y, s y ∈ F₀ y := by
  classical
  obtain ⟨u, hu_sep⟩ := exists_separating_cp_seq V
  let step : ∀ n : ℕ, RefineState V → (Y → ℝ) × RefineState V := fun n st =>
    let p := 𝓢          n
    let k := p.1
    let m := p.2
    let η : ℝ := (1 / 2 : ℝ) ^ (m + 1)
    let h := lsc_refine_step V st.ne st.cl st.cv st.lsc (u k) (by positivity : 0 < η)
    (h.choose, ⟨h.choose_spec.choose,
      h.choose_spec.choose_spec.2.1,
      h.choose_spec.choose_spec.2.2.1,
      h.choose_spec.choose_spec.2.2.2.1,
      h.choose_spec.choose_spec.2.2.2.2.1⟩)
  let st0 : RefineState V := ⟨F₀, hF_ne, hF_cl, hF_cv, hF_lsc⟩
  let seq : ℕ → RefineState V := Nat.rec st0 (fun n st => (step n st).2)
  let gseq : ℕ → Y → ℝ := fun n => (step n (seq n)).1
  have hstep_spec : ∀ n,
      Continuous (gseq n) ∧
      (∀ y, (seq (n + 1)).F y ⊆ (seq n).F y) ∧
      (∀ y, ∀ x ∈ (seq (n + 1)).F y,
        |(u (𝓢          n).1).toFun x - gseq n y| ≤ (1 / 2 : ℝ) ^ ((𝓢          n).2 + 1)) := by
    intro n
    dsimp only [gseq, seq, step]
    have hh := (lsc_refine_step V (seq n).ne (seq n).cl (seq n).cv (seq n).lsc
      (u (𝓢          n).1) (by positivity : 0 < (1 / 2 : ℝ) ^ ((𝓢          n).2 + 1))).choose_spec.choose_spec
    exact ⟨hh.1, hh.2.2.2.2.2.1, hh.2.2.2.2.2.2⟩
  have hanti : ∀ y, Antitone (fun n => (seq n).F y) := fun y =>
    antitone_nat_of_succ_le (fun n => (hstep_spec n).2.1 y)
  have hinter_ne : ∀ y, (⋂ n, (seq n).F y).Nonempty := by
    intro y
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (seq n).F y)
      (fun n => (hstep_spec n).2.1 y)
      (fun n => (seq n).ne y)
      ((seq 0).cl y).isCompact
      (fun n => (seq n).cl y)
  choose s hs_mem using hinter_ne
  have hs_in_n : ∀ y n, s y ∈ (seq n).F y := fun y n => mem_iInter.mp (hs_mem y) n
  have hs_in_0 : ∀ y, s y ∈ F₀ y := fun y => hs_in_n y 0
  have hcont_coord : ∀ k : ℕ, Continuous (fun y => (u k).toFun (s y)) := by
    intro k
    have hlim : TendstoUniformly (fun m y => gseq (𝓱        k m) y)
        (fun y => (u k).toFun (s y)) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine 𝔱.mpr                       ⟨N, fun m hm y => ?_⟩
      have hosc := (hstep_spec (𝓱        k m)).2.2 y (s y) (hs_in_n y (𝓱        k m + 1))
      simp only [𝔔              ] at hosc
      rw [𝓖           ]
      calc |(u k).toFun (s y) - gseq (𝓱        k m) y|
        ≤ (1 / 2 : ℝ) ^ (m + 1) := hosc
      _ ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      _ < ε := hN
    exact hlim.continuous (Filter.Frequently.of_forall fun m => (hstep_spec (𝓱        k m)).1)
  let Φ : X → (ℕ → ℝ) := fun x k => (u k).toFun x
  have hΦ_cont : Continuous Φ := continuous_pi (fun k => (u k).continuous_toFun)
  have hΦ_inj : 𝓰                  Φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨k, hk⟩ := hu_sep x y hne
    exact hk (congr_fun hxy k)
  have hΦ_emb : IsEmbedding Φ := (hΦ_cont.isClosedEmbedding hΦ_inj).isEmbedding
  have hcomp_cont : Continuous (Φ ∘ s) := continuous_pi hcont_coord
  exact ⟨s, hΦ_emb.continuous_iff.mpr hcomp_cont, hs_in_0⟩

private lemma exists_selection_homotopy_of_vanDeVel [Nontrivial X]
    (V : VanDeVelConvexity X)
    (x₀ : X) (H : I × X → X) (hH_cont : Continuous H)
    (hH₀ : ∀ x, H (0, x) = x₀) (hH₁ : ∀ x, H (1, x) = x) :
    ∃ (t₀ : I) (C : I → Set X),
      0 < (t₀ : ℝ) ∧
      (∀ t : I, (t : ℝ) < t₀ → C t ≠ 𝒰       ) ∧
      ∃ s : {t : I // t ≤ t₀} × X → X,
        Continuous s ∧
        (∀ x, s (⟨t₀, le_rfl⟩, x) = x) ∧
        (∀ t : {t : I // t ≤ t₀}, (t.1 : ℝ) < t₀ → ∀ x, s (t, x) ∈ C t.1) := by
  classical
  let K : I → Set X := fun t => (fun x => H (t, x)) '' 𝒰       
  let C : I → Set X := fun t => chull V (K t)
  have hC_ne : ∀ t, (C t).Nonempty := fun t => ⟨H (t, x₀), subset_chull V _ ⟨x₀, mem_univ _, rfl⟩⟩
  have hC_cl : ∀ t, IsClosed (C t) := fun t => isClosed_chull V _
  have hC_cv : ∀ t, C t ∈ V.convexSets := fun t => chull_mem V _
  have hC_cont : ∀ ε > 0, ∃ η > 0, ∀ t t' : I, dist t t' < η →
      C t' ⊆ Metric.thickening ε (C t) := by
    intro ε hε
    obtain ⟨δ, hδ, hcomp⟩ := chull_thickening V hε
    have hH_uc : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous hH_cont
    rw [Metric.uniformContinuous_iff] at hH_uc
    obtain ⟨η, hη, hηprop⟩ := hH_uc δ hδ
    refine ⟨η, hη, fun t t' htt' => ?_⟩
    have hKsub : K t' ⊆ Metric.thickening δ (C t) := by
      rintro _ ⟨x, _, rfl⟩
      rw [Metric.mem_thickening_iff]
      refine ⟨H (t, x), subset_chull V _ ⟨x, mem_univ _, rfl⟩, ?_⟩
      apply hηprop
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      rwa [dist_comm]
    exact (chull_mono V hKsub).trans (hcomp (C t) (hC_cv t))
  have hC0 : C 0 = {x₀} := by
    have hK0 : K 0 = {x₀} := by
      ext y; simp only [K, mem_image, mem_univ, true_and, mem_singleton_iff]
      constructor
      · rintro ⟨x, hx⟩; rw [← hx, hH₀ x]
      · intro hy; exact ⟨x₀, (hH₀ x₀).trans hy.symm⟩
    rw [show C 0 = chull V (K 0) from rfl, hK0]
    exact chull_eq_self V isClosed_singleton (V.singleton_mem x₀)
  have hC1 : C 1 = 𝒰        := by
    have hK1 : K 1 = 𝒰        := by
      ext y; simp only [K, mem_image, mem_univ, true_and, iff_true]; exact ⟨y, hH₁ y⟩
    rw [show C 1 = chull V (K 1) from rfl, hK1]
    exact Set.eq_univ_of_univ_subset (subset_chull V _)
  let T : Set ℝ := {r : ℝ | ∃ t : I, (t : ℝ) = r ∧ C t = 𝒰       }
  have hT_ne : T.Nonempty := ⟨1, 1, rfl, hC1⟩
  have hT_bdd : BddBelow T := ⟨0, by rintro r ⟨t, rfl, _⟩; exact t.2.1⟩
  let r₀ : ℝ := sInf T
  have hr₀_0 : 0 ≤ r₀ := le_csInf hT_ne (by rintro r ⟨t, rfl, _⟩; exact t.2.1)
  have hr₀_1 : r₀ ≤ 1 := csInf_le hT_bdd ⟨1, rfl, hC1⟩
  let t₀ : I := ⟨r₀, hr₀_0, hr₀_1⟩
  have hCt₀ : C t₀ = 𝒰        := by
    ext x
    simp only [mem_univ, iff_true]
    rw [← (hC_cl t₀).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨η, hη, hηprop⟩ := hC_cont ε hε
    obtain ⟨r, ⟨t, rfl, hCt⟩, hrt⟩ := (csInf_lt_iff hT_bdd hT_ne).mp (show r₀ < r₀ + η by linarith)
    have hdist : dist t₀ t < η := by
      have hge : r₀ ≤ (t : ℝ) := csInf_le hT_bdd ⟨t, rfl, hCt⟩
      change |(t₀ : ℝ) - (t : ℝ)| < η
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hx' : x ∈ Metric.thickening ε (C t₀) := hηprop t₀ t hdist (by rw [hCt]; trivial)
    exact Metric.mem_thickening_iff.mp hx'
  have ht₀_pos : 0 < (t₀ : ℝ) := by
    by_contra hle
    have h0 : t₀ = 0 := Subtype.ext (le_antisymm (not_lt.mp hle) hr₀_0)
    rw [h0, hC0] at hCt₀
    obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
    have h1 : x₁ = x₀ := by simpa using (hCt₀.symm.subset (mem_univ x₁))
    have h2 : x₂ = x₀ := by simpa using (hCt₀.symm.subset (mem_univ x₂))
    exact hne (h1.trans h2.symm)
  have hproper : ∀ t : I, (t : ℝ) < t₀ → C t ≠ 𝒰        := by
    intro t hlt hEq
    have hle : (t₀ : ℝ) ≤ (t : ℝ) := csInf_le hT_bdd ⟨t, rfl, hEq⟩
    linarith
  let Y := {t : I // t ≤ t₀} × X
  haveI : CompactSpace {t : I // t ≤ t₀} :=
    isCompact_iff_compactSpace.mp (isClosed_le continuous_id continuous_const).isCompact
  let F₀ : Y → Set X := fun y => if y.1.1 < t₀ then C y.1.1 else {y.2}
  have hF₀_ne : ∀ y : Y, (F₀ y).Nonempty := fun y => by
    dsimp only [F₀]; split_ifs; exact hC_ne _; exact Set.singleton_nonempty _
  have hF₀_cl : ∀ y : Y, IsClosed (F₀ y) := fun y => by
    dsimp only [F₀]; split_ifs; exact hC_cl _; exact isClosed_singleton
  have hF₀_cv : ∀ y : Y, F₀ y ∈ V.convexSets := fun y => by
    dsimp only [F₀]; split_ifs; exact hC_cv _; exact V.singleton_mem _
  have hF₀_lsc : IsLSC F₀ := by
    intro ⟨⟨t, ht⟩, x⟩ U hU ⟨z, hzF, hzU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    obtain ⟨η, hη, hηprop⟩ := hC_cont ε hε
    by_cases hlt : t < t₀
    · have hzC : z ∈ C t := by simpa [F₀, hlt] using hzF
      let W : Set Y := {y : Y | y.1.1 < t₀ ∧ dist y.1.1 t < η}
      have hW_open : IsOpen W :=
        (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
          (isOpen_lt ((continuous_subtype_val.comp continuous_fst).dist continuous_const) continuous_const)
      have hmem : (⟨t, ht⟩, x) ∈ W := ⟨hlt, by simpa using hη⟩
      refine ⟨W, hW_open.mem_nhds hmem, fun y hy => ?_⟩
      have hz' : z ∈ Metric.thickening ε (C y.1.1) := hηprop y.1.1 t hy.2 hzC
      obtain ⟨w, hwC, hzw⟩ := Metric.mem_thickening_iff.mp hz'
      exact ⟨w, by simpa [F₀, hy.1] using hwC, hball (by simpa [Metric.mem_ball, dist_comm] using hzw)⟩
    · have ht_eq : t = t₀ := le_antisymm ht (not_lt.mp hlt)
      have hzx : z = x := by simpa [F₀, hlt] using hzF
      subst hzx
      let W : Set Y := {y : Y | dist y.1.1 t₀ < η ∧ dist y.2 z < ε}
      have hW_open : IsOpen W :=
        (isOpen_lt ((continuous_subtype_val.comp continuous_fst).dist continuous_const) continuous_const).inter
          (isOpen_lt (continuous_snd.dist continuous_const) continuous_const)
      have hmem : (⟨t, ht⟩, z) ∈ W := ⟨by simpa [ht_eq] using hη, by simpa using hε⟩
      refine ⟨W, hW_open.mem_nhds hmem, fun y hy => ?_⟩
      by_cases hylt : y.1.1 < t₀
      · have hz' : z ∈ Metric.thickening ε (C y.1.1) :=
          hηprop y.1.1 t₀ hy.1 (by rw [hCt₀]; trivial)
        obtain ⟨w, hwC, hzw⟩ := Metric.mem_thickening_iff.mp hz'
        exact ⟨w, by simpa [F₀, hylt] using hwC, hball (by simpa [Metric.mem_ball, dist_comm] using hzw)⟩
      · exact ⟨y.2, by simpa [F₀, hylt], hball hy.2⟩
  obtain ⟨s, hs_cont, hs_mem⟩ := vanDeVel_selection V hF₀_ne hF₀_cl hF₀_cv hF₀_lsc
  refine ⟨t₀, C, ht₀_pos, hproper, s, hs_cont, ?_, ?_⟩
  · intro x
    have h := hs_mem (⟨t₀, le_rfl⟩, x)
    simpa [F₀] using h
  · intro t ht x
    have h := hs_mem (t, x)
    have ht' : t.1 < t₀ := ht
    simpa [F₀, ht'] using h

private lemma exists_selection_homotopy_of_hasVanDeVel {t : TopologicalSpace X}
    [Nontrivial X] (hcomp : @CompactSpace X t)
    (x₀ : X) (H : I × X → X) (hH_cont : @Continuous (I × X) X (@instTopologicalSpaceProd I X _ t) t H)
    (hH₀ : ∀ x, H (0, x) = x₀) (hH₁ : ∀ x, H (1, x) = x)
    (hconv : @HasVanDeVelConvexity X t) :
    ∃ (t₀ : I) (C : I → Set X),
      0 < (t₀ : ℝ) ∧
      (∀ s : I, (s : ℝ) < t₀ → C s ≠ 𝒰       ) ∧
      ∃ s : {r : I // r ≤ t₀} × X → X,
        @Continuous ({r : I // r ≤ t₀} × X) X (@instTopologicalSpaceProd _ X _ t) t s ∧
        (∀ x, s (⟨t₀, le_rfl⟩, x) = x) ∧
        (∀ r : {r : I // r ≤ t₀}, (r.1 : ℝ) < t₀ → ∀ x, s (r, x) ∈ C r.1) := by
  obtain ⟨m, hm, ⟨V⟩⟩ := hconv
  cases hm
  exact @exists_selection_homotopy_of_vanDeVel X m hcomp _ V x₀ H hH_cont hH₀ hH₁

private lemma exists_near_id_not_surj_of_vanDeVel [Nontrivial X]
    (x₀ : X) (H : I × X → X) (hH_cont : Continuous H)
    (hH₀ : ∀ x, H (0, x) = x₀) (hH₁ : ∀ x, H (1, x) = x)
    (hconv : HasVanDeVelConvexity X) :
    ∀ ε : ℝ, 0 < ε → ∃ f : X → X, Continuous f ∧ (∀ x, dist (f x) x < ε) ∧ ¬ 𝓏                   f := by
  obtain ⟨t₀, C, ht₀_pos, hproper, s, hs_cont, hs1, hs2⟩ :=
    exists_selection_homotopy_of_hasVanDeVel inferInstance x₀ H hH_cont hH₀ hH₁ hconv
  intro ε hε
  have : CompactSpace {t : I // t ≤ t₀} :=
    isCompact_iff_compactSpace.mp (isClosed_le continuous_id continuous_const).isCompact
  have hs_uc : UniformContinuous s := CompactSpace.uniformContinuous_of_continuous hs_cont
  rw [Metric.uniformContinuous_iff] at hs_uc
  obtain ⟨δ, hδ, hδprop⟩ := hs_uc ε hε
  let r : ℝ := max 0 ((t₀ : ℝ) - δ / 2)
  have hr0 : 0 ≤ r := le_max_left _ _
  have hrlt : r < (t₀ : ℝ) := max_lt ht₀_pos (by linarith)
  have hr1 : r ≤ 1 := hrlt.le.trans t₀.2.2
  let t : {t : I // t ≤ t₀} := ⟨⟨r, hr0, hr1⟩, hrlt.le⟩
  refine ⟨fun x => s (t, x), hs_cont.comp (continuous_const.prodMk continuous_id), ?_, ?_⟩
  · intro x
    nth_rw 2 [← hs1 x]
    apply hδprop
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    change |(r : ℝ) - (t₀ : ℝ)| < δ
    have hle : (t₀ : ℝ) - δ / 2 ≤ r := le_max_right _ _
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · intro hsurj
    apply hproper t.1 hrlt
    ext y
    simp only [mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := hsurj y
    exact hs2 t hrlt x

end VanDeVelSelection

/-! ### Phase B: Finite Simplicial Complexes are Metric ANRs and Locally Metric ARs -/

section SimplicialANR

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  induction hs using 𝓮                              with
  | singleton a =>
    simpa using hf a (𝓼                         a)
  | cons a t ha ht ih =>
    have h1 : Continuous (f a) := hf a (𝔂                    a t)
    have h2 : Continuous (fun x => t.inf' ht (fun i => f i x)) :=
      ih (fun i hi => hf i (𝓾                      hi))
    convert h1.min h2 using 1
    ext x
    exact 𝔯                (f := fun i => f i x) ht

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  induction hs using 𝓮                              with
  | singleton a =>
    simpa using hf a (𝓼                         a)
  | cons a t ha ht ih =>
    have h1 : Continuous (f a) := hf a (𝔂                    a t)
    have h2 : Continuous (fun x => t.sup' ht (fun i => f i x)) :=
      ih (fun i hi => hf i (𝓾                      hi))
    convert h1.max h2 using 1
    ext x
    exact 𝔤                (f := fun i => f i x) ht

private def isFace {m : ℕ} (K : Finset (Finset (Fin m))) (s : Finset (Fin m)) : Prop :=
  ∃ t ∈ K, s ⊆ t

private def polySet {m : ℕ} (K : Finset (Finset (Fin m))) : Set (Fin m → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∃ t ∈ K, ∀ i, w i ≠ 0 → i ∈ t}

private lemma isClosed_polySet {m : ℕ} (K : Finset (Finset (Fin m))) :
    IsClosed (polySet K) := by
  have heq : polySet K =
      ({w : Fin m → ℝ | ∀ i, 0 ≤ w i} ∩ {w : Fin m → ℝ | ∑ i, w i = 1}) ∩
      (⋃ t ∈ K, {w : Fin m → ℝ | ∀ i, i ∉ t → w i = 0}) := by
    ext w
    simp only [polySet, mem_inter_iff, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h2, t, ht, h3⟩
      exact ⟨⟨h1, h2⟩, t, ht, fun i hi => by_contra fun hne => hi (h3 i hne)⟩
    · rintro ⟨⟨h1, h2⟩, t, ht, h3⟩
      exact ⟨h1, h2, t, ht, fun i hne => by_contra fun hi => hne (h3 i hi)⟩
  rw [heq]
  have h1 : IsClosed {w : Fin m → ℝ | ∀ i, 0 ≤ w i} := by
    have : {w : Fin m → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ w i} := by
      ext w; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {w : Fin m → ℝ | ∑ i, w i = 1} :=
    isClosed_eq (continuous_finsetSum 𝒵           fun i _ => continuous_apply i) continuous_const
  have h3 : IsClosed (⋃ t ∈ K, {w : Fin m → ℝ | ∀ i, i ∉ t → w i = 0}) := by
    apply K.finite_toSet.isClosed_biUnion
    intro t _
    have : {w : Fin m → ℝ | ∀ i, i ∉ t → w i = 0} =
        ⋂ (i : Fin m) (_ : i ∉ t), {w : Fin m → ℝ | w i = 0} := by
      ext w; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  exact (h1.inter h2).inter h3

private lemma isCompact_polySet {m : ℕ} (K : Finset (Finset (Fin m))) :
    IsCompact (polySet K) := by
  have hsub : polySet K ⊆ 𝒰.pi        (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin m, w j := 𝒾                    (fun j _ => hw.1 j) (𝒜               i)
    _ = 1 := hw.2.1
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_polySet K) hsub

private lemma exists_nhd_retract_polySet {m : ℕ} (K : Finset (Finset (Fin m))) :
    ∃ (U : Set (Fin m → ℝ)) (hU : IsOpen U) (hsub : polySet K ⊆ U) (ρ : U → polySet K),
      Continuous ρ ∧ ∀ x : polySet K, ρ ⟨x.1, hsub x.2⟩ = x := by
  classical
  let nonFaces : Finset (Finset (Fin m)) := 𝒵.filter           (fun s => ¬ isFace K s)
  let S : Finset (Finset (Fin m)) := insert ∅ nonFaces
  have hSne : S.Nonempty := 𝔮                      ∅ nonFaces
  let minCoord : Finset (Fin m) → (Fin m → ℝ) → ℝ := fun s w =>
    if hs : s.Nonempty then s.inf' hs w else 0
  have hmin_cont : ∀ s, Continuous (minCoord s) := by
    intro s
    dsimp only [minCoord]
    split_ifs with hs
    · exact continuous_finset_inf' s hs (fun i (w : Fin m → ℝ) => w i) (fun i _ => continuous_apply i)
    · exact continuous_const
  let α : (Fin m → ℝ) → ℝ := fun w => S.sup' hSne (fun s => minCoord s w)
  have hα_cont : Continuous α :=
    continuous_finset_sup' S hSne (fun s w => minCoord s w) (fun s _ => hmin_cont s)
  have hα_nonneg : ∀ w, 0 ≤ α w := fun w => by
    have h0 : minCoord ∅ w ≤ α w := 𝔑              (fun s => minCoord s w) (𝔪                      ∅ nonFaces)
    simpa [minCoord] using h0
  have hα_zero : ∀ w ∈ polySet K, α w = 0 := by
    intro w hw
    apply le_antisymm _ (hα_nonneg w)
    rw [𝔣                 ]
    intro s hs
    rcases 𝓀.mp                 hs with rfl | hsnf
    · simp [minCoord]
    · have hnf : ¬ isFace K s := (𝒱.mp                 hsnf).2
      dsimp only [minCoord]
      split_ifs with hsne
      · obtain ⟨t, htK, hwt⟩ := hw.2.2
        have hnsub : ¬ s ⊆ t := fun hsub => hnf ⟨t, htK, hsub⟩
        obtain ⟨i, his, hit⟩ := 𝔨.mp                 hnsub
        have hwi0 : w i = 0 := by_contra fun hne => hit (hwt i hne)
        calc s.inf' hsne w ≤ w i := 𝓹              w his
        _ = 0 := hwi0
      · exact le_rfl
  let u : (Fin m → ℝ) → Fin m → ℝ := fun w i => max (w i - α w) 0
  have hu_cont : ∀ i, Continuous (fun w => u w i) := fun i =>
    ((continuous_apply i).sub hα_cont).max continuous_const
  have hu_nonneg : ∀ w i, 0 ≤ u w i := fun w i => le_max_right _ _
  let U : Set (Fin m → ℝ) := {w | 0 < ∑ i, u w i}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (continuous_finsetSum 𝒵           fun i _ => hu_cont i)
  have hsub : polySet K ⊆ U := by
    intro w hw
    have hu_eq : ∀ i, u w i = w i := fun i => by
      simp [u, hα_zero w hw, hw.1 i]
    show 0 < ∑ i, u w i
    simp [hu_eq, hw.2.1]
  have hρ_mem : ∀ w : U, (fun i => u w.1 i / ∑ j, u w.1 j) ∈ polySet K := by
    intro w
    have hsum_pos : 0 < ∑ j, u w.1 j := w.2
    refine ⟨fun i => div_nonneg (hu_nonneg w.1 i) hsum_pos.le, ?_, ?_⟩
    · simp_rw [div_eq_mul_inv]
      rw [← 𝓯             , mul_inv_cancel₀ hsum_pos.ne']
    · let supp : Finset (Fin m) := 𝒵.filter           (fun i => u w.1 i / ∑ j, u w.1 j ≠ 0)
      have hsupp_ne : supp.Nonempty := by
        by_contra hempty
        rw [𝔩                               ] at hempty
        have hall : ∀ i, u w.1 i = 0 := fun i => by
          have hi : i ∉ supp := by simp [hempty]
          simp only [supp, 𝒱                , 𝒜              , true_and, not_not,
            div_eq_zero_iff, hsum_pos.ne', or_false] at hi
          exact hi
        have h0 : ∑ j, u w.1 j = 0 := 𝔧                  fun i _ => hall i
        linarith
      have hface : isFace K supp := by
        by_contra hnf
        have hmemS : supp ∈ S := 𝔫                        (𝒱.mpr                 ⟨𝒜               _, hnf⟩)
        have hle : minCoord supp w.1 ≤ α w.1 := 𝔑              (fun s => minCoord s w.1) hmemS
        dsimp only [minCoord] at hle
        rw [dif_pos hsupp_ne] at hle
        obtain ⟨i, hi_mem, hi_eq⟩ := 𝔰                         hsupp_ne w.1
        have hwi_le : w.1 i ≤ α w.1 := by linarith
        have hui0 : u w.1 i = 0 := max_eq_right (sub_nonpos.mpr hwi_le)
        have hne : u w.1 i / ∑ j, u w.1 j ≠ 0 := (𝒱.mp                 hi_mem).2
        exact hne (by simp [hui0])
      obtain ⟨t, htK, hsub_t⟩ := hface
      exact ⟨t, htK, fun i hne => hsub_t (𝒱.mpr                 ⟨𝒜               i, hne⟩)⟩
  let ρ : U → polySet K := fun w => ⟨fun i => u w.1 i / ∑ j, u w.1 j, hρ_mem w⟩
  refine ⟨U, hU_open, hsub, ρ, ?_, ?_⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ((hu_cont i).comp continuous_subtype_val).div
      ((continuous_finsetSum 𝒵           fun j _ => hu_cont j).comp continuous_subtype_val)
      (fun w => ne_of_gt w.2)
  · intro x
    ext i
    change u x.1 i / ∑ j, u x.1 j = x.1 i
    have hu_eq : ∀ j, u x.1 j = x.1 j := fun j => by
      simp [u, hα_zero x.1 x.2, x.2.1 j]
    simp [hu_eq, x.2.2.1]

private lemma isMetricAR_of_contractible_open_in_anr {m : ℕ} {K : Finset (Finset (Fin m))}
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hXU : polySet K ⊆ U)
    (ρ : U → polySet K) (hρ_cont : Continuous ρ) (hρ_id : ∀ x : polySet K, ρ ⟨x.1, hXU x.2⟩ = x)
    {V : Set (polySet K)} (hV_open : IsOpen V)
    (v₀ : V) (H : I × V → V) (hH_cont : Continuous H)
    (hH₀ : ∀ v, H (0, v) = v₀) (hH₁ : ∀ v, H (1, v) = v) :
    IsMetricAR (ULift.{u} V) := by
  intro Y _ e he
  let ι : C(ULift.{u} V, Fin m → ℝ) :=
    ⟨fun v => v.down.1.1, continuous_subtype_val.comp (continuous_subtype_val.comp continuous_uliftDown)⟩
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension he ι
  let W₁ : Set (Fin m → ℝ) := {z : Fin m → ℝ | ∃ hz : z ∈ U, ρ ⟨z, hz⟩ ∈ V}
  have hW₁_open : IsOpen W₁ := by
    have hpre : IsOpen (ρ ⁻¹' V) := hV_open.preimage hρ_cont
    have heq : W₁ = Subtype.val '' (ρ ⁻¹' V) := by
      ext z
      simp only [W₁, mem_setOf_eq, mem_image, mem_preimage, Subtype.exists]
      exact ⟨fun ⟨hz, hv⟩ => ⟨z, hz, hv, rfl⟩, fun ⟨_, hz, hv, hzz⟩ => hzz ▸ ⟨hz, hv⟩⟩
    rw [heq]
    exact hU.isOpenMap_subtype_val _ hpre
  let W : Set Y := F ⁻¹' W₁
  have hW_open : IsOpen W := hW₁_open.preimage F.continuous
  have hrange_sub : 𝓠         e ⊆ W := by
    rintro _ ⟨v, rfl⟩
    have hFe : F (e v) = v.down.1.1 := by
      have := DFunLike.congr_fun hF v
      simpa [ι] using this
    show F (e v) ∈ W₁
    rw [hFe]
    refine ⟨hXU v.down.1.2, ?_⟩
    rw [hρ_id v.down.1]
    exact v.down.2
  have hdisj : Disjoint Wᶜ (𝓠         e) :=
    Set.disjoint_compl_left_iff_subset.mpr hrange_sub
  obtain ⟨ψ, hψ0, hψ1, hψIcc⟩ :=
    exists_continuous_zero_one_of_isClosed hW_open.isClosed_compl he.isClosed_range hdisj
  let φ : Y → I := fun y =>
    ⟨max 0 (min 1 (2 * ψ y - 1)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hφ_cont : Continuous φ :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min
      ((continuous_const.mul ψ.continuous).sub continuous_const))) _
  let g : W → V := fun y => ⟨ρ ⟨F y.1, y.2.1⟩, y.2.2⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk (hρ_cont.comp (Continuous.subtype_mk (F.continuous.comp continuous_subtype_val) _)) _
  classical
  let r : Y → ULift.{u} V := fun y =>
    if hy : y ∈ W then ULift.up (H (φ y, g ⟨y, hy⟩)) else ULift.up v₀
  refine ⟨r, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro y₀
    by_cases hy₀ : y₀ ∈ W
    · have hcont_on : ContinuousOn r W := by
        have hcomp : Continuous (fun y : W => ULift.up.{u} (H (φ y.1, g y))) :=
          continuous_uliftUp.comp (hH_cont.comp ((hφ_cont.comp continuous_subtype_val).prodMk hg_cont))
        rw [continuousOn_iff_continuous_restrict]
        convert hcomp using 1
        ext y
        simp [r, y.2]
      exact hcont_on.continuousAt (hW_open.mem_nhds hy₀)
    · let Z : Set Y := {y : Y | ψ y < 1 / 2}
      have hZ_open : IsOpen Z := isOpen_lt ψ.continuous continuous_const
      have hy₀Z : y₀ ∈ Z := by
        have h0 : ψ y₀ = 0 := hψ0 hy₀
        show ψ y₀ < 1 / 2
        linarith
      have hconst : Set.EqOn r (fun _ => ULift.up v₀) Z := by
        intro y hy
        dsimp only [r]
        split_ifs with hyW
        · have hφ0 : φ y = 0 := by
            ext
            change max 0 (min 1 (2 * ψ y - 1)) = 0
            have hlt : 2 * ψ y - 1 < 0 := by linarith [show ψ y < 1 / 2 from hy]
            have hmin : min 1 (2 * ψ y - 1) ≤ 0 := le_trans (min_le_right _ _) hlt.le
            exact max_eq_left hmin
          rw [hφ0, hH₀]
        · rfl
      have hcont_on : ContinuousOn r Z := continuousOn_const.congr hconst
      exact hcont_on.continuousAt (hZ_open.mem_nhds hy₀Z)
  · intro v
    have heW : e v ∈ W := hrange_sub ⟨v, rfl⟩
    dsimp only [r]
    rw [dif_pos heW]
    have hφ1 : φ (e v) = 1 := by
      ext
      change max 0 (min 1 (2 * ψ (e v) - 1)) = 1
      have h1 : ψ (e v) = 1 := hψ1 ⟨v, rfl⟩
      norm_num [h1]
    have hgv : g ⟨e v, heW⟩ = v.down := by
      ext1
      change ρ ⟨F (e v), heW.1⟩ = v.down.1
      have hFe : F (e v) = v.down.1.1 := by
        have := DFunLike.congr_fun hF v
        simpa [ι] using this
      have hsub_eq : (⟨F (e v), heW.1⟩ : U) = ⟨v.down.1.1, hXU v.down.1.2⟩ := Subtype.ext hFe
      rw [hsub_eq, hρ_id v.down.1]
    rw [hφ1, hH₁, hgv]

private lemma isMetricAR_of_homeomorph {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (h : A ≃ₜ B) (hA : IsMetricAR A) : IsMetricAR B := by
  intro Y _ e he
  have he' : IsClosedEmbedding (e ∘ h) := he.comp h.isClosedEmbedding
  obtain ⟨r, hr_cont, hr_inv⟩ := hA Y (e ∘ h) he'
  refine ⟨h ∘ r, h.continuous.comp hr_cont, fun b => ?_⟩
  change h (r (e b)) = b
  have hb := hr_inv (h.symm b)
  change r (e (h (h.symm b))) = h.symm b at hb
  simp only [Homeomorph.apply_symm_apply] at hb
  rw [hb, Homeomorph.apply_symm_apply]

private lemma isMetricAR_ulift_polySet {m : ℕ} {K : Finset (Finset (Fin m))}
    (x₀ : polySet K) (H : I × polySet K → polySet K) (hH_cont : Continuous H)
    (hH₀ : ∀ x, H (0, x) = x₀) (hH₁ : ∀ x, H (1, x) = x) :
    IsMetricAR (ULift.{u} (polySet K)) := by
  obtain ⟨U, hU, hXU, ρ, hρ_cont, hρ_id⟩ := exists_nhd_retract_polySet K
  let e : ULift.{u} (𝒰        : Set (polySet K)) ≃ₜ ULift.{u} (polySet K) :=
    { toFun := fun v => ULift.up v.down.1
      invFun := fun v => ULift.up ⟨v.down, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_uliftUp.comp (continuous_subtype_val.comp continuous_uliftDown)
      continuous_invFun := continuous_uliftUp.comp (Continuous.subtype_mk continuous_uliftDown _) }
  apply isMetricAR_of_homeomorph e
  refine isMetricAR_of_contractible_open_in_anr hU hXU ρ hρ_cont hρ_id isOpen_univ
    ⟨x₀, mem_univ _⟩ (fun tv => ⟨H (tv.1, tv.2.1), mem_univ _⟩) ?_ ?_ ?_
  · exact Continuous.subtype_mk (hH_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  · intro v; ext1; exact hH₀ v.1
  · intro v; ext1; exact hH₁ v.1

private lemma isLocallyMetricAR_ulift_polySet {m : ℕ} (K : Finset (Finset (Fin m))) :
    IsLocallyMetricAR (ULift.{u} (polySet K)) := by
  obtain ⟨U, hU, hXU, ρ, hρ_cont, hρ_id⟩ := exists_nhd_retract_polySet K
  intro x W hW hxW
  let W₀ : Set (polySet K) := ULift.up ⁻¹' W
  have hW₀_open : IsOpen W₀ := hW.preimage continuous_uliftUp
  have hx₀W₀ : x.down ∈ W₀ := hxW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW₀_open x.down hx₀W₀
  let V₀ : Set (polySet K) :=
    {w : polySet K | (∀ i, x.down.1 i ≠ 0 → 0 < w.1 i) ∧ dist w x.down < r}
  have hV₀_open : IsOpen V₀ := by
    have h1 : IsOpen {w : polySet K | ∀ i, x.down.1 i ≠ 0 → 0 < w.1 i} := by
      have : {w : polySet K | ∀ i, x.down.1 i ≠ 0 → 0 < w.1 i} =
          ⋂ (i : Fin m) (_ : x.down.1 i ≠ 0), {w : polySet K | 0 < w.1 i} := by
        ext w; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
        isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
    have h2 : IsOpen {w : polySet K | dist w x.down < r} := Metric.isOpen_ball
    exact h1.inter h2
  have hx₀V₀ : x.down ∈ V₀ :=
    ⟨fun i hne => lt_of_le_of_ne (x.down.2.1 i) hne.symm, by simpa using hr⟩
  let V : Set (ULift.{u} (polySet K)) := ULift.down ⁻¹' V₀
  have hV_open : IsOpen V := hV₀_open.preimage continuous_uliftDown
  have hxV : x ∈ V := hx₀V₀
  have hVW : V ⊆ W := fun y hy => hball hy.2
  have hH_mem : ∀ (tv : I × V₀),
      (fun i => (1 - (tv.1 : ℝ)) * x.down.1 i + (tv.1 : ℝ) * tv.2.1.1 i) ∈ polySet K := by
    rintro ⟨t, ⟨w, hwV⟩⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (x.down.2.1 i)) (mul_nonneg ht0 (w.2.1 i)), ?_, ?_⟩
    · simp only [𝓇                     , ← 𝓍             , x.down.2.2.1, w.2.2.1]
      ring
    · obtain ⟨f, hfK, hwf⟩ := w.2.2.2
      refine ⟨f, hfK, fun i hne => ?_⟩
      apply hwf i
      intro hwi0
      by_cases hxi0 : x.down.1 i = 0
      · exact hne (by simp [hxi0, hwi0])
      · have hpos : 0 < w.1 i := hwV.1 i hxi0
        linarith
  have hH_inV : ∀ (tv : I × V₀),
      (⟨fun i => (1 - (tv.1 : ℝ)) * x.down.1 i + (tv.1 : ℝ) * tv.2.1.1 i, hH_mem tv⟩ : polySet K) ∈ V₀ := by
    rintro ⟨t, ⟨w, hwV⟩⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    refine ⟨fun i hxi => ?_, ?_⟩
    · have hxp : 0 < x.down.1 i := lt_of_le_of_ne (x.down.2.1 i) hxi.symm
      have hwp : 0 < w.1 i := hwV.1 i hxi
      have hmin : 0 < min (x.down.1 i) (w.1 i) := lt_min hxp hwp
      calc 0 < min (x.down.1 i) (w.1 i) := hmin
      _ = (1 - (t : ℝ)) * min (x.down.1 i) (w.1 i) + (t : ℝ) * min (x.down.1 i) (w.1 i) := by ring
      _ ≤ (1 - (t : ℝ)) * x.down.1 i + (t : ℝ) * w.1 i :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (min_le_right _ _) ht0)
    · change dist (fun i => (1 - (t : ℝ)) * x.down.1 i + (t : ℝ) * w.1 i) x.down.1 < r
      rw [dist_pi_lt_iff hr]
      intro i
      rw [𝓖           ]
      have heq : (1 - (t : ℝ)) * x.down.1 i + (t : ℝ) * w.1 i - x.down.1 i =
          (t : ℝ) * (w.1 i - x.down.1 i) := by ring
      rw [heq, abs_mul, abs_of_nonneg ht0]
      have hwi : |w.1 i - x.down.1 i| < r := by
        have hlt : dist w.1 x.down.1 < r := hwV.2
        rw [dist_pi_lt_iff hr] at hlt
        simpa [𝓖           ] using hlt i
      calc (t : ℝ) * |w.1 i - x.down.1 i| ≤ 1 * |w.1 i - x.down.1 i| :=
        mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
      _ = |w.1 i - x.down.1 i| := one_mul _
      _ < r := hwi
  let H : I × V₀ → V₀ := fun tv => ⟨⟨_, hH_mem tv⟩, hH_inV tv⟩
  have hH_cont : Continuous H := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    have ht : Continuous (fun tv : I × V₀ => (tv.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hw : Continuous (fun tv : I × V₀ => tv.2.1.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul hw)
  have hAR₀ : IsMetricAR (ULift.{u} V₀) :=
    isMetricAR_of_contractible_open_in_anr hU hXU ρ hρ_cont hρ_id hV₀_open ⟨x.down, hx₀V₀⟩ H hH_cont
      (fun v => by ext i; simp [H]) (fun v => by ext i; simp [H])
  let e : ULift.{u} V₀ ≃ₜ V :=
    { toFun := fun v => ⟨ULift.up v.down.1, v.down.2⟩
      invFun := fun v => ULift.up ⟨v.1.down, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (continuous_uliftUp.comp (continuous_subtype_val.comp continuous_uliftDown)) _
      continuous_invFun := continuous_uliftUp.comp (Continuous.subtype_mk (continuous_uliftDown.comp continuous_subtype_val) _) }
  exact ⟨V, hV_open, hxV, hVW, isMetricAR_of_homeomorph e hAR₀⟩

end SimplicialANR

/-! ### Phase C: Brouwer No-Vanishing via Complex.exp Lifting and Bridge-Free Epsilon-Surjectivity -/

section BridgeFreeSurj

private lemma no_nonvanishing_near_id_polar
    {R : ℝ} (hR : 0 < R) {c : ℂ} (hc : ‖c‖ < R)
    (h : I × I → ℂ) (hh_cont : Continuous h)
    (hh_0 : ∀ s₁ s₂, h (0, s₁) = h (0, s₂))
    (hh_per : ∀ r, h (r, 1) = h (r, 0))
    (hh_ne : ∀ rs, h rs ≠ c)
    (hh_near : ∀ s : I, ‖h (1, s) - (R : ℂ) * 𝒩           (2 * Real.pi * Complex.I * (s : ℝ))‖ < R - ‖c‖) :
    False := by
  let e : I → ℂ := fun s => (R : ℂ) * 𝒩           (2 * Real.pi * Complex.I * (s : ℝ))
  have he_cont : Continuous e :=
    continuous_const.mul (𝓌.comp                     
      (continuous_const.mul (𝒲.comp                         continuous_subtype_val)))
  have he_norm : ∀ s, ‖e s‖ = R := by
    intro s
    simp only [e, norm_mul, 𝒶                , 𝒸               , abs_of_pos hR]
    have h1 : ‖𝒩           (2 * Real.pi * Complex.I * (s : ℝ))‖ = 1 := by
      have : (2 * Real.pi * Complex.I * (s : ℝ) : ℂ) = ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, 𝓆                            ]
    rw [h1, mul_one]
  have he_01 : e 1 = e 0 := by
    change (R : ℂ) * 𝒩           (2 * Real.pi * Complex.I * (1 : ℝ)) =
      (R : ℂ) * 𝒩           (2 * Real.pi * Complex.I * (0 : ℝ))
    simp [𝓽                       ]
  let Hfun : I × I → ℂ := fun ts =>
    if (ts.1 : ℝ) ≤ 1 / 3 then
      e ts.2 - ((3 * (ts.1 : ℝ) : ℝ) : ℂ) * c
    else if (ts.1 : ℝ) ≤ 2 / 3 then
      (e ts.2 - c) + ((3 * (ts.1 : ℝ) - 1 : ℝ) : ℂ) * (h (1, ts.2) - e ts.2)
    else
      h (⟨max 0 (min 1 (3 - 3 * (ts.1 : ℝ))), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ts.2) - c
  have hHfun_ne : ∀ ts, Hfun ts ≠ 0 := by
    rintro ⟨t, s⟩
    dsimp only [Hfun]
    split_ifs with h1 h2
    · intro h0
      have heq : e s = ((3 * (t : ℝ) : ℝ) : ℂ) * c := sub_eq_zero.mp h0
      have hnorm : R = 3 * (t : ℝ) * ‖c‖ := by
        have := congrArg norm heq
        rw [he_norm s, norm_mul, 𝒶                , 𝒸               ,
          abs_of_nonneg (mul_nonneg (by norm_num) t.2.1)] at this
        exact this
      have hle : 3 * (t : ℝ) * ‖c‖ ≤ 1 * ‖c‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c)
      linarith
    · intro h0
      have hge : R - ‖c‖ ≤ ‖e s - c‖ := by
        have := norm_sub_norm_le (e s) c
        rwa [he_norm s] at this
      have hlt : ‖((3 * (t : ℝ) - 1 : ℝ) : ℂ) * (h (1, s) - e s)‖ < R - ‖c‖ := by
        rw [norm_mul, 𝒶                , 𝒸               , abs_of_nonneg (by linarith)]
        calc (3 * (t : ℝ) - 1) * ‖h (1, s) - e s‖
          ≤ 1 * ‖h (1, s) - e s‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = ‖h (1, s) - e s‖ := one_mul _
        _ < R - ‖c‖ := hh_near s
      have heq : e s - c = -(((3 * (t : ℝ) - 1 : ℝ) : ℂ) * (h (1, s) - e s)) :=
        eq_neg_of_add_eq_zero_left h0
      have hnorm := congrArg norm heq
      rw [norm_neg] at hnorm
      linarith
    · exact sub_ne_zero.mpr (hh_ne _)
  have hHfun_cont : Continuous Hfun := by
    let S₁ : Set (I × I) := {ts | (ts.1 : ℝ) ≤ 1 / 3}
    let S₂ : Set (I × I) := {ts | 1 / 3 ≤ (ts.1 : ℝ) ∧ (ts.1 : ℝ) ≤ 2 / 3}
    let S₃ : Set (I × I) := {ts | 2 / 3 ≤ (ts.1 : ℝ)}
    have hS₁_cl : IsClosed S₁ := isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    have hS₂_cl : IsClosed S₂ :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
    have hS₃_cl : IsClosed S₃ := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
    let f₁ : I × I → ℂ := fun ts => e ts.2 - ((3 * (ts.1 : ℝ) : ℝ) : ℂ) * c
    let f₂ : I × I → ℂ := fun ts => (e ts.2 - c) + ((3 * (ts.1 : ℝ) - 1 : ℝ) : ℂ) * (h (1, ts.2) - e ts.2)
    let f₃ : I × I → ℂ := fun ts =>
      h (⟨max 0 (min 1 (3 - 3 * (ts.1 : ℝ))), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ts.2) - c
    have hf₁_cont : Continuous f₁ :=
      (he_cont.comp continuous_snd).sub
        ((𝒲.comp                         (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul continuous_const)
    have hf₂_cont : Continuous f₂ :=
      ((he_cont.comp continuous_snd).sub continuous_const).add
        ((𝒲.comp                         ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
          ((hh_cont.comp (continuous_const.prodMk continuous_snd)).sub (he_cont.comp continuous_snd)))
    have hf₃_cont : Continuous f₃ := by
      have harg : Continuous (fun ts : I × I =>
          (⟨max 0 (min 1 (3 - 3 * (ts.1 : ℝ))), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ : I)) :=
        Continuous.subtype_mk (continuous_const.max (continuous_const.min
          (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))))) _
      exact (hh_cont.comp (harg.prodMk continuous_snd)).sub continuous_const
    have h1 : ContinuousOn Hfun S₁ := hf₁_cont.continuousOn.congr (fun ts hts => by
      have hle : (ts.1 : ℝ) ≤ 1 / 3 := hts
      dsimp only [Hfun, f₁]
      rw [if_pos hle])
    have h2 : ContinuousOn Hfun S₂ := hf₂_cont.continuousOn.congr (fun ts hts => by
      dsimp only [Hfun, f₂]
      split_ifs with hle1 hle2
      · have heq : (ts.1 : ℝ) = 1 / 3 := le_antisymm hle1 hts.1
        simp [heq]
      · rfl
      · exact absurd hts.2 hle2)
    have h3 : ContinuousOn Hfun S₃ := hf₃_cont.continuousOn.congr (fun ts hts => by
      dsimp only [Hfun, f₃]
      split_ifs with hle1 hle2
      · linarith [show (2 / 3 : ℝ) ≤ (ts.1 : ℝ) from hts]
      · have heq : (ts.1 : ℝ) = 2 / 3 := le_antisymm hle2 hts
        have hsub : (⟨max 0 (min 1 (3 - 3 * (ts.1 : ℝ))), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ : I) = 1 := by
          ext; norm_num [heq]
        rw [hsub]
        have h31 : (3 * (ts.1 : ℝ) - 1 : ℝ) = 1 := by linarith
        rw [h31]; push_cast; ring
      · rfl)
    have h12 : ContinuousOn Hfun (S₁ ∪ S₂) := h1.union_of_isClosed h2 hS₁_cl hS₂_cl
    have h123 : ContinuousOn Hfun ((S₁ ∪ S₂) ∪ S₃) := h12.union_of_isClosed h3 (hS₁_cl.union hS₂_cl) hS₃_cl
    have huniv : (S₁ ∪ S₂) ∪ S₃ = 𝒰        := by
      ext ⟨t, s⟩
      simp only [S₁, S₂, S₃, mem_union, mem_setOf_eq, mem_univ, iff_true]
      rcases le_total (t : ℝ) (1 / 3) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_total (t : ℝ) (2 / 3) with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    rw [huniv] at h123
    exact continuousOn_univ.mp h123
  let H : C(I × I, {w : ℂ // w ≠ 0}) :=
    ⟨fun ts => ⟨Hfun ts, hHfun_ne ts⟩, Continuous.subtype_mk hHfun_cont _⟩
  let f₀ : C(I, ℂ) :=
    ⟨fun s => (𝔈        R : ℂ) + 2 * Real.pi * Complex.I * (s : ℝ),
      continuous_const.add (continuous_const.mul (𝒲.comp                         continuous_subtype_val))⟩
  have hH₀ : ∀ s : I, H (0, s) = ⟨𝒩           (f₀ s), 𝔞                   _⟩ := by
    intro s
    ext1
    change Hfun (0, s) = 𝒩           ((𝔈        R : ℂ) + 2 * Real.pi * Complex.I * (s : ℝ))
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    have hle : ((0 : I) : ℝ) ≤ 1 / 3 := by rw [h0]; norm_num
    dsimp only [Hfun]
    rw [if_pos hle, h0]
    simp only [mul_zero, 𝔄                  , zero_mul, sub_zero, e]
    rw [𝔟              , ← 𝔜                 , 𝔳            hR]
  let Hlift : C(I × I, ℂ) := 𝓐.liftHomotopy                         H f₀ hH₀
  have hHlift_exp : ∀ ts, 𝒩           (Hlift ts) = Hfun ts := fun ts => by
    have := congr_fun (𝓐.liftHomotopy_lifts                         H f₀ hH₀) ts
    exact congrArg Subtype.val this
  have hHlift_0 : ∀ s, Hlift (0, s) = f₀ s := 𝓐.liftHomotopy_zero                         H f₀ hH₀
  have hHfun_per : ∀ t, Hfun (t, 1) = Hfun (t, 0) := by
    intro t
    dsimp only [Hfun]
    split_ifs <;> simp [he_01, hh_per]
  let d : I → ℝ := fun t => (Hlift (t, 1) - Hlift (t, 0)).im / (2 * Real.pi)
  have hd_cont : Continuous d :=
    (𝔡.comp                     ((Hlift.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (Hlift.continuous.comp (continuous_id.prodMk continuous_const)))).div_const _
  have hd_int : ∀ t : I, ∃ k : ℤ, d t = (k : ℝ) := by
    intro t
    have hexp : 𝒩           (Hlift (t, 1)) = 𝒩           (Hlift (t, 0)) := by
      rw [hHlift_exp, hHlift_exp, hHfun_per]
    obtain ⟨k, hk⟩ := 𝓲.mp                                 hexp
    refine ⟨k, ?_⟩
    have hsub : Hlift (t, 1) - Hlift (t, 0) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination hk
    have him : (Hlift (t, 1) - Hlift (t, 0)).im = (k : ℝ) * (2 * Real.pi) := by
      rw [hsub]
      simp [𝔐             , 𝔚                , 𝔛                ]
    dsimp only [d]
    rw [him, mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  have hd0 : d 0 = 1 := by
    dsimp only [d]
    rw [hHlift_0 1, hHlift_0 0]
    have h1r : ((1 : I) : ℝ) = 1 := rfl
    have h0r : ((0 : I) : ℝ) = 0 := rfl
    change (((𝔈        R : ℂ) + 2 * Real.pi * Complex.I * ((1 : I) : ℝ)) -
      ((𝔈        R : ℂ) + 2 * Real.pi * Complex.I * ((0 : I) : ℝ))).im / (2 * Real.pi) = 1
    rw [h1r, h0r]
    simp only [𝔇                 , mul_one, 𝔄                  , mul_zero, add_zero, add_sub_cancel_left]
    have him : (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by
      simp [𝔐             ]
    rw [him, div_self (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  have hd1 : d 1 = 0 := by
    have hconst : Hlift (1, 1) = Hlift (1, 0) := by
      apply 𝓐.const_of_comp                         (Hlift.continuous.comp (continuous_const.prodMk continuous_id))
      intro s₁ s₂
      ext1
      change 𝒩           (Hlift (1, s₁)) = 𝒩           (Hlift (1, s₂))
      rw [hHlift_exp, hHlift_exp]
      have h1r : ((1 : I) : ℝ) = 1 := rfl
      have h1 : ¬ ((1 : I) : ℝ) ≤ 1 / 3 := by rw [h1r]; norm_num
      have h2 : ¬ ((1 : I) : ℝ) ≤ 2 / 3 := by rw [h1r]; norm_num
      dsimp only [Hfun]
      rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
      have h0 : (⟨max 0 (min 1 (3 - 3 * ((1 : I) : ℝ))), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ : I) = 0 := by
        ext; change max 0 (min 1 (3 - 3 * (1 : ℝ))) = 0; norm_num
      rw [h0, hh_0 s₁ s₂]
    simp [d, hconst]
  have hord : 𝔒                (d '' 𝒰       ) :=
    (isPreconnected_univ.image d hd_cont.continuousOn).ordConnected
  have hhalf : (1 / 2 : ℝ) ∈ d '' 𝒰        :=
    hord.out ⟨1, mem_univ _, hd1⟩ ⟨0, mem_univ _, hd0⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨t, _, ht⟩ := hhalf
  obtain ⟨k, hk⟩ := hd_int t
  have h2k : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have h2k' : (2 * k : ℤ) = 1 := by exact_mod_cast h2k
  omega

private structure LinkCycle {m : ℕ} (K : Finset (Finset (Fin m))) (v : Fin m) where
  len : ℕ
  hlen : 3 ≤ len
  vert : Fin len → Fin m
  hinj : 𝓰                  vert
  hnotv : ∀ j, vert j ≠ v
  hedge : ∀ j : Fin len,
    ({v, vert j, vert ⟨(j.1 + 1) % len, 𝒢          _ (by omega)⟩} : Finset (Fin m)) ∈ K

private def hatFn (L : ℕ) (j : Fin L) (t : ℝ) : ℝ :=
  if j.1 = 0 then
    max 0 (1 - t) + max 0 (t - ((L : ℝ) - 1))
  else
    max 0 (1 - |t - (j.1 : ℝ)|)

private lemma continuous_hatFn (L : ℕ) (j : Fin L) : Continuous (hatFn L j) := by
  change Continuous (fun t => if j.1 = 0 then
    max 0 (1 - t) + max 0 (t - ((L : ℝ) - 1))
  else
    max 0 (1 - |t - (j.1 : ℝ)|))
  split_ifs
  · exact (continuous_const.max (continuous_const.sub continuous_id)).add
      (continuous_const.max (continuous_id.sub continuous_const))
  · exact continuous_const.max (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const)))

private lemma hatFn_nonneg (L : ℕ) (j : Fin L) (t : ℝ) : 0 ≤ hatFn L j t := by
  dsimp only [hatFn]
  split_ifs
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · exact le_max_left _ _

private lemma hatFn_sector {L : ℕ} (hL : 3 ≤ L) {t : ℝ} {k : ℕ} (hk : k < L)
    (ht1 : (k : ℝ) ≤ t) (ht2 : t ≤ (k : ℝ) + 1) :
    let j₁ : Fin L := ⟨k, hk⟩
    let j₂ : Fin L := ⟨(k + 1) % L, 𝒢          _ (by omega)⟩
    hatFn L j₁ t = (k : ℝ) + 1 - t ∧
    hatFn L j₂ t = t - (k : ℝ) ∧
    ∀ j : Fin L, j ≠ j₁ → j ≠ j₂ → hatFn L j t = 0 := by
  intro j₁ j₂
  have hLreal : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hne12 : j₁ ≠ j₂ := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [j₁, j₂] at hval
    by_cases hlast : k + 1 = L
    · rw [hlast, 𝒽           ] at hval; omega
    · rw [𝒞                (by omega)] at hval; omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [hatFn, j₁]
    split_ifs with hk0
    · subst hk0
      simp only [𝓿            , zero_add] at ht1 ht2 ⊢
      have h1 : max (0 : ℝ) (1 - t) = 1 - t := max_eq_right (by linarith)
      have h2 : max (0 : ℝ) (t - ((L : ℝ) - 1)) = 0 := max_eq_left (by linarith)
      rw [h1, h2, add_zero]
    · have habs : |t - (k : ℝ)| = t - (k : ℝ) := abs_of_nonneg (by linarith)
      rw [habs]
      have hle : (0 : ℝ) ≤ 1 - (t - (k : ℝ)) := by linarith
      rw [max_eq_right hle]; ring
  · dsimp only [hatFn, j₂]
    split_ifs with hmod0
    · have hlast : k + 1 = L := by
        by_contra hne
        rw [𝒞                (by omega)] at hmod0
        omega
      have hkreal : (k : ℝ) = (L : ℝ) - 1 := by
        have : (k : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hlast
        linarith
      have h1 : max (0 : ℝ) (1 - t) = 0 := max_eq_left (by linarith)
      have h2 : max (0 : ℝ) (t - ((L : ℝ) - 1)) = t - (k : ℝ) := by
        rw [← hkreal]; exact max_eq_right (by linarith)
      rw [h1, h2, zero_add]
    · have hlt : k + 1 < L := by
        by_contra hge
        have heq : k + 1 = L := by omega
        rw [heq, 𝒽           ] at hmod0
        exact hmod0 rfl
      have hmod : ((k + 1) % L : ℕ) = k + 1 := 𝒞                hlt
      rw [hmod]
      push_cast
      have habs : |t - ((k : ℝ) + 1)| = (k : ℝ) + 1 - t := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [habs]
      have hle : (0 : ℝ) ≤ 1 - ((k : ℝ) + 1 - t) := by linarith
      rw [max_eq_right hle]; ring
  · intro j hj1 hj2
    have hj_ne_k : j.1 ≠ k := fun h => hj1 (Fin.ext h)
    have hj_ne_k1 : j.1 ≠ (k + 1) % L := fun h => hj2 (Fin.ext h)
    dsimp only [hatFn]
    split_ifs with hj0
    · have hkpos : 1 ≤ k := by omega
      have hkle : k + 1 < L := by
        by_contra hge
        have heq : k + 1 = L := by omega
        rw [heq, 𝒽           ] at hj_ne_k1
        exact hj_ne_k1 hj0
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
      have hk2 : (k : ℝ) + 1 ≤ (L : ℝ) - 1 := by
        have : k + 2 ≤ L := by omega
        have : (k : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast this
        linarith
      have h1 : max (0 : ℝ) (1 - t) = 0 := max_eq_left (by linarith)
      have h2 : max (0 : ℝ) (t - ((L : ℝ) - 1)) = 0 := max_eq_left (by linarith)
      rw [h1, h2, add_zero]
    · have hj_ne_succ : j.1 ≠ k + 1 := by
        intro heq
        by_cases hlt : k + 1 < L
        · rw [𝒞                hlt] at hj_ne_k1; exact hj_ne_k1 heq
        · omega
      have hcases : j.1 + 1 ≤ k ∨ k + 2 ≤ j.1 := by omega
      rcases hcases with hle | hge
      · have hler : (j.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hle
        have habs : 1 ≤ |t - (j.1 : ℝ)| := by
          rw [abs_of_nonneg (by linarith)]; linarith
        exact max_eq_left (by linarith)
      · have hger : (k : ℝ) + 2 ≤ (j.1 : ℝ) := by exact_mod_cast hge
        have habs : 1 ≤ |t - (j.1 : ℝ)| := by
          rw [abs_of_nonpos (by linarith)]; linarith
        exact max_eq_left (by linarith)

private lemma exists_sector {L : ℕ} (hL : 0 < L) {t : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ (L : ℝ)) :
    ∃ k : ℕ, k < L ∧ (k : ℝ) ≤ t ∧ t ≤ (k : ℝ) + 1 := by
  by_cases htop : t = (L : ℝ)
  · refine ⟨L - 1, by omega, ?_, ?_⟩
    · have : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [𝓛            (by omega), 𝓜           ]
      linarith
    · have : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by
        rw [𝓛            (by omega), 𝓜           ]; ring
      linarith
  · have hlt : t < (L : ℝ) := lt_of_le_of_ne htL htop
    refine ⟨𝔀         t, ?_, 𝔘            ht0, (𝔉                    t).le⟩
    exact (Nat.floor_lt ht0).mpr hlt

private def LinkSet {m : ℕ} (K : Finset (Finset (Fin m))) (v : Fin m) : Set (Fin m → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧ u v = 0 ∧ ∃ t ∈ K, v ∈ t ∧ ∀ i, u i ≠ 0 → i ∈ t}

private lemma exp_two_pi_I_mul_eq_iff (a b : ℝ) :
    𝒩           (2 * Real.pi * Complex.I * (a : ℂ)) =
      𝒩           (2 * Real.pi * Complex.I * (b : ℂ)) ↔ ∃ k : ℤ, a - b = (k : ℝ) := by
  rw [𝓲                                ]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hsub : 2 * (Real.pi : ℂ) * Complex.I * ((a - b : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; linear_combination hk
    have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hcast : ((a - b : ℝ) : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hne
      linear_combination hsub
    exact_mod_cast hcast
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hcast : ((a : ℂ) - (b : ℂ)) = (k : ℂ) := by exact_mod_cast hk
    linear_combination 2 * (Real.pi : ℂ) * Complex.I * hcast

private lemma linkCycle_local_eps {m : ℕ} {K : Finset (Finset (Fin m))}
    (hdim2 : ∀ t ∈ K, t.card = 3)
    {v : Fin m} (C : LinkCycle K v) :
    let c0 := C.vert ⟨0, 𝓅                  (by norm_num) C.hlen⟩
    let c1 := C.vert ⟨1, 𝓅                  (by norm_num) C.hlen⟩
    ∃ ε : ℝ, 0 < ε ∧ ∀ (f : polySet K → polySet K), Continuous f →
      (∀ x, dist (f x) x < ε) →
      ∀ (p : polySet K), (1 / 3 : ℝ) ≤ p.1 v →
        (p.1 v = 1 ∨ (p.1 v < 1 ∧ p.1 v + p.1 c0 = 1) ∨
          (p.1 v < 1 ∧ 0 < p.1 c0 ∧ 0 < p.1 c1 ∧ p.1 v + p.1 c0 + p.1 c1 = 1)) →
        p ∈ 𝓠         f := by
  classical
  let L := C.len
  have hL : 3 ≤ L := C.hlen
  have hLpos : 0 < L := by omega
  have hLr : (0 : ℝ) < (L : ℝ) := by positivity
  let j0 : Fin L := ⟨0, by omega⟩
  let j1 : Fin L := ⟨1, by omega⟩
  let jlast : Fin L := ⟨L - 1, by omega⟩
  let c0 : Fin m := C.vert j0
  let c1 : Fin m := C.vert j1
  let clast : Fin m := C.vert jlast
  have hc01 : c0 ≠ c1 := fun h => by
    have := C.hinj h; simp [j0, j1] at this
  have hc0last : c0 ≠ clast := fun h => by
    have := C.hinj h; have hval := congrArg Fin.val this; simp [j0, jlast] at hval; omega
  -- Construct disk embedding emb : I × I → polySet K
  let embC : I → Fin m → ℝ := fun s i =>
    ∑ j : Fin L, hatFn L j ((s : ℝ) * (L : ℝ)) * (if i = C.vert j then 1 else 0)
  have hembC_cont : Continuous embC :=
    continuous_pi fun i => continuous_finsetSum 𝒵           fun j _ =>
      ((continuous_hatFn L j).comp ((continuous_subtype_val).mul continuous_const)).mul continuous_const
  have hembC_eval : ∀ (s : I),
      ∃ k : ℕ, ∃ hk : k < L, (k : ℝ) ≤ (s : ℝ) * (L : ℝ) ∧ (s : ℝ) * (L : ℝ) ≤ (k : ℝ) + 1 ∧
        let j₁ : Fin L := ⟨k, hk⟩
        let j₂ : Fin L := ⟨(k + 1) % L, 𝒢          _ hLpos⟩
        ∀ i, embC s i =
          ((k : ℝ) + 1 - (s : ℝ) * (L : ℝ)) * (if i = C.vert j₁ then 1 else 0) +
          ((s : ℝ) * (L : ℝ) - (k : ℝ)) * (if i = C.vert j₂ then 1 else 0) := by
    intro s
    have ht0 : 0 ≤ (s : ℝ) * (L : ℝ) := mul_nonneg s.2.1 hLr.le
    have htL : (s : ℝ) * (L : ℝ) ≤ (L : ℝ) := by
      calc (s : ℝ) * (L : ℝ) ≤ 1 * (L : ℝ) := mul_le_mul_of_nonneg_right s.2.2 hLr.le
      _ = (L : ℝ) := one_mul _
    obtain ⟨k, hk, ht1, ht2⟩ := exists_sector hLpos ht0 htL
    refine ⟨k, hk, ht1, ht2, fun i => ?_⟩
    have hsec := hatFn_sector hL hk ht1 ht2
    let j₁ : Fin L := ⟨k, hk⟩
    let j₂ : Fin L := ⟨(k + 1) % L, 𝒢          _ hLpos⟩
    have hne12 : j₁ ≠ j₂ := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [j₁, j₂] at hval
      by_cases hlast : k + 1 = L
      · rw [hlast, 𝒽           ] at hval; omega
      · rw [𝒞                (by omega)] at hval; omega
    dsimp only [embC]
    rw [𝓴                 j₁ j₂ hne12
      (fun j _ ⟨hj1, hj2⟩ => by rw [hsec.2.2 j hj1 hj2, zero_mul])
      (fun h => absurd (𝒜               j₁) h)
      (fun h => absurd (𝒜               j₂) h)]
    rw [hsec.1, hsec.2.1]
  have hembC_mem : ∀ s : I, embC s ∈ LinkSet K v := by
    intro s
    obtain ⟨k, hk, ht1, ht2, heval⟩ := hembC_eval s
    let j₁ : Fin L := ⟨k, hk⟩
    let j₂ : Fin L := ⟨(k + 1) % L, 𝒢          _ hLpos⟩
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩
    · rw [heval i]
      apply add_nonneg <;> apply mul_nonneg <;> first | linarith | (split_ifs <;> norm_num)
    · simp_rw [heval]
      rw [𝓇                     , ← 𝓍             , ← 𝓍             ]
      simp only [𝓓                 , 𝒜              , ite_true]
      ring
    · rw [heval v]
      have h1 : v ≠ C.vert j₁ := (C.hnotv j₁).symm
      have h2 : v ≠ C.vert j₂ := (C.hnotv j₂).symm
      simp [j₁, j₂, h1, h2]
    · refine ⟨{v, C.vert j₁, C.vert j₂}, C.hedge j₁, by simp, fun i hne => ?_⟩
      rw [heval i] at hne
      by_contra hnotin
      simp only [𝓀                , 𝒿                   , not_or] at hnotin
      exact hne (by simp [j₁, j₂, hnotin.2.1, hnotin.2.2])
  have hembC_01 : embC 1 = embC 0 := by
    ext i
    dsimp only [embC]
    congr 1; funext j
    congr 1
    have h1r : ((1 : I) : ℝ) = 1 := rfl
    have h0r : ((0 : I) : ℝ) = 0 := rfl
    rw [h1r, h0r, one_mul, zero_mul]
    dsimp only [hatFn]
    have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    split_ifs with hj0
    · have h1 : max (0 : ℝ) (1 - (L : ℝ)) = 0 := max_eq_left (by linarith)
      have h2 : max (0 : ℝ) ((L : ℝ) - ((L : ℝ) - 1)) = 1 := by
        have : (L : ℝ) - ((L : ℝ) - 1) = 1 := by ring
        rw [this]; norm_num
      have h3 : max (0 : ℝ) (1 - 0) = 1 := by norm_num
      have h4 : max (0 : ℝ) (0 - ((L : ℝ) - 1)) = 0 := max_eq_left (by linarith)
      rw [h1, h2, h3, h4, zero_add, add_zero]
    · have hj1' : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast 𝓣                  hj0
      have hjL : (j.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast j.2
      have h1 : max (0 : ℝ) (1 - |(L : ℝ) - (j.1 : ℝ)|) = 0 := by
        rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
      have h2 : max (0 : ℝ) (1 - |(0 : ℝ) - (j.1 : ℝ)|) = 0 := by
        rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
      rw [h1, h2]
  have hemb_mem : ∀ rs : I × I,
      (fun i => (1 - (5 / 6 : ℝ) * (rs.1 : ℝ)) * (if i = v then 1 else 0) +
        ((5 / 6 : ℝ) * (rs.1 : ℝ)) * embC rs.2 i) ∈ polySet K := by
    rintro ⟨r, s⟩
    have hmem := hembC_mem s
    have hr0 : 0 ≤ (5 / 6 : ℝ) * (r : ℝ) := mul_nonneg (by norm_num) r.2.1
    have hr1 : (5 / 6 : ℝ) * (r : ℝ) ≤ 5 / 6 := by
      calc (5 / 6 : ℝ) * (r : ℝ) ≤ (5 / 6 : ℝ) * 1 := mul_le_mul_of_nonneg_left r.2.2 (by norm_num)
      _ = 5 / 6 := mul_one _
    refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (by split_ifs <;> norm_num))
      (mul_nonneg hr0 (hmem.1 i)), ?_, ?_⟩
    · rw [𝓇                     , ← 𝓍             , ← 𝓍             , hmem.2.1]
      simp [𝓓                 ]
    · obtain ⟨t, htK, hvt, hsupp⟩ := hmem.2.2.2
      refine ⟨t, htK, fun i hne => ?_⟩
      by_cases hiv : i = v
      · rwa [hiv]
      · simp only [hiv, ite_false, mul_zero, zero_add] at hne
        exact hsupp i (right_ne_zero_of_mul hne)
  let emb : I × I → polySet K := fun rs => ⟨_, hemb_mem rs⟩
  have hemb_cont : Continuous emb := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hr : Continuous (fun rs : I × I => (5 / 6 : ℝ) * (rs.1 : ℝ)) :=
      continuous_const.mul (continuous_subtype_val.comp continuous_fst)
    exact ((continuous_const.sub hr).mul continuous_const).add
      (hr.mul ((continuous_apply i).comp (hembC_cont.comp continuous_snd)))
  have hemb_v : ∀ rs : I × I, (emb rs).1 v = 1 - (5 / 6 : ℝ) * (rs.1 : ℝ) := by
    rintro ⟨r, s⟩
    change (1 - (5 / 6 : ℝ) * (r : ℝ)) * (if v = v then 1 else 0) +
      ((5 / 6 : ℝ) * (r : ℝ)) * embC s v = _
    rw [(hembC_mem s).2.2.1]
    simp
  have hemb_0 : ∀ s₁ s₂, emb (0, s₁) = emb (0, s₂) := by
    intro s₁ s₂
    ext i
    have h0r : ((0 : I) : ℝ) = 0 := rfl
    change (1 - (5 / 6 : ℝ) * ((0 : I) : ℝ)) * _ + ((5 / 6 : ℝ) * ((0 : I) : ℝ)) * _ =
      (1 - (5 / 6 : ℝ) * ((0 : I) : ℝ)) * _ + ((5 / 6 : ℝ) * ((0 : I) : ℝ)) * _
    simp [h0r]
  have hemb_per : ∀ r, emb (r, 1) = emb (r, 0) := by
    intro r; ext i; simp [emb, hembC_01]
  -- Define linkProj on St(v)
  let linkProj : polySet K → Fin m → ℝ := fun w i =>
    if i = v then 0 else w.1 i / (1 - w.1 v)
  have hlinkProj_mem : ∀ w : polySet K, 0 < w.1 v → w.1 v < 1 → linkProj w ∈ LinkSet K v := by
    intro w hwpos hwlt
    have h1pos : 0 < 1 - w.1 v := sub_pos.mpr hwlt
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩
    · dsimp only [linkProj]; split_ifs
      · exact le_rfl
      · exact div_nonneg (w.2.1 i) h1pos.le
    · dsimp only [linkProj]
      rw [← 𝔁                    _ _ (𝒜               v)]
      simp only [ite_true, add_zero]
      have hsum : ∑ i ∈ 𝒵.erase           v, (if i = v then (0 : ℝ) else w.1 i / (1 - w.1 v)) =
          (∑ i ∈ 𝒵.erase           v, w.1 i) / (1 - w.1 v) := by
        rw [div_eq_mul_inv, 𝓯             ]
        refine 𝓵                rfl fun i hi => ?_
        have hne : i ≠ v := (𝔬.mp                hi).1
        simp [hne, div_eq_mul_inv]
      rw [hsum]
      have herase : ∑ i ∈ 𝒵.erase           v, w.1 i = 1 - w.1 v := by
        have htot := w.2.2.1
        rw [← 𝔁                    _ _ (𝒜               v)] at htot
        linarith
      rw [herase, div_self h1pos.ne']
    · simp [linkProj]
    · obtain ⟨t, htK, hwt⟩ := w.2.2.2
      refine ⟨t, htK, hwt v hwpos.ne', fun i hne => ?_⟩
      dsimp only [linkProj] at hne
      split_ifs at hne with hiv
      · exact absurd rfl hne
      · exact hwt i (fun h => hne (by rw [h, zero_div]))
  have hlinkProj_emb : ∀ (r : I) (s : I), 0 < (r : ℝ) → linkProj (emb (r, s)) = embC s := by
    intro r s hrpos
    ext i
    dsimp only [linkProj]
    rw [hemb_v (r, s)]
    have h1sub : 1 - (1 - (5 / 6 : ℝ) * (r : ℝ)) = (5 / 6 : ℝ) * (r : ℝ) := by ring
    rw [h1sub]
    split_ifs with hiv
    · rw [hiv, (hembC_mem s).2.2.1]
    · change ((1 - (5 / 6 : ℝ) * (r : ℝ)) * (if i = v then 1 else 0) +
        ((5 / 6 : ℝ) * (r : ℝ)) * embC s i) / ((5 / 6 : ℝ) * (r : ℝ)) = embC s i
      simp only [hiv, ite_false, mul_zero, zero_add]
      exact mul_div_cancel_left₀ _ (by positivity)
  -- Helper: from any continuous φ : (Fin m → ℝ) → ℂ on LinkSet K v with ‖φ u‖ = 1 and φ (embC s) = exp(2πis),
  -- produce uniform ε > 0 on D = {w : polySet K | 1/12 ≤ w.1 v}
  have hcone_from_phi : ∀ (φ : (Fin m → ℝ) → ℂ),
      ContinuousOn φ (LinkSet K v) →
      (∀ u ∈ LinkSet K v, ‖φ u‖ = 1) →
      (∀ s : I, φ (embC s) = 𝒩           (2 * Real.pi * Complex.I * (s : ℝ))) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (f : polySet K → polySet K), Continuous f →
        (∀ x, dist (f x) x < ε) →
        ∀ (p : polySet K), (1 / 3 : ℝ) ≤ p.1 v →
          (∀ w : polySet K, (1 / 12 : ℝ) ≤ w.1 v →
            (if w.1 v = 1 then (0 : ℂ) else ((1 - w.1 v : ℝ) : ℂ) * φ (linkProj w)) =
            (if p.1 v = 1 then (0 : ℂ) else ((1 - p.1 v : ℝ) : ℂ) * φ (linkProj p)) → w = p) →
          p ∈ 𝓠         f := by
    intro φ hφ_cont hφ_norm hφ_emb
    let D : Set (polySet K) := {w : polySet K | (1 / 12 : ℝ) ≤ w.1 v}
    have hD_cl : IsClosed D :=
      isClosed_le continuous_const ((continuous_apply v).comp continuous_subtype_val)
    haveI : CompactSpace (polySet K) := isCompact_iff_compactSpace.mp (isCompact_polySet K)
    haveI : CompactSpace D := isCompact_iff_compactSpace.mp hD_cl.isCompact
    let Φ : D → ℂ := fun w =>
      if w.1.1 v = 1 then 0 else ((1 - w.1.1 v : ℝ) : ℂ) * φ (linkProj w.1)
    have hΦ_cont : Continuous Φ := by
      rw [continuous_iff_continuousAt]
      intro w₀
      by_cases h1 : w₀.1.1 v = 1
      · rw [Metric.continuousAt_iff]
        intro η hη
        refine ⟨η, hη, fun w hw => ?_⟩
        have hdist_v : |w.1.1 v - w₀.1.1 v| < η := by
          have hlt : dist w.1.1 w₀.1.1 < η := hw
          rw [dist_pi_lt_iff hη] at hlt
          simpa [𝓖           ] using hlt v
        rw [h1] at hdist_v
        have hΦ0 : Φ w₀ = 0 := by simp [Φ, h1]
        rw [hΦ0, dist_zero_right]
        dsimp only [Φ]
        split_ifs with hw1
        · simpa using hη
        · have hwle1 : w.1.1 v ≤ 1 := by
            calc w.1.1 v ≤ ∑ j, w.1.1 j := 𝒾                    (fun j _ => w.1.2.1 j) (𝒜               v)
            _ = 1 := w.1.2.2.1
          have hwlt1 : w.1.1 v < 1 := lt_of_le_of_ne hwle1 hw1
          have hwpos : 0 < w.1.1 v := lt_of_lt_of_le (by norm_num) w.2
          rw [norm_mul, 𝒶                , 𝒸               , abs_of_nonneg (by linarith),
            hφ_norm _ (hlinkProj_mem w.1 hwpos hwlt1), mul_one]
          rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hdist_v
          exact hdist_v
      · let U_lt : Set D := {w : D | w.1.1 v < 1}
        have hU_open : IsOpen U_lt :=
          isOpen_lt ((continuous_apply v).comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
        have hwle1 : w₀.1.1 v ≤ 1 := by
          calc w₀.1.1 v ≤ ∑ j, w₀.1.1 j := 𝒾                    (fun j _ => w₀.1.2.1 j) (𝒜               v)
          _ = 1 := w₀.1.2.2.1
        have hw₀U : w₀ ∈ U_lt := lt_of_le_of_ne hwle1 h1
        have hlp_cont : ContinuousOn (fun w : D => linkProj w.1) U_lt := by
          refine continuousOn_pi.mpr fun i => ?_
          dsimp only [linkProj]
          split_ifs
          · exact continuousOn_const
          · exact (((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).continuousOn).div
              ((continuous_const.sub ((continuous_apply v).comp (continuous_subtype_val.comp continuous_subtype_val))).continuousOn)
              (fun w hw => sub_ne_zero.mpr (ne_of_gt hw))
        have hlp_maps : Set.MapsTo (fun w : D => linkProj w.1) U_lt (LinkSet K v) :=
          fun w hw => hlinkProj_mem w.1 (lt_of_lt_of_le (by norm_num) w.2) hw
        have hprod_cont : ContinuousOn (fun w : D => ((1 - w.1.1 v : ℝ) : ℂ) * φ (linkProj w.1)) U_lt :=
          (𝒲.comp                         (continuous_const.sub
            ((continuous_apply v).comp (continuous_subtype_val.comp continuous_subtype_val)))).continuousOn.mul
            (hφ_cont.comp hlp_cont hlp_maps)
        have hcongr : ContinuousOn Φ U_lt := hprod_cont.congr fun w hw => by
          have hne : w.1.1 v ≠ 1 := ne_of_lt hw
          simp [Φ, hne]
        exact hcongr.continuousAt (hU_open.mem_nhds hw₀U)
    have hΦ_uc : UniformContinuous Φ := CompactSpace.uniformContinuous_of_continuous hΦ_cont
    rw [Metric.uniformContinuous_iff] at hΦ_uc
    obtain ⟨δ, hδ, hδprop⟩ := hΦ_uc (1 / 6) (by norm_num)
    refine ⟨min (1 / 12) δ, lt_min (by norm_num) hδ, fun f hf_cont hf_near p hpv hp_uniq => ?_⟩
    by_contra hp_not
    have hf_inD : ∀ rs : I × I, f (emb rs) ∈ D := by
      intro rs
      have h1 : (1 / 6 : ℝ) ≤ (emb rs).1 v := by
        rw [hemb_v rs]
        have : (rs.1 : ℝ) ≤ 1 := rs.1.2.2
        linarith
      have hlt : dist (f (emb rs)) (emb rs) < 1 / 12 := lt_of_lt_of_le (hf_near _) (min_le_left _ _)
      have hlt_v : |(f (emb rs)).1 v - (emb rs).1 v| < 1 / 12 := by
        have hpi : dist (f (emb rs)).1 (emb rs).1 < 1 / 12 := hlt
        rw [dist_pi_lt_iff (by norm_num)] at hpi
        simpa [𝓖           ] using hpi v
      show (1 / 12 : ℝ) ≤ (f (emb rs)).1 v
      linarith [(abs_lt.mp hlt_v).1]
    have hpD : p ∈ D := le_trans (by norm_num) hpv
    let c : ℂ := Φ ⟨p, hpD⟩
    have hc_norm : ‖c‖ ≤ 2 / 3 := by
      dsimp only [c, Φ]
      split_ifs with hp1
      · simp; norm_num
      · have hple1 : p.1 v ≤ 1 := by
          calc p.1 v ≤ ∑ j, p.1 j := 𝒾                    (fun j _ => p.2.1 j) (𝒜               v)
          _ = 1 := p.2.2.1
        have hplt1 : p.1 v < 1 := lt_of_le_of_ne hple1 hp1
        rw [norm_mul, 𝒶                , 𝒸               , abs_of_nonneg (by linarith),
          hφ_norm _ (hlinkProj_mem p (lt_of_lt_of_le (by norm_num) hpv) hplt1), mul_one]
        linarith
    have hc_lt : ‖c‖ < 5 / 6 := lt_of_le_of_lt hc_norm (by norm_num)
    let h : I × I → ℂ := fun rs => Φ ⟨f (emb rs), hf_inD rs⟩
    have hh_cont : Continuous h :=
      hΦ_cont.comp (Continuous.subtype_mk (hf_cont.comp hemb_cont) hf_inD)
    have hh_0 : ∀ s₁ s₂, h (0, s₁) = h (0, s₂) := fun s₁ s₂ =>
      congrArg Φ (Subtype.ext (congrArg f (hemb_0 s₁ s₂)))
    have hh_per : ∀ r, h (r, 1) = h (r, 0) := fun r =>
      congrArg Φ (Subtype.ext (congrArg f (hemb_per r)))
    have hh_ne : ∀ rs, h rs ≠ c := by
      intro rs heq
      have hfeq : f (emb rs) = p := hp_uniq (f (emb rs)) (hf_inD rs) heq
      exact hp_not ⟨emb rs, hfeq⟩
    have hh_near : ∀ s : I, ‖h (1, s) - ((5 / 6 : ℝ) : ℂ) * 𝒩           (2 * Real.pi * Complex.I * (s : ℝ))‖ <
        (5 / 6 : ℝ) - ‖c‖ := by
      intro s
      have hemb1D : emb (1, s) ∈ D := by
        show (1 / 12 : ℝ) ≤ (emb (1, s)).1 v
        rw [hemb_v (1, s)]
        have h1r : ((1 : I) : ℝ) = 1 := rfl
        rw [h1r]; norm_num
      have hΦ_emb1 : Φ ⟨emb (1, s), hemb1D⟩ = ((5 / 6 : ℝ) : ℂ) * 𝒩           (2 * Real.pi * Complex.I * (s : ℝ)) := by
        dsimp only [Φ]
        have h1r : ((1 : I) : ℝ) = 1 := rfl
        have hv1 : (emb (1, s)).1 v = 1 / 6 := by rw [hemb_v, h1r]; norm_num
        have hne1 : (emb (1, s)).1 v ≠ 1 := by rw [hv1]; norm_num
        rw [if_neg hne1, hv1, hlinkProj_emb 1 s (by rw [h1r]; norm_num), hφ_emb s]
        norm_num
      rw [← hΦ_emb1]
      have hdist : dist (⟨f (emb (1, s)), hf_inD (1, s)⟩ : D) ⟨emb (1, s), hemb1D⟩ < δ :=
        lt_of_lt_of_le (hf_near (emb (1, s))) (min_le_right _ _)
      have hlt : ‖h (1, s) - Φ ⟨emb (1, s), hemb1D⟩‖ < 1 / 6 := by
        simpa [h, dist_eq_norm] using hδprop hdist
      linarith
    exact no_nonvanishing_near_id_polar (by norm_num : (0 : ℝ) < 5 / 6) hc_lt h hh_cont hh_0 hh_per hh_ne hh_near
  -- Now construct φ_edge and φ_vert!
  -- 1. φ_edge
  let θ_e : Fin m → ℝ := fun i =>
    if h : ∃ j : Fin L, C.vert j = i then
      if h.choose.1 = 0 then 1 else (h.choose.1 : ℝ) / (L : ℝ)
    else (1 : ℝ) / (L : ℝ)
  have hθe_vert : ∀ j : Fin L, θ_e (C.vert j) = if j.1 = 0 then 1 else (j.1 : ℝ) / (L : ℝ) := by
    intro j
    have hex : ∃ j' : Fin L, C.vert j' = C.vert j := ⟨j, rfl⟩
    dsimp only [θ_e]
    rw [dif_pos hex]
    have hch : hex.choose = j := C.hinj hex.choose_spec
    rw [hch]
  have hθe_bounds : ∀ i, (1 : ℝ) / (L : ℝ) ≤ θ_e i ∧ θ_e i ≤ 1 := by
    intro i
    dsimp only [θ_e]
    split_ifs with h h0
    · exact ⟨by rw [div_le_one hLr]; linarith [show (3 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL], le_rfl⟩
    · have hj1 : (1 : ℝ) ≤ (h.choose.1 : ℝ) := by exact_mod_cast 𝓣                  h0
      have hjL : (h.choose.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast h.choose.2.le
      exact ⟨div_le_div_of_nonneg_right hj1 hLr.le, (div_le_one hLr).mpr hjL⟩
    · exact ⟨le_rfl, by rw [div_le_one hLr]; linarith [show (3 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL]⟩
  let φ_edge : (Fin m → ℝ) → ℂ := fun u =>
    if u c0 + u c1 = 1 then
      𝒩           (2 * Real.pi * Complex.I * ((u c1 / (L : ℝ) : ℝ) : ℂ))
    else
      𝒩           (2 * Real.pi * Complex.I * ((∑ i, u i * θ_e i : ℝ) : ℂ))
  have hφe_norm : ∀ u ∈ LinkSet K v, ‖φ_edge u‖ = 1 := by
    intro u _
    dsimp only [φ_edge]
    split_ifs
    · have : 2 * (Real.pi : ℂ) * Complex.I * ((u c1 / (L : ℝ) : ℝ) : ℂ) =
          ((2 * Real.pi * (u c1 / (L : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, 𝓆                            ]
    · have : 2 * (Real.pi : ℂ) * Complex.I * ((∑ i, u i * θ_e i : ℝ) : ℂ) =
          ((2 * Real.pi * (∑ i, u i * θ_e i) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, 𝓆                            ]
  have hLink_cl : IsClosed (LinkSet K v) := by
    have heq : LinkSet K v =
        (({u : Fin m → ℝ | ∀ i, 0 ≤ u i} ∩ {u : Fin m → ℝ | ∑ i, u i = 1}) ∩
          {u : Fin m → ℝ | u v = 0}) ∩
        (⋃ t ∈ K.filter (fun t => v ∈ t), {u : Fin m → ℝ | ∀ i, i ∉ t → u i = 0}) := by
      ext u
      simp only [LinkSet, mem_inter_iff, mem_setOf_eq, mem_iUnion, 𝒱                ]
      constructor
      · rintro ⟨h1, h2, h3, t, ht, hvt, h4⟩
        exact ⟨⟨⟨h1, h2⟩, h3⟩, t, ⟨ht, hvt⟩, fun i hi => by_contra fun hne => hi (h4 i hne)⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, t, ⟨ht, hvt⟩, h4⟩
        exact ⟨h1, h2, h3, t, ht, hvt, fun i hne => by_contra fun hi => hne (h4 i hi)⟩
    rw [heq]
    have h1 : IsClosed {u : Fin m → ℝ | ∀ i, 0 ≤ u i} := by
      have : {u : Fin m → ℝ | ∀ i, 0 ≤ u i} = ⋂ i : Fin m, {u : Fin m → ℝ | 0 ≤ u i} := by ext; simp
      rw [this]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {u : Fin m → ℝ | ∑ i, u i = 1} :=
      isClosed_eq (continuous_finsetSum 𝒵           fun i _ => continuous_apply i) continuous_const
    have h3 : IsClosed {u : Fin m → ℝ | u v = 0} :=
      isClosed_eq (continuous_apply v) continuous_const
    have h4 : IsClosed (⋃ t ∈ K.filter (fun t => v ∈ t), {u : Fin m → ℝ | ∀ i, i ∉ t → u i = 0}) := by
      apply (K.filter (fun t => v ∈ t)).finite_toSet.isClosed_biUnion
      intro t _
      have : {u : Fin m → ℝ | ∀ i, i ∉ t → u i = 0} =
          ⋂ (i : Fin m) (_ : i ∉ t), {u : Fin m → ℝ | u i = 0} := by ext; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    exact ((h1.inter h2).inter h3).inter h4
  have hφe_cont : ContinuousOn φ_edge (LinkSet K v) := by
    let E₀ : Set (Fin m → ℝ) := {u | u c0 + u c1 = 1}
    let Kother := K.filter (fun t => v ∈ t ∧ ¬ ({c0, c1} : Finset (Fin m)) ⊆ t)
    let E₁ : Set (Fin m → ℝ) := ⋃ t ∈ Kother, {u | ∀ i, i ∉ t → u i = 0}
    have hE₀_cl : IsClosed E₀ :=
      isClosed_eq ((continuous_apply c0).add (continuous_apply c1)) continuous_const
    have hE₁_cl : IsClosed E₁ := by
      apply Kother.finite_toSet.isClosed_biUnion
      intro t _
      have : {u : Fin m → ℝ | ∀ i, i ∉ t → u i = 0} =
          ⋂ (i : Fin m) (_ : i ∉ t), {u : Fin m → ℝ | u i = 0} := by ext u; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have hcov : LinkSet K v ⊆ E₀ ∪ E₁ := by
      intro u hu
      obtain ⟨t, htK, hvt, hsupp⟩ := hu.2.2.2
      by_cases hsub : ({c0, c1} : Finset (Fin m)) ⊆ t
      · left
        have hteq : t = {v, c0, c1} := by
          refine (𝓶                              ?_ ?_).symm
          · intro x hx
            simp only [𝓀                , 𝒿                   ] at hx
            rcases hx with rfl | rfl | rfl
            · exact hvt
            · exact hsub (by simp)
            · exact hsub (by simp)
          · rw [hdim2 t htK]
            have hv0 : v ≠ c0 := (C.hnotv j0).symm
            have hv1 : v ≠ c1 := (C.hnotv j1).symm
            rw [𝒻                            (by simp [hv0, hv1]),
              𝒻                            (by simp [hc01]), 𝓭                    ]
        have hsum := hu.2.1
        have hzero : ∀ i, i ∉ ({v, c0, c1} : Finset (Fin m)) → u i = 0 := fun i hi =>
          by_contra fun hne => hi (hteq ▸ hsupp i hne)
        have hsum3 : ∑ i : Fin m, u i = ∑ i ∈ ({v, c0, c1} : Finset (Fin m)), u i :=
          (𝓦                 (𝒷                  _) (fun i _ hi => hzero i hi)).symm
        have hv0 : v ≠ c0 := (C.hnotv j0).symm
        have hv1 : v ≠ c1 := (C.hnotv j1).symm
        rw [hsum3, 𝒪                 (by simp [hv0, hv1]), 𝒪                 (by simp [hc01]),
          𝒳                   , hu.2.2.1, zero_add] at hsum
        exact hsum
      · right
        exact mem_iUnion₂.mpr ⟨t, 𝒱.mpr                 ⟨htK, hvt, hsub⟩,
          fun i hi => by_contra fun hne => hi (hsupp i hne)⟩
    have hcont0 : ContinuousOn φ_edge (LinkSet K v ∩ E₀) := by
      have hf : Continuous (fun u : Fin m → ℝ =>
          𝒩           (2 * Real.pi * Complex.I * ((u c1 / (L : ℝ) : ℝ) : ℂ))) :=
        𝓌.comp                      (continuous_const.mul
          (𝒲.comp                         ((continuous_apply c1).div_const _)))
      exact hf.continuousOn.congr fun u hu => by
        dsimp only [φ_edge]
        have h1 : u c0 + u c1 = 1 := hu.2
        rw [if_pos h1]
    have hcont1 : ContinuousOn φ_edge (LinkSet K v ∩ E₁) := by
      have hf : Continuous (fun u : Fin m → ℝ =>
          𝒩           (2 * Real.pi * Complex.I * ((∑ i, u i * θ_e i : ℝ) : ℂ))) :=
        𝓌.comp                      (continuous_const.mul (𝒲.comp                        
          (continuous_finsetSum 𝒵           fun i _ => (continuous_apply i).mul continuous_const)))
      exact hf.continuousOn.congr fun u hu => by
        dsimp only [φ_edge]
        split_ifs with h1
        · obtain ⟨t, htK, htu⟩ := mem_iUnion₂.mp hu.2
          have hnsub : ¬ ({c0, c1} : Finset (Fin m)) ⊆ t := (𝒱.mp                 htK).2.2
          have h0or : u c0 = 0 ∨ u c1 = 0 := by
            by_contra hboth
            push_neg at hboth
            apply hnsub
            intro x hx
            simp only [𝓀                , 𝒿                   ] at hx
            rcases hx with rfl | rfl
            · exact by_contra fun hn => hboth.1 (htu c0 hn)
            · exact by_contra fun hn => hboth.2 (htu c1 hn)
          have hrest : ∀ i, i ≠ c0 → i ≠ c1 → u i = 0 := by
            intro i hi0 hi1
            have htot := hu.1.2.1
            have hle : u c0 + u c1 + u i ≤ ∑ j : Fin m, u j := by
              have hsub3 : ({c0, c1, i} : Finset (Fin m)) ⊆ 𝒵           := 𝒷                  _
              have hsum3 : ∑ j ∈ ({c0, c1, i} : Finset (Fin m)), u j ≤ ∑ j : Fin m, u j :=
                𝒯                                     hsub3 (fun j _ _ => hu.1.1 j)
              rw [𝒪                 (by simp [hc01, hi0.symm]),
                𝒪                 (by simp [hi1.symm]), 𝒳                   ] at hsum3
              linarith
            linarith [hu.1.1 i]
          rcases h0or with h0 | h0
          · have hc1 : u c1 = 1 := by linarith
            have hsum : ∑ i, u i * θ_e i = 1 / (L : ℝ) := by
              rw [𝓎                    c1]
              · rw [hc1, one_mul, hθe_vert j1]; simp [j1]
              · intro i _ hic1
                by_cases hic0 : i = c0
                · simp [hic0, h0]
                · simp [hrest i hic0 hic1]
              · intro h; exact absurd (𝒜               c1) h
            rw [hc1, hsum]
          · have hc0 : u c0 = 1 := by linarith
            have hsum : ∑ i, u i * θ_e i = 1 := by
              rw [𝓎                    c0]
              · rw [hc0, one_mul, hθe_vert j0]; simp [j0]
              · intro i _ hic0
                by_cases hic1 : i = c1
                · simp [hic1, h0]
                · simp [hrest i hic0 hic1]
              · intro h; exact absurd (𝒜               c0) h
            rw [h0, hsum, zero_div]
            rw [exp_two_pi_I_mul_eq_iff]
            exact ⟨-1, by norm_num⟩
        · rfl
    have hunion : ContinuousOn φ_edge ((LinkSet K v ∩ E₀) ∪ (LinkSet K v ∩ E₁)) :=
      hcont0.union_of_isClosed hcont1 (hLink_cl.inter hE₀_cl) (hLink_cl.inter hE₁_cl)
    refine hunion.mono fun u hu => ?_
    rcases hcov hu with h0 | h1
    · exact Or.inl ⟨hu, h0⟩
    · exact Or.inr ⟨hu, h1⟩
  have hφe_emb : ∀ s : I, φ_edge (embC s) = 𝒩           (2 * Real.pi * Complex.I * (s : ℝ)) := by
    intro s
    obtain ⟨k, hk, ht1, ht2, heval⟩ := hembC_eval s
    let j₁ : Fin L := ⟨k, hk⟩
    let j₂ : Fin L := ⟨(k + 1) % L, 𝒢          _ hLpos⟩
    have hne12 : C.vert j₁ ≠ C.vert j₂ := fun h => by
      have hv := congrArg Fin.val (C.hinj h)
      dsimp only [j₁, j₂] at hv
      by_cases hlast : k + 1 = L
      · rw [hlast, 𝒽           ] at hv; omega
      · rw [𝒞                (by omega)] at hv; omega
    have hsum_theta : ∑ i, embC s i * θ_e i =
        ((k : ℝ) + 1 - (s : ℝ) * (L : ℝ)) * θ_e (C.vert j₁) +
        ((s : ℝ) * (L : ℝ) - (k : ℝ)) * θ_e (C.vert j₂) := by
      rw [𝓴                 (C.vert j₁) (C.vert j₂) hne12
        (fun i _ ⟨hi1, hi2⟩ => by rw [heval i]; simp [j₁, j₂, hi1, hi2])
        (fun h => absurd (𝒜               _) h)
        (fun h => absurd (𝒜               _) h)]
      rw [heval (C.vert j₁), heval (C.vert j₂)]
      simp [j₁, j₂, hne12, hne12.symm]
    dsimp only [φ_edge]
    by_cases hk0 : k = 0
    · subst hk0
      have hj1eq : (⟨0, hk⟩ : Fin L) = j0 := rfl
      have hj2eq : (⟨(0 + 1) % L, 𝒢          _ hLpos⟩ : Fin L) = j1 := Fin.ext (𝒞                (by omega))
      have h01 : embC s c0 + embC s c1 = 1 := by
        rw [heval c0, heval c1, hj1eq, hj2eq]
        simp [c0, c1, hc01, hc01.symm]
      rw [if_pos h01, heval c1, hj1eq, hj2eq]
      simp only [c0, c1, hc01.symm, ite_false, ite_true, mul_zero, zero_add, mul_one,
        𝓿            , sub_zero]
      rw [mul_div_cancel_right₀ _ hLr.ne']
    · by_cases hsum01 : embC s c0 + embC s c1 = 1
      · rw [if_pos hsum01]
        have hval0 : embC s c0 =
            ((k : ℝ) + 1 - (s : ℝ) * (L : ℝ)) * (if c0 = C.vert j₁ then 1 else 0) +
            ((s : ℝ) * (L : ℝ) - (k : ℝ)) * (if c0 = C.vert j₂ then 1 else 0) := heval c0
        have hval1 : embC s c1 =
            ((k : ℝ) + 1 - (s : ℝ) * (L : ℝ)) * (if c1 = C.vert j₁ then 1 else 0) +
            ((s : ℝ) * (L : ℝ) - (k : ℝ)) * (if c1 = C.vert j₂ then 1 else 0) := heval c1
        have hne_c0_j1 : c0 ≠ C.vert j₁ := fun h => hk0 (congrArg Fin.val (C.hinj h)).symm
        have hne_c1_j2 : c1 ≠ C.vert j₂ := fun h => by
          have hv := congrArg Fin.val (C.hinj h)
          dsimp only [j1, j₂] at hv
          by_cases hlast : k + 1 = L
          · rw [hlast, 𝒽           ] at hv; omega
          · rw [𝒞                (by omega)] at hv; omega
        simp only [hne_c0_j1, ite_false, mul_zero, zero_add, hne_c1_j2, add_zero] at hval0 hval1
        by_cases hk1 : k = 1
        · subst hk1
          have hj1eq : j₁ = j1 := rfl
          have hne_c0_j2 : c0 ≠ C.vert j₂ := fun h => by
            have hv := congrArg Fin.val (C.hinj h)
            dsimp only [j0, j₂] at hv
            rw [𝒞                (by omega)] at hv; omega
          simp only [hne_c0_j2, ite_false, mul_zero] at hval0
          simp only [hj1eq, c1, ite_true, mul_one, 𝓜           ] at hval1
          have hsL : (s : ℝ) * (L : ℝ) = 1 := by linarith
          have hsr : (s : ℝ) = 1 / (L : ℝ) := (eq_div_iff hLr.ne').mpr hsL
          rw [hval1, hsL, hsr]; norm_num
        · have hne_c1_j1 : c1 ≠ C.vert j₁ := fun h => hk1 (congrArg Fin.val (C.hinj h)).symm
          simp only [hne_c1_j1, ite_false, mul_zero] at hval1
          have hlast : k + 1 = L := by
            by_contra hne
            have hne_c0_j2 : c0 ≠ C.vert j₂ := fun h => by
              have hv := congrArg Fin.val (C.hinj h)
              dsimp only [j0, j₂] at hv
              rw [𝒞                (by omega)] at hv; omega
            simp only [hne_c0_j2, ite_false, mul_zero] at hval0
            linarith
          have hj2eq : j₂ = j0 := Fin.ext (by dsimp [j₂, j0]; rw [hlast, 𝒽           ])
          simp only [hj2eq, c0, ite_true, mul_one] at hval0
          have hsL : (s : ℝ) * (L : ℝ) = (L : ℝ) := by
            have hkL : (k : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hlast
            linarith
          have hsr : (s : ℝ) = 1 := mul_right_cancel₀ hLr.ne' (by linarith)
          rw [hval1, zero_div, hsr, exp_two_pi_I_mul_eq_iff]
          exact ⟨-1, by norm_num⟩
      · rw [if_neg hsum01, hsum_theta, hθe_vert j₁, hθe_vert j₂]
        have hj1_ne0 : j₁.1 ≠ 0 := hk0
        rw [if_neg hj1_ne0]
        by_cases hlast : k + 1 = L
        · have hj2_eq0 : j₂.1 = 0 := by dsimp [j₂]; rw [hlast, 𝒽           ]
          rw [if_pos hj2_eq0]
          have hkL : (k : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hlast
          have heq : ((k : ℝ) + 1 - (s : ℝ) * (L : ℝ)) * ((k : ℝ) / (L : ℝ)) +
              ((s : ℝ) * (L : ℝ) - (k : ℝ)) * 1 = (s : ℝ) := by
            field_simp [hLr.ne']
            nlinarith
          exact congrArg (fun x : ℝ => 𝒩           (2 * Real.pi * Complex.I * (x : ℂ))) heq
        · have hj2_val : j₂.1 = k + 1 := 𝒞                (by omega)
          have hj2_ne0 : j₂.1 ≠ 0 := by rw [hj2_val]; omega
          rw [if_neg hj2_ne0, hj2_val]
          have heq : ((k : ℝ) + 1 - (s : ℝ) * (L : ℝ)) * ((k : ℝ) / (L : ℝ)) +
              ((s : ℝ) * (L : ℝ) - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) / (L : ℝ)) = (s : ℝ) := by
            push_cast; field_simp [hLr.ne']; ring
          exact congrArg (fun x : ℝ => 𝒩           (2 * Real.pi * Complex.I * (x : ℂ))) heq
  -- 2. φ_vert
  let θ_v : Fin m → ℝ := fun i =>
    if h : ∃ j : Fin L, C.vert j = i then
      (h.choose.1 : ℝ) / (L : ℝ)
    else (1 : ℝ) / (L : ℝ)
  have hθv_vert : ∀ j : Fin L, θ_v (C.vert j) = (j.1 : ℝ) / (L : ℝ) := by
    intro j
    have hex : ∃ j' : Fin L, C.vert j' = C.vert j := ⟨j, rfl⟩
    dsimp only [θ_v]
    rw [dif_pos hex]
    have hch : hex.choose = j := C.hinj hex.choose_spec
    rw [hch]
  have hθv_bounds : ∀ i, 0 ≤ θ_v i ∧ θ_v i ≤ ((L : ℝ) - 1) / (L : ℝ) := by
    intro i
    dsimp only [θ_v]
    split_ifs with h
    · have hle : (h.choose.1 : ℝ) ≤ (L : ℝ) - 1 := by
        have : h.choose.1 + 1 ≤ L := h.choose.2
        have : (h.choose.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast this
        linarith
      exact ⟨by positivity, div_le_div_of_nonneg_right hle hLr.le⟩
    · have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      exact ⟨by positivity, div_le_div_of_nonneg_right (by linarith) hLr.le⟩
  have hθv_pos : ∀ i, i ≠ c0 → (1 : ℝ) / (L : ℝ) ≤ θ_v i := by
    intro i hi
    dsimp only [θ_v]
    split_ifs with h
    · have hne0 : h.choose.1 ≠ 0 := by
        intro h0
        have heq : h.choose = j0 := Fin.ext h0
        exact hi (by rw [← h.choose_spec, heq])
      have hge1 : (1 : ℝ) ≤ (h.choose.1 : ℝ) := by exact_mod_cast 𝓣                  hne0
      exact div_le_div_of_nonneg_right hge1 hLr.le
    · exact le_rfl
  let φ_vert : (Fin m → ℝ) → ℂ := fun u =>
    if u clast + u c0 = 1 then
      𝒩           (2 * Real.pi * Complex.I * ((((L : ℝ) - 1 + u c0) / (L : ℝ) : ℝ) : ℂ))
    else
      𝒩           (2 * Real.pi * Complex.I * ((∑ i, u i * θ_v i : ℝ) : ℂ))
  have hφv_norm : ∀ u ∈ LinkSet K v, ‖φ_vert u‖ = 1 := by
    intro u _
    dsimp only [φ_vert]
    split_ifs
    · have : 2 * (Real.pi : ℂ) * Complex.I * ((((L : ℝ) - 1 + u c0) / (L : ℝ) : ℝ) : ℂ) =
          ((2 * Real.pi * (((L : ℝ) - 1 + u c0) / (L : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, 𝓆                            ]
    · have : 2 * (Real.pi : ℂ) * Complex.I * ((∑ i, u i * θ_v i : ℝ) : ℂ) =
          ((2 * Real.pi * (∑ i, u i * θ_v i) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, 𝓆                            ]
  have hφv_cont : ContinuousOn φ_vert (LinkSet K v) := by
    let E₀ : Set (Fin m → ℝ) := {u | u clast + u c0 = 1}
    let Kother := K.filter (fun t => v ∈ t ∧ ¬ ({clast, c0} : Finset (Fin m)) ⊆ t)
    let E₁ : Set (Fin m → ℝ) := ⋃ t ∈ Kother, {u | ∀ i, i ∉ t → u i = 0}
    have hE₀_cl : IsClosed E₀ :=
      isClosed_eq ((continuous_apply clast).add (continuous_apply c0)) continuous_const
    have hE₁_cl : IsClosed E₁ := by
      apply Kother.finite_toSet.isClosed_biUnion
      intro t _
      have : {u : Fin m → ℝ | ∀ i, i ∉ t → u i = 0} =
          ⋂ (i : Fin m) (_ : i ∉ t), {u : Fin m → ℝ | u i = 0} := by ext u; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have hcov : LinkSet K v ⊆ E₀ ∪ E₁ := by
      intro u hu
      obtain ⟨t, htK, hvt, hsupp⟩ := hu.2.2.2
      by_cases hsub : ({clast, c0} : Finset (Fin m)) ⊆ t
      · left
        have hteq : t = {v, clast, c0} := by
          refine (𝓶                              ?_ ?_).symm
          · intro x hx
            simp only [𝓀                , 𝒿                   ] at hx
            rcases hx with rfl | rfl | rfl
            · exact hvt
            · exact hsub (by simp)
            · exact hsub (by simp)
          · rw [hdim2 t htK]
            have hvl : v ≠ clast := (C.hnotv jlast).symm
            have hv0 : v ≠ c0 := (C.hnotv j0).symm
            rw [𝒻                            (by simp [hvl, hv0]),
              𝒻                            (by simp [hc0last.symm]), 𝓭                    ]
        have hsum := hu.2.1
        have hzero : ∀ i, i ∉ ({v, clast, c0} : Finset (Fin m)) → u i = 0 := fun i hi =>
          by_contra fun hne => hi (hteq ▸ hsupp i hne)
        have hsum3 : ∑ i : Fin m, u i = ∑ i ∈ ({v, clast, c0} : Finset (Fin m)), u i :=
          (𝓦                 (𝒷                  _) (fun i _ hi => hzero i hi)).symm
        have hvl : v ≠ clast := (C.hnotv jlast).symm
        have hv0 : v ≠ c0 := (C.hnotv j0).symm
        rw [hsum3, 𝒪                 (by simp [hvl, hv0]), 𝒪                 (by simp [hc0last.symm]),
          𝒳                   , hu.2.2.1, zero_add] at hsum
        exact hsum
      · right
        exact mem_iUnion₂.mpr ⟨t, 𝒱.mpr                 ⟨htK, hvt, hsub⟩,
          fun i hi => by_contra fun hne => hi (hsupp i hne)⟩
    have hcont0 : ContinuousOn φ_vert (LinkSet K v ∩ E₀) := by
      have hf : Continuous (fun u : Fin m → ℝ =>
          𝒩           (2 * Real.pi * Complex.I * ((((L : ℝ) - 1 + u c0) / (L : ℝ) : ℝ) : ℂ))) :=
        𝓌.comp                      (continuous_const.mul
          (𝒲.comp                         ((continuous_const.add (continuous_apply c0)).div_const _)))
      exact hf.continuousOn.congr fun u hu => by
        dsimp only [φ_vert]
        have h1 : u clast + u c0 = 1 := hu.2
        rw [if_pos h1]
    have hcont1 : ContinuousOn φ_vert (LinkSet K v ∩ E₁) := by
      have hf : Continuous (fun u : Fin m → ℝ =>
          𝒩           (2 * Real.pi * Complex.I * ((∑ i, u i * θ_v i : ℝ) : ℂ))) :=
        𝓌.comp                      (continuous_const.mul (𝒲.comp                        
          (continuous_finsetSum 𝒵           fun i _ => (continuous_apply i).mul continuous_const)))
      exact hf.continuousOn.congr fun u hu => by
        dsimp only [φ_vert]
        split_ifs with h1
        · obtain ⟨t, htK, htu⟩ := mem_iUnion₂.mp hu.2
          have hnsub : ¬ ({clast, c0} : Finset (Fin m)) ⊆ t := (𝒱.mp                 htK).2.2
          have h0or : u clast = 0 ∨ u c0 = 0 := by
            by_contra hboth
            push_neg at hboth
            apply hnsub
            intro x hx
            simp only [𝓀                , 𝒿                   ] at hx
            rcases hx with rfl | rfl
            · exact by_contra fun hn => hboth.1 (htu clast hn)
            · exact by_contra fun hn => hboth.2 (htu c0 hn)
          have hrest : ∀ i, i ≠ clast → i ≠ c0 → u i = 0 := by
            intro i hil hi0
            have htot := hu.1.2.1
            have hle : u clast + u c0 + u i ≤ ∑ j : Fin m, u j := by
              have hsub3 : ({clast, c0, i} : Finset (Fin m)) ⊆ 𝒵           := 𝒷                  _
              have hsum3 : ∑ j ∈ ({clast, c0, i} : Finset (Fin m)), u j ≤ ∑ j : Fin m, u j :=
                𝒯                                     hsub3 (fun j _ _ => hu.1.1 j)
              rw [𝒪                 (by simp [hc0last.symm, hil.symm]),
                𝒪                 (by simp [hi0.symm]), 𝒳                   ] at hsum3
              linarith
            linarith [hu.1.1 i]
          rcases h0or with h0 | h0
          · have hc0 : u c0 = 1 := by linarith
            have hsum : ∑ i, u i * θ_v i = 0 := by
              rw [𝓎                    c0]
              · rw [hc0, one_mul, hθv_vert j0]; simp [j0]
              · intro i _ hic0
                by_cases hicl : i = clast
                · simp [hicl, h0]
                · simp [hrest i hicl hic0]
              · intro h; exact absurd (𝒜               c0) h
            rw [hc0, hsum, exp_two_pi_I_mul_eq_iff]
            refine ⟨1, ?_⟩
            field_simp [hLr.ne']; ring
          · have hcl : u clast = 1 := by linarith
            have hsum : ∑ i, u i * θ_v i = ((L : ℝ) - 1) / (L : ℝ) := by
              rw [𝓎                    clast]
              · rw [hcl, one_mul, hθv_vert jlast]
                have : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
                  rw [𝓛            (by omega), 𝓜           ]
                simp [jlast, this]
              · intro i _ hicl
                by_cases hic0 : i = c0
                · simp [hic0, h0]
                · simp [hrest i hicl hic0]
              · intro h; exact absurd (𝒜               clast) h
            rw [h0, hsum, add_zero]
        · rfl
    have hunion : ContinuousOn φ_vert ((LinkSet K v ∩ E₀) ∪ (LinkSet K v ∩ E₁)) :=
      hcont0.union_of_isClosed hcont1 (hLink_cl.inter hE₀_cl) (hLink_cl.inter hE₁_cl)
    refine hunion.mono fun u hu => ?_
    rcases hcov hu with h0 | h1
    · exact Or.inl ⟨hu, h0⟩
    · exact Or.inr ⟨hu, h1⟩
  have hφv_emb : ∀ s : I, φ_vert (embC s) = 𝒩           (2 * Real.pi * Complex.I * (s : ℝ)) := by
    intro s
    obtain ⟨k, hk, ht1, ht2, heval⟩ := hembC_eval s
    let j₁ : Fin L := ⟨k, hk⟩
    let j₂ : Fin L := ⟨(k + 1) % L, 𝒢          _ hLpos⟩
    have hne12 : C.vert j₁ ≠ C.vert j₂ := fun h => by
      have hv := congrArg Fin.val (C.hinj h)
      dsimp only [j₁, j₂] at hv
      by_cases hlast : k + 1 = L
      · rw [hlast, 𝒽           ] at hv; omega
      · rw [𝒞                (by omega)] at hv; omega
    have hsum_theta : ∑ i, embC s i * θ_v i =
        ((k : ℝ) + 1 - (s : ℝ) * (L : ℝ)) * θ_v (C.vert j₁) +
        ((s : ℝ) * (L : ℝ) - (k : ℝ)) * θ_v (C.vert j₂) := by
      rw [𝓴                 (C.vert j₁) (C.vert j₂) hne12
        (fun i _ ⟨hi1, hi2⟩ => by rw [heval i]; simp [j₁, j₂, hi1, hi2])
        (fun h => absurd (𝒜               _) h)
        (fun h => absurd (𝒜               _) h)]
      rw [heval (C.vert j₁), heval (C.vert j₂)]
      simp [j₁, j₂, hne12, hne12.symm]
    dsimp only [φ_vert]
    by_cases hlast : k + 1 = L
    · have hj1eq : (⟨k, hk⟩ : Fin L) = jlast := Fin.ext (by dsimp [jlast]; omega)
      have hj2eq : (⟨(k + 1) % L, 𝒢          _ hLpos⟩ : Fin L) = j0 := Fin.ext (by dsimp [j0]; rw [hlast, 𝒽           ])
      have hl0 : embC s clast + embC s c0 = 1 := by
        rw [heval clast, heval c0, hj1eq, hj2eq]
        simp [clast, c0, hc0last, hc0last.symm]
      rw [if_pos hl0, heval c0, hj1eq, hj2eq]
      simp only [clast, c0, hc0last, ite_false, ite_true, mul_zero, zero_add, mul_one]
      have hkL : (k : ℝ) = (L : ℝ) - 1 := by
        have : (k : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hlast
        linarith
      have heq : ((L : ℝ) - 1 + ((s : ℝ) * (L : ℝ) - (k : ℝ))) / (L : ℝ) = (s : ℝ) := by
        rw [hkL]; field_simp [hLr.ne']; ring
      exact congrArg (fun x : ℝ => 𝒩           (2 * Real.pi * Complex.I * (x : ℂ))) heq
    · have hj2_val : j₂.1 = k + 1 := 𝒞                (by omega)
      by_cases hsuml0 : embC s clast + embC s c0 = 1
      · rw [if_pos hsuml0]
        have hvall : embC s clast =
            ((k : ℝ) + 1 - (s : ℝ) * (L : ℝ)) * (if clast = C.vert j₁ then 1 else 0) +
            ((s : ℝ) * (L : ℝ) - (k : ℝ)) * (if clast = C.vert j₂ then 1 else 0) := heval clast
        have hval0 : embC s c0 =
            ((k : ℝ) + 1 - (s : ℝ) * (L : ℝ)) * (if c0 = C.vert j₁ then 1 else 0) +
            ((s : ℝ) * (L : ℝ) - (k : ℝ)) * (if c0 = C.vert j₂ then 1 else 0) := heval c0
        have hne_cl_j1 : clast ≠ C.vert j₁ := fun h => by
          have hv := congrArg Fin.val (C.hinj h); dsimp [jlast, j₁] at hv; omega
        have hne_c0_j2 : c0 ≠ C.vert j₂ := fun h => by
          have hv := congrArg Fin.val (C.hinj h); dsimp [j0] at hv; omega
        simp only [hne_cl_j1, ite_false, mul_zero, zero_add, hne_c0_j2, add_zero] at hvall hval0
        by_cases hk0 : k = 0
        · subst hk0
          have hj1eq : j₁ = j0 := rfl
          have hne_cl_j2 : clast ≠ C.vert j₂ := fun h => by
            have hv := congrArg Fin.val (C.hinj h); dsimp [jlast] at hv; omega
          simp only [hne_cl_j2, ite_false, mul_zero] at hvall
          simp only [hj1eq, c0, ite_true, mul_one, 𝓿            , zero_add] at hval0
          have hs0 : (s : ℝ) = 0 := mul_right_cancel₀ hLr.ne' (by linarith)
          rw [hval0, hs0, zero_mul, sub_zero, exp_two_pi_I_mul_eq_iff]
          refine ⟨1, ?_⟩
          field_simp [hLr.ne']; ring
        · have hne_c0_j1 : c0 ≠ C.vert j₁ := fun h => hk0 (congrArg Fin.val (C.hinj h)).symm
          simp only [hne_c0_j1, ite_false, mul_zero] at hval0
          have hk_penult : k + 1 = L - 1 := by
            by_contra hne
            have hne_cl_j2 : clast ≠ C.vert j₂ := fun h => by
              have hv := congrArg Fin.val (C.hinj h); dsimp [jlast] at hv; omega
            simp only [hne_cl_j2, ite_false, mul_zero] at hvall
            linarith
          have hj2eq : j₂ = jlast := Fin.ext (by rw [hj2_val]; exact hk_penult)
          simp only [hj2eq, clast, ite_true, mul_one] at hvall
          have hsL : (s : ℝ) * (L : ℝ) = (L : ℝ) - 1 := by
            have : (k : ℝ) + 1 = (L : ℝ) - 1 := by
              have h1 : ((k + 1 : ℕ) : ℝ) = ((L - 1 : ℕ) : ℝ) := by exact_mod_cast hk_penult
              rw [Nat.cast_add, 𝓜           , 𝓛            (by omega), 𝓜           ] at h1
              exact h1
            linarith
          have hsr : (s : ℝ) = ((L : ℝ) - 1) / (L : ℝ) := (eq_div_iff hLr.ne').mpr hsL
          rw [hval0, add_zero, hsr]
      · rw [if_neg hsuml0, hsum_theta, hθv_vert j₁, hθv_vert j₂, hj2_val]
        have heq : ((k : ℝ) + 1 - (s : ℝ) * (L : ℝ)) * ((k : ℝ) / (L : ℝ)) +
            ((s : ℝ) * (L : ℝ) - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) / (L : ℝ)) = (s : ℝ) := by
          push_cast; field_simp [hLr.ne']; ring
        exact congrArg (fun x : ℝ => 𝒩           (2 * Real.pi * Complex.I * (x : ℂ))) heq
  -- Combine ε from φ_edge and φ_vert!
  obtain ⟨εe, hεe, hfe⟩ := hcone_from_phi φ_edge hφe_cont hφe_norm hφe_emb
  obtain ⟨εv, hεv, hfv⟩ := hcone_from_phi φ_vert hφv_cont hφv_norm hφv_emb
  refine ⟨min εe εv, lt_min hεe hεv, fun f hf_cont hf_near p hpv hcases => ?_⟩
  have hf_e : ∀ x, dist (f x) x < εe := fun x => lt_of_lt_of_le (hf_near x) (min_le_left _ _)
  have hf_v : ∀ x, dist (f x) x < εv := fun x => lt_of_lt_of_le (hf_near x) (min_le_right _ _)
  rcases hcases with hp1 | ⟨hplt, hpc0⟩ | ⟨hplt, hpc0_pos, hpc1_pos, hpc01⟩
  · apply hfv f hf_cont hf_v p hpv
    intro w hwv heq
    rw [if_pos hp1] at heq
    have hw1 : w.1 v = 1 := by
      by_contra hne
      rw [if_neg hne] at heq
      have hwle1 : w.1 v ≤ 1 := by
        calc w.1 v ≤ ∑ j, w.1 j := 𝒾                    (fun j _ => w.2.1 j) (𝒜               v)
        _ = 1 := w.2.2.1
      have hwlt : w.1 v < 1 := lt_of_le_of_ne hwle1 hne
      have hnorm := congrArg norm heq
      rw [norm_mul, 𝒶                , 𝒸               , abs_of_nonneg (by linarith),
        hφv_norm _ (hlinkProj_mem w (lt_of_lt_of_le (by norm_num) hwv) hwlt), mul_one, norm_zero] at hnorm
      linarith
    ext i
    by_cases hiv : i = v
    · rw [hiv, hw1, hp1]
    · have hwi0 : w.1 i = 0 := by
        have hle : w.1 v + w.1 i ≤ ∑ j, w.1 j := by
          have hsub : ({v, i} : Finset (Fin m)) ⊆ 𝒵           := 𝒷                  _
          have hsum := 𝒯                                     hsub (fun j _ _ => w.2.1 j)
          rwa [𝒪                 (by simp [Ne.symm hiv]), 𝒳                   ] at hsum
        linarith [w.2.1 i, w.2.2.1]
      have hpi0 : p.1 i = 0 := by
        have hle : p.1 v + p.1 i ≤ ∑ j, p.1 j := by
          have hsub : ({v, i} : Finset (Fin m)) ⊆ 𝒵           := 𝒷                  _
          have hsum := 𝒯                                     hsub (fun j _ _ => p.2.1 j)
          rwa [𝒪                 (by simp [Ne.symm hiv]), 𝒳                   ] at hsum
        linarith [p.2.1 i, p.2.2.1]
      rw [hwi0, hpi0]
  · apply hfv f hf_cont hf_v p hpv
    intro w hwv heq
    have hpne : p.1 v ≠ 1 := ne_of_lt hplt
    rw [if_neg hpne] at heq
    have hwne : w.1 v ≠ 1 := by
      intro hw1
      rw [if_pos hw1] at heq
      have hnorm := congrArg norm heq.symm
      rw [norm_mul, 𝒶                , 𝒸               , abs_of_nonneg (by linarith),
        hφv_norm _ (hlinkProj_mem p (lt_of_lt_of_le (by norm_num) hpv) hplt), mul_one, norm_zero] at hnorm
      linarith
    rw [if_neg hwne] at heq
    have hwle1 : w.1 v ≤ 1 := by
      calc w.1 v ≤ ∑ j, w.1 j := 𝒾                    (fun j _ => w.2.1 j) (𝒜               v)
      _ = 1 := w.2.2.1
    have hwlt : w.1 v < 1 := lt_of_le_of_ne hwle1 hwne
    have hwp_v : w.1 v = p.1 v := by
      have hnorm := congrArg norm heq
      rw [norm_mul, norm_mul, 𝒶                , 𝒶                , 𝒸               , 𝒸               ,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        hφv_norm _ (hlinkProj_mem w (lt_of_lt_of_le (by norm_num) hwv) hwlt),
        hφv_norm _ (hlinkProj_mem p (lt_of_lt_of_le (by norm_num) hpv) hplt), mul_one, mul_one] at hnorm
      linarith
    have hφeq : φ_vert (linkProj w) = φ_vert (linkProj p) := by
      rw [hwp_v] at heq
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith)) heq
    have hlp_c0 : linkProj p c0 = 1 := by
      dsimp only [linkProj]
      rw [if_neg (C.hnotv j0)]
      exact (div_eq_one_iff_eq (by linarith)).mpr (by linarith)
    have hlp_other : ∀ i, i ≠ c0 → linkProj p i = 0 := by
      intro i hi
      have hm := hlinkProj_mem p (lt_of_lt_of_le (by norm_num) hpv) hplt
      have hle : linkProj p c0 + linkProj p i ≤ ∑ j, linkProj p j := by
        have hsub : ({c0, i} : Finset (Fin m)) ⊆ 𝒵           := 𝒷                  _
        have hsum := 𝒯                                     hsub (fun j _ _ => hm.1 j)
        rwa [𝒪                 (by simp [Ne.symm hi]), 𝒳                   ] at hsum
      linarith [hm.1 i, hm.2.1]
    have hφp_one : φ_vert (linkProj p) = 1 := by
      have hcl0 : linkProj p clast = 0 := hlp_other clast hc0last.symm
      dsimp only [φ_vert]
      rw [if_pos (by linarith), hlp_c0]
      have heq1 : (((L : ℝ) - 1 + 1) / (L : ℝ)) = 1 := by field_simp [hLr.ne']; ring
      rw [heq1, 𝔇                 , mul_one, 𝓽                       ]
    rw [hφp_one] at hφeq
    have hlw_mem := hlinkProj_mem w (lt_of_lt_of_le (by norm_num) hwv) hwlt
    have hlw_c0 : linkProj w c0 = 1 := by
      have h1exp : (1 : ℂ) = 𝒩           (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ)) := by simp
      rw [h1exp] at hφeq
      dsimp only [φ_vert] at hφeq
      split_ifs at hφeq with hl0
      · have hex := (exp_two_pi_I_mul_eq_iff _ 0).mp hφeq
        obtain ⟨k, hk⟩ := hex
        rw [sub_zero] at hk
        have hwc0_0 : 0 ≤ linkProj w c0 := hlw_mem.1 c0
        have hwc0_1 : linkProj w c0 ≤ 1 := by linarith [hlw_mem.1 clast]
        have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have hpos_k : (0 : ℝ) < (k : ℝ) := by
          rw [← hk]; exact div_pos (by linarith) hLr
        have hle_k : (k : ℝ) ≤ 1 := by
          rw [← hk, div_le_one hLr]; linarith
        have hk1 : k = 1 := by
          have hkgt : (0 : ℤ) < k := by exact_mod_cast hpos_k
          have hkle : k ≤ (1 : ℤ) := by exact_mod_cast hle_k
          omega
        rw [hk1, Int.cast_one, div_eq_one_iff_eq hLr.ne'] at hk
        linarith
      · have hex := (exp_two_pi_I_mul_eq_iff _ 0).mp hφeq
        obtain ⟨k, hk⟩ := hex
        rw [sub_zero] at hk
        have hsum0 : 0 ≤ ∑ i, linkProj w i * θ_v i :=
          𝔦                 fun i _ => mul_nonneg (hlw_mem.1 i) (hθv_bounds i).1
        have hsum1 : ∑ i, linkProj w i * θ_v i < 1 := by
          calc ∑ i, linkProj w i * θ_v i
            ≤ ∑ i, linkProj w i * (((L : ℝ) - 1) / (L : ℝ)) :=
              𝓳                 fun i _ => mul_le_mul_of_nonneg_left (hθv_bounds i).2 (hlw_mem.1 i)
          _ = (∑ i, linkProj w i) * (((L : ℝ) - 1) / (L : ℝ)) := (𝓯              _ _ _).symm
          _ = ((L : ℝ) - 1) / (L : ℝ) := by rw [hlw_mem.2.1, one_mul]
          _ < 1 := (div_lt_one hLr).mpr (by linarith)
        have hk0 : k = 0 := by
          have hkge : (0 : ℤ) ≤ k := by exact_mod_cast (hk ▸ hsum0)
          have hklt : k < (1 : ℤ) := by exact_mod_cast (hk ▸ hsum1)
          omega
        rw [hk0, 𝔗            ] at hk
        have hall0 : ∀ i, i ≠ c0 → linkProj w i = 0 := by
          intro i hi
          have hle := 𝒾                    (fun j _ => mul_nonneg (hlw_mem.1 j) (hθv_bounds j).1) (𝒜               i)
          have hpos := hθv_pos i hi
          have h0 : linkProj w i * θ_v i = 0 := le_antisymm (by linarith) (mul_nonneg (hlw_mem.1 i) (hθv_bounds i).1)
          rcases mul_eq_zero.mp h0 with hwi | hθ0
          · exact hwi
          · linarith [show (0 : ℝ) < 1 / (L : ℝ) by positivity]
        have hsum1' := hlw_mem.2.1
        rw [𝓎                    c0 (fun i _ hi => hall0 i hi) (fun h => absurd (𝒜               c0) h)] at hsum1'
        exact hsum1'
    have hlw_other : ∀ i, i ≠ c0 → linkProj w i = 0 := by
      intro i hi
      have hle : linkProj w c0 + linkProj w i ≤ ∑ j, linkProj w j := by
        have hsub : ({c0, i} : Finset (Fin m)) ⊆ 𝒵           := 𝒷                  _
        have hsum := 𝒯                                     hsub (fun j _ _ => hlw_mem.1 j)
        rwa [𝒪                 (by simp [Ne.symm hi]), 𝒳                   ] at hsum
      linarith [hlw_mem.1 i, hlw_mem.2.1]
    ext i
    by_cases hiv : i = v
    · rw [hiv, hwp_v]
    · have h1 : linkProj w i = linkProj p i := by
        by_cases hic0 : i = c0
        · rw [hic0, hlw_c0, hlp_c0]
        · rw [hlw_other i hic0, hlp_other i hic0]
      dsimp only [linkProj] at h1
      rw [if_neg hiv, if_neg hiv, hwp_v] at h1
      exact (div_left_inj' (by linarith)).mp h1
  · apply hfe f hf_cont hf_e p hpv
    intro w hwv heq
    have hpne : p.1 v ≠ 1 := ne_of_lt hplt
    rw [if_neg hpne] at heq
    have hwne : w.1 v ≠ 1 := by
      intro hw1
      rw [if_pos hw1] at heq
      have hnorm := congrArg norm heq.symm
      rw [norm_mul, 𝒶                , 𝒸               , abs_of_nonneg (by linarith),
        hφe_norm _ (hlinkProj_mem p (lt_of_lt_of_le (by norm_num) hpv) hplt), mul_one, norm_zero] at hnorm
      linarith
    rw [if_neg hwne] at heq
    have hwle1 : w.1 v ≤ 1 := by
      calc w.1 v ≤ ∑ j, w.1 j := 𝒾                    (fun j _ => w.2.1 j) (𝒜               v)
      _ = 1 := w.2.2.1
    have hwlt : w.1 v < 1 := lt_of_le_of_ne hwle1 hwne
    have hwp_v : w.1 v = p.1 v := by
      have hnorm := congrArg norm heq
      rw [norm_mul, norm_mul, 𝒶                , 𝒶                , 𝒸               , 𝒸               ,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        hφe_norm _ (hlinkProj_mem w (lt_of_lt_of_le (by norm_num) hwv) hwlt),
        hφe_norm _ (hlinkProj_mem p (lt_of_lt_of_le (by norm_num) hpv) hplt), mul_one, mul_one] at hnorm
      linarith
    have hφeq : φ_edge (linkProj w) = φ_edge (linkProj p) := by
      rw [hwp_v] at heq
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith)) heq
    have hlp_sum : linkProj p c0 + linkProj p c1 = 1 := by
      dsimp only [linkProj]
      rw [if_neg (C.hnotv j0), if_neg (C.hnotv j1), ← add_div]
      exact (div_eq_one_iff_eq (by linarith)).mpr (by linarith)
    have hlp_c0_pos : 0 < linkProj p c0 := by
      dsimp only [linkProj]; rw [if_neg (C.hnotv j0)]; exact div_pos hpc0_pos (by linarith)
    have hlp_c1_pos : 0 < linkProj p c1 := by
      dsimp only [linkProj]; rw [if_neg (C.hnotv j1)]; exact div_pos hpc1_pos (by linarith)
    have hlp_c1_lt : linkProj p c1 < 1 := by linarith
    have hlw_mem := hlinkProj_mem w (lt_of_lt_of_le (by norm_num) hwv) hwlt
    have hlp_mem := hlinkProj_mem p (lt_of_lt_of_le (by norm_num) hpv) hplt
    have hlw_sum : linkProj w c0 + linkProj w c1 = 1 := by
      by_contra hne01
      dsimp only [φ_edge] at hφeq
      rw [if_neg hne01, if_pos hlp_sum, exp_two_pi_I_mul_eq_iff] at hφeq
      obtain ⟨k, hk⟩ := hφeq
      have hsum_lo : 1 / (L : ℝ) ≤ ∑ i, linkProj w i * θ_e i := by
        calc 1 / (L : ℝ) = (∑ i, linkProj w i) * (1 / (L : ℝ)) := by rw [hlw_mem.2.1, one_mul]
        _ = ∑ i, linkProj w i * (1 / (L : ℝ)) := 𝓯              _ _ _
        _ ≤ ∑ i, linkProj w i * θ_e i :=
          𝓳                 fun i _ => mul_le_mul_of_nonneg_left (hθe_bounds i).1 (hlw_mem.1 i)
      have hsum_hi : ∑ i, linkProj w i * θ_e i ≤ 1 := by
        calc ∑ i, linkProj w i * θ_e i
          ≤ ∑ i, linkProj w i * 1 :=
            𝓳                 fun i _ => mul_le_mul_of_nonneg_left (hθe_bounds i).2 (hlw_mem.1 i)
        _ = 1 := by simp [hlw_mem.2.1]
      have hpc1_lo : 0 < linkProj p c1 / (L : ℝ) := div_pos hlp_c1_pos hLr
      have hpc1_hi : linkProj p c1 / (L : ℝ) < 1 / (L : ℝ) :=
        div_lt_div_of_pos_right hlp_c1_lt hLr
      have hk_gt : (0 : ℝ) < (k : ℝ) := by linarith
      have hk_lt : (k : ℝ) < 1 := by linarith
      have hk_gt' : (0 : ℤ) < k := by exact_mod_cast hk_gt
      have hk_lt' : k < (1 : ℤ) := by exact_mod_cast hk_lt
      omega
    dsimp only [φ_edge] at hφeq
    rw [if_pos hlw_sum, if_pos hlp_sum, exp_two_pi_I_mul_eq_iff] at hφeq
    obtain ⟨k, hk⟩ := hφeq
    have hwc1_0 : 0 ≤ linkProj w c1 := hlw_mem.1 c1
    have hwc1_1 : linkProj w c1 ≤ 1 := by linarith [hlw_mem.1 c0]
    have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by
      have h1 : linkProj p c1 / (L : ℝ) < 1 := (div_lt_one hLr).mpr (by linarith)
      have h2 : 0 ≤ linkProj w c1 / (L : ℝ) := div_nonneg hwc1_0 hLr.le
      linarith
    have hk_lt : (k : ℝ) < 1 := by
      have h1 : linkProj w c1 / (L : ℝ) ≤ 1 / (L : ℝ) := div_le_div_of_nonneg_right hwc1_1 hLr.le
      have h2 : 0 < linkProj p c1 / (L : ℝ) := div_pos hlp_c1_pos hLr
      have h3 : 1 / (L : ℝ) ≤ 1 := (div_le_one hLr).mpr (by linarith)
      linarith
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
      omega
    rw [hk0, 𝔗            , sub_eq_zero] at hk
    have hlp_eq1 : linkProj w c1 = linkProj p c1 := (div_left_inj' hLr.ne').mp hk
    have hlp_eq0 : linkProj w c0 = linkProj p c0 := by linarith
    have hrest_zero : ∀ u ∈ LinkSet K v, u c0 + u c1 = 1 → ∀ i, i ≠ c0 → i ≠ c1 → u i = 0 := by
      intro u hu h01 i hi0 hi1
      have hle : u c0 + u c1 + u i ≤ ∑ j : Fin m, u j := by
        have hsub3 : ({c0, c1, i} : Finset (Fin m)) ⊆ 𝒵           := 𝒷                  _
        have hsum3 : ∑ j ∈ ({c0, c1, i} : Finset (Fin m)), u j ≤ ∑ j : Fin m, u j :=
          𝒯                                     hsub3 (fun j _ _ => hu.1 j)
        rw [𝒪                 (by simp [hc01, hi0.symm]),
          𝒪                 (by simp [hi1.symm]), 𝒳                   ] at hsum3
        linarith
      linarith [hu.1 i, hu.2.1]
    ext i
    by_cases hiv : i = v
    · rw [hiv, hwp_v]
    · have h1 : linkProj w i = linkProj p i := by
        by_cases hic0 : i = c0
        · rw [hic0, hlp_eq0]
        · by_cases hic1 : i = c1
          · rw [hic1, hlp_eq1]
          · rw [hrest_zero _ hlw_mem hlw_sum i hic0 hic1, hrest_zero _ hlp_mem hlp_sum i hic0 hic1]
      dsimp only [linkProj] at h1
      rw [if_neg hiv, if_neg hiv, hwp_v] at h1
      exact (div_left_inj' (by linarith)).mp h1

private lemma exists_eps_surj_of_bridgeFree {m : ℕ} {K : Finset (Finset (Fin m))}
    (hKne : K.Nonempty) (hdim2 : ∀ t ∈ K, t.card = 3)
    (hBF : ∀ v u u' : Fin m, v ≠ u → v ≠ u' → u ≠ u' → ({v, u, u'} : Finset (Fin m)) ∈ K →
      ∃ C : LinkCycle K v,
        C.vert ⟨0, 𝓅                  (by norm_num) C.hlen⟩ = u ∧
        C.vert ⟨1, 𝓅                  (by norm_num) C.hlen⟩ = u') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (f : polySet K → polySet K), Continuous f →
      (∀ x, dist (f x) x < ε) → 𝓏                   f := by
  classical
  let Triples : Finset (Fin m × Fin m × Fin m) :=
    𝒵.filter           fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
      ({p.1, p.2.1, p.2.2} : Finset (Fin m)) ∈ K
  have hT_ne : Triples.Nonempty := by
    obtain ⟨t, htK⟩ := hKne
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := 𝔃.mp                    (hdim2 t htK)
    exact ⟨(a, b, c), 𝒱.mpr                 ⟨𝒜               _, hab, hac, hbc, htK⟩⟩
  have hT_eps : ∀ q ∈ Triples, ∃ ε : ℝ, 0 < ε ∧ ∀ (f : polySet K → polySet K), Continuous f →
      (∀ x, dist (f x) x < ε) →
      ∀ (p : polySet K), (1 / 3 : ℝ) ≤ p.1 q.1 →
        (p.1 q.1 = 1 ∨ (p.1 q.1 < 1 ∧ p.1 q.1 + p.1 q.2.1 = 1) ∨
          (p.1 q.1 < 1 ∧ 0 < p.1 q.2.1 ∧ 0 < p.1 q.2.2 ∧ p.1 q.1 + p.1 q.2.1 + p.1 q.2.2 = 1)) →
        p ∈ 𝓠         f := by
    intro q hq
    have hq' := (𝒱.mp                 hq).2
    obtain ⟨C, hc0, hc1⟩ := hBF q.1 q.2.1 q.2.2 hq'.1 hq'.2.1 hq'.2.2.1 hq'.2.2.2
    obtain ⟨ε, hε, hprop⟩ := linkCycle_local_eps hdim2 C
    refine ⟨ε, hε, fun f hf hnear p hpv hcases => ?_⟩
    exact hprop f hf hnear p hpv (by rwa [hc0, hc1])
  let epsFn : Fin m × Fin m × Fin m → ℝ := fun q =>
    if hq : q ∈ Triples then (hT_eps q hq).choose else 1
  let ε : ℝ := Triples.inf' hT_ne epsFn
  have hε_pos : 0 < ε := by
    rw [𝔭                 ]
    intro q hq
    dsimp only [epsFn]
    rw [dif_pos hq]
    exact (hT_eps q hq).choose_spec.1
  refine ⟨ε, hε_pos, fun f hf hnear p => ?_⟩
  obtain ⟨t, htK, hpt⟩ := p.2.2.2
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := 𝔃.mp                    (hdim2 t htK)
  have hsum3 : p.1 a + p.1 b + p.1 c = 1 := by
    have htot := p.2.2.1
    have hzero : ∀ i, i ∉ ({a, b, c} : Finset (Fin m)) → p.1 i = 0 := fun i hi =>
      by_contra fun hne => hi (hpt i hne)
    have hsub : ∑ i : Fin m, p.1 i = ∑ i ∈ ({a, b, c} : Finset (Fin m)), p.1 i :=
      (𝓦                 (𝒷                  _) (fun i _ hi => hzero i hi)).symm
    rw [hsub, 𝒪                 (by simp [hab, hac]), 𝒪                 (by simp [hbc]),
      𝒳                   ] at htot
    linarith
  have huse_triple : ∀ v u u' : Fin m, v ≠ u → v ≠ u' → u ≠ u' →
      ({v, u, u'} : Finset (Fin m)) ∈ K → (1 / 3 : ℝ) ≤ p.1 v → p.1 v + p.1 u + p.1 u' = 1 →
      p ∈ 𝓠         f := by
    intro v u u' hvu hvu' huu' hmem hpv hsum
    have hq1 : (v, u, u') ∈ Triples :=
      𝒱.mpr                 ⟨𝒜               _, hvu, hvu', huu', hmem⟩
    have hq2 : (v, u', u) ∈ Triples := by
      have hset : ({v, u', u} : Finset (Fin m)) = {v, u, u'} := by ext x; simp; tauto
      exact 𝒱.mpr                 ⟨𝒜               _, hvu', hvu, huu'.symm, hset ▸ hmem⟩
    have hle1 : ε ≤ epsFn (v, u, u') := 𝓹              epsFn hq1
    have hle2 : ε ≤ epsFn (v, u', u) := 𝓹              epsFn hq2
    by_cases hv1 : p.1 v = 1
    · have hspec := (hT_eps (v, u, u') hq1).choose_spec.2
      have hnear1 : ∀ x, dist (f x) x < (hT_eps (v, u, u') hq1).choose := fun x => by
        have : epsFn (v, u, u') = (hT_eps (v, u, u') hq1).choose := dif_pos hq1
        linarith [hnear x]
      exact hspec f hf hnear1 p hpv (Or.inl hv1)
    · have hvlt : p.1 v < 1 := lt_of_le_of_ne (by linarith [p.2.1 u, p.2.1 u']) hv1
      by_cases hu'0 : p.1 u' = 0
      · have hspec := (hT_eps (v, u, u') hq1).choose_spec.2
        have hnear1 : ∀ x, dist (f x) x < (hT_eps (v, u, u') hq1).choose := fun x => by
          have : epsFn (v, u, u') = (hT_eps (v, u, u') hq1).choose := dif_pos hq1
          linarith [hnear x]
        exact hspec f hf hnear1 p hpv (Or.inr (Or.inl ⟨hvlt, by linarith⟩))
      · by_cases hu0 : p.1 u = 0
        · have hspec := (hT_eps (v, u', u) hq2).choose_spec.2
          have hnear2 : ∀ x, dist (f x) x < (hT_eps (v, u', u) hq2).choose := fun x => by
            have : epsFn (v, u', u) = (hT_eps (v, u', u) hq2).choose := dif_pos hq2
            linarith [hnear x]
          exact hspec f hf hnear2 p hpv (Or.inr (Or.inl ⟨hvlt, by linarith⟩))
        · have hspec := (hT_eps (v, u, u') hq1).choose_spec.2
          have hnear1 : ∀ x, dist (f x) x < (hT_eps (v, u, u') hq1).choose := fun x => by
            have : epsFn (v, u, u') = (hT_eps (v, u, u') hq1).choose := dif_pos hq1
            linarith [hnear x]
          have hupos : 0 < p.1 u := lt_of_le_of_ne (p.2.1 u) (Ne.symm hu0)
          have hu'pos : 0 < p.1 u' := lt_of_le_of_ne (p.2.1 u') (Ne.symm hu'0)
          exact hspec f hf hnear1 p hpv (Or.inr (Or.inr ⟨hvlt, hupos, hu'pos, hsum⟩))
  by_cases ha : (1 / 3 : ℝ) ≤ p.1 a
  · exact huse_triple a b c hab hac hbc htK ha hsum3
  · by_cases hb : (1 / 3 : ℝ) ≤ p.1 b
    · have hset : ({b, a, c} : Finset (Fin m)) = {a, b, c} := by ext x; simp; tauto
      exact huse_triple b a c hab.symm hbc hac (hset ▸ htK) hb (by linarith)
    · have hc : (1 / 3 : ℝ) ≤ p.1 c := by linarith
      have hset : ({c, a, b} : Finset (Fin m)) = {a, b, c} := by ext x; simp; tauto
      exact huse_triple c a b hac.symm hbc.symm hab (hset ▸ htK) hc (by linarith)

end BridgeFreeSurj

/-! ### Phase D: The 5-Fold Dunce Hat Counterexample and Final Disproof -/

section FiveFoldDunceHat

private def bVert : Fin 15 → Fin 19
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 1 | ⟨8, _⟩ => 2
  | ⟨9, _⟩ => 0 | ⟨10, _⟩ => 2 | ⟨11, _⟩ => 1
  | ⟨12, _⟩ => 0 | ⟨13, _⟩ => 2 | ⟨14, _⟩ => 1

private def mVert (i : Fin 15) : Fin 19 := ⟨3 + i.1, by omega⟩
private def cVert : Fin 19 := ⟨18, by omega⟩
private def succ15 (i : Fin 15) : Fin 15 := ⟨(i.1 + 1) % 15, 𝒢          _ (by omega)⟩
private def pred15 (i : Fin 15) : Fin 15 := ⟨(i.1 + 14) % 15, 𝒢          _ (by omega)⟩

private def triList5 : List (Fin 19 × Fin 19 × Fin 19) :=
  (𝓁             15).flatMap fun i =>
    let ip := succ15 i
    [(cVert, mVert i, mVert ip),
     (mVert i, bVert i, bVert ip),
     (mVert i, mVert ip, bVert ip)]

private def K5 : Finset (Finset (Fin 19)) :=
  (triList5.map fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin 19))).toFinset

private def sameTri (a b c x y z : Fin 19) : Bool :=
  (a == x && b == y && c == z) || (a == x && b == z && c == y) ||
  (a == y && b == x && c == z) || (a == y && b == z && c == x) ||
  (a == z && b == x && c == y) || (a == z && b == y && c == x)

private def inK5b (a b c : Fin 19) : Bool :=
  triList5.any fun t => sameTri a b c t.1 t.2.1 t.2.2

private lemma sameTri_eq {a b c x y z : Fin 19} (h : sameTri a b c x y z = true) :
    ({a, b, c} : Finset (Fin 19)) = {x, y, z} := by
  simp only [sameTri, 𝓙              , 𝓑               , beq_iff_eq] at h
  rcases h with ((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
    ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩ <;>
  · first | rfl | (ext w; simp only [𝓀                , 𝒿                   ]; tauto)

private lemma eq_imp_sameTri {a b c x y z : Fin 19}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ({a, b, c} : Finset (Fin 19)) = {x, y, z}) :
    sameTri a b c x y z = true := by
  have ha : a ∈ ({x, y, z} : Finset (Fin 19)) := h ▸ by simp
  have hb : b ∈ ({x, y, z} : Finset (Fin 19)) := h ▸ by simp
  have hc : c ∈ ({x, y, z} : Finset (Fin 19)) := h ▸ by simp
  simp only [𝓀                , 𝒿                   ] at ha hb hc
  rcases ha with rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl <;>
  simp_all [sameTri]

private lemma inK5b_imp_mem {a b c : Fin 19} (h : inK5b a b c = true) :
    ({a, b, c} : Finset (Fin 19)) ∈ K5 := by
  simp only [inK5b, 𝓩               ] at h
  obtain ⟨t, ht, hst⟩ := h
  rw [sameTri_eq hst]
  exact 𝓗.mpr                 (𝓬.mpr            ⟨t, ht, rfl⟩)

private lemma triList5_distinct :
    triList5.all (fun t => t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2) = true := by
  decide

private lemma K5_nonempty : K5.Nonempty := by
  refine ⟨{cVert, mVert 0, mVert (succ15 0)}, ?_⟩
  apply inK5b_imp_mem
  decide

private lemma K5_dim2 : ∀ t ∈ K5, t.card = 3 := by
  intro t ht
  have ht' := 𝓬.mp            (𝓗.mp                 ht)
  obtain ⟨p, hp, rfl⟩ := ht'
  have hd := 𝓃.mp                triList5_distinct p hp
  simp only [𝓑               , bne_iff_ne] at hd
  obtain ⟨⟨h12, h13⟩, h23⟩ := hd
  rw [𝒻                            (by simp [h12, h13]),
    𝒻                            (by simp [h23]), 𝓭                    ]

private def eVec19 (v : Fin 19) : Fin 19 → ℝ := fun i => if i = v then 1 else 0

private lemma eVec19_mem_K5 (v : Fin 19) : eVec19 v ∈ polySet K5 := by
  have hex : ∃ p ∈ triList5, v = p.1 ∨ v = p.2.1 ∨ v = p.2.2 := by
    have hall : (𝓁             19).all (fun w =>
        triList5.any (fun p => w == p.1 || w == p.2.1 || w == p.2.2)) = true := by decide
    have hv := 𝓃.mp                hall v (𝒹                 v)
    simp only [𝓩               , 𝓙              , beq_iff_eq] at hv
    obtain ⟨p, hp, hvp⟩ := hv
    exact ⟨p, hp, by rcases hvp with (h | h) | h <;> tauto⟩
  obtain ⟨p, hp, hvp⟩ := hex
  refine ⟨fun i => by dsimp only [eVec19]; split_ifs <;> norm_num, ?_, ?_⟩
  · simp [eVec19]
  · refine ⟨{p.1, p.2.1, p.2.2}, 𝓗.mpr                 (𝓬.mpr            ⟨p, hp, rfl⟩), fun i hi => ?_⟩
    have hiv : i = v := by
      dsimp only [eVec19] at hi
      by_contra hne
      rw [if_neg hne] at hi
      exact hi rfl
    subst hiv
    simp only [𝓀                , 𝒿                   ]
    exact hvp

private lemma nontrivial_polySet_K5 : Nontrivial (polySet K5) := by
  refine ⟨⟨⟨eVec19 cVert, eVec19_mem_K5 cVert⟩, ⟨eVec19 0, eVec19_mem_K5 0⟩, ?_⟩⟩
  intro heq
  have h0 := congrFun (congrArg Subtype.val heq) 0
  simp [eVec19, cVert] at h0

private def baseCycles (v : Fin 19) : List (List (Fin 19)) :=
  if hv18 : v.1 = 18 then
    [(𝓁             15).map mVert]
  else if hv3 : 3 ≤ v.1 then
    let i : Fin 15 := ⟨v.1 - 3, by have := v.isLt; omega⟩
    [[cVert, mVert (pred15 i), bVert i, bVert (succ15 i), mVert (succ15 i)]]
  else if v.1 = 0 then
    [[1, 3, 17], [2, 11, 12], [1, 6, 5, 2, 8, 9], [1, 14, 15, 2, 5, 6]]
  else if v.1 = 1 then
    [[0, 3, 4, 2, 7, 6], [0, 9, 10, 2, 13, 14], [0, 17, 16, 2, 4, 3]]
  else
    [[0, 5, 4, 1, 7, 8], [0, 11, 10, 1, 13, 12], [0, 15, 16, 1, 4, 5]]

private def getF (L : List (Fin 19)) (i : Fin L.length) : Fin 19 := L[i.1]'i.2

private def validCycleB (v : Fin 19) (L : List (Fin 19)) : Bool :=
  if hL : 3 ≤ L.length then
    (𝓁             L.length).all (fun i =>
      (𝓁             L.length).all (fun j => (i == j) || (getF L i != getF L j))) &&
    (𝓁             L.length).all (fun i => getF L i != v) &&
    (𝓁             L.length).all (fun i =>
      inK5b v (getF L i) (getF L ⟨(i.1 + 1) % L.length, 𝒢          _ (by omega)⟩))
  else false

private def cycHasEdge (L : List (Fin 19)) (u u' : Fin 19) : Bool :=
  if hL : 0 < L.length then
    (𝓁             L.length).any fun j =>
      let a := getF L j
      let b := getF L ⟨(j.1 + 1) % L.length, 𝒢          _ hL⟩
      (a == u && b == u') || (a == u' && b == u)
  else false

private lemma baseCycles_valid :
    (𝓁             19).all (fun v => (baseCycles v).all (validCycleB v)) = true := by
  decide

private lemma triList5_covered :
    triList5.all (fun t =>
      (baseCycles t.1).any (fun L => cycHasEdge L t.2.1 t.2.2) &&
      (baseCycles t.2.1).any (fun L => cycHasEdge L t.1 t.2.2) &&
      (baseCycles t.2.2).any (fun L => cycHasEdge L t.1 t.2.1)) = true := by
  decide

private lemma mod_add_inj {n r a b : ℕ} (hr : r < n) (ha : a < n) (hb : b < n)
    (h : (r + a) % n = (r + b) % n) : a = b := by
  by_cases h1 : r + a < n
  · by_cases h2 : r + b < n
    · rw [𝒞                h1, 𝒞                h2] at h; omega
    · rw [𝒞                h1, 𝓥                  (by omega),
        𝒞                (by omega)] at h; omega
  · by_cases h2 : r + b < n
    · rw [𝓥                  (by omega), 𝒞                (by omega),
        𝒞                h2] at h; omega
    · rw [𝓥                  (by omega), 𝒞                (by omega),
        𝓥                  (by omega), 𝒞                (by omega)] at h; omega

private lemma mod_sub_inj {n c a b : ℕ} (ha : a < n) (hb : b < n) (hc : n ≤ c)
    (h : (c - a) % n = (c - b) % n) : a = b := by
  have h1 : ((c - a) % n + a) % n = c % n := by
    rw [𝓉          , 𝓧          , ← 𝓉          , 𝓔                  (by omega)]
  have h2 : ((c - b) % n + b) % n = c % n := by
    rw [𝓉          , 𝓧          , ← 𝓉          , 𝓔                  (by omega)]
  rw [h] at h1
  exact mod_add_inj (𝒢          _ (by omega)) ha hb (h1.trans h2.symm)

private lemma cycHasEdge_comm (L : List (Fin 19)) (u u' : Fin 19) :
    cycHasEdge L u u' = cycHasEdge L u' u := by
  dsimp only [cycHasEdge]
  split_ifs with hL
  · congr 1
    funext j
    simp [𝔷           ]
  · rfl

private lemma linkCycle_of_valid {v u u' : Fin 19} {L : List (Fin 19)}
    (hval : validCycleB v L = true) (hedge : cycHasEdge L u u' = true) :
    ∃ C : LinkCycle K5 v,
      C.vert ⟨0, 𝓅                  (by norm_num) C.hlen⟩ = u ∧
      C.vert ⟨1, 𝓅                  (by norm_num) C.hlen⟩ = u' := by
  dsimp only [validCycleB] at hval
  split_ifs at hval with hL
  · simp only [𝓑               , 𝓃               , 𝓙              , beq_iff_eq, bne_iff_ne] at hval
    obtain ⟨⟨hinjL, hnotvL⟩, hedgeL⟩ := hval
    have hLpos : 0 < L.length := by omega
    dsimp only [cycHasEdge] at hedge
    rw [dif_pos hLpos] at hedge
    simp only [𝓩               , 𝓙              , 𝓑               , beq_iff_eq] at hedge
    obtain ⟨j, _, hj⟩ := hedge
    have hget_inj : ∀ i₁ i₂ : Fin L.length, getF L i₁ = getF L i₂ → i₁ = i₂ := by
      intro i₁ i₂ heq
      have h := hinjL i₁ (𝒹                 i₁) i₂ (𝒹                 i₂)
      rcases h with rfl | hne
      · rfl
      · exact absurd heq hne
    have hget_notv : ∀ i : Fin L.length, getF L i ≠ v :=
      fun i => hnotvL i (𝒹                 i)
    have hget_edge : ∀ i : Fin L.length,
        ({v, getF L i, getF L ⟨(i.1 + 1) % L.length, 𝒢          _ hLpos⟩} : Finset (Fin 19)) ∈ K5 :=
      fun i => inK5b_imp_mem (hedgeL i (𝒹                 i))
    rcases hj with ⟨hju, hju'⟩ | ⟨hju', hju⟩
    · refine ⟨{
        len := L.length
        hlen := hL
        vert := fun k => getF L ⟨(j.1 + k.1) % L.length, 𝒢          _ hLpos⟩
        hinj := fun k₁ k₂ heq => by
          have hidx := congrArg Fin.val (hget_inj _ _ heq)
          exact Fin.ext (mod_add_inj j.2 k₁.2 k₂.2 hidx)
        hnotv := fun k => hget_notv _
        hedge := fun k => by
          let p : Fin L.length := ⟨(j.1 + k.1) % L.length, 𝒢          _ hLpos⟩
          have hnext : (⟨(j.1 + (k.1 + 1) % L.length) % L.length, 𝒢          _ hLpos⟩ : Fin L.length) =
              ⟨(p.1 + 1) % L.length, 𝒢          _ hLpos⟩ := by
            apply Fin.ext
            dsimp only [p]
            rw [𝓉           j.1 ((k.1 + 1) % L.length) L.length, 𝓧          , ← 𝓉          ,
              𝓉           ((j.1 + k.1) % L.length) 1 L.length, 𝓧          , ← 𝓉          , 𝔖            ]
          rw [hnext]
          exact hget_edge p
      }, ?_, ?_⟩
      · have h0 : (⟨(j.1 + 0) % L.length, 𝒢          _ hLpos⟩ : Fin L.length) = j := by
          apply Fin.ext; simp [𝒞                j.2]
        exact (congrArg (getF L) h0).trans hju
      · exact hju'
    · refine ⟨{
        len := L.length
        hlen := hL
        vert := fun k => getF L ⟨(L.length + j.1 + 1 - k.1) % L.length, 𝒢          _ hLpos⟩
        hinj := fun k₁ k₂ heq => by
          have hidx := congrArg Fin.val (hget_inj _ _ heq)
          exact Fin.ext (mod_sub_inj k₁.2 k₂.2 (by omega) hidx)
        hnotv := fun k => hget_notv _
        hedge := fun k => by
          let p : Fin L.length := ⟨(L.length + j.1 + 1 - (k.1 + 1) % L.length) % L.length, 𝒢          _ hLpos⟩
          have hprev : (⟨(L.length + j.1 + 1 - k.1) % L.length, 𝒢          _ hLpos⟩ : Fin L.length) =
              ⟨(p.1 + 1) % L.length, 𝒢          _ hLpos⟩ := by
            apply Fin.ext
            dsimp only [p]
            by_cases hkl : k.1 + 1 < L.length
            · rw [𝒞                hkl, 𝓉          , 𝓧          , ← 𝓉          ]
              congr 1; omega
            · have hk1 : k.1 + 1 = L.length := by omega
              rw [hk1, 𝒽           , Nat.sub_zero, 𝓉          , 𝓧          , ← 𝓉          ]
              have hsub : L.length + j.1 + 1 - k.1 = j.1 + 2 := by omega
              have hadd : L.length + j.1 + 1 + 1 = L.length + (j.1 + 2) := by omega
              rw [hsub, hadd, 𝓷               ]
          rw [hprev]
          have hswap : ({v, getF L ⟨(p.1 + 1) % L.length, 𝒢          _ hLpos⟩, getF L p} : Finset (Fin 19)) =
              {v, getF L p, getF L ⟨(p.1 + 1) % L.length, 𝒢          _ hLpos⟩} := by
            ext x; simp; tauto
          rw [hswap]
          exact hget_edge p
      }, ?_, ?_⟩
      · have h0 : (⟨(L.length + j.1 + 1 - 0) % L.length, 𝒢          _ hLpos⟩ : Fin L.length) =
            ⟨(j.1 + 1) % L.length, 𝒢          _ hLpos⟩ := by
          apply Fin.ext
          dsimp only
          have : L.length + j.1 + 1 - 0 = L.length + (j.1 + 1) := by omega
          rw [this, 𝓷               ]
        exact (congrArg (getF L) h0).trans hju
      · have h1 : (⟨(L.length + j.1 + 1 - 1) % L.length, 𝒢          _ hLpos⟩ : Fin L.length) = j := by
          apply Fin.ext
          dsimp only
          have : L.length + j.1 + 1 - 1 = L.length + j.1 := by omega
          rw [this, 𝓷               , 𝒞                j.2]
        exact (congrArg (getF L) h1).trans hju'

private lemma bridgeFree_K5 :
    ∀ v u u' : Fin 19, v ≠ u → v ≠ u' → u ≠ u' → ({v, u, u'} : Finset (Fin 19)) ∈ K5 →
      ∃ C : LinkCycle K5 v,
        C.vert ⟨0, 𝓅                  (by norm_num) C.hlen⟩ = u ∧
        C.vert ⟨1, 𝓅                  (by norm_num) C.hlen⟩ = u' := by
  intro v u u' hvu hvu' huu' hmem
  obtain ⟨t, ht, hteq⟩ := 𝓬.mp            (𝓗.mp                 hmem)
  have hst := eq_imp_sameTri hvu hvu' huu' hteq.symm
  have hcov := 𝓃.mp                triList5_covered t ht
  simp only [𝓑               , 𝓩               ] at hcov
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hcov
  have hex : ∃ L ∈ baseCycles v, cycHasEdge L u u' = true := by
    simp only [sameTri, 𝓙              , 𝓑               , beq_iff_eq] at hst
    rcases hst with ((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
      ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩
    · exact hc1
    · obtain ⟨L, hL, hE⟩ := hc1; exact ⟨L, hL, by rwa [cycHasEdge_comm]⟩
    · exact hc2
    · obtain ⟨L, hL, hE⟩ := hc2; exact ⟨L, hL, by rwa [cycHasEdge_comm]⟩
    · exact hc3
    · obtain ⟨L, hL, hE⟩ := hc3; exact ⟨L, hL, by rwa [cycHasEdge_comm]⟩
  obtain ⟨L, hLmem, hLedge⟩ := hex
  have hLval : validCycleB v L = true :=
    𝓃.mp                (𝓃.mp                baseCycles_valid v (𝒹                 v)) L hLmem
  exact linkCycle_of_valid hLval hLedge

/-! ### Explicit Contraction of the 5-Fold Dunce Hat -/

private lemma floor_add_int (x : ℝ) (k : ℤ) : ⌊x + (k : ℝ)⌋ = ⌊x⌋ + k := by
  rw [𝓫               ]
  push_cast
  exact ⟨by linarith [𝓈            x], by linarith [𝒴                    x]⟩

private lemma fract_add_int (x : ℝ) (k : ℤ) : 𝓋         (x + (k : ℝ)) = 𝓋         x := by
  simp only [𝓋        , floor_add_int, Int.cast_add]
  ring

private lemma fract_eq_self_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 𝓋         x = x := by
  have hf : ⌊x⌋ = 0 := 𝓫.mpr                ⟨by simpa using h0, by simpa using h1⟩
  simp [𝓋        , hf]

private noncomputable def wrapP (p x : ℝ) : ℝ := p * 𝓋         (x / p)

private lemma wrapP_nonneg {p : ℝ} (hp : 0 < p) (x : ℝ) : 0 ≤ wrapP p x :=
  mul_nonneg hp.le (Int.fract_nonneg _)

private lemma wrapP_lt {p : ℝ} (hp : 0 < p) (x : ℝ) : wrapP p x < p := by
  dsimp only [wrapP]
  nlinarith [Int.fract_lt_one (x / p)]

private lemma wrapP_add_int {p : ℝ} (hp : 0 < p) (x : ℝ) (k : ℤ) :
    wrapP p (x + (k : ℝ) * p) = wrapP p x := by
  dsimp only [wrapP]
  rw [add_div, mul_div_cancel_right₀ _ hp.ne', fract_add_int]

private lemma wrapP_sub_int {p : ℝ} (hp : 0 < p) (x : ℝ) (k : ℤ) :
    wrapP p (x - (k : ℝ) * p) = wrapP p x := by
  have h : x - (k : ℝ) * p = x + ((-k : ℤ) : ℝ) * p := by push_cast; ring
  rw [h, wrapP_add_int hp]

private lemma wrapP_eq_self {p x : ℝ} (hp : 0 < p) (h0 : 0 ≤ x) (h1 : x < p) :
    wrapP p x = x := by
  dsimp only [wrapP]
  rw [fract_eq_self_of_mem (div_nonneg h0 hp.le) ((div_lt_one hp).mpr h1), mul_div_cancel₀ _ hp.ne']

private lemma wrapP_zero {p : ℝ} (hp : 0 < p) : wrapP p 0 = 0 := by
  simp [wrapP]

private lemma wrapP_self {p : ℝ} (hp : 0 < p) : wrapP p p = 0 := by
  simp [wrapP, div_self hp.ne']

private lemma wrapP_idem {p : ℝ} (hp : 0 < p) (x : ℝ) : wrapP p (wrapP p x) = wrapP p x :=
  wrapP_eq_self hp (wrapP_nonneg hp x) (wrapP_lt hp x)

private lemma wrapP_eq_iff_exists_int {p : ℝ} (hp : 0 < p) {x y : ℝ} :
    wrapP p x = wrapP p y ↔ ∃ k : ℤ, x - y = (k : ℝ) * p := by
  constructor
  · intro h
    dsimp only [wrapP] at h
    have hf : 𝓋         (x / p) = 𝓋         (y / p) := mul_left_cancel₀ hp.ne' h
    simp only [𝓋        ] at hf
    refine ⟨⌊x / p⌋ - ⌊y / p⌋, ?_⟩
    push_cast
    have hdiv : (x - y) / p = (⌊x / p⌋ : ℝ) - (⌊y / p⌋ : ℝ) := by rw [sub_div]; linarith
    calc x - y = ((x - y) / p) * p := (div_mul_cancel₀ _ hp.ne').symm
    _ = ((⌊x / p⌋ : ℝ) - (⌊y / p⌋ : ℝ)) * p := by rw [hdiv]
  · rintro ⟨k, hk⟩
    have hx : x = y + (k : ℝ) * p := by linarith
    rw [hx, wrapP_add_int hp]

private lemma continuous_comp_wrapP {Y : Type*} [TopologicalSpace Y] {p : ℝ} (hp : 0 < p)
    {g : ℝ → Y} (hg : ContinuousOn g (Icc 0 p)) (h0p : g 0 = g p) :
    Continuous (fun x => g (wrapP p x)) := by
  have hg_Icc : ∀ u ∈ Icc 0 p, g (wrapP p u) = g u := by
    intro u hu
    rcases lt_or_eq_of_le hu.2 with hlt | rfl
    · rw [wrapP_eq_self hp hu.1 hlt]
    · rw [wrapP_self hp, h0p]
  rw [continuous_iff_continuousAt]
  intro x₀
  let k : ℤ := ⌊x₀ / p⌋
  let A : Set ℝ := Icc (((k - 1 : ℤ) : ℝ) * p) ((k : ℝ) * p)
  let B : Set ℝ := Icc ((k : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p)
  have hkp1 : (((k - 1 : ℤ) : ℝ) * p) = (k : ℝ) * p - p := by push_cast; ring
  have hkp2 : (((k + 1 : ℤ) : ℝ) * p) = (k : ℝ) * p + p := by push_cast; ring
  have hcontA : ContinuousOn (fun x => g (wrapP p x)) A := by
    have hf : ContinuousOn (fun x => g (x - ((k - 1 : ℤ) : ℝ) * p)) A :=
      hg.comp (continuous_id.sub continuous_const).continuousOn fun x hx =>
        ⟨by linarith [hx.1], by linarith [hx.2, hkp1]⟩
    refine hf.congr fun x hx => ?_
    rw [← wrapP_sub_int hp x (k - 1)]
    exact hg_Icc _ ⟨by linarith [hx.1], by linarith [hx.2, hkp1]⟩
  have hcontB : ContinuousOn (fun x => g (wrapP p x)) B := by
    have hf : ContinuousOn (fun x => g (x - (k : ℝ) * p)) B :=
      hg.comp (continuous_id.sub continuous_const).continuousOn fun x hx =>
        ⟨by linarith [hx.1], by linarith [hx.2, hkp2]⟩
    refine hf.congr fun x hx => ?_
    rw [← wrapP_sub_int hp x k]
    exact hg_Icc _ ⟨by linarith [hx.1], by linarith [hx.2, hkp2]⟩
  have hAB : ContinuousOn (fun x => g (wrapP p x)) (A ∪ B) :=
    hcontA.union_of_isClosed hcontB isClosed_Icc isClosed_Icc
  have hlo : (((k - 1 : ℤ) : ℝ) * p) < x₀ := by
    push_cast
    have hk : (k : ℝ) * p ≤ x₀ := by
      have := 𝓈            (x₀ / p)
      rwa [le_div_iff₀ hp] at this
    nlinarith
  have hhi : x₀ < (((k + 1 : ℤ) : ℝ) * p) := by
    push_cast
    have hk : x₀ < ((k : ℝ) + 1) * p := by
      have := 𝒴                    (x₀ / p)
      rwa [div_lt_iff₀ hp] at this
    linarith
  have hsub : Ioo (((k - 1 : ℤ) : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p) ⊆ A ∪ B := by
    intro x hx
    rcases le_total x ((k : ℝ) * p) with hle | hge
    · exact Or.inl ⟨hx.1.le, hle⟩
    · exact Or.inr ⟨hge, hx.2.le⟩
  exact hAB.continuousAt (𝓪                      (isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩) hsub)

private lemma continuous_comp_wrapP_snd {α Y : Type*} [TopologicalSpace α] [TopologicalSpace Y]
    {p : ℝ} (hp : 0 < p) {G : α → ℝ → Y}
    (hG : ContinuousOn (fun q : α × ℝ => G q.1 q.2) (𝒰        ×ˢ Icc 0 p))
    (h0p : ∀ a, G a 0 = G a p) :
    Continuous (fun q : α × ℝ => G q.1 (wrapP p q.2)) := by
  have hG_Icc : ∀ a, ∀ u ∈ Icc 0 p, G a (wrapP p u) = G a u := by
    intro a u hu
    rcases lt_or_eq_of_le hu.2 with hlt | rfl
    · rw [wrapP_eq_self hp hu.1 hlt]
    · rw [wrapP_self hp, h0p a]
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, x₀⟩
  let k : ℤ := ⌊x₀ / p⌋
  let A : Set (α × ℝ) := 𝒰        ×ˢ Icc (((k - 1 : ℤ) : ℝ) * p) ((k : ℝ) * p)
  let B : Set (α × ℝ) := 𝒰        ×ˢ Icc ((k : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p)
  have hkp1 : (((k - 1 : ℤ) : ℝ) * p) = (k : ℝ) * p - p := by push_cast; ring
  have hkp2 : (((k + 1 : ℤ) : ℝ) * p) = (k : ℝ) * p + p := by push_cast; ring
  have hcontA : ContinuousOn (fun q : α × ℝ => G q.1 (wrapP p q.2)) A := by
    have hf : ContinuousOn (fun q : α × ℝ => G q.1 (q.2 - ((k - 1 : ℤ) : ℝ) * p)) A :=
      hG.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn fun q hq =>
        ⟨mem_univ _, by change 0 ≤ q.2 - _; linarith [hq.2.1], by change q.2 - _ ≤ p; linarith [hq.2.2, hkp1]⟩
    refine hf.congr fun q hq => ?_
    rw [← wrapP_sub_int hp q.2 (k - 1)]
    exact hG_Icc q.1 _ ⟨by linarith [hq.2.1], by linarith [hq.2.2, hkp1]⟩
  have hcontB : ContinuousOn (fun q : α × ℝ => G q.1 (wrapP p q.2)) B := by
    have hf : ContinuousOn (fun q : α × ℝ => G q.1 (q.2 - (k : ℝ) * p)) B :=
      hG.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn fun q hq =>
        ⟨mem_univ _, by change 0 ≤ q.2 - _; linarith [hq.2.1], by change q.2 - _ ≤ p; linarith [hq.2.2, hkp2]⟩
    refine hf.congr fun q hq => ?_
    rw [← wrapP_sub_int hp q.2 k]
    exact hG_Icc q.1 _ ⟨by linarith [hq.2.1], by linarith [hq.2.2, hkp2]⟩
  have hAB : ContinuousOn (fun q : α × ℝ => G q.1 (wrapP p q.2)) (A ∪ B) :=
    hcontA.union_of_isClosed hcontB (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
  have hlo : (((k - 1 : ℤ) : ℝ) * p) < x₀ := by
    push_cast
    have hk : (k : ℝ) * p ≤ x₀ := by
      have := 𝓈            (x₀ / p)
      rwa [le_div_iff₀ hp] at this
    nlinarith
  have hhi : x₀ < (((k + 1 : ℤ) : ℝ) * p) := by
    push_cast
    have hk : x₀ < ((k : ℝ) + 1) * p := by
      have := 𝒴                    (x₀ / p)
      rwa [div_lt_iff₀ hp] at this
    linarith
  have hsub : 𝒰        ×ˢ Ioo (((k - 1 : ℤ) : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p) ⊆ A ∪ B := by
    rintro ⟨a, x⟩ ⟨_, h1, h2⟩
    rcases le_total x ((k : ℝ) * p) with hle | hge
    · exact Or.inl ⟨mem_univ _, h1.le, hle⟩
    · exact Or.inr ⟨mem_univ _, hge, h2.le⟩
  exact hAB.continuousAt
    (𝓪                      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hlo, hhi⟩) hsub)

private noncomputable def psi0 (u : ℝ) : ℝ := min (12 * u) (18 * (1 - u))
private noncomputable def phiTilde (θ : ℝ) : ℝ := θ / 5 + psi0 (𝓋         (θ / 15))
private noncomputable def hTilde (θ u : ℝ) : ℝ := (1 - u) * phiTilde θ + u * (θ / 5)

private lemma continuous_phiTilde : Continuous phiTilde := by
  have hpsi : Continuous (fun θ : ℝ => psi0 (𝓋         (θ / 15))) := by
    have heq : (fun θ : ℝ => psi0 (𝓋         (θ / 15))) =
        (fun θ : ℝ => (fun y : ℝ => psi0 (y / 15)) (wrapP 15 θ)) := by
      ext θ; simp [wrapP, mul_div_cancel_left₀]
    rw [heq]
    refine continuous_comp_wrapP (by norm_num : (0 : ℝ) < 15) (g := fun y : ℝ => psi0 (y / 15)) ?_ ?_
    · exact (((continuous_const.mul (continuous_id.div_const 15)).min
        (continuous_const.mul (continuous_const.sub (continuous_id.div_const 15))))).continuousOn
    · simp [psi0]
  exact (continuous_id.div_const 5).add hpsi

private lemma continuous_hTilde : Continuous (fun p : ℝ × ℝ => hTilde p.1 p.2) :=
  ((continuous_const.sub continuous_snd).mul (continuous_phiTilde.comp continuous_fst)).add
    (continuous_snd.mul (continuous_fst.div_const 5))

private lemma phiTilde_add_mul_15 (θ : ℝ) (k : ℤ) :
    phiTilde (θ + (k : ℝ) * 15) = phiTilde θ + (k : ℝ) * 3 := by
  dsimp only [phiTilde]
  have h1 : (θ + (k : ℝ) * 15) / 15 = θ / 15 + (k : ℝ) := by ring
  rw [h1, fract_add_int]
  ring

private lemma hTilde_add_mul_15 (θ u : ℝ) (k : ℤ) :
    hTilde (θ + (k : ℝ) * 15) u = hTilde θ u + (k : ℝ) * 3 := by
  dsimp only [hTilde]
  rw [phiTilde_add_mul_15]
  ring

private lemma phiTilde_eq_on_le9 {θ : ℝ} (h0 : 0 ≤ θ) (h9 : θ ≤ 9) : phiTilde θ = θ := by
  dsimp only [phiTilde, psi0]
  rw [fract_eq_self_of_mem (by linarith) (by linarith)]
  rw [min_eq_left (by linarith)]
  ring

private lemma phiTilde_eq_on_ge9 {θ : ℝ} (h9 : 9 ≤ θ) (h15 : θ < 15) : phiTilde θ = 18 - θ := by
  dsimp only [phiTilde, psi0]
  rw [fract_eq_self_of_mem (by linarith) (by linarith)]
  rw [min_eq_right (by linarith)]
  ring

private lemma hatFn_zero_eq_len {L : ℕ} (hL : 3 ≤ L) (j : Fin L) :
    hatFn L j 0 = hatFn L j (L : ℝ) := by
  have hLr : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  dsimp only [hatFn]
  split_ifs with hj0
  · rw [sub_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
      max_eq_left (by linarith : (0 : ℝ) - ((L : ℝ) - 1) ≤ 0), add_zero,
      max_eq_left (by linarith : (1 : ℝ) - (L : ℝ) ≤ 0), zero_add,
      show (L : ℝ) - ((L : ℝ) - 1) = 1 by ring, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  · have hj1 : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast 𝓣                  hj0
    have hjL : (j.1 : ℝ) ≤ (L : ℝ) - 1 := by
      have : j.1 + 1 ≤ L := j.2
      have : (j.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    rw [zero_sub, abs_neg, abs_of_nonneg (by linarith), max_eq_left (by linarith),
      abs_of_nonneg (by linarith), max_eq_left (by linarith)]

private lemma hatFn_inj {L : ℕ} (hL : 3 ≤ L) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁ ∧ t₁ < (L : ℝ)) (ht₂ : 0 ≤ t₂ ∧ t₂ < (L : ℝ))
    (heq : ∀ j : Fin L, hatFn L j t₁ = hatFn L j t₂) : t₁ = t₂ := by
  let k₁ : ℕ := 𝓊         ⌊t₁⌋
  have hk₁_lt : k₁ < L := by
    have hfl : ⌊t₁⌋ < (L : ℤ) := 𝓒.mpr            (by exact_mod_cast ht₁.2)
    have hfn : 0 ≤ ⌊t₁⌋ := 𝒥.mpr                ht₁.1
    omega
  have hk₁_le : (k₁ : ℝ) ≤ t₁ := by
    have hfn : 0 ≤ ⌊t₁⌋ := 𝒥.mpr                ht₁.1
    have h1 : (k₁ : ℤ) = ⌊t₁⌋ := 𝒬                   hfn
    have h2 : (k₁ : ℝ) = (⌊t₁⌋ : ℝ) := by exact_mod_cast h1
    rw [h2]; exact 𝓈            t₁
  have hk₁_hi : t₁ < (k₁ : ℝ) + 1 := by
    have hfn : 0 ≤ ⌊t₁⌋ := 𝒥.mpr                ht₁.1
    have h1 : (k₁ : ℤ) = ⌊t₁⌋ := 𝒬                   hfn
    have h2 : (k₁ : ℝ) = (⌊t₁⌋ : ℝ) := by exact_mod_cast h1
    rw [h2]; exact 𝒴                    t₁
  let k₂ : ℕ := 𝓊         ⌊t₂⌋
  have hk₂_lt : k₂ < L := by
    have hfl : ⌊t₂⌋ < (L : ℤ) := 𝓒.mpr            (by exact_mod_cast ht₂.2)
    have hfn : 0 ≤ ⌊t₂⌋ := 𝒥.mpr                ht₂.1
    omega
  have hk₂_le : (k₂ : ℝ) ≤ t₂ := by
    have hfn : 0 ≤ ⌊t₂⌋ := 𝒥.mpr                ht₂.1
    have h1 : (k₂ : ℤ) = ⌊t₂⌋ := 𝒬                   hfn
    have h2 : (k₂ : ℝ) = (⌊t₂⌋ : ℝ) := by exact_mod_cast h1
    rw [h2]; exact 𝓈            t₂
  have hk₂_hi : t₂ < (k₂ : ℝ) + 1 := by
    have hfn : 0 ≤ ⌊t₂⌋ := 𝒥.mpr                ht₂.1
    have h1 : (k₂ : ℤ) = ⌊t₂⌋ := 𝒬                   hfn
    have h2 : (k₂ : ℝ) = (⌊t₂⌋ : ℝ) := by exact_mod_cast h1
    rw [h2]; exact 𝒴                    t₂
  have hsec₁ := hatFn_sector hL hk₁_lt hk₁_le hk₁_hi.le
  have hsec₂ := hatFn_sector hL hk₂_lt hk₂_le hk₂_hi.le
  let a₁ : Fin L := ⟨k₁, hk₁_lt⟩
  let b₁ : Fin L := ⟨(k₁ + 1) % L, 𝒢          _ (by omega)⟩
  let a₂ : Fin L := ⟨k₂, hk₂_lt⟩
  let b₂ : Fin L := ⟨(k₂ + 1) % L, 𝒢          _ (by omega)⟩
  have ha₁_pos : 0 < hatFn L a₁ t₂ := by
    rw [← heq a₁, hsec₁.1]; linarith
  have ha₁_in : a₁ = a₂ ∨ a₁ = b₂ := by
    by_contra hnot
    push_neg at hnot
    have := hsec₂.2.2 a₁ hnot.1 hnot.2
    linarith
  have ha₂_pos : 0 < hatFn L a₂ t₁ := by
    rw [heq a₂, hsec₂.1]; linarith
  have ha₂_in : a₂ = a₁ ∨ a₂ = b₁ := by
    by_contra hnot
    push_neg at hnot
    have := hsec₁.2.2 a₂ hnot.1 hnot.2
    linarith
  have hk_eq : k₁ = k₂ := by
    rcases ha₁_in with h | h
    · exact congrArg Fin.val h
    · rcases ha₂_in with h2 | h2
      · exact (congrArg Fin.val h2).symm
      · exfalso
        have h1v := congrArg Fin.val h
        have h2v := congrArg Fin.val h2
        dsimp only [a₁, b₁, a₂, b₂] at h1v h2v
        by_cases h1l : k₁ + 1 < L
        · rw [𝒞                h1l] at h2v
          by_cases h2l : k₂ + 1 < L
          · rw [𝒞                h2l] at h1v; omega
          · have : k₂ + 1 = L := by omega
            rw [this, 𝒽           ] at h1v; omega
        · have : k₁ + 1 = L := by omega
          rw [this, 𝒽           ] at h2v
          by_cases h2l : k₂ + 1 < L
          · rw [𝒞                h2l] at h1v; omega
          · have : k₂ + 1 = L := by omega
            rw [this, 𝒽           ] at h1v; omega
  have heq_a : hatFn L a₁ t₁ = hatFn L a₂ t₂ := by
    have haeq : a₁ = a₂ := Fin.ext hk_eq
    rw [← haeq, heq a₁]
  rw [hsec₁.1, hsec₂.1, hk_eq] at heq_a
  linarith

private noncomputable def circVec (y : ℝ) : Fin 19 → ℝ :=
  fun i => if hi : i.1 < 3 then hatFn 3 ⟨i.1, hi⟩ (wrapP 3 y) else 0

private lemma circVec_add_mul_3 (y : ℝ) (k : ℤ) : circVec (y + (k : ℝ) * 3) = circVec y := by
  ext i
  dsimp only [circVec]
  split_ifs
  · rw [wrapP_add_int (by norm_num : (0 : ℝ) < 3)]
  · rfl

private lemma continuous_circVec : Continuous circVec := by
  refine continuous_pi fun i => ?_
  dsimp only [circVec]
  split_ifs with hi
  · refine continuous_comp_wrapP (by norm_num : (0 : ℝ) < 3)
      (continuous_hatFn 3 ⟨i.1, hi⟩).continuousOn ?_
    simpa using hatFn_zero_eq_len (by norm_num : 3 ≤ 3) ⟨i.1, hi⟩
  · exact continuous_const

private lemma circVec_eval_lt3 (y : ℝ) (j : Fin 3) :
    circVec y ⟨j.1, by omega⟩ = hatFn 3 j (wrapP 3 y) := by
  dsimp only [circVec]
  rw [dif_pos j.2]

private lemma circ_tri_mem :
    ∀ j : Fin 3, inK5b (mVert ⟨j.1, by omega⟩) ⟨j.1, by omega⟩ ⟨(j.1 + 1) % 3, by omega⟩ = true := by
  decide

private lemma circVec_mem (y : ℝ) : circVec y ∈ polySet K5 := by
  let t : ℝ := wrapP 3 y
  have ht0 : 0 ≤ t := wrapP_nonneg (by norm_num) y
  have ht3 : t < 3 := wrapP_lt (by norm_num) y
  let k : ℕ := 𝓊         ⌊t⌋
  have hk_lt : k < 3 := by
    have h1 : ⌊t⌋ < (3 : ℤ) := 𝓒.mpr            (by exact_mod_cast ht3)
    have h2 : 0 ≤ ⌊t⌋ := 𝒥.mpr                ht0
    omega
  have hk_le : (k : ℝ) ≤ t := by
    have h2 : 0 ≤ ⌊t⌋ := 𝒥.mpr                ht0
    have h3 : (k : ℝ) = (⌊t⌋ : ℝ) := by exact_mod_cast 𝒬                   h2
    rw [h3]; exact 𝓈            t
  have hk_hi : t < (k : ℝ) + 1 := by
    have h2 : 0 ≤ ⌊t⌋ := 𝒥.mpr                ht0
    have h3 : (k : ℝ) = (⌊t⌋ : ℝ) := by exact_mod_cast 𝒬                   h2
    rw [h3]; exact 𝒴                    t
  have hsec := hatFn_sector (by norm_num : 3 ≤ 3) hk_lt hk_le hk_hi.le
  let a : Fin 19 := ⟨k, by omega⟩
  let b : Fin 19 := ⟨(k + 1) % 3, by omega⟩
  have hab : a ≠ b := by
    intro h; have := congrArg Fin.val h; dsimp only [a, b] at this; omega
  have hval : ∀ i : Fin 19,
      circVec y i = (if i = a then (k : ℝ) + 1 - t else 0) + (if i = b then t - (k : ℝ) else 0) := by
    intro i
    dsimp only [circVec]
    by_cases hia : i = a
    · subst hia
      have hi3 : a.1 < 3 := hk_lt
      rw [dif_pos hi3, if_pos rfl, if_neg hab, add_zero]
      exact hsec.1
    · by_cases hib : i = b
      · subst hib
        have hi3 : b.1 < 3 := 𝒢          _ (by omega)
        rw [dif_pos hi3, if_neg hab.symm, if_pos rfl, zero_add]
        exact hsec.2.1
      · rw [if_neg hia, if_neg hib, add_zero]
        by_cases hi3 : i.1 < 3
        · rw [dif_pos hi3]
          have h1 : (⟨i.1, hi3⟩ : Fin 3) ≠ ⟨k, hk_lt⟩ := fun h =>
            hia (Fin.ext (by simpa [a] using congrArg Fin.val h))
          have h2 : (⟨i.1, hi3⟩ : Fin 3) ≠ ⟨(k + 1) % 3, 𝒢          _ (by omega)⟩ := fun h =>
            hib (Fin.ext (by simpa [b] using congrArg Fin.val h))
          exact hsec.2.2 ⟨i.1, hi3⟩ h1 h2
        · rw [dif_neg hi3]
  refine ⟨fun i => by rw [hval i]; split_ifs <;> linarith, ?_, ?_⟩
  · simp_rw [hval, 𝓇                     , 𝓓                 , 𝒜              , ite_true]
    ring
  · let m : Fin 19 := mVert ⟨k, by omega⟩
    have htri : ({m, a, b} : Finset (Fin 19)) ∈ K5 :=
      inK5b_imp_mem (circ_tri_mem ⟨k, hk_lt⟩)
    refine ⟨{m, a, b}, htri, fun i hi => ?_⟩
    rw [hval i] at hi
    by_cases hia : i = a
    · simp [hia]
    · by_cases hib : i = b
      · simp [hib]
      · simp [hia, hib] at hi

private lemma circVec_inj {y₁ y₂ : ℝ} (h : circVec y₁ = circVec y₂) :
    ∃ k : ℤ, y₁ - y₂ = (k : ℝ) * 3 := by
  rw [← wrapP_eq_iff_exists_int (by norm_num : (0 : ℝ) < 3)]
  apply hatFn_inj (by norm_num : 3 ≤ 3)
    ⟨wrapP_nonneg (by norm_num) y₁, wrapP_lt (by norm_num) y₁⟩
    ⟨wrapP_nonneg (by norm_num) y₂, wrapP_lt (by norm_num) y₂⟩
  intro j
  have hj := congrFun h ⟨j.1, by omega⟩
  rwa [circVec_eval_lt3, circVec_eval_lt3] at hj

private lemma bVert_lt3 : ∀ i : Fin 15, (bVert i).1 < 3 := by decide
private lemma bVert_ne_succ : ∀ i : Fin 15, bVert i ≠ bVert (succ15 i) := by decide
private lemma succ15_ne_self : ∀ i : Fin 15, succ15 i ≠ i := by decide
private lemma succ15_succ15_ne : ∀ i : Fin 15, succ15 (succ15 i) ≠ i := by decide

private lemma mVert_inj : 𝓰                  mVert := by
  intro i j h
  have := congrArg Fin.val h
  dsimp only [mVert] at this
  exact Fin.ext (by omega)

private lemma mVert_ne_succ (i : Fin 15) : mVert i ≠ mVert (succ15 i) :=
  fun h => succ15_ne_self i (mVert_inj h).symm

private lemma mVert_ne_bVert (i j : Fin 15) : mVert i ≠ bVert j := by
  intro h
  have h1 := congrArg Fin.val h
  have h2 := bVert_lt3 j
  dsimp only [mVert] at h1
  omega

private lemma mVert_ne_cVert (i : Fin 15) : mVert i ≠ cVert := by
  intro h
  have h1 := congrArg Fin.val h
  dsimp only [mVert, cVert] at h1
  omega

private lemma bVert_ne_cVert (i : Fin 15) : bVert i ≠ cVert := by
  intro h
  have h1 := congrArg Fin.val h
  have h2 := bVert_lt3 i
  dsimp only [cVert] at h1
  omega

private lemma inner_tri_mem (i : Fin 15) : ({cVert, mVert i, mVert (succ15 i)} : Finset (Fin 19)) ∈ K5 := by
  apply inK5b_imp_mem
  have hall : (𝓁             15).all (fun j => inK5b cVert (mVert j) (mVert (succ15 j))) = true := by decide
  exact 𝓃.mp                hall i (𝒹                 i)

private lemma outer_up_tri_mem (i : Fin 15) : ({mVert i, bVert i, bVert (succ15 i)} : Finset (Fin 19)) ∈ K5 := by
  apply inK5b_imp_mem
  have hall : (𝓁             15).all (fun j => inK5b (mVert j) (bVert j) (bVert (succ15 j))) = true := by decide
  exact 𝓃.mp                hall i (𝒹                 i)

private lemma outer_lo_tri_mem (i : Fin 15) : ({mVert i, mVert (succ15 i), bVert (succ15 i)} : Finset (Fin 19)) ∈ K5 := by
  apply inK5b_imp_mem
  have hall : (𝓁             15).all (fun j => inK5b (mVert j) (mVert (succ15 j)) (bVert (succ15 j))) = true := by decide
  exact 𝓃.mp                hall i (𝒹                 i)

private noncomputable def qInnerVec (r θ : ℝ) : Fin 19 → ℝ :=
  fun v =>
    if v = cVert then 1 - 2 * r
    else if hv : 3 ≤ v.1 ∧ v.1 < 18 then 2 * r * hatFn 15 ⟨v.1 - 3, by omega⟩ θ
    else 0

private noncomputable def qOuterSec (i : Fin 15) (t s : ℝ) : Fin 19 → ℝ :=
  fun v =>
    (if v = mVert i then 1 - max t s else 0) +
    (if v = mVert (succ15 i) then max 0 (s - t) else 0) +
    (if v = bVert i then max 0 (t - s) else 0) +
    (if v = bVert (succ15 i) then min t s else 0)

private noncomputable def q015Vec (r θ : ℝ) : Fin 19 → ℝ :=
  if r ≤ 1 / 2 then qInnerVec r θ
  else
    let k : ℕ := min 14 (𝓊         ⌊θ⌋)
    qOuterSec ⟨k, by omega⟩ (2 * r - 1) (θ - (k : ℝ))

private noncomputable def qVec (r : I) (θ : ℝ) : Fin 19 → ℝ :=
  q015Vec (r : ℝ) (wrapP 15 θ)

private lemma qOuterSec_one_eq_zero (i : Fin 15) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    qOuterSec i t 1 = qOuterSec (succ15 i) t 0 := by
  ext v
  dsimp only [qOuterSec]
  rw [max_eq_right ht1, sub_self, max_eq_right (sub_nonneg.mpr ht1),
    max_eq_left (sub_nonpos.mpr ht1), min_eq_left ht1,
    max_eq_left ht0, max_eq_left (by linarith : (0 : ℝ) - t ≤ 0),
    max_eq_right (by linarith : (0 : ℝ) ≤ t - 0), min_eq_right ht0]
  simp only [ite_self, add_zero, zero_add, sub_zero]

private lemma qInnerVec_half_eq_qOuterSec {k : ℕ} (hk : k < 15) {θ : ℝ}
    (h1 : (k : ℝ) ≤ θ) (h2 : θ ≤ (k : ℝ) + 1) :
    qInnerVec (1 / 2) θ = qOuterSec ⟨k, hk⟩ 0 (θ - (k : ℝ)) := by
  have hsec := hatFn_sector (by norm_num : 3 ≤ 15) hk h1 h2
  have hs0 : 0 ≤ θ - (k : ℝ) := by linarith
  have hs1 : θ - (k : ℝ) ≤ 1 := by linarith
  ext v
  dsimp only [qInnerVec, qOuterSec]
  rw [max_eq_right hs0, sub_zero, max_eq_right hs0, max_eq_left (by linarith : 0 - (θ - (k : ℝ)) ≤ 0),
    min_eq_left hs0]
  simp only [ite_self, add_zero]
  by_cases hvc : v = cVert
  · subst hvc
    rw [if_pos rfl, if_neg (mVert_ne_cVert _).symm, if_neg (mVert_ne_cVert _).symm]; norm_num
  · rw [if_neg hvc]
    by_cases h1 : v = mVert ⟨k, hk⟩
    · subst h1
      have hv3 : 3 ≤ (mVert ⟨k, hk⟩).1 ∧ (mVert ⟨k, hk⟩).1 < 18 := by dsimp [mVert]; omega
      rw [dif_pos hv3, if_pos rfl, if_neg (mVert_ne_succ _), add_zero]
      have hidx : (⟨(mVert ⟨k, hk⟩).1 - 3, by omega⟩ : Fin 15) = ⟨k, hk⟩ := by
        apply Fin.ext; dsimp [mVert]; omega
      rw [hidx, hsec.1]; ring
    · by_cases h2 : v = mVert (succ15 ⟨k, hk⟩)
      · subst h2
        have hv3 : 3 ≤ (mVert (succ15 ⟨k, hk⟩)).1 ∧ (mVert (succ15 ⟨k, hk⟩)).1 < 18 := by
          dsimp [mVert]; omega
        rw [dif_pos hv3, if_neg (mVert_ne_succ _).symm, if_pos rfl, zero_add]
        have hidx : (⟨(mVert (succ15 ⟨k, hk⟩)).1 - 3, by omega⟩ : Fin 15) =
            ⟨(k + 1) % 15, 𝒢          _ (by omega)⟩ := by
          apply Fin.ext; dsimp [mVert, succ15]; omega
        rw [hidx, hsec.2.1]; ring
      · rw [if_neg h1, if_neg h2, add_zero]
        by_cases hv3 : 3 ≤ v.1 ∧ v.1 < 18
        · rw [dif_pos hv3]
          have hne1 : (⟨v.1 - 3, by omega⟩ : Fin 15) ≠ ⟨k, hk⟩ := fun h => by
            apply h1; apply Fin.ext; have := congrArg Fin.val h; dsimp [mVert] at *; omega
          have hne2 : (⟨v.1 - 3, by omega⟩ : Fin 15) ≠ ⟨(k + 1) % 15, 𝒢          _ (by omega)⟩ := fun h => by
            apply h2; apply Fin.ext; have := congrArg Fin.val h; dsimp [mVert, succ15] at *; omega
          rw [hsec.2.2 _ hne1 hne2, mul_zero]
        · rw [dif_neg hv3]

private lemma q015Vec_eq_qOuterSec {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 1)
    {k : ℕ} (hk : k < 15) {θ : ℝ} (h1 : (k : ℝ) ≤ θ) (h2 : θ ≤ (k : ℝ) + 1) :
    q015Vec r θ = qOuterSec ⟨k, hk⟩ (2 * r - 1) (θ - (k : ℝ)) := by
  rcases eq_or_lt_of_le hr1 with rfl | hgt
  · dsimp only [q015Vec]
    rw [if_pos le_rfl]
    have h0 : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
    rw [h0]
    exact qInnerVec_half_eq_qOuterSec hk h1 h2
  · dsimp only [q015Vec]
    rw [if_neg (not_le.mpr hgt)]
    rcases lt_or_eq_of_le h2 with hlt | rfl
    · have hfl : ⌊θ⌋ = (k : ℤ) := 𝓫.mpr                ⟨by exact_mod_cast h1, by exact_mod_cast hlt⟩
      have hto : 𝓊         ⌊θ⌋ = k := by rw [hfl]; simp
      have hmin : min 14 (𝓊         ⌊θ⌋) = k := by rw [hto]; omega
      simp only [hmin]
    · have hfl : ⌊(k : ℝ) + 1⌋ = ((k + 1 : ℕ) : ℤ) := by
        rw [𝓫               ]; push_cast; exact ⟨le_rfl, by linarith⟩
      have hto : 𝓊         ⌊(k : ℝ) + 1⌋ = k + 1 := by rw [hfl]; simp
      by_cases hk14 : k < 14
      · have hmin : min 14 (𝓊         ⌊(k : ℝ) + 1⌋) = k + 1 := by rw [hto]; omega
        simp only [hmin]
        have hsub0 : (k : ℝ) + 1 - ((k + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
        have hsub1 : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
        rw [hsub0, hsub1]
        have hsucc : (⟨k + 1, by omega⟩ : Fin 15) = succ15 ⟨k, hk⟩ := by
          apply Fin.ext; dsimp [succ15]; rw [𝒞                (by omega)]
        rw [hsucc, qOuterSec_one_eq_zero _ (by linarith) (by linarith)]
      · have hk14' : k = 14 := by omega
        subst hk14'
        have hmin : min 14 (𝓊         ⌊((14 : ℕ) : ℝ) + 1⌋) = 14 := by rw [hto]; simp
        simp only [hmin]

private lemma q015Vec_zero_eq_fifteen (r : I) : q015Vec (r : ℝ) 0 = q015Vec (r : ℝ) 15 := by
  rcases le_or_gt (r : ℝ) (1 / 2) with hle | hgt
  · dsimp only [q015Vec]
    rw [if_pos hle, if_pos hle]
    ext v
    dsimp only [qInnerVec]
    split_ifs with hvc hv3
    · rfl
    · congr 1; exact hatFn_zero_eq_len (by norm_num : 3 ≤ 15) ⟨v.1 - 3, by omega⟩
    · rfl
  · rw [q015Vec_eq_qOuterSec hgt.le r.2.2 (by omega : 0 < 15) (by norm_num) (by norm_num),
      q015Vec_eq_qOuterSec hgt.le r.2.2 (by omega : 14 < 15) (by norm_num) (by norm_num)]
    have h1 : (0 : ℝ) - (0 : ℕ) = 0 := by norm_num
    have h2 : (15 : ℝ) - (14 : ℕ) = 1 := by norm_num
    rw [h1, h2, qOuterSec_one_eq_zero _ (by linarith) (by linarith [r.2.2])]
    have hs : succ15 ⟨14, by omega⟩ = ⟨0, by omega⟩ := by decide
    rw [hs]

private lemma continuousOn_q015Vec :
    ContinuousOn (fun p : I × ℝ => q015Vec (p.1 : ℝ) p.2) (𝒰        ×ˢ Icc 0 15) := by
  let L : Set I := {r : I | (r : ℝ) ≤ 1 / 2}
  let R : Set I := {r : I | 1 / 2 ≤ (r : ℝ)}
  have hL_cl : IsClosed L := isClosed_le continuous_subtype_val continuous_const
  have hR_cl : IsClosed R := isClosed_le continuous_const continuous_subtype_val
  have hcontL : ContinuousOn (fun p : I × ℝ => q015Vec (p.1 : ℝ) p.2) (L ×ˢ Icc 0 15) := by
    have hf : Continuous (fun p : I × ℝ => qInnerVec (p.1 : ℝ) p.2) := by
      refine continuous_pi fun v => ?_
      dsimp only [qInnerVec]
      split_ifs with hvc hv3
      · exact continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
      · exact (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_hatFn 15 ⟨v.1 - 3, by omega⟩).comp continuous_snd)
      · exact continuous_const
    refine hf.continuousOn.congr fun p hp => ?_
    have hle : (p.1 : ℝ) ≤ 1 / 2 := hp.1
    dsimp only [q015Vec]; rw [if_pos hle]
  have hcontR_sec : ∀ (k : ℕ) (hk : k < 15),
      ContinuousOn (fun p : I × ℝ => q015Vec (p.1 : ℝ) p.2) (R ×ˢ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hf : Continuous (fun p : I × ℝ => qOuterSec ⟨k, hk⟩ (2 * (p.1 : ℝ) - 1) (p.2 - (k : ℝ))) := by
      refine continuous_pi fun v => ?_
      dsimp only [qOuterSec]
      have ht : Continuous (fun p : I × ℝ => 2 * (p.1 : ℝ) - 1) :=
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const
      have hs : Continuous (fun p : I × ℝ => p.2 - (k : ℝ)) := continuous_snd.sub continuous_const
      refine Continuous.add (Continuous.add (Continuous.add ?_ ?_) ?_) ?_
      · by_cases h : v = mVert ⟨k, hk⟩
        · have hc : Continuous (fun p : I × ℝ => 1 - max (2 * (p.1 : ℝ) - 1) (p.2 - (k : ℝ))) :=
            continuous_const.sub (ht.max hs)
          simpa [h] using hc
        · simpa [h] using (continuous_const : Continuous (fun _ : I × ℝ => (0 : ℝ)))
      · by_cases h : v = mVert (succ15 ⟨k, hk⟩)
        · simpa [h] using continuous_const.max (hs.sub ht)
        · simpa [h] using (continuous_const : Continuous (fun _ : I × ℝ => (0 : ℝ)))
      · by_cases h : v = bVert ⟨k, hk⟩
        · simpa [h] using continuous_const.max (ht.sub hs)
        · simpa [h] using (continuous_const : Continuous (fun _ : I × ℝ => (0 : ℝ)))
      · by_cases h : v = bVert (succ15 ⟨k, hk⟩)
        · simpa [h] using ht.min hs
        · simpa [h] using (continuous_const : Continuous (fun _ : I × ℝ => (0 : ℝ)))
    refine hf.continuousOn.congr fun p hp => ?_
    exact q015Vec_eq_qOuterSec hp.1 p.1.2.2 hk hp.2.1 (by push_cast at hp; exact hp.2.2)
  have hcontR_upto : ∀ n : ℕ, n ≤ 15 →
      ContinuousOn (fun p : I × ℝ => q015Vec (p.1 : ℝ) p.2) (R ×ˢ Icc 0 (n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine (hcontR_sec 0 (by omega)).mono fun p hp => ?_
      have hp2 : p.2 ≤ 0 := by simpa using hp.2.2
      refine ⟨hp.1, by simpa using hp.2.1, by push_cast; linarith⟩
    | succ k ih =>
      intro hk15
      have h1 := ih (by omega)
      have h2 := hcontR_sec k (by omega)
      have hu := h1.union_of_isClosed h2 (hR_cl.prod isClosed_Icc) (hR_cl.prod isClosed_Icc)
      refine hu.mono fun p hp => ?_
      rcases le_total p.2 (k : ℝ) with hle | hge
      · exact Or.inl ⟨hp.1, hp.2.1, hle⟩
      · exact Or.inr ⟨hp.1, hge, hp.2.2⟩
  have hcontR : ContinuousOn (fun p : I × ℝ => q015Vec (p.1 : ℝ) p.2) (R ×ˢ Icc 0 15) := by
    simpa using hcontR_upto 15 le_rfl
  have hunion := hcontL.union_of_isClosed hcontR (hL_cl.prod isClosed_Icc) (hR_cl.prod isClosed_Icc)
  refine hunion.mono fun p hp => ?_
  rcases le_total (p.1 : ℝ) (1 / 2) with hle | hge
  · exact Or.inl ⟨hle, hp.2⟩
  · exact Or.inr ⟨hge, hp.2⟩

private lemma continuous_qVec : Continuous (fun p : I × ℝ => qVec p.1 p.2) :=
  continuous_comp_wrapP_snd (by norm_num : (0 : ℝ) < 15) continuousOn_q015Vec q015Vec_zero_eq_fifteen

private lemma qVec_add_mul_15 (r : I) (θ : ℝ) (k : ℤ) : qVec r (θ + (k : ℝ) * 15) = qVec r θ := by
  dsimp only [qVec]
  rw [wrapP_add_int (by norm_num : (0 : ℝ) < 15)]

private lemma qVec_mem (r : I) (θ : ℝ) : qVec r θ ∈ polySet K5 := by
  let th : ℝ := wrapP 15 θ
  have hth0 : 0 ≤ th := wrapP_nonneg (by norm_num) θ
  have hth15 : th < 15 := wrapP_lt (by norm_num) θ
  let k : ℕ := 𝓊         ⌊th⌋
  have hk_lt : k < 15 := by
    have h1 : ⌊th⌋ < (15 : ℤ) := 𝓒.mpr            (by exact_mod_cast hth15)
    have h2 : 0 ≤ ⌊th⌋ := 𝒥.mpr                hth0
    omega
  have hk_le : (k : ℝ) ≤ th := by
    have h2 : 0 ≤ ⌊th⌋ := 𝒥.mpr                hth0
    have h3 : (k : ℝ) = (⌊th⌋ : ℝ) := by exact_mod_cast 𝒬                   h2
    rw [h3]; exact 𝓈            th
  have hk_hi : th < (k : ℝ) + 1 := by
    have h2 : 0 ≤ ⌊th⌋ := 𝒥.mpr                hth0
    have h3 : (k : ℝ) = (⌊th⌋ : ℝ) := by exact_mod_cast 𝒬                   h2
    rw [h3]; exact 𝒴                    th
  let i : Fin 15 := ⟨k, hk_lt⟩
  let s : ℝ := th - (k : ℝ)
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 := by linarith
  rcases le_or_gt (r : ℝ) (1 / 2) with hle | hgt
  · have hsec := hatFn_sector (by norm_num : 3 ≤ 15) hk_lt hk_le hk_hi.le
    have hval : ∀ v : Fin 19, qVec r θ v =
        (if v = cVert then 1 - 2 * (r : ℝ) else 0) +
        (if v = mVert i then 2 * (r : ℝ) * (1 - s) else 0) +
        (if v = mVert (succ15 i) then 2 * (r : ℝ) * s else 0) := by
      intro v
      dsimp only [qVec, q015Vec]
      rw [if_pos hle]
      dsimp only [qInnerVec]
      by_cases hvc : v = cVert
      · subst hvc
        rw [if_pos rfl, if_pos rfl, if_neg (mVert_ne_cVert _).symm, if_neg (mVert_ne_cVert _).symm]
        ring
      · rw [if_neg hvc, if_neg hvc, zero_add]
        by_cases h1 : v = mVert i
        · subst h1
          have hv3 : 3 ≤ (mVert i).1 ∧ (mVert i).1 < 18 := by dsimp [mVert]; omega
          rw [dif_pos hv3, if_pos rfl, if_neg (mVert_ne_succ i), add_zero]
          have hidx : (⟨(mVert i).1 - 3, by omega⟩ : Fin 15) = ⟨k, hk_lt⟩ := by
            apply Fin.ext; dsimp [mVert, i]; omega
          rw [hidx, hsec.1]; dsimp only [s]; ring
        · by_cases h2 : v = mVert (succ15 i)
          · subst h2
            have hv3 : 3 ≤ (mVert (succ15 i)).1 ∧ (mVert (succ15 i)).1 < 18 := by dsimp [mVert]; omega
            rw [dif_pos hv3, if_neg (mVert_ne_succ i).symm, if_pos rfl, zero_add]
            have hidx : (⟨(mVert (succ15 i)).1 - 3, by omega⟩ : Fin 15) =
                ⟨(k + 1) % 15, 𝒢          _ (by omega)⟩ := by
              apply Fin.ext; dsimp [mVert, succ15, i]; omega
            rw [hidx, hsec.2.1]
          · rw [if_neg h1, if_neg h2, add_zero]
            by_cases hv3 : 3 ≤ v.1 ∧ v.1 < 18
            · rw [dif_pos hv3]
              have hne1 : (⟨v.1 - 3, by omega⟩ : Fin 15) ≠ ⟨k, hk_lt⟩ := fun h => by
                apply h1; apply Fin.ext; have := congrArg Fin.val h; dsimp [mVert, i] at *; omega
              have hne2 : (⟨v.1 - 3, by omega⟩ : Fin 15) ≠ ⟨(k + 1) % 15, 𝒢          _ (by omega)⟩ := fun h => by
                apply h2; apply Fin.ext; have := congrArg Fin.val h; dsimp [mVert, succ15, i] at *; omega
              rw [hsec.2.2 _ hne1 hne2, mul_zero]
            · rw [dif_neg hv3]
    refine ⟨fun v => by rw [hval v]; split_ifs <;> nlinarith [r.2.1], ?_, ?_⟩
    · simp_rw [hval, 𝓇                     , 𝓓                 , 𝒜              , ite_true]
      ring
    · refine ⟨{cVert, mVert i, mVert (succ15 i)}, inner_tri_mem i, fun v hv => ?_⟩
      rw [hval v] at hv
      by_cases h1 : v = cVert
      · simp [h1]
      · by_cases h2 : v = mVert i
        · simp [h2]
        · by_cases h3 : v = mVert (succ15 i)
          · simp [h3]
          · simp [h1, h2, h3] at hv
  · have hq : qVec r θ = qOuterSec i (2 * (r : ℝ) - 1) s :=
      q015Vec_eq_qOuterSec hgt.le r.2.2 hk_lt hk_le hk_hi.le
    let t : ℝ := 2 * (r : ℝ) - 1
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := by linarith [r.2.2]
    rw [hq]
    refine ⟨fun v => ?_, ?_, ?_⟩
    · dsimp only [qOuterSec]
      have h1 : 0 ≤ 1 - max t s := by linarith [max_le ht1 hs1]
      have h2 : 0 ≤ max 0 (s - t) := le_max_left _ _
      have h3 : 0 ≤ max 0 (t - s) := le_max_left _ _
      have h4 : 0 ≤ min t s := le_min ht0 hs0
      split_ifs <;> linarith
    · simp_rw [qOuterSec, 𝓇                     , 𝓓                 , 𝒜              , ite_true]
      rcases le_total s t with hst | hts
      · rw [max_eq_left hst, max_eq_left (by linarith), max_eq_right (by linarith), min_eq_right hst]; ring
      · rw [max_eq_right hts, max_eq_right (by linarith), max_eq_left (by linarith), min_eq_left hts]; ring
    · rcases le_total s t with hst | hts
      · refine ⟨{mVert i, bVert i, bVert (succ15 i)}, outer_up_tri_mem i, fun v hv => ?_⟩
        dsimp only [qOuterSec] at hv
        rw [max_eq_left (by linarith : s - t ≤ 0)] at hv
        by_cases h1 : v = mVert i
        · simp [h1]
        · by_cases h2 : v = bVert i
          · simp [h2]
          · by_cases h3 : v = bVert (succ15 i)
            · simp [h3]
            · simp [h1, h2, h3] at hv
      · refine ⟨{mVert i, mVert (succ15 i), bVert (succ15 i)}, outer_lo_tri_mem i, fun v hv => ?_⟩
        dsimp only [qOuterSec] at hv
        rw [max_eq_left (by linarith : t - s ≤ 0)] at hv
        by_cases h1 : v = mVert i
        · simp [h1]
        · by_cases h2 : v = mVert (succ15 i)
          · simp [h2]
          · by_cases h3 : v = bVert (succ15 i)
            · simp [h3]
            · simp [h1, h2, h3] at hv

private lemma qVec_zero (θ : ℝ) : qVec 0 θ = eVec19 cVert := by
  ext v
  have h0r : ((0 : I) : ℝ) = 0 := rfl
  dsimp only [qVec, q015Vec, eVec19]
  rw [h0r, if_pos (by norm_num)]
  dsimp only [qInnerVec]
  split_ifs <;> ring

private lemma bVert_lt9_mod : ∀ i : Fin 15, i.1 < 9 →
    (bVert i).1 = i.1 % 3 ∧ (bVert (succ15 i)).1 = (i.1 % 3 + 1) % 3 := by decide

private lemma bVert_ge9_mod : ∀ i : Fin 15, 9 ≤ i.1 →
    (bVert i).1 = ((17 - i.1) % 3 + 1) % 3 ∧ (bVert (succ15 i)).1 = (17 - i.1) % 3 ∧
    (bVert i).1 = (18 - i.1) % 3 := by decide

private lemma qVec_one (θ : ℝ) : qVec 1 θ = circVec (phiTilde θ) := by
  have hper : circVec (phiTilde θ) = circVec (phiTilde (wrapP 15 θ)) := by
    let m : ℤ := ⌊θ / 15⌋
    have hθ : θ = wrapP 15 θ + (m : ℝ) * 15 := by
      dsimp only [wrapP, 𝓋        , m]
      ring
    conv_lhs => rw [hθ]
    rw [phiTilde_add_mul_15, circVec_add_mul_3]
  rw [hper]
  dsimp only [qVec]
  let th : ℝ := wrapP 15 θ
  have hth0 : 0 ≤ th := wrapP_nonneg (by norm_num) θ
  have hth15 : th < 15 := wrapP_lt (by norm_num) θ
  let k : ℕ := 𝓊         ⌊th⌋
  have hk_lt : k < 15 := by
    have h1 : ⌊th⌋ < (15 : ℤ) := 𝓒.mpr            (by exact_mod_cast hth15)
    have h2 : 0 ≤ ⌊th⌋ := 𝒥.mpr                hth0
    omega
  have hk_le : (k : ℝ) ≤ th := by
    have h2 : 0 ≤ ⌊th⌋ := 𝒥.mpr                hth0
    have h3 : (k : ℝ) = (⌊th⌋ : ℝ) := by exact_mod_cast 𝒬                   h2
    rw [h3]; exact 𝓈            th
  have hk_hi : th < (k : ℝ) + 1 := by
    have h2 : 0 ≤ ⌊th⌋ := 𝒥.mpr                hth0
    have h3 : (k : ℝ) = (⌊th⌋ : ℝ) := by exact_mod_cast 𝒬                   h2
    rw [h3]; exact 𝒴                    th
  let i : Fin 15 := ⟨k, hk_lt⟩
  let s : ℝ := th - (k : ℝ)
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s < 1 := by linarith
  have h1r : ((1 : I) : ℝ) = 1 := rfl
  rw [h1r, q015Vec_eq_qOuterSec (by norm_num) le_rfl hk_lt hk_le hk_hi.le]
  have h21 : 2 * (1 : ℝ) - 1 = 1 := by norm_num
  rw [h21]
  have hq_val : ∀ v : Fin 19, qOuterSec i 1 s v =
      (if v = bVert i then 1 - s else 0) + (if v = bVert (succ15 i) then s else 0) := by
    intro v
    dsimp only [qOuterSec]
    rw [max_eq_left hs1.le, sub_self, max_eq_left (by linarith : s - 1 ≤ 0),
      max_eq_right (by linarith : (0 : ℝ) ≤ 1 - s), min_eq_right hs1.le]
    simp only [ite_self, add_zero, zero_add]
  by_cases hk9 : k < 9
  · have hth9 : th ≤ 9 := by
      have : (k : ℝ) + 1 ≤ 9 := by exact_mod_cast (show k + 1 ≤ 9 by omega)
      linarith
    rw [phiTilde_eq_on_le9 hth0 hth9]
    have hmod := bVert_lt9_mod i (by dsimp [i]; omega)
    let r3 : ℕ := k % 3
    have hwrap : wrapP 3 th = (r3 : ℝ) + s := by
      have hk_div : th = ((r3 : ℝ) + s) + (((k / 3 : ℕ) : ℤ) : ℝ) * 3 := by
        have hnat : k = 3 * (k / 3) + k % 3 := (𝓻               k 3).symm
        have hreal : (k : ℝ) = 3 * ((k / 3 : ℕ) : ℝ) + (r3 : ℝ) := by exact_mod_cast hnat
        simp only [𝓸               ]; dsimp only [s]; linarith
      rw [hk_div, wrapP_add_int (by norm_num : (0 : ℝ) < 3),
        wrapP_eq_self (by norm_num) (by positivity) (by
          have : (r3 : ℝ) ≤ 2 := by exact_mod_cast (show r3 ≤ 2 by omega)
          linarith)]
    have hsec := hatFn_sector (by norm_num : 3 ≤ 3) (show r3 < 3 by omega)
      (by linarith : (r3 : ℝ) ≤ (r3 : ℝ) + s) (by linarith : (r3 : ℝ) + s ≤ (r3 : ℝ) + 1)
    ext v
    rw [hq_val v]
    dsimp only [circVec]
    rw [hwrap]
    by_cases h1 : v = bVert i
    · subst h1
      rw [if_pos rfl, if_neg (bVert_ne_succ i), add_zero, dif_pos (bVert_lt3 i)]
      have hidx : (⟨(bVert i).1, bVert_lt3 i⟩ : Fin 3) = ⟨r3, by omega⟩ := by
        apply Fin.ext; dsimp [r3, i] at hmod ⊢; exact hmod.1
      rw [hidx, hsec.1]; ring
    · by_cases h2 : v = bVert (succ15 i)
      · subst h2
        rw [if_neg (bVert_ne_succ i).symm, if_pos rfl, zero_add, dif_pos (bVert_lt3 (succ15 i))]
        have hidx : (⟨(bVert (succ15 i)).1, bVert_lt3 (succ15 i)⟩ : Fin 3) =
            ⟨(r3 + 1) % 3, 𝒢          _ (by omega)⟩ := by
          apply Fin.ext; dsimp [r3, i] at hmod ⊢; exact hmod.2
        rw [hidx, hsec.2.1]; ring
      · rw [if_neg h1, if_neg h2, add_zero]
        by_cases hv3 : v.1 < 3
        · rw [dif_pos hv3]
          have hne1 : (⟨v.1, hv3⟩ : Fin 3) ≠ ⟨r3, by omega⟩ := fun h => by
            apply h1; apply Fin.ext; have h' := congrArg Fin.val h; dsimp [r3, i] at hmod h' ⊢; omega
          have hne2 : (⟨v.1, hv3⟩ : Fin 3) ≠ ⟨(r3 + 1) % 3, 𝒢          _ (by omega)⟩ := fun h => by
            apply h2; apply Fin.ext; have h' := congrArg Fin.val h; dsimp [r3, i] at hmod h' ⊢; omega
          exact (hsec.2.2 _ hne1 hne2).symm
        · rw [dif_neg hv3]
  · have hth9 : 9 ≤ th := by
      have : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 9 ≤ k by omega)
      linarith
    rw [phiTilde_eq_on_ge9 hth9 hth15]
    have hmod := bVert_ge9_mod i (by dsimp [i]; omega)
    rcases eq_or_lt_of_le hs0 with hs_eq | hs_pos
    · have hthk : th = (k : ℝ) := by dsimp only [s] at hs_eq; linarith
      let r3 : ℕ := (18 - k) % 3
      have hwrap : wrapP 3 (18 - th) = (r3 : ℝ) := by
        have hnat : 18 - k = 3 * ((18 - k) / 3) + (18 - k) % 3 := (𝓻               (18 - k) 3).symm
        have hreal : (18 : ℝ) - (k : ℝ) = (r3 : ℝ) + (((18 - k) / 3 : ℕ) : ℤ) * 3 := by
          have h1 : ((18 - k : ℕ) : ℝ) = (18 : ℝ) - (k : ℝ) := by
            rw [𝓛            (by omega)]; norm_num
          have h2 : ((18 - k : ℕ) : ℝ) = 3 * (((18 - k) / 3 : ℕ) : ℝ) + (r3 : ℝ) := by
            exact_mod_cast hnat
          simp only [𝓸               ]; linarith
        rw [hthk, hreal, wrapP_add_int (by norm_num : (0 : ℝ) < 3),
          wrapP_eq_self (by norm_num) (by positivity) (by exact_mod_cast (show r3 < 3 by omega))]
      have hsec := hatFn_sector (by norm_num : 3 ≤ 3) (show r3 < 3 by omega)
        (le_rfl : (r3 : ℝ) ≤ (r3 : ℝ)) (by linarith : (r3 : ℝ) ≤ (r3 : ℝ) + 1)
      ext v
      rw [hq_val v, ← hs_eq, sub_zero]
      dsimp only [circVec]
      rw [hwrap]
      by_cases h1 : v = bVert i
      · subst h1
        rw [if_pos rfl, if_neg (bVert_ne_succ i), add_zero, dif_pos (bVert_lt3 i)]
        have hidx : (⟨(bVert i).1, bVert_lt3 i⟩ : Fin 3) = ⟨r3, by omega⟩ := by
          apply Fin.ext; dsimp [r3, i] at hmod ⊢; exact hmod.2.2
        rw [hidx, hsec.1]; ring
      · rw [if_neg h1, zero_add, ite_self]
        by_cases hv3 : v.1 < 3
        · rw [dif_pos hv3]
          have hne1 : (⟨v.1, hv3⟩ : Fin 3) ≠ ⟨r3, by omega⟩ := fun h => by
            apply h1; apply Fin.ext; have h' := congrArg Fin.val h; dsimp [r3, i] at hmod h' ⊢; omega
          by_cases h2 : (⟨v.1, hv3⟩ : Fin 3) = ⟨(r3 + 1) % 3, 𝒢          _ (by omega)⟩
          · rw [h2, hsec.2.1]; ring
          · exact (hsec.2.2 _ hne1 h2).symm
        · rw [dif_neg hv3]
    · let r3 : ℕ := (17 - k) % 3
      have hwrap : wrapP 3 (18 - th) = (r3 : ℝ) + (1 - s) := by
        have hnat : 17 - k = 3 * ((17 - k) / 3) + (17 - k) % 3 := (𝓻               (17 - k) 3).symm
        have hreal : (18 : ℝ) - th = ((r3 : ℝ) + (1 - s)) + (((17 - k) / 3 : ℕ) : ℤ) * 3 := by
          have h1 : ((17 - k : ℕ) : ℝ) = (17 : ℝ) - (k : ℝ) := by
            rw [𝓛            (by omega)]; norm_num
          have h2 : ((17 - k : ℕ) : ℝ) = 3 * (((17 - k) / 3 : ℕ) : ℝ) + (r3 : ℝ) := by
            exact_mod_cast hnat
          simp only [𝓸               ]; dsimp only [s]; linarith
        rw [hreal, wrapP_add_int (by norm_num : (0 : ℝ) < 3),
          wrapP_eq_self (by norm_num) (by linarith) (by
            have : (r3 : ℝ) ≤ 2 := by exact_mod_cast (show r3 ≤ 2 by omega)
            linarith)]
      have hsec := hatFn_sector (by norm_num : 3 ≤ 3) (show r3 < 3 by omega)
        (by linarith : (r3 : ℝ) ≤ (r3 : ℝ) + (1 - s))
        (by linarith : (r3 : ℝ) + (1 - s) ≤ (r3 : ℝ) + 1)
      ext v
      rw [hq_val v]
      dsimp only [circVec]
      rw [hwrap]
      by_cases h1 : v = bVert i
      · subst h1
        rw [if_pos rfl, if_neg (bVert_ne_succ i), add_zero, dif_pos (bVert_lt3 i)]
        have hidx : (⟨(bVert i).1, bVert_lt3 i⟩ : Fin 3) = ⟨(r3 + 1) % 3, 𝒢          _ (by omega)⟩ := by
          apply Fin.ext; dsimp [r3, i] at hmod ⊢; exact hmod.1
        rw [hidx, hsec.2.1]; ring
      · by_cases h2 : v = bVert (succ15 i)
        · subst h2
          rw [if_neg (bVert_ne_succ i).symm, if_pos rfl, zero_add, dif_pos (bVert_lt3 (succ15 i))]
          have hidx : (⟨(bVert (succ15 i)).1, bVert_lt3 (succ15 i)⟩ : Fin 3) = ⟨r3, by omega⟩ := by
            apply Fin.ext; dsimp [r3, i] at hmod ⊢; exact hmod.2.1
          rw [hidx, hsec.1]; ring
        · rw [if_neg h1, if_neg h2, add_zero]
          by_cases hv3 : v.1 < 3
          · rw [dif_pos hv3]
            have hne1 : (⟨v.1, hv3⟩ : Fin 3) ≠ ⟨r3, by omega⟩ := fun h => by
              apply h2; apply Fin.ext; have h' := congrArg Fin.val h; dsimp [r3, i] at hmod h' ⊢; omega
            have hne2 : (⟨v.1, hv3⟩ : Fin 3) ≠ ⟨(r3 + 1) % 3, 𝒢          _ (by omega)⟩ := fun h => by
              apply h1; apply Fin.ext; have h' := congrArg Fin.val h; dsimp [r3, i] at hmod h' ⊢; omega
            exact (hsec.2.2 _ hne1 hne2).symm
          · rw [dif_neg hv3]

private lemma qVec_recover_r (r : I) (θ : ℝ) :
    (qVec r θ 0 + qVec r θ 1 + qVec r θ 2) - qVec r θ cVert = 2 * (r : ℝ) - 1 := by
  let th : ℝ := wrapP 15 θ
  have hth0 : 0 ≤ th := wrapP_nonneg (by norm_num) θ
  have hth15 : th < 15 := wrapP_lt (by norm_num) θ
  rcases le_or_gt (r : ℝ) (1 / 2) with hle | hgt
  · dsimp only [qVec, q015Vec]
    rw [if_pos hle]
    simp [qInnerVec, cVert]
  · let k : ℕ := 𝓊         ⌊th⌋
    have hk_lt : k < 15 := by
      have h1 : ⌊th⌋ < (15 : ℤ) := 𝓒.mpr            (by exact_mod_cast hth15)
      have h2 : 0 ≤ ⌊th⌋ := 𝒥.mpr                hth0
      omega
    have hk_le : (k : ℝ) ≤ th := by
      have h2 : 0 ≤ ⌊th⌋ := 𝒥.mpr                hth0
      have h3 : (k : ℝ) = (⌊th⌋ : ℝ) := by exact_mod_cast 𝒬                   h2
      rw [h3]; exact 𝓈            th
    have hk_hi : th < (k : ℝ) + 1 := by
      have h2 : 0 ≤ ⌊th⌋ := 𝒥.mpr                hth0
      have h3 : (k : ℝ) = (⌊th⌋ : ℝ) := by exact_mod_cast 𝒬                   h2
      rw [h3]; exact 𝒴                    th
    let i : Fin 15 := ⟨k, hk_lt⟩
    let t : ℝ := 2 * (r : ℝ) - 1
    let s : ℝ := th - (k : ℝ)
    have hq : qVec r θ = qOuterSec i t s :=
      q015Vec_eq_qOuterSec hgt.le r.2.2 hk_lt hk_le hk_hi.le
    rw [hq]
    have hc0 : qOuterSec i t s cVert = 0 := by
      dsimp only [qOuterSec]
      rw [if_neg (mVert_ne_cVert i).symm, if_neg (mVert_ne_cVert _).symm,
        if_neg (bVert_ne_cVert i).symm, if_neg (bVert_ne_cVert _).symm]
      ring
    have hsum012 : qOuterSec i t s 0 + qOuterSec i t s 1 + qOuterSec i t s 2 =
        max 0 (t - s) + min t s := by
      have h0m : (0 : Fin 19) ≠ mVert i := (mVert_ne_bVert i 0).symm
      have h1m : (1 : Fin 19) ≠ mVert i := (mVert_ne_bVert i 1).symm
      have h2m : (2 : Fin 19) ≠ mVert i := (mVert_ne_bVert i 2).symm
      have h0ms : (0 : Fin 19) ≠ mVert (succ15 i) := (mVert_ne_bVert (succ15 i) 0).symm
      have h1ms : (1 : Fin 19) ≠ mVert (succ15 i) := (mVert_ne_bVert (succ15 i) 1).symm
      have h2ms : (2 : Fin 19) ≠ mVert (succ15 i) := (mVert_ne_bVert (succ15 i) 2).symm
      dsimp only [qOuterSec]
      rw [if_neg h0m, if_neg h0ms, if_neg h1m, if_neg h1ms, if_neg h2m, if_neg h2ms]
      have hb1 : bVert i = 0 ∨ bVert i = 1 ∨ bVert i = 2 := by
        have := bVert_lt3 i
        rcases Fin.ext_iff.mp (rfl : bVert i = bVert i) with _
        omega
      have hb2 : bVert (succ15 i) = 0 ∨ bVert (succ15 i) = 1 ∨ bVert (succ15 i) = 2 := by
        have := bVert_lt3 (succ15 i); omega
      rcases hb1 with hbi | hbi | hbi <;> rcases hb2 with hbs | hbs | hbs <;>
        simp [hbi, hbs] <;> ring
    rw [hc0, hsum012, sub_zero]
    rcases le_total s t with hst | hts
    · rw [max_eq_right (by linarith), min_eq_right hst]; ring
    · rw [max_eq_left (by linarith), min_eq_left hts]; ring

private lemma qVec_fiber {r₁ r₂ : I} {θ₁ θ₂ : ℝ} (h : qVec r₁ θ₁ = qVec r₂ θ₂) :
    r₁ = r₂ ∧
    (0 < (r₁ : ℝ) → (r₁ : ℝ) < 1 → ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ) * 15) ∧
    ((r₁ : ℝ) = 1 → ∃ k : ℤ, phiTilde θ₁ - phiTilde θ₂ = (k : ℝ) * 3) := by
  have hr_eq : r₁ = r₂ := by
    apply Subtype.ext
    have h1 := qVec_recover_r r₁ θ₁
    have h2 := qVec_recover_r r₂ θ₂
    rw [h] at h1
    linarith
  subst hr_eq
  refine ⟨rfl, ?_, ?_⟩
  · intro hr0 hr1
    rw [← wrapP_eq_iff_exists_int (by norm_num : (0 : ℝ) < 15)]
    let th₁ : ℝ := wrapP 15 θ₁
    let th₂ : ℝ := wrapP 15 θ₂
    have hth₁ : 0 ≤ th₁ ∧ th₁ < 15 := ⟨wrapP_nonneg (by norm_num) θ₁, wrapP_lt (by norm_num) θ₁⟩
    have hth₂ : 0 ≤ th₂ ∧ th₂ < 15 := ⟨wrapP_nonneg (by norm_num) θ₂, wrapP_lt (by norm_num) θ₂⟩
    rcases le_or_gt (r₁ : ℝ) (1 / 2) with hle | hgt
    · apply hatFn_inj (by norm_num : 3 ≤ 15) hth₁ hth₂
      intro j
      have hj := congrFun h (mVert j)
      dsimp only [qVec, q015Vec] at hj
      rw [if_pos hle, if_pos hle] at hj
      dsimp only [qInnerVec] at hj
      rw [if_neg (mVert_ne_cVert j), if_neg (mVert_ne_cVert j)] at hj
      have h3 : 3 ≤ (mVert j).1 ∧ (mVert j).1 < 18 := by dsimp [mVert]; omega
      rw [dif_pos h3, dif_pos h3] at hj
      have hidx : (⟨(mVert j).1 - 3, by omega⟩ : Fin 15) = j := by
        apply Fin.ext; dsimp [mVert]; omega
      rw [hidx] at hj
      exact mul_left_cancel₀ (by linarith : (2 * (r₁ : ℝ)) ≠ 0) hj
    · let k₁ : ℕ := 𝓊         ⌊th₁⌋
      have hk₁_lt : k₁ < 15 := by
        have h1 : ⌊th₁⌋ < (15 : ℤ) := 𝓒.mpr            (by exact_mod_cast hth₁.2)
        have h2 : 0 ≤ ⌊th₁⌋ := 𝒥.mpr                hth₁.1
        omega
      have hk₁_le : (k₁ : ℝ) ≤ th₁ := by
        have h2 : 0 ≤ ⌊th₁⌋ := 𝒥.mpr                hth₁.1
        have h3 : (k₁ : ℝ) = (⌊th₁⌋ : ℝ) := by exact_mod_cast 𝒬                   h2
        rw [h3]; exact 𝓈            th₁
      have hk₁_hi : th₁ < (k₁ : ℝ) + 1 := by
        have h2 : 0 ≤ ⌊th₁⌋ := 𝒥.mpr                hth₁.1
        have h3 : (k₁ : ℝ) = (⌊th₁⌋ : ℝ) := by exact_mod_cast 𝒬                   h2
        rw [h3]; exact 𝒴                    th₁
      let k₂ : ℕ := 𝓊         ⌊th₂⌋
      have hk₂_lt : k₂ < 15 := by
        have h1 : ⌊th₂⌋ < (15 : ℤ) := 𝓒.mpr            (by exact_mod_cast hth₂.2)
        have h2 : 0 ≤ ⌊th₂⌋ := 𝒥.mpr                hth₂.1
        omega
      have hk₂_le : (k₂ : ℝ) ≤ th₂ := by
        have h2 : 0 ≤ ⌊th₂⌋ := 𝒥.mpr                hth₂.1
        have h3 : (k₂ : ℝ) = (⌊th₂⌋ : ℝ) := by exact_mod_cast 𝒬                   h2
        rw [h3]; exact 𝓈            th₂
      have hk₂_hi : th₂ < (k₂ : ℝ) + 1 := by
        have h2 : 0 ≤ ⌊th₂⌋ := 𝒥.mpr                hth₂.1
        have h3 : (k₂ : ℝ) = (⌊th₂⌋ : ℝ) := by exact_mod_cast 𝒬                   h2
        rw [h3]; exact 𝒴                    th₂
      let i₁ : Fin 15 := ⟨k₁, hk₁_lt⟩
      let i₂ : Fin 15 := ⟨k₂, hk₂_lt⟩
      let s₁ : ℝ := th₁ - (k₁ : ℝ)
      let s₂ : ℝ := th₂ - (k₂ : ℝ)
      let t : ℝ := 2 * (r₁ : ℝ) - 1
      have ht_lt1 : t < 1 := by linarith
      have hs₁_lt1 : s₁ < 1 := by linarith
      have hs₂_lt1 : s₂ < 1 := by linarith
      have hq₁ : qVec r₁ θ₁ = qOuterSec i₁ t s₁ :=
        q015Vec_eq_qOuterSec hgt.le r₁.2.2 hk₁_lt hk₁_le hk₁_hi.le
      have hq₂ : qVec r₁ θ₂ = qOuterSec i₂ t s₂ :=
        q015Vec_eq_qOuterSec hgt.le r₁.2.2 hk₂_lt hk₂_le hk₂_hi.le
      have hsec_eq : qOuterSec i₁ t s₁ = qOuterSec i₂ t s₂ := by rw [← hq₁, ← hq₂, h]
      have hm_eval : ∀ (i j : Fin 15) (s : ℝ), qOuterSec i t s (mVert j) =
          (if j = i then 1 - max t s else 0) + (if j = succ15 i then max 0 (s - t) else 0) := by
        intro i j s
        dsimp only [qOuterSec]
        rw [if_neg (mVert_ne_bVert j i), if_neg (mVert_ne_bVert j (succ15 i)), add_zero, add_zero]
        have h1 : (mVert j = mVert i) ↔ (j = i) := mVert_inj.eq_iff
        have h2 : (mVert j = mVert (succ15 i)) ↔ (j = succ15 i) := mVert_inj.eq_iff
        simp only [h1, h2]
      have hpos₁ : 0 < qOuterSec i₁ t s₁ (mVert i₁) := by
        rw [hm_eval, if_pos rfl, if_neg (succ15_ne_self i₁).symm, add_zero]
        linarith [max_lt ht_lt1 hs₁_lt1]
      have hpos₂ : 0 < qOuterSec i₂ t s₂ (mVert i₂) := by
        rw [hm_eval, if_pos rfl, if_neg (succ15_ne_self i₂).symm, add_zero]
        linarith [max_lt ht_lt1 hs₂_lt1]
      have hi₁_in : i₁ = i₂ ∨ i₁ = succ15 i₂ := by
        by_contra hnot
        push_neg at hnot
        have hz : qOuterSec i₂ t s₂ (mVert i₁) = 0 := by
          rw [hm_eval, if_neg hnot.1, if_neg hnot.2, add_zero]
        rw [← hsec_eq] at hz; linarith
      have hi₂_in : i₂ = i₁ ∨ i₂ = succ15 i₁ := by
        by_contra hnot
        push_neg at hnot
        have hz : qOuterSec i₁ t s₁ (mVert i₂) = 0 := by
          rw [hm_eval, if_neg hnot.1, if_neg hnot.2, add_zero]
        rw [hsec_eq] at hz; linarith
      have hi_eq : i₁ = i₂ := by
        rcases hi₁_in with h1 | h1
        · exact h1
        · rcases hi₂_in with h2 | h2
          · exact h2.symm
          · exfalso; exact succ15_succ15_ne i₁ (h2 ▸ h1.symm)
      have hk_eq : k₁ = k₂ := congrArg Fin.val hi_eq
      rw [hi_eq] at hsec_eq
      have hs_eq : s₁ = s₂ := by
        have hm1 := congrFun hsec_eq (mVert i₂)
        rw [hm_eval, hm_eval, if_pos rfl, if_pos rfl,
          if_neg (succ15_ne_self i₂).symm, if_neg (succ15_ne_self i₂).symm, add_zero, add_zero] at hm1
        have hm2 := congrFun hsec_eq (mVert (succ15 i₂))
        rw [hm_eval, hm_eval, if_neg (succ15_ne_self i₂), if_neg (succ15_ne_self i₂),
          if_pos rfl, if_pos rfl, zero_add, zero_add] at hm2
        have hb2 := congrFun hsec_eq (bVert (succ15 i₂))
        dsimp only [qOuterSec] at hb2
        simp only [if_neg (mVert_ne_bVert i₂ (succ15 i₂)).symm,
          if_neg (mVert_ne_bVert (succ15 i₂) (succ15 i₂)).symm,
          if_neg (bVert_ne_succ i₂).symm, ite_true, zero_add] at hb2
        rcases le_total s₁ t with h1 | h1
        · rw [max_eq_left (by linarith : s₁ - t ≤ 0)] at hm2
          have h2 : s₂ ≤ t := by
            by_contra hgt2; push_neg at hgt2
            rw [max_eq_right (by linarith : 0 ≤ s₂ - t)] at hm2; linarith
          rw [min_eq_right h1, min_eq_right h2] at hb2
          linarith
        · have h2 : t ≤ s₂ := by
            rcases eq_or_lt_of_le h1 with heq | hgt1
            · rw [← heq] at hm1 hb2
              rw [min_eq_right le_rfl] at hb2
              rcases le_total s₂ t with h2' | h2'
              · rw [min_eq_right h2'] at hb2; linarith
              · exact h2'
            · rw [max_eq_right (by linarith : 0 ≤ s₁ - t)] at hm2
              by_contra hlt2; push_neg at hlt2
              rw [max_eq_left (by linarith : s₂ - t ≤ 0)] at hm2; linarith
          rw [max_eq_right h1, max_eq_right h2] at hm1
          linarith
      dsimp only [s₁, s₂] at hs_eq
      rw [hk_eq] at hs_eq
      linarith
  · intro hr1
    have h1 : r₁ = 1 := Subtype.ext hr1
    subst h1
    rw [qVec_one, qVec_one] at h
    exact circVec_inj h

private lemma Q_surj : ∀ w : polySet K5, ∃ p : I × I, qVec p.1 (15 * (p.2 : ℝ)) = w.1 := by
  intro w
  obtain ⟨tri, htriK, hsupp⟩ := w.2.2.2
  obtain ⟨p3, hp3, rfl⟩ := 𝓬.mp            (𝓗.mp                 htriK)
  have hzero : ∀ v, v ∉ ({p3.1, p3.2.1, p3.2.2} : Finset (Fin 19)) → w.1 v = 0 := fun v hv =>
    by_contra fun hne => hv (hsupp v hne)
  have hsum_tri : ∀ a b c : Fin 19, a ≠ b → a ≠ c → b ≠ c →
      (∀ v, v ∉ ({a, b, c} : Finset (Fin 19)) → w.1 v = 0) →
      w.1 a + w.1 b + w.1 c = 1 := by
    intro a b c hab hac hbc hz
    have htot := w.2.2.1
    have hsub : ∑ v : Fin 19, w.1 v = ∑ v ∈ ({a, b, c} : Finset (Fin 19)), w.1 v :=
      (𝓦                 (𝒷                  _) (fun v _ hv => hz v hv)).symm
    rw [hsub, 𝒪                 (by simp [hab, hac]), 𝒪                 (by simp [hbc]),
      𝒳                   ] at htot
    linarith
  simp only [triList5, 𝔵               , 𝒹                , true_and, 𝔶            ,
    𝔴               , or_false] at hp3
  obtain ⟨i, hcases⟩ := hp3
  have make_s : ∀ th : ℝ, 0 ≤ th → th ≤ 15 → ∃ s : I, 15 * (s : ℝ) = th := by
    intro th h0 h15
    refine ⟨⟨th / 15, by linarith, by linarith⟩, by ring⟩
  rcases hcases with rfl | rfl | rfl
  · have hsum := hsum_tri cVert (mVert i) (mVert (succ15 i))
      (mVert_ne_cVert i).symm (mVert_ne_cVert _).symm (mVert_ne_succ i) hzero
    let rval : ℝ := (1 - w.1 cVert) / 2
    have hr0 : 0 ≤ rval := by dsimp only [rval]; linarith [w.2.1 (mVert i), w.2.1 (mVert (succ15 i))]
    have hr_half : rval ≤ 1 / 2 := by dsimp only [rval]; linarith [w.2.1 cVert]
    let r : I := ⟨rval, hr0, by linarith⟩
    rcases eq_or_lt_of_le hr0 with hr_eq0 | hr_pos
    · refine ⟨(0, 0), ?_⟩
      rw [qVec_zero]
      have hwc : w.1 cVert = 1 := by dsimp only [rval] at hr_eq0; linarith
      have hm1 : w.1 (mVert i) = 0 := by linarith [w.2.1 (mVert i), w.2.1 (mVert (succ15 i))]
      have hm2 : w.1 (mVert (succ15 i)) = 0 := by linarith [w.2.1 (mVert i), w.2.1 (mVert (succ15 i))]
      ext v
      dsimp only [eVec19]
      by_cases hvc : v = cVert
      · simp [hvc, hwc]
      · rw [if_neg hvc]
        by_cases h1 : v = mVert i
        · simp [h1, hm1]
        · by_cases h2 : v = mVert (succ15 i)
          · simp [h2, hm2]
          · exact (hzero v (by simp [hvc, h1, h2])).symm
    · let s₀ : ℝ := w.1 (mVert (succ15 i)) / (2 * rval)
      have h2r : 2 * rval = w.1 (mVert i) + w.1 (mVert (succ15 i)) := by dsimp only [rval]; linarith
      have hs₀0 : 0 ≤ s₀ := div_nonneg (w.2.1 _) (by linarith)
      have hs₀1 : s₀ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [w.2.1 (mVert i)])
      let th : ℝ := (i.1 : ℝ) + s₀
      have hth0 : 0 ≤ th := by positivity
      have hth15 : th ≤ 15 := by
        have : (i.1 : ℝ) + 1 ≤ 15 := by exact_mod_cast (show i.1 + 1 ≤ 15 from i.2)
        linarith
      obtain ⟨sI, hsI⟩ := make_s th hth0 hth15
      refine ⟨(r, sI), ?_⟩
      rw [hsI]
      have hth_wrap : qVec r th = q015Vec rval th := by
        dsimp only [qVec]
        rcases lt_or_eq_of_le hth15 with hlt | heq15
        · rw [wrapP_eq_self (by norm_num) hth0 hlt]
        · rw [heq15, wrapP_self (by norm_num)]
          exact q015Vec_zero_eq_fifteen r
      rw [hth_wrap]
      dsimp only [q015Vec]
      rw [if_pos hr_half]
      have hsec := hatFn_sector (by norm_num : 3 ≤ 15) i.2 (by linarith : (i.1 : ℝ) ≤ th)
        (by linarith : th ≤ (i.1 : ℝ) + 1)
      ext v
      dsimp only [qInnerVec]
      split_ifs with hvc hv3
      · subst hvc; dsimp only [rval]; linarith
      · by_cases h1 : v = mVert i
        · subst h1
          have hidx : (⟨(mVert i).1 - 3, by omega⟩ : Fin 15) = i := by
            apply Fin.ext; dsimp [mVert]; omega
          rw [hidx, hsec.1]
          have hsub : (i.1 : ℝ) + 1 - th = 1 - s₀ := by dsimp only [th]; ring
          rw [hsub]
          have : 2 * rval * s₀ = w.1 (mVert (succ15 i)) := mul_div_cancel₀ _ (by linarith)
          linarith
        · by_cases h2 : v = mVert (succ15 i)
          · subst h2
            have hidx : (⟨(mVert (succ15 i)).1 - 3, by omega⟩ : Fin 15) =
                ⟨(i.1 + 1) % 15, 𝒢          _ (by omega)⟩ := by
              apply Fin.ext; dsimp [mVert, succ15]; omega
            rw [hidx, hsec.2.1]
            have hsub : th - (i.1 : ℝ) = s₀ := by dsimp only [th]; ring
            rw [hsub]
            exact mul_div_cancel₀ _ (by linarith)
          · have hne1 : (⟨v.1 - 3, by omega⟩ : Fin 15) ≠ ⟨i.1, i.2⟩ := fun h => by
              apply h1; apply Fin.ext; have := congrArg Fin.val h; dsimp [mVert] at *; omega
            have hne2 : (⟨v.1 - 3, by omega⟩ : Fin 15) ≠ ⟨(i.1 + 1) % 15, 𝒢          _ (by omega)⟩ := fun h => by
              apply h2; apply Fin.ext; have := congrArg Fin.val h; dsimp [mVert, succ15] at *; omega
            rw [hsec.2.2 _ hne1 hne2, mul_zero]
            exact (hzero v (by simp [hvc, h1, h2])).symm
      · have h1 : v ≠ mVert i := fun h => hv3 (by rw [h]; dsimp [mVert]; omega)
        have h2 : v ≠ mVert (succ15 i) := fun h => hv3 (by rw [h]; dsimp [mVert, succ15]; omega)
        exact (hzero v (by simp [hvc, h1, h2])).symm
  · have hsum := hsum_tri (mVert i) (bVert i) (bVert (succ15 i))
      (mVert_ne_bVert i i) (mVert_ne_bVert i (succ15 i)) (bVert_ne_succ i) hzero
    let tval : ℝ := w.1 (bVert i) + w.1 (bVert (succ15 i))
    have ht0 : 0 ≤ tval := add_nonneg (w.2.1 _) (w.2.1 _)
    have ht1 : tval ≤ 1 := by linarith [w.2.1 (mVert i)]
    let r : I := ⟨(1 + tval) / 2, by linarith, by linarith⟩
    let s₀ : ℝ := w.1 (bVert (succ15 i))
    have hs₀0 : 0 ≤ s₀ := w.2.1 _
    have hs₀t : s₀ ≤ tval := by linarith [w.2.1 (bVert i)]
    have hs₀1 : s₀ ≤ 1 := hs₀t.trans ht1
    let th : ℝ := (i.1 : ℝ) + s₀
    have hth0 : 0 ≤ th := by positivity
    have hth15 : th ≤ 15 := by
      have : (i.1 : ℝ) + 1 ≤ 15 := by exact_mod_cast (show i.1 + 1 ≤ 15 from i.2)
      linarith
    obtain ⟨sI, hsI⟩ := make_s th hth0 hth15
    refine ⟨(r, sI), ?_⟩
    rw [hsI]
    have hth_wrap : qVec r th = q015Vec (r : ℝ) th := by
      dsimp only [qVec]
      rcases lt_or_eq_of_le hth15 with hlt | heq15
      · rw [wrapP_eq_self (by norm_num) hth0 hlt]
      · rw [heq15, wrapP_self (by norm_num)]
        exact q015Vec_zero_eq_fifteen r
    rw [hth_wrap, q015Vec_eq_qOuterSec (by dsimp [r]; linarith) r.2.2 i.2
      (by linarith : (i.1 : ℝ) ≤ th) (by linarith : th ≤ (i.1 : ℝ) + 1)]
    have h2r : 2 * (r : ℝ) - 1 = tval := by dsimp [r]; ring
    have hsub : th - (i.1 : ℝ) = s₀ := by dsimp [th]; ring
    rw [h2r, hsub]
    ext v
    dsimp only [qOuterSec]
    rw [max_eq_left hs₀t, max_eq_left (by linarith : s₀ - tval ≤ 0),
      max_eq_right (by linarith : 0 ≤ tval - s₀), min_eq_right hs₀t]
    simp only [ite_self, add_zero]
    by_cases h1 : v = mVert i
    · rw [h1, if_pos rfl, if_neg (mVert_ne_bVert i i), if_neg (mVert_ne_bVert i (succ15 i))]
      dsimp only [tval]; linarith
    · by_cases h2 : v = bVert i
      · rw [h2, if_neg (mVert_ne_bVert i i).symm, if_pos rfl, if_neg (bVert_ne_succ i)]
        dsimp only [tval, s₀]; linarith
      · by_cases h3 : v = bVert (succ15 i)
        · rw [h3, if_neg (mVert_ne_bVert i (succ15 i)).symm, if_neg (bVert_ne_succ i).symm, if_pos rfl]
          dsimp only [s₀]; linarith
        · rw [if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero]
          exact (hzero v (by simp [h1, h2, h3])).symm
  · have hsum := hsum_tri (mVert i) (mVert (succ15 i)) (bVert (succ15 i))
      (mVert_ne_succ i) (mVert_ne_bVert i (succ15 i)) (mVert_ne_bVert (succ15 i) (succ15 i)) hzero
    let tval : ℝ := w.1 (bVert (succ15 i))
    have ht0 : 0 ≤ tval := w.2.1 _
    have ht1 : tval ≤ 1 := by linarith [w.2.1 (mVert i), w.2.1 (mVert (succ15 i))]
    let r : I := ⟨(1 + tval) / 2, by linarith, by linarith⟩
    let s₀ : ℝ := 1 - w.1 (mVert i)
    have hts₀ : tval ≤ s₀ := by linarith [w.2.1 (mVert (succ15 i))]
    have hs₀0 : 0 ≤ s₀ := ht0.trans hts₀
    have hs₀1 : s₀ ≤ 1 := by linarith [w.2.1 (mVert i)]
    let th : ℝ := (i.1 : ℝ) + s₀
    have hth0 : 0 ≤ th := by positivity
    have hth15 : th ≤ 15 := by
      have : (i.1 : ℝ) + 1 ≤ 15 := by exact_mod_cast (show i.1 + 1 ≤ 15 from i.2)
      linarith
    obtain ⟨sI, hsI⟩ := make_s th hth0 hth15
    refine ⟨(r, sI), ?_⟩
    rw [hsI]
    have hth_wrap : qVec r th = q015Vec (r : ℝ) th := by
      dsimp only [qVec]
      rcases lt_or_eq_of_le hth15 with hlt | heq15
      · rw [wrapP_eq_self (by norm_num) hth0 hlt]
      · rw [heq15, wrapP_self (by norm_num)]
        exact q015Vec_zero_eq_fifteen r
    rw [hth_wrap, q015Vec_eq_qOuterSec (by dsimp [r]; linarith) r.2.2 i.2
      (by linarith : (i.1 : ℝ) ≤ th) (by linarith : th ≤ (i.1 : ℝ) + 1)]
    have h2r : 2 * (r : ℝ) - 1 = tval := by dsimp [r]; ring
    have hsub : th - (i.1 : ℝ) = s₀ := by dsimp [th]; ring
    rw [h2r, hsub]
    ext v
    dsimp only [qOuterSec]
    rw [max_eq_right hts₀, max_eq_right (by linarith : 0 ≤ s₀ - tval),
      max_eq_left (by linarith : tval - s₀ ≤ 0), min_eq_left hts₀]
    simp only [ite_self, add_zero]
    by_cases h1 : v = mVert i
    · rw [h1, if_pos rfl, if_neg (mVert_ne_succ i), if_neg (mVert_ne_bVert i (succ15 i))]
      dsimp only [s₀]; linarith
    · by_cases h2 : v = mVert (succ15 i)
      · rw [h2, if_neg (mVert_ne_succ i).symm, if_pos rfl, if_neg (mVert_ne_bVert (succ15 i) (succ15 i))]
        dsimp only [s₀, tval]; linarith
      · by_cases h3 : v = bVert (succ15 i)
        · rw [h3, if_neg (mVert_ne_bVert i (succ15 i)).symm,
            if_neg (mVert_ne_bVert (succ15 i) (succ15 i)).symm, if_pos rfl]
          dsimp only [tval]; linarith
        · rw [if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero]
          exact (hzero v (by simp [h1, h2, h3])).symm

private noncomputable def clampI (x : ℝ) : I :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma continuous_clampI : Continuous clampI :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma clampI_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (clampI x : ℝ) = x := by
  simp [clampI, min_eq_right h1, max_eq_right h0]

private lemma clampI_zero : clampI 0 = 0 := Subtype.ext (clampI_of_mem le_rfl zero_le_one)
private lemma clampI_one : clampI 1 = 1 := Subtype.ext (clampI_of_mem zero_le_one le_rfl)

private noncomputable def gVec (s : I) (a : ℝ) : Fin 19 → ℝ :=
  if (s : ℝ) ≤ 1 / 2 then
    qVec (clampI (2 * (s : ℝ))) a
  else
    circVec (hTilde a (2 * (s : ℝ) - 1))

private lemma gVec_mem (s : I) (a : ℝ) : gVec s a ∈ polySet K5 := by
  dsimp only [gVec]; split_ifs
  · exact qVec_mem _ _
  · exact circVec_mem _

private lemma gVec_add_mul_15 (s : I) (a : ℝ) (k : ℤ) :
    gVec s (a + (k : ℝ) * 15) = gVec s a := by
  dsimp only [gVec]; split_ifs
  · exact qVec_add_mul_15 _ _ _
  · rw [hTilde_add_mul_15, circVec_add_mul_3]

private lemma gVec_zero (a : ℝ) : gVec 0 a = eVec19 cVert := by
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  dsimp only [gVec]
  rw [h0, if_pos (by norm_num), mul_zero, clampI_zero, qVec_zero]

private lemma gVec_one (a : ℝ) : gVec 1 a = circVec (a / 5) := by
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  dsimp only [gVec]
  rw [h1, if_neg (by norm_num)]
  dsimp only [hTilde]
  congr 1; ring

private lemma continuous_gVec : Continuous (fun p : I × ℝ => gVec p.1 p.2) := by
  let S₁ : Set (I × ℝ) := {p | (p.1 : ℝ) ≤ 1 / 2}
  let S₂ : Set (I × ℝ) := {p | 1 / 2 ≤ (p.1 : ℝ)}
  have h1 : ContinuousOn (fun p : I × ℝ => gVec p.1 p.2) S₁ := by
    have hf : Continuous (fun p : I × ℝ => qVec (clampI (2 * (p.1 : ℝ))) p.2) :=
      continuous_qVec.comp ((continuous_clampI.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)
    exact hf.continuousOn.congr fun p hp => by
      have hle : (p.1 : ℝ) ≤ 1 / 2 := hp
      dsimp only [gVec]; rw [if_pos hle]
  have h2 : ContinuousOn (fun p : I × ℝ => gVec p.1 p.2) S₂ := by
    have hf : Continuous (fun p : I × ℝ => circVec (hTilde p.2 (2 * (p.1 : ℝ) - 1))) :=
      continuous_circVec.comp (continuous_hTilde.comp
        (continuous_snd.prodMk ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
          continuous_const)))
    refine hf.continuousOn.congr fun p hp => ?_
    dsimp only [gVec]
    split_ifs with hle
    · have hp5 : (p.1 : ℝ) = 1 / 2 := le_antisymm hle hp
      rw [hp5]
      have h21 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h21, sub_self, clampI_one, qVec_one]
      simp [hTilde]
    · rfl
  have hu := h1.union_of_isClosed h2
    (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst))
  have huniv : S₁ ∪ S₂ = 𝒰        := by
    ext p; simp only [S₁, S₂, mem_union, mem_univ, iff_true]
    exact le_total (p.1 : ℝ) (1 / 2)
  rw [huniv] at hu
  exact continuousOn_univ.mp hu

private noncomputable def HVec (t r : I) (θ : ℝ) : Fin 19 → ℝ :=
  if (t : ℝ) ≤ 1 / 2 then
    gVec (clampI (2 * (t : ℝ) * min 1 (2 * (r : ℝ))))
      (if (r : ℝ) ≤ 1 / 2 then θ else 5 * hTilde θ (2 - 2 * (r : ℝ)))
  else if (t : ℝ) ≤ 3 / 4 then
    let u : ℝ := 4 * (t : ℝ) - 2
    if (r : ℝ) ≤ 1 / 4 then qVec (clampI (4 * (r : ℝ))) θ
    else if (r : ℝ) ≤ 1 / 2 then circVec (hTilde θ ((1 - u) * (4 * (r : ℝ) - 1)))
    else circVec (hTilde θ ((1 - u) * (2 - 2 * (r : ℝ))))
  else
    let v : ℝ := 4 * (t : ℝ) - 3
    qVec (clampI ((r : ℝ) / (1 / 4 + 3 / 4 * v))) θ

private lemma HVec_mem (t r : I) (θ : ℝ) : HVec t r θ ∈ polySet K5 := by
  dsimp only [HVec]
  split_ifs <;> first | exact gVec_mem _ _ | exact qVec_mem _ _ | exact circVec_mem _

private lemma HVec_add_mul_15 (t r : I) (θ : ℝ) (k : ℤ) :
    HVec t r (θ + (k : ℝ) * 15) = HVec t r θ := by
  dsimp only [HVec]
  split_ifs
  · exact gVec_add_mul_15 _ _ _
  · rw [hTilde_add_mul_15]
    have hmul : 5 * (hTilde θ (2 - 2 * (r : ℝ)) + (k : ℝ) * 3) =
        5 * hTilde θ (2 - 2 * (r : ℝ)) + (k : ℝ) * 15 := by ring
    rw [hmul, gVec_add_mul_15]
  · exact qVec_add_mul_15 _ _ _
  · rw [hTilde_add_mul_15, circVec_add_mul_3]
  · rw [hTilde_add_mul_15, circVec_add_mul_3]
  · exact qVec_add_mul_15 _ _ _

private lemma HVec_t0 (r : I) (θ : ℝ) : HVec 0 r θ = eVec19 cVert := by
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  dsimp only [HVec]
  rw [h0, if_pos (by norm_num)]
  simp [clampI_zero, gVec_zero]

private lemma HVec_t1 (r : I) (θ : ℝ) : HVec 1 r θ = qVec r θ := by
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  dsimp only [HVec]
  rw [h1, if_neg (by norm_num), if_neg (by norm_num)]
  have hd : 1 / 4 + 3 / 4 * (4 * (1 : ℝ) - 3) = 1 := by norm_num
  rw [hd, div_one]
  have hc : clampI (r : ℝ) = r := Subtype.ext (clampI_of_mem r.2.1 r.2.2)
  rw [hc]

private lemma HVec_r0 (t : I) (θ : ℝ) : HVec t 0 θ = eVec19 cVert := by
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  dsimp only [HVec]
  by_cases ht1 : (t : ℝ) ≤ 1 / 2
  · rw [if_pos ht1, h0]
    simp [min_eq_right (by norm_num : (0 : ℝ) ≤ 1), clampI_zero, gVec_zero]
  · rw [if_neg ht1]
    by_cases ht2 : (t : ℝ) ≤ 3 / 4
    · rw [if_pos ht2, h0, if_pos (by norm_num), mul_zero, clampI_zero, qVec_zero]
    · rw [if_neg ht2, h0, zero_div, clampI_zero, qVec_zero]

private lemma HVec_r1_eq (t : I) {θ₁ θ₂ : ℝ} {k : ℤ}
    (hk : phiTilde θ₁ - phiTilde θ₂ = (k : ℝ) * 3) :
    HVec t 1 θ₁ = HVec t 1 θ₂ := by
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  have hφ : phiTilde θ₁ = phiTilde θ₂ + (k : ℝ) * 3 := by linarith
  dsimp only [HVec]
  by_cases ht1 : (t : ℝ) ≤ 1 / 2
  · rw [if_pos ht1, if_pos ht1, h1, if_neg (by norm_num), if_neg (by norm_num)]
    have h2 : 2 - 2 * (1 : ℝ) = 0 := by norm_num
    rw [h2]
    simp only [hTilde, sub_zero, one_mul, zero_mul, add_zero]
    rw [hφ]
    have h5 : 5 * (phiTilde θ₂ + (k : ℝ) * 3) = 5 * phiTilde θ₂ + (k : ℝ) * 15 := by ring
    rw [h5, gVec_add_mul_15]
  · rw [if_neg ht1, if_neg ht1]
    by_cases ht2 : (t : ℝ) ≤ 3 / 4
    · rw [if_pos ht2, if_pos ht2, h1, if_neg (by norm_num), if_neg (by norm_num),
        if_neg (by norm_num), if_neg (by norm_num)]
      have h2 : 2 - 2 * (1 : ℝ) = 0 := by norm_num
      rw [h2, mul_zero]
      simp only [hTilde, sub_zero, one_mul, zero_mul, add_zero]
      rw [hφ, circVec_add_mul_3]
    · rw [if_neg ht2, if_neg ht2]
      have hv_le : 4 * (t : ℝ) - 3 ≤ 1 := by linarith [t.2.2]
      have hv_ge : 0 < 4 * (t : ℝ) - 3 := by linarith [not_le.mp ht2]
      have hd_pos : 0 < 1 / 4 + 3 / 4 * (4 * (t : ℝ) - 3) := by linarith
      have hd_le1 : 1 / 4 + 3 / 4 * (4 * (t : ℝ) - 3) ≤ 1 := by linarith
      have hge1 : 1 ≤ (1 : ℝ) / (1 / 4 + 3 / 4 * (4 * (t : ℝ) - 3)) :=
        (one_le_div hd_pos).mpr hd_le1
      have hcl : clampI ((1 : ℝ) / (1 / 4 + 3 / 4 * (4 * (t : ℝ) - 3))) = 1 := by
        apply Subtype.ext
        change max 0 (min 1 _) = 1
        rw [min_eq_left hge1, max_eq_right zero_le_one]
      rw [h1, hcl, qVec_one, qVec_one, hφ, circVec_add_mul_3]

private lemma HVec_stage1_at_half (r : I) (θ : ℝ) :
    gVec (clampI (2 * (1 / 2 : ℝ) * min 1 (2 * (r : ℝ))))
      (if (r : ℝ) ≤ 1 / 2 then θ else 5 * hTilde θ (2 - 2 * (r : ℝ))) =
    if (r : ℝ) ≤ 1 / 4 then qVec (clampI (4 * (r : ℝ))) θ
    else if (r : ℝ) ≤ 1 / 2 then circVec (hTilde θ (4 * (r : ℝ) - 1))
    else circVec (hTilde θ (2 - 2 * (r : ℝ))) := by
  have h2h : 2 * (1 / 2 : ℝ) = 1 := by norm_num
  rw [h2h, one_mul]
  by_cases hr4 : (r : ℝ) ≤ 1 / 4
  · rw [if_pos (by linarith : (r : ℝ) ≤ 1 / 2), if_pos hr4]
    rw [min_eq_right (by linarith : 2 * (r : ℝ) ≤ 1)]
    dsimp only [gVec]
    have hcl : (clampI (2 * (r : ℝ)) : ℝ) = 2 * (r : ℝ) :=
      clampI_of_mem (by linarith [r.2.1]) (by linarith)
    rw [hcl, if_pos (by linarith)]
    have h4 : 2 * (2 * (r : ℝ)) = 4 * (r : ℝ) := by ring
    rw [h4]
  · by_cases hr2 : (r : ℝ) ≤ 1 / 2
    · rw [if_pos hr2, if_neg hr4, if_pos hr2]
      rw [min_eq_right (by linarith : 2 * (r : ℝ) ≤ 1)]
      have hcl : (clampI (2 * (r : ℝ)) : ℝ) = 2 * (r : ℝ) :=
        clampI_of_mem (by linarith [r.2.1]) (by linarith)
      dsimp only [gVec]
      rw [hcl, if_neg (by linarith)]
      have h4 : 2 * (2 * (r : ℝ)) - 1 = 4 * (r : ℝ) - 1 := by ring
      rw [h4]
    · rw [if_neg hr2, if_neg hr4, if_neg hr2]
      rw [min_eq_left (by linarith : 1 ≤ 2 * (r : ℝ)), clampI_one, gVec_one]
      have h5 : 5 * hTilde θ (2 - 2 * (r : ℝ)) / 5 = hTilde θ (2 - 2 * (r : ℝ)) := by ring
      rw [h5]

private lemma continuous_HVec : Continuous (fun p : (I × I) × ℝ => HVec p.1.1 p.1.2 p.2) := by
  let S₁ : Set ((I × I) × ℝ) := {p | (p.1.1 : ℝ) ≤ 1 / 2}
  let S₂ : Set ((I × I) × ℝ) := {p | 1 / 2 ≤ (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) ≤ 3 / 4}
  let S₃ : Set ((I × I) × ℝ) := {p | 3 / 4 ≤ (p.1.1 : ℝ)}
  have ht_cont : Continuous (fun p : (I × I) × ℝ => (p.1.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hr_cont : Continuous (fun p : (I × I) × ℝ => (p.1.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hθ_cont : Continuous (fun p : (I × I) × ℝ => p.2) := continuous_snd
  have hS₁_cl : IsClosed S₁ := isClosed_le ht_cont continuous_const
  have hS₂_cl : IsClosed S₂ := (isClosed_le continuous_const ht_cont).inter (isClosed_le ht_cont continuous_const)
  have hS₃_cl : IsClosed S₃ := isClosed_le continuous_const ht_cont
  -- Stage 1 continuous on S₁
  have h1 : ContinuousOn (fun p : (I × I) × ℝ => HVec p.1.1 p.1.2 p.2) S₁ := by
    have ha_cont : Continuous (fun p : (I × I) × ℝ =>
        if (p.1.2 : ℝ) ≤ 1 / 2 then p.2 else 5 * hTilde p.2 (2 - 2 * (p.1.2 : ℝ))) := by
      let R₁ : Set ((I × I) × ℝ) := {p | (p.1.2 : ℝ) ≤ 1 / 2}
      let R₂ : Set ((I × I) × ℝ) := {p | 1 / 2 ≤ (p.1.2 : ℝ)}
      have hc1 : ContinuousOn (fun p : (I × I) × ℝ =>
          if (p.1.2 : ℝ) ≤ 1 / 2 then p.2 else 5 * hTilde p.2 (2 - 2 * (p.1.2 : ℝ))) R₁ :=
        hθ_cont.continuousOn.congr fun p hp => by
          have hle : (p.1.2 : ℝ) ≤ 1 / 2 := hp; rw [if_pos hle]
      have hc2 : ContinuousOn (fun p : (I × I) × ℝ =>
          if (p.1.2 : ℝ) ≤ 1 / 2 then p.2 else 5 * hTilde p.2 (2 - 2 * (p.1.2 : ℝ))) R₂ := by
        have hf : Continuous (fun p : (I × I) × ℝ => 5 * hTilde p.2 (2 - 2 * (p.1.2 : ℝ))) :=
          continuous_const.mul (continuous_hTilde.comp
            (hθ_cont.prodMk (continuous_const.sub (continuous_const.mul hr_cont))))
        refine hf.continuousOn.congr fun p hp => ?_
        split_ifs with hle
        · have hr5 : (p.1.2 : ℝ) = 1 / 2 := le_antisymm hle hp
          dsimp only
          rw [hr5]
          have h21 : 2 - 2 * (1 / 2 : ℝ) = 1 := by norm_num
          rw [h21]; dsimp only [hTilde]; ring
        · rfl
      have hu := hc1.union_of_isClosed hc2 (isClosed_le hr_cont continuous_const)
        (isClosed_le continuous_const hr_cont)
      have huniv : R₁ ∪ R₂ = 𝒰        := by
        ext p; simp only [R₁, R₂, mem_union, mem_univ, iff_true]; exact le_total (p.1.2 : ℝ) (1 / 2)
      rw [huniv] at hu
      exact continuousOn_univ.mp hu
    have hf : Continuous (fun p : (I × I) × ℝ =>
        gVec (clampI (2 * (p.1.1 : ℝ) * min 1 (2 * (p.1.2 : ℝ))))
          (if (p.1.2 : ℝ) ≤ 1 / 2 then p.2 else 5 * hTilde p.2 (2 - 2 * (p.1.2 : ℝ)))) :=
      continuous_gVec.comp ((continuous_clampI.comp
        ((continuous_const.mul ht_cont).mul
          (continuous_const.min (continuous_const.mul hr_cont)))).prodMk ha_cont)
    exact hf.continuousOn.congr fun p hp => by
      have hle : (p.1.1 : ℝ) ≤ 1 / 2 := hp; dsimp only [HVec]; rw [if_pos hle]
  -- Stage 2 continuous on S₂
  have h2 : ContinuousOn (fun p : (I × I) × ℝ => HVec p.1.1 p.1.2 p.2) S₂ := by
    let f2 : (I × I) × ℝ → Fin 19 → ℝ := fun p =>
      let u : ℝ := 4 * (p.1.1 : ℝ) - 2
      if (p.1.2 : ℝ) ≤ 1 / 4 then qVec (clampI (4 * (p.1.2 : ℝ))) p.2
      else if (p.1.2 : ℝ) ≤ 1 / 2 then circVec (hTilde p.2 ((1 - u) * (4 * (p.1.2 : ℝ) - 1)))
      else circVec (hTilde p.2 ((1 - u) * (2 - 2 * (p.1.2 : ℝ))))
    have hf2_cont : Continuous f2 := by
      let A : Set ((I × I) × ℝ) := {p | (p.1.2 : ℝ) ≤ 1 / 4}
      let B : Set ((I × I) × ℝ) := {p | 1 / 4 ≤ (p.1.2 : ℝ) ∧ (p.1.2 : ℝ) ≤ 1 / 2}
      let C : Set ((I × I) × ℝ) := {p | 1 / 2 ≤ (p.1.2 : ℝ)}
      have hA_cl : IsClosed A := isClosed_le hr_cont continuous_const
      have hB_cl : IsClosed B := (isClosed_le continuous_const hr_cont).inter (isClosed_le hr_cont continuous_const)
      have hC_cl : IsClosed C := isClosed_le continuous_const hr_cont
      have hA : ContinuousOn f2 A := by
        have hg : Continuous (fun p : (I × I) × ℝ => qVec (clampI (4 * (p.1.2 : ℝ))) p.2) :=
          continuous_qVec.comp ((continuous_clampI.comp (continuous_const.mul hr_cont)).prodMk hθ_cont)
        exact hg.continuousOn.congr fun p hp => by
          have hle : (p.1.2 : ℝ) ≤ 1 / 4 := hp; dsimp only [f2]; rw [if_pos hle]
      have hB : ContinuousOn f2 B := by
        have hg : Continuous (fun p : (I × I) × ℝ =>
            circVec (hTilde p.2 ((1 - (4 * (p.1.1 : ℝ) - 2)) * (4 * (p.1.2 : ℝ) - 1)))) :=
          continuous_circVec.comp (continuous_hTilde.comp (hθ_cont.prodMk
            ((continuous_const.sub ((continuous_const.mul ht_cont).sub continuous_const)).mul
              ((continuous_const.mul hr_cont).sub continuous_const))))
        refine hg.continuousOn.congr fun p hp => ?_
        dsimp only [f2]
        by_cases h4 : (p.1.2 : ℝ) ≤ 1 / 4
        · rw [if_pos h4]
          have hr4 : (p.1.2 : ℝ) = 1 / 4 := le_antisymm h4 hp.1
          rw [hr4]
          have h41 : 4 * (1 / 4 : ℝ) = 1 := by norm_num
          rw [h41, sub_self, mul_zero, clampI_one, qVec_one]; simp [hTilde]
        · rw [if_neg h4, if_pos hp.2]
      have hC : ContinuousOn f2 C := by
        have hg : Continuous (fun p : (I × I) × ℝ =>
            circVec (hTilde p.2 ((1 - (4 * (p.1.1 : ℝ) - 2)) * (2 - 2 * (p.1.2 : ℝ))))) :=
          continuous_circVec.comp (continuous_hTilde.comp (hθ_cont.prodMk
            ((continuous_const.sub ((continuous_const.mul ht_cont).sub continuous_const)).mul
              (continuous_const.sub (continuous_const.mul hr_cont)))))
        refine hg.continuousOn.congr fun p hp => ?_
        have hp' : 1 / 2 ≤ (p.1.2 : ℝ) := hp
        dsimp only [f2]
        have h4 : ¬ (p.1.2 : ℝ) ≤ 1 / 4 := by linarith
        rw [if_neg h4]
        by_cases h2' : (p.1.2 : ℝ) ≤ 1 / 2
        · rw [if_pos h2']
          have hr2 : (p.1.2 : ℝ) = 1 / 2 := le_antisymm h2' hp'
          rw [hr2]
          have h1 : 4 * (1 / 2 : ℝ) - 1 = 1 := by norm_num
          have h2 : 2 - 2 * (1 / 2 : ℝ) = 1 := by norm_num
          rw [h1, h2]
        · rw [if_neg h2']
      have hAB := hA.union_of_isClosed hB hA_cl hB_cl
      have hABC := hAB.union_of_isClosed hC (hA_cl.union hB_cl) hC_cl
      have huniv : (A ∪ B) ∪ C = 𝒰        := by
        ext p; simp only [A, B, C, mem_union, mem_univ, iff_true]
        rcases le_total (p.1.2 : ℝ) (1 / 4) with h | h
        · exact Or.inl (Or.inl h)
        · rcases le_total (p.1.2 : ℝ) (1 / 2) with h' | h'
          · exact Or.inl (Or.inr ⟨h, h'⟩)
          · exact Or.inr h'
      rw [huniv] at hABC
      exact continuousOn_univ.mp hABC
    refine hf2_cont.continuousOn.congr fun p hp => ?_
    dsimp only [HVec, f2]
    by_cases ht1 : (p.1.1 : ℝ) ≤ 1 / 2
    · rw [if_pos ht1]
      have ht5 : (p.1.1 : ℝ) = 1 / 2 := le_antisymm ht1 hp.1
      rw [ht5]
      have hu0 : 4 * (1 / 2 : ℝ) - 2 = 0 := by norm_num
      rw [hu0, sub_zero, one_mul, one_mul]
      exact HVec_stage1_at_half p.1.2 p.2
    · rw [if_neg ht1, if_pos hp.2]
  -- Stage 3 continuous on S₃
  have h3 : ContinuousOn (fun p : (I × I) × ℝ => HVec p.1.1 p.1.2 p.2) S₃ := by
    have hf3 : ContinuousOn (fun p : (I × I) × ℝ =>
        qVec (clampI ((p.1.2 : ℝ) / (1 / 4 + 3 / 4 * (4 * (p.1.1 : ℝ) - 3)))) p.2) S₃ := by
      have hden_cont : Continuous (fun p : (I × I) × ℝ => 1 / 4 + 3 / 4 * (4 * (p.1.1 : ℝ) - 3)) :=
        continuous_const.add (continuous_const.mul ((continuous_const.mul ht_cont).sub continuous_const))
      have hdiv : ContinuousOn (fun p : (I × I) × ℝ =>
          (p.1.2 : ℝ) / (1 / 4 + 3 / 4 * (4 * (p.1.1 : ℝ) - 3))) S₃ :=
        hr_cont.continuousOn.div hden_cont.continuousOn fun p hp => by
          have : 3 / 4 ≤ (p.1.1 : ℝ) := hp
          linarith
      exact continuous_qVec.comp_continuousOn
        ((continuous_clampI.comp_continuousOn hdiv).prodMk hθ_cont.continuousOn)
    refine hf3.congr fun p hp => ?_
    have hp' : 3 / 4 ≤ (p.1.1 : ℝ) := hp
    dsimp only [HVec]
    have hgt1 : ¬ (p.1.1 : ℝ) ≤ 1 / 2 := by linarith
    rw [if_neg hgt1]
    by_cases ht2 : (p.1.1 : ℝ) ≤ 3 / 4
    · rw [if_pos ht2]
      have ht34 : (p.1.1 : ℝ) = 3 / 4 := le_antisymm ht2 hp'
      rw [ht34]
      have hu1 : 4 * (3 / 4 : ℝ) - 2 = 1 := by norm_num
      have hv0 : 4 * (3 / 4 : ℝ) - 3 = 0 := by norm_num
      rw [hu1, hv0, sub_self, zero_mul, zero_mul, mul_zero, add_zero]
      have hdiv4 : (p.1.2 : ℝ) / (1 / 4 : ℝ) = 4 * (p.1.2 : ℝ) := by ring
      rw [hdiv4]
      by_cases hr4 : (p.1.2 : ℝ) ≤ 1 / 4
      · rw [if_pos hr4]
      · rw [if_neg hr4]
        have hge1 : 1 ≤ 4 * (p.1.2 : ℝ) := by linarith
        have hcl : clampI (4 * (p.1.2 : ℝ)) = 1 := by
          apply Subtype.ext; change max 0 (min 1 _) = 1
          rw [min_eq_left hge1, max_eq_right zero_le_one]
        rw [hcl, qVec_one]
        by_cases hr2 : (p.1.2 : ℝ) ≤ 1 / 2
        · rw [if_pos hr2]; simp [hTilde]
        · rw [if_neg hr2]; simp [hTilde]
    · rw [if_neg ht2]
  have h12 := h1.union_of_isClosed h2 hS₁_cl hS₂_cl
  have h123 := h12.union_of_isClosed h3 (hS₁_cl.union hS₂_cl) hS₃_cl
  have huniv : (S₁ ∪ S₂) ∪ S₃ = 𝒰        := by
    ext p; simp only [S₁, S₂, S₃, mem_union, mem_univ, iff_true]
    rcases le_total (p.1.1 : ℝ) (1 / 2) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_total (p.1.1 : ℝ) (3 / 4) with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [huniv] at h123
  exact continuousOn_univ.mp h123

private lemma exists_contraction_K5 :
    ∃ (x₀ : polySet K5) (H : I × polySet K5 → polySet K5),
      Continuous H ∧ (∀ x, H (0, x) = x₀) ∧ (∀ x, H (1, x) = x) := by
  let Q : I × I → polySet K5 := fun p => ⟨qVec p.1 (15 * (p.2 : ℝ)), qVec_mem _ _⟩
  have hQ_cont : Continuous Q :=
    Continuous.subtype_mk (continuous_qVec.comp
      (continuous_fst.prodMk (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))) _
  have hQ_surj : 𝓏                   Q := fun w => by
    obtain ⟨p, hp⟩ := Q_surj w
    exact ⟨p, Subtype.ext hp⟩
  let Htilde : I × (I × I) → polySet K5 := fun tp =>
    ⟨HVec tp.1 tp.2.1 (15 * (tp.2.2 : ℝ)), HVec_mem _ _ _⟩
  have hHtilde_cont : Continuous Htilde :=
    Continuous.subtype_mk (continuous_HVec.comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))) _
  have hHtilde_resp : ∀ (t : I) (p₁ p₂ : I × I), Q p₁ = Q p₂ → Htilde (t, p₁) = Htilde (t, p₂) := by
    intro t p₁ p₂ hq
    apply Subtype.ext
    have hvec : qVec p₁.1 (15 * (p₁.2 : ℝ)) = qVec p₂.1 (15 * (p₂.2 : ℝ)) := congrArg Subtype.val hq
    obtain ⟨hr, hmid, h1⟩ := qVec_fiber hvec
    change HVec t p₁.1 (15 * (p₁.2 : ℝ)) = HVec t p₂.1 (15 * (p₂.2 : ℝ))
    rw [hr]
    rcases eq_or_lt_of_le p₂.1.2.1 with h0 | hpos
    · have hz : p₂.1 = 0 := Subtype.ext h0.symm
      rw [hz, HVec_r0, HVec_r0]
    · rcases eq_or_lt_of_le p₂.1.2.2 with hlt1 | hlt
      · obtain ⟨k, hk⟩ := h1 (hr.symm ▸ hlt1)
        have hone : p₂.1 = 1 := Subtype.ext hlt1
        rw [hone]
        exact HVec_r1_eq t hk
      · obtain ⟨k, hk⟩ := hmid (hr.symm ▸ hpos) (hr.symm ▸ hlt)
        have hθ : 15 * (p₁.2 : ℝ) = 15 * (p₂.2 : ℝ) + (k : ℝ) * 15 := by linarith
        rw [hθ, HVec_add_mul_15]
  let H : I × polySet K5 → polySet K5 := fun tx => Htilde (tx.1, (hQ_surj tx.2).choose)
  have hH_eq : ∀ t p, H (t, Q p) = Htilde (t, p) := fun t p =>
    hHtilde_resp t _ p (hQ_surj (Q p)).choose_spec
  have hPQ_cont : Continuous (Prod.map id Q : I × (I × I) → I × polySet K5) :=
    continuous_id.prodMap hQ_cont
  have hPQ_surj : 𝓏                   (Prod.map id Q : I × (I × I) → I × polySet K5) :=
    𝔙.prodMap                      hQ_surj
  have hH_cont : Continuous H := by
    rw [continuous_iff_isClosed]
    intro F hF
    have hpre : (Prod.map id Q) ⁻¹' (H ⁻¹' F) = Htilde ⁻¹' F := by
      ext ⟨t, p⟩
      simp only [mem_preimage, Prod.map_apply, id_eq, hH_eq]
    have hcl : IsClosed ((Prod.map id Q) ⁻¹' (H ⁻¹' F)) := by
      rw [hpre]; exact hF.preimage hHtilde_cont
    have himg : (Prod.map id Q) '' ((Prod.map id Q) ⁻¹' (H ⁻¹' F)) = H ⁻¹' F :=
      Set.image_preimage_eq _ hPQ_surj
    rw [← himg]
    exact hPQ_cont.isClosedMap _ hcl
  refine ⟨⟨eVec19 cVert, eVec19_mem_K5 cVert⟩, H, hH_cont, ?_, ?_⟩
  · intro x
    obtain ⟨p, rfl⟩ := hQ_surj x
    rw [hH_eq]
    exact Subtype.ext (HVec_t0 p.1 _)
  · intro x
    obtain ⟨p, rfl⟩ := hQ_surj x
    rw [hH_eq]
    exact Subtype.ext (HVec_t1 p.1 _)

private theorem disproof_aux :
    ¬ (∀ (X : Type u) [MetricSpace X],
      IsMetricAR X → IsLocallyMetricAR X → HasVanDeVelConvexity X) := by
  intro hmain
  obtain ⟨x₀, H, hH_cont, hH₀, hH₁⟩ := exists_contraction_K5
  let X : Type u := ULift.{u} (polySet K5)
  haveI : CompactSpace (polySet K5) := isCompact_iff_compactSpace.mp (isCompact_polySet K5)
  haveI : CompactSpace X := Homeomorph.ulift.symm.compactSpace
  haveI : Nontrivial X := by
    obtain ⟨a, b, hab⟩ := nontrivial_polySet_K5
    exact ⟨⟨ULift.up a, ULift.up b, fun h => hab (congrArg ULift.down h)⟩⟩
  have hAR : IsMetricAR X := isMetricAR_ulift_polySet x₀ H hH_cont hH₀ hH₁
  have hLocAR : IsLocallyMetricAR X := isLocallyMetricAR_ulift_polySet K5
  have hConv : HasVanDeVelConvexity X := hmain X hAR hLocAR
  let H' : I × X → X := fun tx => ULift.up (H (tx.1, tx.2.down))
  have hH'_cont : Continuous H' :=
    continuous_uliftUp.comp (hH_cont.comp (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
  obtain ⟨ε, hε, hsurj⟩ := exists_eps_surj_of_bridgeFree K5_nonempty K5_dim2 bridgeFree_K5
  obtain ⟨f, hf_cont, hf_near, hf_nsurj⟩ :=
    exists_near_id_not_surj_of_vanDeVel (ULift.up x₀) H' hH'_cont
      (fun x => congrArg ULift.up (hH₀ x.down))
      (fun x => congrArg ULift.up (hH₁ x.down)) hConv ε hε
  let g : polySet K5 → polySet K5 := fun x => (f (ULift.up x)).down
  have hg_cont : Continuous g := continuous_uliftDown.comp (hf_cont.comp continuous_uliftUp)
  have hg_near : ∀ x, dist (g x) x < ε := fun x => hf_near (ULift.up x)
  have hg_surj : 𝓏                   g := hsurj g hg_cont hg_near
  apply hf_nsurj
  intro y
  obtain ⟨x, hx⟩ := hg_surj y.down
  exact ⟨ULift.up x, by apply ULift.ext; exact hx⟩

end FiveFoldDunceHat

end OMA.P_mo_409299

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409299.main) :=
  OMA.P_mo_409299.disproof_aux
