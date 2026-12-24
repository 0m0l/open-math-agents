import OMAStatements.S_mo_248173
import Mathlib

open OMA.S_mo_248173
open Set Filter MulAction
open scoped Topology

namespace FMProof

variable {G X : Type} [Group G] [MulAction G X]

private lemma avg (x : X) (hf : (orbit G x).Finite) :
    let a (A : Set X) : ℝ := (A ∩ orbit G x).ncard / (orbit G x).ncard
    IsMean a ∧ IsActionInvariant G a := by
  intro a
  have hp : (0 : ℝ) < (orbit G x).ncard :=
    Nat.cast_pos.2 ((ncard_pos hf).2 ⟨x, mem_orbit_self _⟩)
  refine ⟨⟨fun _ => by positivity, by simp [a, hp.ne'], fun A B hd => ?_⟩, fun g A => ?_⟩
  · simp only [a, union_inter_distrib_right, ← add_div]
    rw [ncard_union_eq (hd.mono inter_subset_left inter_subset_left)
      (hf.subset inter_subset_right) (hf.subset inter_subset_right), Nat.cast_add]
  · have h := image_inter (s := A) (t := orbit G x) (MulAction.injective g)
    rw [image_smul (t := orbit G x), smul_orbit] at h
    simp only [a, ← h, ncard_image_of_injective _ (MulAction.injective g)]

private lemma atomless (hi : {x : X | (orbit G x).Finite}.Infinite) :
    ∃ m : Set X → ℝ, IsMean m ∧ IsActionInvariant G m ∧ ∀ x, m {x} = 0 := by
  let Y := {x : X | (orbit G x).Finite}
  have : Infinite Y := hi.to_subtype
  let u : Ultrafilter Y := .of cofinite
  let a (y : Y) (A : Set X) : ℝ := (A ∩ orbit G y.1).ncard / (orbit G y.1).ncard
  have h (y : Y) : IsMean (a y) ∧ IsActionInvariant G (a y) := avg y.1 y.2
  obtain ⟨m, -, ht⟩ := (isCompact_univ_pi fun _ : Set X => isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds'
    (u.map a) (Eventually.of_forall (f := (u : Filter Y)) fun y A _ => ⟨by positivity,
      div_le_one_of_le₀ (Nat.cast_le.2 (ncard_le_ncard inter_subset_right y.2)) (Nat.cast_nonneg _)⟩)
  replace ht := tendsto_pi_nhds.1 (show Tendsto a u (𝓝 m) from ht)
  refine ⟨m, ⟨fun A => ge_of_tendsto' (ht A) fun y => (h y).1.1 A, ?_, fun A B hd => ?_⟩, fun g A => ?_, fun x => ?_⟩
  · exact tendsto_nhds_unique (ht univ) (tendsto_const_nhds.congr fun y => (h y).1.2.1.symm)
  · exact tendsto_nhds_unique (ht _) (((ht A).add (ht B)).congr fun y => ((h y).1.2.2 A B hd).symm)
  · exact tendsto_nhds_unique (ht _) ((ht A).congr fun y => ((h y).2 g A).symm)
  · have hf : {y : Y | x ∈ orbit G y.1}.Finite := by
      rcases {y : Y | x ∈ orbit G y.1}.eq_empty_or_nonempty with h | ⟨z, hz⟩
      · simp [h]
      refine (z.2.preimage Subtype.val_injective.injOn).subset fun y hy => ?_
      rw [mem_preimage, ← orbit_eq_iff.2 hz, orbit_eq_iff.2 hy]
      exact mem_orbit_self _
    refine tendsto_nhds_unique (ht _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ultrafilter.of_le cofinite hf.eventually_cofinite_notMem] with y hy
    simp [a, singleton_inter_eq_empty.2 (show x ∉ orbit G y.1 from hy)]

end FMProof

open FMProof

theorem OMA.solution : type_of% @OMA.S_mo_248173.main := by
  intro G _ hFM
  replace hFM : HasPropertyFM (ConjAct G) := hFM
  have hor (x : G) : conjClass x = orbit (ConjAct G) x := rfl
  constructor
  · let s : SubMulAction (ConjAct G) G := ⟨{1}ᶜ, fun c x hx => by simpa [ConjAct.smul_def] using hx⟩
    constructor
    · intro hm g hg hc
      let x : s := ⟨g, hg⟩
      have hf : (orbit (ConjAct G) x).Finite :=
        .of_finite_image (f := Subtype.val) (by rwa [SubMulAction.val_image_orbit]) Subtype.val_injective.injOn
      obtain ⟨h1, h2⟩ := avg x hf
      exact hm ⟨_, h1, h2⟩
    · intro hi ⟨m, hm, hv⟩
      obtain ⟨x, hx⟩ := hFM s m hm hv
      exact hi x x.2 (by rw [hor, ← SubMulAction.val_image_orbit]; exact hx.image _)
  · constructor
    · intro hm
      by_contra hi
      exact hm (atomless (G := ConjAct G) (X := G) hi)
    · intro hf ⟨m, hm, hv, hz⟩
      let s : SubMulAction (ConjAct G) G := ⟨(fcCenter G)ᶜ, fun c x hx => by
        simpa only [fcCenter, hor, mem_compl_iff, mem_setOf_eq, orbit_smul] using hx⟩
      have hzero (S : Set G) (hS : S.Finite) : m S = 0 := by
        induction S, hS using Set.Finite.induction_on with
        | empty => simpa using hm.2.2 ∅ ∅
        | insert ha _ ih =>
          rw [← singleton_union, hm.2.2 _ _ (by simpa using ha), hz, ih, add_zero]
      have h := hm.2.2 (fcCenter G) _ disjoint_compl_right
      rw [union_compl_self, hm.2.1, hzero _ hf, zero_add] at h
      obtain ⟨x, hx⟩ := hFM s (fun A => m (Subtype.val '' A))
        ⟨fun A => hm.1 _, (congrArg m (image_univ.trans Subtype.range_coe)).trans h.symm,
          fun A B hd => (congrArg m (image_union _ _ _)).trans
            (hm.2.2 _ _ ((disjoint_image_iff Subtype.val_injective).2 hd))⟩
        fun g A => (congrArg m (by simp only [image_image]; rfl)).trans (hv g (Subtype.val '' A))
      apply x.2
      change (conjClass x.1).Finite
      rw [hor, ← SubMulAction.val_image_orbit]
      exact hx.image _
