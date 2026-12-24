import OMAReductions.R_opg_bases_of_many_weights_R1_H1_R1
import Mathlib

/-!
Fix a base of the distinguished weight. For each prefix I of that base,
track the weights of all completions and the sum of the ranks of I
joined to each weight fibre. Each colour that does not raise the latter
rank when the next base element is inserted supplies an exchange.
The Dyson transform gives the matching lower bound on weight growth
unless a periodic subset contains the distinguished weight.
-/
open Set Matroid
open scoped Pointwise Classical
open OMA.S_opg_bases_of_many_weights
namespace LocalBasePeriod
variable {α G : Type} [AddCommGroup G] [Finite G]

private def FreeAt (S : Set G) (x : G) :=
  ∀ U : Set G, x ∈ U → U ⊆ S → AddAction.stabilizer G U = ⊥

/-- The Dyson transform preserves a distinguished summand x + 0. -/
private lemma growth {S A B T : Set G} {x : G}
    (free : FreeAt S x) (hx : x ∈ A) (hz : 0 ∈ B)
    (add : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ T) (sub : T ⊆ S) :
    A.ncard + B.ncard ≤ T.ncard + 1 := by
  induction h : B.ncard using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    have at' : A ⊆ T := fun a ha => by simpa using add a ha 0 hz
    by_cases full : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ A
    · have one : B ⊆ {0} := by
        intro b hb
        have inc : b +ᵥ A ⊆ A := by
          intro u hu
          obtain ⟨a,ha,rfl⟩ := mem_vadd_set.mp hu
          simpa [vadd_eq_add,add_comm] using full a ha b hb
        have eq : b +ᵥ A = A := by
          apply eq_of_subset_of_ncard_le inc
          change A.ncard ≤ ((fun a => b + a) '' A).ncard
          rw [ncard_image_of_injective A (fun _ _ e => add_left_cancel e)]
        have stab : b ∈ AddAction.stabilizer G A := AddAction.mem_stabilizer_iff.mpr eq
        rw [free A hx (at'.trans sub)] at stab
        exact AddSubgroup.mem_bot.mp stab
      have := ncard_le_ncard one
      rw [ncard_singleton] at this
      have := ncard_le_ncard at'
      omega
    push Not at full
    obtain ⟨e,he,b,hb,out⟩ := full
    let C := (fun y => e + y) '' B
    let D := {y ∈ B | e + y ∈ A}
    have small : D.ncard < n := by
      rw [← h]
      exact ncard_lt_ncard ⟨fun _ m => m.1,fun m => out (m hb).2⟩
    have hD : 0 ∈ D := ⟨hz,by simpa using he⟩
    have cl : ∀ u ∈ A ∪ C, ∀ v ∈ D, u + v ∈ T := by
      intro u hu v hv
      rcases hu with hu|⟨y,hy,rfl⟩
      · exact add _ hu _ hv.1
      · rw [add_right_comm]
        exact add _ hv.2 _ hy
    have l := ih _ small (A := A ∪ C) (B := D) (.inl hx) hD cl rfl
    have d : A ∩ C = (fun y => e + y) '' D := by
      ext z
      constructor
      · rintro ⟨m,y,hy,rfl⟩
        exact ⟨y,⟨hy,m⟩,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨hy.2,y,hy.1,rfl⟩
    have c := ncard_union_add_ncard_inter A C
    have inj : Function.Injective (fun y : G => e+y) := fun _ _ r => add_left_cancel r
    rw [d,ncard_image_of_injective D inj,show C.ncard = B.ncard from ncard_image_of_injective B inj] at c
    omega

variable [Finite α] (M : Matroid α) (w : α → G)
private def fibre (g : G) : Set α := M.E ∩ {a | w a = g}
private def completions (I : Set α) : Set G :=
  {x | ∃ D, M.IsBase D ∧ I ⊆ D ∧ x = ∑ᶠ b ∈ D, w b}
private def colors (I : Set α) (e : α) : Set G :=
  {g | e ∈ M.closure (I ∪ fibre M w g)}

omit [Finite G] in
private lemma changeWeight {I : Set α} {e : α} (ei : e ∉ I)
    {y g : G} (hy : y ∈ completions M w (insert e I))
    (hg : g ∈ colors M w I e) : y + (g - w e) ∈ completions M w I := by
  obtain ⟨D,hd,hid,rfl⟩ := hy
  have ed : e ∈ D := hid (mem_insert _ _)
  have sub : I ⊆ D \ {e} := fun a ha =>
    ⟨hid (mem_insert_of_mem _ ha),fun h => ei ((mem_singleton_iff.mp h) ▸ ha)⟩
  have bad : e ∉ M.closure (D \ {e}) := by
    intro he
    have hi := hd.indep.closure_inter_eq_self_of_subset (sdiff_subset (t := {e}))
    have hm : e ∈ M.closure (D \ {e}) ∩ D := ⟨he,ed⟩
    rw [hi] at hm
    exact hm.2 rfl
  obtain ⟨f,hf,hout⟩ : ∃ f ∈ fibre M w g, f ∉ M.closure (D \ {e}) := by
    by_contra! none
    apply bad
    apply M.closure_subset_closure_of_subset_closure (X := I ∪ fibre M w g) _ hg
    exact union_subset (sub.trans (M.subset_closure _ (sdiff_subset.trans hd.subset_ground))) none
  have nf : f ∉ D \ {e} := fun l => hout (M.subset_closure _ (sdiff_subset.trans hd.subset_ground) l)
  refine ⟨insert f (D \ {e}),hd.exchange_base_of_notMem_closure ed hout hf.1,
    sub.trans (subset_insert _ _),?_⟩
  have split : (∑ᶠ b ∈ D, w b) = w e + ∑ᶠ b ∈ D \ {e}, w b := by
    rw [← finsum_mem_insert _ (by simp : e ∉ D \ {e}) (toFinite _),
      insert_sdiff_singleton,insert_eq_of_mem ed]
  rw [split,finsum_mem_insert _ nf (toFinite _),show w f = g from hf.2]
  abel

omit [Finite G] [AddCommGroup G] in
private lemma rankStep (I : Set α) (e : α) (he : e ∈ M.E) (g : G) :
    (M.eRk (I ∪ fibre M w g)).toNat + 1 =
    (M.eRk (insert e I ∪ fibre M w g)).toNat +
      (if g ∈ colors M w I e then 1 else 0) := by
  rw [insert_union]
  let X := I ∪ fibre M w g
  by_cases m : g ∈ colors M w I e
  · rw [if_pos m]
    have eq : M.eRk (insert e X) = M.eRk X := by
      rw [← M.eRk_closure_eq (insert e X),M.closure_insert_eq_of_mem_closure
        (show e ∈ M.closure X from m),M.eRk_closure_eq]
    rw [show M.eRk (insert e (I ∪ fibre M w g)) = _ from eq]
  · rw [if_neg m,add_zero,eRk_insert_eq_add_one
        (show e ∈ M.E \ M.closure (I ∪ fibre M w g) from ⟨he,m⟩)]
    rw [ENat.toNat_add (ne_top_of_le_ne_top (encard_ne_top_iff.mpr (Set.toFinite X)) (M.eRk_le_encard _))
      (by simp)]
    rfl

private lemma movement (I : Set α) (e : α) (he : e ∈ M.E) (ei : e ∉ I)
    {x : G} (hx : x ∈ completions M w (insert e I)) (free : FreeAt (baseWeights M w) x) :
    (completions M w (insert e I)).ncard + (colors M w I e).ncard ≤
      (completions M w I).ncard + 1 := by
  let D := (fun g => g - w e) '' colors M w I e
  have z : 0 ∈ D := by
    refine ⟨w e,?_,sub_self _⟩
    exact M.subset_closure _ (by
      obtain ⟨B,hB,sub,_⟩ := hx
      exact union_subset ((subset_insert _ _).trans (sub.trans hB.subset_ground)) inter_subset_left)
      (Or.inr ⟨he,rfl⟩)
  have size : D.ncard = (colors M w I e).ncard :=
    ncard_image_of_injective _ (fun _ _ eq => sub_left_inj.mp eq)
  rw [← size]
  refine growth free hx z ?_ ?_
  · rintro y hy _ ⟨g,hg,rfl⟩
    exact changeWeight M w ei hy hg
  · rintro y ⟨B,b,_,rfl⟩
    exact ⟨B,b,rfl⟩

private lemma localBound {B : Set α} (hb : M.IsBase B)
    (free : FreeAt (baseWeights M w) (∑ᶠ b ∈ B, w b))
    (ind : ∀ g, M.Indep (fibre M w g)) :
    M.E.ncard + 1 ≤ (baseWeights M w).ncard + B.ncard := by
  let _ := Fintype.ofFinite G
  let R (I : Set α) := ∑ g : G, (M.eRk (I ∪ fibre M w g)).toNat
  let W (I : Set α) := (completions M w I).ncard
  have bound (I : Set α) (hI : I ⊆ B) :
      R I + I.ncard + 1 ≤ W I + B.ncard + Fintype.card G * I.ncard := by
    induction h : B.ncard - I.ncard using Nat.strong_induction_on generalizing I with
    | h n ih =>
      by_cases eq : B ⊆ I
      · have ib := hI.antisymm eq
        subst I
        have base (g : G) : M.eRk (B ∪ fibre M w g) = M.eRank :=
          (M.eRk_le_eRank _).antisymm (hb.eRk_eq_eRank ▸
            M.eRk_mono (show B ⊆ B ∪ fibre M w g from subset_union_left))
        have r : R B = Fintype.card G * B.ncard := by
          simp only [R,base,← hb.encard_eq_eRank,Finset.sum_const,Finset.card_univ,smul_eq_mul]
          rfl
        have pos : 0 < W B := (ncard_pos (Set.toFinite (completions M w B))).mpr ⟨_,B,hb,Subset.rfl,rfl⟩
        omega
      obtain ⟨e,eb,ei⟩ := not_subset.mp eq
      have small : B.ncard - (insert e I).ncard < n := by
        have := ncard_lt_ncard (show I ⊂ B from ⟨hI,eq⟩)
        rw [ncard_insert_of_notMem ei]
        omega
      have ib := insert_subset eb hI
      have next := ih _ small (insert e I) ib rfl
      rw [ncard_insert_of_notMem ei, Nat.mul_add, Nat.mul_one] at next
      have step : W (insert e I) + (colors M w I e).ncard ≤ W I + 1 :=
        movement M w I e (hb.subset_ground eb) ei ⟨B,hb,ib,rfl⟩ free
      have diff : R I + Fintype.card G = R (insert e I) + (colors M w I e).ncard := by
        have t := Finset.sum_congr (s₁ := Finset.univ) rfl
          (fun g _ => rankStep M w I e (hb.subset_ground eb) g)
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
          Finset.sum_boole,Nat.cast_id] at t
        have co : (Finset.univ.filter (fun g => g ∈ colors M w I e)).card =
            (colors M w I e).ncard := by
          rw [← Set.ncard_coe_finset]
          simp
        rw [co] at t
        exact t
      omega
  have init : R ∅ = M.E.ncard := by
    have uni : (⋃ g, fibre M w g) = M.E := by
      ext a
      simp [fibre]
    have dis : Pairwise (Function.onFun Disjoint (fibre M w)) := by
      intro i j n
      exact Set.disjoint_left.mpr fun a ha hb' => n (ha.2.symm.trans hb'.2)
    have c := ncard_iUnion_of_finite (s := fibre M w) (fun _ => Set.toFinite _) dis
    rw [uni,finsum_eq_sum_of_fintype] at c
    rw [c]
    unfold R
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [empty_union,(ind g).eRk_eq_encard]
    rfl
  have z := bound ∅ (empty_subset _)
  have eq : completions M w ∅ = baseWeights M w := by
    ext
    simp [completions,baseWeights]
  simpa [init,W,eq] using z

end LocalBasePeriod

open LocalBasePeriod

theorem OMA.solution : OMA.R_opg_bases_of_many_weights_R1_H1_R1.H1 := by
  intro α G _ _ _ M w ind deficient x hx
  obtain ⟨B,hB,rfl⟩ := hx
  by_contra! n
  have free : FreeAt (baseWeights M w) (∑ᶠ b ∈ B, w b) := n
  have l := localBound M w hB free ind
  have r : M.eRank.toNat = B.ncard := by rw [← hB.encard_eq_eRank]; rfl
  omega
