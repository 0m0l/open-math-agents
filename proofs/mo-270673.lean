import OMAStatements.S_mo_270673
import Mathlib

-- Problem: mo-270673
-- Upstream: https://mathoverflow.net/questions/270673
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_270673
open OMA.S_mo_270673 Set TopologicalSpace CategoryTheory
universe u
variable {X : Type u} [TopologicalSpace X] (B : BooleanSubalgebra (Set X))

def point (x : X) : Spectrum B where
  toFun U := x ∈ (U : Set X)
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := propext (iff_true_intro (mem_univ x))
  map_bot' := propext (iff_false_intro (notMem_empty x))

instance : (tilde B).Full where
  map_surjective {U V} f := by
    have h : U ≤ V := fun x hx => f.le (show point B x ∈ (tilde B).obj U from hx)
    exact ⟨homOfLE h, Subsingleton.elim _ _⟩

lemma refineOpen (s : Set (Spectrum B)) (hs : IsOpen s) (p : Spectrum B) (hp : p ∈ s) :
    ∃ U : DefOpen B, p U.val ∧ basic U.val ⊆ s := by
  change GenerateOpen (range (fun U : DefOpen B => basic U.val)) s at hs
  induction hs with
  | basic s h =>
    obtain ⟨U, rfl⟩ := h
    exact ⟨U, hp, Subset.rfl⟩
  | univ => exact ⟨⟨⊤, isOpen_univ⟩, show p ⊤ from by rw [map_top]; trivial, subset_univ _⟩
  | inter s t _ _ ih jh =>
    obtain ⟨U, hu, hU⟩ := ih hp.1
    obtain ⟨V, hv, hV⟩ := jh hp.2
    refine ⟨⟨U.val ⊓ V.val, U.property.inter V.property⟩, ?_, ?_⟩
    · change p (U.val ⊓ V.val)
      rw [map_inf]
      exact ⟨hu, hv⟩
    · intro q hq
      change q (U.val ⊓ V.val) at hq
      rw [map_inf] at hq
      exact ⟨hU hq.1, hV hq.2⟩
  | sUnion S _ ih =>
    obtain ⟨s, hs, h⟩ := hp
    obtain ⟨U, hu, hU⟩ := ih s hs h
    exact ⟨U, hu, hU.trans (subset_sUnion_of_mem hs)⟩

instance : (tilde B).IsCoverDense (spectralSite B) where
  is_cover W := by
    intro p hp
    obtain ⟨U, hu, hU⟩ := refineOpen B W W.isOpen p hp
    let f : (tilde B).obj U ⟶ W := homOfLE hU
    exact ⟨_, f, Presieve.in_coverByImage _ f, hu⟩

variable {B} {I : Type u}

omit [TopologicalSpace X] in
lemma compactBasic (U : B) (V : I → B)
    (h : ∀ p : Spectrum B, p U → ∃ i, p (V i)) :
    ∃ t : Finset I, ∀ x ∈ (U : Set X), ∃ i ∈ t, x ∈ (V i : Set X) := by
  classical
  by_contra! hn
  choose x hx hv using hn
  obtain ⟨F, hF⟩ := Ultrafilter.exists_le (Filter.atTop : Filter (Finset I))
  let p : Spectrum B := {
    toFun := fun W => (x ⁻¹' (W : Set X)) ∈ F
    map_sup' := fun _ _ => propext Ultrafilter.union_mem_iff
    map_inf' := fun _ _ => propext (Filter.inter_mem_iff (f := F.toFilter))
    map_top' := propext (iff_true_intro (Filter.univ_mem (f := F.toFilter)))
    map_bot' := propext (iff_false_intro (Filter.empty_notMem (f := F.toFilter))) }
  have hu : p U := Filter.Eventually.of_forall (f := F.toFilter) hx
  obtain ⟨i, hi⟩ := h p hu
  have he : ∀ᶠ t in F.toFilter, ({i} : Finset I) ≤ t :=
    (Filter.eventually_ge_atTop _).filter_mono hF
  change ∀ᶠ t in F.toFilter, x t ∈ (V i : Set X) at hi
  obtain ⟨t, ht, hm⟩ := (he.and hi).exists
  exact hv t i (ht (Finset.mem_singleton_self i)) hm

omit [TopologicalSpace X] in
lemma finiteBasic (U : B) (V : I → B) (t : Finset I)
    (h : ∀ x ∈ (U : Set X), ∃ i ∈ t, x ∈ (V i : Set X))
    (p : Spectrum B) (hp : p U) : ∃ i, p (V i) := by
  classical
  have le : U ≤ t.sup V := by
    intro x hx
    obtain ⟨i, hi, hm⟩ := h x hx
    have hle : V i ≤ t.sup V := Finset.le_sup (f := V) hi
    exact hle hm
  have ht : p (t.sup V) := OrderHomClass.mono p le hp
  clear h le
  induction t using Finset.induction_on with
  | empty => simp at ht
  | @insert i t hi ih =>
    rw [Finset.sup_insert, map_sup] at ht
    exact Or.elim ht (fun h => ⟨i, h⟩) ih

lemma cover (U : DefOpen B) (S : Sieve U) :
    S ∈ basisSite B U ↔ FiniteCover U S := by
  unfold basisSite
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
  let I := Σ V : DefOpen B, {f : V ⟶ U // S f}
  let V : I → B := fun i => i.1.val
  constructor
  · intro h
    apply compactBasic U.val V
    intro p hp
    obtain ⟨W, _, ⟨Z, g, k, hg, _⟩, hw⟩ := h p hp
    exact ⟨⟨Z, g, hg⟩, k.le hw⟩
  · rintro ⟨t, ht⟩ p hp
    obtain ⟨i, hi⟩ := finiteBasic U.val V t ht p hp
    exact ⟨_, (tilde B).map i.2.val, ⟨_, i.2.val, 𝟙 _, i.2.property, by simp⟩, hi⟩

end OMA.Aux_mo_270673

open OMA.S_mo_270673 OMA.Aux_mo_270673 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_270673.main := by
  intro L N _ _ _ _ _ _ _ _ _ m X _ B
  exact ⟨cover, (tilde B).sheafInducedTopologyEquivOfIsCoverDense (spectralSite B)
    AddCommGrpCat, rfl⟩
