import OMAStatements.S_mo_95911
import Mathlib

-- Problem: mo-95911
-- Upstream: https://mathoverflow.net/questions/95911
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_95911
open OMA.S_mo_95911

variable {G K : Type} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]

omit [TopologicalSpace G] in
lemma same {x y : MilnorBG G} (w : x.weight = y.weight)
    (r : ∀ a b, x.ratio a b = y.ratio a b) : x = y := by
  have e : x.ratio = y.ratio := funext fun a => funext (r a)
  cases x
  cases y
  congr

lemma wo (a : ℕ) {U : Set ℝ} (h : IsOpen U) :
    IsOpen (MilnorBG.weightSet (G := G) a U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, U, h, rfl⟩)

lemma ro (a b : ℕ) {U : Set G} (h : IsOpen U) :
    IsOpen (MilnorBG.ratioSet a b U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, b, U, h, rfl⟩)

lemma cm (f : G →* K) (hf : Continuous f) :
    Continuous (MilnorBG.map f) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ (⟨a, U, h, rfl⟩ | ⟨a, b, U, h, rfl⟩)
  · exact wo (G := G) a h
  · exact ro a b (h.preimage hf)

variable {I : Type} [Preorder I] {H : I → Type} [∀ i, Group (H i)]
    (d : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) (p : BondingMaps H)

def forward (x : MilnorBG (groupLimit p)) : SpaceLimit p :=
  ⟨fun i => x.map (limitProj p i), fun i j h =>
    same rfl fun a b => (x.ratio a b).property i j h⟩

include d in
lemma weights (x : SpaceLimit p) (i j : I) :
    (x.val i).weight = (x.val j).weight := by
  obtain ⟨k, hi, hj⟩ := d i j
  exact (congrArg MilnorBG.weight (x.property i k hi)).symm.trans
    (congrArg MilnorBG.weight (x.property j k hj))

include d in
def back (o : I) (x : SpaceLimit p) : MilnorBG (groupLimit p) where
  weight := (x.val o).weight
  nonneg := (x.val o).nonneg
  finite_support := (x.val o).finite_support
  total := (x.val o).total
  ratio a b := ⟨fun i => (x.val i).ratio a b, fun i j h =>
    congrArg (fun y => y.ratio a b) (x.property i j h)⟩
  inactive a b h := by
    apply Subtype.ext
    funext i
    rw [weights d p x o i] at h
    exact (x.val i).inactive a b h
  cocycle a b c ha hb hc := by
    apply Subtype.ext
    funext i
    rw [weights d p x o i] at ha hb hc
    exact (x.val i).cocycle a b c ha hb hc

variable [∀ i, TopologicalSpace (H i)]

lemma stage (i : I) : Continuous (fun x : SpaceLimit p => x.val i) := by
  unfold SpaceLimit
  exact (continuous_apply i).comp continuous_subtype_val

lemma cb (o : I) : Continuous (back d p o) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ (⟨a, U, h, rfl⟩ | ⟨a, b, U, h, rfl⟩)
  · exact (wo a h).preimage (stage p o)
  · let S : Set (SpaceLimit p) := {x | 0 < (x.val o).weight a ∧ 0 < (x.val o).weight b}
    have hs : IsOpen S :=
      ((wo a isOpen_Ioi).preimage (stage p o)).inter
        ((wo b isOpen_Ioi).preimage (stage p o))
    have hc : ContinuousOn (fun x => (back d p o x).ratio a b) S := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      suffices hi : ContinuousOn (fun x : SpaceLimit p => (x.val i).ratio a b) S from
        continuousOn_iff_continuous_domRestrict.mp hi
      apply (continuousOn_open_iff hs).mpr
      intro V hv
      have eq : S = {x : SpaceLimit p | 0 < (x.val i).weight a ∧ 0 < (x.val i).weight b} := by
        ext x
        simp only [S, Set.mem_ofPred_eq, weights d p x o i]
      rw [eq]
      exact (ro a b hv).preimage (stage p i)
    exact (continuousOn_open_iff hs).mp hc U h

end OMA.Aux_mo_95911

open OMA.S_mo_95911 OMA.Aux_mo_95911

theorem OMA.solution : type_of% @OMA.S_mo_95911.main := by
  intro I _ hI H _ _ _ _ d p _ _
  obtain ⟨o⟩ := hI
  refine ⟨{ toFun := forward p
            invFun := back d p o
            left_inv := fun x => same rfl fun a b => Subtype.ext rfl
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := cb d p o }, fun x i => rfl⟩
  · intro x
    apply Subtype.ext
    funext i
    exact same (weights d p x o i) fun a b => rfl
  · unfold forward SpaceLimit
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact cm (limitProj p i) ((continuous_apply i).comp continuous_subtype_val)
