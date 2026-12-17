import OMAStatements.S_mo_194609
import Mathlib

open CategoryTheory Topology

namespace M194609

universe u

def Pind : ObjectProperty TopCat.{u} := fun Y => Y.str = ⊤

def indisc (b : TopCat.{u}) : TopCat.{u} := @TopCat.of b.carrier ⊤

def refl (b : TopCat.{u}) : b ⟶ indisc b :=
  @TopCat.ofHom b.carrier b.carrier b.str ⊤
    (@ContinuousMap.mk b.carrier b.carrier b.str ⊤ id continuous_top)

theorem cr : OMA.S_mo_194609.ConcretelyReflective (forget TopCat.{u}) Pind := by
  intro b
  refine ⟨indisc b, refl b, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · intro a' ha' f
    have hc : @Continuous b.carrier a'.carrier ⊤ a'.str f := by
      rw [show a'.str = ⊤ from ha']
      exact continuous_top
    refine ⟨@TopCat.ofHom b.carrier a'.carrier ⊤ a'.str
      (@ContinuousMap.mk b.carrier a'.carrier ⊤ a'.str f hc), ?_, ?_⟩
    · ext x; rfl
    · intro f'' hf''
      ext x
      have := congrArg (fun k => (ConcreteCategory.hom k) x) hf''
      exact this
  · ext x; rfl

/-- Sierpinski space lifted. -/
abbrev Sb : TopCat.{u} := TopCat.of (ULift.{u} Prop)

def DProp : Type u := ULift.{u} Prop
instance : TopologicalSpace DProp.{u} := ⊥
instance : DiscreteTopology DProp.{u} := ⟨rfl⟩
abbrev Dc : TopCat.{u} := TopCat.of DProp.{u}

theorem const_of_ind (Y : TopCat.{u}) (hY : Pind Y) (f : Y ⟶ Sb.{u}) (x y : Y) : f x = f y := by
  have ho : IsOpen {p : ULift.{u} Prop | p.down} := by
    have := (isOpen_singleton_true).preimage (continuous_uliftDown (X := Prop))
    convert this using 1
    ext p; simp
  have hpre := ho.preimage f.hom.continuous
  have hpre' : @IsOpen Y.carrier ⊤ (f ⁻¹' {p : ULift.{u} Prop | p.down}) := by
    have h2 : Y.str = ⊤ := hY
    rw [← h2]; exact hpre
  rw [TopologicalSpace.isOpen_top_iff] at hpre'
  apply ULift.ext
  apply propext
  rcases hpre' with h | h
  · have hx : x ∉ f ⁻¹' {p : ULift.{u} Prop | p.down} := by rw [h]; simp
    have hy : y ∉ f ⁻¹' {p : ULift.{u} Prop | p.down} := by rw [h]; simp
    simp only [Set.mem_preimage] at hx hy
    exact ⟨fun h => absurd h hx, fun h => absurd h hy⟩
  · have hx : x ∈ f ⁻¹' {p : ULift.{u} Prop | p.down} := by rw [h]; simp
    have hy : y ∈ f ⁻¹' {p : ULift.{u} Prop | p.down} := by rw [h]; simp
    simp only [Set.mem_preimage] at hx hy
    exact ⟨fun _ => hy, fun _ => hx⟩

theorem not_fd : ¬ OMA.S_mo_194609.FinallyDense (forget TopCat.{u}) Pind := by
  intro hfd
  obtain ⟨ι, a, f, hP, hfin⟩ := hfd Sb.{u}
  obtain ⟨h, hh⟩ := hfin Dc.{u} (TypeCat.ofHom (fun x => (x : DProp.{u}))) (by
    intro i
    refine ⟨TopCat.ofHom
      (ContinuousMap.mk (fun x => (f i x : DProp.{u}))
      (continuous_of_const (const_of_ind (a i) (hP i) (f i)))), ?_⟩
    rfl)
  have hc : Continuous (fun p : Prop => (h (ULift.up p) : DProp.{u})) :=
    h.hom.continuous.comp continuous_uliftUp
  have hid : ∀ p : Prop, (h (ULift.up p) : DProp.{u}) = (ULift.up p : ULift.{u} Prop) := by
    intro p
    have := congrArg (fun k => (ConcreteCategory.hom k) (ULift.up.{u} p)) hh
    exact this
  have ho : IsOpen ({(ULift.up False : ULift.{u} Prop)} : Set DProp.{u}) := isOpen_discrete _
  have ho2 := ho.preimage hc
  have hs : (fun p : Prop => (h (ULift.up p) : DProp.{u})) ⁻¹'
      ({(ULift.up False : ULift.{u} Prop)} : Set DProp.{u}) = {False} := by
    ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, hid]
    constructor
    · intro e; exact congrArg ULift.down e
    · intro e; rw [e]; rfl
  rw [hs] at ho2
  have hn : ({False} : Set Prop) ∈ 𝓝 False := ho2.mem_nhds rfl
  rw [nhds_false] at hn
  have : True ∈ ({False} : Set Prop) := by rw [Filter.mem_top.mp hn]; trivial
  simp at this

theorem aux : ¬ (type_of% @OMA.S_mo_194609.main.{u}) := by
  intro hmain
  exact not_fd (hmain TopCat.{u} (Type u) (forget TopCat.{u}) Pind cr)

end M194609

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194609.main) := M194609.aux
