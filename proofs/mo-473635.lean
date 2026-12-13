import OMAStatements.S_mo_473635
import Mathlib
open TopologicalSpace OMA.S_mo_473635
universe u
variable {X : Type u} [TopologicalSpace X]
private def ev (x : X) : Pt X where
  toFun U := x ∈ U
  map_top' := propext (iff_true_intro trivial)
  map_inf' _ _ := rfl
  map_sSup' S := by
    simp [Opens.mem_sSup, sSup_Prop_eq]
    constructor
    · rintro ⟨U,hU,hx⟩
      exact ⟨x ∈ U, ⟨U,hU,Iff.rfl⟩,hx⟩
    · rintro ⟨p,⟨U,hU,e⟩,hp⟩
      exact ⟨U,hU,e.2 hp⟩
  
private def rel (F : Set X) (V U : Opens X) := ∀ x ∈ F, x ∈ V → x ∈ U
private def op (F : Set X) (U : Opens X) := sSup {V | rel F V U}
private theorem spec (F : Set X) (U V : Opens X) : V ≤ op F U ↔ rel F V U := by
  constructor
  · intro h x hx hv
    obtain ⟨W,hW,hw⟩ := Opens.mem_sSup.mp (h hv)
    exact hW x hx hw
  · exact fun h => le_sSup h
private def nuc (F : Set X) : Nucleus (Opens X) where
  toFun := op F
  le_apply' U := (spec ..).2 fun _ _ h => h
  idempotent' U := (spec ..).2 fun x hx h => (spec F U _).1 le_rfl x hx ((spec F (op F U) _).1 le_rfl x hx h)
  map_inf' U V := le_antisymm (le_inf ((spec ..).2 fun x hx h => ((spec F (U ⊓ V) _).1 le_rfl x hx h).1) ((spec ..).2 fun x hx h => ((spec F (U ⊓ V) _).1 le_rfl x hx h).2)) ((spec ..).2 fun x hx h => ⟨(spec F U _).1 le_rfl x hx h.1,(spec F V _).1 le_rfl x hx h.2⟩)
private theorem inside {F : Set X} {x : X} (hx : x ∈ F) : Through (nuc F) (ev x) := fun U h => (spec F U _).1 le_rfl x hx h
private theorem recover {F : Set X} (hf : AdhClosed F) {p : Pt X} {x : X} (he : EvalAt p x) : Through (nuc F) p ↔ x ∈ F := by
  constructor
  · intro h
    apply hf
    intro V hv
    let W : Opens X := ⟨{z | ∃ y ∈ F, y ∈ V}, by apply isOpen_const⟩
    have hle : V ≤ nuc F W := (spec ..).2 fun y hy hyV => ⟨y,hy,hyV⟩
    exact (he W).1 (h W ((he _).2 (hle hv)))
  · intro hx U h
    exact (he U).2 (inside hx U ((he _).1 h))
theorem OMA.solution : type_of% @OMA.S_mo_473635.main := by
  intro X _ hs
  let A := {F : Set X // AdhClosed F}
  let B := {j : Nucleus (Opens X) // Repaired j}
  let f (F : A) : B := ⟨nuc F.val, by
    constructor
    · intro U V
      rw [show V ≤ nuc F.val U ↔ _ from spec F.val U V]
      constructor
      · intro h p hp hv
        obtain ⟨x,he,_⟩ := hs p
        exact (he U).2 (h x ((recover F.property he).1 hp) ((he V).1 hv))
      · intro h x hx hv
        exact h (ev x) (inside hx) hv
    · refine ⟨fun V => ∃ y ∈ F.val, y ∈ V, ?_⟩
      intro p
      obtain ⟨x,he,_⟩ := hs p
      rw [recover F.property he]
      exact ⟨fun hx U h => ⟨x,hx,(he U).1 h⟩, fun h => F.property x fun U hu => h U ((he U).2 hu)⟩⟩
  let g (j : B) : A := ⟨{x | Through j.val (ev x)}, by
    intro x h
    obtain ⟨q,hq⟩ := j.property.2
    apply (hq _).2
    intro V hv
    obtain ⟨y,hy,hyV⟩ := h V hv
    exact (hq _).1 hy V hyV⟩
  refine ⟨⟨f,g,?_,?_⟩, fun F U V => spec F.val U V⟩
  · intro F
    apply Subtype.ext
    ext x
    exact recover F.property (p := ev x) (fun _ => Iff.rfl)
  · intro j
    apply Subtype.ext
    ext U : 1
    apply le_antisymm
    · apply (j.property.1 U _).2
      intro p hp hv
      obtain ⟨x,he,_⟩ := hs p
      have hx : Through j.val (ev x) := fun V h => (he V).1 (hp V ((he _).2 h))
      exact (he U).2 ((spec (g j).val U _).1 le_rfl x hx ((he _).1 hv))
    · apply (spec (g j).val U _).2
      exact fun x hx h => hx U h
