import OMAStatements.S_mo_375806

open OMA.S_mo_375806

namespace OMA.P_mo_375806

theorem perm_ext {A : Type} {p q : Perm A} (h : p.f = q.f) : p = q := by
  have hi : p.inv = q.inv := by
    funext x
    calc
      p.inv x = p.inv (q.f (q.inv x)) := congrArg p.inv (q.right x).symm
      _ = q.inv x := h ▸ p.left (q.inv x)
  cases p
  cases q
  cases h
  cases hi
  rfl

def reverse {A : Type} (g : Perm A) : Perm A :=
  ⟨g.inv, g.f, g.right, g.left⟩

def onFrames {A : Type} (g : Perm A) : Perm (Perm A) where
  f p := compose g p
  inv p := compose (reverse g) p
  left p := perm_ext (funext fun x => g.left (p.f x))
  right p := perm_ext (funext fun x => g.right (p.f x))

def frames {C : Atlas} {A : Type} (F : Descent C A) : Descent C (Perm A) where
  step r := onFrames (F.step r)
  locally r := C.enlarge r _ _ (F.locally r) (fun _ h => congrArg onFrames h)
  unit u := by
    rw [F.unit]
    apply perm_ext
    funext p
    exact perm_ext rfl
  cocycle r s h := by
    rw [F.cocycle]
    apply perm_ext
    funext p
    exact perm_ext rfl

end OMA.P_mo_375806

open OMA.P_mo_375806

theorem OMA.solution : type_of% @OMA.S_mo_375806.main := by
  intro C n F
  refine ⟨fun _ _ h => perm_ext h, frames F, ident, Perm.f, Perm.inv, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rfl
  · intro p i
    exact ⟨p.left i, p.right i⟩
  · intro r p i
    rfl
  · intro r p x
    change p.inv ((F.step r).inv ((F.step r).f x)) = p.inv x
    rw [(F.step r).left]
  · intro r p q
    constructor
    · intro h i
      exact congrArg (fun t : Perm (Fin n) => t.f i) h.symm
    · intro h
      exact perm_ext (funext h).symm
