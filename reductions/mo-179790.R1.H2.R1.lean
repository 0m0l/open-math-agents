import OMAReductions.R_mo_179790_R1

/-!
# From two posets to the square of one poset

Choose a point in each factor and take the union of their two coordinate axes.
Both factors are order retracts of this union, so their product is an order
retract of its square. A monotone choice of fixed points already suffices to
handle that square by the usual parameterized fixed-point argument.
-/

namespace OMA.R_mo_179790_R1_H2_R1

open OMA.S_mo_179790

/-- The union of the two axes through a chosen point has the fixed-point property. -/
def H1 : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q] (p₀ : P) (q₀ : Q),
    FPP P → FPP Q → FPP {z : P × Q // z.1 = p₀ ∨ z.2 = q₀}

/-- Only squares of posets without a monotone fixed-point selector remain. -/
def H2 : Prop :=
  ∀ (W : Type) [PartialOrder W], FPP W →
    (¬ ∃ s : (W →o W) →o W, ∀ f, f (s f) = s f) → FPP (W × W)

lemma square_of_selector {W : Type} [PartialOrder W] (hw : FPP W)
    (s : (W →o W) →o W) (hs : ∀ f, f (s f) = s f) : FPP (W × W) := by
  intro F
  let fiber : W →o (W →o W) :=
    ⟨fun y => ⟨fun x => (F (x,y)).1,
      fun _ _ h => (F.monotone (Prod.mk_le_mk.mpr ⟨h, le_rfl⟩)).1⟩,
      fun _ _ h x => (F.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩)).1⟩
  let x := s.comp fiber
  let g : W →o W := ⟨fun y => (F (x y,y)).2,
    fun _ _ h => (F.monotone (Prod.mk_le_mk.mpr ⟨x.monotone h,h⟩)).2⟩
  obtain ⟨y, hy⟩ := hw g
  exact ⟨(x y,y), Prod.ext (hs (fiber y)) hy⟩

lemma fpp_retract {A B : Type} [PartialOrder A] [PartialOrder B]
    (i : A →o B) (r : B →o A) (hri : Function.LeftInverse r i)
    (hB : FPP B) : FPP A := by
  intro f
  obtain ⟨b, hb⟩ := hB (i.comp (f.comp r))
  exact ⟨r b, (hri (f (r b))).symm.trans (congrArg r hb)⟩

theorem main : H1 → H2 → OMA.R_mo_179790_R1.H2 := by
  intro haxes hsquare P Q _ _ hP hQ _
  obtain ⟨p₀, _⟩ := hP OrderHom.id
  obtain ⟨q₀, _⟩ := hQ OrderHom.id
  let W := {z : P × Q // z.1 = p₀ ∨ z.2 = q₀}
  have hW : FPP W := haxes P Q p₀ q₀ hP hQ
  have hWW : FPP (W × W) := by
    by_cases sel : ∃ s : (W →o W) →o W, ∀ f, f (s f) = s f
    · obtain ⟨s, hs⟩ := sel
      exact square_of_selector hW s hs
    · exact hsquare W hW sel
  let i : P × Q →o W × W :=
    ⟨fun z => (⟨(z.1, q₀), Or.inr rfl⟩, ⟨(p₀, z.2), Or.inl rfl⟩),
      fun u v h => ⟨(show (u.1, q₀) ≤ (v.1, q₀) from ⟨h.1, le_rfl⟩),
        (show (p₀, u.2) ≤ (p₀, v.2) from ⟨le_rfl, h.2⟩)⟩⟩
  let r : W × W →o P × Q :=
    ⟨fun z => (z.1.val.1, z.2.val.2), fun _ _ h => ⟨h.1.1, h.2.2⟩⟩
  exact fpp_retract i r (fun _ => rfl) hWW

end OMA.R_mo_179790_R1_H2_R1
