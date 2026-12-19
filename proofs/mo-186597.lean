import OMAStatements.S_mo_186597
import Mathlib
-- Credit: @pankajarm
namespace OMA.X210w8D

open OMA.S_mo_186597

lemma lt_mono {X : Type} (j : Set X → Set X) (hj : IsLTOperator j) {S T : Set X}
    (h : S ⊆ T) : j S ⊆ j T := by
  have : j S = j S ∩ j T := by rw [← hj.2.2, Set.inter_eq_left.2 h]
  rw [this]; exact Set.inter_subset_right

lemma lt_form {X : Type} (j : Set X → Set X) (hj : IsLTOperator j) (S : Set X) :
    j S = S ∪ j ∅ := by
  apply Set.Subset.antisymm
  · intro x hx
    by_cases hS : x ∈ S
    · exact Or.inl hS
    · right
      have h1 : x ∈ j Sᶜ := hj.1 _ hS
      have : j (S ∩ Sᶜ) = j S ∩ j Sᶜ := hj.2.2 S Sᶜ
      rw [Set.inter_compl_self] at this
      rw [this]; exact ⟨hx, h1⟩
  · exact Set.union_subset (hj.1 S) (lt_mono j hj (Set.empty_subset S))

lemma union_lt {X : Type} (B : Set X) : IsLTOperator (fun S => S ∪ B) := by
  refine ⟨fun S => Set.subset_union_left, fun S => by simp, fun S T => ?_⟩
  ext x; simp only [Set.mem_union, Set.mem_inter_iff]; tauto

lemma int_mono {X : Type} (int : Set X → Set X) (hint : IsInteriorOp int) {S T : Set X}
    (h : S ⊆ T) : int S ⊆ int T := by
  have : int S = int S ∩ int T := by rw [← hint.2.2.2, Set.inter_eq_left.2 h]
  rw [this]; exact Set.inter_subset_right

def topOf {X : Type} (int : Set X → Set X) : Set (Set X) := {U | int U = U}

def intOf {X : Type} (O : Set (Set X)) (S : Set X) : Set X := {x | ∃ U ∈ O, U ⊆ S ∧ x ∈ U}

lemma topOf_isTop {X : Type} (int : Set X → Set X) (hint : IsInteriorOp int) :
    IsTopology (topOf int) := by
  refine ⟨hint.2.2.1, fun U V hU hV => ?_, fun F hF => ?_⟩
  · show int (U ∩ V) = U ∩ V
    rw [hint.2.2.2, hU, hV]
  · show int _ = _
    apply Set.Subset.antisymm (hint.1 _)
    rintro x ⟨U, hUF, hxU⟩
    have hU : int U = U := hF U hUF
    have : U ⊆ {x : X | ∃ U ∈ F, x ∈ U} := fun y hy => ⟨U, hUF, hy⟩
    exact int_mono int hint this (by rw [hU]; exact hxU)

lemma intOf_open {X : Type} (O : Set (Set X)) (hO : IsTopology O) (S : Set X) :
    intOf O S ∈ O := by
  have := hO.2.2 {U | U ∈ O ∧ U ⊆ S} (fun U hU => hU.1)
  convert this using 1
  ext x
  simp only [intOf, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨U, h1, h2, h3⟩; exact ⟨U, ⟨h1, h2⟩, h3⟩
  · rintro ⟨U, ⟨h1, h2⟩, h3⟩; exact ⟨U, h1, h2, h3⟩

lemma intOf_isInt {X : Type} (O : Set (Set X)) (hO : IsTopology O) :
    IsInteriorOp (intOf O) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro S x ⟨U, _, h2, h3⟩; exact h2 h3
  · intro S
    apply Set.Subset.antisymm
    · rintro x ⟨U, _, h2, h3⟩; exact h2 h3
    · intro x hx; exact ⟨intOf O S, intOf_open O hO S, fun y hy => hy, hx⟩
  · ext x; simp only [intOf, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨Set.univ, hO.1, fun y hy => hy, trivial⟩
  · intro S T
    ext x
    simp only [intOf, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨U, h1, h2, h3⟩
      exact ⟨⟨U, h1, fun y hy => (h2 hy).1, h3⟩, ⟨U, h1, fun y hy => (h2 hy).2, h3⟩⟩
    · rintro ⟨⟨U, h1, h2, h3⟩, ⟨V, k1, k2, k3⟩⟩
      exact ⟨U ∩ V, hO.2.1 U V h1 k1, fun y hy => ⟨h2 hy.1, k2 hy.2⟩, h3, k3⟩

lemma intOf_topOf {X : Type} (int : Set X → Set X) (hint : IsInteriorOp int) :
    intOf (topOf int) = int := by
  funext S
  ext x
  constructor
  · rintro ⟨U, h1, h2, h3⟩
    have hU : int U = U := h1
    exact int_mono int hint h2 (by rw [hU]; exact h3)
  · intro hx
    exact ⟨int S, hint.2.1 S, hint.1 S, hx⟩

lemma topOf_intOf {X : Type} (O : Set (Set X)) (hO : IsTopology O) :
    topOf (intOf O) = O := by
  ext U
  constructor
  · intro h
    have h' : intOf O U = U := h
    rw [← h']; exact intOf_open O hO U
  · intro h
    show intOf O U = U
    apply Set.Subset.antisymm ((intOf_isInt O hO).1 U)
    intro x hx; exact ⟨U, h, fun y hy => hy, hx⟩

lemma sier_isInt {X : Type} (x₀ : X) : IsInteriorOp (sierpinskiInt x₀) := by
  have defl : ∀ S : Set X, sierpinskiInt x₀ S ⊆ S := by
    rintro S x (h | ⟨rfl, h⟩)
    · exact h x
    · exact h
  refine ⟨defl, ?_, ?_, ?_⟩
  · intro S
    ext x
    simp only [sierpinskiInt, Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (fun y => defl S (h y))
      · rcases h2 with h2 | ⟨_, h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨h1, h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (fun y => Or.inl h)
      · exact Or.inr ⟨h1, Or.inr ⟨trivial, h2⟩⟩
  · ext x; simp [sierpinskiInt]
  · intro S T
    ext x
    simp only [sierpinskiInt, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact ⟨Or.inl (fun y => (h y).1), Or.inl (fun y => (h y).2)⟩
      · exact ⟨Or.inr ⟨h1, h2⟩, Or.inr ⟨h1, h3⟩⟩
    · rintro ⟨h | ⟨h1, h2⟩, k | ⟨k1, k2⟩⟩
      · exact Or.inl (fun y => ⟨h y, k y⟩)
      · exact Or.inr ⟨k1, h x₀, k2⟩
      · exact Or.inr ⟨h1, h2, k x₀⟩
      · exact Or.inr ⟨h1, h2, k2⟩

lemma sier_part {X : Type} (x₀ x₁ : X) (hne : x₀ ≠ x₁) :
      IsInteriorOp (sierpinskiInt x₀) ∧
      (∃ S T : Set X,
        sierpinskiInt x₀ (S ∪ T) ≠ sierpinskiInt x₀ S ∪ sierpinskiInt x₀ T) ∧
      (∀ A : Set X, ∃ S : Set X, sierpinskiInt x₀ S ≠ S ∩ A) := by
  refine ⟨sier_isInt x₀, ⟨{x₁}, {x₁}ᶜ, ?_⟩, ?_⟩
  · intro h
    have hx : x₁ ∈ sierpinskiInt x₀ ({x₁} ∪ {x₁}ᶜ) := by
      left; intro y; by_cases hy : y = x₁ <;> simp [hy]
    rw [h] at hx
    rcases hx with (h1 | ⟨h1, _⟩) | (h1 | ⟨h1, _⟩)
    · have := h1 x₀; simp at this; exact hne this
    · exact hne h1.symm
    · have := h1 x₁; simp at this
    · exact hne h1.symm
  · intro A
    by_cases hA : x₁ ∈ A
    · refine ⟨{x₁}, fun h => ?_⟩
      have hx : x₁ ∈ ({x₁} : Set X) ∩ A := ⟨Set.mem_singleton x₁, hA⟩
      rw [← h] at hx
      rcases hx with h1 | ⟨h1, _⟩
      · have := h1 x₀; simp at this; exact hne this
      · exact hne h1.symm
    · refine ⟨Set.univ, fun h => ?_⟩
      have hx : x₁ ∈ sierpinskiInt x₀ Set.univ := Or.inl (fun y => trivial)
      rw [h] at hx
      exact hA hx.2

section germ

variable {X : Type} (int : Set X → Set X) (hint : IsInteriorOp int)

def prodInv (F₁ F₂ : X → Type) (x : X) :
    GermCarrier int hint F₁ x → GermCarrier int hint F₂ x →
      GermCarrier int hint (fun y => F₁ y × F₂ y) x :=
  Quotient.lift₂
    (fun p q => Quotient.mk (germSetoid int hint (fun y => F₁ y × F₂ y) x)
      ⟨⟨p.1.1 ∩ q.1.1, by rw [hint.2.2.2, p.1.2.1, q.1.2.1], ⟨p.1.2.2, q.1.2.2⟩⟩,
        fun y hy => (p.2 y hy.1, q.2 y hy.2)⟩)
    (fun _ _ _ _ ⟨W₁, hW₁, hx₁, hW₁p, hW₁q, heq₁⟩ ⟨W₂, hW₂, hx₂, hW₂p, hW₂q, heq₂⟩ =>
      Quotient.sound ⟨W₁ ∩ W₂, by rw [hint.2.2.2, hW₁, hW₂], ⟨hx₁, hx₂⟩,
        fun _ hy => ⟨hW₁p hy.1, hW₂p hy.2⟩, fun _ hy => ⟨hW₁q hy.1, hW₂q hy.2⟩,
        fun y hy => Prod.ext (heq₁ y hy.1) (heq₂ y hy.2)⟩)

lemma germ_part :
      (∀ (F : X → Type) (x : X) (g : GermCarrier int hint F x),
        germCounit hint x (germComult hint x g) = g ∧
        germMap hint (germCounit hint) x (germComult hint x g) = g ∧
        germComult hint x (germComult hint x g) =
          germMap hint (germComult hint) x (germComult hint x g)) ∧
      (∀ x : X, Nonempty (GermCarrier int hint (fun _ => Unit) x ≃ Unit)) ∧
      (∀ (F₁ F₂ : X → Type) (x : X),
        Nonempty (GermCarrier int hint (fun y => F₁ y × F₂ y) x ≃
          GermCarrier int hint F₁ x × GermCarrier int hint F₂ x)) ∧
      (∀ S : Set X,
        {x : X | Nonempty (GermCarrier int hint (fun y => PLift (y ∈ S)) x)} = int S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F x g
    induction g using Quotient.inductionOn with
    | h p => exact ⟨rfl, rfl, rfl⟩
  · intro x
    refine ⟨⟨fun _ => (), fun _ => Quotient.mk (germSetoid int hint (fun _ => Unit) x)
        ⟨⟨Set.univ, hint.2.2.1, trivial⟩, fun _ _ => ()⟩, ?_, fun _ => rfl⟩⟩
    intro g
    induction g using Quotient.inductionOn with
    | h p =>
      exact Quotient.sound ⟨p.1.1, p.1.2.1, p.1.2.2, fun _ _ => trivial, fun _ h => h,
        fun _ _ => rfl⟩
  · intro F₁ F₂ x
    refine ⟨⟨fun g => (germMap hint (fun _ a => a.1) x g, germMap hint (fun _ a => a.2) x g),
      fun gg => prodInv int hint F₁ F₂ x gg.1 gg.2, ?_, ?_⟩⟩
    · intro g
      induction g using Quotient.inductionOn with
      | h p =>
        exact Quotient.sound ⟨p.1.1, p.1.2.1, p.1.2.2, fun _ h => ⟨h, h⟩, fun _ h => h,
          fun _ _ => rfl⟩
    · rintro ⟨g₁, g₂⟩
      induction g₁ using Quotient.inductionOn with
      | h p =>
      induction g₂ using Quotient.inductionOn with
      | h q =>
        refine Prod.ext ?_ ?_
        · exact Quotient.sound ⟨p.1.1 ∩ q.1.1, by rw [hint.2.2.2, p.1.2.1, q.1.2.1],
            ⟨p.1.2.2, q.1.2.2⟩, fun _ h => h, fun _ h => h.1, fun _ _ => rfl⟩
        · exact Quotient.sound ⟨p.1.1 ∩ q.1.1, by rw [hint.2.2.2, p.1.2.1, q.1.2.1],
            ⟨p.1.2.2, q.1.2.2⟩, fun _ h => h, fun _ h => h.2, fun _ _ => rfl⟩
  · intro S
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g⟩
      induction g using Quotient.inductionOn with
      | h p =>
        have hUS : p.1.1 ⊆ S := fun y hy => (p.2 y hy).down
        have hx : x ∈ int p.1.1 := by rw [p.1.2.1]; exact p.1.2.2
        exact int_mono int hint hUS hx
    · intro hx
      exact ⟨Quotient.mk _ ⟨⟨int S, hint.2.1 S, hx⟩, fun y hy => ⟨hint.1 S hy⟩⟩⟩

end germ

theorem solution' : type_of% @OMA.S_mo_186597.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    refine ⟨⟨⟨fun j => j.1 ∅, fun B => ⟨fun S => S ∪ B, union_lt B⟩, ?_, ?_⟩⟩, ?_⟩
    · rintro ⟨j, hj⟩
      apply Subtype.ext
      funext S
      exact (lt_form j hj S).symm
    · intro B; simp
    · intro j hj
      refine ⟨lt_form j hj, fun S T => ?_⟩
      rw [lt_form j hj, lt_form j hj S, lt_form j hj T]
      ext x; simp only [Set.mem_union]; tauto
  · intro X
    exact ⟨⟨fun i => ⟨topOf i.1, topOf_isTop i.1 i.2⟩, fun O => ⟨intOf O.1, intOf_isInt O.1 O.2⟩,
      fun i => Subtype.ext (intOf_topOf i.1 i.2), fun O => Subtype.ext (topOf_intOf O.1 O.2)⟩⟩
  · intro X x₀ x₁ hne
    exact sier_part x₀ x₁ hne
  · intro X int hint
    exact germ_part int hint

end OMA.X210w8D

theorem OMA.solution : type_of% @OMA.S_mo_186597.main := OMA.X210w8D.solution'
