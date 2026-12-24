import OMAStatements.S_mo_309238

open OMA.S_mo_309238 Quantale

namespace OMA.S_mo_309238

variable {V W X : Type} [Monoid V] [CompleteLattice V] [IsQuantale V]
  [Monoid W] [CompleteLattice W] [IsQuantale W]

private theorem eval (F G : X → V) (x : X) : F x * hom F G ≤ G x :=
  rightMulResiduation_le_iff_mul_le.mp (iInf_le (fun y => F y ⇨ᵣ G y) x)

private theorem families : Enriched (hom (X := X) (V := V)) := by
  constructor
  · intro F
    exact le_iInf fun x => rightMulResiduation_le_iff_mul_le.mpr (by simp)
  · intro F G H
    apply le_iInf
    intro x
    apply rightMulResiduation_le_iff_mul_le.mpr
    rw [← mul_assoc]
    exact (mul_le_mul_left (eval F G x) _).trans (eval G H x)

private theorem yoneda {d : X → X → V} (hd : Enriched d) (F : X → V) :
    Presheaf d F ↔ ∀ y, hom (fun x => d x y) F = F y := by
  constructor
  · intro h y
    apply le_antisymm
    · have e := mul_le_mul_left (hd.1 y) (hom (fun x => d x y) F)
      rw [one_mul] at e
      exact e.trans (eval (fun x => d x y) F y)
    · exact le_iInf fun x => rightMulResiduation_le_iff_mul_le.mpr (h x y)
  · intro h x y
    have e := eval (fun x => d x y) F x
    rw [h y] at e
    exact e

omit [IsQuantale V] [IsQuantale W] in
private theorem changeBase {u : V → W} (hu : Monotone u) (hl : Lax u)
    {d : X → X → V} (hd : Enriched d) : Enriched (fun x y => u (d x y)) :=
  ⟨fun x => hl.1.trans (hu (hd.1 x)),
    fun x y z => (hl.2 _ _).trans (hu (hd.2 x y z))⟩

end OMA.S_mo_309238

theorem OMA.solution : type_of% @OMA.S_mo_309238.main := by
  intro V W _ _ _ _ _ _ u hu
  refine ⟨?_, ⟨fun hl _ _ hd => changeBase hu hl hd, ?_⟩, ?_⟩
  · intro X d hd
    exact ⟨families, yoneda hd, fun y z =>
      (yoneda hd (fun x => d x z)).mp (fun x t => hd.2 x t z) y⟩
  · intro h
    -- Test change of base on the self-enrichment, with objects 1, a, a*b.
    let d : V → V → V := fun x y => x ⇨ᵣ y
    have hd : Enriched d := by
      constructor
      · intro x
        exact rightMulResiduation_le_iff_mul_le.mpr (by simp)
      · intro x y z
        apply rightMulResiduation_le_iff_mul_le.mpr
        rw [← mul_assoc]
        exact (mul_le_mul_left
          (show x * d x y ≤ y from rightMulResiduation_le_iff_mul_le.mp le_rfl) _).trans
          (show y * d y z ≤ z from rightMulResiduation_le_iff_mul_le.mp le_rfl)
    have unit (x : V) : d 1 x = x := by
      apply le_antisymm
      · have hh : 1 * d 1 x ≤ x := rightMulResiduation_le_iff_mul_le.mp le_rfl
        simpa only [one_mul] using hh
      · exact rightMulResiduation_le_iff_mul_le.mpr (by simp)
    have he := h d hd
    constructor
    · simpa only [unit] using he.1 1
    · intro a b
      have hh := he.2 1 a (a * b)
      simp only [unit] at hh
      exact (mul_le_mul_right (hu (show b ≤ d a (a * b) from
        rightMulResiduation_le_iff_mul_le.mpr le_rfl)) _).trans hh
  · intro hl X d F hd hf
    have hg : Presheaf (fun x y => u (d x y)) (u ∘ F) :=
      fun x y => (hl.2 _ _).trans (hu (hf x y))
    refine ⟨hg, fun y => ?_⟩
    rw [(yoneda hd F).mp hf y]
    exact (yoneda (changeBase hu hl hd) _).mp hg y
