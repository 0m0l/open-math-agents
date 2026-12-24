import OMAStatements.S_mo_334446
import Mathlib

/-!
The forward direction restricts the global solution. Backward: in the compact product space of
maps unitInterval → unitInterval, the maps with g 0 = 0 and g 1 = 1 form a compact set, and each
constraint g x ≤ g y (for x ≤ y) or f₂ (g x) = f₁ x is closed. Any finitely many constraints only
involve a finite set S of points, so the hypothesis for S meets them all; by the finite
intersection property some g satisfies every constraint.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334446.main := by
  intro f₁ f₂ hf₂
  constructor
  · rintro ⟨g, h0, h1, hm, he⟩ S
    exact ⟨g, h0, h1, hm.monotoneOn _, fun x _ => he x⟩
  · intro H
    classical
    let t : ({p : unitInterval × unitInterval // p.1 ≤ p.2} ⊕ unitInterval) →
        Set (unitInterval → unitInterval) :=
      Sum.elim (fun p => {g | g p.1.1 ≤ g p.1.2}) (fun x => {g | f₂ (g x) = f₁ x})
    have htc : ∀ i, IsClosed (t i) := by
      rintro (p | x)
      · show IsClosed {g : unitInterval → unitInterval | g p.1.1 ≤ g p.1.2}
        exact isClosed_le (continuous_apply _) (continuous_apply _)
      · show IsClosed {g : unitInterval → unitInterval | f₂ (g x) = f₁ x}
        exact isClosed_eq (hf₂.comp (continuous_apply x)) continuous_const
    have c0 : IsClosed {g : unitInterval → unitInterval | g 0 = 0} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have c1 : IsClosed {g : unitInterval → unitInterval | g 1 = 1} :=
      isClosed_eq (continuous_apply 1) continuous_const
    have hs : IsCompact ({g : unitInterval → unitInterval | g 0 = 0} ∩ {g | g 1 = 1}) :=
      (c0.inter c1).isCompact
    have hst : ∀ u : Finset ({p : unitInterval × unitInterval // p.1 ≤ p.2} ⊕ unitInterval),
        ({g : unitInterval → unitInterval | g 0 = 0} ∩ {g | g 1 = 1} ∩
          ⋂ i ∈ u, t i).Nonempty := by
      intro u
      obtain ⟨g, h0, h1, hm, he⟩ :=
        H (u.biUnion (Sum.elim (fun p => {p.1.1, p.1.2}) (fun x => {x})))
      refine ⟨g, ⟨h0, h1⟩, ?_⟩
      rw [Set.mem_iInter₂]
      rintro (p | x) hi
      · exact hm (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨_, hi, by simp⟩))
          (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨_, hi, by simp⟩)) p.2
      · exact he x (Finset.mem_biUnion.2 ⟨_, hi, by simp⟩)
    obtain ⟨g, ⟨h0, h1⟩, hg⟩ := hs.inter_iInter_nonempty t htc hst
    rw [Set.mem_iInter] at hg
    exact ⟨g, h0, h1, fun x y hxy => hg (Sum.inl ⟨(x, y), hxy⟩), fun x => hg (Sum.inr x)⟩
