import OMAReductions.R_Erdos640_erdos_640_R1_H1_R2

/-!
The threshold-three case of the path formulation in reduction #162818.
The classical odd-cycle argument and Steiner's path formulation are described
at https://www.erdosproblems.com/640. We extract the path directly by erasing
even loops from a walk.
-/

open SimpleGraph

namespace Erdos640PathThree

private lemma erase {V : Type*} {G : SimpleGraph V}
    (h : ∀ {a b : V} (q : G.Walk a b), q.IsPath → G.Adj b a → q.length % 2 ≠ 0)
    {u v : V} (w : G.Walk u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length % 2 = w.length % 2 := by
  classical
  induction w with
  | nil => exact ⟨.nil, Walk.IsPath.nil, rfl⟩
  | @cons a b c hab w ih =>
    obtain ⟨p, hp, hpar⟩ := ih
    by_cases ha : a ∈ p.support
    · have hodd := h (p.takeUntil a ha) (hp.takeUntil ha) hab
      have split := congrArg Walk.length (p.take_spec ha)
      rw [Walk.length_append] at split
      refine ⟨p.dropUntil a ha, hp.dropUntil ha, ?_⟩
      rw [Walk.length_cons]
      omega
    · exact ⟨p.cons hab, hp.cons ha, by simp only [Walk.length_cons]; omega⟩

private lemma evenPath {V : Type*} {G : SimpleGraph V} (hc : (3 : ℕ∞) ≤ G.chromaticNumber) :
    ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ G.Adj b a ∧ p.length % 2 = 0 := by
  by_contra! h
  have two : G.Colorable 2 := two_colorable_iff_forall_loop_even.mpr (by
    intro u w
    obtain ⟨p, hp, hpar⟩ := erase (fun q hq e => h _ _ q hq e) w
    have hz := (Walk.isPath_iff_nil.mp hp).length_eq_zero
    exact Nat.even_iff.mpr (by omega))
  have bad := hc.trans two.chromaticNumber_le
  norm_num at bad

private lemma induced_length {V : Type*} {G : SimpleGraph V} (S : Set V)
    {u v : V} (w : G.Walk u v) (hw : ∀ x ∈ w.support, x ∈ S) :
    (w.induce S hw).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp only [Walk.induce_cons, Walk.length_cons, ih]

end Erdos640PathThree

theorem OMA.solution : OMA.R_Erdos640_erdos_640_R1_H1_R2.H1 := by
  rintro _ rfl
  refine ⟨3, fun V _ G hG => ?_⟩
  obtain ⟨a, b, p, hp, hba, he⟩ := Erdos640PathThree.evenPath hG
  refine ⟨a, b, p, hp, ?_⟩
  let S : Set V := {x | x ∈ p.support}
  let q := p.induce S (fun _ hx => hx)
  have hlen : q.length = p.length := by
    exact Erdos640PathThree.induced_length S p _
  exact (q.concat (induce_adj.mpr hba)).three_le_chromaticNumber_of_odd_loop
    (by rw [Walk.length_concat, hlen, Nat.odd_iff]; omega)
