import OMAStatements.S_arxiv_1805_04219
import Mathlib

universe u v
namespace OMA.S_arxiv_1805_04219
variable {L : Type v} {X : Type u} [Lattice L] [BoundedOrder L]
private def enc (d : Ultra L X) : EqFamily L X where
  rel a := ⟨fun x y => d.dist x y ≤ a, by
    constructor
    · intro x; rw [(d.zero_iff x x).2 rfl]; exact bot_le
    · intro x y h; rw [d.symm]; exact h
    · intro x y z h k; exact (d.triangle x y z).trans (sup_le h k)⟩
  meet_rel a b := Setoid.ext fun _ _ => le_inf_iff
  bot_rel := Setoid.ext fun x y => le_bot_iff.trans (d.zero_iff x y)
  top_rel := Setoid.ext fun _ _ => iff_true_intro le_top

variable [Finite L]
private theorem repr' (q : EqFamily L X) (x y : X) : ∃ m : L, ∀ a, m ≤ a ↔ q.rel a x y := by
  classical
  letI := Fintype.ofFinite L
  let s := Finset.univ.filter (fun a => q.rel a x y)
  have mem (a : L) : a ∈ s ↔ q.rel a x y := by simp [s]
  have top : q.rel ⊤ x y := by rw [q.top_rel]; trivial
  have ne : s.Nonempty := ⟨⊤, (mem _).2 top⟩
  let m := s.inf' ne id
  have hm : q.rel m x y := by
    apply Finset.inf'_induction ne id (p := fun a => q.rel a x y)
    · intro a ha b hb; rw [q.meet_rel]; exact ⟨ha, hb⟩
    · intro a ha; exact (mem a).1 ha
  refine ⟨m, fun a => ⟨fun h => ?_, fun h => Finset.inf'_le id ((mem a).2 h)⟩⟩
  have h' : q.rel (m ⊓ a) x y := by rwa [inf_eq_left.mpr h]
  rw [q.meet_rel] at h'
  exact h'.2

private noncomputable def val (q : EqFamily L X) (x y : X) := (repr' q x y).choose
private theorem spec (q : EqFamily L X) (x y : X) (a : L) : val q x y ≤ a ↔ q.rel a x y := (repr' q x y).choose_spec a
private theorem same {a b : L} (h : ∀ c, a ≤ c ↔ b ≤ c) : a = b := le_antisymm ((h b).2 le_rfl) ((h a).1 le_rfl)
private noncomputable def decod (q : EqFamily L X) : Ultra L X where
  dist := val q
  zero_iff x y := by rw [← le_bot_iff, spec, q.bot_rel]; rfl
  symm x y := same fun a => by rw [spec, spec]; exact ⟨(q.rel a).symm, (q.rel a).symm⟩
  triangle x y z := by
    apply (spec _ _ _ _).2
    exact (q.rel _).trans ((spec _ _ _ _).1 le_sup_left) ((spec _ _ _ _).1 le_sup_right)

private noncomputable def equiv' : Ultra L X ≃ EqFamily L X where
  toFun := enc
  invFun := decod
  left_inv d := by
    have h : (decod (enc d)).dist = d.dist := by
      funext x y; exact same fun a => spec (enc d) x y a
    generalize decod (enc d) = t at h ⊢
    cases t; cases d; cases h; rfl                           
  right_inv q := by
    have h : (enc (decod q)).rel = q.rel := by
      funext a; exact Setoid.ext fun x y => spec q x y a
    generalize enc (decod q) = t at h ⊢
    cases t; cases q; cases h; rfl
end OMA.S_arxiv_1805_04219
open OMA.S_arxiv_1805_04219

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main := by
  intro L _ _ _
  refine ⟨fun X => equiv', ?_, ?_⟩
  · intros; rfl
  · intro X Y d d' S f
    constructor
    · intro h
      constructor
      · intro x y hxy
        apply Subtype.ext
        apply (d.zero_iff _ _).1
        rw [← h]; exact (d'.zero_iff _ _).2 hxy
      · intro a x y
        change d.dist x y ≤ a ↔ d'.dist (f x) (f y) ≤ a
        rw [h]
    · rintro ⟨_, H⟩ x y
      exact (same fun a => H a x y).symm
