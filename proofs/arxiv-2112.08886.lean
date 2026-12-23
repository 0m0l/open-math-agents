import OMAStatements.S_arxiv_2112_08886
import Mathlib

open OMA.S_arxiv_2112_08886

private lemma rightEnv {X Y : Type} (Φ : X → Y → ℝ) (g : Y → EReal) : leftConvex Φ (rightConj Φ g) := by
  let S : Set (Y × ℝ) := {p | g p.1 ≤ (p.2 : EReal)}
  refine ⟨S, ?_⟩
  funext x
  apply le_antisymm
  · apply iSup_le
    intro y
    have h (r : ℝ) (hr : g y ≤ (r : EReal)) : ((Φ x y - r : ℝ) : EReal) ≤ envelope Φ S x := le_iSup (fun p : S => ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ⟨(y,r),hr⟩
    generalize he : g y = v at *
    induction v using EReal.rec with
    | bot =>
      simp only [EReal.sub_bot (EReal.coe_ne_bot _)]
      by_contra! hh
      obtain ⟨r, hr, -⟩ := EReal.exists_between_coe_real hh
      have := h (Φ x y - r) bot_le
      simp at this
      exact hr.not_ge this
    | coe r => simpa [← EReal.coe_sub] using h r le_rfl
    | top => simp
  · apply iSup_le
    intro p
    apply le_trans _ (le_iSup (fun y => (Φ x y : EReal) - g y) p.val.1)
    rw [EReal.coe_sub]
    exact EReal.sub_le_sub le_rfl p.property

private lemma zzFlip (a : ℝ) (b c : EReal) : (a : EReal) - b ≤ c ↔ (a : EReal) - c ≤ b := by
  induction b using EReal.rec <;> induction c using EReal.rec
  all_goals simp [← EReal.coe_sub, EReal.coe_ne_bot, EReal.coe_ne_top]
  all_goals constructor <;> intro h <;> norm_cast at h ⊢ <;> linarith

private lemma zzBelow {X Y : Type} (Φ : X → Y → ℝ) (f : X → EReal) (x : X) : rightConj Φ (leftConj Φ f) x ≤ f x := by
  apply iSup_le
  intro y
  apply (zzFlip _ _ _).mpr
  exact le_iSup (fun z => (Φ z y : EReal) - f z) x

private lemma zzFixed {X Y : Type} (Φ : X → Y → ℝ) (S : Set (Y × ℝ)) : rightConj Φ (leftConj Φ (envelope Φ S)) = envelope Φ S := by
  funext x
  apply le_antisymm (zzBelow _ _ _)
  apply iSup_le
  intro p
  apply le_trans _ (le_iSup (fun y => (Φ x y : EReal) - leftConj Φ (envelope Φ S) y) p.val.1)
  rw [EReal.coe_sub]
  have hp : leftConj Φ (envelope Φ S) p.val.1 ≤ (p.val.2 : EReal) := by
    apply iSup_le
    intro z
    apply (zzFlip _ _ _).mpr
    rw [← EReal.coe_sub]
    exact le_iSup (fun q : S => ((Φ z q.val.1 - q.val.2 : ℝ) : EReal)) p
  exact EReal.sub_le_sub le_rfl hp

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_08886.main := by
  intro X Y _ _ Φ f
  constructor
  · constructor
    · rintro ⟨S, rfl⟩
      exact zzFixed Φ S
    · intro h
      rw [← h]
      simp [rightEnv]
  · constructor
    · intro h
      exact ⟨_, h.symm⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨S, h⟩ := rightEnv Φ g
      rw [h]
      exact zzFixed _ _
