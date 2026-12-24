import OMAStatements.S_mo_188777
import Mathlib.Tactic

open OMA.S_mo_188777

namespace OMA.P_mo_188777

lemma pow_mem {A : Type} (R : RingData A) (I : A → Prop)
    (hi : IsIdeal R I) {d : Nat} {a : A}
    (h : InIdealPow R I d a) : d ≠ 0 → I a := by
  induction h with
  | zero_deg a => simp
  | zero_elem d => intro _; exact hi.1
  | add_elem hx hy ihx ihy =>
    intro hd
    exact hi.2.1 _ _ (ihx hd) (ihy hd)
  | mul_step ha hb ih =>
    intro _
    exact hi.2.2 _ _ ha

lemma pow_action {G A : Type} (Gr : GroupData G) (R : RingData A)
    (act : G → A → A) (I : A → Prop)
    (hr : IsRingAction Gr R act)
    (hinv : ∀ g a, I a → I (act g a))
    (g : G) {d : Nat} {a : A} (h : InIdealPow R I d a) :
    InIdealPow R I d (act g a) := by
  induction h with
  | zero_deg a => exact InIdealPow.zero_deg _
  | zero_elem d =>
    rw [hr.2.2.1]
    exact InIdealPow.zero_elem _
  | add_elem hx hy ihx ihy =>
    rw [hr.2.2.2.2.1]
    exact InIdealPow.add_elem ihx ihy
  | mul_step ha hb ih =>
    rw [hr.2.2.2.2.2]
    exact InIdealPow.mul_step (hinv _ _ ha) ih

lemma pow_unique {G A : Type} (Gr : GroupData G) (R : RingData A)
    (act : G → A → A) (I : A → Prop) (hr : IsRingAction Gr R act)
    (act' : Nat → G → A → A)
    (h0 : ∀ g a, act' 0 g a = act g a)
    (hz : ∀ d g, act' d g R.zero = R.zero)
    (ha : ∀ d g x y, act' d g (R.add x y) = R.add (act' d g x) (act' d g y))
    (hm : ∀ d g a b, I a → InIdealPow R I d b →
      act' (d + 1) g (R.mul a b) = R.mul (act g a) (act' d g b))
    (g : G) {d : Nat} {a : A} (h : InIdealPow R I d a) :
    act' d g a = act g a := by
  induction h with
  | zero_deg a => exact h0 _ _
  | zero_elem d => rw [hz, hr.2.2.1]
  | add_elem hx hy ihx ihy => rw [ha, ihx, ihy, hr.2.2.2.2.1]
  | mul_step hi hp ih => rw [hm _ _ _ _ hi hp, ih, hr.2.2.2.2.2]

lemma pe_preserved (M : Mat2) (p q : Int × Int)
    (h : projEquiv p q) : projEquiv (actVec M p) (actVec M q) := by
  unfold projEquiv actVec at *
  dsimp at *
  linear_combination (M.a * M.d - M.b * M.c) * h

lemma vec_nonzero (M : Mat2) (hM : IsGL2 M) (p : Int × Int)
    (hp : p ≠ (0, 0)) : actVec M p ≠ (0, 0) := by
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change M.a * p.1 + M.b * p.2 = 0 at hx
  change M.c * p.1 + M.d * p.2 = 0 at hy
  have h1 : matDet M * p.1 = 0 := by
    unfold matDet
    linear_combination M.d * hx - M.b * hy
  have h2 : matDet M * p.2 = 0 := by
    unfold matDet
    linear_combination M.a * hy - M.c * hx
  have hd : matDet M ≠ 0 := by
    rcases hM with hM | hM <;> rw [hM] <;> decide
  exact hp (Prod.ext ((mul_eq_zero.mp h1).resolve_left hd)
    ((mul_eq_zero.mp h2).resolve_left hd))

end OMA.P_mo_188777

open OMA.P_mo_188777

theorem OMA.solution : type_of% @OMA.S_mo_188777.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro G A Gr R act I hr hi hinv
    refine ⟨?_, ?_, ?_⟩
    · intro d a h
      exact pow_mem R I hi h (Nat.succ_ne_zero d)
    · intro d g a h
      exact pow_action Gr R act I hr hinv g h
    · intro act' h0 hz ha hm d g a h
      exact pow_unique Gr R act I hr act' h0 hz ha hm g h
  · intro G X X' Y actX actX' actY pi U f hpi hU hf
    constructor
    · intro g x' hx
      rw [hpi]
      exact hU _ _ hx
    · intro g x' hx
      rw [hpi]
      exact hf _ _ hx
  · refine ⟨?_, pe_preserved, ?_, ?_, ?_, ?_, ?_⟩
    · intro M hM pt hpt
      exact ⟨vec_nonzero M hM pt.2 hpt.1, pe_preserved M pt.1 pt.2 hpt.2⟩
    · rintro ⟨⟨x,y⟩,⟨u,v⟩⟩
      simp [actBl0, actVec, matId]
    · rintro M N ⟨⟨x,y⟩,⟨u,v⟩⟩
      simp only [actBl0, actVec, matMul, Prod.mk.injEq]
      constructor <;> constructor <;> ring
    · intros; rfl
    · intro pt hp hn
      unfold projEquiv projBl0 piBl0
      have he := hp.2
      linear_combination -he
    · intros; rfl
  · norm_num [IsGL2, matDet, rotMat, InBl0, piBl0, actBl0, actVec, projEquiv]
