import OMAStatements.S_mo_89469
import Mathlib

namespace OMA_H_S
open OMA.S_mo_89469

lemma mid_symm (m : ℕ) : ∀ t : ℝ, middle m (1-t) ↔ middle m t := by
  induction m with
  | zero =>
    intro t
    simp only [middle]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  | succ m ih =>
    intro t
    simp only [middle]
    have h1 : middle m (3*(1-t)) ↔ middle m (3*t-2) := by
      rw [← ih (3*t-2)]; ring_nf
    have h2 : middle m (3*(1-t)-1) ↔ middle m (3*t-1) := by
      rw [← ih (3*t-1)]; ring_nf
    have h3 : middle m (3*(1-t)-2) ↔ middle m (3*t) := by
      rw [← ih (3*t)]; ring_nf
    rw [h1, h2, h3]; tauto

lemma mid_pos (m : ℕ) : ∀ t : ℝ, middle m t → 0 < t ∧ t < 1 := by
  induction m with
  | zero =>
    intro t h
    simp only [middle] at h
    constructor <;> linarith [h.1, h.2]
  | succ m ih =>
    intro t h
    simp only [middle] at h
    rcases h with h | h | h <;> have := ih _ h <;> constructor <;> linarith [this.1, this.2]

lemma flip_mid (s : ℕ → Bool) (x : ℕ → ℝ) (m i : ℕ) : middle m (carpetFlip s x i) ↔ middle m (x i) := by
  unfold carpetFlip
  split
  · exact mid_symm m _
  · rfl

lemma flip_mem (n : ℕ) (s : ℕ → Bool) (x : ℕ → ℝ) (hx : x ∈ carpet n) : carpetFlip s x ∈ carpet n := by
  refine ⟨fun i => ?_, fun m => ?_⟩
  · have := hx.1 i
    unfold carpetFlip
    split
    · exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · exact this
  · rintro ⟨t, ht, h⟩
    exact hx.2 m ⟨t, ht, fun i hi => (flip_mid s x m i).1 (h i hi)⟩

lemma flip_flip (s : ℕ → Bool) (x : ℕ → ℝ) : carpetFlip s (carpetFlip s x) = x := by
  funext i
  unfold carpetFlip
  split <;> ring

lemma flip_cont (s : ℕ → Bool) : Continuous (carpetFlip s) := by
  apply continuous_pi
  intro i
  unfold carpetFlip
  split
  · exact continuous_const.sub (continuous_apply i)
  · exact continuous_apply i

def fh (n : ℕ) (s : ℕ → Bool) : carpet n ≃ₜ carpet n where
  toFun z := ⟨carpetFlip s z.val, flip_mem n s _ z.2⟩
  invFun z := ⟨carpetFlip s z.val, flip_mem n s _ z.2⟩
  left_inv z := Subtype.ext (flip_flip s _)
  right_inv z := Subtype.ext (flip_flip s _)
  continuous_toFun := Continuous.subtype_mk ((flip_cont s).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk ((flip_cont s).comp continuous_subtype_val) _

lemma key (n : ℕ) (x y : carpet n) (h : ∀ i, |2*x.val i-1| = |2*y.val i-1|) :
    ∃ (s : ℕ → Bool) (h : carpet n ≃ₜ carpet n),
        (∀ z, (h z).val = carpetFlip s z.val) ∧ h x = y := by
  classical
  refine ⟨fun i => decide (y.val i ≠ x.val i), fh n _, fun z => rfl, ?_⟩
  apply Subtype.ext
  funext i
  change carpetFlip (fun i => decide (y.val i ≠ x.val i)) x.val i = y.val i
  unfold carpetFlip
  by_cases e : y.val i = x.val i
  · simp [e]
  · simp only [ne_eq, e, not_false_eq_true, decide_true, if_true]
    rcases abs_eq_abs.1 (h i) with h' | h'
    · exact absurd (by linarith) e
    · linarith

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_89469.main := by
  intro n hn
  constructor
  · intro x y
    constructor
    · exact OMA_H_S.key n x y
    · rintro ⟨s, h, hh, hxy⟩ i
      rw [← hxy, hh]
      unfold OMA.S_mo_89469.carpetFlip
      split
      · rw [← abs_neg]; ring_nf
      · rfl
  · intro x y hx hy
    have mem : ∀ z : ℕ → ℝ, (∀ i, z i = 0 ∨ z i = 1) → z ∈ OMA.S_mo_89469.carpet n := by
      intro z hz
      refine ⟨fun i => ?_, fun m => ?_⟩
      · rcases hz i with h | h <;> rw [h] <;> simp
      · rintro ⟨t, ht, h⟩
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (show 0 < t.card by omega)
        have := OMA_H_S.mid_pos m _ (h i hi)
        rcases hz i with e | e <;> rw [e] at this <;> linarith [this.1, this.2]
    obtain ⟨s, h, _, hab⟩ := OMA_H_S.key n ⟨x, mem x hx⟩ ⟨y, mem y hy⟩ (fun i => by
      show |2*x i-1| = |2*y i-1|
      rcases hx i with a | a <;> rcases hy i with b | b <;> rw [a, b] <;> norm_num)
    exact ⟨_, _, h, rfl, rfl, hab⟩
