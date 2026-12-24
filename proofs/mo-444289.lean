import OMAStatements.S_mo_444289
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_444289.Pf
open OMA.S_mo_444289

lemma push_zero {B : Type} (x : B) : push x (0 : Chains B) = 0 := by
  simp [push]

lemma push_single {B : Type} (x : B) (w : List B) (c : ℚ) :
    push x (Finsupp.single w c) = Finsupp.single (x :: w) c := by
  simp [push]

lemma bd_single {B : Type} (m : MulTable B) (w : List B) (c : ℚ) :
    bd m (Finsupp.single w c) = c • bdWord m w := by
  simp [bd]

lemma bd_zero' {B : Type} (m : MulTable B) : bd m 0 = 0 := by
  simp [bd]

lemma part1a : Koszul (gr cubic (fun _ => 1)) (fun _ => 1) := by
  intro n j hnj v hv _
  have hv0 : v = 0 := by
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨h1, h2⟩ := hv w hw
    apply hnj
    rw [← h1, ← h2]
    simp
  refine ⟨0, ?_, ?_⟩
  · intro w hw; simp at hw
  · rw [bd_zero', hv0]

lemma part3 : ∀ (B : Type) (m : MulTable B) (d : B → ℕ),
    (∀ x y z, m x y = some z → d z = d x + d y) →
    Koszul (gr m d) d → Koszul m d := by
  intro B m d hm hk
  have : gr m d = m := by
    funext x y
    unfold gr
    cases h : m x y with
    | none => rfl
    | some z => simp [hm x y z h]
  rwa [this] at hk

lemma words3 (w : List Bool) (h1 : w.length = 3) (h2 : (w.map degree).sum = 3) :
    w = [false, false, false] := by
  match w with
  | [a, b, c] => cases a <;> cases b <;> cases c <;> simp_all [degree]

lemma part1b : ¬ Koszul cubic degree := by
  intro h
  have hv : pureDeg degree 2 3 (Finsupp.single [false, true] (1 : ℚ)) := by
    intro w hw
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hw
    split_ifs at hw with hh
    · subst hh; simp [degree]
    · exact absurd rfl hw
  have hb : bd cubic (Finsupp.single [false, true] (1 : ℚ)) = 0 := by
    rw [bd_single]; simp [bdWord, cubic, push_zero]
  obtain ⟨u, hu, hbu⟩ := h 2 3 (by decide) _ hv hb
  have hu' : u = Finsupp.single [false, false, false] (u [false, false, false]) := by
    ext w
    by_cases hw : w = [false, false, false]
    · subst hw; simp
    · rw [Finsupp.single_apply, if_neg (Ne.symm hw)]
      by_contra hne
      have := hu w (Finsupp.mem_support_iff.mpr hne)
      exact hw (words3 w this.1 this.2)
  rw [hu', bd_single] at hbu
  simp only [bdWord, cubic, push_zero, push_single, sub_zero] at hbu
  have e1 := congrArg (fun f => f [true, false]) hbu
  have e2 := congrArg (fun f => f [false, true]) hbu
  simp at e1 e2
  simp [e1] at e2

end OMA.S_mo_444289.Pf

theorem OMA.solution : type_of% @OMA.S_mo_444289.main :=
  ⟨⟨OMA.S_mo_444289.Pf.part1a, OMA.S_mo_444289.Pf.part1b⟩, OMA.S_mo_444289.Pf.part3⟩
