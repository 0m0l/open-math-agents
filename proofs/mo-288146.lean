import OMAStatements.S_mo_288146
import Mathlib.Data.Int.Init
import Mathlib.Tactic.Tauto

open OMA.S_mo_288146

namespace CurveProof

theorem upper (d : Nat) (C : ConstructibleVerdierCtx d) (M : C.Obj)
    (h : SatisfiesSupport C M) (i : Int) (hi : 0 < i) : C.suppDim M i = none := by
  specialize h i
  cases e : C.suppDim M i with
  | none => rfl
  | some s =>
    rw [e] at h
    change (s : Int) ≤ -i at h
    omega

theorem lower (d : Nat) (C : ConstructibleVerdierCtx d) (M : C.Obj)
    (h : SatisfiesSupport C (C.dual M)) (i : Int) (hi : i < -(d : Int)) :
    C.suppDim M i = none := by
  have aux (n : Nat) (N : C.Obj) (hs : SatisfiesSupport C N)
      (hb : ∀ j : Int, j < 1 - (n : Int) → C.suppDim N j = none) :
      C.suppDim (C.dual N) i = none := by
    induction n generalizing N with
    | zero =>
      apply C.dual_zero_sheaf
      intro j
      by_cases hp : 0 < j
      · exact upper d C N hs j hp
      · exact hb j (by omega)
    | succ n ih =>
      let a := 1 -((n + 1 : Nat) : Int)
      apply C.trunc_dual_exact_mid N a i hb
      · apply ih
        · intro j
          rw [C.suppDim_truncGt]
          split
          · exact hs j
          · trivial
        · intro j hj
          rw [C.suppDim_truncGt, if_neg (by dsimp [a]; omega)]
      · rw [C.suppDim_dual_shift]
        have hc (j : Int) (hj : j ≠ 0) : C.suppDim (C.cohAt N a) j = none := by
          rw [C.suppDim_cohAt, if_neg hj]
        cases e : C.suppDim N a with
        | none =>
          apply C.dual_zero_sheaf
          intro j
          simp [C.suppDim_cohAt, e]
        | some s =>
          have hd := C.suppDim_le_dim N a s e
          specialize hs a
          rw [e] at hs
          change (s : Int) ≤ -a at hs
          apply C.dual_sheaf_vanish_low _ s hc
          · simp [C.suppDim_cohAt, e]
          · omega
  obtain ⟨a, b, hb⟩ := C.bounded (C.dual M)
  rw [← C.suppDim_dual_dual]
  exact aux (1 - a).toNat _ h fun j hj => hb j (.inl (by omega))

theorem curve (C : ConstructibleVerdierCtx 1) (M : C.Obj) (h : IsPerverse C M) :
    (∀ i : Int, i ≠ -1 → i ≠ 0 → C.suppDim M i = none) ∧
    suppDimLe (C.suppDim M 0) 0 ∧
    C.suppDim (C.dual (C.cohAt M (-1))) 0 = none ∧
    ¬ HasPointSupportedSubsheaf C (C.cohAt M (-1)) := by
  have lo := lower 1 C M h.2
  have up := upper 1 C M h.1
  have ht (j : Int) (hj : j ≠ 0) : C.suppDim (C.truncGt M (-1)) j = none := by
    rw [C.suppDim_truncGt]
    split
    · exact up j (by omega)
    · rfl
  have hz := C.trunc_dual_exact_right M (-1) 1 (fun j hj => lo j (by omega))
    (upper 1 C _ h.2 1 (by decide)) (C.dual_sheaf_vanish_pos _ ht _ (by decide))
  rw [C.suppDim_dual_shift, show (1 : Int) - - -1 = 0 by decide] at hz
  refine ⟨?_, by simpa using h.1 0, hz, ?_⟩
  · intro j hj hj'
    by_cases hp : 0 < j
    · exact up j hp
    · exact lo j (by omega)
  · rintro ⟨S, Q, he, hs⟩
    obtain ⟨hS, _, hQ⟩ := C.ses_concentrated _ _ _ he
    exact C.dual_point_sheaf_nonzero S hS hs
      (C.ses_dual_exact _ _ _ he hz (C.dual_sheaf_vanish_pos Q hQ 1 (by decide)))

structure Atom where
  j : Int
  s : Nat
  bound : s ≤ 1
  live : Prop

open Classical in
noncomputable def sd (x : Atom) (i : Int) : Option Nat :=
  if x.live ∧ i = x.j then some x.s else none

def dual (x : Atom) : Atom := { x with j := -x.j - 2 * x.s }

theorem concentrated (x : Atom) (h : ∀ i : Int, i ≠ 0 → sd x i = none)
    (hl : x.live) : x.j = 0 := by
  apply Classical.byContradiction
  intro hn
  simpa [sd, hl] using h x.j hn

theorem congr_sd (x y : Atom) (i k : Int) (hs : x.s = y.s)
    (hl : x.live ↔ y.live) (hj : i = x.j ↔ k = y.j) : sd x i = sd y k := by
  unfold sd
  split <;> split <;> first | rfl | exact congrArg some hs | tauto

noncomputable def ctx : ConstructibleVerdierCtx 1 where
  Obj := Atom
  suppDim := sd
  suppDim_le_dim := by
    intro x i s h
    unfold sd at h
    split at h
    · cases h
      exact x.bound
    · contradiction
  bounded := by
    intro x
    exact ⟨x.j, x.j, fun i hi => by simp [sd, show i ≠ x.j by omega]⟩
  dual := dual
  shift := fun x m => { x with j := x.j - m }
  suppDim_shift := by
    intro x m i
    apply congr_sd
    · rfl
    · rfl
    dsimp
    omega
  suppDim_dual_dual := by
    intro x i
    apply congr_sd
    · rfl
    · rfl
    dsimp [dual]
    omega
  suppDim_dual_shift := by
    intro x m i
    apply congr_sd
    · rfl
    · rfl
    dsimp [dual]
    omega
  cohAt := fun x a => { x with j := 0, live := x.live ∧ a = x.j }
  suppDim_cohAt := by
    intro x a i
    by_cases h : i = 0
    · subst i
      simp [sd]
      all_goals split <;> split <;> first | rfl | tauto
    · simp [sd, h]
  truncGt := fun x a => { x with live := x.live ∧ a < x.j }
  suppDim_truncGt := by
    intro x a i
    by_cases h : i = x.j
    · subst i
      by_cases ha : a < x.j <;> simp [sd, ha]
      all_goals split <;> split <;> first | rfl | tauto
    · simp [sd, h]
  dual_sheaf_vanish_pos := by
    intro x h p hp
    by_cases hl : x.live
    · have hj := concentrated x h hl
      simp [sd, dual, show p ≠ -x.j - 2 * x.s by omega]
    · simp [sd, dual, hl]
  dual_sheaf_vanish_low := by
    intro x s _ he p hp
    unfold sd at he
    split at he
    · next h =>
        cases he
        simp [sd, dual, show p ≠ -x.j - 2 * x.s by omega]
    · contradiction
  dual_zero_sheaf := by
    intro x h p
    have hl : ¬ x.live := fun hl => by simpa [sd, hl] using h x.j
    simp [sd, dual, hl]
  dual_point_sheaf_nonzero := by
    intro x _ he
    unfold sd at he
    split at he
    · next h =>
        have hs := Option.some.inj he
        simp [sd, dual, h.1, ← h.2, hs]
    · contradiction
  trunc_dual_exact_mid := by
    intro x a i hb ht hc
    unfold sd
    split
    · next h =>
        change x.live ∧ i = -x.j - 2 * x.s at h
        rcases (show x.j < a ∨ x.j = a ∨ a < x.j by omega) with hl | he | hg
        · simpa [sd, h.1] using hb x.j hl
        · simp [sd, dual, h.1, h.2, he] at hc
        · simp [sd, dual, h.1, h.2, hg] at ht
    · rfl
  trunc_dual_exact_right := by
    intro x a i _ hm _
    by_cases he : a = x.j
    · subst a
      refine Eq.trans (congr_sd _ (dual x) _ i ?_ ?_ ?_) hm
      · rfl
      · change (x.live ∧ x.j = x.j) ↔ x.live
        simp
      · dsimp [dual]
        omega
    · simp [sd, dual, he]
  IsShortExactSheaf := fun S F Q => S = F ∧ F.j = 0 ∧ ¬ Q.live
  ses_concentrated := by
    rintro S F Q ⟨rfl, hj, hq⟩
    exact ⟨fun i hi => by simp [sd, hj, hi], fun i hi => by simp [sd, hj, hi],
      fun i _ => by simp [sd, hq]⟩
  ses_dual_exact := by
    rintro S F Q ⟨rfl, _, _⟩ hf _
    exact hf

theorem support (x : Atom) (h : (x.s : Int) ≤ -x.j) :
    SatisfiesSupport ctx x := by
  intro i
  change suppDimLe (sd x i) (-i)
  unfold sd
  split
  · next hi =>
      change (x.s : Int) ≤ -i
      exact hi.2.symm ▸ h
  · trivial

end CurveProof

open CurveProof

theorem OMA.solution : type_of% @OMA.S_mo_288146.main := by
  refine ⟨upper, lower, curve, ?_⟩
  let L : Atom := ⟨-1, 1, by decide, True⟩
  let P : Atom := ⟨0, 0, by decide, True⟩
  let B : Atom := ⟨-1, 0, by decide, True⟩
  refine ⟨ctx, L, P, B, ⟨support L (by decide), support (dual L) (by decide)⟩,
    ?_, ?_, ⟨support P (by decide), support (dual P) (by decide)⟩,
    ?_, ?_, support B (by decide), ?_, ?_, ?_⟩
  · simp [ctx, sd, L]
  · simp [ctx, sd, L]
  · simp [ctx, sd, P]
  · simp [ctx, sd, P]
  · intro i hi _
    change sd B i = none
    simp [sd, B, hi]
  · refine ⟨ctx.cohAt B (-1), ({ P with live := False } : Atom), ⟨rfl, rfl, id⟩, ?_⟩
    simp [ctx, sd, B]
  · intro h
    have hz := upper 1 ctx _ h.2 1 (by decide)
    change sd (dual B) 1 = none at hz
    simp [sd, dual, B] at hz
