import OMAStatements.S_mo_432486
import Mathlib

namespace OMA.P432486
open OMA.S_mo_432486

def maxVar : Term → ℕ
  | .var i => i
  | .pow a b => max (maxVar a) (maxVar b)
  | .add a b => max (maxVar a) (maxVar b)
  | .mul a b => max (maxVar a) (maxVar b)
  | .neg a => maxVar a
  | .zero => 0
  | .one => 0

theorem eval_update {α : Type} (op : Operations α) (v : ℕ → α) (N : ℕ) (x : α) :
    ∀ s : Term, maxVar s < N → evaluate op (Function.update v N x) s = evaluate op v s
  | .var i, h => by
    simp only [evaluate]
    exact Function.update_of_ne (by simp only [maxVar] at h; omega) _ _
  | .pow a b, h => by
    simp only [maxVar] at h
    simp only [evaluate]
    rw [eval_update op v N x a (by omega), eval_update op v N x b (by omega)]
  | .add a b, h => by
    simp only [maxVar] at h
    simp only [evaluate]
    rw [eval_update op v N x a (by omega), eval_update op v N x b (by omega)]
  | .mul a b, h => by
    simp only [maxVar] at h
    simp only [evaluate]
    rw [eval_update op v N x a (by omega), eval_update op v N x b (by omega)]
  | .neg a, h => by
    simp only [maxVar] at h
    simp only [evaluate]
    rw [eval_update op v N x a (by omega)]
  | .zero, _ => rfl
  | .one, _ => rfl

def lv : Term → ℕ
  | .var i => i
  | .pow a _ => lv a
  | _ => 0

theorem ring_eval (α : Type) [CommRing α] (v : ℕ → α) :
    ∀ s : Term, ExpOnly s → evaluate (ringOperations α) v s = v (lv s)
  | .var i, _ => rfl
  | .pow a b, h => by
    cases h with
    | pow ha hb =>
      simp only [evaluate, lv]
      exact ring_eval α v a ha

theorem nat_ge (v : ℕ → ℕ) (hv : ∀ i, 1 ≤ v i) :
    ∀ s : Term, ExpOnly s → v (lv s) ≤ evaluate naturalOperations v s
  | .var i, _ => le_rfl
  | .pow a b, h => by
    cases h with
    | pow ha hb =>
      have h1 := nat_ge v hv a ha
      have h2 := nat_ge v hv b hb
      have hb1 : 1 ≤ evaluate naturalOperations v b := le_trans (hv _) h2
      simp only [evaluate, lv]
      show v (lv a) ≤ evaluate naturalOperations v a ^ evaluate naturalOperations v b
      exact le_trans h1 (Nat.le_self_pow (by omega) _)

theorem nat_one (v : ℕ → ℕ) :
    ∀ s : Term, ExpOnly s → v (lv s) = 1 → evaluate naturalOperations v s = 1
  | .var i, _, h => h
  | .pow a b, h, h1 => by
    cases h with
    | pow ha hb =>
      simp only [lv] at h1
      simp only [evaluate]
      show evaluate naturalOperations v a ^ evaluate naturalOperations v b = 1
      rw [nat_one v a ha h1, one_pow]

theorem ring_expModel (α : Type) [CommRing α] : ExpModel (ringOperations α) := by
  intro s t hs ht hst v
  rw [ring_eval α v s hs, ring_eval α v t ht]
  by_cases hl : lv s = lv t
  · rw [hl]
  · exfalso
    let w : ℕ → ℕ := fun i => if i = lv s then 2 else 1
    have hw : ∀ i, 1 ≤ w i := fun i => by simp only [w]; split_ifs <;> omega
    have h1 := nat_ge w hw s hs
    have h2 := nat_one w t ht (by simp only [w]; rw [if_neg (Ne.symm hl)])
    have h3 := hst w
    have h4 : w (lv s) = 2 := by simp [w]
    omega

end OMA.P432486

open OMA.S_mo_432486 in
theorem OMA.solution : type_of% @OMA.S_mo_432486.main := by
  refine ⟨{e | ∃ i, e.1 = Term.var i ∧ RingLaw (Term.var i) e.2}, ?_, ?_⟩
  · rintro e ⟨i, h1, _⟩
    rw [h1]
    exact ExpOnly.var i
  · intro s t _ _
    constructor
    · intro hst α op _ hE v
      set N := max (OMA.P432486.maxVar s) (OMA.P432486.maxVar t) + 1 with hN
      set p := evaluate op v s
      set q := evaluate op v t
      have hL1 := hE (Term.var N, Term.add s (Term.add (Term.var N) (Term.neg t)))
        ⟨N, rfl, fun β _ w => by
          show w N = evaluate (ringOperations β) w s + (w N + -evaluate (ringOperations β) w t)
          rw [hst β w]
          ring⟩ (Function.update v N q)
      simp only [evaluate] at hL1
      rw [Function.update_self, OMA.P432486.eval_update op v N q s (by omega),
        OMA.P432486.eval_update op v N q t (by omega)] at hL1
      have hL2 := hE (Term.var 0, Term.add (Term.var 0) (Term.add (Term.var 1) (Term.neg (Term.var 1))))
        ⟨0, rfl, fun β _ w => by
          show w 0 = w 0 + (w 1 + -w 1)
          ring⟩ (fun i => if i = 0 then p else q)
      simp only [evaluate, if_pos rfl, if_neg (by norm_num : (1:ℕ) ≠ 0)] at hL2
      exact hL2.trans hL1.symm
    · intro h α _
      exact h α (ringOperations α) (OMA.P432486.ring_expModel α)
        (fun e ⟨i, h1, h2⟩ => by rw [h1]; exact h2 α)
