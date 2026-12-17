import OMAStatements.S_mo_404857
import Mathlib

open OMA.S_mo_404857

namespace OMA.P_mo_404857

theorem lex_irrefl {n : Nat} (a : Monom n) : ¬ lexLt a a := by
  rintro ⟨i, hi, _⟩
  exact lt_irrefl _ hi

theorem lex_trans {n : Nat} (a b c : Monom n) : lexLt a b → lexLt b c → lexLt a c := by
  rintro ⟨i, hi, hi'⟩ ⟨j, hj, hj'⟩
  rcases lt_trichotomy i.val j.val with h | h | h
  · refine ⟨i, ?_, ?_⟩
    · have := hj' i h
      omega
    · intro l hl
      rw [hi' l hl, hj' l (by omega)]
  · have : i = j := Fin.ext h
    subst this
    exact ⟨i, by omega, fun l hl => by rw [hi' l hl, hj' l hl]⟩
  · refine ⟨j, ?_, fun l hl => by rw [hi' l (by omega), hj' l hl]⟩
    have := hi' j h
    omega

theorem lex_tri {n : Nat} (a b : Monom n) : lexLt a b ∨ a = b ∨ lexLt b a := by
  classical
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  have hex : ∃ k, ∃ h : k < n, a ⟨k, h⟩ ≠ b ⟨k, h⟩ := by
    by_contra hne
    push_neg at hne
    exact hab (funext fun i => hne i.val i.isLt)
  obtain ⟨hk, hne⟩ := Nat.find_spec hex
  have hmin : ∀ j : Fin n, j.val < Nat.find hex → a j = b j := by
    intro j hj
    have := Nat.find_min hex hj
    push_neg at this
    exact this j.isLt
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨⟨_, hk⟩, h, hmin⟩
  · exact Or.inr (Or.inr ⟨⟨_, hk⟩, h, fun j hj => (hmin j hj).symm⟩)

theorem lex_add {n : Nat} (a b c : Monom n) : lexLt a b → lexLt (monomAdd a c) (monomAdd b c) := by
  rintro ⟨i, hi, hi'⟩
  refine ⟨i, ?_, fun j hj => ?_⟩
  · simp only [monomAdd]
    omega
  · simp only [monomAdd]
    rw [hi' j hj]

theorem coprime_iff {n : Nat} (a b : Monom n) :
    monomCoprime a b ↔ monomLcm a b = monomAdd a b := by
  constructor
  · intro h
    funext i
    simp only [monomLcm, monomAdd]
    rcases h i with h | h <;> rw [h] <;> simp
  · intro h i
    have := congrFun h i
    simp only [monomLcm, monomAdd] at this
    omega

theorem evalMonom_add : ∀ {n : Nat} (a b : Monom n) (x : Fin n → Int),
    evalMonom (monomAdd a b) x = evalMonom a x * evalMonom b x
  | 0, a, b, x => by simp [evalMonom]
  | n + 1, a, b, x => by
    simp only [evalMonom]
    have h : evalMonom (fun i : Fin n => a i.succ + b i.succ) (fun i => x i.succ) =
        evalMonom (fun i : Fin n => a i.succ) (fun i => x i.succ) *
          evalMonom (fun i : Fin n => b i.succ) (fun i => x i.succ) :=
      evalMonom_add (fun i : Fin n => a i.succ) (fun i => b i.succ) (fun i => x i.succ)
    simp only [monomAdd]
    rw [h, pow_add]
    ring

theorem eval_append {n : Nat} (p q : SPoly n) (x : Fin n → Int) :
    evalSPoly (p ++ q) x = evalSPoly p x + evalSPoly q x := by
  induction p with
  | nil => simp [evalSPoly]
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    simp only [List.cons_append, evalSPoly, ih]
    ring

theorem eval_mul {n : Nat} (m : Monom n) (p : SPoly n) (x : Fin n → Int) :
    evalSPoly (spMulMonom m p) x = evalMonom m x * evalSPoly p x := by
  induction p with
  | nil => simp [spMulMonom, evalSPoly]
  | cons t p ih =>
    obtain ⟨m', c⟩ := t
    simp only [spMulMonom, List.map_cons] at ih ⊢
    simp only [evalSPoly, ih, evalMonom_add]
    ring

theorem eval_neg {n : Nat} (p : SPoly n) (x : Fin n → Int) :
    evalSPoly (spNeg p) x = - evalSPoly p x := by
  induction p with
  | nil => simp [spNeg, evalSPoly]
  | cons t p ih =>
    obtain ⟨m', c⟩ := t
    simp only [spNeg, List.map_cons] at ih ⊢
    simp only [evalSPoly, ih]
    ring

theorem sq_le_two_pow (n : Nat) (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith

end OMA.P_mo_404857

open OMA.P_mo_404857 in
theorem OMA.solution : type_of% @OMA.S_mo_404857.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a b c
    exact ⟨lex_irrefl a, lex_trans a b c, lex_tri a b, lex_add a b c, coprime_iff a b⟩
  · intro n α β F G x h
    have hl : monomLcm α β = monomAdd α β := (coprime_iff α β).mp h
    have h1 : monomSub (monomAdd α β) α = β := by
      funext i
      simp [monomSub, monomAdd]
    have h2 : monomSub (monomAdd α β) β = α := by
      funext i
      simp [monomSub, monomAdd]
    simp only [sPoly, hl, h1, h2, eval_append, eval_neg, eval_mul, evalSPoly]
    ring
  · intro d n hd _
    refine ⟨Nat.lt_pow_self (by omega), ?_⟩
    exact Nat.pow_lt_pow_right (by omega) Nat.lt_two_pow_self
  · intro d k hd _
    refine ⟨k + 4, fun n hn => ?_⟩
    simp only [bezoutBound, mayrMeyerBound]
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by omega)
    have := sq_le_two_pow n (by omega)
    have : n * k < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
