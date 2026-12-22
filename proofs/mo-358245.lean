import OMAStatements.S_mo_358245
import Mathlib.Tactic.Ring

namespace OMA.S_mo_358245.Sol

private lemma choose2_succ (n : Nat) : choose2 (n + 1) = choose2 n + n := by
  unfold choose2
  rcases n with _ | n
  · rfl
  · simp only [Nat.add_sub_cancel]
    have h : (n + 2) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (Nat.zero_lt_succ 1)]

private lemma monomialCount_eq (k : Nat) : monomialCount k = choose2 (k + 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [monomialCount, ih]
    rw [choose2_succ (k + 2)]

private lemma rr_arith (d : Nat) (hd : 2 ≤ d) :
    choose2 (d - 1) + 2 * d - 1 = choose2 (d + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hk : k + 2 - 1 = k + 1 := by omega
  rw [hk, choose2_succ (k + 2), choose2_succ (k + 1)]
  omega

end OMA.S_mo_358245.Sol

open OMA.S_mo_358245

theorem OMA.solution : type_of% @OMA.S_mo_358245.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro t
    ring
  · intro a b c e h t
    simp only [quadCurve, cuspCoeffs]
    ring
  · intro a b c e h
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · intro u
    simp only [nodeBranch1]
    ring
  · intro v
    simp only [nodeBranch2]
    ring
  · intro a b u
    simp only [nodeBranch1]
    ring
  · intro a b v
    simp only [nodeBranch2]
    ring
  · intro u v
    simp only [nodeBranch1, nodeBranch2]
    constructor <;> ring
  · intro d hd
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    exact Sol.monomialCount_eq k
  · exact Sol.rr_arith
  · intro d ms h0L h0R hd hsum hlow hle hup
    have hrr := Sol.rr_arith d hd
    have hL : h0L = choose2 (d + 1) - sumChoose2 ms := by omega
    have hR : h0R = h0L := by omega
    refine ⟨hL, hR, ?_⟩
    rw [hR, hL, Nat.sub_right_comm]
  · rfl
