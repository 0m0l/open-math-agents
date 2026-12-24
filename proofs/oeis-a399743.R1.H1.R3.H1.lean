import OMAReductions.R_oeis_a399743_R1_H1_R3
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a399743.R1.H1.R1.H1.lean (via LTS Wiki)
-- This step has word for word the same statement as step oeis-a399743.R1.H1.R1.H1,
-- which is already proved on main. The proof below is that proof, with only the target name changed.

namespace OMA.P_oeis_a399743_R1_H1_R1_H1

open Finset

private def quickChoose (n k : ℕ) : ℕ :=
  Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

private theorem quickChoose_eq (n k : ℕ) : quickChoose n k = n.choose k := by
  induction k with
  | zero => simp [quickChoose]
  | succ k ih =>
    change quickChoose n k * (n - k) / (k + 1) = _
    rw [ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

private def weightAt (code k : ℕ) : ℤ := ((code / 5 ^ k % 5 : ℕ) : ℤ) - 2

private def rowCheck (n code : ℕ) : Bool := decide (
  (∀ i : Fin (n / 2 + 1), (weightAt code i).natAbs ≤ (if 2 * i.val = n then 1 else 2)) ∧
  (∑ i ∈ range (n / 2 + 1), weightAt code i * (Int.ofNat (quickChoose n i))) = (Nat.fastFib n : ℤ) ∧
  (∑ i ∈ range (n / 2 + 1), (weightAt code i).natAbs) ≤ (n + 2) / 3 + 2)

private theorem rowCheck_sound (n code : ℕ) (hc : rowCheck n code = true) :
    ∃ p m : Finset (Fin (n + 1)), Disjoint p m ∧
      (∑ i ∈ p, (n.choose i.val : ℤ)) - (∑ i ∈ m, (n.choose i.val : ℤ)) = (Nat.fib n : ℤ) ∧
      p.card + m.card ≤ (n + 2) / 3 + 2 := by
  obtain ⟨hcap, ht, hcost⟩ := of_decide_eq_true hc
  apply (Fib743.folded_iff n _ _).mp
  refine ⟨weightAt code, fun k hk => hcap ⟨k, by omega⟩, ?_, hcost⟩
  simpa only [Int.ofNat_eq_natCast, quickChoose_eq, Nat.fastFib_eq] using ht

private theorem extra_even_checked (n : ℕ)
    (hn : n ∈ ([176, 194, 196, 198, 200] : List ℕ)) :
    ∃ p m : Finset (Fin (n + 1)), Disjoint p m ∧
      (∑ i ∈ p, (n.choose i.val : ℤ)) - (∑ i ∈ m, (n.choose i.val : ℤ)) = (Nat.fib n : ℤ) ∧
      p.card + m.card ≤ (n + 2) / 3 + 2 := by
  let extra : List (ℕ × ℕ) := [
    (176, 80986073077738841119459091051490416275091748694009598286226581),
    (194, 160096311393070048641541565290897581874682755733306260820085131351691),
    (196, 1026288427444311096469758903908603470043657063839491478013993510820435),
    (198, 4007331933556188146761396950049502008184458646285068291425779477966562),
    (200, 20922727668138676260503226410857443573335628134373102277001260397008292)]
  have hcheck : extra.all (fun p => rowCheck p.1 p.2) = true := by
    dsimp only [extra, rowCheck, quickChoose, weightAt]
    decide +kernel
  have hmem : n ∈ extra.map Prod.fst := hn
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
  exact rowCheck_sound _ _ (List.all_eq_true.mp hcheck p hp)

theorem prove_h1 : OMA.R_oeis_a399743_R1_H1_R3.H1 := by
  have cover : ∀ i : Fin 103, ((74 ≤ i.val ∧ i.val ≤ 93) ∨ (97 ≤ i.val ∧ i.val ≤ 102)) →
      (2 * i.val < 147 ∨ 2 * i.val ∈ ([148, 149, 150, 151, 152, 153, 154, 155, 156, 157,
        158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 172, 173, 174,
        175, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 201, 202, 203, 204, 205] : List ℕ)) ∨
      2 * i.val ∈ ([176, 194, 196, 198, 200] : List ℕ) := by
    decide +kernel
  intro m hm
  have hm_lt : m < 103 := by omega
  have hrep : ∃ p mset : Finset (Fin (2 * m + 1)), Disjoint p mset ∧
      (∑ i ∈ p, ((2 * m).choose i.val : ℤ)) - (∑ i ∈ mset, ((2 * m).choose i.val : ℤ)) =
        (Nat.fib (2 * m) : ℤ) ∧
      p.card + mset.card ≤ (2 * m + 2) / 3 + 2 := by
    rcases cover ⟨m, hm_lt⟩ hm with h1 | h2
    · exact Fib743.initial_and_selected_checked (2 * m) h1
    · exact extra_even_checked (2 * m) h2
  let v := fun k : ℕ => (if k % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if k % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
  let r := fun k : ℕ => v k + if k = m then 0 else v (2 * m - k)
  have bv : ∑ k ∈ range ((2 * m) / 2 + 1), r k * ((2 * m).choose k : ℤ) = (Nat.fib (2 * m) : ℤ) := by
    simpa only [r, v, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_mod_right,
      ↓reduceIte, show ∀ k : ℕ, 2 * k = 2 * m ↔ k = m by intro k; omega] using Fib743.baseline (2 * m)
  obtain ⟨z, _, zero, cap, cost⟩ := Fib743.exchange_of_witness (2 * m) r bv hrep
  refine ⟨z, ?_, ?_, ?_⟩
  · simpa only [show 2 * m / 2 = m by omega] using zero
  · intro k hk
    simpa only [show 2 * k = 2 * m ↔ k = m by omega] using cap k (by omega)
  · simpa only [show 2 * m / 2 = m by omega] using cost

end OMA.P_oeis_a399743_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R3.H1 :=
  OMA.P_oeis_a399743_R1_H1_R1_H1.prove_h1
