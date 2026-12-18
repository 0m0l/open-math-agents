import OMAStatements.S_oeis_a240222
import Mathlib
open OMA.S_oeis_a240222

-- Induction on n: simp with an omega discharger runs the u,d,d prefix for each residue of m mod 4,
-- and 3 coprime to 2^(2n+1) turns the start condition of the shorter word into that of the longer one.
theorem OMA.solution : type_of% @OMA.S_oeis_a240222.main := by
  rintro (_ | n) hn m
  · omega
  simp only [Follows, M, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  induction n generalizing m with
  | zero =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩ <;> simp (disch := omega) [word, run, step, if_pos]
    exacts [fun x => by omega, ⟨k, by omega⟩]
  | succ n ih =>
    rcases (by omega : m % 2 = 0 ∨ m % 4 = 3 ∨ m % 4 = 1) with h | h | h <;> simp (disch := omega) [word, List.replicate_succ, run, step, if_pos, if_neg, h, Nat.div_div_eq_div_mul] at ih ⊢ <;> try (intro k e; ring_nf at e; omega)
    rw [ih]
    exact ⟨fun ⟨k, hk⟩ => by obtain ⟨c, rfl⟩ := (Nat.Coprime.pow_right _ rfl).dvd_of_dvd_mul_left (by omega : 3 ∣ 2 ^ (2 * n + 1) * k); exact ⟨c, by ring_nf at hk ⊢; omega⟩, fun ⟨k, hk⟩ => ⟨3 * k, by subst hk; ring_nf; omega⟩⟩
