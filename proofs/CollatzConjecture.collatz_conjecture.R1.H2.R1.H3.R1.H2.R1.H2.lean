import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1

-- The binary block certificate and its soundness argument are adapted from @Twalways.

open CollatzConjecture

def e (x : ℕ) : ℕ :=
  if Nat.beq (x % 2) 0 then x / 2 else 3 * x + 1

lemma e' (x : ℕ) : e x = collatzStep x := by
  simp [e, collatzStep, Nat.even_iff, Nat.beq_eq]

def D (target : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.blt x target
  | fuel + 1, x => if Nat.blt x target then true else D target fuel (e x)

lemma Ds (target : ℕ) : ∀ fuel x : ℕ,
    D target fuel x = true → ∃ i : ℕ, collatzStep^[i] x < target
  | 0, x, h => by
    simp only [D, Nat.blt_eq] at h
    exact ⟨0, h⟩
  | fuel + 1, x, h => by
    simp only [D] at h
    cases hx : Nat.blt x target
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i, hi⟩ := Ds target fuel (e x) h
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← e']
      exact hi
    · exact ⟨0, Nat.blt_eq.mp hx⟩

def C (f : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => f lo
  | lo, d + 1 => C f lo d && C f (lo + 2 ^ d) d

lemma Cs {f : ℕ → Bool} : ∀ d lo q : ℕ,
    C f lo d = true → lo ≤ q → q < lo + 2 ^ d → f q = true
  | 0, lo, q, h, h1, h2 => by
    have hq : q = lo := by omega
    simpa [C, hq] using h
  | d + 1, lo, q, h, h1, h2 => by
    simp only [C, Bool.and_eq_true] at h
    by_cases hlt : q < lo + 2 ^ d
    · exact Cs d lo q h.1 h1 hlt
    · exact Cs d (lo + 2 ^ d) q h.2 (by omega) (by rw [pow_succ'] at h2; omega)

set_option maxHeartbeats 1500000 in
lemma k : C (fun n => D n 220 n) 1000 17 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply Bool.and_eq_true_iff.mpr <;> constructor <;>
    apply Bool.and_eq_true_iff.mpr <;> constructor <;>
    apply Bool.and_eq_true_iff.mpr <;> constructor <;> decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro n hlo hhi _
  exact Ds n 220 n
    (Cs (f := fun m => D m 220 m) 17 1000 n k hlo (by omega))
