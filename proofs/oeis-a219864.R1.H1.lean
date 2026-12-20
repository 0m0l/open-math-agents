import OMAReductions.R_oeis_a219864_R1

open Nat

def Q (p : ℕ) : Bool := Nat.blt 1 p && Nat.blt p 361201 && (Nat.beq (p.gcd 600 !) 1 || Nat.ble p 600 && Nat.beq (p.gcd (p - 1)!) 1)

theorem S {p : ℕ} (h : Q p) : p.Prime := by
  simp [Q] at h
  by_contra hp
  rcases h with ⟨⟨a, b⟩, c | ⟨-, c⟩⟩ <;> have g := (coprime_factorial_iff (by omega)).1 c <;> have e := minFac_sq_le_self (by omega) hp
  · nlinarith [Nat.mul_le_mul g g]
  · have : p ≤ minFac p := by omega
    nlinarith [Nat.mul_le_mul this this]

theorem G {T : ℕ → Bool} {a m : ℕ} (c : ℕ) (h : (List.range' a c).all T) (g : ∀ n, a + c ≤ n → n < m → T n) (n : ℕ) (i : a ≤ n) (j : n < m) : T n := by
  by_cases k : n < a + c
  · exact List.all_eq_true.1 h n (List.mem_range'_1.2 ⟨i, k⟩)
  · exact g n (by omega) j

def T (n : ℕ) : Bool := (List.range' 1 n).any fun p => Q p && Q (2 * p * (n - p) + 1)

theorem OMA.solution : OMA.R_oeis_a219864_R1.H1 := by
  intro n a b
  have : T n := G 570 (by decide +kernel) (G 430 (by decide +kernel) fun _ _ _ => by omega) n (by omega : 8 ≤ n) (by omega : n < 1008)
  simp only [T, List.any_eq_true, List.mem_range'_1, Bool.and_eq_true] at this
  obtain ⟨p, _, g, h⟩ := this
  exact ⟨p, n - p, by omega, S g, S h⟩
