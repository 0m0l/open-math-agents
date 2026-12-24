import OMAReductions.R_OeisA229969_conjecture_5b_R1

open Nat

def Q (p : ℕ) : Bool := Nat.blt 1 p && Nat.blt p 160801 && (Nat.beq (p.gcd 400 !) 1 || Nat.ble p 400 && Nat.beq (p.gcd (p - 1)!) 1)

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

def T (n : ℕ) : Bool := n == 16 || (List.range' 1 276).any fun y => [1, 2, 6].any fun x => x + y < n && Q (x * y + 1) && Q (x * (n - x - y) + 1) && Q (y * (n - x - y) + 1)

theorem OMA.solution : OMA.R_OeisA229969_conjecture_5b_R1.H1 := by
  intro n a b c
  have : T n := G 468 (by decide +kernel) (G 316 (by decide +kernel) (G 216 (by decide +kernel) fun _ _ _ => by omega)) n (by omega : 3 ≤ n) (by omega : n < 1003)
  simp only [T, List.any_eq_true, List.mem_range'_1, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain _ | ⟨y, _, x, d, ⟨⟨e, g⟩, h⟩, i⟩ := this
  · omega
  simp at d
  exact ⟨x, y, n - x - y, by omega, by omega, by omega, by omega, by simp; omega, S g, S h, S i⟩
