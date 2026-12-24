import OMAReductions.R_oeis_a308028_R1

open Nat

def Q (p : ℕ) : Bool := Nat.blt 1 p && Nat.blt p 2601 && (Nat.beq (p.gcd 50 !) 1 || Nat.ble p 50 && Nat.beq (p.gcd (p - 1)!) 1)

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

def T (n : ℕ) : Bool := (List.range' 3 39).any fun p => Q p && (List.range' ((2 * n + 1) / 45 + 4) 14).any fun t =>
  let r := 2 * t * t + p - 2 * (2 * n + 1); let q := 2 * n + 1 - p - r
  Q r && Q q && q != 2 && r != 2 && 2 * p + 4 * q + 6 * r == 2 * t * (2 * t)

theorem OMA.solution : OMA.R_oeis_a308028_R1.H1 := by
  intro n a b
  have : T n := G 230 (by decide +kernel) (G 223 (by decide +kernel) (G 251 (by decide +kernel) (G 296 (by decide +kernel) fun _ _ _ => by omega))) n (by omega : 7 ≤ n) (by omega : n < 1007)
  simp only [T, List.any_eq_true, List.mem_range'_1, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at this
  obtain ⟨p, _, i, t, _, ⟨⟨⟨g, h⟩, j⟩, k⟩, l⟩ := this
  have := (S h).two_le
  exact ⟨p, _, _, S i, by omega, S h, j, S g, k, by omega, 2 * t, l⟩
