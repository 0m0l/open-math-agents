import OMAReductions.R_OeisA229969_conjecture_2_R1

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

def T (n : ℕ) : Bool := (List.range' 1 346).any fun y => [3, 4, 6, 10, 15].any fun x => Q (2 * y - 1) && Q (2 * x * y - 1) && Q (2 * (n - x - y) - 1) && Q (2 * x * (n - x - y) - 1) && Q (2 * y * (n - x - y) - 1)

theorem OMA.solution : OMA.R_OeisA229969_conjecture_2_R1.H1 := by
  intro n a b
  have : T n := G 269 (by decide +kernel) (G 120 (by decide +kernel) (G 104 (by decide +kernel) (G 91 (by decide +kernel) (G 94 (by decide +kernel) (G 61 (by decide +kernel) (G 70 (by decide +kernel) (G 38 (by decide +kernel) (G 79 (by decide +kernel) (G 74 (by decide +kernel) fun _ _ _ => by omega))))))))) n (by omega : 7 ≤ n) (by omega : n < 1007)
  simp only [T, List.any_eq_true, List.mem_range'_1, Bool.and_eq_true] at this
  obtain ⟨y, _, x, d, ⟨⟨⟨⟨g, h⟩, i⟩, j⟩, k⟩⟩ := this
  have := (S i).two_le
  exact ⟨x, y, n - x - y, by omega, by omega, by omega, by simpa using d, S g, S i, S h, S j, S k⟩
