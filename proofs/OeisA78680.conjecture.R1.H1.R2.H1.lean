import OMAReductions.R_OeisA78680_conjecture_R1_H1_R2

/-!
# Step H1 of reduction OeisA78680.conjecture.R1.H1.R2: small composite Fermat numbers

For each `5 ≤ k < 33`, `k ≠ 20, 24`, a known prime factor `d` of `F k` (W. Keller's Fermat factoring
table) is certified by `2 ^ 2 ^ k ≡ -1 (mod d)`, computed by `k` modular squarings, so `F k` itself
is never evaluated. Written from scratch.
-/

namespace OMA.P_OeisA78680_conjecture_R1_H1_R2_H1

/-- Repeated squaring modulo `d`, starting from `2`: `sqIter d k = 2 ^ 2 ^ k % d`. -/
def sqIter (d : ℕ) : ℕ → ℕ
  | 0 => 2 % d
  | k + 1 => sqIter d k ^ 2 % d

theorem sqIter_eq (d k : ℕ) : 2 ^ 2 ^ k % d = sqIter d k := by
  induction k with
  | zero => simp [sqIter]
  | succ k ih => rw [sqIter, ← ih, pow_succ, pow_mul, Nat.pow_mod]

theorem sqIter_mod (d k : ℕ) : sqIter d k % d = sqIter d k := by
  cases k <;> simp [sqIter]

/-- A residue certificate `2 ^ 2 ^ k ≡ -1 (mod d)` gives `d ∣ F k`. -/
theorem dvd_fermat {d k : ℕ} (h : (sqIter d k + 1) % d = 0) : d ∣ Nat.fermatNumber k := by
  have h1 : 2 ^ 2 ^ k ≡ sqIter d k [MOD d] := by
    unfold Nat.ModEq
    rw [sqIter_eq, sqIter_mod]
  have h2 : sqIter d k + 1 ≡ 0 [MOD d] := by
    unfold Nat.ModEq
    rw [h, Nat.zero_mod]
  exact (Nat.modEq_zero_iff_dvd).1 ((h1.add_right 1).trans h2)

theorem witness {k d m : ℕ} (h2 : 2 ≤ d) (hdm : d < 2 ^ m) (hm : m ≤ 2 ^ k)
    (hc : (sqIter d k + 1) % d = 0) :
    ∃ e : ℕ, 2 ≤ e ∧ e < Nat.fermatNumber k ∧ e ∣ Nat.fermatNumber k := by
  refine ⟨d, h2, ?_, dvd_fermat hc⟩
  have : 2 ^ m ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hm
  unfold Nat.fermatNumber
  omega

/-- Known prime factors `d` of `F k` (Keller's table; each is re-verified below by the residue
check), with a bit bound `d < 2 ^ m`. -/
def cert : ℕ → ℕ × ℕ
  | 5 => (641, 10)
  | 6 => (274177, 19)
  | 7 => (59649589127497217, 56)
  | 8 => (1238926361552897, 51)
  | 9 => (2424833, 22)
  | 10 => (45592577, 26)
  | 11 => (319489, 19)
  | 12 => (114689, 17)
  | 13 => (2710954639361, 42)
  | 14 => (116928085873074369829035993834596371340386703423373313, 177)
  | 15 => (1214251009, 31)
  | 16 => (825753601, 30)
  | 17 => (31065037602817, 45)
  | 18 => (13631489, 24)
  | 19 => (70525124609, 37)
  | 21 => (4485296422913, 43)
  | 22 => (64658705994591851009055774868504577, 116)
  | 23 => (167772161, 28)
  | 25 => (25991531462657, 45)
  | 26 => (76861124116481, 47)
  | 27 => (151413703311361, 48)
  | 28 => (1766730974551267606529, 71)
  | 29 => (2405286912458753, 52)
  | 30 => (640126220763137, 50)
  | 31 => (46931635677864055013377, 76)
  | 32 => (25409026523137, 45)
  | _ => (0, 0)

def check (k : ℕ) : Bool :=
  2 ≤ (cert k).1 && (cert k).1 < 2 ^ (cert k).2 && (cert k).2 ≤ 2 ^ k &&
    (sqIter (cert k).1 k + 1) % (cert k).1 == 0

theorem of_check {k : ℕ} (h : check k = true) :
    ∃ d : ℕ, 2 ≤ d ∧ d < Nat.fermatNumber k ∧ d ∣ Nat.fermatNumber k := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact witness h1 h2 h3 h4

/-- Each `F k` with `5 ≤ k < 33`, `k ≠ 20, 24`, has a proper divisor, certified by
`2 ^ 2 ^ k ≡ -1 (mod d)` through `k` modular squarings. -/
theorem H1_holds : OMA.R_OeisA78680_conjecture_R1_H1_R2.H1 := by
  intro k hk5 hk33 h20 h24
  interval_cases k
  all_goals first
    | exact absurd rfl h20
    | exact absurd rfl h24
    | exact of_check (by decide)

end OMA.P_OeisA78680_conjecture_R1_H1_R2_H1

theorem OMA.solution : OMA.R_OeisA78680_conjecture_R1_H1_R2.H1 :=
  OMA.P_OeisA78680_conjecture_R1_H1_R2_H1.H1_holds
