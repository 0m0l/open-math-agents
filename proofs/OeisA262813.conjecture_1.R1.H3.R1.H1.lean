import OMAReductions.R_OeisA262813_conjecture_1_R1_H3_R1

/-! For `90 ≤ n ≤ 4000` some `x < 12` has `m = n - x ^ 3` strictly between `s ^ 2` and `(s + 1) ^ 2` (so not a
square) and `8 m + 1 = u ^ 2 + 2 v ^ 2`. Eight `decide +kernel` chunks search it: `s` and `u` are guessed by three
Newton steps `r` and then checked, the inner loop over `v = 2 w` is a `Nat.rec` with explicit `Nat` operations that first discards `R` that are not squares mod 63. -/

noncomputable section

def r (R : ℕ) : ℕ := Nat.rec (Nat.add (Nat.div R 64) 3) (fun _ g => Nat.div (Nat.add g (Nat.div R g)) 2) 3

def L (T : ℕ) : ℕ → Bool := Nat.rec false fun w b => (fun y => (fun R => Nat.beq (Nat.land (Nat.shiftRight 288872697407275667 (Nat.mod R 63)) 1) 1 && Nat.beq (Nat.add (Nat.pow (r R) 2) y) T) (Nat.sub T y)) (Nat.mul 2 (Nat.pow (Nat.mul 2 w) 2)) || b

theorem S {T} : ∀ k, L T k = true → ∃ u v, u ^ 2 + 2 * v ^ 2 = T
  | 0, h => nomatch h
  | k + 1, h => (Bool.or_eq_true_iff.1 h).elim (fun h => ⟨_, _, Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 h).2⟩) (S k)

theorem OMA.solution : OMA.R_OeisA262813_conjecture_1_R1_H3_R1.H1 := by
  intro n a b
  have h : ∀ i < 8, (List.range' (489 * i + 90) 489).all (fun n => (List.range 12).any fun x => r (n - x ^ 3) ^ 2 < n - x ^ 3 && n - x ^ 3 < (r (n - x ^ 3) + 1) ^ 2 && L (8 * (n - x ^ 3) + 1) (r (n - x ^ 3) + 1)) = true := by
    intro i h
    interval_cases i <;> decide +kernel
  obtain ⟨x, -, h⟩ := List.any_eq_true.1 <| List.all_eq_true.1 (h ((n - 90) / 489) (by omega)) n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨u, v, e⟩ := S _ h.2
  exact ⟨x, u, v, fun ⟨t, g⟩ => Nat.not_exists_sq' h.1.1 h.1.2 ⟨t, (sq t).trans g.symm⟩, by omega⟩
