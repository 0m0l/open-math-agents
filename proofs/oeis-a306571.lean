import OMAStatements.S_oeis_a306571

/- `41215718` has no representation. The three binomial terms are bounded, so
`x < 176`, `y < 54`, `z < 31`. For each such triple the remainder `r` is shown not
to be of the form `w * (w + 1)`: either `r` is odd, or `4 * r + 1` fails Euler's
criterion for a small prime, or a bitwise search for `w` fails. -/
open OMA.S_oeis_a306571

namespace A306571

/-- Evaluate the argument to a numeral before it is used. -/
def force (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | a + 1 => f (a + 1)

theorem force_eq (f : ℕ → Bool) (a : ℕ) : force f a = f a := by cases a <;> rfl

/-- Bitwise search for `w` with `w * (w + 1) = r`. -/
def ws (r : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | b + 1, a => if (a + 2 ^ b) * (a + 2 ^ b + 1) ≤ r then ws r b (a + 2 ^ b) else ws r b a

theorem ws_eq (r : ℕ) : ∀ b a w, a ≤ w → w < a + 2 ^ b → w * (w + 1) = r → ws r b a = w
  | 0, a, w, h1, h2, _ => by simp only [ws]; omega
  | b + 1, a, w, h1, h2, h => by
    subst h
    rw [pow_succ] at h2
    rw [ws]
    split
    · exact ws_eq _ b _ w (by by_contra hc; nlinarith) (by omega) rfl
    · next hle =>
      exact ws_eq _ b _ w h1 (by
        by_contra hc
        exact hle (Nat.mul_le_mul (by omega) (by omega))) rfl

theorem euler : ∀ p ∈ [3, 5, 7, 11, 13, 17, 19, 23], ∀ u : ℕ, (u ^ 2) ^ ((p - 1) / 2) % p ≤ 1 := by
  intro p hp u
  rw [Nat.pow_mod, Nat.pow_mod u 2 p, ← Nat.pow_mod]
  have : u % p < p := Nat.mod_lt _ (by fin_cases hp <;> decide)
  generalize u % p = t at this
  revert t
  fin_cases hp <;> decide

/-- `true` means that `r` is certainly not of the form `w * (w + 1)` with `w < 2 ^ 13`. -/
def ex (r : ℕ) : Bool :=
  r % 2 == 1 || [3, 5, 7, 11, 13, 17, 19, 23].any (fun p => 1 < (4 * r + 1) ^ ((p - 1) / 2) % p) ||
    force (fun v => v * (v + 1) != r) (ws r 13 0)

theorem ex_false (w : ℕ) (hw : w < 0 + 2 ^ 13) : ex (w * (w + 1)) = false := by
  have h2 : w * (w + 1) % 2 = 0 := Nat.even_iff.1 (Nat.even_mul_succ_self w)
  have h4 : 4 * (w * (w + 1)) + 1 = (2 * w + 1) ^ 2 := by ring
  simp only [ex, force_eq, ws_eq _ 13 0 w (Nat.zero_le _) hw rfl, h2, h4, bne_self_eq_false,
    Bool.or_false, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq, not_lt]
  exact ⟨by decide, fun p hp => euler p hp _⟩

def df (m k : ℕ) : ℕ := m.descFactorial k / k.factorial

def chk (n : ℕ) : Bool :=
  (List.range 176).all fun x => force (fun a =>
    (List.range 54).all fun y => force (fun b =>
      (List.range 31).all fun z => force (fun s => Nat.blt n s || force ex (n - s))
        (b + df (z + 7) 8)) (a + df (y + 5) 6)) (df (x + 3) 4)

theorem key (n w x y z : ℕ) (hn : n < 67000000) (c : chk n = true)
    (h4 : n < Nat.choose 179 4) (h6 : n < Nat.choose 59 6) (h8 : n < Nat.choose 38 8)
    (h : n = w * (w + 1) + (x + 3).choose 4 + (y + 5).choose 6 + (z + 7).choose 8) : False := by
  have hx : x < 176 := by
    by_contra hc
    have := Nat.choose_le_choose 4 (show 179 ≤ x + 3 by omega)
    omega
  have hy : y < 54 := by
    by_contra hc
    have := Nat.choose_le_choose 6 (show 59 ≤ y + 5 by omega)
    omega
  have hz : z < 31 := by
    by_contra hc
    have := Nat.choose_le_choose 8 (show 38 ≤ z + 7 by omega)
    omega
  have hw : w < 0 + 2 ^ 13 := by
    by_contra hc
    have : 8192 * 8193 ≤ w * (w + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  simp only [Nat.choose_eq_descFactorial_div_factorial] at h
  have c' := List.all_eq_true.1 c x (List.mem_range.2 hx)
  rw [force_eq] at c'
  have c' := List.all_eq_true.1 c' y (List.mem_range.2 hy)
  rw [force_eq] at c'
  have c' := List.all_eq_true.1 c' z (List.mem_range.2 hz)
  rw [force_eq, force_eq, df, df, df,
    show n - _ = w * (w + 1) by omega, ex_false w hw, Bool.or_false, Nat.blt_eq] at c'
  omega

theorem b4 : 41215718 < Nat.choose 179 4 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

theorem b6 : 41215718 < Nat.choose 59 6 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

theorem b8 : 41215718 < Nat.choose 38 8 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

theorem c0 : chk 41215718 = true := by decide +kernel

end A306571

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a306571.main) := fun h => by
  obtain ⟨⟨w, x, y, z⟩, hq⟩ := Set.nonempty_of_ncard_ne_zero (h 41215718).ne'
  exact A306571.key _ w x y z (by norm_num) A306571.c0 A306571.b4 A306571.b6 A306571.b8 hq
