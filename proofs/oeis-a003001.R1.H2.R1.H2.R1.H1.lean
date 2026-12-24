import OMAReductions.R_oeis_a003001_R1_H2_R1_H2_R1

/-!
# Proof of `oeis-a003001.R1.H2.R1.H2.R1.H1`

`p10^[10] (3 ^ b * 5 ^ (c + 1) * 7 ^ d) < 10` for `b ≤ 30`, `c ≤ 20`, `d ≤ 20`
(reduction R1.H2.R1.H2.R1 by @bigfish170).

Credit: the method is that of @MatEE404's merged proof proofs/oeis-a003001.R1.H2.R1.H1.R1.H1.lean
(the box for `2 ^ a * 3 ^ b * 7 ^ d`): a structural digit function equal to `Nat.digits 10`, and the
kernel iterates the digit product on all `31 * 21 * 21` points of this box (one theorem per `b`).
-/

section W52PBOX

def w52_dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: w52_dg f (n / 10)

theorem w52_dg_eq : ∀ f n : ℕ, n ≤ f → w52_dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simp [w52_dg]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      simp [w52_dg]
    · rw [w52_dg, if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0),
        ih (n / 10) (by omega)]

def w52_p (n : ℕ) : ℕ := if n = 0 then 0 else (w52_dg n n).prod

theorem w52_p_eq : w52_p = OMA.S_oeis_a003001.p10 := by
  funext n
  simp only [w52_p, OMA.S_oeis_a003001.p10, w52_dg_eq n n le_rfl]

/-- The check for one exponent `b` (split by `b` to keep each kernel run small). -/
def w52_chkB (b : ℕ) : Bool :=
  (List.range 21).all fun c => (List.range 21).all fun d =>
    decide (w52_p^[10] (3 ^ b * 5 ^ (c + 1) * 7 ^ d) < 10)

theorem w52_cert0 : w52_chkB 0 = true := by decide +kernel

theorem w52_cert1 : w52_chkB 1 = true := by decide +kernel

theorem w52_cert2 : w52_chkB 2 = true := by decide +kernel

theorem w52_cert3 : w52_chkB 3 = true := by decide +kernel

theorem w52_cert4 : w52_chkB 4 = true := by decide +kernel

theorem w52_cert5 : w52_chkB 5 = true := by decide +kernel

theorem w52_cert6 : w52_chkB 6 = true := by decide +kernel

theorem w52_cert7 : w52_chkB 7 = true := by decide +kernel

theorem w52_cert8 : w52_chkB 8 = true := by decide +kernel

theorem w52_cert9 : w52_chkB 9 = true := by decide +kernel

theorem w52_cert10 : w52_chkB 10 = true := by decide +kernel

theorem w52_cert11 : w52_chkB 11 = true := by decide +kernel

theorem w52_cert12 : w52_chkB 12 = true := by decide +kernel

theorem w52_cert13 : w52_chkB 13 = true := by decide +kernel

theorem w52_cert14 : w52_chkB 14 = true := by decide +kernel

theorem w52_cert15 : w52_chkB 15 = true := by decide +kernel

theorem w52_cert16 : w52_chkB 16 = true := by decide +kernel

theorem w52_cert17 : w52_chkB 17 = true := by decide +kernel

theorem w52_cert18 : w52_chkB 18 = true := by decide +kernel

theorem w52_cert19 : w52_chkB 19 = true := by decide +kernel

theorem w52_cert20 : w52_chkB 20 = true := by decide +kernel

theorem w52_cert21 : w52_chkB 21 = true := by decide +kernel

theorem w52_cert22 : w52_chkB 22 = true := by decide +kernel

theorem w52_cert23 : w52_chkB 23 = true := by decide +kernel

theorem w52_cert24 : w52_chkB 24 = true := by decide +kernel

theorem w52_cert25 : w52_chkB 25 = true := by decide +kernel

theorem w52_cert26 : w52_chkB 26 = true := by decide +kernel

theorem w52_cert27 : w52_chkB 27 = true := by decide +kernel

theorem w52_cert28 : w52_chkB 28 = true := by decide +kernel

theorem w52_cert29 : w52_chkB 29 = true := by decide +kernel

theorem w52_cert30 : w52_chkB 30 = true := by decide +kernel

theorem w52_cert (b : ℕ) (hb : b ≤ 30) : w52_chkB b = true := by
  interval_cases b
  · exact w52_cert0
  · exact w52_cert1
  · exact w52_cert2
  · exact w52_cert3
  · exact w52_cert4
  · exact w52_cert5
  · exact w52_cert6
  · exact w52_cert7
  · exact w52_cert8
  · exact w52_cert9
  · exact w52_cert10
  · exact w52_cert11
  · exact w52_cert12
  · exact w52_cert13
  · exact w52_cert14
  · exact w52_cert15
  · exact w52_cert16
  · exact w52_cert17
  · exact w52_cert18
  · exact w52_cert19
  · exact w52_cert20
  · exact w52_cert21
  · exact w52_cert22
  · exact w52_cert23
  · exact w52_cert24
  · exact w52_cert25
  · exact w52_cert26
  · exact w52_cert27
  · exact w52_cert28
  · exact w52_cert29
  · exact w52_cert30

end W52PBOX

theorem OMA.solution : OMA.R_oeis_a003001_R1_H2_R1_H2_R1.H1 := by
  intro b c d hb hc hd
  have h := w52_cert b hb
  simp only [w52_chkB, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have := h c (by omega) d (by omega)
  rwa [w52_p_eq] at this
