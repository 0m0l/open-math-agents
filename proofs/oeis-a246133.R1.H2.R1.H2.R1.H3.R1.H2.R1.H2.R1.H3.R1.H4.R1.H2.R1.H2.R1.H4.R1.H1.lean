import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1

-- Credit: @Pampasgras

/-!
Top digits. For an odd prime q and c with 2c < q and 3 * 16^(q/2 - c) < q, the number C(2c,c) is
not congruent to 2 modulo q.

With h = (q - 1) / 2 one has C(2m,m) = (-4)^m C(h,m) in ZMod q for m ≤ h (induction on m with the
two recurrences), hence 16^j C(2(h-j),h-j) = (-1)^h C(2j,j) (symmetry of C(h, .) and Fermat for
2^(q-1)). If C(2(h-j),h-j) = 2, then q divides 2 * 16^j - C(2j,j) or 2 * 16^j + C(2j,j), which are
positive and smaller than q as soon as 2 * 16^j + C(2j,j) < q; and C(2j,j) ≤ 4^j ≤ 16^j.
-/

namespace TopDigit

theorem cb_eq_neg_four_pow (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (m : ℕ) (hm : m ≤ (q - 1) / 2) :
    (Nat.centralBinom m : ZMod q) = (-4) ^ m * (Nat.choose ((q - 1) / 2) m : ZMod q) := by
  have hp : q.Prime := Fact.out
  have hodd : q % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  induction m with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    have h1 : ((k : ZMod q) + 1) * (Nat.centralBinom (k + 1) : ZMod q) =
        2 * (2 * (k : ZMod q) + 1) * (Nat.centralBinom k : ZMod q) := by
      have h := congrArg (Nat.cast : ℕ → ZMod q) (Nat.succ_mul_centralBinom_succ k)
      push_cast at h
      exact h
    have h2 : (Nat.choose ((q - 1) / 2) (k + 1) : ZMod q) * ((k : ZMod q) + 1) =
        (Nat.choose ((q - 1) / 2) k : ZMod q) * (((q - 1) / 2 - k : ℕ) : ZMod q) := by
      have h := congrArg (Nat.cast : ℕ → ZMod q) (Nat.choose_succ_right_eq ((q - 1) / 2) k)
      push_cast at h
      exact h
    have h3 : 2 * (((q - 1) / 2 - k : ℕ) : ZMod q) = -(2 * (k : ZMod q) + 1) := by
      have e : 2 * ((q - 1) / 2 - k) + (2 * k + 1) = q := by omega
      have h := congrArg (Nat.cast : ℕ → ZMod q) e
      push_cast at h
      rw [ZMod.natCast_self] at h
      linear_combination h
    have hu : ((k : ZMod q) + 1) ≠ 0 := by
      have h : ((k + 1 : ℕ) : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      push_cast at h
      exact h
    apply mul_left_cancel₀ hu
    rw [h1, ih']
    have h4 : ((k : ZMod q) + 1) * ((-4) ^ (k + 1) * (Nat.choose ((q - 1) / 2) (k + 1) : ZMod q)) =
        (-4) ^ k * (-2) * (2 * ((Nat.choose ((q - 1) / 2) (k + 1) : ZMod q) * ((k : ZMod q) + 1))) := by
      ring
    rw [h4, h2]
    linear_combination 2 * (-4) ^ k * (Nat.choose ((q - 1) / 2) k : ZMod q) * h3

theorem cb_reflect (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (j : ℕ) (hj : j ≤ (q - 1) / 2) :
    (16 : ZMod q) ^ j * (Nat.centralBinom ((q - 1) / 2 - j) : ZMod q) =
      (-1) ^ ((q - 1) / 2) * (Nat.centralBinom j : ZMod q) := by
  have hp : q.Prime := Fact.out
  have hodd : q % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  have hA := cb_eq_neg_four_pow q hq2 ((q - 1) / 2 - j) (Nat.sub_le _ _)
  have hB := cb_eq_neg_four_pow q hq2 j hj
  rw [hA, hB, Nat.choose_symm hj]
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    have := hp.two_le
    omega
  have hf : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have h2h : 2 * ((q - 1) / 2) = q - 1 := by omega
  have hF : (-4 : ZMod q) ^ ((q - 1) / 2) = (-1) ^ ((q - 1) / 2) := by
    calc (-4 : ZMod q) ^ ((q - 1) / 2) = (-1) ^ ((q - 1) / 2) * (2 ^ 2) ^ ((q - 1) / 2) := by
          rw [← mul_pow]; norm_num
      _ = (-1) ^ ((q - 1) / 2) * 2 ^ (q - 1) := by rw [← pow_mul, h2h]
      _ = (-1) ^ ((q - 1) / 2) := by rw [hf, mul_one]
  have hsplit : (-4 : ZMod q) ^ ((q - 1) / 2) = (-4) ^ ((q - 1) / 2 - j) * (-4) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have h16 : (16 : ZMod q) ^ j = (-4) ^ j * (-4) ^ j := by
    rw [← mul_pow]; norm_num
  rw [h16, ← hF, hsplit]
  ring

/-- Top digits. If `2 * 16 ^ j + C(2j,j) < q`, the number `m = (q - 1) / 2 - j` fails the first-order test
at `q`: `C(2m,m)` is not `2` modulo `q`. No exception and no certificate: the bound is on `j` only. -/
theorem top_digit (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (j : ℕ) (hj : j ≤ (q - 1) / 2)
    (hsmall : 2 * 16 ^ j + Nat.centralBinom j < q) :
    ¬ Nat.centralBinom ((q - 1) / 2 - j) ≡ 2 [MOD q] := by
  intro hm
  have h1 : (Nat.centralBinom ((q - 1) / 2 - j) : ZMod q) = 2 := by
    have h := (ZMod.natCast_eq_natCast_iff _ 2 q).mpr hm
    exact_mod_cast h
  have h2 := cb_reflect q hq2 j hj
  rw [h1] at h2
  have hle : Nat.centralBinom j ≤ 2 ^ (2 * j) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.choose_le_two_pow _ _
  have h416 : 2 ^ (2 * j) ≤ 16 ^ j := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) j
  have hpos : 0 < 16 ^ j := by positivity
  rcases Nat.even_or_odd ((q - 1) / 2) with he | ho
  · rw [he.neg_one_pow, one_mul] at h2
    have h3 : ((16 ^ j * 2 : ℕ) : ZMod q) = ((Nat.centralBinom j : ℕ) : ZMod q) := by
      push_cast
      exact h2
    rw [ZMod.natCast_eq_natCast_iff'] at h3
    have ha : 16 ^ j * 2 < q := by linarith
    have hb : Nat.centralBinom j < q := by linarith
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h3
    linarith
  · rw [ho.neg_one_pow] at h2
    have h3 : ((16 ^ j * 2 + Nat.centralBinom j : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination h2
    rw [ZMod.natCast_eq_zero_iff] at h3
    have h4 := Nat.le_of_dvd (by positivity) h3
    linarith

end TopDigit

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro q c hq hq2 twoc hsmall
  have : Fact q.Prime := ⟨hq⟩
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  have hj : q / 2 - c ≤ (q - 1) / 2 := by omega
  have hle : Nat.centralBinom (q / 2 - c) ≤ 2 ^ (2 * (q / 2 - c)) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.choose_le_two_pow _ _
  have h416 : 2 ^ (2 * (q / 2 - c)) ≤ 16 ^ (q / 2 - c) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) _
  have hs : 2 * 16 ^ (q / 2 - c) + Nat.centralBinom (q / 2 - c) < q := by linarith
  have h := TopDigit.top_digit q hq2 (q / 2 - c) hj hs
  have e : (q - 1) / 2 - (q / 2 - c) = c := by omega
  rw [e] at h
  exact h
