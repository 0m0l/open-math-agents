import OMAReductions.R_oeis_a087677_R2

/-!
# Reduction oeis-a087677.R2.H1.R1: return to the orbit on the 32 hard residues

The R1 reduction already handles every residue modulo 729 except two lists of 32 classes.
We use that computation here.  The remaining task is to pass from an integer value of the
original orbit to an escaping geometric progression.  Conversely, if no progression escapes,
choose an integer `e k` in every band.  The width of the bands forces
`3 * e (k + 1) + 1 ≤ n * e k ≤ 3 * e (k + 1) + 2`.  Thus `e` is precisely the integer orbit from
R1 and none of `n * e k` is divisible by 3, contradicting integrality of the original orbit.
This leaves only the 32 hard residues, split into two independent groups of 16.
-/

namespace OMA.R_oeis_a087677_R2_H1_R1

/-- The first sixteen unresolved residues modulo 729, in the original-orbit formulation. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n →
  n % 729 ∈ [4, 13, 34, 40, 61, 124, 193, 196, 202, 247, 256, 274, 277, 313, 328, 337] →
  ∃ m : ℕ, ((OMA.S_oeis_a087677.g ((n : ℚ) / 3))^[m] ((n : ℚ) / 3)).den = 1

/-- The second sixteen unresolved residues modulo 729, in the original-orbit formulation. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n →
  n % 729 ∈ [385, 439, 445, 448, 475, 517, 526, 547, 556, 571, 580, 610, 628, 679, 691, 718] →
  ∃ m : ℕ, ((OMA.S_oeis_a087677.g ((n : ℚ) / 3))^[m] ((n : ℚ) / 3)).den = 1

/-- Division by three respects the corresponding modular equalities. -/
lemma div3_modEq (x y M : ℕ) (h : x ≡ y [MOD 3 * M]) : x / 3 ≡ y / 3 [MOD M] := by
  unfold Nat.ModEq at *
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h]

/-- The residue of the integer orbit only depends on a suitable 3-adic residue of `n`. -/
lemma e_modEq (m : ℕ) : ∀ (j n n' : ℕ), n ≡ n' [MOD 3 ^ (j + m)] →
    (fun x : ℕ => n * x / 3)^[m] 1 ≡ (fun x : ℕ => n' * x / 3)^[m] 1 [MOD 3 ^ j] := by
  induction m with
  | zero => intro j n n' _; rfl
  | succ m ih =>
    intro j n n' h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : n ≡ n' [MOD 3 ^ ((j + 1) + m)] := by
      rw [show (j + 1) + m = j + (m + 1) by omega]; exact h
    have ih' := ih (j + 1) n n' h1
    have hn : n ≡ n' [MOD 3 ^ ((j + 1))] :=
      Nat.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) h
    have hp := Nat.ModEq.mul hn ih'
    apply div3_modEq
    rw [show 3 * 3 ^ j = 3 ^ (j + 1) by ring]
    exact hp

/-- Transfer a computed hit at a residue modulo 729 to the original orbit. -/
lemma reach (n m : ℕ) (hm : m ≤ 5)
    (h : ((fun x : ℕ => (n % 729) * x / 3)^[m] 1) % 3 = 0) :
    ∃ k : ℕ, ((OMA.S_oeis_a087677.g ((n : ℚ) / 3))^[k]
      ((n : ℚ) / 3)).den = 1 := by
  refine ⟨m, ?_⟩
  change ((fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[m] ((n : ℚ) / 3)).den = 1
  rw [OMA.R_oeis_a087677_R2.orbit_eq]
  apply OMA.R_oeis_a087677_R2.den_one
  have hmod : n ≡ n % 729 [MOD 3 ^ (1 + m)] := by
    have h729 : 3 ^ (1 + m) ∣ 729 := by
      rw [show (729 : ℕ) = 3 ^ 6 by norm_num]
      exact pow_dvd_pow 3 (by omega)
    exact Nat.ModEq.of_dvd h729 (Nat.mod_modEq n 729).symm
  have he := e_modEq m 1 n (n % 729) hmod
  unfold Nat.ModEq at he
  rw [pow_one] at he
  apply Dvd.dvd.mul_left
  omega

/-- Kernel computation of the residues reached within five steps. -/
lemma table : ∀ r < 729, r % 3 = 0 ∨
    ((fun x : ℕ => r * x / 3)^[1] 1) % 3 = 0 ∨
    ((fun x : ℕ => r * x / 3)^[2] 1) % 3 = 0 ∨
    ((fun x : ℕ => r * x / 3)^[3] 1) % 3 = 0 ∨
    ((fun x : ℕ => r * x / 3)^[4] 1) % 3 = 0 ∨
    ((fun x : ℕ => r * x / 3)^[5] 1) % 3 = 0 ∨
    r ∈ [4, 13, 34, 40, 61, 124, 193, 196, 202, 247, 256, 274, 277, 313, 328, 337, 385,
      439, 445, 448, 475, 517, 526, 547, 556, 571, 580, 610, 628, 679, 691, 718] ∨
    r ∈ [5, 17, 23, 167, 179, 197, 248, 251, 260, 275, 293, 314, 356, 359, 374, 413, 422,
      428, 440, 476, 494, 509, 518, 536, 557, 599, 602, 617, 653, 656, 671, 719] := by
  decide +kernel

lemma residual_split : ∀ r < 729,
    r ∈ [4, 13, 34, 40, 61, 124, 193, 196, 202, 247, 256, 274, 277, 313, 328, 337, 385,
      439, 445, 448, 475, 517, 526, 547, 556, 571, 580, 610, 628, 679, 691, 718] →
    r ∈ [4, 13, 34, 40, 61, 124, 193, 196, 202, 247, 256, 274, 277, 313, 328, 337] ∨
    r ∈ [385, 439, 445, 448, 475, 517, 526, 547, 556, 571, 580, 610, 628, 679, 691, 718] := by
  decide +kernel

lemma second_residues_not_one : ∀ r < 729,
    r ∈ [5, 17, 23, 167, 179, 197, 248, 251, 260, 275, 293, 314, 356, 359, 374, 413, 422,
      428, 440, 476, 494, 509, 518, 536, 557, 599, 602, 617, 653, 656, 671, 719] → r % 3 ≠ 1 := by
  decide +kernel

/-- An integer value of the original orbit gives an escaping power in the analytic formulation. -/
lemma escape_of_reach (n : ℕ) (hn : 7 ≤ n)
    (hreach : ∃ m : ℕ,
      ((OMA.S_oeis_a087677.g ((n : ℚ) / 3))^[m] ((n : ℚ) / 3)).den = 1) (C : ℝ)
    (hC1 : 1 ≤ ((n : ℝ) - 3) * (1 - C))
    (hC2 : ((n : ℝ) - 3) * (1 - C) ≤ 2) :
    ∃ k : ℕ, ∀ j : ℕ,
      ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k) < 1 ∨
      2 < ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k) := by
  by_contra no_escape
  push Not at no_escape
  choose e he using no_escape
  let r : ℕ → ℝ := fun k =>
    ((n : ℝ) - 3) * ((e k : ℝ) - C * ((n : ℝ) / 3) ^ k)
  change ∀ k, 1 ≤ r k ∧ r k ≤ 2 at he
  have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 3 := by linarith
  have ha : 2 < (n : ℝ) / 3 := by linarith
  have he0band := he 0
  simp only [r, pow_zero, mul_one] at he0band
  have he0 : e 0 = 1 := by
    by_cases hz : e 0 = 0
    · exfalso
      simp [hz] at he0band
      nlinarith only [he0band.1, hC2, hnR]
    by_contra hne
    have h2 : 2 ≤ e 0 := by omega
    have h2R : (2 : ℝ) ≤ (e 0 : ℝ) := by exact_mod_cast h2
    have hm := mul_le_mul_of_nonneg_left h2R hd.le
    nlinarith only [he0band.1, he0band.2, hC1, hC2, hm, hnR]
  have step (k : ℕ) :
      3 * e (k + 1) + 1 ≤ n * e k ∧ n * e k ≤ 3 * e (k + 1) + 2 := by
    have hrec : r (k + 1) =
        ((n : ℝ) - 3) * ((e (k + 1) : ℝ) - ((n : ℝ) / 3) * (e k : ℝ)) +
          ((n : ℝ) / 3) * r k := by
      dsimp only [r]
      rw [pow_succ]
      ring
    have hk := he k
    have hk1 := he (k + 1)
    rw [hrec] at hk1
    have hmul1 := mul_le_mul_of_nonneg_left hk.1 (le_of_lt (lt_trans (by norm_num) ha))
    have hmul2 := mul_le_mul_of_nonneg_left hk.2 (le_of_lt (lt_trans (by norm_num) ha))
    have hprod_high :
        ((n : ℝ) - 3) * ((e (k + 1) : ℝ) - ((n : ℝ) / 3) * (e k : ℝ)) < 0 := by
      nlinarith only [hk1.2, hmul1, ha]
    have hδhigh : (e (k + 1) : ℝ) - ((n : ℝ) / 3) * (e k : ℝ) < 0 := by
      by_contra hnot
      have hnonneg : 0 ≤ (e (k + 1) : ℝ) - ((n : ℝ) / 3) * (e k : ℝ) :=
        le_of_not_gt hnot
      have := mul_nonneg hd.le hnonneg
      linarith
    have hprod_low : 0 <
        ((n : ℝ) - 3) *
          ((e (k + 1) : ℝ) - ((n : ℝ) / 3) * (e k : ℝ) + 1) := by
      nlinarith only [hk1.1, hmul2, hnR]
    have hδlow : 0 < (e (k + 1) : ℝ) - ((n : ℝ) / 3) * (e k : ℝ) + 1 := by
      by_contra hnot
      have hnonpos : (e (k + 1) : ℝ) - ((n : ℝ) / 3) * (e k : ℝ) + 1 ≤ 0 :=
        le_of_not_gt hnot
      have := mul_nonpos_of_nonneg_of_nonpos hd.le hnonpos
      linarith
    have hreal1 : 3 * (e (k + 1) : ℝ) < (n : ℝ) * (e k : ℝ) := by
      nlinarith only [hδhigh]
    have hreal2 : (n : ℝ) * (e k : ℝ) < 3 * ((e (k + 1) : ℝ) + 1) := by
      nlinarith only [hδlow]
    have hnat1 : 3 * e (k + 1) < n * e k := by exact_mod_cast hreal1
    have hnat2 : n * e k < 3 * (e (k + 1) + 1) := by exact_mod_cast hreal2
    omega
  have heq (k : ℕ) : e (k + 1) = n * e k / 3 := by
    have hk := step k
    omega
  have heiter : ∀ k, e k = (fun x : ℕ => n * x / 3)^[k] 1 := by
    intro k
    induction k with
    | zero => simpa using he0
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact heq k
  obtain ⟨m, hm⟩ := hreach
  change ((fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[m] ((n : ℚ) / 3)).den = 1 at hm
  rw [OMA.R_oeis_a087677_R2.orbit_eq, ← heiter m] at hm
  have hdvd : 3 ∣ n * e m :=
    (Rat.den_div_natCast_eq_one_iff (n * e m) 3 (by norm_num)).1 hm
  obtain ⟨q, hq⟩ := hdvd
  have hs := step m
  have he' := heq m
  omega

theorem main : H1 → H2 → OMA.R_oeis_a087677_R2.H1 := by
  intro h1 h2 n hn hnmod C hC1 hC2
  refine escape_of_reach n hn ?_ C hC1 hC2
  have hr : n % 729 < 729 := Nat.mod_lt _ (by norm_num)
  rcases OMA.R_oeis_a087677_R2_H1_R1.table (n % 729) hr with
    h | h | h | h | h | h | h | h
  · refine ⟨0, ?_⟩
    change ((fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[0] ((n : ℚ) / 3)).den = 1
    rw [OMA.R_oeis_a087677_R2.orbit_eq]
    apply OMA.R_oeis_a087677_R2.den_one
    have hmod : n % 729 % 3 = n % 3 := Nat.mod_mod_of_dvd n (by norm_num)
    have hn3 : n % 3 = 0 := by omega
    simpa using Nat.dvd_of_mod_eq_zero hn3
  · exact OMA.R_oeis_a087677_R2_H1_R1.reach n 1 (by norm_num) h
  · exact OMA.R_oeis_a087677_R2_H1_R1.reach n 2 (by norm_num) h
  · exact OMA.R_oeis_a087677_R2_H1_R1.reach n 3 (by norm_num) h
  · exact OMA.R_oeis_a087677_R2_H1_R1.reach n 4 (by norm_num) h
  · exact OMA.R_oeis_a087677_R2_H1_R1.reach n 5 (by norm_num) h
  · rcases residual_split (n % 729) hr h with hmem | hmem
    · exact h1 n hn hmem
    · exact h2 n hn hmem
  · exfalso
    apply second_residues_not_one (n % 729) hr h
    have hmod : n % 729 % 3 = n % 3 := Nat.mod_mod_of_dvd n (by norm_num)
    omega

end OMA.R_oeis_a087677_R2_H1_R1
