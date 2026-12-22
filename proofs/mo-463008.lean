import OMAStatements.S_mo_463008

-- Problem: Are there infinitely many simple integral fusion rings of rank 4?
-- Statement: statements/mo-463008.lean (declaration OMA.S_mo_463008.main)

namespace Mo463008Family

open Matrix
open scoped BigOperators

private abbrev F := Fin 4

private def table (a b c d e f g h i j : ℤ) : F → F → F → ℤ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![0, 1, 0, 0; 1, a, b, c; 0, b, d, e; 0, c, e, f],
    !![0, 0, 1, 0; 0, b, d, e; 1, d, g, h; 0, e, h, i],
    !![0, 0, 0, 1; 0, c, e, f; 0, e, h, i; 1, f, i, j]]

set_option maxHeartbeats 1500000 in
private lemma table_assoc {a b c d e f g h i j : ℤ}
    (h1 : b^2 - a*d + d^2 + e^2 - b*g - c*h - 1 = 0)
    (h2 : e^2 - d*f - j*h + h^2 - g*i + i^2 - 1 = 0)
    (h3 : j*c - c^2 - e^2 + a*f - f^2 + b*i + 1 = 0)
    (h4 : c*d - b*e + e*g - d*h + f*h - e*i = 0)
    (h5 : b*c - a*e + d*e + e*f - b*h - c*i = 0)
    (h6 : j*e - c*e + b*f - e*h + d*i - f*i = 0)
    (u v w z : F) :
    ∑ t, table a b c d e f g h i j u v t * table a b c d e f g h i j t w z =
      ∑ t, table a b c d e f g h i j v w t * table a b c d e f g h i j u t z := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases z <;>
    simp [table, Fin.sum_univ_four] <;> nlinarith only [h1, h2, h3, h4, h5, h6]

private def pairSeq : ℕ → ℤ × ℤ
  | 0 => (3, 5)
  | n + 1 => ((pairSeq n).1 + (pairSeq n).2, (pairSeq n).1 + 2 * (pairSeq n).2)

private lemma pairSeq_bounds (n : ℕ) :
    3 ≤ (pairSeq n).1 ∧ (pairSeq n).1 ≤ (pairSeq n).2 ∧
    (pairSeq n).2 + 1 ≤ 2 * (pairSeq n).1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [pairSeq]
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma pairSeq_cassini (n : ℕ) :
    (pairSeq n).2 ^ 2 - (pairSeq n).1 * (pairSeq n).2 - (pairSeq n).1 ^ 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [pairSeq]
    linear_combination ih

private def fa (b c : ℤ) : ℤ := 1 + (b + c)^2 + (b + 2*c)^2 - b^2 - c^2
private def fd (b c : ℤ) : ℤ := (b + c)^2
private def fe (b c : ℤ) : ℤ := (b + c)*(b + 2*c)
private def ff (b c : ℤ) : ℤ := (b + 2*c)^2
private def fg (b c : ℤ) : ℤ := (b + c)^2*(2*b - c) + (b + 2*c) + 2*b + (b + 2*c)*b^2
private def fh (b c : ℤ) : ℤ := (b + c)*(b*(b + 2*c) - 1)
private def fi (b c : ℤ) : ℤ := (b + 2*c)*(c*(b + c) - 1)
private def fj (b c : ℤ) : ℤ := c*((b + 2*c)^2 - c*(b + c) + 2) + (b + 2*c)^2*(2*b - c) - (b + c)
private def fx (b c : ℤ) : ℤ := 1 + (b + c)^2 + (b + 2*c)^2
private def fy (b c : ℤ) : ℤ := b + (b + c)*(b*(b + c) + c*(b + 2*c))
private def fz (b c : ℤ) : ℤ := c + (b + 2*c)*(b*(b + c) + c*(b + 2*c))

private def fibTable (b c : ℤ) : F → F → F → ℤ :=
  table (fa b c) b c (fd b c) (fe b c) (ff b c) (fg b c) (fh b c) (fi b c) (fj b c)

private def fibDims (b c : ℤ) : F → ℤ := ![1, fx b c, fy b c, fz b c]

private lemma fibTable_assoc (b c : ℤ) (hc : c^2 - b*c - b^2 = 1) (u v w z : F) :
    ∑ t, fibTable b c u v t * fibTable b c t w z =
      ∑ t, fibTable b c v w t * fibTable b c u t z := by
  unfold fibTable
  apply table_assoc <;> simp only [fa, fd, fe, ff, fg, fh, fi, fj]
  · linear_combination (2*b^2 + 2*b*c + c^2 + 1) * hc
  · linear_combination
      (b^4 + 10*b^3*c + 26*b^2*c^2 - 5*b^2 + 23*b*c^3 - 15*b*c + 6*c^4 - 9*c^2 + 1) * hc
  · linear_combination (b^2 - 5*c^2 - 1) * hc
  · linear_combination (-3*(b+c)^2*(b+2*c)) * hc
  · ring
  · linear_combination (-(b+c)*(b+2*c)*(b+4*c)) * hc

private lemma fibDims_mul (b c : ℤ) (hc : c^2 - b*c - b^2 = 1) (i j : F) :
    ∑ k, fibTable b c i j k * fibDims b c k = fibDims b c i * fibDims b c j := by
  fin_cases i <;> fin_cases j <;> simp [fibTable, fibDims, table, Fin.sum_univ_four]
  all_goals simp only [fa, fd, fe, ff, fg, fh, fi, fj, fx, fy, fz]
  all_goals try ring1
  case «1».«1» => linear_combination (b^2+b*c-c^2-1) * hc
  case «2».«2» =>
    linear_combination
      (-3*b^4-12*b^3*c-21*b^2*c^2-2*b^2-18*b*c^3-2*b*c-6*c^4-c^2-1) * hc
  case «3».«3» =>
    linear_combination (-b^4-8*b^3*c-22*b^2*c^2+b^2-28*b*c^3-16*c^4-5*c^2-1) * hc

private lemma fib_positive (b c : ℤ) (hb : 3 ≤ b) (hbc : b ≤ c) (hc : c + 1 ≤ 2*b) :
    0 < fa b c ∧ 0 < fd b c ∧ 0 < fe b c ∧ 0 < ff b c ∧
    0 < fg b c ∧ 0 < fh b c ∧ 0 < fi b c ∧ 0 < fj b c := by
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hp : 0 < b + 2*c := by omega
  have hq : 0 < b + c := by omega
  have hd : 0 < 2*b - c := by omega
  have hbp : 0 < b*(b+2*c) - 1 := by
    nlinarith [mul_pos (show 0 < b-1 by omega) hp]
  have hcq : 0 < c*(b+c) - 1 := by
    nlinarith [mul_pos (show 0 < c-1 by omega) hq]
  have hj1 : 0 < (b+2*c)^2 - c*(b+c) + 2 := by
    nlinarith only [sq_nonneg b, sq_nonneg c, mul_nonneg hb0.le hc0.le]
  have hj2 : 0 ≤ (b+2*c)^2*(2*b-c-1) :=
    mul_nonneg (sq_nonneg _) (by omega)
  have hj3 : b + c ≤ (b+2*c)^2 := by
    nlinarith [mul_nonneg hp.le (show 0 ≤ b+2*c-1 by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fa
    nlinarith only [sq_nonneg b, sq_nonneg c, mul_nonneg hb0.le hc0.le]
  · unfold fd; positivity
  · unfold fe; positivity
  · unfold ff; positivity
  · unfold fg; positivity
  · unfold fh; positivity
  · unfold fi; positivity
  · unfold fj
    nlinarith only [mul_pos hc0 hj1, hj2, hj3]

private lemma table_symm (a b c d e f g h i j : ℤ) (u v w : F) :
    table a b c d e f g h i j v u w = table a b c d e f g h i j u v w := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> rfl

private lemma pairSeq_fst_strictMono : StrictMono (fun n => (pairSeq n).1) := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨hb, hbc, hc⟩ := pairSeq_bounds n
  simp only [pairSeq]
  omega

/-- The natural-number structure constants of the `n`-th ring of the family. -/
private def natTable (n : ℕ) : F → F → F → ℕ :=
  fun i j k => (fibTable (pairSeq n).1 (pairSeq n).2 i j k).toNat

private def natDims (n : ℕ) : F → ℕ :=
  fun i => (fibDims (pairSeq n).1 (pairSeq n).2 i).toNat

private lemma fibTable_nonneg (n : ℕ) (i j k : F) :
    0 ≤ fibTable (pairSeq n).1 (pairSeq n).2 i j k := by
  obtain ⟨hb, hbc, hc⟩ := pairSeq_bounds n
  obtain ⟨ha, hd, he, hf, hg, hh, hi, hj⟩ := fib_positive _ _ hb hbc hc
  have hb0 : 0 < (pairSeq n).1 := by omega
  have hc0 : 0 < (pairSeq n).2 := by omega
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [fibTable, table] <;> positivity

private lemma fibDims_pos (n : ℕ) (i : F) :
    0 < fibDims (pairSeq n).1 (pairSeq n).2 i := by
  obtain ⟨hb, hbc, hc⟩ := pairSeq_bounds n
  have hb0 : 0 < (pairSeq n).1 := by omega
  have hc0 : 0 < (pairSeq n).2 := by omega
  fin_cases i <;> simp [fibDims, fx, fy, fz] <;> positivity

private lemma natTable_cast (n : ℕ) (i j k : F) :
    ((natTable n i j k : ℕ) : ℤ) = fibTable (pairSeq n).1 (pairSeq n).2 i j k :=
  Int.toNat_of_nonneg (fibTable_nonneg n i j k)

private lemma natDims_cast (n : ℕ) (i : F) :
    ((natDims n i : ℕ) : ℤ) = fibDims (pairSeq n).1 (pairSeq n).2 i :=
  Int.toNat_of_nonneg (fibDims_pos n i).le

private lemma natTable_eq_iff (n : ℕ) (i j k : F) (m : ℕ) :
    natTable n i j k = m ↔ fibTable (pairSeq n).1 (pairSeq n).2 i j k = (m : ℤ) := by
  rw [← natTable_cast]
  exact Nat.cast_inj.symm

private lemma natTable_unit_left (n : ℕ) (j k : F) :
    natTable n 0 j k = if k = j then 1 else 0 := by
  rw [natTable_eq_iff]
  fin_cases j <;> fin_cases k <;> simp [fibTable, table]

private lemma natTable_unit_right (n : ℕ) (i k : F) :
    natTable n i 0 k = if k = i then 1 else 0 := by
  rw [natTable_eq_iff]
  fin_cases i <;> fin_cases k <;> simp [fibTable, table]

private lemma natTable_zero (n : ℕ) (i j : F) :
    natTable n i j 0 = if j = i then 1 else 0 := by
  rw [natTable_eq_iff]
  fin_cases i <;> fin_cases j <;> simp [fibTable, table]

private lemma natTable_symm (n : ℕ) (i j k : F) : natTable n j i k = natTable n i j k := by
  unfold natTable fibTable
  rw [table_symm]

private lemma natTable_assoc (n : ℕ) (i j l m : F) :
    ∑ k, natTable n i j k * natTable n k l m = ∑ k, natTable n j l k * natTable n i k m := by
  have h := fibTable_assoc _ _ (pairSeq_cassini n) i j l m
  have : ((∑ k, natTable n i j k * natTable n k l m : ℕ) : ℤ) =
      ((∑ k, natTable n j l k * natTable n i k m : ℕ) : ℤ) := by
    push_cast
    simp only [natTable_cast]
    exact h
  exact_mod_cast this

private lemma natDims_mul (n : ℕ) (i j : F) :
    natDims n i * natDims n j = ∑ k, natTable n i j k * natDims n k := by
  have h := fibDims_mul _ _ (pairSeq_cassini n) i j
  have : ((natDims n i * natDims n j : ℕ) : ℤ) =
      ((∑ k, natTable n i j k * natDims n k : ℕ) : ℤ) := by
    push_cast
    simp only [natTable_cast, natDims_cast]
    exact h.symm
  exact_mod_cast this

/-- Every square of a non-unit basis element involves every other basis element. -/
private lemma natTable_diag_ne_zero (n : ℕ) (i k : F) (hi : i ≠ 0) (hk : k ≠ i) :
    natTable n i i k ≠ 0 := by
  obtain ⟨hb, hbc, hc⟩ := pairSeq_bounds n
  obtain ⟨ha, hd, he, hf, hg, hh, hi', hj⟩ := fib_positive _ _ hb hbc hc
  have hb0 : 0 < (pairSeq n).1 := by omega
  have hc0 : 0 < (pairSeq n).2 := by omega
  intro h0
  rw [natTable_eq_iff] at h0
  revert h0
  fin_cases i <;> fin_cases k <;> simp_all [fibTable, table] <;> omega

private lemma natTable_injective : Function.Injective natTable := by
  intro m n h
  have h1 : natTable m 1 1 2 = natTable n 1 1 2 := by rw [h]
  have h2 : ((natTable m 1 1 2 : ℕ) : ℤ) = ((natTable n 1 1 2 : ℕ) : ℤ) := by rw [h1]
  rw [natTable_cast, natTable_cast] at h2
  have h3 : (pairSeq m).1 = (pairSeq n).1 := by
    simpa [fibTable, table] using h2
  exact pairSeq_fst_strictMono.injective h3

private lemma natTable_mem (n : ℕ) :
    natTable n ∈ OMA.S_mo_463008.simpleIntegralRankFour := by
  refine ⟨id, ⟨natTable_unit_left n, natTable_unit_right n, natTable_assoc n, fun _ => rfl,
    fun i j k => natTable_symm n i j k, fun i j => natTable_zero n i j⟩,
    ⟨natDims n, fun i => ?_, natDims_mul n⟩, ?_⟩
  · have := fibDims_pos n i
    rw [← natDims_cast] at this
    exact_mod_cast this
  · intro S h0 hmul _
    by_cases h : ∃ i ∈ S, i ≠ 0
    · obtain ⟨i, hiS, hi0⟩ := h
      right
      apply Finset.eq_univ_of_forall
      intro k
      by_cases hk : k = i
      · simpa [hk] using hiS
      exact hmul i hiS i hiS k (natTable_diag_ne_zero n i k hi0 hk)
    · left
      ext i
      simp only [Finset.mem_singleton]
      constructor
      · intro hi
        by_contra hne
        exact h ⟨i, hi, hne⟩
      · rintro rfl
        exact h0

theorem main_proof : OMA.S_mo_463008.simpleIntegralRankFour.Infinite :=
  Set.infinite_of_injective_forall_mem natTable_injective natTable_mem

end Mo463008Family

theorem OMA.solution : type_of% @OMA.S_mo_463008.main :=
  Mo463008Family.main_proof
