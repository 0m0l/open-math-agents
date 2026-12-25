import OMAReductions.R_oeis_a159629_R1_H2_R1

-- Credit: @billylubanski
open OMA.S_oeis_a159629

-- Scaling proof by @Geespe, adapted from @anywheredoor.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a159629.R1.lean#L26-L96 (via LTS Wiki)
private theorem represents_four (n : ℕ) : (∃ f : Fin 4 → ℕ, ∑ i, (f i)^2 = n) := by
  obtain ⟨a, b, d, e, h⟩ := Nat.sum_four_squares n
  refine ⟨![a, b, d, e], ?_⟩
  simpa [Fin.sum_univ_succ, Nat.add_assoc] using h

private theorem represents_c (n : ℕ) : (∃ f : Fin (c n) → ℕ, ∑ i, (f i)^2 = n) := by
  exact @Nat.sInf_mem {k : ℕ | (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)} ⟨4, represents_four n⟩

private theorem c_le {n k : ℕ} (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)) : c n ≤ k :=
  Nat.sInf_le h

private theorem c_le_four (n : ℕ) : c n ≤ 4 := c_le (represents_four n)

private theorem sq_mod_four (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  rw [show a = 2 * (a / 2) + a % 2 by omega]
  generalize a / 2 = b
  have hg : (2 * b + a % 2) ^ 2 = 4 * (b ^ 2 + b * (a % 2)) + (a % 2)^2 := by ring
  rw [hg]
  have hm : a % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 2 <;> omega

private theorem sum_sq_mod_four (k : ℕ) (f : Fin k → ℕ) :
    (∑ i, (f i) ^ 2) % 4 = (∑ i, f i % 2) % 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Nat.add_mod, Nat.add_mod (f 0 % 2)]
    rw [sq_mod_four, ih]
    have : f 0 % 2 < 4 := by omega
    rw [Nat.mod_eq_of_lt this]

private theorem represents_scale_up {n k : ℕ} (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)) : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = (4*n)) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => 2 * f i, ?_⟩
  simp only [mul_pow]
  norm_num
  rw [← Finset.mul_sum, hf]

private theorem represents_scale_down {n k : ℕ} (hk : k < 4) (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = (4*n))) :
    (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n) := by
  obtain ⟨f, hf⟩ := h
  have hle : (∑ i, f i % 2) ≤ k := by
    calc
      (∑ i, f i % 2) ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun _ _ => by omega
      _ = k := by simp
  have hz : (∑ i, f i % 2) % 4 = 0 := by
    rw [← sum_sq_mod_four, hf]
    omega
  have hzero : (∑ i, f i % 2) = 0 := by omega
  have heven (i : Fin k) : f i % 2 = 0 := by
    have hterm := Finset.single_le_sum (f := fun i => f i % 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨fun i => f i / 2, ?_⟩
  have hsum : (∑ i, (f i) ^ 2) = 4 * ∑ i, (f i / 2) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hdiv : f i = 2 * (f i / 2) := by have := heven i; omega
    nth_rw 1 [hdiv]
    ring
  rw [hsum] at hf
  change (∑ i, (f i / 2) ^ 2) = n
  omega

private theorem c_four_mul (n : ℕ) : c (4*n) = c n := by
  refine le_antisymm (c_le (represents_scale_up (represents_c n))) ?_

  by_cases h : c (4*n) < 4
  · exact c_le (represents_scale_down h (represents_c (4*n)))
  · exact (c_le_four n).trans (by omega)

private theorem arithmetic : OMA.R_oeis_a159629_R1_H2_R1.H2 := by
  refine ⟨c_four_mul, ?_⟩
  intro x hx
  constructor
  · intro hc
    have rep := represents_c x
    rw [hc] at rep
    obtain ⟨f, hf⟩ := rep
    exact ⟨f 0, by simpa using hf.symm⟩
  · rintro ⟨r, hr⟩
    have hle : c x ≤ 1 := c_le ⟨fun _ => r, by simpa using hr.symm⟩
    have hne : c x ≠ 0 := by
      intro hz
      have rep := represents_c x
      rw [hz] at rep
      obtain ⟨f, hf⟩ := rep
      simp at hf
      omega
    omega

-- The witness was found by backwards matching. Its validity is checked
-- below from the definition of c, without Legendre's three-square theorem.
namespace OMA.SquareCrossing
open OMA.S_oeis_a159629

private def addSquares (bits : ℕ) : ℕ → ℕ
  | 0 => bits
  | a+1 => addSquares bits a ||| (bits <<< (a+1)^2)

private theorem addSquares_spec (bits m n : ℕ) :
    (addSquares bits m).testBit n = true ↔
      ∃ a ≤ m, a^2 ≤ n ∧ bits.testBit (n-a^2) = true := by
  induction m with
  | zero => simp [addSquares]
  | succ m ih =>
    rw [addSquares, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨a, ha, h⟩ | h)
      · exact ⟨a, ha.trans (Nat.le_succ _), h⟩
      · exact ⟨m+1, le_rfl, h⟩
    · rintro ⟨a, ha, h⟩
      rcases lt_or_eq_of_le ha with hl|rfl
      · exact Or.inl ⟨a, by omega, h⟩
      · exact Or.inr h

private def table : ℕ → ℕ
  | 0 => 1
  | k+1 => addSquares (table k) 95

private theorem table_spec (k n : ℕ) (hn : n ≤ 9025) :
    (table k).testBit n = true ↔ ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n := by
  induction k generalizing n with
  | zero =>
    rw [table, show 1 = (2 : ℕ)^0 by decide, Nat.testBit_two_pow]
    simp
  | succ k ih =>
    rw [table, addSquares_spec]
    constructor
    · rintro ⟨a, _, hle, hbit⟩
      obtain ⟨f, hf⟩ := (ih (n-a^2) (by omega)).mp hbit
      refine ⟨Fin.cons a f, ?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hf]
      omega
    · rintro ⟨f, hf⟩
      rw [Fin.sum_univ_succ] at hf
      have hb : (f 0)^2 ≤ 9025 := by omega
      refine ⟨f 0, by nlinarith, by omega, (ih _ (by omega)).mpr ?_⟩
      refine ⟨fun i => f i.succ, ?_⟩
      change (∑ i : Fin k, (f i.succ)^2) = n - (f 0)^2
      omega

private theorem rep (x : ℕ) : ∃ f : Fin (c x) → ℕ, ∑ i, (f i)^2 = x := by
  obtain ⟨a,b,d,e,h⟩ := Nat.sum_four_squares x
  exact @Nat.sInf_mem {k : ℕ | ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = x}
    ⟨4, ![a,b,d,e], by simpa [Fin.sum_univ_succ, Nat.add_assoc] using h⟩

private theorem bits_le (x y : ℕ) (hx : x ≤ 9025) (hy : y ≤ 9025)
    (he : ∀ k : Fin 4, (table k).testBit x = (table k).testBit y) : c x ≤ c y := by
  by_cases h : c y < 4
  · have hy' := (table_spec _ _ hy).mpr (rep y)
    have hx' := (he ⟨c y,h⟩).trans hy'
    exact Nat.sInf_le ((table_spec _ _ hx).mp hx')
  · obtain ⟨a,b,d,e,h4⟩ := Nat.sum_four_squares x
    have hle : c x ≤ 4 := Nat.sInf_le (show 4 ∈ {k : ℕ | ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = x}
      from ⟨![a,b,d,e], by simpa [Fin.sum_univ_succ, Nat.add_assoc] using h4⟩)
    omega

private def positions : List ℕ := [8836, 8842, 8843, 8844, 8845, 8846, 8847, 8852, 8856, 8857, 8858, 8859, 8861, 8862, 8863, 8868, 8869, 8870, 8873, 8874, 8877, 8878, 8879, 8881, 8883, 8885, 8891, 8892, 8893, 8894, 8895, 8898, 8899, 8901, 8902, 8904, 8906, 8910, 8911, 8912, 8914, 8917, 8922, 8923, 8925, 8926, 8927, 8932, 8933, 8936, 8937, 8938, 8940, 8942, 8944, 8950, 8952, 8953, 8955, 8956, 8957, 8958, 8959, 8961, 8962, 8966, 8968, 8969, 8972, 8974, 8975, 8979, 8980, 8982, 8984, 8985, 8986, 8987, 8988, 8991, 8998, 9001, 9003, 9004, 9005, 9006, 9007, 9012, 9013, 9018, 9019, 9020, 9021, 9022, 9023, 9025]
private def walk (i : ℕ) := positions[i-2209]?.getD 0

set_option maxHeartbeats 2400000 in
private theorem checked : ∀ j : Fin 95,
    walk (2209+j.val) < walk (2209+j.val+1) ∧ walk (2209+j.val+1) ≤ 9025 ∧
    ∀ k : Fin 4, (table k).testBit (walk (2209+j.val+1)) = (table k).testBit (2209+j.val+1) := by
  decide +kernel

theorem crossing : ∃ g : ℕ → ℕ, (2*47)^2 ≤ g (47^2) ∧ g ((47+1)^2) ≤ (2*47+1)^2 ∧
    ∀ i, 47^2 ≤ i → i < (47+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1) := by
  refine ⟨walk, by decide +kernel, by decide +kernel, ?_⟩
  intro i hi hi'
  have h := checked ⟨i-2209, by omega⟩
  change walk (2209+(i-2209)) < walk (2209+(i-2209)+1) ∧ _ at h
  rw [show 2209+(i-2209) = i by omega] at h
  obtain ⟨hstep, hle, he⟩ := h
  exact ⟨hstep, le_antisymm (bits_le _ _ hle (by omega) he)
    (bits_le _ _ (by omega) hle fun k => (he k).symm)⟩

/-- It now suffices to settle the two universal interval tests from k=48 on.
The crossover at k=47 has been checked in the kernel. -/
theorem obstruction_from_48
    (full : ∀ k > 47, ∃ g : ℕ → ℕ, (2*k-1)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (2*k+1)^2 ∧
      ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1))
    (short : ∀ k > 47, ¬ ∃ g : ℕ → ℕ, (2*k)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (2*k+1)^2 ∧
      ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) :
    ¬ (∀ m : ℕ, 2 < m → ∃ N : ℕ, ∀ n : ℕ, N < n →
      seq (m ^ 2) (n - 1) = seq 4 (n - 1)) :=
  OMA.R_oeis_a159629_R1_H2_R1.last_short_block arithmetic 47 (by decide) crossing full short

end OMA.SquareCrossing

theorem OMA.solution : OMA.R_oeis_a159629_R1_H2_R1.H2 := arithmetic