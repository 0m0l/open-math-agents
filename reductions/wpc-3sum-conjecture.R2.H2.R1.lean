import OMAReductions.R_wpc_3sum_conjecture_R2

/-!
# Reduction of `wpc-3sum-conjecture.R2.H2`

Eliminates both continuous real quantifiers (`ε : ℝ` and `C : ℝ`) and the degenerate empty
program from `wpc-3sum-conjecture.R2.H2`:
1. Discharges `prog = []` unconditionally via the explicit 3-element witness `arr = ![-1, 0, 1]`
   (injective, `HasThreeSum 3 arr`, bounded by `2^(w-2)` for `w ≥ 6`, while `step w []` never
   modifies `regs 0 = 0`).
2. Quantizes the subquadratic saving `ε ∈ (0, 1]` to `1 / (m + 2)` (`m : ℕ`) and absorbs the
   multiplicative constant `C > 0` into an eventual threshold `N ≥ 3` (`C * n^(2 - ε) ≤ n^(2 - 1/(m+2))`
   for all `n ≥ N`).
3. Splits the remaining `prog ≠ []`, `C`-free, quantized programs cleanly into two disjoint
   instruction classes:
   - `H1`: programs without `mul`/`div`/`mod` instructions, and
   - `H2`: programs containing at least one `mul`/`div`/`mod` instruction.
-/

namespace OMA.R_wpc_3sum_conjecture_R2_H2_R1

open OMA.S_wpc_3sum_conjecture

private lemma step_nil_regs_zero (w : ℕ) :
    ∀ (t : ℕ) (st : State), st.regs 0 = 0 → ((step w [])^[t] st).regs 0 = 0
  | 0, st, h0 => h0
  | t + 1, st, h0 => by
      rw [Function.iterate_succ_apply]
      apply step_nil_regs_zero w t
      unfold step
      split_ifs <;> simp [h0]

private lemma prog_ne_nil_of_valid {ε : ℝ} {prog : List Instr}
    (hprog : ∀ cWord : ℕ, 2 ≤ cWord → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (arr : Fin n → ℤ),
        3 ≤ n → Function.Injective arr →
        let w := cWord * (Nat.log2 n + 2)
        (∀ i : Fin n, |arr i| < (2 ^ (w - 2) : ℤ)) →
        ∃ t : ℕ, (t : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) - ε) ∧
          let final := (step w prog)^[t] (initState w n arr)
          final.halted = true ∧ ((final.regs 0 ≠ 0) ↔ HasThreeSum n arr)) :
    prog ≠ [] := by
  intro hnil
  subst hnil
  obtain ⟨C, _, hC⟩ := hprog 2 le_rfl
  let arr : Fin 3 → ℤ := ![-1, 0, 1]
  have hinj : Function.Injective arr := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [arr] at hab ⊢
  have hlog : Nat.log2 3 = 1 := by decide
  have hw_eq : 2 * (Nat.log2 3 + 2) = 6 := by rw [hlog]
  have hbd : ∀ i : Fin 3, |arr i| < (2 ^ (2 * (Nat.log2 3 + 2) - 2) : ℤ) := by
    rw [hw_eq]
    intro i
    fin_cases i <;> decide
  obtain ⟨t, _, _, hiff⟩ := hC 3 arr le_rfl hinj hbd
  have hhas : HasThreeSum 3 arr :=
    ⟨0, 1, 2, by decide, by decide, by decide, by decide⟩
  have hne : ((step (2 * (Nat.log2 3 + 2)) [])^[t] (initState (2 * (Nat.log2 3 + 2)) 3 arr)).regs 0 ≠ 0 :=
    hiff.mpr hhas
  exact hne (step_nil_regs_zero _ t _ rfl)

private lemma absorb_const_into_threshold {ε C : ℝ} {k : ℕ}
    (hk : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < ε / 2) :
    ∃ N : ℕ, 3 ≤ N ∧
      ∀ n : ℕ, N ≤ n →
        C * (n : ℝ) ^ ((2 : ℝ) - ε) ≤ (n : ℝ) ^ ((2 : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hk_lt : 1 / ((k + 2 : ℕ) : ℝ) < ε / 2 := by
    have hle : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      gcongr
      omega
    exact lt_of_le_of_lt hle hk
  have hgap : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) < ε - 1 / ((k + 2 : ℕ) : ℝ) := by linarith
  obtain ⟨B, hB⟩ := exists_nat_gt (max C 1)
  have hCB : C < (B : ℝ) := lt_of_le_of_lt (le_max_left C 1) hB
  refine ⟨max 3 (B ^ (k + 2)), le_max_left _ _, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hBn : (B ^ (k + 2) : ℝ) ≤ (n : ℝ) := by
    have hnat : B ^ (k + 2) ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast hnat
  have hC_le : C ≤ (n : ℝ) ^ (ε - 1 / ((k + 2 : ℕ) : ℝ)) := by
    have h1 : ((B : ℝ) ^ (k + 2)) ^ (1 / ((k + 2 : ℕ) : ℝ)) ≤
        (n : ℝ) ^ (1 / ((k + 2 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hBn (by positivity)
    rw [← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ B)] at h1
    have hmul1 : ((k + 2 : ℕ) : ℝ) * (1 / ((k + 2 : ℕ) : ℝ)) = 1 :=
      mul_one_div_cancel hk_pos.ne'
    rw [hmul1, Real.rpow_one] at h1
    have hmono := Real.rpow_le_rpow_of_exponent_le hn_ge1 hgap.le
    exact (hCB.le.trans h1).trans hmono
  calc
    C * (n : ℝ) ^ ((2 : ℝ) - ε)
        ≤ (n : ℝ) ^ (ε - 1 / ((k + 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((2 : ℝ) - ε) :=
          mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ ((ε - 1 / ((k + 2 : ℕ) : ℝ)) + ((2 : ℝ) - ε)) :=
          (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ ((2 : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by congr 1; ring

/-- No nonempty word-RAM program avoiding `mul`/`div`/`mod` instructions solves 3SUM in
`n ^ (2 - 1 / (m + 2))` steps for all sufficiently large `n`. -/
def H1 : Prop :=
  ¬ ∃ (m : ℕ) (prog : List Instr), prog ≠ [] ∧
      (∀ ins ∈ prog, (∀ d a b, ins ≠ .mul d a b) ∧
        (∀ d a b, ins ≠ .div d a b) ∧ (∀ d a b, ins ≠ .mod d a b)) ∧
      ∀ cWord : ℕ, 2 ≤ cWord → ∃ N : ℕ, 3 ≤ N ∧
        ∀ (n : ℕ) (arr : Fin n → ℤ),
          N ≤ n → Function.Injective arr →
          let w := cWord * (Nat.log2 n + 2)
          (∀ i : Fin n, |arr i| < (2 ^ (w - 2) : ℤ)) →
          ∃ t : ℕ,
            (t : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) ∧
            let final := (step w prog)^[t] (initState w n arr)
            final.halted = true ∧ ((final.regs 0 ≠ 0) ↔ HasThreeSum n arr)

/-- No nonempty word-RAM program containing at least one `mul`/`div`/`mod` instruction solves
3SUM in `n ^ (2 - 1 / (m + 2))` steps for all sufficiently large `n`. -/
def H2 : Prop :=
  ¬ ∃ (m : ℕ) (prog : List Instr), prog ≠ [] ∧
      (∃ ins ∈ prog, (∃ d a b, ins = .mul d a b) ∨
        (∃ d a b, ins = .div d a b) ∨ (∃ d a b, ins = .mod d a b)) ∧
      ∀ cWord : ℕ, 2 ≤ cWord → ∃ N : ℕ, 3 ≤ N ∧
        ∀ (n : ℕ) (arr : Fin n → ℤ),
          N ≤ n → Function.Injective arr →
          let w := cWord * (Nat.log2 n + 2)
          (∀ i : Fin n, |arr i| < (2 ^ (w - 2) : ℤ)) →
          ∃ t : ℕ,
            (t : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) ∧
            let final := (step w prog)^[t] (initState w n arr)
            final.halted = true ∧ ((final.regs 0 ≠ 0) ↔ HasThreeSum n arr)

theorem main : H1 → H2 → OMA.R_wpc_3sum_conjecture_R2.H2 := by
  intro hnomul hmul
  rintro ⟨ε, prog, hε_pos, _, hprog⟩
  have hne : prog ≠ [] := prog_ne_nil_of_valid hprog
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε_pos)
  have hquant : ∀ cWord : ℕ, 2 ≤ cWord → ∃ N : ℕ, 3 ≤ N ∧
      ∀ (n : ℕ) (arr : Fin n → ℤ),
        N ≤ n → Function.Injective arr →
        let w := cWord * (Nat.log2 n + 2)
        (∀ i : Fin n, |arr i| < (2 ^ (w - 2) : ℤ)) →
        ∃ t : ℕ,
          (t : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) ∧
          let final := (step w prog)^[t] (initState w n arr)
          final.halted = true ∧ ((final.regs 0 ≠ 0) ↔ HasThreeSum n arr) := by
    intro cWord hcWord
    obtain ⟨C, _, hC⟩ := hprog cWord hcWord
    have hk' : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < ε / 2 := by exact_mod_cast hk
    obtain ⟨N', hN'3, hN'⟩ := absorb_const_into_threshold (C := C) hk'
    refine ⟨N', hN'3, fun n arr hn hinj hbd => ?_⟩
    obtain ⟨t, ht, hfinal⟩ := hC n arr (le_trans hN'3 hn) hinj hbd
    exact ⟨t, ht.trans (hN' n hn), hfinal⟩
  by_cases hhas : ∃ ins ∈ prog, (∃ d a b, ins = .mul d a b) ∨
      (∃ d a b, ins = .div d a b) ∨ (∃ d a b, ins = .mod d a b)
  · exact hmul ⟨k, prog, hne, hhas, hquant⟩
  · refine hnomul ⟨k, prog, hne, ?_, hquant⟩
    intro ins hins
    refine ⟨fun d a b h => hhas ⟨ins, hins, Or.inl ⟨d, a, b, h⟩⟩,
      fun d a b h => hhas ⟨ins, hins, Or.inr (Or.inl ⟨d, a, b, h⟩)⟩,
      fun d a b h => hhas ⟨ins, hins, Or.inr (Or.inr ⟨d, a, b, h⟩)⟩⟩

end OMA.R_wpc_3sum_conjecture_R2_H2_R1
