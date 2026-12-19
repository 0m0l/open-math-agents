import OMAStatements.S_wpc_3sum_conjecture

-- Reduction wpc-3sum-conjecture.R1 of wpc-3sum-conjecture
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
3SUM Conjecture: Unconditional Sublinear Word-RAM Lower Bound and Two-Regime Exponent Split

This reduction establishes two unconditional machine-level results for the unit-cost word-RAM
model in `OMA.S_wpc_3sum_conjecture` and splits the remaining exponent range `0 < ε ≤ 1`:

1. **Halting idempotence and halting-time uniqueness (`step_of_halted`, `halted_unique`)**:
   once a word-RAM configuration has `halted = true`, all subsequent steps are stationary, so any
   two halting step counts `t₁, t₂` from the same initial state yield identical final machine
   configurations.
2. **Unconditional `Ω(n)` word-RAM lower bound ruling out `1 < ε` (`no_sublinear_3sum`)**:
   for every `1 < ε`, specializing `cWord = 2` at sufficiently large `n ≥ 6` forces any step bound
   `t ≤ C * n ^ (2 - ε)` to satisfy `t < n - 2`. On the injective odd input `arr i = 2 * i + 1`
   (which has no 3SUM triple since the sum of three odd integers is odd), the machine inspects at
   most `t < n - 2` memory cells in `{3, ..., n}`, leaving some index `m ∈ [2, n)` unread.
   Perturbing `arr` at `m` to `-4` creates the 3SUM triple `1 + 3 + (-4) = 0` at distinct indices
   `0, 1, m` while preserving the machine trace through step `t`, contradicting halting-time
   uniqueness.
3. **Two-regime exponent split (`0 < ε ≤ 1`)**:
   - `H1`: intermediate-to-linear exponent range `1 / 2 ≤ ε ≤ 1` (`O(n)` to `O(n ^ (3 / 2))`).
   - `H2`: near-quadratic exponent range `0 < ε < 1 / 2` (`O(n ^ (3 / 2))` to `O(n ^ (2 - ε))`).
-/

namespace OMA.R_wpc_3sum_conjecture_R1

open OMA.S_wpc_3sum_conjecture
open scoped Classical

private lemma step_of_halted {w : ℕ} {prog : List Instr} {st : State}
    (h : st.halted = true) : step w prog st = st := by
  simp [step, h]

private lemma iterate_step_of_halted {w : ℕ} {prog : List Instr} {st : State}
    (h : st.halted = true) (k : ℕ) : (step w prog)^[k] st = st := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step_of_halted h]

private lemma iterate_add_of_halted {w : ℕ} {prog : List Instr} {st₀ : State} {t k : ℕ}
    (ht : ((step w prog)^[t] st₀).halted = true) :
    (step w prog)^[t + k] st₀ = (step w prog)^[t] st₀ := by
  rw [Nat.add_comm, Function.iterate_add_apply, iterate_step_of_halted ht]

private lemma halted_unique {w : ℕ} {prog : List Instr} {st₀ : State} {t₁ t₂ : ℕ}
    (h₁ : ((step w prog)^[t₁] st₀).halted = true)
    (h₂ : ((step w prog)^[t₂] st₀).halted = true) :
    (step w prog)^[t₁] st₀ = (step w prog)^[t₂] st₀ := by
  rcases le_total t₁ t₂ with hle | hle
  · have heq : t₂ = t₁ + (t₂ - t₁) := (Nat.add_sub_of_le hle).symm
    rw [heq, iterate_add_of_halted h₁]
  · have heq : t₁ = t₂ + (t₁ - t₂) := (Nat.add_sub_of_le hle).symm
    rw [heq, iterate_add_of_halted h₂]

private lemma step_agree_away {w : ℕ} {prog : List Instr} {st₁ st₂ : State} {bad : ℕ}
    (hpc : st₁.pc = st₂.pc)
    (hregs : st₁.regs = st₂.regs)
    (hhalted : st₁.halted = st₂.halted)
    (hmem : ∀ addr : ℕ, addr ≠ bad → st₁.mem addr = st₂.mem addr)
    (hnoload : ∀ d a : ℕ, prog[st₁.pc]? = some (.loadMem d a) → st₁.regs a ≠ bad) :
    (step w prog st₁).pc = (step w prog st₂).pc ∧
    (step w prog st₁).regs = (step w prog st₂).regs ∧
    (step w prog st₁).halted = (step w prog st₂).halted ∧
    (∀ addr : ℕ, addr ≠ bad → (step w prog st₁).mem addr = (step w prog st₂).mem addr) := by
  cases hhalt : st₁.halted
  · have hhalt₂ : st₂.halted = false := hhalted.symm.trans hhalt
    unfold step
    rw [hhalt, hhalt₂, ← hpc, ← hregs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hprog : prog[st₁.pc]? with
    | none => exact ⟨rfl, rfl, rfl, hmem⟩
    | some instr =>
      cases instr with
      | halt => exact ⟨rfl, rfl, rfl, hmem⟩
      | loadConst _ _ => exact ⟨rfl, rfl, rfl, hmem⟩
      | move _ _ => exact ⟨rfl, rfl, rfl, hmem⟩
      | loadMem d a =>
        have hm : st₁.mem (st₁.regs a) = st₂.mem (st₁.regs a) :=
          hmem (st₁.regs a) (hnoload d a hprog)
        dsimp only
        rw [hm]
        exact ⟨rfl, rfl, rfl, hmem⟩
      | storeMem _ _ =>
        refine ⟨rfl, rfl, rfl, ?_⟩
        intro addr haddr
        simp only [setMem, Function.update_apply]
        split_ifs with heq
        · rfl
        · exact hmem addr haddr
      | add _ _ _ => exact ⟨rfl, rfl, rfl, hmem⟩
      | sub _ _ _ => exact ⟨rfl, rfl, rfl, hmem⟩
      | mul _ _ _ => exact ⟨rfl, rfl, rfl, hmem⟩
      | div _ _ _ => exact ⟨rfl, rfl, rfl, hmem⟩
      | mod _ _ _ => exact ⟨rfl, rfl, rfl, hmem⟩
      | bitAnd _ _ _ => exact ⟨rfl, rfl, rfl, hmem⟩
      | bitOr _ _ _ => exact ⟨rfl, rfl, rfl, hmem⟩
      | bitXor _ _ _ => exact ⟨rfl, rfl, rfl, hmem⟩
      | shl _ _ _ => exact ⟨rfl, rfl, rfl, hmem⟩
      | shr _ _ _ => exact ⟨rfl, rfl, rfl, hmem⟩
      | jz _ _ => exact ⟨rfl, rfl, rfl, hmem⟩
      | jlt _ _ _ => exact ⟨rfl, rfl, rfl, hmem⟩
      | jmp _ => exact ⟨rfl, rfl, rfl, hmem⟩
  · have hhalt₂ : st₂.halted = true := hhalted.symm.trans hhalt
    rw [step_of_halted hhalt, step_of_halted hhalt₂]
    exact ⟨hpc, hregs, hhalted, hmem⟩

private lemma iterate_step_agree_away {w : ℕ} {prog : List Instr}
    {st₁ st₂ : State} {bad : ℕ} (t : ℕ)
    (hinit : st₁.pc = st₂.pc ∧ st₁.regs = st₂.regs ∧ st₁.halted = st₂.halted ∧
      ∀ addr : ℕ, addr ≠ bad → st₁.mem addr = st₂.mem addr)
    (hnoload : ∀ s : ℕ, s < t → ∀ d a : ℕ,
      prog[((step w prog)^[s] st₁).pc]? = some (.loadMem d a) →
      ((step w prog)^[s] st₁).regs a ≠ bad) :
    ((step w prog)^[t] st₁).pc = ((step w prog)^[t] st₂).pc ∧
    ((step w prog)^[t] st₁).regs = ((step w prog)^[t] st₂).regs ∧
    ((step w prog)^[t] st₁).halted = ((step w prog)^[t] st₂).halted ∧
    (∀ addr : ℕ, addr ≠ bad →
      ((step w prog)^[t] st₁).mem addr = ((step w prog)^[t] st₂).mem addr) := by
  induction t with
  | zero => exact hinit
  | succ t ih =>
    have hprev := ih (fun s hs => hnoload s (Nat.lt_succ_of_lt hs))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step_agree_away hprev.1 hprev.2.1 hprev.2.2.1 hprev.2.2.2
      (hnoload t (Nat.lt_succ_self t))

private lemma exists_large_n_sublinear {ε C : ℝ} (hε : 1 < ε) (hC : 0 < C) :
    ∃ n : ℕ, 6 ≤ n ∧ ∀ t : ℕ, (t : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) - ε) → t < n - 2 := by
  set δ : ℝ := ε - 1
  have hδ : 0 < δ := sub_pos.mpr hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.cast_zero] at hk
    linarith [one_div_pos.mpr hδ]
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * C)
  set M : ℕ := max M₀ 6
  have hM6 : 6 ≤ M := le_max_right M₀ 6
  have hMC : 2 * C < (M : ℝ) :=
    lt_of_lt_of_le hM₀ (Nat.cast_le.mpr (le_max_left M₀ 6))
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (show 1 ≤ M by omega)
  set n : ℕ := M ^ k
  have hn6 : 6 ≤ n := by
    calc 6 = 6 ^ 1 := (pow_one 6).symm
      _ ≤ M ^ 1 := Nat.pow_le_pow_left hM6 1
      _ ≤ M ^ k := Nat.pow_le_pow_right (by omega) hk1
  have hndelta : 2 * C < (n : ℝ) ^ δ := by
    have hpow : (n : ℝ) ^ δ = (M : ℝ) ^ ((k : ℝ) * δ) := by
      dsimp [n]
      rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg M)]
    have hle : (M : ℝ) ≤ (M : ℝ) ^ ((k : ℝ) * δ) := by
      have hkδ : (1 : ℝ) ≤ (k : ℝ) * δ := le_of_lt ((div_lt_iff₀ hδ).mp hk)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM1 hkδ
    linarith
  refine ⟨n, hn6, ?_⟩
  intro t ht
  by_contra hge
  have htn : n - 2 ≤ t := by omega
  have hn_real6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsub_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
  have htn_real : (n : ℝ) - 2 ≤ (t : ℝ) := by
    rw [← hsub_cast]
    exact Nat.cast_le.mpr htn
  have hnt : (n : ℝ) / 2 < (t : ℝ) := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos δ
  have hprod_le : (t : ℝ) * (n : ℝ) ^ δ ≤ C * (n : ℝ) := by
    have h1 : (t : ℝ) * (n : ℝ) ^ δ ≤ (C * (n : ℝ) ^ ((2 : ℝ) - ε)) * (n : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_right ht (le_of_lt hrpow_pos)
    have h2 : (n : ℝ) ^ ((2 : ℝ) - ε) * (n : ℝ) ^ δ = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      have hexp : (2 : ℝ) - ε + δ = 1 := by
        dsimp [δ]
        ring
      rw [hexp, Real.rpow_one]
    calc (t : ℝ) * (n : ℝ) ^ δ
        ≤ (C * (n : ℝ) ^ ((2 : ℝ) - ε)) * (n : ℝ) ^ δ := h1
      _ = C * ((n : ℝ) ^ ((2 : ℝ) - ε) * (n : ℝ) ^ δ) := by ring
      _ = C * (n : ℝ) := by rw [h2]
  have hprod_gt : C * (n : ℝ) < (t : ℝ) * (n : ℝ) ^ δ := by
    have hstep1 : ((n : ℝ) / 2) * (2 * C) < (t : ℝ) * (2 * C) :=
      mul_lt_mul_of_pos_right hnt (by linarith)
    have hstep2 : (t : ℝ) * (2 * C) < (t : ℝ) * (n : ℝ) ^ δ :=
      mul_lt_mul_of_pos_left hndelta ht_pos
    calc C * (n : ℝ) = ((n : ℝ) / 2) * (2 * C) := by ring
      _ < (t : ℝ) * (2 * C) := hstep1
      _ < (t : ℝ) * (n : ℝ) ^ δ := hstep2
  linarith

private lemma two_mul_lt_word_bound (n : ℕ) :
    2 * n < 2 ^ (2 * (Nat.log2 n + 2) - 2) := by
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : 2 * n < 2 ^ (Nat.log2 n + 2) := by
    rw [pow_succ']
    omega
  have hexp : Nat.log2 n + 2 ≤ 2 * (Nat.log2 n + 2) - 2 := by omega
  exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hexp)

private lemma no_sublinear_3sum {ε : ℝ} {prog : List Instr} (hε : 1 < ε)
    (halg : ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (arr : Fin n → ℤ),
        3 ≤ n →
        Function.Injective arr →
        let w := 2 * (Nat.log2 n + 2)
        (∀ i : Fin n, |arr i| < (2 ^ (w - 2) : ℤ)) →
        ∃ t : ℕ,
          (t : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) - ε) ∧
          let final := (step w prog)^[t] (initState w n arr)
          final.halted = true ∧
          ((final.regs 0 ≠ 0) ↔ HasThreeSum n arr)) : False := by
  obtain ⟨C, hC, hrun⟩ := halg
  obtain ⟨n, hn6, ht_lt⟩ := exists_large_n_sublinear hε hC
  let w : ℕ := 2 * (Nat.log2 n + 2)
  let arr : Fin n → ℤ := fun i => 2 * (i.1 : ℤ) + 1
  have hn3 : 3 ≤ n := by omega
  have hw_bound_nat : 2 * n < 2 ^ (w - 2) := two_mul_lt_word_bound n
  have hw_bound_int : (2 : ℤ) * (n : ℤ) < (2 ^ (w - 2) : ℤ) := by
    exact_mod_cast hw_bound_nat
  have harr_inj : Function.Injective arr := by
    intro i j hij
    dsimp [arr] at hij
    exact Fin.ext (by omega)
  have harr_word : ∀ i : Fin n, |arr i| < (2 ^ (w - 2) : ℤ) := by
    intro i
    have hi_lt : (i.1 : ℤ) < (n : ℤ) := by exact_mod_cast i.2
    have hi_nonneg : (0 : ℤ) ≤ 2 * (i.1 : ℤ) + 1 := by omega
    dsimp [arr]
    rw [abs_of_nonneg hi_nonneg]
    omega
  have harr_no3 : ¬ HasThreeSum n arr := by
    rintro ⟨i, j, k, -, -, -, hsum⟩
    dsimp [arr] at hsum
    omega
  obtain ⟨t, ht_le, ht_halt, ht_iff⟩ := hrun n arr hn3 harr_inj harr_word
  have ht_small : t < n - 2 := ht_lt t ht_le
  have ht_reg0 : ((step w prog)^[t] (initState w n arr)).regs 0 = 0 := by
    by_contra hne
    exact harr_no3 (ht_iff.mp hne)
  let addrOf : State → ℕ := fun st =>
    match prog[st.pc]? with
    | some (.loadMem _ a) => st.regs a
    | _ => 0
  let readSet : Finset ℕ :=
    (Finset.range t).image (fun s => addrOf ((step w prog)^[s] (initState w n arr)))
  let cand : Finset ℕ := Finset.Ico 3 (n + 1)
  have hread_card : readSet.card ≤ t := by
    calc readSet.card ≤ (Finset.range t).card := Finset.card_image_le
      _ = t := Finset.card_range t
  have hcand_card : cand.card = n - 2 := by
    dsimp [cand]
    rw [Nat.card_Ico]
    omega
  have hnot_sub : ¬ cand ⊆ readSet := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨addr, hcand, hnot_mem⟩ := Finset.not_subset.mp hnot_sub
  rw [Finset.mem_Ico] at hcand
  let m : ℕ := addr - 1
  have hm2 : 2 ≤ m := by omega
  have hm : m < n := by omega
  have hm_eq : m + 1 = addr := by omega
  let idx : Fin n := ⟨m, hm⟩
  let arr' : Fin n → ℤ := Function.update arr idx (-4)
  have harr'_inj : Function.Injective arr' := by
    intro i j hij
    by_cases hi : i = idx <;> by_cases hj : j = idx
    · exact hi.trans hj.symm
    · exfalso
      have h1 : arr' i = -4 := by simp [arr', hi]
      have h2 : arr' j = 2 * (j.1 : ℤ) + 1 := by simp [arr', arr, hj]
      omega
    · exfalso
      have h1 : arr' i = 2 * (i.1 : ℤ) + 1 := by simp [arr', arr, hi]
      have h2 : arr' j = -4 := by simp [arr', hj]
      omega
    · have h1 : arr' i = 2 * (i.1 : ℤ) + 1 := by simp [arr', arr, hi]
      have h2 : arr' j = 2 * (j.1 : ℤ) + 1 := by simp [arr', arr, hj]
      exact Fin.ext (by omega)
  have harr'_word : ∀ i : Fin n, |arr' i| < (2 ^ (w - 2) : ℤ) := by
    intro i
    by_cases hi : i = idx
    · subst hi
      simp only [arr', Function.update_self]
      have hn_int6 : (6 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn6
      have h4 : |(-4 : ℤ)| = 4 := by norm_num
      rw [h4]
      omega
    · simp only [arr', Function.update_of_ne hi]
      exact harr_word i
  have harr'_has3 : HasThreeSum n arr' := by
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by
      intro h
      have hval : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    have h1m : i₁ ≠ idx := by
      intro h
      have hval : (1 : ℕ) = m := congrArg Fin.val h
      omega
    have h0m : i₀ ≠ idx := by
      intro h
      have hval : (0 : ℕ) = m := congrArg Fin.val h
      omega
    refine ⟨i₀, i₁, idx, h01, h1m, h0m, ?_⟩
    have hv0 : arr' i₀ = 1 := by simp [arr', arr, i₀, h0m]
    have hv1 : arr' i₁ = 3 := by simp [arr', arr, i₁, h1m]
    have hvm : arr' idx = -4 := by simp [arr']
    omega
  have hinit_agree :
      (initState w n arr).pc = (initState w n arr').pc ∧
      (initState w n arr).regs = (initState w n arr').regs ∧
      (initState w n arr).halted = (initState w n arr').halted ∧
      (∀ a : ℕ, a ≠ m + 1 → (initState w n arr).mem a = (initState w n arr').mem a) := by
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro a ha
    simp only [initState]
    split_ifs with h0 hlt
    · rfl
    · have hne : (⟨a - 1, hlt⟩ : Fin n) ≠ idx := by
        intro heq
        have hval : a - 1 = m := congrArg Fin.val heq
        omega
      simp only [arr', Function.update_of_ne hne]
    · rfl
  have hnoload : ∀ s : ℕ, s < t → ∀ d a : ℕ,
      prog[((step w prog)^[s] (initState w n arr)).pc]? = some (.loadMem d a) →
      ((step w prog)^[s] (initState w n arr)).regs a ≠ m + 1 := by
    intro s hs d a hprog hreg
    apply hnot_mem
    rw [← hm_eq]
    exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, by simp [addrOf, hprog, hreg]⟩
  have hagree_t := iterate_step_agree_away t hinit_agree hnoload
  have ht_halt' : ((step w prog)^[t] (initState w n arr')).halted = true :=
    hagree_t.2.2.1.symm.trans ht_halt
  have ht_reg0' : ((step w prog)^[t] (initState w n arr')).regs 0 = 0 := by
    rw [← hagree_t.2.1]
    exact ht_reg0
  obtain ⟨t', -, ht'_halt, ht'_iff⟩ := hrun n arr' hn3 harr'_inj harr'_word
  have hsame : (step w prog)^[t] (initState w n arr') =
      (step w prog)^[t'] (initState w n arr') :=
    halted_unique ht_halt' ht'_halt
  have ht'_reg0 : ((step w prog)^[t'] (initState w n arr')).regs 0 = 0 := by
    rw [← hsame]
    exact ht_reg0'
  exact (ht'_iff.mpr harr'_has3) ht'_reg0

/-- Intermediate-to-linear exponent impossibility (`1 / 2 ≤ ε ≤ 1`): no unit-cost word-RAM program
decides 3SUM across all `O(log n)`-bit word sizes in time `O(n ^ (2 - ε))` for any exponent saving
`1 / 2 ≤ ε ≤ 1` (covering `O(n)` up to `O(n ^ (3 / 2))`). -/
def H1 : Prop :=
  ¬ ∃ (ε : ℝ) (prog : List Instr), (1 : ℝ) / 2 ≤ ε ∧ ε ≤ 1 ∧
      ∀ cWord : ℕ, 2 ≤ cWord → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (arr : Fin n → ℤ),
        3 ≤ n →
        Function.Injective arr →
        let w := cWord * (Nat.log2 n + 2)
        (∀ i : Fin n, |arr i| < (2 ^ (w - 2) : ℤ)) →
        ∃ t : ℕ,
          (t : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) - ε) ∧
          let final := (step w prog)^[t] (initState w n arr)
          final.halted = true ∧
          ((final.regs 0 ≠ 0) ↔ HasThreeSum n arr)

/-- Near-quadratic exponent impossibility (`0 < ε < 1 / 2`): no unit-cost word-RAM program decides
3SUM across all `O(log n)`-bit word sizes in time `O(n ^ (2 - ε))` for any exponent saving
`0 < ε < 1 / 2` (between `n ^ (3 / 2)` and `n ^ 2`). -/
def H2 : Prop :=
  ¬ ∃ (ε : ℝ) (prog : List Instr), 0 < ε ∧ ε < (1 : ℝ) / 2 ∧
      ∀ cWord : ℕ, 2 ≤ cWord → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (arr : Fin n → ℤ),
        3 ≤ n →
        Function.Injective arr →
        let w := cWord * (Nat.log2 n + 2)
        (∀ i : Fin n, |arr i| < (2 ^ (w - 2) : ℤ)) →
        ∃ t : ℕ,
          (t : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) - ε) ∧
          let final := (step w prog)^[t] (initState w n arr)
          final.halted = true ∧
          ((final.regs 0 ≠ 0) ↔ HasThreeSum n arr)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_3sum_conjecture.main := by
  intro h1 h2 ⟨ε, prog, hε0, halg⟩
  by_cases hgt1 : 1 < ε
  · exact no_sublinear_3sum hgt1 (halg 2 (le_refl 2))
  · have hle1 : ε ≤ 1 := le_of_not_gt hgt1
    by_cases hhalf : (1 : ℝ) / 2 ≤ ε
    · exact h1 ⟨ε, prog, hhalf, hle1, halg⟩
    · exact h2 ⟨ε, prog, hε0, lt_of_not_ge hhalf, halg⟩

end OMA.R_wpc_3sum_conjecture_R1
