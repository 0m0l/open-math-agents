import OMAStatements.S_oeis_a000170

/-!
# Diagonal characterization, reflection parity, parameter lower bound `c ≥ 1`, and Simkin-exponent / exact-prefactor decomposition for `oeis-a000170`

We prove unconditionally for the `n`-queens count `a n`:
1. **Diagonal-injectivity characterization** (`valid_iff_diag_inj`): a permutation `σ` of `Fin n` is
   a valid `n`-queens placement iff both `i ↦ σ(i) + i` and `i ↦ σ(i) - i` are injective.
2. **Exact small values & factorial upper bound** (`a_le_factorial`, `a_zero`, `a_one`, `a_two`,
   `a_three`): `a n ≤ n!` for all `n`, `a 0 = a 1 = 1`, and `a 2 = a 3 = 0`.
3. **Horizontal reflection parity** (`even_a_of_two_le`): for every `n ≥ 2`, horizontal reflection
   `σ ↦ Fin.rev ∘ σ` acts as a fixed-point-free involution on valid `n`-queens placements, so
   `Even (a n)`.
4. **Sharp lower bound `c ≥ 1` and lossless root-limit bridge** (`one_le_c_of_tendsto`,
   `tendsto_nth_root_of_strong`): any `c > 0` satisfying `a(n) / (n! / c^n) → 1` necessarily
   satisfies `1 ≤ c` and `(a(n) / n!)^(1/n) → c⁻¹`.

This decomposes Cloitre's strong conjecture (`OMA.S_oeis_a000170.main`) into:
- `H1`: existence of the exponential growth constant `c ≥ 1` with `(a(n) / n!)^(1/n) → c⁻¹`;
- `H2`: the exact-prefactor strengthening `a(n) / (n! / c^n) → 1` at that limiting constant.
-/

open OMA.S_oeis_a000170 Filter

namespace OMA.R_oeis_a000170_R1

/-- Exponential growth constant: there exists `c ≥ 1` such that `(a(n) / n!)^(1/n) → c⁻¹`. -/
def H1 : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧
    Tendsto (fun n : ℕ => ((a n : ℝ) / (n.factorial : ℝ)) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (nhds c⁻¹)

/-- Exact-prefactor convergence at the exponential growth constant `c ≥ 1`. -/
def H2 : Prop :=
  ∀ c : ℝ, 1 ≤ c →
    Tendsto (fun n : ℕ => ((a n : ℝ) / (n.factorial : ℝ)) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (nhds c⁻¹) →
    Tendsto (fun n : ℕ => (a n : ℝ) / ((n.factorial : ℝ) / c ^ n)) atTop (nhds 1)

lemma valid_iff_diag_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∀ i j : Fin n, i ≠ j → |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)|) ↔
      Function.Injective (fun i : Fin n => ((σ i : ℕ) : ℤ) + (i : ℕ)) ∧
      Function.Injective (fun i : Fin n => ((σ i : ℕ) : ℤ) - (i : ℕ)) := by
  constructor
  · intro h
    constructor
    · intro i j hij
      dsimp only at hij
      by_contra hne
      apply h i j hne
      rw [abs_eq_abs]
      right
      omega
    · intro i j hij
      dsimp only at hij
      by_contra hne
      apply h i j hne
      rw [abs_eq_abs]
      left
      omega
  · rintro ⟨hadd, hsub⟩ i j hne habs
    rw [abs_eq_abs] at habs
    rcases habs with h1 | h2
    · exact hne (hsub (show ((σ i : ℕ) : ℤ) - (i : ℕ) = ((σ j : ℕ) : ℤ) - (j : ℕ) by omega))
    · exact hne (hadd (show ((σ i : ℕ) : ℤ) + (i : ℕ) = ((σ j : ℕ) : ℤ) + (j : ℕ) by omega))

lemma a_le_factorial (n : ℕ) : a n ≤ n.factorial := by
  classical
  unfold a
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_perm, Fintype.card_fin])

lemma a_zero : a 0 = 1 := by
  unfold a
  have hcard :
      Nat.card {σ : Equiv.Perm (Fin 0) //
        ∀ i j : Fin 0, i ≠ j → |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)|} =
        Nat.card (Equiv.Perm (Fin 0)) := by
    refine Nat.card_congr ?_
    exact
      { toFun := Subtype.val
        invFun := fun σ => ⟨σ, fun i => Fin.elim0 i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

lemma a_one : a 1 = 1 := by
  unfold a
  have hcard :
      Nat.card {σ : Equiv.Perm (Fin 1) //
        ∀ i j : Fin 1, i ≠ j → |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)|} =
        Nat.card (Equiv.Perm (Fin 1)) := by
    refine Nat.card_congr ?_
    exact
      { toFun := Subtype.val
        invFun := fun σ => ⟨σ, fun i j hne => absurd (Subsingleton.elim i j) hne⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

lemma a_two : a 2 = 0 := by
  classical
  unfold a
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨σ, hσ⟩ => ?_⟩
  have h01 := hσ 0 1 (by decide)
  have hne : (σ 0 : ℕ) ≠ (σ 1 : ℕ) := fun h => absurd (σ.injective (Fin.ext h)) (by decide)
  have h0 : (σ 0 : ℕ) < 2 := (σ 0).isLt
  have h1 : (σ 1 : ℕ) < 2 := (σ 1).isLt
  interval_cases hv0 : (σ 0 : ℕ) <;> interval_cases hv1 : (σ 1 : ℕ) <;> simp_all

lemma a_three : a 3 = 0 := by
  classical
  unfold a
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨σ, hσ⟩ => ?_⟩
  have h01 := hσ 0 1 (by decide)
  have h12 := hσ 1 2 (by decide)
  have h02 := hσ 0 2 (by decide)
  have v0 : (σ 0 : ℕ) < 3 := (σ 0).isLt
  have v1 : (σ 1 : ℕ) < 3 := (σ 1).isLt
  have v2 : (σ 2 : ℕ) < 3 := (σ 2).isLt
  have n01 : (σ 0 : ℕ) ≠ (σ 1 : ℕ) := fun h => absurd (σ.injective (Fin.ext h)) (by decide)
  have n12 : (σ 1 : ℕ) ≠ (σ 2 : ℕ) := fun h => absurd (σ.injective (Fin.ext h)) (by decide)
  have n02 : (σ 0 : ℕ) ≠ (σ 2 : ℕ) := fun h => absurd (σ.injective (Fin.ext h)) (by decide)
  interval_cases hv0 : (σ 0 : ℕ) <;> interval_cases hv1 : (σ 1 : ℕ) <;>
    interval_cases hv2 : (σ 2 : ℕ) <;> simp_all

lemma even_a_of_two_le {n : ℕ} (hn : 2 ≤ n) : Even (a n) := by
  classical
  unfold a
  rw [Nat.card_eq_fintype_card]
  let Q := {σ : Equiv.Perm (Fin n) //
    ∀ i j : Fin n, i ≠ j → |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)|}
  let refl : Q → Q := fun ⟨σ, hσ⟩ =>
    ⟨σ.trans Fin.revPerm, fun i j hne => by
      have hi : (σ i : ℕ) < n := (σ i).isLt
      have hj : (σ j : ℕ) < n := (σ j).isLt
      have hval :
          |(((σ.trans Fin.revPerm) i : ℕ) : ℤ) - ((σ.trans Fin.revPerm) j : ℕ)| =
            |((σ i : ℕ) : ℤ) - (σ j : ℕ)| := by
        simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
        have hneg :
            (((n - ((σ i : ℕ) + 1) : ℕ) : ℤ) - ((n - ((σ j : ℕ) + 1) : ℕ) : ℤ)) =
              -(((σ i : ℕ) : ℤ) - (σ j : ℕ)) := by omega
        rw [hneg, abs_neg]
      rw [hval]
      exact hσ i j hne⟩
  have hrefl_invol : Function.Involutive refl := by
    rintro ⟨σ, hσ⟩
    ext i
    simp [refl]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let P : Q → Prop := fun q =>
    (q.1 i0 : ℕ) < (Fin.rev (q.1 i0) : ℕ) ∨
      ((q.1 i0 : ℕ) = (Fin.rev (q.1 i0) : ℕ) ∧ (q.1 i1 : ℕ) < (Fin.rev (q.1 i1) : ℕ))
  have hP_flip : ∀ q : Q, P (refl q) ↔ ¬ P q := by
    rintro ⟨σ, hσ⟩
    have hi0 : (σ i0 : ℕ) < n := (σ i0).isLt
    have hi1 : (σ i1 : ℕ) < n := (σ i1).isLt
    have hne01 : (σ i0 : ℕ) ≠ (σ i1 : ℕ) := by
      intro heq
      have hfin := σ.injective (Fin.ext heq)
      have : (i0 : ℕ) = (i1 : ℕ) := congrArg Fin.val hfin
      simp only [i0, i1] at this
      omega
    dsimp only [P, refl]
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
    omega
  let sPos : Finset Q := Finset.univ.filter P
  let sNeg : Finset Q := Finset.univ.filter (fun q => ¬ P q)
  have hcard_eq : sPos.card = sNeg.card := by
    refine Finset.card_bij (fun q _ => refl q) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨Finset.mem_univ _, fun h => (hP_flip q).mp h hq.2⟩
    · intro q₁ _ q₂ _ heq
      have := congrArg refl heq
      rwa [hrefl_invol q₁, hrefl_invol q₂] at this
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨refl q, ?_, hrefl_invol q⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hP_flip q).mpr hq.2⟩
  have hsum : sPos.card + sNeg.card = Fintype.card Q := by
    simpa [sPos, sNeg] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Q)) P
  exact ⟨sPos.card, by change Fintype.card Q = sPos.card + sPos.card; omega⟩

lemma one_le_c_of_tendsto {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => (a n : ℝ) / ((n.factorial : ℝ) / c ^ n)) atTop (nhds 1)) :
    1 ≤ c := by
  by_contra hlt
  push Not at hlt
  have hle : ∀ n : ℕ, (a n : ℝ) / ((n.factorial : ℝ) / c ^ n) ≤ c ^ n := by
    intro n
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have ha : (a n : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast a_le_factorial n
    have hrew : (a n : ℝ) / ((n.factorial : ℝ) / c ^ n) = ((a n : ℝ) / (n.factorial : ℝ)) * c ^ n := by
      field_simp [hfac.ne']
    rw [hrew]
    have hdiv : (a n : ℝ) / (n.factorial : ℝ) ≤ 1 := (div_le_one hfac).mpr ha
    calc ((a n : ℝ) / (n.factorial : ℝ)) * c ^ n
        ≤ 1 * c ^ n := mul_le_mul_of_nonneg_right hdiv (pow_nonneg hc.le n)
      _ = c ^ n := one_mul _
  have hzero : Tendsto (fun n : ℕ => c ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hlt
  have h10 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto ht hzero (Eventually.of_forall hle)
  linarith

lemma tendsto_nth_root_of_strong {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => (a n : ℝ) / ((n.factorial : ℝ) / c ^ n)) atTop (nhds 1)) :
    Tendsto (fun n : ℕ => ((a n : ℝ) / (n.factorial : ℝ)) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (nhds c⁻¹) := by
  have hlog :
      Tendsto (fun n : ℕ => Real.log ((a n : ℝ) / ((n.factorial : ℝ) / c ^ n)))
        atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp ht
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hprod :
      Tendsto (fun n : ℕ => ((1 : ℝ) / (n : ℝ)) *
          Real.log ((a n : ℝ) / ((n.factorial : ℝ) / c ^ n)))
        atTop (nhds 0) := by
    simpa using hinv.mul hlog
  have hexp0 :
      Tendsto (fun n : ℕ => Real.exp (((1 : ℝ) / (n : ℝ)) *
          Real.log ((a n : ℝ) / ((n.factorial : ℝ) / c ^ n))))
        atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hprod
  have hexp :
      Tendsto (fun n : ℕ => Real.exp (((1 : ℝ) / (n : ℝ)) *
          Real.log ((a n : ℝ) / ((n.factorial : ℝ) / c ^ n))) * c⁻¹)
        atTop (nhds (1 * c⁻¹)) :=
    hexp0.mul_const c⁻¹
  rw [one_mul] at hexp
  have hev_pos : ∀ᶠ n : ℕ in atTop,
      0 < (a n : ℝ) / ((n.factorial : ℝ) / c ^ n) ∧ 1 ≤ n := by
    have h1 := ht.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact h1.and (eventually_ge_atTop 1)
  refine hexp.congr' ?_
  filter_upwards [hev_pos] with n ⟨hpos, hn1⟩
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcn : (0 : ℝ) < c ^ n := pow_pos hc n
  have ha_pos : (0 : ℝ) < (a n : ℝ) / (n.factorial : ℝ) := by
    have hrew : (a n : ℝ) / ((n.factorial : ℝ) / c ^ n) =
        ((a n : ℝ) / (n.factorial : ℝ)) * c ^ n := by field_simp [hfac.ne']
    rw [hrew] at hpos
    exact pos_of_mul_pos_left hpos hcn.le
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrpow1 :
      Real.exp (((1 : ℝ) / (n : ℝ)) *
          Real.log ((a n : ℝ) / ((n.factorial : ℝ) / c ^ n))) =
        ((a n : ℝ) / ((n.factorial : ℝ) / c ^ n)) ^ ((1 : ℝ) / (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  rw [hrpow1]
  have hrew : (a n : ℝ) / ((n.factorial : ℝ) / c ^ n) =
      ((a n : ℝ) / (n.factorial : ℝ)) * c ^ n := by field_simp [hfac.ne']
  rw [hrew, Real.mul_rpow ha_pos.le hcn.le, ← Real.rpow_natCast c n,
    ← Real.rpow_mul hc.le]
  have hmul : (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1 := by field_simp [hn_ne]
  rw [hmul, Real.rpow_one, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000170.main := by
  rintro ⟨c, hc1, hsim⟩ h2
  exact ⟨c, by linarith, h2 c hc1 hsim⟩

end OMA.R_oeis_a000170_R1
