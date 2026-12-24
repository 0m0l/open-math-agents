import OMAStatements.S_oeis_a085108

open Filter Topology

namespace OMA.R_oeis_a085108_R1

def H1 : Prop :=
  ∀ (d j : ℕ), d < 2 →
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      j * N ≤ (j + 1) * 2 *
        ((Finset.range N).filter (fun i => OMA.S_oeis_a085108.fracDigit 2 OMA.S_oeis_a085108.artinConstant i = d)).card

def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (w : Fin k → Fin 2) (j : ℕ),
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      j * N ≤ (j + 1) * 2 ^ k *
        ((Finset.range N).filter (fun i =>
          ∀ t : Fin k, OMA.S_oeis_a085108.fracDigit 2 OMA.S_oeis_a085108.artinConstant (i + t.val) = (w t).val)).card

section Helpers

open OMA.S_oeis_a085108

private lemma artinPrime_three : IsArtinPrime 3 := by
  refine ⟨Nat.prime_three, by omega, ?_⟩
  rw [orderOf_eq_iff (by omega : 0 < 2)]
  exact ⟨by decide, fun m hm hpos => by interval_cases m; decide⟩

private lemma artinPrime_five : IsArtinPrime 5 := by
  refine ⟨by decide, by omega, ?_⟩
  rw [orderOf_eq_iff (by omega : 0 < 4)]
  refine ⟨by decide, fun m hm hpos => ?_⟩
  interval_cases m <;> decide

private lemma not_artinPrime_seven : ¬ IsArtinPrime 7 := by
  rintro ⟨_, _, hord⟩
  have hpow : (2 : ZMod 7) ^ 3 = 1 := by decide
  have hdvd : orderOf (2 : ZMod 7) ∣ 3 := orderOf_dvd_of_pow_eq_one hpow
  have hle : orderOf (2 : ZMod 7) ≤ 3 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma fracDigit_lt_two (x : ℝ) (j : ℕ) : fracDigit 2 x j < 2 := by
  unfold fracDigit
  have hnn : 0 ≤ ⌊(2 : ℝ) ^ (j + 1) * x⌋ % (2 : ℤ) := Int.emod_nonneg _ (by omega)
  have hlt : ⌊(2 : ℝ) ^ (j + 1) * x⌋ % (2 : ℤ) < 2 := Int.emod_lt_of_pos _ (by omega)
  omega

private lemma sum_word_card_eq (k N : ℕ) :
    ∑ w : Fin k → Fin 2,
      ((Finset.range N).filter (fun i =>
        ∀ t : Fin k, fracDigit 2 artinConstant (i + t.val) = (w t).val)).card = N := by
  let wordOf (i : ℕ) : Fin k → Fin 2 :=
    fun t => ⟨fracDigit 2 artinConstant (i + t.val), fracDigit_lt_two artinConstant (i + t.val)⟩
  have hrew : ∀ w : Fin k → Fin 2,
      (Finset.range N).filter (fun i => ∀ t : Fin k, fracDigit 2 artinConstant (i + t.val) = (w t).val) =
      (Finset.range N).filter (fun i => wordOf i = w) := by
    intro w
    ext i
    simp only [Finset.mem_filter, wordOf]
    refine and_congr_right fun _ => ?_
    exact ⟨fun h => funext fun t => Fin.ext (h t), fun h t => congrArg Fin.val (congrFun h t)⟩
  simp_rw [hrew]
  have hfib := Finset.card_eq_sum_card_fiberwise (s := Finset.range N)
    (t := (Finset.univ : Finset (Fin k → Fin 2)))
    (f := wordOf) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_range] at hfib
  exact hfib.symm

private lemma tendsto_of_lower_bounds (k : ℕ) (hk : 1 ≤ k)
    (hlow : ∀ (w : Fin k → Fin 2) (j : ℕ),
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        j * N ≤ (j + 1) * 2 ^ k *
          ((Finset.range N).filter (fun i =>
            ∀ t : Fin k, fracDigit 2 artinConstant (i + t.val) = (w t).val)).card)
    (w : Fin k → Fin 2) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter fun i =>
          ∀ t : Fin k, fracDigit 2 artinConstant (i + t.val) = (w t).val).card : ℝ) / (N : ℝ))
      atTop (𝓝 ((1 : ℝ) / (2 : ℝ) ^ k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  let cut (u : Fin k → Fin 2) : ℕ := (hlow u j).choose
  refine ⟨max 1 (Finset.univ.sup cut), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set m : ℕ := 2 ^ k
  have hm2 : 2 ≤ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm_cast : (m : ℝ) = (2 : ℝ) ^ k := by simp [m]
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  let freq (u : Fin k → Fin 2) : ℝ :=
    (((Finset.range N).filter fun i =>
      ∀ t : Fin k, fracDigit 2 artinConstant (i + t.val) = (u t).val).card : ℝ) / (N : ℝ)
  have hfreq_ge : ∀ u : Fin k → Fin 2,
      (j : ℝ) / (((j : ℝ) + 1) * (m : ℝ)) ≤ freq u := by
    intro u
    have hsup : cut u ≤ Finset.univ.sup cut := Finset.le_sup (Finset.mem_univ u)
    have hNcut : cut u ≤ N := le_trans hsup (le_trans (le_max_right _ _) hN)
    have hnat := (hlow u j).choose_spec N hNcut
    have hreal : (j : ℝ) * (N : ℝ) ≤ ((j : ℝ) + 1) * (m : ℝ) *
        (((Finset.range N).filter fun i =>
          ∀ t : Fin k, fracDigit 2 artinConstant (i + t.val) = (u t).val).card : ℝ) := by
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < ((j : ℝ) + 1) * (m : ℝ) := by positivity
    rw [div_le_div_iff₀ hden_pos hN_pos]
    linarith
  have hsum_one : ∑ u : Fin k → Fin 2, freq u = 1 := by
    simp only [freq, div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hnat := sum_word_card_eq k N
    have hreal : (∑ u : Fin k → Fin 2,
        (((Finset.range N).filter fun i =>
          ∀ t : Fin k, fracDigit 2 artinConstant (i + t.val) = (u t).val).card : ℝ)) = (N : ℝ) := by
      exact_mod_cast hnat
    rw [hreal, mul_inv_cancel₀ hN_pos.ne']
  have hlow_w : 1 / (m : ℝ) - 1 / ((j : ℝ) + 1) ≤ freq w := by
    have h1 := hfreq_ge w
    have h2 : 1 / (m : ℝ) - 1 / ((j : ℝ) + 1) ≤ (j : ℝ) / (((j : ℝ) + 1) * (m : ℝ)) := by
      have hden_pos : (0 : ℝ) < ((j : ℝ) + 1) * (m : ℝ) := by positivity
      rw [show 1 / (m : ℝ) - 1 / ((j : ℝ) + 1) =
        ((j : ℝ) + 1 - (m : ℝ)) / (((j : ℝ) + 1) * (m : ℝ)) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    linarith
  have hhigh_w : freq w ≤ 1 / (m : ℝ) + 1 / ((j : ℝ) + 1) := by
    have hsplit : freq w + ∑ u ∈ Finset.univ.erase w, freq u = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ w), hsum_one]
    have hsum_er_ge :
        ((Finset.univ.erase w).card : ℝ) * ((j : ℝ) / (((j : ℝ) + 1) * (m : ℝ))) ≤
        ∑ u ∈ Finset.univ.erase w, freq u := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun u _ => hfreq_ge u
    have hcard : ((Finset.univ.erase w).card : ℝ) = (m : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
      have hfc : Fintype.card (Fin k → Fin 2) = m := by simp [m]
      rw [hfc, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hcard] at hsum_er_ge
    have hbound : 1 - ((m : ℝ) - 1) * ((j : ℝ) / (((j : ℝ) + 1) * (m : ℝ))) ≤
        1 / (m : ℝ) + 1 / ((j : ℝ) + 1) := by
      have hden_pos : (0 : ℝ) < ((j : ℝ) + 1) * (m : ℝ) := by positivity
      have hlhs : 1 - ((m : ℝ) - 1) * ((j : ℝ) / (((j : ℝ) + 1) * (m : ℝ))) =
          ((j : ℝ) + (m : ℝ)) / (((j : ℝ) + 1) * (m : ℝ)) := by
        field_simp [hj1_pos.ne', hm_pos.ne']; ring
      have hrhs : 1 / (m : ℝ) + 1 / ((j : ℝ) + 1) =
          ((j : ℝ) + 1 + (m : ℝ)) / (((j : ℝ) + 1) * (m : ℝ)) := by
        field_simp [hj1_pos.ne', hm_pos.ne']
      rw [hlhs, hrhs]
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    linarith
  rw [Real.dist_eq, ← hm_cast]
  have habs : |freq w - 1 / (m : ℝ)| ≤ 1 / ((j : ℝ) + 1) := by
    rw [abs_le]
    constructor <;> linarith
  exact lt_of_le_of_lt habs hj

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085108.main := by
  intro h1 h2 k hk w
  have _ := artinPrime_three
  have _ := artinPrime_five
  have _ := not_artinPrime_seven
  by_cases hk1 : k = 1
  · subst hk1
    refine tendsto_of_lower_bounds 1 le_rfl (fun w' j => ?_) w
    obtain ⟨N0, hN0⟩ := h1 (w' 0).val j (w' 0).isLt
    refine ⟨N0, fun N hN => ?_⟩
    have hfilt : (Finset.range N).filter
        (fun i => OMA.S_oeis_a085108.fracDigit 2 OMA.S_oeis_a085108.artinConstant i = (w' 0).val) =
      (Finset.range N).filter
        (fun i => ∀ t : Fin 1,
          OMA.S_oeis_a085108.fracDigit 2 OMA.S_oeis_a085108.artinConstant (i + t.val) = (w' t).val) := by
      ext i
      simp only [Finset.mem_filter, Fin.forall_fin_one, Fin.val_zero, add_zero]
    rw [← hfilt]
    simpa using hN0 N hN
  · exact tendsto_of_lower_bounds k hk (h2 k (by omega)) w

end OMA.R_oeis_a085108_R1
