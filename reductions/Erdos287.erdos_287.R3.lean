import FormalConjectures.ErdosProblems.«287»

-- Reduction Erdos287.erdos_287.R3 of Erdős Problem 287
-- Credit: @sloan111
-- The prime exclusion is Peng, Lemma 2.1, hexagon 2612.00039v1.
-- The prime-chain method is discussed at erdosproblems.com/forum/thread/287.
-- Here the two consecutive positions may have unrelated prime divisors.
-- H1 and H3 have external computational checks. H4 remains open.

namespace OMA.R_Erdos287_erdos_287_R3

open Erdos287

/-- Small maxima can be treated by exhaustive search over steps one and two. -/
def H1 : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    s ⟨k - 1, by omega⟩ ≤ 37 → 3 ≤ max_gap k s

/-- Modular obstruction. A positive common multiple D of the possible cofactors
works whenever the entire scaled harmonic sum is less than p. -/
def H2 : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    ∀ p K D : ℕ, Nat.Prime p → s ⟨k - 1, by omega⟩ < p * (K + 1) →
    0 < D → (∀ j ∈ Finset.Icc 1 K, j ∣ D) →
    (∑ j ∈ Finset.Icc 1 K, D / j) < p → ∀ i, ¬ p ∣ s i

/-- Finite coverage by adjacent multiples. One can take K from the upper
endpoint of a whole interval and reuse the same witnesses throughout it. -/
def H3 : Prop :=
  ∀ B : ℕ, 38 ≤ B → 1000 * B ≤ 1059 * 2 ^ 10835 →
    ∃ x : ℕ, x + 1 ≤ B ∧ 1000 * B ≤ 2718 * x ∧
      ∀ n : ℕ, (n = x ∨ n = x + 1) →
        ∃ p K D : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < p * (K + 1) ∧
          0 < D ∧ (∀ j ∈ Finset.Icc 1 K, j ∣ D) ∧
          (∑ j ∈ Finset.Icc 1 K, D / j) < p

/-- Remaining prime-factor problem above the computational range. Neither
of the adjacent numbers itself has to be prime. -/
def H4 : Prop :=
  ∀ B : ℕ, 38 ≤ B → 1059 * 2 ^ 10835 < 1000 * B →
    ∃ x : ℕ, x + 1 ≤ B ∧ 1000 * B ≤ 2718 * x ∧
      ∀ n : ℕ, (n = x ∨ n = x + 1) →
        ∃ p K D : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < p * (K + 1) ∧
          0 < D ∧ (∀ j ∈ Finset.Icc 1 K, j ∣ D) ∧
          (∑ j ∈ Finset.Icc 1 K, D / j) < p

/-- No increasing list with steps at most two skips two adjacent positions
between its endpoints. The induction works even without monotonicity. -/
lemma cross_pair (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ) (x : ℕ)
    (hleft : s ⟨0, by omega⟩ ≤ x) (hright : x + 1 ≤ s ⟨k - 1, by omega⟩)
    (hmiss : ∀ i, ¬ (s i = x ∨ s i = x + 1)) : 3 ≤ max_gap k s := by
  by_contra h
  have steps (i : ℕ) (hi : i + 1 < k) :
      s ⟨i + 1, hi⟩ - s ⟨i, by omega⟩ ≤ max_gap k s := by
    unfold max_gap
    exact Finset.le_sup (f := fun j : Fin (k - 1) =>
      s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩)
      (Finset.mem_univ (⟨i, by omega⟩ : Fin (k - 1)))
  have allbelow : ∀ (i : ℕ) (hi : i < k), s ⟨i, hi⟩ < x := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := hmiss ⟨0, hi⟩
      omega
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hstep := steps i hi
      have hskip := hmiss ⟨i + 1, hi⟩
      omega
  have := allbelow (k - 1) (by omega)
  omega

/-- The sum over any sublist of the interval is bounded by its harmonic sum.
The logarithms telescope, giving enough slack for the partial last interval. -/
lemma harmonic_window (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h0 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, 1 / (s i : ℝ) = 1) :
    2718 * (s ⟨0, by omega⟩ - 1) < 1000 * s ⟨k - 1, by omega⟩ := by
  let a := s ⟨0, by omega⟩ - 1
  let b := s ⟨k - 1, by omega⟩
  have ha : 0 < a := by unfold a; omega
  have bounds (i : Fin k) : a < s i ∧ s i ≤ b := by
    have hmin := hs.monotone (show (⟨0, by omega⟩ : Fin k) ≤ i from Fin.le_def.mpr (Nat.zero_le _))
    have hmax := hs.monotone (show i ≤ (⟨k - 1, by omega⟩ : Fin k) from Fin.le_def.mpr (by change i.val ≤ k - 1; omega))
    unfold a b
    omega
  have hab : a ≤ b := by
    have := bounds ⟨0, by omega⟩
    omega
  let t : Fin k → ℕ := fun i => s i - 1
  have inj : Function.Injective t := by
    intro i j hij
    apply hs.injective
    have hi := bounds i
    have hj := bounds j
    unfold t at hij
    omega
  have sub : Finset.univ.image t ⊆ Finset.Ico a b := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    have hi := bounds i
    rw [Finset.mem_Ico]
    unfold t
    omega
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let g : ℕ → ℝ := fun n => Real.log (n : ℝ)
  have hlog : 1 ≤ g b - g a := by
    calc
      1 = ∑ i : Fin k, f (t i) := by
        rw [← hsum]
        apply Finset.sum_congr rfl
        intro i _
        have hi := bounds i
        have he : t i + 1 = s i := by unfold t; omega
        unfold f
        rw [← Nat.cast_succ, he]
      _ = ∑ n ∈ Finset.univ.image t, f n := (Finset.sum_image inj.injOn).symm
      _ ≤ ∑ n ∈ Finset.Ico a b, f n :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by unfold f; positivity)
      _ ≤ ∑ n ∈ Finset.Ico a b, (g (n+1) - g n) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn0 : 0 < n := ha.trans_le (Finset.mem_Ico.mp hn).1
        have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
        unfold f g
        rw [Nat.cast_add, Nat.cast_one, ← Real.log_div (by positivity : (n : ℝ) + 1 ≠ 0) hnR.ne']
        refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
        rw [inv_div]
        apply le_of_eq
        field_simp
        <;> ring
      _ = g b - g a := by
        rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]
        ring
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b : ℝ) := by exact_mod_cast (ha.trans_le hab)
  change 1 ≤ Real.log (b : ℝ) - Real.log (a : ℝ) at hlog
  rw [← Real.log_div hbR.ne' haR.ne'] at hlog
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hbR haR)] at he
  have hnum : (2718 : ℝ) / 1000 < (b : ℝ) / a :=
    lt_of_lt_of_le (lt_trans (by norm_num) Real.exp_one_gt_d9) he
  have hmul := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000) haR).mp hnum
  rw [mul_comm (b : ℝ)] at hmul
  change 2718 * a < 1000 * b
  exact_mod_cast hmul

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos287.erdos_287 := by
  intro hsmall hexclude hfinite htail k hk s hs h0 hsum
  let b := s ⟨k - 1, by omega⟩
  by_cases hb : b ≤ 37
  · exact hsmall k hk s hs h0 hsum hb
  have hb' : 38 ≤ b := by omega
  have cover : ∃ x : ℕ, x + 1 ≤ b ∧ 1000 * b ≤ 2718 * x ∧
      ∀ n : ℕ, (n = x ∨ n = x + 1) →
        ∃ p K D : ℕ, Nat.Prime p ∧ p ∣ n ∧ b < p * (K + 1) ∧
          0 < D ∧ (∀ j ∈ Finset.Icc 1 K, j ∣ D) ∧
          (∑ j ∈ Finset.Icc 1 K, D / j) < p := by
    by_cases hcut : 1000 * b ≤ 1059 * 2 ^ 10835
    · exact hfinite b hb' hcut
    · exact htail b hb' (Nat.lt_of_not_ge hcut)
  obtain ⟨x, hx, hratio, hpair⟩ := cover
  have hw := harmonic_window k hk s hs h0 hsum
  change 2718 * (s ⟨0, by omega⟩ - 1) < 1000 * b at hw
  have hleft : s ⟨0, by omega⟩ ≤ x := by omega
  apply cross_pair k hk s x hleft hx
  intro i hi
  obtain ⟨p, K, D, hp, hd, hbound, hpos, hdiv, hsumD⟩ := hpair (s i) hi
  exact hexclude k hk s hs h0 hsum p K D hp hbound hpos hdiv hsumD i hd

end OMA.R_Erdos287_erdos_287_R3
