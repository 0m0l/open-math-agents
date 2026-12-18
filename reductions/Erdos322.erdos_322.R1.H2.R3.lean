import OMAReductions.R_Erdos322_erdos_322_R1
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scaling fourth- and sixth-power representations

If a modulus exceeds the number of terms and each power is either zero or one
modulo that modulus, a vanishing sum forces every term to be zero modulo it.
When these zero residues identify a common base divisor, division by it preserves
the full representation count. This reduces the exceptional indices for the
fourth and sixth exponents to ones that admit no such division.
-/

-- Reduction Erdos322.erdos_322.R1.H2.R3 of step Erdos322.erdos_322.R1.H2
-- Credit: @joce

namespace OMA.R_Erdos322_erdos_322_R1_H2_R3

private def reps (k n : ℕ) : Finset (Fin k → Fin (n + 1)) :=
  Finset.univ.filter (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)

private theorem valid {k n : ℕ} (a : reps k n) :
    (∀ i, 0 < (a.val i : ℕ)) ∧ ∑ i, (a.val i : ℕ) ^ k = n :=
  (Finset.mem_filter.mp a.property).2

private def pack {k n : ℕ} (hk : k ≠ 0) (a : Fin k → ℕ)
    (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i ^ k = n) : reps k n := by
  have hb (i : Fin k) : a i ≤ n := (Nat.le_self_pow hk (a i)).trans (hsum ▸
    Finset.single_le_sum (fun (j : Fin k) _ => Nat.zero_le (a j ^ k)) (Finset.mem_univ i))
  exact ⟨fun i => ⟨a i, Nat.lt_succ_of_le (hb i)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hsum⟩⟩

private def divisibleReps (k n d : ℕ) : Finset (Fin k → Fin (n + 1)) :=
  (reps k n).filter (fun a ↦ ∀ i, d ∣ (a i : ℕ))

private def scale {k n d : ℕ} (hk : k ≠ 0) (hd : 0 < d) (a : reps k n) :
    divisibleReps k (d ^ k * n) d := by
  have hsum : ∑ i : Fin k, (d * (a.val i : ℕ)) ^ k = d ^ k * n := by
    simp only [mul_pow, ← Finset.mul_sum, (valid a).2]
  let b := pack hk (fun i => d * (a.val i : ℕ))
    (fun i => Nat.mul_pos hd ((valid a).1 i)) hsum
  exact ⟨b.val, Finset.mem_filter.mpr ⟨b.property, fun i => dvd_mul_right d (a.val i : ℕ)⟩⟩

private def unscale {k n d : ℕ} (hk : k ≠ 0) (hd : 0 < d)
    (a : divisibleReps k (d ^ k * n) d) : reps k n := by
  have ha := Finset.mem_filter.mp a.property
  let b : reps k (d ^ k * n) := ⟨a.val, ha.1⟩
  have hpos (i : Fin k) : 0 < (a.val i : ℕ) / d :=
    Nat.div_pos (Nat.le_of_dvd ((valid b).1 i) (ha.2 i)) hd
  have hsum : ∑ i : Fin k, ((a.val i : ℕ) / d) ^ k = n := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hd k)
    rw [Finset.mul_sum]
    calc
      ∑ i : Fin k, d ^ k * ((a.val i : ℕ) / d) ^ k =
          ∑ i : Fin k, (a.val i : ℕ) ^ k := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_pow, Nat.mul_div_cancel' (ha.2 i)]
      _ = d ^ k * n := (valid b).2
  exact pack hk (fun i => (a.val i : ℕ) / d) hpos hsum

private def scaleEquiv {k n d : ℕ} (hk : k ≠ 0) (hd : 0 < d) :
    reps k n ≃ divisibleReps k (d ^ k * n) d where
  toFun := scale hk hd
  invFun := unscale hk hd
  left_inv a := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact Nat.mul_div_cancel_left _ hd
  right_inv a := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact Nat.mul_div_cancel' ((Finset.mem_filter.mp a.property).2 i)

private theorem card_divisible_reps {k n d : ℕ} (hk : k ≠ 0) (hd : 0 < d) :
    (divisibleReps k (d ^ k * n) d).card = Erdos322.representationCount k n := by
  change (divisibleReps k (d ^ k * n) d).card = (reps k n).card
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (scaleEquiv hk hd)).symm

private theorem all_dvd_of_zero_mod {k m d n : ℕ} (hkm : k < m) (hm : m ∣ n)
    (hres : ∀ a : ℕ, a ^ k % m = if d ∣ a then 0 else 1) (a : reps k n) :
    ∀ i, d ∣ (a.val i : ℕ) := by
  let r (i : Fin k) := (a.val i : ℕ) ^ k % m
  have hle (i : Fin k) : r i ≤ 1 := by
    dsimp [r]
    rw [hres]
    split <;> decide
  have hsle : ∑ i, r i ≤ k := by
    simpa using (Finset.sum_le_sum (fun (i : Fin k) _ => hle i) :
      ∑ i, r i ≤ ∑ _i : Fin k, 1)
  have heq : (∑ i, r i) ≡ n [MOD m] := by
    rw [← (valid a).2]
    exact Nat.ModEq.sum (fun i _ => Nat.mod_modEq _ _)
  have hs0 : ∑ i, r i = 0 := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt (hsle.trans_lt hkm), Nat.mod_eq_zero_of_dvd hm] at heq
    exact heq
  intro i
  have hri : r i ≤ ∑ j, r j := Finset.single_le_sum
    (fun (j : Fin k) _ => Nat.zero_le (r j)) (Finset.mem_univ i)
  rw [hs0] at hri
  dsimp [r] at hri
  rw [hres] at hri
  split at hri
  · assumption
  · omega

private theorem cardinal_scale_of_zero_one_residues {k m d n : ℕ}
    (hk : k ≠ 0) (hd : 0 < d) (hkm : k < m) (hm : m ∣ d ^ k * n)
    (hres : ∀ a : ℕ, a ^ k % m = if d ∣ a then 0 else 1) :
    Erdos322.representationCount k (d ^ k * n) = Erdos322.representationCount k n := by
  have hset : divisibleReps k (d ^ k * n) d = reps k (d ^ k * n) :=
    Finset.filter_eq_self.mpr (fun a ha => all_dvd_of_zero_mod hkm hm hres ⟨a, ha⟩)
  rw [← show (reps k (d ^ k * n)).card = Erdos322.representationCount k (d ^ k * n) from rfl,
    ← hset]
  exact card_divisible_reps hk hd

private theorem cardinal_under_modular_divisor {k m d n : ℕ}
    (hk : k ≠ 0) (hd : 0 < d) (hkm : k < m) (hm : m ∣ n)
    (hres : ∀ a : ℕ, a ^ k % m = if d ∣ a then 0 else 1) :
    Erdos322.representationCount k n =
      if d ^ k ∣ n then Erdos322.representationCount k (n / d ^ k) else 0 := by
  by_cases h : d ^ k ∣ n
  · obtain ⟨u, rfl⟩ := h
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (pow_pos hd k)]
    exact cardinal_scale_of_zero_one_residues hk hd hkm hm hres
  · rw [if_neg h]
    change (reps k n).card = 0
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    apply h
    rw [← (valid ⟨a, ha⟩).2]
    exact Finset.dvd_sum (fun i _ => pow_dvd_pow_of_dvd
      (all_dvd_of_zero_mod hkm hm hres ⟨a, ha⟩ i) k)

private theorem lift_residue_table {k m d : ℕ} (hm : 0 < m) (hdm : d ∣ m)
    (table : ∀ a : Fin m, (a : ℕ) ^ k % m = if d ∣ (a : ℕ) then 0 else 1) :
    ∀ a : ℕ, a ^ k % m = if d ∣ a then 0 else 1 := by
  intro a
  have hcongr : a % m ≡ a [MOD d] := (Nat.mod_modEq a m).of_dvd hdm
  have he : d ∣ a ↔ d ∣ a % m :=
    ⟨fun h => Nat.modEq_zero_iff_dvd.mp (hcongr.trans (Nat.modEq_zero_iff_dvd.mpr h)),
      fun h => Nat.modEq_zero_iff_dvd.mp (hcongr.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))⟩
  rw [Nat.pow_mod]
  simpa only [← he] using table ⟨a % m, Nat.mod_lt a hm⟩

private theorem fourth_mod_sixteen {n : ℕ} (h : 16 ∣ n) :
    Erdos322.representationCount 4 n = Erdos322.representationCount 4 (n / 16) := by
  have hr := cardinal_under_modular_divisor (k := 4) (m := 16) (d := 2)
    (by decide) (by decide) (by decide) h
    (lift_residue_table (by decide) (by decide) (by decide))
  simpa [show (2 : ℕ) ^ 4 = 16 by decide, h] using hr

private theorem fourth_mod_five {n : ℕ} (h : 5 ∣ n) :
    Erdos322.representationCount 4 n =
      if 625 ∣ n then Erdos322.representationCount 4 (n / 625) else 0 := by
  exact cardinal_under_modular_divisor (k := 4) (m := 5) (d := 5)
    (by decide) (by decide) (by decide) h
    (lift_residue_table (by decide) (by decide) (by decide))

private theorem sixth_mod_eight {n : ℕ} (h : 8 ∣ n) :
    Erdos322.representationCount 6 n =
      if 64 ∣ n then Erdos322.representationCount 6 (n / 64) else 0 := by
  exact cardinal_under_modular_divisor (k := 6) (m := 8) (d := 2)
    (by decide) (by decide) (by decide) h
    (lift_residue_table (by decide) (by decide) (by decide))

private theorem sixth_mod_nine {n : ℕ} (h : 9 ∣ n) :
    Erdos322.representationCount 6 n =
      if 729 ∣ n then Erdos322.representationCount 6 (n / 729) else 0 := by
  exact cardinal_under_modular_divisor (k := 6) (m := 9) (d := 3)
    (by decide) (by decide) (by decide) h
    (lift_residue_table (by decide) (by decide) (by decide))

private theorem sixth_mod_seven {n : ℕ} (h : 7 ∣ n) :
    Erdos322.representationCount 6 n =
      if 117649 ∣ n then Erdos322.representationCount 6 (n / 117649) else 0 := by
  exact cardinal_under_modular_divisor (k := 6) (m := 7) (d := 7)
    (by decide) (by decide) (by decide) h
    (lift_residue_table (by decide) (by decide) (by decide))


private theorem index_pos_of_count_pos {k n : ℕ} (hk : 0 < k)
    (hn : 0 < Erdos322.representationCount k n) : 0 < n := by
  change 0 < (reps k n).card at hn
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hn
  let i : Fin k := ⟨0, hk⟩
  have hv := valid (k := k) (n := n) ⟨a, ha⟩
  rw [← hv.2]
  exact (pow_pos (hv.1 i) k).trans_le
    (Finset.single_le_sum (fun (j : Fin k) _ => Nat.zero_le ((a j : ℕ) ^ k))
      (Finset.mem_univ i))

private theorem shorter_index {f : ℕ → ℕ} {n d : ℕ} (hn : 0 < n) (hd : 1 < d)
    (hf : 0 < f n) (he : f n = if d ∣ n then f (n / d) else 0) :
    ∃ m < n, f m = f n := by
  by_cases hdn : d ∣ n
  · exact ⟨n / d, Nat.div_lt_self hn hd, (he.trans (if_pos hdn)).symm⟩
  · rw [if_neg hdn] at he
    omega

private theorem descend_to_normal {f : ℕ → ℕ} {normal : ℕ → Prop}
    (step : ∀ n, 0 < f n → ¬ normal n → ∃ m < n, f m = f n)
    (n : ℕ) (hn : 0 < f n) : ∃ m ≤ n, normal m ∧ f m = f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hnormal : normal n
    · exact ⟨n, le_rfl, hnormal, rfl⟩
    · obtain ⟨m, hm, hfm⟩ := step n hn hnormal
      obtain ⟨q, hq, hqnormal, hfq⟩ := ih m hm (hfm.symm ▸ hn)
      exact ⟨q, hq.trans hm.le, hqnormal, hfq.trans hfm⟩

private theorem infinite_good_iff_normalized {f : ℕ → ℕ} {normal : ℕ → Prop}
    {c : ℝ} (hc : 0 < c)
    (step : ∀ n, 0 < f n → ¬ normal n → ∃ m < n, f m = f n) :
    {n : ℕ | (n : ℝ) ^ c < f n}.Infinite ↔
      {n : ℕ | normal n ∧ (n : ℝ) ^ c < f n}.Infinite := by
  constructor
  · intro hin hfin
    obtain ⟨B, hB⟩ := (hfin.image f).bddAbove
    obtain ⟨R, hR⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hc)) (B : ℝ)
    obtain ⟨K, hK⟩ := exists_nat_gt R
    exact hin ((Set.finite_lt_nat K).subset (by
      intro n hn
      change (n : ℝ) ^ c < f n at hn
      have hnpos : 0 < f n := by
        exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg n) c).trans_lt hn
      obtain ⟨m, hm, hnormal, hfm⟩ := descend_to_normal step n hnpos
      have hgood : (m : ℝ) ^ c < f m := by
        rw [hfm]
        exact (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hm) hc.le).trans_lt hn
      have hle : f n ≤ B := hfm ▸ hB (Set.mem_image_of_mem f ⟨hnormal, hgood⟩)
      change n < K
      by_contra! hKN
      have hRN : R ≤ (n : ℝ) := hK.le.trans (Nat.cast_le.mpr hKN)
      have hnb := hR (n : ℝ) hRN
      exact (hnb.trans_lt hn).not_ge (Nat.cast_le.mpr hle)))
  · exact fun h => h.mono (fun _ hx => hx.2)

private theorem fourth_infinite_iff {c : ℝ} (hc : 0 < c) :
    {n : ℕ | (n : ℝ) ^ c < Erdos322.representationCount 4 n}.Infinite ↔
    {n : ℕ | (¬ 16 ∣ n ∧ ¬ 5 ∣ n) ∧ (n : ℝ) ^ c < Erdos322.representationCount 4 n}.Infinite := by
  apply infinite_good_iff_normalized hc
  intro n hn hno
  have hpos := index_pos_of_count_pos (by decide : 0 < 4) hn
  by_cases h16 : 16 ∣ n
  · exact ⟨n / 16, Nat.div_lt_self hpos (by decide), (fourth_mod_sixteen h16).symm⟩
  · have h5 : 5 ∣ n := by by_contra hf; exact hno ⟨h16, hf⟩
    exact shorter_index hpos (by decide) hn (fourth_mod_five h5)

private theorem sixth_infinite_iff {c : ℝ} (hc : 0 < c) :
    {n : ℕ | (n : ℝ) ^ c < Erdos322.representationCount 6 n}.Infinite ↔
    {n : ℕ | (¬ 8 ∣ n ∧ ¬ 9 ∣ n ∧ ¬ 7 ∣ n) ∧
      (n : ℝ) ^ c < Erdos322.representationCount 6 n}.Infinite := by
  apply infinite_good_iff_normalized hc
  intro n hn hno
  have hpos := index_pos_of_count_pos (by decide : 0 < 6) hn
  by_cases h8 : 8 ∣ n
  · exact shorter_index hpos (by decide) hn (sixth_mod_eight h8)
  by_cases h9 : 9 ∣ n
  · exact shorter_index hpos (by decide) hn (sixth_mod_nine h9)
  have h7 : 7 ∣ n := by by_contra hf; exact hno ⟨h8, h9, hf⟩
  exact shorter_index hpos (by decide) hn (sixth_mod_seven h7)



/-- Fourth-power sums at indices preserved after removing forced factors. -/
def H1 : Prop := ∃ c > (0 : ℝ),
  {n : ℕ | (¬ 16 ∣ n ∧ ¬ 5 ∣ n) ∧ (n : ℝ) ^ c < Erdos322.representationCount 4 n}.Infinite

/-- Sixth-power sums at indices preserved after removing forced factors. -/
def H2 : Prop := ∃ c > (0 : ℝ),
  {n : ℕ | (¬ 8 ∣ n ∧ ¬ 9 ∣ n ∧ ¬ 7 ∣ n) ∧
    (n : ℝ) ^ c < Erdos322.representationCount 6 n}.Infinite

/-- The remaining exponents. -/
def H3 : Prop := ∀ k : ℕ, 4 ≤ k → k ≠ 4 → k ≠ 6 → ∃ c > (0 : ℝ),
  {n : ℕ | (n : ℝ) ^ c < Erdos322.representationCount k n}.Infinite

theorem main : H1 → H2 → H3 → OMA.R_Erdos322_erdos_322_R1.H2 := by
  intro h4 h6 hother k hk
  by_cases hk4 : k = 4
  · subst k
    obtain ⟨c, hc, hin⟩ := h4
    exact ⟨c, hc, (fourth_infinite_iff hc).mpr hin⟩
  by_cases hk6 : k = 6
  · subst k
    obtain ⟨c, hc, hin⟩ := h6
    exact ⟨c, hc, (sixth_infinite_iff hc).mpr hin⟩
  exact hother k hk hk4 hk6

end OMA.R_Erdos322_erdos_322_R1_H2_R3
