import OMAStatements.S_mo_348741

/-!
Credit: @bigdegenenergy.

The strip along the diagonal has a uniform lattice-point bound. Outside a fixed
strip we assume cancellation of the unweighted character; separately we assume
cancellation for its first moment, and size and angular information for the
unsigned first moments. The exact swap identities turn the signed first
moment into the difference of the two oriented sums.
-/

namespace OMA.R_mo_348741_R2

open Filter Topology
open OMA.S_mo_348741 (Good sumAB sumCD)

/-- A uniform bound for the contribution from the diagonal strip. -/
def H1 : Prop :=
  ∀ N K : ℕ,
    |((sumAB N fun a b => if a - b ≤ K then jacobiSym ((a : ℤ) - b) 3 else 0) : ℝ)|
      ≤ (K : ℝ) * Real.sqrt N

/-- Cancellation in the part outside some fixed, positive-width strip. -/
def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∃ M : ℝ, ∀ᶠ N : ℕ in atTop,
    |((sumAB N fun a b => if K < a - b then jacobiSym ((a : ℤ) - b) 3 else 0) : ℝ)|
      ≤ M * Real.sqrt N

/-- Cancellation for the first signed moment of the gap. -/
def H3 : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ N : ℕ in atTop,
    |((sumAB N fun a b => jacobiSym ((a : ℤ) - b) 3 * ((a : ℤ) - b)) : ℝ)|
      ≤ M * ((N : ℝ) / (1 + Real.log N))

/-- Growth of the smaller-coordinate sum and the unsigned first-moment ratio. -/
def H4 : Prop :=
  (∃ m : ℝ, 0 < m ∧ ∀ᶠ N : ℕ in atTop,
    m * ((N : ℝ) / (1 + Real.log N)) * Real.sqrt N
      ≤ ((sumAB N fun _ b => (b : ℤ)) : ℝ)) ∧
  Tendsto (fun N : ℕ => ((sumAB N fun a _ => (a : ℤ)) : ℝ) /
    ((sumAB N fun _ b => (b : ℤ)) : ℝ)) atTop (𝓝 (1 + Real.sqrt 3))

lemma jacobi_three_values (x : ℤ) :
    jacobiSym x 3 = if x % 3 = 0 then 0 else if x % 3 = 1 then 1 else -1 := by
  have hm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rw [jacobiSym.mod_left x 3]
  change jacobiSym (x % 3) 3 = _
  rcases hm with h | h | h <;> rw [h] <;> norm_num

/-- Count admissible smaller coordinates and, for each, at most `K` larger ones. -/
lemma diagonal_strip : H1 := by
  classical
  intro N K
  let s := Finset.range (N + 1)
  let f (a b : ℕ) : ℝ :=
    if (b < a ∧ 0 < b ∧ Good N (a ^ 2 + a * b + b ^ 2)) ∧ a - b ≤ K
      then (jacobiSym ((a : ℤ) - b) 3 : ℝ) else 0
  have hcast : ((sumAB N fun a b => if a - b ≤ K then
      jacobiSym ((a : ℤ) - b) 3 else 0) : ℝ) = ∑ a ∈ s, ∑ b ∈ s, f a b := by
    unfold sumAB
    push_cast
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : b < a ∧ 0 < b ∧ Good N (a ^ 2 + a * b + b ^ 2) <;>
      by_cases hk : a - b ≤ K <;>
        simp only [f, h, hk, true_and, false_and, and_true, and_false, if_true, if_false,
          ite_self]
  have hpoint (a b : ℕ) : |f a b| ≤
      if 0 < b ∧ b ≤ N.sqrt then (if a ∈ Finset.Ioc b (b + K) then 1 else 0) else 0 := by
    by_cases h : (b < a ∧ 0 < b ∧ Good N (a ^ 2 + a * b + b ^ 2)) ∧ a - b ≤ K
    · obtain ⟨⟨hab, hb, hp⟩, hk⟩ := h
      have hsqrt : b ≤ N.sqrt := by
        apply Nat.le_sqrt.mpr
        have hp' := hp.2.2
        nlinarith
      have ha : a ∈ Finset.Ioc b (b + K) := Finset.mem_Ioc.mpr ⟨hab, by omega⟩
      have hb' : 0 < b ∧ b ≤ N.sqrt := ⟨hb, hsqrt⟩
      simp only [f, if_pos (And.intro (And.intro hab (And.intro hb hp)) hk), if_pos hb', if_pos ha]
      rw [jacobi_three_values]
      split_ifs <;> norm_num
    · rw [show f a b = 0 by exact if_neg h, abs_zero]
      split_ifs <;> norm_num
  have hcolumn (b : ℕ) : (∑ a ∈ s, |f a b|) ≤
      if b ∈ Finset.Ioc 0 N.sqrt then (K : ℝ) else 0 := by
    by_cases hb : 0 < b ∧ b ≤ N.sqrt
    · simp only [Finset.mem_Ioc, if_pos hb]
      calc
        _ ≤ ∑ a ∈ s, (if a ∈ Finset.Ioc b (b + K) then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro a _
          simpa only [if_pos hb] using hpoint a b
        _ = ((s.filter fun a => a ∈ Finset.Ioc b (b + K)).card : ℝ) := by
          rw [← Finset.sum_filter]; simp
        _ ≤ ((Finset.Ioc b (b + K)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (fun a ha => (Finset.mem_filter.mp ha).2)
        _ = (K : ℝ) := by simp
    · simp only [Finset.mem_Ioc, if_neg hb]
      apply Finset.sum_nonpos
      intro a _
      simpa only [if_neg hb] using hpoint a b
  rw [hcast, Finset.sum_comm]
  calc
    |∑ b ∈ s, ∑ a ∈ s, f a b| ≤ ∑ b ∈ s, |∑ a ∈ s, f a b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ s, ∑ a ∈ s, |f a b| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ s, (if b ∈ Finset.Ioc 0 N.sqrt then (K : ℝ) else 0) :=
      Finset.sum_le_sum fun b _ => hcolumn b
    _ = ((s.filter fun b => b ∈ Finset.Ioc 0 N.sqrt).card : ℝ) * K := by
      rw [← Finset.sum_filter]; simp
    _ ≤ ((Finset.Ioc 0 N.sqrt).card : ℝ) * K := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg K)
      exact_mod_cast Finset.card_le_card (fun b hb => (Finset.mem_filter.mp hb).2)
    _ ≤ (K : ℝ) * Real.sqrt N := by
      rw [Nat.card_Ioc, Nat.sub_zero, mul_comm]
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (Nat.cast_nonneg K)

private lemma residues {N a b : ℕ} (h : Good N (a ^ 2 + a * b + b ^ 2)) :
    (((a : ℤ) - b) % 3 = 1 ∧ ((b : ℤ) - a) % 3 = 2) ∨
    (((a : ℤ) - b) % 3 = 2 ∧ ((b : ℤ) - a) % 3 = 1) := by
  have hnorm : ((a : ℤ) ^ 2 + (a : ℤ) * b + (b : ℤ) ^ 2) % 3 = 1 := by
    exact_mod_cast h.2.1
  have e : (a : ℤ) ^ 2 + (a : ℤ) * b + (b : ℤ) ^ 2 =
      ((a : ℤ) - b) ^ 2 + 3 * ((a : ℤ) * b) := by ring
  have hnot : ((a : ℤ) - b) % 3 ≠ 0 := by
    intro hz
    rw [e, Int.add_emod, pow_two, Int.mul_emod ((a : ℤ) - b) ((a : ℤ) - b) 3, hz,
      Int.mul_emod 3 ((a : ℤ) * b) 3] at hnorm
    norm_num at hnorm
  omega

private lemma swap_sum (N : ℕ) (g : ℕ → ℕ → ℤ) :
    sumCD N g = sumAB N (fun a b => if ((a : ℤ) - b) % 3 = 1 then g a b else g b a) := by
  classical
  let s := Finset.range (N + 1)
  let f (a b : ℕ) : ℤ :=
    if 0 < a ∧ 0 < b ∧ ((a : ℤ) - b) % 3 = 1 ∧ Good N (a ^ 2 + a * b + b ^ 2)
      then g a b else 0
  calc
    sumCD N g = ∑ a ∈ s, ∑ b ∈ s,
        ((if b < a then f a b else 0) + (if a < b then f a b else 0)) := by
      change (∑ a ∈ s, ∑ b ∈ s, f a b) = _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rcases lt_trichotomy a b with hab | rfl | hba
      · simp [hab, not_lt_of_gt hab]
      · simp [f]
      · simp [hba, not_lt_of_gt hba]
    _ = ∑ a ∈ s, ∑ b ∈ s, if b < a then f a b + f b a else 0 := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := s) (t := s) (f := fun a b => if a < b then f a b else 0)]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp
    _ = _ := by
      unfold sumAB
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      have e : b ^ 2 + b * a + a ^ 2 = a ^ 2 + a * b + b ^ 2 := by ring
      by_cases hab : b < a
      · by_cases hb : 0 < b
        · have ha : 0 < a := by omega
          by_cases hp : Good N (a ^ 2 + a * b + b ^ 2)
          · rcases residues hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [f, e, hab, ha, hb, h₁, h₂]
          · simp [f, e, hab, hp]
        · simp [f, hab, hb]
      · simp [hab]

private lemma add_cd (N : ℕ) (g h : ℕ → ℕ → ℤ) :
    sumCD N (fun a b => g a b + h a b) = sumCD N g + sumCD N h := by
  classical
  simp only [sumCD, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp

private lemma sub_cd (N : ℕ) (g h : ℕ → ℕ → ℤ) :
    sumCD N (fun a b => g a b - h a b) = sumCD N g - sumCD N h := by
  classical
  simp only [sumCD, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp

private lemma add_ab (N : ℕ) (g h : ℕ → ℕ → ℤ) :
    sumAB N (fun a b => g a b + h a b) = sumAB N g + sumAB N h := by
  classical
  simp only [sumAB, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp

private lemma sum_coords (N : ℕ) :
    (sumCD N fun c _ => (c : ℤ)) + (sumCD N fun _ d => (d : ℤ)) =
      (sumAB N fun a _ => (a : ℤ)) + (sumAB N fun _ b => (b : ℤ)) := by
  rw [← add_cd, ← add_ab, swap_sum]
  simp only [add_comm (_ : ℤ) (_ : ℤ)]
  congr 1
  funext a b
  split_ifs <;> omega

private lemma diff_coords (N : ℕ) :
    (sumCD N fun c _ => (c : ℤ)) - (sumCD N fun _ d => (d : ℤ)) =
      sumAB N (fun a b => jacobiSym ((a : ℤ) - b) 3 * ((a : ℤ) - b)) := by
  rw [← sub_cd, swap_sum]
  unfold sumAB
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs with h
  · dsimp only
    rcases residues h.2.2 with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;>
      rw [jacobi_three_values, h₁] <;> norm_num
  · rfl

private lemma smaller_le_oriented (N : ℕ) :
    (sumAB N fun _ b => (b : ℤ)) ≤ sumCD N (fun _ d => (d : ℤ)) := by
  rw [swap_sum]
  unfold sumAB
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  split_ifs with h
  · dsimp only
    have := h.1
    split_ifs <;> omega
  · exact le_rfl

private lemma bounded_of_eventually_bounded (f : ℕ → ℝ) (M : ℝ)
    (h : ∀ᶠ n in atTop, f n ≤ M) : ∃ C : ℝ, ∀ n, f n ≤ C := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  refine ⟨max M (∑ i ∈ Finset.range k, |f i|), fun n => ?_⟩
  by_cases hn : k ≤ n
  · exact (hk n hn).trans (le_max_left _ _)
  · exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f i|)
      (fun i _ => abs_nonneg (f i)) (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))).trans
      (le_max_right _ _))

private lemma extend_sqrt_bound (f : ℕ → ℝ) (M : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, f n ≤ M * Real.sqrt n) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → f n ≤ C * Real.sqrt n := by
  have he : ∀ᶠ n : ℕ in atTop, f n / Real.sqrt n ≤ M := by
    filter_upwards [h, Nat.eventually_pos] with n hn hp
    exact (div_le_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hp))).2 hn
  obtain ⟨C, hC⟩ := bounded_of_eventually_bounded _ M he
  exact ⟨C, fun n hn => (div_le_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))).1 (hC n)⟩

private lemma extend_inv_sqrt_bound (f : ℕ → ℝ) (M : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, f n ≤ M / Real.sqrt n) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → f n ≤ C / Real.sqrt n := by
  have he : ∀ᶠ n : ℕ in atTop, f n * Real.sqrt n ≤ M := by
    filter_upwards [h, Nat.eventually_pos] with n hn hp
    exact (le_div_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hp))).1 hn
  obtain ⟨C, hC⟩ := bounded_of_eventually_bounded _ M he
  exact ⟨C, fun n hn => (le_div_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))).2 (hC n)⟩

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_348741.main := by
  intro h₁ h₂ h₃ h₄
  constructor
  · obtain ⟨K, _, M, hM⟩ := h₂
    apply extend_sqrt_bound _ ((K : ℝ) + M)
    filter_upwards [hM] with N hN
    have he : sumAB N (fun a b => jacobiSym ((a : ℤ) - b) 3) =
        sumAB N (fun a b => if a - b ≤ K then jacobiSym ((a : ℤ) - b) 3 else 0) +
        sumAB N (fun a b => if K < a - b then jacobiSym ((a : ℤ) - b) 3 else 0) := by
      rw [← add_ab]
      congr 1
      funext a b
      by_cases h : a - b ≤ K <;> simp [h, Nat.not_lt.mpr, Nat.lt_of_not_ge]
    rw [he, Int.cast_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h₁ N K) hN)
  let A : ℕ → ℝ := fun N => ((sumAB N fun a _ => (a : ℤ)) : ℝ)
  let B : ℕ → ℝ := fun N => ((sumAB N fun _ b => (b : ℤ)) : ℝ)
  let U : ℕ → ℝ := fun N => ((sumCD N fun c _ => (c : ℤ)) : ℝ)
  let V : ℕ → ℝ := fun N => ((sumCD N fun _ d => (d : ℤ)) : ℝ)
  let W : ℕ → ℝ := fun N => ((sumAB N fun a b =>
    jacobiSym ((a : ℤ) - b) 3 * ((a : ℤ) - b)) : ℝ)
  have hsum (N : ℕ) : U N + V N = A N + B N := by
    dsimp [A, B, U, V]
    exact_mod_cast sum_coords N
  have hdiff (N : ℕ) : U N - V N = W N := by
    dsimp [U, V, W]
    exact_mod_cast diff_coords N
  have hBV (N : ℕ) : B N ≤ V N := by
    dsimp [B, V]
    exact_mod_cast smaller_le_oriented N
  obtain ⟨M, hM, hW⟩ := h₃
  obtain ⟨⟨m, hm, hB⟩, hA⟩ := h₄
  have hrate : ∀ᶠ N : ℕ in atTop,
      0 < B N ∧ |W N| ≤ (M / m / Real.sqrt N) * B N := by
    filter_upwards [hW, hB, Nat.eventually_pos] with N hw hb hp
    change |W N| ≤ M * ((N : ℝ) / (1 + Real.log N)) at hw
    change m * ((N : ℝ) / (1 + Real.log N)) * Real.sqrt N ≤ B N at hb
    have hn : (0 : ℝ) < N := Nat.cast_pos.2 hp
    have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
    have hs := Real.sqrt_pos.2 hn
    have ht : 0 < (N : ℝ) / (1 + Real.log N) := div_pos hn (by linarith)
    refine ⟨(mul_pos (mul_pos hm ht) hs).trans_le hb, hw.trans ?_⟩
    calc
      _ = (M / m / Real.sqrt N) * (m * ((N : ℝ) / (1 + Real.log N)) * Real.sqrt N) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  constructor
  · have he : ∀ᶠ N : ℕ in atTop, |U N / V N - 1| ≤ M / m / Real.sqrt N := by
      filter_upwards [hrate] with N ⟨hp, hw⟩
      have hv := hp.trans_le (hBV N)
      have heq : U N / V N - 1 = W N / V N := by
        rw [← hdiff N]
        field_simp
      rw [heq, abs_div, abs_of_pos hv]
      exact (div_le_iff₀ hv).2 (hw.trans (mul_le_mul_of_nonneg_left (hBV N) (by positivity)))
    obtain ⟨C, hC⟩ := extend_inv_sqrt_bound _ (M / m) he
    exact ⟨C, fun N hN => hC N (by omega)⟩
  · have hzero : Tendsto (fun N : ℕ => M / m / Real.sqrt N) atTop (𝓝 0) := by
      have hi := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa only [Function.comp_apply, ← div_eq_mul_inv, mul_zero] using hi.const_mul (M / m)
    have hsmall : Tendsto (fun N => W N / B N) atTop (𝓝 0) := by
      have hbound : ∀ᶠ N : ℕ in atTop, |W N / B N| ≤ M / m / Real.sqrt N := by
        filter_upwards [hrate] with N ⟨hb, hw⟩
        rw [abs_div, abs_of_pos hb]
        exact (div_le_iff₀ hb).2 hw
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hzero.neg) hzero
        (hbound.mono fun N h => (abs_le.mp h).1) (hbound.mono fun N h => (abs_le.mp h).2)
    change Tendsto (fun N => U N / B N) atTop (𝓝 (1 + Real.sqrt 3 / 2))
    have he : (fun N => (A N / B N + 1 + W N / B N) / 2) =ᶠ[atTop]
        (fun N => U N / B N) := by
      filter_upwards [hrate] with N ⟨hp, _⟩
      have hs' : A N + B N + W N = 2 * U N := by linarith [hsum N, hdiff N]
      field_simp
      linarith
    have ht := ((hA.add_const (1 : ℝ)).add hsmall).div_const (2 : ℝ)
    rw [show (1 + Real.sqrt 3 + 1 + 0) / 2 = 1 + Real.sqrt 3 / 2 by ring] at ht
    exact ht.congr' he

end OMA.R_mo_348741_R2
