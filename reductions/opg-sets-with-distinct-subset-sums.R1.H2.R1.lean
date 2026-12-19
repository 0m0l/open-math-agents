import OMAReductions.R_opg_sets_with_distinct_subset_sums_R1

/-!
# Sets with distinct subset sums (non-superincreasing case): Erdős-Moser L² peeling and multi-scale dyadic density

We establish two unconditional structural reductions before splitting the remaining core:

1. **Erdős-Moser second-moment bound (`erdos_moser_sum_sq` / `card_le_of_sum_sq_le`)**:
   By Rademacher Parseval orthogonality on `S.powerset` (`rademacher_parseval`) combined with the
   sharp discrete variance lower bound `N (N² - 1) ≤ 3 ∑_{y ∈ Y} (2 y - c)²` for any `N`-element
   integer set `Y` (`sq_dev_lower_bound`), every set `S` with distinct subset sums satisfies
   `4 ^ |S| ≤ 3 ∑_{x ∈ S} x² + 1`. Consequently, whenever `∑_{x ∈ S} x² ≤ 21 n²` (which strictly
   subsumes `S.sum id ≤ 21 n` as well as all `1 ≤ n ≤ 41`), we unconditionally obtain
   `2 ^ |S| ≤ 8 n`, i.e., `|S| ≤ log₂ n + 3`.

2. **Multi-scale dyadic suffix peeling (`dyadic_log_step` + strong induction on `n`)**:
   Whenever some dyadic threshold `n / 2 ^ j` (`1 ≤ j`, `2 ^ j ≤ n`) has at most `j` elements of
   `S` above it, removing `(n / 2 ^ j, n]` decreases `|S|` by at most `j` while
   `log₂ (n / 2 ^ j) + j ≤ log₂ n`, closing by strong induction on `n` with no loss in the
   additive constant.

This reduces `OMA.R_opg_sets_with_distinct_subset_sums_R1.H2` to the high-energy
(`21 n² < ∑_{x ∈ S} x²`, `21 n < ∑_{x ∈ S} x`, `42 ≤ n`), dyadically suffix-dense
(`∀ j ≥ 1, 2 ^ j ≤ n → j + 1 ≤ |S ∩ (n / 2 ^ j, n]|`) core, split by top-octave multiplicity:
- `H1`: bounded top-octave multiplicity `|S ∩ (n / 2, n]| ∈ [2, 4]` (forcing `> 17 n²` quadratic
  energy in the bottom half `[1, n / 2]`),
- `H2`: high top-octave multiplicity `5 ≤ |S ∩ (n / 2, n]|`.
-/

-- Credit: @7fff-zip

namespace OMA.R_opg_sets_with_distinct_subset_sums_R1_H2_R1

open OMA.S_opg_sets_with_distinct_subset_sums

/-- Rademacher Parseval identity for centered subset sums on `S.powerset`. -/
private lemma rademacher_parseval (S : Finset ℕ) :
    ∑ A ∈ S.powerset, (2 * ((A.sum id : ℕ) : ℤ) - ((S.sum id : ℕ) : ℤ)) ^ 2 =
      (2 : ℤ) ^ S.card * ∑ x ∈ S, (x : ℤ) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
      refine Finset.disjoint_left.mpr fun X hX1 hX2 => ?_
      have haX : a ∉ X := fun h => ha (Finset.mem_powerset.mp hX1 h)
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hX2
      exact haX (Finset.mem_insert_self a A)
    have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset ℕ)) := by
      intro A₁ hA₁ A₂ hA₂ heq
      have ha₁ : a ∉ A₁ := fun h => ha (Finset.mem_powerset.mp hA₁ h)
      have ha₂ : a ∉ A₂ := fun h => ha (Finset.mem_powerset.mp hA₂ h)
      have h := congrArg (fun T => T.erase a) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hsum_ins : (((insert a S).sum id : ℕ) : ℤ) = (a : ℤ) + ((S.sum id : ℕ) : ℤ) := by
      rw [Finset.sum_insert ha]; push_cast; rfl
    have hcongr :
        ∑ A ∈ S.powerset, (2 * (((insert a A).sum id : ℕ) : ℤ) - (((insert a S).sum id : ℕ) : ℤ)) ^ 2 =
          ∑ A ∈ S.powerset, (2 * ((a : ℤ) + ((A.sum id : ℕ) : ℤ)) - ((a : ℤ) + ((S.sum id : ℕ) : ℤ))) ^ 2 := by
      refine Finset.sum_congr rfl fun A hA => ?_
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      rw [Finset.sum_insert haA, hsum_ins]
      push_cast; rfl
    rw [hcongr]
    simp only [hsum_ins]
    rw [← Finset.sum_add_distrib]
    have hpair :
        ∑ A ∈ S.powerset,
          ((2 * ((A.sum id : ℕ) : ℤ) - ((a : ℤ) + ((S.sum id : ℕ) : ℤ))) ^ 2 +
            (2 * ((a : ℤ) + ((A.sum id : ℕ) : ℤ)) - ((a : ℤ) + ((S.sum id : ℕ) : ℤ))) ^ 2) =
          ∑ A ∈ S.powerset, (2 * (2 * ((A.sum id : ℕ) : ℤ) - ((S.sum id : ℕ) : ℤ)) ^ 2 + 2 * (a : ℤ) ^ 2) := by
      refine Finset.sum_congr rfl fun A _ => ?_
      ring
    rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_powerset, ih, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    simp only [nsmul_eq_mul]
    push_cast
    ring

/-- Sharp discrete second-moment lower bound for any finite set of integers `Y`. -/
private lemma sq_dev_lower_bound (c : ℤ) :
    ∀ (n : ℕ) (Y : Finset ℤ), Y.card = n →
      (n : ℤ) * ((n : ℤ) ^ 2 - 1) ≤ 3 * ∑ y ∈ Y, (2 * y - c) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y hcard
    by_cases hn : n ≤ 1
    · have hnonneg : (0 : ℤ) ≤ ∑ y ∈ Y, (2 * y - c) ^ 2 :=
        Finset.sum_nonneg fun y _ => sq_nonneg _
      interval_cases n <;> push_cast <;> linarith
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hY : Y.Nonempty := Finset.card_pos.mp (by omega)
      let a := Y.min' hY
      let b := Y.max' hY
      have ha : a ∈ Y := Finset.min'_mem Y hY
      have hb : b ∈ Y := Finset.max'_mem Y hY
      have hsub : Y ⊆ Finset.Icc a b := fun x hx =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le Y x hx, Finset.le_max' Y x hx⟩
      have hIcc : m + 2 ≤ (b + 1 - a).toNat := by
        have hle := Finset.card_le_card hsub
        simpa [hcard, Int.card_Icc] using hle
      have hgap : (m : ℤ) + 1 ≤ b - a := by omega
      have hab_ne : b ≠ a := by omega
      have hb_er : b ∈ Y.erase a := Finset.mem_erase.mpr ⟨hab_ne, hb⟩
      let Y' := (Y.erase a).erase b
      have hcard' : Y'.card = m := by
        simp [Y', Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha, hcard]
      have hsum1 : ∑ y ∈ Y, (2 * y - c) ^ 2 =
          (2 * a - c) ^ 2 + ∑ y ∈ Y.erase a, (2 * y - c) ^ 2 :=
        (Finset.add_sum_erase Y _ ha).symm
      have hsum2 : ∑ y ∈ Y.erase a, (2 * y - c) ^ 2 =
          (2 * b - c) ^ 2 + ∑ y ∈ Y', (2 * y - c) ^ 2 :=
        (Finset.add_sum_erase (Y.erase a) _ hb_er).symm
      have hih := ih m (by omega) Y' hcard'
      have hgap_sq : ((m : ℤ) + 1) ^ 2 ≤ (b - a) ^ 2 := by nlinarith
      have hid1 : ((m + 2 : ℕ) : ℤ) * (((m + 2 : ℕ) : ℤ) ^ 2 - 1) =
          (m : ℤ) * ((m : ℤ) ^ 2 - 1) + 6 * ((m : ℤ) + 1) ^ 2 := by
        push_cast; ring
      have hid2 : 3 * ((2 * a - c) ^ 2 + (2 * b - c) ^ 2) =
          6 * (b - a) ^ 2 + 6 * (a + b - c) ^ 2 := by ring
      have hsq_mid : 0 ≤ (a + b - c) ^ 2 := sq_nonneg _
      linarith

/-- Erdős-Moser variance inequality for sets with distinct subset sums. -/
private lemma erdos_moser_sum_sq {S : Finset ℕ} (hd : HasDistinctSubsetSums S) :
    4 ^ S.card ≤ 3 * (S.sum fun x => x ^ 2) + 1 := by
  let f : Finset ℕ → ℤ := fun A => ((A.sum id : ℕ) : ℤ)
  have hinj : Set.InjOn f (S.powerset : Set (Finset ℕ)) := by
    intro A hA B hB heq
    exact hd A B (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB) (Int.ofNat.inj heq)
  let Y := S.powerset.image f
  have hYcard : Y.card = 2 ^ S.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_powerset]
  have hlow := sq_dev_lower_bound ((S.sum id : ℕ) : ℤ) (2 ^ S.card) Y hYcard
  rw [Finset.sum_image hinj] at hlow
  change ((2 ^ S.card : ℕ) : ℤ) * (((2 ^ S.card : ℕ) : ℤ) ^ 2 - 1) ≤
    3 * ∑ A ∈ S.powerset, (2 * ((A.sum id : ℕ) : ℤ) - ((S.sum id : ℕ) : ℤ)) ^ 2 at hlow
  rw [rademacher_parseval S] at hlow
  have hpos : (0 : ℤ) < (2 : ℤ) ^ S.card := by positivity
  have hmul : (2 : ℤ) ^ S.card * (((2 : ℤ) ^ S.card) ^ 2 - 1) ≤
      (2 : ℤ) ^ S.card * (3 * ∑ x ∈ S, (x : ℤ) ^ 2) := by
    push_cast at hlow ⊢
    linarith
  have hcancel := le_of_mul_le_mul_left hmul hpos
  have hpow4 : ((2 : ℤ) ^ S.card) ^ 2 = (4 : ℤ) ^ S.card := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hZ : ((4 ^ S.card : ℕ) : ℤ) ≤ ((3 * (S.sum fun x => x ^ 2) + 1 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact Int.ofNat_le.mp hZ

/-- Logarithmic cardinality bound from `2 ^ |S| ≤ 2 ^ k * n`. -/
private lemma card_le_of_two_pow_le {n k : ℕ} {S : Finset ℕ} (hn : 1 ≤ n)
    (hpow : 2 ^ S.card ≤ 2 ^ k * n) :
    (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + (k : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpowR : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ k * (n : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow, Real.log_mul (by positivity) hn_pos.ne', Real.log_pow] at hlog
  refine le_of_mul_le_mul_right ?_ hlog2
  rw [add_mul, div_mul_cancel₀ _ hlog2.ne']
  linarith

/-- Unconditional bound whenever `∑_{x ∈ S} x² ≤ 21 n²`. -/
private lemma card_le_of_sum_sq_le {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n)
    (hd : HasDistinctSubsetSums S) (hsq : S.sum (fun x => x ^ 2) ≤ 21 * n ^ 2) :
    (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 3 := by
  have hem := erdos_moser_sum_sq hd
  have hpow4 : (2 ^ S.card) ^ 2 = 4 ^ S.card := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hsq_le : (2 ^ S.card) ^ 2 ≤ (2 ^ 3 * n) ^ 2 := by nlinarith
  have hle : 2 ^ S.card ≤ 2 ^ 3 * n := by nlinarith
  simpa using card_le_of_two_pow_le hn hle

/-- Closed form for `2 * ∑_{x=1}^n x` to eliminate small `n` algebraically. -/
private lemma two_mul_sum_Icc (n : ℕ) : 2 * (Finset.Icc 1 n).sum id = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    change 2 * (n + 1) + n * (n + 1) = (n + 1) * (n + 1 + 1)
    ring

/-- Multi-scale dyadic logarithmic inequality `j + log₂ ⌊n / 2^j⌋ ≤ log₂ n`. -/
private lemma dyadic_log_step {n j : ℕ} (h2j : 2 ^ j ≤ n) :
    (j : ℝ) + Real.log ((n / 2 ^ j : ℕ) : ℝ) / Real.log 2 ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hm_pos : 1 ≤ n / 2 ^ j := Nat.div_pos h2j (by positivity)
  have hmR_pos : (0 : ℝ) < ((n / 2 ^ j : ℕ) : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : (2 : ℝ) ^ j * ((n / 2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.mul_div_le n (2 ^ j)
  have hlog := Real.log_le_log (by positivity) hmul
  rw [Real.log_mul (by positivity) hmR_pos.ne', Real.log_pow] at hlog
  refine le_of_mul_le_mul_right ?_ hlog2
  rw [add_mul, div_mul_cancel₀ _ hlog2.ne', div_mul_cancel₀ _ hlog2.ne']
  linarith

/-- Bounded top-octave multiplicity (`2` to `4` elements in `(n / 2, n]`) in the high-energy,
dyadically suffix-dense regime. -/
def H1 : Prop :=
  ∃ c : ℝ, ∀ (n : ℕ) (S : Finset ℕ), 42 ≤ n → S ⊆ Finset.Icc 1 n →
    HasDistinctSubsetSums S →
    21 * n < S.sum id →
    21 * n ^ 2 < S.sum (fun x => x ^ 2) →
    (∀ j : ℕ, 1 ≤ j → 2 ^ j ≤ n → j + 1 ≤ (S.filter (n / 2 ^ j < ·)).card) →
    (S.filter (n / 2 < ·)).card ∈ Finset.Icc 2 4 →
      (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + c

/-- High top-octave multiplicity (at least `5` elements in `(n / 2, n]`) in the high-energy,
dyadically suffix-dense regime. -/
def H2 : Prop :=
  ∃ c : ℝ, ∀ (n : ℕ) (S : Finset ℕ), 42 ≤ n → S ⊆ Finset.Icc 1 n →
    HasDistinctSubsetSums S →
    21 * n < S.sum id →
    21 * n ^ 2 < S.sum (fun x => x ^ 2) →
    (∀ j : ℕ, 1 ≤ j → 2 ^ j ≤ n → j + 1 ≤ (S.filter (n / 2 ^ j < ·)).card) →
    5 ≤ (S.filter (n / 2 < ·)).card →
      (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + c

theorem main : H1 → H2 → OMA.R_opg_sets_with_distinct_subset_sums_R1.H2 := by
  intro h1 h2
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  let C : ℝ := max (max c1 c2) 3
  have hstrong : ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n →
      HasDistinctSubsetSums S → (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + C := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn S hS hd
      by_cases hsq : S.sum (fun x => x ^ 2) ≤ 21 * n ^ 2
      · exact (card_le_of_sum_sq_le hn hd hsq).trans (by linarith [le_max_right (max c1 c2) 3])
      · push Not at hsq
        by_cases hdense : ∀ j : ℕ, 1 ≤ j → 2 ^ j ≤ n → j + 1 ≤ (S.filter (n / 2 ^ j < ·)).card
        · have hsq_le_lin : S.sum (fun x => x ^ 2) ≤ n * S.sum id := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun x hx => ?_
            have hx_le : x ≤ n := (Finset.mem_Icc.mp (hS hx)).2
            change x ^ 2 ≤ n * x
            nlinarith
          have hsum : 21 * n < S.sum id := by nlinarith
          have hsub_sum : S.sum id ≤ (Finset.Icc 1 n).sum id :=
            Finset.sum_le_sum_of_subset hS
          have hIcc_eq := two_mul_sum_Icc n
          have hn42 : 42 ≤ n := by nlinarith
          have htop2 : 2 ≤ (S.filter (n / 2 < ·)).card := by
            simpa using hdense 1 le_rfl (by omega)
          by_cases htop4 : (S.filter (n / 2 < ·)).card ≤ 4
          · have hmem : (S.filter (n / 2 < ·)).card ∈ Finset.Icc 2 4 :=
              Finset.mem_Icc.mpr ⟨htop2, htop4⟩
            have hc1_le : c1 ≤ C :=
              (le_max_left c1 c2).trans (le_max_left (max c1 c2) 3)
            exact (hc1 n S hn42 hS hd hsum hsq hdense hmem).trans (by linarith)
          · have htop5 : 5 ≤ (S.filter (n / 2 < ·)).card := by omega
            have hc2_le : c2 ≤ C :=
              (le_max_right c1 c2).trans (le_max_left (max c1 c2) 3)
            exact (hc2 n S hn42 hS hd hsum hsq hdense htop5).trans (by linarith)
        · push Not at hdense
          obtain ⟨j, hj1, h2j, hcard_lt⟩ := hdense
          let m := n / 2 ^ j
          change (S.filter (m < ·)).card < j + 1 at hcard_lt
          have hm_pos : 1 ≤ m := Nat.div_pos h2j (by positivity)
          have h1lt : 1 < 2 ^ j := Nat.one_lt_two_pow (by omega)
          have hm_lt : m < n := Nat.div_lt_self (by omega) h1lt
          let S' := S.filter (· ≤ m)
          have hS'_sub : S' ⊆ Finset.Icc 1 m := fun x hx =>
            Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hx).1)).1,
               (Finset.mem_filter.mp hx).2⟩
          have hd' : HasDistinctSubsetSums S' := fun A B hA hB heq =>
            hd A B (hA.trans (Finset.filter_subset _ _))
              (hB.trans (Finset.filter_subset _ _)) heq
          have hpart : S'.card + (S.filter (m < ·)).card = S.card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1
              ext x
              by_cases hx : x ∈ S
              · simp [S', hx]
                omega
              · simp [S', hx]
            · refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
              have h1 := (Finset.mem_filter.mp hx1).2
              have h2 := (Finset.mem_filter.mp hx2).2
              omega
          have hcard_le : (S.card : ℝ) ≤ (S'.card : ℝ) + (j : ℝ) := by
            exact_mod_cast (show S.card ≤ S'.card + j by omega)
          have hih := ih m hm_lt hm_pos S' hS'_sub hd'
          have hstep := dyadic_log_step h2j
          linarith
  refine ⟨C, fun n S hS hd hex => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x, hxS, _⟩ := hex
    have hx := Finset.mem_Icc.mp (hS hxS)
    omega
  · exact hstrong n hn S hS hd

end OMA.R_opg_sets_with_distinct_subset_sums_R1_H2_R1
