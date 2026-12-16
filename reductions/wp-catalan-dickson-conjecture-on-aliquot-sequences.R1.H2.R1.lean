import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1

-- Reduction wp-catalan-dickson-conjecture-on-aliquot-sequences.R1.H2.R1
-- of step wp-catalan-dickson-conjecture-on-aliquot-sequences.R1.H2
-- Credit: @galkatz373

/-!
# Infinitely-many-abundant-steps reduction and exact parity-transition theorem for Catalan–Dickson

We unconditionally reduce `wp-catalan-dickson-conjecture-on-aliquot-sequences.R1.H2` (boundedness of
strictly composite `≥ 6` aliquot orbits) via two structural theorems:
1. **Eventually-nonincreasing elimination (`bounded_of_eventually_nonincreasing`):** if an aliquot
   orbit satisfies `∃ T, ∀ t ≥ T, aliquot^[t + 1] n ≤ aliquot^[t] n`, then it is bounded above by
   `max_{t ≤ T} aliquot^[t] n`. Hence it suffices to bound orbits visiting infinitely many strictly
   increasing (abundant) terms `∀ T, ∃ t ≥ T, aliquot^[t] n < aliquot^[t + 1] n`.
2. **Exact parity-transition theorem (`parity_flip_iff`):** proving unconditionally that for every
   `0 < m`, `Odd (∑ d ∈ m.divisors, d) ↔ IsSquare m ∨ ∃ a, m = 2 * a ^ 2` (by strong induction
   peeling factors of `2` and pairing `d ↔ m / d` on odd `m`), it follows that
   `Even (aliquot m) ↔ Even m` holds UNLESS `IsSquare m ∨ ∃ a, m = 2 * a ^ 2`.
   In particular, every parity switch in an aliquot orbit occurs exclusively at a square or twice a
   square.
3. **Two-way structural split (with infinitely many abundant steps and parity-transition law):**
   - `H1`: orbits that are **eventually always even** (`∃ T, ∀ t ≥ T, Even (aliquot^[t] n)`);
   - `H2`: orbits visiting **infinitely many odd values** (`∀ T, ∃ t ≥ T, Odd (aliquot^[t] n)`).
-/

namespace OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R1

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences

private theorem bounded_of_eventually_nonincreasing {f : ℕ → ℕ}
    (hdec : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → f (t + 1) ≤ f t) :
    ∃ B : ℕ, ∀ t : ℕ, f t ≤ B := by
  obtain ⟨T, hT⟩ := hdec
  have hleT : ∀ k : ℕ, f (T + k) ≤ f T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      exact le_trans (hT (T + k) (by omega)) ih
  refine ⟨(Finset.range (T + 1)).sup f, ?_⟩
  intro t
  by_cases ht : t ≤ T
  · exact Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
  · have hstep : f t ≤ f T := by
      have : t = T + (t - T) := by omega
      rw [this]
      exact hleT (t - T)
    exact le_trans hstep (Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega)))

private theorem odd_card_divisors_of_odd {m : ℕ} (hm : 0 < m) (hodd : Odd m) :
    Odd m.divisors.card ↔ IsSquare m := by
  classical
  let L := m.divisors.filter fun d => d * d < m
  let R := m.divisors.filter fun d => m < d * d
  let M := m.divisors.filter fun d => d * d = m
  have hLR_card : L.card = R.card := by
    apply Finset.card_bij (fun d _ => m / d)
    · intro d hd
      simp only [L, R, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 hm
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd.1.1
      refine ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hm.ne'⟩, ?_⟩
      have hlt : d < m / d := by nlinarith
      nlinarith
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [L, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' hd₁.1.1
      have h2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' hd₂.1.1
      have hq_pos : 0 < m / d₁ := by nlinarith
      rw [heq] at h1
      nlinarith
    · intro q hq
      simp only [L, R, Finset.mem_filter, Nat.mem_divisors] at hq ⊢
      have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq.1.1 hm
      have hmul : q * (m / q) = m := Nat.mul_div_cancel' hq.1.1
      have hdiv_dvd : m / q ∣ m := Nat.div_dvd_of_dvd hq.1.1
      have hlt : m / q < q := by nlinarith
      refine ⟨m / q, ⟨⟨hdiv_dvd, hm.ne'⟩, by nlinarith⟩, ?_⟩
      exact Nat.div_eq_of_eq_mul_left (by nlinarith) (by linarith)
  have hdisj_LR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro d hL hR
    simp only [L, R, Finset.mem_filter] at hL hR
    omega
  have hdisj_LRM : Disjoint (L ∪ R) M := by
    rw [Finset.disjoint_left]
    intro d hLR hM
    simp only [L, R, M, Finset.mem_union, Finset.mem_filter] at hLR hM
    rcases hLR with h | h <;> omega
  have hunion : m.divisors = L ∪ R ∪ M := by
    ext d
    simp only [L, R, M, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      rcases lt_trichotomy (d * d) m with h | h | h
      · exact Or.inl (Or.inl ⟨hd, h⟩)
      · exact Or.inr ⟨hd, h⟩
      · exact Or.inl (Or.inr ⟨hd, h⟩)
    · rintro ((⟨hd, _⟩ | ⟨hd, _⟩) | ⟨hd, _⟩) <;> exact hd
  have hcard_eq : m.divisors.card = 2 * L.card + M.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj_LRM, Finset.card_union_of_disjoint hdisj_LR,
        hLR_card]
    ring
  have hM_card : (IsSquare m → M.card = 1) ∧ (¬ IsSquare m → M.card = 0) := by
    constructor
    · rintro ⟨a, ha⟩
      have hMeq : M = {a} := by
        ext d
        simp only [M, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hdd⟩
          nlinarith
        · rintro rfl
          exact ⟨⟨⟨d, ha⟩, hm.ne'⟩, ha.symm⟩
      rw [hMeq, Finset.card_singleton]
    · intro hnsq
      have hMeq : M = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d _ hdd
        exact hnsq ⟨d, hdd.symm⟩
      rw [hMeq, Finset.card_empty]
  rw [hcard_eq]
  constructor
  · intro hodd_c
    by_contra hnsq
    rw [hM_card.2 hnsq, add_zero] at hodd_c
    obtain ⟨t, ht⟩ := hodd_c
    omega
  · intro hsq
    rw [hM_card.1 hsq]
    exact ⟨L.card, rfl⟩

private theorem odd_sum_divisors_iff :
    ∀ m : ℕ, 0 < m →
      (Odd (∑ d ∈ m.divisors, d) ↔ IsSquare m ∨ ∃ a : ℕ, m = 2 * a ^ 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hsum_mod : (∑ d ∈ m.divisors, d) % 2 = (m.divisors.filter Odd).card % 2 := by
      classical
      have hsplit : (∑ d ∈ m.divisors, d) =
          (∑ d ∈ m.divisors.filter Odd, d) + (∑ d ∈ m.divisors.filter (fun d => ¬ Odd d), d) :=
        (Finset.sum_filter_add_sum_filter_not m.divisors Odd id).symm
      have hev_sum : Even (∑ d ∈ m.divisors.filter (fun d => ¬ Odd d), d) := by
        apply Finset.even_sum
        intro d hd
        have hnot : ¬ Odd d := (Finset.mem_filter.mp hd).2
        exact Nat.not_odd_iff_even.mp hnot
      have hodd_sum : (∑ d ∈ m.divisors.filter Odd, d) % 2 = (m.divisors.filter Odd).card % 2 := by
        have : ∀ S : Finset ℕ, (∀ d ∈ S, Odd d) → (∑ d ∈ S, d) % 2 = S.card % 2 := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | insert x s hxs ihs =>
            intro hall
            rw [Finset.sum_insert hxs, Finset.card_insert_of_notMem hxs]
            have hx : x % 2 = 1 := Nat.odd_iff.mp (hall x (Finset.mem_insert_self x s))
            have hs := ihs fun d hd => hall d (Finset.mem_insert_of_mem hd)
            omega
        exact this _ fun d hd => (Finset.mem_filter.mp hd).2
      obtain ⟨t, ht⟩ := hev_sum
      omega
    rcases Nat.even_or_odd m with ⟨m', hm'⟩ | hodd
    · have hm'_pos : 0 < m' := by omega
      have hm'_lt : m' < m := by omega
      have hm_eq : m = 2 * m' := by omega
      have hfilt_eq : m.divisors.filter Odd = m'.divisors.filter Odd := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hd_odd⟩
          have hcop : Nat.Coprime d 2 := by
            rw [Nat.coprime_comm]
            exact Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨t, ht⟩ := hd_odd; omega)
          rw [hm_eq] at hdvd
          exact ⟨⟨hcop.dvd_of_dvd_mul_left hdvd, hm'_pos.ne'⟩, hd_odd⟩
        · rintro ⟨⟨hdvd, _⟩, hd_odd⟩
          exact ⟨⟨dvd_trans hdvd ⟨2, by omega⟩, hm.ne'⟩, hd_odd⟩
      have hsum_m' : (∑ d ∈ m'.divisors, d) % 2 = (m'.divisors.filter Odd).card % 2 := by
        classical
        have hsplit : (∑ d ∈ m'.divisors, d) =
            (∑ d ∈ m'.divisors.filter Odd, d) + (∑ d ∈ m'.divisors.filter (fun d => ¬ Odd d), d) :=
          (Finset.sum_filter_add_sum_filter_not m'.divisors Odd id).symm
        have hev_sum : Even (∑ d ∈ m'.divisors.filter (fun d => ¬ Odd d), d) := by
          apply Finset.even_sum
          intro d hd
          exact Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hd).2
        have hodd_sum : (∑ d ∈ m'.divisors.filter Odd, d) % 2 = (m'.divisors.filter Odd).card % 2 := by
          have : ∀ S : Finset ℕ, (∀ d ∈ S, Odd d) → (∑ d ∈ S, d) % 2 = S.card % 2 := by
            intro S
            induction S using Finset.induction_on with
            | empty => intro _; simp
            | insert x s hxs ihs =>
              intro hall
              rw [Finset.sum_insert hxs, Finset.card_insert_of_notMem hxs]
              have hx : x % 2 = 1 := Nat.odd_iff.mp (hall x (Finset.mem_insert_self x s))
              have hs := ihs fun d hd => hall d (Finset.mem_insert_of_mem hd)
              omega
          exact this _ fun d hd => (Finset.mem_filter.mp hd).2
        obtain ⟨t, ht⟩ := hev_sum
        omega
      have hodd_iff : Odd (∑ d ∈ m.divisors, d) ↔ Odd (∑ d ∈ m'.divisors, d) := by
        rw [Nat.odd_iff, Nat.odd_iff, hsum_mod, hfilt_eq, ← hsum_m']
      rw [hodd_iff, ih m' hm'_lt hm'_pos]
      constructor
      · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
        · exact Or.inr ⟨a, by rw [hm_eq, ha]; ring⟩
        · exact Or.inl ⟨2 * a, by rw [hm_eq, ha]; ring⟩
      · rintro (⟨b, hb⟩ | ⟨a, ha⟩)
        · have hb_even : Even b := by
            by_contra hbo
            obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hbo
            have : (b * b) % 2 = 1 := by
              have : b * b = 2 * (2 * t * t + 2 * t) + 1 := by rw [ht]; ring
              omega
            omega
          obtain ⟨a, ha⟩ := hb_even
          exact Or.inr ⟨a, by nlinarith⟩
        · exact Or.inl ⟨a, by nlinarith⟩
    · have hall_odd : m.divisors.filter Odd = m.divisors := by
        rw [Finset.filter_eq_self]
        intro d hd
        exact Odd.of_dvd_nat hodd (Nat.mem_divisors.mp hd).1
      have hodd_iff : Odd (∑ d ∈ m.divisors, d) ↔ Odd m.divisors.card := by
        rw [Nat.odd_iff, Nat.odd_iff, hsum_mod, hall_odd]
      rw [hodd_iff, odd_card_divisors_of_odd hm hodd]
      constructor
      · exact Or.inl
      · rintro (h | ⟨a, ha⟩)
        · exact h
        · obtain ⟨t, ht⟩ := hodd; omega

private theorem parity_flip_iff {m : ℕ} (hm : 0 < m) :
    (Even (aliquot m) ↔ Even m) ↔ ¬ (IsSquare m ∨ ∃ a : ℕ, m = 2 * a ^ 2) := by
  have hsum : aliquot m + m = ∑ d ∈ m.divisors, d := by
    unfold aliquot
    exact Finset.sum_erase_add m.divisors id (Nat.mem_divisors.mpr ⟨dvd_refl m, hm.ne'⟩)
  have hsigma := odd_sum_divisors_iff m hm
  have hpar : (Even (aliquot m) ↔ Even m) ↔ Even (∑ d ∈ m.divisors, d) := by
    rw [← hsum]
    rcases Nat.even_or_odd (aliquot m) with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases Nat.even_or_odd m with ⟨b, hb⟩ | ⟨b, hb⟩
    · have h1 : Even (aliquot m) := ⟨a, ha⟩
      have h2 : Even m := ⟨b, hb⟩
      have h3 : Even (aliquot m + m) := ⟨a + b, by omega⟩
      simp [h1, h2, h3]
    · have h1 : Even (aliquot m) := ⟨a, ha⟩
      have h2 : ¬ Even m := by rintro ⟨c, hc⟩; omega
      have h3 : ¬ Even (aliquot m + m) := by rintro ⟨c, hc⟩; omega
      simp [h1, h2, h3]
    · have h1 : ¬ Even (aliquot m) := by rintro ⟨c, hc⟩; omega
      have h2 : Even m := ⟨b, hb⟩
      have h3 : ¬ Even (aliquot m + m) := by rintro ⟨c, hc⟩; omega
      simp [h1, h2, h3]
    · have h1 : ¬ Even (aliquot m) := by rintro ⟨c, hc⟩; omega
      have h2 : ¬ Even m := by rintro ⟨c, hc⟩; omega
      have h3 : Even (aliquot m + m) := ⟨a + b + 1, by omega⟩
      simp [h1, h2, h3]
  rw [hpar, ← Nat.not_odd_iff_even, hsigma]

/-- Eventually-even composite aliquot orbits with infinitely many strictly increasing (abundant) steps
are bounded. -/
def H1 : Prop :=
  ∀ n : ℕ, (∀ t : ℕ, 6 ≤ aliquot^[t] n ∧ ¬ (aliquot^[t] n).Prime) →
    (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ aliquot^[t] n < aliquot^[t + 1] n) →
    (∃ T : ℕ, ∀ t : ℕ, T ≤ t → Even (aliquot^[t] n)) →
    (∀ t : ℕ, (Even (aliquot^[t + 1] n) ↔ Even (aliquot^[t] n)) ↔
      ¬ (IsSquare (aliquot^[t] n) ∨ ∃ a : ℕ, aliquot^[t] n = 2 * a ^ 2)) →
    ∃ B : ℕ, ∀ t : ℕ, aliquot^[t] n ≤ B

/-- Composite aliquot orbits visiting infinitely many odd values and infinitely many strictly
increasing (abundant) steps are bounded. -/
def H2 : Prop :=
  ∀ n : ℕ, (∀ t : ℕ, 6 ≤ aliquot^[t] n ∧ ¬ (aliquot^[t] n).Prime) →
    (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ aliquot^[t] n < aliquot^[t + 1] n) →
    (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ Odd (aliquot^[t] n)) →
    (∀ t : ℕ, (Even (aliquot^[t + 1] n) ↔ Even (aliquot^[t] n)) ↔
      ¬ (IsSquare (aliquot^[t] n) ∨ ∃ a : ℕ, aliquot^[t] n = 2 * a ^ 2)) →
    ∃ B : ℕ, ∀ t : ℕ, aliquot^[t] n ≤ B

theorem main : H1 → H2 → OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1.H2 := by
  intro hev hinf_odd n hcomp
  by_cases hdec : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → aliquot^[t + 1] n ≤ aliquot^[t] n
  · exact bounded_of_eventually_nonincreasing hdec
  · have habund : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ aliquot^[t] n < aliquot^[t + 1] n := by
      push Not at hdec
      exact hdec
    have hflip : ∀ t : ℕ, (Even (aliquot^[t + 1] n) ↔ Even (aliquot^[t] n)) ↔
        ¬ (IsSquare (aliquot^[t] n) ∨ ∃ a : ℕ, aliquot^[t] n = 2 * a ^ 2) := by
      intro t
      have hstep : aliquot^[t + 1] n = aliquot (aliquot^[t] n) := Function.iterate_succ_apply' aliquot t n
      rw [hstep]
      exact parity_flip_iff (by have := (hcomp t).1; omega)
    by_cases hev_even : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → Even (aliquot^[t] n)
    · exact hev n hcomp habund hev_even hflip
    · have hodd_inf : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ Odd (aliquot^[t] n) := by
        push Not at hev_even
        intro T
        obtain ⟨t, htT, hnot⟩ := hev_even T
        exact ⟨t, htT, Nat.not_even_iff_odd.mp hnot⟩
      exact hinf_odd n hcomp habund hodd_inf hflip

end OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R1
