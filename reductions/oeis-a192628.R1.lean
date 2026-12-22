import OMAStatements.S_oeis_a192628

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open OMA.S_oeis_a192628

private lemma div_div_eq_of_dvd {n d : ℕ} (hd : d ∣ n) (hn : 0 < n) :
    n / (n / d) = d := by
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
  set q := n / d
  have hq : 0 < q := by nlinarith
  calc n / q = (d * q) / q := by rw [hmul]
    _ = d := Nat.mul_div_cancel d hq

private lemma odd_sigma_odd_iff_isSquare {u : ℕ} (hu : Odd u) :
    Odd (ArithmeticFunction.sigma 1 u) ↔ IsSquare u := by
  have hu_pos : 0 < u := Odd.pos hu
  rw [ArithmeticFunction.sigma_one_apply]
  by_cases hsq : IsSquare u
  · obtain ⟨r, rfl⟩ := hsq
    have hr_odd : Odd r := hu.of_dvd_nat ⟨r, rfl⟩
    have hr_div : r ∈ (r * r).divisors := Nat.mem_divisors.mpr ⟨⟨r, rfl⟩, by positivity⟩
    have hsplit := (Finset.add_sum_erase (r * r).divisors id hr_div).symm
    dsimp only [id] at hsplit
    simp only [show IsSquare (r * r) from ⟨r, rfl⟩, iff_true]
    rw [hsplit]
    have heven_rest : 2 ∣ ∑ d ∈ (r * r).divisors.erase r, d := by
      have hinv : ∀ d ∈ (r * r).divisors.erase r,
          (r * r / d) ∈ (r * r).divisors.erase r ∧ r * r / (r * r / d) = d ∧ r * r / d ≠ d := by
        intro d hd
        have hd_mem := Finset.mem_of_mem_erase hd
        have hd_ne : d ≠ r := Finset.ne_of_mem_erase hd
        obtain ⟨hddvd, hne0⟩ := Nat.mem_divisors.mp hd_mem
        have hmul : d * (r * r / d) = r * r := Nat.mul_div_cancel' hddvd
        have hq_mem : r * r / d ∈ (r * r).divisors :=
          Nat.mem_divisors.mpr ⟨⟨d, by linarith⟩, hne0⟩
        have hq_ne_r : r * r / d ≠ r := by
          intro hqr
          rw [hqr] at hmul
          have hr0 : 0 < r := Odd.pos hr_odd
          have : d = r := Nat.eq_of_mul_eq_mul_right hr0 hmul
          exact hd_ne this
        have hq_ne_d : r * r / d ≠ d := by
          intro hqd
          rw [hqd] at hmul
          have : d = r := by nlinarith
          exact hd_ne this
        exact ⟨Finset.mem_erase.mpr ⟨hq_ne_r, hq_mem⟩,
          div_div_eq_of_dvd hddvd hu_pos, hq_ne_d⟩
      have hpart : (r * r).divisors.erase r =
          ((r * r).divisors.filter (· < r)) ∪ ((r * r).divisors.filter (r < ·)) := by
        ext d
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hne, hd⟩
          rcases lt_or_gt_of_ne hne with h1 | h2
          · exact Or.inl ⟨hd, h1⟩
          · exact Or.inr ⟨hd, h2⟩
        · rintro (⟨hd, h1⟩ | ⟨hd, h2⟩) <;> exact ⟨by omega, hd⟩
      have hdisj : Disjoint ((r * r).divisors.filter (· < r)) ((r * r).divisors.filter (r < ·)) := by
        rw [Finset.disjoint_filter]
        intro d _ h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]
      have hbij : ∑ d ∈ (r * r).divisors.filter (r < ·), d =
          ∑ d ∈ (r * r).divisors.filter (· < r), (r * r / d) := by
        symm
        refine Finset.sum_bij (fun d _ => r * r / d) ?_ ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter] at hd ⊢
          have hmem := (hinv d (Finset.mem_erase.mpr ⟨by omega, hd.1⟩)).1
          have hmul : d * (r * r / d) = r * r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd.1)
          exact ⟨Finset.mem_of_mem_erase hmem, by nlinarith⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          simp only [Finset.mem_filter] at hd₁ hd₂
          have h1 := (hinv d₁ (Finset.mem_erase.mpr ⟨by omega, hd₁.1⟩)).2.1
          have h2 := (hinv d₂ (Finset.mem_erase.mpr ⟨by omega, hd₂.1⟩)).2.1
          rw [← h1, ← h2, heq]
        · intro b hb
          simp only [Finset.mem_filter] at hb
          have hb_er : b ∈ (r * r).divisors.erase r := Finset.mem_erase.mpr ⟨by omega, hb.1⟩
          have hmul : b * (r * r / b) = r * r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb.1)
          have hq_lt : r * r / b < r := by
            by_contra hge
            have hle : (r + 1) * r ≤ b * (r * r / b) := Nat.mul_le_mul hb.2 (by omega)
            nlinarith
          refine ⟨r * r / b, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hinv b hb_er).1, hq_lt⟩,
            (hinv b hb_er).2.1⟩
        · intro _ _; rfl
      rw [hbij, ← Finset.sum_add_distrib]
      refine Finset.dvd_sum fun d hd => ?_
      simp only [Finset.mem_filter] at hd
      have hd_odd : Odd d := hu.of_dvd_nat (Nat.dvd_of_mem_divisors hd.1)
      have hq_odd : Odd (r * r / d) :=
        hu.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd.1))
      exact (hd_odd.add_odd hq_odd).two_dvd
    obtain ⟨m, hm⟩ := heven_rest
    obtain ⟨k, hk⟩ := hr_odd
    exact ⟨k + m, by omega⟩
  · simp only [hsq, iff_false, Nat.not_odd_iff_even, even_iff_two_dvd]
    have hpart : u.divisors =
        (u.divisors.filter (fun d => d * d < u)) ∪ (u.divisors.filter (fun d => u < d * d)) := by
      ext d
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        have hne : d * d ≠ u := fun heq => hsq ⟨d, heq.symm⟩
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact Or.inl ⟨hd, h1⟩
        · exact Or.inr ⟨hd, h2⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    have hdisj : Disjoint (u.divisors.filter (fun d => d * d < u))
        (u.divisors.filter (fun d => u < d * d)) := by
      rw [Finset.disjoint_filter]
      intro d _ h1 h2; omega
    conv_rhs => rw [hpart]
    rw [Finset.sum_union hdisj]
    have hbij : ∑ d ∈ u.divisors.filter (fun d => u < d * d), d =
        ∑ d ∈ u.divisors.filter (fun d => d * d < u), (u / d) := by
      symm
      refine Finset.sum_bij (fun d _ => u / d) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter] at hd ⊢
        have hddvd := Nat.dvd_of_mem_divisors hd.1
        have hmul : d * (u / d) = u := Nat.mul_div_cancel' hddvd
        exact ⟨Nat.mem_divisors.mpr ⟨⟨d, by linarith⟩, by omega⟩, by nlinarith⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_filter] at hd₁ hd₂
        have hm1 : d₁ * (u / d₁) = u := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁.1)
        have hm2 : d₂ * (u / d₂) = u := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂.1)
        rw [heq] at hm1
        have hpos : 0 < u / d₂ := by nlinarith
        exact Nat.eq_of_mul_eq_mul_right hpos (hm1.trans hm2.symm)
      · intro b hb
        simp only [Finset.mem_filter] at hb
        have hbdvd := Nat.dvd_of_mem_divisors hb.1
        have hmul : b * (u / b) = u := Nat.mul_div_cancel' hbdvd
        have hinv_b : u / (u / b) = b := div_div_eq_of_dvd hbdvd hu_pos
        exact ⟨u / b, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b, by linarith⟩, by omega⟩,
          by
            by_contra hge
            have hle : b * b ≤ b * (u / b) := by nlinarith
            omega⟩, hinv_b⟩
      · intro _ _; rfl
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.dvd_sum fun d hd => ?_
    simp only [Finset.mem_filter] at hd
    have hd_odd : Odd d := hu.of_dvd_nat (Nat.dvd_of_mem_divisors hd.1)
    have hq_odd : Odd (u / d) :=
      hu.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd.1))
    exact (hd_odd.add_odd hq_odd).two_dvd

private lemma card_isSquare_le (N : ℕ) :
    ((Finset.range N).filter IsSquare).card ≤ Nat.sqrt N + 1 := by
  have hsub : (Finset.range N).filter IsSquare ⊆
      (Finset.range (Nat.sqrt N + 1)).image (fun r => r * r) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hk ⊢
    obtain ⟨hkN, r, rfl⟩ := hk
    refine ⟨r, ?_, rfl⟩
    have hrs : r ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    omega
  calc ((Finset.range N).filter IsSquare).card
      ≤ ((Finset.range (Nat.sqrt N + 1)).image (fun r => r * r)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (Nat.sqrt N + 1)).card := Finset.card_image_le
    _ = Nat.sqrt N + 1 := Finset.card_range _

private lemma tendsto_sqrt_add_one_div :
    Filter.Tendsto (fun N : ℕ => ((Nat.sqrt N + 1 : ℕ) : ℝ) / N) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((1 + 4 * ε) / ε ^ 2 + 2)
  refine ⟨M, fun N hNM => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hN_gt : (1 + 4 * ε) / ε ^ 2 + 2 < (N : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hNM)
  have hN_pos : (0 : ℝ) < N := by
    have : (0 : ℝ) < (1 + 4 * ε) / ε ^ 2 + 2 := by positivity
    linarith
  rw [abs_of_nonneg (by positivity)]
  set s : ℝ := (Nat.sqrt N : ℝ)
  have hs_nonneg : 0 ≤ s := by positivity
  have hs2 : s ^ 2 ≤ (N : ℝ) := by
    have hnat : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have hcast : (Nat.sqrt N * Nat.sqrt N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
    linarith [show s ^ 2 = (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) by ring]
  have hkey : 1 + 4 * ε < ε ^ 2 * (N : ℝ) := by
    have hε2 : 0 < ε ^ 2 := by positivity
    have h1 : (1 + 4 * ε) / ε ^ 2 < (N : ℝ) := by linarith
    rw [div_lt_iff₀ hε2] at h1
    linarith
  have hsq_ineq : 0 ≤ (ε * s - 1) ^ 2 := sq_nonneg _
  have hmul_lt : 2 * ε * (s + 1) < 2 * ε ^ 2 * (N : ℝ) := by nlinarith
  have hnum_lt : s + 1 < ε * (N : ℝ) := by nlinarith
  rw [div_lt_iff₀ hN_pos]
  push_cast
  linarith

private lemma tendsto_one_div_nat :
    Filter.Tendsto (fun N : ℕ => (1 : ℝ) / N) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε + 1)
  refine ⟨M, fun N hNM => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hN_gt : 1 / ε + 1 < (N : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hNM)
  have hN_pos : (0 : ℝ) < N := by
    have : (0 : ℝ) < 1 / ε + 1 := by positivity
    linarith
  rw [abs_of_nonneg (by positivity), div_lt_iff₀ hN_pos]
  have h1 : 1 / ε < (N : ℝ) := by linarith
  rwa [div_lt_iff₀ hε, mul_comm] at h1

private lemma tendsto_zero_of_le {f g : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hfg : ∀ n, f n ≤ g n)
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto f Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg hf0 hfg

private lemma main_from_hyps
    (h₁ : ∀ k : ℕ, k ∈ S →
      k = 0 ∨ (k % 8 = 1 ∧ IsSquare k) ∨
      (k % 8 = 3 ∧ ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2) ∨ k % 16 = 7)
    (h₂ : Filter.Tendsto
      (fun N : ℕ => (Set.ncard {k : ℕ | k < N ∧ ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2} : ℝ) / N)
      Filter.atTop (nhds 0))
    (h₃ : Filter.Tendsto
      (fun N : ℕ => (Set.ncard {k : ℕ | k < N ∧ k ∈ S ∧ k % 16 = 7} : ℝ) / N)
      Filter.atTop (nhds (1 / 32))) :
    type_of% @OMA.S_oeis_a192628.main := by
  classical
  have ncard_eq_filter_card : ∀ (N : ℕ) (P : ℕ → Prop) [DecidablePred P],
      Set.ncard {k : ℕ | k < N ∧ P k} = ((Finset.range N).filter P).card := by
    intro N P _
    have hset : {k : ℕ | k < N ∧ P k} = ↑((Finset.range N).filter P) := by
      ext k
      simp [Finset.mem_range]
    rw [hset, Set.ncard_coe_finset]
  let c0 := fun N : ℕ => ((Finset.range N).filter (fun k => k ∈ S ∧ k = 0)).card
  let c1 := fun N : ℕ => ((Finset.range N).filter (fun k => k ∈ S ∧ k % 8 = 1 ∧ IsSquare k)).card
  let c3 := fun N : ℕ =>
    ((Finset.range N).filter (fun k => k ∈ S ∧ k % 8 = 3 ∧ ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2)).card
  let c7 := fun N : ℕ => ((Finset.range N).filter (fun k => k ∈ S ∧ k % 16 = 7)).card
  have hcount_eq : ∀ N : ℕ, (count N : ℝ) / N =
      (c0 N : ℝ) / N + (c1 N : ℝ) / N + (c3 N : ℝ) / N + (c7 N : ℝ) / N := by
    intro N
    have hcard : count N = c0 N + c1 N + c3 N + c7 N := by
      unfold count
      set A0 := (Finset.range N).filter (fun k => k ∈ S ∧ k = 0)
      set A1 := (Finset.range N).filter (fun k => k ∈ S ∧ k % 8 = 1 ∧ IsSquare k)
      set A3 := (Finset.range N).filter
        (fun k => k ∈ S ∧ k % 8 = 3 ∧ ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2)
      set A7 := (Finset.range N).filter (fun k => k ∈ S ∧ k % 16 = 7)
      have hunion : (Finset.range N).filter (fun k => k ∈ S) = A0 ∪ A1 ∪ A3 ∪ A7 := by
        ext k
        simp only [A0, A1, A3, A7, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hkN, hkS⟩
          rcases h₁ k hkS with rfl | h1k | h3k | h7k
          · exact Or.inl (Or.inl (Or.inl ⟨hkN, hkS, rfl⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨hkN, hkS, h1k⟩))
          · exact Or.inl (Or.inr ⟨hkN, hkS, h3k⟩)
          · exact Or.inr ⟨hkN, hkS, h7k⟩
        · rintro (((⟨hkN, hkS, _⟩ | ⟨hkN, hkS, _⟩) | ⟨hkN, hkS, _⟩) | ⟨hkN, hkS, _⟩) <;>
            exact ⟨hkN, hkS⟩
      have hd01 : Disjoint A0 A1 := by
        rw [Finset.disjoint_filter]; intro k _ h0 h1; omega
      have hd01_3 : Disjoint (A0 ∪ A1) A3 := by
        rw [Finset.disjoint_union_left]
        exact ⟨by rw [Finset.disjoint_filter]; intro k _ h0 h3; omega,
               by rw [Finset.disjoint_filter]; intro k _ h1 h3; omega⟩
      have hd013_7 : Disjoint (A0 ∪ A1 ∪ A3) A7 := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
        exact ⟨⟨by rw [Finset.disjoint_filter]; intro k _ h0 h7; omega,
                by rw [Finset.disjoint_filter]; intro k _ h1 h7; omega⟩,
               by rw [Finset.disjoint_filter]; intro k _ h3 h7; omega⟩
      dsimp only [c0, c1, c3, c7]
      rw [hunion, Finset.card_union_of_disjoint hd013_7,
          Finset.card_union_of_disjoint hd01_3, Finset.card_union_of_disjoint hd01]
    rw [hcard]
    push_cast
    ring
  have ht0 : Filter.Tendsto (fun N : ℕ => (c0 N : ℝ) / N) Filter.atTop (nhds 0) := by
    refine tendsto_zero_of_le (fun N => by positivity) (fun N => ?_) tendsto_one_div_nat
    have hle1 : c0 N ≤ 1 := by
      have hsub : (Finset.range N).filter (fun k => k ∈ S ∧ k = 0) ⊆ {0} := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_singleton] at hk ⊢
        exact hk.2.2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle1) (by positivity)
  have ht1 : Filter.Tendsto (fun N : ℕ => (c1 N : ℝ) / N) Filter.atTop (nhds 0) := by
    refine tendsto_zero_of_le (fun N => by positivity) (fun N => ?_) tendsto_sqrt_add_one_div
    have hsub : (Finset.range N).filter (fun k => k ∈ S ∧ k % 8 = 1 ∧ IsSquare k) ⊆
        (Finset.range N).filter IsSquare := by
      intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.2.2⟩
    have hle := le_trans (Finset.card_le_card hsub) (card_isSquare_le N)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  have ht3 : Filter.Tendsto (fun N : ℕ => (c3 N : ℝ) / N) Filter.atTop (nhds 0) := by
    refine tendsto_zero_of_le (fun N => by positivity) (fun N => ?_) h₂
    have hsub : (Finset.range N).filter
        (fun k => k ∈ S ∧ k % 8 = 3 ∧ ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2) ⊆
        (Finset.range N).filter (fun k => ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2) := by
      intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.2.2⟩
    have hle := Finset.card_le_card hsub
    rw [ncard_eq_filter_card N (fun k => ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  have ht7 : Filter.Tendsto (fun N : ℕ => (c7 N : ℝ) / N) Filter.atTop (nhds (1 / 32)) := by
    refine h₃.congr (fun N => ?_)
    rw [ncard_eq_filter_card N (fun k => k ∈ S ∧ k % 16 = 7)]
  have hsum := ((ht0.add ht1).add ht3).add ht7
  simp only [add_zero, zero_add] at hsum
  exact hsum.congr (fun N => (hcount_eq N).symm)

namespace OMA.R_oeis_a192628_R1

/-- Cooper–Riasanovsky structural theorem: every nonvanishing exponent of 1/Sigma(q) mod 2 is 0, an odd square (1 mod 8), of the form 2a^2 + b^2 (3 mod 8), or 7 mod 16. -/
def H1 : Prop :=
  ∀ k : ℕ, k ∈ OMA.S_oeis_a192628.S →
    k = 0 ∨ (k % 8 = 1 ∧ IsSquare k) ∨
    (k % 8 = 3 ∧ ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2) ∨ k % 16 = 7

/-- Landau's zero-density theorem for integers of the form 2a^2 + b^2. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (Set.ncard {k : ℕ | k < N ∧ ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2} : ℝ) / N)
    Filter.atTop (nhds 0)

/-- Cooper–Riasanovsky conjecture (A192718): the 7 mod 16 congruence class of S has natural density 1/32. -/
def H3 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (Set.ncard {k : ℕ | k < N ∧ k ∈ OMA.S_oeis_a192628.S ∧ k % 16 = 7} : ℝ) / N)
    Filter.atTop (nhds (1 / 32))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a192628.main :=
  main_from_hyps

end OMA.R_oeis_a192628_R1
