import OMAReductions.R_oeis_a003016_R1

/-!
# OEIS A003016, R1.H2: column-depth split and strengthened prime-power row ratio

Splits `OMA.R_oeis_a003016_R1.H2` by column depth `k`:
- `H1`: fixed low columns `3 ≤ k ≤ 16` (at most 14 solutions by `choose_row_inj`, provable
  unconditionally).
- `H2`: polylogarithmic near-edge columns `16 < k ≤ (log r)^2` with strengthened ratio
  `16 * p ^ n.factorization p < s.sup Prod.fst`.
- `H3`: intermediate near-edge columns `(log r)^2 < k < exp((log r)^(3/4))` with strengthened
  ratio `16 * p ^ n.factorization p < s.sup Prod.fst`.
-/

open Finset

namespace OMA.R_oeis_a003016_R1_H2_R1

/-- Fixed-column cap: at most 14 left-half representations lie in columns `3 ≤ k ≤ 16`. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ s : Finset (ℕ × ℕ),
    (∀ rk ∈ s, 3 ≤ rk.2 ∧ rk.2 ≤ 16 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n) →
    s.card ≤ 14

/-- Polylogarithmic near-edge columns: `16 < k ≤ (log r)^2`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →
    (∀ p : ℕ, (p ^ n.factorization p) ^ 4 < n) →
    ∀ s : Finset (ℕ × ℕ),
    (∀ p : ℕ, p.Prime → 16 * p ^ n.factorization p < s.sup Prod.fst) →
    (∀ rk ∈ s, rk.1 ≤ n ∧ 16 < rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n ∧
      256 ≤ Real.log (rk.1 : ℝ) ∧
      (rk.2 : ℝ) ≤ (Real.log (rk.1 : ℝ)) ^ 2) →
    (∀ x ∈ s, ∀ y ∈ s, x.2 < y.2 →
      n ∣ (Icc (x.1 - y.1 - (x.2 - 1)) (x.1 - y.1 + (y.2 - 1))).lcm id) →
    s.card ≤ C

/-- Intermediate near-edge columns: `(log r)^2 < k < exp((log r)^(3/4))`. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →
    (∀ p : ℕ, (p ^ n.factorization p) ^ 4 < n) →
    ∀ s : Finset (ℕ × ℕ),
    (∀ p : ℕ, p.Prime → 16 * p ^ n.factorization p < s.sup Prod.fst) →
    (∀ rk ∈ s, rk.1 ≤ n ∧ 16 < rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n ∧
      256 ≤ Real.log (rk.1 : ℝ) ∧
      (Real.log (rk.1 : ℝ)) ^ 2 < (rk.2 : ℝ) ∧
      (rk.2 : ℝ) < Real.exp (Real.log (rk.1 : ℝ) ^ ((3 : ℝ) / 4))) →
    (∀ x ∈ s, ∀ y ∈ s, x.2 < y.2 →
      n ∣ (Icc (x.1 - y.1 - (x.2 - 1)) (x.1 - y.1 + (y.2 - 1))).lcm id) →
    s.card ≤ C

theorem main : H1 → H2 → H3 → OMA.R_oeis_a003016_R1.H2 := by
  classical
  intro h1 h2 h3
  obtain ⟨C₂, h₂⟩ := h2
  obtain ⟨C₃, h₃⟩ := h3
  refine ⟨14 + max 16 C₂ + max 16 C₃, fun n hn hpow s _ hs hgap => ?_⟩
  let s_low := s.filter fun rk => rk.2 ≤ 16
  let s_deep := s.filter fun rk => ¬ rk.2 ≤ 16
  let s_poly := s_deep.filter fun rk => (rk.2 : ℝ) ≤ (Real.log (rk.1 : ℝ)) ^ 2
  let s_mid := s_deep.filter fun rk => ¬ (rk.2 : ℝ) ≤ (Real.log (rk.1 : ℝ)) ^ 2
  have hlow : s_low.card ≤ 14 := by
    apply h1 n s_low
    intro rk hrk
    obtain ⟨hm, hk16⟩ := mem_filter.mp hrk
    obtain ⟨_, hk3, hh, hv, _, _⟩ := hs rk hm
    exact ⟨hk3, hk16, hh, hv⟩
  have hpoly : s_poly.card ≤ max 16 C₂ := by
    by_cases hcap : ∀ p : ℕ, p.Prime → 16 * p ^ n.factorization p < s_poly.sup Prod.fst
    · refine (h₂ n hn hpow s_poly hcap ?_ ?_).trans (le_max_right _ _)
      · intro rk hrk
        obtain ⟨hd, hle⟩ := mem_filter.mp hrk
        obtain ⟨hm, hgt⟩ := mem_filter.mp hd
        obtain ⟨hr, _, hh, hv, hlog, _⟩ := hs rk hm
        exact ⟨hr, by omega, hh, hv, hlog, hle⟩
      · intro x hx y hy hxy
        exact hgap x (mem_filter.mp (mem_filter.mp hx).1).1 y
          (mem_filter.mp (mem_filter.mp hy).1).1 hxy
    · push_neg at hcap
      obtain ⟨p, hp, hcap⟩ := hcap
      have hcount := OMA.R_oeis_a003016_R1.near_edge_card_le_row_div_prime_power
        (R := s_poly.sup Prod.fst) hp s_poly (by
          intro rk hrk
          have hm := (mem_filter.mp (mem_filter.mp hrk).1).1
          obtain ⟨_, hk3, hh, hv, hlog, hedge⟩ := hs rk hm
          exact ⟨le_sup hrk, by omega, hh, hv, hlog, hedge⟩)
      have hqpos : 0 < p ^ n.factorization p := pow_pos hp.pos _
      have hle : s_poly.card ≤ 16 := calc
        s_poly.card ≤ s_poly.sup Prod.fst / (p ^ n.factorization p) := hcount
        _ ≤ 16 := Nat.div_le_of_le_mul (by linarith)
      exact hle.trans (le_max_left _ _)
  have hmid : s_mid.card ≤ max 16 C₃ := by
    by_cases hcap : ∀ p : ℕ, p.Prime → 16 * p ^ n.factorization p < s_mid.sup Prod.fst
    · refine (h₃ n hn hpow s_mid hcap ?_ ?_).trans (le_max_right _ _)
      · intro rk hrk
        obtain ⟨hd, hgt2⟩ := mem_filter.mp hrk
        obtain ⟨hm, hgt⟩ := mem_filter.mp hd
        obtain ⟨hr, _, hh, hv, hlog, hedge⟩ := hs rk hm
        exact ⟨hr, by omega, hh, hv, hlog, lt_of_not_ge hgt2, hedge⟩
      · intro x hx y hy hxy
        exact hgap x (mem_filter.mp (mem_filter.mp hx).1).1 y
          (mem_filter.mp (mem_filter.mp hy).1).1 hxy
    · push_neg at hcap
      obtain ⟨p, hp, hcap⟩ := hcap
      have hcount := OMA.R_oeis_a003016_R1.near_edge_card_le_row_div_prime_power
        (R := s_mid.sup Prod.fst) hp s_mid (by
          intro rk hrk
          have hm := (mem_filter.mp (mem_filter.mp hrk).1).1
          obtain ⟨_, hk3, hh, hv, hlog, hedge⟩ := hs rk hm
          exact ⟨le_sup hrk, by omega, hh, hv, hlog, hedge⟩)
      have hqpos : 0 < p ^ n.factorization p := pow_pos hp.pos _
      have hle : s_mid.card ≤ 16 := calc
        s_mid.card ≤ s_mid.sup Prod.fst / (p ^ n.factorization p) := hcount
        _ ≤ 16 := Nat.div_le_of_le_mul (by linarith)
      exact hle.trans (le_max_left _ _)
  have hsplit1 : s_low.card + s_deep.card = s.card :=
    card_filter_add_card_filter_not (s := s) (p := fun rk => rk.2 ≤ 16)
  have hsplit2 : s_poly.card + s_mid.card = s_deep.card :=
    card_filter_add_card_filter_not (s := s_deep)
      (p := fun rk => (rk.2 : ℝ) ≤ (Real.log (rk.1 : ℝ)) ^ 2)
  omega

end OMA.R_oeis_a003016_R1_H2_R1
