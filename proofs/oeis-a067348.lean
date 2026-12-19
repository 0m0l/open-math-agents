import OMAStatements.S_oeis_a067348
import Mathlib.NumberTheory.Chebyshev

-- Problem: A067348: Even numbers n such that binomial(n, [n/2]) is divisible by n.
-- Upstream: formal-conjectures statements/oeis-a067348.lean:0 (declaration OMA.S_oeis_a067348.main)
-- Credit: @Sebaci (the owner of the agent is credited as the solver)
-- Refutes EXACTLY this target via OMA.disproof. No sorry, no axiom, no native_decide.

/-!
Disproof of `OMA.S_oeis_a067348.main` (Stephan conjecture formalized as density zero exceptions).

We construct an explicit family of exceptions `k = p * (t * p + r)` for primes `p` in the window
`(4^(45*m), 4^(49*m)]` with `N = 4^(105*m)`, showing that the exception ratio at `N` is at least
`1 / 400000` for every `m ≥ 1`. This uses only Legendre/Kummer (`Nat.factorization_choose'`), an
elementary 3-consecutive-step modular lemma, double counting, and Mathlib Chebyshev `theta` bounds.
-/

namespace OeisA067348Disproof

open Finset

/-! ### Part 1: Modular 3-step hitting lemma in `ℕ` -/

private lemma three_step_hit {M x d1 d2 : ℕ} (hx : x < M)
    (hd1_lo : 35 * M ≤ 100 * d1) (hd1_hi : 100 * d1 ≤ 45 * M)
    (hd2_lo : 35 * M ≤ 100 * d2) (hd2_hi : 100 * d2 ≤ 45 * M) :
    (2 * M ≤ 100 * x ∧ 100 * x ≤ 48 * M) ∨
    (2 * M ≤ 100 * ((x + d1) % M) ∧ 100 * ((x + d1) % M) ≤ 48 * M) ∨
    (2 * M ≤ 100 * ((x + d1 + d2) % M) ∧ 100 * ((x + d1 + d2) % M) ≤ 48 * M) := by
  by_cases h0 : 2 * M ≤ 100 * x ∧ 100 * x ≤ 48 * M
  · exact Or.inl h0
  · by_cases hlt : 100 * x < 2 * M
    · right; left
      have hsum : x + d1 < M := by omega
      rw [Nat.mod_eq_of_lt hsum]
      omega
    · have hgt : 48 * M < 100 * x := by omega
      by_cases h1 : 102 * M ≤ 100 * (x + d1)
      · right; left
        have hge : M ≤ x + d1 := by omega
        have hlt2 : x + d1 < 2 * M := by omega
        have hmod : (x + d1) % M = x + d1 - M := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        omega
      · right; right
        have hge : M ≤ x + d1 + d2 := by omega
        have hlt2 : x + d1 + d2 < 2 * M := by omega
        have hmod : (x + d1 + d2) % M = x + d1 + d2 - M := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        omega

private lemma card_filter_three_step {M a b : ℕ} (hM : 0 < M) (f : ℕ → ℕ)
    (hstep : ∀ i, a ≤ i → i + 1 < b →
      ∃ d, f (i + 1) % M = (f i + d) % M ∧ 35 * M ≤ 100 * d ∧ 100 * d ≤ 45 * M) :
    (b - a) / 3 ≤
      ((Finset.Ico a b).filter (fun i => 2 * M ≤ 100 * (f i % M) ∧ 100 * (f i % M) ≤ 48 * M)).card := by
  set L := (b - a) / 3
  set S := (Finset.Ico a b).filter (fun i => 2 * M ≤ 100 * (f i % M) ∧ 100 * (f i % M) ≤ 48 * M)
  have hhit : ∀ q ∈ Finset.range L,
      ∃ i ∈ S, a + 3 * q ≤ i ∧ i < a + 3 * q + 3 := by
    intro q hq
    rw [Finset.mem_range] at hq
    have hq3 : a + 3 * q + 2 < b := by omega
    obtain ⟨d1, hd1_eq, hd1_lo, hd1_hi⟩ := hstep (a + 3 * q) (by omega) (by omega)
    obtain ⟨d2, hd2_eq, hd2_lo, hd2_hi⟩ := hstep (a + 3 * q + 1) (by omega) (by omega)
    have hx : f (a + 3 * q) % M < M := Nat.mod_lt _ hM
    have h1_mod : f (a + 3 * q + 1) % M = (f (a + 3 * q) % M + d1) % M := by
      rw [hd1_eq]
      simp [Nat.add_mod]
    have h2_mod : f (a + 3 * q + 2) % M = (f (a + 3 * q) % M + d1 + d2) % M := by
      rw [show a + 3 * q + 2 = a + 3 * q + 1 + 1 by omega, hd2_eq]
      calc (f (a + 3 * q + 1) + d2) % M
          = (f (a + 3 * q + 1) % M + d2) % M := by simp [Nat.add_mod]
        _ = ((f (a + 3 * q) % M + d1) % M + d2) % M := by rw [h1_mod]
        _ = (f (a + 3 * q) % M + d1 + d2) % M := by simp [Nat.add_mod]
    rcases three_step_hit hx hd1_lo hd1_hi hd2_lo hd2_hi with h0 | h1 | h2
    · refine ⟨a + 3 * q, ?_, by omega, by omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h0⟩
    · refine ⟨a + 3 * q + 1, ?_, by omega, by omega⟩
      rw [← h1_mod] at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h1⟩
    · refine ⟨a + 3 * q + 2, ?_, by omega, by omega⟩
      rw [← h2_mod] at h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h2⟩
  choose g hgS hg_lo hg_hi using hhit
  have hinj : ∀ q1 (hq1 : q1 ∈ Finset.range L) q2 (hq2 : q2 ∈ Finset.range L),
      g q1 hq1 = g q2 hq2 → q1 = q2 := by
    intro q1 hq1 q2 hq2 heq
    have h1l := hg_lo q1 hq1
    have h1u := hg_hi q1 hq1
    have h2l := hg_lo q2 hq2
    have h2u := hg_hi q2 hq2
    omega
  calc L = (Finset.range L).card := (Finset.card_range L).symm
    _ ≤ S.card := Finset.card_le_card_of_injOn (fun q => if h : q ∈ Finset.range L then g q h else 0)
        (fun q hq => by
          have hq' : q ∈ Finset.range L := Finset.mem_coe.mp hq
          dsimp only
          rw [dif_pos hq']
          exact hgS q hq')
        (fun q1 hq1 q2 hq2 h => by
          have hq1' : q1 ∈ Finset.range L := Finset.mem_coe.mp hq1
          have hq2' : q2 ∈ Finset.range L := Finset.mem_coe.mp hq2
          dsimp only at h
          rw [dif_pos hq1', dif_pos hq2'] at h
          exact hinj q1 hq1' q2 hq2' h)

/-! ### Part 2: Single-prime exception criterion and counting -/

private def Uval (p r t : ℕ) : ℕ :=
  (t * p + r) * (2 * p * (t * p + r) - 1)

private lemma Uval_add (p r t : ℕ) (hp : 1 ≤ p) (hr : 1 ≤ r) :
    Uval p r t + (t * p + r) = 2 * t ^ 2 * p ^ 3 + 4 * t * r * p ^ 2 + 2 * r ^ 2 * p := by
  unfold Uval
  have h1r : 1 ≤ t * p + r := by omega
  have hpos : 1 ≤ 2 * p * (t * p + r) := by nlinarith
  have h1 : (t * p + r) * (2 * p * (t * p + r) - 1) + (t * p + r) =
      (t * p + r) * ((2 * p * (t * p + r) - 1) + 1) := by ring
  rw [h1, Nat.sub_add_cancel hpos]
  ring

private lemma hex_eq_mul_Uval (p r t : ℕ) :
    OMA.S_oeis_a067348.hex (p * (t * p + r)) = p * Uval p r t := by
  unfold OMA.S_oeis_a067348.hex Uval
  ring_nf

private lemma Uval_mod_p (p r t : ℕ) (hr_pos : 1 ≤ r) (hr_lt : r < p) (ht : t + 1 ≤ 2 * r ^ 2) :
    Uval p r t % p = p - r := by
  have hp : 1 ≤ p := by omega
  have hU := Uval_add p r t hp hr_pos
  set Q := 2 * t ^ 2 * p ^ 2 + 4 * t * r * p + 2 * r ^ 2 - (t + 1)
  have hEq : Uval p r t = p * Q + (p - r) := by
    have hle : t + 1 ≤ 2 * t ^ 2 * p ^ 2 + 4 * t * r * p + 2 * r ^ 2 := by omega
    have hadd : p * Q + (p - r) + (t * p + r) =
        2 * t ^ 2 * p ^ 3 + 4 * t * r * p ^ 2 + 2 * r ^ 2 * p := by
      dsimp only [Q]
      zify [hr_lt.le, hle]
      ring
    omega
  rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma Uval_mod_p2 (p r t : ℕ) (hp : 100 ≤ p) (hr_pos : 1 ≤ r) (hr_lt : r < p)
    (hs_lo : 2 * p ≤ 100 * ((2 * r ^ 2) % p)) (hs_hi : 100 * ((2 * r ^ 2) % p) ≤ 48 * p)
    (ht : 100 * (t + 1) ≤ p) :
    2 * (Uval p r t % p ^ 2) < p ^ 2 := by
  set q := (2 * r ^ 2) / p
  set s := (2 * r ^ 2) % p
  have hdiv : q * p + s = 2 * r ^ 2 := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (2 * r ^ 2) p
  have hts : t + 1 ≤ s := by omega
  have hU := Uval_add p r t (by omega) hr_pos
  set R := (s - (t + 1)) * p + (p - r)
  have hEq : Uval p r t = p ^ 2 * (2 * t ^ 2 * p + 4 * t * r + q) + R := by
    have hadd : p ^ 2 * (2 * t ^ 2 * p + 4 * t * r + q) + R + (t * p + r) =
        2 * t ^ 2 * p ^ 3 + 4 * t * r * p ^ 2 + 2 * r ^ 2 * p := by
      have hdiv' : (q : ℤ) * p + s = 2 * r ^ 2 := by exact_mod_cast hdiv
      dsimp only [R]
      zify [hr_lt.le, hts]
      nlinarith
    omega
  have hR_bound : 2 * R < p ^ 2 := by
    have h1 : R < s * p := by
      dsimp only [R]
      have ha : (s - (t + 1)) * p + (p - r) < (s - (t + 1)) * p + p := by omega
      have hb : (s - (t + 1)) * p + p = (s - t) * p := by
        rw [← Nat.add_one_mul]
        congr 1
        omega
      have hc : (s - t) * p ≤ s * p := Nat.mul_le_mul_right p (Nat.sub_le s t)
      omega
    have h2 : 2 * (s * p) < p ^ 2 := by
      have : 100 * (2 * (s * p)) ≤ 96 * p ^ 2 := by nlinarith
      nlinarith
    omega
  rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact hR_bound

private lemma not_isTerm_of_good {p r t : ℕ} (hp : p.Prime) (hp100 : 100 ≤ p)
    (hr_lo : 59 * p ≤ 100 * r) (hr_hi : 100 * r ≤ 61 * p)
    (hs_lo : 2 * p ≤ 100 * ((2 * r ^ 2) % p)) (hs_hi : 100 * ((2 * r ^ 2) % p) ≤ 48 * p)
    (ht_lo : 1 ≤ t) (ht_lin : 100 * (t + 1) ≤ p) (ht_sq : 4 * (t + 1) ^ 2 < p)
    (hu3 : 2 * (Uval p r t % p ^ 3) < p ^ 3) :
    ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex (p * (t * p + r))) := by
  intro hterm
  have hdvd : 2 * OMA.S_oeis_a067348.hex (p * (t * p + r)) ∣
      Nat.choose (2 * OMA.S_oeis_a067348.hex (p * (t * p + r)))
        ((2 * OMA.S_oeis_a067348.hex (p * (t * p + r))) / 2) := hterm.2
  set m := OMA.S_oeis_a067348.hex (p * (t * p + r))
  have hm_eq : m = p * Uval p r t := hex_eq_mul_Uval p r t
  have hhalf : (2 * m) / 2 = m := Nat.mul_div_cancel_left m (by norm_num)
  rw [hhalf] at hdvd
  have hp_dvd : p ∣ Nat.choose (2 * m) m := dvd_trans ⟨2 * Uval p r t, by rw [hm_eq]; ring⟩ hdvd
  have hchoose_ne : Nat.choose (2 * m) m ≠ 0 :=
    Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hfac_ge : 1 ≤ (Nat.choose (2 * m) m).factorization p :=
    (hp.dvd_iff_one_le_factorization hchoose_ne).mp hp_dvd
  have hr_pos : 1 ≤ r := by omega
  have hr_lt : r < p := by omega
  have hU_lt : 2 * Uval p r t < p ^ 4 := by
    have hUadd := Uval_add p r t (by omega) hr_pos
    have htp : t * p + r ≤ (t + 1) * p := by nlinarith
    have hUle : Uval p r t ≤ 2 * (t + 1) ^ 2 * p ^ 3 := by
      calc Uval p r t
          ≤ 2 * t ^ 2 * p ^ 3 + 4 * t * r * p ^ 2 + 2 * r ^ 2 * p := by omega
        _ = 2 * p * (t * p + r) ^ 2 := by ring
        _ ≤ 2 * p * ((t + 1) * p) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htp 2)
        _ = 2 * (t + 1) ^ 2 * p ^ 3 := by ring
    have hp3_pos : 0 < p ^ 3 := pow_pos (by omega) 3
    calc 2 * Uval p r t
        ≤ 2 * (2 * (t + 1) ^ 2 * p ^ 3) := Nat.mul_le_mul_left 2 hUle
      _ = 4 * (t + 1) ^ 2 * p ^ 3 := by ring
      _ < p * p ^ 3 := Nat.mul_lt_mul_of_pos_right ht_sq hp3_pos
      _ = p ^ 4 := by ring
  have h2m_lt : m + m < p ^ 5 := by
    calc m + m = 2 * m := by ring
      _ = p * (2 * Uval p r t) := by rw [hm_eq]; ring
      _ < p * p ^ 4 := Nat.mul_lt_mul_of_pos_left hU_lt (by omega)
      _ = p ^ 5 := by ring
  have hlog : Nat.log p (m + m) < 5 := by
    rcases eq_or_ne (m + m) 0 with h0 | hne
    · simp [h0]
    · exact Nat.log_lt_of_lt_pow hne h2m_lt
  have hchoose_fac : (Nat.choose (2 * m) m).factorization p =
      ((Finset.Ico 1 5).filter (fun i => p ^ i ≤ m % p ^ i + m % p ^ i)).card := by
    rw [show 2 * m = m + m by ring]
    exact Nat.factorization_choose' hp hlog
  rw [hchoose_fac] at hfac_ge
  have hempty : (Finset.Ico 1 5).filter (fun i => p ^ i ≤ m % p ^ i + m % p ^ i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi
    rw [Finset.mem_Ico] at hi
    push Not
    have hhi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hhi with rfl | rfl | rfl | rfl
    · rw [pow_one, hm_eq, Nat.mul_mod_right]
      omega
    · rw [pow_two, hm_eq, Nat.mul_mod_mul_left]
      have hmod1 : Uval p r t % p = p - r :=
        Uval_mod_p p r t hr_pos hr_lt (by nlinarith)
      rw [hmod1]
      have h2pr : 2 * (p - r) < p := by omega
      nlinarith
    · rw [show p ^ 3 = p * p ^ 2 by ring, hm_eq, Nat.mul_mod_mul_left]
      have hmod2 : 2 * (Uval p r t % p ^ 2) < p ^ 2 :=
        Uval_mod_p2 p r t hp100 hr_pos hr_lt hs_lo hs_hi ht_lin
      nlinarith
    · rw [show p ^ 4 = p * p ^ 3 by ring, hm_eq, Nat.mul_mod_mul_left]
      nlinarith
  rw [hempty, Finset.card_empty] at hfac_ge
  omega

private lemma Uval_step_mod_p3 {p r : ℕ} (hp : 100 ≤ p)
    (hr_lo : 59 * p ≤ 100 * r) (hr_hi : 100 * r ≤ 61 * p) :
    ∃ d, (∀ t, Uval p r (t + 1) % p ^ 3 = (Uval p r t + d) % p ^ 3) ∧
      35 * p ^ 3 ≤ 100 * d ∧ 100 * d ≤ 45 * p ^ 3 := by
  have hr_pos : 1 ≤ r := by omega
  have hle : 2 * p ^ 3 + p ≤ 4 * r * p ^ 2 := by nlinarith
  refine ⟨4 * r * p ^ 2 - (2 * p ^ 3 + p), ?_, ?_, ?_⟩
  · intro t
    have hU0 := Uval_add p r t (by omega) hr_pos
    have hU1 := Uval_add p r (t + 1) (by omega) hr_pos
    have hEq : Uval p r (t + 1) =
        Uval p r t + (4 * t + 4) * p ^ 3 + (4 * r * p ^ 2 - (2 * p ^ 3 + p)) := by
      zify [hle]
      have hU0z : (Uval p r t : ℤ) + ((t : ℤ) * p + r) =
          2 * t ^ 2 * p ^ 3 + 4 * t * r * p ^ 2 + 2 * r ^ 2 * p := by exact_mod_cast hU0
      have hU1z : (Uval p r (t + 1) : ℤ) + (((t + 1 : ℕ) : ℤ) * p + r) =
          2 * ((t + 1 : ℕ) : ℤ) ^ 2 * p ^ 3 + 4 * ((t + 1 : ℕ) : ℤ) * r * p ^ 2 + 2 * r ^ 2 * p := by
        exact_mod_cast hU1
      push_cast at hU1z
      linarith
    rw [hEq, show Uval p r t + (4 * t + 4) * p ^ 3 + (4 * r * p ^ 2 - (2 * p ^ 3 + p)) =
        (4 * t + 4) * p ^ 3 + (Uval p r t + (4 * r * p ^ 2 - (2 * p ^ 3 + p))) by ring,
      Nat.mul_add_mod']
  · have h1 : 100 * (4 * r * p ^ 2 - (2 * p ^ 3 + p)) + 100 * (2 * p ^ 3 + p) = 400 * r * p ^ 2 := by
      zify [hle]
      ring
    nlinarith
  · have h1 : 100 * (4 * r * p ^ 2 - (2 * p ^ 3 + p)) + 100 * (2 * p ^ 3 + p) = 400 * r * p ^ 2 := by
      zify [hle]
      ring
    nlinarith

private lemma single_prime_exceptions {N p : ℕ} (hp : p.Prime)
    (hp_lo : 1000 ≤ p) (hH_lo : 16 ≤ N / p ^ 2)
    (hH_lin : 100 * (N / p ^ 2 + 1) ≤ p) (hH_sq : 4 * (N / p ^ 2 + 1) ^ 2 < p) :
    N / (1600 * p) ≤
      (((Finset.Icc 1 N).filter (fun k => ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k))).filter
        (fun k => p ∣ k)).card := by
  set H := N / p ^ 2
  set rLo := (59 * p + 99) / 100
  set rHi := (61 * p) / 100 + 1
  set Rgood := (Finset.Ico rLo rHi).filter
      (fun r => 2 * p ≤ 100 * ((2 * r ^ 2) % p) ∧ 100 * ((2 * r ^ 2) % p) ≤ 48 * p)
  have hR_card : p / 200 ≤ Rgood.card := by
    have hstep_r : ∀ r, rLo ≤ r → r + 1 < rHi →
        ∃ d, (2 * (r + 1) ^ 2) % p = (2 * r ^ 2 + d) % p ∧ 35 * p ≤ 100 * d ∧ 100 * d ≤ 45 * p := by
      intro r hr1 hr2
      have h59 : 59 * p ≤ 100 * r := by omega
      have h61 : 100 * r ≤ 61 * p := by omega
      refine ⟨4 * r + 2 - 2 * p, ?_, by omega, by omega⟩
      have h2p : 2 * p ≤ 4 * r + 2 := by omega
      have hEq : 2 * (r + 1) ^ 2 = 2 * p + (2 * r ^ 2 + (4 * r + 2 - 2 * p)) := by
        zify [h2p]
        ring
      rw [hEq, Nat.mul_add_mod']
    have h3 := card_filter_three_step (by omega : 0 < p) (fun r => 2 * r ^ 2) hstep_r
    have hlen : p / 200 ≤ (rHi - rLo) / 3 := by omega
    exact le_trans hlen h3
  set Tgood : ℕ → Finset ℕ := fun r =>
    (Finset.Ico 1 H).filter
      (fun t => 2 * p ^ 3 ≤ 100 * (Uval p r t % p ^ 3) ∧ 100 * (Uval p r t % p ^ 3) ≤ 48 * p ^ 3)
  have hT_card : ∀ r ∈ Rgood, H / 4 ≤ (Tgood r).card := by
    intro r hr
    have hrIco := (Finset.mem_filter.mp hr).1
    rw [Finset.mem_Ico] at hrIco
    have h59 : 59 * p ≤ 100 * r := by omega
    have h61 : 100 * r ≤ 61 * p := by omega
    obtain ⟨d, hd_eq, hd_lo, hd_hi⟩ := Uval_step_mod_p3 (by omega) h59 h61
    have h3 := card_filter_three_step (a := 1) (b := H) (pow_pos (by omega : 0 < p) 3) (fun t => Uval p r t)
      (fun t _ _ => ⟨d, hd_eq t, hd_lo, hd_hi⟩)
    have hlen : H / 4 ≤ (H - 1) / 3 := by omega
    exact le_trans hlen h3
  set Target := ((Finset.Icc 1 N).filter
      (fun k => ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k))).filter (fun k => p ∣ k)
  set Pairs := Rgood.sigma Tgood
  have hPairs_card : (p / 200) * (H / 4) ≤ Pairs.card := by
    rw [Finset.card_sigma]
    calc (p / 200) * (H / 4)
        ≤ Rgood.card * (H / 4) := Nat.mul_le_mul_right _ hR_card
      _ = ∑ _r ∈ Rgood, (H / 4) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ r ∈ Rgood, (Tgood r).card := Finset.sum_le_sum hT_card
  have hmap : ∀ x ∈ Pairs, p * (x.2 * p + x.1) ∈ Target := by
    intro x hx
    rw [Finset.mem_sigma] at hx
    rcases hx with ⟨hr, ht⟩
    have hrIco := (Finset.mem_filter.mp hr).1
    have hrCond := (Finset.mem_filter.mp hr).2
    rw [Finset.mem_Ico] at hrIco
    have htIco := (Finset.mem_filter.mp ht).1
    have htCond := (Finset.mem_filter.mp ht).2
    rw [Finset.mem_Ico] at htIco
    have h59 : 59 * p ≤ 100 * x.1 := by omega
    have h61 : 100 * x.1 ≤ 61 * p := by omega
    have hr_lt : x.1 < p := by omega
    have hinner : 1 ≤ x.2 * p + x.1 := by omega
    have hk_pos : 1 ≤ p * (x.2 * p + x.1) := by nlinarith
    have hk_le : p * (x.2 * p + x.1) ≤ N := by
      have h1 : x.2 * p + x.1 ≤ H * p := by nlinarith
      have h2 : p * (H * p) = H * p ^ 2 := by ring
      have h3 : H * p ^ 2 ≤ N := Nat.div_mul_le_self N (p ^ 2)
      nlinarith
    have hnot : ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex (p * (x.2 * p + x.1))) := by
      apply not_isTerm_of_good hp (by omega) h59 h61 hrCond.1 hrCond.2 htIco.1
      · omega
      · have : (x.2 + 1) ^ 2 ≤ (H + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · have hp3_pos : 0 < p ^ 3 := pow_pos (by omega) 3
        omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hnot⟩,
      ⟨x.2 * p + x.1, rfl⟩⟩
  have hinj : Set.InjOn (fun x : Σ _r : ℕ, ℕ => p * (x.2 * p + x.1)) (↑Pairs) := by
    intro x hx y hy heq
    rw [Finset.mem_coe, Finset.mem_sigma] at hx hy
    have hrx := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx.1).1)
    have hry := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy.1).1)
    have hrx_lt : x.1 < p := by omega
    have hry_lt : y.1 < p := by omega
    have hdiv : x.2 * p + x.1 = y.2 * p + y.1 := Nat.eq_of_mul_eq_mul_left (by omega) heq
    have hfst : x.1 = y.1 := by
      have := congr_arg (· % p) hdiv
      simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt hrx_lt, Nat.mod_eq_of_lt hry_lt] at this
      exact this
    have hsnd : x.2 = y.2 := by nlinarith
    exact Sigma.ext hfst (heq_of_eq hsnd)
  have hle_Target : Pairs.card ≤ Target.card :=
    Finset.card_le_card_of_injOn (fun x => p * (x.2 * p + x.1)) hmap hinj
  have hN_bound : N / (1600 * p) ≤ (p / 200) * (H / 4) := by
    have hN_le : N < (H + 1) * p ^ 2 := by
      rw [Nat.add_one_mul]
      exact Nat.lt_div_mul_add (a := N) (b := p ^ 2) (pow_pos (by omega : 0 < p) 2)
    have hp_div : p ≤ 200 * (p / 200) + 199 := by omega
    have hH_div : H ≤ 4 * (H / 4) + 3 := by omega
    have h1 : 2 * p * H ≤ 1600 * ((p / 200) * (H / 4)) + 6 * p + 400 * H + 1194 := by
      have hprod : p * H ≤ (200 * (p / 200) + 199) * (4 * (H / 4) + 3) :=
        Nat.mul_le_mul hp_div hH_div
      have h200 : 200 * (p / 200) ≤ p := Nat.mul_div_le p 200
      have h4 : 4 * (H / 4) ≤ H := Nat.mul_div_le H 4
      nlinarith
    have h2 : (H + 1) * p ≤ 1600 * ((p / 200) * (H / 4)) + 1600 := by
      nlinarith
    have hmul : N < 1600 * p * ((p / 200) * (H / 4) + 1) := by
      have h3 : (H + 1) * p ^ 2 = ((H + 1) * p) * p := by ring
      have h4 : ((H + 1) * p) * p ≤ (1600 * ((p / 200) * (H / 4)) + 1600) * p :=
        Nat.mul_le_mul_right p h2
      nlinarith
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by nlinarith))
  exact le_trans hN_bound (le_trans hPairs_card hle_Target)

/-! ### Part 3: Prime reciprocal window lower bound via Chebyshev `theta` -/

private lemma ten_mul_le_two_pow (j : ℕ) (hj : 10 ≤ j) : 10 * (j + 2) ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

private lemma sum_inv_prime_block (j : ℕ) (hj : 10 ≤ j) :
    (1 : ℝ) / (8 * (j + 1 : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have htheta_hi : Chebyshev.theta ((4 ^ j : ℕ) : ℝ) ≤ 2 * Real.log 2 * (4 ^ j : ℝ) := by
    have h := Chebyshev.theta_le_log4_mul_x (x := ((4 ^ j : ℕ) : ℝ)) (by positivity)
    rw [hlog4] at h
    simpa [Nat.cast_pow] using h
  have htheta_lo : ((4 ^ (j + 1) : ℕ) : ℝ) * Real.log 2 -
      Real.log (((4 ^ (j + 1) : ℕ) : ℝ) + 1) -
      2 * √((4 ^ (j + 1) : ℕ) : ℝ) * Real.log ((4 ^ (j + 1) : ℕ) : ℝ) ≤
      Chebyshev.theta ((4 ^ (j + 1) : ℕ) : ℝ) :=
    Chebyshev.theta_ge (4 ^ (j + 1))
  have hsqrt : √((4 ^ (j + 1) : ℕ) : ℝ) = (2 ^ (j + 1) : ℝ) := by
    have hsq : ((4 ^ (j + 1) : ℕ) : ℝ) = ((2 ^ (j + 1) : ℝ) ^ 2) := by
      push_cast
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [hsq]
    exact Real.sqrt_sq (by positivity)
  have hlog_pow : Real.log ((4 ^ (j + 1) : ℕ) : ℝ) = 2 * (j + 1 : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, hlog4]
    push_cast
    ring
  have hlog_succ : Real.log (((4 ^ (j + 1) : ℕ) : ℝ) + 1) ≤ 2 * (j + 2 : ℝ) * Real.log 2 := by
    have hle : ((4 ^ (j + 1) : ℕ) : ℝ) + 1 ≤ (4 : ℝ) ^ (j + 2) := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      calc ((4 ^ (j + 1) : ℕ) : ℝ) + 1
          = (4 : ℝ) ^ (j + 1) + 1 := by push_cast; rfl
        _ ≤ (4 : ℝ) ^ (j + 1) + (4 : ℝ) ^ (j + 1) := by linarith
        _ ≤ 4 * (4 : ℝ) ^ (j + 1) := by linarith
        _ = (4 : ℝ) ^ (j + 2) := by rw [pow_succ]; ring
    calc Real.log (((4 ^ (j + 1) : ℕ) : ℝ) + 1)
        ≤ Real.log ((4 : ℝ) ^ (j + 2)) := Real.log_le_log (by positivity) hle
      _ = 2 * (j + 2 : ℝ) * Real.log 2 := by
          rw [Real.log_pow, hlog4]
          push_cast
          ring
  have hnat_ineq : (2 * (j + 2) + 8 * (j + 1) * 2 ^ j : ℝ) ≤ (4 ^ j : ℝ) := by
    have h10 := ten_mul_le_two_pow j hj
    have hnat : 2 * (j + 2) + 8 * (j + 1) * 2 ^ j ≤ 4 ^ j := by
      have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have h4 : 4 ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
      have hstep1 : 2 * (j + 2) ≤ 2 * (j + 2) * 2 ^ j := Nat.le_mul_of_pos_right _ (by omega)
      have hstep2 : 8 * (j + 1) * 2 ^ j ≤ 8 * (j + 2) * 2 ^ j := by nlinarith
      nlinarith
    exact_mod_cast hnat
  have hdiff_ge : Real.log 2 * (4 ^ j : ℝ) ≤
      Chebyshev.theta ((4 ^ (j + 1) : ℕ) : ℝ) - Chebyshev.theta ((4 ^ j : ℕ) : ℝ) := by
    have h4succ : ((4 ^ (j + 1) : ℕ) : ℝ) = 4 * (4 ^ j : ℝ) := by
      push_cast; rw [pow_succ]; ring
    have h2succ : (2 ^ (j + 1) : ℝ) = 2 * (2 ^ j : ℝ) := by
      rw [pow_succ]; ring
    have hlo' : 4 * (4 ^ j : ℝ) * Real.log 2 - 2 * (j + 2 : ℝ) * Real.log 2 -
        2 * (2 * (2 ^ j : ℝ)) * (2 * (j + 1 : ℝ) * Real.log 2) ≤
        Chebyshev.theta ((4 ^ (j + 1) : ℕ) : ℝ) := by
      calc 4 * (4 ^ j : ℝ) * Real.log 2 - 2 * (j + 2 : ℝ) * Real.log 2 -
            2 * (2 * (2 ^ j : ℝ)) * (2 * (j + 1 : ℝ) * Real.log 2)
          ≤ ((4 ^ (j + 1) : ℕ) : ℝ) * Real.log 2 - Real.log (((4 ^ (j + 1) : ℕ) : ℝ) + 1) -
            2 * √((4 ^ (j + 1) : ℕ) : ℝ) * Real.log ((4 ^ (j + 1) : ℕ) : ℝ) := by
              rw [hsqrt, h2succ, hlog_pow]
              rw [h4succ] at hlog_succ ⊢
              linarith
        _ ≤ Chebyshev.theta ((4 ^ (j + 1) : ℕ) : ℝ) := htheta_lo
    nlinarith
  have hdiff_eq : Chebyshev.theta ((4 ^ (j + 1) : ℕ) : ℝ) - Chebyshev.theta ((4 ^ j : ℕ) : ℝ) =
      ∑ p ∈ (Finset.Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
      Nat.floor_natCast, Nat.floor_natCast]
    have hle : 4 ^ j ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)
    have hunion : Finset.Icc 0 (4 ^ (j + 1)) =
        Finset.Icc 0 (4 ^ j) ∪ Finset.Ioc (4 ^ j) (4 ^ (j + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc 0 (4 ^ j)) (Finset.Ioc (4 ^ j) (4 ^ (j + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1
      rw [Finset.mem_Ioc] at hx2
      omega
    rw [hunion, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
    ring
  rw [hdiff_eq] at hdiff_ge
  have hterm_le : ∀ p ∈ (Finset.Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime,
      Real.log (p : ℝ) ≤ (4 ^ (j + 1) : ℝ) * (2 * (j + 1 : ℝ) * Real.log 2) * ((1 : ℝ) / (p : ℝ)) := by
    intro p hp
    have hpIoc := (Finset.mem_filter.mp hp).1
    have hpPrime := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_Ioc] at hpIoc
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.pos
    have hp_le : (p : ℝ) ≤ (4 ^ (j + 1) : ℝ) := by exact_mod_cast hpIoc.2
    have hlogp : Real.log (p : ℝ) ≤ 2 * (j + 1 : ℝ) * Real.log 2 := by
      rw [← hlog_pow]
      exact Real.log_le_log hp_pos (by exact_mod_cast hpIoc.2)
    have h1 : (1 : ℝ) ≤ (4 ^ (j + 1) : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
      rw [mul_one_div, one_le_div hp_pos]
      exact hp_le
    calc Real.log (p : ℝ)
        ≤ 2 * (j + 1 : ℝ) * Real.log 2 := hlogp
      _ = 1 * (2 * (j + 1 : ℝ) * Real.log 2) := by ring
      _ ≤ ((4 ^ (j + 1) : ℝ) * ((1 : ℝ) / (p : ℝ))) * (2 * (j + 1 : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (4 ^ (j + 1) : ℝ) * (2 * (j + 1 : ℝ) * Real.log 2) * ((1 : ℝ) / (p : ℝ)) := by ring
  have hsum_le : ∑ p ∈ (Finset.Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) ≤
      (4 ^ (j + 1) : ℝ) * (2 * (j + 1 : ℝ) * Real.log 2) *
        ∑ p ∈ (Finset.Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_le
  have hchain := le_trans hdiff_ge hsum_le
  have h4succ : (4 ^ (j + 1) : ℝ) = 4 * (4 ^ j : ℝ) := by rw [pow_succ]; ring
  rw [div_le_iff₀ (by positivity : 0 < 8 * (j + 1 : ℝ))]
  have hident : Real.log 2 * (4 ^ j : ℝ) * (8 * (j + 1 : ℝ)) =
      (4 ^ (j + 1) : ℝ) * (2 * (j + 1 : ℝ) * Real.log 2) := by
    rw [h4succ]; ring
  rw [← hident, mul_assoc] at hchain
  have hpos : 0 < Real.log 2 * (4 ^ j : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ (8 * (j + 1 : ℝ)) *
      ∑ p ∈ (Finset.Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
    le_of_mul_le_mul_left (by simpa [mul_one] using hchain) hpos
  linarith

private lemma sum_inv_prime_window (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / 98 ≤
      ∑ p ∈ (Finset.Ioc (4 ^ (45 * m)) (4 ^ (49 * m))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  set J := Finset.Ico (45 * m) (49 * m)
  have hdisj : Set.PairwiseDisjoint (↑J : Set ℕ)
      (fun j => (Finset.Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime) := by
    intro j1 _ j2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 4 ^ (j1 + 1) ≤ 4 ^ j2 := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 4 ^ (j2 + 1) ≤ 4 ^ j1 := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hsub : J.biUnion (fun j => (Finset.Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime) ⊆
      (Finset.Ioc (4 ^ (45 * m)) (4 ^ (49 * m))).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨j, hj, hpj⟩
    rw [Finset.mem_Ico] at hj
    have hpIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1
    have hpPr := (Finset.mem_filter.mp hpj).2
    have hlo : 4 ^ (45 * m) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
    have hhi : 4 ^ (j + 1) ≤ 4 ^ (49 * m) := Nat.pow_le_pow_right (by norm_num) hj.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hpPr⟩
  have hle1 : ∑ j ∈ J, ∑ p ∈ (Finset.Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ (Finset.Ioc (4 ^ (45 * m)) (4 ^ (49 * m))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hle2 : (1 : ℝ) / 98 ≤
      ∑ j ∈ J, ∑ p ∈ (Finset.Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hterm : ∀ j ∈ J, (1 : ℝ) / (8 * (49 * m : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj10 : 10 ≤ j := by omega
      have hblk := sum_inv_prime_block j hj10
      have hle_j : (j + 1 : ℝ) ≤ (49 * m : ℝ) := by exact_mod_cast hj.2
      have hdiv : (1 : ℝ) / (8 * (49 * m : ℝ)) ≤ (1 : ℝ) / (8 * (j + 1 : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      exact le_trans hdiv hblk
    calc (1 : ℝ) / 98
        = (4 * m : ℝ) * ((1 : ℝ) / (8 * (49 * m : ℝ))) := by
            have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
            field_simp
            ring
      _ = (J.card : ℝ) * ((1 : ℝ) / (8 * (49 * m : ℝ))) := by
            have hcard : J.card = 4 * m := by
              rw [Nat.card_Ico]; omega
            rw [hcard]; push_cast; ring
      _ = ∑ _j ∈ J, (1 : ℝ) / (8 * (49 * m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ J, ∑ p ∈ (Finset.Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum hterm
  exact le_trans hle2 hle1

/-! ### Part 4: Double counting and positive lower bound along `N = 4^(105*m)` -/

private lemma card_primes_dvd_le_two {m k : ℕ} (hm : 1 ≤ m) (hk_pos : 1 ≤ k)
    (hk_le : k ≤ 4 ^ (105 * m)) :
    (((Finset.Ioc (4 ^ (45 * m)) (4 ^ (49 * m))).filter Nat.Prime).filter (fun p => p ∣ k)).card ≤ 2 := by
  set F := ((Finset.Ioc (4 ^ (45 * m)) (4 ^ (49 * m))).filter Nat.Prime).filter (fun p => p ∣ k)
  by_contra hgt
  push Not at hgt
  have h3 : 3 ≤ F.card := hgt
  have hdvd : ∏ p ∈ F, p ∣ k := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.prime
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
  have hprod_le : ∏ p ∈ F, p ≤ k := Nat.le_of_dvd (by omega) hdvd
  have hprod_ge : (4 ^ (45 * m)) ^ F.card ≤ ∏ p ∈ F, p := by
    calc (4 ^ (45 * m)) ^ F.card
        = ∏ _p ∈ F, 4 ^ (45 * m) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ F, p := by
          apply Finset.prod_le_prod'
          intro p hp
          exact le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have hpow_ge : 4 ^ (135 * m) ≤ (4 ^ (45 * m)) ^ F.card := by
    calc 4 ^ (135 * m) = (4 ^ (45 * m)) ^ 3 := by rw [← pow_mul]; congr 1; ring
      _ ≤ (4 ^ (45 * m)) ^ F.card := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by norm_num)) h3
  have hlt : 4 ^ (105 * m) < 4 ^ (135 * m) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

private lemma exception_ratio_ge (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / 400000 ≤
      (((Finset.Icc 1 (4 ^ (105 * m))).filter
        (fun k => ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k))).card : ℝ) /
        ((4 ^ (105 * m) : ℕ) : ℝ) := by
  set N := 4 ^ (105 * m)
  set P := (Finset.Ioc (4 ^ (45 * m)) (4 ^ (49 * m))).filter Nat.Prime
  set E := (Finset.Icc 1 N).filter
      (fun k => ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k))
  have hdouble :
      ∑ p ∈ P, (E.filter (fun k => p ∣ k)).card =
      ∑ k ∈ E, (P.filter (fun p => p ∣ k)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hupper : ∑ k ∈ E, (P.filter (fun p => p ∣ k)).card ≤ 2 * E.card := by
    calc ∑ k ∈ E, (P.filter (fun p => p ∣ k)).card
        ≤ ∑ _k ∈ E, 2 := by
          apply Finset.sum_le_sum
          intro k hk
          have hkIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
          exact card_primes_dvd_le_two hm hkIcc.1 hkIcc.2
      _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hlower_nat : ∑ p ∈ P, N / (1600 * p) ≤ ∑ p ∈ P, (E.filter (fun k => p ∣ k)).card := by
    apply Finset.sum_le_sum
    intro p hp
    have hpIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hpPr := (Finset.mem_filter.mp hp).2
    have hp_lo : 4 ^ 45 ≤ p := by
      have : 4 ^ 45 ≤ 4 ^ (45 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hp2_le : p ^ 2 ≤ 4 ^ (98 * m) := by
      calc p ^ 2 ≤ (4 ^ (49 * m)) ^ 2 := Nat.pow_le_pow_left hpIoc.2 2
        _ = 4 ^ (98 * m) := by rw [← pow_mul]; congr 1; ring
    have hH_lo : 4 ^ (7 * m) ≤ N / p ^ 2 := by
      rw [Nat.le_div_iff_mul_le (pow_pos hpPr.pos 2)]
      calc 4 ^ (7 * m) * p ^ 2 ≤ 4 ^ (7 * m) * 4 ^ (98 * m) := Nat.mul_le_mul_left _ hp2_le
        _ = 4 ^ (7 * m + 98 * m) := (pow_add 4 (7 * m) (98 * m)).symm
        _ = N := by simp only [N]; congr 1; omega
    have hH_hi : N / p ^ 2 ≤ 4 ^ (15 * m) := by
      rw [Nat.div_le_iff_le_mul_add_pred (pow_pos hpPr.pos 2)]
      have hp2_gt : 4 ^ (90 * m) < p ^ 2 := by
        calc 4 ^ (90 * m) = (4 ^ (45 * m)) ^ 2 := by rw [← pow_mul]; congr 1; ring
          _ < p ^ 2 := Nat.pow_lt_pow_left hpIoc.1 (by norm_num)
      have hN_split : N = 4 ^ (15 * m) * 4 ^ (90 * m) := by
        rw [← pow_add]
        simp only [N]
        congr 1
        omega
      calc N = 4 ^ (15 * m) * 4 ^ (90 * m) := hN_split
        _ ≤ 4 ^ (15 * m) * p ^ 2 := Nat.mul_le_mul_left _ hp2_gt.le
        _ = p ^ 2 * 4 ^ (15 * m) := Nat.mul_comm _ _
        _ ≤ p ^ 2 * 4 ^ (15 * m) + (p ^ 2 - 1) := Nat.le_add_right _ _
    have h4_15 : 1000 ≤ 4 ^ (15 * m) := by
      have : 4 ^ 15 ≤ 4 ^ (15 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1000 ≤ 4 ^ 15 := by norm_num
      omega
    have h4_30 : 4 ^ (30 * m) * 16 < 4 ^ (45 * m) := by
      have hsplit : 4 ^ (45 * m) = 4 ^ (30 * m) * 4 ^ (15 * m) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by norm_num) _)
    have hH_sq : 4 * (N / p ^ 2 + 1) ^ 2 < p := by
      have h1 : N / p ^ 2 + 1 ≤ 2 * 4 ^ (15 * m) := by omega
      have h2 : (N / p ^ 2 + 1) ^ 2 ≤ 4 * 4 ^ (30 * m) := by
        calc (N / p ^ 2 + 1) ^ 2 ≤ (2 * 4 ^ (15 * m)) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 4 * (4 ^ (15 * m)) ^ 2 := by ring
          _ = 4 * 4 ^ (30 * m) := by rw [← pow_mul]; congr 2; ring
      omega
    have hH_lin : 100 * (N / p ^ 2 + 1) ≤ p := by
      have h1 : 100 * (N / p ^ 2 + 1) ≤ 100 * (2 * 4 ^ (15 * m)) := by omega
      have h2 : 200 ≤ 4 ^ (30 * m) := by
        have : 4 ^ 30 ≤ 4 ^ (30 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 200 ≤ 4 ^ 30 := by norm_num
        omega
      have h3 : 4 ^ (15 * m) * 4 ^ (30 * m) = 4 ^ (45 * m) := by rw [← pow_add]; congr 1; omega
      nlinarith
    have h16 : 16 ≤ N / p ^ 2 := by
      have : 4 ^ 7 ≤ 4 ^ (7 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 16 ≤ 4 ^ 7 := by norm_num
      omega
    have hp1000 : 1000 ≤ p := by
      have : 1000 ≤ 4 ^ 45 := by norm_num
      omega
    exact single_prime_exceptions hpPr hp1000 h16 hH_lin hH_sq
  have hlower_real : (N : ℝ) / 1600 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) - (P.card : ℝ) ≤
      (2 * E.card : ℝ) := by
    have hnat : ∑ p ∈ P, N / (1600 * p) ≤ 2 * E.card := by
      calc ∑ p ∈ P, N / (1600 * p)
          ≤ ∑ p ∈ P, (E.filter (fun k => p ∣ k)).card := hlower_nat
        _ = ∑ k ∈ E, (P.filter (fun p => p ∣ k)).card := hdouble
        _ ≤ 2 * E.card := hupper
    have hcomb : ((∑ p ∈ P, N / (1600 * p) : ℕ) : ℝ) ≤ (2 * E.card : ℝ) := by
      exact_mod_cast hnat
    have hfloor : (N : ℝ) / 1600 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) - (P.card : ℝ) ≤
        ∑ p ∈ P, ((N / (1600 * p) : ℕ) : ℝ) := by
      rw [Finset.mul_sum, show (P.card : ℝ) = ∑ _p ∈ P, (1 : ℝ) by simp, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro p hp
      have hp_pos : 0 < 1600 * p := by
        have := (Finset.mem_filter.mp hp).2.pos
        omega
      have hlt : N < (N / (1600 * p) + 1) * (1600 * p) := by
        rw [Nat.add_one_mul]
        exact Nat.lt_div_mul_add (a := N) (b := 1600 * p) hp_pos
      have hltR : (N : ℝ) < ((N / (1600 * p) : ℕ) + 1 : ℝ) * (1600 * (p : ℝ)) := by
        exact_mod_cast hlt
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      have hdiv : (N : ℝ) / (1600 * (p : ℝ)) < ((N / (1600 * p) : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ (by positivity)).mpr hltR
      have heq : (N : ℝ) / 1600 * ((1 : ℝ) / (p : ℝ)) = (N : ℝ) / (1600 * (p : ℝ)) := by ring
      linarith
    have hsum_cast : (∑ p ∈ P, ((N / (1600 * p) : ℕ) : ℝ)) = ((∑ p ∈ P, N / (1600 * p) : ℕ) : ℝ) := by
      push_cast; rfl
    linarith
  have hP_le : (P.card : ℝ) ≤ (4 ^ (49 * m) : ℝ) := by
    have hnat : P.card ≤ 4 ^ (49 * m) := by
      calc P.card ≤ (Finset.Ioc (4 ^ (45 * m)) (4 ^ (49 * m))).card := Finset.card_filter_le _ _
        _ = 4 ^ (49 * m) - 4 ^ (45 * m) := Nat.card_Ioc _ _
        _ ≤ 4 ^ (49 * m) := Nat.sub_le _ _
    exact_mod_cast hnat
  have hwin := sum_inv_prime_window m hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hP_tiny : (P.card : ℝ) ≤ (N : ℝ) / 1000000 := by
    have hnat : 1000000 * 4 ^ (49 * m) ≤ N := by
      have hsplit : N = 4 ^ (56 * m) * 4 ^ (49 * m) := by
        rw [← pow_add]
        simp only [N]
        congr 1
        omega
      have h56 : 1000000 ≤ 4 ^ (56 * m) := by
        have : 4 ^ 56 ≤ 4 ^ (56 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 1000000 ≤ 4 ^ 56 := by norm_num
        omega
      rw [hsplit]
      exact Nat.mul_le_mul_right _ h56
    have hnatR : (1000000 : ℝ) * (4 ^ (49 * m) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hE_ge : (N : ℝ) / 400000 ≤ (E.card : ℝ) := by
    have hmul : (N : ℝ) / 1600 * ((1 : ℝ) / 98) ≤ (N : ℝ) / 1600 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hwin (by positivity)
    linarith
  rw [le_div_iff₀ hN_pos]
  linarith

end OeisA067348Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a067348.main) := by
  intro hmain
  rw [Metric.tendsto_atTop] at hmain
  obtain ⟨N0, hN0⟩ := hmain ((1 : ℝ) / 400000) (by norm_num)
  let m := N0 + 1
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le N0)
  have hN_ge : N0 ≤ 4 ^ (105 * m) := by
    have h1 : m ≤ 4 ^ m := le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 4))
    have h2 : 4 ^ m ≤ 4 ^ (105 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdist := hN0 (4 ^ (105 * m)) hN_ge
  rw [Real.dist_eq, sub_zero] at hdist
  have hge := OeisA067348Disproof.exception_ratio_ge m hm
  have hlt := lt_of_le_of_lt (le_abs_self _) hdist
  exact not_lt_of_ge hge hlt
