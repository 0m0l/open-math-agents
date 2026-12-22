import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1_H2_R1

/-!
# Proof of `Erdos396.erdos_396.R4.H2.R3.H2.R1.H1.R1.H2.R1.H1`

For every `D : ℕ`, we take `r = max 1 (24 * D)`, `k = 2 * r + 1`, and `A = 2`.
For any `N ≥ 2` and any prime `p` with `p ^ k ≤ N`, putting `L = Nat.log p N ≥ k`:
1. If `m < N` satisfies `p ∣ m` and `2 * ((m / p) % p ^ t) < p ^ t` for all `t`, then
   every base-`p` digit of `u = m / p` is strictly less than `p / 2` (at most `(p + 1) / 2`
   choices per position). Counting residues modulo `p ^ (L - 1)` gives at most
   `2 * (N / p) * (2 / 3) ^ (L - 1)` exceptional `m < N` for `p`.
2. From `∏_{p ≤ X} p ^ (X / p) ∣ X!` and `X! ≤ X ^ X`, we obtain the elementary Chebyshev
   estimate `∑_{p ≤ X} (log p) / p ≤ 2 * log X`, which yields
   `∑_{Nat.log p N = L} (1 / p) ≤ 2 * (L + 1) / L ≤ 4`.
3. Summing over `L ∈ [k, Nat.log 2 N]` telescopes to
   `E.card ≤ 24 * N * (2 / 3) ^ (2 * r) ≤ N / D`, hence `D * E.card ≤ N`.
-/

namespace OMA.E396R4H2R3H2R1H1R1H2R1H1

open Finset
open scoped Classical

private lemma pow_div_dvd_factorial (p : ℕ) (hp : 0 < p) :
    ∀ X : ℕ, p ^ (X / p) ∣ X.factorial
  | 0 => by simp
  | X + 1 => by
    rw [Nat.factorial_succ]
    by_cases h : p ∣ X + 1
    · have hdiv : (X + 1) / p = X / p + 1 := by
        obtain ⟨q, hq⟩ := h
        have hq0 : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · simp at hq
          · exact hpos
        have hX : X = p * (q - 1) + (p - 1) := by
          have : p * q = p * (q - 1) + p := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega, mul_add, mul_one]
          omega
        have h1 : (X + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp]
        have h2 : X / p = q - 1 := by
          rw [hX, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
        omega
      rw [hdiv, pow_succ, mul_comm (X + 1)]
      exact mul_dvd_mul (pow_div_dvd_factorial p hp X) h
    · have hdiv : (X + 1) / p = X / p := by
        have hmod : (X + 1) % p ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
        have hp1 : 1 < p := by
          by_contra hle
          have hp_eq : p = 1 := by omega
          subst hp_eq
          exact h (one_dvd _)
        have hlt : X % p + 1 < p := by
          have h1 : (X + 1) % p = (X % p + 1) % p := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hp1]
          have h2 : X % p < p := Nat.mod_lt X hp
          by_contra hge
          have heq : X % p + 1 = p := by omega
          rw [heq, Nat.mod_self] at h1
          exact hmod h1
        have hX : X + 1 = p * (X / p) + (X % p + 1) := by
          have := Nat.div_add_mod X p
          omega
        rw [hX, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, add_zero]
      rw [hdiv]
      exact dvd_mul_of_dvd_right (pow_div_dvd_factorial p hp X) (X + 1)

private lemma prod_dvd_of_natCoprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (m : ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ m) :
    (∏ a ∈ s, f a) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hca : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
          (fun heq => ha (heq ▸ hb))
    exact hca.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx => hdvd x (Finset.mem_insert_of_mem hx)))

private lemma sum_log_div_prime_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      2 * Real.log (X : ℝ) := by
  set P := (Finset.Icc 2 X).filter Nat.Prime
  have hprod_dvd : (∏ p ∈ P, p ^ (X / p)) ∣ X.factorial := by
    refine prod_dvd_of_natCoprime P (fun p => p ^ (X / p)) X.factorial ?_ ?_
    · intro p hp q hq hpq
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      exact ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact pow_div_dvd_factorial p hp'.pos X
  have hprod_le : ∏ p ∈ P, p ^ (X / p) ≤ X ^ X :=
    (Nat.le_of_dvd (Nat.factorial_pos X) hprod_dvd).trans (Nat.factorial_le_pow X)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) ^ (X / p) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp' := (Finset.mem_filter.mp hp).2
    have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.pos
    exact pow_pos hpr _
  have hprod_le_real : (∏ p ∈ P, (p : ℝ) ^ (X / p)) ≤ (X : ℝ) ^ X := by
    exact_mod_cast hprod_le
  have hlog_le : Real.log (∏ p ∈ P, (p : ℝ) ^ (X / p)) ≤ Real.log ((X : ℝ) ^ X) :=
    Real.log_le_log hprod_pos hprod_le_real
  have hlog_lhs : Real.log (∏ p ∈ P, (p : ℝ) ^ (X / p)) =
      ∑ p ∈ P, ((X / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (X / p)
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact pow_ne_zero _ (by exact_mod_cast hp'.ne_zero)
  rw [hlog_lhs, Real.log_pow] at hlog_le
  have hterm : ∀ p ∈ P, ((X : ℝ) / 2) * (Real.log (p : ℝ) / (p : ℝ)) ≤
      ((X / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hdiv_ge1 : 1 ≤ X / p := Nat.div_pos hpI.2 (by omega)
    have hnat_ineq : X ≤ 2 * (X / p) * p := by
      have hdm := Nat.div_add_mod X p
      have hmod := Nat.mod_lt X (by omega : 0 < p)
      nlinarith
    have hrat : (X : ℝ) / (2 * (p : ℝ)) ≤ ((X / p : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have : (X : ℝ) ≤ 2 * ((X / p : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast hnat_ineq
      linarith
    have heq : ((X : ℝ) / 2) * (Real.log (p : ℝ) / (p : ℝ)) =
        ((X : ℝ) / (2 * (p : ℝ))) * Real.log (p : ℝ) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hrat hlog_nn
  have hsum_le : ((X : ℝ) / 2) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ (X : ℝ) * Real.log (X : ℝ) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hterm).trans hlog_le
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  nlinarith

private lemma sum_inv_prime_log_eq_le (N L : ℕ) (hN : 2 ≤ N) (hL : 1 ≤ L) :
    ∑ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ Nat.log p N = L), (1 / (p : ℝ)) ≤ 4 := by
  set PL := (Finset.Icc 2 N).filter (fun p => p.Prime ∧ Nat.log p N = L)
  by_cases hne : PL.Nonempty
  · obtain ⟨X, hXmem, hXsup⟩ := Finset.exists_mem_eq_sup PL hne id
    have hXI := Finset.mem_Icc.mp (Finset.mem_filter.mp hXmem).1
    have hXlog : Nat.log X N = L := (Finset.mem_filter.mp hXmem).2.2
    have hXL_le : X ^ L ≤ N := hXlog ▸ Nat.pow_log_le_self X (by omega)
    have hXlog_le : (L : ℝ) * Real.log (X : ℝ) ≤ Real.log (N : ℝ) := by
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have h1 : Real.log ((X : ℝ) ^ L) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (pow_pos hXpos L) (by exact_mod_cast hXL_le)
      rwa [Real.log_pow] at h1
    have hsub : PL ⊆ (Finset.Icc 2 X).filter Nat.Prime := by
      intro p hp
      have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hpP := (Finset.mem_filter.mp hp).2.1
      have hle : p ≤ X := by
        simpa [hXsup] using (Finset.le_sup (f := id) hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpI.1, hle⟩, hpP⟩
    have hcheb : ∑ p ∈ PL, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans
        (sum_log_div_prime_le X (by omega))
      intro p hp _
      have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      exact div_nonneg hlog_nn (by positivity)
    have hterm : ∀ p ∈ PL, (Real.log (N : ℝ) / ((L : ℝ) + 1)) * (1 / (p : ℝ)) ≤
        Real.log (p : ℝ) / (p : ℝ) := by
      intro p hp
      have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hpP := (Finset.mem_filter.mp hp).2.1
      have hplog : Nat.log p N = L := (Finset.mem_filter.mp hp).2.2
      have hlt : N < p ^ (L + 1) := hplog ▸ Nat.lt_pow_succ_log_self hpP.one_lt N
      have hlog_lt : Real.log (N : ℝ) ≤ ((L : ℝ) + 1) * Real.log (p : ℝ) := by
        have h1 : Real.log (N : ℝ) ≤ Real.log ((p : ℝ) ^ (L + 1)) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)
        rw [Real.log_pow] at h1
        push_cast at h1
        exact h1
      have hdiv : Real.log (N : ℝ) / ((L : ℝ) + 1) ≤ Real.log (p : ℝ) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
      calc (Real.log (N : ℝ) / ((L : ℝ) + 1)) * (1 / (p : ℝ))
          = (Real.log (N : ℝ) / ((L : ℝ) + 1)) / (p : ℝ) := by ring
        _ ≤ Real.log (p : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hdiv hp_pos.le
    have hsum_lo : (Real.log (N : ℝ) / ((L : ℝ) + 1)) * ∑ p ∈ PL, (1 / (p : ℝ)) ≤
        2 * Real.log (X : ℝ) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum hterm).trans hcheb
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hX_bound : 2 * Real.log (X : ℝ) ≤ 2 * Real.log (N : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ hLpos]
      linarith
    have hcomb : (Real.log (N : ℝ) / ((L : ℝ) + 1)) * ∑ p ∈ PL, (1 / (p : ℝ)) ≤
        2 * Real.log (N : ℝ) / (L : ℝ) := hsum_lo.trans hX_bound
    have hfinal : (∑ p ∈ PL, (1 / (p : ℝ))) ≤ 2 * ((L : ℝ) + 1) / (L : ℝ) := by
      have h1 : Real.log (N : ℝ) * (∑ p ∈ PL, (1 / (p : ℝ))) ≤
          Real.log (N : ℝ) * (2 * ((L : ℝ) + 1) / (L : ℝ)) := by
        have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hcomb hpos.le
        have hlhs : ((L : ℝ) + 1) * (Real.log (N : ℝ) / ((L : ℝ) + 1) * ∑ p ∈ PL, (1 / (p : ℝ))) =
            Real.log (N : ℝ) * ∑ p ∈ PL, (1 / (p : ℝ)) := by field_simp
        have hrhs : ((L : ℝ) + 1) * (2 * Real.log (N : ℝ) / (L : ℝ)) =
            Real.log (N : ℝ) * (2 * ((L : ℝ) + 1) / (L : ℝ)) := by ring
        linarith
      exact le_of_mul_le_mul_left h1 hlogN_pos
    have hle4 : 2 * ((L : ℝ) + 1) / (L : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hLpos]
      linarith
    exact hfinal.trans hle4
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    norm_num

private lemma digit_mod_pow_eq (p u j r : ℕ) (hp : 0 < p) (hjr : j < r) :
    ((u % p ^ r) / p ^ j) % p = (u / p ^ j) % p := by
  have hdiv_pow : p ^ j * p ∣ p ^ r := by
    have hle : j + 1 ≤ r := hjr
    rw [← pow_succ]
    exact Nat.pow_dvd_pow p hle
  obtain ⟨k, hk⟩ := hdiv_pow
  have hu : u = (u / p ^ r) * p ^ r + u % p ^ r := by
    have := Nat.div_add_mod u (p ^ r)
    linarith
  have hquot : u / p ^ j = (u / p ^ r) * k * p + (u % p ^ r) / p ^ j := by
    have hrew : u = p ^ j * ((u / p ^ r) * k * p) + u % p ^ r := by
      calc u = (u / p ^ r) * (p ^ j * p * k) + u % p ^ r := by rw [← hk]; exact hu
        _ = p ^ j * ((u / p ^ r) * k * p) + u % p ^ r := by ring
    conv_lhs => rw [hrew]
    rw [Nat.mul_add_div (pow_pos hp j)]
  rw [hquot, mul_comm ((u / p ^ r) * k) p, Nat.mul_add_mod]

private lemma card_goodMod_le (p : ℕ) (hp : 2 ≤ p) :
    ∀ r : ℕ, ((Finset.range (p ^ r)).filter (fun w => ∀ j < r, 2 * ((w / p ^ j) % p) < p)).card ≤
      ((p + 1) / 2) ^ r
  | 0 => by
    simp only [pow_zero]
    exact (Finset.card_filter_le _ _).trans (by simp)
  | r + 1 => by
    set S1 := (Finset.range (p ^ (r + 1))).filter (fun w => ∀ j < r + 1, 2 * ((w / p ^ j) % p) < p)
    set S0 := (Finset.range (p ^ r)).filter (fun w => ∀ j < r, 2 * ((w / p ^ j) % p) < p)
    have hcard : S1.card ≤ (S0 ×ˢ Finset.range ((p + 1) / 2)).card := by
      refine Finset.card_le_card_of_injOn (fun w => (w % p ^ r, w / p ^ r)) ?_ ?_
      · intro w hw
        obtain ⟨hwR, hwD⟩ := Finset.mem_filter.mp hw
        have hw_lt : w < p ^ (r + 1) := Finset.mem_range.mp hwR
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.mod_lt w (pow_pos (by omega : 0 < p) r)), ?_⟩, ?_⟩
        · intro j hj
          rw [digit_mod_pow_eq p w j r (by omega) hj]
          exact hwD j (by omega)
        · have hq_lt : w / p ^ r < p := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega : 0 < p) r)]
            rwa [← pow_succ']
          have htop := hwD r (Nat.lt_succ_self r)
          rw [Nat.mod_eq_of_lt hq_lt] at htop
          dsimp only
          exact Finset.mem_range.mpr (by omega)
      · intro w₁ _ w₂ _ heq
        have h1 : w₁ % p ^ r = w₂ % p ^ r := congrArg Prod.fst heq
        have h2 : w₁ / p ^ r = w₂ / p ^ r := congrArg Prod.snd heq
        rw [← Nat.div_add_mod w₁ (p ^ r), ← Nat.div_add_mod w₂ (p ^ r), h1, h2]
    rw [Finset.card_product, Finset.card_range] at hcard
    rw [pow_succ]
    exact hcard.trans (Nat.mul_le_mul_right _ (card_goodMod_le p hp r))

private lemma bad_card_le (N p : ℕ) (hp : p.Prime) (hL : 2 ≤ Nat.log p N) :
    (((Finset.range N).filter (fun m => p ∣ m ∧ ∀ t : ℕ, 2 * ((m / p) % p ^ t) < p ^ t)).card : ℝ) ≤
      2 * (N : ℝ) * (2 / 3 : ℝ) ^ (Nat.log p N - 1) * (1 / (p : ℝ)) := by
  set L := Nat.log p N
  set Bad := (Finset.range N).filter (fun m => p ∣ m ∧ ∀ t : ℕ, 2 * ((m / p) % p ^ t) < p ^ t)
  set Good := (Finset.range (p ^ (L - 1))).filter (fun w => ∀ j < L - 1, 2 * ((w / p ^ j) % p) < p)
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : 0 < p := hp.pos
  have hpowL : p ^ L ≤ N := Nat.pow_log_le_self p (by
    intro h0; subst h0; simp [L] at hL)
  have hcard_nat : Bad.card ≤ Good.card * (N / p ^ L + 1) := by
    have hcard_prod : Bad.card ≤ (Good ×ˢ Finset.range (N / p ^ L + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun m => ((m / p) % p ^ (L - 1), (m / p) / p ^ (L - 1))) ?_ ?_
      · intro m hm
        obtain ⟨hmN, _, hmt⟩ := Finset.mem_filter.mp hm
        have hm_lt : m < N := Finset.mem_range.mp hmN
        set u := m / p
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.mod_lt u (pow_pos hp_pos (L - 1))), ?_⟩, ?_⟩
        · intro j hj
          rw [digit_mod_pow_eq p u j (L - 1) hp_pos hj]
          have hdiv_eq : (u % p ^ (j + 1)) / p ^ j = (u / p ^ j) % p := by
            have h1 := digit_mod_pow_eq p u j (j + 1) hp_pos (Nat.lt_succ_self j)
            have hlt : (u % p ^ (j + 1)) / p ^ j < p := by
              rw [Nat.div_lt_iff_lt_mul (pow_pos hp_pos j), ← pow_succ']
              exact Nat.mod_lt u (pow_pos hp_pos (j + 1))
            rwa [Nat.mod_eq_of_lt hlt] at h1
          have hle_rem : ((u / p ^ j) % p) * p ^ j ≤ u % p ^ (j + 1) := by
            rw [← hdiv_eq]
            exact Nat.div_mul_le_self _ _
          have hlt_t := hmt (j + 1)
          rw [pow_succ'] at hlt_t hle_rem
          have hmul : 2 * ((u / p ^ j) % p) * p ^ j < p * p ^ j := by
            calc 2 * ((u / p ^ j) % p) * p ^ j
                = 2 * (((u / p ^ j) % p) * p ^ j) := by ring
              _ ≤ 2 * (u % (p * p ^ j)) := Nat.mul_le_mul_left 2 hle_rem
              _ < p * p ^ j := hlt_t
          exact Nat.lt_of_mul_lt_mul_right hmul
        · have hu_le : u ≤ N / p := Nat.div_le_div_right hm_lt.le
          have hq_le : u / p ^ (L - 1) ≤ N / p ^ L := by
            calc u / p ^ (L - 1) ≤ (N / p) / p ^ (L - 1) := Nat.div_le_div_right hu_le
              _ = N / (p * p ^ (L - 1)) := Nat.div_div_eq_div_mul N p (p ^ (L - 1))
              _ = N / p ^ L := by
                congr 1
                rw [← pow_succ', show L - 1 + 1 = L by omega]
          dsimp only
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le)
      · intro m₁ hm₁ m₂ hm₂ heq
        have hd1 : p ∣ m₁ := (Finset.mem_filter.mp hm₁).2.1
        have hd2 : p ∣ m₂ := (Finset.mem_filter.mp hm₂).2.1
        have hrem : (m₁ / p) % p ^ (L - 1) = (m₂ / p) % p ^ (L - 1) := congrArg Prod.fst heq
        have hquo : (m₁ / p) / p ^ (L - 1) = (m₂ / p) / p ^ (L - 1) := congrArg Prod.snd heq
        have hu_eq : m₁ / p = m₂ / p := by
          rw [← Nat.div_add_mod (m₁ / p) (p ^ (L - 1)), ← Nat.div_add_mod (m₂ / p) (p ^ (L - 1)),
            hrem, hquo]
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hu_eq]
    rwa [Finset.card_product, Finset.card_range] at hcard_prod
  have hgood := card_goodMod_le p hp2 (L - 1)
  have hdiv_ge1 : 1 ≤ N / p ^ L := Nat.div_pos hpowL (pow_pos hp_pos L)
  have hbad_le_nat : Bad.card ≤ ((p + 1) / 2) ^ (L - 1) * (2 * (N / p ^ L)) := by
    calc Bad.card ≤ Good.card * (N / p ^ L + 1) := hcard_nat
      _ ≤ ((p + 1) / 2) ^ (L - 1) * (2 * (N / p ^ L)) :=
        Nat.mul_le_mul hgood (by omega)
  have hratio : (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) ≤ 2 / 3 := by
    have hnat : ((p + 1) / 2) * 3 ≤ 2 * p := by omega
    rw [div_le_div_iff₀ (by exact_mod_cast hp_pos) (by norm_num : (0 : ℝ) < 3)]
    exact_mod_cast hnat
  have hdiv_real : ((N / p ^ L : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ L := by
    rw [le_div_iff₀ (by positivity)]
    have : (N / p ^ L) * p ^ L ≤ N := Nat.div_mul_le_self N (p ^ L)
    exact_mod_cast this
  have hcast : (Bad.card : ℝ) ≤ ((((p + 1) / 2 : ℕ) : ℝ) ^ (L - 1)) * (2 * ((N / p ^ L : ℕ) : ℝ)) := by
    exact_mod_cast hbad_le_nat
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hpow_split : (p : ℝ) ^ L = (p : ℝ) * (p : ℝ) ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
  calc (Bad.card : ℝ)
      ≤ ((((p + 1) / 2 : ℕ) : ℝ) ^ (L - 1)) * (2 * ((N : ℝ) / (p : ℝ) ^ L)) := by
        refine hcast.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        linarith
    _ = 2 * (N : ℝ) * ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ (L - 1) * (1 / (p : ℝ)) := by
        rw [div_pow, hpow_split]
        field_simp [hp_rpos.ne']
    _ ≤ 2 * (N : ℝ) * (2 / 3 : ℝ) ^ (L - 1) * (1 / (p : ℝ)) := by
        have hpow_le : ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ (L - 1) ≤ (2 / 3 : ℝ) ^ (L - 1) :=
          pow_le_pow_left₀ (by positivity) hratio (L - 1)
        have hfac : 0 ≤ 2 * (N : ℝ) := by positivity
        have h1 : 2 * (N : ℝ) * ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ (L - 1) ≤
            2 * (N : ℝ) * (2 / 3 : ℝ) ^ (L - 1) := mul_le_mul_of_nonneg_left hpow_le hfac
        exact mul_le_mul_of_nonneg_right h1 (by positivity)

private lemma geom_two_thirds_sum_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ L ∈ Finset.Icc a b, (2 / 3 : ℝ) ^ (L - 1) ≤ 3 * (2 / 3 : ℝ) ^ (a - 1) := by
  induction b with
  | zero =>
    have hempty : Finset.Icc a 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity
  | succ b ih =>
    by_cases hle : a ≤ b + 1
    · have htel : ∀ n : ℕ, a ≤ n →
          ∑ L ∈ Finset.Icc a n, (2 / 3 : ℝ) ^ (L - 1) =
            3 * ((2 / 3 : ℝ) ^ (a - 1) - (2 / 3 : ℝ) ^ n) := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ m ihm =>
          intro h
          by_cases ham : a ≤ m
          · rw [Finset.sum_Icc_succ_top h, ihm ham]
            have hm1 : m + 1 - 1 = m := by omega
            rw [hm1, pow_succ]
            ring
          · have hmeq : a = m + 1 := by omega
            subst hmeq
            rw [Finset.Icc_self, Finset.sum_singleton]
            have hm1 : m + 1 - 1 = m := by omega
            rw [hm1, pow_succ]
            ring
      rw [htel (b + 1) hle]
      have hnn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (b + 1) := by positivity
      linarith
    · have hempty : Finset.Icc a (b + 1) = ∅ := Finset.Icc_eq_empty hle
      rw [hempty, Finset.sum_empty]
      positivity

end OMA.E396R4H2R3H2R1H1R1H2R1H1

open OMA.E396R4H2R3H2R1H1R1H2R1H1 in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro D
  let r : ℕ := max 1 (24 * D)
  let k : ℕ := 2 * r + 1
  refine ⟨k, by omega, 2, fun N hN => ?_⟩
  let Bad : ℕ → Finset ℕ := fun p =>
    (Finset.range N).filter (fun m => p ∣ m ∧ ∀ t : ℕ, 2 * ((m / p) % p ^ t) < p ^ t)
  let Primes := (Finset.Icc 2 N).filter (fun p => p.Prime ∧ p ^ k ≤ N)
  let E := Primes.biUnion Bad
  refine ⟨E, ?_, ?_⟩
  · have hE_le : (E.card : ℝ) ≤ ∑ p ∈ Primes, ((Bad p).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    let PL : ℕ → Finset ℕ := fun L =>
      (Finset.Icc 2 N).filter (fun p => p.Prime ∧ Nat.log p N = L)
    have hPrimes_sub : Primes ⊆ (Finset.Icc k (Nat.log 2 N)).biUnion PL := by
      intro p hp
      obtain ⟨hpI, hpP, hpk⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_biUnion.mpr ⟨Nat.log p N, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.le_log_of_pow_le hpP.one_lt hpk
      · refine Nat.le_log_of_pow_le (by norm_num : 1 < 2) ?_
        exact (Nat.pow_le_pow_left hpP.two_le _).trans (Nat.pow_log_le_self p (by omega))
      · exact Finset.mem_filter.mpr ⟨hpI, hpP, rfl⟩
    have hPL_disj : Set.PairwiseDisjoint (Finset.Icc k (Nat.log 2 N) : Set ℕ) PL := by
      intro L₁ _ L₂ _ hne
      change Disjoint (PL L₁) (PL L₂)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.2.symm.trans (Finset.mem_filter.mp hp2).2.2)
    have hsum_part : ∑ p ∈ Primes, ((Bad p).card : ℝ) ≤
        ∑ L ∈ Finset.Icc k (Nat.log 2 N), ∑ p ∈ PL L, ((Bad p).card : ℝ) := by
      calc ∑ p ∈ Primes, ((Bad p).card : ℝ)
          ≤ ∑ p ∈ (Finset.Icc k (Nat.log 2 N)).biUnion PL, ((Bad p).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPrimes_sub (fun _ _ _ => Nat.cast_nonneg _)
        _ = ∑ L ∈ Finset.Icc k (Nat.log 2 N), ∑ p ∈ PL L, ((Bad p).card : ℝ) :=
            Finset.sum_biUnion hPL_disj
    have hL_bound : ∀ L ∈ Finset.Icc k (Nat.log 2 N),
        ∑ p ∈ PL L, ((Bad p).card : ℝ) ≤ 8 * (N : ℝ) * (2 / 3 : ℝ) ^ (L - 1) := by
      intro L hL
      have hLk : k ≤ L := (Finset.mem_Icc.mp hL).1
      have hL2 : 2 ≤ L := by omega
      calc ∑ p ∈ PL L, ((Bad p).card : ℝ)
          ≤ ∑ p ∈ PL L, (2 * (N : ℝ) * (2 / 3 : ℝ) ^ (L - 1) * (1 / (p : ℝ))) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨_, hpP, hplog⟩ := Finset.mem_filter.mp hp
            have := bad_card_le N p hpP (hplog.symm ▸ hL2)
            rwa [hplog] at this
        _ = (2 * (N : ℝ) * (2 / 3 : ℝ) ^ (L - 1)) * ∑ p ∈ PL L, (1 / (p : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ (2 * (N : ℝ) * (2 / 3 : ℝ) ^ (L - 1)) * 4 := by
            exact mul_le_mul_of_nonneg_left (sum_inv_prime_log_eq_le N L hN (by omega))
              (by positivity)
        _ = 8 * (N : ℝ) * (2 / 3 : ℝ) ^ (L - 1) := by ring
    have hE_bound : (E.card : ℝ) ≤ 24 * (N : ℝ) * (2 / 3 : ℝ) ^ (2 * r) := by
      calc (E.card : ℝ)
          ≤ ∑ L ∈ Finset.Icc k (Nat.log 2 N), ∑ p ∈ PL L, ((Bad p).card : ℝ) :=
            hE_le.trans hsum_part
        _ ≤ ∑ L ∈ Finset.Icc k (Nat.log 2 N), 8 * (N : ℝ) * (2 / 3 : ℝ) ^ (L - 1) :=
            Finset.sum_le_sum hL_bound
        _ = 8 * (N : ℝ) * ∑ L ∈ Finset.Icc k (Nat.log 2 N), (2 / 3 : ℝ) ^ (L - 1) := by
            rw [Finset.mul_sum]
        _ ≤ 8 * (N : ℝ) * (3 * (2 / 3 : ℝ) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left (geom_two_thirds_sum_le k (Nat.log 2 N) (by omega))
              (by positivity)
        _ = 24 * (N : ℝ) * (2 / 3 : ℝ) ^ (2 * r) := by
            rw [show k - 1 = 2 * r by omega]; ring
    have hpow_nat : 24 * D * 2 ^ (2 * r) ≤ 3 ^ (2 * r) := by
      have hrD : 24 * D ≤ r := le_max_right 1 (24 * D)
      have hr2 : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
      calc 24 * D * 2 ^ (2 * r)
          ≤ r * 2 ^ (2 * r) := Nat.mul_le_mul_right _ hrD
        _ ≤ 2 ^ r * 2 ^ (2 * r) := Nat.mul_le_mul_right _ hr2
        _ = 8 ^ r := by rw [pow_mul, ← mul_pow]; norm_num
        _ ≤ 9 ^ r := Nat.pow_le_pow_left (by norm_num) r
        _ = 3 ^ (2 * r) := by rw [pow_mul]; norm_num
    have hpow_real : (D : ℝ) * (24 * (2 / 3 : ℝ) ^ (2 * r)) ≤ 1 := by
      rw [div_pow, show (D : ℝ) * (24 * ((2 : ℝ) ^ (2 * r) / (3 : ℝ) ^ (2 * r))) =
        ((24 * D * 2 ^ (2 * r) : ℕ) : ℝ) / ((3 ^ (2 * r) : ℕ) : ℝ) by push_cast; ring]
      rw [div_le_one (by positivity)]
      exact_mod_cast hpow_nat
    have hfinal_real : ((D * E.card : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      calc (D : ℝ) * (E.card : ℝ)
          ≤ (D : ℝ) * (24 * (N : ℝ) * (2 / 3 : ℝ) ^ (2 * r)) :=
            mul_le_mul_of_nonneg_left hE_bound (Nat.cast_nonneg D)
        _ = (N : ℝ) * ((D : ℝ) * (24 * (2 / 3 : ℝ) ^ (2 * r))) := by ring
        _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hpow_real (Nat.cast_nonneg N)
        _ = (N : ℝ) := mul_one _
    exact_mod_cast hfinal_real
  · intro m hm hmE p hp hpk hpm
    by_contra hno
    push Not at hno
    apply hmE
    refine Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩
    · have hp_le_N : p ≤ N := (le_self_pow₀ hp.one_lt.le (by omega : k ≠ 0)).trans hpk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le_N⟩, hp, hpk⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hpm, hno⟩
