import OMAReductions.R_Erdos218_erdos_218_variants_le_R1_H2_R1

/-!
# Erdős 218, step `R1.H2.R1.H1`: the sieve half, reduced to two classical inputs

The step asks that near-ties of consecutive prime gaps with both gaps at most
`Y(b) = ⌈(log (b+2))^(4/3)⌉` have density zero. This file proves it from

* `H1`: the uniform upper-bound sieve for prime triples `p, p + a, p + a + c`:
  `#{p < x : p, p+a, p+a+c prime} ≤ C x (log log x)^3 / (log x)^3 · (N/φ(N))^3`,
  `N = 2ac(a+c)`, for all `x ≥ 16` and all `a, c ≥ 1`. This follows from Brun's pure sieve with
  sifting level `z = x^(1/(10 log log x))` (Selberg's sieve even removes the `(log log x)^3`;
  e.g. Halberstam–Richert, *Sieve Methods*, Theorem 5.7; the singular series is at most
  `(N/φ(N))^2`);
* `H2`: `N/φ(N) ≤ C' log log N` for `N ≥ 16` (Landau's bound for the totient).

`main` is the counting argument: each near-tie `n < b` gives the prime triple
`(p_n, p_n + g_n, p_n + g_n + g_{n+1})` with `p_n < p_b ≤ 18 b log b` (the bound `nth_prime_le`
of the parent reduction); there are at most `Y(b)·(2√(log b) + 1)` offset pairs; each pair has
`N ≤ 4Y^3 + 16`. The total is `O(b (log b)^(-1/6) (log log b)^6) = o(b)`.
-/

namespace OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1_H1_R1

open Filter Finset

/-- Uniform upper-bound sieve for prime triples `p, p + a, p + a + c` below `x`, with a
`(log log x)^3` loss (Brun's pure sieve suffices). -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x a c : ℕ, 16 ≤ x → 1 ≤ a → 1 ≤ c →
    (((Finset.range x).filter (fun p => p.Prime ∧ (p + a).Prime ∧ (p + a + c).Prime)).card : ℝ) ≤
      C * x * (Real.log (Real.log x)) ^ 3 / (Real.log x) ^ 3 *
        (((2 * a * c * (a + c) : ℕ) : ℝ) / (Nat.totient (2 * a * c * (a + c)) : ℝ)) ^ 3

/-- Landau's bound: `N / φ(N) = O(log log N)`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
    (N : ℝ) / (Nat.totient N : ℝ) ≤ C * Real.log (Real.log N)

lemma nth_sm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime

lemma gap_pos (n : ℕ) : 1 ≤ primeGap n := by
  unfold primeGap; have := nth_sm (by omega : n < n + 1); omega

lemma nth_add_gap (n : ℕ) : Nat.nth Nat.Prime n + primeGap n = Nat.nth Nat.Prime (n + 1) := by
  unfold primeGap; have := nth_sm (by omega : n < n + 1); omega

/-- At most `2⌊s⌋ + 1 ≤ 2s + 1` values `c` with `|c - a| ≤ s`. -/
lemma card_strip_le (Y a : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (((Icc 1 Y).filter (fun c : ℕ => |(c : ℝ) - a| ≤ s)).card : ℝ) ≤ 2 * s + 1 := by
  have hsub : (Icc 1 Y).filter (fun c : ℕ => |(c : ℝ) - a| ≤ s) ⊆ Icc (a - ⌊s⌋₊) (a + ⌊s⌋₊) := by
    intro c hc
    simp only [mem_filter, mem_Icc] at hc ⊢
    obtain ⟨_, h⟩ := hc
    have h1 : c - a ≤ ⌊s⌋₊ := by
      apply Nat.le_floor
      rcases le_or_gt a c with hac | hac
      · rw [Nat.cast_sub hac]; exact (le_abs_self _).trans h
      · rw [Nat.sub_eq_zero_of_le hac.le]; simpa using hs
    have h2 : a - c ≤ ⌊s⌋₊ := by
      apply Nat.le_floor
      rcases le_or_gt c a with hac | hac
      · rw [Nat.cast_sub hac]; linarith [neg_abs_le ((c : ℝ) - a)]
      · rw [Nat.sub_eq_zero_of_le hac.le]; simpa using hs
    omega
  have := card_le_card hsub
  rw [Nat.card_Icc] at this
  have hf : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs
  have : ((((Icc 1 Y).filter (fun c : ℕ => |(c : ℝ) - a| ≤ s)).card : ℕ) : ℝ) ≤ 2 * ⌊s⌋₊ + 1 := by
    exact_mod_cast this.trans (by omega)
  linarith

/-- Offset pairs in the strip. -/
lemma card_pairs_le (Y : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ((((Icc 1 Y) ×ˢ (Icc 1 Y)).filter (fun q : ℕ × ℕ => |(q.2 : ℝ) - q.1| ≤ s)).card : ℝ) ≤
      Y * (2 * s + 1) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Icc 1 Y)
    (fun q hq => (mem_product.1 (mem_filter.1 hq).1).1)]
  push_cast
  calc (∑ a ∈ Icc 1 Y, ((((Icc 1 Y ×ˢ Icc 1 Y).filter
          (fun q : ℕ × ℕ => |(q.2 : ℝ) - q.1| ≤ s)).filter (fun q => q.1 = a)).card : ℝ))
      ≤ ∑ a ∈ Icc 1 Y, (2 * s + 1) := by
        apply sum_le_sum; intro a _
        refine le_trans ?_ (card_strip_le Y a s hs)
        exact_mod_cast card_le_card_of_injOn Prod.snd
          (fun q hq => by
            simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_product] at hq ⊢
            obtain ⟨⟨⟨_, h2⟩, h3⟩, rfl⟩ := hq; exact ⟨h2, h3⟩)
          (fun q hq q' hq' h => by
            simp only [coe_filter, Set.mem_setOf_eq, mem_filter] at hq hq'
            exact Prod.ext (hq.2.trans hq'.2.symm) h)
    _ = Y * (2 * s + 1) := by simp; ring

open Classical in
/-- The counting core: near-ties inject into prime triples indexed by offset pairs. -/
lemma card_near_ties_le (b Y : ℕ) (s : ℝ) (B : ℝ)
    (hB : ∀ a c : ℕ, 1 ≤ a → a ≤ Y → 1 ≤ c → c ≤ Y →
      (((Finset.range (Nat.nth Nat.Prime b)).filter
        (fun p => p.Prime ∧ (p + a).Prime ∧ (p + a + c).Prime)).card : ℝ) ≤ B) :
    (((Finset.range b).filter (fun n =>
      (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ s) ∧ primeGap n ≤ Y ∧ primeGap (n + 1) ≤ Y)).card : ℝ)
      ≤ ((((Icc 1 Y) ×ˢ (Icc 1 Y)).filter (fun q : ℕ × ℕ => |(q.2 : ℝ) - q.1| ≤ s)).card : ℝ) * B := by
  set X := Nat.nth Nat.Prime b
  set P := ((Icc 1 Y) ×ˢ (Icc 1 Y)).filter (fun q : ℕ × ℕ => |(q.2 : ℝ) - q.1| ≤ s)
  set Q := (P ×ˢ range X).filter (fun t : (ℕ × ℕ) × ℕ =>
    t.2.Prime ∧ (t.2 + t.1.1).Prime ∧ (t.2 + t.1.1 + t.1.2).Prime)
  have h1 : ((Finset.range b).filter (fun n =>
      (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ s) ∧ primeGap n ≤ Y ∧ primeGap (n + 1) ≤ Y)).card
      ≤ Q.card := by
    apply card_le_card_of_injOn (fun n => ((primeGap n, primeGap (n + 1)), Nat.nth Nat.Prime n))
    · intro n hn
      simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_range] at hn
      obtain ⟨hnb, hs, hY1, hY2⟩ := hn
      simp only [coe_filter, Set.mem_setOf_eq, Q, P, mem_filter, mem_product, mem_Icc, mem_range]
      refine ⟨⟨⟨⟨⟨gap_pos n, hY1⟩, ⟨gap_pos (n + 1), hY2⟩⟩, hs⟩, nth_sm hnb⟩, Nat.prime_nth_prime n, ?_, ?_⟩
      · rw [nth_add_gap]; exact Nat.prime_nth_prime _
      · rw [nth_add_gap, nth_add_gap]; exact Nat.prime_nth_prime _
    · intro n _ m _ h
      exact nth_sm.injective (congrArg Prod.snd h)
  have h2 : (Q.card : ℝ) ≤ P.card * B := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := P)
      (fun t ht => (mem_product.1 (mem_filter.1 ht).1).1)]
    push_cast
    calc (∑ q ∈ P, ((Q.filter (fun t => t.1 = q)).card : ℝ)) ≤ ∑ q ∈ P, B := by
          apply sum_le_sum; intro q hq
          simp only [P, mem_filter, mem_product, mem_Icc] at hq
          refine le_trans ?_ (hB q.1 q.2 hq.1.1.1 hq.1.1.2 hq.1.2.1 hq.1.2.2)
          exact_mod_cast card_le_card_of_injOn Prod.snd
            (fun t ht => by
              simp only [coe_filter, Set.mem_setOf_eq, Q, mem_filter, mem_product, mem_range] at ht ⊢
              obtain ⟨⟨⟨_, h2⟩, h3⟩, rfl⟩ := ht; exact ⟨h2, h3⟩)
            (fun t ht t' ht' h => by
              simp only [coe_filter, Set.mem_setOf_eq, mem_filter] at ht ht'
              exact Prod.ext (ht.2.trans ht'.2.symm) h)
      _ = P.card * B := by simp
  calc _ ≤ (Q.card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2


/-- `N/φ(N) ≤ 16 + C' log log M` for every offset pair `1 ≤ a, c ≤ Y`, where `M = 4Y^3 + 16`. -/
lemma ratio_le (C' : ℝ) (hC' : 0 < C')
    (h2 : ∀ N : ℕ, 16 ≤ N → (N : ℝ) / (Nat.totient N : ℝ) ≤ C' * Real.log (Real.log N))
    (Y a c : ℕ) (ha : 1 ≤ a) (haY : a ≤ Y) (hc : 1 ≤ c) (hcY : c ≤ Y) :
    ((2 * a * c * (a + c) : ℕ) : ℝ) / (Nat.totient (2 * a * c * (a + c)) : ℝ)
      ≤ 16 + C' * Real.log (Real.log ((4 * Y ^ 3 + 16 : ℕ) : ℝ)) := by
  have hNpos : 0 < 2 * a * c * (a + c) := by positivity
  have hNM : 2 * a * c * (a + c) ≤ 4 * Y ^ 3 + 16 := by
    have h : 2 * a * c * (a + c) ≤ 2 * Y * Y * (Y + Y) := by gcongr
    have h' : 2 * Y * Y * (Y + Y) = 4 * Y ^ 3 := by ring
    omega
  have hM16 : (16 : ℝ) ≤ ((4 * Y ^ 3 + 16 : ℕ) : ℝ) := by
    push_cast; nlinarith [pow_nonneg (Nat.cast_nonneg Y : (0 : ℝ) ≤ (Y : ℝ)) 3]
  have hlogM1 : 1 < Real.log ((4 * Y ^ 3 + 16 : ℕ) : ℝ) :=
    (Real.lt_log_iff_exp_lt (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hll : 0 < Real.log (Real.log ((4 * Y ^ 3 + 16 : ℕ) : ℝ)) := Real.log_pos hlogM1
  have hphi : (1 : ℝ) ≤ (Nat.totient (2 * a * c * (a + c)) : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 hNpos
  by_cases hN : 16 ≤ 2 * a * c * (a + c)
  · have hN' : (16 : ℝ) ≤ ((2 * a * c * (a + c) : ℕ) : ℝ) := by exact_mod_cast hN
    have hlogN : 0 < Real.log ((2 * a * c * (a + c) : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hmono : Real.log (Real.log ((2 * a * c * (a + c) : ℕ) : ℝ))
        ≤ Real.log (Real.log ((4 * Y ^ 3 + 16 : ℕ) : ℝ)) :=
      Real.log_le_log hlogN (Real.log_le_log (by linarith) (by exact_mod_cast hNM))
    have := h2 _ hN
    nlinarith
  · have hlt : ((2 * a * c * (a + c) : ℕ) : ℝ) < 16 := by exact_mod_cast (not_le.1 hN)
    have hdiv : ((2 * a * c * (a + c) : ℕ) : ℝ) / (Nat.totient (2 * a * c * (a + c)) : ℝ)
        ≤ ((2 * a * c * (a + c) : ℕ) : ℝ) := div_le_self (by positivity) hphi
    nlinarith

set_option maxHeartbeats 800000 in
open Classical in
theorem main_proof (C : ℝ) (hC : 0 < C)
    (h1 : ∀ x a c : ℕ, 16 ≤ x → 1 ≤ a → 1 ≤ c →
      (((Finset.range x).filter (fun p => p.Prime ∧ (p + a).Prime ∧ (p + a + c).Prime)).card : ℝ) ≤
        C * x * (Real.log (Real.log x)) ^ 3 / (Real.log x) ^ 3 *
          (((2 * a * c * (a + c) : ℕ) : ℝ) / (Nat.totient (2 * a * c * (a + c)) : ℝ)) ^ 3)
    (C' : ℝ) (hC' : 0 < C')
    (h2 : ∀ N : ℕ, 16 ≤ N → (N : ℝ) / (Nat.totient N : ℝ) ≤ C' * Real.log (Real.log N)) :
    OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1.H1 := by
  intro ε hε
  set D : ℝ := 16 + 25 * C' with hDdef
  have hD : 0 < D := by positivity
  set δ : ℝ := ε / (270 * 512 * C * D ^ 3) with hδdef
  have hδ : 0 < δ := by positivity
  have hu : Tendsto (fun b : ℕ => Real.log (b : ℝ) ^ ((1 : ℝ) / 6)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop 18, hu.eventually (eventually_ge_atTop 516),
    hu.eventually ((Real.isLittleO_pow_log_id_atTop (n := 6)).bound hδ)] with b hb16 hb18 hu516 hlob
  set L := Real.log (b : ℝ) with hLdef
  set u := L ^ ((1 : ℝ) / 6) with hudef
  have hb : (16 : ℝ) ≤ b := by exact_mod_cast hb16
  have hL : 0 < L := Real.log_pos (by linarith)
  have hu0 : 0 < u := by linarith
  have hLu : L = u ^ 6 := by
    rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num
  have hlogu : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 (by linarith [Real.exp_one_lt_d9])
  have hlo : Real.log u ^ 6 ≤ δ * u := by
    have h := hlob
    simp only [Real.norm_eq_abs, id, abs_pow, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log u),
      abs_of_pos hu0] at h
    exact h
  -- the split height
  set Y := Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) with hYdef
  have hY : (Y : ℝ) ≤ 5 * u ^ 8 := by
    have hl2 : Real.log ((b : ℝ) + 2) ≤ 2 * L := by
      have : Real.log ((b : ℝ) + 2) ≤ Real.log ((b : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hl0 : 0 ≤ Real.log ((b : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hp : (Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3) ≤ 4 * u ^ 8 := by
      calc (Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3) ≤ (2 * L) ^ ((4 : ℝ) / 3) :=
            Real.rpow_le_rpow hl0 hl2 (by norm_num)
        _ = (2 : ℝ) ^ ((4 : ℝ) / 3) * L ^ ((4 : ℝ) / 3) := Real.mul_rpow (by norm_num) hL.le
        _ ≤ 4 * u ^ 8 := by
            have h2 : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 4 := by
              calc (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 4 := by norm_num
            have h8 : L ^ ((4 : ℝ) / 3) = u ^ 8 := by
              rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num
            rw [h8]; gcongr
    have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg hl0 ((4 : ℝ) / 3))
    have : (1 : ℝ) ≤ u ^ 8 := one_le_pow₀ (by linarith)
    rw [hYdef]; linarith
  -- the strip width
  set s := Real.sqrt L with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : 2 * s + 1 ≤ 3 * u ^ 3 := by
    have : s = u ^ 3 := by rw [hsdef, hLu, show u ^ 6 = (u ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ (by linarith)
    linarith
  -- p_b
  set X := Nat.nth Nat.Prime b with hXdef
  have hXup : (X : ℝ) ≤ 18 * b * L := OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1.nth_prime_le b (by omega)
  have hbX : b ≤ X := nth_sm.id_le b
  have hX16 : 16 ≤ X := le_trans hb16 hbX
  have hlogX : L ≤ Real.log X := Real.log_le_log (by linarith) (by exact_mod_cast hbX)
  have hlogX3 : Real.log X ≤ 3 * L := by
    have h18 : 18 * (b : ℝ) * L ≤ (b : ℝ) ^ 3 := by
      have hLb : L ≤ b := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < b by linarith)
        rw [← hLdef] at this; linarith
      have hb18' : (18 : ℝ) ≤ b := by exact_mod_cast hb18
      have h1 : 18 * (b : ℝ) * L ≤ 18 * b * b := by gcongr
      have h2 : 18 * (b : ℝ) * b ≤ b * b * b := by gcongr
      nlinarith
    have : Real.log X ≤ Real.log ((b : ℝ) ^ 3) :=
      Real.log_le_log (by have : (16 : ℝ) ≤ X := by exact_mod_cast hX16
                          linarith) (hXup.trans h18)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hllX : Real.log (Real.log X) ≤ 8 * Real.log u := by
    have hlX : 0 < Real.log X := lt_of_lt_of_le hL hlogX
    calc Real.log (Real.log X) ≤ Real.log (3 * L) := Real.log_le_log hlX hlogX3
      _ = Real.log 3 + 6 * Real.log u := by
          rw [Real.log_mul (by norm_num) hL.ne', hLu, Real.log_pow]; norm_num
      _ ≤ 8 * Real.log u := by
          have : Real.log 3 ≤ 2 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith [Real.add_one_le_exp 1, Real.exp_pos 1]
          linarith
  have hllX0 : 0 ≤ Real.log (Real.log X) := by
    have : (16 : ℝ) ≤ X := by exact_mod_cast hX16
    have : 1 ≤ Real.log X := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
    exact Real.log_nonneg this
  have hXr : (X : ℝ) / Real.log X ^ 3 ≤ 18 * b / u ^ 12 := by
    have hLp : 0 < L ^ 3 := by positivity
    calc (X : ℝ) / Real.log X ^ 3 ≤ X / L ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) hLp (pow_le_pow_left₀ hL.le hlogX 3)
      _ ≤ 18 * b * L / L ^ 3 := div_le_div_of_nonneg_right hXup hLp.le
      _ = 18 * b / u ^ 12 := by rw [hLu]; field_simp
  -- the sieve bound per pair
  set K := 16 + C' * Real.log (Real.log ((4 * Y ^ 3 + 16 : ℕ) : ℝ)) with hKdef
  have hK : K ≤ D * Real.log u := by
    have hM : ((4 * Y ^ 3 + 16 : ℕ) : ℝ) ≤ u ^ 25 := by
      push_cast
      have hY3 : (Y : ℝ) ^ 3 ≤ (5 * u ^ 8) ^ 3 := pow_le_pow_left₀ (by positivity) hY 3
      have : (1 : ℝ) ≤ u ^ 24 := one_le_pow₀ (by linarith)
      nlinarith
    have hM16 : (16 : ℝ) ≤ ((4 * Y ^ 3 + 16 : ℕ) : ℝ) := by
      push_cast; nlinarith [pow_nonneg (Nat.cast_nonneg Y : (0 : ℝ) ≤ (Y : ℝ)) 3]
    have hlM : 0 ≤ Real.log ((4 * Y ^ 3 + 16 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    have h1' : Real.log (Real.log ((4 * Y ^ 3 + 16 : ℕ) : ℝ)) ≤ 25 * Real.log u := by
      calc _ ≤ Real.log ((4 * Y ^ 3 + 16 : ℕ) : ℝ) := Real.log_le_self hlM
        _ ≤ Real.log (u ^ 25) := Real.log_le_log (by linarith) hM
        _ = 25 * Real.log u := by rw [Real.log_pow]; norm_num
    rw [hKdef, hDdef]; nlinarith
  have hK0 : 0 ≤ K := by
    have hM16 : (16 : ℝ) ≤ ((4 * Y ^ 3 + 16 : ℕ) : ℝ) := by
      push_cast; nlinarith [pow_nonneg (Nat.cast_nonneg Y : (0 : ℝ) ≤ (Y : ℝ)) 3]
    have : 0 < Real.log (Real.log ((4 * Y ^ 3 + 16 : ℕ) : ℝ)) :=
      Real.log_pos ((Real.lt_log_iff_exp_lt (by linarith)).2 (by linarith [Real.exp_one_lt_d9]))
    rw [hKdef]; positivity
  set B := C * X * Real.log (Real.log X) ^ 3 / Real.log X ^ 3 * K ^ 3 with hBdef
  have hB0 : 0 ≤ B := by
    have : 0 < Real.log X := lt_of_lt_of_le hL hlogX
    positivity
  have hB : ∀ a c : ℕ, 1 ≤ a → a ≤ Y → 1 ≤ c → c ≤ Y →
      (((Finset.range X).filter (fun p => p.Prime ∧ (p + a).Prime ∧ (p + a + c).Prime)).card : ℝ) ≤ B := by
    intro a c ha haY hc hcY
    refine (h1 X a c hX16 ha hc).trans ?_
    have hX0 : 0 ≤ C * X * Real.log (Real.log X) ^ 3 / Real.log X ^ 3 := by
      have : 0 < Real.log X := lt_of_lt_of_le hL hlogX
      positivity
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (ratio_le C' hC' h2 Y a c ha haY hc hcY) 3) hX0
  -- assemble
  have hcount := card_near_ties_le b Y s B hB
  have hpairs := card_pairs_le Y s hs0
  calc _ ≤ _ := hcount
    _ ≤ (Y * (2 * s + 1)) * B := mul_le_mul_of_nonneg_right hpairs hB0
    _ ≤ (5 * u ^ 8 * (3 * u ^ 3)) *
          (C * ((8 * Real.log u) ^ 3 * (18 * b / u ^ 12)) * (D * Real.log u) ^ 3) := by
        have hBX : (X : ℝ) * Real.log (Real.log X) ^ 3 / Real.log X ^ 3 ≤
            (8 * Real.log u) ^ 3 * (18 * b / u ^ 12) := by
          rw [show (X : ℝ) * Real.log (Real.log X) ^ 3 / Real.log X ^ 3 =
            Real.log (Real.log X) ^ 3 * (X / Real.log X ^ 3) by ring]
          exact mul_le_mul (pow_le_pow_left₀ hllX0 hllX 3) hXr (by positivity) (by positivity)
        have hB' : B ≤ C * ((8 * Real.log u) ^ 3 * (18 * b / u ^ 12)) * (D * Real.log u) ^ 3 := by
          calc B = C * ((X : ℝ) * Real.log (Real.log X) ^ 3 / Real.log X ^ 3) * K ^ 3 := by
                rw [hBdef]; ring
            _ ≤ _ := by gcongr
        gcongr
    _ = 270 * 512 * C * D ^ 3 * b * (Real.log u ^ 6 / u) := by field_simp; ring
    _ ≤ 270 * 512 * C * D ^ 3 * b * δ := by
        gcongr
        rw [div_le_iff₀ hu0]; exact hlo
    _ = ε * b := by rw [hδdef]; field_simp

theorem main : H1 → H2 → OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1.H1 := by
  rintro ⟨C, hC, h1⟩ ⟨C', hC', h2⟩
  exact main_proof C hC h1 C' hC' h2

end OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1_H1_R1
