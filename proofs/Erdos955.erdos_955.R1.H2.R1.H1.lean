import OMAReductions.R_Erdos955_erdos_955_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev
open Real

open Filter

/-- For every positive integer `m`, at most one in `m` natural numbers below `N` are prime,
for all sufficiently large `N`. -/
lemma eventually_mul_card_primesBelow_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → m * ((Finset.range N).filter Nat.Prime).card ≤ N := by
  have hpositive : (0 : ℝ) < log 4 + 1 := by positivity
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hlog : ∀ᶠ x : ℝ in atTop, (m : ℝ) * (log 4 + 1) ≤ log x :=
    tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have hpi := Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)
  rw [← eventually_atTop]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hpi] with N hNlog hNpi
  rw [Nat.floor_natCast] at hNpi
  have hcard : ((Finset.range N).filter Nat.Prime).card ≤ Nat.primeCounting N := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.monotone_primeCounting' (Nat.le_succ N)
  have hlogpos : 0 < log (N : ℝ) := (mul_pos hm' hpositive).trans_le hNlog
  have hcard' : (((Finset.range N).filter Nat.Prime).card : ℝ) ≤ Nat.primeCounting N :=
    mod_cast hcard
  have hbound : (m : ℝ) * (((Finset.range N).filter Nat.Prime).card : ℝ) ≤ N := calc
    _ ≤ (m : ℝ) * ((log 4 + 1) * (N : ℝ) / log N) :=
      mul_le_mul_of_nonneg_left (hcard'.trans hNpi) hm'.le
    _ = ((m : ℝ) * (log 4 + 1)) * (N : ℝ) / log N := by
      rw [← mul_div_assoc, ← mul_assoc]
    _ ≤ N := (div_le_iff₀ hlogpos).2 <| by
      simpa only [mul_comm (N : ℝ)] using
        mul_le_mul_of_nonneg_right hNlog (Nat.cast_nonneg N)
  exact_mod_cast hbound

open Finset

abbrev aliquot (x : ℕ) : ℕ := ∑ d ∈ x.properDivisors, d

lemma composite_bound {x : ℕ} (hx : 1 < x) (hp : ¬x.Prime) :
    x ≤ aliquot x ^ 2 := by
  let q := x / x.minFac
  have hq : q ∣ x := Nat.div_dvd_of_dvd (Nat.minFac_dvd x)
  have hlt : q < x := Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega : x ≠ 1)).one_lt
  have hsum : q ≤ aliquot x :=
    single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i)
      (Nat.mem_properDivisors.2 ⟨hq, hlt⟩)
  have hmin : x.minFac ≤ q := Nat.minFac_le_div (by omega) hp
  calc
    x = q * x.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd x)).symm
    _ ≤ aliquot x * aliquot x := Nat.mul_le_mul hsum (hmin.trans hsum)
    _ = _ := by ring

lemma small_index {k N x : ℕ} (hk : 1 ≤ k) (hN : k^3 ≤ N)
    (hp : ¬x.Prime) (hsmall : aliquot x ^ 3 ≤ N) : k * x ≤ N := by
  by_cases hx : 1 < x
  · have hb := composite_bound hx hp
    by_cases hs : k ≤ aliquot x
    · calc
        k * x ≤ aliquot x * aliquot x ^ 2 := Nat.mul_le_mul hs hb
        _ = _ := by ring
        _ ≤ N := hsmall
    · have hs' : aliquot x ≤ k := by omega
      calc
        k * x ≤ k * k ^ 2 := Nat.mul_le_mul_left k (hb.trans (Nat.pow_le_pow_left hs' 2))
        _ = _ := by ring
        _ ≤ N := hN
  · have hk' : k ≤ k^3 := by nlinarith [Nat.mul_self_le_mul_self hk]
    exact (show k * x ≤ k by simpa using Nat.mul_le_mul_left k (show x ≤ 1 by omega)).trans (hk'.trans hN)

lemma sparse_window {m N : ℕ} (hm : 1 ≤ m) (hN : (4*m)^3 ≤ N) :
    2*m*((range N).filter (fun x => ¬x.Prime ∧ aliquot x ^ 3 ≤ N)).card ≤ N := by
  let k := 4*m
  have hk : 0 < k := by dsimp [k]; omega
  have hsub : ((range N).filter (fun x => ¬x.Prime ∧ aliquot x ^ 3 ≤ N)) ⊆
      range (N / k + 1) := by
    intro x hx
    obtain ⟨hxp, hxs⟩ := (mem_filter.1 hx).2
    simpa using (Nat.le_div_iff_mul_le hk).2 (by simpa [Nat.mul_comm] using small_index hk hN hxp hxs)
  have hc := card_le_card hsub
  rw [card_range] at hc
  have hdiv := Nat.div_mul_le_self N k
  have hkN : k ≤ N := by
    change k^3 ≤ N at hN
    have : k ≤ k^3 := by nlinarith [Nat.mul_self_le_mul_self (show 1 ≤ k by omega)]
    omega
  dsimp [k] at hc hdiv hkN ⊢
  nlinarith [Nat.mul_le_mul_left (2*m) hc]

theorem OMA.solution : OMA.R_Erdos955_erdos_955_R1_H2_R1.H1 := by
  intro m hm
  obtain ⟨N₁, h₁⟩ := eventually_mul_card_primesBelow_le (2*m) (by omega)
  refine ⟨max N₁ ((4*m)^3), fun N hN => ?_⟩
  specialize h₁ N (by omega)
  have h₂ := sparse_window hm (N := N) (by omega)
  let primes := (range N).filter Nat.Prime
  let small := (range N).filter (fun x => ¬x.Prime ∧ aliquot x ^ 3 ≤ N)
  let exc := (range N).filter (fun x => x.Prime ∨ aliquot x ^ 3 ≤ N)
  have hsub : exc ⊆ primes ∪ small := by
    intro x hx
    obtain ⟨hr, ha⟩ := mem_filter.1 hx
    by_cases hp : x.Prime
    · exact mem_union_left _ (mem_filter.2 ⟨hr,hp⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hr,hp,ha.resolve_left hp⟩)
  have hc := (card_le_card hsub).trans (card_union_le primes small)
  change 2*m*primes.card ≤ N at h₁
  change 2*m*small.card ≤ N at h₂
  change m*exc.card ≤ N
  nlinarith [Nat.mul_le_mul_left m hc]
