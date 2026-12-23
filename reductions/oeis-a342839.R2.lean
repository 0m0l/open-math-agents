import OMAStatements.S_oeis_a342839

/-!
# A logarithmic-integral criterion for A342839

The lower bound used in R1.H1 fails on 88784 through 88788
(see review 142399). Here only arguments at least 12000000 occur.
The drop in the logarithmic integral between successive intervals of
length k is at least k / (5 log²(5k)). The four endpoint errors cost at
most 16 k / (100 log²(5k)).

H1 is an explicit prime-counting estimate still to be formalized.
H2 is exactly R1.H3, already proved by @Jakeybakeypants. The elementary
conversion from the finite count to the target is adapted from R1 by @oh-meh.
-/

namespace OMA.R_oeis_a342839_R2
open scoped Nat.Prime
open MeasureTheory

/-- Absolute prime-counting error relative to the integral starting at 2. -/
def H1 : Prop :=
  ∀ n : ℕ, 12000000 ≤ n →
    |(π n : ℝ) - ∫ t in (2:ℝ)..(n:ℝ), 1 / Real.log t| ≤
      (n:ℝ) / (100 * Real.log (2 * (n:ℝ)) ^ 2)

/-- The existing finite certificate, unchanged. -/
def H2 : Prop :=
  (2 * π (4 * 11895) < π (3 * 11895) + π (5 * 11895)) ∧
  (∀ k : ℕ, 11895 < k → k < 4000000 → ¬ (2 * π (4 * k) < π (3 * k) + π (5 * k))) ∧
  Nat.count (fun k : ℕ => 2 * π (4 * k) < π (3 * k) + π (5 * k)) 4000000 = 876

section
open Real

lemma gap {k x : ℝ} (hk : 1 ≤ k) (hx : x ∈ Set.Icc (3*k) (4*k)) :
    1 / (5 * log (5*k)^2) ≤ 1/log x - 1/log (x+k) := by
  obtain ⟨h1,h2⟩ := hx
  have xp : 0 < x := by linarith
  have yp : 0 < x+k := by linarith
  have a := log_pos (show 1 < x by linarith)
  have b := log_pos (show 1 < x+k by linarith)
  have c := log_pos (show 1 < 5*k by linarith)
  have z := log_le_sub_one_of_pos (div_pos xp yp)
  rw [log_div xp.ne' yp.ne'] at z
  have bound : x/(x+k) ≤ 4/5 := (div_le_iff₀ yp).mpr (by linarith)
  have sep : 1 ≤ 5*(log (x+k)-log x) := by linarith
  have prod : log x * log (x+k) ≤ log (5*k)^2 := by
    rw [sq]
    exact mul_le_mul (log_le_log xp (by linarith)) (log_le_log yp (by linarith)) b.le c.le
  rw [div_sub_div _ _ a.ne' b.ne',one_mul,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [prod,mul_le_mul_of_nonneg_right sep (sq_nonneg (log (5*k)))]

lemma intOk {a b c : ℝ} (le : a ≤ b) (ha : 1 < a+c) :
    IntervalIntegrable (fun t => 1/log (t+c)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le le]
  have ok (t : ℝ) (ht : t ∈ Set.Icc a b) : 1 < t+c := by linarith [ht.1]
  exact continuousOn_const.div (ContinuousOn.log (by fun_prop)
    (fun t ht => by linarith [ok t ht])) (fun t ht => (log_pos (ok t ht)).ne')

lemma area {k : ℝ} (hk : 1 ≤ k) :
    k / (5*log (5*k)^2) ≤
      2*(∫ t in (2:ℝ)..4*k, 1/log t) - (∫ t in (2:ℝ)..3*k, 1/log t) -
      (∫ t in (2:ℝ)..5*k, 1/log t) := by
  have it (a b : ℝ) (ha : 1 < a) (ab : a ≤ b) :
      IntervalIntegrable (fun t => 1/log t) volume a b := by
    simpa using intOk (c:=0) ab (by linarith)
  have a := it 2 (3*k) (by norm_num) (by linarith)
  have b := it (3*k) (4*k) (by linarith) (by linarith)
  have c := it (4*k) (5*k) (by linarith) (by linarith)
  have d := intOk (a:=3*k) (b:=4*k) (c:=k) (by linarith) (by linarith)
  have e := intervalIntegral.integral_mono_on (by linarith : 3*k ≤ 4*k)
    intervalIntegrable_const (b.sub d) (fun x hx => gap hk hx)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at e
  rw [intervalIntegral.integral_sub b d,
    intervalIntegral.integral_comp_add_right (fun t => 1/log t) k,
    show 3*k+k=4*k by ring,show 4*k+k=5*k by ring] at e
  have eq1 := intervalIntegral.integral_add_adjacent_intervals a b
  have eq2 := intervalIntegral.integral_add_adjacent_intervals (it 2 (4*k) (by norm_num) (by linarith)) c
  rw [show 4*k-3*k=k by ring,mul_one_div] at e
  linarith only [e,eq1,eq2]

lemma errorAt (h : H1) {n k : ℕ} (hk : 4000000 ≤ k) (hn : 3*k ≤ n) :
    |(Nat.primeCounting n : ℝ) - ∫ t in (2:ℝ)..(n:ℝ), 1/log t| ≤
      (n:ℝ) / (100 * log (5 * (k:ℝ)) ^ 2) := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hnr : 3*(k:ℝ) ≤ n := by exact_mod_cast hn
  have a := log_pos (show 1 < 5*(k:ℝ) by linarith)
  have b := log_le_log (by linarith : 0 < 5*(k:ℝ)) (by linarith : 5*(k:ℝ) ≤ 2*n)
  exact (h n (by omega)).trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le b 2) (by norm_num)))

theorem tail (h : H1) {k : ℕ} (hk : 4000000 ≤ k) :
    Nat.primeCounting (3*k) + Nat.primeCounting (5*k) < 2*Nat.primeCounting (4*k) := by
  have p : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have a := (abs_le.mp (errorAt (n:=3*k) h hk (by omega))).2
  have b := (abs_le.mp (errorAt (n:=4*k) h hk (by omega))).1
  have c := (abs_le.mp (errorAt (n:=5*k) h hk (by omega))).2
  push_cast at a b c
  have t := area p
  have gap' : 3*(k:ℝ)/(100*log (5*k)^2) + 2*(4*(k:ℝ)/(100*log (5*k)^2)) +
      5*(k:ℝ)/(100*log (5*k)^2) < (k:ℝ)/(5*log (5*k)^2) := by
    have z := log_pos (show 1 < 5*(k:ℝ) by linarith)
    have z' : 0 < log ((k:ℝ)*5) := by rwa [mul_comm]
    field_simp
    norm_num
  have claim : (Nat.primeCounting (3*k):ℝ) + Nat.primeCounting (5*k) <
      2*(Nat.primeCounting (4*k):ℝ) := by linarith only [a,b,c,t,gap']
  exact_mod_cast claim
end

private theorem reversal_iff_difference (a k : ℕ) :
    (2 * π ((a + 1) * k) < π (a * k) + π ((a + 2) * k)) ↔
      Nat.primeCounting ((a + 1) * k) - Nat.primeCounting (a * k) <
      Nat.primeCounting ((a + 2) * k) - Nat.primeCounting ((a + 1) * k) := by
  have hLeft := Nat.monotone_primeCounting (Nat.mul_le_mul_right k (show a ≤ a + 1 by omega))
  have hRight := Nat.monotone_primeCounting (Nat.mul_le_mul_right k (show a + 1 ≤ a + 2 by omega))
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342839.main := by
  intro hL hFinite
  have membership (k : ℕ) : k ∈ OMA.S_oeis_a342839.terms ↔ (2 * π (4 * k) < π (3 * k) + π (5 * k)) := by
    change (0 < k ∧ π (4 * k) - π (3 * k) < π (5 * k) - π (4 * k)) ↔ _
    rw [← reversal_iff_difference 3 k]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    by_contra! hz
    have hz' : k = 0 := by omega
    simp [hz'] at h
  obtain ⟨witness, small, count⟩ := hFinite
  have limit (k : ℕ) (hk : 4000000 ≤ k) : ¬ (2 * π (4 * k) < π (3 * k) + π (5 * k)) :=
    not_lt_of_gt (tail hL hk)
  constructor
  · refine ⟨(membership 11895).2 witness, ?_⟩
    intro k hk
    have reverse := (membership k).1 hk
    change k ≤ 11895
    by_contra! h
    by_cases hCutoff : k < 4000000
    · exact small k h hCutoff reverse
    · exact limit k (by omega) reverse
  · let below := (Finset.range 4000000).filter (fun k : ℕ => 2 * π (4 * k) < π (3 * k) + π (5 * k))
    have hset : OMA.S_oeis_a342839.terms = (below : Set ℕ) := by
      ext k
      simp only [membership, below, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hk => ⟨by_contra fun hn => limit k (by omega) hk, hk⟩, And.right⟩
    rw [hset, Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
    exact count

end OMA.R_oeis_a342839_R2
