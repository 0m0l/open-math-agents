import OMAStatements.S_oeis_a354950

-- Problem: oeis-a354950
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a354950.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a354950
open Filter
open scoped Topology

namespace A354950

private noncomputable def firstPrimes (n : ℕ) : Finset ℕ :=
  (Finset.range n).image (Nat.nth Nat.Prime)

lemma factors_subset {n q : ℕ} (hn : 1 ≤ n)
    (hq : gpf q = Nat.nth Nat.Prime (n - 1)) :
    q.primeFactors ⊆ firstPrimes n := by
  intro r hr
  have hrp : r.Prime := (Nat.mem_primeFactors.mp hr).1
  have hle : r ≤ gpf q := Finset.le_sup (f := id) hr
  rw [hq] at hle
  have hi : Nat.count Nat.Prime r ≤ n - 1 := (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).2 hle
  exact Finset.mem_image.mpr ⟨Nat.count Nat.Prime r, Finset.mem_range.mpr (by omega),
    Nat.nth_count hrp⟩

lemma count_le {n : ℕ} (hn : 1 ≤ n) : a n ≤ 2 ^ n := by
  classical
  let P := firstPrimes n
  have hP : P.card ≤ n := by
    simpa [P, firstPrimes] using
      (Finset.card_image_le (s := Finset.range n) (f := Nat.nth Nat.Prime))
  unfold a
  calc
    _ ≤ (↑P.powerset : Set (Finset ℕ)).ncard := by
      apply Set.ncard_le_ncard_of_injOn Nat.primeFactors
      · intro q hq
        exact Finset.mem_powerset.mpr (factors_subset hn hq.2.1)
      · intro q hq r hr heq
        calc
          q = ∏ p ∈ q.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hq.1).symm
          _ = ∏ p ∈ r.primeFactors, p := by rw [heq]
          _ = r := Nat.prod_primeFactors_of_squarefree hr.1
    _ = 2 ^ P.card := by rw [Set.ncard_coe_finset, Finset.card_powerset]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hP

lemma log_count_le {n : ℕ} (hn : 1 ≤ n) : Real.log (a n) ≤ n * Real.log 2 := by
  by_cases hz : a n = 0
  · simp only [hz, Nat.cast_zero, Real.log_zero]
    positivity
  have hpos : (0 : ℝ) < a n := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hle : (a n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast count_le hn
  simpa only [Real.log_pow] using Real.log_le_log hpos hle

lemma ratio_le {n : ℕ} (hn : 2 ≤ n) :
    Real.log (a n) / (n * Real.log n) ≤ Real.log 2 / Real.log n := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog := Real.log_pos hn'
  have hpos : (0 : ℝ) < n := by linarith
  calc
    _ ≤ (n * Real.log 2) / (n * Real.log n) :=
      div_le_div_of_nonneg_right (log_count_le (by omega)) (by positivity)
    _ = _ := by field_simp

end A354950

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a354950.main) := by
  rintro ⟨c, hc, hlow, _⟩
  have hlim : Tendsto (fun n : ℕ => Real.log 2 / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hnonpos : c ≤ 0 := le_of_tendsto_of_tendsto hc hlim
    (eventually_atTop.2 ⟨2, fun _ hn => A354950.ratio_le hn⟩)
  linarith
