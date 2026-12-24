import OMAReductions.R_oeis_a063790_R1

-- Credit: @pRizz

/-!
# Twin primes and the floor-square-root index

Above the initial cases a twin pair cannot straddle a square. Thus the
square-window assertion is equivalent to unbounded twin starts and the
absence of a skipped floor-square-root index between successive starts.
-/

namespace OMA.R_oeis_a063790_R1_H2_R1

open Finset

/-- A numeric gap bound gives an exact finite verification of a square window. -/
theorem window_of_gap {n a b G : ℕ} (ha : a ≤ n ^ 2) (hb : n ^ 2 < b)
    (hgap : b - a ≤ G) (hwidth : G + 2 ≤ 2 * n) (hp : b.Prime) (hq : (b + 2).Prime) :
    ∃ p : ℕ, n ^ 2 < p ∧ p + 2 < (n + 1) ^ 2 ∧ p.Prime ∧ (p + 2).Prime := by
  have ht : b + 2 ≤ n ^ 2 + 2 * n := by omega
  refine ⟨b, hb, ht.trans_lt ?_, hp, hq⟩
  nlinarith

/-- A twin pair whose first prime is inside a square window stays inside it. -/
theorem no_straddle {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hq : (p + 2).Prime)
    (hupper : p < (n + 1) ^ 2) : p + 2 < (n + 1) ^ 2 := by
  by_contra! h
  rcases (show p + 2 = (n + 1) ^ 2 ∨ p + 1 = (n + 1) ^ 2 by omega) with he | he
  · have hn₁ : n + 1 ≠ 1 := by omega
    exact (Nat.not_prime_mul hn₁ hn₁) (by simpa only [he, pow_two] using hq)
  · have he' : p = n * (n + 2) := by nlinarith
    exact (Nat.not_prime_mul (by omega : n ≠ 1) (by omega : n + 2 ≠ 1)) (he' ▸ hp)

/-- A quantitative gap bound is sufficient for the no-skipping condition. -/
theorem sqrt_step_of_gap {a b : ℕ} (hab : a ≤ b) (hgap : b - a ≤ 2 * Nat.sqrt a) :
    Nat.sqrt b ≤ Nat.sqrt a + 1 := by
  let r := Nat.sqrt a
  have ha : a < (r + 1) ^ 2 := Nat.sqrt_lt'.mp (by simp [r])
  have hb : b ≤ a + 2 * r := by
    change b - a ≤ 2 * r at hgap
    omega
  apply Nat.lt_succ_iff.mp
  apply Nat.sqrt_lt'.mpr
  have hhi : b < (r + 1) ^ 2 + 2 * r := hb.trans_lt (Nat.add_lt_add_right ha _)
  exact hhi.trans_le (by nlinarith : (r + 1) ^ 2 + 2 * r ≤ (r + 1 + 1) ^ 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem baseline : (400000649 : ℕ).Prime ∧ (400000651 : ℕ).Prime := by
  constructor <;> norm_num

/-- Infinitely many twin pairs, stated as unboundedness of their starts. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime

/-- Successive starts do not skip a square-window index. -/
def H2 : Prop :=
  ∀ a b : ℕ, 400000000 < a → a < b → a.Prime → (a + 2).Prime → b.Prime → (b + 2).Prime →
    (∀ c : ℕ, a < c → c < b → ¬ (c.Prime ∧ (c + 2).Prime)) →
    Nat.sqrt b ≤ Nat.sqrt a + 1

theorem main : H1 → H2 → OMA.R_oeis_a063790_R1.H2 := by
  classical
  intro infinite next n hn
  let S := (range (n ^ 2 + 1)).filter fun p => p.Prime ∧ (p + 2).Prime
  have hbase : 400000649 ∈ S := by
    have hn₁ : 20001 ≤ n := by omega
    have hsq : 400000649 ≤ n ^ 2 :=
      (by decide : 400000649 ≤ 20001 ^ 2).trans (Nat.pow_le_pow_left hn₁ 2)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hsq), baseline.1, baseline.2⟩
  have hne : S.Nonempty := ⟨400000649, hbase⟩
  let a := S.max' hne
  have ha_mem : a ∈ S := max'_mem S hne
  obtain ⟨har, hap, haq⟩ := mem_filter.mp ha_mem
  have ha_le : a ≤ n ^ 2 := Nat.lt_succ_iff.mp (mem_range.mp har)
  have ha_big : 400000000 < a := (by decide : 400000000 < 400000649).trans_le (le_max' S _ hbase)
  have ha_lt : a < n ^ 2 := by
    refine lt_of_le_of_ne ha_le fun he => ?_
    exact (Nat.not_prime_mul (by omega : n ≠ 1) (by omega : n ≠ 1))
      (by simpa [he, pow_two] using hap)
  let b := Nat.find (infinite a)
  obtain ⟨hab, hbp, hbq⟩ := Nat.find_spec (infinite a)
  have hnb : n ^ 2 < b := by
    by_contra! hble
    have hbm : b ∈ S := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hble), hbp, hbq⟩
    exact (not_le_of_gt hab) (le_max' S b hbm)
  have hnxt (c : ℕ) (hac : a < c) (hcb : c < b) (hc : c.Prime ∧ (c + 2).Prime) : False :=
    (not_le_of_gt hcb) (Nat.find_min' (infinite a) ⟨hac, hc⟩)
  have haroot : Nat.sqrt a < n := Nat.sqrt_lt'.mpr ha_lt
  have hbr : Nat.sqrt b ≤ n := (next a b ha_big hab hap haq hbp hbq hnxt).trans
    (Nat.succ_le_of_lt haroot)
  have hupper : b < (n + 1) ^ 2 := Nat.sqrt_lt'.mp (Nat.lt_succ_of_le hbr)
  exact ⟨b, hnb, no_straddle (by omega) hbp hbq hupper, hbp, hbq⟩

/-- Conversely, the square-window result gives both unboundedness and no skipped index. -/
theorem converse (h : OMA.R_oeis_a063790_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro B
    let n := B + 20001
    obtain ⟨p, hlo, _, hp, hq⟩ := h n (by omega)
    have hge : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
    exact ⟨p, (show B ≤ n by omega).trans_lt (hge.trans_lt hlo), hp, hq⟩
  · intro a b ha _ _ _ _ _ no_middle
    let r := Nat.sqrt a
    have hr : 20000 ≤ r := Nat.le_sqrt'.mpr (by norm_num; omega)
    obtain ⟨p, hlo, hhi, hp, hq⟩ := h (r + 1) (by omega)
    have hap : a < p := (Nat.sqrt_lt'.mp (show Nat.sqrt a < r + 1 by omega)).trans hlo
    have hbp : b ≤ p := by
      by_contra! hb
      exact no_middle p hap hb ⟨hp, hq⟩
    apply Nat.lt_succ_iff.mp
    apply Nat.sqrt_lt'.mpr
    exact hbp.trans_lt (lt_of_le_of_lt (Nat.le_add_right p 2) hhi)

end OMA.R_oeis_a063790_R1_H2_R1
