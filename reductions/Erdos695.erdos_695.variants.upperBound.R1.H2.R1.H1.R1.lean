import OMAReductions.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1

namespace OMA.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1_H1_R1

open Real

open Filter
open scoped Classical

def H1 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    let K : ℕ := ⌊(1 + log (p : ℝ)) ^ 6⌋₊
    let P (n : ℕ) := ∀ d : ℕ, d.Prime → d ∣ n → n < d ^ 3
    (K : ℝ) < (((Finset.Icc 1 K).filter (fun k => P (k * p + 1))).card : ℝ) * (1 + log (p : ℝ))

def H2 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    let K : ℕ := ⌊(1 + log (p : ℝ)) ^ 6⌋₊
    let P (n : ℕ) := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ n = a * b ∧ n < a ^ 3
    (((Finset.Icc 1 K).filter (fun k => P (k * p + 1))).card : ℝ) * (1 + log (p : ℝ)) ≤ (K : ℝ)

def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (∀ d : ℕ, d.Prime → d ∣ n → n < d ^ 3) → ¬ n.Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ n = a * b ∧ n < a ^ 3

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1.H1 := by
  classical
  let rough (n : ℕ) := ∀ d : ℕ, d.Prime → d ∣ n → n < d ^ 3
  let balanced (n : ℕ) := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ n = a * b ∧ n < a ^ 3
  let lengthAP (p : ℕ) : ℕ := ⌊(1 + log (p : ℝ)) ^ 6⌋₊
  let count (P : ℕ → Prop) (p K : ℕ) :=
    ((Finset.Icc 1 K).filter (fun k => P (k * p + 1))).card
  intro hlow hupp hfac
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Filter.Eventually.and hlow hupp)
  let good (C : ℝ) (p : ℕ) := ∃ r : ℕ, r.Prime ∧ p < r ∧ r % p = 1 ∧
    log (r : ℝ) ≤ log (p : ℝ) + C * log (1 + log (p : ℝ))
  have mono (p : ℕ) (hp : p.Prime) (C D : ℝ) (h : C ≤ D) (g : good C p) :
      good D p := by
    obtain ⟨r, hr, hpr, hm, hl⟩ := g
    exact ⟨r, hr, hpr, hm, hl.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right h (log_nonneg (by linarith [hp.log_pos]))) _)⟩
  have small (m : ℕ) : ∃ C : ℝ, 8 ≤ C ∧ ∀ p : ℕ, p < m → p.Prime → good C p := by
    induction m with
    | zero => exact ⟨8, le_rfl, by simp⟩
    | succ m ih =>
      obtain ⟨C, hc, hg⟩ := ih
      by_cases hm : m.Prime
      · obtain ⟨r, hr, hmr, he⟩ := Nat.exists_prime_gt_modEq_one m hm.ne_zero
        let D := (log (r : ℝ) - log (m : ℝ)) / log (1 + log (m : ℝ))
        refine ⟨max C D, hc.trans (le_max_left _ _), fun p h hp => ?_⟩
        rcases Nat.lt_succ_iff.mp h |>.eq_or_lt with rfl | hlt
        · apply mono p hp D _ (le_max_right _ _)
          refine ⟨r, hr, hmr, Eq.trans (show r % p = 1 % p from he) (Nat.mod_eq_of_lt hp.one_lt), ?_⟩
          dsimp [D]
          rw [div_mul_cancel₀ _ (log_pos (by linarith [hp.log_pos]) :
            0 < log (1 + log (p : ℝ))).ne']
          linarith
        · exact mono p hp C _ (le_max_left _ _) (hg p hlt hp)
      · exact ⟨C, hc, fun p h hp => hg p (by
          have : p ≠ m := by rintro rfl; contradiction
          omega) hp⟩
  obtain ⟨C, hc, hg⟩ := small N
  refine ⟨C, by linarith, fun p hp => ?_⟩
  by_cases h : p < N
  · exact hg p h hp
  apply mono p hp 8 C hc
  obtain ⟨hl, hu⟩ := hN p (le_of_not_gt h)
  have hp2 := hp.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hlog := hp.log_pos
  have hex : ∃ k ∈ Finset.Icc 1 (lengthAP p), (k * p + 1).Prime := by
    by_contra! hn
    have hcount : count rough p (lengthAP p) ≤ count balanced p (lengthAP p) := by
      apply Finset.card_le_card
      intro k hk
      obtain ⟨hk, hr⟩ := Finset.mem_filter.mp hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      exact Finset.mem_filter.mpr ⟨hk, hfac _ (by nlinarith) hr (hn k hk)⟩
    exact (not_le_of_gt (hl hp)) ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hcount) (by linarith : 0 ≤ 1 + log (p : ℝ))).trans (hu hp))
  obtain ⟨k, hk, hr⟩ := hex
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  refine ⟨k * p + 1, hr, by nlinarith, ?_, ?_⟩
  · simp [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt]
  have hkR : (k : ℝ) ≤ (1 + log (p : ℝ)) ^ 6 :=
    (Nat.cast_le.mpr hk2).trans (Nat.floor_le (by positivity))
  have hx : 2 ≤ (1 + log (p : ℝ)) ^ 2 := by
    have hlp := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < p)
    have hi : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    nlinarith
  have hb : ((k * p + 1 : ℕ) : ℝ) ≤ (p : ℝ) * (1 + log (p : ℝ)) ^ 8 := by
    push_cast
    rw [show (8 : ℕ) = 6 + 2 by decide, pow_add]
    have hkpos : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have ht := mul_le_mul hkR hx (by norm_num) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ p)]
  apply (log_le_log (by positivity) hb).trans
  rw [log_mul (by positivity) (by positivity), log_pow]
  norm_num
end OMA.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1_H1_R1
