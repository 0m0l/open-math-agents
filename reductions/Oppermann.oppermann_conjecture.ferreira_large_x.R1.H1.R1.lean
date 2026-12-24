import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Short-interval von Mangoldt decomposition for the sub-square-root prime gap bound
Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.

1. H1 isolates the short-interval Chebyshev lower bound on a sub-square-root window
   (x, x + floor(x^(1/2 - c))].
2. H2 bounds the number of proper prime powers in every square-root window (x, x + x.sqrt]
   by Nat.log 2 (x + x.sqrt).
3. H3 bounds the non-prime von Mangoldt sum on any window (x, x + h] by the proper-prime-power
   count times Real.log (x + h).
4. H4 transfers prime occupancy of (p_n, p_n + floor(p_n^(1/2 - c))] to the strict consecutive
   prime gap bound p_{n+1} - p_n < p_n^(1/2 - c/2) while certifying floor(p_n^(1/2 - c)) <= p_n.sqrt.
-/

namespace OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1

/-- Analytic short-interval von Mangoldt lower bound on a sub-square-root window. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 / (2 : ℝ) ∧ ∀ᶠ x : ℕ in Filter.atTop,
    (Nat.log 2 (x + x.sqrt) : ℝ) * Real.log ((x + x.sqrt : ℕ) : ℝ) <
      ∑ m ∈ Finset.Ioc x (x + ⌊(x : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊),
        ArithmeticFunction.vonMangoldt m

/-- Proper-prime-power count bound on every square-root interval. -/
def H2 : Prop :=
  ∀ x : ℕ,
    ((Finset.Ioc x (x + x.sqrt)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime)).card ≤
      Nat.log 2 (x + x.sqrt)

/-- Non-prime von Mangoldt defect bound on arbitrary finite intervals. -/
def H3 : Prop :=
  ∀ x h : ℕ,
    (∑ m ∈ (Finset.Ioc x (x + h)).filter (fun m : ℕ => ¬ m.Prime),
      ArithmeticFunction.vonMangoldt m) ≤
      (((Finset.Ioc x (x + h)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime)).card : ℝ) *
        Real.log ((x + h : ℕ) : ℝ)

/-- Sub-square-root window bound and consecutive prime gap transfer with half-shift slack. -/
def H4 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / (2 : ℝ) → ∀ n : ℕ, 1 ≤ n →
    ⌊(n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊ ≤ (n.nth Nat.Prime).sqrt ∧
    ((∃ q ∈ Finset.Ioc (n.nth Nat.Prime)
        (n.nth Nat.Prime + ⌊(n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊), q.Prime) →
      ((n + 1).nth Nat.Prime : ℝ) - (n.nth Nat.Prime : ℝ) <
        (n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c / 2))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1.H1 := by
  rintro ⟨c, hc0, hc1, h1⟩ h2 h3 h4
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h1
  unfold OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1.H1
  refine ⟨c / 2, by linarith, Filter.eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩⟩
  have hn1 : 1 ≤ n := by omega
  have hnp : n ≤ n.nth Nat.Prime :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).le_apply
  have hpN : N ≤ n.nth Nat.Prime := by omega
  obtain ⟨hh, hbridge⟩ := h4 c hc0 hc1 n hn1
  apply hbridge
  set p : ℕ := n.nth Nat.Prime
  set h : ℕ := ⌊(p : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊
  by_contra! hno
  have hfilt : (Finset.Ioc p (p + h)).filter (fun m : ℕ => ¬ m.Prime) = Finset.Ioc p (p + h) :=
    Finset.filter_eq_self.2 (fun m hm => hno m hm)
  have hdefect : (∑ m ∈ Finset.Ioc p (p + h), ArithmeticFunction.vonMangoldt m) ≤
      (((Finset.Ioc p (p + h)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime)).card : ℝ) *
        Real.log ((p + h : ℕ) : ℝ) := by
    have h3' := h3 p h
    rwa [hfilt] at h3'
  have hsub_filt :
      (Finset.Ioc p (p + h)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime) ⊆
        (Finset.Ioc p (p + p.sqrt)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime) := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.Ioc_subset_Ioc_right (Nat.add_le_add_left hh p) hm.1, hm.2⟩
  have hcard_nat :
      ((Finset.Ioc p (p + h)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime)).card ≤
        Nat.log 2 (p + p.sqrt) :=
    (Finset.card_le_card hsub_filt).trans (h2 p)
  have hp1 : 1 ≤ p := (Nat.prime_nth_prime n).one_lt.le
  have hph_pos : (0 : ℝ) < ((p + h : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < p + h by omega)
  have hlog_nonneg : (0 : ℝ) ≤ Real.log ((p + h : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ p + h by omega))
  have hlog_le : Real.log ((p + h : ℕ) : ℝ) ≤ Real.log ((p + p.sqrt : ℕ) : ℝ) :=
    Real.log_le_log hph_pos (by exact_mod_cast Nat.add_le_add_left hh p)
  have hprod :
      (((Finset.Ioc p (p + h)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime)).card : ℝ) *
        Real.log ((p + h : ℕ) : ℝ) ≤
      (Nat.log 2 (p + p.sqrt) : ℝ) * Real.log ((p + p.sqrt : ℕ) : ℝ) :=
    mul_le_mul (by exact_mod_cast hcard_nat) hlog_le hlog_nonneg (by positivity)
  have hmass : (Nat.log 2 (p + p.sqrt) : ℝ) * Real.log ((p + p.sqrt : ℕ) : ℝ) <
      ∑ m ∈ Finset.Ioc p (p + h), ArithmeticFunction.vonMangoldt m :=
    hN p hpN
  linarith

end OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1
