import FormalConjectures.ErdosProblems.«683»
import Mathlib.Data.Nat.Choose.Dvd

-- Credit: @bigdegenenergy
namespace OMA.R_Erdos683_erdos_683_variant_exp_sqrt_R2

open Erdos683 (P)

/-- The bound for prime upper indices. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ n k : ℕ, n.Prime → 0 < k ∧ k ≤ n / 2 →
    (P n k : ℝ) > min (↑(n - k + 1) : ℝ) (Real.exp (c * Real.sqrt k))

/-- The remaining bound for composite upper indices. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ n k : ℕ, 1 < n → ¬ n.Prime → 0 < k ∧ k ≤ n / 2 →
    (P n k : ℝ) > min (↑(n - k + 1) : ℝ) (Real.exp (c * Real.sqrt k))

lemma prime_case : H1 := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / 2, by positivity, ?_⟩
  intro n k hn hk
  have hn2 := hn.two_le
  have hkn : k < n := by omega
  have hdiv : n ∣ n.choose k := hn.dvd_choose_self (Nat.ne_of_gt hk.1) hkn
  have hmem : n ∈ (n.choose k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hn, hdiv, (Nat.choose_pos hkn.le).ne'⟩
  have hle : n ≤ P n k := by
    unfold P
    exact Finset.le_sup (f := id) hmem
  have hleR : (n : ℝ) ≤ (P n k : ℝ) := by exact_mod_cast hle
  by_cases hk1 : k = 1
  · subst k
    have htwo : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hexp : Real.exp (Real.log 2 / 2) < (2 : ℝ) := by
      calc
        Real.exp (Real.log 2 / 2) < Real.exp (Real.log 2) :=
          Real.exp_lt_exp.mpr (by linarith)
        _ = 2 := Real.exp_log (by norm_num)
    have hsmall : min (↑(n - 1 + 1) : ℝ) (Real.exp (Real.log 2 / 2)) < (P n 1 : ℝ) :=
      (min_le_right _ _).trans_lt (hexp.trans_le (htwo.trans hleR))
    simpa using hsmall
  · have hlt : n - k + 1 < n := by omega
    have hltR : (↑(n - k + 1) : ℝ) < (n : ℝ) := by exact_mod_cast hlt
    exact (min_le_left _ _).trans_lt (hltR.trans_le hleR)

-- Decreasing the constant only decreases the right-hand side.
private lemma bound_mono {a b : ℝ} (hab : a ≤ b) (n k : ℕ)
    (h : (P n k : ℝ) > min (↑(n - k + 1) : ℝ) (Real.exp (b * Real.sqrt k))) :
    (P n k : ℝ) > min (↑(n - k + 1) : ℝ) (Real.exp (a * Real.sqrt k)) := by
  have hexp : Real.exp (a * Real.sqrt k) ≤ Real.exp (b * Real.sqrt k) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))
  exact (min_le_min le_rfl hexp).trans_lt h

theorem main : H1 → H2 → type_of% @Erdos683.erdos_683.variant.exp_sqrt := by
  rintro ⟨a, ha, hp⟩ ⟨b, hb, hc⟩
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro n k hk
  by_cases hn : n.Prime
  · exact bound_mono (min_le_left a b) n k (hp n k hn hk)
  · have hn2 : 1 < n := by omega
    exact bound_mono (min_le_right a b) n k (hc n k hn2 hn hk)

end OMA.R_Erdos683_erdos_683_variant_exp_sqrt_R2
