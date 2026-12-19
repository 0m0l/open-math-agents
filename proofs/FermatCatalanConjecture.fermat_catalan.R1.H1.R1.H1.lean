import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_R1_H1_R1
import Mathlib

/-!
# FermatCatalanConjecture.fermat_catalan.R1.H1.R1.H1

Clear denominators in `1/m + 1/n + 1/k < 1`, order the exponents (swapping `a` and `b`), and use the
height bound `c ≤ B`: then `a ≤ a ^ m ≤ c ^ k ≤ B ^ k` and likewise for `b`, so the solution set lies
in a finite box.
-/

namespace OMAfcH1

lemma toNat (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hr : (1 / m : ℝ) + 1 / n + 1 / k < 1) : n * k + m * k + m * n < m * n * k := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (1 / m : ℝ) + 1 / n + 1 / k = ((n : ℝ) * k + m * k + m * n) / (m * n * k) := by
    field_simp
  rw [e, div_lt_one (by positivity)] at hr
  exact_mod_cast hr

end OMAfcH1

theorem OMA.solution : OMA.R_FermatCatalanConjecture_fermat_catalan_R1_H1_R1.H1 := by
  intro h m n k hm hn hk hr
  have hB : ∃ B : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ^ m + b ^ n = c ^ k →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → c ≤ B := by
    rcases le_total m n with hmn | hnm
    · exact h m n k hm hmn hk (OMAfcH1.toNat m n k hm hn hk hr)
    · obtain ⟨B, hB⟩ := h n m k hn hnm hk (OMAfcH1.toNat n m k hn hm hk (by linarith))
      refine ⟨B, fun a b c ha hb hc he hp => hB b a c hb ha hc (by rw [add_comm]; exact he) ?_⟩
      rwa [Set.insert_comm]
  obtain ⟨B, hB⟩ := hB
  apply Set.Finite.subset ((Set.finite_Iic (B ^ k)).prod
    ((Set.finite_Iic (B ^ k)).prod (Set.finite_Iic B)))
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, he, hp⟩
  have hcB := hB a b c ha hb hc he hp
  have hck : c ^ k ≤ B ^ k := Nat.pow_le_pow_left hcB k
  have hak : a ≤ a ^ m := Nat.le_self_pow hm.ne' a
  have hbk : b ≤ b ^ n := Nat.le_self_pow hn.ne' b
  simp only [Set.mem_prod, Set.mem_Iic]
  refine ⟨by omega, by omega, hcB⟩
