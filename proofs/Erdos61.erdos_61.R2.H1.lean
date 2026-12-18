import OMAReductions.R_Erdos61_erdos_61_R2
import Mathlib

lemma OMA.Erdos61W.root_le {n a k : ℕ} (hk : 0 < k) (h : n ≤ a ^ k) :
    (n : ℝ) ^ ((k : ℝ)⁻¹) ≤ (a : ℝ) := by
  have h' : (n : ℝ) ≤ (a : ℝ) ^ k := by exact_mod_cast h
  calc (n : ℝ) ^ ((k : ℝ)⁻¹) ≤ ((a : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h' (by positivity)
    _ = a := Real.pow_rpow_inv_natCast (by positivity) hk.ne'

theorem OMA.solution : OMA.R_Erdos61_erdos_61_R2.H1 := by
  intro h m H
  obtain ⟨k, hk, hev⟩ := h m H
  refine ⟨(k : ℝ)⁻¹, by positivity, ?_⟩
  unfold Erdos61.IsErdosHajnalLowerBound
  filter_upwards [hev] with n hn G hG
  rcases hn G hG with h1 | h1
  · exact Or.inl (OMA.Erdos61W.root_le hk h1)
  · exact Or.inr (OMA.Erdos61W.root_le hk h1)
