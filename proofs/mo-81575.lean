import OMAStatements.S_mo_81575
import Mathlib

/-!
The function `F ∘ γ` is continuous on `[0, 1]`, because `γ` maps this interval into the union of
the open disc and the point `P`, where `F` is continuous. On the open interval its derivative is
`f (γ t) * v t` by the chain rule. The fundamental theorem of calculus gives that the integral is
`F (γ 1) - F (γ 0) = F P - F P = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_81575.main := by
  intro f F γ v P _ hF hFc _ hγ h0 h1 hball hv hint
  have hmaps : Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1 ∪ {P}) := by
    intro t ht
    obtain rfl | h := eq_or_lt_of_le ht.1
    · exact Or.inr (Set.mem_singleton_iff.mpr h0)
    · obtain rfl | h' := eq_or_lt_of_le ht.2
      · exact Or.inr (Set.mem_singleton_iff.mpr h1)
      · exact Or.inl (hball t ⟨h, h'⟩)
  have hcont : ContinuousOn (F ∘ γ) (Set.Icc 0 1) := hFc.comp hγ hmaps
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (F ∘ γ) (f (γ t) * v t) t :=
    fun t ht => (hF (γ t) (hball t ht)).comp t (hv t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  show F (γ 1) - F (γ 0) = 0
  rw [h0, h1, sub_self]
