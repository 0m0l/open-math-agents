import OMAStatements.S_arxiv_2410_18776
import Mathlib

namespace OMA.P_arxiv_2410_18776

open Set OMA.S_arxiv_2410_18776

lemma rescale {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} (hK : Convex ℝ K)
    {y y1 : E} (hy : y ∈ K) (hy1 : y1 ∈ K) {r1 r : ℝ} (h0 : 0 ≤ r1) (hle : r1 ≤ r)
    (hr : 0 < r) : ∃ y' ∈ K, r1 • (y1 - y) = r • (y' - y) := by
  refine ⟨y + (r1 / r) • (y1 - y), hK.add_smul_sub_mem hy hy1 ⟨div_nonneg h0 hr.le,
    (div_le_one hr).2 hle⟩, ?_⟩
  rw [add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ hr.ne']

lemma radial_prod {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (K : Set Y) (L : Set Z) (hK : Convex ℝ K) (hL : Convex ℝ L) (y : Y) (hy : y ∈ K)
    (z : Z) (hz : z ∈ L) :
    radial (K ×ˢ L) (y, z) = radial K y ×ˢ radial L z := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨y1, z1⟩, ⟨hy1, hz1⟩, r, hr, hv⟩
    simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk.injEq] at hv
    exact ⟨⟨y1, hy1, r, hr, hv.1⟩, ⟨z1, hz1, r, hr, hv.2⟩⟩
  · rintro ⟨⟨y1, hy1, r1, hr1, ha⟩, ⟨z1, hz1, r2, hr2, hb⟩⟩
    show ∃ p ∈ K ×ˢ L, ∃ r : ℝ, 0 ≤ r ∧ (a, b) = r • (p - (y, z))
    change a = r1 • (y1 - y) at ha
    change b = r2 • (z1 - z) at hb
    rcases eq_or_lt_of_le (hr1.trans (le_max_left r1 r2)) with h | h
    · have e1 : r1 = 0 := le_antisymm (by rw [h]; exact le_max_left r1 r2) hr1
      have e2 : r2 = 0 := le_antisymm (by rw [h]; exact le_max_right r1 r2) hr2
      refine ⟨(y, z), ⟨hy, hz⟩, 0, le_rfl, ?_⟩
      rw [ha, hb, e1, e2, zero_smul, zero_smul, zero_smul]
      rfl
    · obtain ⟨y', hy', e1⟩ := rescale hK hy hy1 hr1 (le_max_left r1 r2) h
      obtain ⟨z', hz', e2⟩ := rescale hL hz hz1 hr2 (le_max_right r1 r2) h
      refine ⟨(y', z'), ⟨hy', hz'⟩, max r1 r2, h.le, ?_⟩
      rw [ha, hb, e1, e2, Prod.mk_sub_mk, Prod.smul_mk]

theorem solution_main : type_of% @OMA.S_arxiv_2410_18776.main := by
  intro Y Z _ _ _ _ _ _ K L _ _ hK hL y hy z hz
  have hrad := radial_prod K L hK hL y hy z hz
  refine ⟨hrad, by rw [hrad, closure_prod_eq], fun μ => ?_⟩
  constructor
  · intro h
    refine ⟨fun y1 hy1 => ?_, fun z1 hz1 => ?_⟩
    · have := h (y1, z) ⟨hy1, hz⟩
      simpa using this
    · have := h (y, z1) ⟨hy, hz1⟩
      simpa using this
  · rintro ⟨h1, h2⟩ ⟨a, b⟩ ⟨ha, hb⟩
    have e : ((a, b) - (y, z) : Y × Z) =
        ContinuousLinearMap.inl ℝ Y Z (a - y) + ContinuousLinearMap.inr ℝ Y Z (b - z) := by
      simp
    rw [e, map_add]
    have := h1 a ha
    have := h2 b hb
    simp only [ContinuousLinearMap.comp_apply] at *
    linarith

end OMA.P_arxiv_2410_18776

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18776.main :=
  OMA.P_arxiv_2410_18776.solution_main
