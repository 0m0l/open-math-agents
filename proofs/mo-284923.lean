import OMAStatements.S_mo_284923

namespace OMA.S_mo_284923

variable {B I : ℤ → Type*}
  [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (I n)]
  [∀ n, Module ℚ (B n)] [∀ n, Module ℚ (I n)]

private theorem total_square (D : SplitDifferential B I) (n : ℤ) (x : B n × I n) :
    D.total (n + 1) (D.total n x) = 0 := by
  apply Prod.ext
  · exact D.quotient_sq n x.1
  · change D.twisting (n + 1) (D.quotient n x.1) +
      D.ideal (n + 1) (D.twisting n x.1 + D.ideal n x.2) = 0
    rw [map_add, ← add_assoc, D.twisting_sq, D.ideal_sq, zero_add]

private theorem pageCycle_zero (D : SplitDifferential B I) (m r p n : ℤ) :
    PageCycle D m r p n 0 := by
  simp [PageCycle, InFiltration, SplitDifferential.total]

private theorem vanishes_of_correction (D : SplitDifferential B I) {m r : ℤ}
    (hm : 2 ≤ m) (hr : 2 ≤ r) (hc : r = m → CorrectionCriterion D) :
    PageDifferentialVanishes D m r := by
  intro p n x hx
  by_cases hout : m < p + r
  · have hzero : D.total n x = 0 := Prod.ext (hx.2.1 (by omega)) (hx.2.2 hout)
    exact ⟨0, 0, pageCycle_zero D m _ _ _, pageCycle_zero D m _ _ _,
      by
        rw [hzero, zero_add]
        apply Prod.ext <;> simp [SplitDifferential.total]⟩
  by_cases hp : p = 0
  · subst p
    have hb : D.quotient n x.1 = 0 := hx.2.1 (by omega)
    by_cases he : r = m
    · obtain ⟨i, hi⟩ := hc he n x.1 hb
      refine ⟨0, (0, i + x.2), pageCycle_zero D m _ _ _, ?_, ?_⟩
      · exact ⟨⟨fun _ => rfl, fun _ => by omega⟩,
          ⟨fun _ => map_zero _, fun _ => by omega⟩⟩
      · simp [SplitDifferential.total, hb, map_add, hi]
    · refine ⟨D.total n x, 0, ⟨?_, ?_⟩, pageCycle_zero D m _ _ _, ?_⟩
      · exact ⟨fun _ => hb, fun _ => by omega⟩
      · simp [total_square, InFiltration]
      · simp [SplitDifferential.total]
  · have hstep : InFiltration m (p + 1) x :=
      ⟨fun hp' => hx.1.1 (by omega), fun hm' => hx.1.2 (by omega)⟩
    refine ⟨0, x, pageCycle_zero D m _ _ _, ⟨hstep, ?_⟩, by simp⟩
    simpa only [show p + 1 + (r - 1) = p + r by omega] using hx.2

private theorem correction_of_vanishes (D : SplitDifferential B I) {m : ℤ} (hm : 2 ≤ m)
    (h : PageDifferentialVanishes D m m) : CorrectionCriterion D := by
  intro n b hb
  have hx : PageCycle D m m 0 n (b, 0) := by
    simp [PageCycle, InFiltration, SplitDifferential.total, hb]
  obtain ⟨u, v, hu, hv, huv⟩ := h 0 n (b, 0) hx
  have hu0 : u = 0 := Prod.ext (hu.1.1 (by omega)) (hu.1.2 (by omega))
  have hv0 : v.1 = 0 := hv.1.1 (by omega)
  refine ⟨v.2, ?_⟩
  have hs := congrArg Prod.snd huv
  simpa [SplitDifferential.total, hu0, hv0] using hs.symm

end OMA.S_mo_284923

theorem OMA.solution : type_of% @OMA.S_mo_284923.main := by
  intro B I _ _ _ _ D m hm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    exact OMA.S_mo_284923.correction_of_vanishes D hm (h m hm)
  · intro h r hr
    exact OMA.S_mo_284923.vanishes_of_correction D hm hr (fun _ => h)
  · intro r hr
    exact OMA.S_mo_284923.vanishes_of_correction D hm (by omega) (by omega)
