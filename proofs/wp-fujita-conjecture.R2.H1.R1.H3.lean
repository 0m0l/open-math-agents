import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1

open OMA.S_wp_fujita_conjecture

namespace FujitaCurveJets

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
  {L : HolomorphicLineBundle 1 M} {g : M → M → M → ℂ}

private def combine (a b : ℂ) (s t : GlobalSection L g) : GlobalSection L g :=
  ⟨fun i z => a * s.val i z + b * t.val i z, by
    constructor
    · intro i
      exact (analyticOnNhd_const.mul (s.property.1 i)).add
        (analyticOnNhd_const.mul (t.property.1 i))
    · intro i j x hi hj
      dsimp only
      rw [s.property.2 i j x hi hj, t.property.2 i j x hi hj]
      ring⟩

private lemma unitJet_combine (a b : ℂ) (s t : GlobalSection L g) (x : M) :
    fderiv ℂ ((combine a b s t).val x) (L.chart x x) (fun _ => 1) =
      a * fderiv ℂ (s.val x) (L.chart x x) (fun _ => 1) +
      b * fderiv ℂ (t.val x) (L.chart x x) (fun _ => 1) := by
  let z := L.chart x x
  have hz : z ∈ (L.chart x).target := (L.chart x).map_source (L.mem_source x)
  have hs := ((s.property.1 x z hz).differentiableAt).hasFDerivAt
  have ht := ((t.property.1 x z hz).differentiableAt).hasFDerivAt
  have h := (hs.const_smul a).add (ht.const_smul b)
  change fderiv ℂ (a • s.val x + b • t.val x) z _ = _
  rw [h.fderiv]
  rfl

theorem criterion : OMA.R_wp_fujita_conjecture_R2_H1_R1.H3 := by
  intro M _ _ L g
  dsimp only
  let V (s : GlobalSection L g) (x : M) := s.val x (L.chart x x)
  let J (s : GlobalSection L g) (x : M) :=
    fderiv ℂ (s.val x) (L.chart x x) (fun _ => 1)
  have vg (a b : ℂ) (s t : GlobalSection L g) (x : M) :
      V (combine a b s t) x = a * V s x + b * V t x := rfl
  have jg (a b : ℂ) (s t : GlobalSection L g) (x : M) :
      J (combine a b s t) x = a * J s x + b * J t x := unitJet_combine a b s t x
  have span : SpannedBySections L g ↔ ∀ (x : M) (c : ℂ), ∃ s : GlobalSection L g, V s x = c := by
    constructor
    · intro h x c
      obtain ⟨s, hs⟩ := h x
      have hn : V s x ≠ 0 := hs
      exact ⟨combine (c / V s x) 0 s s, by rw [vg]; field_simp <;> ring⟩
    · intro h x
      obtain ⟨s, hs⟩ := h x 1
      exact ⟨s, hs.trans_ne one_ne_zero⟩
  refine ⟨span, ⟨?_, ?_⟩⟩
  · rintro ⟨hspan, hsep, htan⟩
    refine ⟨span.mp hspan, ?_, ?_⟩
    · intro x y hxy c d
      obtain ⟨s, hs₀, hs₁⟩ := hsep y x (Ne.symm hxy)
      obtain ⟨t, ht₀, ht₁⟩ := hsep x y hxy
      change V s y = 0 at hs₀
      change V s x ≠ 0 at hs₁
      change V t x = 0 at ht₀
      change V t y ≠ 0 at ht₁
      refine ⟨combine (c / V s x) (d / V t y) s t, ?_, ?_⟩
      · change V _ x = _
        rw [vg, ht₀]; field_simp <;> ring
      · change V _ y = _
        rw [vg, hs₀]; field_simp <;> ring
    · intro x c d
      obtain ⟨s, hs⟩ := span.mp hspan x c
      have hone : (fun _ : Fin 1 => (1 : ℂ)) ≠ 0 := by
        intro h
        exact one_ne_zero (congrFun h 0)
      obtain ⟨t, ht₀, ht₁⟩ := htan x _ hone
      change V t x = 0 at ht₀
      change J t x ≠ 0 at ht₁
      refine ⟨combine 1 ((d - J s x) / J t x) s t, ?_, ?_⟩
      · change V _ x = _
        rw [vg, ht₀, hs]; ring
      · change J _ x = _
        rw [jg]; field_simp; ring
  · rintro ⟨gen, pair, tangent⟩
    refine ⟨span.mpr gen, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨s, hx, hy⟩ := pair x y hxy 0 1
      exact ⟨s, hx, hy.trans_ne one_ne_zero⟩
    · intro x v hv
      obtain ⟨s, hs, hd⟩ := tangent x 0 1
      have hv' : v 0 ≠ 0 := by
        intro h
        apply hv
        funext i
        change v i = 0
        rwa [Subsingleton.elim i (0 : Fin 1)]
      have he : v = v 0 • (fun _ : Fin 1 => (1 : ℂ)) := by
        funext i
        simp [Subsingleton.elim i (0 : Fin 1)]
      refine ⟨s, hs, ?_⟩
      conv_lhs => arg 2; rw [he]
      rw [map_smul, hd]
      simpa using hv'

end FujitaCurveJets

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R2_H1_R1.H3 :=
  FujitaCurveJets.criterion
