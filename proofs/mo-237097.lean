import OMAStatements.S_mo_237097
import Mathlib

open OMA.S_mo_237097 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_237097.main := by
  intro p q hirr
  have hO0 : ((0 : PlaneCoords), (1 : ℂ)) ≠ 0 := by
    intro h; have := congrArg Prod.snd h; simp at this
  set O : Space := Projectivization.mk ℂ ((0 : PlaneCoords), (1 : ℂ)) hO0 with hOdef
  have repO : ∀ (v : SpaceCoords) (hv : v ≠ 0), Projectivization.mk ℂ v hv = O → v.1 = 0 := by
    intro v hv h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ hv hO0).1 h
    rw [← ha]; simp
  have hOA : O ∈ intersection p q := by
    intro v hv h
    have := repO v hv h
    simp [this, quad]
  refine ⟨?_, ?_⟩
  · intro P hP hdrop
    obtain ⟨v, hv, hfst, hPv, hQ⟩ := hdrop
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ hfst _).1 hQ
    have e := hP v hv hPv
    have h0 : v.1 0 = 0 := by rw [← ha]; simp
    have h1 : v.1 1 = 0 := by rw [← ha]; simp
    have h2 : v.1 2 = (a : ℂ) := by rw [← ha]; simp [Units.smul_def]
    have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
    have pzz : p.zz = 0 := by
      have := e.1; simp [quad, h0, h1, h2] at this; tauto
    have qzz : q.zz = 0 := by
      have := e.2; simp [quad, h0, h1, h2] at this; tauto
    let g : HomogeneousPolynomial :=
      (X 3 - (C p.xx * X 0 + C p.xy * X 1 + C p.xz * X 2)) *
        (X 3 - (C q.yy * X 1 + C q.yz * X 2)) -
      (C p.yy * X 1 + C p.yz * X 2) * (C q.xx * X 0 + C q.xy * X 1 + C q.xz * X 2)
    have hg : g.IsHomogeneous 2 := by
      have l1 : ∀ i : Fin 4, (X i : HomogeneousPolynomial).IsHomogeneous 1 := fun i => isHomogeneous_X ℂ i
      have lc : ∀ (c : ℂ) (i : Fin 4), (C c * X i : HomogeneousPolynomial).IsHomogeneous 1 := by
        intro c i; simpa using (isHomogeneous_C (Fin 4) c).mul (l1 i)
      exact (((l1 3).sub (((lc _ _).add (lc _ _)).add (lc _ _))).mul
        ((l1 3).sub ((lc _ _).add (lc _ _)))).sub
        (((lc _ _).add (lc _ _)).mul (((lc _ _).add (lc _ _)).add (lc _ _)))
    have closedZ : ∀ (h : HomogeneousPolynomial) (d : ℕ), h.IsHomogeneous d →
        @IsClosed Space zariski (projectiveZeros h) := by
      intro h d hd
      rw [← @isOpen_compl_iff]
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨h, d, hd, rfl⟩
    have cAxis : @IsClosed Space zariski axis := by
      letI := zariski
      exact (closedZ _ 1 (isHomogeneous_X ℂ 0)).inter (closedZ _ 1 (isHomogeneous_X ℂ 1))
    have cG := closedZ g 2 hg
    have cover : intersection p q ⊆ axis ∪ projectiveZeros g := by
      intro R hR
      by_cases hw : R.rep.1 0 = 0 ∧ R.rep.1 1 = 0
      · left
        constructor
        · intro u hu hRu
          rw [← Projectivization.mk_rep R] at hRu
          obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ hu _).1 hRu
          simp [coordinates, ← hb, hw.1]
        · intro u hu hRu
          rw [← Projectivization.mk_rep R] at hRu
          obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ hu _).1 hRu
          simp [coordinates, ← hb, hw.2]
      · right
        intro u hu hRu
        have eu := hR u hu hRu
        rw [← Projectivization.mk_rep R] at hRu
        obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ hu _).1 hRu
        have hxy : ¬ (u.1 0 = 0 ∧ u.1 1 = 0) := by
          rintro ⟨c0, c1⟩; apply hw
          rw [← hb] at c0 c1
          simp [Units.smul_def] at c0 c1
          exact ⟨c0, c1⟩
        have ev : MvPolynomial.eval (coordinates u) g =
            (u.2 - (p.xx * u.1 0 + p.xy * u.1 1 + p.xz * u.1 2)) *
              (u.2 - (q.yy * u.1 1 + q.yz * u.1 2)) -
            (p.yy * u.1 1 + p.yz * u.1 2) * (q.xx * u.1 0 + q.xy * u.1 1 + q.xz * u.1 2) := by
          simp [g, coordinates]
        rw [ev]
        obtain ⟨E1, E2⟩ := eu
        simp only [quad, xPart, yPart, pzz, qzz] at E1 E2
        set D := (u.2 - (p.xx * u.1 0 + p.xy * u.1 1 + p.xz * u.1 2)) *
              (u.2 - (q.yy * u.1 1 + q.yz * u.1 2)) -
            (p.yy * u.1 1 + p.yz * u.1 2) * (q.xx * u.1 0 + q.xy * u.1 1 + q.xz * u.1 2)
        have d0 : D * u.1 0 = 0 := by
          simp only [D]; linear_combination (u.2 - (q.yy * u.1 1 + q.yz * u.1 2)) * E1 + (p.yy * u.1 1 + p.yz * u.1 2) * E2
        have d1 : D * u.1 1 = 0 := by
          simp only [D]; linear_combination (q.xx * u.1 0 + q.xy * u.1 1 + q.xz * u.1 2) * E1 + (u.2 - (p.xx * u.1 0 + p.xy * u.1 1 + p.xz * u.1 2)) * E2
        by_contra hD
        exact hxy ⟨(mul_eq_zero.1 d0).resolve_left hD, (mul_eq_zero.1 d1).resolve_left hD⟩
    have hOg : O ∉ projectiveZeros g := by
      intro h
      have := h _ hO0 rfl
      simp [g, coordinates] at this
    letI := zariski
    rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hirr.isPreirreducible) _ _ cAxis cG cover with h | h
    · exact h
    · exact absurd (h hOA) hOg
  · rintro ⟨f, hf⟩
    obtain ⟨v, hv, hfst, h1, -⟩ := hf ⟨O, hOA⟩
    exact hfst (repO v hv h1)
