import OMAStatements.S_mo_450038
import Mathlib

open OMA.S_mo_450038 in
/-- Orbit/stabilizer manipulations with the action axioms; the KKS form identities follow from linearity, antisymmetry and Jacobi; so(3) and sl(2) facts are explicit coordinate computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_450038.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M V mul one inv actM actV mu xi hassoc hone hinvl hinvr hM1 hMm hV1 hVm hmu
    have cM : ∀ g m, actM g (actM (inv g) m) = m := by
      intro g m; rw [← hMm, hinvr, hM1]
    have cV : ∀ g v, actV (inv g) (actV g v) = v := by
      intro g v; rw [← hVm, hinvl, hV1]
    refine ⟨?_, ?_⟩
    · intro m eta g h1 h2
      refine ⟨?_, cM g m, h1⟩
      rw [hmu, h2, ← h1, cV]
    · intro m1 m2 eta1 eta2 g1 g2 h1 h2 h3 h4
      constructor
      · rintro ⟨g, hg1, hg2⟩
        refine ⟨mul (inv g2) (mul g g1), ?_, ?_⟩
        · rw [hVm, hVm, h1, hg2, ← h3, cV]
        · rw [hMm, hMm, cM, hg1]
      · rintro ⟨h, hh1, hh2⟩
        refine ⟨mul g2 (mul h (inv g1)), ?_, ?_⟩
        · rw [hMm, hMm, hh2, cM]
        · rw [hVm, hVm, ← h1, cV, hh1, h3]
  · intro g add smul bracket xi hadd hsmul hbl hbr hsl hsr hanti hxx hjac
    have x0 : ∀ x, xi (smul 0 x) = 0 := by intro x; rw [hsmul]; ring
    have anti : ∀ x y, xi (bracket x y) = - xi (bracket y x) := by
      intro x y; have := hanti x y; rw [← sub_eq_zero]
      have h := congrArg xi this; rw [hadd, x0] at h; linarith
    have jac : ∀ x y z, xi (bracket (bracket x y) z) + xi (bracket (bracket y z) x) +
        xi (bracket (bracket z x) y) = 0 := by
      intro x y z; have h := congrArg xi (hjac x y z); rw [hadd, hadd, x0] at h; exact h
    simp only [kksForm]
    refine ⟨fun x => by rw [hxx, x0], anti, jac, ?_, ?_, ?_⟩
    · intro x y hx hy
      refine ⟨fun w => by rw [hbl, hadd, hx, hy]; ring, fun c w => by rw [hsl, hsmul, hx]; ring, ?_⟩
      intro w
      have := jac x y w
      rw [anti (bracket y w) x, hx, anti (bracket w x) y, hy] at this
      linarith
    · intro x y z hx
      have := jac x y z
      rw [anti (bracket y z) x, hx] at this
      have e : xi (bracket y (bracket z x)) = - xi (bracket y (bracket x z)) := by
        have h := congrArg (fun t => xi (bracket y t)) (hanti z x)
        rw [hbr, hadd, hsr, hsmul] at h; linarith
      rw [anti (bracket z x) y, e] at this
      linarith
    · intro B hB b1 b2 r1 r2 hb1 hb2 hr1 hr2
      rw [hbl, hadd, hbr, hbr, hadd, hadd, hB b1 b2 hb1 hb2, anti b1 r2, hr2, hr1, hr1]
      ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u; funext i; fin_cases i <;> simp [so3Bracket] <;> ring
    · intro u v w i; fin_cases i <;> simp [so3Bracket] <;> ring
    · intro u
      simp only [kksForm, so3Xi, so3Bracket]
      constructor
      · intro h
        have h1 := h ![1, 0, 0]
        have h2 := h ![0, 1, 0]
        simp at h1 h2
        exact ⟨h2, h1⟩
      · rintro ⟨h0, h1⟩ v; rw [h0, h1]; ring
    · intro B h3 hcl hxi u hu
      have hw := hcl u so3E3 hu h3
      have := hxi _ _ hw hu
      simp [so3Xi, so3Bracket, so3E3] at this
      constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ i j
      fin_cases i <;> fin_cases j <;> simp [mat2Mul, sl2Mat, sl2Bracket] <;> ring
    · rintro ⟨a, b, c⟩
      simp only [sl2Bracket, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring⟩
    · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨p, q, r⟩
      simp only [sl2Bracket, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring⟩
    · rintro ⟨a, b, c⟩
      simp only [kksForm, sl2Xi, sl2Bracket]
      constructor
      · intro h
        have h1 := h (0, 0, 1)
        have h2 := h (0, 1, 0)
        simp at h1 h2
        exact ⟨h1, h2⟩
      · rintro ⟨h0, h1⟩ Y; simp [h0, h1]
    · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ hX hY
      simp only [inBorel] at hX hY
      simp only [inBorel, sl2Xi, sl2Bracket, hX, hY]
      constructor <;> ring
    · rintro ⟨a, b, c⟩ h
      have h1 := h (0, 1, 0)
      simp [kksForm, sl2Xi, sl2Bracket] at h1
      simpa [inBorel] using h1
    · refine ⟨(0, 1, 0), rfl, fun h => ?_⟩
      have := h (0, 0, 1)
      simp [kksForm, sl2Xi, sl2Bracket] at this
