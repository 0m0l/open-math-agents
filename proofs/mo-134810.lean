import OMAStatements.S_mo_134810

open OMA.S_mo_134810 Complex

lemma W46_const (g : ℂ → ℂ) (hg : Continuous g) (h1 : ∀ z, Complex.exp (g z) = 1) :
    ∀ z, g z = g 0 := by
  have hu := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (ContinuousMap.const ℂ (1 : ℂ)) (a₀ := (0 : ℂ)) (e₀ := g 0) (by simp [h1]) (fun _ => by simp)
  have e1 : (⟨g, hg⟩ : C(ℂ, ℂ)) = ContinuousMap.const ℂ (g 0) :=
    hu.unique ⟨rfl, funext fun z => by simp [h1]⟩ ⟨rfl, funext fun z => by simp [h1]⟩
  intro z
  exact congrArg (fun F : C(ℂ, ℂ) => F z) e1

theorem OMA.solution : type_of% @OMA.S_mo_134810.main := by
  intro E _ hne _ _ a ha0 hac
  obtain ⟨e0⟩ := hne
  have hm0 : ∀ p : Plane, movePt 0 p = p := by
    intro p; simp [movePt]
  refine ⟨?_, ?_, ?_⟩
  · intro p
    constructor
    · intro h
      have h2 := h (Complex.log 2)
      simp only [movePt, Prod.ext_iff, Complex.exp_neg, Complex.exp_log (two_ne_zero)] at h2
      obtain ⟨h21, h22⟩ := h2
      apply Prod.ext
      · show p.1 = 0
        linear_combination h21
      · show p.2 = 0
        linear_combination (-2) * h22
    · rintro rfl z
      simp [movePt]
  · intro f hf hnz hinv
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      (A := E × Plane) ⟨f, hf⟩ (a₀ := (e0, 0)) (e₀ := Complex.log (f (e0, 0)))
      (Complex.exp_log (hnz _)) (fun x => by simpa using hnz x)
    have hFx : ∀ x, Complex.exp (F x) = f x := fun x => by simpa using congrFun hF x
    refine ⟨F, F.continuous, ?_, hFx⟩
    intro z e p
    have hc : Continuous fun w : ℂ => (a w e, movePt w p) :=
      (hac e).prodMk (by unfold movePt; fun_prop)
    have hg : Continuous fun w : ℂ => F (a w e, movePt w p) - F (e, p) :=
      (F.continuous.comp hc).sub continuous_const
    have hexp : ∀ w, Complex.exp ((fun w : ℂ => F (a w e, movePt w p) - F (e, p)) w) = 1 := by
      intro w
      simp only
      rw [Complex.exp_sub, hFx, hFx, hinv w e p, div_self (hnz _)]
    have := W46_const _ hg hexp z
    simp only [ha0, hm0, sub_self] at this
    exact sub_eq_zero.mp this
  · have hmem : ∀ z : ℂ, 1 - ((1 : ℂ), 1 - Complex.exp z).1 * ((1 : ℂ), 1 - Complex.exp z).2 ≠ 0 := by
      intro z; simp [Complex.exp_ne_zero]
    refine ⟨fun x => 1 - x.2.1 * x.2.2, by fun_prop, ?_, ?_, ?_, ?_⟩
    · intro z e p
      simp only [movePt]
      rw [show Complex.exp z * p.1 * (Complex.exp (-z) * p.2) =
        (Complex.exp z * Complex.exp (-z)) * (p.1 * p.2) by ring, ← Complex.exp_add,
        add_neg_cancel, Complex.exp_zero, one_mul]
    · intro e; simp
    · intro e p; exact p.property
    · rintro ⟨L, hL, hLexp⟩
      let γ : ℂ → Cut := fun z => ⟨(1, 1 - Complex.exp z), hmem z⟩
      have hγ : Continuous γ := Continuous.subtype_mk (p := fun q : Plane => 1 - q.1 * q.2 ≠ 0)
        (f := fun z : ℂ => ((1 : ℂ), 1 - Complex.exp z)) (by fun_prop) hmem
      let g : ℂ → ℂ := fun z => L (e0, γ z) - z
      have hgc : Continuous g := (hL.comp (continuous_const.prodMk hγ)).sub continuous_id
      have hgexp : ∀ z, Complex.exp (g z) = 1 := by
        intro z
        simp only [g]
        rw [Complex.exp_sub, hLexp]
        simp [γ, Complex.exp_ne_zero]
      have hper : γ (2 * Real.pi * Complex.I) = γ 0 := by
        apply Subtype.ext
        simp [γ]
      have h1 := W46_const g hgc hgexp (2 * Real.pi * Complex.I)
      simp only [g, hper] at h1
      have h2 : (2 * Real.pi * Complex.I : ℂ) = 0 := by linear_combination -h1
      simp [Real.pi_ne_zero, Complex.I_ne_zero] at h2
