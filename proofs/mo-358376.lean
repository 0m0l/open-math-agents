import OMAStatements.S_mo_358376
import Mathlib

namespace OMA.W278

noncomputable def c (x : ℝ) : ℝ := if x < 1 then 0 else Real.sqrt 2

abbrev X : Type := {p : ℝ × ℝ // ∃ q : ℚ, p.2 = c p.1 + (q : ℝ)}

abbrev G : Type := Multiplicative ℚ

noncomputable instance instSMulGX : SMul G X where
  smul g p := ⟨(p.1.1, p.1.2 + ((Multiplicative.toAdd g : ℚ) : ℝ)), by
    obtain ⟨q, hq⟩ := p.2
    exact ⟨q + Multiplicative.toAdd g, by push_cast; rw [hq]; ring⟩⟩

theorem smul_fst (g : G) (p : X) : (g • p).1.1 = p.1.1 := rfl

theorem smul_snd (g : G) (p : X) :
    (g • p).1.2 = p.1.2 + ((Multiplicative.toAdd g : ℚ) : ℝ) := rfl

noncomputable instance instMulActionGX : MulAction G X where
  one_smul p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · rw [smul_snd]; simp
  mul_smul g h p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · rw [smul_snd, smul_snd, smul_snd, toAdd_mul]; push_cast; ring

instance instContGX : ContinuousSMul G X where
  continuous_smul := by
    have h1 : Continuous fun gp : G × X => ((Multiplicative.toAdd gp.1 : ℚ) : ℝ) :=
      Rat.continuous_coe_real.comp (continuous_toAdd.comp continuous_fst)
    have h2 : Continuous fun gp : G × X => (gp.2.1.1, gp.2.1.2 + ((Multiplicative.toAdd gp.1 : ℚ) : ℝ)) := by
      refine Continuous.prodMk ?_ (Continuous.add ?_ h1)
      · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
      · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    exact Continuous.subtype_mk h2 _

theorem mem_orbit_iff (p x : X) : p ∈ MulAction.orbit G x ↔ p.1.1 = x.1.1 := by
  constructor
  · rintro ⟨g, rfl⟩
    rfl
  · intro h
    obtain ⟨q, hq⟩ := p.2
    obtain ⟨q', hq'⟩ := x.2
    refine ⟨Multiplicative.ofAdd (q - q'), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact h.symm
    · show x.1.2 + (((q - q' : ℚ)) : ℝ) = p.1.2
      rw [hq, hq', h]; push_cast; ring

theorem mk_eq_iff (p x : X) :
    Quotient.mk (MulAction.orbitRel G X) p = Quotient.mk (MulAction.orbitRel G X) x ↔
      p.1.1 = x.1.1 := by
  rw [Quotient.eq]
  exact mem_orbit_iff p x

noncomputable def base (t : ℝ) : X := ⟨(t, c t), ⟨0, by simp⟩⟩

theorem cont_p : Continuous fun t : unitInterval =>
    Quotient.mk (MulAction.orbitRel G X) (base (t : ℝ)) := by
  rw [continuous_def]
  intro W hW
  have hV : IsOpen ((Quotient.mk (MulAction.orbitRel G X)) ⁻¹' W) :=
    hW.preimage continuous_quotient_mk'
  rw [Metric.isOpen_iff] at hV ⊢
  intro t0 ht0
  obtain ⟨ε, hε, hball⟩ := hV (base (t0 : ℝ)) ht0
  refine ⟨ε, hε, fun t ht => ?_⟩
  have htd : |(t : ℝ) - (t0 : ℝ)| < ε := by
    have := Metric.mem_ball.mp ht
    rwa [Subtype.dist_eq, Real.dist_eq] at this
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show c (t0 : ℝ) - c (t : ℝ) - ε < c (t0 : ℝ) - c (t : ℝ) + ε by linarith)
  let v : X := ⟨((t : ℝ), c (t : ℝ) + (q : ℝ)), ⟨q, rfl⟩⟩
  have hv : v ∈ Metric.ball (base (t0 : ℝ)) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    refine max_lt ?_ ?_
    · show dist (t : ℝ) (t0 : ℝ) < ε
      rw [Real.dist_eq]; exact htd
    · show dist (c (t : ℝ) + (q : ℝ)) (c (t0 : ℝ)) < ε
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hvW := hball hv
  have he : Quotient.mk (MulAction.orbitRel G X) v =
      Quotient.mk (MulAction.orbitRel G X) (base (t : ℝ)) := (mk_eq_iff _ _).2 rfl
  show Quotient.mk (MulAction.orbitRel G X) (base (t : ℝ)) ∈ W
  rw [← he]; exact hvW

theorem no_lift (lift : C(unitInterval, X))
    (h : ∀ t : unitInterval, Quotient.mk (MulAction.orbitRel G X) (lift t) =
      Quotient.mk (MulAction.orbitRel G X) (base (t : ℝ))) : False := by
  have h1 : ∀ t : unitInterval, (lift t).1.1 = (t : ℝ) := fun t => (mk_eq_iff _ _).1 (h t)
  let F : ℝ → ℝ := fun x => (lift (Set.projIcc (0 : ℝ) 1 zero_le_one x)).1.2
  have hF : Continuous F :=
    continuous_snd.comp (continuous_subtype_val.comp (lift.continuous.comp continuous_projIcc))
  have hFx : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → ∃ q : ℚ, F x = c x + (q : ℝ) := by
    intro x hx
    obtain ⟨q, hq⟩ := (lift (Set.projIcc (0 : ℝ) 1 zero_le_one x)).2
    refine ⟨q, ?_⟩
    have e : (lift (Set.projIcc (0 : ℝ) 1 zero_le_one x)).1.1 = x := by
      rw [h1, Set.projIcc_of_mem zero_le_one hx]
    show (lift (Set.projIcc (0 : ℝ) 1 zero_le_one x)).1.2 = _
    rw [hq, e]
  obtain ⟨q0, hq0⟩ := hFx 0 ⟨le_refl _, zero_le_one⟩
  obtain ⟨q1, hq1⟩ := hFx 1 ⟨zero_le_one, le_refl _⟩
  have c0 : c 0 = 0 := by simp [c]
  have c1 : c 1 = Real.sqrt 2 := by simp [c]
  rw [c0] at hq0
  rw [c1] at hq1
  have hne : F 0 ≠ F 1 := by
    intro e
    apply irrational_sqrt_two
    refine ⟨q0 - q1, ?_⟩
    push_cast; linarith
  obtain ⟨v, hvi, hvm⟩ : ∃ v : ℝ, Irrational v ∧ v ∈ Set.uIcc (F 0) (F 1) ∧ v ≠ F 1 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨v, hv, a, b⟩ := exists_irrational_btwn hlt
      exact ⟨v, hv, Set.mem_uIcc.2 (Or.inl ⟨a.le, b.le⟩), b.ne⟩
    · obtain ⟨v, hv, a, b⟩ := exists_irrational_btwn hlt
      exact ⟨v, hv, Set.mem_uIcc.2 (Or.inr ⟨a.le, b.le⟩), a.ne'⟩
  obtain ⟨x, hx, hxv⟩ := intermediate_value_uIcc (hF.continuousOn) hvm.1
  rw [Set.uIcc_of_le zero_le_one] at hx
  rcases lt_or_eq_of_le hx.2 with hlt | heq
  · obtain ⟨q, hq⟩ := hFx x hx
    have cx : c x = 0 := by simp [c, hlt]
    rw [cx, zero_add] at hq
    exact hvi ⟨q, by rw [← hxv, hq]⟩
  · rw [heq] at hxv
    exact hvm.2 hxv.symm

end OMA.W278

theorem OMA.solution : type_of% @OMA.S_mo_358376.main := by
  refine ⟨OMA.W278.G, OMA.W278.X, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, OMA.W278.instMulActionGX, OMA.W278.instContGX, ?_, ?_⟩
  · intro x
    have : MulAction.orbit OMA.W278.G x = (fun p : OMA.W278.X => p.1.1) ⁻¹' {x.1.1} := by
      ext p
      rw [OMA.W278.mem_orbit_iff]; rfl
    rw [this]
    exact isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
  · refine ⟨⟨_, OMA.W278.cont_p⟩, ?_⟩
    rintro ⟨lift, hl⟩
    exact OMA.W278.no_lift lift hl
