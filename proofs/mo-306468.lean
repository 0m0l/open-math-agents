import OMAStatements.S_mo_306468

/-!
Disproof of MathOverflow 306468: for the connected non-compact simple real Lie group
`G = PSL(2, ℂ)` (trivial center) and its infinite Bianchi lattice `Γ = PSL(2, ℤ[i])`,
the odd unitary representation of `SL(2, ℂ)` on `L²_odd(ℂ²)` descends to an
infinite-dimensional continuous projective unitary representation of `G` whose
restriction to `Γ` does not de-projectivize (the commuting elements `q(diag(i,-i))`
and `q([[0,1],[-1,0]])` in `Γ` lift to anti-commuting matrices in `SL(2, ℤ[i])`).
-/

namespace MO306468Proof

open MeasureTheory Topology Filter
open scoped Manifold ContDiff ENNReal

/-! ### Section 1: `SL(2, ℂ)`, `centerZ`, `PSL(2, ℂ)` -/

abbrev SL2C := Matrix.SpecialLinearGroup (Fin 2) ℂ

private def mkSL (a b c d : ℂ) (h : a * d - b * c = 1) : SL2C :=
  ⟨!![a, b; c, d], by simp [Matrix.det_fin_two, h]⟩

private lemma mkSL_coe (a b c d : ℂ) (h : a * d - b * c = 1) :
    (mkSL a b c d h : Matrix (Fin 2) (Fin 2) ℂ) = !![a, b; c, d] := rfl

private lemma sl_ext {g₁ g₂ : SL2C}
    (h00 : g₁.1 0 0 = g₂.1 0 0) (h01 : g₁.1 0 1 = g₂.1 0 1)
    (h10 : g₁.1 1 0 = g₂.1 1 0) (h11 : g₁.1 1 1 = g₂.1 1 1) : g₁ = g₂ := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private noncomputable instance instMeasurableSpaceSL2C : MeasurableSpace SL2C := borel SL2C
private instance instBorelSpaceSL2C : BorelSpace SL2C := ⟨rfl⟩
private instance instSecondCountableSL2C : SecondCountableTopology SL2C := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact Topology.IsInducing.secondCountableTopology
    (f := (Subtype.val : SL2C → Matrix (Fin 2) (Fin 2) ℂ)) Topology.IsInducing.subtypeVal

private lemma star_ofReal_C (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma sl_det (g : SL2C) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have h := g.2
  rwa [Matrix.det_fin_two] at h

private lemma sl_mul_apply (g₁ g₂ : SL2C) (i j : Fin 2) :
    (g₁ * g₂).1 i j = g₁.1 i 0 * g₂.1 0 j + g₁.1 i 1 * g₂.1 1 j := by
  change (g₁.1 * g₂.1) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl_inv_coe (g : SL2C) :
    (g⁻¹ : SL2C).1 = !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by
  change Matrix.adjugate g.1 = _
  rw [Matrix.adjugate_fin_two]

private lemma sl_inv_00 (g : SL2C) : g⁻¹.1 0 0 = g.1 1 1 := by rw [sl_inv_coe]; simp
private lemma sl_inv_01 (g : SL2C) : g⁻¹.1 0 1 = -g.1 0 1 := by rw [sl_inv_coe]; simp
private lemma sl_inv_10 (g : SL2C) : g⁻¹.1 1 0 = -g.1 1 0 := by rw [sl_inv_coe]; simp
private lemma sl_inv_11 (g : SL2C) : g⁻¹.1 1 1 = g.1 0 0 := by rw [sl_inv_coe]; simp

private def negI : SL2C := mkSL (-1) 0 0 (-1) (by ring)

private lemma negI_mul_self : negI * negI = 1 := by
  apply sl_ext <;> simp [sl_mul_apply, negI, mkSL_coe]

private lemma negI_comm (g : SL2C) : negI * g = g * negI := by
  apply sl_ext <;> simp [sl_mul_apply, negI, mkSL_coe]

private lemma negI_mul_apply (g : SL2C) (i j : Fin 2) :
    (negI * g).1 i j = -(g.1 i j) := by
  fin_cases i <;> fin_cases j <;> simp [sl_mul_apply, negI, mkSL_coe]

private lemma negI_inv : negI⁻¹ = negI := by
  apply mul_left_cancel (a := negI)
  rw [mul_inv_cancel, negI_mul_self]

private def e12 (z : ℂ) : SL2C := mkSL 1 z 0 1 (by ring)
private def e21 (z : ℂ) : SL2C := mkSL 1 0 z 1 (by ring)
private noncomputable def diagSL (u : ℂ) (hu : u ≠ 0) : SL2C :=
  mkSL u 0 0 u⁻¹ (by rw [mul_inv_cancel₀ hu]; ring)
private def wSL : SL2C := mkSL 0 (-1) 1 0 (by ring)

private lemma e12_add (z w : ℂ) : e12 z * e12 w = e12 (z + w) := by
  apply sl_ext <;> simp [sl_mul_apply, e12, mkSL_coe, add_comm]

private lemma e21_add (z w : ℂ) : e21 z * e21 w = e21 (z + w) := by
  apply sl_ext <;> simp [sl_mul_apply, e21, mkSL_coe, add_comm]

private lemma e12_zero : e12 0 = 1 := by
  apply sl_ext <;> simp [e12, mkSL_coe]

private lemma e21_zero : e21 0 = 1 := by
  apply sl_ext <;> simp [e21, mkSL_coe]

private lemma sl_decomp_of_c_ne_zero (g : SL2C) (hc : g.1 1 0 ≠ 0) :
    g = e12 ((g.1 0 0 - 1) / g.1 1 0) * e21 (g.1 1 0) * e12 ((g.1 1 1 - 1) / g.1 1 0) := by
  have hd := sl_det g
  apply sl_ext <;> simp [sl_mul_apply, e12, e21, mkSL_coe] <;> field_simp [hc]
  · ring
  · linear_combination -hd
  · ring

private lemma sl_decomp_of_c_eq_zero (g : SL2C) (hc : g.1 1 0 = 0) :
    g = e21 (-1) * (e12 (((e21 1 * g).1 0 0 - 1) / (e21 1 * g).1 1 0) *
      e21 ((e21 1 * g).1 1 0) * e12 (((e21 1 * g).1 1 1 - 1) / (e21 1 * g).1 1 0)) := by
  have ha : g.1 0 0 ≠ 0 := by
    intro h0
    have hd := sl_det g
    rw [h0, hc] at hd
    norm_num at hd
  have hc' : (e21 1 * g).1 1 0 ≠ 0 := by
    simpa [sl_mul_apply, e21, mkSL_coe, hc] using ha
  rw [← sl_decomp_of_c_ne_zero (e21 1 * g) hc', ← mul_assoc, e21_add]
  simp [e21_zero]

private def centerZ : Subgroup SL2C where
  carrier := {1, negI}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl negI_mul_self
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr negI_inv

private instance centerZ_normal : centerZ.Normal where
  conj_mem := by
    rintro a (rfl | rfl) g
    · exact Or.inl (by simp)
    · refine Or.inr ?_
      change g * negI * g⁻¹ = negI
      rw [← negI_comm, mul_assoc, mul_inv_cancel, mul_one]

abbrev PSL2C := SL2C ⧸ centerZ

private def q : SL2C →* PSL2C := QuotientGroup.mk' centerZ

private lemma q_surj : Function.Surjective q := QuotientGroup.mk'_surjective centerZ

private lemma q_eq_iff (g₁ g₂ : SL2C) :
    q g₁ = q g₂ ↔ g₁ = g₂ ∨ g₁ = negI * g₂ := by
  rw [show q g₁ = q g₂ ↔ g₁⁻¹ * g₂ ∈ centerZ from QuotientGroup.eq]
  change (g₁⁻¹ * g₂ = 1 ∨ g₁⁻¹ * g₂ = negI) ↔ _
  constructor
  · rintro (h | h)
    · left; exact inv_mul_eq_one.mp h
    · right
      have h2 : g₂ = g₁ * negI := eq_mul_of_inv_mul_eq h
      rw [h2, ← negI_comm, ← mul_assoc, negI_mul_self, one_mul]
  · rintro (rfl | rfl)
    · exact Or.inl (inv_mul_cancel _)
    · right
      rw [mul_inv_rev, negI_inv, ← negI_comm, mul_assoc, inv_mul_cancel, mul_one]

private lemma complex_mul_star (w : ℂ) : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma q_negI_mul (g : SL2C) : q (negI * g) = q g :=
  (q_eq_iff _ _).mpr (Or.inr rfl)

private lemma continuous_q : Continuous q := continuous_quot_mk
private lemma isOpenMap_q : IsOpenMap q := QuotientGroup.isOpenMap_coe

private lemma continuous_sl_entry (i j : Fin 2) :
    Continuous (fun g : SL2C => g.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

/-! ### Section 2: Topology, Connectedness, Non-compactness, Simplicity of `PSL(2, ℂ)` -/

private lemma continuous_e12 : Continuous e12 := by
  apply Continuous.subtype_mk
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> dsimp [e12, mkSL_coe]
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const

private lemma continuous_e21 : Continuous e21 := by
  apply Continuous.subtype_mk
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> dsimp [e21, mkSL_coe]
  · exact continuous_const
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const

private lemma joined_one_e12 (z : ℂ) : Joined (1 : SL2C) (e12 z) := by
  refine ⟨⟨⟨fun t : unitInterval => e12 ((t : ℝ) • z), ?_⟩, ?_, ?_⟩⟩
  · exact continuous_e12.comp (continuous_subtype_val.smul continuous_const)
  · simp [e12_zero]
  · simp

private lemma joined_one_e21 (z : ℂ) : Joined (1 : SL2C) (e21 z) := by
  refine ⟨⟨⟨fun t : unitInterval => e21 ((t : ℝ) • z), ?_⟩, ?_, ?_⟩⟩
  · exact continuous_e21.comp (continuous_subtype_val.smul continuous_const)
  · simp [e21_zero]
  · simp

private lemma joined_mul {a b c d : SL2C} (h1 : Joined a b) (h2 : Joined c d) :
    Joined (a * c) (b * d) := by
  let γ := h1.somePath
  let δ := h2.somePath
  refine ⟨⟨⟨fun t => γ t * δ t, γ.continuous.mul δ.continuous⟩, ?_, ?_⟩⟩
  · simp [γ.source, δ.source]
  · simp [γ.target, δ.target]

private lemma pathConnected_SL2C : PathConnectedSpace SL2C := by
  refine ⟨⟨1⟩, ?_⟩
  have hjoin : ∀ g : SL2C, Joined (1 : SL2C) g := by
    intro g
    by_cases hc : g.1 1 0 ≠ 0
    · rw [sl_decomp_of_c_ne_zero g hc]
      simpa using joined_mul (joined_mul (joined_one_e12 _) (joined_one_e21 _)) (joined_one_e12 _)
    · push Not at hc
      rw [sl_decomp_of_c_eq_zero g hc]
      simpa using joined_mul (joined_one_e21 _)
        (joined_mul (joined_mul (joined_one_e12 _) (joined_one_e21 _)) (joined_one_e12 _))
  intro x y
  exact (hjoin x).symm.trans (hjoin y)

private lemma connected_PSL2C : ConnectedSpace PSL2C := by
  have : PathConnectedSpace SL2C := pathConnected_SL2C
  have : ConnectedSpace SL2C := inferInstance
  have hpre : PreconnectedSpace PSL2C := ⟨by
    have h := isPreconnected_univ.image q continuous_q.continuousOn
    rwa [Set.image_univ, q_surj.range_eq] at h⟩
  exact ⟨⟨q 1⟩⟩

private noncomputable def slDist (a b : SL2C) : ℝ :=
  ‖a.1 0 0 - b.1 0 0‖ + ‖a.1 0 1 - b.1 0 1‖ + ‖a.1 1 0 - b.1 1 0‖ + ‖a.1 1 1 - b.1 1 1‖

private lemma slDist_pos {a b : SL2C} (h : a ≠ b) : 0 < slDist a b := by
  have hnn : ∀ i j, 0 ≤ ‖a.1 i j - b.1 i j‖ := fun i j => norm_nonneg _
  by_contra hle
  push Not at hle
  dsimp [slDist] at hle
  apply h
  apply sl_ext
  · exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by linarith [hnn 0 1, hnn 1 0, hnn 1 1]) (hnn 0 0)))
  · exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by linarith [hnn 0 0, hnn 1 0, hnn 1 1]) (hnn 0 1)))
  · exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by linarith [hnn 0 0, hnn 0 1, hnn 1 1]) (hnn 1 0)))
  · exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by linarith [hnn 0 0, hnn 0 1, hnn 1 0]) (hnn 1 1)))

private lemma slDist_triangle (a b c : SL2C) : slDist a c ≤ slDist a b + slDist b c := by
  have h : ∀ i j, ‖a.1 i j - c.1 i j‖ ≤ ‖a.1 i j - b.1 i j‖ + ‖b.1 i j - c.1 i j‖ := fun i j => by
    calc ‖a.1 i j - c.1 i j‖ = ‖(a.1 i j - b.1 i j) + (b.1 i j - c.1 i j)‖ := by ring_nf
      _ ≤ ‖a.1 i j - b.1 i j‖ + ‖b.1 i j - c.1 i j‖ := norm_add_le _ _
  dsimp [slDist]
  linarith [h 0 0, h 0 1, h 1 0, h 1 1]

private lemma slDist_symm (a b : SL2C) : slDist a b = slDist b a := by
  dsimp [slDist]
  simp only [norm_sub_rev]

private lemma slDist_negI_mul (a b : SL2C) : slDist (negI * a) (negI * b) = slDist a b := by
  have h : ∀ i j, ‖(negI * a).1 i j - (negI * b).1 i j‖ = ‖a.1 i j - b.1 i j‖ := fun i j => by
    rw [negI_mul_apply, negI_mul_apply, show -a.1 i j - -b.1 i j = -(a.1 i j - b.1 i j) by ring,
      norm_neg]
  unfold slDist
  rw [h 0 0, h 0 1, h 1 0, h 1 1]

private lemma sl_entry_norm_sub_le (g h : SL2C) (i j : Fin 2) :
    ‖g.1 i j - h.1 i j‖ ≤ slDist g h := by
  have hnn : ∀ a b, 0 ≤ ‖g.1 a b - h.1 a b‖ := fun a b => norm_nonneg _
  unfold slDist
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    linarith [hnn 0 0, hnn 0 1, hnn 1 0, hnn 1 1]

private lemma continuous_slDist_left (b : SL2C) : Continuous (fun a : SL2C => slDist a b) := by
  dsimp [slDist]
  exact (((((continuous_sl_entry 0 0).sub continuous_const).norm.add
    (((continuous_sl_entry 0 1).sub continuous_const).norm)).add
    (((continuous_sl_entry 1 0).sub continuous_const).norm)).add
    (((continuous_sl_entry 1 1).sub continuous_const).norm))

private lemma t2_PSL2C : T2Space PSL2C := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨g₁, rfl⟩ := q_surj x
  obtain ⟨g₂, rfl⟩ := q_surj y
  have h1 : g₁ ≠ g₂ := fun h => hxy (by rw [h])
  have h2 : g₁ ≠ negI * g₂ := fun h => hxy ((q_eq_iff _ _).mpr (Or.inr h))
  let δ := min (slDist g₁ g₂) (slDist g₁ (negI * g₂)) / 3
  have hδ : 0 < δ := div_pos (lt_min (slDist_pos h1) (slDist_pos h2)) (by norm_num)
  let U₁ : Set SL2C := {g | slDist g g₁ < δ}
  let U₂ : Set SL2C := {g | slDist g g₂ < δ}
  have hU₁ : IsOpen U₁ := isOpen_lt (continuous_slDist_left g₁) continuous_const
  have hU₂ : IsOpen U₂ := isOpen_lt (continuous_slDist_left g₂) continuous_const
  refine ⟨q '' U₁, q '' U₂, isOpenMap_q _ hU₁, isOpenMap_q _ hU₂,
    ⟨g₁, by simpa [U₁, slDist] using hδ, rfl⟩,
    ⟨g₂, by simpa [U₂, slDist] using hδ, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hq⟩
  have ha' : slDist a g₁ < δ := ha
  have hb' : slDist b g₂ < δ := hb
  rcases (q_eq_iff a b).mp hq.symm with rfl | hEq
  · have htri := slDist_triangle g₁ a g₂
    rw [slDist_symm g₁ a] at htri
    have hle : δ ≤ slDist g₁ g₂ / 3 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  · have htri := slDist_triangle g₁ a (negI * g₂)
    rw [slDist_symm g₁ a, hEq, slDist_negI_mul] at htri
    rw [hEq] at ha'
    have hle : δ ≤ slDist g₁ (negI * g₂) / 3 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith

private lemma secondCountable_PSL2C : SecondCountableTopology PSL2C := by
  obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis SL2C
  refine ⟨⟨(fun U => q '' U) '' B, hBc.image _, ?_⟩⟩
  have hbasis : TopologicalSpace.IsTopologicalBasis ((fun U => q '' U) '' B) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, hU, rfl⟩
      exact isOpenMap_q _ (hB.isOpen hU)
    · intro x V hxV hV
      obtain ⟨g, rfl⟩ := q_surj x
      obtain ⟨W, hW, hgW, hWsub⟩ := hB.isOpen_iff.mp (hV.preimage continuous_q) g hxV
      exact ⟨q '' W, ⟨W, hW, rfl⟩, ⟨g, hgW, rfl⟩, by rintro _ ⟨a, ha, rfl⟩; exact hWsub ha⟩
  exact hbasis.eq_generateFrom

private noncomputable def normP : PSL2C → ℝ :=
  Quotient.lift (fun g : SL2C => ‖g.1 0 0‖ + ‖g.1 0 1‖ + ‖g.1 1 0‖ + ‖g.1 1 1‖) <| by
    intro a b hab
    have hq : q a = q b := Quotient.sound hab
    rcases (q_eq_iff a b).mp hq with rfl | rfl
    · rfl
    · rw [negI_mul_apply, negI_mul_apply, negI_mul_apply, negI_mul_apply]
      simp

private lemma continuous_normP : Continuous normP := by
  apply continuous_quot_lift
  exact (((((continuous_sl_entry 0 0).norm.add (continuous_sl_entry 0 1).norm).add
    (continuous_sl_entry 1 0).norm).add (continuous_sl_entry 1 1).norm))

private lemma not_compact_PSL2C : ¬ CompactSpace PSL2C := by
  intro hC
  obtain ⟨M, hM⟩ := (isCompact_range continuous_normP).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hle : normP (q (diagSL (n + 1 : ℕ) hne)) ≤ M := hM ⟨_, rfl⟩
  have hval : normP (q (diagSL (n + 1 : ℕ) hne)) = (n + 1 : ℝ) + (n + 1 : ℝ)⁻¹ := by
    change ‖((n + 1 : ℕ) : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(((n + 1 : ℕ) : ℂ))⁻¹‖ = _
    rw [norm_zero, norm_inv, Complex.norm_natCast]
    push_cast
    ring
  have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  linarith

private lemma simple_PSL2C : IsSimpleGroup PSL2C := by
  have hnt : Nontrivial PSL2C := by
    refine ⟨q 1, q (e12 1), ?_⟩
    intro h
    rcases (q_eq_iff 1 (e12 1)).mp h with h1 | h2
    · have := congrArg (fun g : SL2C => g.1 0 1) h1
      simp [e12, mkSL_coe] at this
    · have := congrArg (fun g : SL2C => g.1 0 1) h2
      simp [negI_mul_apply, e12, mkSL_coe] at this
  refine ⟨?_⟩
  intro N hN
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    let M : Subgroup SL2C := N.comap q
    have hMnorm : M.Normal := Subgroup.Normal.comap hN q
    have hM_all_of_e12 : ∀ z₀ : ℂ, z₀ ≠ 0 → e12 z₀ ∈ M → M = ⊤ := by
      intro z₀ hz₀ he0
      have hall12 : ∀ z : ℂ, e12 z ∈ M := by
        intro z
        by_cases hz : z = 0
        · rw [hz, e12_zero]; exact M.one_mem
        · obtain ⟨u, hu2⟩ := IsAlgClosed.exists_pow_nat_eq (z / z₀) (by norm_num : 0 < 2)
          have hu : u ≠ 0 := by
            intro h0
            rw [h0] at hu2
            norm_num at hu2
            exact div_ne_zero hz hz₀ hu2.symm
          have hconj : diagSL u hu * e12 z₀ * (diagSL u hu)⁻¹ = e12 z := by
            apply sl_ext <;>
              simp [sl_mul_apply, sl_inv_00, sl_inv_01, sl_inv_10, sl_inv_11, diagSL, e12, mkSL_coe]
            · exact mul_inv_cancel₀ hu
            · calc u * z₀ * u = u ^ 2 * z₀ := by ring
                _ = (z / z₀) * z₀ := by rw [hu2]
                _ = z := div_mul_cancel₀ z hz₀
            · exact inv_mul_cancel₀ hu
          rw [← hconj]
          exact hMnorm.conj_mem _ he0 _
      have hall21 : ∀ z : ℂ, e21 z ∈ M := by
        intro z
        have hconj : wSL * e12 (-z) * wSL⁻¹ = e21 z := by
          apply sl_ext <;>
            simp [sl_mul_apply, sl_inv_00, sl_inv_01, sl_inv_10, sl_inv_11, wSL, e12, e21, mkSL_coe]
        rw [← hconj]
        exact hMnorm.conj_mem _ (hall12 (-z)) _
      rw [eq_top_iff]
      intro g _
      by_cases hc : g.1 1 0 ≠ 0
      · rw [sl_decomp_of_c_ne_zero g hc]
        exact M.mul_mem (M.mul_mem (hall12 _) (hall21 _)) (hall12 _)
      · push Not at hc
        rw [sl_decomp_of_c_eq_zero g hc]
        exact M.mul_mem (hall21 _)
          (M.mul_mem (M.mul_mem (hall12 _) (hall21 _)) (hall12 _))
    have hM_top : M = ⊤ := by
      have hex : ∃ g ∈ M, g ≠ 1 ∧ g ≠ negI := by
        have hne : ∃ x ∈ N, x ≠ 1 := by
          by_contra hall
          push Not at hall
          apply hbot
          ext x
          exact ⟨fun hx => hall x hx, fun hx => by rw [hx]; exact N.one_mem⟩
        obtain ⟨x, hxN, hx1⟩ := hne
        obtain ⟨g, rfl⟩ := q_surj x
        refine ⟨g, hxN, ?_, ?_⟩
        · intro h1; apply hx1; rw [h1, map_one]
        · intro h2; apply hx1; rw [h2]; exact (q_eq_iff negI 1).mpr (Or.inr (by simp))
      obtain ⟨g, hgM, hg1, hgn⟩ := hex
      by_cases hdiag : g.1 0 1 = 0 ∧ g.1 1 0 = 0
      · have ha0 : g.1 0 0 ≠ 0 := by
          intro h0; have hd := sl_det g; rw [h0, hdiag.1] at hd; norm_num at hd
        have hd_eq : g.1 1 1 = (g.1 0 0)⁻¹ := by
          have hd := sl_det g; rw [hdiag.1, zero_mul, sub_zero] at hd
          exact eq_inv_of_mul_eq_one_right hd
        have ha2 : g.1 0 0 ^ 2 ≠ 1 := by
          intro hsq
          rcases sq_eq_one_iff.mp hsq with h1 | h1
          · apply hg1; apply sl_ext <;> simp [h1, hd_eq, hdiag.1, hdiag.2]
          · apply hgn; apply sl_ext <;> simp [h1, hd_eq, hdiag.1, hdiag.2, negI, mkSL_coe]
        have hcomm : g * (e12 1 * g⁻¹ * (e12 1)⁻¹) = e12 (g.1 0 0 ^ 2 - 1) := by
          apply sl_ext <;>
            simp [sl_mul_apply, sl_inv_00, sl_inv_01, sl_inv_10, sl_inv_11,
              e12, mkSL_coe, hdiag.1, hdiag.2, hd_eq]
          · exact mul_inv_cancel₀ ha0
          · rw [mul_add, mul_neg, mul_inv_cancel₀ ha0]; ring
          · exact inv_mul_cancel₀ ha0
        have hmem : e12 (g.1 0 0 ^ 2 - 1) ∈ M := by
          rw [← hcomm]
          exact M.mul_mem hgM (hMnorm.conj_mem _ (M.inv_mem hgM) (e12 1))
        exact hM_all_of_e12 _ (sub_ne_zero.mpr ha2) hmem
      · have hget_c : ∃ h ∈ M, h.1 1 0 ≠ 0 := by
          by_cases hc : g.1 1 0 ≠ 0
          · exact ⟨g, hgM, hc⟩
          · push Not at hc
            have hb : g.1 0 1 ≠ 0 := fun hb0 => hdiag ⟨hb0, hc⟩
            refine ⟨wSL * g * wSL⁻¹, hMnorm.conj_mem _ hgM wSL, ?_⟩
            simp [sl_mul_apply, sl_inv_00, sl_inv_10, wSL, mkSL_coe, hb]
        obtain ⟨h, hhM, hc⟩ := hget_c
        let t := -h.1 0 0 / h.1 1 0
        let h₁ := e12 t * h * (e12 t)⁻¹
        have hh₁M : h₁ ∈ M := hMnorm.conj_mem _ hhM _
        have hh₁00 : h₁.1 0 0 = 0 := by
          change (e12 t * h * (e12 t)⁻¹).1 0 0 = 0
          simp only [sl_mul_apply, sl_inv_00, sl_inv_10, e12, mkSL_coe,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          dsimp [t]
          field_simp [hc]
          ring
        have h2ne : (2 : ℂ) ≠ 0 := by norm_num
        let d2 := diagSL 2 h2ne
        let k := h₁ * (d2 * h₁⁻¹ * d2⁻¹)
        have hkM : k ∈ M := M.mul_mem hh₁M (hMnorm.conj_mem _ (M.inv_mem hh₁M) d2)
        have hk01 : k.1 0 1 = 0 := by
          change (h₁ * (d2 * h₁⁻¹ * d2⁻¹)).1 0 1 = 0
          simp only [sl_mul_apply, sl_inv_00, sl_inv_01, sl_inv_10, sl_inv_11,
            d2, diagSL, mkSL_coe, hh₁00,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          ring
        have hk00 : k.1 0 0 = 4⁻¹ := by
          have hd1 := sl_det h₁
          rw [hh₁00, zero_mul, zero_sub] at hd1
          have hbc : h₁.1 0 1 * h₁.1 1 0 = -1 := by linear_combination -hd1
          change (h₁ * (d2 * h₁⁻¹ * d2⁻¹)).1 0 0 = 4⁻¹
          simp only [sl_mul_apply, sl_inv_00, sl_inv_01, sl_inv_10, sl_inv_11,
            d2, diagSL, mkSL_coe, hh₁00,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          linear_combination -(1 / 4 : ℂ) * hbc
        have hk11 : k.1 1 1 = 4 := by
          have hdk := sl_det k
          rw [hk00, hk01, zero_mul, sub_zero] at hdk
          linear_combination 4 * hdk
        let m := k * (e21 1 * k⁻¹ * (e21 1)⁻¹)
        have hmM : m ∈ M := M.mul_mem hkM (hMnorm.conj_mem _ (M.inv_mem hkM) (e21 1))
        have hm_eq : m = e21 15 := by
          apply sl_ext <;>
            change (k * (e21 1 * k⁻¹ * (e21 1)⁻¹)).1 _ _ = (e21 15).1 _ _ <;>
            simp [sl_mul_apply, sl_inv_00, sl_inv_01, sl_inv_10, sl_inv_11,
              e21, mkSL_coe, hk00, hk01, hk11]
          ring
        have h15 : e12 (-15) ∈ M := by
          have hconj : wSL⁻¹ * e21 15 * wSL = e12 (-15) := by
            apply sl_ext <;>
              simp [sl_mul_apply, sl_inv_00, sl_inv_01, sl_inv_10, sl_inv_11,
                wSL, e21, e12, mkSL_coe]
          rw [← hconj, ← hm_eq]
          simpa using hMnorm.conj_mem _ hmM wSL⁻¹
        exact hM_all_of_e12 (-15) (by norm_num) h15
    rw [eq_top_iff]
    intro x _
    obtain ⟨g, rfl⟩ := q_surj x
    have hg : g ∈ M := by rw [hM_top]; trivial
    exact hg

private lemma center_PSL2C : Subsingleton (Subgroup.center PSL2C) := by
  have : IsSimpleGroup PSL2C := simple_PSL2C
  have hnonab : Subgroup.center PSL2C ≠ ⊤ := by
    intro htop
    have hmem : q (e12 1) ∈ Subgroup.center PSL2C := by rw [htop]; trivial
    have hcomm : q (e12 1) * q (e21 1) = q (e21 1) * q (e12 1) :=
      (Subgroup.mem_center_iff.mp hmem (q (e21 1))).symm
    rw [← map_mul, ← map_mul] at hcomm
    rcases (q_eq_iff _ _).mp hcomm with h1 | h2
    · have h00 := congrArg (fun g : SL2C => g.1 0 0) h1
      simp [sl_mul_apply, e12, e21, mkSL_coe] at h00
    · have h00 := congrArg (fun g : SL2C => g.1 0 0) h2
      rw [negI_mul_apply] at h00
      simp [sl_mul_apply, e12, e21, mkSL_coe] at h00
      norm_num at h00
  have hbot : Subgroup.center PSL2C = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_right hnonab
  refine ⟨fun a b => Subtype.ext ?_⟩
  have ha : a.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ a.2)
  have hb : b.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ b.2)
  rw [ha, hb]

/-! ### Section 3: Smooth Lie Group Structure on `PSL(2, ℂ)` -/

abbrev E6 := Fin 3 → ℂ

private def V0 : Set E6 := {v | 0 < (v 0).re}

private lemma isOpen_V0 : IsOpen V0 :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply 0))

private noncomputable def inv0Mat (v : E6) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![v 0, v 1; v 2, (1 + v 1 * v 2) / v 0]

private noncomputable def inv0SL (v : E6) : SL2C :=
  if h : 0 < (v 0).re then
    mkSL (v 0) (v 1) (v 2) ((1 + v 1 * v 2) / v 0) (by
      have hne : v 0 ≠ 0 := fun h0 => by rw [h0] at h; simp at h
      field_simp [hne]; ring)
  else 1

private lemma inv0SL_coe {v : E6} (hv : v ∈ V0) : (inv0SL v).1 = inv0Mat v := by
  have hv' : 0 < (v 0).re := hv
  dsimp [inv0SL]
  rw [dif_pos hv']
  rfl

private def U0 : Set PSL2C := q '' {g : SL2C | 0 < (g.1 0 0).re}

private lemma isOpen_U0 : IsOpen U0 :=
  isOpenMap_q _ (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_sl_entry 0 0)))

private lemma mem_U0_iff (g : SL2C) : q g ∈ U0 ↔ (g.1 0 0).re ≠ 0 := by
  constructor
  · rintro ⟨a, ha, hqa⟩
    have ha' : 0 < (a.1 0 0).re := ha
    rcases (q_eq_iff a g).mp hqa with rfl | rfl
    · exact ne_of_gt ha'
    · rw [negI_mul_apply, Complex.neg_re] at ha'
      linarith
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨negI * g, ?_, q_negI_mul g⟩
      change 0 < ((negI * g).1 0 0).re
      rw [negI_mul_apply, Complex.neg_re]
      linarith
    · exact ⟨g, hgt, rfl⟩

private noncomputable def toFun0 (x : PSL2C) : E6 :=
  let g := Quotient.out x
  if 0 < (g.1 0 0).re then ![g.1 0 0, g.1 0 1, g.1 1 0]
  else ![-g.1 0 0, -g.1 0 1, -g.1 1 0]

private lemma toFun0_q_pos {g : SL2C} (h : 0 < (g.1 0 0).re) :
    toFun0 (q g) = ![g.1 0 0, g.1 0 1, g.1 1 0] := by
  dsimp [toFun0]
  have hq : q (Quotient.out (q g)) = q g := Quotient.out_eq (q g)
  rcases (q_eq_iff _ _).mp hq with h1 | h2
  · rw [h1, if_pos h]
  · rw [h2, negI_mul_apply, Complex.neg_re, if_neg (by linarith)]
    simp [negI_mul_apply]

private lemma toFun0_q_neg {g : SL2C} (h : (g.1 0 0).re < 0) :
    toFun0 (q g) = ![-g.1 0 0, -g.1 0 1, -g.1 1 0] := by
  have hpos : 0 < ((negI * g).1 0 0).re := by rw [negI_mul_apply, Complex.neg_re]; linarith
  rw [← q_negI_mul g, toFun0_q_pos hpos]
  simp [negI_mul_apply]

private lemma continuousOn_inv0SL : ContinuousOn inv0SL V0 := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply Continuous.subtype_mk
  refine continuous_matrix fun i j => ?_
  change Continuous (fun v : V0 => (inv0SL v.1).1 i j)
  have hfn : (fun v : V0 => (inv0SL v.1).1 i j) = (fun v : V0 => inv0Mat v.1 i j) := by
    ext v; rw [inv0SL_coe v.2]
  rw [hfn]
  fin_cases i <;> fin_cases j <;> dsimp [inv0Mat]
  · exact (continuous_apply 0).comp continuous_subtype_val
  · exact (continuous_apply 1).comp continuous_subtype_val
  · exact (continuous_apply 2).comp continuous_subtype_val
  · refine (continuous_const.add (((continuous_apply 1).comp continuous_subtype_val).mul
      ((continuous_apply 2).comp continuous_subtype_val))).div
      ((continuous_apply 0).comp continuous_subtype_val) ?_
    intro v h0
    have hv : 0 < (v.1 0).re := v.2
    rw [h0] at hv
    simp at hv

private noncomputable def chartOne : OpenPartialHomeomorph PSL2C E6 where
  toFun := toFun0
  invFun := fun v => q (inv0SL v)
  source := U0
  target := V0
  map_source' := by
    rintro _ ⟨g, hg, rfl⟩
    rw [toFun0_q_pos hg]
    exact hg
  map_target' := by
    intro v hv
    have hv' : 0 < (v 0).re := hv
    exact ⟨inv0SL v,
      by change 0 < ((inv0SL v).1 0 0).re; simpa [inv0SL_coe hv, inv0Mat] using hv', rfl⟩
  left_inv' := by
    rintro _ ⟨g, hg, rfl⟩
    have hg' : 0 < (g.1 0 0).re := hg
    rw [toFun0_q_pos hg']
    have hv : (![g.1 0 0, g.1 0 1, g.1 1 0] : E6) ∈ V0 := hg'
    congr 1
    apply sl_ext
    · simp [inv0SL_coe hv, inv0Mat]
    · simp [inv0SL_coe hv, inv0Mat]
    · simp [inv0SL_coe hv, inv0Mat]
    · rw [inv0SL_coe hv]
      have ha : g.1 0 0 ≠ 0 := fun h0 => by rw [h0] at hg'; simp at hg'
      have hd := sl_det g
      change (1 + g.1 0 1 * g.1 1 0) / g.1 0 0 = g.1 1 1
      field_simp [ha]
      linear_combination -hd
  right_inv' := by
    intro v hv
    have hv' : 0 < (v 0).re := hv
    have hpos : 0 < ((inv0SL v).1 0 0).re := by simpa [inv0SL_coe hv, inv0Mat] using hv'
    rw [toFun0_q_pos hpos]
    ext i
    fin_cases i <;> simp [inv0SL_coe hv, inv0Mat]
  open_source := isOpen_U0
  open_target := isOpen_V0
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_def]
    intro W hW
    rw [isOpen_induced_iff]
    let S : Set SL2C :=
      {g | 0 < (g.1 0 0).re} ∩ (fun g : SL2C => ![g.1 0 0, g.1 0 1, g.1 1 0]) ⁻¹' W
    have hS : IsOpen S := by
      refine (isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_sl_entry 0 0))).inter
        (hW.preimage ?_)
      rw [continuous_pi_iff]
      intro i
      fin_cases i <;> simp [continuous_sl_entry]
    refine ⟨q '' S, isOpenMap_q _ hS, ?_⟩
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.domRestrict_apply, Set.mem_image]
    rcases hx with ⟨g, hg, rfl⟩
    have hg' : 0 < (g.1 0 0).re := hg
    constructor
    · rintro ⟨a, ⟨ha, haW⟩, hqa⟩
      have ha' : 0 < (a.1 0 0).re := ha
      rcases (q_eq_iff a g).mp hqa with rfl | hEq
      · rwa [toFun0_q_pos hg']
      · rw [hEq, negI_mul_apply, Complex.neg_re] at ha'; linarith
    · intro hW'
      rw [toFun0_q_pos hg'] at hW'
      exact ⟨g, ⟨hg', hW'⟩, rfl⟩
  continuousOn_invFun := continuous_q.comp_continuousOn continuousOn_inv0SL

private noncomputable def chartAtP (h : PSL2C) : OpenPartialHomeomorph PSL2C E6 :=
  (Homeomorph.mulLeft h⁻¹).transOpenPartialHomeomorph chartOne

private lemma chartAtP_apply (h x : PSL2C) : chartAtP h x = toFun0 (h⁻¹ * x) := rfl

private lemma mem_chartAtP_source (h : PSL2C) : h ∈ (chartAtP h).source := by
  change h⁻¹ * h ∈ U0
  rw [inv_mul_cancel]
  exact ⟨1, by simp, map_one q⟩

private lemma chartAtP_self (h : PSL2C) : chartAtP h h = ![1, 0, 0] := by
  rw [chartAtP_apply, inv_mul_cancel, ← map_one q, toFun0_q_pos (by simp)]
  ext i
  fin_cases i <;> simp

private lemma chartAtP_symm (h : PSL2C) (v : E6) :
    (chartAtP h).symm v = h * q (inv0SL v) := by
  change (Homeomorph.mulLeft h⁻¹).symm (q (inv0SL v)) = _
  change (h⁻¹)⁻¹ * q (inv0SL v) = _
  rw [inv_inv]

private noncomputable instance instChartedSpacePSL2C : ChartedSpace E6 PSL2C where
  atlas := Set.range chartAtP
  chartAt := chartAtP
  mem_chart_source := mem_chartAtP_source
  chart_mem_atlas h := ⟨h, rfl⟩

private lemma locallyCompact_PSL2C : LocallyCompactSpace PSL2C := by
  have : T2Space PSL2C := t2_PSL2C
  have hw : WeaklyLocallyCompactSpace PSL2C := by
    refine ⟨fun h => ?_⟩
    let K : Set E6 := Metric.closedBall (![1, 0, 0] : E6) (1 / 2)
    have hK_comp : IsCompact K := isCompact_closedBall _ _
    have hK_sub : K ⊆ V0 := by
      intro v hv
      have hdist : ‖v 0 - 1‖ ≤ 1 / 2 := by
        have := Metric.mem_closedBall.mp hv
        rw [dist_eq_norm] at this
        exact (norm_le_pi_norm (v - ![1, 0, 0]) 0).trans this
      have hre : |(v 0).re - 1| ≤ 1 / 2 := by
        have := Complex.abs_re_le_norm (v 0 - 1)
        simpa using this.trans hdist
      have hlt := (abs_le.mp hre).1
      change 0 < (v 0).re
      linarith
    have hK_nhds : K ∈ 𝓝 (chartAtP h h) := by
      rw [chartAtP_self]
      exact Metric.closedBall_mem_nhds _ (by norm_num)
    refine ⟨(chartAtP h).symm '' K, ?_, ?_⟩
    · exact hK_comp.image_of_continuousOn
        ((chartAtP h).continuousOn_symm.mono hK_sub)
    · have hpre : (chartAtP h) ⁻¹' K ∩ (chartAtP h).source ⊆ (chartAtP h).symm '' K := by
        rintro x ⟨hxK, hxS⟩
        exact ⟨chartAtP h x, hxK, (chartAtP h).left_inv hxS⟩
      refine Filter.mem_of_superset ?_ hpre
      exact Filter.inter_mem
        ((chartAtP h).continuousAt (mem_chartAtP_source h) hK_nhds)
        ((chartAtP h).open_source.mem_nhds (mem_chartAtP_source h))
  exact inferInstance

private lemma contDiffAt_inv0Mat_entry {v : E6} (hv : v ∈ V0) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun w : E6 => inv0Mat w i j) v := by
  have hv' : 0 < (v 0).re := hv
  have hne : v 0 ≠ 0 := fun h0 => by rw [h0] at hv'; simp at hv'
  have hc0 : ContDiffAt ℂ ∞ (fun w : E6 => w 0) v :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).contDiff.contDiffAt
  have hc1 : ContDiffAt ℂ ∞ (fun w : E6 => w 1) v :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 1).contDiff.contDiffAt
  have hc2 : ContDiffAt ℂ ∞ (fun w : E6 => w 2) v :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2).contDiff.contDiffAt
  refine (?_ : ContDiffAt ℂ ∞ (fun w : E6 => inv0Mat w i j) v).restrict_scalars ℝ
  fin_cases i <;> fin_cases j <;> dsimp [inv0Mat]
  · exact hc0
  · exact hc1
  · exact hc2
  · exact (contDiffAt_const.add (hc1.mul hc2)).div hc0 hne

private lemma contDiffAt_toFun0_of_mat {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E' → Matrix (Fin 2) (Fin 2) ℂ} {g : E' → SL2C} {x₀ : E'}
    (hf : ∀ i j, ContDiffAt ℝ ∞ (fun x => f x i j) x₀)
    (hg : ∀ᶠ x in 𝓝 x₀, (g x).1 = f x)
    (hre : (f x₀ 0 0).re ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => toFun0 (q (g x))) x₀ := by
  have hcont00 : ContinuousAt (fun x => (f x 0 0).re) x₀ :=
    Complex.continuous_re.continuousAt.comp (hf 0 0).continuousAt
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · have hev : ∀ᶠ x in 𝓝 x₀, (f x 0 0).re < 0 := hcont00.eventually (gt_mem_nhds hneg)
    have hfun : (fun x => toFun0 (q (g x))) =ᶠ[𝓝 x₀]
        (fun x => ![-f x 0 0, -f x 0 1, -f x 1 0]) := by
      filter_upwards [hg, hev] with x hgx hfx
      have hx : ((g x).1 0 0).re < 0 := by rw [hgx]; exact hfx
      rw [toFun0_q_neg hx, hgx]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hfun
    rw [contDiffAt_pi]
    intro i
    fin_cases i
    · exact (hf 0 0).neg
    · exact (hf 0 1).neg
    · exact (hf 1 0).neg
  · have hev : ∀ᶠ x in 𝓝 x₀, 0 < (f x 0 0).re := hcont00.eventually (lt_mem_nhds hpos)
    have hfun : (fun x => toFun0 (q (g x))) =ᶠ[𝓝 x₀]
        (fun x => ![f x 0 0, f x 0 1, f x 1 0]) := by
      filter_upwards [hg, hev] with x hgx hfx
      have hx : 0 < ((g x).1 0 0).re := by rw [hgx]; exact hfx
      rw [toFun0_q_pos hx, hgx]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hfun
    rw [contDiffAt_pi]
    intro i
    fin_cases i
    · exact hf 0 0
    · exact hf 0 1
    · exact hf 1 0

private lemma isManifold_PSL2C : IsManifold 𝓘(ℝ, E6) ∞ PSL2C := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨h₁, rfl⟩ ⟨h₂, rfl⟩
  intro v₀ hv₀
  have hv₀S : v₀ ∈ ((chartAtP h₁).symm.trans (chartAtP h₂)).source := hv₀.1
  have hv₀V : v₀ ∈ V0 := hv₀S.1
  have hmemU : h₂⁻¹ * (h₁ * q (inv0SL v₀)) ∈ U0 := by
    have h2 : (chartAtP h₁).symm v₀ ∈ (chartAtP h₂).source := hv₀S.2
    rw [chartAtP_symm] at h2
    exact h2
  obtain ⟨A, hA⟩ := q_surj (h₂⁻¹ * h₁)
  have hmul : ∀ v : E6, (chartAtP h₁).symm.trans (chartAtP h₂) v =
      toFun0 (q (A * inv0SL v)) := by
    intro v
    change chartAtP h₂ ((chartAtP h₁).symm v) = _
    rw [chartAtP_symm, chartAtP_apply, ← mul_assoc, ← hA, map_mul]
  have hre : ((A.1 * inv0Mat v₀) 0 0).re ≠ 0 := by
    have hqeq : q (A * inv0SL v₀) ∈ U0 := by
      rw [map_mul, hA, mul_assoc]; exact hmemU
    have := (mem_U0_iff (A * inv0SL v₀)).mp hqeq
    simpa [inv0SL_coe hv₀V] using this
  have hcd : ContDiffAt ℝ ∞ (fun v : E6 => toFun0 (q (A * inv0SL v))) v₀ := by
    refine contDiffAt_toFun0_of_mat (f := fun v => A.1 * inv0Mat v) ?_ ?_ hre
    · intro i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact (contDiffAt_const.mul (contDiffAt_inv0Mat_entry hv₀V 0 j)).add
        (contDiffAt_const.mul (contDiffAt_inv0Mat_entry hv₀V 1 j))
    · filter_upwards [isOpen_V0.mem_nhds hv₀V] with v hv
      change A.1 * (inv0SL v).1 = A.1 * inv0Mat v
      rw [inv0SL_coe hv]
  have hcd' : ContDiffAt ℝ ∞ (fun v : E6 => (chartAtP h₁).symm.trans (chartAtP h₂) v) v₀ :=
    hcd.congr_of_eventuallyEq (Filter.Eventually.of_forall hmul)
  exact hcd'.contDiffWithinAt

private lemma contMDiffMul_PSL2C : ContMDiffMul 𝓘(ℝ, E6) ∞ PSL2C := by
  have : IsManifold 𝓘(ℝ, E6) ∞ PSL2C := isManifold_PSL2C
  refine ⟨fun p => ?_⟩
  rcases p with ⟨x₀, y₀⟩
  rw [contMDiffAt_iff]
  refine ⟨continuous_mul.continuousAt, ?_⟩
  obtain ⟨B, hB⟩ := q_surj y₀
  let v₀ : E6 := ![1, 0, 0]
  have hv₀V : v₀ ∈ V0 := by simp [v₀, V0]
  have heq : ∀ q' : E6 × E6,
      chartAtP (x₀ * y₀) ((chartAtP x₀).symm q'.1 * (chartAtP y₀).symm q'.2) =
        toFun0 (q (B⁻¹ * inv0SL q'.1 * B * inv0SL q'.2)) := by
    intro q'
    rw [chartAtP_apply, chartAtP_symm, chartAtP_symm, mul_inv_rev, ← hB]
    have : (q B)⁻¹ * x₀⁻¹ * (x₀ * q (inv0SL q'.1) * (q B * q (inv0SL q'.2))) =
        q (B⁻¹ * inv0SL q'.1 * B * inv0SL q'.2) := by
      simp only [map_mul, map_inv]
      group
    exact congrArg toFun0 this
  have hcd : ContDiffAt ℝ ∞
      (fun q' : E6 × E6 => toFun0 (q (B⁻¹ * inv0SL q'.1 * B * inv0SL q'.2))) (v₀, v₀) := by
    refine contDiffAt_toFun0_of_mat
      (f := fun q' : E6 × E6 => (B⁻¹).1 * inv0Mat q'.1 * B.1 * inv0Mat q'.2) ?_ ?_ ?_
    · intro i j
      have h1 : ∀ a b, ContDiffAt ℝ ∞ (fun q' : E6 × E6 => inv0Mat q'.1 a b) (v₀, v₀) :=
        fun a b => (contDiffAt_inv0Mat_entry hv₀V a b).comp (v₀, v₀) contDiffAt_fst
      have h2 : ∀ a b, ContDiffAt ℝ ∞ (fun q' : E6 × E6 => inv0Mat q'.2 a b) (v₀, v₀) :=
        fun a b => (contDiffAt_inv0Mat_entry hv₀V a b).comp (v₀, v₀) contDiffAt_snd
      have hm1 : ∀ a b, ContDiffAt ℝ ∞
          (fun q' : E6 × E6 => ((B⁻¹).1 * inv0Mat q'.1) a b) (v₀, v₀) := fun a b => by
        have hfun : (fun q' : E6 × E6 => ((B⁻¹).1 * inv0Mat q'.1) a b) =
            (fun q' => (B⁻¹).1 a 0 * inv0Mat q'.1 0 b + (B⁻¹).1 a 1 * inv0Mat q'.1 1 b) := by
          ext q'; simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hfun]
        exact (contDiffAt_const.mul (h1 0 b)).add (contDiffAt_const.mul (h1 1 b))
      have hm2 : ∀ a b, ContDiffAt ℝ ∞
          (fun q' : E6 × E6 => ((B⁻¹).1 * inv0Mat q'.1 * B.1) a b) (v₀, v₀) := fun a b => by
        have hfun : (fun q' : E6 × E6 => ((B⁻¹).1 * inv0Mat q'.1 * B.1) a b) =
            (fun q' => ((B⁻¹).1 * inv0Mat q'.1) a 0 * B.1 0 b +
              ((B⁻¹).1 * inv0Mat q'.1) a 1 * B.1 1 b) := by
          ext q'; simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hfun]
        exact ((hm1 a 0).mul contDiffAt_const).add ((hm1 a 1).mul contDiffAt_const)
      have hfun : (fun q' : E6 × E6 => ((B⁻¹).1 * inv0Mat q'.1 * B.1 * inv0Mat q'.2) i j) =
          (fun q' => ((B⁻¹).1 * inv0Mat q'.1 * B.1) i 0 * inv0Mat q'.2 0 j +
            ((B⁻¹).1 * inv0Mat q'.1 * B.1) i 1 * inv0Mat q'.2 1 j) := by
        ext q'; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hfun]
      exact ((hm2 i 0).mul (h2 0 j)).add ((hm2 i 1).mul (h2 1 j))
    · have hnb : (V0 ×ˢ V0 : Set (E6 × E6)) ∈ 𝓝 (v₀, v₀) :=
        (isOpen_V0.prod isOpen_V0).mem_nhds ⟨hv₀V, hv₀V⟩
      filter_upwards [hnb] with q' hq'
      change (B⁻¹).1 * (inv0SL q'.1).1 * B.1 * (inv0SL q'.2).1 = _
      rw [inv0SL_coe hq'.1, inv0SL_coe hq'.2]
    · have hI : inv0Mat v₀ = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [inv0Mat, v₀]
      rw [hI, Matrix.mul_one, Matrix.mul_one]
      have hmul1 : (B⁻¹).1 * B.1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        change (B⁻¹ * B).1 = _
        rw [inv_mul_cancel]; rfl
      rw [hmul1]
      simp
  have hcd' : ContDiffAt ℝ ∞
      (fun q' : E6 × E6 =>
        chartAtP (x₀ * y₀) ((chartAtP x₀).symm q'.1 * (chartAtP y₀).symm q'.2))
      (chartAtP x₀ x₀, chartAtP y₀ y₀) := by
    rw [chartAtP_self, chartAtP_self]
    exact hcd.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  exact hcd'.contDiffWithinAt

private lemma lieGroup_PSL2C : LieGroup 𝓘(ℝ, E6) ∞ PSL2C := by
  have : ContMDiffMul 𝓘(ℝ, E6) ∞ PSL2C := contMDiffMul_PSL2C
  refine ⟨fun x₀ => ?_⟩
  rw [contMDiffAt_iff]
  refine ⟨continuous_inv.continuousAt, ?_⟩
  obtain ⟨A, hA⟩ := q_surj x₀
  let v₀ : E6 := ![1, 0, 0]
  have hv₀V : v₀ ∈ V0 := by simp [v₀, V0]
  have heq : ∀ v : E6,
      chartAtP x₀⁻¹ ((chartAtP x₀).symm v)⁻¹ = toFun0 (q (A * (inv0SL v)⁻¹ * A⁻¹)) := by
    intro v
    rw [chartAtP_apply, chartAtP_symm, inv_inv, mul_inv_rev, ← hA]
    have : q A * ((q (inv0SL v))⁻¹ * (q A)⁻¹) = q (A * (inv0SL v)⁻¹ * A⁻¹) := by
      simp only [map_mul, map_inv]
      group
    exact congrArg toFun0 this
  have hcd : ContDiffAt ℝ ∞
      (fun v : E6 => toFun0 (q (A * (inv0SL v)⁻¹ * A⁻¹))) v₀ := by
    let invMat (v : E6) : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(1 + v 1 * v 2) / v 0, -v 1; -v 2, v 0]
    refine contDiffAt_toFun0_of_mat
      (f := fun v : E6 => A.1 * invMat v * (A⁻¹).1) ?_ ?_ ?_
    · intro i j
      have hinv : ∀ a b, ContDiffAt ℝ ∞ (fun v : E6 => invMat v a b) v₀ := fun a b => by
        fin_cases a <;> fin_cases b <;> dsimp [invMat]
        · exact contDiffAt_inv0Mat_entry hv₀V 1 1
        · exact (contDiffAt_inv0Mat_entry hv₀V 0 1).neg
        · exact (contDiffAt_inv0Mat_entry hv₀V 1 0).neg
        · exact contDiffAt_inv0Mat_entry hv₀V 0 0
      have hm1 : ∀ a b, ContDiffAt ℝ ∞ (fun v : E6 => (A.1 * invMat v) a b) v₀ := fun a b => by
        have hfun : (fun v : E6 => (A.1 * invMat v) a b) =
            (fun v => A.1 a 0 * invMat v 0 b + A.1 a 1 * invMat v 1 b) := by
          ext v; simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hfun]
        exact (contDiffAt_const.mul (hinv 0 b)).add (contDiffAt_const.mul (hinv 1 b))
      have hfun : (fun v : E6 => (A.1 * invMat v * (A⁻¹).1) i j) =
          (fun v => (A.1 * invMat v) i 0 * (A⁻¹).1 0 j + (A.1 * invMat v) i 1 * (A⁻¹).1 1 j) := by
        ext v; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hfun]
      exact ((hm1 i 0).mul contDiffAt_const).add ((hm1 i 1).mul contDiffAt_const)
    · filter_upwards [isOpen_V0.mem_nhds hv₀V] with v hv
      change A.1 * ((inv0SL v)⁻¹).1 * (A⁻¹).1 = A.1 * invMat v * (A⁻¹).1
      congr 2
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl_inv_00, sl_inv_01, sl_inv_10, sl_inv_11, inv0SL_coe hv, inv0Mat, invMat]
    · have hI : invMat v₀ = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [invMat, v₀]
      rw [hI, Matrix.mul_one]
      have hmul1 : A.1 * (A⁻¹).1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        change (A * A⁻¹).1 = _
        rw [mul_inv_cancel]; rfl
      rw [hmul1]
      simp
  have hcd' : ContDiffAt ℝ ∞
      (fun v : E6 => chartAtP x₀⁻¹ ((chartAtP x₀).symm v)⁻¹) (chartAtP x₀ x₀) := by
    rw [chartAtP_self]
    exact hcd.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  exact hcd'.contDiffWithinAt

/-! ### Section 4: `Γ = PSL(2, ℤ[i])` is an Infinite Lattice in `PSL(2, ℂ)` -/

private def zToC : GaussianInt →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * Complex.I
  map_one' := by simp
  map_mul' a b := by
    rcases a with ⟨ar, ai⟩; rcases b with ⟨br, bi⟩
    change ((ar * br + -1 * ai * bi : ℤ) : ℂ) + ((ar * bi + ai * br : ℤ) : ℂ) * Complex.I = _
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  map_zero' := by simp
  map_add' a b := by
    rcases a with ⟨ar, ai⟩; rcases b with ⟨br, bi⟩
    change ((ar + br : ℤ) : ℂ) + ((ai + bi : ℤ) : ℂ) * Complex.I = _
    push_cast
    ring

private lemma zToC_re (z : GaussianInt) : (zToC z).re = (z.re : ℝ) := by
  simp [zToC]

private lemma zToC_im (z : GaussianInt) : (zToC z).im = (z.im : ℝ) := by
  simp [zToC]

private lemma norm_zToC_sq (z : GaussianInt) : ‖zToC z‖ ^ 2 = (z.norm : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply, zToC_re, zToC_im, Zsqrtd.norm]
  push_cast
  ring

private def SL2Zi : Subgroup SL2C where
  carrier := {g | ∀ i j, ∃ z : GaussianInt, g.1 i j = zToC z}
  one_mem' i j := by
    fin_cases i <;> fin_cases j
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  mul_mem' {a b} ha hb i j := by
    obtain ⟨a0, ha0⟩ := ha i 0
    obtain ⟨a1, ha1⟩ := ha i 1
    obtain ⟨b0, hb0⟩ := hb 0 j
    obtain ⟨b1, hb1⟩ := hb 1 j
    refine ⟨a0 * b0 + a1 * b1, ?_⟩
    rw [sl_mul_apply, ha0, ha1, hb0, hb1, map_add, map_mul, map_mul]
  inv_mem' {a} ha i j := by
    fin_cases i <;> fin_cases j
    · obtain ⟨z, hz⟩ := ha 1 1; exact ⟨z, by change (a⁻¹ : SL2C).1 0 0 = _; rw [sl_inv_00, hz]⟩
    · obtain ⟨z, hz⟩ := ha 0 1
      exact ⟨-z, by change (a⁻¹ : SL2C).1 0 1 = _; rw [sl_inv_01, hz, map_neg]⟩
    · obtain ⟨z, hz⟩ := ha 1 0
      exact ⟨-z, by change (a⁻¹ : SL2C).1 1 0 = _; rw [sl_inv_10, hz, map_neg]⟩
    · obtain ⟨z, hz⟩ := ha 0 0; exact ⟨z, by change (a⁻¹ : SL2C).1 1 1 = _; rw [sl_inv_11, hz]⟩

private def GammaP : Subgroup PSL2C := SL2Zi.map q

private lemma negI_mem_SL2Zi : negI ∈ SL2Zi := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [negI, mkSL_coe]
  · exact ⟨-1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨-1, by simp⟩

private lemma sl_eq_one_of_mem_SL2Zi {g : SL2C} (hg : g ∈ SL2Zi) (hd : slDist g 1 < 1 / 2) :
    g = 1 := by
  have hent : ∀ i j, g.1 i j = (1 : SL2C).1 i j := fun i j => by
    obtain ⟨z, hz⟩ := hg i j
    have hnorm : ‖g.1 i j - (1 : SL2C).1 i j‖ < 1 / 2 :=
      lt_of_le_of_lt (sl_entry_norm_sub_le g 1 i j) hd
    let w : GaussianInt := if i = j then z - 1 else z
    have hw : g.1 i j - (1 : SL2C).1 i j = zToC w := by
      dsimp [w]
      fin_cases i <;> fin_cases j
      · change g.1 0 0 - (1 : SL2C).1 0 0 = zToC (if (0 : Fin 2) = 0 then z - 1 else z)
        have hz' : g.1 0 0 = zToC z := hz
        simp [hz']
      · change g.1 0 1 - (1 : SL2C).1 0 1 = zToC (if (0 : Fin 2) = 1 then z - 1 else z)
        have hz' : g.1 0 1 = zToC z := hz
        simp [hz']
      · change g.1 1 0 - (1 : SL2C).1 1 0 = zToC (if (1 : Fin 2) = 0 then z - 1 else z)
        have hz' : g.1 1 0 = zToC z := hz
        simp [hz']
      · change g.1 1 1 - (1 : SL2C).1 1 1 = zToC (if (1 : Fin 2) = 1 then z - 1 else z)
        have hz' : g.1 1 1 = zToC z := hz
        simp [hz']
    rw [hw] at hnorm
    have hsq : (w.norm : ℝ) < 1 / 4 := by
      rw [← norm_zToC_sq]
      nlinarith [norm_nonneg (zToC w)]
    have hwn : w.norm = 0 := by
      have h0 : 0 ≤ w.norm := GaussianInt.norm_nonneg w
      have hlt1 : (w.norm : ℝ) < 1 := by linarith
      have : w.norm < 1 := by exact_mod_cast hlt1
      omega
    have hw0 : w = 0 := GaussianInt.norm_eq_zero.mp hwn
    rw [hw0, map_zero] at hw
    exact sub_eq_zero.mp hw
  exact sl_ext (hent 0 0) (hent 0 1) (hent 1 0) (hent 1 1)

private lemma discrete_GammaP : DiscreteTopology GammaP := by
  apply discreteTopology_of_isOpen_singleton_one
  let U : Set SL2C := {g | slDist g 1 < 1 / 2}
  have hU : IsOpen U := isOpen_lt (continuous_slDist_left 1) continuous_const
  rw [isOpen_induced_iff]
  refine ⟨q '' U, isOpenMap_q _ hU, ?_⟩
  ext ⟨x, hx⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
  constructor
  · rintro ⟨g, hgU, hqg⟩
    rcases hx with ⟨γ, hγ, hqγ⟩
    rcases (q_eq_iff g γ).mp (hqg.trans hqγ.symm) with rfl | rfl
    · rw [← hqg, sl_eq_one_of_mem_SL2Zi hγ hgU, map_one]; rfl
    · rw [← hqg, sl_eq_one_of_mem_SL2Zi (SL2Zi.mul_mem negI_mem_SL2Zi hγ) hgU, map_one]; rfl
  · intro hx1
    change x = 1 at hx1
    rw [hx1]
    exact ⟨1, by simp [U, slDist], map_one q⟩

private lemma infinite_GammaP : Set.Infinite (GammaP : Set PSL2C) := by
  let f : ℕ → PSL2C := fun n => q (e12 (n : ℂ))
  have hf_mem : ∀ n, f n ∈ (GammaP : Set PSL2C) := fun n => by
    refine ⟨e12 (n : ℂ), ?_, rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e12, mkSL_coe]
    · exact ⟨1, by simp⟩
    · exact ⟨⟨(n : ℤ), 0⟩, by simp [zToC]⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  have hf_inj : Function.Injective f := by
    intro m n hmn
    rcases (q_eq_iff _ _).mp hmn with h1 | h2
    · have h01 := congrArg (fun g : SL2C => g.1 0 1) h1
      simp [e12, mkSL_coe] at h01
      exact_mod_cast h01
    · have h00 := congrArg (fun g : SL2C => g.1 0 0) h2
      rw [negI_mul_apply] at h00
      simp [e12, mkSL_coe] at h00
      norm_num at h00
  exact (Set.infinite_range_of_injective hf_inj).mono (by rintro _ ⟨n, rfl⟩; exact hf_mem n)

/-! #### Iwasawa coordinates & finite covolume of `GammaP` -/

private noncomputable def htSL (g : SL2C) : ℝ :=
  (‖g.1 1 0‖ ^ 2 + ‖g.1 1 1‖ ^ 2)⁻¹

private lemma htSL_denom_pos (g : SL2C) : 0 < ‖g.1 1 0‖ ^ 2 + ‖g.1 1 1‖ ^ 2 := by
  by_contra hle
  push Not at hle
  have h10 : g.1 1 0 = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖g.1 1 1‖]) (sq_nonneg _)))
  have h11 : g.1 1 1 = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖g.1 1 0‖]) (sq_nonneg _)))
  have hd := sl_det g
  rw [h10, h11] at hd
  norm_num at hd

private lemma htSL_pos (g : SL2C) : 0 < htSL g :=
  inv_pos.mpr (htSL_denom_pos g)

private noncomputable def zSL (g : SL2C) : ℂ :=
  (g.1 0 0 * star (g.1 1 0) + g.1 0 1 * star (g.1 1 1)) * (htSL g : ℂ)

private lemma htSL_negI (g : SL2C) : htSL (negI * g) = htSL g := by
  simp [htSL, negI_mul_apply]

private lemma zSL_negI (g : SL2C) : zSL (negI * g) = zSL g := by
  simp [zSL, htSL_negI, negI_mul_apply]

private noncomputable def htP : PSL2C → ℝ :=
  Quotient.lift htSL <| by
    intro a b hab
    rcases (q_eq_iff a b).mp (Quotient.sound hab) with rfl | rfl
    · rfl
    · exact htSL_negI b

private noncomputable def zP : PSL2C → ℂ :=
  Quotient.lift zSL <| by
    intro a b hab
    rcases (q_eq_iff a b).mp (Quotient.sound hab) with rfl | rfl
    · rfl
    · exact zSL_negI b

private lemma continuous_htP : Continuous htP := by
  apply continuous_quot_lift
  refine (((continuous_sl_entry 1 0).norm.pow 2).add
    ((continuous_sl_entry 1 1).norm.pow 2)).inv₀ (fun g => ne_of_gt (htSL_denom_pos g))

private lemma continuous_zP : Continuous zP := by
  apply continuous_quot_lift
  refine ((((continuous_sl_entry 0 0).mul (continuous_star.comp (continuous_sl_entry 1 0))).add
    ((continuous_sl_entry 0 1).mul (continuous_star.comp (continuous_sl_entry 1 1)))).mul
    (Complex.continuous_ofReal.comp (continuous_htP.comp continuous_q)))

private lemma htSL_e12_mul (w : ℂ) (g : SL2C) : htSL (e12 w * g) = htSL g := by
  simp [htSL, sl_mul_apply, e12, mkSL_coe]

private lemma zSL_e12_mul (w : ℂ) (g : SL2C) : zSL (e12 w * g) = zSL g + w := by
  unfold zSL
  rw [htSL_e12_mul, sl_mul_apply, sl_mul_apply, sl_mul_apply, sl_mul_apply]
  have hden : g.1 1 0 * star (g.1 1 0) + g.1 1 1 * star (g.1 1 1) =
      ((‖g.1 1 0‖ ^ 2 + ‖g.1 1 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [complex_mul_star, complex_mul_star, Complex.ofReal_add]
  have hmul : ((‖g.1 1 0‖ ^ 2 + ‖g.1 1 1‖ ^ 2 : ℝ) : ℂ) * (htSL g : ℂ) = 1 := by
    unfold htSL
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (htSL_denom_pos g)), Complex.ofReal_one]
  simp only [e12, mkSL_coe, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, zero_add]
  calc ((g.1 0 0 + w * g.1 1 0) * star (g.1 1 0) + (g.1 0 1 + w * g.1 1 1) * star (g.1 1 1)) *
          (htSL g : ℂ)
      = (g.1 0 0 * star (g.1 1 0) + g.1 0 1 * star (g.1 1 1)) * (htSL g : ℂ) +
          w * ((g.1 1 0 * star (g.1 1 0) + g.1 1 1 * star (g.1 1 1)) * (htSL g : ℂ)) := by ring
    _ = (g.1 0 0 * star (g.1 1 0) + g.1 0 1 * star (g.1 1 1)) * (htSL g : ℂ) + w := by
        rw [hden, hmul, mul_one]

private lemma htSL_diag_mul {r : ℝ} (hr : 0 < r) (g : SL2C) :
    htSL (diagSL (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne') * g) = r ^ 2 * htSL g := by
  unfold htSL
  rw [sl_mul_apply, sl_mul_apply]
  simp only [diagSL, mkSL_coe, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow, inv_pow]
  rw [← mul_add, mul_inv, inv_inv]

private lemma zSL_diag_mul {r : ℝ} (hr : 0 < r) (g : SL2C) :
    zSL (diagSL (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne') * g) = ((r ^ 2 : ℝ) : ℂ) * zSL g := by
  unfold zSL
  rw [htSL_diag_mul hr g, sl_mul_apply, sl_mul_apply, sl_mul_apply, sl_mul_apply]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [diagSL, mkSL_coe, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add,
    star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_pow]
  field_simp [hrc]

private lemma htSL_mul_formula (γ g : SL2C) :
    htSL (γ * g) =
      htSL g / (‖γ.1 1 0 * zSL g + γ.1 1 1‖ ^ 2 + ‖γ.1 1 0‖ ^ 2 * (htSL g) ^ 2) := by
  set t := htSL g
  set z := zSL g
  have ht : 0 < t := htSL_pos g
  have hden : ‖g.1 1 0‖ ^ 2 + ‖g.1 1 1‖ ^ 2 = t⁻¹ := by
    dsimp [t, htSL]; rw [inv_inv]
  have hkey : (‖(γ * g).1 1 0‖ ^ 2 + ‖(γ * g).1 1 1‖ ^ 2) * t =
      ‖γ.1 1 0 * z + γ.1 1 1‖ ^ 2 + ‖γ.1 1 0‖ ^ 2 * t ^ 2 := by
    have hdet := sl_det g
    -- Algebraic identity in terms of entries of g and γ:
    -- Let c = γ 1 0, d = γ 1 1, a0 = g 0 0, b0 = g 0 1, c0 = g 1 0, d0 = g 1 1.
    -- Use Complex.sq_norm and Complex.normSq_apply!
    set c := γ.1 1 0; set d := γ.1 1 1
    set a0 := g.1 0 0; set b0 := g.1 0 1; set c0 := g.1 1 0; set d0 := g.1 1 1
    have hc_eq : (γ * g).1 1 0 = c * a0 + d * c0 := sl_mul_apply γ g 1 0
    have hd_eq : (γ * g).1 1 1 = c * b0 + d * d0 := sl_mul_apply γ g 1 1
    rw [hc_eq, hd_eq]
    -- Use `u * star u = (‖u‖^2 : ℂ)` to verify in ℂ!
    apply Complex.ofReal_injective
    have hnorm : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := fun w => (complex_mul_star w).symm
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, hnorm]
    have hdenC : c0 * star c0 + d0 * star d0 = (t : ℂ)⁻¹ := by
      have h1 := congrArg (fun r : ℝ => (r : ℂ)) hden
      simpa [Complex.ofReal_add, Complex.ofReal_inv, hnorm] using h1
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hcd1 : (c0 * star c0 + d0 * star d0) * (t : ℂ) = 1 := by
      rw [hdenC, inv_mul_cancel₀ htC]
    have hz : z = (a0 * star c0 + b0 * star d0) * (t : ℂ) := rfl
    have hzstar : star z = (star a0 * c0 + star b0 * d0) * (t : ℂ) := by
      rw [hz, star_mul', star_add, star_mul', star_mul', star_star, star_star, star_ofReal_C]
    have hdetS : star a0 * star d0 - star b0 * star c0 = 1 := by
      have := congrArg star hdet
      simpa only [star_sub, star_mul', star_one] using this
    -- Lagrange identity: (|a0|²+|b0|²)(|c0|²+|d0|²) - |a0 c0* + b0 d0*|² = |a0 d0 - b0 c0|² = 1!
    have hlag : (a0 * star a0 + b0 * star b0) * (c0 * star c0 + d0 * star d0) -
        (a0 * star c0 + b0 * star d0) * (star a0 * c0 + star b0 * d0) = 1 := by
      calc (a0 * star a0 + b0 * star b0) * (c0 * star c0 + d0 * star d0) -
            (a0 * star c0 + b0 * star d0) * (star a0 * c0 + star b0 * d0)
          = (a0 * d0 - b0 * c0) * (star a0 * star d0 - star b0 * star c0) := by ring
        _ = 1 * 1 := by rw [hdet, hdetS]
        _ = 1 := one_mul 1
    simp only [star_add, star_mul']
    rw [hzstar, hz]
    have hA : (a0 * star a0 + b0 * star b0) * (t : ℂ) =
        (a0 * star c0 + b0 * star d0) * (star a0 * c0 + star b0 * d0) * (t : ℂ) ^ 2 +
          (t : ℂ) ^ 2 := by
      calc (a0 * star a0 + b0 * star b0) * (t : ℂ)
          = (a0 * star a0 + b0 * star b0) * ((c0 * star c0 + d0 * star d0) * (t : ℂ)) *
              (t : ℂ) := by
            rw [hcd1, mul_one]
        _ = ((a0 * star a0 + b0 * star b0) * (c0 * star c0 + d0 * star d0)) * (t : ℂ) ^ 2 := by ring
        _ = ((a0 * star c0 + b0 * star d0) * (star a0 * c0 + star b0 * d0) + 1) * (t : ℂ) ^ 2 := by
            linear_combination (t : ℂ) ^ 2 * hlag
        _ = (a0 * star c0 + b0 * star d0) * (star a0 * c0 + star b0 * d0) * (t : ℂ) ^ 2 +
            (t : ℂ) ^ 2 := by ring
    linear_combination
      c * star c * hA + d * star d * hcd1
  unfold htSL
  rw [eq_div_iff (by
    have hpos := htSL_denom_pos (γ * g)
    have : 0 < (‖(γ * g).1 1 0‖ ^ 2 + ‖(γ * g).1 1 1‖ ^ 2) * t := mul_pos hpos ht
    linarith [hkey])]
  change (‖(γ * g).1 1 0‖ ^ 2 + ‖(γ * g).1 1 1‖ ^ 2)⁻¹ * _ = t
  rw [← hkey, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (htSL_denom_pos (γ * g))), one_mul]

private lemma sl_iwasawa_repr (g : SL2C) :
    let t := htSL g
    let s := Real.sqrt t
    let α := (s : ℂ) * star (g.1 1 1)
    let β := -((s : ℂ) * star (g.1 1 0))
    ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
      g = e12 (zSL g) *
        diagSL (s : ℂ) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (htSL_pos g)).ne') *
        mkSL α β (-star β) (star α) (by
          have h1 : α * star α + β * star β = 1 := by
            rw [complex_mul_star, complex_mul_star, ← Complex.ofReal_add]
            have hsq : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
              dsimp [α, β, s, t]
              simp only [norm_neg, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_conj,
                mul_pow, Real.sq_sqrt (htSL_pos g).le]
              rw [← mul_add, add_comm]
              exact inv_mul_cancel₀ (ne_of_gt (htSL_denom_pos g))
            rw [hsq, Complex.ofReal_one]
          linear_combination h1) := by
  intro t s α β
  have ht : 0 < t := htSL_pos g
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hs2C : (s : ℂ) * (s : ℂ) = (t : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, hs2]
  have hnorm1 : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    dsimp [α, β]
    simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
      Complex.norm_conj, mul_pow, hs2]
    rw [← mul_add, add_comm]
    exact inv_mul_cancel₀ (ne_of_gt (htSL_denom_pos g))
  refine ⟨hnorm1, ?_⟩
  have hdet := sl_det g
  have hcd1 : (g.1 1 0 * star (g.1 1 0) + g.1 1 1 * star (g.1 1 1)) * (t : ℂ) = 1 := by
    rw [complex_mul_star, complex_mul_star, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    dsimp [t, htSL]
    rw [mul_inv_cancel₀ (ne_of_gt (htSL_denom_pos g)), Complex.ofReal_one]
  have hα : α = (s : ℂ) * star (g.1 1 1) := rfl
  have hβ : β = -((s : ℂ) * star (g.1 1 0)) := rfl
  have hstα : star α = (s : ℂ) * g.1 1 1 := by
    rw [hα, star_mul', star_star, star_ofReal_C, mul_comm]
  have hstβ : -star β = (s : ℂ) * g.1 1 0 := by
    rw [hβ, star_neg, neg_neg, star_mul', star_star, star_ofReal_C, mul_comm]
  have hz : zSL g = (g.1 0 0 * star (g.1 1 0) + g.1 0 1 * star (g.1 1 1)) * (t : ℂ) := rfl
  apply sl_ext <;>
    simp only [sl_mul_apply, e12, diagSL, mkSL_coe, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, mul_zero, one_mul, add_zero, zero_add]
  · rw [hα, hstβ, hz]
    have h2 : (g.1 0 0 * star (g.1 1 0) + g.1 0 1 * star (g.1 1 1)) * (t : ℂ) * (s : ℂ)⁻¹ *
        ((s : ℂ) * g.1 1 0) =
        (g.1 0 0 * star (g.1 1 0) + g.1 0 1 * star (g.1 1 1)) * (t : ℂ) * g.1 1 0 := by
      field_simp [hsC]
    rw [h2]
    linear_combination -star (g.1 1 1) * hs2C - g.1 0 0 * hcd1 + (t : ℂ) * star (g.1 1 1) * hdet
  · rw [hβ, hstα, hz]
    have h2 : (g.1 0 0 * star (g.1 1 0) + g.1 0 1 * star (g.1 1 1)) * (t : ℂ) * (s : ℂ)⁻¹ *
        ((s : ℂ) * g.1 1 1) =
        (g.1 0 0 * star (g.1 1 0) + g.1 0 1 * star (g.1 1 1)) * (t : ℂ) * g.1 1 1 := by
      field_simp [hsC]
    rw [h2]
    linear_combination star (g.1 1 0) * hs2C - g.1 0 1 * hcd1 - (t : ℂ) * star (g.1 1 0) * hdet
  · rw [hstβ]; field_simp [hsC]
  · rw [hstα]; field_simp [hsC]

private def F0_P : Set PSL2C :=
  {x | |(zP x).re| ≤ 1 / 2 ∧ |(zP x).im| ≤ 1 / 2 ∧ 1 / Real.sqrt 2 ≤ htP x}

private lemma isClosed_F0_P : IsClosed F0_P := by
  refine (isClosed_le (Complex.continuous_re.comp continuous_zP).abs continuous_const).inter
    ((isClosed_le (Complex.continuous_im.comp continuous_zP).abs continuous_const).inter
    (isClosed_le continuous_const continuous_htP))

private lemma gamma_covers_F0_P : ∀ x : PSL2C, ∃ γ ∈ GammaP, γ * x ∈ F0_P := by
  intro x
  obtain ⟨g, rfl⟩ := q_surj x
  set z := zSL g
  set t := htSL g
  have ht : 0 < t := htSL_pos g
  let Q : GaussianInt × GaussianInt → ℝ :=
    fun p => ‖zToC p.1 * z + zToC p.2‖ ^ 2 + ‖zToC p.1‖ ^ 2 * t ^ 2
  let S : Set (GaussianInt × GaussianInt) := {p | p ≠ (0, 0) ∧ Q p ≤ 1}
  have hS_ne : S.Nonempty := ⟨(0, 1), by simp, by simp [Q]⟩
  have hS_fin : S.Finite := by
    have hbound : S ⊆ {p : GaussianInt × GaussianInt |
        |p.1.re| ≤ Nat.ceil (t⁻¹) ∧ |p.1.im| ≤ Nat.ceil (t⁻¹) ∧
        |p.2.re| ≤ Nat.ceil (1 + t⁻¹ * ‖z‖) ∧ |p.2.im| ≤ Nat.ceil (1 + t⁻¹ * ‖z‖)} := by
      rintro ⟨c, d⟩ ⟨_, hQ⟩
      have hc_sq : ‖zToC c‖ ^ 2 * t ^ 2 ≤ 1 := by linarith [sq_nonneg ‖zToC c * z + zToC d‖]
      have hc : ‖zToC c‖ ≤ t⁻¹ := by
        have h1 : (‖zToC c‖ * t) ^ 2 ≤ 1 ^ 2 := by nlinarith [hc_sq]
        have h2 : ‖zToC c‖ * t ≤ 1 := by nlinarith [mul_nonneg (norm_nonneg (zToC c)) ht.le]
        rwa [← le_div_iff₀ ht, one_div] at h2
      have hcd : ‖zToC c * z + zToC d‖ ≤ 1 := by
        have h1 : ‖zToC c * z + zToC d‖ ^ 2 ≤ 1 := by
          linarith [mul_nonneg (sq_nonneg ‖zToC c‖) (sq_nonneg t)]
        nlinarith [norm_nonneg (zToC c * z + zToC d)]
      have hd : ‖zToC d‖ ≤ 1 + t⁻¹ * ‖z‖ := by
        calc ‖zToC d‖ = ‖(zToC c * z + zToC d) - zToC c * z‖ := by ring_nf
          _ ≤ ‖zToC c * z + zToC d‖ + ‖zToC c * z‖ := norm_sub_le _ _
          _ = ‖zToC c * z + zToC d‖ + ‖zToC c‖ * ‖z‖ := by rw [norm_mul]
          _ ≤ 1 + t⁻¹ * ‖z‖ := by nlinarith [norm_nonneg z]
      have hre_le : ∀ w : GaussianInt, |(w.re : ℝ)| ≤ ‖zToC w‖ := fun w => by
        rw [← zToC_re]; exact Complex.abs_re_le_norm _
      have him_le : ∀ w : GaussianInt, |(w.im : ℝ)| ≤ ‖zToC w‖ := fun w => by
        rw [← zToC_im]; exact Complex.abs_im_le_norm _
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact_mod_cast (hre_le c).trans (hc.trans (Nat.le_ceil _))
      · exact_mod_cast (him_le c).trans (hc.trans (Nat.le_ceil _))
      · exact_mod_cast (hre_le d).trans (hd.trans (Nat.le_ceil _))
      · exact_mod_cast (him_le d).trans (hd.trans (Nat.le_ceil _))
    let N1 : ℤ := Nat.ceil (t⁻¹)
    let N2 : ℤ := Nat.ceil (1 + t⁻¹ * ‖z‖)
    let F1 : Finset GaussianInt :=
      (Finset.Icc (-N1) N1 ×ˢ Finset.Icc (-N1) N1).image (fun p => ⟨p.1, p.2⟩)
    let F2 : Finset GaussianInt :=
      (Finset.Icc (-N2) N2 ×ˢ Finset.Icc (-N2) N2).image (fun p => ⟨p.1, p.2⟩)
    refine ((F1 ×ˢ F2).finite_toSet).subset (hbound.trans ?_)
    rintro ⟨c, d⟩ ⟨hc1, hc2, hd1, hd2⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_image,
      Finset.mem_product, Finset.mem_Icc, F1, F2, N1, N2]
    exact ⟨⟨(c.re, c.im), ⟨abs_le.mp hc1, abs_le.mp hc2⟩, by cases c; rfl⟩,
      ⟨(d.re, d.im), ⟨abs_le.mp hd1, abs_le.mp hd2⟩, by cases d; rfl⟩⟩
  obtain ⟨⟨c₀, d₀⟩, hmem₀', hmin₀'⟩ :=
    hS_fin.toFinset.exists_min_image Q (by simpa [Set.Finite.mem_toFinset] using hS_ne)
  have hmem₀ : (c₀, d₀) ∈ S := (Set.Finite.mem_toFinset hS_fin).mp hmem₀'
  have hmin₀ : ∀ p ∈ S, Q (c₀, d₀) ≤ Q p := fun p hp =>
    hmin₀' p ((Set.Finite.mem_toFinset hS_fin).mpr hp)
  let u := EuclideanDomain.gcd c₀ d₀
  have hu0 : u ≠ 0 := by
    intro hu
    apply hmem₀.1
    exact Prod.ext (EuclideanDomain.gcd_eq_zero_iff.mp hu).1
      (EuclideanDomain.gcd_eq_zero_iff.mp hu).2
  obtain ⟨c₁, hc₁⟩ := EuclideanDomain.gcd_dvd_left c₀ d₀
  obtain ⟨d₁, hd₁⟩ := EuclideanDomain.gcd_dvd_right c₀ d₀
  have hbez : u = c₀ * EuclideanDomain.gcdA c₀ d₀ + d₀ * EuclideanDomain.gcdB c₀ d₀ :=
    EuclideanDomain.gcd_eq_gcd_ab c₀ d₀
  let a₁ := EuclideanDomain.gcdB c₀ d₀
  let b₁ := -(EuclideanDomain.gcdA c₀ d₀)
  have hdet1 : a₁ * d₁ - b₁ * c₁ = 1 := by
    apply mul_left_cancel₀ hu0
    calc u * (a₁ * d₁ - b₁ * c₁) = (u * c₁) * (-b₁) + (u * d₁) * a₁ := by ring
      _ = c₀ * EuclideanDomain.gcdA c₀ d₀ + d₀ * EuclideanDomain.gcdB c₀ d₀ := by
        rw [← hc₁, ← hd₁]; dsimp [a₁, b₁]; ring
      _ = u := hbez.symm
      _ = u * 1 := (mul_one u).symm
  have hQ_c1 : Q (c₁, d₁) ≤ Q (c₀, d₀) := by
    have hQu : Q (c₀, d₀) = ‖zToC u‖ ^ 2 * Q (c₁, d₁) := by
      have hcu : zToC c₀ = zToC u * zToC c₁ := by rw [hc₁, map_mul]
      have hdu : zToC d₀ = zToC u * zToC d₁ := by rw [hd₁, map_mul]
      dsimp [Q]
      rw [hcu, hdu]
      have : zToC u * zToC c₁ * z + zToC u * zToC d₁ = zToC u * (zToC c₁ * z + zToC d₁) := by ring
      rw [this, norm_mul, norm_mul, mul_pow, mul_pow]
      ring
    have hu_ge1 : (1 : ℝ) ≤ ‖zToC u‖ ^ 2 := by
      rw [norm_zToC_sq]
      have : 0 < u.norm := GaussianInt.norm_pos.mpr hu0
      exact_mod_cast this
    have hQnn : 0 ≤ Q (c₁, d₁) := by dsimp [Q]; positivity
    nlinarith
  let γ₁ : SL2C := mkSL (zToC a₁) (zToC b₁) (zToC c₁) (zToC d₁) (by
    rw [← map_mul, ← map_mul, ← map_sub, hdet1, map_one])
  have hγ₁_mem : γ₁ ∈ SL2Zi := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [γ₁, mkSL_coe]
  have hmax : ∀ γ ∈ SL2Zi, htSL (γ * g) ≤ htSL (γ₁ * g) := by
    intro γ hγ
    obtain ⟨c, hc⟩ := hγ 1 0
    obtain ⟨d, hd⟩ := hγ 1 1
    have hne : (c, d) ≠ (0, 0) := by
      intro h0
      have hc0 : c = 0 := congrArg Prod.fst h0
      have hd0 : d = 0 := congrArg Prod.snd h0
      have hdet := sl_det γ
      rw [hc, hd, hc0, hd0, map_zero] at hdet
      norm_num at hdet
    have hQle : Q (c₁, d₁) ≤ Q (c, d) := by
      by_cases hQ1 : Q (c, d) ≤ 1
      · exact hQ_c1.trans (hmin₀ (c, d) ⟨hne, hQ1⟩)
      · push Not at hQ1
        exact (hQ_c1.trans hmem₀.2).trans hQ1.le
    rw [htSL_mul_formula γ g, htSL_mul_formula γ₁ g]
    have hQpos : 0 < Q (c₁, d₁) := by
      have : 0 < ‖zToC c₁ * z + zToC d₁‖ ^ 2 + ‖zToC c₁‖ ^ 2 * t ^ 2 := by
        by_contra hle; push Not at hle
        have hc10 : zToC c₁ = 0 := by
          have : ‖zToC c₁‖ ^ 2 * t ^ 2 ≤ 0 := by linarith [sq_nonneg ‖zToC c₁ * z + zToC d₁‖]
          have : ‖zToC c₁‖ ^ 2 = 0 := le_antisymm
            (nonpos_of_mul_nonpos_left this (sq_pos_of_pos ht)) (sq_nonneg _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        have hd10 : zToC d₁ = 0 := by
          have : ‖zToC c₁ * z + zToC d₁‖ ^ 2 ≤ 0 := by
            linarith [mul_nonneg (sq_nonneg ‖zToC c₁‖) (sq_nonneg t)]
          rw [hc10, zero_mul, zero_add] at this
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _)))
        have hdet := sl_det γ₁
        simp [γ₁, mkSL_coe, hc10, hd10] at hdet
      exact this
    have hγ_eq : ‖γ.1 1 0 * z + γ.1 1 1‖ ^ 2 + ‖γ.1 1 0‖ ^ 2 * t ^ 2 = Q (c, d) := by
      simp [Q, hc, hd]
    have hγ1_eq : ‖γ₁.1 1 0 * z + γ₁.1 1 1‖ ^ 2 + ‖γ₁.1 1 0‖ ^ 2 * t ^ 2 = Q (c₁, d₁) := by
      simp [Q, γ₁, mkSL_coe]
    rw [hγ_eq, hγ1_eq]
    exact div_le_div_of_nonneg_left ht.le hQpos hQle
  let g₁ := γ₁ * g
  let z₁ := zSL g₁
  let n : GaussianInt := ⟨-round z₁.re, -round z₁.im⟩
  let γ₂ := e12 (zToC n) * γ₁
  have hγ₂_mem : γ₂ ∈ SL2Zi := by
    refine SL2Zi.mul_mem ?_ hγ₁_mem
    intro i j; fin_cases i <;> fin_cases j <;> simp [e12, mkSL_coe]
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  let g₂ := γ₂ * g
  have hg₂_eq : g₂ = e12 (zToC n) * g₁ := by dsimp [g₂, γ₂, g₁]; rw [mul_assoc]
  have hre2 : |(zSL g₂).re| ≤ 1 / 2 := by
    rw [hg₂_eq, zSL_e12_mul, Complex.add_re, zToC_re]
    have := abs_sub_round z₁.re
    simpa [n, sub_eq_add_neg] using this
  have him2 : |(zSL g₂).im| ≤ 1 / 2 := by
    rw [hg₂_eq, zSL_e12_mul, Complex.add_im, zToC_im]
    have := abs_sub_round z₁.im
    simpa [n, sub_eq_add_neg] using this
  have hw_mem : wSL * γ₂ ∈ SL2Zi := by
    refine SL2Zi.mul_mem ?_ hγ₂_mem
    intro i j; fin_cases i <;> fin_cases j <;> simp [wSL, mkSL_coe]
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  have hht2 : 1 / Real.sqrt 2 ≤ htSL g₂ := by
    have hle : htSL (wSL * g₂) ≤ htSL g₂ := by
      have h1 : htSL (wSL * g₂) = htSL ((wSL * γ₂) * g) := by dsimp [g₂]; rw [← mul_assoc]
      have h2 : htSL g₂ = htSL g₁ := by rw [hg₂_eq, htSL_e12_mul]
      rw [h1, h2]
      exact hmax _ hw_mem
    rw [htSL_mul_formula wSL g₂] at hle
    simp only [wSL, mkSL_coe, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, add_zero, norm_one, one_pow] at hle
    have ht2pos : 0 < htSL g₂ := htSL_pos g₂
    have hden_pos : 0 < ‖zSL g₂‖ ^ 2 + (htSL g₂) ^ 2 := by positivity
    have hge1 : 1 ≤ ‖zSL g₂‖ ^ 2 + (htSL g₂) ^ 2 := by
      have hmul := (div_le_iff₀ hden_pos).mp hle
      nlinarith
    have hz_le : ‖zSL g₂‖ ^ 2 ≤ 1 / 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hr : (zSL g₂).re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_le.mp hre2]
      have hi : (zSL g₂).im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_le.mp him2]
      linarith
    have ht_sq : 1 / 2 ≤ (htSL g₂) ^ 2 := by linarith
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have hsq2 : (htSL g₂ * Real.sqrt 2) ^ 2 ≥ 1 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    nlinarith [mul_nonneg ht2pos.le (Real.sqrt_nonneg 2)]
  refine ⟨q γ₂, ⟨γ₂, hγ₂_mem, rfl⟩, ?_⟩
  rw [← map_mul]
  exact ⟨hre2, him2, hht2⟩

private def KP : Set PSL2C :=
  {x | 0 ≤ (zP x).re ∧ (zP x).re ≤ 2 ∧ 0 ≤ (zP x).im ∧ (zP x).im ≤ 2 ∧
    1 / Real.sqrt 2 ≤ htP x ∧ htP x ≤ Real.sqrt 2}

private lemma isCompact_KP : IsCompact KP := by
  let SU2 : Set (ℂ × ℂ) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}
  have hSU2_closed : IsClosed SU2 :=
    isClosed_eq (((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2))) continuous_const
  have hSU2_bdd : Bornology.IsBounded SU2 := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ × ℂ)]
    refine ⟨1, fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hp' : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 := hp
    have h1 : ‖p.1‖ ≤ 1 := by nlinarith [norm_nonneg p.1, sq_nonneg ‖p.2‖]
    have h2 : ‖p.2‖ ≤ 1 := by nlinarith [norm_nonneg p.2, sq_nonneg ‖p.1‖]
    exact max_le h1 h2
  have hSU2_comp : IsCompact SU2 := Metric.isCompact_of_isClosed_isBounded hSU2_closed hSU2_bdd
  let Box : Set (((ℝ × ℝ) × ℝ) × (ℂ × ℂ)) :=
    ((Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2) ×ˢ
      Set.Icc (1 / Real.sqrt 2) (Real.sqrt 2)) ×ˢ SU2
  have hBox_comp : IsCompact Box :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod hSU2_comp
  let Φ : (((ℝ × ℝ) × ℝ) × (ℂ × ℂ)) → PSL2C := fun d =>
    let x := d.1.1.1; let y := d.1.1.2; let t := d.1.2; let α := d.2.1; let β := d.2.2
    if h : 0 < t ∧ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 then
      q (e12 ((x : ℂ) + (y : ℂ) * Complex.I) *
        diagSL (Real.sqrt t : ℂ) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h.1).ne') *
        mkSL α β (-star β) (star α) (by
          have : α * star α + β * star β = 1 := by
            rw [complex_mul_star, complex_mul_star, ← Complex.ofReal_add, h.2, Complex.ofReal_one]
          linear_combination this))
    else 1
  have hΦ_cont : ContinuousOn Φ Box := by
    let ΦM : (((ℝ × ℝ) × ℝ) × (ℂ × ℂ)) → Matrix (Fin 2) (Fin 2) ℂ := fun d =>
      let z : ℂ := (d.1.1.1 : ℂ) + (d.1.1.2 : ℂ) * Complex.I
      let s : ℂ := (Real.sqrt d.1.2 : ℂ)
      let α := d.2.1; let β := d.2.2
      !![1, z; 0, 1] * !![s, 0; 0, s⁻¹] * !![α, β; -star β, star α]
    have hΦM_cont : ContinuousOn ΦM Box := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_matrix fun i j => ?_
      have hx : Continuous (fun d : Box => (d.1.1.1.1 : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))
      have hy : Continuous (fun d : Box => (d.1.1.1.2 : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))
      have hz : Continuous (fun d : Box => (d.1.1.1.1 : ℂ) + (d.1.1.1.2 : ℂ) * Complex.I) :=
        hx.add (hy.mul continuous_const)
      have hs : Continuous (fun d : Box => (Real.sqrt d.1.1.2 : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Real.continuous_sqrt.comp
            (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))
      have hs_ne : ∀ d : Box, (Real.sqrt d.1.1.2 : ℂ) ≠ 0 := fun d => by
        have ht : 0 < d.1.1.2 :=
          lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
            d.2.1.2.1
        exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
      have hα : Continuous (fun d : Box => d.1.2.1) :=
        continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
      have hβ : Continuous (fun d : Box => d.1.2.2) :=
        continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
      change Continuous (fun d : Box => ΦM d.1 i j)
      fin_cases i <;> fin_cases j <;>
        simp only [ΦM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      · exact ((continuous_const.mul hs).add (hz.mul continuous_const)).mul hα |>.add
          (((continuous_const.mul continuous_const).add (hz.mul (hs.inv₀ hs_ne))).mul
            (continuous_star.comp hβ).neg)
      · exact ((continuous_const.mul hs).add (hz.mul continuous_const)).mul hβ |>.add
          (((continuous_const.mul continuous_const).add (hz.mul (hs.inv₀ hs_ne))).mul
            (continuous_star.comp hα))
      · exact ((continuous_const.mul hs).add (continuous_const.mul continuous_const)).mul hα |>.add
          (((continuous_const.mul continuous_const).add (continuous_const.mul (hs.inv₀ hs_ne))).mul
            (continuous_star.comp hβ).neg)
      · exact ((continuous_const.mul hs).add (continuous_const.mul continuous_const)).mul hβ |>.add
          (((continuous_const.mul continuous_const).add (continuous_const.mul (hs.inv₀ hs_ne))).mul
            (continuous_star.comp hα))
    have hΦ_eq : ∀ d : Box, Φ d.1 = q ⟨ΦM d.1, by
        have ht : 0 < d.1.1.2 :=
          lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
            d.2.1.2.1
        have hsu : ‖d.1.2.1‖ ^ 2 + ‖d.1.2.2‖ ^ 2 = 1 := d.2.2
        have hsne : (Real.sqrt d.1.1.2 : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
        have h1 : d.1.2.1 * star d.1.2.1 + d.1.2.2 * star d.1.2.2 = 1 := by
          rw [complex_mul_star, complex_mul_star, ← Complex.ofReal_add, hsu, Complex.ofReal_one]
        simp only [ΦM, Matrix.det_mul, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [mul_inv_cancel₀ hsne]
        linear_combination h1⟩ := fun d => by
      have ht : 0 < d.1.1.2 :=
        lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
          d.2.1.2.1
      have hsu : ‖d.1.2.1‖ ^ 2 + ‖d.1.2.2‖ ^ 2 = 1 := d.2.2
      dsimp [Φ]
      rw [dif_pos ⟨ht, hsu⟩]
      congr 1
    rw [continuousOn_iff_continuous_domRestrict]
    have hcontSL : Continuous (fun d : Box => (⟨ΦM d.1, by
        have ht : 0 < d.1.1.2 :=
          lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
            d.2.1.2.1
        have hsu : ‖d.1.2.1‖ ^ 2 + ‖d.1.2.2‖ ^ 2 = 1 := d.2.2
        have hsne : (Real.sqrt d.1.1.2 : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
        have h1 : d.1.2.1 * star d.1.2.1 + d.1.2.2 * star d.1.2.2 = 1 := by
          rw [complex_mul_star, complex_mul_star, ← Complex.ofReal_add, hsu, Complex.ofReal_one]
        simp only [ΦM, Matrix.det_mul, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [mul_inv_cancel₀ hsne]
        linear_combination h1⟩ : SL2C)) :=
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hΦM_cont) _
    exact (continuous_q.comp hcontSL).congr (fun d => (hΦ_eq d).symm)
  have hKP_closed : IsClosed KP :=
    (isClosed_le continuous_const (Complex.continuous_re.comp continuous_zP)).inter
      ((isClosed_le (Complex.continuous_re.comp continuous_zP) continuous_const).inter
      ((isClosed_le continuous_const (Complex.continuous_im.comp continuous_zP)).inter
      ((isClosed_le (Complex.continuous_im.comp continuous_zP) continuous_const).inter
      ((isClosed_le continuous_const continuous_htP).inter
      (isClosed_le continuous_htP continuous_const)))))
  have hKP_sub : KP ⊆ Φ '' Box := by
    intro x hx
    obtain ⟨g, rfl⟩ := q_surj x
    obtain ⟨hsu, hg_eq⟩ := sl_iwasawa_repr g
    let s := Real.sqrt (htSL g)
    let α := (s : ℂ) * star (g.1 1 1)
    let β := -((s : ℂ) * star (g.1 1 0))
    refine ⟨((((zSL g).re, (zSL g).im), htSL g), (α, β)), ?_, ?_⟩
    · exact ⟨⟨⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2.1⟩⟩, ⟨hx.2.2.2.2.1, hx.2.2.2.2.2⟩⟩, hsu⟩
    · dsimp [Φ]
      rw [dif_pos ⟨htSL_pos g, hsu⟩, Complex.re_add_im (zSL g)]
      exact congrArg q hg_eq.symm
  exact (hBox_comp.image_of_continuousOn hΦ_cont).of_isClosed_subset hKP_closed hKP_sub

private lemma measure_F0_lt_top [MeasurableSpace PSL2C] [BorelSpace PSL2C]
    (μ : Measure PSL2C) [μ.IsHaarMeasure] : μ F0_P < ⊤ := by
  have : T2Space PSL2C := t2_PSL2C
  have hKP_lt : μ KP < ⊤ := isCompact_KP.measure_lt_top
  let shift0 : PSL2C := q (e12 ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I))
  let F0_sh : Set PSL2C := (fun x => shift0 * x) '' F0_P
  have hF0_eq : μ F0_P = μ F0_sh := by
    have hpre : (fun x => shift0⁻¹ * x) ⁻¹' F0_P = F0_sh := by
      ext y; constructor
      · intro hy; exact ⟨shift0⁻¹ * y, hy, by simp⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [← hpre, measure_preimage_mul]
  let B : ℕ → Set PSL2C := fun m =>
    {x | 0 ≤ (zP x).re ∧ (zP x).re < 2 * (2⁻¹ : ℝ) ^ m ∧
         0 ≤ (zP x).im ∧ (zP x).im < 2 * (2⁻¹ : ℝ) ^ m ∧
         1 / Real.sqrt 2 ≤ htP x ∧ htP x ≤ Real.sqrt 2}
  have hB_meas : ∀ m, MeasurableSet (B m) := fun m =>
    (isClosed_le continuous_const (Complex.continuous_re.comp continuous_zP)).measurableSet.inter
      ((isOpen_lt (Complex.continuous_re.comp continuous_zP) continuous_const).measurableSet.inter
      ((isClosed_le continuous_const (Complex.continuous_im.comp continuous_zP)).measurableSet.inter
      ((isOpen_lt (Complex.continuous_im.comp continuous_zP) continuous_const).measurableSet.inter
      ((isClosed_le continuous_const continuous_htP).measurableSet.inter
      (isClosed_le continuous_htP continuous_const).measurableSet))))
  have hB_bound : ∀ m, μ (B m) ≤ (4⁻¹ : ℝ≥0∞) ^ m * μ KP := by
    intro m
    let step : ℝ := 2 * (2⁻¹ : ℝ) ^ m
    let tr : Fin (2 ^ m) × Fin (2 ^ m) → PSL2C := fun pq =>
      q (e12 (((pq.1.val : ℝ) * step : ℂ) + ((pq.2.val : ℝ) * step : ℂ) * Complex.I))
    let piece : Fin (2 ^ m) × Fin (2 ^ m) → Set PSL2C := fun pq =>
      (fun x => (tr pq)⁻¹ * x) ⁻¹' B m
    have hdisj : Pairwise (Function.onFun Disjoint piece) := by
      intro pq₁ pq₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy₁ hy₂
      obtain ⟨g, rfl⟩ := q_surj y
      have hz : ∀ pq, zP ((tr pq)⁻¹ * q g) =
          zSL g - (((pq.1.val : ℝ) * step : ℂ) + ((pq.2.val : ℝ) * step : ℂ) * Complex.I) := by
        intro pq
        have hinv :
            (e12 (((pq.1.val : ℝ) * step : ℂ) + ((pq.2.val : ℝ) * step : ℂ) * Complex.I))⁻¹ =
            e12 (-(((pq.1.val : ℝ) * step : ℂ) + ((pq.2.val : ℝ) * step : ℂ) * Complex.I)) := by
          apply mul_left_cancel (a := e12 _)
          rw [mul_inv_cancel, e12_add, add_neg_cancel, e12_zero]
        change zP ((q (e12 _))⁻¹ * q g) = _
        rw [← map_inv, hinv, ← map_mul]
        change zSL (e12 _ * g) = _
        rw [zSL_e12_mul]
        ring
      have h1 := hy₁; have h2 := hy₂
      change 0 ≤ (zP ((tr pq₁)⁻¹ * q g)).re ∧ (zP ((tr pq₁)⁻¹ * q g)).re < step ∧
             0 ≤ (zP ((tr pq₁)⁻¹ * q g)).im ∧ (zP ((tr pq₁)⁻¹ * q g)).im < step ∧ _ at h1
      change 0 ≤ (zP ((tr pq₂)⁻¹ * q g)).re ∧ (zP ((tr pq₂)⁻¹ * q g)).re < step ∧
             0 ≤ (zP ((tr pq₂)⁻¹ * q g)).im ∧ (zP ((tr pq₂)⁻¹ * q g)).im < step ∧ _ at h2
      rw [hz pq₁] at h1; rw [hz pq₂] at h2
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add] at h1 h2
      have hstep : 0 < step := by dsimp [step]; positivity
      have hp1 : pq₁.1 = pq₂.1 := by
        apply Fin.ext
        have hlt1 : ((pq₁.1.val : ℝ) - (pq₂.1.val : ℝ)) * step < step := by linarith
        have hlt2 : ((pq₂.1.val : ℝ) - (pq₁.1.val : ℝ)) * step < step := by linarith
        have h1' : (pq₁.1.val : ℝ) - (pq₂.1.val : ℝ) < 1 := by nlinarith
        have h2' : (pq₂.1.val : ℝ) - (pq₁.1.val : ℝ) < 1 := by nlinarith
        have h1z : (pq₁.1.val : ℤ) - (pq₂.1.val : ℤ) < 1 := by exact_mod_cast h1'
        have h2z : (pq₂.1.val : ℤ) - (pq₁.1.val : ℤ) < 1 := by exact_mod_cast h2'
        omega
      have hp2 : pq₁.2 = pq₂.2 := by
        apply Fin.ext
        have hlt1 : ((pq₁.2.val : ℝ) - (pq₂.2.val : ℝ)) * step < step := by linarith
        have hlt2 : ((pq₂.2.val : ℝ) - (pq₁.2.val : ℝ)) * step < step := by linarith
        have h1' : (pq₁.2.val : ℝ) - (pq₂.2.val : ℝ) < 1 := by nlinarith
        have h2' : (pq₂.2.val : ℝ) - (pq₁.2.val : ℝ) < 1 := by nlinarith
        have h1z : (pq₁.2.val : ℤ) - (pq₂.2.val : ℤ) < 1 := by exact_mod_cast h1'
        have h2z : (pq₂.2.val : ℤ) - (pq₁.2.val : ℤ) < 1 := by exact_mod_cast h2'
        omega
      exact hne (Prod.ext hp1 hp2)
    have hsub : (⋃ pq, piece pq) ⊆ KP := by
      rintro y ⟨_, ⟨pq, rfl⟩, hy⟩
      obtain ⟨g, rfl⟩ := q_surj y
      have hinv : (e12 (((pq.1.val : ℝ) * step : ℂ) + ((pq.2.val : ℝ) * step : ℂ) * Complex.I))⁻¹ =
          e12 (-(((pq.1.val : ℝ) * step : ℂ) + ((pq.2.val : ℝ) * step : ℂ) * Complex.I)) := by
        apply mul_left_cancel (a := e12 _)
        rw [mul_inv_cancel, e12_add, add_neg_cancel, e12_zero]
      have hz : zP ((tr pq)⁻¹ * q g) =
          zSL g - (((pq.1.val : ℝ) * step : ℂ) + ((pq.2.val : ℝ) * step : ℂ) * Complex.I) := by
        change zP ((q (e12 _))⁻¹ * q g) = _
        rw [← map_inv, hinv, ← map_mul]
        change zSL (e12 _ * g) = _
        rw [zSL_e12_mul]; ring
      have hht : htP ((tr pq)⁻¹ * q g) = htSL g := by
        change htP ((q (e12 _))⁻¹ * q g) = _
        rw [← map_inv, hinv, ← map_mul]
        exact htSL_e12_mul _ g
      have h1 := hy
      change 0 ≤ (zP ((tr pq)⁻¹ * q g)).re ∧ (zP ((tr pq)⁻¹ * q g)).re < step ∧
             0 ≤ (zP ((tr pq)⁻¹ * q g)).im ∧ (zP ((tr pq)⁻¹ * q g)).im < step ∧
             1 / Real.sqrt 2 ≤ htP ((tr pq)⁻¹ * q g) ∧ htP ((tr pq)⁻¹ * q g) ≤ Real.sqrt 2 at h1
      rw [hz, hht] at h1
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add] at h1
      have hstep : 0 < step := by dsimp [step]; positivity
      have hp1le : ((pq.1.val : ℝ) + 1) * step ≤ 2 := by
        have hlt : (pq.1.val : ℝ) + 1 ≤ (2 ^ m : ℕ) := by exact_mod_cast pq.1.isLt
        calc ((pq.1.val : ℝ) + 1) * step ≤ ((2 ^ m : ℕ) : ℝ) * (2 * (2⁻¹ : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_right hlt hstep.le
          _ = 2 := by push_cast; rw [← mul_assoc, mul_comm (2 ^ m : ℝ) 2, mul_assoc, ← mul_pow,
              mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
      have hp2le : ((pq.2.val : ℝ) + 1) * step ≤ 2 := by
        have hlt : (pq.2.val : ℝ) + 1 ≤ (2 ^ m : ℕ) := by exact_mod_cast pq.2.isLt
        calc ((pq.2.val : ℝ) + 1) * step ≤ ((2 ^ m : ℕ) : ℝ) * (2 * (2⁻¹ : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_right hlt hstep.le
          _ = 2 := by push_cast; rw [← mul_assoc, mul_comm (2 ^ m : ℝ) 2, mul_assoc, ← mul_pow,
              mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
      change 0 ≤ (zSL g).re ∧ (zSL g).re ≤ 2 ∧ 0 ≤ (zSL g).im ∧ (zSL g).im ≤ 2 ∧
        1 / Real.sqrt 2 ≤ htSL g ∧ htSL g ≤ Real.sqrt 2
      refine ⟨?_, ?_, ?_, ?_, h1.2.2.2.2.1, h1.2.2.2.2.2⟩
      · have : 0 ≤ (pq.1.val : ℝ) * step := by positivity
        linarith
      · linarith
      · have : 0 ≤ (pq.2.val : ℝ) * step := by positivity
        linarith
      · linarith
    have hmeas_piece : ∀ pq, MeasurableSet (piece pq) := fun pq =>
      (hB_meas m).preimage (continuous_const_mul (tr pq)⁻¹).measurable
    have hsum : (∑ pq : Fin (2 ^ m) × Fin (2 ^ m), μ (piece pq)) ≤ μ KP := by
      have htsum : (∑' pq : Fin (2 ^ m) × Fin (2 ^ m), μ (piece pq)) =
          ∑ pq : Fin (2 ^ m) × Fin (2 ^ m), μ (piece pq) := tsum_fintype _
      rw [← htsum, ← measure_iUnion hdisj hmeas_piece]
      exact measure_mono hsub
    have hcard : (∑ pq : Fin (2 ^ m) × Fin (2 ^ m), μ (piece pq)) = (4 : ℝ≥0∞) ^ m * μ (B m) := by
      simp_rw [piece, measure_preimage_mul]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      norm_cast
      rw [← mul_pow]
      norm_num
    rw [hcard] at hsum
    have h4ne0 : (4 : ℝ≥0∞) ^ m ≠ 0 := by positivity
    have h4netop : (4 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    calc μ (B m) = ((4 : ℝ≥0∞) ^ m)⁻¹ * ((4 : ℝ≥0∞) ^ m * μ (B m)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h4ne0 h4netop, one_mul]
      _ ≤ ((4 : ℝ≥0∞) ^ m)⁻¹ * μ KP := by gcongr
      _ = (4⁻¹ : ℝ≥0∞) ^ m * μ KP := by rw [ENNReal.inv_pow]
  let aM : ℕ → PSL2C := fun m =>
    q (diagSL (Real.sqrt ((2 : ℝ) ^ m) : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'))
  have hcover : F0_sh ⊆ ⋃ m : ℕ, (fun x => (aM m)⁻¹ * x) ⁻¹' B m := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨g, rfl⟩ := q_surj x
    have hex_m : ∃ m : ℕ,
        (2 : ℝ) ^ m / Real.sqrt 2 ≤ htSL g ∧ htSL g ≤ (2 : ℝ) ^ m * Real.sqrt 2 := by
      have hex : ∃ k : ℕ, htSL g ≤ (2 : ℝ) ^ k * Real.sqrt 2 := by
        obtain ⟨k, hk⟩ := exists_nat_gt (htSL g)
        refine ⟨k, hk.le.trans ?_⟩
        have h1 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
        have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        nlinarith
      let m := Nat.find hex
      have hm : htSL g ≤ (2 : ℝ) ^ m * Real.sqrt 2 := Nat.find_spec hex
      refine ⟨m, ?_, hm⟩
      cases hm_eq : m with
      | zero =>
        have h0 : 1 / Real.sqrt 2 ≤ htSL g := hx.2.2
        simpa using h0
      | succ k =>
        have hlt : ¬ (htSL g ≤ (2 : ℝ) ^ k * Real.sqrt 2) :=
          Nat.find_min hex (by change k < m; omega)
        push Not at hlt
        have heq : (2 : ℝ) ^ (k + 1) / Real.sqrt 2 = (2 : ℝ) ^ k * Real.sqrt 2 := by
          rw [pow_succ, div_eq_iff (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
          have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          linear_combination (2 : ℝ) ^ k * hsq.symm
        linarith
    obtain ⟨m, hm1, hm2⟩ := hex_m
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    let r : ℝ := (Real.sqrt ((2 : ℝ) ^ m))⁻¹
    have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hinv_aM : (aM m)⁻¹ = q (diagSL (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')) := by
      dsimp [aM, r]
      rw [← map_inv]
      congr 1
      apply sl_ext <;> simp [sl_inv_00, sl_inv_01, sl_inv_10, sl_inv_11, diagSL, mkSL_coe]
    have hr2 : r ^ 2 = (2⁻¹ : ℝ) ^ m := by
      dsimp [r]
      rw [inv_pow, Real.sq_sqrt (by positivity), inv_pow]
    let g' := e12 ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I) * g
    have hg'_eq : shift0 * q g = q g' := by dsimp [shift0, g']; rw [map_mul]
    rw [Set.mem_preimage, hinv_aM]
    dsimp only
    rw [hg'_eq, ← map_mul]
    change 0 ≤ (zSL (diagSL _ _ * g')).re ∧ (zSL (diagSL _ _ * g')).re < 2 * (2⁻¹ : ℝ) ^ m ∧
           0 ≤ (zSL (diagSL _ _ * g')).im ∧ (zSL (diagSL _ _ * g')).im < 2 * (2⁻¹ : ℝ) ^ m ∧
           1 / Real.sqrt 2 ≤ htSL (diagSL _ _ * g') ∧ htSL (diagSL _ _ * g') ≤ Real.sqrt 2
    rw [zSL_diag_mul hr g', htSL_diag_mul hr g', hr2]
    have hz' : zSL g' = zSL g + ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I) := zSL_e12_mul _ g
    have hht' : htSL g' = htSL g := htSL_e12_mul _ g
    rw [hz', hht']
    have hre_g : |(zSL g).re| ≤ 1 / 2 := hx.1
    have him_g : |(zSL g).im| ≤ 1 / 2 := hx.2.1
    have h2pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ m := by positivity
    have hmul_re : ((((2⁻¹ : ℝ) ^ m : ℝ) : ℂ) * (zSL g + (1 / 2 + 1 / 2 * Complex.I))).re =
        (2⁻¹ : ℝ) ^ m * ((zSL g).re + 1 / 2) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp
    have hmul_im : ((((2⁻¹ : ℝ) ^ m : ℝ) : ℂ) * (zSL g + (1 / 2 + 1 / 2 * Complex.I))).im =
        (2⁻¹ : ℝ) ^ m * ((zSL g).im + 1 / 2) := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      simp
    rw [hmul_re, hmul_im]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [(abs_le.mp hre_g).1]
    · nlinarith [(abs_le.mp hre_g).2]
    · nlinarith [(abs_le.mp him_g).1]
    · nlinarith [(abs_le.mp him_g).2]
    · have hmul2 : (2⁻¹ : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
      have := mul_le_mul_of_nonneg_left hm1 h2pos.le
      rw [mul_div_assoc', hmul2] at this
      exact this
    · have hmul2 : (2⁻¹ : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
      have := mul_le_mul_of_nonneg_left hm2 h2pos.le
      rw [← mul_assoc, hmul2, one_mul] at this
      exact this
  rw [hF0_eq]
  calc μ F0_sh ≤ μ (⋃ m : ℕ, (fun x => (aM m)⁻¹ * x) ⁻¹' B m) := measure_mono hcover
    _ ≤ ∑' m : ℕ, μ ((fun x => (aM m)⁻¹ * x) ⁻¹' B m) := measure_iUnion_le _
    _ = ∑' m : ℕ, μ (B m) := by simp_rw [measure_preimage_mul]
    _ ≤ ∑' m : ℕ, (4⁻¹ : ℝ≥0∞) ^ m * μ KP := ENNReal.tsum_le_tsum hB_bound
    _ = (∑' m : ℕ, (4⁻¹ : ℝ≥0∞) ^ m) * μ KP := ENNReal.tsum_mul_right
    _ = (1 - (4⁻¹ : ℝ≥0∞))⁻¹ * μ KP := by rw [ENNReal.tsum_geometric]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by
        have hlt : (4⁻¹ : ℝ≥0∞) < 1 := by
          rw [ENNReal.inv_lt_one]; norm_num
        exact tsub_pos_of_lt hlt)) hKP_lt

/-! ### Section 5: Infinite-Dimensional Odd Unitary Representation on `L²_odd(ℂ²)` -/

abbrev V2 := Fin 2 → ℂ
noncomputable abbrev L2V2 := Lp ℂ 2 (volume : Measure V2)

private noncomputable def actV2 (g : SL2C) : V2 ≃ₗ[ℂ] V2 :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin g.1) (Matrix.mulVecLin g⁻¹.1)
    (LinearMap.ext fun v => funext fun i => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
        Matrix.mulVec_mulVec]
      have : g.1 * g⁻¹.1 = 1 := by change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
      rw [this, Matrix.one_mulVec])
    (LinearMap.ext fun v => funext fun i => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
        Matrix.mulVec_mulVec]
      have : g⁻¹.1 * g.1 = 1 := by change (g⁻¹ * g).1 = 1; rw [inv_mul_cancel]; rfl
      rw [this, Matrix.one_mulVec])

private lemma actV2_apply (g : SL2C) (v : V2) (i : Fin 2) :
    actV2 g v i = g.1 i 0 * v 0 + g.1 i 1 * v 1 := by
  change (g.1.mulVec v) i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private noncomputable def b4Equiv : V2 ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![(v 0).re, (v 0).im, (v 1).re, (v 1).im]
  invFun w := ![⟨w 0, w 1⟩, ⟨w 2, w 3⟩]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r v := by ext i; fin_cases i <;> simp
  left_inv v := by
    ext i; fin_cases i
    · apply Complex.ext <;> simp
    · apply Complex.ext <;> simp
  right_inv w := by ext i; fin_cases i <;> simp

private noncomputable def b4 : Module.Basis (Fin 4) ℝ V2 :=
  Module.Basis.ofEquivFun b4Equiv

private lemma det_actV2R_e12 (z : ℂ) :
    LinearMap.det ((actV2 (e12 z)).toLinearMap.restrictScalars ℝ) = 1 := by
  rw [← LinearMap.det_toMatrix b4]
  let M := LinearMap.toMatrix b4 b4 ((actV2 (e12 z)).toLinearMap.restrictScalars ℝ)
  have hM : ∀ i j : Fin 4, M i j = b4Equiv ((e12 z).1.mulVec (b4Equiv.symm (Pi.single j 1))) i :=
    fun i j => by
      dsimp [M, b4]
      rw [LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]
      rfl
  have htri : M.BlockTriangular id := by
    intro i j hij
    rw [hM]
    fin_cases j <;> fin_cases i <;>
      first
      | (exfalso; revert hij; decide)
      | simp [b4Equiv, e12, mkSL_coe]
  have hdiag : ∀ i : Fin 4, M i i = 1 := by
    intro i; rw [hM]
    fin_cases i <;> simp [b4Equiv, e12, mkSL_coe]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hdiag]

private lemma actV2_mul (g₁ g₂ : SL2C) (v : V2) :
    actV2 (g₁ * g₂) v = actV2 g₁ (actV2 g₂ v) := by
  change (g₁.1 * g₂.1).mulVec v = g₁.1.mulVec (g₂.1.mulVec v)
  rw [Matrix.mulVec_mulVec]

private lemma det_actV2R_mul (g₁ g₂ : SL2C) :
    LinearMap.det ((actV2 (g₁ * g₂)).toLinearMap.restrictScalars ℝ) =
      LinearMap.det ((actV2 g₁).toLinearMap.restrictScalars ℝ) *
      LinearMap.det ((actV2 g₂).toLinearMap.restrictScalars ℝ) := by
  have hcomp : (actV2 (g₁ * g₂)).toLinearMap.restrictScalars ℝ =
      ((actV2 g₁).toLinearMap.restrictScalars ℝ).comp ((actV2 g₂).toLinearMap.restrictScalars ℝ) :=
    LinearMap.ext fun v => actV2_mul g₁ g₂ v
  rw [hcomp, LinearMap.det_comp]

private lemma det_actV2R_e21 (z : ℂ) :
    LinearMap.det ((actV2 (e21 z)).toLinearMap.restrictScalars ℝ) = 1 := by
  have hconj : wSL * e12 (-z) * wSL⁻¹ = e21 z := by
    apply sl_ext <;>
      simp [sl_mul_apply, sl_inv_00, sl_inv_01, sl_inv_10, sl_inv_11, wSL, e12, e21, mkSL_coe]
  have h1 : LinearMap.det ((actV2 (1 : SL2C)).toLinearMap.restrictScalars ℝ) = 1 := by
    have hid : (actV2 (1 : SL2C)).toLinearMap.restrictScalars ℝ = LinearMap.id :=
      LinearMap.ext fun v => by
        change (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = v
        rw [Matrix.one_mulVec]
    rw [hid, LinearMap.det_id]
  have hwinv : LinearMap.det ((actV2 wSL).toLinearMap.restrictScalars ℝ) *
      LinearMap.det ((actV2 wSL⁻¹).toLinearMap.restrictScalars ℝ) = 1 := by
    rw [← det_actV2R_mul, mul_inv_cancel, h1]
  rw [← hconj, det_actV2R_mul, det_actV2R_mul, det_actV2R_e12, mul_one, hwinv]

private lemma det_actV2R (g : SL2C) :
    LinearMap.det ((actV2 g).toLinearMap.restrictScalars ℝ) = 1 := by
  by_cases hc : g.1 1 0 ≠ 0
  · rw [sl_decomp_of_c_ne_zero g hc]
    simp [det_actV2R_mul, det_actV2R_e12, det_actV2R_e21]
  · push Not at hc
    rw [sl_decomp_of_c_eq_zero g hc]
    simp [det_actV2R_mul, det_actV2R_e12, det_actV2R_e21]

private lemma mp_actV2 (g : SL2C) : MeasurePreserving (actV2 g) volume volume := by
  refine ⟨((actV2 g).toLinearMap.restrictScalars ℝ).continuous_of_finiteDimensional.measurable, ?_⟩
  have hdet := det_actV2R g
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure V2))
    (f := (actV2 g).toLinearMap.restrictScalars ℝ) (by rw [hdet]; norm_num)
  rw [hdet] at hmap
  simpa using hmap

private lemma actV2_one (v : V2) : actV2 1 v = v := by
  change (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = v
  rw [Matrix.one_mulVec]

private lemma actV2_negI (v : V2) : actV2 negI v = -v := by
  ext i; fin_cases i <;> simp [actV2, negI, mkSL_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private noncomputable def piSL (g : SL2C) : L2V2 ≃ₗᵢ[ℂ] L2V2 :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap :=
        { toFun := Lp.compMeasurePreserving (actV2 g⁻¹) (mp_actV2 g⁻¹)
          map_add' := fun f₁ f₂ => by
            apply Lp.ext
            filter_upwards [Lp.coeFn_compMeasurePreserving (f₁ + f₂) (mp_actV2 g⁻¹),
              Lp.coeFn_compMeasurePreserving f₁ (mp_actV2 g⁻¹),
              Lp.coeFn_compMeasurePreserving f₂ (mp_actV2 g⁻¹),
              Lp.coeFn_add (Lp.compMeasurePreserving (actV2 g⁻¹) (mp_actV2 g⁻¹) f₁)
                (Lp.compMeasurePreserving (actV2 g⁻¹) (mp_actV2 g⁻¹) f₂),
              (mp_actV2 g⁻¹).quasiMeasurePreserving.ae (Lp.coeFn_add f₁ f₂)] with v h1 h2 h3 h4 h5
            simp only [h1, h4, Function.comp_apply, Pi.add_apply, h2, h3, h5]
          map_smul' := fun c f => by
            apply Lp.ext
            filter_upwards [Lp.coeFn_compMeasurePreserving (c • f) (mp_actV2 g⁻¹),
              Lp.coeFn_compMeasurePreserving f (mp_actV2 g⁻¹),
              Lp.coeFn_smul c (Lp.compMeasurePreserving (actV2 g⁻¹) (mp_actV2 g⁻¹) f),
              (mp_actV2 g⁻¹).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)] with v h1 h2 h3 h4
            simp only [RingHom.id_apply, h1, h3, Function.comp_apply, Pi.smul_apply, h2, h4] }
      norm_map' := fun f => Lp.norm_compMeasurePreserving f (mp_actV2 g⁻¹) }
    { toFun := Lp.compMeasurePreserving (actV2 g) (mp_actV2 g)
      map_add' := fun f₁ f₂ => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving (f₁ + f₂) (mp_actV2 g),
          Lp.coeFn_compMeasurePreserving f₁ (mp_actV2 g),
          Lp.coeFn_compMeasurePreserving f₂ (mp_actV2 g),
          Lp.coeFn_add (Lp.compMeasurePreserving (actV2 g) (mp_actV2 g) f₁)
            (Lp.compMeasurePreserving (actV2 g) (mp_actV2 g) f₂),
          (mp_actV2 g).quasiMeasurePreserving.ae (Lp.coeFn_add f₁ f₂)] with v h1 h2 h3 h4 h5
        simp only [h1, h4, Function.comp_apply, Pi.add_apply, h2, h3, h5]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving (c • f) (mp_actV2 g),
          Lp.coeFn_compMeasurePreserving f (mp_actV2 g),
          Lp.coeFn_smul c (Lp.compMeasurePreserving (actV2 g) (mp_actV2 g) f),
          (mp_actV2 g).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)] with v h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h3, Function.comp_apply, Pi.smul_apply, h2, h4] }
    (LinearMap.ext fun f => by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving (actV2 g) (mp_actV2 g) f) (mp_actV2 g⁻¹),
        (mp_actV2 g⁻¹).quasiMeasurePreserving.ae
          (Lp.coeFn_compMeasurePreserving f (mp_actV2 g))] with v h1 h2
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply,
        LinearMap.coe_mk, AddHom.coe_mk] at h1 h2 ⊢
      rw [h1, h2, ← actV2_mul, mul_inv_cancel, actV2_one])
    (LinearMap.ext fun f => by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving (actV2 g⁻¹) (mp_actV2 g⁻¹) f) (mp_actV2 g),
        (mp_actV2 g).quasiMeasurePreserving.ae
          (Lp.coeFn_compMeasurePreserving f (mp_actV2 g⁻¹))] with v h1 h2
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply,
        LinearMap.coe_mk, AddHom.coe_mk] at h1 h2 ⊢
      rw [h1, h2, ← actV2_mul, inv_mul_cancel, actV2_one])

private lemma piSL_mul (g₁ g₂ : SL2C) (f : L2V2) :
    piSL (g₁ * g₂) f = piSL g₁ (piSL g₂ f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f (mp_actV2 (g₁ * g₂)⁻¹),
    Lp.coeFn_compMeasurePreserving (piSL g₂ f) (mp_actV2 g₁⁻¹),
    (mp_actV2 g₁⁻¹).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving f (mp_actV2 g₂⁻¹))] with v h1 h2 h3
  change (Lp.compMeasurePreserving (actV2 (g₁ * g₂)⁻¹) (mp_actV2 (g₁ * g₂)⁻¹) f) v =
    (Lp.compMeasurePreserving (actV2 g₁⁻¹) (mp_actV2 g₁⁻¹) (piSL g₂ f)) v
  rw [h1, h2]
  simp only [Function.comp_apply] at h3 ⊢
  change (f : V2 → ℂ) (actV2 (g₁ * g₂)⁻¹ v) =
    (Lp.compMeasurePreserving (actV2 g₂⁻¹) (mp_actV2 g₂⁻¹) f : V2 → ℂ) (actV2 g₁⁻¹ v)
  rw [h3, mul_inv_rev, actV2_mul]

private noncomputable def OddSub : Submodule ℂ L2V2 :=
  ((piSL negI).toContinuousLinearEquiv.toContinuousLinearMap +
    ContinuousLinearMap.id ℂ L2V2).ker

private lemma isClosed_OddSub : IsClosed (OddSub : Set L2V2) :=
  ((piSL negI).toContinuousLinearEquiv.toContinuousLinearMap +
    ContinuousLinearMap.id ℂ L2V2).isClosed_ker

private lemma mem_OddSub_iff (f : L2V2) : f ∈ OddSub ↔ piSL negI f = -f := by
  change piSL negI f + f = 0 ↔ _
  exact add_eq_zero_iff_eq_neg

abbrev OddL2 := ↥OddSub

private instance complete_OddL2 : CompleteSpace OddL2 :=
  isClosed_OddSub.completeSpace_coe

private noncomputable def piOdd (g : SL2C) : OddL2 ≃ₗᵢ[ℂ] OddL2 where
  toFun v := ⟨piSL g v.1, by
    rw [mem_OddSub_iff, ← piSL_mul, negI_comm, piSL_mul, (mem_OddSub_iff v.1).mp v.2, map_neg]⟩
  invFun v := ⟨piSL g⁻¹ v.1, by
    rw [mem_OddSub_iff, ← piSL_mul, negI_comm, piSL_mul, (mem_OddSub_iff v.1).mp v.2, map_neg]⟩
  map_add' u v := Subtype.ext (map_add (piSL g) u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul (piSL g) c v.1)
  left_inv v := Subtype.ext <| by
    dsimp only
    rw [← piSL_mul, inv_mul_cancel]
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving v.1 (mp_actV2 (1 : SL2C)⁻¹)] with w hw
    change (Lp.compMeasurePreserving (actV2 (1 : SL2C)⁻¹) (mp_actV2 (1 : SL2C)⁻¹) v.1) w = v.1 w
    rw [hw]; simp [actV2_one]
  right_inv v := Subtype.ext <| by
    dsimp only
    rw [← piSL_mul, mul_inv_cancel]
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving v.1 (mp_actV2 (1 : SL2C)⁻¹)] with w hw
    change (Lp.compMeasurePreserving (actV2 (1 : SL2C)⁻¹) (mp_actV2 (1 : SL2C)⁻¹) v.1) w = v.1 w
    rw [hw]; simp [actV2_one]
  norm_map' v := (piSL g).norm_map v.1

private lemma piOdd_mul (g₁ g₂ : SL2C) (v : OddL2) :
    piOdd (g₁ * g₂) v = piOdd g₁ (piOdd g₂ v) :=
  Subtype.ext (piSL_mul g₁ g₂ v.1)

private lemma piOdd_negI (v : OddL2) : piOdd negI v = -v :=
  Subtype.ext ((mem_OddSub_iff v.1).mp v.2)

/-! #### Infinite-dimensionality of `OddL2` -/

private noncomputable def bumpFn (n : ℕ) : V2 → ℂ :=
  (Metric.ball (![((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)).indicator (fun _ => (1 : ℂ)) -
  (Metric.ball (![-((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)).indicator (fun _ => (1 : ℂ))

private lemma memLp_bumpFn (n : ℕ) : MemLp (bumpFn n) 2 (volume : Measure V2) := by
  have h1 : MemLp
      ((Metric.ball (![((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)).indicator (fun _ => (1 : ℂ)))
      2 volume :=
    memLp_indicator_const 2 Metric.isOpen_ball.measurableSet (1 : ℂ)
      (Or.inr measure_ball_lt_top.ne)
  have h2 : MemLp
      ((Metric.ball (![-((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)).indicator (fun _ => (1 : ℂ)))
      2 volume :=
    memLp_indicator_const 2 Metric.isOpen_ball.measurableSet (1 : ℂ)
      (Or.inr measure_ball_lt_top.ne)
  exact h1.sub h2

private noncomputable def eVec (n : ℕ) : OddL2 :=
  ⟨(memLp_bumpFn n).toLp (bumpFn n), by
    rw [mem_OddSub_iff]
    apply Lp.ext
    filter_upwards
      [Lp.coeFn_compMeasurePreserving ((memLp_bumpFn n).toLp (bumpFn n)) (mp_actV2 negI⁻¹),
      (mp_actV2 negI⁻¹).quasiMeasurePreserving.ae ((memLp_bumpFn n).coeFn_toLp),
      Lp.coeFn_neg ((memLp_bumpFn n).toLp (bumpFn n)),
      (memLp_bumpFn n).coeFn_toLp] with v h1 h2 h3 h4
    change (Lp.compMeasurePreserving (actV2 negI⁻¹) (mp_actV2 negI⁻¹) _) v = _
    rw [h1, h3]
    simp only [Function.comp_apply, Pi.neg_apply] at h2 ⊢
    rw [h2, h4, negI_inv, actV2_negI]
    dsimp [bumpFn]
    have hm1 : (-v ∈ Metric.ball (![((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)) ↔
        (v ∈ Metric.ball (![-((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)) := by
      simp only [Metric.mem_ball, dist_eq_norm]
      have : -v - ![((n + 2 : ℕ) : ℂ), 0] = -(v - ![-((n + 2 : ℕ) : ℂ), 0]) := by
        ext i; fin_cases i
        · change -v 0 - ((n + 2 : ℕ) : ℂ) = -(v 0 - -((n + 2 : ℕ) : ℂ)); ring
        · change -v 1 - 0 = -(v 1 - 0); ring
      rw [this, norm_neg]
    have hm2 : (-v ∈ Metric.ball (![-((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)) ↔
        (v ∈ Metric.ball (![((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)) := by
      simp only [Metric.mem_ball, dist_eq_norm]
      have : -v - ![-((n + 2 : ℕ) : ℂ), 0] = -(v - ![((n + 2 : ℕ) : ℂ), 0]) := by
        ext i; fin_cases i
        · change -v 0 - -((n + 2 : ℕ) : ℂ) = -(v 0 - ((n + 2 : ℕ) : ℂ)); ring
        · change -v 1 - 0 = -(v 1 - 0); ring
      rw [this, norm_neg]
    classical
    change (Metric.ball (![((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)).indicator (fun _ => (1 : ℂ)) (-v) -
        (Metric.ball (![-((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)).indicator (fun _ => (1 : ℂ)) (-v) =
      -((Metric.ball (![((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)).indicator (fun _ => (1 : ℂ)) v -
        (Metric.ball (![-((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)).indicator (fun _ => (1 : ℂ)) v)
    simp only [Set.indicator_apply, hm1, hm2]
    split_ifs <;> ring⟩

private lemma bumpFn_on_ball (n : ℕ) {v : V2}
    (hv : v ∈ Metric.ball (![((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)) : bumpFn n v = 1 := by
  have hnot : v ∉ Metric.ball (![-((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4) := by
    intro h2
    have hd1 : ‖v 0 - ((n + 2 : ℕ) : ℂ)‖ < 1 / 4 :=
      (norm_le_pi_norm (v - ![((n + 2 : ℕ) : ℂ), 0]) 0).trans_lt (by simpa [dist_eq_norm] using hv)
    have hd2 : ‖v 0 - -((n + 2 : ℕ) : ℂ)‖ < 1 / 4 :=
      (norm_le_pi_norm (v - ![-((n + 2 : ℕ) : ℂ), 0]) 0).trans_lt (by simpa [dist_eq_norm] using h2)
    have htri : ‖(2 : ℂ) * ((n + 2 : ℕ) : ℂ)‖ ≤
        ‖v 0 - -((n + 2 : ℕ) : ℂ)‖ + ‖v 0 - ((n + 2 : ℕ) : ℂ)‖ := by
      calc ‖(2 : ℂ) * ((n + 2 : ℕ) : ℂ)‖
          = ‖(v 0 - -((n + 2 : ℕ) : ℂ)) - (v 0 - ((n + 2 : ℕ) : ℂ))‖ := by ring_nf
        _ ≤ ‖v 0 - -((n + 2 : ℕ) : ℂ)‖ + ‖v 0 - ((n + 2 : ℕ) : ℂ)‖ := norm_sub_le _ _
    have hnorm : ‖(2 : ℂ) * ((n + 2 : ℕ) : ℂ)‖ = 2 * ((n : ℝ) + 2) := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]; push_cast; ring
    linarith
  dsimp [bumpFn]
  rw [Set.indicator_of_mem hv, Set.indicator_of_notMem hnot, sub_zero]

private lemma bumpFn_disjoint {m n : ℕ} (hmn : m ≠ n) {v : V2}
    (hv : v ∈ Metric.ball (![((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)) : bumpFn m v = 0 := by
  have hd : ‖v 0 - ((n + 2 : ℕ) : ℂ)‖ < 1 / 4 :=
    (norm_le_pi_norm (v - ![((n + 2 : ℕ) : ℂ), 0]) 0).trans_lt (by simpa [dist_eq_norm] using hv)
  have h1 : v ∉ Metric.ball (![((m + 2 : ℕ) : ℂ), 0] : V2) (1 / 4) := by
    intro hm
    have hdm : ‖v 0 - ((m + 2 : ℕ) : ℂ)‖ < 1 / 4 :=
      (norm_le_pi_norm (v - ![((m + 2 : ℕ) : ℂ), 0]) 0).trans_lt (by simpa [dist_eq_norm] using hm)
    have htri : ‖((m + 2 : ℕ) : ℂ) - ((n + 2 : ℕ) : ℂ)‖ ≤
        ‖v 0 - ((n + 2 : ℕ) : ℂ)‖ + ‖v 0 - ((m + 2 : ℕ) : ℂ)‖ := by
      calc ‖((m + 2 : ℕ) : ℂ) - ((n + 2 : ℕ) : ℂ)‖
          = ‖(v 0 - ((n + 2 : ℕ) : ℂ)) - (v 0 - ((m + 2 : ℕ) : ℂ))‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    have hge1 : (1 : ℝ) ≤ ‖((m + 2 : ℕ) : ℂ) - ((n + 2 : ℕ) : ℂ)‖ := by
      rw [show ((m + 2 : ℕ) : ℂ) - ((n + 2 : ℕ) : ℂ) = (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) by
        push_cast; ring, Complex.norm_intCast]
      have : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      exact_mod_cast Int.one_le_abs this
    linarith
  have h2 : v ∉ Metric.ball (![-((m + 2 : ℕ) : ℂ), 0] : V2) (1 / 4) := by
    intro hm
    have hdm : ‖v 0 - -((m + 2 : ℕ) : ℂ)‖ < 1 / 4 :=
      (norm_le_pi_norm (v - ![-((m + 2 : ℕ) : ℂ), 0]) 0).trans_lt (by simpa [dist_eq_norm] using hm)
    have htri : ‖((m + 2 : ℕ) : ℂ) + ((n + 2 : ℕ) : ℂ)‖ ≤
        ‖v 0 - -((m + 2 : ℕ) : ℂ)‖ + ‖v 0 - ((n + 2 : ℕ) : ℂ)‖ := by
      calc ‖((m + 2 : ℕ) : ℂ) + ((n + 2 : ℕ) : ℂ)‖
          = ‖(v 0 - -((m + 2 : ℕ) : ℂ)) - (v 0 - ((n + 2 : ℕ) : ℂ))‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    have hge1 : (1 : ℝ) ≤ ‖((m + 2 : ℕ) : ℂ) + ((n + 2 : ℕ) : ℂ)‖ := by
      rw [show ((m + 2 : ℕ) : ℂ) + ((n + 2 : ℕ) : ℂ) = (((m + n + 4 : ℕ) : ℂ)) by
        push_cast; ring, Complex.norm_natCast]
      exact_mod_cast (by omega : 1 ≤ m + n + 4)
    linarith
  dsimp [bumpFn]
  rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_self]

private lemma eVec_ne_zero (n : ℕ) : eVec n ≠ 0 := by
  intro h0
  have hval : (eVec n).1 = 0 := congrArg Subtype.val h0
  have hae : (bumpFn n : V2 → ℂ) =ᵐ[volume] 0 := by
    have h1 := (memLp_bumpFn n).coeFn_toLp
    have h2 : ((eVec n).1 : V2 → ℂ) =ᵐ[volume] 0 := by rw [hval]; exact Lp.coeFn_zero _ _ _
    exact h1.symm.trans h2
  have hpos : (0 : ℝ≥0∞) < volume (Metric.ball (![((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)) :=
    Metric.measure_ball_pos volume _ (by norm_num)
  have hsub : Metric.ball (![((n + 2 : ℕ) : ℂ), 0] : V2) (1 / 4) ⊆ {v | bumpFn n v ≠ 0} := by
    intro v hv
    change bumpFn n v ≠ 0
    rw [bumpFn_on_ball n hv]
    exact one_ne_zero
  have hzero : volume {v | bumpFn n v ≠ 0} = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    exact hae
  exact (ne_of_gt hpos) (le_antisymm ((measure_mono hsub).trans hzero.le) bot_le)

private lemma not_finDim_OddL2 : ¬ FiniteDimensional ℂ OddL2 := by
  intro hfd
  have hli : LinearIndependent ℂ eVec := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have hval : (∑ j ∈ s, c j • (eVec j).1) = 0 := by
      simpa using congrArg Subtype.val hsum
    have hae : (fun v => ∑ j ∈ s, c j * bumpFn j v) =ᵐ[volume] 0 := by
      have hfin : ∀ t : Finset ℕ, (↑(∑ j ∈ t, c j • (eVec j).1) : V2 → ℂ) =ᵐ[volume]
          (fun v => ∑ j ∈ t, c j * bumpFn j v) := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero _ _ _
        | @insert a t hat ih =>
          rw [Finset.sum_insert hat]
          filter_upwards [Lp.coeFn_add (c a • (eVec a).1) (∑ j ∈ t, c j • (eVec j).1),
            Lp.coeFn_smul (c a) (eVec a).1, (memLp_bumpFn a).coeFn_toLp, ih] with v h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
          change c a * ((memLp_bumpFn a).toLp (bumpFn a) : V2 → ℂ) v +
            (↑(∑ j ∈ t, c j • (eVec j).1) : V2 → ℂ) v = _
          rw [h3, h4, Finset.sum_insert hat]
      have h0 : (↑(∑ j ∈ s, c j • (eVec j).1) : V2 → ℂ) =ᵐ[volume] 0 := by
        rw [hval]; exact Lp.coeFn_zero _ _ _
      exact (hfin s).symm.trans h0
    by_contra hci
    have hpos : (0 : ℝ≥0∞) < volume (Metric.ball (![((i + 2 : ℕ) : ℂ), 0] : V2) (1 / 4)) :=
      Metric.measure_ball_pos volume _ (by norm_num)
    have hsub : Metric.ball (![((i + 2 : ℕ) : ℂ), 0] : V2) (1 / 4) ⊆
        {v | ∑ j ∈ s, c j * bumpFn j v ≠ 0} := by
      intro v hv
      change ∑ j ∈ s, c j * bumpFn j v ≠ 0
      rw [Finset.sum_eq_single i]
      · rw [bumpFn_on_ball i hv, mul_one]; exact hci
      · intro j _ hji; rw [bumpFn_disjoint hji hv, mul_zero]
      · intro hni; exact (hni hi).elim
    have hzero : volume {v | ∑ j ∈ s, c j * bumpFn j v ≠ 0} = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at hae
      exact hae
    exact (ne_of_gt hpos) (le_antisymm ((measure_mono hsub).trans hzero.le) bot_le)
  have hcard := hli.cardinal_lift_le_rank
  have hlt := Module.rank_lt_aleph0 ℂ OddL2
  rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat] at hcard
  exact not_lt_of_ge hcard hlt

/-! #### Strong continuity of `piSL` and `piOdd` -/

private lemma continuous_piSL_of_cc {φ : V2 → ℂ} (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    (hφm : MemLp φ 2 volume) :
    Continuous (fun g : SL2C => piSL g (hφm.toLp φ)) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := (hφs.isBounded.subset_closedBall (0 : V2))
  let R₀ : ℝ := max R 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsupp : ∀ v : V2, R₀ < ‖v‖ → φ v = 0 := by
    intro v hv
    by_contra hne
    have hmem : v ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne)
    have hle : ‖v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have : R ≤ R₀ := le_max_left R 1
    linarith
  -- Bound on matrix entries near g₀:
  let C : ℝ := ‖g₀.1 0 0‖ + ‖g₀.1 0 1‖ + ‖g₀.1 1 0‖ + ‖g₀.1 1 1‖ + 2
  have hC : 0 < C := by positivity
  let K : Set V2 := Metric.closedBall (0 : V2) (C * R₀ + 1)
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hK_fin : volume K < ⊤ := measure_closedBall_lt_top
  have hvol_pos : 0 < Real.sqrt (volume K).toReal + 1 := by positivity
  let η : ℝ := ε / (2 * (Real.sqrt (volume K).toReal + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have huc : UniformContinuous φ := hφs.uniformContinuous_of_continuous hφc
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp huc η hη
  -- Require slDist g g₀ < min 1 (δ / (2 * (C * R₀ + 2)))
  let δg : ℝ := min (1 / 2) (δ / (2 * (C * R₀ + 2)))
  have hδg : 0 < δg := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hopen : IsOpen {g : SL2C | slDist g g₀ < δg} :=
    isOpen_lt (continuous_slDist_left g₀) continuous_const
  have hnhds : {g : SL2C | slDist g g₀ < δg} ∈ 𝓝 g₀ :=
    hopen.mem_nhds (by simpa [slDist] using hδg)
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨{g : SL2C | slDist g g₀ < δg}, hnhds, fun g hg => ?_⟩
  -- For any v ∈ V2: if v ∉ K, then both g⁻¹ v and g₀⁻¹ v have norm > R₀, so φ vanishes!
  have hmul_le : ∀ (h : SL2C) (v : V2),
      ‖actV2 h v‖ ≤ (‖h.1 0 0‖ + ‖h.1 0 1‖ + ‖h.1 1 0‖ + ‖h.1 1 1‖) * ‖v‖ := by
    intro h v
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h0 : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v 0
    have h1 : ‖v 1‖ ≤ ‖v‖ := norm_le_pi_norm v 1
    rw [actV2_apply]
    calc ‖h.1 i 0 * v 0 + h.1 i 1 * v 1‖
        ≤ ‖h.1 i 0‖ * ‖v 0‖ + ‖h.1 i 1‖ * ‖v 1‖ := (norm_add_le _ _).trans (by simp)
      _ ≤ ‖h.1 i 0‖ * ‖v‖ + ‖h.1 i 1‖ * ‖v‖ := by
          nlinarith [norm_nonneg (h.1 i 0), norm_nonneg (h.1 i 1)]
      _ ≤ (‖h.1 0 0‖ + ‖h.1 0 1‖ + ‖h.1 1 0‖ + ‖h.1 1 1‖) * ‖v‖ := by
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
            nlinarith [norm_nonneg v, norm_nonneg (h.1 0 0), norm_nonneg (h.1 0 1),
              norm_nonneg (h.1 1 0), norm_nonneg (h.1 1 1)]
  have hnorm_g_le : ‖g.1 0 0‖ + ‖g.1 0 1‖ + ‖g.1 1 0‖ + ‖g.1 1 1‖ ≤ C := by
    have hle1 : slDist g g₀ < 1 / 2 := lt_of_lt_of_le hg (min_le_left _ _)
    have htri : ∀ i j, ‖g.1 i j‖ ≤ ‖g.1 i j - g₀.1 i j‖ + ‖g₀.1 i j‖ := fun i j => by
      calc ‖g.1 i j‖ = ‖(g.1 i j - g₀.1 i j) + g₀.1 i j‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    dsimp [slDist] at hle1
    dsimp [C]
    linarith [htri 0 0, htri 0 1, htri 1 0, htri 1 1]
  have hinv_diff : ∀ v : V2, ‖actV2 g⁻¹ v - actV2 g₀⁻¹ v‖ ≤ slDist g g₀ * ‖v‖ := by
    intro v
    rw [pi_norm_le_iff_of_nonneg (by dsimp [slDist]; positivity)]
    intro i
    have h0 : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v 0
    have h1 : ‖v 1‖ ≤ ‖v‖ := norm_le_pi_norm v 1
    rw [Pi.sub_apply, actV2_apply, actV2_apply]
    have hrew : (g⁻¹.1 i 0 * v 0 + g⁻¹.1 i 1 * v 1) - (g₀⁻¹.1 i 0 * v 0 + g₀⁻¹.1 i 1 * v 1) =
        (g⁻¹.1 i 0 - g₀⁻¹.1 i 0) * v 0 + (g⁻¹.1 i 1 - g₀⁻¹.1 i 1) * v 1 := by ring
    rw [hrew]
    calc ‖(g⁻¹.1 i 0 - g₀⁻¹.1 i 0) * v 0 + (g⁻¹.1 i 1 - g₀⁻¹.1 i 1) * v 1‖
        ≤ ‖g⁻¹.1 i 0 - g₀⁻¹.1 i 0‖ * ‖v 0‖ + ‖g⁻¹.1 i 1 - g₀⁻¹.1 i 1‖ * ‖v 1‖ :=
          (norm_add_le _ _).trans (by simp)
      _ ≤ (‖g⁻¹.1 i 0 - g₀⁻¹.1 i 0‖ + ‖g⁻¹.1 i 1 - g₀⁻¹.1 i 1‖) * ‖v‖ := by
          nlinarith [norm_nonneg (g⁻¹.1 i 0 - g₀⁻¹.1 i 0), norm_nonneg (g⁻¹.1 i 1 - g₀⁻¹.1 i 1)]
      _ ≤ slDist g g₀ * ‖v‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
          unfold slDist
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
          · rw [sl_inv_00, sl_inv_00, sl_inv_01, sl_inv_01]
            have : ‖-g.1 0 1 - -g₀.1 0 1‖ = ‖g.1 0 1 - g₀.1 0 1‖ := by
              rw [show -g.1 0 1 - -g₀.1 0 1 = -(g.1 0 1 - g₀.1 0 1) by ring, norm_neg]
            rw [this]; linarith [norm_nonneg (g.1 0 0 - g₀.1 0 0), norm_nonneg (g.1 1 0 - g₀.1 1 0)]
          · rw [sl_inv_10, sl_inv_10, sl_inv_11, sl_inv_11]
            have : ‖-g.1 1 0 - -g₀.1 1 0‖ = ‖g.1 1 0 - g₀.1 1 0‖ := by
              rw [show -g.1 1 0 - -g₀.1 1 0 = -(g.1 1 0 - g₀.1 1 0) by ring, norm_neg]
            rw [this]; linarith [norm_nonneg (g.1 0 1 - g₀.1 0 1), norm_nonneg (g.1 1 1 - g₀.1 1 1)]
  have hpw : ∀ v : V2, ‖φ (actV2 g⁻¹ v) - φ (actV2 g₀⁻¹ v)‖ ≤ K.indicator (fun _ => η) v := by
    intro v
    by_cases hv : v ∈ K
    · rw [Set.indicator_of_mem hv]
      have hv_norm : ‖v‖ ≤ C * R₀ + 1 := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hv
      have hdist : dist (actV2 g⁻¹ v) (actV2 g₀⁻¹ v) < δ := by
        rw [dist_eq_norm]
        have hlt2 : slDist g g₀ < δ / (2 * (C * R₀ + 2)) := lt_of_lt_of_le hg (min_le_right _ _)
        calc ‖actV2 g⁻¹ v - actV2 g₀⁻¹ v‖ ≤ slDist g g₀ * ‖v‖ := hinv_diff v
          _ ≤ slDist g g₀ * (C * R₀ + 1) :=
              mul_le_mul_of_nonneg_left hv_norm (by dsimp [slDist]; positivity)
          _ < (δ / (2 * (C * R₀ + 2))) * (C * R₀ + 1) :=
              mul_lt_mul_of_pos_right hlt2 (by positivity)
          _ < δ := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith [hδ, mul_pos hC hR₀]
      rw [← dist_eq_norm]
      exact (hδ_unif hdist).le
    · rw [Set.indicator_of_notMem hv]
      have hv_gt : C * R₀ + 1 < ‖v‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hv
      have hg_gt : R₀ < ‖actV2 g⁻¹ v‖ := by
        have h1 : ‖v‖ = ‖actV2 g (actV2 g⁻¹ v)‖ := by rw [← actV2_mul, mul_inv_cancel, actV2_one]
        have h2 : ‖v‖ ≤ C * ‖actV2 g⁻¹ v‖ := by
          rw [h1]
          exact (hmul_le g (actV2 g⁻¹ v)).trans
            (mul_le_mul_of_nonneg_right hnorm_g_le (norm_nonneg _))
        nlinarith
      have hg0_gt : R₀ < ‖actV2 g₀⁻¹ v‖ := by
        have h1 : ‖v‖ = ‖actV2 g₀ (actV2 g₀⁻¹ v)‖ := by rw [← actV2_mul, mul_inv_cancel, actV2_one]
        have h2 : ‖v‖ ≤ C * ‖actV2 g₀⁻¹ v‖ := by
          rw [h1]
          exact (hmul_le g₀ (actV2 g₀⁻¹ v)).trans
            (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _))
        nlinarith
      rw [hsupp _ hg_gt, hsupp _ hg0_gt, sub_self, norm_zero]
  -- Now bound the L² norm!
  rw [dist_eq_norm, Lp.norm_def]
  have hae : (↑(piSL g (hφm.toLp φ) - piSL g₀ (hφm.toLp φ)) : V2 → ℂ) =ᵐ[volume]
      (fun v => φ (actV2 g⁻¹ v) - φ (actV2 g₀⁻¹ v)) := by
    filter_upwards [Lp.coeFn_sub (piSL g (hφm.toLp φ)) (piSL g₀ (hφm.toLp φ)),
      Lp.coeFn_compMeasurePreserving (hφm.toLp φ) (mp_actV2 g⁻¹),
      Lp.coeFn_compMeasurePreserving (hφm.toLp φ) (mp_actV2 g₀⁻¹),
      (mp_actV2 g⁻¹).quasiMeasurePreserving.ae hφm.coeFn_toLp,
      (mp_actV2 g₀⁻¹).quasiMeasurePreserving.ae hφm.coeFn_toLp] with v h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply]
    change (Lp.compMeasurePreserving _ _ _) v - (Lp.compMeasurePreserving _ _ _) v = _
    rw [h2, h3]
    simp only [Function.comp_apply] at h4 h5 ⊢
    rw [h4, h5]
  rw [eLpNorm_congr_ae hae]
  have hle_eLp : eLpNorm (fun v => φ (actV2 g⁻¹ v) - φ (actV2 g₀⁻¹ v)) 2 volume ≤
      eLpNorm (K.indicator fun _ => η) 2 volume :=
    eLpNorm_mono (fun v => by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => hη.le) v)]
      exact hpw v)
  have hind : eLpNorm (K.indicator fun _ => η) 2 volume =
      ENNReal.ofReal η * (volume K) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_indicator_const hK_meas (by norm_num) (by norm_num),
      Real.enorm_eq_ofReal hη.le, ENNReal.toReal_ofNat]
  have hfin_rhs : eLpNorm (K.indicator fun _ => η) 2 volume ≠ ⊤ := by
    rw [hind]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK_fin.ne)
  have htoReal : (eLpNorm (fun v => φ (actV2 g⁻¹ v) - φ (actV2 g₀⁻¹ v)) 2 volume).toReal ≤
      (eLpNorm (K.indicator fun _ => η) 2 volume).toReal :=
    ENNReal.toReal_mono hfin_rhs hle_eLp
  rw [hind, ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le, ← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow] at htoReal
  calc (eLpNorm (fun v => φ (actV2 g⁻¹ v) - φ (actV2 g₀⁻¹ v)) 2 volume).toReal
      ≤ η * Real.sqrt (volume K).toReal := htoReal
    _ < η * (Real.sqrt (volume K).toReal + 1) := by nlinarith
    _ = ε / 2 := by dsimp [η]; field_simp [hvol_pos.ne']
    _ < ε := by linarith

private lemma continuous_piSL (f : L2V2) : Continuous (fun g : SL2C => piSL g f) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hf_mem : MemLp (f : V2 → ℂ) 2 volume := Lp.memLp f
  obtain ⟨φ, hφs, hφ_sub, hφc, hφm⟩ :=
    hf_mem.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 3)).ne'
  let φL : L2V2 := hφm.toLp φ
  have hdist_f : ‖f - φL‖ ≤ ε / 3 := by
    rw [Lp.norm_def]
    have hae : (↑(f - φL) : V2 → ℂ) =ᵐ[volume] (f : V2 → ℂ) - φ := by
      filter_upwards [Lp.coeFn_sub f φL, hφm.coeFn_toLp] with v h1 h2
      change (↑(f - φL) : V2 → ℂ) v = (f : V2 → ℂ) v - φ v
      rw [h1, Pi.sub_apply, h2]
    rw [eLpNorm_congr_ae hae]
    calc (eLpNorm ((f : V2 → ℂ) - φ) 2 volume).toReal
        ≤ (ENNReal.ofReal (ε / 3)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_sub
      _ = ε / 3 := ENNReal.toReal_ofReal (by linarith)
  have hcont := (continuous_piSL_of_cc hφc hφs hφm).continuousAt (x := g₀)
  have hev := (Metric.tendsto_nhds.mp hcont) (ε / 4) (by linarith)
  filter_upwards [hev] with g hg
  rw [dist_eq_norm] at hg ⊢
  calc ‖piSL g f - piSL g₀ f‖
      = ‖(piSL g (f - φL)) + (piSL g φL - piSL g₀ φL) - (piSL g₀ (f - φL))‖ := by
        simp [map_sub]
    _ ≤ ‖piSL g (f - φL) + (piSL g φL - piSL g₀ φL)‖ + ‖piSL g₀ (f - φL)‖ := norm_sub_le _ _
    _ ≤ ‖piSL g (f - φL)‖ + ‖piSL g φL - piSL g₀ φL‖ + ‖piSL g₀ (f - φL)‖ := by
        linarith [norm_add_le (piSL g (f - φL)) (piSL g φL - piSL g₀ φL)]
    _ = ‖f - φL‖ + ‖piSL g φL - piSL g₀ φL‖ + ‖f - φL‖ := by
        rw [(piSL g).norm_map, (piSL g₀).norm_map]
    _ < ε := by linarith

private lemma continuous_piOdd (v : OddL2) : Continuous (fun g : SL2C => piOdd g v) :=
  Continuous.subtype_mk (continuous_piSL v.1) _

/-! #### Canonical Borel section `canonRep`, projective representation `U`, cocycle `σ` -/

private def coord8 (g : SL2C) : Fin 8 → ℝ :=
  ![(g.1 0 0).re, (g.1 0 0).im, (g.1 0 1).re, (g.1 0 1).im,
    (g.1 1 0).re, (g.1 1 0).im, (g.1 1 1).re, (g.1 1 1).im]

private lemma continuous_coord8 (k : Fin 8) : Continuous (fun g : SL2C => coord8 g k) := by
  fin_cases k <;> simp [coord8]
  · exact Complex.continuous_re.comp (continuous_sl_entry 0 0)
  · exact Complex.continuous_im.comp (continuous_sl_entry 0 0)
  · exact Complex.continuous_re.comp (continuous_sl_entry 0 1)
  · exact Complex.continuous_im.comp (continuous_sl_entry 0 1)
  · exact Complex.continuous_re.comp (continuous_sl_entry 1 0)
  · exact Complex.continuous_im.comp (continuous_sl_entry 1 0)
  · exact Complex.continuous_re.comp (continuous_sl_entry 1 1)
  · exact Complex.continuous_im.comp (continuous_sl_entry 1 1)

private lemma coord8_negI (g : SL2C) (k : Fin 8) : coord8 (negI * g) k = -(coord8 g k) := by
  fin_cases k <;> simp [coord8, negI_mul_apply]

private lemma coord8_exists_ne_zero (g : SL2C) : ∃ k : Fin 8, coord8 g k ≠ 0 := by
  by_contra hall
  push Not at hall
  have h00 : g.1 0 0 = 0 := Complex.ext (hall 0) (hall 1)
  have h01 : g.1 0 1 = 0 := Complex.ext (hall 2) (hall 3)
  have hd := sl_det g
  rw [h00, h01] at hd
  norm_num at hd

private def isPos (g : SL2C) : Prop :=
  ∃ k : Fin 8, (∀ j : Fin 8, j < k → coord8 g j = 0) ∧ 0 < coord8 g k

private lemma isPos_xor (g : SL2C) :
    (isPos g ∧ ¬ isPos (negI * g)) ∨ (¬ isPos g ∧ isPos (negI * g)) := by
  have hex := coord8_exists_ne_zero g
  classical
  let S : Finset (Fin 8) := Finset.univ.filter (fun k => coord8 g k ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let k₀ := S.min' hSne
  have hk₀_ne : coord8 g k₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hk₀_zero : ∀ j < k₀, coord8 g j = 0 := by
    intro j hj
    by_contra hjne
    have : k₀ ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩)
    exact not_lt_of_ge this hj
  have huniq : ∀ k, (∀ j < k, coord8 g j = 0) → coord8 g k ≠ 0 → k = k₀ := by
    intro k hkz hkne
    rcases lt_trichotomy k k₀ with hlt | heq | hgt
    · exact (hkne (hk₀_zero k hlt)).elim
    · exact heq
    · exact (hk₀_ne (hkz k₀ hgt)).elim
  rcases lt_or_gt_of_ne hk₀_ne with hneg | hpos
  · right
    refine ⟨?_, ⟨k₀, fun j hj => by rw [coord8_negI, hk₀_zero j hj, neg_zero],
      by rw [coord8_negI]; linarith⟩⟩
    rintro ⟨k, hkz, hkpos⟩
    have := huniq k hkz (ne_of_gt hkpos)
    rw [this] at hkpos
    linarith
  · left
    refine ⟨⟨k₀, hk₀_zero, hpos⟩, ?_⟩
    rintro ⟨k, hkz, hkpos⟩
    have hkz' : ∀ j < k, coord8 g j = 0 := fun j hj => by
      have := hkz j hj; rw [coord8_negI, neg_eq_zero] at this; exact this
    have hkpos' : coord8 g k < 0 := by rw [coord8_negI] at hkpos; linarith
    have := huniq k hkz' (ne_of_lt hkpos')
    rw [this] at hkpos'
    linarith

private noncomputable def canonRep (x : PSL2C) : SL2C := by
  classical
  exact if isPos (Quotient.out x) then Quotient.out x else negI * Quotient.out x

private lemma q_canonRep (x : PSL2C) : q (canonRep x) = x := by
  classical
  dsimp [canonRep]
  split_ifs
  · exact Quotient.out_eq x
  · rw [q_negI_mul]; exact Quotient.out_eq x

private lemma isPos_canonRep (x : PSL2C) : isPos (canonRep x) := by
  classical
  dsimp [canonRep]
  split_ifs with h
  · exact h
  · rcases isPos_xor (Quotient.out x) with ⟨hp, _⟩ | ⟨_, hnp⟩
    · exact (h hp).elim
    · exact hnp

private lemma canonRep_q_of_isPos {g : SL2C} (hg : isPos g) : canonRep (q g) = g := by
  have hq : q (canonRep (q g)) = q g := q_canonRep (q g)
  rcases (q_eq_iff _ _).mp hq with h1 | h2
  · exact h1
  · exfalso
    have hp := isPos_canonRep (q g)
    rw [h2] at hp
    rcases isPos_xor g with ⟨_, hno⟩ | ⟨hno, _⟩
    · exact hno hp
    · exact hno hg

private lemma canonRep_q_of_not_isPos {g : SL2C} (hg : ¬ isPos g) : canonRep (q g) = negI * g := by
  have hnp : isPos (negI * g) := (isPos_xor g).resolve_left (fun h => hg h.1) |>.2
  rw [← q_negI_mul g, canonRep_q_of_isPos hnp]

private lemma measurable_canonRep [MeasurableSpace PSL2C] [BorelSpace PSL2C] :
    Measurable canonRep := by
  -- Partition PSL2C into 8 measurable sets P k where k is first nonzero coord8!
  let P : Fin 8 → Set PSL2C := fun k =>
    q '' {g : SL2C | (∀ j : Fin 8, j < k → coord8 g j = 0) ∧ 0 < coord8 g k}
  have hP_meas : ∀ k : Fin 8, MeasurableSet (P k) := fun k => by
    have heq : P k = (⋂ j ∈ {j : Fin 8 | j < k},
        (q '' {g : SL2C | coord8 g j ≠ 0})ᶜ) ∩ (q '' {g : SL2C | coord8 g k ≠ 0}) := by
      ext x
      obtain ⟨g, rfl⟩ := q_surj x
      simp only [P, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_image,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, ⟨hzero, hpos⟩, hqa⟩
        rcases (q_eq_iff a g).mp hqa with rfl | hEq
        · refine ⟨fun j hj ⟨b, hb, hqb⟩ => ?_, a, ne_of_gt hpos, rfl⟩
          rcases (q_eq_iff b a).mp hqb with rfl | hEq2
          · exact hb (hzero j hj)
          · rw [hEq2, coord8_negI, hzero j hj, neg_zero] at hb; exact hb rfl
        · refine ⟨fun j hj ⟨b, hb, hqb⟩ => ?_, g, ?_, rfl⟩
          · have hzg : coord8 g j = 0 := by
              have := hzero j hj; rw [hEq, coord8_negI, neg_eq_zero] at this; exact this
            rcases (q_eq_iff b g).mp hqb with rfl | hEq2
            · exact hb hzg
            · rw [hEq2, coord8_negI, hzg, neg_zero] at hb; exact hb rfl
          · rw [hEq, coord8_negI] at hpos; linarith
      · rintro ⟨hzero, a, ha, hqa⟩
        have hgk : coord8 g k ≠ 0 := by
          rcases (q_eq_iff a g).mp hqa with rfl | rfl
          · exact ha
          · rw [coord8_negI] at ha; exact neg_ne_zero.mp ha
        have hgz : ∀ j < k, coord8 g j = 0 := fun j hj => by
          by_contra hne
          exact hzero j hj ⟨g, hne, rfl⟩
        rcases lt_or_gt_of_ne hgk with hlt | hgt
        · exact ⟨negI * g, ⟨fun j hj => by rw [coord8_negI, hgz j hj, neg_zero],
            by rw [coord8_negI]; linarith⟩, q_negI_mul g⟩
        · exact ⟨g, ⟨hgz, hgt⟩, rfl⟩
    rw [heq]
    refine (MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_).inter ?_
    · exact (isOpenMap_q _
        (isOpen_ne_fun (continuous_coord8 j) continuous_const)).measurableSet.compl
    · exact (isOpenMap_q _ (isOpen_ne_fun (continuous_coord8 k) continuous_const)).measurableSet
  have hP_cont : ∀ k : Fin 8, ContinuousOn canonRep (P k) := fun k => by
    rw [continuousOn_iff_continuous_domRestrict, continuous_def]
    intro W hW
    rw [isOpen_induced_iff]
    let S : Set SL2C := {g | 0 < coord8 g k} ∩ W
    have hS : IsOpen S := (isOpen_lt continuous_const (continuous_coord8 k)).inter hW
    refine ⟨q '' S, isOpenMap_q _ hS, ?_⟩
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.domRestrict_apply, Set.mem_image]
    rcases hx with ⟨g, ⟨hzero, hpos⟩, rfl⟩
    have hcan : canonRep (q g) = g := canonRep_q_of_isPos ⟨k, hzero, hpos⟩
    rw [hcan]
    constructor
    · rintro ⟨a, ⟨ha_pos, haW⟩, hqa⟩
      rcases (q_eq_iff a g).mp hqa with rfl | hEq
      · exact haW
      · change 0 < coord8 a k at ha_pos
        rw [hEq, coord8_negI] at ha_pos; linarith
    · intro hgW
      exact ⟨g, ⟨hpos, hgW⟩, rfl⟩
  intro W hW
  have hcov : (Set.univ : Set PSL2C) = ⋃ k : Fin 8, P k := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    obtain ⟨k, hzk, hpk⟩ := isPos_canonRep x
    exact ⟨k, canonRep x, ⟨hzk, hpk⟩, q_canonRep x⟩
  have hsplit : canonRep ⁻¹' W = ⋃ k : Fin 8, (P k ∩ canonRep ⁻¹' W) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro hx
      have : x ∈ ⋃ k : Fin 8, P k := by rw [← hcov]; trivial
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp this
      exact ⟨k, hk, hx⟩
    · rintro ⟨_, _, hx⟩; exact hx
  rw [hsplit]
  refine MeasurableSet.iUnion fun k => ?_
  have hmeas_on := (continuousOn_iff_continuous_domRestrict.mp (hP_cont k)).measurable
  have hsub := hmeas_on hW
  have hcoe := (MeasurableEmbedding.subtype_coe (hP_meas k)).measurableSet_image.mpr hsub
  have heq : Subtype.val '' ((Set.domRestrict (P k) canonRep) ⁻¹' W) = P k ∩ canonRep ⁻¹' W := by
    ext x; constructor
    · rintro ⟨⟨y, hy⟩, hyW, rfl⟩; exact ⟨hy, hyW⟩
    · rintro ⟨hxP, hxW⟩; exact ⟨⟨x, hxP⟩, hxW, rfl⟩
  rwa [← heq]

private lemma measurableSet_isPos : MeasurableSet {g : SL2C | isPos g} := by
  have heq : {g : SL2C | isPos g} =
      ⋃ k : Fin 8, ((⋂ j ∈ {j : Fin 8 | j < k}, {g : SL2C | coord8 g j = 0}) ∩
        {g : SL2C | 0 < coord8 g k}) := by
    ext g; simp [isPos]
  rw [heq]
  refine MeasurableSet.iUnion fun k =>
    (MeasurableSet.biInter (Set.to_countable _) fun j _ =>
      (isClosed_eq (continuous_coord8 j) continuous_const).measurableSet).inter
    (isOpen_lt continuous_const (continuous_coord8 k)).measurableSet

private noncomputable def U_rep (x : PSL2C) : OddL2 ≃ₗᵢ[ℂ] OddL2 :=
  piOdd (canonRep x)

private noncomputable def σ_coc (x y : PSL2C) : Circle := by
  classical
  exact if isPos (canonRep x * canonRep y) then 1 else -1

private lemma isProjRep_U [MeasurableSpace PSL2C] [BorelSpace PSL2C] :
    OMA.S_mo_306468.IsProjectiveUnitaryRep U_rep σ_coc := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y v
    have hqxy : x * y = q (canonRep x * canonRep y) := by
      rw [map_mul, q_canonRep, q_canonRep]
    by_cases hp : isPos (canonRep x * canonRep y)
    · have hσ : σ_coc x y = 1 := by classical dsimp [σ_coc]; exact if_pos hp
      have heq : canonRep (x * y) = canonRep x * canonRep y := by
        rw [hqxy, canonRep_q_of_isPos hp]
      dsimp [U_rep]
      rw [hσ, heq, ← piOdd_mul]
      simp
    · have hσ : σ_coc x y = -1 := by classical dsimp [σ_coc]; exact if_neg hp
      have heq : canonRep (x * y) = negI * (canonRep x * canonRep y) := by
        rw [hqxy, canonRep_q_of_not_isPos hp]
      dsimp [U_rep]
      rw [hσ, heq, piOdd_mul negI (canonRep x * canonRep y) v, piOdd_negI, ← piOdd_mul]
      simp
  · classical
    have hmul : Measurable (fun p : PSL2C × PSL2C => canonRep p.1 * canonRep p.2) :=
      continuous_mul.measurable.comp
        ((measurable_canonRep.comp measurable_fst).prodMk (measurable_canonRep.comp measurable_snd))
    have hset : MeasurableSet {p : PSL2C × PSL2C | isPos (canonRep p.1 * canonRep p.2)} :=
      measurableSet_isPos.preimage hmul
    have hfn : (fun p : PSL2C × PSL2C => (σ_coc p.1 p.2 : ℂ)) =
        Set.piecewise {p | isPos (canonRep p.1 * canonRep p.2)}
          (fun _ => (1 : ℂ)) (fun _ => (-1 : ℂ)) := by
      ext p
      dsimp [σ_coc, Set.piecewise]
      split_ifs <;> simp
    rw [hfn]
    exact Measurable.piecewise hset measurable_const measurable_const
  · intro g₀
    let V := (chartAtP g₀).source
    have hV : V ∈ 𝓝 g₀ := (chartAtP g₀).open_source.mem_nhds (mem_chartAtP_source g₀)
    let liftSL : PSL2C → SL2C := fun x => canonRep g₀ * inv0SL (chartAtP g₀ x)
    let lift : PSL2C → OddL2 ≃ₗᵢ[ℂ] OddL2 := fun x => piOdd (liftSL x)
    refine ⟨V, hV, lift, ?_, ?_⟩
    · intro x hx
      have hq_lift : q (liftSL x) = x := by
        dsimp [liftSL]
        rw [map_mul, q_canonRep, ← chartAtP_symm g₀]
        exact (chartAtP g₀).left_inv hx
      have hq_eq : q (liftSL x) = q (canonRep x) := hq_lift.trans (q_canonRep x).symm
      rcases (q_eq_iff _ _).mp hq_eq with h1 | h2
      · exact ⟨1, fun v => by simp [lift, U_rep, h1]⟩
      · exact ⟨-1, fun v => by simp [lift, U_rep, h2, piOdd_mul, piOdd_negI]⟩
    · intro v
      have hcont_liftSL : ContinuousOn liftSL V :=
        continuousOn_const.mul
          (continuousOn_inv0SL.comp (chartAtP g₀).continuousOn (chartAtP g₀).mapsTo)
      exact (continuous_piOdd v).comp_continuousOn hcont_liftSL

/-! ### Section 6: Refutation of `CanDeprojectivize GammaP U_rep` -/

private def aSL : SL2C := mkSL Complex.I 0 0 (-Complex.I) (by simp)
private def bSL : SL2C := mkSL 0 1 (-1) 0 (by ring)

private lemma aSL_mem : aSL ∈ SL2Zi := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [aSL, mkSL_coe]
  · exact ⟨⟨0, 1⟩, by simp [zToC]⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨⟨0, -1⟩, by simp [zToC]⟩

private lemma bSL_mem : bSL ∈ SL2Zi := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [bSL, mkSL_coe]
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩
  · exact ⟨0, by simp⟩

private lemma aSL_bSL_anticomm : aSL * bSL = negI * (bSL * aSL) := by
  apply sl_ext <;> rw [negI_mul_apply] <;> simp [sl_mul_apply, aSL, bSL, mkSL_coe]

private lemma anticomm_sign {x y a b : SL2C} (hab : a * b = negI * (b * a))
    (hx : x = a ∨ x = negI * a) (hy : y = b ∨ y = negI * b) :
    x * y = negI * (y * x) := by
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact hab
  · rw [hy]
    calc x * (negI * b) = (x * negI) * b := (mul_assoc _ _ _).symm
      _ = (negI * x) * b := by rw [negI_comm]
      _ = negI * (x * b) := mul_assoc _ _ _
      _ = negI * (negI * (b * x)) := by rw [hab]
      _ = negI * (negI * b * x) := by rw [mul_assoc]
  · rw [hx]
    calc negI * a * y = negI * (a * y) := mul_assoc _ _ _
      _ = negI * (negI * (y * a)) := by rw [hab]
      _ = y * a := by rw [← mul_assoc, negI_mul_self, one_mul]
      _ = (negI * negI) * (y * a) := by rw [negI_mul_self, one_mul]
      _ = negI * (negI * y * a) := by rw [mul_assoc, mul_assoc]
      _ = negI * (y * negI * a) := by rw [← negI_comm y]
      _ = negI * (y * (negI * a)) := by rw [mul_assoc]
  · rw [hx, hy]
    calc negI * a * (negI * b) = negI * (a * (negI * b)) := mul_assoc _ _ _
      _ = negI * ((a * negI) * b) := by rw [← mul_assoc a negI b]
      _ = negI * ((negI * a) * b) := by rw [negI_comm a]
      _ = negI * (negI * (a * b)) := by rw [mul_assoc]
      _ = (negI * negI) * (a * b) := (mul_assoc _ _ _).symm
      _ = a * b := by rw [negI_mul_self, one_mul]
      _ = negI * (b * a) := hab
      _ = (negI * b) * a := (mul_assoc _ _ _).symm
      _ = (b * negI) * a := by rw [negI_comm]
      _ = b * (negI * a) := mul_assoc _ _ _
      _ = (negI * negI) * (b * (negI * a)) := by rw [negI_mul_self, one_mul]
      _ = negI * (negI * (b * (negI * a))) := mul_assoc _ _ _
      _ = negI * (negI * b * (negI * a)) := by rw [← mul_assoc negI b (negI * a)]

private lemma not_deproj_core (c : GammaP → ℂˣ)
    (hc : ∀ (γ₁ γ₂ : GammaP) (v : OddL2),
      (c γ₁ : ℂ) • U_rep γ₁.1 ((c γ₂ : ℂ) • U_rep γ₂.1 v) =
        (c (γ₁ * γ₂) : ℂ) • U_rep (γ₁ * γ₂).1 v)
    (a b : GammaP) (v₀ : OddL2) (hv₀ : v₀ ≠ 0) (hab : a * b = b * a)
    (hanti : canonRep a.1 * canonRep b.1 = negI * (canonRep b.1 * canonRep a.1)) : False := by
  have h1 := hc a b v₀
  have h2 := hc b a v₀
  rw [hab] at h1
  have heq : (c a : ℂ) • U_rep a.1 ((c b : ℂ) • U_rep b.1 v₀) =
      (c b : ℂ) • U_rep b.1 ((c a : ℂ) • U_rep a.1 v₀) := h1.trans h2.symm
  have hL : (c a : ℂ) • U_rep a.1 ((c b : ℂ) • U_rep b.1 v₀) =
      ((c a : ℂ) * (c b : ℂ)) • piOdd (canonRep a.1 * canonRep b.1) v₀ := by
    dsimp [U_rep]
    rw [map_smul, smul_smul, piOdd_mul]
  have hR : (c b : ℂ) • U_rep b.1 ((c a : ℂ) • U_rep a.1 v₀) =
      ((c a : ℂ) * (c b : ℂ)) • piOdd (canonRep b.1 * canonRep a.1) v₀ := by
    dsimp [U_rep]
    rw [map_smul, smul_smul, mul_comm (c b : ℂ) (c a : ℂ), piOdd_mul]
  rw [hL, hR, hanti, piOdd_mul, piOdd_negI, smul_neg] at heq
  set w : OddL2 := piOdd (canonRep b.1 * canonRep a.1) v₀
  have hw : w ≠ 0 := fun hw0 =>
    hv₀ ((piOdd (canonRep b.1 * canonRep a.1)).injective (by rw [map_zero]; exact hw0))
  have hzero : ((2 : ℂ) * ((c a : ℂ) * (c b : ℂ))) • w = 0 := by
    have hadd : ((c a : ℂ) * (c b : ℂ)) • w + ((c a : ℂ) * (c b : ℂ)) • w = 0 :=
      add_eq_zero_iff_neg_eq.mpr heq
    rw [two_mul, add_smul]
    exact hadd
  have hscal : (2 : ℂ) * ((c a : ℂ) * (c b : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (c a).ne_zero (c b).ne_zero)
  exact hw ((smul_eq_zero.mp hzero).resolve_left hscal)

private lemma not_deproj : ¬ OMA.S_mo_306468.CanDeprojectivize GammaP U_rep := by
  rintro ⟨c, hc⟩
  let a : GammaP := ⟨q aSL, ⟨aSL, aSL_mem, rfl⟩⟩
  let b : GammaP := ⟨q bSL, ⟨bSL, bSL_mem, rfl⟩⟩
  have hab : a * b = b * a := by
    apply Subtype.ext
    change q aSL * q bSL = q bSL * q aSL
    rw [← map_mul, ← map_mul, aSL_bSL_anticomm, q_negI_mul]
  have hanti : canonRep a.1 * canonRep b.1 = negI * (canonRep b.1 * canonRep a.1) :=
    anticomm_sign aSL_bSL_anticomm ((q_eq_iff _ _).mp (q_canonRep a.1))
      ((q_eq_iff _ _).mp (q_canonRep b.1))
  exact not_deproj_core c hc a b (eVec 0) (eVec_ne_zero 0) hab hanti

end MO306468Proof

open scoped Manifold ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306468.main) := by
  intro hmain
  have : T2Space MO306468Proof.PSL2C := MO306468Proof.t2_PSL2C
  have : LocallyCompactSpace MO306468Proof.PSL2C := MO306468Proof.locallyCompact_PSL2C
  have : SecondCountableTopology MO306468Proof.PSL2C := MO306468Proof.secondCountable_PSL2C
  have : LieGroup 𝓘(ℝ, MO306468Proof.E6) ∞ MO306468Proof.PSL2C := MO306468Proof.lieGroup_PSL2C
  let _ : MeasurableSpace MO306468Proof.PSL2C := borel MO306468Proof.PSL2C
  have : BorelSpace MO306468Proof.PSL2C := ⟨rfl⟩
  let μ : MeasureTheory.Measure MO306468Proof.PSL2C := MeasureTheory.Measure.haar
  have hlat : OMA.S_mo_306468.IsLattice μ MO306468Proof.GammaP :=
    ⟨MO306468Proof.discrete_GammaP,
      MO306468Proof.F0_P, MO306468Proof.isClosed_F0_P.measurableSet,
      MO306468Proof.measure_F0_lt_top μ, MO306468Proof.gamma_covers_F0_P⟩
  exact MO306468Proof.not_deproj
    (hmain MO306468Proof.E6 MO306468Proof.PSL2C μ
      MO306468Proof.connected_PSL2C
      MO306468Proof.not_compact_PSL2C
      MO306468Proof.simple_PSL2C
      MO306468Proof.center_PSL2C
      MO306468Proof.GammaP hlat MO306468Proof.infinite_GammaP
      MO306468Proof.OddL2 MO306468Proof.not_finDim_OddL2
      MO306468Proof.U_rep MO306468Proof.σ_coc MO306468Proof.isProjRep_U)
