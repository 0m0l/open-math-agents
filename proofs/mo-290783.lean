import OMAStatements.S_mo_290783

open scoped Matrix.Norms.L2Operator
open Matrix

namespace OMA.Mo290783

private abbrev q0 (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev q1 (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℂ
private abbrev q2 (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

open scoped MatrixOrder ComplexOrder in
/-- Summing the pullbacks of the standard Hermitian form gives an invariant positive form. -/
private theorem q3 {n : ℕ} (G : Subgroup (q1 n)) [Finite G] :
    ∃ f : G →* q2 n, Function.Injective f := by
  classical
  let := Fintype.ofFinite G
  let A : G → q0 n := fun g => (g : q1 n).val
  have hA (g h : G) : A (g * h) = A g * A h := rfl
  let P : q0 n := ∑ g : G, star (A g) * A g
  have hP : P.PosDef := by
    apply Matrix.posDef_sum Finset.univ_nonempty
    intro g _
    have hg : IsUnit (A g) := (g : q1 n).isUnit
    simpa only [mul_one] using (hg.posDef_star_left_conjugate_iff (x := 1)).2 PosDef.one
  have hinv (g : G) : star (A g) * P * A g = P := by
    dsimp only [P]
    rw [Finset.mul_sum, Finset.sum_mul]
    calc
      _ = ∑ h : G, star (A (h * g)) * A (h * g) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [hA, star_mul]
        simp only [mul_assoc]
      _ = _ := Equiv.sum_comp (Equiv.mulRight g) (fun h => star (A h) * A h)
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.posSemidef.nonneg
  have hCu : IsUnit C := isUnit_of_mul_isUnit_right (show IsUnit (star C * C) by rw [← hC]; exact hP.isUnit)
  let c : q1 n := hCu.unit
  let F : G →* q1 n := ((MulAut.conj c).toMonoidHom).comp G.subtype
  have hF (g : G) : (F g).val = c.val * A g * (c⁻¹ : q1 n).val := rfl
  have hc : c.val = C := hCu.unit_spec
  have hu (g : G) : (F g).val ∈ q2 n := by
    rw [Matrix.mem_unitaryGroup_iff', hF, star_mul, star_mul]
    have hmid : star (A g) * (star c.val * c.val) * A g = star c.val * c.val := by
      rw [hc, ← hC, hinv]
    have hcancel : c.val * (c⁻¹ : q1 n).val = 1 := Units.mul_inv c
    calc
      _ = star (c⁻¹ : q1 n).val * (star (A g) * (star c.val * c.val) * A g) *
          (c⁻¹ : q1 n).val := by simp only [mul_assoc]
      _ = star (c.val * (c⁻¹ : q1 n).val) * (c.val * (c⁻¹ : q1 n).val) := by
        rw [hmid, star_mul]
        simp only [mul_assoc]
      _ = 1 := by rw [hcancel, star_one, one_mul]
  refine ⟨{ toFun := fun g => ⟨(F g).val, hu g⟩
            map_one' := Subtype.ext (congrArg Units.val (map_one F))
            map_mul' := fun g h => Subtype.ext (congrArg Units.val (map_mul F g h)) }, ?_⟩
  intro g h he
  exact Subtype.ext ((MulAut.conj c).injective (Units.ext (congrArg Subtype.val he)))

open scoped commutatorElement

private theorem q4 {n : ℕ} (a b : q2 n) :
    ‖(↑⁅a, b⁆ : q0 n) - 1‖ ≤ 2 * ‖(a : q0 n) - 1‖ * ‖(b : q0 n) - 1‖ := by
  have h : ((↑⁅a, b⁆ : q0 n) - 1) * (↑(b * a) : q0 n) =
      (a : q0 n) * (b : q0 n) - (b : q0 n) * (a : q0 n) := by
    rw [sub_mul, one_mul]
    change (↑(⁅a, b⁆ * (b * a)) : q0 n) - ↑(b * a) = ↑(a * b) - ↑(b * a)
    rw [commutatorElement_def]
    congr 1
    group
  rw [← CStarRing.norm_mul_coe_unitary _ (b * a), h]
  have hdiff : (a : q0 n) * (b : q0 n) - (b : q0 n) * (a : q0 n) =
      ((a : q0 n) - 1) * ((b : q0 n) - 1) - ((b : q0 n) - 1) * ((a : q0 n) - 1) := by
    noncomm_ring
  rw [hdiff]
  calc
    _ ≤ ‖((a : q0 n) - 1) * ((b : q0 n) - 1)‖ +
        ‖((b : q0 n) - 1) * ((a : q0 n) - 1)‖ := norm_sub_le _ _
    _ ≤ ‖(a : q0 n) - 1‖ * ‖(b : q0 n) - 1‖ +
        ‖(b : q0 n) - 1‖ * ‖(a : q0 n) - 1‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

private theorem q5 {n : ℕ} (a b : q2 n) :
    ‖(↑(a * b * a⁻¹) : q0 n) - 1‖ = ‖(b : q0 n) - 1‖ := by
  have h : ((↑(a * b * a⁻¹) : q0 n) - 1) * (a : q0 n) =
      (a : q0 n) * ((b : q0 n) - 1) := by
    rw [sub_mul, mul_sub, one_mul, mul_one]
    change (↑(a * b * a⁻¹ * a) : q0 n) - ↑a = ↑(a * b) - ↑a
    rw [inv_mul_cancel_right]
  rw [← CStarRing.norm_mul_coe_unitary _ a, h, CStarRing.norm_coe_unitary_mul]

-- adapted from `not_commutative_center_bot` in proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.lean
private theorem q6 {G : Type} [Group G] [IsSimpleGroup G]
    (hnc : ¬ ∀ x y : G, x * y = y * x) : Subgroup.center G = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with h | h
  · exact h
  · exfalso
    apply hnc
    intro x y
    have hx : x ∈ Subgroup.center G := h.symm ▸ Subgroup.mem_top x
    exact (Subgroup.mem_center_iff.mp hx y).symm

/-- An element of least positive distance from the identity centralizes every sufficiently
small element, and those elements generate a normal subgroup. -/
private theorem q7 {n : ℕ} {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ ∀ x y : G, x * y = y * x) (f : G →* q2 n) (hf : Function.Injective f)
    (g : G) (hg : g ≠ 1) : (1 / 2 : ℝ) ≤ ‖(f g : q0 n) - 1‖ := by
  classical
  let := Fintype.ofFinite G
  let d : G → ℝ := fun x => ‖(f x : q0 n) - 1‖
  change (1 / 2 : ℝ) ≤ d g
  let t := Finset.univ.filter fun x : G => x ≠ 1
  have hmem (x : G) : x ∈ t ↔ x ≠ 1 := by simp [t]
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image t d ⟨g, (hmem g).2 hg⟩
  by_contra! hsmall
  let S : Set G := {y | d y < 1 / 2}
  have hgS : g ∈ S := hsmall
  have hnormal : Subgroup.normalClosure S = ⊤ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_left ?_
    intro h
    have hg' := Subgroup.subset_normalClosure hgS
    rw [h] at hg'
    exact hg (Subgroup.mem_bot.mp hg')
  have hxpos : 0 < d x := by
    apply norm_pos_iff.mpr
    intro hz
    apply (hmem x).1 hx
    apply hf
    apply Subtype.ext
    simpa only [map_one, UnitaryGroup.one_val, sub_eq_zero] using hz
  have hcomm (y : G) (hy : y ∈ S) : ⁅x, y⁆ = 1 := by
    by_contra hne
    have hbound : d ⁅x, y⁆ ≤ 2 * d x * d y := by
      dsimp only [d]
      rw [map_commutatorElement]
      exact q4 (f x) (f y)
    have hlt : 2 * d x * d y < d x := by
      have hh : d y < 1 / 2 := hy
      nlinarith [mul_pos hxpos (sub_pos.mpr hh)]
    exact (not_lt_of_ge (hmin _ ((hmem _).2 hne))) (hbound.trans_lt hlt)
  have hxcentral : x ∈ Subgroup.centralizer (Group.conjugatesOfSet S) := by
    apply Subgroup.mem_centralizer_iff_commutator_eq_one'.2
    intro y hy
    obtain ⟨z, hz, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain ⟨a, rfl⟩ := isConj_iff.mp hc
    apply hcomm
    change d (a * z * a⁻¹) < 1 / 2
    dsimp only [d]
    rw [map_mul, map_mul, map_inv, q5]
    exact hz
  rw [← Subgroup.centralizer_closure, ← Subgroup.normalClosure, hnormal,
    Subgroup.coe_top, Subgroup.centralizer_univ, q6 hnc] at hxcentral
  exact (hmem x).1 hx (Subgroup.mem_bot.mp hxcentral)

private theorem q8 (n : ℕ) (hn : 0 < n) :
    ∃ B : ℕ, ∀ G : Subgroup (q1 n), Finite G → IsSimpleGroup G →
      (¬ ∀ x y : G, x * y = y * x) → Nat.card G ≤ B := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨T, -, hT, hcover⟩ :=
    (isCompact_closedBall (0 : q0 n) 1).finite_cover_balls (show (0 : ℝ) < 1 / 4 by norm_num)
  let : Finite T := hT
  refine ⟨Nat.card T, ?_⟩
  intro G hG hsimple hnc
  obtain ⟨f, hf⟩ := q3 G
  have hpoint (g : G) : ∃ t : T, dist (f g : q0 n) (t : q0 n) < 1 / 4 := by
    have hball : (f g : q0 n) ∈ Metric.closedBall (0 : q0 n) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, CStarRing.norm_coe_unitary (f g)]
    obtain ⟨t, ht, hgt⟩ := Set.mem_iUnion₂.mp (hcover hball)
    exact ⟨⟨t, ht⟩, hgt⟩
  choose c hc using hpoint
  apply Nat.card_le_card_of_injective c
  intro a b hab
  by_contra hne
  have hsmall : dist (f a : q0 n) (f b : q0 n) < 1 / 2 := by
    have hh := dist_triangle (f a : q0 n) (c a : q0 n) (f b : q0 n)
    rw [dist_comm (c a : q0 n) (f b : q0 n), hab] at hh
    have ha := hc a
    rw [hab] at ha
    linarith only [ha, hc b, hh]
  have hdist : ‖(f (a * b⁻¹) : q0 n) - 1‖ = dist (f a : q0 n) (f b : q0 n) := by
    rw [dist_eq_norm, ← CStarRing.norm_mul_coe_unitary _ (f b), sub_mul, one_mul]
    change ‖(↑(f (a * b⁻¹) * f b) : q0 n) - ↑(f b)‖ = _
    rw [← map_mul, inv_mul_cancel_right]
  have hlarge := q7 hnc f hf (a * b⁻¹) (fun h => hne (mul_inv_eq_one.mp h))
  rw [hdist] at hlarge
  exact (not_lt_of_ge hlarge) hsmall

private theorem q9 {K : Type} [Group K] (B : ℕ) :
    ∃ (N : ℕ) (H : Fin N → Subgroup K),
      ∀ G : Subgroup K, Finite G → Nat.card G ≤ B → ∃ i, Nonempty (G ≃* H i) := by
  classical
  let S := {P : Subgroup (Equiv.Perm (Fin B)) // ∃ H : Subgroup K, Nonempty (H ≃* P)}
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  refine ⟨N, fun i => (e.symm i).2.choose, ?_⟩
  intro G hG hcard
  let := Fintype.ofFinite G
  obtain ⟨j⟩ := Fin.nonempty_embedding_iff.mpr (show Fintype.card G ≤ B by
    rwa [← Nat.card_eq_fintype_card])
  let ι : G ↪ Fin B := (Fintype.equivFin G).toEmbedding.trans j
  let l := MulAction.toPermHom G G
  have hl : Function.Injective l := by
    intro a b hab
    simpa [l] using Equiv.congr_fun hab (1 : G)
  let f := (Equiv.Perm.viaEmbeddingHom ι).comp l
  have hf : Function.Injective f := (Equiv.Perm.viaEmbeddingHom_injective ι).comp hl
  let P : S := ⟨f.range, G, ⟨MonoidHom.ofInjective hf⟩⟩
  refine ⟨e P, ?_⟩
  change Nonempty (G ≃* (e.symm (e P)).2.choose)
  rw [e.symm_apply_apply P]
  have hequiv : G ≃* P.val := MonoidHom.ofInjective hf
  exact ⟨hequiv.trans P.2.choose_spec.some.symm⟩

end OMA.Mo290783

theorem OMA.solution : type_of% @OMA.S_mo_290783.main := by
  intro n hn
  obtain ⟨B, hB⟩ := OMA.Mo290783.q8 n hn
  obtain ⟨N, H, hH⟩ := OMA.Mo290783.q9 (K := Matrix.GeneralLinearGroup (Fin n) ℂ) B
  exact ⟨N, H, fun G hf hs hnc => hH G hf (hB G hf hs hnc)⟩
