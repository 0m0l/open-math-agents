/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @MBMMurad (upstream commit 23f4ab6fa5ed122218890192bb6080c12653be90).
Proof from @shubhamphal (PR #185796, commit c79dc471b55f4ce97effc97e8253068755e94d8f).
Source: https://github.com/shubhamphal/open-math-agents/blob/c79dc471b55f4ce97effc97e8253068755e94d8f/proofs/mo-207226.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_207226

/-!
# Disproof of `mo-207226` (MathOverflow #207226: Primitive elements in a free group)

For every `K : ℕ`, we construct a subgroup `H ≤ FreeGroup ℕ` and an element `a ∈ FreeGroup ℕ`
such that `⟨H ∪ {a}⟩ = ⊤`, yet for every free basis `B : FreeGroupBasis ℕ (FreeGroup ℕ)` and
every `B₀ : Finset ℕ` with `B₀.card ≤ K`, even `⟨H ∪ normalClosure (B '' B₀)⟩ ≠ ⊤`.
-/

namespace Mathoverflow207226

/-! ## Section 1: The alternating group `A₅`, point stabilizer, and Hall's lemma -/

private abbrev A5 : Type := alternatingGroup (Fin 5)

private lemma card_A5 : Fintype.card A5 = 60 := by
  have h : 2 * Fintype.card A5 = Fintype.card (Equiv.Perm (Fin 5)) :=
    two_mul_card_alternatingGroup (α := Fin 5)
  have hp : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    rfl
  omega

private lemma natCard_fin5 : 4 < Nat.card (Fin 5) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

private lemma center_A5_eq_bot : Subgroup.center A5 = ⊥ :=
  alternatingGroup.center_eq_bot natCard_fin5.le

private lemma nontrivial_A5 : Nontrivial A5 := by
  refine Fintype.one_lt_card_iff_nontrivial.mp ?_
  rw [card_A5]
  omega

private lemma natCard_proper_subgroup_A5_le (Q : Subgroup A5) (hQ : Q ≠ ⊤) :
    Nat.card Q ≤ 30 := by
  have hA5 : Nat.card A5 = 60 := by
    rw [Nat.card_eq_fintype_card, card_A5]
  have hdvd : Nat.card Q ∣ Nat.card A5 := Subgroup.card_subgroup_dvd_card Q
  have hlt : Nat.card Q < Nat.card A5 := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) ?_
    intro heq
    exact hQ (Subgroup.eq_top_of_card_eq Q heq)
  rw [hA5] at hdvd hlt
  rcases hdvd with ⟨m, hm⟩
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | m
    · omega
    · omega
    · omega
  have h2 : Nat.card Q * 2 ≤ Nat.card Q * m := Nat.mul_le_mul_left _ hm2
  omega

/-- The point stabilizer of `4 : Fin 5` inside `A₅` (isomorphic to `A₄`). -/
private def stabFour : Subgroup A5 where
  carrier := {g | (g : Equiv.Perm (Fin 5)) 4 = 4}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change (x : Equiv.Perm (Fin 5)) ((y : Equiv.Perm (Fin 5)) 4) = 4
    rw [hy, hx]
  inv_mem' {x} hx := by
    have h : (x⁻¹ : Equiv.Perm (Fin 5)) ((x : Equiv.Perm (Fin 5)) 4) = 4 :=
      (x : Equiv.Perm (Fin 5)).symm_apply_apply 4
    rwa [hx] at h

/-- Construct a `3`-cycle `(a b c) = swap a b * swap b c` as an element of `A₅`. -/
private def threeCycleA5 (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c) : A5 :=
  ⟨Equiv.swap a b * Equiv.swap b c, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hab,
      Equiv.Perm.sign_swap hbc]
    rfl⟩

/-- The `5`-cycle `(0 1 2 3 4)` in `A₅`, sending `4 ↦ 0` and `0 ↦ 1 ↦ 2 ↦ 3 ↦ 4`. -/
private def sigmaA5 : A5 :=
  threeCycleA5 0 1 2 (by omega) (by omega) * threeCycleA5 2 3 4 (by omega) (by omega)

private lemma sigmaA5_apply_four : (sigmaA5 : Equiv.Perm (Fin 5)) 4 = 0 := by
  change ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 *
    (Equiv.swap 2 3 * Equiv.swap 3 4) : Equiv.Perm (Fin 5))) 4 = 0
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  have h1 : Equiv.swap (3 : Fin 5) 4 4 = 3 := Equiv.swap_apply_right 3 4
  have h2 : Equiv.swap (2 : Fin 5) 3 3 = 2 := Equiv.swap_apply_right 2 3
  have h3 : Equiv.swap (1 : Fin 5) 2 2 = 1 := Equiv.swap_apply_right 1 2
  have h4 : Equiv.swap (0 : Fin 5) 1 1 = 0 := Equiv.swap_apply_right 0 1
  rw [h1, h2, h3, h4]

private lemma sigmaA5_notMem_stabFour : sigmaA5 ∉ stabFour := by
  intro h
  change (sigmaA5 : Equiv.Perm (Fin 5)) 4 = 4 at h
  rw [sigmaA5_apply_four] at h
  exact absurd (congrArg Fin.val h) (by omega)

private lemma mem_conj_stabFour_of_fix_zero {g : A5}
    (hg : (g : Equiv.Perm (Fin 5)) 0 = 0) :
    g ∈ Subgroup.closure
      ((stabFour : Set A5) ∪ (fun u : A5 => sigmaA5 * u * sigmaA5⁻¹) '' (stabFour : Set A5)) := by
  have hu : sigmaA5⁻¹ * g * sigmaA5 ∈ stabFour := by
    change (sigmaA5⁻¹ : Equiv.Perm (Fin 5))
      ((g : Equiv.Perm (Fin 5)) ((sigmaA5 : Equiv.Perm (Fin 5)) 4)) = 4
    rw [sigmaA5_apply_four, hg, ← sigmaA5_apply_four]
    exact (sigmaA5 : Equiv.Perm (Fin 5)).symm_apply_apply 4
  have hmem : sigmaA5 * (sigmaA5⁻¹ * g * sigmaA5) * sigmaA5⁻¹ ∈
      Subgroup.closure ((stabFour : Set A5) ∪
        (fun u : A5 => sigmaA5 * u * sigmaA5⁻¹) '' (stabFour : Set A5)) :=
    Subgroup.subset_closure (Or.inr ⟨sigmaA5⁻¹ * g * sigmaA5, hu, rfl⟩)
  simpa [mul_assoc] using hmem

/-- `stabFour` together with its conjugate `sigmaA5 * stabFour * sigmaA5⁻¹` generates `A₅`. -/
private lemma closure_stabFour_union_conj_eq_top :
    Subgroup.closure
      ((stabFour : Set A5) ∪ (fun u : A5 => sigmaA5 * u * sigmaA5⁻¹) '' (stabFour : Set A5)) =
      ⊤ := by
  set C := Subgroup.closure
    ((stabFour : Set A5) ∪ (fun u : A5 => sigmaA5 * u * sigmaA5⁻¹) '' (stabFour : Set A5))
  rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
  intro g hg
  change Equiv.Perm.IsThreeCycle (g : Equiv.Perm (Fin 5)) at hg
  by_cases h4 : (g : Equiv.Perm (Fin 5)) 4 = 4
  · exact Subgroup.subset_closure (Or.inl h4)
  by_cases h0 : (g : Equiv.Perm (Fin 5)) 0 = 0
  · exact mem_conj_stabFour_of_fix_zero h0
  -- Otherwise `g` is a `3`-cycle whose support is `{0, 4, x}` for a third point `x ∈ {1, 2, 3}`.
  have h4s : (4 : Fin 5) ∈ (g : Equiv.Perm (Fin 5)).support :=
    Equiv.Perm.mem_support.mpr h4
  have h0s : (0 : Fin 5) ∈ (g : Equiv.Perm (Fin 5)).support :=
    Equiv.Perm.mem_support.mpr h0
  have hcard : (g : Equiv.Perm (Fin 5)).support.card = 3 := hg.card_support
  have hsub : ({0, 4} : Finset (Fin 5)) ⊂ (g : Equiv.Perm (Fin 5)).support := by
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h0s
      · exact h4s
    · have hlt : ({0, 4} : Finset (Fin 5)).card < (g : Equiv.Perm (Fin 5)).support.card := by
        rw [hcard, Finset.card_pair (by omega)]
        omega
      obtain ⟨x, hx1, hx2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨x, hx1, hx2⟩
  obtain ⟨x, hxs, hx04⟩ := Finset.exists_of_ssubset hsub
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx04
  have hx0 : x ≠ 0 := fun h => hx04 (Or.inl h)
  have hx4 : x ≠ 4 := fun h => hx04 (Or.inr h)
  have hsupp_eq : (g : Equiv.Perm (Fin 5)).support = {0, 4, x} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact h0s
      · exact h4s
      · exact hxs
    · rw [hcard, Finset.card_insert_of_notMem, Finset.card_pair hx4.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact absurd (congrArg Fin.val h) (by omega)
      · exact hx0 h.symm
  -- Pick `y ∈ {1, 2, 3}` distinct from `x`, and express `(0 x 4)` as a conjugate of `(4 x y)`
  -- (which fixes `0`) by `(0 y x)` (which fixes `4`).
  obtain ⟨y, hy0, hy4, hyx⟩ : ∃ y : Fin 5, y ≠ 0 ∧ y ≠ 4 ∧ y ≠ x := by
    by_cases h1 : x = 1
    · exact ⟨2, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, fun h => h1 h.symm⟩
  let u : A5 := threeCycleA5 0 y x hy0.symm hyx
  let v : A5 := threeCycleA5 4 x y hx4.symm hyx.symm
  have huC : u ∈ C := by
    refine Subgroup.subset_closure (Or.inl ?_)
    change (Equiv.swap (0 : Fin 5) y * Equiv.swap y x) 4 = 4
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hy4) (Ne.symm hx4),
      Equiv.swap_apply_of_ne_of_ne (by omega) (Ne.symm hy4)]
  have hvC : v ∈ C := by
    refine mem_conj_stabFour_of_fix_zero ?_
    change (Equiv.swap (4 : Fin 5) x * Equiv.swap x y) 0 = 0
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hx0) (Ne.symm hy0),
      Equiv.swap_apply_of_ne_of_ne (by omega) (Ne.symm hx0)]
  let w : A5 := u * v * u⁻¹
  have hwC : w ∈ C := C.mul_mem (C.mul_mem huC hvC) (C.inv_mem huC)
  -- Compute the action of `w = u * v * u⁻¹` on `0, 4, x` and outside `{0, 4, x}`:
  -- `u` maps `0 ↦ y ↦ x ↦ 0` and fixes `4`; `v` maps `4 ↦ x ↦ y ↦ 4` and fixes `0`.
  have hu_app : (u : Equiv.Perm (Fin 5)) 0 = y ∧ (u : Equiv.Perm (Fin 5)) y = x ∧
      (u : Equiv.Perm (Fin 5)) x = 0 ∧ (u : Equiv.Perm (Fin 5)) 4 = 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Equiv.swap 0 y (Equiv.swap y x 0) = y
      rw [Equiv.swap_apply_of_ne_of_ne hy0.symm hx0.symm, Equiv.swap_apply_left]
    · change Equiv.swap 0 y (Equiv.swap y x y) = x
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx0 hyx.symm]
    · change Equiv.swap 0 y (Equiv.swap y x x) = 0
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    · change Equiv.swap 0 y (Equiv.swap y x 4) = 4
      rw [Equiv.swap_apply_of_ne_of_ne hy4.symm hx4.symm,
        Equiv.swap_apply_of_ne_of_ne (by omega) hy4.symm]
  have hv_app : (v : Equiv.Perm (Fin 5)) 4 = x ∧ (v : Equiv.Perm (Fin 5)) x = y ∧
      (v : Equiv.Perm (Fin 5)) y = 4 ∧ (v : Equiv.Perm (Fin 5)) 0 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Equiv.swap 4 x (Equiv.swap x y 4) = x
      rw [Equiv.swap_apply_of_ne_of_ne hx4.symm hy4.symm, Equiv.swap_apply_left]
    · change Equiv.swap 4 x (Equiv.swap x y x) = y
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy4 hyx]
    · change Equiv.swap 4 x (Equiv.swap x y y) = 4
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    · change Equiv.swap 4 x (Equiv.swap x y 0) = 0
      rw [Equiv.swap_apply_of_ne_of_ne hx0.symm hy0.symm,
        Equiv.swap_apply_of_ne_of_ne (by omega) hx0.symm]
  have hw_app : ∀ t : Fin 5, (w : Equiv.Perm (Fin 5)) t =
      (u : Equiv.Perm (Fin 5)) ((v : Equiv.Perm (Fin 5)) ((u⁻¹ : Equiv.Perm (Fin 5)) t)) :=
    fun _ => rfl
  have hw4 : (w : Equiv.Perm (Fin 5)) 4 = 0 := by
    have hu4i : (u⁻¹ : Equiv.Perm (Fin 5)) 4 = 4 := by
      have := (u : Equiv.Perm (Fin 5)).symm_apply_apply 4
      rwa [hu_app.2.2.2] at this
    rw [hw_app, hu4i, hv_app.1, hu_app.2.2.1]
  have hw0 : (w : Equiv.Perm (Fin 5)) 0 = x := by
    have hu0i : (u⁻¹ : Equiv.Perm (Fin 5)) 0 = x := by
      have := (u : Equiv.Perm (Fin 5)).symm_apply_apply x
      rwa [hu_app.2.2.1] at this
    rw [hw_app, hu0i, hv_app.2.1, hu_app.2.1]
  have hwx : (w : Equiv.Perm (Fin 5)) x = 4 := by
    have huxi : (u⁻¹ : Equiv.Perm (Fin 5)) x = y := by
      have := (u : Equiv.Perm (Fin 5)).symm_apply_apply y
      rwa [hu_app.2.1] at this
    rw [hw_app, huxi, hv_app.2.2.1, hu_app.2.2.2]
  have hwz : ∀ z : Fin 5, z ≠ 0 → z ≠ 4 → z ≠ x → (w : Equiv.Perm (Fin 5)) z = z := by
    intro z hz0 hz4 hzx
    by_cases hzy : z = y
    · have huyi : (u⁻¹ : Equiv.Perm (Fin 5)) y = 0 := by
        have := (u : Equiv.Perm (Fin 5)).symm_apply_apply 0
        rwa [hu_app.1] at this
      rw [hzy, hw_app, huyi, hv_app.2.2.2, hu_app.1]
    · have huz : (u : Equiv.Perm (Fin 5)) z = z := by
        change Equiv.swap 0 y (Equiv.swap y x z) = z
        rw [Equiv.swap_apply_of_ne_of_ne hzy hzx, Equiv.swap_apply_of_ne_of_ne hz0 hzy]
      have huzi : (u⁻¹ : Equiv.Perm (Fin 5)) z = z := by
        have := (u : Equiv.Perm (Fin 5)).symm_apply_apply z
        rwa [huz] at this
      have hvz : (v : Equiv.Perm (Fin 5)) z = z := by
        change Equiv.swap 4 x (Equiv.swap x y z) = z
        rw [Equiv.swap_apply_of_ne_of_ne hzx hzy, Equiv.swap_apply_of_ne_of_ne hz4 hzx]
      rw [hw_app, huzi, hvz, huz]
  -- Now `g` is one of the two `3`-cycles on `{0, 4, x}`, namely `w` or `w⁻¹`.
  have hg4_mem : (g : Equiv.Perm (Fin 5)) 4 ∈ ({0, 4, x} : Finset (Fin 5)) := by
    rw [← hsupp_eq]
    exact (Equiv.Perm.apply_mem_support).mpr h4s
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg4_mem
  rcases hg4_mem with hg40 | hg44 | hg4x
  · -- Case `g 4 = 0`: then `g 0 = x` and `g x = 4`, so `g = w`.
    have hg0_mem : (g : Equiv.Perm (Fin 5)) 0 ∈ ({0, 4, x} : Finset (Fin 5)) := by
      rw [← hsupp_eq]; exact (Equiv.Perm.apply_mem_support).mpr h0s
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg0_mem
    have hg0x : (g : Equiv.Perm (Fin 5)) 0 = x := by
      rcases hg0_mem with h | h | h
      · exact absurd h h0
      · exfalso
        have hgx_mem : (g : Equiv.Perm (Fin 5)) x ∈ ({0, 4, x} : Finset (Fin 5)) := by
          rw [← hsupp_eq]; exact (Equiv.Perm.apply_mem_support).mpr hxs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hgx_mem
        rcases hgx_mem with hx' | hx' | hx'
        · exact absurd ((g : Equiv.Perm (Fin 5)).injective (hx'.trans hg40.symm)) hx4
        · exact absurd ((g : Equiv.Perm (Fin 5)).injective (hx'.trans h.symm)) hx0
        · exact absurd hx' (Equiv.Perm.mem_support.mp hxs)
      · exact h
    have hgx4 : (g : Equiv.Perm (Fin 5)) x = 4 := by
      have hgx_mem : (g : Equiv.Perm (Fin 5)) x ∈ ({0, 4, x} : Finset (Fin 5)) := by
        rw [← hsupp_eq]; exact (Equiv.Perm.apply_mem_support).mpr hxs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgx_mem
      rcases hgx_mem with h | h | h
      · exact absurd ((g : Equiv.Perm (Fin 5)).injective (h.trans hg40.symm)) hx4
      · exact h
      · exact absurd ((g : Equiv.Perm (Fin 5)).injective (h.trans hg0x.symm)) hx0
    have hgw : g = w := by
      apply Subtype.ext; ext z
      by_cases hz0 : z = 0
      · subst hz0; rw [hg0x, hw0]
      by_cases hz4 : z = 4
      · subst hz4; rw [hg40, hw4]
      by_cases hzx : z = x
      · subst hzx; rw [hgx4, hwx]
      have hz_not : z ∉ (g : Equiv.Perm (Fin 5)).support := by
        rw [hsupp_eq]; simp [hz0, hz4, hzx]
      rw [Equiv.Perm.notMem_support.mp hz_not, hwz z hz0 hz4 hzx]
    rwa [hgw]
  · exact absurd hg44 h4
  · -- Case `g 4 = x`: then `g x = 0` and `g 0 = 4`, so `g = w⁻¹`.
    have hg0_mem : (g : Equiv.Perm (Fin 5)) 0 ∈ ({0, 4, x} : Finset (Fin 5)) := by
      rw [← hsupp_eq]; exact (Equiv.Perm.apply_mem_support).mpr h0s
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg0_mem
    have hg04 : (g : Equiv.Perm (Fin 5)) 0 = 4 := by
      rcases hg0_mem with h | h | h
      · exact absurd h h0
      · exact h
      · exact absurd ((g : Equiv.Perm (Fin 5)).injective (h.trans hg4x.symm)) (by omega)
    have hgx0 : (g : Equiv.Perm (Fin 5)) x = 0 := by
      have hgx_mem : (g : Equiv.Perm (Fin 5)) x ∈ ({0, 4, x} : Finset (Fin 5)) := by
        rw [← hsupp_eq]; exact (Equiv.Perm.apply_mem_support).mpr hxs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgx_mem
      rcases hgx_mem with h | h | h
      · exact h
      · exact absurd ((g : Equiv.Perm (Fin 5)).injective (h.trans hg04.symm)) hx0
      · exact absurd ((g : Equiv.Perm (Fin 5)).injective (h.trans hg4x.symm)) hx4
    have hgw : g = w⁻¹ := eq_inv_of_mul_eq_one_right (by
      apply Subtype.ext; apply Equiv.ext; intro z
      change (w : Equiv.Perm (Fin 5)) ((g : Equiv.Perm (Fin 5)) z) = z
      by_cases hz0 : z = 0
      · subst hz0; rw [hg04, hw4]
      by_cases hz4 : z = 4
      · subst hz4; rw [hg4x, hwx]
      by_cases hzx : z = x
      · subst hzx; rw [hgx0, hw0]
      have hz_not : z ∉ (g : Equiv.Perm (Fin 5)).support := by
        rw [hsupp_eq]; simp [hz0, hz4, hzx]
      rw [Equiv.Perm.notMem_support.mp hz_not, hwz z hz0 hz4 hzx])
    rw [hgw]
    exact C.inv_mem hwC

private def piSingleHom {ι G : Type*} [DecidableEq ι] [Group G] (i : ι) : G →* (ι → G) where
  toFun g := Pi.mulSingle i g
  map_one' := Pi.mulSingle_one i
  map_mul' x y := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- Every finite product `ι → G` is generated by its coordinate subgroups `Pi.mulSingle i`. -/
private lemma pi_eq_of_comp_mulSingle_eq {ι G H : Type*} [DecidableEq ι]
    [Group G] [Group H] (s : Finset ι) (f₁ f₂ : (ι → G) →* H)
    (h : ∀ (i : ι) (g : G), f₁ (Pi.mulSingle i g) = f₂ (Pi.mulSingle i g))
    (u : ι → G) (hu : ∀ i, u i ≠ 1 → i ∈ s) :
    f₁ u = f₂ u := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    have hv1 : u = 1 := funext fun i => by
      by_contra hne
      exact Finset.notMem_empty i (hu i hne)
    rw [hv1, map_one, map_one]
  | @insert a s has ih =>
    let v' : ι → G := Function.update u a 1
    have hv_eq : u = Pi.mulSingle a (u a) * v' := by
      ext i
      by_cases hia : i = a
      · subst hia; simp [v']
      · simp [v', hia]
    have hv' : ∀ i, v' i ≠ 1 → i ∈ s := by
      intro i hi
      by_cases hia : i = a
      · subst hia; simp [v'] at hi
      · simp only [v', Function.update_of_ne hia] at hi
        rcases Finset.mem_insert.mp (hu i hi) with rfl | his
        · exact absurd rfl hia
        · exact his
    rw [hv_eq, map_mul, map_mul, h a (u a), ih v' hv']

/-- **P. Hall's direct-power lemma** for `A₅`: any finite family of pairwise
`Aut(A₅)`-inequivalent epimorphisms `Q →* A₅` has surjective product `Q →* (ι → A₅)`. -/
private lemma hall_product_surjective {Q ι : Type} [Group Q] [Finite ι]
    (φ : ι → (Q →* A5))
    (hsurj : ∀ i : ι, Function.Surjective (φ i))
    (hineq : ∀ i j : ι, i ≠ j → ∀ α : A5 ≃* A5, φ j ≠ α.toMonoidHom.comp (φ i)) :
    Function.Surjective (MonoidHom.pi φ) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ (n : ℕ) {κ : Type} [Fintype κ] (ψ : κ → (Q →* A5)),
      Fintype.card κ = n →
      (∀ i, Function.Surjective (ψ i)) →
      (∀ i j, i ≠ j → ∀ α : A5 ≃* A5, ψ j ≠ α.toMonoidHom.comp (ψ i)) →
      Function.Surjective (MonoidHom.pi ψ) from
    this (Fintype.card ι) φ rfl hsurj hineq
  intro n
  induction n with
  | zero =>
    intro κ _ ψ hcard _ _ u
    have hempty : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨1, ?_⟩
    ext i
    exact hempty.elim i
  | succ n ih =>
    intro κ _ ψ hcard hψ hiψ u
    have hpos : 0 < Fintype.card κ := by omega
    obtain ⟨istar⟩ := Fintype.card_pos_iff.mp hpos
    let κ' := {i : κ // i ≠ istar}
    have hcard' : Fintype.card κ' = n := by
      have hc := Fintype.card_subtype_compl (fun i : κ => i = istar)
      simp only [Fintype.card_subtype_eq] at hc
      change Fintype.card κ' = Fintype.card κ - 1 at hc
      omega
    let ψ' : κ' → (Q →* A5) := fun j => ψ j.val
    have hsurj' : Function.Surjective (MonoidHom.pi ψ') :=
      ih ψ' hcard' (fun j => hψ j.val)
        (fun j₁ j₂ hne => hiψ j₁.val j₂.val (fun h => hne (Subtype.ext h)))
    let prod0 : Q →* (κ' → A5) := MonoidHom.pi ψ'
    let ψ₀ : Q →* A5 := ψ istar
    -- Consider the normal subgroup `N₂ = {g ∈ A₅ | ∃ q, prod0 q = 1 ∧ ψ₀ q = g}` of `A₅`.
    let N₂ : Subgroup A5 :=
      { carrier := {g | ∃ q : Q, prod0 q = 1 ∧ ψ₀ q = g}
        one_mem' := ⟨1, map_one prod0, map_one ψ₀⟩
        mul_mem' := by
          rintro _ _ ⟨q₁, h₁, rfl⟩ ⟨q₂, h₂, rfl⟩
          exact ⟨q₁ * q₂, by rw [map_mul, h₁, h₂, one_mul], map_mul ψ₀ q₁ q₂⟩
        inv_mem' := by
          rintro _ ⟨q, h₁, rfl⟩
          exact ⟨q⁻¹, by rw [map_inv, h₁, inv_one], map_inv ψ₀ q⟩ }
    have hN₂_norm : N₂.Normal := by
      refine ⟨fun g hg y => ?_⟩
      rcases hg with ⟨q, hq1, rfl⟩
      obtain ⟨p, rfl⟩ := hψ istar y
      refine ⟨p * q * p⁻¹, ?_, ?_⟩
      · rw [map_mul, map_mul, map_inv, hq1, mul_one, mul_inv_cancel]
      · simp [ψ₀]
    have hsimple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup natCard_fin5
    rcases hsimple.eq_bot_or_eq_top_of_normal N₂ hN₂_norm with hbot | htop
    · -- If `N₂ = ⊥`, `ψ₀` factors through `prod0` via an epimorphism `β : (κ' → A₅) →* A₅`,
      -- which must be an automorphism composed with a single coordinate projection.
      exfalso
      have hex : ∀ v : κ' → A5, ∃ g : A5, ∃ q : Q, prod0 q = v ∧ ψ₀ q = g := by
        intro v
        obtain ⟨q, hq⟩ := hsurj' v
        exact ⟨ψ₀ q, q, hq, rfl⟩
      have huniq : ∀ (v : κ' → A5) {g₁ g₂ : A5} {q₁ q₂ : Q},
          prod0 q₁ = v → ψ₀ q₁ = g₁ → prod0 q₂ = v → ψ₀ q₂ = g₂ → g₁ = g₂ := by
        intro v g₁ g₂ q₁ q₂ h11 h12 h21 h22
        have hmem : g₁ * g₂⁻¹ ∈ N₂ :=
          ⟨q₁ * q₂⁻¹, by rw [map_mul, map_inv, h11, h21, mul_inv_cancel],
            by rw [map_mul, map_inv, h12, h22]⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        exact mul_inv_eq_one.mp hmem
      let βFun : (κ' → A5) → A5 := fun v => Classical.choose (hex v)
      have hβ_spec : ∀ q : Q, βFun (prod0 q) = ψ₀ q := by
        intro q
        obtain ⟨q', hq'1, hq'2⟩ := Classical.choose_spec (hex (prod0 q))
        exact huniq (prod0 q) hq'1 hq'2 rfl rfl
      let β : (κ' → A5) →* A5 :=
        { toFun := βFun
          map_one' := by simpa [map_one] using hβ_spec 1
          map_mul' := fun v₁ v₂ => by
            obtain ⟨q₁, rfl⟩ := hsurj' v₁
            obtain ⟨q₂, rfl⟩ := hsurj' v₂
            rw [← map_mul, hβ_spec, map_mul, hβ_spec, hβ_spec] }
      have hβ_surj : Function.Surjective β := by
        intro y
        obtain ⟨q, hq⟩ := hψ istar y
        exact ⟨prod0 q, (hβ_spec q).trans hq⟩
      have hcoord : ∀ j : κ',
          (β.comp (piSingleHom (G := A5) j)).range = ⊥ ∨
          (β.comp (piSingleHom (G := A5) j)).range = ⊤ := by
        intro j
        set R := (β.comp (piSingleHom (G := A5) j)).range
        apply hsimple.eq_bot_or_eq_top_of_normal R
        refine ⟨fun z hz y => ?_⟩
        rcases hz with ⟨g, rfl⟩
        obtain ⟨v, rfl⟩ := hβ_surj y
        refine ⟨v j * g * (v j)⁻¹, ?_⟩
        change β (Pi.mulSingle j (v j * g * (v j)⁻¹)) = β v * β (Pi.mulSingle j g) * (β v)⁻¹
        have hconj_single : Pi.mulSingle j (v j * g * (v j)⁻¹) =
            v * Pi.mulSingle j g * v⁻¹ := by
          ext k
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj]
        rw [hconj_single, map_mul, map_mul, map_inv]
      have hex_top : ∃ j : κ',
          (β.comp (piSingleHom (G := A5) j)).range = ⊤ := by
        by_contra hall
        have hβ1 : β = 1 := by
          apply DFunLike.ext; intro v
          refine pi_eq_of_comp_mulSingle_eq Finset.univ β 1 (fun j g => ?_) v
            (fun i _ => Finset.mem_univ i)
          rcases hcoord j with hb | ht
          · have hm : β (Pi.mulSingle j g) ∈
                (β.comp (piSingleHom (G := A5) j)).range := ⟨g, rfl⟩
            rw [hb, Subgroup.mem_bot] at hm
            exact hm
          · exact absurd ⟨j, ht⟩ hall
        obtain ⟨x, y, hxy⟩ := @exists_pair_ne A5 nontrivial_A5
        obtain ⟨vx, rfl⟩ := hβ_surj x
        obtain ⟨vy, rfl⟩ := hβ_surj y
        rw [hβ1] at hxy
        exact hxy rfl
      obtain ⟨j₀, hj₀⟩ := hex_top
      let αHom : A5 →* A5 := β.comp (piSingleHom (G := A5) j₀)
      have hα_surj : Function.Surjective αHom := MonoidHom.range_eq_top.mp hj₀
      have hα_bij : Function.Bijective αHom :=
        ⟨Finite.injective_iff_surjective.mpr hα_surj, hα_surj⟩
      let α : A5 ≃* A5 := MulEquiv.ofBijective αHom hα_bij
      have hother : ∀ (j : κ'), j ≠ j₀ → ∀ g : A5, β (Pi.mulSingle j g) = 1 := by
        intro j hne g
        have hcent : β (Pi.mulSingle j g) ∈ Subgroup.center A5 := by
          rw [Subgroup.mem_center_iff]
          intro y
          obtain ⟨g', rfl⟩ := hα_surj y
          have hcomm : Pi.mulSingle (M := fun _ : κ' => A5) j₀ g' * Pi.mulSingle j g =
              Pi.mulSingle j g * Pi.mulSingle j₀ g' := by
            ext k
            by_cases hk0 : k = j₀
            · subst hk0; simp [hne.symm]
            · by_cases hkj : k = j
              · subst hkj; simp [hne]
              · simp [hk0, hkj]
          change β (Pi.mulSingle j₀ g') * β (Pi.mulSingle j g) =
            β (Pi.mulSingle j g) * β (Pi.mulSingle j₀ g')
          rw [← map_mul, hcomm, map_mul]
        rwa [center_A5_eq_bot, Subgroup.mem_bot] at hcent
      have hβ_eq : β = α.toMonoidHom.comp (Pi.evalMonoidHom (fun _ : κ' => A5) j₀) := by
        apply DFunLike.ext; intro v
        refine pi_eq_of_comp_mulSingle_eq Finset.univ _ _ (fun j g => ?_) v
          (fun i _ => Finset.mem_univ i)
        by_cases hjj : j = j₀
        · subst hjj; simp [α, αHom, piSingleHom]
        · simp [hjj, hother j hjj g]
      have hrel : ψ istar = α.toMonoidHom.comp (ψ j₀.val) := by
        apply DFunLike.ext; intro q
        have h1 : β (prod0 q) = ψ istar q := hβ_spec q
        rw [hβ_eq] at h1
        exact h1.symm
      exact hiψ j₀.val istar j₀.property α hrel
    · -- If `N₂ = ⊤`, combine a preimage for `κ'` with a kernel adjustment at `istar`.
      obtain ⟨q₁, hq₁⟩ := hsurj' (fun j : κ' => u j.val)
      have hmem : u istar * (ψ₀ q₁)⁻¹ ∈ N₂ := by rw [htop]; trivial
      obtain ⟨q₂, hq₂1, hq₂2⟩ := hmem
      refine ⟨q₂ * q₁, funext fun i => ?_⟩
      simp only [MonoidHom.pi_apply, map_mul]
      by_cases hi : i = istar
      · subst hi
        change ψ₀ q₂ * ψ₀ q₁ = u i
        rw [hq₂2, inv_mul_cancel_right]
      · have h2 : ψ i q₂ = 1 := congrFun hq₂1 ⟨i, hi⟩
        have h1 : ψ i q₁ = u i := congrFun hq₁ ⟨i, hi⟩
        rw [h2, one_mul, h1]

/-- In any finite power `ι → A₅`, the product subgroup `ι → stabFour` together with the
diagonal element `fun _ => sigmaA5` generates the entire group `ι → A₅`. -/
private lemma closure_pi_stabFour_union_diag_eq_top {ι : Type} [Finite ι] :
    Subgroup.closure
      ({u : ι → A5 | ∀ i, u i ∈ stabFour} ∪ {fun _ : ι => sigmaA5}) = ⊤ := by
  classical
  cases nonempty_fintype ι
  set C := Subgroup.closure ({u : ι → A5 | ∀ i, u i ∈ stabFour} ∪ {fun _ : ι => sigmaA5})
  let diag : ι → A5 := fun _ => sigmaA5
  have hdiag : diag ∈ C := Subgroup.subset_closure (Or.inr rfl)
  have hsingle : ∀ (i : ι) (g : A5), Pi.mulSingle i g ∈ C := by
    intro i g
    let S : Subgroup A5 := C.comap (piSingleHom (ι := ι) (G := A5) i)
    suffices S = ⊤ by
      have hgS : g ∈ S := by rw [this]; trivial
      exact hgS
    rw [eq_top_iff, ← closure_stabFour_union_conj_eq_top, Subgroup.closure_le]
    rintro x (hx | ⟨u, hu, rfl⟩)
    · change Pi.mulSingle i x ∈ C
      refine Subgroup.subset_closure (Or.inl fun j => ?_)
      by_cases hji : j = i
      · subst hji; simpa using hx
      · simp [hji, stabFour.one_mem]
    · change Pi.mulSingle i (sigmaA5 * u * sigmaA5⁻¹) ∈ C
      have huC : Pi.mulSingle (M := fun _ : ι => A5) i u ∈ C := by
        refine Subgroup.subset_closure (Or.inl fun j => ?_)
        by_cases hji : j = i
        · subst hji; simpa using hu
        · simp [hji, stabFour.one_mem]
      have hconj : diag * Pi.mulSingle i u * diag⁻¹ ∈ C :=
        C.mul_mem (C.mul_mem hdiag huC) (C.inv_mem hdiag)
      have heq : diag * Pi.mulSingle i u * diag⁻¹ = Pi.mulSingle i (sigmaA5 * u * sigmaA5⁻¹) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [diag]
        · simp [diag, hji]
      rwa [heq] at hconj
  rw [eq_top_iff]
  intro u _
  suffices ∀ (s : Finset ι) (v : ι → A5), (∀ i, v i ≠ 1 → i ∈ s) → v ∈ C from
    this Finset.univ u (fun i _ => Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v hv
    have hv1 : v = 1 := funext fun i => by
      by_contra hne
      exact Finset.notMem_empty i (hv i hne)
    rw [hv1]
    exact C.one_mem
  | @insert a s has ih =>
    intro v hv
    let v' : ι → A5 := Function.update v a 1
    have hv_eq : v = Pi.mulSingle a (v a) * v' := by
      ext i
      by_cases hia : i = a
      · subst hia; simp [v']
      · simp [v', hia]
    have hv' : ∀ i, v' i ≠ 1 → i ∈ s := by
      intro i hi
      by_cases hia : i = a
      · subst hia; simp [v'] at hi
      · simp only [v', Function.update_of_ne hia] at hi
        rcases Finset.mem_insert.mp (hv i hi) with rfl | his
        · exact absurd rfl hia
        · exact his
    rw [hv_eq]
    exact C.mul_mem (hsingle a (v a)) (ih v' hv')

/-! ## Section 2: Explicit Schreier spanning-tree basis preserving root self-loops -/

section Schreier

private abbrev FNat : Type := FreeGroup ℕ

/-- Semidirect product `(A → X) ⋊ F` used for the Schreier `1`-cocycle universal property. -/
private structure CocycleProd (A X : Type) where
  coc : A → X
  grp : FNat

private lemma mk_cons_eq (hd : ℕ × Bool) (tl : List (ℕ × Bool)) :
    FreeGroup.mk (hd :: tl) =
      (bif hd.2 then FreeGroup.of hd.1 else (FreeGroup.of hd.1)⁻¹) * FreeGroup.mk tl := by
  have hmul : FreeGroup.mk ([hd] ++ tl) = FreeGroup.mk [hd] * FreeGroup.mk tl := rfl
  cases h : hd.2
  · have h1 : FreeGroup.mk [hd] = (FreeGroup.of hd.1)⁻¹ := by
      cases hd with
      | mk n b =>
        simp only at h ⊢
        subst h
        rfl
    simpa [h, h1] using hmul
  · have h1 : FreeGroup.mk [hd] = FreeGroup.of hd.1 := by
      cases hd with
      | mk n b =>
        simp only at h ⊢
        subst h
        rfl
    simpa [h, h1] using hmul

private instance cocycleProdGroup (A X : Type) [MulAction FNat A] [Group X] :
    Group (CocycleProd A X) where
  one := ⟨fun _ => 1, 1⟩
  mul p q := ⟨fun a => p.coc (q.grp • a) * q.coc a, p.grp * q.grp⟩
  inv p := ⟨fun a => (p.coc (p.grp⁻¹ • a))⁻¹, p.grp⁻¹⟩
  mul_assoc p q r := by
    rcases p with ⟨cp, gp⟩; rcases q with ⟨cq, gq⟩; rcases r with ⟨cr, gr⟩
    change CocycleProd.mk (fun a => cp (gq • (gr • a)) * cq (gr • a) * cr a) (gp * gq * gr) =
      CocycleProd.mk (fun a => cp ((gq * gr) • a) * (cq (gr • a) * cr a)) (gp * (gq * gr))
    congr 1
    · funext a; rw [mul_smul, mul_assoc]
    · exact mul_assoc _ _ _
  one_mul p := by
    rcases p with ⟨cp, gp⟩
    change CocycleProd.mk (fun a => 1 * cp a) (1 * gp) = CocycleProd.mk cp gp
    congr 1
    · funext a; exact one_mul _
    · exact one_mul _
  mul_one p := by
    rcases p with ⟨cp, gp⟩
    change CocycleProd.mk (fun a => cp ((1 : FNat) • a) * 1) (gp * 1) = CocycleProd.mk cp gp
    congr 1
    · funext a; rw [one_smul, mul_one]
    · exact mul_one _
  inv_mul_cancel p := by
    rcases p with ⟨c, g⟩
    change CocycleProd.mk (fun a => (c (g⁻¹ • (g • a)))⁻¹ * c a) (g⁻¹ * g) =
      CocycleProd.mk (fun _ => 1) 1
    congr 1
    · funext a; rw [inv_smul_smul, inv_mul_cancel]
    · exact inv_mul_cancel g

private def cosetBase (M : Subgroup FNat) : FNat ⧸ M := ((1 : FNat) : FNat ⧸ M)

private lemma smul_cosetBase_eq (M : Subgroup FNat) {g : FNat} (hg : g ∈ M) :
    g • (cosetBase M) = (cosetBase M) := by
  change ((g * 1 : FNat) : FNat ⧸ M) = ((1 : FNat) : FNat ⧸ M)
  rw [QuotientGroup.eq]
  simpa using hg

private lemma mem_of_smul_cosetBase_eq (M : Subgroup FNat) {g : FNat}
    (hg : g • (cosetBase M) = (cosetBase M)) : g ∈ M := by
  change ((g * 1 : FNat) : FNat ⧸ M) = ((1 : FNat) : FNat ⧸ M) at hg
  rw [QuotientGroup.eq] at hg
  simpa using hg

private def cosetStep {M : Subgroup FNat} (a b : FNat ⧸ M) : Prop :=
  ∃ (n : ℕ) (dir : Bool), (bif dir then FreeGroup.of n else (FreeGroup.of n)⁻¹) • a = b

private def cosetReach (M : Subgroup FNat) : ℕ → FNat ⧸ M → Prop
  | 0, a => a = (cosetBase M)
  | d + 1, a => ∃ b, cosetReach M d b ∧ cosetStep b a

private lemma coset_exists_reach (M : Subgroup FNat) (a : FNat ⧸ M) :
    ∃ d, cosetReach M d a := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  suffices ∀ w : FNat, ∃ d, cosetReach M d (w : FNat ⧸ M) from this g
  intro w
  -- Induct on the word representation of `w⁻¹` so left multiplication builds `(w : FNat ⧸ M)`.
  have hmk : ∀ (u : FNat), (∃ d, cosetReach M d (u : FNat ⧸ M)) →
      ∀ (n : ℕ) (dir : Bool),
        ∃ d, cosetReach M d
          (((bif dir then FreeGroup.of n else (FreeGroup.of n)⁻¹) * u : FNat) : FNat ⧸ M) := by
    rintro u ⟨d, hd⟩ n dir
    exact ⟨d + 1, (u : FNat ⧸ M), hd, n, dir, rfl⟩
  have hprod : ∀ L : List (ℕ × Bool), ∃ d, cosetReach M d ((FreeGroup.mk L : FNat) : FNat ⧸ M) := by
    intro L
    induction L with
    | nil => exact ⟨0, rfl⟩
    | cons hd tl ih =>
      rw [mk_cons_eq hd tl]
      exact hmk (FreeGroup.mk tl) ih hd.1 hd.2
  obtain ⟨L, rfl⟩ := Quot.exists_rep w
  exact hprod L

private noncomputable def cosetDist (M : Subgroup FNat) (a : FNat ⧸ M) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) (coset_exists_reach M a)

private lemma cosetDist_spec (M : Subgroup FNat) (a : FNat ⧸ M) :
    cosetReach M (cosetDist M a) a :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) (coset_exists_reach M a)

private lemma cosetDist_le (M : Subgroup FNat) {a : FNat ⧸ M} {d : ℕ} (h : cosetReach M d a) :
    cosetDist M a ≤ d :=
  @Nat.find_min' _ (fun _ => Classical.propDecidable _) (coset_exists_reach M a) d h

private lemma cosetDist_eq_zero_iff (M : Subgroup FNat) (a : FNat ⧸ M) :
    cosetDist M a = 0 ↔ a = (cosetBase M) := by
  constructor
  · intro h
    have hs := cosetDist_spec M a
    rw [h] at hs
    exact hs
  · intro h
    subst h
    exact Nat.eq_zero_of_le_zero (cosetDist_le M (d := 0) rfl)

private lemma coset_exists_parent (M : Subgroup FNat) {a : FNat ⧸ M} (ha : a ≠ (cosetBase M)) :
    ∃ p : (FNat ⧸ M) × ℕ × Bool,
      cosetDist M p.1 + 1 = cosetDist M a ∧
      (bif p.2.2 then FreeGroup.of p.2.1 else (FreeGroup.of p.2.1)⁻¹) • p.1 = a := by
  have hne : cosetDist M a ≠ 0 := fun h => ha ((cosetDist_eq_zero_iff M a).mp h)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hs := cosetDist_spec M a
  rw [hd] at hs
  rcases hs with ⟨b, hbd, n, dir, hstep⟩
  have hle : cosetDist M b ≤ d := cosetDist_le M hbd
  have hge : d + 1 ≤ cosetDist M b + 1 := by
    have h1 : cosetDist M a ≤ cosetDist M b + 1 :=
      cosetDist_le M (d := cosetDist M b + 1) ⟨b, cosetDist_spec M b, n, dir, hstep⟩
    omega
  have heq_d : cosetDist M b + 1 = cosetDist M a := by omega
  exact ⟨(b, n, dir), heq_d, hstep⟩

private noncomputable def cosetParent (M : Subgroup FNat) {a : FNat ⧸ M}
    (ha : a ≠ (cosetBase M)) : (FNat ⧸ M) × ℕ × Bool :=
  Classical.choose (coset_exists_parent M ha)

private lemma cosetParent_spec (M : Subgroup FNat) {a : FNat ⧸ M} (ha : a ≠ (cosetBase M)) :
    cosetDist M (cosetParent M ha).1 + 1 = cosetDist M a ∧
    (bif (cosetParent M ha).2.2 then FreeGroup.of (cosetParent M ha).2.1
      else (FreeGroup.of (cosetParent M ha).2.1)⁻¹) • (cosetParent M ha).1 = a :=
  Classical.choose_spec (coset_exists_parent M ha)

/-- Undirected edges `(a, n)` (from `a` to `(of n) • a`) selected by the geodesic spanning tree. -/
private def isTreeEdge (M : Subgroup FNat) (a : FNat ⧸ M) (n : ℕ) : Prop :=
  (∃ h : (FreeGroup.of n) • a ≠ (cosetBase M), cosetParent M h = (a, n, true)) ∨
  (∃ h : a ≠ (cosetBase M), cosetParent M h = ((FreeGroup.of n) • a, n, false))

private lemma not_isTreeEdge_root_of_mem (M : Subgroup FNat) {k : ℕ}
    (hk : FreeGroup.of k ∈ M) : ¬ isTreeEdge M (cosetBase M) k := by
  have hfix : FreeGroup.of k • (cosetBase M) = (cosetBase M) := smul_cosetBase_eq M hk
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact h hfix
  · exact h rfl

private noncomputable def treeWordAux (M : Subgroup FNat) :
    ∀ (d : ℕ) (a : FNat ⧸ M), cosetDist M a = d → FNat
  | 0, _, _ => 1
  | d + 1, a, hd =>
    have ha : a ≠ (cosetBase M) := fun h => by
      have h0 : cosetDist M a = 0 := (cosetDist_eq_zero_iff M a).mpr h
      omega
    let p := cosetParent M ha
    have hp : cosetDist M p.1 = d := by
      have h1 : cosetDist M p.1 + 1 = cosetDist M a := (cosetParent_spec M ha).1
      omega
    (bif p.2.2 then FreeGroup.of p.2.1 else (FreeGroup.of p.2.1)⁻¹) * treeWordAux M d p.1 hp

private noncomputable def treeWord (M : Subgroup FNat) (a : FNat ⧸ M) : FNat :=
  treeWordAux M (cosetDist M a) a rfl

private lemma treeWord_root (M : Subgroup FNat) : treeWord M (cosetBase M) = 1 := by
  have h0 : cosetDist M (cosetBase M) = 0 := (cosetDist_eq_zero_iff M (cosetBase M)).mpr rfl
  have haux : ∀ (d : ℕ) (hd : cosetDist M (cosetBase M) = d), d = 0 →
      treeWordAux M d (cosetBase M) hd = 1 := by
    rintro _ _ rfl
    rfl
  exact haux (cosetDist M (cosetBase M)) rfl h0

private lemma treeWord_step (M : Subgroup FNat) {a : FNat ⧸ M} (ha : a ≠ (cosetBase M)) :
    treeWord M a =
      (bif (cosetParent M ha).2.2 then FreeGroup.of (cosetParent M ha).2.1
        else (FreeGroup.of (cosetParent M ha).2.1)⁻¹) *
        treeWord M (cosetParent M ha).1 := by
  have hne : cosetDist M a ≠ 0 := fun h => ha ((cosetDist_eq_zero_iff M a).mp h)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have haux : ∀ (m : ℕ) (hm : cosetDist M a = m), m = d + 1 →
      treeWordAux M m a hm =
        (bif (cosetParent M ha).2.2 then FreeGroup.of (cosetParent M ha).2.1
          else (FreeGroup.of (cosetParent M ha).2.1)⁻¹) *
          treeWord M (cosetParent M ha).1 := by
    rintro _ hm rfl
    have hp : cosetDist M (cosetParent M ha).1 = d := by
      have h1 := (cosetParent_spec M ha).1; omega
    change (bif (cosetParent M ha).2.2 then FreeGroup.of (cosetParent M ha).2.1
        else (FreeGroup.of (cosetParent M ha).2.1)⁻¹) *
        treeWordAux M d (cosetParent M ha).1 hp = _
    congr 1
    have hsub : ∀ (q : ℕ) (h1 : cosetDist M (cosetParent M ha).1 = q)
        (h2 : cosetDist M (cosetParent M ha).1 = d),
        q = d → treeWordAux M d (cosetParent M ha).1 h2 =
          treeWordAux M q (cosetParent M ha).1 h1 := by
      rintro _ _ _ rfl; rfl
    exact hsub (cosetDist M (cosetParent M ha).1) rfl hp hp
  exact haux (cosetDist M a) rfl hd

private lemma treeWord_smul_root (M : Subgroup FNat) (a : FNat ⧸ M) :
    treeWord M a • (cosetBase M) = a := by
  suffices ∀ (d : ℕ) (b : FNat ⧸ M), cosetDist M b = d → treeWord M b • (cosetBase M) = b from
    this (cosetDist M a) a rfl
  intro d
  induction d with
  | zero =>
    intro b hb
    rw [(cosetDist_eq_zero_iff M b).mp hb, treeWord_root, one_smul]
  | succ d ih =>
    intro b hb
    have hb1 : b ≠ (cosetBase M) := fun h => by
      rw [(cosetDist_eq_zero_iff M b).mpr h] at hb; omega
    have hspec := cosetParent_spec M hb1
    rw [treeWord_step M hb1, mul_smul, ih _ (by omega), hspec.2]

private lemma treeWord_of_isTreeEdge (M : Subgroup FNat) {a : FNat ⧸ M} {n : ℕ}
    (h : isTreeEdge M a n) :
    treeWord M ((FreeGroup.of n) • a) = FreeGroup.of n * treeWord M a := by
  rcases h with ⟨hc, hpc⟩ | ⟨ha, hpa⟩
  · have hs := treeWord_step M hc
    rw [hpc] at hs
    exact hs
  · have hs := treeWord_step M ha
    rw [hpa] at hs
    simp only [cond_false] at hs
    rw [hs, mul_inv_cancel_left]

private lemma schreierLoop_mem (M : Subgroup FNat) (a : FNat ⧸ M) (g : FNat) :
    (treeWord M (g • a))⁻¹ * g * treeWord M a ∈ M := by
  refine mem_of_smul_cosetBase_eq M ?_
  rw [mul_smul, treeWord_smul_root, mul_smul, inv_smul_eq_iff, treeWord_smul_root]

private abbrev SchreierIdx (M : Subgroup FNat) : Type :=
  {p : (FNat ⧸ M) × ℕ // ¬ isTreeEdge M p.1 p.2}

private noncomputable def schreierGen (M : Subgroup FNat) (e : SchreierIdx M) : M :=
  ⟨(treeWord M ((FreeGroup.of e.1.2) • e.1.1))⁻¹ * FreeGroup.of e.1.2 * treeWord M e.1.1,
    schreierLoop_mem M e.1.1 (FreeGroup.of e.1.2)⟩

/-- Explicit Schreier `FreeGroupBasis` of any subgroup `M ≤ FreeGroup ℕ`. -/
private noncomputable def schreierBasis (M : Subgroup FNat) :
    FreeGroupBasis (SchreierIdx M) M :=
  FreeGroupBasis.ofUniqueLift (SchreierIdx M) (schreierGen M) (by
    classical
    intro X _ f
    let f' : ℕ → CocycleProd (FNat ⧸ M) X := fun n =>
      ⟨fun a => if h : isTreeEdge M a n then 1 else f ⟨(a, n), h⟩, FreeGroup.of n⟩
    let F' : FNat →* CocycleProd (FNat ⧸ M) X := FreeGroup.lift f'
    have hgrp : ∀ g : FNat, (F' g).grp = g := by
      suffices (MonoidHom.mk' (fun p : CocycleProd (FNat ⧸ M) X => p.grp)
          (fun _ _ => rfl)).comp F' = MonoidHom.id FNat from
        fun g => DFunLike.congr_fun this g
      apply FreeGroup.ext_hom
      intro n
      rfl
    have hcoc_one : ∀ a : FNat ⧸ M, (F' 1).coc a = 1 := fun a => by
      rw [map_one]; rfl
    have hcoc_of : ∀ (n : ℕ) (a : FNat ⧸ M),
        (F' (FreeGroup.of n)).coc a =
          if h : isTreeEdge M a n then 1 else f ⟨(a, n), h⟩ := fun n a => by
      have h1 : F' (FreeGroup.of n) = f' n := FreeGroup.lift_apply_of
      rw [h1]
    have hcoc_mul : ∀ (g₁ g₂ : FNat) (a : FNat ⧸ M),
        (F' (g₁ * g₂)).coc a = (F' g₁).coc (g₂ • a) * (F' g₂).coc a := fun g₁ g₂ a => by
      rw [map_mul]
      change (F' g₁).coc ((F' g₂).grp • a) * (F' g₂).coc a = _
      rw [hgrp g₂]
    have hcoc_inv : ∀ (g : FNat) (a : FNat ⧸ M),
        (F' g⁻¹).coc a = ((F' g).coc (g⁻¹ • a))⁻¹ := fun g a => by
      rw [map_inv]
      change ((F' g).coc ((F' g).grp⁻¹ • a))⁻¹ = _
      rw [hgrp g]
    have hcoc_tree : ∀ a : FNat ⧸ M, (F' (treeWord M a)).coc (cosetBase M) = 1 := by
      suffices ∀ (d : ℕ) (b : FNat ⧸ M), cosetDist M b = d →
          (F' (treeWord M b)).coc (cosetBase M) = 1 from
        fun a => this (cosetDist M a) a rfl
      intro d
      induction d with
      | zero =>
        intro b hb
        rw [(cosetDist_eq_zero_iff M b).mp hb, treeWord_root, hcoc_one]
      | succ d ih =>
        intro b hb
        have hb1 : b ≠ (cosetBase M) := fun h => by
          rw [(cosetDist_eq_zero_iff M b).mpr h] at hb; omega
        have hsp := cosetParent_spec M hb1
        rw [treeWord_step M hb1, hcoc_mul, ih _ (by omega), mul_one, treeWord_smul_root]
        cases hdir : (cosetParent M hb1).2.2
        · -- `dir = false`: `b = (of n)⁻¹ • p.1`, so `p.1 = (of n) • b` and `isTreeEdge M b n`.
          simp only [cond_false, hcoc_inv]
          have hstep : (FreeGroup.of (cosetParent M hb1).2.1)⁻¹ • (cosetParent M hb1).1 = b := by
            simpa [hdir] using hsp.2
          rw [hstep]
          have hte : isTreeEdge M b (cosetParent M hb1).2.1 := by
            refine Or.inr ⟨hb1, ?_⟩
            have hpb : FreeGroup.of (cosetParent M hb1).2.1 • b = (cosetParent M hb1).1 := by
              have h1 := congrArg (fun c => FreeGroup.of (cosetParent M hb1).2.1 • c) hstep.symm
              simpa [smul_inv_smul] using h1
            exact Prod.ext hpb.symm (Prod.ext rfl hdir)
          rw [hcoc_of, dif_pos hte, inv_one]
        · -- `dir = true`: `b = (of n) • p.1`, so `isTreeEdge M p.1 n`.
          simp only [cond_true]
          have hstep : FreeGroup.of (cosetParent M hb1).2.1 • (cosetParent M hb1).1 = b := by
            simpa [hdir] using hsp.2
          have hte : isTreeEdge M (cosetParent M hb1).1 (cosetParent M hb1).2.1 := by
            have hsub : ∀ (c : FNat ⧸ M), c = b →
                ∃ hc1 : c ≠ cosetBase M,
                  cosetParent M hc1 =
                    ((cosetParent M hb1).1, (cosetParent M hb1).2.1, true) := by
              rintro _ rfl
              exact ⟨hb1, Prod.ext rfl (Prod.ext rfl hdir)⟩
            exact Or.inl (hsub _ hstep)
          rw [hcoc_of, dif_pos hte]
    let Φ : M →* X :=
      { toFun := fun m => (F' m.1).coc (cosetBase M)
        map_one' := hcoc_one (cosetBase M)
        map_mul' := fun m₁ m₂ => by
          change (F' (m₁.1 * m₂.1)).coc (cosetBase M) = _
          rw [hcoc_mul, smul_cosetBase_eq M m₂.2] }
    refine ⟨Φ, ?_, ?_⟩
    · rintro ⟨⟨a, n⟩, hne⟩
      change (F' ((treeWord M ((FreeGroup.of n) • a))⁻¹ * FreeGroup.of n *
        treeWord M a)).coc (cosetBase M) = _
      rw [hcoc_mul, treeWord_smul_root, hcoc_tree, mul_one, hcoc_mul, hcoc_inv]
      have hinv1 : (F' (treeWord M ((FreeGroup.of n) • a))).coc
          ((treeWord M ((FreeGroup.of n) • a))⁻¹ • ((FreeGroup.of n) • a)) = 1 := by
        have hsm : (treeWord M ((FreeGroup.of n) • a))⁻¹ • ((FreeGroup.of n) • a) =
            cosetBase M := by
          rw [inv_smul_eq_iff, treeWord_smul_root]
        rw [hsm, hcoc_tree]
      rw [hinv1, inv_one, one_mul, hcoc_of]
      exact dif_neg hne
    · intro Ψ hΨ
      let F'' : FNat →* CocycleProd (FNat ⧸ M) X :=
        { toFun := fun g =>
            ⟨fun a => Ψ ⟨(treeWord M (g • a))⁻¹ * g * treeWord M a, schreierLoop_mem M a g⟩, g⟩
          map_one' := by
            suffices (fun a : FNat ⧸ M =>
                Ψ ⟨(treeWord M ((1 : FNat) • a))⁻¹ * 1 * treeWord M a,
                  schreierLoop_mem M a 1⟩) = fun _ => 1 by
              change CocycleProd.mk _ 1 = CocycleProd.mk (fun _ => 1) 1
              rw [this]
            funext a
            have h1 : (⟨(treeWord M ((1 : FNat) • a))⁻¹ * 1 * treeWord M a,
                schreierLoop_mem M a 1⟩ : M) = 1 := by
              apply Subtype.ext; simp
            rw [h1, map_one]
          map_mul' := fun g₁ g₂ => by
            change CocycleProd.mk _ (g₁ * g₂) = CocycleProd.mk _ (g₁ * g₂)
            congr 1
            funext a
            rw [← map_mul]
            congr 1
            apply Subtype.ext
            simp [mul_assoc, mul_smul] }
      have hFeq : F'' = F' := by
        apply FreeGroup.ext_hom
        intro n
        have hF'n : F' (FreeGroup.of n) = f' n := FreeGroup.lift_apply_of
        rw [hF'n]
        change CocycleProd.mk _ (FreeGroup.of n) = CocycleProd.mk _ (FreeGroup.of n)
        congr 1
        funext a
        by_cases h : isTreeEdge M a n
        · rw [dif_pos h]
          have h1 : (⟨(treeWord M ((FreeGroup.of n) • a))⁻¹ * FreeGroup.of n * treeWord M a,
              schreierLoop_mem M a (FreeGroup.of n)⟩ : M) = 1 := by
            apply Subtype.ext
            simp [treeWord_of_isTreeEdge M h]
          rw [h1, map_one]
        · rw [dif_neg h]
          exact hΨ ⟨(a, n), h⟩
      ext m
      have hm := congrFun (congrArg CocycleProd.coc (DFunLike.congr_fun hFeq m.1)) (cosetBase M)
      have hm_eq : (⟨(treeWord M (m.1 • (cosetBase M)))⁻¹ * m.1 * treeWord M (cosetBase M),
          schreierLoop_mem M (cosetBase M) m.1⟩ : M) = m := by
        apply Subtype.ext
        have hfix : m.1 • (cosetBase M) = (cosetBase M) := smul_cosetBase_eq M m.2
        simp [hfix, treeWord_root]
      have hlhs : (F'' m.1).coc (cosetBase M) = Ψ m := congrArg Ψ hm_eq
      exact hlhs.symm.trans hm)

private lemma schreierBasis_apply (M : Subgroup FNat) (e : SchreierIdx M) :
    schreierBasis M e = schreierGen M e := by
  change (FreeGroup.lift (schreierGen M)) (FreeGroup.of e) = schreierGen M e
  exact FreeGroup.lift_apply_of

private lemma schreierBasis_root_loop (M : Subgroup FNat) {k : ℕ}
    (hk : FreeGroup.of k ∈ M) :
    schreierBasis M ⟨(cosetBase M, k), not_isTreeEdge_root_of_mem M hk⟩ =
      ⟨FreeGroup.of k, hk⟩ := by
  rw [schreierBasis_apply]
  apply Subtype.ext
  have hfix : FreeGroup.of k • (cosetBase M) = (cosetBase M) := smul_cosetBase_eq M hk
  simp [schreierGen, hfix, treeWord_root]

private lemma basis_lift_eq {ι Q X : Type*} [Group Q] [Group X]
    (b : FreeGroupBasis ι Q) (f : ι → X) (i : ι) : b.lift f (b i) = f i := by
  simp

/-- Given a free basis `B` of `F` and a finite index set `J : Finset ℕ`, the subgroup
`closure (B '' J)` admits a free basis indexed by `J` sending `j ↦ ⟨B j, _⟩`. -/
private noncomputable def finsetSubgroupBasis (B : FreeGroupBasis ℕ FNat) (J : Finset ℕ) :
    FreeGroupBasis J (Subgroup.closure (B '' (J : Set ℕ))) :=
  FreeGroupBasis.ofUniqueLift J
    (fun j => ⟨B j.1, Subgroup.subset_closure ⟨j.1, j.2, rfl⟩⟩) (by
      classical
      intro X _ f
      let g : ℕ → X := fun i => if hi : i ∈ J then f ⟨i, hi⟩ else 1
      let Φ : FNat →* X := B.lift g
      refine ⟨Φ.comp (Subgroup.closure (B '' (J : Set ℕ))).subtype, ?_, ?_⟩
      · intro j
        change B.lift g (B j.1) = f j
        simp [g, j.2]
      · intro Ψ hΨ
        ext ⟨w, hw⟩
        refine Subgroup.closure_induction
          (p := fun x hx => Ψ ⟨x, hx⟩ = Φ x)
          (fun x hx => ?_) ?_ (fun x y hx hy ihx ihy => ?_) (fun x hx ih => ?_) hw
        · rcases hx with ⟨i, hi, rfl⟩
          have h1 : Ψ ⟨B i, Subgroup.subset_closure ⟨i, hi, rfl⟩⟩ = f ⟨i, hi⟩ := hΨ ⟨i, hi⟩
          have h2 : Φ (B i) = f ⟨i, hi⟩ := by
            change B.lift g (B i) = f ⟨i, hi⟩
            rw [basis_lift_eq B g i]
            exact dif_pos hi
          exact h1.trans h2.symm
        · exact (map_one Ψ).trans (map_one Φ).symm
        · change Ψ (⟨x, hx⟩ * ⟨y, hy⟩) = Φ (x * y)
          rw [map_mul, map_mul, ihx, ihy]
        · change Ψ (⟨x, hx⟩⁻¹) = Φ x⁻¹
          rw [map_inv, map_inv, ih])

private lemma finsetSubgroupBasis_apply (B : FreeGroupBasis ℕ FNat) (J : Finset ℕ) (j : J) :
    finsetSubgroupBasis B J j = ⟨B j.1, Subgroup.subset_closure ⟨j.1, j.2, rfl⟩⟩ := by
  change (FreeGroup.lift
    (fun k : J => (⟨B k.1, Subgroup.subset_closure ⟨k.1, k.2, rfl⟩⟩ :
      Subgroup.closure (B '' (J : Set ℕ))))) (FreeGroup.of j) = _
  exact FreeGroup.lift_apply_of

/-- Every finite subset of `FreeGroup ℕ` lies in `closure (B '' J)` for some finite `J ⊇ B₀`. -/
private lemma exists_finset_superset_closure (B : FreeGroupBasis ℕ FNat) (B₀ : Finset ℕ)
    (N₀ : ℕ) :
    ∃ J : Finset ℕ, B₀ ⊆ J ∧
      ∀ k < N₀, FreeGroup.of k ∈ Subgroup.closure (B '' (J : Set ℕ)) := by
  classical
  let repL : ℕ → List (ℕ × Bool) := fun k =>
    Classical.choose (Quot.exists_rep (B.repr (FreeGroup.of k)))
  have hrepL : ∀ k : ℕ, FreeGroup.mk (repL k) = B.repr (FreeGroup.of k) := fun k =>
    Classical.choose_spec (Quot.exists_rep (B.repr (FreeGroup.of k)))
  let wordSupp : ℕ → Finset ℕ := fun k => ((repL k).map Prod.fst).toFinset
  let J : Finset ℕ := B₀ ∪ (Finset.range N₀).biUnion wordSupp
  refine ⟨J, Finset.subset_union_left, fun k hk => ?_⟩
  have hsub : wordSupp k ⊆ J :=
    (Finset.subset_biUnion_of_mem wordSupp (Finset.mem_range.mpr hk)).trans
      Finset.subset_union_right
  have hmem_mk : ∀ L : List (ℕ × Bool), (∀ p ∈ L, p.1 ∈ J) →
      B.repr.symm (FreeGroup.mk L) ∈ Subgroup.closure (B '' (J : Set ℕ)) := by
    intro L
    induction L with
    | nil =>
      intro _
      change B.repr.symm 1 ∈ _
      rw [map_one]
      exact Subgroup.one_mem _
    | cons hd tl ih =>
      intro hL
      have hhd : hd.1 ∈ J := hL hd List.mem_cons_self
      have hbj : B hd.1 ∈ Subgroup.closure (B '' (J : Set ℕ)) :=
        Subgroup.subset_closure ⟨hd.1, hhd, rfl⟩
      rw [mk_cons_eq hd tl, map_mul]
      refine Subgroup.mul_mem _ ?_ (ih (fun p hp => hL p (List.mem_cons_of_mem _ hp)))
      cases hd.2
      · simp only [cond_false, map_inv]
        exact Subgroup.inv_mem _ hbj
      · exact hbj
  have hrepr : B.repr.symm (FreeGroup.mk (repL k)) = FreeGroup.of k := by
    rw [hrepL k, MulEquiv.symm_apply_apply]
  rw [← hrepr]
  refine hmem_mk (repL k) (fun p hp => hsub ?_)
  simp only [wordSupp, List.mem_toFinset, List.mem_map]
  exact ⟨p, hp, rfl⟩

/-- Key pigeonhole existence of an epimorphism `Φ : FreeGroup ℕ →* A₅` killing `B '' B₀`
whose restriction to the first `6 * K + 61` standard generators is surjective. -/
private lemma exists_hom_killing_B0_surj_prefix (K : ℕ) (B : FreeGroupBasis ℕ FNat)
    (B₀ : Finset ℕ) (hB₀ : B₀.card ≤ K) :
    ∃ Φ : FNat →* A5,
      (∀ i ∈ B₀, Φ (B i) = 1) ∧
      Function.Surjective
        (FreeGroup.lift (fun j : Fin (6 * K + 61) => Φ (FreeGroup.of j.1))) := by
  classical
  let N₀ : ℕ := 6 * K + 61
  obtain ⟨J, hB₀J, hprefix⟩ := exists_finset_superset_closure B B₀ N₀
  set M : Subgroup FNat := Subgroup.closure (B '' (J : Set ℕ))
  let BJ : FreeGroupBasis J M := finsetSubgroupBasis B J
  let BE : FreeGroupBasis (SchreierIdx M) M := schreierBasis M
  -- Compare `|Hom(M, Perm (Fin 2))| = 2^|J| = 2^|E|` to deduce `|E| = |J|`.
  let C2 : Type := Equiv.Perm (Fin 2)
  have hcard_C2 : Fintype.card C2 = 2 := by
    rw [Fintype.card_perm, Fintype.card_fin]; rfl
  have heq_hom2 : (SchreierIdx M → C2) ≃ (J → C2) :=
    BE.lift.trans BJ.lift.symm
  have hfin_hom2 : Finite (SchreierIdx M → C2) := Finite.of_equiv (J → C2) heq_hom2.symm
  have hnt_C2 : Nontrivial C2 := by
    refine Fintype.one_lt_card_iff_nontrivial.mp ?_
    rw [hcard_C2]; omega
  have hfin_E : Finite (SchreierIdx M) := by
    by_contra hinf
    have : Infinite (SchreierIdx M) := not_finite_iff_infinite.mp hinf
    exact not_finite (SchreierIdx M → C2)
  let fE : Fintype (SchreierIdx M) := Fintype.ofFinite (SchreierIdx M)
  have hcard_EJ : @Fintype.card (SchreierIdx M) fE = J.card := by
    have hpow : 2 ^ @Fintype.card (SchreierIdx M) fE = 2 ^ J.card := by
      have hc := @Fintype.card_congr (SchreierIdx M → C2) (J → C2)
        (@Pi.instFintype _ _ _ fE (fun _ => inferInstance)) inferInstance heq_hom2
      simpa [Fintype.card_fun, hcard_C2, Fintype.card_coe] using hc
    exact Nat.pow_right_injective (by omega : 2 ≤ 2) hpow
  -- Fintype structure on `M →* A5` transported from `J → A5`.
  let fHom : Fintype (M →* A5) := Fintype.ofEquiv (J → A5) BJ.lift
  -- Embed `Fin N₀ ↪ SchreierIdx M` via the root self-loops `((1 : F ⧸ M), j.1)`.
  let rootLoop : Fin N₀ → SchreierIdx M := fun j =>
    ⟨(cosetBase M, j.1), not_isTreeEdge_root_of_mem M (hprefix j.1 j.2)⟩
  have hroot_inj : Function.Injective rootLoop := by
    intro j₁ j₂ h
    have hv : j₁.1 = j₂.1 := congrArg (fun e : SchreierIdx M => e.1.2) h
    exact Fin.ext hv
  have hN₀_le_J : N₀ ≤ J.card := by
    rw [← hcard_EJ]
    simpa [Fintype.card_fin] using
      @Fintype.card_le_of_injective (Fin N₀) (SchreierIdx M) _ fE rootLoop hroot_inj
  -- Restriction `res : (M →* A5) → (Fin N₀ → A5)` has uniform fibers of size `60^(|J| - N₀)`.
  let res : (M →* A5) → (Fin N₀ → A5) := fun ψ j =>
    ψ ⟨FreeGroup.of j.1, hprefix j.1 j.2⟩
  have hfiber_card : ∀ g₀ : Fin N₀ → A5,
      ((@Finset.univ (M →* A5) fHom).filter (fun ψ => res ψ = g₀)).card =
        60 ^ (J.card - N₀) := by
    intro g₀
    let Rest : Type := {e : SchreierIdx M // e ∉ Set.range rootLoop}
    let fRest : Fintype Rest := @Subtype.fintype _ _ (fun _ => Classical.propDecidable _) fE
    have hcard_Rest : @Fintype.card Rest fRest = J.card - N₀ := by
      have hc := @Fintype.card_subtype_compl (SchreierIdx M) fE (· ∈ Set.range rootLoop)
        (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) fE) fRest
      have hrange : @Fintype.card {e : SchreierIdx M // e ∈ Set.range rootLoop}
          (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) fE) = N₀ := by
        have heq_r : Fin N₀ ≃ {e : SchreierIdx M // e ∈ Set.range rootLoop} :=
          Equiv.ofInjective rootLoop hroot_inj
        simpa [Fintype.card_fin] using
          (@Fintype.card_congr _ _ _ (@Subtype.fintype _ _
            (fun _ => Classical.propDecidable _) fE) heq_r).symm
      change @Fintype.card Rest fRest = _ at hc
      rw [hc, hrange, hcard_EJ]
    let fiberFn : (Rest → A5) → (SchreierIdx M → A5) := fun r e =>
      if he : e ∈ Set.range rootLoop then g₀ (Classical.choose he) else r ⟨e, he⟩
    let toFiber : (Rest → A5) →
        {ψ : M →* A5 // ψ ∈ (@Finset.univ (M →* A5) fHom).filter (fun ψ => res ψ = g₀)} :=
      fun r =>
        ⟨BE.lift (fiberFn r), Finset.mem_filter.mpr ⟨@Finset.mem_univ _ fHom _, by
          funext j
          have hj : rootLoop j ∈ Set.range rootLoop := ⟨j, rfl⟩
          have hch : Classical.choose hj = j := hroot_inj (Classical.choose_spec hj)
          have happ : BE.lift (fiberFn r) (BE (rootLoop j)) = fiberFn r (rootLoop j) :=
            basis_lift_eq BE (fiberFn r) (rootLoop j)
          rw [schreierBasis_root_loop M (hprefix j.1 j.2)] at happ
          change BE.lift (fiberFn r) ⟨FreeGroup.of j.1, hprefix j.1 j.2⟩ = g₀ j
          rw [happ]
          change (if he : rootLoop j ∈ Set.range rootLoop then g₀ (Classical.choose he)
            else r ⟨rootLoop j, he⟩) = g₀ j
          rw [dif_pos hj, hch]⟩⟩
    have hbij : Function.Bijective toFiber := by
      constructor
      · intro r₁ r₂ heq
        have hlift : fiberFn r₁ = fiberFn r₂ :=
          BE.lift.injective (congrArg Subtype.val heq)
        funext ⟨e, he⟩
        have hev : (if h : e ∈ Set.range rootLoop then g₀ (Classical.choose h) else r₁ ⟨e, h⟩) =
            (if h : e ∈ Set.range rootLoop then g₀ (Classical.choose h) else r₂ ⟨e, h⟩) :=
          congrFun hlift e
        rwa [dif_neg he, dif_neg he] at hev
      · rintro ⟨ψ, hψ⟩
        have hres : res ψ = g₀ := (Finset.mem_filter.mp hψ).2
        let r₀ : Rest → A5 := fun x => ψ (BE x.1)
        refine ⟨r₀, Subtype.ext ?_⟩
        apply BE.ext_hom
        intro e
        change BE.lift (fiberFn r₀) (BE e) = ψ (BE e)
        rw [basis_lift_eq BE (fiberFn r₀) e]
        dsimp only [fiberFn]
        by_cases he : e ∈ Set.range rootLoop
        · rw [dif_pos he, ← hres]
          set j : Fin N₀ := Classical.choose he
          have hch : rootLoop j = e := Classical.choose_spec he
          rw [← hch]
          exact congrArg ψ (schreierBasis_root_loop M (hprefix j.1 j.2)).symm
        · rw [dif_neg he]
    let fSub : Fintype
        {ψ : M →* A5 // ψ ∈ (@Finset.univ (M →* A5) fHom).filter (fun ψ => res ψ = g₀)} :=
      @Subtype.fintype _ _ (fun _ => Classical.propDecidable _) fHom
    have hcc := @Fintype.card_congr (Rest → A5) _
      (@Pi.instFintype _ _ _ fRest (fun _ => inferInstance)) fSub (Equiv.ofBijective toFiber hbij)
    have hsub_card : @Fintype.card _ fSub =
        ((@Finset.univ (M →* A5) fHom).filter (fun ψ => res ψ = g₀)).card :=
      Fintype.card_coe _
    rw [← hsub_card, ← hcc, @Fintype.card_fun _ _ _ fRest, card_A5, hcard_Rest]
  -- Count `S₁ = {ψ : M →* A5 | ∀ i ∈ B₀, ψ ⟨B i, _⟩ = 1}`: size `60^(|J| - |B₀|) ≥ 60^(|J| - K)`.
  let S₁ : Finset (M →* A5) := (@Finset.univ (M →* A5) fHom).filter (fun ψ =>
    ∀ i : ℕ, ∀ hi : i ∈ B₀,
      ψ ⟨B i, Subgroup.subset_closure ⟨i, hB₀J hi, rfl⟩⟩ = 1)
  have hcard_S₁ : 60 ^ (J.card - K) ≤ S₁.card := by
    let J' : Finset ℕ := J \ B₀
    have hcard_J' : J'.card = J.card - B₀.card := Finset.card_sdiff_of_subset hB₀J
    let toS₁ : (J' → A5) → {ψ : M →* A5 // ψ ∈ S₁} := fun r =>
      let h : J → A5 := fun j =>
        if hj : j.1 ∈ B₀ then 1 else r ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
      ⟨BJ.lift h, Finset.mem_filter.mpr ⟨@Finset.mem_univ _ fHom _, fun i hi => by
        have happ : BJ.lift h (BJ ⟨i, hB₀J hi⟩) = h ⟨i, hB₀J hi⟩ := by simp
        rw [finsetSubgroupBasis_apply] at happ
        exact happ.trans (dif_pos hi)⟩⟩
    have hbij₁ : Function.Bijective toS₁ := by
      constructor
      · intro r₁ r₂ heq
        have hlift := congrArg BJ.lift.symm (congrArg Subtype.val heq)
        funext ⟨i, hi⟩
        obtain ⟨hiJ, hiB⟩ := Finset.mem_sdiff.mp hi
        have hev : (if hj : i ∈ B₀ then 1
            else r₁ ⟨i, Finset.mem_sdiff.mpr ⟨hiJ, hj⟩⟩) =
          (if hj : i ∈ B₀ then 1
            else r₂ ⟨i, Finset.mem_sdiff.mpr ⟨hiJ, hj⟩⟩) := by
          simpa [toS₁] using congrFun hlift ⟨i, hiJ⟩
        rw [dif_neg hiB, dif_neg hiB] at hev
        exact hev
      · rintro ⟨ψ, hψ⟩
        have hkill := (Finset.mem_filter.mp hψ).2
        let r : J' → A5 := fun j' => ψ (BJ ⟨j'.1, (Finset.mem_sdiff.mp j'.2).1⟩)
        refine ⟨r, Subtype.ext ?_⟩
        apply BJ.ext_hom
        intro ⟨i, hiJ⟩
        have h1 : (toS₁ r).1 (BJ ⟨i, hiJ⟩) =
            (if hj : i ∈ B₀ then 1 else r ⟨i, Finset.mem_sdiff.mpr ⟨hiJ, hj⟩⟩) := by
          simp [toS₁]
        rw [h1]
        by_cases hiB : i ∈ B₀
        · rw [dif_pos hiB, finsetSubgroupBasis_apply]
          exact (hkill i hiB).symm
        · rw [dif_neg hiB]
    let fS₁ : Fintype {ψ : M →* A5 // ψ ∈ S₁} :=
      @Subtype.fintype _ _ (fun _ => Classical.propDecidable _) fHom
    have hcc := @Fintype.card_congr (J' → A5) _ inferInstance fS₁ (Equiv.ofBijective toS₁ hbij₁)
    have hExact : S₁.card = 60 ^ (J.card - B₀.card) := by
      rw [← Fintype.card_coe S₁]
      change @Fintype.card _ fS₁ = _
      rw [← hcc, Fintype.card_fun, card_A5, Fintype.card_coe, hcard_J']
    rw [hExact]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  -- Bound `S₂ = {ψ : M →* A5 | closure (range (res ψ)) ≠ ⊤}` by `2^60 * 30^N₀ * 60^(|J| - N₀)`.
  let badTuple : Finset (Fin N₀ → A5) :=
    Finset.univ.filter (fun g₀ : Fin N₀ → A5 => Subgroup.closure (Set.range g₀) ≠ ⊤)
  have hbad_le : badTuple.card ≤ 2 ^ 60 * 30 ^ N₀ := by
    let propCarriers : Finset (Finset A5) :=
      Finset.univ.filter (fun s : Finset A5 => s.card ≤ 30)
    have hcov : badTuple ⊆ propCarriers.biUnion (fun s =>
        Finset.univ.filter (fun g₀ : Fin N₀ → A5 => ∀ j : Fin N₀, g₀ j ∈ s)) := by
      intro g₀ hg₀
      have hne : Subgroup.closure (Set.range g₀) ≠ ⊤ := (Finset.mem_filter.mp hg₀).2
      set Q := Subgroup.closure (Set.range g₀)
      let s : Finset A5 := Finset.univ.filter (fun x : A5 => x ∈ Q)
      have hs_card : s.card ≤ 30 := by
        have heq_s : s.card = Nat.card Q := by
          let fQ : Fintype Q := Fintype.ofFinite Q
          rw [← Fintype.card_coe s, @Nat.card_eq_fintype_card Q fQ]
          exact @Fintype.card_congr s Q inferInstance fQ
            { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
              invFun := fun y => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq_s]
        exact natCard_proper_subgroup_A5_le Q hne
      rw [Finset.mem_biUnion]
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_card⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ g₀, fun j => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.subset_closure ⟨j, rfl⟩⟩
    have hpiece : ∀ s ∈ propCarriers,
        (Finset.univ.filter (fun g₀ : Fin N₀ → A5 => ∀ j : Fin N₀, g₀ j ∈ s)).card ≤ 30 ^ N₀ := by
      intro s hs
      have hsc : s.card ≤ 30 := (Finset.mem_filter.mp hs).2
      have hpi : (Finset.univ.filter (fun g₀ : Fin N₀ → A5 => ∀ j : Fin N₀, g₀ j ∈ s)).card =
          s.card ^ N₀ := by
        have heq_f : (Fin N₀ → s) ≃
            {g₀ : Fin N₀ → A5 //
              g₀ ∈ Finset.univ.filter (fun g₀ : Fin N₀ → A5 => ∀ j : Fin N₀, g₀ j ∈ s)} :=
          { toFun := fun f => ⟨fun j => (f j).1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (f j).2⟩⟩
            invFun := fun g j => ⟨g.1 j, (Finset.mem_filter.mp g.2).2 j⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hc := Fintype.card_congr heq_f
        rw [← Fintype.card_coe, ← hc, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [hpi]
      exact Nat.pow_le_pow_left hsc N₀
    have hpc_card : propCarriers.card ≤ 2 ^ 60 := by
      calc propCarriers.card
          ≤ (Finset.univ : Finset (Finset A5)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 2 ^ Fintype.card A5 := by rw [Finset.card_univ, Fintype.card_finset]
        _ = 2 ^ 60 := by rw [card_A5]
    calc badTuple.card
        ≤ (propCarriers.biUnion (fun s =>
            Finset.univ.filter (fun g₀ : Fin N₀ → A5 => ∀ j, g₀ j ∈ s))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ s ∈ propCarriers,
            (Finset.univ.filter (fun g₀ : Fin N₀ → A5 => ∀ j, g₀ j ∈ s)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ propCarriers, 30 ^ N₀ := Finset.sum_le_sum hpiece
      _ = propCarriers.card * 30 ^ N₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ 60 * 30 ^ N₀ := Nat.mul_le_mul_right _ hpc_card
  let S₂ : Finset (M →* A5) :=
    badTuple.biUnion (fun g₀ => (@Finset.univ (M →* A5) fHom).filter (fun ψ => res ψ = g₀))
  have hcard_S₂ : S₂.card < S₁.card := by
    have hS₂_le : S₂.card ≤ 2 ^ 60 * 30 ^ N₀ * 60 ^ (J.card - N₀) := by
      calc S₂.card
          ≤ ∑ g₀ ∈ badTuple,
              ((@Finset.univ (M →* A5) fHom).filter (fun ψ => res ψ = g₀)).card :=
            Finset.card_biUnion_le
        _ = ∑ _g₀ ∈ badTuple, 60 ^ (J.card - N₀) :=
            Finset.sum_congr rfl (fun g₀ _ => hfiber_card g₀)
        _ = badTuple.card * 60 ^ (J.card - N₀) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ 60 * 30 ^ N₀ * 60 ^ (J.card - N₀) := Nat.mul_le_mul_right _ hbad_le
    -- Strict numerical inequality `2^60 * 30^N₀ < 60^(N₀ - K)` for `N₀ = 6K + 61`.
    have h60_le : 60 ^ K ≤ (2 ^ 6) ^ K := Nat.pow_le_pow_left (by omega : 60 ≤ 2 ^ 6) K
    have hpow2 : 2 ^ 60 * 60 ^ K < 2 ^ N₀ := by
      calc 2 ^ 60 * 60 ^ K
          ≤ 2 ^ 60 * (2 ^ 6) ^ K := Nat.mul_le_mul_left _ h60_le
        _ = 2 ^ (6 * K + 60) := by rw [← pow_mul, ← pow_add, add_comm]
        _ < 2 ^ (6 * K + 61) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hcore : 2 ^ 60 * 30 ^ N₀ < 60 ^ (N₀ - K) := by
      have hK_le : K ≤ N₀ := by change K ≤ 6 * K + 61; omega
      refine Nat.lt_of_mul_lt_mul_left (a := 60 ^ K) ?_
      calc 60 ^ K * (2 ^ 60 * 30 ^ N₀)
          = (2 ^ 60 * 60 ^ K) * 30 ^ N₀ := by rw [← mul_assoc, mul_comm (60 ^ K) (2 ^ 60)]
        _ < 2 ^ N₀ * 30 ^ N₀ :=
            Nat.mul_lt_mul_of_pos_right hpow2 (Nat.pow_pos (by omega))
        _ = 60 ^ N₀ := by
            have h230 : 2 * 30 = 60 := by omega
            rw [← mul_pow, h230]
        _ = 60 ^ K * 60 ^ (N₀ - K) := by rw [← pow_add, Nat.add_sub_cancel' hK_le]
    have hlt_mid : 2 ^ 60 * 30 ^ N₀ * 60 ^ (J.card - N₀) < 60 ^ (J.card - K) := by
      have hK_le : K ≤ N₀ := by change K ≤ 6 * K + 61; omega
      have hsplit : 60 ^ (N₀ - K) * 60 ^ (J.card - N₀) = 60 ^ (J.card - K) := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hsplit]
      exact Nat.mul_lt_mul_of_pos_right hcore (Nat.pow_pos (by omega))
    exact lt_of_le_of_lt hS₂_le (lt_of_lt_of_le hlt_mid hcard_S₁)
  -- Pick `ψ₀ ∈ S₁ \ S₂` and extend it along the full basis `B` to `Φ : FreeGroup ℕ →* A₅`.
  obtain ⟨ψ₀, hψ₁, hψ₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_S₂
  have hkill : ∀ i : ℕ, ∀ hi : i ∈ B₀,
      ψ₀ ⟨B i, Subgroup.subset_closure ⟨i, hB₀J hi, rfl⟩⟩ = 1 :=
    (Finset.mem_filter.mp hψ₁).2
  have hgen_top : Subgroup.closure (Set.range (res ψ₀)) = ⊤ := by
    by_contra hne
    apply hψ₂
    refine Finset.mem_biUnion.mpr ⟨res ψ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨@Finset.mem_univ _ fHom _, rfl⟩
  let Φ : FNat →* A5 := B.lift (fun i : ℕ =>
    if hi : i ∈ J then ψ₀ ⟨B i, Subgroup.subset_closure ⟨i, hi, rfl⟩⟩ else 1)
  have hΦ_on_M : ∀ (w : FNat) (hw : w ∈ M), Φ w = ψ₀ ⟨w, hw⟩ := by
    intro w hw
    refine Subgroup.closure_induction
      (p := fun x hx => Φ x = ψ₀ ⟨x, hx⟩)
      (fun x hx => ?_) ?_ (fun x y hx hy ihx ihy => ?_) (fun x hx ih => ?_) hw
    · rcases hx with ⟨i, hi, rfl⟩
      exact (basis_lift_eq B _ i).trans (dif_pos hi)
    · exact (map_one Φ).trans (map_one ψ₀).symm
    · rw [map_mul, ihx, ihy]
      exact (map_mul ψ₀ ⟨x, hx⟩ ⟨y, hy⟩).symm
    · rw [map_inv, ih]
      exact (map_inv ψ₀ ⟨x, hx⟩).symm
  refine ⟨Φ, fun i hi => ?_, ?_⟩
  · rw [hΦ_on_M (B i) (Subgroup.subset_closure ⟨i, hB₀J hi, rfl⟩)]
    exact hkill i hi
  · rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen_top, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨FreeGroup.of j, ?_⟩
    simp only [FreeGroup.lift_apply_of, res]
    exact hΦ_on_M (FreeGroup.of j.1) (hprefix j.1 j.2)

end Schreier

/-! ## Section 3: Main refutation of MathOverflow #207226 -/

private def prefixIncl (n : ℕ) : FreeGroup (Fin n) →* FreeGroup ℕ :=
  FreeGroup.lift (fun j : Fin n => FreeGroup.of j.1)

private def prefixCast {m n : ℕ} (h : m ≤ n) : FreeGroup (Fin m) →* FreeGroup (Fin n) :=
  FreeGroup.lift (fun j : Fin m => FreeGroup.of ⟨j.1, lt_of_lt_of_le j.2 h⟩)

private lemma prefixIncl_comp_cast {m n : ℕ} (h : m ≤ n) :
    (prefixIncl n).comp (prefixCast h) = prefixIncl m := by
  apply FreeGroup.ext_hom
  intro j
  simp [prefixIncl, prefixCast]

/-- Choose a set of `Aut(A₅)`-orbit representatives on the set of epimorphisms
`FreeGroup (Fin N₀) →* A₅`. -/
private def autEquiv (N₀ : ℕ) (φ₁ φ₂ : FreeGroup (Fin N₀) →* A5) : Prop :=
  ∃ α : A5 ≃* A5, φ₂ = α.toMonoidHom.comp φ₁

private lemma exists_orbit_reps (N₀ : ℕ) :
    ∃ R : Set (FreeGroup (Fin N₀) →* A5),
      (∀ φ ∈ R, Function.Surjective φ) ∧
      (∀ φ₁ ∈ R, ∀ φ₂ ∈ R, φ₁ ≠ φ₂ → ∀ α : A5 ≃* A5, φ₂ ≠ α.toMonoidHom.comp φ₁) ∧
      (∀ ψ : FreeGroup (Fin N₀) →* A5, Function.Surjective ψ →
        ∃ φ ∈ R, ∃ α : A5 ≃* A5, ψ = α.toMonoidHom.comp φ) := by
  let Epi := {φ : FreeGroup (Fin N₀) →* A5 // Function.Surjective φ}
  let s : Setoid Epi :=
    { r := fun p q => autEquiv N₀ p.1 q.1
      iseqv :=
        { refl := fun p => ⟨MulEquiv.refl A5, by ext; rfl⟩
          symm := by
            rintro p q ⟨α, hα⟩
            refine ⟨α.symm, ?_⟩
            apply FreeGroup.ext_hom; intro j
            have hx : q.1 (FreeGroup.of j) = α (p.1 (FreeGroup.of j)) :=
              DFunLike.congr_fun hα (FreeGroup.of j)
            simp [hx]
          trans := by
            rintro p q r ⟨α, hα⟩ ⟨β, hβ⟩
            refine ⟨α.trans β, ?_⟩
            apply FreeGroup.ext_hom; intro j
            simp [hβ, hα] } }
  let rep : Quotient s → Epi := fun c => Classical.choose c.exists_rep
  have hrep : ∀ c : Quotient s, Quotient.mk s (rep c) = c := fun c =>
    Classical.choose_spec c.exists_rep
  refine ⟨{φ | ∃ c : Quotient s, (rep c).1 = φ}, ?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact (rep c).2
  · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ hne α hrel
    apply hne
    have hq : Quotient.mk s (rep c₁) = Quotient.mk s (rep c₂) :=
      Quotient.sound ⟨α, hrel⟩
    rw [hrep c₁, hrep c₂] at hq
    rw [hq]
  · intro ψ hψ
    let c : Quotient s := Quotient.mk s ⟨ψ, hψ⟩
    have hrel : s.r (rep c) ⟨ψ, hψ⟩ := Quotient.exact (hrep c)
    rcases hrel with ⟨α, hα⟩
    exact ⟨(rep c).1, ⟨c, rfl⟩, α, hα⟩

/-- Strong refutation for every finite bound `K`: there exist `H ≤ FreeGroup ℕ` and
`a ∈ FreeGroup ℕ` with `⟨H ∪ {a}⟩ = ⊤` such that for every free basis `B` of `FreeGroup ℕ`
and every `B₀ : Finset ℕ` with `B₀.card ≤ K`, even `⟨H ∪ normalClosure (B '' B₀)⟩` is a proper
subgroup of `FreeGroup ℕ`. -/
theorem exists_subgroup_no_bounded_basis_normalClosure (K : ℕ) :
    ∃ (H : Subgroup (FreeGroup ℕ)) (a : FreeGroup ℕ),
      Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {a}) = ⊤ ∧
      ∀ (B : FreeGroupBasis ℕ (FreeGroup ℕ)) (B₀ : Finset ℕ),
        B₀.card ≤ K →
        Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪
          (Subgroup.normalClosure (B '' (B₀ : Set ℕ)) : Set (FreeGroup ℕ))) ≠ ⊤ := by
  classical
  let N₀ : ℕ := 6 * K + 61
  obtain ⟨R₀, hR₀_surj, hR₀_ineq, hR₀_rep⟩ := exists_orbit_reps N₀
  -- Apply P. Hall's lemma to `R₀` on `FreeGroup (Fin N₀)` to choose the single element `a`.
  let fHom₀ : Fintype (FreeGroup (Fin N₀) →* A5) := Fintype.ofEquiv (Fin N₀ → A5) FreeGroup.lift
  let fR₀ : Fintype R₀ := @Subtype.fintype _ _ (fun _ => Classical.propDecidable _) fHom₀
  have hHall₀ : Function.Surjective (MonoidHom.pi (fun r : R₀ => r.1)) :=
    @hall_product_surjective (FreeGroup (Fin N₀)) R₀ _ (@Finite.of_fintype _ fR₀) (fun r => r.1)
      (fun r => hR₀_surj r.1 r.2)
      (fun r₁ r₂ hne => hR₀_ineq r₁.1 r₁.2 r₂.1 r₂.2 (fun h => hne (Subtype.ext h)))
  obtain ⟨w₀, hw₀⟩ := hHall₀ (fun _ : R₀ => sigmaA5)
  have hw₀_eval : ∀ φ ∈ R₀, φ w₀ = sigmaA5 := fun φ hφ => congrFun hw₀ ⟨φ, hφ⟩
  let a : FreeGroup ℕ := prefixIncl N₀ w₀
  -- Define `R∞ = {Ψ : FreeGroup ℕ →* A₅ | Ψ ∘ prefixIncl N₀ ∈ R₀}` and `H = ⋂_{Ψ ∈ R∞} Ψ⁻¹(U)`.
  let Rinf : Set (FreeGroup ℕ →* A5) := {Ψ | Ψ.comp (prefixIncl N₀) ∈ R₀}
  let H : Subgroup (FreeGroup ℕ) :=
    { carrier := {w | ∀ Ψ ∈ Rinf, Ψ w ∈ stabFour}
      one_mem' := fun Ψ _ => by rw [map_one]; exact stabFour.one_mem
      mul_mem' := fun {x y} hx hy Ψ hΨ => by
        rw [map_mul]; exact stabFour.mul_mem (hx Ψ hΨ) (hy Ψ hΨ)
      inv_mem' := fun {x} hx Ψ hΨ => by
        rw [map_inv]; exact stabFour.inv_mem (hx Ψ hΨ) }
  refine ⟨H, a, ?_, ?_⟩
  · -- Part 1: `Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {a}) = ⊤`.
    set L := Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {a})
    rw [eq_top_iff]
    suffices ∀ m : ℕ, FreeGroup.of m ∈ L by
      intro w _
      have hgen : Subgroup.closure (Set.range (FreeGroup.of : ℕ → FreeGroup ℕ)) ≤ L :=
        (Subgroup.closure_le L).mpr (by rintro _ ⟨m, rfl⟩; exact this m)
      rw [FreeGroup.closure_range_of] at hgen
      exact hgen (Subgroup.mem_top w)
    intro m
    let n : ℕ := max N₀ (m + 1)
    have hN₀n : N₀ ≤ n := le_max_left N₀ (m + 1)
    have hmn : m < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right N₀ (m + 1))
    -- Apply P. Hall's lemma to `Rn = {ψ : FreeGroup (Fin n) →* A₅ | ψ ∘ prefixCast hN₀n ∈ R₀}`.
    let Rn : Set (FreeGroup (Fin n) →* A5) := {ψ | ψ.comp (prefixCast hN₀n) ∈ R₀}
    let fHomN : Fintype (FreeGroup (Fin n) →* A5) := Fintype.ofEquiv (Fin n → A5) FreeGroup.lift
    let fRn : Fintype Rn := @Subtype.fintype _ _ (fun _ => Classical.propDecidable _) fHomN
    have hRn_surj : ∀ r : Rn, Function.Surjective r.1 := by
      intro r y
      obtain ⟨u, hu⟩ := hR₀_surj _ r.2 y
      exact ⟨prefixCast hN₀n u, hu⟩
    have hRn_ineq : ∀ r₁ r₂ : Rn, r₁ ≠ r₂ →
        ∀ α : A5 ≃* A5, r₂.1 ≠ α.toMonoidHom.comp r₁.1 := by
      intro r₁ r₂ hne α hrel
      have hres : r₂.1.comp (prefixCast hN₀n) =
          α.toMonoidHom.comp (r₁.1.comp (prefixCast hN₀n)) := by
        rw [hrel]; rfl
      by_cases heq0 : r₁.1.comp (prefixCast hN₀n) = r₂.1.comp (prefixCast hN₀n)
      · have hα_id : α = MulEquiv.refl A5 := by
          apply MulEquiv.ext; intro y
          obtain ⟨u, rfl⟩ := hR₀_surj _ r₁.2 y
          have hu : (r₂.1.comp (prefixCast hN₀n)) u =
              α ((r₁.1.comp (prefixCast hN₀n)) u) := DFunLike.congr_fun hres u
          rw [← heq0] at hu
          exact hu.symm
        apply hne
        apply Subtype.ext
        rw [hrel, hα_id]
        rfl
      · exact hR₀_ineq _ r₁.2 _ r₂.2 heq0 α hres
    let prodN : FreeGroup (Fin n) →* (Rn → A5) := MonoidHom.pi (fun r : Rn => r.1)
    have hprodN_surj : Function.Surjective prodN :=
      @hall_product_surjective (FreeGroup (Fin n)) Rn _ (@Finite.of_fintype _ fRn)
        (fun r => r.1) hRn_surj hRn_ineq
    let wn : FreeGroup (Fin n) := prefixCast hN₀n w₀
    have hwn_img : prefixIncl n wn = a := by
      change ((prefixIncl n).comp (prefixCast hN₀n)) w₀ = prefixIncl N₀ w₀
      rw [prefixIncl_comp_cast hN₀n]
    have hprodN_wn : prodN wn = fun _ : Rn => sigmaA5 := by
      funext r
      change (r.1.comp (prefixCast hN₀n)) w₀ = sigmaA5
      exact hw₀_eval (r.1.comp (prefixCast hN₀n)) r.2
    let Hn : Subgroup (FreeGroup (Fin n)) :=
      { carrier := {u | ∀ r : Rn, r.1 u ∈ stabFour}
        one_mem' := fun r => by rw [map_one]; exact stabFour.one_mem
        mul_mem' := fun {x y} hx hy r => by
          rw [map_mul]; exact stabFour.mul_mem (hx r) (hy r)
        inv_mem' := fun {x} hx r => by
          rw [map_inv]; exact stabFour.inv_mem (hx r) }
    -- Every `u ∈ Hn` maps into `H` under `prefixIncl n`.
    have hHn_to_H : ∀ u ∈ Hn, prefixIncl n u ∈ H := by
      intro u hu Ψ hΨ
      have hr : Ψ.comp (prefixIncl n) ∈ Rn := by
        change (Ψ.comp (prefixIncl n)).comp (prefixCast hN₀n) ∈ R₀
        rw [MonoidHom.comp_assoc, prefixIncl_comp_cast hN₀n]
        exact hΨ
      exact hu ⟨Ψ.comp (prefixIncl n), hr⟩
    -- And `closure (Hn ∪ {wn}) = ⊤` in `FreeGroup (Fin n)`.
    have hcl_n : Subgroup.closure ((Hn : Set (FreeGroup (Fin n))) ∪ {wn}) = ⊤ := by
      set Cn := Subgroup.closure ((Hn : Set (FreeGroup (Fin n))) ∪ {wn})
      have hmap_top : Cn.map prodN = ⊤ := by
        rw [eq_top_iff, ← @closure_pi_stabFour_union_diag_eq_top Rn (@Finite.of_fintype _ fRn),
          Subgroup.closure_le]
        rintro v (hv | rfl)
        · obtain ⟨u, rfl⟩ := hprodN_surj v
          exact ⟨u, Subgroup.subset_closure (Or.inl hv), rfl⟩
        · exact ⟨wn, Subgroup.subset_closure (Or.inr rfl), hprodN_wn⟩
      rw [eq_top_iff]
      intro g _
      have hmem : prodN g ∈ Cn.map prodN := by rw [hmap_top]; trivial
      obtain ⟨c, hcC, hcg⟩ := hmem
      have hk : g * c⁻¹ ∈ Hn := by
        intro r
        have h1 : r.1 c = r.1 g := congrFun hcg r
        rw [map_mul, map_inv, h1, mul_inv_cancel]
        exact stabFour.one_mem
      have hgc : g * c⁻¹ ∈ Cn := Subgroup.subset_closure (Or.inl hk)
      simpa using Cn.mul_mem hgc hcC
    have hsub_L : Subgroup.closure ((Hn : Set (FreeGroup (Fin n))) ∪ {wn}) ≤
        L.comap (prefixIncl n) := by
      rw [Subgroup.closure_le]
      rintro u (hu | rfl)
      · exact Subgroup.subset_closure (Or.inl (hHn_to_H u hu))
      · change prefixIncl n wn ∈ L
        rw [hwn_img]
        exact Subgroup.subset_closure (Or.inr rfl)
    rw [hcl_n] at hsub_L
    have hm_in : FreeGroup.of ⟨m, hmn⟩ ∈ L.comap (prefixIncl n) := hsub_L (Subgroup.mem_top _)
    simpa [prefixIncl] using hm_in
  · -- Part 2: For every free basis `B` and `B₀.card ≤ K`, `⟨H ∪ normalClosure (B '' B₀)⟩ ≠ ⊤`.
    intro B B₀ hB₀ htop
    obtain ⟨Φ, hkill, hsurj⟩ := exists_hom_killing_B0_surj_prefix K B B₀ hB₀
    have heq_comp : Φ.comp (prefixIncl N₀) =
        FreeGroup.lift (fun j : Fin N₀ => Φ (FreeGroup.of j.1)) := by
      apply FreeGroup.ext_hom
      intro j
      simp [prefixIncl]
    rw [← heq_comp] at hsurj
    obtain ⟨φ₀, hφ₀R, α, hα⟩ := hR₀_rep (Φ.comp (prefixIncl N₀)) hsurj
    let Ψ : FreeGroup ℕ →* A5 := α.symm.toMonoidHom.comp Φ
    have hΨ_mem : Ψ ∈ Rinf := by
      have hcomp : Ψ.comp (prefixIncl N₀) = φ₀ := by
        apply FreeGroup.ext_hom; intro j
        have hu : Φ (prefixIncl N₀ (FreeGroup.of j)) = α (φ₀ (FreeGroup.of j)) :=
          DFunLike.congr_fun hα (FreeGroup.of j)
        simp [Ψ, hu]
      change Ψ.comp (prefixIncl N₀) ∈ R₀
      rwa [hcomp]
    have hnc_le : Subgroup.normalClosure (B '' (B₀ : Set ℕ)) ≤ Ψ.ker :=
      Subgroup.normalClosure_le_normal (by
        rintro _ ⟨i, hi, rfl⟩
        change α.symm (Φ (B i)) = 1
        rw [hkill i hi, map_one])
    have hcl_le : Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪
        (Subgroup.normalClosure (B '' (B₀ : Set ℕ)) : Set (FreeGroup ℕ))) ≤
        stabFour.comap Ψ := by
      rw [Subgroup.closure_le]
      rintro w (hw | hw)
      · exact hw Ψ hΨ_mem
      · have h1 : Ψ w = 1 := hnc_le hw
        change Ψ w ∈ stabFour
        rw [h1]
        exact stabFour.one_mem
    rw [htop] at hcl_le
    have ha_in : Ψ a ∈ stabFour := hcl_le (Subgroup.mem_top a)
    have hΨa : Ψ a = sigmaA5 := by
      have hcomp : Ψ (prefixIncl N₀ w₀) = φ₀ w₀ := by
        have hu : Φ (prefixIncl N₀ w₀) = α (φ₀ w₀) := DFunLike.congr_fun hα w₀
        simp [Ψ, hu]
      exact hcomp.trans (hw₀_eval φ₀ hφ₀R)
    rw [hΨa] at ha_in
    exact sigmaA5_notMem_stabFour ha_in

/-- **Disproof of MathOverflow #207226**: there is no absolute finite constant `K` such that
every subgroup `H ≤ FreeGroup ℕ` with `⟨H ∪ {a}⟩ = ⊤` for some `a` also satisfies
`⟨H ∪ B '' B₀⟩ = ⊤` for some free basis `B` of `FreeGroup ℕ` and some `B₀` of card `≤ K`. -/
theorem mathoverflow_207226 :
    ¬ ∃ K : ℕ, ∀ H : Subgroup (FreeGroup ℕ),
      (∃ a : FreeGroup ℕ, Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {a}) = ⊤) →
        ∃ (B : FreeGroupBasis ℕ (FreeGroup ℕ)) (B₀ : Finset ℕ),
          B₀.card ≤ K ∧ Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ B '' (B₀ : Set ℕ)) = ⊤ := by
  rintro ⟨K, hK⟩
  obtain ⟨H, a, ha, hno⟩ := exists_subgroup_no_bounded_basis_normalClosure K
  obtain ⟨B, B₀, hcard, htop⟩ := hK H ⟨a, ha⟩
  apply hno B B₀ hcard
  rw [eq_top_iff, ← htop]
  exact Subgroup.closure_mono
    (Set.union_subset_union_right _ Subgroup.subset_normalClosure)

/-- **Disproof of the `K = 1` follow-up question of MathOverflow #207226**: not every subgroup
`H ≤ FreeGroup ℕ` with `⟨H ∪ {a}⟩ = ⊤` can be supplemented by a single primitive element. -/
theorem not_forall_exists_primitive_supplement :
    ¬ ∀ H : Subgroup (FreeGroup ℕ),
      (∃ a : FreeGroup ℕ, Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {a}) = ⊤) →
        ∃ (B : FreeGroupBasis ℕ (FreeGroup ℕ)) (i : ℕ),
          Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {B i}) = ⊤ := by
  intro h1
  obtain ⟨H, a, ha, hno⟩ := exists_subgroup_no_bounded_basis_normalClosure 1
  obtain ⟨B, i, htop⟩ := h1 H ⟨a, ha⟩
  apply hno B {i} (by simp)
  rw [eq_top_iff, ← htop]
  refine Subgroup.closure_mono (Set.union_subset_union_right _ ?_)
  simpa using (Subgroup.subset_normalClosure (s := B '' ({i} : Set ℕ)))

/-! ## Section 4: Sharp positive companion theorems (finite-index and normal subgroups) -/

/-- Right-multiplication Nielsen automorphism sending `of i ↦ of i * u` (when `u` is represented
by a word avoiding `i`) and fixing all other standard generators. -/
private noncomputable def nielsenRightMul (i : ℕ) (u : FreeGroup ℕ)
    (hi : ∃ L : List (ℕ × Bool), FreeGroup.mk L = u ∧ ∀ p ∈ L, p.1 ≠ i) :
    FreeGroup ℕ ≃* FreeGroup ℕ := by
  classical
  let fwd : FreeGroup ℕ →* FreeGroup ℕ :=
    FreeGroup.lift (fun n => if n = i then FreeGroup.of i * u else FreeGroup.of n)
  let bwd : FreeGroup ℕ →* FreeGroup ℕ :=
    FreeGroup.lift (fun n => if n = i then FreeGroup.of i * u⁻¹ else FreeGroup.of n)
  have hfix : ∀ (φ : FreeGroup ℕ →* FreeGroup ℕ),
      (∀ n, n ≠ i → φ (FreeGroup.of n) = FreeGroup.of n) → φ u = u := by
    intro φ hφ
    have hL : ∀ L : List (ℕ × Bool), (∀ p ∈ L, p.1 ≠ i) →
        φ (FreeGroup.mk L) = FreeGroup.mk L := by
      intro L
      induction L with
      | nil => intro _; exact map_one φ
      | cons hd tl ih =>
        intro hL
        have hne : hd.1 ≠ i := hL hd List.mem_cons_self
        rw [mk_cons_eq hd tl, map_mul, ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))]
        cases hd.2 <;> simp [hφ hd.1 hne]
    obtain ⟨L, rfl, hLi⟩ := hi
    exact hL L hLi
  have hfu : fwd u = u := hfix fwd (fun n hn => by simp [fwd, hn])
  have hbu : bwd u = u := hfix bwd (fun n hn => by simp [bwd, hn])
  refine MonoidHom.toMulEquiv fwd bwd ?_ ?_
  · apply FreeGroup.ext_hom; intro n
    by_cases hn : n = i
    · subst hn; simp [fwd, bwd, hbu]
    · simp [fwd, bwd, hn]
  · apply FreeGroup.ext_hom; intro n
    by_cases hn : n = i
    · subst hn; simp [fwd, bwd, hfu]
    · simp [fwd, bwd, hn]

private lemma word_bound (a : FreeGroup ℕ) :
    ∃ (M : ℕ) (L : List (ℕ × Bool)), FreeGroup.mk L = a ∧ ∀ p ∈ L, p.1 < M := by
  obtain ⟨L, rfl⟩ := Quot.exists_rep a
  suffices ∃ M : ℕ, ∀ p ∈ L, p.1 < M by
    rcases this with ⟨M, hM⟩
    exact ⟨M, L, rfl, hM⟩
  induction L with
  | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | cons hd tl ih =>
    rcases ih with ⟨M, hM⟩
    refine ⟨max M (hd.1 + 1), fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · exact lt_of_lt_of_le (hM p htl) (le_max_left _ _)

/-- **Positive companion 1 (finite-index subgroups)**: if `H ≤ FreeGroup ℕ` has finite index
and `⟨H ∪ {a}⟩ = ⊤` for some `a`, then `K = 1` suffices (`⟨H ∪ {B i}⟩ = ⊤` for a single
element `B i` of some free basis `B` of `FreeGroup ℕ`). -/
theorem finiteIndex_exists_primitive_supplement (H : Subgroup (FreeGroup ℕ)) [H.FiniteIndex]
    (h : ∃ a : FreeGroup ℕ, Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {a}) = ⊤) :
    ∃ (B : FreeGroupBasis ℕ (FreeGroup ℕ)) (i : ℕ),
      Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {B i}) = ⊤ := by
  rcases h with ⟨a, ha⟩
  obtain ⟨M, La, hLa, hM⟩ := word_bound a
  have hfin : Finite (FreeGroup ℕ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  -- Map `m : ℕ ↦ ((of (M + m))⁻¹ : FreeGroup ℕ ⧸ H)` and apply pigeonhole to obtain a collision
  -- `(of i) * (of j)⁻¹ ∈ H` with `i ≠ j` and `i, j ≥ M`.
  have hnot_inj : ¬ Function.Injective
      (fun m : ℕ => (((FreeGroup.of (M + m))⁻¹ : FreeGroup ℕ) : FreeGroup ℕ ⧸ H)) :=
    not_injective_infinite_finite _
  have hpair : ∃ m₁ m₂ : ℕ, m₁ ≠ m₂ ∧
      (((FreeGroup.of (M + m₁))⁻¹ : FreeGroup ℕ) : FreeGroup ℕ ⧸ H) =
        (((FreeGroup.of (M + m₂))⁻¹ : FreeGroup ℕ) : FreeGroup ℕ ⧸ H) := by
    by_contra hno
    apply hnot_inj
    intro m₁ m₂ heq
    by_contra hne
    exact hno ⟨m₁, m₂, hne, heq⟩
  obtain ⟨m₁, m₂, hne, hcoset⟩ := hpair
  let i : ℕ := M + m₁
  let j : ℕ := M + m₂
  have hij : i ≠ j := by omega
  have hhH : FreeGroup.of i * (FreeGroup.of j)⁻¹ ∈ H := by
    have hq := QuotientGroup.eq.mp hcoset
    simpa using hq
  let u : FreeGroup ℕ := (FreeGroup.of j)⁻¹ * a
  have hiu : ∃ L : List (ℕ × Bool), FreeGroup.mk L = u ∧ ∀ p ∈ L, p.1 ≠ i := by
    refine ⟨(j, false) :: La, ?_, fun p hp => ?_⟩
    · rw [mk_cons_eq, hLa]; rfl
    · rcases List.mem_cons.mp hp with rfl | hpa
      · exact hij.symm
      · have hlt : p.1 < M := hM p hpa
        omega
  let α : FreeGroup ℕ ≃* FreeGroup ℕ := nielsenRightMul i u hiu
  let B : FreeGroupBasis ℕ (FreeGroup ℕ) := FreeGroupBasis.ofRepr α.symm
  have hBi : B i = FreeGroup.of i * (FreeGroup.of j)⁻¹ * a := by
    change α (FreeGroup.of i) = _
    simp [α, nielsenRightMul, u, mul_assoc]
  refine ⟨B, i, ?_⟩
  rw [eq_top_iff, ← ha, Subgroup.closure_le]
  rintro w (hw | rfl)
  · exact Subgroup.subset_closure (Or.inl hw)
  · have h1 : FreeGroup.of i * (FreeGroup.of j)⁻¹ ∈
        Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {B i}) :=
      Subgroup.subset_closure (Or.inl hhH)
    have h2 : B i ∈ Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {B i}) :=
      Subgroup.subset_closure (Or.inr rfl)
    have h3 : (FreeGroup.of i * (FreeGroup.of j)⁻¹)⁻¹ * B i ∈
        Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {B i}) :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ h1) h2
    have hid : (FreeGroup.of i * (FreeGroup.of j)⁻¹)⁻¹ * B i = w := by
      rw [hBi, ← mul_assoc, inv_mul_cancel, one_mul]
    rwa [hid] at h3

/-- Single-generator inversion automorphism `of i ↦ (of i)⁻¹`. -/
private noncomputable def nielsenInv (i : ℕ) : FreeGroup ℕ ≃* FreeGroup ℕ := by
  classical
  let f : FreeGroup ℕ →* FreeGroup ℕ :=
    FreeGroup.lift (fun n => if n = i then (FreeGroup.of n)⁻¹ else FreeGroup.of n)
  refine MonoidHom.toMulEquiv f f ?_ ?_ <;>
  · apply FreeGroup.ext_hom; intro n
    by_cases hn : n = i <;> simp [f, hn]

/-- Euclidean-algorithm Nielsen reduction on `FreeGroup ℕ`: if `e : ℕ →*+ ℤ` sends some word
supported on `{0, ..., M - 1}` to `1`, then some automorphism `α` gives `e (α (of i)) = 1`. -/
private lemma exists_aut_of_zlin_one (M : ℕ) :
    ∀ (s : ℕ) (e : FreeGroup ℕ →* Multiplicative ℤ),
      (∑ k ∈ Finset.range M, (Multiplicative.toAdd (e (FreeGroup.of k))).natAbs = s) →
      (∃ c : Fin M → ℤ,
        ∑ k : Fin M, c k * Multiplicative.toAdd (e (FreeGroup.of k.1)) = 1) →
      ∃ (α : FreeGroup ℕ ≃* FreeGroup ℕ) (i : ℕ),
        Multiplicative.toAdd (e (α (FreeGroup.of i))) = 1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro e hs ⟨c, hc⟩
    let v : ℕ → ℤ := fun k => Multiplicative.toAdd (e (FreeGroup.of k))
    have hex_nz : ∃ k : Fin M, v k.1 ≠ 0 := by
      by_contra hall
      have h0 : (∑ k : Fin M, c k * v k.1) = 0 :=
        Finset.sum_eq_zero (fun k _ => by
          have : v k.1 = 0 := by by_contra h; exact hall ⟨k, h⟩
          rw [this, mul_zero])
      change (∑ k : Fin M, c k * v k.1) = 1 at hc
      rw [h0] at hc
      exact absurd hc (by omega)
    -- If any `k < M` has `|v k| = 1`, we finish directly (inverting `of k` if `v k = -1`).
    by_cases hunit : ∃ k : Fin M, (v k.1).natAbs = 1
    · obtain ⟨k, hk1⟩ := hunit
      have hpm : v k.1 = 1 ∨ v k.1 = -1 := Int.natAbs_eq_iff.mp hk1
      rcases hpm with h1 | hm1
      · exact ⟨MulEquiv.refl _, k.1, h1⟩
      · refine ⟨nielsenInv k.1, k.1, ?_⟩
        have hev : nielsenInv k.1 (FreeGroup.of k.1) = (FreeGroup.of k.1)⁻¹ := by
          simp [nielsenInv]
        rw [hev, map_inv, toAdd_inv]
        change -(v k.1) = 1
        omega
    -- Otherwise pick `k₀ < M` with `v k₀ ≠ 0` minimizing `|v k₀| ≥ 2`, and find `k₁ ≠ k₀`
    -- with `v k₁ ≠ 0` (since a single `|v k₀| ≥ 2` cannot divide `1`), reducing `|v k₁|`.
    obtain ⟨k₀_init, hk₀_init⟩ := hex_nz
    let posSet : Finset (Fin M) := Finset.univ.filter (fun k : Fin M => v k.1 ≠ 0)
    have hpos_ne : posSet.Nonempty := ⟨k₀_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀_init⟩⟩
    obtain ⟨k₀, hk₀_mem, hk₀_min⟩ :=
      posSet.exists_min_image (fun k : Fin M => (v k.1).natAbs) hpos_ne
    have hk₀_nz : v k₀.1 ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
    have hk₀_ge2 : 2 ≤ (v k₀.1).natAbs := by
      have hne1 : (v k₀.1).natAbs ≠ 1 := fun h => hunit ⟨k₀, h⟩
      have hpos0 : 0 < (v k₀.1).natAbs := Int.natAbs_pos.mpr hk₀_nz
      omega
    have hex_other : ∃ k₁ : Fin M, k₁ ≠ k₀ ∧ v k₁.1 ≠ 0 := by
      by_contra hno
      have hsum : (∑ k : Fin M, c k * v k.1) = c k₀ * v k₀.1 := by
        rw [Finset.sum_eq_single k₀]
        · intro k _ hne
          have h0 : v k.1 = 0 := by by_contra h; exact hno ⟨k, hne, h⟩
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      rw [hsum] at hc
      have hdvd : (v k₀.1).natAbs ∣ (1 : ℕ) := by
        have hmul := congrArg Int.natAbs hc
        rw [Int.natAbs_mul, mul_comm] at hmul
        exact ⟨(c k₀).natAbs, hmul.symm⟩
      have hle1 : (v k₀.1).natAbs ≤ 1 := Nat.le_of_dvd (by omega) hdvd
      omega
    obtain ⟨k₁, hk₁_ne, hk₁_nz⟩ := hex_other
    have hk₁_val_ne : k₁.1 ≠ k₀.1 := fun h => hk₁_ne (Fin.ext h)
    have hmin : (v k₀.1).natAbs ≤ (v k₁.1).natAbs :=
      hk₀_min k₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁_nz⟩)
    -- Choose `u = (of k₀)⁻¹` if `v k₁` and `v k₀` have the same sign, else `u = of k₀`.
    let sameSign : Bool :=
      @ite Bool (0 < v k₁.1 * v k₀.1) (Classical.propDecidable _) true false
    let u : FreeGroup ℕ := bif sameSign then (FreeGroup.of k₀.1)⁻¹ else FreeGroup.of k₀.1
    have hku : ∃ L : List (ℕ × Bool), FreeGroup.mk L = u ∧ ∀ p ∈ L, p.1 ≠ k₁.1 := by
      refine ⟨[(k₀.1, !sameSign)], ?_, fun p hp => ?_⟩
      · have hmk0 : FreeGroup.mk ([] : List (ℕ × Bool)) = 1 := rfl
        rw [mk_cons_eq, hmk0, mul_one]
        cases hss : sameSign <;> simp [u, hss]
      · rw [List.mem_singleton] at hp
        rw [hp]
        exact hk₁_val_ne.symm
    let τ : FreeGroup ℕ ≃* FreeGroup ℕ := nielsenRightMul k₁.1 u hku
    let e' : FreeGroup ℕ →* Multiplicative ℤ := e.comp τ.toMonoidHom
    let v' : ℕ → ℤ := fun k => Multiplicative.toAdd (e' (FreeGroup.of k))
    have hv'_other : ∀ k : ℕ, k ≠ k₁.1 → v' k = v k := by
      intro k hk
      change Multiplicative.toAdd (e (τ (FreeGroup.of k))) = v k
      have hτk : τ (FreeGroup.of k) = FreeGroup.of k := by simp [τ, nielsenRightMul, hk]
      rw [hτk]
    have hv'_k₁_lt : (v' k₁.1).natAbs < (v k₁.1).natAbs := by
      have hτ1 : τ (FreeGroup.of k₁.1) = FreeGroup.of k₁.1 * u := by
        simp [τ, nielsenRightMul]
      by_cases hpos : 0 < v k₁.1 * v k₀.1
      · have hss : sameSign = true := if_pos hpos
        have hv1 : v' k₁.1 = v k₁.1 - v k₀.1 := by
          change Multiplicative.toAdd (e (τ (FreeGroup.of k₁.1))) = _
          rw [hτ1]
          simp only [u, hss, cond_true, map_mul, map_inv, toAdd_mul, toAdd_inv]
          rfl
        rw [hv1]
        have hcases : (0 < v k₁.1 ∧ 0 < v k₀.1) ∨ (v k₁.1 < 0 ∧ v k₀.1 < 0) := by
          rcases lt_or_gt_of_ne hk₁_nz with h1n | h1p
          · refine Or.inr ⟨h1n, ?_⟩
            rcases lt_or_gt_of_ne hk₀_nz with h0n | h0p
            · exact h0n
            · exfalso
              exact not_lt_of_ge (le_of_lt (mul_neg_of_neg_of_pos h1n h0p)) hpos
          · refine Or.inl ⟨h1p, ?_⟩
            rcases lt_or_gt_of_ne hk₀_nz with h0n | h0p
            · exfalso
              exact not_lt_of_ge (le_of_lt (mul_neg_of_pos_of_neg h1p h0n)) hpos
            · exact h0p
        omega
      · have hss : sameSign = false := if_neg hpos
        have hv1 : v' k₁.1 = v k₁.1 + v k₀.1 := by
          change Multiplicative.toAdd (e (τ (FreeGroup.of k₁.1))) = _
          rw [hτ1]
          simp only [u, hss, cond_false, map_mul, toAdd_mul]
          rfl
        rw [hv1]
        have hcases : (0 < v k₁.1 ∧ v k₀.1 < 0) ∨ (v k₁.1 < 0 ∧ 0 < v k₀.1) := by
          rcases lt_or_gt_of_ne hk₁_nz with h1n | h1p
          · refine Or.inr ⟨h1n, ?_⟩
            rcases lt_or_gt_of_ne hk₀_nz with h0n | h0p
            · exact absurd (mul_pos_of_neg_of_neg h1n h0n) hpos
            · exact h0p
          · refine Or.inl ⟨h1p, ?_⟩
            rcases lt_or_gt_of_ne hk₀_nz with h0n | h0p
            · exact h0n
            · exact absurd (mul_pos h1p h0p) hpos
        omega
    let s' : ℕ := ∑ k ∈ Finset.range M, (v' k).natAbs
    have hs'_lt : s' < s := by
      rw [← hs]
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k₁.1, Finset.mem_range.mpr k₁.2, hv'_k₁_lt⟩
      by_cases hk : k = k₁.1
      · subst hk; exact le_of_lt hv'_k₁_lt
      · rw [hv'_other k hk]
    have hc' : ∃ c' : Fin M → ℤ, ∑ k : Fin M, c' k * v' k.1 = 1 := by
      classical
      let sign : ℤ := bif sameSign then 1 else -1
      refine ⟨fun k => if k = k₀ then c k₀ + sign * c k₁ else c k, ?_⟩
      have hv1_eq : v' k₁.1 = v k₁.1 - sign * v k₀.1 := by
        have hτ1 : τ (FreeGroup.of k₁.1) = FreeGroup.of k₁.1 * u := by
          simp [τ, nielsenRightMul]
        change Multiplicative.toAdd (e (τ (FreeGroup.of k₁.1))) = _
        rw [hτ1]
        cases hss : sameSign
        · have hu0 : u = FreeGroup.of k₀.1 := by simp [u, hss]
          have hs0 : sign = -1 := by simp [sign, hss]
          rw [hu0, hs0, map_mul, toAdd_mul, neg_one_mul, sub_neg_eq_add]
        · have hu1 : u = (FreeGroup.of k₀.1)⁻¹ := by simp [u, hss]
          have hs1 : sign = 1 := by simp [sign, hss]
          rw [hu1, hs1, map_mul, map_inv, toAdd_mul, toAdd_inv, one_mul]
          exact (sub_eq_add_neg _ _).symm
      rw [← hc]
      have hterm : ∀ k : Fin M, k ≠ k₀ → k ≠ k₁ →
          (if k = k₀ then c k₀ + sign * c k₁ else c k) * v' k.1 = c k * v k.1 := by
        intro k h0 h1
        rw [if_neg h0, hv'_other k.1 (fun h => h1 (Fin.ext h))]
      have hsplit : ∀ f : Fin M → ℤ,
          (∑ k : Fin M, f k) = f k₀ + f k₁ +
            ∑ k ∈ (Finset.univ.erase k₀).erase k₁, f k := by
        intro f
        have h1 : k₁ ∈ Finset.univ.erase k₀ :=
          Finset.mem_erase.mpr ⟨hk₁_ne, Finset.mem_univ k₁⟩
        rw [← Finset.add_sum_erase _ f (Finset.mem_univ k₀),
          ← Finset.add_sum_erase _ f h1, ← add_assoc]
      rw [hsplit (fun k => (if k = k₀ then c k₀ + sign * c k₁ else c k) * v' k.1),
        hsplit (fun k => c k * v k.1)]
      have hrest : (∑ k ∈ (Finset.univ.erase k₀).erase k₁,
          (if k = k₀ then c k₀ + sign * c k₁ else c k) * v' k.1) =
          ∑ k ∈ (Finset.univ.erase k₀).erase k₁, c k * v k.1 := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk1 : k ≠ k₁ := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        exact hterm k hk0 hk1
      rw [hrest, if_pos rfl, if_neg hk₁_ne, hv'_other k₀.1 hk₁_val_ne.symm, hv1_eq]
      have halg : (c k₀ + sign * c k₁) * v k₀.1 + c k₁ * (v k₁.1 - sign * v k₀.1) =
          c k₀ * v k₀.1 + c k₁ * v k₁.1 := by
        have hcomm : c k₁ * (sign * v k₀.1) = sign * c k₁ * v k₀.1 := by
          rw [← mul_assoc, mul_comm (c k₁) sign]
        rw [add_mul, mul_sub, hcomm, add_assoc, add_sub_left_comm, sub_self, add_zero]
      rw [halg]
    obtain ⟨β, i, hi⟩ := ih s' hs'_lt e' rfl hc'
    exact ⟨β.trans τ, i, hi⟩

/-- **Positive companion 2 (normal subgroups)**: if `H ◁ FreeGroup ℕ` is a normal subgroup and
`⟨H ∪ {a}⟩ = ⊤` for some `a`, then `K = 1` suffices (`⟨H ∪ {B i}⟩ = ⊤` for a single element
`B i` of some free basis `B` of `FreeGroup ℕ`). -/
theorem normal_exists_primitive_supplement (H : Subgroup (FreeGroup ℕ)) [H.Normal]
    (h : ∃ a : FreeGroup ℕ, Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {a}) = ⊤) :
    ∃ (B : FreeGroupBasis ℕ (FreeGroup ℕ)) (i : ℕ),
      Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {B i}) = ⊤ := by
  rcases h with ⟨a, ha⟩
  let π : FreeGroup ℕ →* FreeGroup ℕ ⧸ H := QuotientGroup.mk' H
  let abar : FreeGroup ℕ ⧸ H := π a
  have hzpow : Subgroup.zpowers abar = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
    have hw : w ∈ Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {a}) := by rw [ha]; trivial
    refine Subgroup.closure_induction
      (p := fun x _ => π x ∈ Subgroup.zpowers abar)
      (fun x hx => ?_) (by rw [map_one]; exact Subgroup.one_mem _)
      (fun x y _ _ ihx ihy => by rw [map_mul]; exact Subgroup.mul_mem _ ihx ihy)
      (fun x _ ih => by rw [map_inv]; exact Subgroup.inv_mem _ ih) hw
    rcases hx with hxH | rfl
    · have h1 : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hxH
      rw [h1]; exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers abar
  by_cases hfin : ∃ n : ℕ, 0 < n ∧ abar ^ n = 1
  · -- Finite cyclic quotient `F ⧸ H`: reduce to `finiteIndex_exists_primitive_supplement`.
    obtain ⟨n, hn_pos, hpow⟩ := hfin
    have hsurj_fin : Function.Surjective (fun k : Fin n => abar ^ (k.1 : ℕ)) := by
      intro q
      have hq : q ∈ Subgroup.zpowers abar := by rw [hzpow]; trivial
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hq
      have hmod : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by omega)
      have hlt : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z (by omega)
      refine ⟨⟨(z % (n : ℤ)).toNat, by omega⟩, ?_⟩
      have hdiv : z = (n : ℤ) * (z / (n : ℤ)) + ((z % (n : ℤ)).toNat : ℤ) := by
        have := (Int.mul_ediv_add_emod z (n : ℤ)).symm
        omega
      conv_rhs => rw [hdiv]
      rw [zpow_add, zpow_mul, zpow_natCast, hpow, one_zpow, one_mul, zpow_natCast]
    have hq_fin : Finite (FreeGroup ℕ ⧸ H) := Finite.of_surjective _ hsurj_fin
    have hfi : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact finiteIndex_exists_primitive_supplement H ⟨a, ha⟩
  · -- Torsion-free cyclic quotient `F ⧸ H ≅ ℤ`: `zpow` is a group isomorphism `ℤ ≃* F ⧸ H`.
    have hinj : Function.Injective (fun z : ℤ => abar ^ z) := by
      intro z₁ z₂ heq
      by_contra hne
      have hdiff : abar ^ (z₁ - z₂) = 1 := by
        dsimp only at heq
        rw [zpow_sub, heq, mul_inv_cancel]
      have hpos : 0 < (z₁ - z₂).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
      refine hfin ⟨(z₁ - z₂).natAbs, hpos, ?_⟩
      rcases Int.natAbs_eq (z₁ - z₂) with h1 | h1
      · rw [← zpow_natCast, ← h1, hdiff]
      · have : ((z₁ - z₂).natAbs : ℤ) = -(z₁ - z₂) := by omega
        rw [← zpow_natCast, this, zpow_neg, hdiff, inv_one]
    have hsurj : Function.Surjective (fun z : ℤ => abar ^ z) := fun q => by
      have hq : q ∈ Subgroup.zpowers abar := by rw [hzpow]; trivial
      exact Subgroup.mem_zpowers_iff.mp hq
    let isoHom : Multiplicative ℤ →* (FreeGroup ℕ ⧸ H) :=
      { toFun := fun z => abar ^ Multiplicative.toAdd z
        map_one' := zpow_zero abar
        map_mul' := fun x y => zpow_add abar (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
    let iso : Multiplicative ℤ ≃* (FreeGroup ℕ ⧸ H) :=
      MulEquiv.ofBijective isoHom
        ⟨fun x y h => Multiplicative.toAdd.injective (hinj h),
         fun q => let ⟨z, hz⟩ := hsurj q; ⟨Multiplicative.ofAdd z, hz⟩⟩
    let e : FreeGroup ℕ →* Multiplicative ℤ := iso.symm.toMonoidHom.comp π
    have hea : Multiplicative.toAdd (e a) = 1 := by
      have h1 : iso (e a) = abar := iso.apply_symm_apply abar
      have h2 : iso (Multiplicative.ofAdd 1) = abar := zpow_one abar
      exact congrArg Multiplicative.toAdd (iso.injective (h1.trans h2.symm))
    obtain ⟨M, La, hLa, hM⟩ := word_bound a
    have hex_c : ∃ c : Fin M → ℤ,
        ∑ k : Fin M, c k * Multiplicative.toAdd (e (FreeGroup.of k.1)) = 1 := by
      have hL : ∀ L : List (ℕ × Bool), (∀ p ∈ L, p.1 < M) →
          ∃ c : Fin M → ℤ,
            ∑ k : Fin M, c k * Multiplicative.toAdd (e (FreeGroup.of k.1)) =
              Multiplicative.toAdd (e (FreeGroup.mk L)) := by
        intro L
        induction L with
        | nil =>
          intro _
          have hmk0 : FreeGroup.mk ([] : List (ℕ × Bool)) = 1 := rfl
          exact ⟨0, by simp [hmk0]⟩
        | cons hd tl ih =>
          intro hL'
          obtain ⟨c₀, hc₀⟩ := ih (fun p hp => hL' p (List.mem_cons_of_mem _ hp))
          have hlt : hd.1 < M := hL' hd List.mem_cons_self
          let k₀ : Fin M := ⟨hd.1, hlt⟩
          let δ : ℤ := bif hd.2 then 1 else -1
          refine ⟨fun k => c₀ k + (if k = k₀ then δ else 0), ?_⟩
          have hhd_val : δ * Multiplicative.toAdd (e (FreeGroup.of k₀.1)) =
              Multiplicative.toAdd
                (e (bif hd.2 then FreeGroup.of hd.1 else (FreeGroup.of hd.1)⁻¹)) := by
            change (bif hd.2 then (1 : ℤ) else -1) *
                Multiplicative.toAdd (e (FreeGroup.of hd.1)) = _
            cases hd.2 <;> simp
          simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
          rw [hc₀, hhd_val, mk_cons_eq hd tl, map_mul, toAdd_mul, add_comm]
      obtain ⟨c, hc⟩ := hL La hM
      rw [hLa, hea] at hc
      exact ⟨c, hc⟩
    obtain ⟨α, i, hi⟩ := exists_aut_of_zlin_one M _ e rfl hex_c
    let B : FreeGroupBasis ℕ (FreeGroup ℕ) := FreeGroupBasis.ofRepr α.symm
    have hBi_eq : π (B i) = abar := by
      have h1 : e (B i) = Multiplicative.ofAdd 1 := by
        apply Multiplicative.toAdd.injective
        exact hi
      have h2 : π (B i) = iso (Multiplicative.ofAdd 1) := by
        simpa [e] using congrArg iso h1
      have h3 : iso (Multiplicative.ofAdd 1) = abar := zpow_one abar
      exact h2.trans h3
    have hdiff : a * (B i)⁻¹ ∈ H := by
      rw [← QuotientGroup.eq_one_iff]
      change π (a * (B i)⁻¹) = 1
      rw [map_mul, map_inv, hBi_eq, mul_inv_cancel]
    refine ⟨B, i, ?_⟩
    rw [eq_top_iff, ← ha, Subgroup.closure_le]
    rintro w (hw | hw)
    · exact Subgroup.subset_closure (Or.inl hw)
    · rw [Set.mem_singleton_iff.mp hw]
      have h1 : a * (B i)⁻¹ ∈ Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {B i}) :=
        Subgroup.subset_closure (Or.inl hdiff)
      have h2 : B i ∈ Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {B i}) :=
        Subgroup.subset_closure (Or.inr rfl)
      simpa using Subgroup.mul_mem _ h1 h2

end Mathoverflow207226

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207226.main) :=
  Mathoverflow207226.mathoverflow_207226
