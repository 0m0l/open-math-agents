import OMAReductions.R_mo_320069_R2
import Mathlib

open OMA.S_mo_320069 OMA.R_mo_320069_R2 RealInnerProductSpace EuclideanGeometry

namespace OMA.Solution_mo_320069_R2_H1

private lemma inversion_sub_eq {d : ℕ} (u z : E d) :
    inversion u 1 z - u = (‖z - u‖ ^ 2)⁻¹ • (z - u) := by
  rw [inversion_def]
  simp only [vadd_eq_add, vsub_eq_sub, add_sub_cancel_right, dist_eq_norm, one_div, inv_pow]

private lemma inner_inversion_sub_eq {d : ℕ} (c u z : E d) :
    ⟪c, inversion u 1 z - u⟫ = (‖z - u‖ ^ 2)⁻¹ * ⟪c, z - u⟫ := by
  rw [inversion_sub_eq, real_inner_smul_right]

private lemma inner_self_inversion_sub {d : ℕ} {u z : E d} (hnorm : ‖z‖ = ‖u‖) (hne : z ≠ u) :
    ⟪u, inversion u 1 z - u⟫ = -(1 / 2 : ℝ) := by
  have hpos : ‖z - u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hsq : ‖z - u‖ ^ 2 = -2 * ⟪u, z - u⟫ := by
    have h1 := norm_sub_sq_real z u
    rw [hnorm, real_inner_comm u z] at h1
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  rw [inner_inversion_sub_eq]
  have h2 : ⟪u, z - u⟫ = -(1 / 2 : ℝ) * ‖z - u‖ ^ 2 := by linarith
  rw [h2, mul_left_comm, inv_mul_cancel₀ hpos, mul_one]

private lemma inversion_sub_injective {d : ℕ} (u : E d) :
    Function.Injective (fun z : E d => inversion u 1 z - u) := by
  intro x y h
  have h1 : inversion u 1 x = inversion u 1 y := sub_left_inj.mp h
  have h2 := congrArg (inversion u 1) h1
  simpa [inversion_inversion u one_ne_zero] using h2

private lemma mem_N_of_hull {d : ℕ} {V : Finset (E d)} {u : E d} {N : Set (E d)}
    (hN : N ⊆ {w | w ∈ V ∧ w ≠ u})
    (hHull : ∀ w ∈ V, w ≠ u → inversion u 1 w ∈ convexHull ℝ (inversion u 1 '' N)) :
    ∀ w, IsEdge V u w → w ∈ N := by
  intro w hEdge
  obtain ⟨_, hwV, huw, c, hc_eq, hc_lt⟩ := hEdge
  by_contra hwN
  let H : Set (E d) := {p | ⟪c, p - u⟫ < 0}
  have hH_conv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change ⟪c, (a • x + b • y) - u⟫ < 0
    have hlin : (a • x + b • y) - u = a • (x - u) + b • (y - u) := by
      have hu1 : u = a • u + b • u := by rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hu1]
      module
    rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    change ⟪c, x - u⟫ < 0 at hx
    change ⟪c, y - u⟫ < 0 at hy
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · nlinarith
    · nlinarith
  have hsub : inversion u 1 '' N ⊆ H := by
    rintro _ ⟨z, hzN, rfl⟩
    have hzV : z ∈ V := (hN hzN).1
    have hzu : z ≠ u := (hN hzN).2
    have hzw : z ≠ w := fun h => hwN (h ▸ hzN)
    change ⟪c, inversion u 1 z - u⟫ < 0
    rw [inner_inversion_sub_eq]
    have hpos : 0 < (‖z - u‖ ^ 2)⁻¹ :=
      inv_pos.mpr (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzu)) 2)
    have hneg : ⟪c, z - u⟫ < 0 := by
      rw [inner_sub_right]
      linarith [hc_lt z hzV hzu hzw]
    exact mul_neg_of_pos_of_neg hpos hneg
  have hmem : inversion u 1 w ∈ H :=
    convexHull_min hsub hH_conv (hHull w hwV huw.symm)
  change ⟪c, inversion u 1 w - u⟫ < 0 at hmem
  rw [inner_inversion_sub_eq, inner_sub_right, hc_eq, sub_self, mul_zero] at hmem
  exact lt_irrefl 0 hmem

private lemma exists_unique_max_not_mem {d : ℕ} {S : Finset (E d)} (hS : S.Nonempty)
    {u : E d} {N : Set (E d)}
    (ha0 : ∃ a : E d, ∀ z ∈ S.filter (fun z => ⟪a, inversion u 1 z - u⟫ =
        S.sup' hS (fun x => ⟪a, inversion u 1 x - u⟫)), z ∉ N) :
    ∃ a : E d, ∃ w₁ ∈ S, w₁ ∉ N ∧
      ∀ z ∈ S, z ≠ w₁ → ⟪a, inversion u 1 z - u⟫ < ⟪a, inversion u 1 w₁ - u⟫ := by
  classical
  let M : E d → ℝ := fun a => S.sup' hS (fun x => ⟪a, inversion u 1 x - u⟫)
  let F : E d → Finset (E d) := fun a => S.filter (fun z => ⟪a, inversion u 1 z - u⟫ = M a)
  suffices h : ∀ k : ℕ, ∀ a : E d, (F a).card = k → (∀ z ∈ F a, z ∉ N) →
      ∃ a' : E d, ∃ w₁ ∈ S, w₁ ∉ N ∧
        ∀ z ∈ S, z ≠ w₁ → ⟪a', inversion u 1 z - u⟫ < ⟪a', inversion u 1 w₁ - u⟫ by
    obtain ⟨a, ha⟩ := ha0
    exact h (F a).card a rfl ha
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a hcard hFN
    obtain ⟨w₀, hw₀S, hw₀M⟩ := Finset.exists_mem_eq_sup' hS (fun x => ⟪a, inversion u 1 x - u⟫)
    have hw₀F : w₀ ∈ F a := Finset.mem_filter.mpr ⟨hw₀S, hw₀M.symm⟩
    by_cases hle : (F a).card ≤ 1
    · refine ⟨a, w₀, hw₀S, hFN w₀ hw₀F, ?_⟩
      intro z hzS hzw₀
      have hle_z : ⟪a, inversion u 1 z - u⟫ ≤ M a := Finset.le_sup' (fun x => ⟪a, inversion u 1 x - u⟫) hzS
      have hne_z : ⟪a, inversion u 1 z - u⟫ ≠ M a := by
        intro heq
        have hzF : z ∈ F a := Finset.mem_filter.mpr ⟨hzS, heq⟩
        exact hzw₀ (Finset.card_le_one.mp hle z hzF w₀ hw₀F)
      exact lt_of_le_of_ne (hle_z.trans_eq hw₀M) (by rwa [← hw₀M])
    · have hgt : 1 < (F a).card := Nat.lt_of_not_ge hle
      obtain ⟨w₁, hw₁F, w₂, hw₂F, hw₁₂⟩ := Finset.one_lt_card.mp hgt
      have hw₁S : w₁ ∈ S := (Finset.mem_filter.mp hw₁F).1
      have hw₁eq : ⟪a, inversion u 1 w₁ - u⟫ = M a := (Finset.mem_filter.mp hw₁F).2
      have hw₂eq : ⟪a, inversion u 1 w₂ - u⟫ = M a := (Finset.mem_filter.mp hw₂F).2
      let b : E d := (inversion u 1 w₁ - u) - (inversion u 1 w₂ - u)
      have hb_ne : b ≠ 0 := sub_ne_zero.mpr (fun heq => hw₁₂ (inversion_sub_injective u heq))
      have hb_pos : 0 < ⟪b, b⟫ := by
        rw [real_inner_self_eq_norm_sq]
        exact pow_pos (norm_pos_iff.mpr hb_ne) 2
      have hb_lt : ⟪b, inversion u 1 w₂ - u⟫ < ⟪b, inversion u 1 w₁ - u⟫ := by
        have : ⟪b, inversion u 1 w₁ - u⟫ - ⟪b, inversion u 1 w₂ - u⟫ = ⟪b, b⟫ := by
          rw [← inner_sub_right]
        linarith
      let T : Finset (E d) := S \ F a
      have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ T,
          ε * |⟪b, (inversion u 1 w₁ - u) - (inversion u 1 z - u)⟫| <
            M a - ⟪a, inversion u 1 z - u⟫ := by
        by_cases hT : T.Nonempty
        · let g : E d → ℝ := fun z =>
            (M a - ⟪a, inversion u 1 z - u⟫) /
              (|⟪b, (inversion u 1 w₁ - u) - (inversion u 1 z - u)⟫| + 1)
          let r : ℝ := T.inf' hT g
          have hr_pos : 0 < r := by
            rw [Finset.lt_inf'_iff]
            intro z hzT
            have hzS : z ∈ S := (Finset.mem_sdiff.mp hzT).1
            have hzNF : z ∉ F a := (Finset.mem_sdiff.mp hzT).2
            have hle_z : ⟪a, inversion u 1 z - u⟫ ≤ M a :=
              Finset.le_sup' (fun x => ⟪a, inversion u 1 x - u⟫) hzS
            have hne_z : ⟪a, inversion u 1 z - u⟫ ≠ M a :=
              fun heq => hzNF (Finset.mem_filter.mpr ⟨hzS, heq⟩)
            have hnum : 0 < M a - ⟪a, inversion u 1 z - u⟫ :=
              sub_pos.mpr (lt_of_le_of_ne hle_z hne_z)
            have hden : 0 < |⟪b, (inversion u 1 w₁ - u) - (inversion u 1 z - u)⟫| + 1 := by
              linarith [abs_nonneg ⟪b, (inversion u 1 w₁ - u) - (inversion u 1 z - u)⟫]
            exact div_pos hnum hden
          refine ⟨r / 2, half_pos hr_pos, ?_⟩
          intro z hzT
          have hden : 0 < |⟪b, (inversion u 1 w₁ - u) - (inversion u 1 z - u)⟫| + 1 := by
            linarith [abs_nonneg ⟪b, (inversion u 1 w₁ - u) - (inversion u 1 z - u)⟫]
          have hle_g : r ≤ g z := Finset.inf'_le g hzT
          have hlt_g : r / 2 < g z := lt_of_lt_of_le (half_lt_self hr_pos) hle_g
          have hmul : (r / 2) * (|⟪b, (inversion u 1 w₁ - u) - (inversion u 1 z - u)⟫| + 1) <
              M a - ⟪a, inversion u 1 z - u⟫ := (lt_div_iff₀ hden).mp hlt_g
          have hhalf : 0 < r / 2 := half_pos hr_pos
          linarith
        · refine ⟨1, zero_lt_one, ?_⟩
          intro z hzT
          exact False.elim (hT ⟨z, hzT⟩)
      obtain ⟨ε, hε_pos, hε_bound⟩ := hε_ex
      let a' : E d := a + ε • b
      have hF'_sub : F a' ⊆ (F a).erase w₂ := by
        intro z hzF'
        have hzS : z ∈ S := (Finset.mem_filter.mp hzF').1
        have hzeq : ⟪a', inversion u 1 z - u⟫ = M a' := (Finset.mem_filter.mp hzF').2
        have hw₁_le : ⟪a', inversion u 1 w₁ - u⟫ ≤ ⟪a', inversion u 1 z - u⟫ := by
          rw [hzeq]
          exact Finset.le_sup' (fun x => ⟪a', inversion u 1 x - u⟫) hw₁S
        have hzF : z ∈ F a := by
          by_contra hzNF
          have hzT : z ∈ T := Finset.mem_sdiff.mpr ⟨hzS, hzNF⟩
          have hdiff : ⟪a', inversion u 1 w₁ - u⟫ - ⟪a', inversion u 1 z - u⟫ =
              (M a - ⟪a, inversion u 1 z - u⟫) +
                ε * ⟪b, (inversion u 1 w₁ - u) - (inversion u 1 z - u)⟫ := by
            rw [inner_sub_right b (inversion u 1 w₁ - u) (inversion u 1 z - u)]
            simp only [a', inner_add_left, real_inner_smul_left, hw₁eq]
            ring
          have habs : -|⟪b, (inversion u 1 w₁ - u) - (inversion u 1 z - u)⟫| ≤
              ⟪b, (inversion u 1 w₁ - u) - (inversion u 1 z - u)⟫ := neg_abs_le _
          have hbound := hε_bound z hzT
          nlinarith
        have hzw₂ : z ≠ w₂ := by
          intro heq
          rw [heq] at hw₁_le
          have h1 : ⟪a', inversion u 1 w₁ - u⟫ = M a + ε * ⟪b, inversion u 1 w₁ - u⟫ := by
            simp only [a', inner_add_left, real_inner_smul_left, hw₁eq]
          have h2 : ⟪a', inversion u 1 w₂ - u⟫ = M a + ε * ⟪b, inversion u 1 w₂ - u⟫ := by
            simp only [a', inner_add_left, real_inner_smul_left, hw₂eq]
          nlinarith
        exact Finset.mem_erase.mpr ⟨hzw₂, hzF⟩
      have hlt_card : (F a').card < k := by
        rw [← hcard]
        exact lt_of_le_of_lt (Finset.card_le_card hF'_sub) (Finset.card_erase_lt_of_mem hw₂F)
      have hF'N : ∀ z ∈ F a', z ∉ N := fun z hz => hFN z (Finset.mem_of_mem_erase (hF'_sub hz))
      exact ih (F a').card hlt_card a' rfl hF'N

private lemma hull_of_mem_N {d : ℕ} {V : Finset (E d)} {u : E d} (huV : u ∈ V)
    (hnorm : ∀ w ∈ V, ‖w‖ = ‖u‖) {N : Set (E d)} (hN : N ⊆ {w | w ∈ V ∧ w ≠ u})
    (hEdgeN : ∀ w, IsEdge V u w → w ∈ N) :
    ∀ w ∈ V, w ≠ u → inversion u 1 w ∈ convexHull ℝ (inversion u 1 '' N) := by
  classical
  intro w₀ hw₀V hw₀u
  by_contra hp₀
  let K : Set (E d) := convexHull ℝ (inversion u 1 '' N)
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hN_fin : N.Finite := V.finite_toSet.subset (fun z hz => (hN hz).1)
  have hK_comp : IsCompact K := (hN_fin.image (inversion u 1)).isCompact_convexHull ℝ
  obtain ⟨f, s₁, s₂, hfs₁, hs₁₂, hs₂f⟩ :=
    geometric_hahn_banach_compact_closed hK_conv hK_comp (convex_singleton _)
      isClosed_singleton (Set.disjoint_singleton_right.mpr hp₀)
  let a : E d := (InnerProductSpace.toDual ℝ (E d)).symm f
  have hf_eq : ∀ x : E d, f x = ⟪a, x⟫ := by
    intro x
    rw [← InnerProductSpace.toDual_apply_apply]
    simp [a]
  let S : Finset (E d) := V.erase u
  have hw₀S : w₀ ∈ S := Finset.mem_erase.mpr ⟨hw₀u, hw₀V⟩
  have hS : S.Nonempty := ⟨w₀, hw₀S⟩
  have hFa_disj : ∀ z ∈ S.filter (fun z => ⟪a, inversion u 1 z - u⟫ =
      S.sup' hS (fun x => ⟪a, inversion u 1 x - u⟫)), z ∉ N := by
    intro z hzF hzN
    have hzeq : ⟪a, inversion u 1 z - u⟫ = S.sup' hS (fun x => ⟪a, inversion u 1 x - u⟫) :=
      (Finset.mem_filter.mp hzF).2
    have hle : ⟪a, inversion u 1 w₀ - u⟫ ≤ ⟪a, inversion u 1 z - u⟫ := by
      rw [hzeq]
      exact Finset.le_sup' (fun x => ⟪a, inversion u 1 x - u⟫) hw₀S
    have hzK : inversion u 1 z ∈ K := subset_convexHull ℝ _ ⟨z, hzN, rfl⟩
    have h1 : ⟪a, inversion u 1 z⟫ < s₁ := by simpa [hf_eq] using hfs₁ _ hzK
    have h2 : s₂ < ⟪a, inversion u 1 w₀⟫ := by simpa [hf_eq] using hs₂f _ (Set.mem_singleton _)
    rw [inner_sub_right, inner_sub_right] at hle
    linarith
  obtain ⟨a', w₁, hw₁S, hw₁N, hstrict⟩ := exists_unique_max_not_mem hS ⟨a, hFa_disj⟩
  have hw₁u : w₁ ≠ u := (Finset.mem_erase.mp hw₁S).1
  have hw₁V : w₁ ∈ V := (Finset.mem_erase.mp hw₁S).2
  let c : E d := a' + (2 * ⟪a', inversion u 1 w₁ - u⟫) • u
  have hc_inv : ∀ z ∈ S,
      ⟪c, inversion u 1 z - u⟫ = ⟪a', inversion u 1 z - u⟫ - ⟪a', inversion u 1 w₁ - u⟫ := by
    intro z hzS
    have hzu : z ≠ u := (Finset.mem_erase.mp hzS).1
    have hzV : z ∈ V := (Finset.mem_erase.mp hzS).2
    simp only [c, inner_add_left, real_inner_smul_left]
    rw [inner_self_inversion_sub (hnorm z hzV) hzu]
    ring
  have hEdge : IsEdge V u w₁ := by
    refine ⟨huV, hw₁V, hw₁u.symm, c, ?_, ?_⟩
    · have h0 : ⟪c, inversion u 1 w₁ - u⟫ = 0 := by
        rw [hc_inv w₁ hw₁S, sub_self]
      rw [inner_inversion_sub_eq] at h0
      have hpos : (‖w₁ - u‖ ^ 2)⁻¹ ≠ 0 :=
        inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw₁u)))
      have hsub0 : ⟪c, w₁ - u⟫ = 0 := (mul_eq_zero.mp h0).resolve_left hpos
      rw [inner_sub_right] at hsub0
      linarith
    · intro z hzV hzu hzw₁
      have hzS : z ∈ S := Finset.mem_erase.mpr ⟨hzu, hzV⟩
      have hneg : ⟪c, inversion u 1 z - u⟫ < 0 := by
        rw [hc_inv z hzS]
        linarith [hstrict z hzS hzw₁]
      rw [inner_inversion_sub_eq] at hneg
      have hpos : 0 < (‖z - u‖ ^ 2)⁻¹ :=
        inv_pos.mpr (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzu)) 2)
      have hsub_neg : ⟪c, z - u⟫ < 0 := by nlinarith
      rw [inner_sub_right] at hsub_neg
      linarith
  exact hw₁N (hEdgeN w₁ hEdge)

end OMA.Solution_mo_320069_R2_H1

theorem OMA.solution : OMA.R_mo_320069_R2.H1 := by
  intro d V u huV hnorm N hN
  exact ⟨OMA.Solution_mo_320069_R2_H1.hull_of_mem_N huV hnorm hN,
    OMA.Solution_mo_320069_R2_H1.mem_N_of_hull hN⟩
