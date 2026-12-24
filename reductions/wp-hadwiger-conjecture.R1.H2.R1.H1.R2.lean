import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1

-- Reduction wp-hadwiger-conjecture.R1.H2.R1.H1.R2 of step wp-hadwiger-conjecture.R1.H2.R1.H1
-- Credit: @barangaroo
-- Proof: https://doi.org/10.5281/zenodo.24734429; builds on the Lean formalization of arXiv:2611.32334
-- Splits the three-dimensional centrally symmetric Hadwiger covering theorem with its
-- parallelepiped equality clause into four self-contained geometric steps under the 512 KiB file cap:
--   H1: John position and strict mean-width bound (< 3/2) for origin-symmetric non-parallelepipeds.
--   H2: Segment-free directions on S^2 are measurable with normalized spherical measure 1.
--   H3: Polytope Cauchy formula and existence of a short segment-free shadow boundary (< 12).
--   H4: Three-opposite-pair illumination and 6-homothet covering from shadow variation < 12.

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R2

open OMA.S_wp_hadwiger_conjecture Set Metric MeasureTheory
open scoped ENNReal Topology

private lemma covered_image (f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) (K : Set (Fin 3 → ℝ)) (m : ℕ)
    (h : CoveredBy K m) : CoveredBy (f '' K) m := by
  obtain ⟨s, v, hs, hcov⟩ := h
  refine ⟨s, fun i => f (v i) - s i • f 0, hs, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.1 (hcov hy)
  refine Set.mem_iUnion.2 ⟨i, f x, ⟨x, hx, rfl⟩, ?_⟩
  have hl : ∀ z : Fin 3 → ℝ, f z = f.linear z + f 0 := fun z => by simpa using (f.map_vadd 0 z)
  show s i • f x + (f (v i) - s i • f 0) = f (s i • x + v i)
  rw [hl x, hl (v i), hl (s i • x + v i), map_add, map_smul]
  module

private lemma cube_covered : CoveredBy {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} (2 ^ 3) := by
  let E : (Fin 3 → Fin 2) ≃ Fin (2 ^ 3) := finFunctionFinEquiv
  refine ⟨fun _ => 3 / 4, fun j i => ((E.symm j i : ℕ) : ℝ) / 4,
    fun _ => by norm_num, ?_⟩
  intro y hy
  let ε : Fin 3 → Fin 2 := fun i => if y i ≤ 1 / 2 then 0 else 1
  refine Set.mem_iUnion.2 ⟨E ε, fun i => (4 * y i - ((ε i : ℕ) : ℝ)) / 3, ?_, ?_⟩
  · intro i
    have h := hy i
    simp only [ε, Set.mem_Icc] at h ⊢
    split_ifs with hc <;> simp <;> constructor <;> linarith [h.1, h.2]
  · funext i
    simp only [Equiv.symm_apply_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma cube_not_covered :
    ¬ CoveredBy {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} (2 ^ 3 - 1) := by
  rintro ⟨s, v, hs, hcov⟩
  let vert : (Fin 3 → Fin 2) → (Fin 3 → ℝ) := fun ε i => ((ε i : ℕ) : ℝ)
  have hvert : ∀ ε, vert ε ∈ {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
    intro ε i
    have : (ε i : ℕ) < 2 := (ε i).isLt
    simp only [vert, Set.mem_Icc]
    exact ⟨by positivity, by exact_mod_cast (show (ε i : ℕ) ≤ 1 by omega)⟩
  choose g hg using fun ε : Fin 3 → Fin 2 => Set.mem_iUnion.1 (hcov (hvert ε))
  have hcard : Fintype.card (Fin (2 ^ 3 - 1)) < Fintype.card (Fin 3 → Fin 2) := by simp
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  obtain ⟨xa, hxa, hea⟩ := hg a
  obtain ⟨xb, hxb, heb⟩ := hg b
  rw [he] at hea
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := Function.ne_iff.mp hab
  have ea := congrFun hea k
  have eb := congrFun heb k
  simp only [vert, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ea eb
  have h1 := hxa k; have h2 := hxb k
  simp only [Set.mem_Icc] at h1 h2
  have hs0 := (hs (g b)).1; have hs1 := (hs (g b)).2
  have hak : (a k : ℕ) < 2 := (a k).isLt
  have hbk : (b k : ℕ) < 2 := (b k).isLt
  have hne : (a k : ℕ) ≠ (b k : ℕ) := fun h => hk (Fin.ext h)
  have hdiff : (((a k : ℕ) : ℝ) - ((b k : ℕ) : ℝ)) ^ 2 = 1 := by
    rcases (show (a k : ℕ) = 0 ∨ (a k : ℕ) = 1 by omega) with h | h <;>
    rcases (show (b k : ℕ) = 0 ∨ (b k : ℕ) = 1 by omega) with h' | h' <;>
    simp_all
  have hlin : (((a k : ℕ) : ℝ) - ((b k : ℕ) : ℝ)) = s (g b) * (xa k - xb k) := by
    rw [← ea, ← eb]; ring
  rw [hlin] at hdiff
  have hd : (xa k - xb k) ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hs2 : s (g b) ^ 2 < 1 := by nlinarith
  have hsq : (s (g b) * (xa k - xb k)) ^ 2 = s (g b) ^ 2 * (xa k - xb k) ^ 2 := by ring
  nlinarith [sq_nonneg (s (g b)), sq_nonneg (xa k - xb k)]

private lemma para_case (K : Set (Fin 3 → ℝ)) (hK : IsParallelepiped K) :
    CoveredBy K (2 ^ 3) ∧ ¬ CoveredBy K (2 ^ 3 - 1) := by
  obtain ⟨f, rfl⟩ := hK
  refine ⟨covered_image f _ _ cube_covered, fun h => cube_not_covered ?_⟩
  have := covered_image f.symm _ _ h
  rwa [← Set.image_comp, show (f.symm ∘ f) = id from funext f.symm_apply_apply,
    Set.image_id] at this

private lemma covered_mono (K : Set (Fin 3 → ℝ)) {m m' : ℕ} (hm : m ≤ m') (h : CoveredBy K m)
    (hK : K.Nonempty) : CoveredBy K m' := by
  obtain ⟨s, v, hs, hcov⟩ := h
  have hm0 : 0 < m := by
    obtain ⟨x, hx⟩ := hK
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 (hcov hx)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let c : Fin m' → Fin m := fun j => ⟨min j.val (m - 1), by omega⟩
  refine ⟨fun j => s (c j), fun j => v (c j), fun j => hs _, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hx)
  refine Set.mem_iUnion.2 ⟨⟨i.val, by omega⟩, ?_⟩
  have hci : c ⟨i.val, by omega⟩ = i := by
    apply Fin.ext; simp only [c]; have := i.isLt; omega
  simpa [hci] using hi

/-- H1: Every origin-symmetric compact convex body in R^3 that is not a parallelepiped
admits a linear image containing the unit ball with spherical mean width strictly below 3/2. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let σ : Measure (Metric.sphere (0 : E) 1) :=
    ((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere
  ∀ K : Set E, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ x, x ∈ K ↔ -x ∈ K) →
    (¬ ∃ (A : E ≃L[ℝ] E) (b : E), K = (fun x => A x + b) '' {x : E | ∀ i : Fin 3, |x i| ≤ 1}) →
    ∃ M : E ≃L[ℝ] E,
      Metric.closedBall (0 : E) 1 ⊆ M.symm '' K ∧
      (∫ u : Metric.sphere (0 : E) 1,
        sSup ((fun x : E => inner ℝ x u.1) '' (M.symm '' K)) ∂σ) < 3 / 2

/-- H2: For every compact convex body K in R^3, the set of directions on S^2 parallel to no
nondegenerate boundary segment of K is measurable and has normalized spherical measure 1. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let σ : Measure (Metric.sphere (0 : E) 1) :=
    ((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere
  ∀ K : Set E, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    let S := {w : Metric.sphere (0 : E) 1 |
      ∀ a ∈ frontier K, ∀ b ∈ frontier K, a ≠ b → segment ℝ a b ⊆ frontier K →
        ¬ ∃ t : ℝ, b - a = t • w.1}
    MeasurableSet S ∧ σ S = 1

/-- H3: Every origin-symmetric convex body K in R^3 containing the unit ball with full-measure
segment-free set and spherical mean width < 3/2 has a segment-free direction whose radial
shadow-boundary curve has K-variation strictly less than 12. -/
def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let σ : Measure (Metric.sphere (0 : E) 1) :=
    ((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere
  ∀ K : Set E, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ x, x ∈ K ↔ -x ∈ K) → Metric.closedBall (0 : E) 1 ⊆ K →
    (let S := {w : Metric.sphere (0 : E) 1 |
      ∀ a ∈ frontier K, ∀ b ∈ frontier K, a ≠ b → segment ℝ a b ⊆ frontier K →
        ¬ ∃ t : ℝ, b - a = t • w.1}
     MeasurableSet S ∧ σ S = 1) →
    (∫ u : Metric.sphere (0 : E) 1, sSup ((fun x : E => inner ℝ x u.1) '' K) ∂σ) < 3 / 2 →
    ∃ (w : Metric.sphere (0 : E) 1) (e1 e2 : (Submodule.span ℝ ({w.1} : Set E))ᗮ),
      (∀ a ∈ frontier K, ∀ b ∈ frontier K, a ≠ b → segment ℝ a b ⊆ frontier K →
        ¬ ∃ t : ℝ, b - a = t • w.1) ∧
      (‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ inner ℝ e1 e2 = 0) ∧
      let π := (Submodule.span ℝ ({w.1} : Set E))ᗮ.orthogonalProjectionOnto
      let γ : ℝ → E := fun θ =>
        let u := Real.cos θ • e1 + Real.sin θ • e2
        Classical.epsilon (fun x : E => x ∈ K ∧ π x = (gauge (π '' K) u)⁻¹ • u)
      (⨆ (n : ℕ) (t : Fin (n + 1) → ℝ) (_ : Monotone t)
        (_ : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 * Real.pi)),
        ∑ i : Fin n, ENNReal.ofReal (gauge K (γ (t i.succ) - γ (t i.castSucc)))) < 12

/-- H4: Every origin-symmetric convex body K in R^3 admitting a segment-free direction whose
radial shadow-boundary curve has K-variation strictly less than 12 can be covered by 6 smaller
positive homothetic copies of itself. -/
def H4 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ K : Set E, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ x, x ∈ K ↔ -x ∈ K) →
    ∀ (w : Metric.sphere (0 : E) 1) (e1 e2 : (Submodule.span ℝ ({w.1} : Set E))ᗮ),
      (∀ a ∈ frontier K, ∀ b ∈ frontier K, a ≠ b → segment ℝ a b ⊆ frontier K →
        ¬ ∃ t : ℝ, b - a = t • w.1) →
      (‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ inner ℝ e1 e2 = 0) →
      (let π := (Submodule.span ℝ ({w.1} : Set E))ᗮ.orthogonalProjectionOnto
       let γ : ℝ → E := fun θ =>
         let u := Real.cos θ • e1 + Real.sin θ • e2
         Classical.epsilon (fun x : E => x ∈ K ∧ π x = (gauge (π '' K) u)⁻¹ • u)
       (⨆ (n : ℕ) (t : Fin (n + 1) → ℝ) (_ : Monotone t)
         (_ : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 * Real.pi)),
         ∑ i : Fin n, ENNReal.ofReal (gauge K (γ (t i.succ) - γ (t i.castSucc)))) < 12) →
      ∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 6 → E),
        K ⊆ ⋃ i : Fin 6, (fun x => r • x + v i) '' K

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hadwiger_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 K hc hv hi hs
  by_cases hp : IsParallelepiped K
  · obtain ⟨h8, h7⟩ := para_case K hp
    exact ⟨h8, iff_of_true h7 hp⟩
  · obtain ⟨c, hc'⟩ := hs
    let eL : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
    let cE : EuclideanSpace ℝ (Fin 3) := eL.symm c
    let K₀ : Set (EuclideanSpace ℝ (Fin 3)) := (fun x => eL.symm x - cE) '' K
    have hK₀_comp : IsCompact K₀ :=
      hc.image (eL.symm.continuous.sub continuous_const)
    have hK₀_conv : Convex ℝ K₀ := by
      intro x hx y hy a b ha hb hab
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      refine ⟨a • x' + b • y', hv hx' hy' ha hb hab, ?_⟩
      dsimp only
      have hce : a • cE + b • cE = cE := by rw [← add_smul, hab, one_smul]
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub,
        show a • eL.symm x' + b • eL.symm y' - cE =
          a • eL.symm x' + b • eL.symm y' - (a • cE + b • cE) by rw [hce]]
      abel
    have hK₀_int : (interior K₀).Nonempty := by
      let φ : (Fin 3 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
        eL.symm.toHomeomorph.trans (Homeomorph.addRight (-cE))
      have hK₀_eq : K₀ = φ '' K := by
        ext z; simp [K₀, φ, sub_eq_add_neg]
      rw [hK₀_eq, ← φ.image_interior]
      exact hi.image φ
    have hK₀_symm : ∀ y, y ∈ K₀ ↔ -y ∈ K₀ := by
      have hmem : ∀ y, y ∈ K₀ ↔ c + eL y ∈ K := by
        intro y
        constructor
        · rintro ⟨x, hx, rfl⟩
          have : c + eL (eL.symm x - cE) = x := by
            simp only [cE, map_sub, ContinuousLinearEquiv.apply_symm_apply]; abel
          rwa [this]
        · intro h
          refine ⟨c + eL y, h, ?_⟩
          simp only [cE, map_add, ContinuousLinearEquiv.symm_apply_apply]; abel
      intro y
      rw [hmem y, hmem (-y), map_neg, ← sub_eq_add_neg]
      exact hc' (eL y)
    have hK₀_not_para :
        ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
          (b : EuclideanSpace ℝ (Fin 3)),
          K₀ = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1} := by
      rintro ⟨A, b, hAb⟩
      apply hp
      let g : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ) :=
        (LinearEquiv.smulOfNeZero ℝ (Fin 3 → ℝ) 2 two_ne_zero).toAffineEquiv.trans
          (AffineEquiv.constVAdd ℝ (Fin 3 → ℝ) (fun _ => -1))
      let f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ) :=
        g.trans (eL.symm.toLinearEquiv.toAffineEquiv.trans
          (A.toLinearEquiv.toAffineEquiv.trans
            ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (b + cE)).trans
              eL.toLinearEquiv.toAffineEquiv)))
      have hf : ∀ y : Fin 3 → ℝ,
          f y = eL (A (eL.symm ((2 : ℝ) • y + fun _ => (-1 : ℝ))) + (b + cE)) := by
        intro y
        simp only [f, g, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
          LinearEquiv.smulOfNeZero_apply, AffineEquiv.constVAdd_apply, vadd_eq_add,
          ContinuousLinearEquiv.coe_toLinearEquiv]
        rw [add_comm (fun _ => (-1 : ℝ)) ((2 : ℝ) • y), add_comm (b + cE)]
      refine ⟨f, ?_⟩
      ext y
      constructor
      · intro hy
        have hy₀ : eL.symm y - cE ∈ K₀ := ⟨y, hy, rfl⟩
        rw [hAb] at hy₀
        obtain ⟨x, hx, hxy⟩ := hy₀
        refine ⟨fun i => (x i + 1) / 2, fun i => ?_, ?_⟩
        · have := abs_le.1 (hx i)
          simp only [Set.mem_Icc]; constructor <;> linarith [this.1, this.2]
        · rw [hf]
          have hx' : eL.symm ((2 : ℝ) • (fun i => (x i + 1) / 2) + fun _ => (-1 : ℝ)) = x := by
            apply eL.injective; funext i
            rw [ContinuousLinearEquiv.apply_symm_apply]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; change 2 * ((x i + 1) / 2) + -1 = x i; ring
          rw [hx']
          have hsum : A x + (b + cE) = eL.symm y := by
            have := congrArg (fun z => z + cE) hxy
            dsimp only at this
            rw [sub_add_cancel] at this
            rw [← add_assoc, this]
          rw [hsum, ContinuousLinearEquiv.apply_symm_apply]
      · rintro ⟨x, hx, rfl⟩
        let z : Fin 3 → ℝ := (2 : ℝ) • x + fun _ => (-1 : ℝ)
        have hz : eL.symm z ∈ {u : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |u i| ≤ 1} := by
          intro i
          have hi' := hx i; simp only [Set.mem_Icc] at hi'
          have e : (eL.symm z) i = z i := congrFun (ContinuousLinearEquiv.apply_symm_apply eL z) i
          rw [e]; simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [abs_le]; constructor <;> linarith [hi'.1, hi'.2]
        have hmem₀ : A (eL.symm z) + b ∈ K₀ := by
          rw [hAb]; exact ⟨eL.symm z, hz, rfl⟩
        obtain ⟨w, hw, hweq⟩ := hmem₀
        have hw_eq : w = f x := by
          rw [hf]
          have hsum : A (eL.symm z) + (b + cE) = eL.symm w := by
            have := congrArg (fun u => u + cE) hweq
            dsimp only at this
            rw [sub_add_cancel] at this
            rw [← add_assoc, this]
          rw [show (2 : ℝ) • x + (fun _ => (-1 : ℝ)) = z from rfl, hsum,
            ContinuousLinearEquiv.apply_symm_apply]
        rwa [← hw_eq]
    obtain ⟨M, hB, hmean⟩ := h1 K₀ hK₀_comp hK₀_conv hK₀_int hK₀_symm hK₀_not_para
    let K' : Set (EuclideanSpace ℝ (Fin 3)) := M.symm '' K₀
    have hK'_comp : IsCompact K' := hK₀_comp.image M.symm.continuous
    have hK'_conv : Convex ℝ K' := hK₀_conv.linear_image M.symm.toLinearEquiv.toLinearMap
    have hK'_int : (interior K').Nonempty := by
      rw [show K' = M.symm.toHomeomorph '' K₀ from rfl, ← M.symm.toHomeomorph.image_interior]
      exact hK₀_int.image _
    have hK'_symm : ∀ y, y ∈ K' ↔ -y ∈ K' := by
      intro y
      have hk : ∀ z, z ∈ K' ↔ M z ∈ K₀ := fun z => by
        constructor
        · rintro ⟨w, hw, rfl⟩; simpa using hw
        · intro hw; exact ⟨M z, hw, by simp⟩
      rw [hk y, hk (-y), map_neg]
      exact hK₀_symm (M y)
    have hsf := h2 K' hK'_comp hK'_conv hK'_int
    obtain ⟨w, e1, e2, hw, horth, hvar⟩ :=
      h3 K' hK'_comp hK'_conv hK'_int hK'_symm hB hsf hmean
    obtain ⟨r, hr0, hr1, v, hcov'⟩ :=
      h4 K' hK'_comp hK'_conv hK'_int hK'_symm w e1 e2 hw horth hvar
    have h6 : CoveredBy K 6 := by
      refine ⟨fun _ => r, fun i => eL (M (v i)) + (1 - r) • c, fun _ => ⟨hr0, hr1⟩, ?_⟩
      intro y hy
      have hy' : M.symm (eL.symm y - cE) ∈ K' := ⟨eL.symm y - cE, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨i, z, ⟨z₀, ⟨x, hx, rfl⟩, rfl⟩, hz⟩ := Set.mem_iUnion.1 (hcov' hy')
      refine Set.mem_iUnion.2 ⟨i, x, hx, ?_⟩
      have h1 := congrArg (fun u => eL (M u)) hz
      dsimp only at h1
      simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, map_sub] at h1
      have hce : eL cE = c := ContinuousLinearEquiv.apply_symm_apply eL c
      rw [hce] at h1
      have h2 := congrArg (fun u => u + c) h1
      rw [sub_add_cancel] at h2
      rw [← h2, smul_sub, sub_smul, one_smul]
      abel
    have hne : K.Nonempty := hi.mono interior_subset
    exact ⟨covered_mono K (by norm_num) h6 hne,
      iff_of_false (fun h => h (covered_mono K (by norm_num) h6 hne)) hp⟩

end OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R2
