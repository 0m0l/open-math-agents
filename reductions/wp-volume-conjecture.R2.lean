import OMAStatements.S_wp_volume_conjecture
import Mathlib

/-!
# Dual tests for the exponential growth of reduced bracket evaluations

Quotient the real three-chains by boundaries and chains on the peripheral
torus. The quotient seminorm need not be a norm. A norming functional
still exists, even when the class has seminorm zero. Thus a single bounded
relative cocycle realizes the simplicial volume, while every such cocycle
gives a lower bound. We apply this in both directions to separate an
algebraic divisibility question from two one-sided growth estimates.
-/

namespace OMA.R_wp_volume_conjecture_R2

open OMA.S_wp_volume_conjecture CategoryTheory Filter Set
open scoped Topology

noncomputable section

variable {X : TopCat}

private def mass {ι : Type} : Seminorm ℝ (ι →₀ ℝ) where
  toFun x := x.sum fun _ a => |a|
  map_zero' := by simp
  add_le' := by
    classical
    intro x y
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_add _ (by simp),
      Finsupp.sum_of_support_subset x Finset.subset_union_left _ (by simp),
      Finsupp.sum_of_support_subset y Finset.subset_union_right _ (by simp),
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)
  neg' := by
    intro x
    simp [Finsupp.sum]
  smul' := by
    intro a x
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (by simp)]
    simp [Finsupp.sum, Finset.mul_sum, abs_mul]

/-- Dual attainment for any quotient of the finite real chains. -/
private theorem norming {ι : Type} (S : Submodule ℝ (ι →₀ ℝ)) (z : ι →₀ ℝ) :
    ∃ F : (ι →₀ ℝ) →ₗ[ℝ] ℝ, (∀ i, |F (Finsupp.single i 1)| ≤ 1) ∧
      (∀ w ∈ S, F w = 0) ∧
      sInf {v | ∃ w : ι →₀ ℝ, w - z ∈ S ∧ v = w.sum (fun _ a => |a|)} ≤ F z := by
  let _ : SeminormedAddCommGroup (ι →₀ ℝ) := mass.toAddGroupSeminorm.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (ι →₀ ℝ) := ⟨fun a x => (mass.smul' a x).le⟩
  obtain ⟨g, hg, he⟩ := exists_dual_vector'' ℝ (S.mkQ z)
  refine ⟨g.toLinearMap.comp S.mkQ, ?_, ?_, ?_⟩
  · intro i
    change |g (S.mkQ (Finsupp.single i 1))| ≤ 1
    rw [← Real.norm_eq_abs]
    refine (g.le_of_opNorm_le hg _).trans ?_
    rw [one_mul]
    refine (Submodule.Quotient.norm_mk_le S _).trans ?_
    change (Finsupp.single i (1 : ℝ)).sum (fun _ a => |a|) ≤ 1
    simp
  · intro w hw
    change g (S.mkQ w) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hw, map_zero]
  · change _ ≤ g (S.mkQ z)
    rw [he, RCLike.ofReal_real_eq_id]
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨w, hw, hlt⟩ := Submodule.Quotient.norm_mk_lt (S.mkQ z) hε
    refine le_trans (csInf_le ?_ ⟨w, (Submodule.Quotient.eq S).mp hw, rfl⟩) hlt.le
    refine ⟨0, ?_⟩
    rintro _ ⟨v, -, rfl⟩
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

private def boundaryMap : SingularChains ℝ X 4 →ₗ[ℝ] SingularChains ℝ X 3 :=
  Finsupp.linearCombination ℝ (fun σ : Simplex 4 ⟶ X =>
    ∑ i : Fin 5, Finsupp.single (SimplexCategory.toTop₀.map (SimplexCategory.δ i) ≫ σ)
      ((-1 : ℝ) ^ i.val))

private lemma boundary_apply (b : SingularChains ℝ X 4) :
    boundaryMap b = chainBoundary (n := 3) b := by
  simp only [boundaryMap, Finsupp.linearCombination_apply, chainBoundary, Finset.smul_sum,
    Finsupp.smul_single, smul_eq_mul, mul_comm]

private def peripheral (B : Set X) : Submodule ℝ (SingularChains ℝ X 3) where
  carrier := {c | SupportedIn B c}
  zero_mem' := by simp [SupportedIn]
  add_mem' := by
    intro c d hc hd σ h
    by_cases hσ : c σ = 0
    · exact hd σ (by simpa [hσ] using h)
    exact hc σ hσ
  smul_mem' := by
    intro r c hc σ h
    exact hc σ fun hz => h (by simp [hz])

private def relations (B : Set X) : Submodule ℝ (SingularChains ℝ X 3) :=
  LinearMap.range boundaryMap ⊔ peripheral B

private lemma rel_iff (B : Set X) (w z : SingularChains ℝ X 3) :
    RelativeHomologous B w z ↔ w - z ∈ relations B := by
  rw [relations, Submodule.mem_sup]
  constructor
  · rintro ⟨b, c, hc, h⟩
    exact ⟨_, ⟨b, boundary_apply b⟩, c, hc, h.symm⟩
  · rintro ⟨_, ⟨b, rfl⟩, c, hc, h⟩
    exact ⟨b, c, hc, by rw [← boundary_apply, h]⟩

private lemma single_expansion {ι : Type} (F : (ι →₀ ℝ) →ₗ[ℝ] ℝ) (w : ι →₀ ℝ) :
    F w = ∑ i ∈ w.support, w i * F (Finsupp.single i 1) := by
  calc
    F w = F (∑ i ∈ w.support, Finsupp.single i (w i)) := congrArg F w.sum_single.symm
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma dual_bound (B : Set X) (z : SingularChains ℤ X 3)
    (F : SingularChains ℝ X 3 →ₗ[ℝ] ℝ)
    (hF : ∀ σ, |F (Finsupp.single σ 1)| ≤ 1)
    (hδ : ∀ σ : Simplex 4 ⟶ X, F (chainBoundary (n := 3) (Finsupp.single σ 1)) = 0)
    (hB : ∀ σ : Simplex 3 ⟶ X, range σ ⊆ B → F (Finsupp.single σ 1) = 0) :
    F (z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)) ≤ simplicialVolume B z := by
  let u : SingularChains ℝ X 3 := z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)
  have kill : ∀ d ∈ relations B, F d = 0 := by
    intro d hd
    obtain ⟨_, ⟨b, rfl⟩, c, hc, rfl⟩ := Submodule.mem_sup.mp hd
    rw [map_add]
    have hb : (F.comp boundaryMap) b = 0 := by
      rw [single_expansion]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [LinearMap.comp_apply, boundary_apply, hδ, mul_zero]
    change F (boundaryMap b) = 0 at hb
    rw [hb, zero_add, single_expansion]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    rw [hB σ (hc σ (Finsupp.mem_support_iff.mp hσ)), mul_zero]
  unfold simplicialVolume
  apply le_csInf
  · exact ⟨_, u, (rel_iff B u u).mpr (by simp), rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  have h := kill _ ((rel_iff B w u).mp hw)
  rw [map_sub, sub_eq_zero] at h
  change F u ≤ _
  rw [← h, single_expansion]
  refine Finset.sum_le_sum fun σ _ => ?_
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hF σ))

private lemma dual_attained (B : Set X) (z : SingularChains ℤ X 3) :
    ∃ F : SingularChains ℝ X 3 →ₗ[ℝ] ℝ,
      (∀ σ, |F (Finsupp.single σ 1)| ≤ 1) ∧
      (∀ σ : Simplex 4 ⟶ X, F (chainBoundary (n := 3) (Finsupp.single σ 1)) = 0) ∧
      (∀ σ : Simplex 3 ⟶ X, range σ ⊆ B → F (Finsupp.single σ 1) = 0) ∧
      F (z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)) = simplicialVolume B z := by
  let u : SingularChains ℝ X 3 := z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)
  obtain ⟨F, hf, hk, he⟩ := norming (relations B) u
  have hδ : ∀ σ : Simplex 4 ⟶ X, F (chainBoundary (n := 3) (Finsupp.single σ 1)) = 0 := by
    intro σ
    exact hk _ (Submodule.mem_sup_left ⟨_, boundary_apply _⟩)
  have hB : ∀ σ : Simplex 3 ⟶ X, range σ ⊆ B → F (Finsupp.single σ 1) = 0 := by
    intro σ hσ
    apply hk
    apply Submodule.mem_sup_right
    intro τ hτ
    by_cases h : σ = τ
    · exact h ▸ hσ
    exact (hτ (Finsupp.single_eq_of_ne (Ne.symm h))).elim
  refine ⟨F, hf, hδ, hB, le_antisymm (dual_bound B z F hf hδ hB) ?_⟩
  simpa only [simplicialVolume, rel_iff, u] using he

/-- The elementary tangent bound for log suffices for the sign of the scale. -/
private lemma tetra_nonneg : 0 ≤ regularIdealTetrahedronVolume := by
  unfold regularIdealTetrahedronVolume
  apply mul_nonneg_of_nonpos_of_nonpos (by norm_num)
  by_cases hi : IntervalIntegrable (fun t => Real.log (2 * Real.sin t))
      MeasureTheory.volume 0 (Real.pi / 3)
  · have hs : IntervalIntegrable (fun t => 2 * Real.sin t)
        MeasureTheory.volume 0 (Real.pi / 3) :=
      (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
    have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ))
        MeasureTheory.volume 0 (Real.pi / 3) := intervalIntegrable_const
    have h := intervalIntegral.integral_mono_on_of_le_Ioo (by positivity) hi (hs.sub hc)
      (fun t ht => Real.log_le_sub_one_of_pos (mul_pos (by norm_num)
        (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))))
    refine h.trans ?_
    change (∫ t in (0 : ℝ)..Real.pi / 3, 2 * Real.sin t - 1) ≤ 0
    rw [intervalIntegral.integral_sub hs hc, intervalIntegral.integral_const_mul,
      integral_sin, Real.cos_zero, Real.cos_pi_div_three, intervalIntegral.integral_const,
      smul_eq_mul]
    linarith [Real.pi_gt_three]
  · rw [intervalIntegral.integral_undef hi]

/-- Divisibility in the Laurent polynomial ring, before specialization. -/
def H1 : Prop :=
  ∀ (strands : ℕ) (word : Word), 0 < strands →
    (∀ crossing ∈ word, crossing.1 + 1 < strands) →
    ∀ tube : TubeDomain → Sphere, Topology.IsOpenEmbedding tube →
      coreImage tube = braidClosure strands word →
    ∀ n : ℕ, decoratedBracket 1 [] (n + 2) ∣ decoratedBracket strands word (n + 2)

/-- Any fixed bounded relative cocycle gives an eventual lower estimate. -/
def H2 : Prop :=
  ∀ (strands : ℕ) (word : Word), 0 < strands →
    (∀ crossing ∈ word, crossing.1 + 1 < strands) →
    ∀ tube : TubeDomain → Sphere, Topology.IsOpenEmbedding tube →
      coreImage tube = braidClosure strands word →
    let X := TopCat.of (Exterior tube)
    ∀ z : SingularChains ℤ X 3, IsFundamental (exteriorBoundary tube) z →
    ∀ J : ℕ → Laurent, (∀ n, IsReducedJones strands word (n + 2) (J n)) →
    ∀ F : SingularChains ℝ X 3 →ₗ[ℝ] ℝ,
      (∀ σ, |F (Finsupp.single σ 1)| ≤ 1) →
      (∀ σ : Simplex 4 ⟶ X, F (chainBoundary (n := 3) (Finsupp.single σ 1)) = 0) →
      (∀ σ : Simplex 3 ⟶ X, range σ ⊆ exteriorBoundary tube → F (Finsupp.single σ 1) = 0) →
      ∀ r : ℝ, r < Real.exp (regularIdealTetrahedronVolume *
        F (z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)) / (2 * Real.pi)) →
        ∀ᶠ n in atTop, r < jonesGrowth (J n) (n + 2)

/-- A growth threshold reached infinitely often has a dual certificate.
The certificate is allowed to depend on the threshold. -/
def H3 : Prop :=
  ∀ (strands : ℕ) (word : Word), 0 < strands →
    (∀ crossing ∈ word, crossing.1 + 1 < strands) →
    ∀ tube : TubeDomain → Sphere, Topology.IsOpenEmbedding tube →
      coreImage tube = braidClosure strands word →
    let X := TopCat.of (Exterior tube)
    ∀ z : SingularChains ℤ X 3, IsFundamental (exteriorBoundary tube) z →
    ∀ J : ℕ → Laurent, (∀ n, IsReducedJones strands word (n + 2) (J n)) →
    ∀ r : ℝ, (∃ᶠ n in atTop, r ≤ jonesGrowth (J n) (n + 2)) →
    ∃ F : SingularChains ℝ X 3 →ₗ[ℝ] ℝ,
      (∀ σ, |F (Finsupp.single σ 1)| ≤ 1) ∧
      (∀ σ : Simplex 4 ⟶ X, F (chainBoundary (n := 3) (Finsupp.single σ 1)) = 0) ∧
      (∀ σ : Simplex 3 ⟶ X, range σ ⊆ exteriorBoundary tube → F (Finsupp.single σ 1) = 0) ∧
      r ≤ Real.exp (regularIdealTetrahedronVolume *
        F (z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)) / (2 * Real.pi))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_volume_conjecture.main := by
  intro hdiv hlo hhi s w hs hw t ht he z hz
  choose J hj using hdiv s w hs hw t ht he
  have hJ : ∀ n, IsReducedJones s w (n + 2) (J n) := fun n =>
    (hj n).trans (mul_comm _ _)
  refine ⟨J, hJ, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro r hr
    obtain ⟨F, hf, hd, hb, hval⟩ := dual_attained (exteriorBoundary t) z
    exact hlo s w hs hw t ht he z hz J hJ F hf hd hb r (by rw [hval]; exact hr)
  · intro r hr
    by_contra hn
    have hfreq : ∃ᶠ n in atTop, r ≤ jonesGrowth (J n) (n + 2) := by
      intro h
      exact hn (h.mono fun _ hlt => lt_of_not_ge hlt)
    obtain ⟨F, hf, hd, hb, hcert⟩ := hhi s w hs hw t ht he z hz J hJ r hfreq
    exact hr.not_ge (hcert.trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (dual_bound (exteriorBoundary t) z F hf hd hb) tetra_nonneg) (by positivity))))

end

end OMA.R_wp_volume_conjecture_R2
