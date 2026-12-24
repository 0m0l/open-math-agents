import OMAStatements.S_mo_413401

/-!
MathOverflow 413401, Question I (S. Argyros).
Compare Gonzalez and Herrera, Operators on quotient indecomposable spaces,
Proposition 1 (doi:10.5486/PMD.2001.2308).
Separate the construction problem from the subspace case of Krein-Smulian.
Positive separation of the norm spheres forces bounded decompositions
on the unit ball of the sum. Banach-Alaoglu then makes that slice compact.
All closedness conditions below are for the weak-star topology.
-/

namespace OMA.R_mo_413401_R1

/-- Construct a nonseparable predual with no weak-star closed direct sum
of two infinite-dimensional weak-star closed subspaces in its dual. -/
def H1 : Prop :=
  ∃ (𝕜 : Type) (_ : RCLike 𝕜) (E : Type) (_ : NormedAddCommGroup E)
    (_ : NormedSpace 𝕜 E) (_ : CompleteSpace E),
    ¬ TopologicalSpace.SeparableSpace E ∧
      ∀ Y Z : Submodule 𝕜 (WeakDual 𝕜 E),
        IsClosed (Y : Set (WeakDual 𝕜 E)) → IsClosed (Z : Set (WeakDual 𝕜 E)) →
        ¬ FiniteDimensional 𝕜 Y → ¬ FiniteDimensional 𝕜 Z →
        IsClosed (↑(Y ⊔ Z) : Set (WeakDual 𝕜 E)) →
        ∃ w : WeakDual 𝕜 E, w ∈ Y ∧ w ∈ Z ∧ w ≠ 0

/-- The unit ball test for weak-star closed linear subspaces. -/
def H2 : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] (S : Submodule 𝕜 (WeakDual 𝕜 E)),
    IsClosed ((S : Set (WeakDual 𝕜 E)) ∩ {x | ‖x.toStrongDual‖ ≤ 1}) →
      IsClosed (S : Set (WeakDual 𝕜 E))

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

lemma unitIn (Y : Submodule 𝕜 (WeakDual 𝕜 E)) {y : WeakDual 𝕜 E}
    (hy : y ∈ Y) (h : 0 < ‖y.toStrongDual‖) :
    ∃ u : WeakDual 𝕜 E, u ∈ Y ∧ ‖u.toStrongDual‖ = 1 ∧
      (‖y.toStrongDual‖ : 𝕜) • u.toStrongDual = y.toStrongDual := by
  let a : 𝕜 := (‖y.toStrongDual‖ : 𝕜)
  have ha : a ≠ 0 := RCLike.ofReal_ne_zero.mpr h.ne'
  refine ⟨a⁻¹ • y, Y.smul_mem _ hy, ?_, ?_⟩
  · rw [map_smul]
    exact norm_smul_inv_norm (𝕜 := 𝕜) (norm_pos_iff.mp h)
  · rw [map_smul]
    exact smul_inv_smul₀ ha _

lemma unitBound {u v y z : StrongDual 𝕜 E}
    (hv : ‖v‖ = 1) (hy : (‖y‖ : 𝕜) • u = y)
    (hz : (‖z‖ : 𝕜) • v = z) :
    ‖y‖ * ‖u - v‖ ≤ 2 * ‖y - z‖ := by
  have eq : (‖y‖ : 𝕜) • (u-v) =
      (y-z) + (((‖z‖ - ‖y‖ : ℝ) : 𝕜) • v) := by
    have hs : (((‖z‖ - ‖y‖ : ℝ) : 𝕜) • v) =
        (‖z‖ : 𝕜) • v - (‖y‖ : 𝕜) • v := by
      rw [RCLike.ofReal_sub]
      exact sub_smul (‖z‖ : 𝕜) (‖y‖ : 𝕜) v
    rw [smul_sub, hy, hs, hz]
    abel
  have h := norm_add_le (y-z) (((‖z‖ - ‖y‖ : ℝ) : 𝕜) • v)
  rw [← eq, norm_smul, RCLike.norm_coe_norm, norm_smul,
    RCLike.norm_ofReal, hv, mul_one] at h
  have h' := abs_norm_sub_norm_le z y
  rw [norm_sub_rev z y] at h'
  linarith

lemma sliceCompact (Y : Submodule 𝕜 (WeakDual 𝕜 E))
    (hY : IsClosed (Y : Set (WeakDual 𝕜 E))) (r : ℝ) :
    IsCompact {x : WeakDual 𝕜 E | ‖x.toStrongDual‖ ≤ r ∧ x ∈ Y} := by
  have h := (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) r).inter_right hY
  simpa only [Set.inter_def, Set.mem_preimage, Metric.mem_closedBall,
    dist_zero_right, SetLike.mem_coe] using h

theorem main : H1 → H2 → type_of% @OMA.S_mo_413401.main := by
  intro construct test
  obtain ⟨K, hK, X, gX, mX, cX, ns, noSum⟩ := construct
  letI : RCLike K := hK
  letI : NormedAddCommGroup X := gX
  letI : NormedSpace K X := mX
  letI : CompleteSpace X := cX
  refine ⟨K, hK, X, gX, mX, cX, ns, ?_⟩
  intro Y Z hY hZ iY iZ ε he
  by_contra sep
  let B : ℝ := 2 / ε + 1
  have b1 : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have bound (y z : WeakDual K X) (hy : y ∈ Y) (hz : z ∈ Z)
      (h : ‖y.toStrongDual - z.toStrongDual‖ ≤ 1) :
      ‖y.toStrongDual‖ ≤ B ∧ ‖z.toStrongDual‖ ≤ B+1 := by
    have rev := abs_norm_sub_norm_le y.toStrongDual z.toStrongDual
    have hr := abs_le.mp (rev.trans h)
    suffices hby : ‖y.toStrongDual‖ ≤ B from ⟨hby, by linarith⟩
    by_contra! hbig
    have py : 0 < ‖y.toStrongDual‖ := by linarith
    have pz : 0 < ‖z.toStrongDual‖ := by linarith
    obtain ⟨u, uy, nu, eu⟩ := unitIn Y hy py
    obtain ⟨v, vz, nv, ev⟩ := unitIn Z hz pz
    have low : ε ≤ ‖u.toStrongDual - v.toStrongDual‖ := by
      by_contra! hlt
      exact sep ⟨u, v, uy, vz, nu, nv, hlt⟩
    have prod := (mul_le_mul_of_nonneg_left low py.le).trans (unitBound nv eu ev)
    have upper : ‖y.toStrongDual‖ ≤ 2 / ε := (le_div_iff₀ he).mpr (by linarith)
    unfold B at hbig
    linarith
  let U := {x : WeakDual K X | ‖x.toStrongDual‖ ≤ 1}
  have closedU : IsClosed U := by
    have eq : U = WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual K X) 1 := by
      ext x
      simp [U, Metric.mem_closedBall]
    rw [eq]
    exact WeakDual.isClosed_closedBall _ _
  let A := {y : WeakDual K X | ‖y.toStrongDual‖ ≤ B ∧ y ∈ Y}
  let D := {z : WeakDual K X | ‖z.toStrongDual‖ ≤ B+1 ∧ z ∈ Z}
  let F : WeakDual K X × WeakDual K X → WeakDual K X := fun p => p.1 - p.2
  have imageClosed : IsClosed (F '' (A ×ˢ D)) := by
    have cf : Continuous F := continuous_fst.sub continuous_snd
    exact (((sliceCompact Y hY B).prod (sliceCompact Z hZ (B+1))).image cf).isClosed
  have slice : (↑(Y ⊔ Z) : Set (WeakDual K X)) ∩ U = (F '' (A ×ˢ D)) ∩ U := by
    ext x
    constructor
    · rintro ⟨hx, hx1⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      have hz' := Z.neg_mem hz
      have hdist : ‖y.toStrongDual - (-z).toStrongDual‖ ≤ 1 := by
        change ‖(y+z).toStrongDual‖ ≤ 1 at hx1
        simpa only [map_neg, sub_neg_eq_add, map_add] using hx1
      obtain ⟨by', bz'⟩ := bound y (-z) hy hz' hdist
      exact ⟨⟨(y,-z), ⟨⟨by', hy⟩, ⟨bz', hz'⟩⟩, sub_neg_eq_add y z⟩, hx1⟩
    · rintro ⟨⟨⟨y,z⟩, hp, rfl⟩, hx⟩
      refine ⟨?_, hx⟩
      change y - z ∈ Y ⊔ Z
      exact Submodule.mem_sup.mpr ⟨y, hp.1.2, -z, Z.neg_mem hp.2.2, (sub_eq_add_neg y z).symm⟩
  have cs : IsClosed (↑(Y ⊔ Z) : Set (WeakDual K X)) := by
    apply test K X (Y ⊔ Z)
    change IsClosed ((↑(Y ⊔ Z) : Set (WeakDual K X)) ∩ U)
    rw [slice]
    exact imageClosed.inter closedU
  obtain ⟨w, wy, wz, hw⟩ := noSum Y Z hY hZ iY iZ cs
  have pos : 0 < ‖w.toStrongDual‖ := by
    apply norm_pos_iff.mpr
    intro hz
    apply hw
    apply WeakDual.toStrongDual.injective
    rw [map_zero]
    exact hz
  obtain ⟨u, hu, nu, _⟩ := unitIn (Y ⊓ Z) (y := w) ⟨wy, wz⟩ pos
  exact sep ⟨u, u, hu.1, hu.2, nu, nu, by simpa using he⟩

end OMA.R_mo_413401_R1
