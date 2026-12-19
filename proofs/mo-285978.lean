import OMAStatements.S_mo_285978
import Mathlib

namespace OMA.MO285978

open OMA.S_mo_285978

theorem closedZ : IsClosed Z := by
  have h : Z = {p : ℕ × ℝ | p.2 = level p.1} := by
    ext ⟨n, x⟩
    constructor
    · rintro ⟨k, hk⟩
      have h1 : k = n := congrArg Prod.fst hk
      have h2 : level k = x := congrArg Prod.snd hk
      show x = level n
      rw [← h2, h1]
    · intro hx
      have hx' : x = level n := hx
      refine ⟨n, ?_⟩
      show (n, level n) = (n, x)
      rw [hx']
  rw [h]
  have hc : Continuous (fun p : ℕ × ℝ => level p.1) :=
    (continuous_of_discreteTopology : Continuous level).comp continuous_fst
  exact isClosed_eq continuous_snd hc

theorem sq_inj (a b : ℕ) (h : a ^ 2 = b ^ 2) : a = b := by
  have h1 : a * a = b * b := by
    have e1 : a ^ 2 = a * a := by ring
    have e2 : b ^ 2 = b * b := by ring
    rw [← e1, ← e2]
    exact h
  exact Nat.mul_self_inj.mp h1

theorem fst_inj : Function.Injective (fun z : Z => z.1.1) := by
  rintro ⟨_, ⟨k, rfl⟩⟩ ⟨_, ⟨k', rfl⟩⟩ h
  have h' : k = k' := h
  subst h'
  rfl

noncomputable def e (z : Z) : ℝ := ((z.1.1 : ℕ) : ℝ) ^ 2

theorem e_inj : Function.Injective e := by
  intro z z' h
  apply fst_inj
  show z.1.1 = z'.1.1
  have h2 : ((z.1.1 : ℕ) : ℝ) ^ 2 = ((z'.1.1 : ℕ) : ℝ) ^ 2 := h
  have h3 : z.1.1 ^ 2 = z'.1.1 ^ 2 := by exact_mod_cast h2
  exact sq_inj _ _ h3

noncomputable def d : MetricSpace Z := MetricSpace.induced e e_inj inferInstance

theorem d_dist (z z' : Z) : @dist Z d.toDist z z' = |e z - e z'| := Real.dist_eq (e z) (e z')

theorem d_sep : Pairwise (fun z z' : Z => (1 : ℝ) ≤ @dist Z d.toDist z z') := by
  intro z z' hne
  show (1 : ℝ) ≤ @dist Z d.toDist z z'
  rw [d_dist]
  have hk : z.1.1 ≠ z'.1.1 := fun h => hne (fst_inj h)
  have h1 : ((z.1.1 : ℤ)) ^ 2 - ((z'.1.1 : ℤ)) ^ 2 ≠ 0 := by
    intro h
    apply hk
    have h2 : ((z.1.1 : ℤ)) ^ 2 = ((z'.1.1 : ℤ)) ^ 2 := by linarith
    have h3 : z.1.1 ^ 2 = z'.1.1 ^ 2 := by exact_mod_cast h2
    exact sq_inj _ _ h3
  have h4 := Int.one_le_abs h1
  have h5 : ((1 : ℤ) : ℝ) ≤ ((|((z.1.1 : ℤ)) ^ 2 - ((z'.1.1 : ℤ)) ^ 2| : ℤ) : ℝ) := by
    exact_mod_cast h4
  unfold e
  push_cast at h5
  exact h5

theorem top_eq : d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Z) := by
  have h1 : @DiscreteTopology Z d.toUniformSpace.toTopologicalSpace :=
    @DiscreteTopology.of_forall_le_dist Z d.toPseudoMetricSpace 1 one_pos d_sep
  have h2 : DiscreteTopology Z :=
    DiscreteTopology.of_continuous_injective (f := fun z : Z => z.1.1)
      (continuous_fst.comp continuous_subtype_val) fst_inj
  exact (@DiscreteTopology.eq_bot Z _ h1).trans (@DiscreteTopology.eq_bot Z _ h2).symm

theorem fiber (z z' : Z) (h : z.val.2 = z'.val.2) :
    @dist Z d.toDist z z' = dist z.val.1 z'.val.1 := by
  obtain ⟨_, ⟨k, rfl⟩⟩ := z
  obtain ⟨_, ⟨k', rfl⟩⟩ := z'
  have h' : level k = level k' := h
  have hk : k = k' := by
    unfold level at h'
    have h2 : (k : ℝ) + 1 = (k' : ℝ) + 1 := inv_injective h'
    have h3 : (k : ℝ) = (k' : ℝ) := by linarith
    exact_mod_cast h3
  subst hk
  rw [@dist_self Z d.toPseudoMetricSpace, dist_self]

theorem no_ext (D : MetricSpace (ℕ × ℝ))
    (hc : Continuous (fun w : (ℕ × ℝ) × (ℕ × ℝ) => @dist (ℕ × ℝ) D.toDist w.1 w.2))
    (h2 : ∀ (m n : ℕ) (p : ℝ), @dist (ℕ × ℝ) D.toDist (m, p) (n, p) = dist m n)
    (h3 : ∀ z z' : Z, @dist Z d.toDist z z' ≤ @dist (ℕ × ℝ) D.toDist z.val z'.val) : False := by
  have hF : Continuous (fun p : ℝ => @dist (ℕ × ℝ) D.toDist ((0 : ℕ), p) ((0 : ℕ), (1 : ℝ))) :=
    hc.comp (by fun_prop : Continuous (fun p : ℝ => (((0 : ℕ), p), ((0 : ℕ), (1 : ℝ)))))
  obtain ⟨δ, hδ, hδ2⟩ := Metric.continuousAt_iff.mp (hF.continuousAt : ContinuousAt _ (0 : ℝ)) 1 one_pos
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℝ, F0 = @dist (ℕ × ℝ) D.toDist ((0 : ℕ), (0 : ℝ)) ((0 : ℕ), (1 : ℝ)) :=
    ⟨_, rfl⟩
  have hF0nn : 0 ≤ F0 := by
    rw [hF0]
    exact @dist_nonneg (ℕ × ℝ) D.toPseudoMetricSpace _ _
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / δ) (F0 + 2))
  have hm1 : 1 / δ < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hm2 : F0 + 2 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hmpos : (0 : ℝ) < m := by linarith
  have h1' : 1 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm1
  have hlevpos : 0 < level m := by
    unfold level
    positivity
  have hlev : level m < δ := by
    unfold level
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    have e1 : δ * ((m : ℝ) + 1) = (m : ℝ) * δ + δ := by ring
    rw [e1]
    linarith
  have hclose := hδ2 (x := level m) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlevpos]
    exact hlev)
  rw [Real.dist_eq] at hclose
  beta_reduce at hclose
  rw [← hF0] at hclose
  have hFm : @dist (ℕ × ℝ) D.toDist ((0 : ℕ), level m) ((0 : ℕ), (1 : ℝ)) < F0 + 1 := by
    have h9 := (abs_lt.mp hclose).2
    linarith
  have key : @dist Z d.toDist ⟨graphPoint m, ⟨m, rfl⟩⟩ ⟨graphPoint 0, ⟨0, rfl⟩⟩ ≤
      @dist (ℕ × ℝ) D.toDist (graphPoint m) (graphPoint 0) := h3 _ _
  rw [d_dist] at key
  have he1 : e ⟨graphPoint m, ⟨m, rfl⟩⟩ = (m : ℝ) ^ 2 := rfl
  have he0 : e ⟨graphPoint 0, ⟨0, rfl⟩⟩ = 0 := by
    show (((0 : ℕ) : ℝ)) ^ 2 = 0
    simp
  rw [he1, he0, sub_zero, abs_of_nonneg (by positivity)] at key
  have hg0 : graphPoint 0 = ((0 : ℕ), (1 : ℝ)) := by simp [graphPoint, level]
  have htri := @dist_triangle (ℕ × ℝ) D.toPseudoMetricSpace (graphPoint m) ((0 : ℕ), level m)
    (graphPoint 0)
  have hstep : @dist (ℕ × ℝ) D.toDist (graphPoint m) ((0 : ℕ), level m) = (m : ℝ) := by
    show @dist (ℕ × ℝ) D.toDist ((m : ℕ), level m) ((0 : ℕ), level m) = (m : ℝ)
    rw [h2 m 0 (level m), Nat.dist_eq]
    simp
  rw [hg0] at htri key
  rw [hstep] at htri
  nlinarith [sq_nonneg ((m : ℝ) - 1)]

end OMA.MO285978

theorem OMA.solution : type_of% @OMA.S_mo_285978.main := by
  refine ⟨OMA.MO285978.closedZ, OMA.MO285978.d, OMA.MO285978.top_eq, OMA.MO285978.fiber, ?_⟩
  rintro ⟨D, hc, h2, h3⟩
  exact OMA.MO285978.no_ext D hc h2 h3
