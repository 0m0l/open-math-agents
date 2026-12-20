import OMAStatements.S_mo_14303

namespace OMA.R_mo_14303_R2

open MeasureTheory Set
open scoped Topology

private theorem integerSlabsCover :
    (⋃ k : ℤ, Icc (k : ℝ) ((k : ℝ) + 1)) = univ := by
  apply eq_univ_of_forall
  intro t
  exact mem_iUnion.mpr ⟨⌊t⌋, Int.floor_le t, (Int.lt_floor_add_one t).le⟩

private theorem integerSlabsLocallyFinite :
    LocallyFinite (fun k : ℤ => Icc (k : ℝ) ((k : ℝ) + 1)) := by
  intro t
  refine ⟨Ioo (t - 1) (t + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  refine (finite_Icc (⌊t⌋ - 2) (⌊t⌋ + 2)).subset ?_
  rintro k ⟨s, hs, hnear⟩
  have hfloor := Int.floor_le t
  have hceil := Int.lt_floor_add_one t
  have hlow : (⌊t⌋ : ℝ) - 2 ≤ (k : ℝ) := by linarith [hs.2, hnear.1]
  have hhigh : (k : ℝ) ≤ (⌊t⌋ : ℝ) + 2 := by linarith [hs.1, hnear.2]
  exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩

private theorem floorGlue_eq (pieces : ℤ → ℝ → ℝ) (values : ℤ → ℝ)
    (hstart : ∀ k : ℤ, pieces k k = values k)
    (hfinish : ∀ k : ℤ, pieces k ((k : ℝ) + 1) = values (k + 1)) (k : ℤ) :
    EqOn (fun t : ℝ => pieces ⌊t⌋ t) (pieces k) (Icc (k : ℝ) ((k : ℝ) + 1)) := by
  intro t ht
  change pieces ⌊t⌋ t = pieces k t
  rcases ht.2.lt_or_eq with hlt | rfl
  · rw [Int.floor_eq_on_Ico k t ⟨ht.1, hlt⟩]
  · have hcast : (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) := by push_cast; rfl
    calc
      pieces ⌊(k : ℝ) + 1⌋ ((k : ℝ) + 1) = values (k + 1) := by
        rw [hcast, Int.floor_intCast, hstart]
      _ = pieces k ((k : ℝ) + 1) := (hfinish k).symm

private theorem floorGlue_continuous (pieces : ℤ → ℝ → ℝ) (values : ℤ → ℝ)
    (hcont : ∀ k : ℤ, ContinuousOn (pieces k) (Icc (k : ℝ) ((k : ℝ) + 1)))
    (hstart : ∀ k : ℤ, pieces k k = values k)
    (hfinish : ∀ k : ℤ, pieces k ((k : ℝ) + 1) = values (k + 1)) :
    Continuous (fun t : ℝ => pieces ⌊t⌋ t) :=
  integerSlabsLocallyFinite.continuous integerSlabsCover (fun _ => isClosed_Icc)
    (fun k => (hcont k).congr (floorGlue_eq pieces values hstart hfinish k))

private theorem integral_from_slabs {f g : ℝ → ℝ}
    (hg : ∀ s t, IntervalIntegrable g volume s t)
    (hslab : ∀ (k : ℤ) (t : ℝ), t ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      f t = f k + ∫ s in (k : ℝ)..t, g s) (t : ℝ) :
    f t = f 0 + ∫ s in (0 : ℝ)..t, g s := by
  let F (t : ℝ) := f t - ∫ s in (0 : ℝ)..t, g s
  have hand (k : ℤ) (t : ℝ) (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1)) : F t = F k := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hg 0 k) (hg k t)
    dsimp [F]
    linarith [hslab k t ht]
  have hstep (k : ℤ) : F (↑(k + 1) : ℝ) = F k := by
    simpa only [Int.cast_add, Int.cast_one] using
      hand k ((k : ℝ) + 1) ⟨by linarith, le_rfl⟩
  have hall (k : ℤ) : F k = F 0 := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => exact (hstep k).trans ih
    | pred k ih =>
      have h := hstep (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h
      exact h.symm.trans ih
  have h := (hand ⌊t⌋ t ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩).trans (hall ⌊t⌋)
  simpa [F, sub_eq_iff_eq_add] using h

private theorem acc_integrable {x : ℝ → ℝ} (hx : Continuous x) (s t : ℝ) :
    IntervalIntegrable (fun r => (-1 : ℝ) ^ (⌊r⌋ + ⌊x r⌋)) volume s t := by
  have hmeas : Measurable (fun r => (-1 : ℝ) ^ (⌊r⌋ + ⌊x r⌋)) :=
    (measurable_of_countable (fun z : ℤ => (-1 : ℝ) ^ z)).comp
      (Int.measurable_floor.add (Int.measurable_floor.comp hx.measurable))
  apply intervalIntegrable_iff.mpr
  refine IntegrableOn.of_bound (by simp [Real.volume_uIoc]) hmeas.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun r => by simp [norm_zpow]

/-- Realize the positive-speed travel-time quadrature over one unit interval. -/
def H1 : Prop :=
  let U : ℝ → ℝ := fun y => 1 - |y - 2 * (⌊y / 2⌋ : ℤ) - 1|
  ∀ (k : ℤ) (a b u : ℝ),
    0 < u → 2 * U (a + k) < u ^ 2 → a ≤ b →
    (∫ y in a..b, (Real.sqrt (u ^ 2 + 2 * (U (y + k) - U (a + k))))⁻¹) = 1 →
    ∃ x v : ℝ → ℝ,
      ContinuousOn x (Icc (k : ℝ) ((k : ℝ) + 1)) ∧
      ContinuousOn v (Icc (k : ℝ) ((k : ℝ) + 1)) ∧
      x k = a ∧ x ((k : ℝ) + 1) = b ∧ v k = u ∧
      v ((k : ℝ) + 1) = Real.sqrt (u ^ 2 + 2 * (U (b + k) - U (a + k))) ∧
      ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        x t = a + ∫ s in (k : ℝ)..t, v s ∧
        v t = u + ∫ s in (k : ℝ)..t, (-1 : ℝ) ^ (⌊s⌋ + ⌊x s⌋)

/-- Find a two-sided orbit of the scalar travel-time relation with unbounded speed. -/
def H2 : Prop :=
  let U : ℝ → ℝ := fun y => 1 - |y - 2 * (⌊y / 2⌋ : ℤ) - 1|
  ∃ a u : ℤ → ℝ,
    (∀ k : ℤ, 0 < u k ∧ 2 * U (a k + k) < (u k) ^ 2 ∧ a k ≤ a (k + 1) ∧
      (∫ y in a k..a (k + 1),
        (Real.sqrt ((u k) ^ 2 + 2 * (U (y + k) - U (a k + k))))⁻¹) = 1 ∧
      u (k + 1) = Real.sqrt ((u k) ^ 2 + 2 * (U (a (k + 1) + k) - U (a k + k)))) ∧
    ¬ BddAbove (Set.range u)

theorem main : H1 → H2 → type_of% @OMA.S_mo_14303.main := by
  classical
  intro h1 h2
  obtain ⟨a, u, hsteps, hu⟩ := h2
  have hsegments (k : ℤ) :=
    h1 k (a k) (a (k + 1)) (u k) (hsteps k).1 (hsteps k).2.1 (hsteps k).2.2.1
      (hsteps k).2.2.2.1
  choose x v hxc hvc hx0 hx1 hv0 hv1 hlaws using hsegments
  have hv1' (k : ℤ) : v k ((k : ℝ) + 1) = u (k + 1) :=
    (hv1 k).trans (hsteps k).2.2.2.2.symm
  let X (t : ℝ) := x ⌊t⌋ t
  let V (t : ℝ) := v ⌊t⌋ t
  have hX (k : ℤ) : EqOn X (x k) (Icc (k : ℝ) ((k : ℝ) + 1)) :=
    floorGlue_eq x a hx0 hx1 k
  have hV (k : ℤ) : EqOn V (v k) (Icc (k : ℝ) ((k : ℝ) + 1)) :=
    floorGlue_eq v u hv0 hv1' k
  have hXc : Continuous X := floorGlue_continuous x a hxc hx0 hx1
  have hVc : Continuous V := floorGlue_continuous v u hvc hv0 hv1'
  have hstartX (k : ℤ) : X k = a k := by simpa [X] using hx0 k
  have hstartV (k : ℤ) : V k = u k := by simpa [V] using hv0 k
  have hlocal (k : ℤ) (t : ℝ) (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
      X t = X k + ∫ s in (k : ℝ)..t, V s ∧
      V t = V k + ∫ s in (k : ℝ)..t, (-1 : ℝ) ^ (⌊s⌋ + ⌊X s⌋) := by
    have hI : uIcc (k : ℝ) t ⊆ Icc (k : ℝ) ((k : ℝ) + 1) := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hxint : (∫ s in (k : ℝ)..t, V s) = ∫ s in (k : ℝ)..t, v k s :=
      intervalIntegral.integral_congr ((hV k).mono hI)
    have hvint : (∫ s in (k : ℝ)..t, (-1 : ℝ) ^ (⌊s⌋ + ⌊X s⌋)) =
        ∫ s in (k : ℝ)..t, (-1 : ℝ) ^ (⌊s⌋ + ⌊x k s⌋) :=
      intervalIntegral.integral_congr (fun s hs => by rw [hX k (hI hs)])
    constructor
    · rw [hX k ht, hstartX, hxint]
      exact (hlaws k t ht).1
    · rw [hV k ht, hstartV, hvint]
      exact (hlaws k t ht).2
  refine ⟨X, V, hXc, hVc, ?_, ?_, ?_⟩
  · exact integral_from_slabs hVc.intervalIntegrable (fun k t ht => (hlocal k t ht).1)
  · exact integral_from_slabs (acc_integrable hXc) (fun k t ht => (hlocal k t ht).2)
  · rintro ⟨M, hM⟩
    apply hu
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk : |V k| ≤ M := hM (mem_range_self (k : ℝ))
    rw [hstartV, abs_of_pos (hsteps k).1] at hk
    exact hk

end OMA.R_mo_14303_R2
