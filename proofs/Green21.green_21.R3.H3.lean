import OMAReductions.R_Green21_green_21_R3

-- Credit: @zy32tang
/- Choose the largest positive common divisor, bounded by a nonzero coefficient.
   The primitive tuple still fails Rado's condition. A convergent subsequence
   of its finite-window colourings stabilises simultaneously on the finitely
   many coordinates of each candidate solution. -/

open Green21 Filter Topology

private theorem primitive_tuple {k : ℕ} (hk : 4 ≤ k) (a : Fin k → ℤ)
    (ha : ¬ RadoCondition a) :
    ∃ (d : ℕ) (b : Fin k → ℤ), (∀ i, a i = (d:ℤ) * b i) ∧ d ≠ 0 ∧
      ¬ RadoCondition b ∧ (∀ e : ℕ, (∀ i, (e:ℤ) ∣ b i) → e = 1) := by
  classical
  let j : Fin k := ⟨0, by omega⟩
  have nz : a j ≠ 0 := fun h => ha ⟨{j}, Finset.singleton_nonempty _, by simpa using h⟩
  let D := (Finset.range ((a j).natAbs + 1)).filter (fun d : ℕ => ∀ i, (d:ℤ) ∣ a i)
  have mem (d : ℕ) (hd : ∀ i, (d:ℤ) ∣ a i) : d ∈ D := by
    have dv : d ∣ (a j).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr (hd j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dv)),hd⟩
  have ne : D.Nonempty := ⟨1, mem 1 (by simp)⟩
  let d := D.max' ne
  have hd : 1 ≤ d := Finset.le_max' _ _ (mem 1 (by simp))
  have common : ∀ i, (d:ℤ) ∣ a i := (Finset.mem_filter.mp (D.max'_mem ne)).2
  choose b hb using common
  refine ⟨d,b,hb,by omega,?_,?_⟩
  · rintro ⟨I,hi,h⟩
    exact ha ⟨I,hi,by simp only [hb, ← Finset.mul_sum, h, mul_zero]⟩
  · intro e he
    have le : d * e ≤ d := by
      apply Finset.le_max' _ _
      apply mem
      intro i
      rw [Nat.cast_mul, hb]
      exact mul_dvd_mul_left _ (he i)
    have ep : e ≠ 0 := by
      intro e0
      have h := he j
      simp [e0] at h
      exact nz (by rw [hb, h, mul_zero])
    exact le_antisymm (Nat.le_of_mul_le_mul_left (by simpa using le : d * e ≤ d * 1) hd)
      (Nat.one_le_iff_ne_zero.mpr ep)

theorem OMA.solution : OMA.R_Green21_green_21_R3.H3 := by
  intro k K hk windows a ha
  obtain ⟨d,b,hb,hd,nb,primitive⟩ := primitive_tuple hk a ha
  choose c avoid using windows b nb primitive
  obtain ⟨col,φ,mono,lim⟩ := CompactSpace.tendsto_subseq c
  unfold minColours
  apply Nat.sInf_le
  refine ⟨col,?_⟩
  intro x pos same
  have stable : ∀ᶠ n in atTop, ∀ i, c (φ n) (x i) = col (x i) := by
    apply eventually_all.mpr
    intro i
    exact (tendsto_pi_nhds.mp lim (x i)).eventually
      (isOpen_discrete {col (x i)} |>.eventually_mem (Set.mem_singleton _))
  have large : ∀ᶠ n in atTop, ∀ i, x i ≤ φ n :=
    eventually_all.mpr fun i => mono.tendsto_atTop.eventually (eventually_ge_atTop (x i))
  obtain ⟨n,eq,big⟩ := (stable.and large).exists
  have nz := avoid (φ n) x pos big (fun i j => by rw [eq i, eq j, same i j])
  simp_rw [hb, mul_assoc]
  rw [← Finset.mul_sum]
  exact mul_ne_zero (by exact_mod_cast hd) nz
