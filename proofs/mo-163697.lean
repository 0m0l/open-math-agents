import OMAStatements.S_mo_163697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_163697.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Formal deformation dim g^2 vs polarized dim g(g+1)/2
    intro g hg
    have h1 : 2 * (g * (g + 1) / 2) = g * (g + 1) := by
      have hev : 2 ∣ g * (g + 1) := by
        rcases Nat.even_or_odd g with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (2 * k + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      exact Nat.mul_div_cancel' hev
    have h2 : 2 * (g * (g - 1) / 2) = g * (g - 1) := by
      have hev : 2 ∣ g * (g - 1) := by
        rcases Nat.even_or_odd g with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (2 * k - 1), by cases k with | zero => simp | succ m => simp [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring⟩
        · exact ⟨(2 * k + 1) * k, by rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring⟩
      exact Nat.mul_div_cancel' hev
    have hsum : g * (g + 1) + g * (g - 1) = 2 * g ^ 2 := by
      cases g with
      | zero => omega
      | succ m => simp; ring
    have hle : g * (g + 1) / 2 ≤ g ^ 2 := by omega
    have hdiff : g ^ 2 - g * (g + 1) / 2 = g * (g - 1) / 2 := by omega
    refine ⟨hle, hdiff, ?_, ?_⟩
    · constructor
      · intro heq
        have h0 : g * (g - 1) = 0 := by omega
        rcases mul_eq_zero.mp h0 with h | h <;> omega
      · rintro rfl; decide
    · constructor
      · intro hlt
        by_contra hnot
        have : g = 1 := by omega
        subst this; simp at hlt
      · intro h2g
        have hpos : 0 < g * (g - 1) := mul_pos (by omega) (by omega)
        omega
  · -- 2. No ℚ-algebra map from a 4-dim division algebra B to a field K of dim ≤ 2
    intro B K _ _ _ _ _ hB hK
    refine ⟨fun f ↦ ?_⟩
    have hinj : Function.Injective f := f.toRingHom.injective
    have hle : Module.finrank ℚ B ≤ Module.finrank ℚ K :=
      LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hinj
    omega
  · -- 3. No injective ring hom from non-commutative B to commutative K
    intro B K _ _ f ⟨a, b, hne⟩ hinj
    apply hne; apply hinj
    rw [map_mul, map_mul, mul_comm]
  · -- 4. Quaternion algebra over ℝ cannot inject into any commutative ring
    intro K _ ⟨f, hinj⟩
    let i : QuaternionAlgebra ℝ (-1) 0 (-1) := ⟨0, 1, 0, 0⟩
    let j : QuaternionAlgebra ℝ (-1) 0 (-1) := ⟨0, 0, 1, 0⟩
    have hne : i * j ≠ j * i := by
      intro h
      have hk := congrArg QuaternionAlgebra.imK h
      simp [i, j] at hk
      norm_num at hk
    apply hne; apply hinj
    rw [map_mul, map_mul, mul_comm]
  · -- 5. W(k)[√p] ideal containment mod (p, √p) and residue surjection
    intro p hp I ev
    haveI : NeZero p := ⟨hp.ne_zero⟩
    have hp_mem : (p : Polynomial ℤ) ∈ I := Ideal.subset_span (by simp)
    have hx_mem : (Polynomial.X : Polynomial ℤ) ∈ I := Ideal.subset_span (by simp)
    have hle : I ≤ RingHom.ker ev := by
      refine Ideal.span_le.mpr ?_
      intro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · simp [RingHom.mem_ker, ev]
      · simp [RingHom.mem_ker, ev]
    have hsurj : Function.Surjective ev := by
      intro z
      refine ⟨Polynomial.C (z.val : ℤ), ?_⟩
      simpa [ev] using ZMod.natCast_zmod_val z
    exact ⟨I.sub_mem (by rw [sq]; exact I.mul_mem_left _ hx_mem) hp_mem, hx_mem, hp_mem, hle, hsurj⟩
