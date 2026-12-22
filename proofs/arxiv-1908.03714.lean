import OMAStatements.S_arxiv_1908_03714

/-!
# Projection onto the eventual range of a graph matrix
Credit: @Oceanswave

The powers of right multiplication preserve the range and the kernel
in the Fitting decomposition. The kernel stabilizes by the dimension,
so taking that power supplies an explicit integral witness, and a
nonnegative one for nonnegative initial rows.
-/

open OMA.S_arxiv_1908_03714 Matrix LinearMap

private lemma row_power {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) (v : Row n) :
    (B.vecMulLinear ^ m) v = v ᵥ* B^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, pow_succ]

private lemma power_comm {n : ℕ} (f : Module.End ℚ (Row n)) (j k : ℕ) (v : Row n) :
    (f^j) ((f^k) v) = (f^k) ((f^j) v) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, Nat.add_comm]

private lemma power_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (ha : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : Fin n) : 0 ≤ (A^k) i j := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply]; split <;> decide
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (ha l j)

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_03714.main := by
  intro n A ha
  let B := rationalMatrix A
  let f := B.vecMulLinear
  let π := rangeProjection A
  have comp : IsCompl (eventualRange A) (eventualKernel A) :=
    f.isCompl_iSup_ker_pow_iInf_range_pow.symm
  have pr (v : Row n) : π v ∈ eventualRange A := Submodule.projection_apply_mem comp v
  have pk (v : Row n) : v - π v ∈ eventualKernel A := Submodule.sub_projection_mem comp v
  have dim : Module.finrank ℚ (Row n) = n := by simp [Row]
  have kernel (m : ℕ) (hm : n ≤ m) : eventualKernel A = LinearMap.ker (f^m) := by
    apply le_antisymm _ (le_iSup (fun k => LinearMap.ker (f^k)) m)
    refine iSup_le fun k => ?_
    have him : Module.finrank ℚ (Row n) ≤ m := dim.le.trans hm
    rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le (f := f) (m := m) him]
    exact Module.End.ker_pow_le_ker_pow_finrank f k
  have acts (v : Row n) (m : ℕ) : π ((f^m) v) = (f^m) (π v) := by
    have ran : (f^m) (π v) ∈ eventualRange A := by
      apply (Submodule.mem_iInf _).mpr
      intro k
      obtain ⟨w,hw⟩ := (Submodule.mem_iInf _).mp (pr v) k
      exact ⟨(f^m) w, (power_comm f k m w).trans (congrArg (f^m) hw)⟩
    have ker : (f^m) (v - π v) ∈ eventualKernel A := by
      rw [kernel n le_rfl]
      have h := pk v
      rw [kernel n le_rfl] at h
      change (f^n) ((f^m) (v-π v)) = 0
      rw [power_comm, (show (f^n) (v-π v) = 0 from h), map_zero]
    have l : π ((f^m) (π v)) = (f^m) (π v) := Submodule.projection_apply_of_mem_left comp ran
    have r : π ((f^m) (v - π v)) = 0 := Submodule.projection_apply_of_mem_right comp ker
    rwa [map_sub, map_sub, l, sub_eq_zero] at r
  have stabilized (v : Row n) (m : ℕ) (hm : n ≤ m) : v ᵥ* B^m = π v ᵥ* B^m := by
    have h := pk v
    rw [kernel m hm,LinearMap.mem_ker] at h
    rw [map_sub,sub_eq_zero] at h
    simpa only [f,row_power] using h
  refine ⟨fun v m => ⟨?_, stabilized v m⟩, ?_⟩
  · simpa only [f,row_power] using acts v m
  · intro z
    let v : Row n := fun i => (z i : ℚ)
    let w := z ᵥ* A^n
    have castRow : π v ᵥ* B^n = fun i => (w i : ℚ) := by
      rw [← stabilized v n le_rfl]
      ext i
      have h := (Int.castRingHom ℚ).map_vecMul (A^n) z i
      change ((fun j => (z j : ℚ)) ᵥ* ((Int.castRingHom ℚ).mapMatrix A)^n) i = _
      rw [← map_pow]
      simpa only [w,RingHom.mapMatrix_apply,Function.comp_def,Int.coe_castRingHom] using h.symm
    refine ⟨⟨pr v, n, w, castRow⟩, fun hz => ⟨pr v, n, w, ?_, castRow⟩⟩
    intro i
    change 0 ≤ ∑ j, z j * (A^n) j i
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hz j) (power_nonneg A ha n j i)
