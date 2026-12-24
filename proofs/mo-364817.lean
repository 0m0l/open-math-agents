import OMAStatements.S_mo_364817
import Mathlib

namespace OMA.Pf_mo_364817

/-- Finitely many nonzero linear forms on a complex vector space have a common point where none of
them vanishes (a complex vector space is not a finite union of proper subspaces). -/
theorem exists_ne (W : Type) [AddCommGroup W] [Module ℂ W] {ι : Type} (t : Finset ι)
    (f : ι → Module.Dual ℂ W) (hf : ∀ i ∈ t, f i ≠ 0) : ∃ x, ∀ i ∈ t, f i x ≠ 0 := by
  classical
  let s : Finset (Subspace ℂ W) := t.image (fun i => LinearMap.ker (f i))
  have hs : ⊤ ∉ s := by
    intro h
    obtain ⟨i, hi, hk⟩ := Finset.mem_image.mp h
    exact hf i hi (LinearMap.ker_eq_top.mp hk)
  have hne := Subspace.biUnion_ne_univ_of_top_notMem hs
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  refine ⟨x, fun i hi h0 => hx ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨LinearMap.ker (f i), Finset.mem_image_of_mem _ hi, LinearMap.mem_ker.mpr h0⟩

/-- A nonzero linear form takes a nonzero value. -/
theorem exists_apply_ne (V : Type) [AddCommGroup V] [Module ℂ V] (f : Module.Dual ℂ V)
    (hf : f ≠ 0) : ∃ u, f u ≠ 0 := by
  by_contra hcon
  refine hf (LinearMap.ext fun u => ?_)
  by_contra h
  exact hcon ⟨u, h⟩

/-- For each index `i0` there is a point where `e i0` vanishes and no other `e j` does. -/
theorem exists_sep (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ)
    (e : Fin n → Module.Dual ℂ V) (h0 : ∀ i, e i ≠ 0)
    (hp : ∀ i j, i ≠ j → ∀ c : ℂ, e i ≠ c • e j) (i0 : Fin n) :
    ∃ x, e i0 x = 0 ∧ ∀ j ∈ Finset.univ.erase i0, e j x ≠ 0 := by
  classical
  obtain ⟨u, hu⟩ := exists_apply_ne V (e i0) (h0 i0)
  obtain ⟨y, hy⟩ := exists_ne V (Finset.univ.erase i0)
    (fun j => e j - (e j u / e i0 u) • e i0) (by
      intro j hj h
      have hji : j ≠ i0 := Finset.ne_of_mem_erase hj
      exact hp j i0 hji (e j u / e i0 u) (sub_eq_zero.mp h))
  refine ⟨y - (e i0 y / e i0 u) • u, ?_, ?_⟩
  · simp only [map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  · intro j hj
    have h := hy j hj
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
    simp only [map_sub, map_smul, smul_eq_mul]
    intro h2
    apply h
    rw [← h2]
    field_simp

/-- Form (a): the products omitting one factor are linearly independent. -/
theorem part_a (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ)
    (e : Fin n → Module.Dual ℂ V) (h0 : ∀ i, e i ≠ 0)
    (hp : ∀ i j, i ≠ j → ∀ c : ℂ, e i ≠ c • e j) :
    LinearIndependent ℂ (fun (i : Fin n) (v : V) => ∏ j ∈ Finset.univ.erase i, e j v) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  obtain ⟨x, hx0, hxj⟩ := exists_sep V n e h0 hp i0
  have hval := congrFun hg x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  rw [Finset.sum_eq_single i0] at hval
  · rcases mul_eq_zero.mp hval with h | h
    · exact h
    · exact absurd h (Finset.prod_ne_zero_iff.mpr hxj)
  · intro b _ hb
    have hz : ∏ j ∈ Finset.univ.erase b, e j x = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb.symm, Finset.mem_univ _⟩) hx0
    rw [hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Moments: if `sum_i c i (T + r i)^(n-1)` is the zero polynomial then all power sums
`sum_i c i (r i)^m`, `m < n`, vanish. -/
theorem moments (n : ℕ) (c r : Fin n → ℂ)
    (hpoly : (∑ i, Polynomial.C (c i) * (Polynomial.X + Polynomial.C (r i)) ^ (n - 1)) = 0)
    (m : Fin n) : ∑ i, c i * r i ^ (m : ℕ) = 0 := by
  have hm : (m : ℕ) < n := m.2
  have hk := congrArg (fun p => p.coeff (n - 1 - (m : ℕ))) hpoly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow,
    Polynomial.coeff_zero] at hk
  have hsub : n - 1 - (n - 1 - (m : ℕ)) = m := by omega
  simp only [hsub] at hk
  have hch : (((n - 1).choose (n - 1 - (m : ℕ)) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h2 : (∑ i, c i * r i ^ (m : ℕ)) * (((n - 1).choose (n - 1 - (m : ℕ)) : ℕ) : ℂ) = 0 := by
    rw [Finset.sum_mul, ← hk]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rcases mul_eq_zero.mp h2 with h | h
  · exact h
  · exact absurd h hch

/-- Form (b): the `(n-1)`-st powers are linearly independent. -/
theorem part_b (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ)
    (e : Fin n → Module.Dual ℂ V) (h0 : ∀ i, e i ≠ 0)
    (hp : ∀ i j, i ≠ j → ∀ c : ℂ, e i ≠ c • e j) :
    LinearIndependent ℂ (fun (i : Fin n) (v : V) => (e i v) ^ (n - 1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- a point `w` where no form vanishes
  obtain ⟨w, hw'⟩ := exists_ne V Finset.univ e (fun i _ => h0 i)
  have hw : ∀ i, e i w ≠ 0 := fun i => hw' i (Finset.mem_univ _)
  -- a point `v` such that the ratios `e i v / e i w` are pairwise distinct
  obtain ⟨v, hv⟩ := exists_ne V (Finset.univ.offDiag : Finset (Fin n × Fin n))
    (fun p => e p.2 w • e p.1 - e p.1 w • e p.2) (by
      rintro ⟨i, j⟩ hij h
      have hne : i ≠ j := (Finset.mem_offDiag.mp hij).2.2
      have h' : e j w • e i = e i w • e j := sub_eq_zero.mp h
      apply hp i j hne (e i w / e j w)
      apply LinearMap.ext
      intro x
      have hx := congrArg (fun φ : Module.Dual ℂ V => φ x) h'
      simp only [LinearMap.smul_apply, smul_eq_mul] at hx ⊢
      have hj := hw j
      field_simp
      linear_combination hx)
  set r : Fin n → ℂ := fun i => e i v / e i w with hrdef
  have hr : Function.Injective r := by
    intro i j hij
    by_contra hne
    have h := hv (i, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩)
    apply h
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    have hi := hw i
    have hj := hw j
    simp only [hrdef] at hij
    field_simp at hij
    linear_combination hij
  set c : Fin n → ℂ := fun i => g i * (e i w) ^ (n - 1) with hcdef
  have hpoly : (∑ i, Polynomial.C (c i) * (Polynomial.X + Polynomial.C (r i)) ^ (n - 1)) = 0 := by
    apply Polynomial.funext
    intro t
    have h := congrFun hg (v + t • w)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_add,
      map_smul] at h
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_zero]
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    have hi := hw i
    simp only [hcdef, hrdef]
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp
    ring
  have hc : c = 0 := by
    apply Matrix.eq_zero_of_vecMul_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hr)
    funext m
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
    exact moments n c r hpoly m
  intro i
  have h := congrFun hc i
  simp only [hcdef, Pi.zero_apply] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · exact h1
  · exact absurd h1 (pow_ne_zero _ (hw i))

end OMA.Pf_mo_364817

theorem OMA.solution : type_of% @OMA.S_mo_364817.main := by
  intro V _ _ _ n e h0 hp
  exact ⟨OMA.Pf_mo_364817.part_a V n e h0 hp, OMA.Pf_mo_364817.part_b V n e h0 hp⟩
