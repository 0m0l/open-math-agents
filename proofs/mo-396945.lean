import OMAStatements.S_mo_396945

-- Problem: Quadratic programming with curvature restricted to the feasible directions
-- Credit: @thomasharvey94

namespace FeasibleQuadratic
open OMA.S_mo_396945

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E] {m : ℕ}
variable (a : Fin m → E →ₗ[K] K) (b : Fin m → K)

private theorem strictBase (hne : (feasible a b).Nonempty) :
    ∀ s : Finset (Fin m), ∃ z ∈ feasible a b, ∀ i ∈ s, ¬ AlwaysTight a b i → a i z < b i := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨hne.choose, hne.choose_spec, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z,hz,hs⟩ := ih
    by_cases h : AlwaysTight a b i
    · exact ⟨z,hz,by
        intro j hj hn
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hn h).elim
        · exact hs _ hj hn⟩
    · unfold AlwaysTight at h
      push Not at h
      obtain ⟨y,hy,hyne⟩ := h
      have hiy := lt_of_le_of_ne (hy i) hyne
      let w := (2 : K)⁻¹ • (z + y)
      have hw (j) : a j w = (a j z + a j y)/2 := by
        simp [w, div_eq_inv_mul, mul_add]
      refine ⟨w, ?_, ?_⟩
      · intro j
        rw [hw]
        linarith [hz j,hy j]
      · intro j hj hn
        rw [hw]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · linarith [hz j]
        · linarith [hs j hj hn,hy j]

private theorem positiveBound (d : Fin m → K) (hd : ∀ i, 0 < d i) :
    ∀ s : Finset (Fin m), ∃ t : K, 0 < t ∧ ∀ i ∈ s, t ≤ d i := by
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t,ht,hb⟩ := ih
    refine ⟨min t (d i), lt_min ht (hd i), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hb _ hj)

private theorem twoSided (z : E) (hz : z ∈ feasible a b)
    (hstrict : ∀ i, ¬ AlwaysTight a b i → a i z < b i)
    (v : E) (hv : v ∈ directions a b) :
    ∃ t : K, 0 < t ∧ z + t • v ∈ feasible a b ∧ z - t • v ∈ feasible a b := by
  classical
  let d (i : Fin m) := if AlwaysTight a b i then 1 else (b i - a i z) / (|a i v| + 1)
  have hd (i) : 0 < d i := by
    by_cases h : AlwaysTight a b i
    · simp [d,h]
    · simp only [d,if_neg h]
      exact div_pos (sub_pos.mpr (hstrict i h)) (by positivity)
  obtain ⟨t,ht,hbound⟩ := positiveBound d hd Finset.univ
  have habs (i) : t * |a i v| ≤ b i - a i z := by
    by_cases h : AlwaysTight a b i
    · have hzero : a i v = 0 := ((Submodule.mem_iInf _).mp hv ⟨i,h⟩ : v ∈ LinearMap.ker (a i))
      simpa [hzero] using sub_nonneg.mpr (hz i)
    · have bound := hbound i (Finset.mem_univ i)
      simp only [d,if_neg h] at bound
      have hl := (le_div_iff₀ (show 0 < |a i v| + 1 by positivity)).mp bound
      linarith only [hl, ht, mul_add t |a i v| 1, mul_one t]
  refine ⟨t,ht,?_,?_⟩
  · intro i
    simp only [map_add, map_smul, smul_eq_mul]
    linarith [habs i,mul_le_mul_of_nonneg_left (le_abs_self (a i v)) ht.le]
  · intro i
    simp only [map_sub, map_smul, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (neg_le_abs (a i v)) ht.le
    linarith [habs i, mul_neg t (a i v)]

end FeasibleQuadratic

open OMA.S_mo_396945 in
theorem OMA.solution : type_of% @OMA.S_mo_396945.main := by
  intro K E _ _ _ _ _ m a b Q c hne hmid
  classical
  obtain ⟨z,hz,hbase⟩ := FeasibleQuadratic.strictBase a b hne Finset.univ
  have hs (i) := hbase i (Finset.mem_univ i)
  refine ⟨z,hz,hs,?_,?_,?z⟩
  · intro x hx
    refine (Submodule.mem_iInf _).mpr ?_
    rintro ⟨i,hi⟩
    change a i (x - z) = 0
    simp [hi x hx,hi z hz]
  · intro v hv
    obtain ⟨t,ht,hp,hn⟩ := FeasibleQuadratic.twoSided a b z hz hs v hv
    have h := hmid _ hp _ hn
    have hcen : (2 : K)⁻¹ • ((z + t • v) + (z - t • v)) = z := by
      have heq : (z + t • v) + (z - t • v) = (2:K) • z := by rw [two_smul]; abel
      rw [heq,inv_smul_smul₀ (by norm_num : (2:K) ≠ 0)]
    rw [hcen] at h
    simp only [cost,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul] at h
    have h2 : 0 ≤ t^2 * (Q v v) := by linarith only [h]
    exact nonneg_of_mul_nonneg_right h2 (sq_pos_of_pos ht)
  case z =>
    refine ⟨Q z + Q.flip z + c, ?_⟩
    intro v
    simp [cost,LinearMap.flip_apply]
    ring
