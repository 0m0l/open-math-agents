import OMAStatements.S_mo_156457
import Mathlib

-- Problem: Techniques for proving that a set of constraints over the integers are inconsistent
-- Upstream: formal-conjectures statements/mo-156457.lean:0 (declaration OMA.S_mo_156457.main)

namespace Mo156457.Part1
open Finset Matrix

def coneRayBound (d M : ℕ) : ℕ := (d + 1).factorial * M ^ (d + 1)

def coneResBound (d M : ℕ) : ℕ := (d + 2) * (d + 1).factorial * M ^ (d + 1)

private def posSet {D : ℕ} (x : Fin D → ℚ) := univ.filter (fun j => 0 < x j)

private theorem subtract_step {D : ℕ} (x z : Fin D → ℚ)
    (hx : ∀ j, 0 ≤ x j) (hz : ∀ j, x j = 0 → z j = 0)
    (hp : ∃ j, 0 < z j) :
    ∃ a : ℚ, 0 < a ∧ (∀ j, 0 ≤ x j - a * z j) ∧
      posSet (fun j => x j - a * z j) ⊂ posSet x := by
  obtain ⟨j, hj⟩ := hp
  obtain ⟨i, hi, hmin⟩ := (posSet z).exists_min_image (fun k => x k / z k)
    ⟨j, by simpa [posSet] using hj⟩
  have hi' : 0 < z i := by simpa [posSet] using hi
  have hxi : 0 < x i := lt_of_le_of_ne (hx i) (fun h => hi'.ne' (hz i h.symm))
  let a := x i / z i
  have ha : 0 < a := div_pos hxi hi'
  refine ⟨a, ha, ?_, ?_⟩
  · intro k
    by_cases hk : 0 < z k
    · have h := (le_div_iff₀ hk).mp (hmin k (by simpa [posSet] using hk))
      exact sub_nonneg.mpr h
    · have h := mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hk)
      linarith [hx k]
  · apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro k hk
      simp only [posSet, mem_filter, mem_univ, true_and] at hk ⊢
      by_contra! h
      have h0 := le_antisymm h (hx k)
      simp [h0, hz k h0] at hk
    · intro he
      have hm : i ∈ posSet (fun j => x j - a * z j) := he ▸ (by simpa [posSet] using hxi)
      simp [posSet, a, div_mul_cancel₀ _ hi'.ne'] at hm

private theorem det_bound {D M : ℕ} (A : Matrix (Fin D) (Fin D) ℤ)
    (h : ∀ i j, (A i j).natAbs ≤ M) : A.det.natAbs ≤ D.factorial * M ^ D := by
  have hb (σ : Equiv.Perm (Fin D)) :
      (Equiv.Perm.sign σ • ∏ i, A (σ i) i).natAbs ≤ M ^ D := by
    have hh := Finset.prod_le_prod' (s := (univ : Finset (Fin D))) (fun i _ => h (σ i) i)
    have he : (∏ i, A (σ i) i).natAbs = ∏ i, (A (σ i) i).natAbs :=
      map_prod Int.natAbsHom _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs, he] using hh
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin D), (Equiv.Perm.sign σ • ∏ i, A (σ i) i).natAbs := by
      exact Int.natAbs_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin D), M ^ D := sum_le_sum (fun σ _ => hb σ)
    _ = _ := by simp [Fintype.card_perm]

private def rationalMatrix {I J : Type*} (A : Matrix I J ℤ) : Matrix I J ℚ :=
  A.map (Int.castRingHom ℚ)

private theorem independent_rows {I : Type*} [Fintype I] {D : ℕ}
    (C : Matrix I (Fin D) ℚ) (hc : ∀ z, C *ᵥ z = 0 → z = 0) :
    ∃ f : Fin D → I, (C.submatrix f id).det ≠ 0 := by
  classical
  have hk := Matrix.ker_mulVecLin_eq_bot_iff.mpr hc
  have hr := C.mulVecLin.finrank_range_add_finrank_ker
  rw [hk] at hr
  have hd : Module.finrank ℚ (Submodule.span ℚ (Set.range C.row)) = D := by
    change Module.finrank ℚ (Submodule.span ℚ (Set.range C.transpose.col)) = D
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose, Matrix.rank]
    simpa [Module.finrank_pi] using hr
  have hs := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range C.row)
  rw [hd] at hs
  obtain ⟨g, hg, _, hli⟩ := hs
  choose f hf using hg
  refine ⟨f, ?_⟩
  have he : (C.submatrix f id).row = g := funext hf
  have hu := Matrix.linearIndependent_rows_iff_isUnit.mp (he ▸ hli : LinearIndependent ℚ
    (C.submatrix f id).row)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero


private theorem integral_vertex {I : Type*} [Fintype I] {D M : ℕ}
    (C : Matrix I (Fin D) ℤ) (b : I → ℤ)
    (hC : ∀ i j, (C i j).natAbs ≤ M) (hb : ∀ i, (b i).natAbs ≤ M)
    (x : Fin D → ℚ) (hx : ∀ j, 0 ≤ x j)
    (he : rationalMatrix C *ᵥ x = fun i => (b i : ℚ))
    (hk : ∀ z, rationalMatrix C *ᵥ z = 0 → z = 0) :
    ∃ (w : Fin D → ℕ) (a : ℚ), 0 < a ∧
      (∀ j, (w j : ℚ) = a * x j) ∧ (∀ j, w j ≤ D.factorial * M ^ D) := by
  classical
  obtain ⟨f, hf⟩ := independent_rows _ hk
  let T := C.submatrix f id
  let U := rationalMatrix T
  let v := fun i => b (f i)
  have he' : U *ᵥ x = fun i => (v i : ℚ) := funext (fun i => congrFun he (f i))
  have hd : U.det ≠ 0 := hf
  let w := fun j => ((T.updateCol j v).det).natAbs
  refine ⟨w, |U.det|, abs_pos.mpr hd, ?_, ?_⟩
  · intro j
    have hg : U.cramer (fun i => (v i : ℚ)) = U.det • x := by
      rw [← he', Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hj := congrFun hg j
    rw [Matrix.cramer_apply] at hj
    have hm : ((T.updateCol j v).det : ℚ) = (U.updateCol j (fun i => (v i : ℚ))).det := by
      exact ((Int.castRingHom ℚ).map_det _).trans (congrArg Matrix.det
        (Matrix.map_updateCol (f := (Int.castRingHom ℚ)) ..))
    have ha := congrArg abs (hm.trans hj)
    change ((T.updateCol j v).det.natAbs : ℚ) = _
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hx j)] using ha
  · intro j
    apply det_bound
    intro i k
    by_cases h : k = j
    · subst k
      simpa [v] using hb (f i)
    · simpa [Matrix.updateCol_ne h, T] using hC (f i) k

private theorem bounded_ray {p D M : ℕ} (hM : 1 ≤ M)
    (A : Matrix (Fin p) (Fin D) ℤ) (hA : ∀ i j, (A i j).natAbs ≤ M)
    (x : Fin D → ℚ) (hx : ∀ j, 0 ≤ x j) (hn : ∑ j, x j = 1)
    (he : rationalMatrix A *ᵥ x = 0) :
    ∃ w : Fin D → ℕ, (∃ j, 0 < w j) ∧
      (∀ j, x j = 0 → w j = 0) ∧
      rationalMatrix A *ᵥ (fun j => (w j : ℚ)) = 0 ∧
      ∀ j, w j ≤ D.factorial * M ^ D := by
  classical
  let C : Matrix (Fin p ⊕ Fin D ⊕ Unit) (Fin D) ℤ := Matrix.of (fun i j =>
    match i with
    | .inl k => A k j
    | .inr (.inl k) => if x k = 0 ∧ j = k then 1 else 0
    | .inr (.inr _) => 1)
  let b : Fin p ⊕ Fin D ⊕ Unit → ℤ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))
  have hC : ∀ i j, (C i j).natAbs ≤ M := by
    rintro (k | (k | k)) j
    · exact hA k j
    · simp [C]; split <;> simp [hM]
    · simpa [C] using hM
  have hb : ∀ i, (b i).natAbs ≤ M := by
    rintro (k | (k | k)) <;> simp [b, hM]
  have hrow (z : Fin D → ℚ) (k : Fin D) :
      (rationalMatrix C *ᵥ z) (.inr (.inl k)) = if x k = 0 then z k else 0 := by
    by_cases h : x k = 0 <;> simp [rationalMatrix, C, mulVec, dotProduct, h, ite_mul]
  have hlast (z : Fin D → ℚ) : (rationalMatrix C *ᵥ z) (.inr (.inr ())) = ∑ j, z j := by
    simp [rationalMatrix, C, mulVec, dotProduct]
  by_cases hk : ∀ z, rationalMatrix C *ᵥ z = 0 → z = 0
  · have hs : rationalMatrix C *ᵥ x = fun i => (b i : ℚ) := by
      funext i
      rcases i with k | (k | ⟨⟩)
      · exact congrFun he k
      · rw [hrow]; split <;> simp_all [b]
      · rw [hlast, hn]; rfl
    obtain ⟨w, a, ha, hw, hbound⟩ := integral_vertex C b hC hb x hx hs hk
    refine ⟨w, ?_, ?_, ?_, hbound⟩
    · by_contra! h
      have hz (j) : x j = 0 := by
        have := hw j
        simp [Nat.eq_zero_of_le_zero (h j), ha.ne'] at this
        exact this
      simp [hz] at hn
    · intro j hj
      simpa [hj] using hw j
    · have hs' : (fun j => (w j : ℚ)) = a • x := funext hw
      rw [hs', Matrix.mulVec_smul, he, smul_zero]
  · push Not at hk
    obtain ⟨z, hz, hne⟩ := hk
    have hp : ∃ j, 0 < z j := by
      by_contra! h
      have hsum : ∑ j, z j = 0 := (hlast z).symm.trans (congrFun hz _)
      apply hne
      exact funext fun j => (sum_eq_zero_iff_of_nonpos (fun k _ => h k)).mp hsum j (mem_univ _)
    have hzero (j) (h : x j = 0) : z j = 0 := by
      simpa [hrow, h] using congrFun hz (.inr (.inl j))
    obtain ⟨a, _, hpos, hlt⟩ := subtract_step x z hx hzero hp
    let y := fun j => x j - a * z j
    have hsum : ∑ j, z j = 0 := (hlast z).symm.trans (congrFun hz _)
    have hyn : ∑ j, y j = 1 := by simp [y, sum_sub_distrib, ← mul_sum, hsum, hn]
    have hze : rationalMatrix A *ᵥ z = 0 := funext (fun i => congrFun hz (.inl i))
    have hye : rationalMatrix A *ᵥ y = 0 := by
      change rationalMatrix A *ᵥ (x - a • z) = 0
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, he, hze, smul_zero, sub_zero]
    obtain ⟨w, hw, hsub, hker, hbd⟩ := bounded_ray hM A hA y hpos hyn hye
    exact ⟨w, hw, fun j h => hsub j (by simp [y, h, hzero j h]), hker, hbd⟩
termination_by (posSet x).card
decreasing_by exact Finset.card_lt_card hlt


private theorem cone_expansion {p D M : ℕ} (hM : 1 ≤ M)
    (A : Matrix (Fin p) (Fin D) ℤ) (hA : ∀ i j, (A i j).natAbs ≤ M)
    (x : Fin D → ℚ) (hx : ∀ j, 0 ≤ x j) (he : rationalMatrix A *ᵥ x = 0) :
    ∃ (m : ℕ) (w : Fin m → Fin D → ℕ) (a : Fin m → ℚ),
      m ≤ (posSet x).card ∧ (∀ k, 0 ≤ a k) ∧
      (∀ j, x j = ∑ k, a k * (w k j : ℚ)) ∧
      (∀ k, rationalMatrix A *ᵥ (fun j => (w k j : ℚ)) = 0) ∧
      ∀ k j, w k j ≤ D.factorial * M ^ D := by
  classical
  by_cases h : x = 0
  · subst x
    exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun k => Fin.elim0 k, by simp, fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
  have hn : 0 < ∑ j, x j := by
    apply lt_of_le_of_ne (sum_nonneg (fun j _ => hx j))
    intro hz
    exact h (funext fun j => (sum_eq_zero_iff_of_nonneg (fun k _ => hx k)).mp hz.symm j (mem_univ _))
  let s := ∑ j, x j
  let y := s⁻¹ • x
  have hy : ∀ j, 0 ≤ y j := fun j => mul_nonneg (inv_nonneg.mpr hn.le) (hx j)
  have hys : ∑ j, y j = 1 := by
    change ∑ j, s⁻¹ * x j = 1
    rw [← mul_sum]; exact inv_mul_cancel₀ hn.ne'
  have hye : rationalMatrix A *ᵥ y = 0 := by simp [y, Matrix.mulVec_smul, he]
  obtain ⟨v, hv, hzero, hvker, hvbd⟩ := bounded_ray hM A hA y hy hys hye
  let z := fun j => (v j : ℚ)
  obtain ⟨j, hj⟩ := hv
  obtain ⟨t, ht, hpos, hlt⟩ := subtract_step x z hx
    (fun j hj => by simp [z, hzero j (by simp [y, hj])])
    ⟨j, by change (0 : ℚ) < (v j : ℚ); exact_mod_cast hj⟩
  let x' := x - t • z
  have hxe : rationalMatrix A *ᵥ x' = 0 := by
    simp [x', Matrix.mulVec_sub, Matrix.mulVec_smul, he, z, hvker]
  obtain ⟨m, u, b, hm, hb, hrepr, hker, hbd⟩ := cone_expansion hM A hA x' hpos hxe
  refine ⟨m + 1, Fin.cons v u, Fin.cons t b, ?_, Fin.cases ht.le hb, ?_,
    Fin.cases hvker hker, Fin.cases hvbd hbd⟩
  · exact Nat.succ_le_of_lt (lt_of_le_of_lt hm (card_lt_card hlt))
  · intro j
    rw [Fin.sum_univ_succ]
    simpa [x', z] using (show x j = t * z j + ∑ k, b k * (u k j : ℚ) by
      have hh := hrepr j
      change x j - t * z j = _ at hh
      linarith)
termination_by (posSet x).card
decreasing_by exact Finset.card_lt_card hlt


private theorem mulVec_eq_zero_int {p D : ℕ} (A : Matrix (Fin p) (Fin D) ℤ) (v : Fin D → ℕ)
    (h : rationalMatrix A *ᵥ (fun j => (v j : ℚ)) = 0) :
    ∀ i : Fin p, ∑ j : Fin D, A i j * (v j : ℤ) = 0 := by
  intro i
  have hi := congrFun h i
  simp only [rationalMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
    Pi.zero_apply] at hi
  have hcast : ((∑ j : Fin D, A i j * (v j : ℤ) : ℤ) : ℚ) = 0 := by
    push_cast
    exact hi
  exact Int.cast_eq_zero.mp hcast

theorem integer_cone_decomp {p d M : ℕ} (hM : 1 ≤ M)
    (H : Fin p → Fin d → ℤ) (c : Fin p → ℤ)
    (hH : ∀ i j, (H i j).natAbs ≤ M) (hc : ∀ i, (c i).natAbs ≤ M)
    (xStar : Fin d → ℕ) (hsol : ∀ i, ∑ j : Fin d, H i j * (xStar j : ℤ) = c i) :
    ∃ (x0 : Fin d → ℕ) (r : ℕ) (v : Fin r → Fin d → ℕ) (t : Fin r → ℕ),
      r ≤ d ∧
      (∀ i, ∑ j : Fin d, H i j * (x0 j : ℤ) = c i) ∧
      (∀ k i, ∑ j : Fin d, H i j * (v k j : ℤ) = 0) ∧
      (∀ j, xStar j = x0 j + ∑ k : Fin r, t k * v k j) ∧
      (∀ j, x0 j ≤ coneResBound d M) ∧
      (∀ k j, v k j ≤ coneRayBound d M) := by
  classical
  let A : Matrix (Fin p) (Fin (d + 1)) ℤ :=
    Matrix.of fun i j => Fin.lastCases (-c i) (fun j0 => H i j0) j
  have hA : ∀ i j, (A i j).natAbs ≤ M := by
    intro i j
    refine Fin.lastCases ?_ ?_ j
    · simpa [A] using hc i
    · intro j0
      simpa [A] using hH i j0
  let yStar : Fin (d + 1) → ℕ := Fin.lastCases 1 xStar
  let xQ : Fin (d + 1) → ℚ := fun j => (yStar j : ℚ)
  have hxQ : ∀ j, 0 ≤ xQ j := fun j => Nat.cast_nonneg _
  have hAQ : rationalMatrix A *ᵥ xQ = 0 := by
    funext i
    simp only [rationalMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      Pi.zero_apply, Fin.sum_univ_castSucc, A, xQ, yStar, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, Nat.cast_one, Int.cast_neg, mul_one]
    have hi : ((∑ j : Fin d, H i j * (xStar j : ℤ) : ℤ) : ℚ) = (c i : ℚ) := by
      exact_mod_cast hsol i
    push_cast at hi
    linarith
  obtain ⟨m, w, a, hm, ha, hrepr, hker, hbd⟩ := cone_expansion hM A hA xQ hxQ hAQ
  have hm_le : m ≤ d + 1 := by
    have hcard : (posSet xQ).card ≤ Fintype.card (Fin (d + 1)) := card_le_univ _
    simp only [Fintype.card_fin] at hcard
    exact le_trans hm hcard
  let q : Fin m → ℕ := fun k => ⌊a k⌋₊
  let theta : Fin m → ℚ := fun k => a k - (q k : ℚ)
  have hth_nn : ∀ k, 0 ≤ theta k := fun k => sub_nonneg.mpr (Nat.floor_le (ha k))
  have hth_lt : ∀ k, theta k < 1 := fun k => by
    have h1 := Nat.lt_floor_add_one (a k)
    dsimp only [theta, q]
    linarith
  have hq_le : ∀ j : Fin (d + 1), ∑ k : Fin m, q k * w k j ≤ yStar j := by
    intro j
    have h1 : ((∑ k : Fin m, q k * w k j : ℕ) : ℚ) ≤ (yStar j : ℚ) := by
      calc
        ((∑ k : Fin m, q k * w k j : ℕ) : ℚ)
            = ∑ k : Fin m, (q k : ℚ) * (w k j : ℚ) := by push_cast; rfl
        _ ≤ ∑ k : Fin m, a k * (w k j : ℚ) := by
            refine sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (Nat.floor_le (ha k)) (Nat.cast_nonneg _))
        _ = xQ j := (hrepr j).symm
        _ = (yStar j : ℚ) := rfl
    exact_mod_cast h1
  let y0 : Fin (d + 1) → ℕ := fun j => yStar j - ∑ k : Fin m, q k * w k j
  have hy0_add : ∀ j, yStar j = y0 j + ∑ k : Fin m, q k * w k j := fun j =>
    (Nat.sub_add_cancel (hq_le j)).symm
  have hy0_eq : ∀ j, (y0 j : ℚ) = ∑ k : Fin m, theta k * (w k j : ℚ) := by
    intro j
    have hsub : (y0 j : ℚ) = (yStar j : ℚ) - ((∑ k : Fin m, q k * w k j : ℕ) : ℚ) :=
      Nat.cast_sub (hq_le j)
    rw [hsub]
    change (xQ j) - ((∑ k : Fin m, q k * w k j : ℕ) : ℚ) = _
    rw [hrepr j]
    push_cast
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun k _ => by dsimp only [theta]; ring)
  have hy0_bd : ∀ j, y0 j ≤ (d + 1) * coneRayBound d M := by
    intro j
    have h1 : (y0 j : ℚ) ≤ ((d + 1) * coneRayBound d M : ℕ) := by
      rw [hy0_eq j]
      calc
        ∑ k : Fin m, theta k * (w k j : ℚ)
            ≤ ∑ _k : Fin m, (coneRayBound d M : ℚ) := by
              refine sum_le_sum (fun k _ => ?_)
              have hwk : (w k j : ℚ) ≤ (coneRayBound d M : ℚ) := by exact_mod_cast hbd k j
              calc
                theta k * (w k j : ℚ) ≤ 1 * (w k j : ℚ) :=
                  mul_le_mul_of_nonneg_right (hth_lt k).le (Nat.cast_nonneg _)
                _ = (w k j : ℚ) := one_mul _
                _ ≤ (coneRayBound d M : ℚ) := hwk
        _ = (m : ℚ) * (coneRayBound d M : ℚ) := by simp
        _ ≤ ((d + 1 : ℕ) : ℚ) * (coneRayBound d M : ℚ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) (Nat.cast_nonneg _)
        _ = (((d + 1) * coneRayBound d M : ℕ) : ℚ) := by push_cast; rfl
    exact_mod_cast h1
  have hw_int : ∀ k i, ∑ j : Fin d, H i j * (w k (Fin.castSucc j) : ℤ) - c i * (w k (Fin.last d) : ℤ) = 0 := by
    intro k i
    have h1 := mulVec_eq_zero_int A (w k) (hker k) i
    rw [Fin.sum_univ_castSucc] at h1
    simp only [A, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last] at h1
    linarith
  have hy0_int : ∀ i, ∑ j : Fin d, H i j * (y0 (Fin.castSucc j) : ℤ) - c i * (y0 (Fin.last d) : ℤ) = 0 := by
    intro i
    have hq0 : rationalMatrix A *ᵥ (fun j => (y0 j : ℚ)) = 0 := by
      have hvec : (fun j => (y0 j : ℚ)) = ∑ k : Fin m, theta k • (fun j => (w k j : ℚ)) := by
        funext j
        rw [hy0_eq j, Finset.sum_apply]
        exact sum_congr rfl (fun k _ => by simp)
      rw [hvec, Matrix.mulVec_sum]
      refine sum_eq_zero (fun k _ => ?_)
      rw [Matrix.mulVec_smul, hker k, smul_zero]
    have h1 := mulVec_eq_zero_int A y0 hq0 i
    rw [Fin.sum_univ_castSucc] at h1
    simp only [A, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last] at h1
    linarith
  have hlast : 1 = y0 (Fin.last d) + ∑ k : Fin m, q k * w k (Fin.last d) := by
    simpa [yStar] using hy0_add (Fin.last d)
  by_cases hy1 : y0 (Fin.last d) = 1
  · have hsum0 : ∑ k : Fin m, q k * w k (Fin.last d) = 0 := by omega
    have hqk0 : ∀ k : Fin m, q k * w k (Fin.last d) = 0 := fun k =>
      (sum_eq_zero_iff.mp hsum0) k (mem_univ k)
    have hex_nz : ∃ k0 : Fin m, w k0 (Fin.last d) ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : (y0 (Fin.last d) : ℚ) = 0 := by
        rw [hy0_eq]
        exact sum_eq_zero (fun k _ => by simp [h k])
      rw [hy1] at h0
      norm_num at h0
    obtain ⟨k0, hk0⟩ := hex_nz
    let S : Finset (Fin m) := univ.filter (fun k => w k (Fin.last d) = 0)
    have hS_lt : S.card < m := by
      have hsub : S ⊂ univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨subset_univ _, fun he => ?_⟩
        have hm0 : k0 ∈ S := he ▸ mem_univ k0
        simp [S, hk0] at hm0
      simpa using Finset.card_lt_card hsub
    let e : Fin S.card ≃ S := S.equivFin.symm
    refine ⟨fun j => y0 (Fin.castSucc j), S.card,
      fun idx j => w (e idx).1 (Fin.castSucc j),
      fun idx => q (e idx).1,
      by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have h1 := hy0_int i
      rw [hy1, Nat.cast_one, mul_one] at h1
      linarith
    · intro idx i
      have h1 := hw_int (e idx).1 i
      have hw0 : w (e idx).1 (Fin.last d) = 0 := (mem_filter.mp (e idx).2).2
      rw [hw0, Nat.cast_zero, mul_zero, sub_zero] at h1
      exact h1
    · intro j
      have h1 : xStar j = y0 (Fin.castSucc j) + ∑ k : Fin m, q k * w k (Fin.castSucc j) := by
        simpa [yStar] using hy0_add (Fin.castSucc j)
      rw [h1]
      congr 1
      have hfilt : ∑ k : Fin m, q k * w k (Fin.castSucc j) = ∑ k ∈ S, q k * w k (Fin.castSucc j) := by
        rw [← sum_subset (subset_univ S)]
        intro k _ hkS
        have hwnz : w k (Fin.last d) ≠ 0 := by simpa [S] using hkS
        have hqz : q k = 0 := (Nat.mul_eq_zero.mp (hqk0 k)).resolve_right hwnz
        simp [hqz]
      rw [hfilt]
      exact ((Fintype.sum_equiv e (fun idx => q (e idx).1 * w (e idx).1 (Fin.castSucc j))
        (fun s => q s.1 * w s.1 (Fin.castSucc j)) (fun _ => rfl)).trans
        (sum_coe_sort S (fun k => q k * w k (Fin.castSucc j)))).symm
    · intro j
      have h1 := hy0_bd (Fin.castSucc j)
      unfold coneResBound coneRayBound at *
      have h2 : (d + 1) * ((d + 1).factorial * M ^ (d + 1)) ≤ (d + 2) * (d + 1).factorial * M ^ (d + 1) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact le_trans h1 h2
    · intro idx j
      exact hbd (e idx).1 (Fin.castSucc j)
  · have hy0z : y0 (Fin.last d) = 0 := by omega
    have hsum1 : ∑ k : Fin m, q k * w k (Fin.last d) = 1 := by omega
    have hex_one : ∃ k0 : Fin m, q k0 * w k0 (Fin.last d) = 1 ∧
        ∀ k : Fin m, k ≠ k0 → q k * w k (Fin.last d) = 0 := by
      have hpos : ∃ k0 : Fin m, 0 < q k0 * w k0 (Fin.last d) := by
        by_contra h
        push Not at h
        have hz : ∑ k : Fin m, q k * w k (Fin.last d) = 0 :=
          sum_eq_zero (fun k _ => Nat.eq_zero_of_le_zero (h k))
        omega
      obtain ⟨k0, hk0⟩ := hpos
      have hrest : q k0 * w k0 (Fin.last d) + ∑ k ∈ univ.erase k0, q k * w k (Fin.last d) = 1 := by
        rw [← hsum1]
        exact add_sum_erase univ (fun k => q k * w k (Fin.last d)) (mem_univ k0)
      have hk0_eq : q k0 * w k0 (Fin.last d) = 1 := by omega
      have hrem0 : ∑ k ∈ univ.erase k0, q k * w k (Fin.last d) = 0 := by omega
      refine ⟨k0, hk0_eq, fun k hne => ?_⟩
      exact (sum_eq_zero_iff.mp hrem0) k (mem_erase.mpr ⟨hne, mem_univ k⟩)
    obtain ⟨k0, hk0_eq, hk_other⟩ := hex_one
    have hqk0_one : q k0 = 1 := (mul_eq_one.mp hk0_eq).1
    have hwk0_one : w k0 (Fin.last d) = 1 := (mul_eq_one.mp hk0_eq).2
    let S : Finset (Fin m) := univ.filter (fun k => k ≠ k0 ∧ w k (Fin.last d) = 0)
    have hS_lt : S.card < m := by
      have hsub : S ⊂ univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨subset_univ _, fun he => ?_⟩
        have hm0 : k0 ∈ S := he ▸ mem_univ k0
        simp [S] at hm0
      simpa using Finset.card_lt_card hsub
    let e : Fin S.card ≃ S := S.equivFin.symm
    refine ⟨fun j => y0 (Fin.castSucc j) + w k0 (Fin.castSucc j), S.card,
      fun idx j => w (e idx).1 (Fin.castSucc j),
      fun idx => q (e idx).1,
      by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have h1 := hy0_int i
      have h2 := hw_int k0 i
      rw [hy0z, Nat.cast_zero, mul_zero, sub_zero] at h1
      rw [hwk0_one, Nat.cast_one, mul_one] at h2
      have hsum : ∑ j : Fin d, H i j * ((y0 (Fin.castSucc j) + w k0 (Fin.castSucc j) : ℕ) : ℤ) =
          (∑ j : Fin d, H i j * (y0 (Fin.castSucc j) : ℤ)) +
          (∑ j : Fin d, H i j * (w k0 (Fin.castSucc j) : ℤ)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun j _ => by push_cast; ring)
      rw [hsum]
      linarith
    · intro idx i
      have h1 := hw_int (e idx).1 i
      have hw0 : w (e idx).1 (Fin.last d) = 0 := (mem_filter.mp (e idx).2).2.2
      rw [hw0, Nat.cast_zero, mul_zero, sub_zero] at h1
      exact h1
    · intro j
      have h1 : xStar j = y0 (Fin.castSucc j) + ∑ k : Fin m, q k * w k (Fin.castSucc j) := by
        simpa [yStar] using hy0_add (Fin.castSucc j)
      rw [h1, ← add_sum_erase _ _ (mem_univ k0), hqk0_one, one_mul, ← add_assoc]
      congr 1
      have hfilt : ∑ k ∈ univ.erase k0, q k * w k (Fin.castSucc j) =
          ∑ k ∈ S, q k * w k (Fin.castSucc j) := by
        have hsub : S ⊆ univ.erase k0 := by
          intro k hk
          exact mem_erase.mpr ⟨(mem_filter.mp hk).2.1, mem_univ k⟩
        rw [← sum_subset hsub]
        intro k hkE hkS
        have hne : k ≠ k0 := (mem_erase.mp hkE).1
        have hwnz : w k (Fin.last d) ≠ 0 := by
          intro hwz
          exact hkS (mem_filter.mpr ⟨mem_univ k, hne, hwz⟩)
        have hqz : q k = 0 := (Nat.mul_eq_zero.mp (hk_other k hne)).resolve_right hwnz
        simp [hqz]
      rw [hfilt]
      exact ((Fintype.sum_equiv e (fun idx => q (e idx).1 * w (e idx).1 (Fin.castSucc j))
        (fun s => q s.1 * w s.1 (Fin.castSucc j)) (fun _ => rfl)).trans
        (sum_coe_sort S (fun k => q k * w k (Fin.castSucc j)))).symm
    · intro j
      have h1 := hy0_bd (Fin.castSucc j)
      have h2 := hbd k0 (Fin.castSucc j)
      change y0 (Fin.castSucc j) + w k0 (Fin.castSucc j) ≤ coneResBound d M
      unfold coneResBound coneRayBound at *
      have h3 : (d + 1) * ((d + 1).factorial * M ^ (d + 1)) + (d + 1).factorial * M ^ (d + 1) =
          (d + 2) * (d + 1).factorial * M ^ (d + 1) := by ring
      omega
    · intro idx j
      exact hbd (e idx).1 (Fin.castSucc j)

theorem integer_linear_bounded_sol {p d M : ℕ} (hM : 1 ≤ M)
    (H : Fin p → Fin d → ℤ) (c : Fin p → ℤ)
    (hH : ∀ i j, (H i j).natAbs ≤ M) (hc : ∀ i, (c i).natAbs ≤ M)
    (xStar : Fin d → ℕ) (hsol : ∀ i, ∑ j : Fin d, H i j * (xStar j : ℤ) = c i) :
    ∃ x0 : Fin d → ℕ,
      (∀ i, ∑ j : Fin d, H i j * (x0 j : ℤ) = c i) ∧
      (∀ j, x0 j ≤ coneResBound d M) := by
  obtain ⟨x0, _, _, _, _, hx0, _, _, hxbd, _⟩ := integer_cone_decomp hM H c hH hc xStar hsol
  exact ⟨x0, hx0, hxbd⟩

def polyConeBound (n p M : ℕ) : ℕ := coneResBound (2 * n + p) M

theorem polyhedron_cone_decomp {n p M : ℕ} (hM : 1 ≤ M)
    (Q : Fin p → Fin n → ℤ) (b : Fin p → ℤ)
    (hQ : ∀ i j, (Q i j).natAbs ≤ M) (hb : ∀ i, (b i).natAbs ≤ M)
    (lStar : Fin n → ℤ) (hsol : ∀ i, ∑ j : Fin n, Q i j * lStar j ≤ b i) :
    ∃ (b0 : Fin n → ℤ) (r : ℕ) (u : Fin r → Fin n → ℤ) (tStar : Fin r → ℕ),
      r ≤ 2 * n + p ∧
      (∀ j, lStar j = b0 j + ∑ k : Fin r, (tStar k : ℤ) * u k j) ∧
      (∀ t : Fin r → ℕ, ∀ i, ∑ j : Fin n, Q i j * (b0 j + ∑ k : Fin r, (t k : ℤ) * u k j) ≤ b i) ∧
      (∀ j, (b0 j).natAbs ≤ polyConeBound n p M) ∧
      (∀ k j, (u k j).natAbs ≤ polyConeBound n p M) := by
  let eIdx : Fin n ⊕ Fin n ⊕ Fin p ≃ Fin (2 * n + p) :=
    (Equiv.sumAssoc (Fin n) (Fin n) (Fin p)).symm.trans
      (((finSumFinEquiv (m := n) (n := n)).sumCongr (Equiv.refl (Fin p))).trans
        (finSumFinEquiv (m := n + n) (n := p)) |>.trans
          (finCongr (by omega)))
  let H : Fin p → Fin (2 * n + p) → ℤ := fun i idx =>
    match eIdx.symm idx with
    | .inl j => Q i j
    | .inr (.inl j) => -Q i j
    | .inr (.inr i') => if i' = i then 1 else 0
  have hH : ∀ i idx, (H i idx).natAbs ≤ M := by
    intro i idx
    dsimp only [H]
    rcases eIdx.symm idx with j | (j | i')
    · exact hQ i j
    · rw [Int.natAbs_neg]; exact hQ i j
    · by_cases hi' : i' = i
      · simp [hi', hM]
      · simp [hi']
  let xStar : Fin (2 * n + p) → ℕ := fun idx =>
    match eIdx.symm idx with
    | .inl j => (lStar j).toNat
    | .inr (.inl j) => (-lStar j).toNat
    | .inr (.inr i') => (b i' - ∑ j : Fin n, Q i' j * lStar j).toNat
  have hsum_eval : ∀ (y : Fin (2 * n + p) → ℕ) (i : Fin p),
      ∑ idx : Fin (2 * n + p), H i idx * (y idx : ℤ) =
        (∑ j : Fin n, Q i j * ((y (eIdx (.inl j)) : ℤ) - (y (eIdx (.inr (.inl j))) : ℤ))) +
        (y (eIdx (.inr (.inr i))) : ℤ) := by
    intro y i
    rw [← Fintype.sum_equiv eIdx (fun s => H i (eIdx s) * (y (eIdx s) : ℤ))
      (fun idx => H i idx * (y idx : ℤ)) (fun _ => rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [H, Equiv.symm_apply_apply]
    have h3 : (∑ x : Fin p, (if x = i then (1 : ℤ) else 0) * (y (eIdx (.inr (.inr x))) : ℤ)) =
        (y (eIdx (.inr (.inr i))) : ℤ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [hx]
      · intro hi; exact absurd (mem_univ i) hi
    rw [h3, ← add_assoc]
    congr 1
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  have hsol' : ∀ i : Fin p, ∑ idx : Fin (2 * n + p), H i idx * (xStar idx : ℤ) = b i := by
    intro i
    rw [hsum_eval]
    simp only [xStar, Equiv.symm_apply_apply]
    have hsplit : ∀ j : Fin n, ((lStar j).toNat : ℤ) - ((-lStar j).toNat : ℤ) = lStar j := by
      intro j
      omega
    have hslack : ((b i - ∑ j : Fin n, Q i j * lStar j).toNat : ℤ) =
        b i - ∑ j : Fin n, Q i j * lStar j :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hsol i))
    simp only [hsplit, hslack]
    ring
  obtain ⟨x0, r, v, tStar, hr, hx0, hv, hdecomp, hx0_bd, hv_bd⟩ :=
    integer_cone_decomp hM H b hH hb xStar hsol'
  let b0 : Fin n → ℤ := fun j => (x0 (eIdx (.inl j)) : ℤ) - (x0 (eIdx (.inr (.inl j))) : ℤ)
  let u : Fin r → Fin n → ℤ := fun k j =>
    (v k (eIdx (.inl j)) : ℤ) - (v k (eIdx (.inr (.inl j))) : ℤ)
  refine ⟨b0, r, u, tStar, hr, ?_, ?_, ?_, ?_⟩
  · intro j
    have h1 := hdecomp (eIdx (.inl j))
    have h2 := hdecomp (eIdx (.inr (.inl j)))
    simp only [xStar, Equiv.symm_apply_apply] at h1 h2
    have hl : lStar j = ((lStar j).toNat : ℤ) - ((-lStar j).toNat : ℤ) := by omega
    rw [hl, h1, h2]
    dsimp only [b0, u]
    push_cast
    have : ∑ k : Fin r, (tStar k : ℤ) * ((v k (eIdx (.inl j)) : ℤ) - (v k (eIdx (.inr (.inl j))) : ℤ)) =
        (∑ k : Fin r, (tStar k : ℤ) * (v k (eIdx (.inl j)) : ℤ)) -
        (∑ k : Fin r, (tStar k : ℤ) * (v k (eIdx (.inr (.inl j))) : ℤ)) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun k _ => by ring)
    linarith
  · intro t i
    have h0 := hx0 i
    rw [hsum_eval] at h0
    have hvk : ∀ k : Fin r,
        (∑ j : Fin n, Q i j * u k j) + (v k (eIdx (.inr (.inr i))) : ℤ) = 0 := fun k => by
      have hk := hv k i
      rw [hsum_eval] at hk
      exact hk
    have htot : ∑ j : Fin n, Q i j * (b0 j + ∑ k : Fin r, (t k : ℤ) * u k j) =
        (∑ j : Fin n, Q i j * b0 j) + ∑ k : Fin r, (t k : ℤ) * (∑ j : Fin n, Q i j * u k j) := by
      have h1 : ∀ j : Fin n, Q i j * (b0 j + ∑ k : Fin r, (t k : ℤ) * u k j) =
          Q i j * b0 j + ∑ k : Fin r, (t k : ℤ) * (Q i j * u k j) := fun j => by
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact sum_congr rfl (fun k _ => by ring)
      simp_rw [h1, sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      exact sum_congr rfl (fun k _ => by rw [Finset.mul_sum])
    rw [htot]
    have h0' : ∑ j : Fin n, Q i j * b0 j ≤ b i := by
      have : (0 : ℤ) ≤ (x0 (eIdx (.inr (.inr i))) : ℤ) := Nat.cast_nonneg _
      linarith
    have hnonpos : ∑ k : Fin r, (t k : ℤ) * (∑ j : Fin n, Q i j * u k j) ≤ 0 := by
      refine sum_nonpos (fun k _ => ?_)
      have hv_le : ∑ j : Fin n, Q i j * u k j ≤ 0 := by
        have : (0 : ℤ) ≤ (v k (eIdx (.inr (.inr i))) : ℤ) := Nat.cast_nonneg _
        linarith [hvk k]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hv_le
    linarith
  · intro j
    have h1 := hx0_bd (eIdx (.inl j))
    have h2 := hx0_bd (eIdx (.inr (.inl j)))
    dsimp only [b0, polyConeBound]
    omega
  · intro k j
    have h1 := hv_bd k (eIdx (.inl j))
    have h2 := hv_bd k (eIdx (.inr (.inl j)))
    have hle : coneRayBound (2 * n + p) M ≤ coneResBound (2 * n + p) M := by
      unfold coneRayBound coneResBound
      rw [mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [u, polyConeBound]
    omega

/-! ### Part 1B: Primrec bounds and ComputablePred bounded-search wrapper -/

open OMA.S_mo_156457

def coeffAbs (c : SignedCoefficient) : ℕ := (decode c).natAbs

def listMaxAbs (l : List SignedCoefficient) : ℕ :=
  l.foldl (fun acc c => max acc (coeffAbs c)) 0

def rowsMaxAbs (rows : List (SignedCoefficient × List SignedCoefficient)) : ℕ :=
  rows.foldl (fun acc row => max acc (max (coeffAbs row.1) (listMaxAbs row.2))) 0

def inputDim (input : Coefficients) : ℕ := input.2.2.2.2.length

def inputMaxCoeff (input : Coefficients) : ℕ :=
  1 + max (max (coeffAbs input.1) (coeffAbs input.2.1))
          (max (max (listMaxAbs input.2.2.1) (listMaxAbs input.2.2.2.1)) (rowsMaxAbs input.2.2.2.2))

theorem one_le_inputMaxCoeff (input : Coefficients) : 1 ≤ inputMaxCoeff input := by
  unfold inputMaxCoeff
  omega

private theorem le_foldl_max {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ), init ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], _ => le_rfl
  | x :: xs, init => le_trans (le_max_left init (f x)) (le_foldl_max f xs (max init (f x)))

private theorem mem_le_foldl_max {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ) {x : α}, x ∈ l → f x ≤ l.foldl (fun acc y => max acc (f y)) init
  | [], _, _, h => nomatch h
  | y :: ys, init, x, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right init (f x)) (le_foldl_max f ys _)
    · exact mem_le_foldl_max f ys (max init (f y)) hmem

theorem coeffAbs_const_le (input : Coefficients) :
    (decode input.1).natAbs ≤ inputMaxCoeff input := by
  change coeffAbs input.1 ≤ inputMaxCoeff input
  unfold inputMaxCoeff
  omega

theorem coeffAbs_kWeight_le (input : Coefficients) :
    (decode input.2.1).natAbs ≤ inputMaxCoeff input := by
  change coeffAbs input.2.1 ≤ inputMaxCoeff input
  unfold inputMaxCoeff
  omega

theorem coeffAbs_rWeights_le (input : Coefficients) {c : SignedCoefficient}
    (hc : c ∈ input.2.2.1) : (decode c).natAbs ≤ inputMaxCoeff input := by
  have h1 : coeffAbs c ≤ listMaxAbs input.2.2.1 := mem_le_foldl_max coeffAbs input.2.2.1 0 hc
  change coeffAbs c ≤ inputMaxCoeff input
  unfold inputMaxCoeff
  omega

theorem coeffAbs_lWeights_le (input : Coefficients) {c : SignedCoefficient}
    (hc : c ∈ input.2.2.2.1) : (decode c).natAbs ≤ inputMaxCoeff input := by
  have h1 : coeffAbs c ≤ listMaxAbs input.2.2.2.1 := mem_le_foldl_max coeffAbs input.2.2.2.1 0 hc
  change coeffAbs c ≤ inputMaxCoeff input
  unfold inputMaxCoeff
  omega

theorem coeffAbs_rows_le (input : Coefficients)
    {row : SignedCoefficient × List SignedCoefficient} (hrow : row ∈ input.2.2.2.2) :
    (decode row.1).natAbs ≤ inputMaxCoeff input ∧
      ∀ c ∈ row.2, (decode c).natAbs ≤ inputMaxCoeff input := by
  have h1 : max (coeffAbs row.1) (listMaxAbs row.2) ≤ rowsMaxAbs input.2.2.2.2 :=
    mem_le_foldl_max (fun r : SignedCoefficient × List SignedCoefficient => max (coeffAbs r.1) (listMaxAbs r.2))
      input.2.2.2.2 0 hrow
  refine ⟨?_, ?_⟩
  · change coeffAbs row.1 ≤ inputMaxCoeff input
    unfold inputMaxCoeff
    omega
  · intro c hc
    have h2 : coeffAbs c ≤ listMaxAbs row.2 := mem_le_foldl_max coeffAbs row.2 0 hc
    change coeffAbs c ≤ inputMaxCoeff input
    unfold inputMaxCoeff
    omega

theorem primrec_factorial : Primrec Nat.factorial := by
  have h : Primrec (Nat.rec (motive := fun _ => ℕ) 1 (fun k acc => (k + 1) * acc)) :=
    Primrec.nat_rec₁ 1
      (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) Primrec.snd)
  refine h.of_eq (fun n => ?_)
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.factorial_succ]
    exact congrArg ((k + 1) * ·) ih

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have h : Primrec₂ (fun a (n : ℕ) => n.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * a)) := by
    refine Primrec.nat_rec (g := fun a (p : ℕ × ℕ) => p.2 * a) (Primrec.const 1) ?_
    exact Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  refine h.of_eq (fun a n => ?_)
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact congrArg (· * a) ih

private theorem primrec_max : Primrec₂ (max : ℕ → ℕ → ℕ) := by
  have h : Primrec₂ (fun a b : ℕ => a + (b - a)) :=
    Primrec.nat_add.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
  exact h.of_eq (fun a b => by omega)

private theorem primrec_coeffAbs : Primrec coeffAbs := by
  have h : Primrec (fun c : SignedCoefficient => (c.1 - c.2) + (c.2 - c.1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
      (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
  exact h.of_eq (fun c => by unfold coeffAbs decode; omega)

private theorem primrec_listMaxAbs : Primrec listMaxAbs := by
  unfold listMaxAbs
  refine Primrec.list_foldl (f := fun l : List SignedCoefficient => l) (g := fun _ => (0 : ℕ))
    (h := fun _ p => max p.1 (coeffAbs p.2)) Primrec.id (Primrec.const 0) ?_
  exact primrec_max.comp (Primrec.fst.comp Primrec.snd)
    (primrec_coeffAbs.comp (Primrec.snd.comp Primrec.snd))

private theorem primrec_rowsMaxAbs : Primrec rowsMaxAbs := by
  unfold rowsMaxAbs
  refine Primrec.list_foldl
    (f := fun rows : List (SignedCoefficient × List SignedCoefficient) => rows)
    (g := fun _ => (0 : ℕ))
    (h := fun _ p => max p.1 (max (coeffAbs p.2.1) (listMaxAbs p.2.2)))
    Primrec.id (Primrec.const 0) ?_
  exact primrec_max.comp (Primrec.fst.comp Primrec.snd)
    (primrec_max.comp
      (primrec_coeffAbs.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (primrec_listMaxAbs.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

theorem primrec_inputDim : Primrec inputDim :=
  Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

theorem primrec_inputMaxCoeff : Primrec inputMaxCoeff := by
  unfold inputMaxCoeff
  exact Primrec.nat_add.comp (Primrec.const 1)
    (primrec_max.comp
      (primrec_max.comp
        (primrec_coeffAbs.comp Primrec.fst)
        (primrec_coeffAbs.comp (Primrec.fst.comp Primrec.snd)))
      (primrec_max.comp
        (primrec_max.comp
          (primrec_listMaxAbs.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (primrec_listMaxAbs.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
        (primrec_rowsMaxAbs.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))

private def sAdd (p q : SignedCoefficient) : SignedCoefficient := (p.1 + q.1, p.2 + q.2)

private def sMul (p q : SignedCoefficient) : SignedCoefficient :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)

private def sLe (p q : SignedCoefficient) : Prop := p.1 + q.2 ≤ q.1 + p.2

private def sEq (p q : SignedCoefficient) : Prop := p.1 + q.2 = q.1 + p.2

private theorem decode_sAdd (p q : SignedCoefficient) :
    decode (sAdd p q) = decode p + decode q := by
  unfold decode sAdd
  push_cast
  ring

private theorem decode_sMul (p q : SignedCoefficient) :
    decode (sMul p q) = decode p * decode q := by
  unfold decode sMul
  push_cast
  ring

private theorem sLe_iff (p q : SignedCoefficient) : sLe p q ↔ decode p ≤ decode q := by
  unfold sLe decode
  omega

private theorem sEq_iff (p q : SignedCoefficient) : sEq p q ↔ decode p = decode q := by
  unfold sEq decode
  omega

private theorem primrec_sAdd : Primrec₂ sAdd :=
  Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

private theorem primrec_sMul : Primrec₂ sMul :=
  Primrec.pair
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))

private theorem primrec_sLe {α : Type*} [Primcodable α] {f g : α → SignedCoefficient}
    (hf : Primrec f) (hg : Primrec g) : PrimrecPred (fun a => sLe (f a) (g a)) :=
  Primrec.nat_le.comp
    (Primrec.nat_add.comp (Primrec.fst.comp hf) (Primrec.snd.comp hg))
    (Primrec.nat_add.comp (Primrec.fst.comp hg) (Primrec.snd.comp hf))

private theorem primrec_sEq {α : Type*} [Primcodable α] {f g : α → SignedCoefficient}
    (hf : Primrec f) (hg : Primrec g) : PrimrecPred (fun a => sEq (f a) (g a)) :=
  Primrec.eq.comp
    (Primrec.nat_add.comp (Primrec.fst.comp hf) (Primrec.snd.comp hg))
    (Primrec.nat_add.comp (Primrec.fst.comp hg) (Primrec.snd.comp hf))

private def valAt (B code idx : ℕ) : SignedCoefficient :=
  ((code / (2 * B + 1) ^ idx) % (2 * B + 1), B)

private theorem primrec_valAt_comp {α : Type*} [Primcodable α]
    {fB fCode fIdx : α → ℕ} (hB : Primrec fB) (hCode : Primrec fCode) (hIdx : Primrec fIdx) :
    Primrec (fun a => valAt (fB a) (fCode a) (fIdx a)) := by
  have hbase : Primrec (fun a => 2 * fB a + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hB) (Primrec.const 1)
  have hpow : Primrec (fun a => (2 * fB a + 1) ^ fIdx a) :=
    primrec_pow.comp hbase hIdx
  have hdiv : Primrec (fun a => fCode a / (2 * fB a + 1) ^ fIdx a) :=
    Primrec.nat_div.comp hCode hpow
  have hmod : Primrec (fun a => (fCode a / (2 * fB a + 1) ^ fIdx a) % (2 * fB a + 1)) :=
    Primrec.nat_mod.comp hdiv hbase
  exact Primrec.pair hmod hB

private def foldRangeS (f : ℕ → SignedCoefficient) : ℕ → SignedCoefficient
  | 0 => (0, 0)
  | k + 1 => sAdd (foldRangeS f k) (f k)

private theorem foldRangeS_eq_natRec (f : ℕ → SignedCoefficient) (n : ℕ) :
    foldRangeS f n = Nat.rec (motive := fun _ => SignedCoefficient) (0, 0) (fun k acc => sAdd acc (f k)) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [foldRangeS, ih]

private theorem primrec_foldRangeS {α : Type*} [Primcodable α]
    {fn : α → ℕ} {f : α → ℕ → SignedCoefficient} (hn : Primrec fn) (hf : Primrec₂ f) :
    Primrec (fun a => foldRangeS (f a) (fn a)) := by
  have h : Primrec (fun a =>
      (fn a).rec (motive := fun _ => SignedCoefficient) (0, 0) (fun k acc => sAdd acc (f a k))) := by
    refine Primrec.nat_rec' (h := fun a (p : ℕ × SignedCoefficient) => sAdd p.2 (f a p.1))
      hn (Primrec.const (0, 0)) ?_
    exact primrec_sAdd.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  exact h.of_eq (fun a => (foldRangeS_eq_natRec (f a) (fn a)).symm)

private theorem decode_foldRangeS (f : ℕ → SignedCoefficient) (n : ℕ) :
    decode (foldRangeS f n) = ∑ j : Fin n, decode (f j.1) := by
  induction n with
  | zero => simp [foldRangeS, decode]
  | succ k ih =>
    rw [foldRangeS, decode_sAdd, ih, Fin.sum_univ_castSucc]
    rfl

private theorem list_sum_ofFn_eq {n : ℕ} (f : Fin n → ℤ) :
    (List.ofFn f).sum = ∑ j : Fin n, f j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.sum_cons, ih, Fin.sum_univ_succ]

private theorem dot_eq_fin_sum {n : ℕ} (w : List SignedCoefficient) (v : Fin n → ℤ) :
    dot w v = ∑ j : Fin n, decode (w.getD j.1 (0, 0)) * v j := by
  induction n generalizing w with
  | zero => simp [dot]
  | succ k ih =>
    cases w with
    | nil =>
      simp only [dot, List.zipWith_nil_left, List.sum_nil]
      symm
      exact sum_eq_zero (fun j _ => by simp [List.getD, decode])
    | cons c cs =>
      simp only [dot, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons]
      rw [Fin.sum_univ_succ]
      congr 1
      simpa [dot] using ih cs (fun j => v j.succ)

private def dotS (B code off : ℕ) (weights : List SignedCoefficient) (n : ℕ) : SignedCoefficient :=
  foldRangeS (fun j => sMul (weights.getD j (0, 0)) (valAt B code (off + j))) n

private def sumAS (B code n : ℕ) : SignedCoefficient :=
  foldRangeS (fun j => valAt B code j) n

private def rhsS (B code : ℕ) (rows : List (SignedCoefficient × List SignedCoefficient)) :
    SignedCoefficient :=
  foldRangeS (fun i =>
    let row := rows.getD i ((0, 0), [])
    sMul (valAt B code i) (sAdd row.1 (dotS B code (2 * rows.length) row.2 rows.length))) rows.length

private theorem decode_dotS (B code off : ℕ) (weights : List SignedCoefficient) (n : ℕ) :
    decode (dotS B code off weights n) =
      dot weights (fun j : Fin n => decode (valAt B code (off + j.1))) := by
  rw [dotS, decode_foldRangeS, dot_eq_fin_sum]
  exact sum_congr rfl (fun j _ => decode_sMul _ _)

private theorem decode_sumAS (B code n : ℕ) :
    decode (sumAS B code n) = (List.ofFn (fun j : Fin n => decode (valAt B code j.1))).sum := by
  rw [sumAS, decode_foldRangeS, list_sum_ofFn_eq]

private theorem decode_rhsS (B code : ℕ) (rows : List (SignedCoefficient × List SignedCoefficient)) :
    decode (rhsS B code rows) =
      (List.ofFn fun i : Fin rows.length =>
        let row := rows.get i
        decode (valAt B code i.1) *
          (decode row.1 + dot row.2 (fun j : Fin rows.length => decode (valAt B code (2 * rows.length + j.1))))).sum := by
  rw [rhsS, decode_foldRangeS, list_sum_ofFn_eq]
  refine sum_congr rfl (fun i _ => ?_)
  have hget : rows.getD i.1 ((0, 0), []) = rows.get i := by
    simp [List.getD]
  rw [hget, decode_sMul, decode_sAdd, decode_dotS]

private theorem primrec_dotS_comp {α : Type*} [Primcodable α]
    {fB fCode fOff fn : α → ℕ} {fW : α → List SignedCoefficient}
    (hB : Primrec fB) (hCode : Primrec fCode) (hOff : Primrec fOff)
    (hW : Primrec fW) (hn : Primrec fn) :
    Primrec (fun a => dotS (fB a) (fCode a) (fOff a) (fW a) (fn a)) := by
  unfold dotS
  refine primrec_foldRangeS hn ?_
  have hget : Primrec (fun p : α × ℕ => (fW p.1).getD p.2 (0, 0)) :=
    (Primrec.list_getD (0, 0)).comp (hW.comp Primrec.fst) Primrec.snd
  have hval : Primrec (fun p : α × ℕ => valAt (fB p.1) (fCode p.1) (fOff p.1 + p.2)) :=
    primrec_valAt_comp (hB.comp Primrec.fst) (hCode.comp Primrec.fst)
      (Primrec.nat_add.comp (hOff.comp Primrec.fst) Primrec.snd)
  exact primrec_sMul.comp hget hval

private theorem primrec_sumAS_comp {α : Type*} [Primcodable α]
    {fB fCode fn : α → ℕ} (hB : Primrec fB) (hCode : Primrec fCode) (hn : Primrec fn) :
    Primrec (fun a => sumAS (fB a) (fCode a) (fn a)) := by
  unfold sumAS
  exact primrec_foldRangeS hn
    (primrec_valAt_comp (hB.comp Primrec.fst) (hCode.comp Primrec.fst) Primrec.snd)

private theorem primrec_rhsS_comp {α : Type*} [Primcodable α]
    {fB fCode : α → ℕ} {fRows : α → List (SignedCoefficient × List SignedCoefficient)}
    (hB : Primrec fB) (hCode : Primrec fCode) (hRows : Primrec fRows) :
    Primrec (fun a => rhsS (fB a) (fCode a) (fRows a)) := by
  unfold rhsS
  refine primrec_foldRangeS (Primrec.list_length.comp hRows) ?_
  have hrow : Primrec (fun p : α × ℕ => (fRows p.1).getD p.2 ((0, 0), [])) :=
    (Primrec.list_getD ((0, 0), [])).comp (hRows.comp Primrec.fst) Primrec.snd
  have hlen : Primrec (fun p : α × ℕ => (fRows p.1).length) :=
    Primrec.list_length.comp (hRows.comp Primrec.fst)
  have hval : Primrec (fun p : α × ℕ => valAt (fB p.1) (fCode p.1) p.2) :=
    primrec_valAt_comp (hB.comp Primrec.fst) (hCode.comp Primrec.fst) Primrec.snd
  have hdot : Primrec (fun p : α × ℕ =>
      dotS (fB p.1) (fCode p.1) (2 * (fRows p.1).length) ((fRows p.1).getD p.2 ((0, 0), [])).2
        (fRows p.1).length) :=
    primrec_dotS_comp (hB.comp Primrec.fst) (hCode.comp Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 2) hlen)
      (Primrec.snd.comp hrow) hlen
  exact primrec_sMul.comp hval (primrec_sAdd.comp (Primrec.fst.comp hrow) hdot)

private def encodeDigits (base : ℕ) : ∀ m : ℕ, (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, digits => digits 0 + base * encodeDigits base m (fun j => digits j.succ)

private theorem encodeDigits_lt (base : ℕ) (hb : 1 ≤ base) :
    ∀ (m : ℕ) (digits : Fin m → ℕ), (∀ j, digits j < base) → encodeDigits base m digits < base ^ m
  | 0, _, _ => by simp [encodeDigits]
  | m + 1, digits, hd => by
    unfold encodeDigits
    have ih := encodeDigits_lt base hb m (fun j => digits j.succ) (fun j => hd j.succ)
    have h0 := hd 0
    have hpow : base ^ (m + 1) = base * base ^ m := by rw [pow_succ']
    rw [hpow]
    have h1 : encodeDigits base m (fun j => digits j.succ) + 1 ≤ base ^ m := ih
    have h2 : base * encodeDigits base m (fun j => digits j.succ) + base ≤ base * base ^ m := by
      simpa [mul_add] using Nat.mul_le_mul_left base h1
    omega

private theorem encodeDigits_decode (base : ℕ) (hb : 1 ≤ base) :
    ∀ (m : ℕ) (digits : Fin m → ℕ), (∀ j, digits j < base) →
      ∀ j : Fin m, (encodeDigits base m digits / base ^ j.1) % base = digits j
  | 0, _, _, j => Fin.elim0 j
  | m + 1, digits, hd, j => by
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, encodeDigits]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0)]
    · intro k
      simp only [Fin.val_succ, encodeDigits]
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (digits 0 + base * encodeDigits base m (fun i => digits i.succ)) / base =
          encodeDigits base m (fun i => digits i.succ) := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (hd 0), zero_add]
      rw [hdiv]
      exact encodeDigits_decode base hb m (fun i => digits i.succ) (fun i => hd i.succ) k

private def coordDefect (b code n i : ℕ) : ℕ :=
  let a := valAt b code i
  let r := valAt b code (n + i)
  let l := valAt b code (2 * n + i)
  let al := sMul a l
  (a.2 - a.1) + (r.2 - r.1) + ((r.1 + al.2) - (al.1 + r.2))

private def sumCoordDefect (b code n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumCoordDefect b code n k + coordDefect b code n k

private theorem coordDefect_eq_zero_iff (b code n i : ℕ) :
    coordDefect b code n i = 0 ↔
      sLe (0, 0) (valAt b code i) ∧
      sLe (0, 0) (valAt b code (n + i)) ∧
      sLe (valAt b code (n + i)) (sMul (valAt b code i) (valAt b code (2 * n + i))) := by
  unfold coordDefect sLe
  dsimp only
  omega

private theorem sumCoordDefect_eq_zero_iff (b code n : ℕ) :
    ∀ m : ℕ, sumCoordDefect b code n m = 0 ↔ ∀ i < m, coordDefect b code n i = 0
  | 0 => by simp [sumCoordDefect]
  | k + 1 => by
    rw [sumCoordDefect, Nat.add_eq_zero_iff, sumCoordDefect_eq_zero_iff b code n k]
    constructor
    · rintro ⟨hk, hlast⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hk i hlt
      · exact hlast
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

private theorem primrec_sumCoordDefect_comp {α : Type*} [Primcodable α]
    {fB fCode fn : α → ℕ} (hB : Primrec fB) (hCode : Primrec fCode) (hn : Primrec fn) :
    Primrec (fun a => sumCoordDefect (fB a) (fCode a) (fn a) (fn a)) := by
  have hstep : Primrec₂ (fun (a : α) (p : ℕ × ℕ) => p.2 + coordDefect (fB a) (fCode a) (fn a) p.1) := by
    have hBa : Primrec (fun q : α × (ℕ × ℕ) => fB q.1) := hB.comp Primrec.fst
    have hCa : Primrec (fun q : α × (ℕ × ℕ) => fCode q.1) := hCode.comp Primrec.fst
    have hna : Primrec (fun q : α × (ℕ × ℕ) => fn q.1) := hn.comp Primrec.fst
    have hi : Primrec (fun q : α × (ℕ × ℕ) => q.2.1) := Primrec.fst.comp Primrec.snd
    have hva : Primrec (fun q : α × (ℕ × ℕ) => valAt (fB q.1) (fCode q.1) q.2.1) :=
      primrec_valAt_comp hBa hCa hi
    have hvr : Primrec (fun q : α × (ℕ × ℕ) => valAt (fB q.1) (fCode q.1) (fn q.1 + q.2.1)) :=
      primrec_valAt_comp hBa hCa (Primrec.nat_add.comp hna hi)
    have hvl : Primrec (fun q : α × (ℕ × ℕ) => valAt (fB q.1) (fCode q.1) (2 * fn q.1 + q.2.1)) :=
      primrec_valAt_comp hBa hCa (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hna) hi)
    have hval := primrec_sMul.comp hva hvl
    have hdef : Primrec (fun q : α × (ℕ × ℕ) => coordDefect (fB q.1) (fCode q.1) (fn q.1) q.2.1) :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_sub.comp (Primrec.snd.comp hva) (Primrec.fst.comp hva))
          (Primrec.nat_sub.comp (Primrec.snd.comp hvr) (Primrec.fst.comp hvr)))
        (Primrec.nat_sub.comp
          (Primrec.nat_add.comp (Primrec.fst.comp hvr) (Primrec.snd.comp hval))
          (Primrec.nat_add.comp (Primrec.fst.comp hval) (Primrec.snd.comp hvr)))
    exact Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) hdef
  have hrec := Primrec.nat_rec' hn (Primrec.const 0) hstep
  refine hrec.of_eq (fun a => ?_)
  have haux : ∀ m : ℕ, Nat.rec (motive := fun _ => ℕ) 0
      (fun k acc => acc + coordDefect (fB a) (fCode a) (fn a) k) m =
      sumCoordDefect (fB a) (fCode a) (fn a) m := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [sumCoordDefect]
      exact congrArg (· + coordDefect (fB a) (fCode a) (fn a) k) ih
  exact haux (fn a)

theorem computablePred_feasible_of_primrec_bound
    (B : Coefficients → ℕ) (hB : Primrec B)
    (hbound : ∀ input : Coefficients, Feasible input →
      ∃ (a r l : Fin input.2.2.2.2.length → ℤ) (k : ℤ),
        (∀ i, (a i).natAbs ≤ B input ∧ (r i).natAbs ≤ B input ∧ (l i).natAbs ≤ B input) ∧
        k.natAbs ≤ B input ∧
        (List.ofFn a).sum ≤ k ∧
        (∀ i, 0 ≤ a i ∧ 0 ≤ r i ∧ r i ≤ a i * l i) ∧
        decode input.1 + decode input.2.1 * k + dot input.2.2.1 r + dot input.2.2.2.1 l =
          (List.ofFn fun i : Fin input.2.2.2.2.length =>
            let row := input.2.2.2.2.get i
            a i * (decode row.1 + dot row.2 l)).sum) :
    ComputablePred Feasible := by
  let checkCode : ℕ → Coefficients → Prop := fun code input =>
    let b := B input
    let n := inputDim input
    sLe (sumAS b code n) (valAt b code (3 * n)) ∧
    sumCoordDefect b code n n = 0 ∧
    sEq
      (sAdd (sAdd (sAdd input.1 (sMul input.2.1 (valAt b code (3 * n))))
        (dotS b code n input.2.2.1 n)) (dotS b code (2 * n) input.2.2.2.1 n))
      (rhsS b code input.2.2.2.2)
  have hCheck : PrimrecRel checkCode := by
    have hB2 : Primrec (fun p : ℕ × Coefficients => B p.2) := hB.comp Primrec.snd
    have hC2 : Primrec (fun p : ℕ × Coefficients => p.1) := Primrec.fst
    have hn2 : Primrec (fun p : ℕ × Coefficients => inputDim p.2) := primrec_inputDim.comp Primrec.snd
    have h1 : PrimrecPred (fun p : ℕ × Coefficients =>
        sLe (sumAS (B p.2) p.1 (inputDim p.2)) (valAt (B p.2) p.1 (3 * inputDim p.2))) :=
      primrec_sLe
        (primrec_sumAS_comp hB2 hC2 hn2)
        (primrec_valAt_comp hB2 hC2 (Primrec.nat_mul.comp (Primrec.const 3) hn2))
    have h2 : PrimrecPred (fun p : ℕ × Coefficients =>
        sumCoordDefect (B p.2) p.1 (inputDim p.2) (inputDim p.2) = 0) :=
      Primrec.eq.comp (primrec_sumCoordDefect_comp hB2 hC2 hn2) (Primrec.const 0)
    have h3 : PrimrecPred (fun p : ℕ × Coefficients =>
        sEq
          (sAdd (sAdd (sAdd p.2.1 (sMul p.2.2.1 (valAt (B p.2) p.1 (3 * inputDim p.2))))
            (dotS (B p.2) p.1 (inputDim p.2) p.2.2.2.1 (inputDim p.2)))
            (dotS (B p.2) p.1 (2 * inputDim p.2) p.2.2.2.2.1 (inputDim p.2)))
          (rhsS (B p.2) p.1 p.2.2.2.2.2)) := by
      have hvk : Primrec (fun p : ℕ × Coefficients => valAt (B p.2) p.1 (3 * inputDim p.2)) :=
        primrec_valAt_comp hB2 hC2 (Primrec.nat_mul.comp (Primrec.const 3) hn2)
      have hdotr : Primrec (fun p : ℕ × Coefficients =>
          dotS (B p.2) p.1 (inputDim p.2) p.2.2.2.1 (inputDim p.2)) :=
        primrec_dotS_comp hB2 hC2 hn2
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hn2
      have hdotl : Primrec (fun p : ℕ × Coefficients =>
          dotS (B p.2) p.1 (2 * inputDim p.2) p.2.2.2.2.1 (inputDim p.2)) :=
        primrec_dotS_comp hB2 hC2 (Primrec.nat_mul.comp (Primrec.const 2) hn2)
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) hn2
      have hrhs : Primrec (fun p : ℕ × Coefficients => rhsS (B p.2) p.1 p.2.2.2.2.2) :=
        primrec_rhsS_comp hB2 hC2
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      have hlhs : Primrec (fun p : ℕ × Coefficients =>
          sAdd (sAdd (sAdd p.2.1 (sMul p.2.2.1 (valAt (B p.2) p.1 (3 * inputDim p.2))))
            (dotS (B p.2) p.1 (inputDim p.2) p.2.2.2.1 (inputDim p.2)))
            (dotS (B p.2) p.1 (2 * inputDim p.2) p.2.2.2.2.1 (inputDim p.2))) :=
        primrec_sAdd.comp
          (primrec_sAdd.comp
            (primrec_sAdd.comp (Primrec.fst.comp Primrec.snd)
              (primrec_sMul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hvk))
            hdotr)
          hdotl
      exact primrec_sEq hlhs hrhs
    exact h1.and (h2.and h3)
  have hLimit : Primrec (fun input : Coefficients => (2 * B input + 1) ^ (3 * inputDim input + 1)) :=
    primrec_pow.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hB) (Primrec.const 1))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) primrec_inputDim) (Primrec.const 1))
  have hPrim : PrimrecPred (fun input : Coefficients =>
      ∃ code ∈ List.range ((2 * B input + 1) ^ (3 * inputDim input + 1)), checkCode code input) :=
    (PrimrecRel.exists_mem_list hCheck).comp (Primrec.list_range.comp hLimit) Primrec.id
  refine (PrimrecPred.of_eq hPrim ?_).computablePred
  intro input
  simp only [List.mem_range]
  set b := B input
  set n := input.2.2.2.2.length
  have hdim : inputDim input = n := rfl
  constructor
  · rintro ⟨code, _, hsum, hcoord, heq⟩
    have hcoord' := (sumCoordDefect_eq_zero_iff b code n n).mp hcoord
    rcases input with ⟨constant, kWeight, rWeights, lWeights, rows⟩
    refine ⟨fun i => decode (valAt b code i.1),
      fun i => decode (valAt b code (n + i.1)),
      fun i => decode (valAt b code (2 * n + i.1)),
      decode (valAt b code (3 * n)), ?_, ?_, ?_⟩
    · have h1 := (sLe_iff _ _).mp hsum
      rw [hdim, decode_sumAS] at h1
      exact h1
    · intro i
      obtain ⟨ha0, hr0, hrl⟩ := (coordDefect_eq_zero_iff b code n i.1).mp (hcoord' i.1 i.2)
      refine ⟨?_, ?_, ?_⟩
      · simpa [decode] using (sLe_iff _ _).mp ha0
      · simpa [decode] using (sLe_iff _ _).mp hr0
      · have h1 := (sLe_iff _ _).mp hrl
        rw [decode_sMul] at h1
        exact h1
    · have h1 := (sEq_iff _ _).mp heq
      rw [hdim, decode_sAdd, decode_sAdd, decode_sAdd, decode_sMul, decode_dotS, decode_dotS, decode_rhsS] at h1
      exact h1
  · intro hfeas
    obtain ⟨a, r, l, k, hbd, hkbd, hsum, hcoord, heq⟩ := hbound input hfeas
    let digits : Fin (3 * n + 1) → ℕ := fun idx =>
      if h1 : idx.1 < n then (a ⟨idx.1, h1⟩ + (b : ℤ)).toNat
      else if h2 : idx.1 < 2 * n then (r ⟨idx.1 - n, by omega⟩ + (b : ℤ)).toNat
      else if h3 : idx.1 < 3 * n then (l ⟨idx.1 - 2 * n, by omega⟩ + (b : ℤ)).toNat
      else (k + (b : ℤ)).toNat
    have hdigits_lt : ∀ idx : Fin (3 * n + 1), digits idx < 2 * b + 1 := by
      intro idx
      dsimp only [digits]
      split_ifs with h1 h2 h3
      · have := (hbd ⟨idx.1, h1⟩).1; omega
      · have := (hbd ⟨idx.1 - n, by omega⟩).2.1; omega
      · have := (hbd ⟨idx.1 - 2 * n, by omega⟩).2.2; omega
      · omega
    let code := encodeDigits (2 * b + 1) (3 * n + 1) digits
    have hcode_lt : code < (2 * b + 1) ^ (3 * n + 1) :=
      encodeDigits_lt (2 * b + 1) (by omega) (3 * n + 1) digits hdigits_lt
    have hval_a : ∀ i : Fin n, decode (valAt b code i.1) = a i := by
      intro i
      have hdec := encodeDigits_decode (2 * b + 1) (by omega) (3 * n + 1) digits hdigits_lt
        ⟨i.1, by omega⟩
      unfold valAt decode
      dsimp only at hdec ⊢
      rw [hdec]
      dsimp only [digits]
      rw [dif_pos i.2]
      have hfin : (⟨i.1, i.2⟩ : Fin n) = i := rfl
      rw [hfin]
      have := (hbd i).1
      omega
    have hval_r : ∀ i : Fin n, decode (valAt b code (n + i.1)) = r i := by
      intro i
      have hdec := encodeDigits_decode (2 * b + 1) (by omega) (3 * n + 1) digits hdigits_lt
        ⟨n + i.1, by omega⟩
      unfold valAt decode
      dsimp only at hdec ⊢
      rw [hdec]
      dsimp only [digits]
      have hnot1 : ¬ (n + i.1 < n) := by omega
      have h2 : n + i.1 < 2 * n := by omega
      rw [dif_neg hnot1, dif_pos h2]
      have hidx : (⟨n + i.1 - n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      rw [hidx]
      have := (hbd i).2.1
      omega
    have hval_l : ∀ i : Fin n, decode (valAt b code (2 * n + i.1)) = l i := by
      intro i
      have hdec := encodeDigits_decode (2 * b + 1) (by omega) (3 * n + 1) digits hdigits_lt
        ⟨2 * n + i.1, by omega⟩
      unfold valAt decode
      dsimp only at hdec ⊢
      rw [hdec]
      dsimp only [digits]
      have hnot1 : ¬ (2 * n + i.1 < n) := by omega
      have hnot2 : ¬ (2 * n + i.1 < 2 * n) := by omega
      have h3 : 2 * n + i.1 < 3 * n := by omega
      rw [dif_neg hnot1, dif_neg hnot2, dif_pos h3]
      have hidx : (⟨2 * n + i.1 - 2 * n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      rw [hidx]
      have := (hbd i).2.2
      omega
    have hval_k : decode (valAt b code (3 * n)) = k := by
      have hdec := encodeDigits_decode (2 * b + 1) (by omega) (3 * n + 1) digits hdigits_lt
        ⟨3 * n, by omega⟩
      unfold valAt decode
      dsimp only at hdec ⊢
      rw [hdec]
      dsimp only [digits]
      have hnot1 : ¬ (3 * n < n) := by omega
      have hnot2 : ¬ (3 * n < 2 * n) := by omega
      have hnot3 : ¬ (3 * n < 3 * n) := by omega
      rw [dif_neg hnot1, dif_neg hnot2, dif_neg hnot3]
      omega
    refine ⟨code, hcode_lt, ?_, ?_, ?_⟩
    · rw [hdim, sLe_iff, decode_sumAS, hval_k]
      have hfn : (fun j : Fin n => decode (valAt b code j.1)) = a := funext hval_a
      rw [hfn]
      exact hsum
    · rw [hdim, sumCoordDefect_eq_zero_iff]
      intro i hi
      rw [coordDefect_eq_zero_iff]
      let fi : Fin n := ⟨i, hi⟩
      obtain ⟨ha0, hr0, hrl⟩ := hcoord fi
      refine ⟨?_, ?_, ?_⟩
      · rw [sLe_iff, hval_a fi]; simpa [decode] using ha0
      · rw [sLe_iff, hval_r fi]; simpa [decode] using hr0
      · rw [sLe_iff, decode_sMul, hval_r fi, hval_a fi, hval_l fi]; exact hrl
    · rw [hdim, sEq_iff, decode_sAdd, decode_sAdd, decode_sAdd, decode_sMul, decode_dotS, decode_dotS,
        decode_rhsS, hval_k]
      have hfr : (fun j : Fin n => decode (valAt b code (n + j.1))) = r := funext hval_r
      have hfl : (fun j : Fin n => decode (valAt b code (2 * n + j.1))) = l := funext hval_l
      rw [hfr, hfl]
      convert heq using 2
      congr 1
      funext i
      rw [hval_a i]

end Mo156457.Part1

namespace Mo156457.Part2

def coneResBound (d M : ℕ) : ℕ := (d + 2) * (d + 1).factorial * M ^ (d + 1)

def aff {r : ℕ} (a0 : ℤ) (l : Fin r → ℤ) (t : Fin r → ℕ) : ℤ :=
  a0 + ∑ j : Fin r, l j * (t j : ℤ)

theorem aff_sub {r : ℕ} (a0 : ℤ) (l : Fin r → ℤ) (t t' : Fin r → ℕ) :
    aff a0 l t - aff a0 l t' = ∑ j : Fin r, l j * ((t j : ℤ) - (t' j : ℤ)) := by
  unfold aff
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem aff_cong {r : ℕ} (a0 : ℤ) (l : Fin r → ℤ) (t t' : Fin r → ℕ) (N : ℤ)
    (h : ∀ j, N ∣ (t j : ℤ) - (t' j : ℤ)) : N ∣ aff a0 l t - aff a0 l t' := by
  rw [aff_sub]
  exact Finset.dvd_sum (fun j _ => Dvd.dvd.mul_left (h j) _)

theorem aff_add {r : ℕ} (a0 : ℤ) (l : Fin r → ℤ) (t s : Fin r → ℕ) :
    aff a0 l (fun k => t k + s k) = aff a0 l t + aff 0 l s := by
  unfold aff
  rw [zero_add, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by push_cast; ring)

theorem aff_sing {r : ℕ} (l : Fin r → ℤ) (j : Fin r) (c : ℕ) :
    aff 0 l (fun k => if k = j then c else 0) = l j * (c : ℤ) := by
  unfold aff
  rw [zero_add, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem aff_smul {r : ℕ} (l : Fin r → ℤ) (q : ℕ) (v : Fin r → ℕ) :
    aff 0 l (fun k => q * v k) = (q : ℤ) * aff 0 l v := by
  unfold aff
  rw [zero_add, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by push_cast; ring)

theorem aff_zero {r : ℕ} (a0 : ℤ) (l : Fin r → ℤ) : aff a0 l (fun _ => 0) = a0 := by
  unfold aff
  simp

theorem aff_comb {r : ℕ} (a b x y : ℤ) (l l' : Fin r → ℤ) (t : Fin r → ℕ) :
    a * aff x l t - b * aff y l' t = aff (a * x - b * y) (fun j => a * l j - b * l' j) t := by
  unfold aff
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have h : ∑ j : Fin r, (a * l j - b * l' j) * (t j : ℤ)
      = ∑ j : Fin r, a * (l j * (t j : ℤ)) - ∑ j : Fin r, b * (l' j * (t j : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [h]
  ring

theorem aff_scale {r : ℕ} (a x : ℤ) (l : Fin r → ℤ) (t : Fin r → ℕ) :
    a * aff x l t = aff (a * x) (fun j => a * l j) t := by
  unfold aff
  rw [mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem aff_congr_coeff {r : ℕ} (x y : ℤ) (l l' : Fin r → ℤ) (t : Fin r → ℕ)
    (hxy : x = y) (h : ∀ j, l j = l' j) : aff x l t = aff y l' t := by
  unfold aff
  rw [hxy]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [h j])

theorem aff_natAbs_le {r : ℕ} (a0 : ℤ) (l : Fin r → ℤ) (t : Fin r → ℕ) (M T : ℕ)
    (hl : ∀ j, (l j).natAbs ≤ M) (ht : ∀ j, t j ≤ T) :
    (aff a0 l t).natAbs ≤ a0.natAbs + r * (M * T) := by
  unfold aff
  refine le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ?_ _)
  refine le_trans (Int.natAbs_sum_le _ _) ?_
  have h : ∀ j ∈ (Finset.univ : Finset (Fin r)), (l j * (t j : ℤ)).natAbs ≤ M * T := by
    intro j _
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (hl j) (ht j)
  have h2 := Finset.sum_le_card_nsmul _ _ _ h
  simpa using h2

theorem mod_cast_dvd (a D : ℕ) : (D : ℤ) ∣ ((a % D : ℕ) : ℤ) - (a : ℤ) := by
  have h := Nat.mod_add_div a D
  have h2 : (a : ℤ) = ((a % D : ℕ) : ℤ) + (D : ℤ) * ((a / D : ℕ) : ℤ) := by
    exact_mod_cast h.symm
  exact ⟨-((a / D : ℕ) : ℤ), by linear_combination -h2⟩

theorem transfer {r m : ℕ} (A0 : Fin m → ℤ) (LA : Fin m → Fin r → ℤ) (B0 : ℤ) (LB : Fin r → ℤ)
    (D : ℤ) (tS t : Fin r → ℕ) (hc : ∀ j, D ∣ (t j : ℤ) - (tS j : ℤ))
    (hD : ∀ d : ℤ, (∀ i, d ∣ aff (A0 i) (LA i) t) → d ∣ D)
    (hdiv : ∀ d : ℤ, (∀ i, d ∣ aff (A0 i) (LA i) tS) → d ∣ aff B0 LB tS) :
    ∀ d : ℤ, (∀ i, d ∣ aff (A0 i) (LA i) t) → d ∣ aff B0 LB t := by
  intro d hd
  have hdD := hD d hd
  have h1 : ∀ i, d ∣ aff (A0 i) (LA i) tS := by
    intro i
    have h := dvd_sub (hd i) (hdD.trans (aff_cong (A0 i) (LA i) t tS D hc))
    simpa using h
  have h2 := dvd_add (hdiv d h1) (hdD.trans (aff_cong B0 LB t tS D hc))
  simpa using h2

theorem solve_cong (a n R : ℤ) (hn : n ≠ 0) (h : (Int.gcd a n : ℤ) ∣ R) :
    ∃ z : ℕ, n ∣ R + a * (z : ℤ) ∧ (z : ℤ) < |n| := by
  obtain ⟨k, hk⟩ := h
  have hb := Int.gcd_eq_gcd_ab a n
  have hnn : 0 ≤ (-(Int.gcdA a n * k)) % n := Int.emod_nonneg _ hn
  have hlt : (-(Int.gcdA a n * k)) % n < |n| := Int.emod_lt_abs _ hn
  have hdef := Int.emod_add_mul_ediv (-(Int.gcdA a n * k)) n
  refine ⟨((-(Int.gcdA a n * k)) % n).toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hnn]
    refine ⟨Int.gcdB a n * k - a * ((-(Int.gcdA a n * k)) / n), ?_⟩
    rw [hk, hb]
    linear_combination a * hdef
  · rw [Int.toNat_of_nonneg hnn]
    exact hlt

theorem quot_le (x y K L : ℕ) (hx : 1 ≤ x) (h : x * y ≤ K + L * x) : y ≤ K + L := by
  by_contra hc
  have h1 : x * (K + L + 1) ≤ x * y := Nat.mul_le_mul_left x (Nat.lt_of_not_le hc)
  have h2 : K ≤ x * K := Nat.le_mul_of_pos_left K hx
  nlinarith

def linBound (r M : ℕ) : ℕ :=
  2 * (r * (M * M)) + (M + r * (M * (2 * (r * (M * M))))) * M
    + (r + 2) * (r + 1).factorial * (M + (2 * (M * M) + 2 * M) * M) ^ (r + 1)

theorem lin_of_quot
    (hlin : ∀ (p d M : ℕ), 1 ≤ M →
      ∀ (H : Fin p → Fin d → ℤ) (c : Fin p → ℤ),
        (∀ i j, (H i j).natAbs ≤ M) → (∀ i, (c i).natAbs ≤ M) →
        ∀ (xStar : Fin d → ℕ), (∀ i, ∑ j : Fin d, H i j * (xStar j : ℤ) = c i) →
          ∃ x0 : Fin d → ℕ, (∀ i, ∑ j : Fin d, H i j * (x0 j : ℤ) = c i) ∧
            ∀ j, x0 j ≤ coneResBound d M)
    {r M : ℕ} (hM : 1 ≤ M) (c0 : ℤ) (cL : Fin r → ℤ) (B0 : ℤ) (LB : Fin r → ℤ)
    (hc0 : c0.natAbs ≤ M) (hcL : ∀ j, (cL j).natAbs ≤ M)
    (hB0 : B0.natAbs ≤ M) (hLB : ∀ j, (LB j).natAbs ≤ M)
    (q : ℤ) (hq : q.natAbs ≤ 2 * (M * M) + 2 * M) (tS : Fin r → ℕ)
    (h : aff B0 LB tS = q * aff c0 cL tS) :
    ∃ t : Fin r → ℕ, (∀ j, t j ≤ linBound r M) ∧ aff c0 cL t ∣ aff B0 LB t := by
  have key : ∀ t : Fin r → ℕ, ∑ j : Fin r, (LB j - q * cL j) * (t j : ℤ)
      = aff B0 LB t - q * aff c0 cL t + (q * c0 - B0) := by
    intro t
    unfold aff
    have h1 : ∑ j : Fin r, (LB j - q * cL j) * (t j : ℤ)
        = ∑ j : Fin r, LB j * (t j : ℤ) - q * ∑ j : Fin r, cL j * (t j : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1]
    ring
  have hM' : 1 ≤ M + (2 * (M * M) + 2 * M) * M := le_trans hM (Nat.le_add_right _ _)
  obtain ⟨x0, hx0, hb⟩ := hlin 1 r (M + (2 * (M * M) + 2 * M) * M) hM'
    (fun _ j => LB j - q * cL j) (fun _ => q * c0 - B0)
    (by
      intro _ j
      refine le_trans (Int.natAbs_sub_le _ _) ?_
      rw [Int.natAbs_mul]
      exact Nat.add_le_add (hLB j) (Nat.mul_le_mul hq (hcL j)))
    (by
      intro _
      refine le_trans (Int.natAbs_sub_le _ _) ?_
      rw [Int.natAbs_mul, add_comm]
      exact Nat.add_le_add hB0 (Nat.mul_le_mul hq hc0))
    tS (by
      intro _
      rw [key tS, h]
      ring)
  refine ⟨x0, ?_, ?_⟩
  · intro j
    refine le_trans (hb j) ?_
    unfold linBound coneResBound
    exact Nat.le_add_left _ _
  · have h2 := hx0 0
    rw [key x0] at h2
    exact ⟨q, by linear_combination h2⟩

theorem quot_bound_nonneg {r M : ℕ} (c0 : ℤ) (cL : Fin r → ℤ) (B0 : ℤ) (LB : Fin r → ℤ)
    (hc0 : c0.natAbs ≤ M)
    (hB0 : B0.natAbs ≤ M) (hLB : ∀ j, (LB j).natAbs ≤ M)
    (hnn : ∀ j, 0 ≤ cL j) (hz : ∀ j, cL j = 0 → LB j = 0)
    (q : ℤ) (tS : Fin r → ℕ) (hne : aff c0 cL tS ≠ 0)
    (h : aff B0 LB tS = aff c0 cL tS * q) :
    q.natAbs ≤ 2 * (M * M) + 2 * M := by
  have hterm : ∀ j : Fin r, |LB j * (tS j : ℤ)| ≤ (M : ℤ) * (cL j * (tS j : ℤ)) := by
    intro j
    have ht : (0 : ℤ) ≤ (tS j : ℤ) := Int.natCast_nonneg _
    rw [abs_mul, abs_of_nonneg ht, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ht
    by_cases hj : cL j = 0
    · rw [hz j hj, hj]
      simp
    · have h1 : 1 ≤ cL j := by
        have := hnn j
        omega
      have h2 : |LB j| ≤ (M : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hLB j
      have h3 : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg _
      nlinarith
  have hsum : |∑ j : Fin r, LB j * (tS j : ℤ)| ≤ (M : ℤ) * ∑ j : Fin r, cL j * (tS j : ℤ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hterm j)
  have hB : |aff B0 LB tS| ≤ (M : ℤ) + (M : ℤ) * (aff c0 cL tS - c0) := by
    have e : aff c0 cL tS - c0 = ∑ j : Fin r, cL j * (tS j : ℤ) := by
      unfold aff
      ring
    rw [e]
    unfold aff
    refine le_trans (abs_add_le _ _) (add_le_add ?_ hsum)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hB0
  have hc0' : |c0| ≤ (M : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hc0
  have hB2 : |aff B0 LB tS| ≤ (M : ℤ) + (M : ℤ) * (|aff c0 cL tS| + (M : ℤ)) := by
    refine le_trans hB (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)))
    have h1 := le_abs_self (aff c0 cL tS)
    have h2 := neg_abs_le c0
    linarith
  rw [h, abs_mul] at hB2
  have hB3 : (aff c0 cL tS).natAbs * q.natAbs ≤ (M + M * M) + M * (aff c0 cL tS).natAbs := by
    have : (((aff c0 cL tS).natAbs * q.natAbs : ℕ) : ℤ)
        ≤ (((M + M * M) + M * (aff c0 cL tS).natAbs : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hx : 1 ≤ (aff c0 cL tS).natAbs := Int.natAbs_pos.mpr hne
  have h4 := quot_le _ _ _ _ hx hB3
  have h5 : M ≤ M * M := Nat.le_mul_self M
  omega

theorem aff_neg {r : ℕ} (a0 : ℤ) (l : Fin r → ℤ) (t : Fin r → ℕ) :
    aff (-a0) (fun j => -l j) t = -aff a0 l t := by
  unfold aff
  rw [neg_add, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem quot_bound {r M : ℕ} (c0 : ℤ) (cL : Fin r → ℤ) (B0 : ℤ) (LB : Fin r → ℤ)
    (hc0 : c0.natAbs ≤ M) (hcL : ∀ j, (cL j).natAbs ≤ M)
    (hB0 : B0.natAbs ≤ M) (hLB : ∀ j, (LB j).natAbs ≤ M)
    (hv : ¬ ∃ v : Fin r → ℕ, (∀ j, v j ≤ M) ∧ aff 0 cL v = 0 ∧ aff 0 LB v ≠ 0)
    (q : ℤ) (tS : Fin r → ℕ) (hne : aff c0 cL tS ≠ 0)
    (h : aff B0 LB tS = aff c0 cL tS * q) :
    q.natAbs ≤ 2 * (M * M) + 2 * M := by
  have hM : 1 ≤ M ∨ M = 0 := by omega
  have hz : ∀ j, cL j = 0 → LB j = 0 := by
    intro j hj
    by_contra hne2
    rcases hM with hM | hM
    · refine hv ⟨fun k => if k = j then 1 else 0, ?_, ?_, ?_⟩
      · intro k
        dsimp only
        split_ifs
        · exact hM
        · exact Nat.zero_le _
      · rw [aff_sing, hj]
        simp
      · rw [aff_sing]
        simpa using hne2
    · have := hLB j
      rw [hM] at this
      exact hne2 (Int.natAbs_eq_zero.mp (Nat.le_zero.mp this))
  have hpair : ∀ jp jm, 0 < cL jp → cL jm < 0 → cL jp * LB jm = cL jm * LB jp := by
    intro jp jm hp hm
    by_contra hne2
    have hjne : jp ≠ jm := by
      intro e
      rw [e] at hp
      omega
    refine hv ⟨fun k => (if k = jp then (cL jm).natAbs else 0)
        + (if k = jm then (cL jp).natAbs else 0), ?_, ?_, ?_⟩
    · intro k
      by_cases h1 : k = jp
      · have h2 : k ≠ jm := fun e => hjne (h1.symm.trans e)
        simp only [h1, if_true]
        rw [if_neg (fun e => hjne e)]
        exact hcL jm
      · simp only [h1, if_false, zero_add]
        split_ifs
        · exact hcL jp
        · exact Nat.zero_le _
    · rw [aff_add, aff_sing, aff_sing, Int.natCast_natAbs, Int.natCast_natAbs,
        abs_of_neg hm, abs_of_pos hp]
      ring
    · rw [aff_add, aff_sing, aff_sing, Int.natCast_natAbs, Int.natCast_natAbs,
        abs_of_neg hm, abs_of_pos hp]
      intro e2
      apply hne2
      linear_combination e2
  by_cases hmix : ∃ jp jm, 0 < cL jp ∧ cL jm < 0
  · obtain ⟨jp, jm, hp, hm⟩ := hmix
    have hpar : ∀ j, cL jm * LB j = LB jm * cL j := by
      intro j
      rcases lt_trichotomy (cL j) 0 with hj | hj | hj
      · have e1 := hpair jp j hp hj
        have e2 := hpair jp jm hp hm
        have hpne : cL jp ≠ 0 := ne_of_gt hp
        apply mul_left_cancel₀ hpne
        linear_combination (cL jm) * e1 - (cL j) * e2
      · rw [hj, hz j hj]
        ring
      · have e1 := hpair j jm hj hm
        linear_combination -e1
    have e : cL jm * aff B0 LB tS = cL jm * B0 + LB jm * (aff c0 cL tS - c0) := by
      unfold aff
      rw [mul_add, Finset.mul_sum, add_sub_cancel_left, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by rw [← mul_assoc, hpar j, mul_assoc])
    rw [h] at e
    have hn : (cL jm).natAbs * ((aff c0 cL tS).natAbs * q.natAbs)
        ≤ (M * M + M * M) + M * (aff c0 cL tS).natAbs := by
      have e3 : cL jm * (aff c0 cL tS * q)
          = cL jm * B0 - LB jm * c0 + LB jm * aff c0 cL tS := by
        linear_combination e
      rw [← Int.natAbs_mul, ← Int.natAbs_mul, e3]
      refine le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ ?_)
      · refine le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add ?_ ?_)
        · rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hcL jm) hB0
        · rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hLB jm) hc0
      · rw [Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (hLB jm)
    have hx : 1 ≤ (aff c0 cL tS).natAbs := Int.natAbs_pos.mpr hne
    have hy : 1 ≤ (cL jm).natAbs := Int.natAbs_pos.mpr (ne_of_lt hm)
    have h3 : (aff c0 cL tS).natAbs * q.natAbs
        ≤ (cL jm).natAbs * ((aff c0 cL tS).natAbs * q.natAbs) := Nat.le_mul_of_pos_left _ hy
    have h4 := quot_le _ _ _ _ hx (le_trans h3 hn)
    omega
  · by_cases hpos : ∃ jp, 0 < cL jp
    · obtain ⟨jp, hp⟩ := hpos
      refine quot_bound_nonneg c0 cL B0 LB hc0 hB0 hLB ?_ hz q tS hne h
      intro j
      by_contra hj
      exact hmix ⟨jp, j, hp, lt_of_not_ge hj⟩
    · have hnp : ∀ j, 0 ≤ -cL j := by
        intro j
        by_contra hj
        apply hpos
        exact ⟨j, by omega⟩
      have h1 := quot_bound_nonneg (-c0) (fun j => -cL j) B0 LB (by rwa [Int.natAbs_neg])
        hB0 hLB hnp (fun j hj => hz j (by omega)) (-q) tS
        (by rw [aff_neg]; exact neg_ne_zero.mpr hne)
        (by rw [aff_neg, h]; ring)
      rwa [Int.natAbs_neg] at h1

theorem lin_shift {r M : ℕ} (c0 : ℤ) (cL : Fin r → ℤ) (B0 : ℤ) (LB : Fin r → ℤ)
    (hc0 : c0.natAbs ≤ M) (hcL : ∀ j, (cL j).natAbs ≤ M)
    (hLB : ∀ j, (LB j).natAbs ≤ M)
    (j0 : Fin r) (hj0 : cL j0 ≠ 0) (tS : Fin r → ℕ)
    (hdiv : aff c0 cL tS ∣ aff B0 LB tS)
    (v : Fin r → ℕ) (hvM : ∀ j, v j ≤ M) (hvc : aff 0 cL v = 0) (hvB : aff 0 LB v ≠ 0) :
    ∃ t : Fin r → ℕ, (∀ j, t j ≤ linBound r M) ∧ aff c0 cL t ∣ aff B0 LB t := by
  have hd0pos : 0 < (aff 0 LB v).natAbs := Int.natAbs_pos.mpr hvB
  have hd0le : (aff 0 LB v).natAbs ≤ r * (M * M) := by
    have h := aff_natAbs_le 0 LB v M M hLB hvM
    simpa using h
  have hex : ∃ t2 : Fin r → ℕ, (∀ j, t2 j ≤ 2 * (aff 0 LB v).natAbs)
      ∧ (∀ j, ((aff 0 LB v).natAbs : ℤ) ∣ (t2 j : ℤ) - (tS j : ℤ)) ∧ aff c0 cL t2 ≠ 0 := by
    by_cases hc1 : aff c0 cL (fun j => tS j % (aff 0 LB v).natAbs) = 0
    · refine ⟨fun k => tS k % (aff 0 LB v).natAbs
          + (if k = j0 then (aff 0 LB v).natAbs else 0), ?_, ?_, ?_⟩
      · intro j
        have h1 := Nat.mod_lt (tS j) hd0pos
        dsimp only
        split_ifs <;> omega
      · intro j
        have h1 := mod_cast_dvd (tS j) (aff 0 LB v).natAbs
        dsimp only
        split_ifs
        · rw [Nat.cast_add]
          have h2 := dvd_add h1 (dvd_refl ((aff 0 LB v).natAbs : ℤ))
          have e : ((tS j % (aff 0 LB v).natAbs : ℕ) : ℤ) - (tS j : ℤ)
              + ((aff 0 LB v).natAbs : ℤ)
              = ((tS j % (aff 0 LB v).natAbs : ℕ) : ℤ) + ((aff 0 LB v).natAbs : ℤ)
                - (tS j : ℤ) := by ring
          rw [e] at h2
          exact h2
        · simpa using h1
      · rw [aff_add, aff_sing, hc1, zero_add]
        exact mul_ne_zero hj0 (by exact_mod_cast (ne_of_gt hd0pos))
    · exact ⟨fun j => tS j % (aff 0 LB v).natAbs,
        fun j => le_trans (le_of_lt (Nat.mod_lt (tS j) hd0pos)) (by omega),
        fun j => mod_cast_dvd (tS j) _, hc1⟩
  obtain ⟨t2, ht2b, ht2c, ht2ne⟩ := hex
  have hg : (Int.gcd (aff 0 LB v) (aff c0 cL t2) : ℤ) ∣ aff B0 LB t2 := by
    have hg1 : (Int.gcd (aff 0 LB v) (aff c0 cL t2) : ℤ) ∣ aff 0 LB v := Int.gcd_dvd_left _ _
    have hg2 : (Int.gcd (aff 0 LB v) (aff c0 cL t2) : ℤ) ∣ aff c0 cL t2 := Int.gcd_dvd_right _ _
    have hg3 : (Int.gcd (aff 0 LB v) (aff c0 cL t2) : ℤ) ∣ ((aff 0 LB v).natAbs : ℤ) :=
      Int.dvd_natAbs.mpr hg1
    have h1 : (Int.gcd (aff 0 LB v) (aff c0 cL t2) : ℤ) ∣ aff c0 cL tS := by
      have h := dvd_sub hg2 (hg3.trans (aff_cong c0 cL t2 tS _ ht2c))
      simpa using h
    have h2 := dvd_add (h1.trans hdiv) (hg3.trans (aff_cong B0 LB t2 tS _ ht2c))
    simpa using h2
  obtain ⟨z, hz1, hz2⟩ := solve_cong (aff 0 LB v) (aff c0 cL t2) (aff B0 LB t2) ht2ne hg
  have hcb : (aff c0 cL t2).natAbs ≤ M + r * (M * (2 * (aff 0 LB v).natAbs)) :=
    le_trans (aff_natAbs_le c0 cL t2 M _ hcL ht2b) (Nat.add_le_add_right hc0 _)
  have hzb : z ≤ M + r * (M * (2 * (aff 0 LB v).natAbs)) := by
    rw [Int.abs_eq_natAbs] at hz2
    have : z < (aff c0 cL t2).natAbs := by exact_mod_cast hz2
    omega
  refine ⟨fun k => t2 k + z * v k, ?_, ?_⟩
  · intro j
    unfold linBound
    have h1 : t2 j ≤ 2 * (r * (M * M)) := le_trans (ht2b j) (Nat.mul_le_mul_left 2 hd0le)
    have h2 : z * v j ≤ (M + r * (M * (2 * (r * (M * M))))) * M := by
      refine Nat.mul_le_mul (le_trans hzb ?_) (hvM j)
      exact Nat.add_le_add_left (Nat.mul_le_mul_left r
        (Nat.mul_le_mul_left M (Nat.mul_le_mul_left 2 hd0le))) M
    dsimp only
    omega
  · rw [aff_add, aff_add, aff_smul, aff_smul, hvc, mul_zero, add_zero]
    have e : aff B0 LB t2 + (z : ℤ) * aff 0 LB v = aff B0 LB t2 + aff 0 LB v * (z : ℤ) := by ring
    rw [e]
    exact hz1

theorem lin_div
    (hlin : ∀ (p d M : ℕ), 1 ≤ M →
      ∀ (H : Fin p → Fin d → ℤ) (c : Fin p → ℤ),
        (∀ i j, (H i j).natAbs ≤ M) → (∀ i, (c i).natAbs ≤ M) →
        ∀ (xStar : Fin d → ℕ), (∀ i, ∑ j : Fin d, H i j * (xStar j : ℤ) = c i) →
          ∃ x0 : Fin d → ℕ, (∀ i, ∑ j : Fin d, H i j * (x0 j : ℤ) = c i) ∧
            ∀ j, x0 j ≤ coneResBound d M)
    {r M : ℕ} (hM : 1 ≤ M) (c0 : ℤ) (cL : Fin r → ℤ) (B0 : ℤ) (LB : Fin r → ℤ)
    (hc0 : c0.natAbs ≤ M) (hcL : ∀ j, (cL j).natAbs ≤ M)
    (hB0 : B0.natAbs ≤ M) (hLB : ∀ j, (LB j).natAbs ≤ M)
    (j0 : Fin r) (hj0 : cL j0 ≠ 0) (tS : Fin r → ℕ)
    (hdiv : aff c0 cL tS ∣ aff B0 LB tS) :
    ∃ t : Fin r → ℕ, (∀ j, t j ≤ linBound r M) ∧ aff c0 cL t ∣ aff B0 LB t := by
  by_cases hv : ∃ v : Fin r → ℕ, (∀ j, v j ≤ M) ∧ aff 0 cL v = 0 ∧ aff 0 LB v ≠ 0
  · obtain ⟨v, hvM, hvc, hvB⟩ := hv
    exact lin_shift c0 cL B0 LB hc0 hcL hLB j0 hj0 tS hdiv v hvM hvc hvB
  · by_cases hc : aff c0 cL tS = 0
    · rw [hc, zero_dvd_iff] at hdiv
      exact lin_of_quot hlin hM c0 cL B0 LB hc0 hcL hB0 hLB 0 (by simp) tS
        (by rw [hdiv]; ring)
    · obtain ⟨q, hq⟩ := hdiv
      have hqb := quot_bound c0 cL B0 LB hc0 hcL hB0 hLB hv q tS hc hq
      exact lin_of_quot hlin hM c0 cL B0 LB hc0 hcL hB0 hLB q hqb tS
        (by rw [hq]; ring)

theorem aff_split {r : ℕ} (a0 : ℤ) (l : Fin r → ℤ) (t : Fin r → ℕ) :
    aff a0 l t = a0 + aff 0 l t := by
  unfold aff
  ring

theorem local_p2 {r : ℕ} (p : ℕ) (hp : p.Prime) (a0 : ℤ) (la : Fin r → ℤ) (B0 : ℤ)
    (LB : Fin r → ℤ) (jm : Fin r)
    (hC : ∀ k : ℕ, (p : ℤ) ^ k ∣ LB jm → (p : ℤ) ^ k ∣ B0 ∧ ∀ j, (p : ℤ) ^ k ∣ LB j)
    (j' : Fin r) (hne : LB jm * la j' ≠ la jm * LB j') (K : ℕ)
    (hK1 : (LB jm * a0 - la jm * B0).natAbs ≤ K)
    (hK2 : (LB jm * la j' - la jm * LB j').natAbs ≤ K) :
    ∃ (e : ℕ) (tp : Fin r → ℕ), p ^ e ≤ p * K ∧
      ∀ t : Fin r → ℕ, (∀ j, (p : ℤ) ^ e ∣ (t j : ℤ) - (tp j : ℤ)) →
        ∀ k : ℕ, (p : ℤ) ^ k ∣ aff a0 la t → (p : ℤ) ^ k ∣ aff B0 LB t := by
  have := Fact.mk hp
  have hjne : jm ≠ j' := by
    intro e
    apply hne
    rw [e]
    ring
  have hG : ∀ t : Fin r → ℕ, LB jm * aff a0 la t - la jm * aff B0 LB t
      = aff (LB jm * a0 - la jm * B0) (fun j => LB jm * la j - la jm * LB j) t :=
    fun t => aff_comb _ _ _ _ _ _ t
  have hs : ∃ s : Fin r → ℕ, s jm = 0
      ∧ aff (LB jm * a0 - la jm * B0) (fun j => LB jm * la j - la jm * LB j) s ≠ 0
      ∧ (aff (LB jm * a0 - la jm * B0) (fun j => LB jm * la j - la jm * LB j) s).natAbs ≤ K := by
    by_cases hg0 : LB jm * a0 - la jm * B0 = 0
    · refine ⟨fun k => if k = j' then 1 else 0, ?_, ?_, ?_⟩
      · simp [hjne]
      · rw [aff_split, aff_sing, hg0, zero_add, Nat.cast_one, mul_one]
        exact sub_ne_zero.mpr hne
      · rw [aff_split, aff_sing, hg0, zero_add, Nat.cast_one, mul_one]
        exact hK2
    · refine ⟨fun _ => 0, rfl, ?_, ?_⟩
      · rw [aff_zero]
        exact hg0
      · rw [aff_zero]
        exact hK1
  obtain ⟨s, hsjm, hN, hNb⟩ := hs
  have hNe : ¬ (p : ℤ) ^ (padicValNat p
      (aff (LB jm * a0 - la jm * B0) (fun j => LB jm * la j - la jm * LB j) s).natAbs + 1)
      ∣ aff (LB jm * a0 - la jm * B0) (fun j => LB jm * la j - la jm * LB j) s := by
    intro h
    rw [← Nat.cast_pow] at h
    exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hN) (Int.natCast_dvd.mp h)
  generalize hedef : padicValNat p
      (aff (LB jm * a0 - la jm * B0) (fun j => LB jm * la j - la jm * LB j) s).natAbs + 1
      = e at hNe
  have hbound : p ^ e ≤ p * K := by
    rw [← hedef, pow_succ, mul_comm]
    refine Nat.mul_le_mul_left p (le_trans (Nat.le_of_dvd ?_ pow_padicValNat_dvd) hNb)
    exact Int.natAbs_pos.mpr hN
  have hpe : ((p : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hgcd : (Int.gcd (LB jm) ((p : ℤ) ^ e) : ℤ) ∣ aff B0 LB s := by
    have hgr : (Int.gcd (LB jm) ((p : ℤ) ^ e) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
      rw [Nat.cast_pow]
      exact Int.gcd_dvd_right _ _
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (Int.natCast_dvd_natCast.mp hgr)
    have hgl : (Int.gcd (LB jm) ((p : ℤ) ^ e) : ℤ) ∣ LB jm := Int.gcd_dvd_left _ _
    rw [hi, Nat.cast_pow] at hgl
    obtain ⟨hCB, hCL⟩ := hC i hgl
    rw [hi, Nat.cast_pow]
    unfold aff
    exact dvd_add hCB (Finset.dvd_sum (fun j _ => Dvd.dvd.mul_right (hCL j) _))
  obtain ⟨z, hz, _⟩ := solve_cong (LB jm) ((p : ℤ) ^ e) (aff B0 LB s) hpe hgcd
  refine ⟨e, fun k => s k + (if k = jm then z else 0), hbound, ?_⟩
  intro t ht k hk
  have hBtp : (p : ℤ) ^ e ∣ aff B0 LB (fun k => s k + (if k = jm then z else 0)) := by
    rw [aff_add, aff_sing]
    exact hz
  have hGtp : aff (LB jm * a0 - la jm * B0) (fun j => LB jm * la j - la jm * LB j)
      (fun k => s k + (if k = jm then z else 0))
      = aff (LB jm * a0 - la jm * B0) (fun j => LB jm * la j - la jm * LB j) s := by
    rw [aff_add, aff_sing]
    ring
  have hBt : (p : ℤ) ^ e ∣ aff B0 LB t := by
    have h := dvd_add (aff_cong B0 LB t _ _ ht) hBtp
    simpa using h
  have hGt : ¬ (p : ℤ) ^ e
      ∣ aff (LB jm * a0 - la jm * B0) (fun j => LB jm * la j - la jm * LB j) t := by
    intro h
    apply hNe
    have h2 := dvd_sub h (aff_cong (LB jm * a0 - la jm * B0)
      (fun j => LB jm * la j - la jm * LB j) t _ _ ht)
    rw [sub_sub_cancel, hGtp] at h2
    exact h2
  have hk' : k < e := by
    by_contra hc
    apply hGt
    rw [← hG t]
    exact dvd_sub (Dvd.dvd.mul_left ((pow_dvd_pow _ (not_lt.mp hc)).trans hk) _)
      (Dvd.dvd.mul_left hBt _)
  exact (pow_dvd_pow _ (le_of_lt hk')).trans hBt

theorem local_good {r m M : ℕ}
    (A0 : Fin m → ℤ) (LA : Fin m → Fin r → ℤ) (B0 : ℤ) (LB : Fin r → ℤ)
    (hA0 : ∀ i, (A0 i).natAbs ≤ M) (hLA : ∀ i j, (LA i j).natAbs ≤ M)
    (hB0 : B0.natAbs ≤ M) (hLB : ∀ j, (LB j).natAbs ≤ M)
    (i1 i2 : Fin m) (j1 j2 : Fin r) (hminor : LA i1 j1 * LA i2 j2 ≠ LA i1 j2 * LA i2 j1)
    (hB : B0 ≠ 0 ∨ ∃ j, LB j ≠ 0)
    (tS : Fin r → ℕ)
    (hdiv : ∀ d : ℤ, (∀ i, d ∣ aff (A0 i) (LA i) tS) → d ∣ aff B0 LB tS)
    (p : ℕ) (hp : p.Prime) :
    ∃ (e : ℕ) (tp : Fin r → ℕ), p ^ e ≤ p * (2 * (M * M)) ∧
      ∀ t : Fin r → ℕ, (∀ j, (p : ℤ) ^ e ∣ (t j : ℤ) - (tp j : ℤ)) →
        ∃ i0, ∀ k : ℕ, (p : ℤ) ^ k ∣ aff (A0 i0) (LA i0) t → (p : ℤ) ^ k ∣ aff B0 LB t := by
  have := Fact.mk hp
  have hMM : M ≤ 2 * (M * M) := by
    have := Nat.le_mul_self M
    omega
  by_cases h1 : B0 ≠ 0 ∧ ∀ j, (p : ℤ) ^ (padicValInt p B0 + 1) ∣ LB j
  · obtain ⟨hB0ne, hall⟩ := h1
    have hb1 : (p : ℤ) ^ (padicValInt p B0) ∣ B0 :=
      (padicValInt_dvd_iff (padicValInt p B0) B0).2 (Or.inr le_rfl)
    have hb2 : ¬ (p : ℤ) ^ (padicValInt p B0 + 1) ∣ B0 := by
      rw [padicValInt_dvd_iff]
      intro h
      rcases h with h | h
      · exact hB0ne h
      · omega
    generalize padicValInt p B0 = b0 at hall hb1 hb2
    have hBt : ∀ t : Fin r → ℕ, (p : ℤ) ^ (b0 + 1) ∣ aff B0 LB t - B0 := by
      intro t
      unfold aff
      rw [add_sub_cancel_left]
      exact Finset.dvd_sum (fun j _ => Dvd.dvd.mul_right (hall j) _)
    have hex : ∃ i0, ¬ (p : ℤ) ^ (b0 + 1) ∣ aff (A0 i0) (LA i0) tS := by
      by_contra hcon
      have hcon2 : ∀ i, (p : ℤ) ^ (b0 + 1) ∣ aff (A0 i) (LA i) tS := by
        intro i
        by_contra hi
        exact hcon ⟨i, hi⟩
      have h2 := dvd_sub (hdiv _ hcon2) (hBt tS)
      rw [sub_sub_cancel] at h2
      exact hb2 h2
    obtain ⟨i0, hi0⟩ := hex
    refine ⟨b0 + 1, tS, ?_, ?_⟩
    · rw [pow_succ, mul_comm]
      refine Nat.mul_le_mul_left p (le_trans ?_ hMM)
      rw [← Nat.cast_pow] at hb1
      exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hB0ne) (Int.natCast_dvd.mp hb1)) hB0
    · intro t ht
      refine ⟨i0, ?_⟩
      intro k hk
      have hnk : k ≤ b0 := by
        by_contra hc
        have hc2 : b0 + 1 ≤ k := by omega
        apply hi0
        have h4 := dvd_sub ((pow_dvd_pow (p : ℤ) hc2).trans hk)
          (aff_cong (A0 i0) (LA i0) t tS _ ht)
        rw [sub_sub_cancel] at h4
        exact h4
      have h5 : (p : ℤ) ^ b0 ∣ aff B0 LB t := by
        have h6 := dvd_add ((pow_dvd_pow (p : ℤ) (Nat.le_succ b0)).trans (hBt t)) hb1
        rw [sub_add_cancel] at h6
        exact h6
      exact (pow_dvd_pow _ hnk).trans h5
  · have hP : ∃ j, LB j ≠ 0 ∧ (B0 = 0 ∨ padicValInt p (LB j) ≤ padicValInt p B0) := by
      by_cases hB0z : B0 = 0
      · rcases hB with h | ⟨j, hj⟩
        · exact absurd hB0z h
        · exact ⟨j, hj, Or.inl hB0z⟩
      · have h2 : ¬ ∀ j, (p : ℤ) ^ (padicValInt p B0 + 1) ∣ LB j := fun h => h1 ⟨hB0z, h⟩
        obtain ⟨j, hj⟩ := not_forall.mp h2
        rw [padicValInt_dvd_iff] at hj
        refine ⟨j, fun h => hj (Or.inl h), Or.inr ?_⟩
        by_contra hc
        exact hj (Or.inr (by omega))
    obtain ⟨jw, hjw, hjwB⟩ := hP
    obtain ⟨jm, hjm, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun j => LB j ≠ 0)) (fun j => padicValInt p (LB j))
      ⟨jw, by simp [hjw]⟩
    have hjm0 : LB jm ≠ 0 := (Finset.mem_filter.mp hjm).2
    have hC : ∀ k : ℕ, (p : ℤ) ^ k ∣ LB jm → (p : ℤ) ^ k ∣ B0 ∧ ∀ j, (p : ℤ) ^ k ∣ LB j := by
      intro k hk
      rw [padicValInt_dvd_iff] at hk
      have hk' : k ≤ padicValInt p (LB jm) := by
        rcases hk with h | h
        · exact absurd h hjm0
        · exact h
      constructor
      · rw [padicValInt_dvd_iff]
        rcases hjwB with h | h
        · exact Or.inl h
        · exact Or.inr (le_trans hk' (le_trans (hmin jw (by simp [hjw])) h))
      · intro j
        rw [padicValInt_dvd_iff]
        by_cases hj : LB j = 0
        · exact Or.inl hj
        · exact Or.inr (le_trans hk' (hmin j (by simp [hj])))
    have hcl : ∃ i0 j', LB jm * LA i0 j' ≠ LA i0 jm * LB j' := by
      by_contra hcon
      have hall : ∀ i j, LB jm * LA i j = LA i jm * LB j := by
        intro i j
        by_contra hij
        exact hcon ⟨i, j, hij⟩
      apply hminor
      have e : LB jm * LB jm * (LA i1 j1 * LA i2 j2 - LA i1 j2 * LA i2 j1) = 0 := by
        linear_combination (LB jm * LA i2 j2) * hall i1 j1 + (LA i1 jm * LB j1) * hall i2 j2
          - (LB jm * LA i2 j1) * hall i1 j2 - (LA i1 jm * LB j2) * hall i2 j1
      rcases mul_eq_zero.mp e with h | h
      · exact absurd (mul_self_eq_zero.mp h) hjm0
      · exact sub_eq_zero.mp h
    obtain ⟨i0, j', hne⟩ := hcl
    have hprod : ∀ a b : ℤ, a.natAbs ≤ M → b.natAbs ≤ M → (a * b).natAbs ≤ M * M := by
      intro a b ha hb
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul ha hb
    obtain ⟨e, tp, hb, hgood⟩ := local_p2 p hp (A0 i0) (LA i0) B0 LB jm hC j' hne (2 * (M * M))
      (by
        refine le_trans (Int.natAbs_sub_le _ _) ?_
        have h3 := hprod _ _ (hLB jm) (hA0 i0)
        have h4 := hprod _ _ (hLA i0 jm) hB0
        omega)
      (by
        refine le_trans (Int.natAbs_sub_le _ _) ?_
        have h3 := hprod _ _ (hLB jm) (hLA i0 j')
        have h4 := hprod _ _ (hLA i0 jm) (hLB j')
        omega)
    exact ⟨e, tp, hb, fun t ht => ⟨i0, hgood t ht⟩⟩

def case2Bound (r M : ℕ) : ℕ :=
  2 * (M * (2 * (M * M))) ^ (M + 1)
    + (2 * ((M + r * (M * (2 * (M * (2 * (M * M))) ^ (M + 1)))) * M))
      * (M * (2 * (M * M))) ^ (M + 1)

theorem case2 {r m M : ℕ} (hM : 1 ≤ M)
    (A0 : Fin m → ℤ) (LA : Fin m → Fin r → ℤ) (B0 : ℤ) (LB : Fin r → ℤ)
    (hA0 : ∀ i, (A0 i).natAbs ≤ M) (hLA : ∀ i j, (LA i j).natAbs ≤ M)
    (hB0 : B0.natAbs ≤ M) (hLB : ∀ j, (LB j).natAbs ≤ M)
    (i1 i2 : Fin m) (j1 j2 : Fin r) (hminor : LA i1 j1 * LA i2 j2 ≠ LA i1 j2 * LA i2 j1)
    (tS : Fin r → ℕ)
    (hdiv : ∀ d : ℤ, (∀ i, d ∣ aff (A0 i) (LA i) tS) → d ∣ aff B0 LB tS) :
    ∃ t : Fin r → ℕ, (∀ j, t j ≤ case2Bound r M) ∧
      ∀ d : ℤ, (∀ i, d ∣ aff (A0 i) (LA i) t) → d ∣ aff B0 LB t := by
  classical
  by_cases hBz : B0 = 0 ∧ ∀ j, LB j = 0
  · refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_⟩
    intro d _
    rw [aff_zero, hBz.1]
    exact dvd_zero d
  have hB : B0 ≠ 0 ∨ ∃ j, LB j ≠ 0 := by
    by_contra hc
    apply hBz
    constructor
    · by_contra h
      exact hc (Or.inl h)
    · intro j
      by_contra h
      exact hc (Or.inr ⟨j, h⟩)
  have hia : ∃ ia, LA ia j1 ≠ 0 := by
    by_contra hc
    have h1 : LA i1 j1 = 0 := by
      by_contra h
      exact hc ⟨i1, h⟩
    have h2 : LA i2 j1 = 0 := by
      by_contra h
      exact hc ⟨i2, h⟩
    apply hminor
    rw [h1, h2]
    ring
  obtain ⟨ia, hia⟩ := hia
  have hDpos : 0 < (LA ia j1).natAbs := Int.natAbs_pos.mpr hia
  have hloc := fun (p : ℕ) (hp : p.Prime) =>
    local_good A0 LA B0 LB hA0 hLA hB0 hLB i1 i2 j1 j2 hminor hB tS hdiv p hp
  choose! e tp he1 he2 using hloc
  have hSprime : ∀ p ∈ (LA ia j1).natAbs.primeFactors, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have hSle : ∀ p ∈ (LA ia j1).natAbs.primeFactors, p ≤ M :=
    fun p hp => le_trans (Nat.le_of_dvd hDpos (Nat.dvd_of_mem_primeFactors hp)) (hLA ia j1)
  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : ℕ, Q0 = ∏ p ∈ (LA ia j1).natAbs.primeFactors, p ^ e p := ⟨_, rfl⟩
  have hQpos : 0 < Q0 := by
    rw [hQ0]
    exact Finset.prod_pos (fun p hp => pow_pos (hSprime p hp).pos _)
  have hQdvd : ∀ p ∈ (LA ia j1).natAbs.primeFactors, p ^ e p ∣ Q0 := by
    intro p hp
    rw [hQ0]
    exact Finset.dvd_prod_of_mem _ hp
  have hbase : 0 < M * (2 * (M * M)) := Nat.mul_pos hM (Nat.mul_pos two_pos (Nat.mul_pos hM hM))
  have hQle : Q0 ≤ (M * (2 * (M * M))) ^ (M + 1) := by
    rw [hQ0]
    refine le_trans (Finset.prod_le_pow_card _ _ (M * (2 * (M * M))) ?_) ?_
    · intro p hp
      exact le_trans (he1 p (hSprime p hp)) (Nat.mul_le_mul_right _ (hSle p hp))
    · refine Nat.pow_le_pow_right hbase ?_
      have hsub : (LA ia j1).natAbs.primeFactors ⊆ Finset.range (M + 1) := by
        intro p hp
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hSle p hp))
      have h := Finset.card_le_card hsub
      rwa [Finset.card_range] at h
  have hQprime : ∀ p : ℕ, p.Prime → p ∣ Q0 → p ∣ (LA ia j1).natAbs := by
    intro p hp hd
    rw [hQ0] at hd
    obtain ⟨p', hp', hd'⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
    have h := (Nat.prime_dvd_prime_iff_eq hp (hSprime p' hp')).mp (hp.dvd_of_dvd_pow hd')
    rw [h]
    exact Nat.dvd_of_mem_primeFactors hp'
  have hcrt : ∀ j : Fin r, ∃ k : ℕ, ∀ p ∈ (LA ia j1).natAbs.primeFactors,
      k ≡ tp p j [MOD p ^ e p] := by
    intro j
    have x := Nat.chineseRemainderOfFinset (fun p => tp p j) (fun p => p ^ e p)
      (LA ia j1).natAbs.primeFactors
      (fun p hp => pow_ne_zero _ (hSprime p hp).ne_zero)
      (by
        intro p hp q hq hne
        exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hSprime p (Finset.mem_coe.mp hp))
          (hSprime q (Finset.mem_coe.mp hq))).mpr hne))
    exact ⟨x.1, x.2⟩
  choose kk hkk using hcrt
  have ht1 : ∀ p ∈ (LA ia j1).natAbs.primeFactors, ∀ j : Fin r,
      (p : ℤ) ^ e p ∣ ((kk j % Q0 : ℕ) : ℤ) - (tp p j : ℤ) := by
    intro p hp j
    have h1 : kk j % Q0 ≡ kk j [MOD p ^ e p] :=
      Nat.ModEq.of_dvd (hQdvd p hp) (Nat.mod_modEq _ _)
    have h3 := Nat.modEq_iff_dvd.mp (h1.trans (hkk j p hp)).symm
    rw [Nat.cast_pow] at h3
    exact h3
  have hdl1 : LA i2 j1 * LA i1 j1 - LA i1 j1 * LA i2 j1 = 0 := by ring
  have hdl2 : LA i2 j1 * LA i1 j2 - LA i1 j1 * LA i2 j2 ≠ 0 := by
    intro h
    apply hminor
    linear_combination -h
  have hcomb : ∀ t : Fin r → ℕ,
      LA i2 j1 * aff (A0 i1) (LA i1) t - LA i1 j1 * aff (A0 i2) (LA i2) t
      = aff (LA i2 j1 * A0 i1 - LA i1 j1 * A0 i2)
        (fun j => LA i2 j1 * LA i1 j - LA i1 j1 * LA i2 j) t :=
    fun t => aff_comb _ _ _ _ _ _ t
  have hex : ∃ t0 : Fin r → ℕ, (∀ j, t0 j ≤ 2 * Q0)
      ∧ (∀ j, (Q0 : ℤ) ∣ (t0 j : ℤ) - ((kk j % Q0 : ℕ) : ℤ))
      ∧ aff (LA i2 j1 * A0 i1 - LA i1 j1 * A0 i2)
        (fun j => LA i2 j1 * LA i1 j - LA i1 j1 * LA i2 j) t0 ≠ 0 := by
    by_cases h : aff (LA i2 j1 * A0 i1 - LA i1 j1 * A0 i2)
        (fun j => LA i2 j1 * LA i1 j - LA i1 j1 * LA i2 j) (fun j => kk j % Q0) = 0
    · refine ⟨fun k => kk k % Q0 + (if k = j2 then Q0 else 0), ?_, ?_, ?_⟩
      · intro j
        have h1 := Nat.mod_lt (kk j) hQpos
        dsimp only
        split_ifs <;> omega
      · intro j
        dsimp only
        split_ifs
        · rw [Nat.cast_add, add_sub_cancel_left]
        · simp
      · rw [aff_add, aff_sing, h, zero_add]
        exact mul_ne_zero hdl2 (by exact_mod_cast (ne_of_gt hQpos))
    · exact ⟨fun j => kk j % Q0,
        fun j => le_trans (le_of_lt (Nat.mod_lt (kk j) hQpos)) (by omega),
        fun j => by simp, h⟩
  obtain ⟨t0, ht0b, ht0c, hDne⟩ := hex
  have hDb : (aff (LA i2 j1 * A0 i1 - LA i1 j1 * A0 i2)
      (fun j => LA i2 j1 * LA i1 j - LA i1 j1 * LA i2 j) t0).natAbs
      ≤ 2 * ((M + r * (M * (2 * Q0))) * M) := by
    rw [← hcomb t0]
    refine le_trans (Int.natAbs_sub_le _ _) ?_
    have hX : ∀ i, (aff (A0 i) (LA i) t0).natAbs ≤ M + r * (M * (2 * Q0)) := fun i =>
      le_trans (aff_natAbs_le (A0 i) (LA i) t0 M _ (hLA i) ht0b) (Nat.add_le_add_right (hA0 i) _)
    rw [Int.natAbs_mul, Int.natAbs_mul]
    have h1 := Nat.mul_le_mul (hLA i2 j1) (hX i1)
    have h2 := Nat.mul_le_mul (hLA i1 j1) (hX i2)
    rw [mul_comm M] at h1 h2
    omega
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ∏ p ∈ ((aff (LA i2 j1 * A0 i1 - LA i1 j1 * A0 i2)
      (fun j => LA i2 j1 * LA i1 j - LA i1 j1 * LA i2 j) t0).natAbs.primeFactors.filter
      (fun p : ℕ => ¬ (p : ℤ) ∣ aff (A0 ia) (LA ia) t0)), p := ⟨_, rfl⟩
  have hqle : q ≤ 2 * ((M + r * (M * (2 * Q0))) * M) := by
    refine le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hDne) ?_) hDb
    rw [hq]
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
      (Nat.prod_primeFactors_dvd _)
  refine ⟨fun k => t0 k + (if k = j1 then q * Q0 else 0), ?_, ?_⟩
  · intro j
    unfold case2Bound
    have h1 : t0 j ≤ 2 * (M * (2 * (M * M))) ^ (M + 1) :=
      le_trans (ht0b j) (Nat.mul_le_mul_left 2 hQle)
    have h2 : q * Q0 ≤ (2 * ((M + r * (M * (2 * (M * (2 * (M * M))) ^ (M + 1)))) * M))
        * (M * (2 * (M * M))) ^ (M + 1) := by
      refine Nat.mul_le_mul (le_trans hqle ?_) hQle
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right M (Nat.add_le_add_left
        (Nat.mul_le_mul_left r (Nat.mul_le_mul_left M (Nat.mul_le_mul_left 2 hQle))) M))
    dsimp only
    split_ifs <;> omega
  · intro d hd
    have hdD : d ∣ aff (LA i2 j1 * A0 i1 - LA i1 j1 * A0 i2)
        (fun j => LA i2 j1 * LA i1 j - LA i1 j1 * LA i2 j) t0 := by
      have h1 := dvd_sub (Dvd.dvd.mul_left (hd i1) (LA i2 j1)) (Dvd.dvd.mul_left (hd i2) (LA i1 j1))
      rw [hcomb, aff_add, aff_sing, hdl1, zero_mul, add_zero] at h1
      exact h1
    rw [← Int.natAbs_dvd_natAbs, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    have hpk' : (p : ℤ) ^ k ∣ d := by
      rw [← Nat.cast_pow]
      exact Int.natCast_dvd.mpr hpk
    suffices hsuf : (p : ℤ) ^ k ∣ aff B0 LB (fun k => t0 k + (if k = j1 then q * Q0 else 0)) by
      rw [← Nat.cast_pow] at hsuf
      exact Int.natCast_dvd.mp hsuf
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, pow_zero]
      exact one_dvd _
    have hpd : (p : ℤ) ∣ d := (dvd_pow_self (p : ℤ) (ne_of_gt hkpos)).trans hpk'
    by_cases hpD : p ∣ (LA ia j1).natAbs
    · have hpS : p ∈ (LA ia j1).natAbs.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpD, ne_of_gt hDpos⟩
      have hQ' : (p : ℤ) ^ e p ∣ (Q0 : ℤ) := by
        rw [← Nat.cast_pow]
        exact Int.natCast_dvd_natCast.mpr (hQdvd p hpS)
      obtain ⟨i0, hi0⟩ := he2 p hp (fun k => t0 k + (if k = j1 then q * Q0 else 0)) (by
        intro j
        have h1 : (Q0 : ℤ) ∣ ((t0 j + (if j = j1 then q * Q0 else 0) : ℕ) : ℤ) - (t0 j : ℤ) := by
          split_ifs
          · rw [Nat.cast_add, add_sub_cancel_left, Nat.cast_mul]
            exact dvd_mul_left _ _
          · simp
        have h2 := dvd_add (dvd_add (hQ'.trans h1) (hQ'.trans (ht0c j))) (ht1 p hpS j)
        have e3 : ((t0 j + (if j = j1 then q * Q0 else 0) : ℕ) : ℤ) - (t0 j : ℤ)
            + ((t0 j : ℤ) - ((kk j % Q0 : ℕ) : ℤ)) + (((kk j % Q0 : ℕ) : ℤ) - (tp p j : ℤ))
            = ((t0 j + (if j = j1 then q * Q0 else 0) : ℕ) : ℤ) - (tp p j : ℤ) := by ring
        rw [e3] at h2
        exact h2)
      exact hi0 k (hpk'.trans (hd i0))
    · exfalso
      have hpDel : p ∈ (aff (LA i2 j1 * A0 i1 - LA i1 j1 * A0 i2)
          (fun j => LA i2 j1 * LA i1 j - LA i1 j1 * LA i2 j) t0).natAbs.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp (hpd.trans hdD),
          Int.natAbs_ne_zero.mpr hDne⟩
      have hpa : (p : ℤ) ∣ aff (A0 ia) (LA ia) t0 + LA ia j1 * ((q * Q0 : ℕ) : ℤ) := by
        have h1 := hpd.trans (hd ia)
        rw [aff_add, aff_sing] at h1
        exact h1
      have hpnQ : ¬ p ∣ Q0 := fun h => hpD (hQprime p hp h)
      by_cases hpa0 : (p : ℤ) ∣ aff (A0 ia) (LA ia) t0
      · have hpq : ¬ p ∣ q := by
          intro h
          rw [hq] at h
          obtain ⟨p', hp', hd'⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
          have hpp' := (Nat.prime_dvd_prime_iff_eq hp
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp').1)).mp hd'
          rw [← hpp'] at hp'
          exact (Finset.mem_filter.mp hp').2 hpa0
        have h2 : (p : ℤ) ∣ LA ia j1 * ((q * Q0 : ℕ) : ℤ) := (dvd_add_right hpa0).mp hpa
        have h3 := Int.natCast_dvd.mp h2
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h3
        rcases (Nat.Prime.dvd_mul hp).mp h3 with h | h
        · exact hpD h
        · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
          · exact hpq h
          · exact hpnQ h
      · have hpq : p ∣ q := by
          rw [hq]
          exact Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_filter.mpr ⟨hpDel, hpa0⟩)
        apply hpa0
        have h2 : (p : ℤ) ∣ LA ia j1 * ((q * Q0 : ℕ) : ℤ) := by
          refine Dvd.dvd.mul_left ?_ _
          rw [Nat.cast_mul]
          exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hpq) _
        exact (dvd_add_left h2).mp hpa

def affineGcdBound (r m M : ℕ) : ℕ :=
  m + (r + 2) * (r + 1).factorial * M ^ (r + 1) + M + 2 * (M * M)
    + (2 * (r * (M * M)) + (M + r * (M * (2 * (r * (M * M))))) * M
      + (r + 2) * (r + 1).factorial * (M + (2 * (M * M) + 2 * M) * M) ^ (r + 1))
    + (2 * (M * (2 * (M * M))) ^ (M + 1)
      + (2 * ((M + r * (M * (2 * (M * (2 * (M * M))) ^ (M + 1)))) * M))
        * (M * (2 * (M * M))) ^ (M + 1))

theorem affine_gcd_bounded
    (hlin : ∀ {p d M : ℕ}, 1 ≤ M →
      ∀ (H : Fin p → Fin d → ℤ) (c : Fin p → ℤ),
        (∀ i j, (H i j).natAbs ≤ M) → (∀ i, (c i).natAbs ≤ M) →
        ∀ (xStar : Fin d → ℕ), (∀ i, ∑ j : Fin d, H i j * (xStar j : ℤ) = c i) →
          ∃ x0 : Fin d → ℕ, (∀ i, ∑ j : Fin d, H i j * (x0 j : ℤ) = c i) ∧
            ∀ j, x0 j ≤ coneResBound d M)
    {r m M : ℕ} (hM : 1 ≤ M)
    (A0 : Fin m → ℤ) (LA : Fin m → Fin r → ℤ) (B0 : ℤ) (LB : Fin r → ℤ)
    (hA0 : ∀ i, (A0 i).natAbs ≤ M) (hLA : ∀ i j, (LA i j).natAbs ≤ M)
    (hB0 : B0.natAbs ≤ M) (hLB : ∀ j, (LB j).natAbs ≤ M)
    (tStar : Fin r → ℕ)
    (hdiv : ∀ d : ℤ, (∀ i : Fin m, d ∣ (A0 i + ∑ j : Fin r, LA i j * (tStar j : ℤ))) →
      d ∣ (B0 + ∑ j : Fin r, LB j * (tStar j : ℤ))) :
    ∃ t : Fin r → ℕ,
      (∀ j, t j ≤ affineGcdBound r m M) ∧
      (∀ d : ℤ, (∀ i : Fin m, d ∣ (A0 i + ∑ j : Fin r, LA i j * (t j : ℤ))) →
        d ∣ (B0 + ∑ j : Fin r, LB j * (t j : ℤ))) := by
  have hdiv' : ∀ d : ℤ, (∀ i, d ∣ aff (A0 i) (LA i) tStar) → d ∣ aff B0 LB tStar := hdiv
  suffices hsuf : ∃ t : Fin r → ℕ, (∀ j, t j ≤ affineGcdBound r m M) ∧
      ∀ d : ℤ, (∀ i, d ∣ aff (A0 i) (LA i) t) → d ∣ aff B0 LB t from hsuf
  have hb1 : coneResBound r M ≤ affineGcdBound r m M := by
    unfold coneResBound affineGcdBound
    omega
  have hb2 : M ≤ affineGcdBound r m M := by
    unfold affineGcdBound
    omega
  have hb3 : 2 * (M * M) ≤ affineGcdBound r m M := by
    unfold affineGcdBound
    omega
  have hb4 : linBound r M ≤ affineGcdBound r m M := by
    unfold linBound affineGcdBound
    omega
  have hb5 : case2Bound r M ≤ affineGcdBound r m M := by
    unfold case2Bound affineGcdBound
    omega
  have hprod : ∀ a b : ℤ, a.natAbs ≤ M → b.natAbs ≤ M → (a * b).natAbs ≤ M * M := by
    intro a b ha hb
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ha hb
  by_cases h2 : ∃ i1 i2 j1 j2, LA i1 j1 * LA i2 j2 ≠ LA i1 j2 * LA i2 j1
  · obtain ⟨i1, i2, j1, j2, hminor⟩ := h2
    obtain ⟨t, htb, htd⟩ := case2 hM A0 LA B0 LB hA0 hLA hB0 hLB i1 i2 j1 j2 hminor tStar hdiv'
    exact ⟨t, fun j => le_trans (htb j) hb5, htd⟩
  have hmin : ∀ i1 i2 j1 j2, LA i1 j1 * LA i2 j2 = LA i1 j2 * LA i2 j1 := by
    intro i1 i2 j1 j2
    by_contra h
    exact h2 ⟨i1, i2, j1, j2, h⟩
  by_cases h0 : ∃ i0 j0, LA i0 j0 ≠ 0
  · obtain ⟨i0, j0, hi0j0⟩ := h0
    by_cases h1a : ∃ ia ib, A0 ia * LA ib j0 ≠ A0 ib * LA ia j0
    · obtain ⟨ia, ib, hab⟩ := h1a
      have hcoef : ∀ j, LA ib j0 * LA ia j - LA ia j0 * LA ib j = 0 := by
        intro j
        linear_combination hmin ib ia j0 j
      have hconst : ∀ t : Fin r → ℕ,
          LA ib j0 * aff (A0 ia) (LA ia) t - LA ia j0 * aff (A0 ib) (LA ib) t
          = LA ib j0 * A0 ia - LA ia j0 * A0 ib := by
        intro t
        rw [aff_comb]
        unfold aff
        simp [hcoef]
      have hDne : LA ib j0 * A0 ia - LA ia j0 * A0 ib ≠ 0 := by
        intro h
        apply hab
        linear_combination h
      have hDpos : 0 < (LA ib j0 * A0 ia - LA ia j0 * A0 ib).natAbs := Int.natAbs_pos.mpr hDne
      have hDle : (LA ib j0 * A0 ia - LA ia j0 * A0 ib).natAbs ≤ 2 * (M * M) := by
        refine le_trans (Int.natAbs_sub_le _ _) ?_
        have h3 := hprod _ _ (hLA ib j0) (hA0 ia)
        have h4 := hprod _ _ (hLA ia j0) (hA0 ib)
        omega
      refine ⟨fun j => tStar j % (LA ib j0 * A0 ia - LA ia j0 * A0 ib).natAbs, ?_, ?_⟩
      · intro j
        have h3 := Nat.mod_lt (tStar j) hDpos
        dsimp only
        omega
      · refine transfer A0 LA B0 LB ((LA ib j0 * A0 ia - LA ia j0 * A0 ib).natAbs : ℤ) tStar _
          (fun j => mod_cast_dvd _ _) ?_ hdiv'
        intro d hd
        rw [Int.dvd_natAbs, ← hconst (fun j => tStar j % (LA ib j0 * A0 ia - LA ia j0 * A0 ib).natAbs)]
        exact dvd_sub (Dvd.dvd.mul_left (hd ia) _) (Dvd.dvd.mul_left (hd ib) _)
    · have hpar : ∀ ia ib, A0 ia * LA ib j0 = A0 ib * LA ia j0 := by
        intro ia ib
        by_contra h
        exact h1a ⟨ia, ib, h⟩
      obtain ⟨w', hw', hgcd⟩ := Finset.extract_gcd (fun i => LA i j0)
        (⟨i0, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
      generalize (Finset.univ : Finset (Fin m)).gcd (fun i => LA i j0) = G at hw'
      have hG : G ≠ 0 := by
        intro h
        apply hi0j0
        have e1 := hw' i0 (Finset.mem_univ _)
        rw [h, zero_mul] at e1
        exact e1
      have hw0 : w' i0 ≠ 0 := by
        intro h
        apply hi0j0
        have e1 := hw' i0 (Finset.mem_univ _)
        rw [h, mul_zero] at e1
        exact e1
      have hU : ∀ x y : ℤ, (∀ i, x ∣ w' i * y) → x ∣ y := by
        intro x y h
        have h1 : x ∣ (Finset.univ : Finset (Fin m)).gcd (fun i => w' i * y) :=
          Finset.dvd_gcd (fun i _ => h i)
        rw [Finset.gcd_mul_right, hgcd, one_mul] at h1
        exact dvd_normalize_iff.mp h1
      have hR1 : ∀ i, w' i0 * A0 i = w' i * A0 i0 := by
        intro i
        have e1 : LA i0 j0 = G * w' i0 := hw' i0 (Finset.mem_univ _)
        have e2 : LA i j0 = G * w' i := hw' i (Finset.mem_univ _)
        apply mul_left_cancel₀ hG
        linear_combination hpar i i0 - (A0 i) * e1 + (A0 i0) * e2
      have hR2 : ∀ i j, w' i0 * LA i j = w' i * LA i0 j := by
        intro i j
        have e1 : LA i0 j0 = G * w' i0 := hw' i0 (Finset.mem_univ _)
        have e2 : LA i j0 = G * w' i := hw' i (Finset.mem_univ _)
        apply mul_left_cancel₀ hG
        linear_combination hmin i0 i j0 j - (LA i j) * e1 + (LA i0 j) * e2
      obtain ⟨c0, hc0⟩ : w' i0 ∣ A0 i0 := hU _ _ (fun i => Dvd.intro (A0 i) (hR1 i))
      have hcLex : ∀ j, w' i0 ∣ LA i0 j := fun j => hU _ _ (fun i => Dvd.intro (LA i j) (hR2 i j))
      choose cL hcL using hcLex
      have hAi : ∀ i, A0 i = w' i * c0 := by
        intro i
        apply mul_left_cancel₀ hw0
        linear_combination hR1 i + (w' i) * hc0
      have hLi : ∀ i j, LA i j = w' i * cL j := by
        intro i j
        apply mul_left_cancel₀ hw0
        linear_combination hR2 i j + (w' i) * hcL j
      have hform : ∀ (i : Fin m) (t : Fin r → ℕ),
          aff (A0 i) (LA i) t = w' i * aff c0 cL t := by
        intro i t
        rw [aff_scale]
        exact aff_congr_coeff _ _ _ _ t (hAi i) (fun j => hLi i j)
      have hfac : ∀ x y z : ℤ, x = y * z → y ≠ 0 → z.natAbs ≤ x.natAbs := by
        intro x y z h hy
        rw [h, Int.natAbs_mul]
        exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hy)
      have hj0 : cL j0 ≠ 0 := by
        intro h
        apply hi0j0
        rw [hcL j0, h, mul_zero]
      have hdivc : aff c0 cL tStar ∣ aff B0 LB tStar :=
        hdiv' _ (fun i => by rw [hform]; exact dvd_mul_left _ _)
      obtain ⟨t, htb, htd⟩ := lin_div (fun p d M' => @hlin p d M') hM c0 cL B0 LB
        (le_trans (hfac _ _ _ hc0 hw0) (hA0 i0))
        (fun j => le_trans (hfac _ _ _ (hcL j) hw0) (hLA i0 j))
        hB0 hLB j0 hj0 tStar hdivc
      refine ⟨t, fun j => le_trans (htb j) hb4, ?_⟩
      intro d hd
      exact (hU d _ (fun i => by rw [← hform]; exact hd i)).trans htd
  · have hLA0 : ∀ i j, LA i j = 0 := by
      intro i j
      by_contra h
      exact h0 ⟨i, j, h⟩
    have hconst : ∀ (i : Fin m) (t : Fin r → ℕ), aff (A0 i) (LA i) t = A0 i := by
      intro i t
      unfold aff
      simp [hLA0]
    by_cases hA : ∃ i0, A0 i0 ≠ 0
    · obtain ⟨i0, hi0⟩ := hA
      have hDpos : 0 < (A0 i0).natAbs := Int.natAbs_pos.mpr hi0
      refine ⟨fun j => tStar j % (A0 i0).natAbs, ?_, ?_⟩
      · intro j
        have h3 := Nat.mod_lt (tStar j) hDpos
        have h4 := hA0 i0
        dsimp only
        omega
      · refine transfer A0 LA B0 LB ((A0 i0).natAbs : ℤ) tStar _
          (fun j => mod_cast_dvd _ _) ?_ hdiv'
        intro d hd
        have h3 := hd i0
        rw [hconst] at h3
        exact Int.dvd_natAbs.mpr h3
    · have hA0z : ∀ i, A0 i = 0 := by
        intro i
        by_contra h
        exact hA ⟨i, h⟩
      have hBS : aff B0 LB tStar = 0 := by
        have h3 := hdiv' 0 (fun i => by rw [hconst, hA0z i])
        exact zero_dvd_iff.mp h3
      obtain ⟨x0, hx0, hxb⟩ := hlin hM (fun (_ : Fin 1) j => LB j) (fun _ => -B0)
        (fun _ j => hLB j) (fun _ => by rw [Int.natAbs_neg]; exact hB0) tStar
        (fun _ => by
          unfold aff at hBS
          linarith)
      refine ⟨x0, fun j => le_trans (hxb j) hb1, ?_⟩
      intro d _
      have h3 : aff B0 LB x0 = 0 := by
        unfold aff
        have h4 := hx0 0
        linarith
      rw [h3]
      exact dvd_zero d

end Mo156457.Part2

namespace Mo156457.Part3

open OMA.S_mo_156457

def coneResBound (d M : ℕ) : ℕ := (d + 2) * (d + 1).factorial * M ^ (d + 1)
def polyConeBound (n p M : ℕ) : ℕ := coneResBound (2 * n + p) M
def affineGcdBound (r m M : ℕ) : ℕ :=
  m + (r + 2) * (r + 1).factorial * M ^ (r + 1) + M + 2 * (M * M)
    + (2 * (r * (M * M)) + (M + r * (M * (2 * (r * (M * M))))) * M
      + (r + 2) * (r + 1).factorial * (M + (2 * (M * M) + 2 * M) * M) ^ (r + 1))
    + (2 * (M * (2 * (M * M))) ^ (M + 1)
      + (2 * ((M + r * (M * (2 * (M * (2 * (M * M))) ^ (M + 1)))) * M))
        * (M * (2 * (M * M))) ^ (M + 1))

def HLin : Prop :=
  ∀ {p d M : ℕ}, 1 ≤ M →
      ∀ (H : Fin p → Fin d → ℤ) (c : Fin p → ℤ),
        (∀ i j, (H i j).natAbs ≤ M) → (∀ i, (c i).natAbs ≤ M) →
        ∀ (xStar : Fin d → ℕ), (∀ i, ∑ j : Fin d, H i j * (xStar j : ℤ) = c i) →
          ∃ x0 : Fin d → ℕ, (∀ i, ∑ j : Fin d, H i j * (x0 j : ℤ) = c i) ∧
            ∀ j, x0 j ≤ coneResBound d M

def HPoly : Prop :=
  ∀ {n p M : ℕ}, 1 ≤ M →
      ∀ (Q : Fin p → Fin n → ℤ) (b : Fin p → ℤ),
        (∀ i j, (Q i j).natAbs ≤ M) → (∀ i, (b i).natAbs ≤ M) →
        ∀ (lStar : Fin n → ℤ), (∀ i, ∑ j : Fin n, Q i j * lStar j ≤ b i) →
          ∃ (b0 : Fin n → ℤ) (r : ℕ) (u : Fin r → Fin n → ℤ) (tStar : Fin r → ℕ),
            r ≤ 2 * n + p ∧
            (∀ j, lStar j = b0 j + ∑ k : Fin r, (tStar k : ℤ) * u k j) ∧
            (∀ t : Fin r → ℕ, ∀ i, ∑ j : Fin n, Q i j * (b0 j + ∑ k : Fin r, (t k : ℤ) * u k j) ≤ b i) ∧
            (∀ j, (b0 j).natAbs ≤ polyConeBound n p M) ∧
            (∀ k j, (u k j).natAbs ≤ polyConeBound n p M)

def HGcd : Prop :=
  ∀ {r m M : ℕ}, 1 ≤ M →
      ∀ (A0 : Fin m → ℤ) (LA : Fin m → Fin r → ℤ) (B0 : ℤ) (LB : Fin r → ℤ),
        (∀ i, (A0 i).natAbs ≤ M) → (∀ i j, (LA i j).natAbs ≤ M) →
        B0.natAbs ≤ M → (∀ j, (LB j).natAbs ≤ M) →
        ∀ (tStar : Fin r → ℕ),
          (∀ d : ℤ, (∀ i : Fin m, d ∣ (A0 i + ∑ j : Fin r, LA i j * (tStar j : ℤ))) →
            d ∣ (B0 + ∑ j : Fin r, LB j * (tStar j : ℤ))) →
          ∃ t : Fin r → ℕ,
            (∀ j, t j ≤ affineGcdBound r m M) ∧
            (∀ d : ℤ, (∀ i : Fin m, d ∣ (A0 i + ∑ j : Fin r, LA i j * (t j : ℤ))) →
              d ∣ (B0 + ∑ j : Fin r, LB j * (t j : ℤ)))

theorem lin_gen (hlin : HLin) {ι κ : Type} [Fintype ι] [Fintype κ] {M D : ℕ} (hM : 1 ≤ M)
    (hD : Fintype.card κ = D) (H : ι → κ → ℤ) (c : ι → ℤ)
    (hH : ∀ i j, (H i j).natAbs ≤ M) (hc : ∀ i, (c i).natAbs ≤ M)
    (xS : κ → ℕ) (hx : ∀ i, ∑ j, H i j * (xS j : ℤ) = c i) :
    ∃ x0 : κ → ℕ, (∀ i, ∑ j, H i j * (x0 j : ℤ) = c i) ∧ ∀ j, x0 j ≤ coneResBound D M := by
  subst hD
  obtain ⟨x0, h1, h2⟩ := hlin hM
    (fun i j => H ((Fintype.equivFin ι).symm i) ((Fintype.equivFin κ).symm j))
    (fun i => c ((Fintype.equivFin ι).symm i)) (fun i j => hH _ _) (fun i => hc _)
    (fun j => xS ((Fintype.equivFin κ).symm j))
    (fun i => by
      rw [← hx ((Fintype.equivFin ι).symm i)]
      exact Equiv.sum_comp (Fintype.equivFin κ).symm
        (fun j => H ((Fintype.equivFin ι).symm i) j * (xS j : ℤ)))
  refine ⟨fun j => x0 (Fintype.equivFin κ j), fun i => ?_, fun j => h2 _⟩
  have h := h1 (Fintype.equivFin ι i)
  simp only [Equiv.symm_apply_apply] at h
  have h3 := Equiv.sum_comp (Fintype.equivFin κ)
    (fun j => H i ((Fintype.equivFin κ).symm j) * (x0 j : ℤ))
  simp only [Equiv.symm_apply_apply] at h3
  rw [h3]
  exact h

theorem pad_sum {r N : ℕ} (h : r ≤ N) (f : Fin N → ℤ) (hf : ∀ k : Fin N, r ≤ k.1 → f k = 0) :
    ∑ k : Fin N, f k = ∑ k : Fin r, f (Fin.castLE h k) := by
  have h1 : ∑ k : Fin r, f (Fin.castLE h k) = ∑ k ∈ Finset.univ.map (Fin.castLEEmb h), f k := by
    rw [Finset.sum_map]
    rfl
  rw [h1]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  apply hf
  by_contra hlt
  apply hk
  rw [Finset.mem_map]
  exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩

theorem poly_gen (hpoly : HPoly) {ι κ : Type} [Fintype ι] [Fintype κ] {M nn pp : ℕ} (hM : 1 ≤ M)
    (hn : Fintype.card κ = nn) (hp : Fintype.card ι = pp) (Q : ι → κ → ℤ) (b : ι → ℤ)
    (hQ : ∀ i j, (Q i j).natAbs ≤ M) (hb : ∀ i, (b i).natAbs ≤ M)
    (lS : κ → ℤ) (hl : ∀ i, ∑ j, Q i j * lS j ≤ b i) :
    ∃ (b0 : κ → ℤ) (u : Fin (2 * nn + pp) → κ → ℤ) (tS : Fin (2 * nn + pp) → ℕ),
      (∀ j, lS j = b0 j + ∑ k, (tS k : ℤ) * u k j) ∧
      (∀ t : Fin (2 * nn + pp) → ℕ, ∀ i, ∑ j, Q i j * (b0 j + ∑ k, (t k : ℤ) * u k j) ≤ b i) ∧
      (∀ j, (b0 j).natAbs ≤ polyConeBound nn pp M) ∧
      (∀ k j, (u k j).natAbs ≤ polyConeBound nn pp M) := by
  subst hn
  subst hp
  obtain ⟨b0, r, u, tS, hr, h1, h2, h3, h4⟩ := hpoly hM
    (fun i j => Q ((Fintype.equivFin ι).symm i) ((Fintype.equivFin κ).symm j))
    (fun i => b ((Fintype.equivFin ι).symm i)) (fun i j => hQ _ _) (fun i => hb _)
    (fun j => lS ((Fintype.equivFin κ).symm j))
    (fun i => by
      refine le_trans (le_of_eq ?_) (hl ((Fintype.equivFin ι).symm i))
      exact Equiv.sum_comp (Fintype.equivFin κ).symm
        (fun j => Q ((Fintype.equivFin ι).symm i) j * lS j))
  have key : ∀ (t : Fin (2 * Fintype.card κ + Fintype.card ι) → ℕ) (j : κ),
      ∑ k : Fin (2 * Fintype.card κ + Fintype.card ι),
        (t k : ℤ) * (if hk : k.1 < r then u ⟨k.1, hk⟩ (Fintype.equivFin κ j) else 0)
      = ∑ k : Fin r, ((t (Fin.castLE hr k) : ℕ) : ℤ) * u k (Fintype.equivFin κ j) := by
    intro t j
    rw [pad_sum hr]
    · apply Finset.sum_congr rfl
      intro k _
      have hk : (Fin.castLE hr k).1 < r := k.2
      rw [dif_pos hk]
      rfl
    · intro k hk
      rw [dif_neg (by omega), mul_zero]
  refine ⟨fun j => b0 (Fintype.equivFin κ j),
    fun k j => if hk : k.1 < r then u ⟨k.1, hk⟩ (Fintype.equivFin κ j) else 0,
    fun k => if hk : k.1 < r then tS ⟨k.1, hk⟩ else 0, ?_, ?_, ?_, ?_⟩
  · intro j
    have h := h1 (Fintype.equivFin κ j)
    simp only [Equiv.symm_apply_apply] at h
    rw [h, key]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hk : (Fin.castLE hr k).1 < r := k.2
    rw [dif_pos hk]
    rfl
  · intro t i
    have h := h2 (fun k => t (Fin.castLE hr k)) (Fintype.equivFin ι i)
    simp only [Equiv.symm_apply_apply] at h
    refine le_trans (le_of_eq ?_) h
    have h5 := Equiv.sum_comp (Fintype.equivFin κ)
      (fun j => Q i ((Fintype.equivFin κ).symm j) *
        (b0 j + ∑ k : Fin r, ((t (Fin.castLE hr k) : ℕ) : ℤ) * u k j))
    simp only [Equiv.symm_apply_apply] at h5
    rw [← h5]
    apply Finset.sum_congr rfl
    intro j _
    rw [key]
  · intro j
    exact h3 _
  · intro k j
    dsimp only
    by_cases hk : k.1 < r
    · rw [dif_pos hk]
      exact h4 _ _
    · rw [dif_neg hk]
      exact Nat.zero_le _

theorem gcd_gen (hgcd : HGcd) {μ : Type} [Fintype μ] {r M mm : ℕ} (hM : 1 ≤ M)
    (hm : Fintype.card μ = mm)
    (A0 : μ → ℤ) (LA : μ → Fin r → ℤ) (B0 : ℤ) (LB : Fin r → ℤ)
    (hA0 : ∀ i, (A0 i).natAbs ≤ M) (hLA : ∀ i j, (LA i j).natAbs ≤ M)
    (hB0 : B0.natAbs ≤ M) (hLB : ∀ j, (LB j).natAbs ≤ M)
    (tS : Fin r → ℕ)
    (hdiv : ∀ d : ℤ, (∀ i : μ, d ∣ (A0 i + ∑ j : Fin r, LA i j * (tS j : ℤ))) →
      d ∣ (B0 + ∑ j : Fin r, LB j * (tS j : ℤ))) :
    ∃ t : Fin r → ℕ,
      (∀ j, t j ≤ affineGcdBound r mm M) ∧
      (∀ d : ℤ, (∀ i : μ, d ∣ (A0 i + ∑ j : Fin r, LA i j * (t j : ℤ))) →
        d ∣ (B0 + ∑ j : Fin r, LB j * (t j : ℤ))) := by
  subst hm
  obtain ⟨t, h1, h2⟩ := hgcd hM (fun i => A0 ((Fintype.equivFin μ).symm i))
    (fun i j => LA ((Fintype.equivFin μ).symm i) j) B0 LB (fun i => hA0 _) (fun i j => hLA _ _)
    hB0 hLB tS (fun d hd => hdiv d (fun i => by
      have h := hd (Fintype.equivFin μ i)
      simp only [Equiv.symm_apply_apply] at h
      exact h))
  exact ⟨t, h1, fun d hd => h2 d (fun i => hd _)⟩

/-! Affine forms -/

def ev {κ : Type} [Fintype κ] (c : ℤ) (v : κ → ℤ) (x : κ → ℤ) : ℤ := c + ∑ j, v j * x j

def pt {κ : Type} {N : ℕ} (b0 : κ → ℤ) (u : Fin N → κ → ℤ) (t : Fin N → ℕ) : κ → ℤ :=
  fun j => b0 j + ∑ k, (t k : ℤ) * u k j

theorem ev_pt {κ : Type} [Fintype κ] {N : ℕ} (c : ℤ) (v : κ → ℤ) (b0 : κ → ℤ)
    (u : Fin N → κ → ℤ) (t : Fin N → ℕ) :
    ev c v (pt b0 u t) = ev c v b0 + ∑ k, (∑ j, v j * u k j) * (t k : ℤ) := by
  unfold ev pt
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem natAbs_sum_le_card {κ : Type} [Fintype κ] (f : κ → ℤ) (B : ℕ)
    (h : ∀ j, (f j).natAbs ≤ B) : (∑ j, f j).natAbs ≤ Fintype.card κ * B := by
  classical
  have h1 : ∀ s : Finset κ, (∑ j ∈ s, f j).natAbs ≤ s.card * B := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have := Int.natAbs_add_le (f a) (∑ j ∈ s, f j)
      have := h a
      linarith [Nat.succ_mul s.card B]
  exact h1 Finset.univ

theorem natAbs_dot_le {κ : Type} [Fintype κ] (v x : κ → ℤ) (A B : ℕ)
    (hv : ∀ j, (v j).natAbs ≤ A) (hx : ∀ j, (x j).natAbs ≤ B) :
    (∑ j, v j * x j).natAbs ≤ Fintype.card κ * (A * B) := by
  apply natAbs_sum_le_card
  intro j
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (hv j) (hx j)

theorem ev_bound {κ : Type} [Fintype κ] (c : ℤ) (v x : κ → ℤ) (C A B : ℕ)
    (hc : c.natAbs ≤ C) (hv : ∀ j, (v j).natAbs ≤ A) (hx : ∀ j, (x j).natAbs ≤ B) :
    (ev c v x).natAbs ≤ C + Fintype.card κ * (A * B) := by
  unfold ev
  have h1 := natAbs_dot_le v x A B hv hx
  have h2 := Int.natAbs_add_le c (∑ j, v j * x j)
  omega

theorem pt_bound {κ : Type} {N : ℕ} (b0 : κ → ℤ) (u : Fin N → κ → ℤ) (t : Fin N → ℕ)
    (R T : ℕ) (hb : ∀ j, (b0 j).natAbs ≤ R) (hu : ∀ k j, (u k j).natAbs ≤ R)
    (ht : ∀ k, t k ≤ T) (j : κ) : (pt b0 u t j).natAbs ≤ R + N * (T * R) := by
  unfold pt
  have h1 := natAbs_dot_le (fun k => (t k : ℤ)) (fun k => u k j) T R
    (fun k => by simpa using ht k) (fun k => hu k j)
  rw [Fintype.card_fin] at h1
  have h2 := Int.natAbs_add_le (b0 j) (∑ k, (t k : ℤ) * u k j)
  have h3 := hb j
  omega

theorem coeffs_nonneg {N : ℕ} (c : ℤ) (w : Fin N → ℤ)
    (h : ∀ t : Fin N → ℕ, 0 ≤ c + ∑ k, w k * (t k : ℤ)) : 0 ≤ c ∧ ∀ k, 0 ≤ w k := by
  have h0 : 0 ≤ c := by
    have := h (fun _ => 0)
    simpa using this
  refine ⟨h0, fun k => ?_⟩
  by_contra hk
  have h1 := h (fun k' => if k' = k then c.toNat + 1 else 0)
  have h2 : ∑ k', w k' * (((if k' = k then c.toNat + 1 else 0 : ℕ)) : ℤ)
      = w k * ((c.toNat + 1 : ℕ) : ℤ) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hk'
      exact absurd (Finset.mem_univ k) hk'
  rw [h2] at h1
  have h3 : ((c.toNat + 1 : ℕ) : ℤ) = c + 1 := by
    push_cast
    rw [Int.toNat_of_nonneg h0]
  rw [h3] at h1
  nlinarith

/-! Mixed sign monoid lemma -/

theorem pos_zero_rel {ι : Type} [Fintype ι] (g : ι → ℤ) (hp : ∃ j, 0 < g j)
    (hn : ∃ j, g j < 0) : ∃ p : ι → ℕ, (∀ j, 1 ≤ p j) ∧ ∑ j, (p j : ℤ) * g j = 0 := by
  obtain ⟨jp, hjp⟩ := hp
  obtain ⟨jn, hjn⟩ := hn
  have hSp : g jp ≤ ∑ j, max (g j) 0 :=
    le_trans (le_max_left _ _)
      (Finset.single_le_sum (f := fun j => max (g j) 0) (fun j _ => le_max_right _ _)
        (Finset.mem_univ jp))
  have hSn : - g jn ≤ ∑ j, max (- g j) 0 :=
    le_trans (le_max_left _ _)
      (Finset.single_le_sum (f := fun j => max (- g j) 0) (fun j _ => le_max_right _ _)
        (Finset.mem_univ jn))
  refine ⟨fun j => if 0 ≤ g j then (∑ j, max (- g j) 0).toNat else (∑ j, max (g j) 0).toNat,
    fun j => ?_, ?_⟩
  · dsimp only
    split_ifs <;> omega
  · have h1 : ∀ j, (((if 0 ≤ g j then (∑ j, max (- g j) 0).toNat
        else (∑ j, max (g j) 0).toNat : ℕ)) : ℤ) * g j
        = (∑ j, max (- g j) 0) * max (g j) 0 - (∑ j, max (g j) 0) * max (- g j) 0 := by
      intro j
      by_cases hj : 0 ≤ g j
      · rw [if_pos hj, max_eq_left hj, max_eq_right (by omega), Int.toNat_of_nonneg (by omega)]
        ring
      · rw [if_neg hj, max_eq_right (by omega), max_eq_left (by omega),
          Int.toNat_of_nonneg (by omega)]
        ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring

theorem bezout_fun {ι : Type} [Fintype ι] (g : ι → ℤ) (T : ℤ)
    (h : ∀ d : ℤ, (∀ j, d ∣ g j) → d ∣ T) : ∃ z : ι → ℤ, ∑ j, z j * g j = T := by
  have hmem : T ∈ Ideal.span (Set.range g) := by
    obtain ⟨x, hx⟩ := (inferInstance : (Ideal.span (Set.range g)).IsPrincipal).principal
    have hx' : Ideal.span (Set.range g) = Ideal.span {x} := hx
    rw [hx', Ideal.mem_span_singleton]
    apply h
    intro j
    have hj : g j ∈ Ideal.span (Set.range g) := Ideal.subset_span ⟨j, rfl⟩
    rw [hx'] at hj
    exact Ideal.mem_span_singleton.mp hj
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  exact ⟨c, by simpa using hc⟩

theorem mixed_sign {ι : Type} [Fintype ι] (g : ι → ℤ) (T : ℤ)
    (h : ∀ d : ℤ, (∀ j, d ∣ g j) → d ∣ T) (hp : ∃ j, 0 < g j) (hn : ∃ j, g j < 0) :
    ∃ c : ι → ℕ, ∑ j, (c j : ℤ) * g j = T := by
  obtain ⟨z, hz⟩ := bezout_fun g T h
  obtain ⟨p, hp1, hp2⟩ := pos_zero_rel g hp hn
  have hC : ∀ j, (z j).natAbs ≤ ∑ j, (z j).natAbs := fun j =>
    Finset.single_le_sum (f := fun j => (z j).natAbs) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have hnn : ∀ j, 0 ≤ z j + ((∑ j, (z j).natAbs : ℕ) : ℤ) * (p j : ℤ) := by
    intro j
    have h1 := hC j
    have h2 := hp1 j
    have h3 : ((∑ j, (z j).natAbs : ℕ) : ℤ) * 1 ≤ ((∑ j, (z j).natAbs : ℕ) : ℤ) * (p j : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (Int.natCast_nonneg _)
    omega
  refine ⟨fun j => (z j + ((∑ j, (z j).natAbs : ℕ) : ℤ) * (p j : ℤ)).toNat, ?_⟩
  have h1 : ∀ j, ((z j + ((∑ j, (z j).natAbs : ℕ) : ℤ) * (p j : ℤ)).toNat : ℤ) * g j
      = z j * g j + ((∑ j, (z j).natAbs : ℕ) : ℤ) * ((p j : ℤ) * g j) := by
    intro j
    rw [Int.toNat_of_nonneg (hnn j)]
    ring
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, ← Finset.mul_sum, hp2, hz]
  ring

def Sat {n : ℕ} (c0 g0 : ℤ) (d e L0 : Fin n → ℤ) (G : Fin n → Fin n → ℤ)
    (a r l : Fin n → ℤ) (s : ℤ) : Prop :=
  0 ≤ s ∧ (∀ i, 0 ≤ a i ∧ 0 ≤ r i ∧ r i ≤ a i * l i) ∧
    ev c0 e l = g0 * s + ∑ i, (a i * ev (L0 i) (G i) l - d i * r i)

theorem neg_zero (a r l : ℤ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hra : r ≤ a * l) (hl : l < 0) :
    a = 0 ∧ r = 0 := by
  have h1 : a * l ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hl.le
  have h2 : a = 0 := by
    by_contra h
    have h3 : 1 ≤ a := by omega
    nlinarith
  exact ⟨h2, by omega⟩

def shortH {n : ℕ} (g0 : ℤ) (d L0 : Fin n → ℤ) (G : Fin n → Fin n → ℤ) (l : Fin n → ℤ) :
    (Unit ⊕ Fin n) → (Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n) → ℤ
  | Sum.inl _, Sum.inl _ => g0
  | Sum.inl _, Sum.inr (Sum.inl i) => if l i < 0 then 0 else ev (L0 i) (G i) l
  | Sum.inl _, Sum.inr (Sum.inr (Sum.inl i)) => if l i < 0 then 0 else - d i
  | Sum.inl _, Sum.inr (Sum.inr (Sum.inr _)) => 0
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr i, Sum.inr (Sum.inl i') => if i' = i then (if l i < 0 then 0 else - l i) else 0
  | Sum.inr i, Sum.inr (Sum.inr (Sum.inl i')) => if i' = i then (if l i < 0 then 0 else 1) else 0
  | Sum.inr i, Sum.inr (Sum.inr (Sum.inr i')) => if i' = i then (if l i < 0 then 0 else 1) else 0

theorem shortH_main {n : ℕ} (g0 : ℤ) (d L0 : Fin n → ℤ) (G : Fin n → Fin n → ℤ) (l : Fin n → ℤ)
    (x : (Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n) → ℕ) :
    ∑ col, shortH g0 d L0 G l (Sum.inl ()) col * (x col : ℤ)
      = g0 * (x (Sum.inl ()) : ℤ) + ∑ i, ((if l i < 0 then 0 else ev (L0 i) (G i) l)
          * (x (Sum.inr (Sum.inl i)) : ℤ)
        + (if l i < 0 then 0 else - d i) * (x (Sum.inr (Sum.inr (Sum.inl i))) : ℤ)) := by
  simp [Fintype.sum_sum_type, shortH, Finset.sum_add_distrib]

theorem shortH_row {n : ℕ} (g0 : ℤ) (d L0 : Fin n → ℤ) (G : Fin n → Fin n → ℤ) (l : Fin n → ℤ)
    (x : (Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n) → ℕ) (i : Fin n) :
    ∑ col, shortH g0 d L0 G l (Sum.inr i) col * (x col : ℤ)
      = (if l i < 0 then 0 else - l i) * (x (Sum.inr (Sum.inl i)) : ℤ)
        + (if l i < 0 then 0 else 1) * (x (Sum.inr (Sum.inr (Sum.inl i))) : ℤ)
        + (if l i < 0 then 0 else 1) * (x (Sum.inr (Sum.inr (Sum.inr i))) : ℤ) := by
  simp [Fintype.sum_sum_type, shortH, ite_mul, Finset.sum_ite_eq', add_assoc]

def shortBound (n M L : ℕ) : ℕ := coneResBound (1 + (n + (n + n))) (M + n * (M * L) + L)

theorem bounded_ars (hlin : HLin) {n M L : ℕ} (hM : 1 ≤ M) (c0 g0 : ℤ) (d e L0 : Fin n → ℤ)
    (G : Fin n → Fin n → ℤ) (hc0 : c0.natAbs ≤ M) (hg0 : g0.natAbs ≤ M)
    (hd : ∀ i, (d i).natAbs ≤ M) (he : ∀ i, (e i).natAbs ≤ M) (hL0 : ∀ i, (L0 i).natAbs ≤ M)
    (hG : ∀ i j, (G i j).natAbs ≤ M) (a r l : Fin n → ℤ) (s : ℤ)
    (hsat : Sat c0 g0 d e L0 G a r l s) (hl : ∀ i, (l i).natAbs ≤ L) :
    ∃ (a' r' : Fin n → ℤ) (s' : ℤ), Sat c0 g0 d e L0 G a' r' l s' ∧
      (∀ i, (a' i).natAbs ≤ shortBound n M L ∧ (r' i).natAbs ≤ shortBound n M L) ∧
      s'.natAbs ≤ shortBound n M L := by
  obtain ⟨hs, hpos, heq⟩ := hsat
  have hLv : ∀ i, (ev (L0 i) (G i) l).natAbs ≤ M + n * (M * L) := by
    intro i
    have := ev_bound (L0 i) (G i) l M M L (hL0 i) (hG i) hl
    rwa [Fintype.card_fin] at this
  have hBv : (ev c0 e l).natAbs ≤ M + n * (M * L) := by
    have := ev_bound c0 e l M M L hc0 he hl
    rwa [Fintype.card_fin] at this
  have hMb : 1 ≤ M + n * (M * L) + L := by omega
  obtain ⟨x0, hx0, hbd⟩ := lin_gen hlin hMb (D := 1 + (n + (n + n))) (by simp)
    (shortH g0 d L0 G l) (Sum.elim (fun _ => ev c0 e l) (fun _ => 0))
    (by
      rintro (_ | i) (_ | i' | i' | i') <;> simp only [shortH]
      · omega
      · split_ifs
        · simp
        · have := hLv i'
          omega
      · split_ifs
        · simp
        · have := hd i'
          rw [Int.natAbs_neg]
          omega
      · simp
      · simp
      · have := hl i
        split_ifs <;> simp
        omega
      · split_ifs <;> simp
        omega
      · split_ifs <;> simp
        omega)
    (by
      rintro (_ | i)
      · simp only [Sum.elim_inl]
        omega
      · simp)
    (Sum.elim (fun _ => s.toNat) (Sum.elim (fun i => (a i).toNat)
      (Sum.elim (fun i => (r i).toNat) (fun i => (a i * l i - r i).toNat))))
    (by
      rintro (_ | i)
      · rw [shortH_main]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [heq, Int.toNat_of_nonneg hs]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        obtain ⟨h1, h2, h3⟩ := hpos i
        by_cases hneg : l i < 0
        · obtain ⟨h4, h5⟩ := neg_zero _ _ _ h1 h2 h3 hneg
          simp [hneg, h4, h5]
        · rw [if_neg hneg, if_neg hneg, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
          ring
      · rw [shortH_row]
        simp only [Sum.elim_inl, Sum.elim_inr]
        obtain ⟨h1, h2, h3⟩ := hpos i
        by_cases hneg : l i < 0
        · simp [hneg]
        · rw [if_neg hneg, if_neg hneg, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2,
            Int.toNat_of_nonneg (by omega)]
          ring)
  have hmain := hx0 (Sum.inl ())
  rw [shortH_main] at hmain
  simp only [Sum.elim_inl] at hmain
  refine ⟨fun i => if l i < 0 then 0 else (x0 (Sum.inr (Sum.inl i)) : ℤ),
    fun i => if l i < 0 then 0 else (x0 (Sum.inr (Sum.inr (Sum.inl i))) : ℤ),
    (x0 (Sum.inl ()) : ℤ), ⟨Int.natCast_nonneg _, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    dsimp only
    by_cases hneg : l i < 0
    · simp [hneg]
    · rw [if_neg hneg, if_neg hneg]
      have hrow := hx0 (Sum.inr i)
      rw [shortH_row, if_neg hneg, if_neg hneg] at hrow
      simp only [Sum.elim_inr] at hrow
      refine ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, ?_⟩
      have := Int.natCast_nonneg (x0 (Sum.inr (Sum.inr (Sum.inr i))))
      linarith
  · rw [← hmain]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hneg : l i < 0
    · simp [hneg]
    · simp only [if_neg hneg]
      ring
  · intro i
    dsimp only
    have h1 := hbd (Sum.inr (Sum.inl i))
    have h2 := hbd (Sum.inr (Sum.inr (Sum.inl i)))
    unfold shortBound
    split_ifs <;> simp
    omega
  · have h1 := hbd (Sum.inl ())
    unfold shortBound
    simpa using h1

theorem ev_sub_single {n : ℕ} (c : ℤ) (v : Fin n → ℤ) (i : Fin n) (x : ℤ) (l : Fin n → ℤ) :
    ev c (fun j => v j - (if j = i then x else 0)) l = ev c v l - x * l i := by
  unfold ev
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

theorem ev_zero_vec {κ : Type} [Fintype κ] (c : ℤ) (l : κ → ℤ) : ev c (fun _ => 0) l = c := by
  simp [ev]

def fam0 {n : ℕ} (g0 : ℤ) (d L0 : Fin n → ℤ) (lS : Fin n → ℤ) :
    (Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n) → ℤ
  | Sum.inl _ => g0
  | Sum.inr (Sum.inl i) => if lS i < 0 then 0 else L0 i
  | Sum.inr (Sum.inr (Sum.inl i)) => if 0 < lS i then L0 i - d i else 0
  | Sum.inr (Sum.inr (Sum.inr i)) => if lS i < 0 then 0 else L0 i

def famL {n : ℕ} (d : Fin n → ℤ) (G : Fin n → Fin n → ℤ) (lS : Fin n → ℤ) :
    (Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n) → Fin n → ℤ
  | Sum.inl _ => fun _ => 0
  | Sum.inr (Sum.inl i) => fun j => if lS i < 0 then 0 else G i j
  | Sum.inr (Sum.inr (Sum.inl i)) => fun j => if 0 < lS i then G i j else 0
  | Sum.inr (Sum.inr (Sum.inr i)) =>
      fun j => if lS i < 0 then 0 else G i j - (if j = i then d i else 0)

def emb {n : ℕ} : (Unit ⊕ Fin n ⊕ Fin n) → (Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n)
  | Sum.inl u => Sum.inl u
  | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl i)
  | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr (Sum.inr i))

theorem fam_val_s {n : ℕ} (g0 : ℤ) (d L0 : Fin n → ℤ) (G : Fin n → Fin n → ℤ)
    (lS l : Fin n → ℤ) :
    ev (fam0 g0 d L0 lS (Sum.inl ())) (famL d G lS (Sum.inl ())) l = g0 := by
  simp [fam0, famL, ev]

theorem fam_val_a {n : ℕ} (g0 : ℤ) (d L0 : Fin n → ℤ) (G : Fin n → Fin n → ℤ)
    (lS l : Fin n → ℤ) (i : Fin n) :
    ev (fam0 g0 d L0 lS (Sum.inr (Sum.inl i))) (famL d G lS (Sum.inr (Sum.inl i))) l
      = if lS i < 0 then 0 else ev (L0 i) (G i) l := by
  by_cases h : lS i < 0 <;> simp [fam0, famL, ev, h]

theorem fam_val_b {n : ℕ} (g0 : ℤ) (d L0 : Fin n → ℤ) (G : Fin n → Fin n → ℤ)
    (lS l : Fin n → ℤ) (i : Fin n) :
    ev (fam0 g0 d L0 lS (Sum.inr (Sum.inr (Sum.inl i))))
        (famL d G lS (Sum.inr (Sum.inr (Sum.inl i)))) l
      = if 0 < lS i then ev (L0 i) (G i) l - d i else 0 := by
  by_cases h : 0 < lS i
  · simp only [fam0, famL, ev, if_pos h]
    ring
  · simp [fam0, famL, ev, h]

theorem fam_val_c {n : ℕ} (g0 : ℤ) (d L0 : Fin n → ℤ) (G : Fin n → Fin n → ℤ)
    (lS l : Fin n → ℤ) (i : Fin n) :
    ev (fam0 g0 d L0 lS (Sum.inr (Sum.inr (Sum.inr i))))
        (famL d G lS (Sum.inr (Sum.inr (Sum.inr i)))) l
      = if lS i < 0 then 0 else ev (L0 i) (G i) l - d i * l i := by
  by_cases h : lS i < 0
  · simp [fam0, famL, ev, h]
  · simp only [fam0, famL, if_neg h]
    exact ev_sub_single (L0 i) (G i) i (d i) l

theorem fam0_bound {n M : ℕ} (g0 : ℤ) (d L0 : Fin n → ℤ) (lS : Fin n → ℤ)
    (hg0 : g0.natAbs ≤ M) (hd : ∀ i, (d i).natAbs ≤ M) (hL0 : ∀ i, (L0 i).natAbs ≤ M)
    (f : Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n) : (fam0 g0 d L0 lS f).natAbs ≤ 2 * M := by
  rcases f with _ | i | i | i <;> simp only [fam0]
  · omega
  · have := hL0 i
    split_ifs <;> omega
  · have := hL0 i
    have := hd i
    split_ifs <;> omega
  · have := hL0 i
    split_ifs <;> omega

theorem famL_bound {n M : ℕ} (d : Fin n → ℤ) (G : Fin n → Fin n → ℤ) (lS : Fin n → ℤ)
    (hd : ∀ i, (d i).natAbs ≤ M) (hG : ∀ i j, (G i j).natAbs ≤ M)
    (f : Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n) (j : Fin n) : (famL d G lS f j).natAbs ≤ 2 * M := by
  rcases f with _ | i | i | i <;> simp only [famL]
  · simp
  · have := hG i j
    split_ifs <;> omega
  · have := hG i j
    split_ifs <;> omega
  · have := hG i j
    have := hd i
    split_ifs <;> omega

theorem fam0_emb_bound {n M : ℕ} (g0 : ℤ) (d L0 : Fin n → ℤ) (lS : Fin n → ℤ)
    (hg0 : g0.natAbs ≤ M) (hL0 : ∀ i, (L0 i).natAbs ≤ M)
    (f : Unit ⊕ Fin n ⊕ Fin n) : (fam0 g0 d L0 lS (emb f)).natAbs ≤ M := by
  rcases f with _ | i | i <;> simp only [fam0, emb]
  · omega
  · have := hL0 i
    split_ifs <;> omega
  · have := hL0 i
    split_ifs <;> omega

def q1 {n : ℕ} (lS : Fin n → ℤ) (vp vm : Fin n → ℤ) : (Fin n ⊕ Unit ⊕ Unit) → Fin n → ℤ
  | Sum.inl i => fun j => if j = i then (if lS i < 0 then 1 else -1) else 0
  | Sum.inr (Sum.inl _) => fun j => - vp j
  | Sum.inr (Sum.inr _) => fun j => vm j

def b1 {n : ℕ} (lS : Fin n → ℤ) (cp cm : ℤ) : (Fin n ⊕ Unit ⊕ Unit) → ℤ
  | Sum.inl i => if lS i < 0 then -1 else if 0 < lS i then -1 else 0
  | Sum.inr (Sum.inl _) => cp - 1
  | Sum.inr (Sum.inr _) => -1 - cm

theorem q1_sign {n : ℕ} (lS vp vm l : Fin n → ℤ) (i : Fin n) :
    ∑ j, q1 lS vp vm (Sum.inl i) j * l j = (if lS i < 0 then 1 else -1) * l i := by
  simp [q1, ite_mul]

theorem q1_pos {n : ℕ} (lS vp vm l : Fin n → ℤ) (cp : ℤ) :
    ∑ j, q1 lS vp vm (Sum.inr (Sum.inl ())) j * l j = cp - ev cp vp l := by
  simp [q1, ev, Finset.sum_neg_distrib]

theorem q1_neg {n : ℕ} (lS vp vm l : Fin n → ℤ) (cm : ℤ) :
    ∑ j, q1 lS vp vm (Sum.inr (Sum.inr ())) j * l j = ev cm vm l - cm := by
  simp [q1, ev]

def case1R (n M : ℕ) : ℕ := polyConeBound n (n + (1 + 1)) (2 * M)

def case1Bound (n M : ℕ) : ℕ :=
  case1R n M + (2 * n + (n + (1 + 1))) *
    (affineGcdBound (2 * n + (n + (1 + 1))) (1 + (n + (n + n)))
      (2 * M + n * (2 * M * case1R n M)) * case1R n M)

theorem case_mixed (hpoly : HPoly) (hgcd : HGcd) {n M : ℕ} (hM : 1 ≤ M) (c0 g0 : ℤ)
    (d e L0 : Fin n → ℤ)
    (G : Fin n → Fin n → ℤ) (hc0 : c0.natAbs ≤ M) (hg0 : g0.natAbs ≤ M)
    (hd : ∀ i, (d i).natAbs ≤ M) (he : ∀ i, (e i).natAbs ≤ M) (hL0 : ∀ i, (L0 i).natAbs ≤ M)
    (hG : ∀ i j, (G i j).natAbs ≤ M) (a r lS : Fin n → ℤ) (s : ℤ)
    (hsat : Sat c0 g0 d e L0 G a r lS s)
    (hp : ∃ f : Unit ⊕ Fin n ⊕ Fin n, 0 < ev (fam0 g0 d L0 lS (emb f)) (famL d G lS (emb f)) lS)
    (hn : ∃ f : Unit ⊕ Fin n ⊕ Fin n, ev (fam0 g0 d L0 lS (emb f)) (famL d G lS (emb f)) lS < 0) :
    ∃ (a' r' l' : Fin n → ℤ) (s' : ℤ), Sat c0 g0 d e L0 G a' r' l' s' ∧
      ∀ i, (l' i).natAbs ≤ case1Bound n M := by
  obtain ⟨hs, hpos, heq⟩ := hsat
  obtain ⟨fp, hfp⟩ := hp
  obtain ⟨fm, hfm⟩ := hn
  have hf0 := fam0_bound (M := M) g0 d L0 lS hg0 hd hL0
  have hfL := famL_bound (M := M) d G lS hd hG
  obtain ⟨b0, u, tS, hlS, hP, hb0, hu⟩ := poly_gen hpoly (M := 2 * M) (nn := n)
    (pp := n + (1 + 1)) (by omega) (by simp) (by simp)
    (q1 lS (famL d G lS (emb fp)) (famL d G lS (emb fm)))
    (b1 lS (fam0 g0 d L0 lS (emb fp)) (fam0 g0 d L0 lS (emb fm)))
    (by
      rintro (i | _ | _) j <;> simp only [q1]
      · split_ifs <;> simp <;> omega
      · rw [Int.natAbs_neg]
        exact hfL _ _
      · exact hfL _ _)
    (by
      rintro (i | _ | _) <;> simp only [b1]
      · split_ifs <;> simp <;> omega
      · have := fam0_emb_bound (M := M) g0 d L0 lS hg0 hL0 fp
        omega
      · have := fam0_emb_bound (M := M) g0 d L0 lS hg0 hL0 fm
        omega)
    lS
    (by
      rintro (i | _ | _)
      · rw [q1_sign]
        simp only [b1]
        split_ifs <;> omega
      · rw [q1_pos lS _ _ lS (fam0 g0 d L0 lS (emb fp))]
        simp only [b1]
        omega
      · rw [q1_neg lS _ _ lS (fam0 g0 d L0 lS (emb fm))]
        simp only [b1]
        omega)
  have hlS' : lS = pt b0 u tS := funext hlS
  have hP' : ∀ (t : Fin (2 * n + (n + (1 + 1))) → ℕ) (row : Fin n ⊕ Unit ⊕ Unit),
      ∑ j, q1 lS (famL d G lS (emb fp)) (famL d G lS (emb fm)) row j * pt b0 u t j
        ≤ b1 lS (fam0 g0 d L0 lS (emb fp)) (fam0 g0 d L0 lS (emb fm)) row := hP
  have hR : ∀ j, (b0 j).natAbs ≤ case1R n M := hb0
  have hRu : ∀ k j, (u k j).natAbs ≤ case1R n M := hu
  obtain ⟨t, htb, htdiv⟩ := gcd_gen hgcd (M := 2 * M + n * (2 * M * case1R n M))
    (mm := 1 + (n + (n + n))) (by omega) (by simp)
    (fun f => ev (fam0 g0 d L0 lS f) (famL d G lS f) b0)
    (fun f k => ∑ j, famL d G lS f j * u k j)
    (ev c0 e b0) (fun k => ∑ j, e j * u k j)
    (fun f => by
      have := ev_bound (fam0 g0 d L0 lS f) (famL d G lS f) b0 (2 * M) (2 * M) (case1R n M)
        (hf0 f) (hfL f) hR
      rwa [Fintype.card_fin] at this)
    (fun f k => by
      have := natAbs_dot_le (famL d G lS f) (u k) (2 * M) (case1R n M) (hfL f) (hRu k)
      rw [Fintype.card_fin] at this
      omega)
    (by
      have := ev_bound c0 e b0 M M (case1R n M) hc0 he hR
      rw [Fintype.card_fin] at this
      have h2 : n * (M * case1R n M) ≤ n * (2 * M * case1R n M) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      omega)
    (fun k => by
      have := natAbs_dot_le e (u k) M (case1R n M) he (hRu k)
      rw [Fintype.card_fin] at this
      have h2 : n * (M * case1R n M) ≤ n * (2 * M * case1R n M) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      omega)
    tS
    (by
      intro dd hdd
      simp only [← ev_pt, ← hlS'] at hdd ⊢
      rw [heq]
      refine dvd_add (Dvd.dvd.mul_right ?_ _) (Finset.dvd_sum fun i _ => ?_)
      · have := hdd (Sum.inl ())
        rwa [fam_val_s] at this
      · obtain ⟨h1, h2, h3⟩ := hpos i
        have hA := hdd (Sum.inr (Sum.inl i))
        have hB := hdd (Sum.inr (Sum.inr (Sum.inl i)))
        rw [fam_val_a] at hA
        rw [fam_val_b] at hB
        by_cases hneg : lS i < 0
        · obtain ⟨h4, h5⟩ := neg_zero _ _ _ h1 h2 h3 hneg
          simp [h4, h5]
        · rw [if_neg hneg] at hA
          by_cases hz : 0 < lS i
          · rw [if_pos hz] at hB
            have hdi : dd ∣ d i := by
              have := dvd_sub hA hB
              simpa using this
            exact dvd_sub (Dvd.dvd.mul_left hA _) (Dvd.dvd.mul_right hdi _)
          · have hl0 : lS i = 0 := by omega
            have hr0 : r i = 0 := by
              rw [hl0, mul_zero] at h3
              omega
            rw [hr0, mul_zero, sub_zero]
            exact Dvd.dvd.mul_left hA _)
  simp only [← ev_pt] at htdiv
  have hrowS := fun i => hP' t (Sum.inl i)
  have hrowP := hP' t (Sum.inr (Sum.inl ()))
  have hrowN := hP' t (Sum.inr (Sum.inr ()))
  rw [q1_pos lS _ _ _ (fam0 g0 d L0 lS (emb fp))] at hrowP
  rw [q1_neg lS _ _ _ (fam0 g0 d L0 lS (emb fm))] at hrowN
  simp only [b1] at hrowP hrowN
  obtain ⟨m, hm⟩ := mixed_sign
    (fun f => ev (fam0 g0 d L0 lS f) (famL d G lS f) (pt b0 u t)) (ev c0 e (pt b0 u t))
    htdiv ⟨emb fp, by omega⟩ ⟨emb fm, by omega⟩
  simp only [Fintype.sum_sum_type, fam_val_s, fam_val_a, fam_val_b, fam_val_c,
    Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hm
  have hsign : ∀ i, (¬ lS i < 0 → 0 ≤ pt b0 u t i) ∧ (0 < lS i → 1 ≤ pt b0 u t i) := by
    intro i
    have h := hrowS i
    rw [q1_sign] at h
    simp only [b1] at h
    constructor
    · intro hneg
      rw [if_neg hneg, if_neg hneg] at h
      split_ifs at h <;> omega
    · intro hz
      rw [if_neg (by omega), if_neg (by omega), if_pos hz] at h
      omega
  refine ⟨fun i => if lS i < 0 then 0 else
      (m (Sum.inr (Sum.inl i)) : ℤ) + (if 0 < lS i then (m (Sum.inr (Sum.inr (Sum.inl i))) : ℤ)
        else 0) + (m (Sum.inr (Sum.inr (Sum.inr i))) : ℤ),
    fun i => if lS i < 0 then 0 else
      (if 0 < lS i then (m (Sum.inr (Sum.inr (Sum.inl i))) : ℤ) else 0)
        + (m (Sum.inr (Sum.inr (Sum.inr i))) : ℤ) * pt b0 u t i,
    pt b0 u t, (m (Sum.inl ()) : ℤ), ⟨Int.natCast_nonneg _, ?_, ?_⟩, ?_⟩
  · intro i
    dsimp only
    have hA := Int.natCast_nonneg (m (Sum.inr (Sum.inl i)))
    have hB := Int.natCast_nonneg (m (Sum.inr (Sum.inr (Sum.inl i))))
    have hC := Int.natCast_nonneg (m (Sum.inr (Sum.inr (Sum.inr i))))
    obtain ⟨hs1, hs2⟩ := hsign i
    by_cases hneg : lS i < 0
    · simp [hneg]
    · have hl0 := hs1 hneg
      rw [if_neg hneg, if_neg hneg]
      by_cases hz : 0 < lS i
      · have hl1 := hs2 hz
        rw [if_pos hz]
        refine ⟨by positivity, by positivity, ?_⟩
        nlinarith [mul_nonneg hA hl0, mul_le_mul_of_nonneg_left hl1 hB]
      · rw [if_neg hz]
        refine ⟨by positivity, by positivity, ?_⟩
        nlinarith [mul_nonneg hA hl0]
  · rw [← hm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hneg : lS i < 0
    · have hz : ¬ 0 < lS i := by omega
      simp [hneg, hz]
    · by_cases hz : 0 < lS i
      · simp only [if_neg hneg, if_pos hz]
        ring
      · simp only [if_neg hneg, if_neg hz]
        ring
  · intro i
    exact pt_bound b0 u t (case1R n M) _ hR hRu htb i

structure CoreData {n r : ℕ} (M2 : ℕ) (g0 : ℤ) (c A0 T0 : Fin n → ℤ)
    (AL TL : Fin n → Fin r → ℤ) (B0 : ℤ) (BL : Fin r → ℤ) : Prop where
  hg0 : 0 ≤ g0 ∧ g0 ≤ M2
  hc : ∀ i, 0 ≤ c i ∧ c i ≤ M2
  hA0 : ∀ i, 0 ≤ A0 i ∧ A0 i ≤ M2
  hT0 : ∀ i, 0 ≤ T0 i ∧ T0 i ≤ M2
  hAL : ∀ i k, 0 ≤ AL i k ∧ AL i k ≤ M2
  hTL : ∀ i k, 0 ≤ TL i k ∧ TL i k ≤ M2
  hB0 : 0 ≤ B0 ∧ B0 ≤ M2
  hBL : ∀ k, 0 ≤ BL k ∧ BL k ≤ M2

def Core {n r : ℕ} (g0 : ℤ) (c A0 T0 : Fin n → ℤ) (AL TL : Fin n → Fin r → ℤ) (B0 : ℤ)
    (BL : Fin r → ℤ) (t : Fin r → ℕ) (a R : Fin n → ℕ) (s : ℕ) : Prop :=
  (∀ i, (R i : ℤ) ≤ (a i : ℤ) * (T0 i + ∑ k, TL i k * (t k : ℤ))) ∧
  B0 + ∑ k, BL k * (t k : ℤ)
    = g0 * (s : ℤ) + ∑ i, ((a i : ℤ) * (A0 i + ∑ k, AL i k * (t k : ℤ)) + c i * (R i : ℤ))

theorem core_eq_iff {n r : ℕ} (g0 : ℤ) (c A0 : Fin n → ℤ) (AL : Fin n → Fin r → ℤ) (B0 : ℤ)
    (BL : Fin r → ℤ) (t : Fin r → ℤ) (a R : Fin n → ℤ) (s : ℤ) :
    (B0 + ∑ k, BL k * t k = g0 * s + ∑ i, (a i * (A0 i + ∑ k, AL i k * t k) + c i * R i)) ↔
    B0 - ∑ i, a i * A0 i - g0 * s - ∑ i, c i * R i
      = ∑ k, (∑ i, a i * AL i k - BL k) * t k := by
  have h : ∑ i, a i * ∑ k, AL i k * t k = ∑ k, (∑ i, a i * AL i k) * t k := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_add, Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib, h]
  constructor <;> intro h' <;> linarith

def linH {n r : ℕ} (g0 : ℤ) (c A0 T0 : Fin n → ℤ) (AL TL : Fin n → Fin r → ℤ)
    (BL : Fin r → ℤ) (tS : Fin r → ℕ) (aS ab : Fin n → ℕ) :
    (Unit ⊕ Fin n ⊕ Fin n ⊕ Fin r) → (Fin r ⊕ Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n) → ℤ
  | Sum.inl _, Sum.inl k => BL k - ∑ i, (ab i : ℤ) * AL i k
  | Sum.inl _, Sum.inr (Sum.inl _) => - g0
  | Sum.inl _, Sum.inr (Sum.inr (Sum.inl i)) => - A0 i
  | Sum.inl _, Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => - c i
  | Sum.inl _, Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0
  | Sum.inr (Sum.inl i), Sum.inl k => - ((ab i : ℤ) * TL i k)
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl i')) => if i' = i then - T0 i else 0
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inr (Sum.inl i'))) => if i' = i then 1 else 0
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inr (Sum.inr i'))) => if i' = i then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl _ => 0
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl i')) =>
      if i' = i then (if aS i = ab i then 1 else 0) else 0
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0
  | Sum.inr (Sum.inr (Sum.inr k)), Sum.inl k' =>
      if k' = k then (if 0 < tS k then 0 else 1) else 0
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0

theorem linH_main {n r : ℕ} (g0 : ℤ) (c A0 T0 : Fin n → ℤ) (AL TL : Fin n → Fin r → ℤ)
    (BL : Fin r → ℤ) (tS : Fin r → ℕ) (aS ab : Fin n → ℕ)
    (x : (Fin r ⊕ Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n) → ℕ) :
    ∑ col, linH g0 c A0 T0 AL TL BL tS aS ab (Sum.inl ()) col * (x col : ℤ)
      = ∑ k, (BL k - ∑ i, (ab i : ℤ) * AL i k) * (x (Sum.inl k) : ℤ)
        - g0 * (x (Sum.inr (Sum.inl ())) : ℤ)
        - ∑ i, A0 i * (x (Sum.inr (Sum.inr (Sum.inl i))) : ℤ)
        - ∑ i, c i * (x (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) : ℤ) := by
  simp only [Fintype.sum_sum_type, linH, Finset.univ_unique, Finset.sum_singleton,
    PUnit.default_eq_unit, neg_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_const_zero]
  ring

theorem linH_cap {n r : ℕ} (g0 : ℤ) (c A0 T0 : Fin n → ℤ) (AL TL : Fin n → Fin r → ℤ)
    (BL : Fin r → ℤ) (tS : Fin r → ℕ) (aS ab : Fin n → ℕ)
    (x : (Fin r ⊕ Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n) → ℕ) (i : Fin n) :
    ∑ col, linH g0 c A0 T0 AL TL BL tS aS ab (Sum.inr (Sum.inl i)) col * (x col : ℤ)
      = (x (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) : ℤ)
        + (x (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) : ℤ)
        - T0 i * (x (Sum.inr (Sum.inr (Sum.inl i))) : ℤ)
        - ∑ k, (ab i : ℤ) * TL i k * (x (Sum.inl k) : ℤ) := by
  simp only [Fintype.sum_sum_type, linH, Finset.univ_unique, Finset.sum_singleton,
    neg_mul, zero_mul, Finset.sum_neg_distrib, ite_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem linH_frz {n r : ℕ} (g0 : ℤ) (c A0 T0 : Fin n → ℤ) (AL TL : Fin n → Fin r → ℤ)
    (BL : Fin r → ℤ) (tS : Fin r → ℕ) (aS ab : Fin n → ℕ)
    (x : (Fin r ⊕ Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n) → ℕ) (i : Fin n) :
    ∑ col, linH g0 c A0 T0 AL TL BL tS aS ab (Sum.inr (Sum.inr (Sum.inl i))) col * (x col : ℤ)
      = (if aS i = ab i then 1 else 0) * (x (Sum.inr (Sum.inr (Sum.inl i))) : ℤ) := by
  simp only [Fintype.sum_sum_type, linH, Finset.univ_unique, zero_mul, ite_mul,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem linH_ina {n r : ℕ} (g0 : ℤ) (c A0 T0 : Fin n → ℤ) (AL TL : Fin n → Fin r → ℤ)
    (BL : Fin r → ℤ) (tS : Fin r → ℕ) (aS ab : Fin n → ℕ)
    (x : (Fin r ⊕ Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n) → ℕ) (k : Fin r) :
    ∑ col, linH g0 c A0 T0 AL TL BL tS aS ab (Sum.inr (Sum.inr (Sum.inr k))) col * (x col : ℤ)
      = (if 0 < tS k then 0 else 1) * (x (Sum.inl k) : ℤ) := by
  simp only [Fintype.sum_sum_type, linH, Finset.univ_unique, zero_mul, ite_mul,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

def linBound (n r M2 Abd : ℕ) : ℕ :=
  coneResBound (r + (1 + (n + (n + n)))) (M2 + (n + 1) * (Abd * M2) + Abd)

theorem core_lin (hlin : HLin) {n r M2 Abd : ℕ} (hM2 : 1 ≤ M2) (g0 : ℤ) (c A0 T0 : Fin n → ℤ)
    (AL TL : Fin n → Fin r → ℤ) (B0 : ℤ) (BL : Fin r → ℤ)
    (hD : CoreData M2 g0 c A0 T0 AL TL B0 BL)
    (tS : Fin r → ℕ) (aS RS : Fin n → ℕ) (sS : ℕ)
    (hcore : Core g0 c A0 T0 AL TL B0 BL tS aS RS sS)
    (ab : Fin n → ℕ) (hab : ∀ i, ab i ≤ Abd)
    (hfr : ∀ i, aS i = ab i ∨ (ab i = 0 ∧ ∀ k, 0 < tS k → AL i k = 0 ∧ c i * TL i k = 0)) :
    ∃ (t : Fin r → ℕ) (a R : Fin n → ℕ) (s : ℕ), Core g0 c A0 T0 AL TL B0 BL t a R s ∧
      ∀ k, t k ≤ linBound n r M2 Abd := by
  obtain ⟨hcap, heq⟩ := hcore
  rw [core_eq_iff] at heq
  have hMc : 1 ≤ M2 + (n + 1) * (Abd * M2) + Abd := by omega
  have hAM : Abd * M2 ≤ (n + 1) * (Abd * M2) := Nat.le_mul_of_pos_left _ (by omega)
  -- preprocessed R
  have hRle : ∀ i, (((if c i = 0 then 0 else RS i : ℕ)) : ℤ) ≤ (RS i : ℤ) := by
    intro i
    split_ifs
    · exact_mod_cast Nat.zero_le _
    · exact le_refl _
  have hcR : ∀ i, c i * (((if c i = 0 then 0 else RS i : ℕ)) : ℤ) = c i * (RS i : ℤ) := by
    intro i
    by_cases h : c i = 0
    · simp [h]
    · rw [if_neg h]
  have hslack : ∀ i, (((if c i = 0 then 0 else RS i : ℕ)) : ℤ)
      ≤ (aS i : ℤ) * T0 i + ∑ k, (ab i : ℤ) * TL i k * (tS k : ℤ) := by
    intro i
    have hsum_nn : 0 ≤ ∑ k, (ab i : ℤ) * TL i k * (tS k : ℤ) :=
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (hD.hTL i k).1) (Int.natCast_nonneg _)
    have haT : 0 ≤ (aS i : ℤ) * T0 i := mul_nonneg (Int.natCast_nonneg _) (hD.hT0 i).1
    rcases hfr i with h | ⟨h0, hk⟩
    · have h1 := hcap i
      have h2 : (aS i : ℤ) * T0 i + ∑ k, (ab i : ℤ) * TL i k * (tS k : ℤ)
          = (aS i : ℤ) * (T0 i + ∑ k, TL i k * (tS k : ℤ)) := by
        rw [mul_add, Finset.mul_sum, h]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h2]
      exact le_trans (hRle i) h1
    · by_cases hc0 : c i = 0
      · rw [if_pos hc0]
        have : ((0 : ℕ) : ℤ) = 0 := rfl
        omega
      · rw [if_neg hc0]
        have h1 := hcap i
        have h2 : ∑ k, TL i k * (tS k : ℤ) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk0 : 0 < tS k
          · have := (hk k hk0).2
            rcases mul_eq_zero.mp this with h3 | h3
            · exact absurd h3 hc0
            · rw [h3, zero_mul]
          · have : tS k = 0 := by omega
            simp [this]
        rw [h2, add_zero] at h1
        omega
  have hkey1 : ∀ k, (∑ i, (ab i : ℤ) * AL i k) * (tS k : ℤ)
      = (∑ i, (aS i : ℤ) * AL i k) * (tS k : ℤ) := by
    intro k
    by_cases hk0 : 0 < tS k
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      rcases hfr i with h | ⟨h0, hk⟩
      · rw [h]
      · rw [(hk k hk0).1, mul_zero, mul_zero]
    · have : tS k = 0 := by omega
      simp [this]
  obtain ⟨x0, hx0, hbd⟩ := lin_gen hlin hMc (D := r + (1 + (n + (n + n)))) (by simp)
    (linH g0 c A0 T0 AL TL BL tS aS ab)
    (Sum.elim (fun _ => - B0) (Sum.elim (fun _ => 0)
      (Sum.elim (fun i => if aS i = ab i then (ab i : ℤ) else 0) (fun _ => 0))))
    (by
      have hg := hD.hg0
      rintro (_ | i | i | k) (k' | _ | i' | i' | i') <;> simp only [linH]
      · have h1 := natAbs_dot_le (fun i => (ab i : ℤ)) (fun i => AL i k') Abd M2
          (fun i => by simpa using hab i) (fun i => by have := hD.hAL i k'; omega)
        rw [Fintype.card_fin] at h1
        have h2 := hD.hBL k'
        have h3 : n * (Abd * M2) ≤ (n + 1) * (Abd * M2) := Nat.mul_le_mul_right _ (by omega)
        omega
      · omega
      · have := hD.hA0 i'
        omega
      · have := hD.hc i'
        omega
      · simp
      · have h1 : ((ab i : ℤ) * TL i k').natAbs ≤ Abd * M2 := by
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (by simpa using hab i) (by have := hD.hTL i k'; omega)
        rw [Int.natAbs_neg]
        omega
      · simp
      · have := hD.hT0 i
        split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
      · simp
      · simp
      · split_ifs <;> omega
      · simp
      · simp
      · split_ifs <;> omega
      · simp
      · simp
      · simp
      · simp)
    (by
      have hb := hD.hB0
      rintro (_ | i | i | k) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · omega
      · simp
      · have := hab i
        split_ifs <;> omega
      · simp)
    (Sum.elim tS (Sum.elim (fun _ => sS) (Sum.elim aS
      (Sum.elim (fun i => if c i = 0 then 0 else RS i)
        (fun i => ((aS i : ℤ) * T0 i + ∑ k, (ab i : ℤ) * TL i k * (tS k : ℤ)
          - (((if c i = 0 then 0 else RS i : ℕ)) : ℤ)).toNat)))))
    (by
      rintro (_ | i | i | k)
      · rw [linH_main]
        simp only [Sum.elim_inl, Sum.elim_inr]
        simp only [hcR, sub_mul, Finset.sum_sub_distrib, hkey1]
        simp only [sub_mul, Finset.sum_sub_distrib] at heq
        have e1 : ∑ i, A0 i * (aS i : ℤ) = ∑ i, (aS i : ℤ) * A0 i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        linarith
      · rw [linH_cap]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [Int.toNat_of_nonneg (by have := hslack i; omega)]
        ring
      · rw [linH_frz]
        simp only [Sum.elim_inl, Sum.elim_inr]
        split_ifs <;> simp_all
      · rw [linH_ina]
        simp only [Sum.elim_inl, Sum.elim_inr]
        split_ifs with h
        · simp
        · have : tS k = 0 := by omega
          simp [this])
  have hmain := hx0 (Sum.inl ())
  rw [linH_main] at hmain
  simp only [Sum.elim_inl] at hmain
  have hfrz : ∀ i, aS i = ab i → x0 (Sum.inr (Sum.inr (Sum.inl i))) = ab i := by
    intro i h
    have h1 := hx0 (Sum.inr (Sum.inr (Sum.inl i)))
    rw [linH_frz] at h1
    simp only [Sum.elim_inl, Sum.elim_inr, if_pos h, one_mul] at h1
    exact_mod_cast h1
  have hina : ∀ k, ¬ 0 < tS k → x0 (Sum.inl k) = 0 := by
    intro k h
    have h1 := hx0 (Sum.inr (Sum.inr (Sum.inr k)))
    rw [linH_ina] at h1
    simp only [Sum.elim_inr, if_neg h, one_mul] at h1
    exact_mod_cast h1
  have hable : ∀ i, (ab i : ℤ) ≤ (x0 (Sum.inr (Sum.inr (Sum.inl i))) : ℤ) := by
    intro i
    rcases hfr i with h | ⟨h0, -⟩
    · rw [hfrz i h]
    · rw [h0]
      exact_mod_cast Nat.zero_le _
  have hkey2 : ∀ k, (∑ i, (ab i : ℤ) * AL i k) * (x0 (Sum.inl k) : ℤ)
      = (∑ i, (x0 (Sum.inr (Sum.inr (Sum.inl i))) : ℤ) * AL i k) * (x0 (Sum.inl k) : ℤ) := by
    intro k
    by_cases hk0 : 0 < tS k
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      rcases hfr i with h | ⟨h0, hk⟩
      · rw [hfrz i h]
      · rw [(hk k hk0).1, mul_zero, mul_zero]
    · rw [hina k hk0]
      simp
  refine ⟨fun k => x0 (Sum.inl k), fun i => x0 (Sum.inr (Sum.inr (Sum.inl i))),
    fun i => x0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))), x0 (Sum.inr (Sum.inl ())),
    ⟨?_, ?_⟩, fun k => hbd _⟩
  · intro i
    have h1 := hx0 (Sum.inr (Sum.inl i))
    rw [linH_cap] at h1
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    have hS : 0 ≤ ∑ k, TL i k * (x0 (Sum.inl k) : ℤ) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hD.hTL i k).1 (Int.natCast_nonneg _)
    have h2 : ∑ k, (ab i : ℤ) * TL i k * (x0 (Sum.inl k) : ℤ)
        = (ab i : ℤ) * ∑ k, TL i k * (x0 (Sum.inl k) : ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_right (hable i) hS
    have h4 := Int.natCast_nonneg (x0 (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
    rw [mul_add]
    linarith
  · rw [core_eq_iff]
    simp only [sub_mul, Finset.sum_sub_distrib, hkey2] at hmain
    simp only [sub_mul, Finset.sum_sub_distrib]
    have e1 : ∑ i, A0 i * (x0 (Sum.inr (Sum.inr (Sum.inl i))) : ℤ)
        = ∑ i, (x0 (Sum.inr (Sum.inr (Sum.inl i))) : ℤ) * A0 i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    linarith

theorem core_2B {n r M2 : ℕ} (g0 : ℤ) (c A0 T0 : Fin n → ℤ)
    (AL TL : Fin n → Fin r → ℤ) (B0 : ℤ) (BL : Fin r → ℤ)
    (hD : CoreData M2 g0 c A0 T0 AL TL B0 BL)
    (tS : Fin r → ℕ) (aS RS : Fin n → ℕ) (sS : ℕ)
    (hcore : Core g0 c A0 T0 AL TL B0 BL tS aS RS sS)
    (h2B : ∀ k, 0 < tS k → 0 ≤ ∑ i, (aS i : ℤ) * AL i k - BL k) :
    ∃ (t : Fin r → ℕ) (a R : Fin n → ℕ) (s : ℕ), Core g0 c A0 T0 AL TL B0 BL t a R s ∧
      ∀ k, t k ≤ M2 := by
  obtain ⟨hcap, heq⟩ := hcore
  rw [core_eq_iff] at heq
  have hB0 := hD.hB0
  have hterm : ∀ k, 0 ≤ (∑ i, (aS i : ℤ) * AL i k - BL k) * (tS k : ℤ) := by
    intro k
    by_cases hk : 0 < tS k
    · exact mul_nonneg (h2B k hk) (Int.natCast_nonneg _)
    · have : tS k = 0 := by omega
      simp [this]
  have hsumA : 0 ≤ ∑ i, (aS i : ℤ) * A0 i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (hD.hA0 i).1
  have hg : 0 ≤ g0 * (sS : ℤ) := mul_nonneg hD.hg0.1 (Int.natCast_nonneg _)
  have hcRnn : ∀ i, 0 ≤ c i * (RS i : ℤ) := fun i =>
    mul_nonneg (hD.hc i).1 (Int.natCast_nonneg _)
  have hsumC : 0 ≤ ∑ i, c i * (RS i : ℤ) := Finset.sum_nonneg fun i _ => hcRnn i
  have hT0 : 0 ≤ ∑ k, (∑ i, (aS i : ℤ) * AL i k - BL k) * (tS k : ℤ) :=
    Finset.sum_nonneg fun k _ => hterm k
  obtain ⟨t', ht'⟩ : ∃ t' : Fin r → ℕ, ∀ k, t' k = min (tS k) B0.toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : Fin n → ℕ, ∀ i, R' i = if c i = 0 then 0 else RS i :=
    ⟨_, fun _ => rfl⟩
  have hcR : ∀ i, c i * (R' i : ℤ) = c i * (RS i : ℤ) := by
    intro i
    rw [hR']
    by_cases h : c i = 0
    · simp [h]
    · rw [if_neg h]
  have hmt : ∀ k, (∑ i, (aS i : ℤ) * AL i k - BL k) * (t' k : ℤ)
      = (∑ i, (aS i : ℤ) * AL i k - BL k) * (tS k : ℤ) := by
    intro k
    by_cases hm : ∑ i, (aS i : ℤ) * AL i k - BL k = 0
    · rw [hm, zero_mul, zero_mul]
    · by_cases hk : 0 < tS k
      · have h1 := h2B k hk
        have h2 : (∑ i, (aS i : ℤ) * AL i k - BL k) * (tS k : ℤ)
            ≤ ∑ k, (∑ i, (aS i : ℤ) * AL i k - BL k) * (tS k : ℤ) :=
          Finset.single_le_sum (f := fun k => (∑ i, (aS i : ℤ) * AL i k - BL k) * (tS k : ℤ))
            (fun k _ => hterm k) (Finset.mem_univ k)
        have h3 : (tS k : ℤ) ≤ (∑ i, (aS i : ℤ) * AL i k - BL k) * (tS k : ℤ) :=
          le_mul_of_one_le_left (Int.natCast_nonneg _) (by omega)
        have h4 : t' k = tS k := by
          rw [ht']
          omega
        rw [h4]
      · have h4 : t' k = tS k := by
          rw [ht']
          omega
        rw [h4]
  refine ⟨t', aS, R', sS, ⟨?_, ?_⟩, ?_⟩
  · intro i
    have hS' : 0 ≤ ∑ k, TL i k * (t' k : ℤ) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hD.hTL i k).1 (Int.natCast_nonneg _)
    have hT0i := (hD.hT0 i).1
    by_cases hc0 : c i = 0
    · rw [hR', if_pos hc0]
      exact mul_nonneg (Int.natCast_nonneg _) (add_nonneg hT0i hS')
    · rw [hR', if_neg hc0]
      have hci : 1 ≤ c i := by
        have := (hD.hc i).1
        omega
      have hRS : (RS i : ℤ) ≤ B0 := by
        have h1 : c i * (RS i : ℤ) ≤ ∑ i, c i * (RS i : ℤ) :=
          Finset.single_le_sum (f := fun i => c i * (RS i : ℤ)) (fun i _ => hcRnn i)
            (Finset.mem_univ i)
        have h2 : (RS i : ℤ) ≤ c i * (RS i : ℤ) :=
          le_mul_of_one_le_left (Int.natCast_nonneg _) hci
        omega
      by_cases ha0 : aS i = 0
      · have h2 : (aS i : ℤ) = 0 := by exact_mod_cast ha0
        have h1 := hcap i
        rw [h2, zero_mul] at h1
        rw [h2, zero_mul]
        exact h1
      · have ha1 : (1 : ℤ) ≤ (aS i : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha0
        by_cases hex : ∃ k, t' k < tS k ∧ 1 ≤ TL i k
        · obtain ⟨k, hk1, hk2⟩ := hex
          have h1 : (t' k : ℤ) = B0 := by
            have := ht' k
            omega
          have h2 : TL i k * (t' k : ℤ) ≤ ∑ k, TL i k * (t' k : ℤ) :=
            Finset.single_le_sum (f := fun k => TL i k * (t' k : ℤ))
              (fun k _ => mul_nonneg (hD.hTL i k).1 (Int.natCast_nonneg _)) (Finset.mem_univ k)
          have h3 : (t' k : ℤ) ≤ TL i k * (t' k : ℤ) :=
            le_mul_of_one_le_left (Int.natCast_nonneg _) hk2
          have h4 : 1 * (T0 i + ∑ k, TL i k * (t' k : ℤ))
              ≤ (aS i : ℤ) * (T0 i + ∑ k, TL i k * (t' k : ℤ)) :=
            mul_le_mul_of_nonneg_right ha1 (add_nonneg hT0i hS')
          omega
        · push Not at hex
          have h1 : ∑ k, TL i k * (t' k : ℤ) = ∑ k, TL i k * (tS k : ℤ) := by
            apply Finset.sum_congr rfl
            intro k _
            by_cases hk : t' k < tS k
            · have h2 := hex k hk
              have h3 := (hD.hTL i k).1
              have h4 : TL i k = 0 := by omega
              rw [h4, zero_mul, zero_mul]
            · have h4 : t' k = tS k := by
                have := ht' k
                omega
              rw [h4]
          rw [h1]
          exact hcap i
  · rw [core_eq_iff]
    simp only [hmt, hcR]
    exact heq
  · intro k
    have := ht' k
    omega

theorem core_2C (hlin : HLin) {n r M2 : ℕ} (hM2 : 1 ≤ M2) (g0 : ℤ) (c A0 T0 : Fin n → ℤ)
    (AL TL : Fin n → Fin r → ℤ) (B0 : ℤ) (BL : Fin r → ℤ)
    (hD : CoreData M2 g0 c A0 T0 AL TL B0 BL)
    (tS : Fin r → ℕ) (aS RS : Fin n → ℕ) (sS : ℕ)
    (hcore : Core g0 c A0 T0 AL TL B0 BL tS aS RS sS)
    (h2C : ∀ k, 0 < tS k → ∑ i, (aS i : ℤ) * (AL i k + c i * TL i k) ≤ BL k) :
    ∃ (t : Fin r → ℕ) (a R : Fin n → ℕ) (s : ℕ), Core g0 c A0 T0 AL TL B0 BL t a R s ∧
      ∀ k, t k ≤ linBound n r M2 M2 := by
  apply core_lin hlin hM2 g0 c A0 T0 AL TL B0 BL hD tS aS RS sS hcore
    (fun i => if aS i ≤ M2 then aS i else 0)
  · intro i
    split_ifs <;> omega
  · intro i
    by_cases h : aS i ≤ M2
    · left
      rw [if_pos h]
    · right
      rw [if_neg h]
      refine ⟨rfl, fun k hk => ?_⟩
      have h1 := h2C k hk
      have hAL := (hD.hAL i k).1
      have hcT : 0 ≤ c i * TL i k := mul_nonneg (hD.hc i).1 (hD.hTL i k).1
      have h2 : (aS i : ℤ) * (AL i k + c i * TL i k)
          ≤ ∑ i, (aS i : ℤ) * (AL i k + c i * TL i k) :=
        Finset.single_le_sum (f := fun i => (aS i : ℤ) * (AL i k + c i * TL i k))
          (fun i _ => mul_nonneg (Int.natCast_nonneg _)
            (add_nonneg (hD.hAL i k).1 (mul_nonneg (hD.hc i).1 (hD.hTL i k).1)))
          (Finset.mem_univ i)
      have h3 := (hD.hBL k).2
      have h4 : AL i k + c i * TL i k = 0 := by
        by_contra hne
        have h5 : 1 ≤ AL i k + c i * TL i k := by omega
        have h6 : (aS i : ℤ) ≤ (aS i : ℤ) * (AL i k + c i * TL i k) :=
          le_mul_of_one_le_right (Int.natCast_nonneg _) h5
        omega
      constructor <;> omega

def q2 {n r : ℕ} (T0 c : Fin n → ℤ) (AL TL : Fin n → Fin r → ℤ) (aS : Fin n → ℕ)
    (kp km : Fin r) : (Fin n ⊕ Fin n ⊕ Fin n ⊕ Fin n ⊕ Unit ⊕ Unit) → (Fin n ⊕ Fin n) → ℤ
  | Sum.inl i => Sum.elim (fun i' => if i' = i then -1 else 0) (fun _ => 0)
  | Sum.inr (Sum.inl i) =>
      Sum.elim (fun i' => if i' = i then (if 0 < aS i then 0 else 1) else 0) (fun _ => 0)
  | Sum.inr (Sum.inr (Sum.inl i)) => Sum.elim (fun _ => 0) (fun i' => if i' = i then -1 else 0)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) =>
      Sum.elim (fun i' => if i' = i then - T0 i else 0) (fun i' => if i' = i then 1 else 0)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) =>
      Sum.elim (fun i' => - (AL i' kp + c i' * TL i' kp)) (fun _ => 0)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) =>
      Sum.elim (fun i' => AL i' km) (fun _ => 0)

def b2 {n r : ℕ} (BL : Fin r → ℤ) (aS : Fin n → ℕ) (kp km : Fin r) :
    (Fin n ⊕ Fin n ⊕ Fin n ⊕ Fin n ⊕ Unit ⊕ Unit) → ℤ
  | Sum.inl i => if 0 < aS i then -1 else 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => -1 - BL kp
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => -1 + BL km

theorem q2_r1 {n r : ℕ} (T0 c : Fin n → ℤ) (AL TL : Fin n → Fin r → ℤ) (aS : Fin n → ℕ)
    (kp km : Fin r) (x : Fin n ⊕ Fin n → ℤ) (i : Fin n) :
    ∑ v, q2 T0 c AL TL aS kp km (Sum.inl i) v * x v = - x (Sum.inl i) := by
  simp [Fintype.sum_sum_type, q2, ite_mul]

theorem q2_r2 {n r : ℕ} (T0 c : Fin n → ℤ) (AL TL : Fin n → Fin r → ℤ) (aS : Fin n → ℕ)
    (kp km : Fin r) (x : Fin n ⊕ Fin n → ℤ) (i : Fin n) :
    ∑ v, q2 T0 c AL TL aS kp km (Sum.inr (Sum.inl i)) v * x v
      = (if 0 < aS i then 0 else 1) * x (Sum.inl i) := by
  simp [Fintype.sum_sum_type, q2, ite_mul]

theorem q2_r3 {n r : ℕ} (T0 c : Fin n → ℤ) (AL TL : Fin n → Fin r → ℤ) (aS : Fin n → ℕ)
    (kp km : Fin r) (x : Fin n ⊕ Fin n → ℤ) (i : Fin n) :
    ∑ v, q2 T0 c AL TL aS kp km (Sum.inr (Sum.inr (Sum.inl i))) v * x v = - x (Sum.inr i) := by
  simp [Fintype.sum_sum_type, q2, ite_mul]

theorem q2_r4 {n r : ℕ} (T0 c : Fin n → ℤ) (AL TL : Fin n → Fin r → ℤ) (aS : Fin n → ℕ)
    (kp km : Fin r) (x : Fin n ⊕ Fin n → ℤ) (i : Fin n) :
    ∑ v, q2 T0 c AL TL aS kp km (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) v * x v
      = x (Sum.inr i) - T0 i * x (Sum.inl i) := by
  simp only [Fintype.sum_sum_type, q2, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem q2_r5 {n r : ℕ} (T0 c : Fin n → ℤ) (AL TL : Fin n → Fin r → ℤ) (aS : Fin n → ℕ)
    (kp km : Fin r) (x : Fin n ⊕ Fin n → ℤ) :
    ∑ v, q2 T0 c AL TL aS kp km (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) v * x v
      = - ∑ i, x (Sum.inl i) * (AL i kp + c i * TL i kp) := by
  simp only [Fintype.sum_sum_type, q2, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, add_zero, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem q2_r6 {n r : ℕ} (T0 c : Fin n → ℤ) (AL TL : Fin n → Fin r → ℤ) (aS : Fin n → ℕ)
    (kp km : Fin r) (x : Fin n ⊕ Fin n → ℤ) :
    ∑ v, q2 T0 c AL TL aS kp km (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) v * x v
      = ∑ i, x (Sum.inl i) * AL i km := by
  simp only [Fintype.sum_sum_type, q2, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun i _ => by ring

def gc0 {n r : ℕ} (g0 : ℤ) (BL : Fin r → ℤ) (capc : Fin n → ℤ) : (Unit ⊕ Fin r ⊕ Fin n) → ℤ
  | Sum.inl _ => g0
  | Sum.inr (Sum.inl k) => - BL k
  | Sum.inr (Sum.inr i) => capc i

def gcL {n r : ℕ} (AL : Fin n → Fin r → ℤ) : (Unit ⊕ Fin r ⊕ Fin n) → (Fin n ⊕ Fin n) → ℤ
  | Sum.inl _ => fun _ => 0
  | Sum.inr (Sum.inl k) => Sum.elim (fun i => AL i k) (fun _ => 0)
  | Sum.inr (Sum.inr _) => fun _ => 0

theorem gc_val_s {n r : ℕ} (g0 : ℤ) (BL : Fin r → ℤ) (capc : Fin n → ℤ)
    (AL : Fin n → Fin r → ℤ) (x : Fin n ⊕ Fin n → ℤ) :
    ev (gc0 g0 BL capc (Sum.inl ())) (gcL AL (Sum.inl ())) x = g0 := by
  simp [gc0, gcL, ev]

theorem gc_val_k {n r : ℕ} (g0 : ℤ) (BL : Fin r → ℤ) (capc : Fin n → ℤ)
    (AL : Fin n → Fin r → ℤ) (x : Fin n ⊕ Fin n → ℤ) (k : Fin r) :
    ev (gc0 g0 BL capc (Sum.inr (Sum.inl k))) (gcL AL (Sum.inr (Sum.inl k))) x
      = ∑ i, x (Sum.inl i) * AL i k - BL k := by
  simp only [gc0, gcL, ev, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [neg_add_eq_sub]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gc_val_i {n r : ℕ} (g0 : ℤ) (BL : Fin r → ℤ) (capc : Fin n → ℤ)
    (AL : Fin n → Fin r → ℤ) (x : Fin n ⊕ Fin n → ℤ) (i : Fin n) :
    ev (gc0 g0 BL capc (Sum.inr (Sum.inr i))) (gcL AL (Sum.inr (Sum.inr i))) x = capc i := by
  simp [gc0, gcL, ev]

theorem tgt_val {n : ℕ} (B0 : ℤ) (A0 c : Fin n → ℤ) (x : Fin n ⊕ Fin n → ℤ) :
    ev B0 (Sum.elim (fun i => - A0 i) (fun i => - c i)) x
      = B0 - ∑ i, x (Sum.inl i) * A0 i - ∑ i, c i * x (Sum.inr i) := by
  simp only [ev, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib]
  have : ∑ i, A0 i * x (Sum.inl i) = ∑ i, x (Sum.inl i) * A0 i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [this]
  ring

theorem gc0_bound {n r M2 : ℕ} (g0 : ℤ) (BL : Fin r → ℤ) (capc : Fin n → ℤ)
    (hg0 : g0.natAbs ≤ M2) (hBL : ∀ k, (BL k).natAbs ≤ M2) (hcap : ∀ i, (capc i).natAbs ≤ M2)
    (f : Unit ⊕ Fin r ⊕ Fin n) : (gc0 g0 BL capc f).natAbs ≤ M2 := by
  rcases f with _ | k | i <;> simp only [gc0]
  · exact hg0
  · rw [Int.natAbs_neg]
    exact hBL k
  · exact hcap i

theorem gcL_bound {n r M2 : ℕ} (AL : Fin n → Fin r → ℤ) (hAL : ∀ i k, (AL i k).natAbs ≤ M2)
    (f : Unit ⊕ Fin r ⊕ Fin n) (v : Fin n ⊕ Fin n) : (gcL AL f v).natAbs ≤ M2 := by
  rcases f with _ | k | i <;> rcases v with i' | i' <;> simp [gcL, hAL]

def core2Rp (n M2 : ℕ) : ℕ :=
  polyConeBound (n + n) (n + (n + (n + (n + (1 + 1))))) (M2 + M2 * M2 + 1)

def abd2 (n r M2 : ℕ) : ℕ :=
  core2Rp n M2 + (2 * (n + n) + (n + (n + (n + (n + (1 + 1)))))) *
    (affineGcdBound (2 * (n + n) + (n + (n + (n + (n + (1 + 1)))))) (1 + (r + n))
      (M2 + (n + n) * (M2 * core2Rp n M2)) * core2Rp n M2)

theorem core_2A (hlin : HLin) (hpoly : HPoly) (hgcd : HGcd) {n r M2 : ℕ} (hM2 : 1 ≤ M2)
    (g0 : ℤ) (c A0 T0 : Fin n → ℤ)
    (AL TL : Fin n → Fin r → ℤ) (B0 : ℤ) (BL : Fin r → ℤ)
    (hD : CoreData M2 g0 c A0 T0 AL TL B0 BL)
    (tS : Fin r → ℕ) (aS RS : Fin n → ℕ) (sS : ℕ)
    (hcore : Core g0 c A0 T0 AL TL B0 BL tS aS RS sS)
    (hp : ∃ kp, 0 < ∑ i, (aS i : ℤ) * (AL i kp + c i * TL i kp) - BL kp)
    (hn : ∃ km, ∑ i, (aS i : ℤ) * AL i km - BL km < 0) :
    ∃ (t : Fin r → ℕ) (a R : Fin n → ℕ) (s : ℕ), Core g0 c A0 T0 AL TL B0 BL t a R s ∧
      ∀ k, t k ≤ linBound n r M2 (abd2 n r M2) := by
  classical
  obtain ⟨hcap, heq⟩ := hcore
  rw [core_eq_iff] at heq
  obtain ⟨kp, hkp⟩ := hp
  obtain ⟨km, hkm⟩ := hn
  obtain ⟨R0S, hR0S⟩ : ∃ R0S : Fin n → ℕ, ∀ i, R0S i = min (RS i) ((aS i : ℤ) * T0 i).toNat :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨capc, hcapc⟩ : ∃ capc : Fin n → ℤ,
      ∀ i, capc i = if (0 < aS i ∧ ∃ k, 0 < TL i k) then c i else 0 := ⟨_, fun _ => rfl⟩
  have haT : ∀ i, 0 ≤ (aS i : ℤ) * T0 i := fun i =>
    mul_nonneg (Int.natCast_nonneg _) (hD.hT0 i).1
  have hR0le : ∀ i, (R0S i : ℤ) ≤ (aS i : ℤ) * T0 i := by
    intro i
    have := hR0S i
    have := haT i
    omega
  have hR0RS : ∀ i, R0S i ≤ RS i := by
    intro i
    have := hR0S i
    omega
  have hrho : ∀ i, R0S i < RS i → 0 < aS i ∧ ∃ k, 0 < TL i k := by
    intro i hlt
    have h1 := hcap i
    have h2 : (aS i : ℤ) * T0 i < RS i := by
      have := hR0S i
      have := haT i
      omega
    have h3 : 0 < (aS i : ℤ) * ∑ k, TL i k * (tS k : ℤ) := by
      rw [mul_add] at h1
      omega
    have h4 : 0 < (aS i : ℤ) := by
      by_contra h
      have : (aS i : ℤ) = 0 := by omega
      rw [this, zero_mul] at h3
      omega
    refine ⟨by exact_mod_cast h4, ?_⟩
    by_contra hne
    push Not at hne
    have : ∑ k, TL i k * (tS k : ℤ) ≤ 0 :=
      Finset.sum_nonpos fun k _ =>
        mul_nonpos_of_nonpos_of_nonneg (hne k) (Int.natCast_nonneg _)
    nlinarith
  have hdivS : ∀ dd : ℤ, dd ∣ g0 → (∀ k, dd ∣ ∑ i, (aS i : ℤ) * AL i k - BL k) →
      (∀ i, dd ∣ capc i) →
      dd ∣ B0 - ∑ i, (aS i : ℤ) * A0 i - ∑ i, c i * (R0S i : ℤ) := by
    intro dd h1 h2 h3
    have e : B0 - ∑ i, (aS i : ℤ) * A0 i - ∑ i, c i * (R0S i : ℤ)
        = g0 * (sS : ℤ) + ∑ k, (∑ i, (aS i : ℤ) * AL i k - BL k) * (tS k : ℤ)
          + ∑ i, c i * ((RS i : ℤ) - (R0S i : ℤ)) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
    rw [e]
    refine dvd_add (dvd_add (Dvd.dvd.mul_right h1 _)
      (Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (h2 k) _)) (Finset.dvd_sum fun i _ => ?_)
    by_cases hlt : R0S i < RS i
    · have := h3 i
      rw [hcapc, if_pos (hrho i hlt)] at this
      exact Dvd.dvd.mul_right this _
    · have : (RS i : ℤ) - (R0S i : ℤ) = 0 := by
        have := hR0RS i
        omega
      rw [this, mul_zero]
      exact dvd_zero _
  have hcT : ∀ i k, 0 ≤ c i * TL i k ∧ c i * TL i k ≤ ((M2 * M2 : ℕ) : ℤ) := by
    intro i k
    refine ⟨mul_nonneg (hD.hc i).1 (hD.hTL i k).1, ?_⟩
    push_cast
    exact mul_le_mul (hD.hc i).2 (hD.hTL i k).2 (hD.hTL i k).1 (Int.natCast_nonneg _)
  obtain ⟨β0, ν, τS, hxS, hP, hβ, hν⟩ := poly_gen hpoly (M := M2 + M2 * M2 + 1) (nn := n + n)
    (pp := n + (n + (n + (n + (1 + 1))))) (by omega) (by simp) (by simp)
    (q2 T0 c AL TL aS kp km) (b2 BL aS kp km)
    (by
      rintro (i | i | i | i | _ | _) (i' | i') <;>
        simp only [q2, Sum.elim_inl, Sum.elim_inr]
      · split_ifs <;> omega
      · omega
      · split_ifs <;> omega
      · omega
      · omega
      · split_ifs <;> omega
      · have := hD.hT0 i
        split_ifs <;> omega
      · split_ifs <;> omega
      · have := hD.hAL i' kp
        have := hcT i' kp
        omega
      · omega
      · have := hD.hAL i' km
        omega
      · omega)
    (by
      rintro (i | i | i | i | _ | _) <;> simp only [b2]
      · split_ifs <;> omega
      · omega
      · omega
      · omega
      · have := hD.hBL kp
        omega
      · have := hD.hBL km
        omega)
    (Sum.elim (fun i => (aS i : ℤ)) (fun i => (R0S i : ℤ)))
    (by
      rintro (i | i | i | i | _ | _)
      · rw [q2_r1]
        simp only [b2, Sum.elim_inl]
        split_ifs <;> omega
      · rw [q2_r2]
        simp only [b2, Sum.elim_inl]
        split_ifs with h
        · omega
        · omega
      · rw [q2_r3]
        simp only [b2, Sum.elim_inr]
        omega
      · rw [q2_r4]
        simp only [b2, Sum.elim_inl, Sum.elim_inr]
        have := hR0le i
        linarith
      · rw [q2_r5]
        simp only [b2, Sum.elim_inl]
        linarith
      · rw [q2_r6]
        simp only [b2, Sum.elim_inl]
        linarith)
  have hxS' : Sum.elim (fun i => (aS i : ℤ)) (fun i => (R0S i : ℤ)) = pt β0 ν τS := funext hxS
  have hP' : ∀ (τ : Fin (2 * (n + n) + (n + (n + (n + (n + (1 + 1)))))) → ℕ)
      (row : Fin n ⊕ Fin n ⊕ Fin n ⊕ Fin n ⊕ Unit ⊕ Unit),
      ∑ v, q2 T0 c AL TL aS kp km row v * pt β0 ν τ v ≤ b2 BL aS kp km row := hP
  have hRβ : ∀ v, (β0 v).natAbs ≤ core2Rp n M2 := hβ
  have hRν : ∀ q v, (ν q v).natAbs ≤ core2Rp n M2 := hν
  have hcapb : ∀ i, (capc i).natAbs ≤ M2 := by
    intro i
    rw [hcapc]
    have := hD.hc i
    split_ifs <;> omega
  have hg0b : g0.natAbs ≤ M2 := by
    have := hD.hg0
    omega
  have hgc0 := gc0_bound (M2 := M2) g0 BL capc hg0b
    (fun k => by have := hD.hBL k; omega) hcapb
  have hgcL := gcL_bound (M2 := M2) AL (fun i k => by have := hD.hAL i k; omega)
  have htv : ∀ v, ((Sum.elim (fun i => - A0 i) (fun i => - c i) : Fin n ⊕ Fin n → ℤ) v).natAbs
      ≤ M2 := by
    rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have := hD.hA0 i
      omega
    · have := hD.hc i
      omega
  obtain ⟨τ, hτb, hτdiv⟩ := gcd_gen hgcd (M := M2 + (n + n) * (M2 * core2Rp n M2))
    (mm := 1 + (r + n)) (by omega) (by simp)
    (fun f => ev (gc0 g0 BL capc f) (gcL AL f) β0)
    (fun f q => ∑ v, gcL AL f v * ν q v)
    (ev B0 (Sum.elim (fun i => - A0 i) (fun i => - c i)) β0)
    (fun q => ∑ v, (Sum.elim (fun i => - A0 i) (fun i => - c i) : Fin n ⊕ Fin n → ℤ) v * ν q v)
    (fun f => by
      have := ev_bound (gc0 g0 BL capc f) (gcL AL f) β0 M2 M2 (core2Rp n M2)
        (hgc0 f) (hgcL f) hRβ
      simpa only [Fintype.card_sum, Fintype.card_fin] using this)
    (fun f q => by
      have := natAbs_dot_le (gcL AL f) (ν q) M2 (core2Rp n M2) (hgcL f) (hRν q)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega)
    (by
      have := ev_bound B0 (Sum.elim (fun i => - A0 i) (fun i => - c i)) β0 M2 M2
        (core2Rp n M2) (by have := hD.hB0; omega) htv hRβ
      simpa only [Fintype.card_sum, Fintype.card_fin] using this)
    (fun q => by
      have := natAbs_dot_le (Sum.elim (fun i => - A0 i) (fun i => - c i)) (ν q) M2
        (core2Rp n M2) htv (hRν q)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega)
    τS
    (by
      intro dd hdd
      simp only [← ev_pt, ← hxS'] at hdd ⊢
      rw [tgt_val]
      simp only [Sum.elim_inl, Sum.elim_inr]
      apply hdivS dd
      · have := hdd (Sum.inl ())
        rwa [gc_val_s] at this
      · intro k
        have := hdd (Sum.inr (Sum.inl k))
        rw [gc_val_k] at this
        simpa only [Sum.elim_inl] using this
      · intro i
        have := hdd (Sum.inr (Sum.inr i))
        rwa [gc_val_i] at this)
  simp only [← ev_pt] at hτdiv
  have hxb := pt_bound β0 ν τ (core2Rp n M2) _ hRβ hRν hτb
  have h1 := fun i => hP' τ (Sum.inl i)
  have h2 := fun i => hP' τ (Sum.inr (Sum.inl i))
  have h3 := fun i => hP' τ (Sum.inr (Sum.inr (Sum.inl i)))
  have h4 := fun i => hP' τ (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
  have h5 := hP' τ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
  have h6 := hP' τ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
  simp only [q2_r1, b2] at h1
  simp only [q2_r2, b2] at h2
  simp only [q2_r3, b2] at h3
  simp only [q2_r4, b2] at h4
  rw [q2_r5] at h5
  rw [q2_r6] at h6
  simp only [b2] at h5 h6
  have hxa0 : ∀ i, 0 ≤ pt β0 ν τ (Sum.inl i) := by
    intro i
    have := h1 i
    split_ifs at this <;> omega
  have hxr0 : ∀ i, 0 ≤ pt β0 ν τ (Sum.inr i) := by
    intro i
    have := h3 i
    omega
  obtain ⟨a', ha'⟩ : ∃ a' : Fin n → ℕ, ∀ i, (a' i : ℤ) = pt β0 ν τ (Sum.inl i) :=
    ⟨fun i => (pt β0 ν τ (Sum.inl i)).toNat, fun i => Int.toNat_of_nonneg (hxa0 i)⟩
  obtain ⟨R0', hR0'⟩ : ∃ R0' : Fin n → ℕ, ∀ i, (R0' i : ℤ) = pt β0 ν τ (Sum.inr i) :=
    ⟨fun i => (pt β0 ν τ (Sum.inr i)).toNat, fun i => Int.toNat_of_nonneg (hxr0 i)⟩
  simp only [← ha', ← hR0'] at h1 h2 h3 h4 h5 h6
  have hτdiv' : ∀ dd : ℤ, dd ∣ g0 → (∀ k, dd ∣ ∑ i, (a' i : ℤ) * AL i k - BL k) →
      (∀ i, dd ∣ capc i) →
      dd ∣ B0 - ∑ i, (a' i : ℤ) * A0 i - ∑ i, c i * (R0' i : ℤ) := by
    intro dd e1 e2 e3
    have := hτdiv dd (by
      rintro (_ | k | i)
      · rw [gc_val_s]
        exact e1
      · rw [gc_val_k]
        simpa only [← ha'] using e2 k
      · rw [gc_val_i]
        exact e3 i)
    rw [tgt_val] at this
    simpa only [← ha', ← hR0'] using this
  have ha1 : ∀ i, 0 < aS i → 1 ≤ (a' i : ℤ) := by
    intro i hi
    have := h1 i
    rw [if_pos hi] at this
    omega
  obtain ⟨mm, hmm⟩ := mixed_sign (ι := Unit ⊕ Fin r ⊕ Fin n ⊕ Unit)
    (Sum.elim (fun _ => g0) (Sum.elim (fun k => ∑ i, (a' i : ℤ) * AL i k - BL k)
      (Sum.elim capc (fun _ => ∑ i, (a' i : ℤ) * (AL i kp + c i * TL i kp) - BL kp))))
    (B0 - ∑ i, (a' i : ℤ) * A0 i - ∑ i, c i * (R0' i : ℤ))
    (by
      intro dd hdd
      exact hτdiv' dd (hdd (Sum.inl ())) (fun k => hdd (Sum.inr (Sum.inl k)))
        (fun i => hdd (Sum.inr (Sum.inr (Sum.inl i)))))
    ⟨Sum.inr (Sum.inr (Sum.inr ())), by
      simp only [Sum.elim_inr]
      omega⟩
    ⟨Sum.inr (Sum.inl km), by
      simp only [Sum.elim_inr, Sum.elim_inl]
      omega⟩
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
    Finset.sum_singleton, PUnit.default_eq_unit] at hmm
  obtain ⟨pz, hpz1, hpz2⟩ := pos_zero_rel (ι := Fin r ⊕ Unit)
    (Sum.elim (fun k => ∑ i, (a' i : ℤ) * AL i k - BL k)
      (fun _ => ∑ i, (a' i : ℤ) * (AL i kp + c i * TL i kp) - BL kp))
    ⟨Sum.inr (), by
      simp only [Sum.elim_inr]
      omega⟩
    ⟨Sum.inl km, by
      simp only [Sum.elim_inl]
      omega⟩
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
    Finset.sum_singleton, PUnit.default_eq_unit] at hpz2
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = ∑ i, mm (Sum.inr (Sum.inr (Sum.inl i))) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = mm (Sum.inr (Sum.inr (Sum.inr ()))) + W * pz (Sum.inr ()) :=
    ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin r → ℕ, ∀ k, t k = mm (Sum.inr (Sum.inl k)) + W * pz (Sum.inl k)
      + (if k = kp then Q else 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨tlp, htlp⟩ : ∃ tlp : Fin n → ℕ, ∀ i, (tlp i : ℤ) = TL i kp :=
    ⟨fun i => (TL i kp).toNat, fun i => Int.toNat_of_nonneg (hD.hTL i kp).1⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin n → ℕ, ∀ i, R i = R0' i
      + (if (0 < aS i ∧ ∃ k, 0 < TL i k) then mm (Sum.inr (Sum.inr (Sum.inl i))) else 0)
      + Q * a' i * tlp i := ⟨_, fun _ => rfl⟩
  have hQc : (Q : ℤ) = (mm (Sum.inr (Sum.inr (Sum.inr ()))) : ℤ) + (W : ℤ) * (pz (Sum.inr ()) : ℤ) := by
    rw [hQ]
    push_cast
    ring
  have hsplit : ∀ f : Fin r → ℤ, ∑ k, f k * (t k : ℤ)
      = ∑ k, (mm (Sum.inr (Sum.inl k)) : ℤ) * f k + (W : ℤ) * ∑ k, (pz (Sum.inl k) : ℤ) * f k
        + f kp * (Q : ℤ) := by
    intro f
    have e : ∀ k, f k * (t k : ℤ) = (mm (Sum.inr (Sum.inl k)) : ℤ) * f k
        + (W : ℤ) * ((pz (Sum.inl k) : ℤ) * f k) + (if k = kp then f kp * (Q : ℤ) else 0) := by
      intro k
      rw [ht]
      by_cases hk : k = kp
      · subst hk
        rw [if_pos rfl, if_pos rfl]
        push_cast
        ring
      · rw [if_neg hk, if_neg hk]
        push_cast
        ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  have hRc : ∀ i, (R i : ℤ) = (R0' i : ℤ)
      + (if (0 < aS i ∧ ∃ k, 0 < TL i k) then (mm (Sum.inr (Sum.inr (Sum.inl i))) : ℤ) else 0)
      + (Q : ℤ) * (a' i : ℤ) * TL i kp := by
    intro i
    rw [hR, ← htlp]
    split_ifs <;> push_cast <;> ring
  have hcore' : Core g0 c A0 T0 AL TL B0 BL t a' R (mm (Sum.inl ())) := by
    refine ⟨?_, ?_⟩
    · intro i
      rw [hRc, hsplit]
      have hS1 : 0 ≤ ∑ k, (mm (Sum.inr (Sum.inl k)) : ℤ) * TL i k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (Int.natCast_nonneg _) (hD.hTL i k).1
      have hS2 : 0 ≤ ∑ k, (pz (Sum.inl k) : ℤ) * TL i k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (Int.natCast_nonneg _) (hD.hTL i k).1
      have ha0 := Int.natCast_nonneg (a' i)
      have hW0 := Int.natCast_nonneg W
      have hite : (if (0 < aS i ∧ ∃ k, 0 < TL i k)
          then (mm (Sum.inr (Sum.inr (Sum.inl i))) : ℤ) else 0)
          ≤ (a' i : ℤ) * ((W : ℤ) * ∑ k, (pz (Sum.inl k) : ℤ) * TL i k) := by
        by_cases hc : 0 < aS i ∧ ∃ k, 0 < TL i k
        · rw [if_pos hc]
          obtain ⟨hai, k0, hk0⟩ := hc
          have e1 : (1 : ℤ) ≤ (pz (Sum.inl k0) : ℤ) * TL i k0 := by
            have : (1 : ℤ) ≤ (pz (Sum.inl k0) : ℤ) := by exact_mod_cast hpz1 _
            nlinarith
          have e2 : (pz (Sum.inl k0) : ℤ) * TL i k0 ≤ ∑ k, (pz (Sum.inl k) : ℤ) * TL i k :=
            Finset.single_le_sum (f := fun k => (pz (Sum.inl k) : ℤ) * TL i k)
              (fun k _ => mul_nonneg (Int.natCast_nonneg _) (hD.hTL i k).1) (Finset.mem_univ k0)
          have e3 : (mm (Sum.inr (Sum.inr (Sum.inl i))) : ℤ) ≤ (W : ℤ) := by
            rw [hW]
            exact_mod_cast Finset.single_le_sum
              (f := fun i => mm (Sum.inr (Sum.inr (Sum.inl i))))
              (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
          have e4 : (W : ℤ) ≤ (W : ℤ) * ∑ k, (pz (Sum.inl k) : ℤ) * TL i k :=
            le_mul_of_one_le_right hW0 (by omega)
          have e5 : (W : ℤ) * ∑ k, (pz (Sum.inl k) : ℤ) * TL i k
              ≤ (a' i : ℤ) * ((W : ℤ) * ∑ k, (pz (Sum.inl k) : ℤ) * TL i k) :=
            le_mul_of_one_le_left (mul_nonneg hW0 hS2) (ha1 i hai)
          omega
        · rw [if_neg hc]
          exact mul_nonneg ha0 (mul_nonneg hW0 hS2)
      have h4i := h4 i
      have hS1' := mul_nonneg ha0 hS1
      linarith
    · rw [core_eq_iff, hsplit]
      have hcRsum : ∑ i, c i * (R i : ℤ) = ∑ i, c i * (R0' i : ℤ)
          + ∑ i, (mm (Sum.inr (Sum.inr (Sum.inl i))) : ℤ) * capc i
          + (Q : ℤ) * ∑ i, (a' i : ℤ) * (c i * TL i kp) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hRc, hcapc]
        split_ifs <;> ring
      have hPdef : ∑ i, (a' i : ℤ) * (AL i kp + c i * TL i kp) - BL kp
          = (∑ i, (a' i : ℤ) * AL i kp - BL kp) + ∑ i, (a' i : ℤ) * (c i * TL i kp) := by
        simp only [mul_add, Finset.sum_add_distrib]
        ring
      rw [hcRsum]
      linear_combination (-1 : ℤ) * hmm + (Q : ℤ) * hPdef
        - (∑ i, (a' i : ℤ) * (AL i kp + c i * TL i kp) - BL kp) * hQc - (W : ℤ) * hpz2
  have hab : ∀ i, a' i ≤ abd2 n r M2 := by
    intro i
    have e1 := hxb (Sum.inl i)
    have e2 := ha' i
    unfold abd2
    omega
  exact core_lin hlin hM2 g0 c A0 T0 AL TL B0 BL hD t a' R (mm (Sum.inl ())) hcore' a' hab
    (fun i => Or.inl rfl)

def coreBound (n r M2 : ℕ) : ℕ :=
  M2 + linBound n r M2 M2 + linBound n r M2 (abd2 n r M2)

theorem core_main (hlin : HLin) (hpoly : HPoly) (hgcd : HGcd) {n r M2 : ℕ} (hM2 : 1 ≤ M2)
    (g0 : ℤ) (c A0 T0 : Fin n → ℤ)
    (AL TL : Fin n → Fin r → ℤ) (B0 : ℤ) (BL : Fin r → ℤ)
    (hD : CoreData M2 g0 c A0 T0 AL TL B0 BL)
    (tS : Fin r → ℕ) (aS RS : Fin n → ℕ) (sS : ℕ)
    (hcore : Core g0 c A0 T0 AL TL B0 BL tS aS RS sS) :
    ∃ (t : Fin r → ℕ) (a R : Fin n → ℕ) (s : ℕ), Core g0 c A0 T0 AL TL B0 BL t a R s ∧
      ∀ k, t k ≤ coreBound n r M2 := by
  by_cases h2B : ∀ k, 0 < tS k → 0 ≤ ∑ i, (aS i : ℤ) * AL i k - BL k
  · obtain ⟨t, a, R, s, h1, h2⟩ := core_2B g0 c A0 T0 AL TL B0 BL hD tS aS RS sS hcore h2B
    exact ⟨t, a, R, s, h1, fun k => by have := h2 k; unfold coreBound; omega⟩
  · by_cases h2C : ∀ k, 0 < tS k → ∑ i, (aS i : ℤ) * (AL i k + c i * TL i k) ≤ BL k
    · obtain ⟨t, a, R, s, h1, h2⟩ :=
        core_2C hlin hM2 g0 c A0 T0 AL TL B0 BL hD tS aS RS sS hcore h2C
      exact ⟨t, a, R, s, h1, fun k => by have := h2 k; unfold coreBound; omega⟩
    · push Not at h2B h2C
      obtain ⟨km, -, hkm⟩ := h2B
      obtain ⟨kp, -, hkp⟩ := h2C
      obtain ⟨t, a, R, s, h1, h2⟩ :=
        core_2A hlin hpoly hgcd hM2 g0 c A0 T0 AL TL B0 BL hD tS aS RS sS hcore
          ⟨kp, by omega⟩ ⟨km, hkm⟩
      exact ⟨t, a, R, s, h1, fun k => by have := h2 k; unfold coreBound; omega⟩

def selF {n : ℕ} (d : Fin n → ℤ) (i : Fin n) : Unit ⊕ Fin n ⊕ Fin n :=
  if 0 < d i then Sum.inr (Sum.inr i) else Sum.inr (Sum.inl i)

theorem sel_val {n : ℕ} (g0 : ℤ) (d L0 : Fin n → ℤ) (G : Fin n → Fin n → ℤ)
    (lS l : Fin n → ℤ) (i : Fin n) :
    ev (fam0 g0 d L0 lS (emb (selF d i))) (famL d G lS (emb (selF d i))) l
      = if lS i < 0 then 0 else if 0 < d i then ev (L0 i) (G i) l - d i * l i
        else ev (L0 i) (G i) l := by
  unfold selF
  by_cases hd : 0 < d i
  · simp only [if_pos hd, emb]
    rw [fam_val_c]
  · simp only [if_neg hd, emb]
    rw [fam_val_a]

def q3 {n : ℕ} (d : Fin n → ℤ) (G : Fin n → Fin n → ℤ) (e lS : Fin n → ℤ) :
    (Fin n ⊕ (Unit ⊕ Fin n ⊕ Fin n) ⊕ Unit) → Fin n → ℤ
  | Sum.inl i => fun j => if j = i then (if lS i < 0 then 1 else -1) else 0
  | Sum.inr (Sum.inl f) => fun j => - famL d G lS (emb f) j
  | Sum.inr (Sum.inr _) => fun j => - e j

def b3 {n : ℕ} (c0 g0 : ℤ) (d L0 lS : Fin n → ℤ) :
    (Fin n ⊕ (Unit ⊕ Fin n ⊕ Fin n) ⊕ Unit) → ℤ
  | Sum.inl i => if lS i < 0 then -1 else 0
  | Sum.inr (Sum.inl f) => fam0 g0 d L0 lS (emb f)
  | Sum.inr (Sum.inr _) => c0

theorem q3_sign {n : ℕ} (d : Fin n → ℤ) (G : Fin n → Fin n → ℤ) (e lS l : Fin n → ℤ)
    (i : Fin n) :
    ∑ j, q3 d G e lS (Sum.inl i) j * l j = (if lS i < 0 then 1 else -1) * l i := by
  simp [q3, ite_mul]

theorem q3_f {n : ℕ} (d : Fin n → ℤ) (G : Fin n → Fin n → ℤ) (e lS l : Fin n → ℤ)
    (f : Unit ⊕ Fin n ⊕ Fin n) (cc : ℤ) :
    ∑ j, q3 d G e lS (Sum.inr (Sum.inl f)) j * l j = cc - ev cc (famL d G lS (emb f)) l := by
  simp [q3, ev, Finset.sum_neg_distrib]

theorem q3_e {n : ℕ} (d : Fin n → ℤ) (G : Fin n → Fin n → ℤ) (e lS l : Fin n → ℤ) (cc : ℤ) :
    ∑ j, q3 d G e lS (Sum.inr (Sum.inr ())) j * l j = cc - ev cc e l := by
  simp [q3, ev, Finset.sum_neg_distrib]

def case2R (n M : ℕ) : ℕ := polyConeBound n (n + (1 + (n + n) + 1)) (2 * M)

def case2M (n M : ℕ) : ℕ := 2 * M + n * (2 * M * case2R n M) + case2R n M

def case2Bound (n M : ℕ) : ℕ :=
  case2R n M + (2 * n + (n + (1 + (n + n) + 1))) *
    (coreBound n (2 * n + (n + (1 + (n + n) + 1))) (case2M n M) * case2R n M)

theorem case_nonneg (hlin : HLin) (hpoly : HPoly) (hgcd : HGcd) {n M : ℕ} (hM : 1 ≤ M)
    (c0 g0 : ℤ) (d e L0 : Fin n → ℤ)
    (G : Fin n → Fin n → ℤ) (hc0 : c0.natAbs ≤ M) (hg0 : g0.natAbs ≤ M)
    (hd : ∀ i, (d i).natAbs ≤ M) (he : ∀ i, (e i).natAbs ≤ M) (hL0 : ∀ i, (L0 i).natAbs ≤ M)
    (hG : ∀ i j, (G i j).natAbs ≤ M) (a r lS : Fin n → ℤ) (s : ℤ)
    (hsat : Sat c0 g0 d e L0 G a r lS s)
    (hall : ∀ f : Unit ⊕ Fin n ⊕ Fin n,
      0 ≤ ev (fam0 g0 d L0 lS (emb f)) (famL d G lS (emb f)) lS) :
    ∃ (a' r' l' : Fin n → ℤ) (s' : ℤ), Sat c0 g0 d e L0 G a' r' l' s' ∧
      ∀ i, (l' i).natAbs ≤ case2Bound n M := by
  obtain ⟨hs, hpos, heq⟩ := hsat
  have hf0 := fam0_emb_bound (M := M) g0 d L0 lS hg0 hL0
  have hfL := famL_bound (M := M) d G lS hd hG
  have hg0nn : 0 ≤ g0 := by
    have := hall (Sum.inl ())
    simp only [emb] at this
    rwa [fam_val_s] at this
  have hterm : ∀ i, 0 ≤ a i * ev (L0 i) (G i) lS - d i * r i := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hpos i
    by_cases hneg : lS i < 0
    · obtain ⟨h4, h5⟩ := neg_zero _ _ _ h1 h2 h3 hneg
      simp [h4, h5]
    · have hA := hall (Sum.inr (Sum.inl i))
      have hC := hall (Sum.inr (Sum.inr i))
      simp only [emb] at hA hC
      rw [fam_val_a, if_neg hneg] at hA
      rw [fam_val_c, if_neg hneg] at hC
      by_cases hdi : 0 < d i
      · nlinarith [mul_nonneg h1 hC, mul_le_mul_of_nonneg_left h3 hdi.le]
      · nlinarith [mul_nonneg h1 hA, mul_nonneg (by omega : 0 ≤ - d i) h2]
  have hBnn : 0 ≤ ev c0 e lS := by
    rw [heq]
    exact add_nonneg (mul_nonneg hg0nn hs) (Finset.sum_nonneg fun i _ => hterm i)
  obtain ⟨b0, u, tS, hlS, hP, hb0, hu⟩ := poly_gen hpoly (M := 2 * M) (nn := n)
    (pp := n + (1 + (n + n) + 1)) (by omega) (by simp) (by simp)
    (q3 d G e lS) (b3 c0 g0 d L0 lS)
    (by
      rintro (i | f | _) j <;> simp only [q3]
      · split_ifs <;> omega
      · rw [Int.natAbs_neg]
        exact hfL _ _
      · have := he j
        omega)
    (by
      rintro (i | f | _) <;> simp only [b3]
      · split_ifs <;> omega
      · have := hf0 f
        omega
      · omega)
    lS
    (by
      rintro (i | f | _)
      · rw [q3_sign]
        simp only [b3]
        split_ifs <;> omega
      · rw [q3_f d G e lS lS f (fam0 g0 d L0 lS (emb f))]
        simp only [b3]
        have := hall f
        omega
      · rw [q3_e d G e lS lS c0]
        simp only [b3]
        omega)
  have hlS' : lS = pt b0 u tS := funext hlS
  have hP' : ∀ (t : Fin (2 * n + (n + (1 + (n + n) + 1))) → ℕ)
      (row : Fin n ⊕ (Unit ⊕ Fin n ⊕ Fin n) ⊕ Unit),
      ∑ j, q3 d G e lS row j * pt b0 u t j ≤ b3 c0 g0 d L0 lS row := hP
  have hR : ∀ j, (b0 j).natAbs ≤ case2R n M := hb0
  have hRu : ∀ k j, (u k j).natAbs ≤ case2R n M := hu
  have hsg : ∀ t i, ¬ lS i < 0 → 0 ≤ pt b0 u t i := by
    intro t i hneg
    have := hP' t (Sum.inl i)
    rw [q3_sign] at this
    simp only [b3, if_neg hneg] at this
    omega
  have hfn : ∀ t f, 0 ≤ ev (fam0 g0 d L0 lS (emb f)) (famL d G lS (emb f)) (pt b0 u t) := by
    intro t f
    have := hP' t (Sum.inr (Sum.inl f))
    rw [q3_f d G e lS _ f (fam0 g0 d L0 lS (emb f))] at this
    simp only [b3] at this
    omega
  have hBn : ∀ t, 0 ≤ ev c0 e (pt b0 u t) := by
    intro t
    have := hP' t (Sum.inr (Sum.inr ()))
    rw [q3_e d G e lS _ c0] at this
    simp only [b3] at this
    omega
  -- core data
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin n → ℤ, ∀ i, cc i = if 0 < d i then d i else - d i :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ A0 : Fin n → ℤ, ∀ i,
      A0 i = ev (fam0 g0 d L0 lS (emb (selF d i))) (famL d G lS (emb (selF d i))) b0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨AL, hAL⟩ : ∃ AL : Fin n → Fin (2 * n + (n + (1 + (n + n) + 1))) → ℤ, ∀ i k,
      AL i k = ∑ j, famL d G lS (emb (selF d i)) j * u k j := ⟨_, fun _ _ => rfl⟩
  obtain ⟨T0, hT0⟩ : ∃ T0 : Fin n → ℤ, ∀ i, T0 i = if lS i < 0 then 0 else b0 i :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨TL, hTL⟩ : ∃ TL : Fin n → Fin (2 * n + (n + (1 + (n + n) + 1))) → ℤ, ∀ i k,
      TL i k = if lS i < 0 then 0 else u k i := ⟨_, fun _ _ => rfl⟩
  obtain ⟨BL, hBL⟩ : ∃ BL : Fin (2 * n + (n + (1 + (n + n) + 1))) → ℤ, ∀ k,
      BL k = ∑ j, e j * u k j := ⟨_, fun _ => rfl⟩
  have hAt : ∀ (t : Fin (2 * n + (n + (1 + (n + n) + 1))) → ℕ) i,
      A0 i + ∑ k, AL i k * (t k : ℤ)
        = ev (fam0 g0 d L0 lS (emb (selF d i))) (famL d G lS (emb (selF d i))) (pt b0 u t) := by
    intro t i
    rw [hA0]
    simp only [hAL]
    exact (ev_pt _ _ _ _ _).symm
  have hTt : ∀ (t : Fin (2 * n + (n + (1 + (n + n) + 1))) → ℕ) i,
      T0 i + ∑ k, TL i k * (t k : ℤ) = if lS i < 0 then 0 else pt b0 u t i := by
    intro t i
    rw [hT0]
    simp only [hTL]
    by_cases hneg : lS i < 0
    · simp [hneg]
    · simp only [if_neg hneg, pt]
      congr 1
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hBt : ∀ (t : Fin (2 * n + (n + (1 + (n + n) + 1))) → ℕ),
      ev c0 e b0 + ∑ k, BL k * (t k : ℤ) = ev c0 e (pt b0 u t) := by
    intro t
    simp only [hBL]
    exact (ev_pt _ _ _ _ _).symm
  have hAnn := fun i => coeffs_nonneg (A0 i) (AL i) (fun t => by rw [hAt]; exact hfn t _)
  have hTnn := fun i => coeffs_nonneg (T0 i) (TL i) (fun t => by
    rw [hTt]
    split_ifs with h
    · exact le_refl _
    · exact hsg t i h)
  have hBnn2 := coeffs_nonneg (ev c0 e b0) BL (fun t => by rw [hBt]; exact hBn t)
  have hM2 : 1 ≤ case2M n M := by
    unfold case2M
    omega
  have hD : CoreData (case2M n M) g0 cc A0 T0 AL TL (ev c0 e b0) BL := by
    have h2 : n * (M * case2R n M) ≤ n * (2 * M * case2R n M) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold case2M
      omega
    · intro i
      have := hd i
      rw [hcc]
      unfold case2M
      split_ifs <;> omega
    · intro i
      have h1 := ev_bound (fam0 g0 d L0 lS (emb (selF d i))) (famL d G lS (emb (selF d i))) b0
        M (2 * M) (case2R n M) (hf0 _) (hfL _) hR
      rw [Fintype.card_fin, ← hA0] at h1
      have := (hAnn i).1
      unfold case2M
      omega
    · intro i
      have h1 := hR i
      have := (hTnn i).1
      have h3 := hT0 i
      unfold case2M
      split_ifs at h3 <;> omega
    · intro i k
      have h1 := natAbs_dot_le (famL d G lS (emb (selF d i))) (u k) (2 * M) (case2R n M)
        (hfL _) (hRu k)
      rw [Fintype.card_fin, ← hAL] at h1
      have := (hAnn i).2 k
      unfold case2M
      omega
    · intro i k
      have h1 := hRu k i
      have := (hTnn i).2 k
      have h3 := hTL i k
      unfold case2M
      split_ifs at h3 <;> omega
    · have h1 := ev_bound c0 e b0 M M (case2R n M) hc0 he hR
      rw [Fintype.card_fin] at h1
      have := hBnn2.1
      unfold case2M
      omega
    · intro k
      have h1 := natAbs_dot_le e (u k) M (case2R n M) he (hRu k)
      rw [Fintype.card_fin, ← hBL] at h1
      have := hBnn2.2 k
      unfold case2M
      omega
  -- the core solution at the given point
  have hcoreS : Core g0 cc A0 T0 AL TL (ev c0 e b0) BL tS (fun i => (a i).toNat)
      (fun i => (if lS i < 0 then 0 else if 0 < d i then a i * lS i - r i else r i).toNat)
      s.toNat := by
    refine ⟨?_, ?_⟩
    · intro i
      obtain ⟨h1, h2, h3⟩ := hpos i
      rw [hTt, ← hlS', Int.toNat_of_nonneg h1]
      by_cases hneg : lS i < 0
      · simp [hneg]
      · simp only [if_neg hneg]
        split_ifs
        · rw [Int.toNat_of_nonneg (by omega)]
          omega
        · rw [Int.toNat_of_nonneg h2]
          exact h3
    · rw [hBt, ← hlS', heq, Int.toNat_of_nonneg hs]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨h1, h2, h3⟩ := hpos i
      rw [hAt, ← hlS', sel_val, hcc, Int.toNat_of_nonneg h1]
      by_cases hneg : lS i < 0
      · obtain ⟨h4, h5⟩ := neg_zero _ _ _ h1 h2 h3 hneg
        simp [hneg, h4, h5]
      · simp only [if_neg hneg]
        by_cases hdi : 0 < d i
        · simp only [if_pos hdi]
          rw [Int.toNat_of_nonneg (by omega)]
          ring
        · simp only [if_neg hdi]
          rw [Int.toNat_of_nonneg h2]
          ring
  obtain ⟨t, a', R, s', ⟨hcap, heq'⟩, htb⟩ :=
    core_main hlin hpoly hgcd hM2 g0 cc A0 T0 AL TL (ev c0 e b0) BL hD tS _ _ _ hcoreS
  have hRz : ∀ i, lS i < 0 → (R i : ℤ) = 0 := by
    intro i hneg
    have := hcap i
    rw [hTt, if_pos hneg, mul_zero] at this
    omega
  refine ⟨fun i => if lS i < 0 then 0 else (a' i : ℤ),
    fun i => if lS i < 0 then 0 else if 0 < d i then (a' i : ℤ) * pt b0 u t i - (R i : ℤ)
      else (R i : ℤ),
    pt b0 u t, (s' : ℤ), ⟨Int.natCast_nonneg _, ?_, ?_⟩, ?_⟩
  · intro i
    dsimp only
    by_cases hneg : lS i < 0
    · simp [hneg]
    · rw [if_neg hneg, if_neg hneg]
      have h1 := hcap i
      rw [hTt, if_neg hneg] at h1
      have h2 := Int.natCast_nonneg (R i)
      refine ⟨Int.natCast_nonneg _, ?_, ?_⟩
      · split_ifs <;> omega
      · split_ifs <;> omega
  · rw [← hBt, heq']
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hAt, sel_val, hcc]
    by_cases hneg : lS i < 0
    · simp [hneg, hRz i hneg]
    · simp only [if_neg hneg]
      by_cases hdi : 0 < d i
      · simp only [if_pos hdi]
        ring
      · simp only [if_neg hdi]
        ring
  · intro i
    exact pt_bound b0 u t (case2R n M) _ hR hRu htb i

theorem ev_neg {κ : Type} [Fintype κ] (c : ℤ) (v l : κ → ℤ) :
    ev (-c) (fun j => - v j) l = - ev c v l := by
  simp only [ev, neg_mul, Finset.sum_neg_distrib]
  ring

theorem fam0_neg {n : ℕ} (g0 : ℤ) (d L0 lS : Fin n → ℤ) (f : Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n) :
    fam0 (-g0) (fun i => - d i) (fun i => - L0 i) lS f = - fam0 g0 d L0 lS f := by
  rcases f with _ | i | i | i <;> simp only [fam0]
  · split_ifs <;> simp
  · split_ifs
    · ring
    · simp
  · split_ifs <;> simp

theorem famL_neg {n : ℕ} (d : Fin n → ℤ) (G : Fin n → Fin n → ℤ) (lS : Fin n → ℤ)
    (f : Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n) :
    famL (fun i => - d i) (fun i j => - G i j) lS f = fun j => - famL d G lS f j := by
  funext j
  rcases f with _ | i | i | i <;> simp only [famL]
  · simp
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs <;> simp
    ring

theorem sat_neg {n : ℕ} (c0 g0 : ℤ) (d e L0 : Fin n → ℤ) (G : Fin n → Fin n → ℤ)
    (a r l : Fin n → ℤ) (s : ℤ) :
    Sat (-c0) (-g0) (fun i => - d i) (fun i => - e i) (fun i => - L0 i) (fun i j => - G i j)
      a r l s ↔ Sat c0 g0 d e L0 G a r l s := by
  unfold Sat
  have h : ∑ i, (a i * ev (-L0 i) (fun j => - G i j) l - - d i * r i)
      = - ∑ i, (a i * ev (L0 i) (G i) l - d i * r i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ev_neg]
    ring
  rw [ev_neg, h]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by linarith⟩

def lBound (n M : ℕ) : ℕ := case1Bound n M + case2Bound n M

def satBound (n M : ℕ) : ℕ := lBound n M + shortBound n M (lBound n M)

theorem sat_bounded (hlin : HLin) (hpoly : HPoly) (hgcd : HGcd) {n M : ℕ} (hM : 1 ≤ M)
    (c0 g0 : ℤ) (d e L0 : Fin n → ℤ)
    (G : Fin n → Fin n → ℤ) (hc0 : c0.natAbs ≤ M) (hg0 : g0.natAbs ≤ M)
    (hd : ∀ i, (d i).natAbs ≤ M) (he : ∀ i, (e i).natAbs ≤ M) (hL0 : ∀ i, (L0 i).natAbs ≤ M)
    (hG : ∀ i j, (G i j).natAbs ≤ M) (a r l : Fin n → ℤ) (s : ℤ)
    (hsat : Sat c0 g0 d e L0 G a r l s) :
    ∃ (a' r' l' : Fin n → ℤ) (s' : ℤ), Sat c0 g0 d e L0 G a' r' l' s' ∧
      (∀ i, (a' i).natAbs ≤ satBound n M ∧ (r' i).natAbs ≤ satBound n M ∧
        (l' i).natAbs ≤ satBound n M) ∧ s'.natAbs ≤ satBound n M := by
  have hstep : ∃ (a' r' l' : Fin n → ℤ) (s' : ℤ), Sat c0 g0 d e L0 G a' r' l' s' ∧
      ∀ i, (l' i).natAbs ≤ lBound n M := by
    by_cases hall : ∀ f : Unit ⊕ Fin n ⊕ Fin n,
        0 ≤ ev (fam0 g0 d L0 l (emb f)) (famL d G l (emb f)) l
    · obtain ⟨a', r', l', s', h1, h2⟩ := case_nonneg hlin hpoly hgcd hM c0 g0 d e L0 G
        hc0 hg0 hd he hL0 hG a r l s hsat hall
      exact ⟨a', r', l', s', h1, fun i => by have := h2 i; unfold lBound; omega⟩
    · by_cases hall' : ∀ f : Unit ⊕ Fin n ⊕ Fin n,
          ev (fam0 g0 d L0 l (emb f)) (famL d G l (emb f)) l ≤ 0
      · obtain ⟨a', r', l', s', h1, h2⟩ := case_nonneg hlin hpoly hgcd hM (-c0) (-g0)
          (fun i => - d i) (fun i => - e i) (fun i => - L0 i) (fun i j => - G i j)
          (by rw [Int.natAbs_neg]; exact hc0) (by rw [Int.natAbs_neg]; exact hg0)
          (fun i => by rw [Int.natAbs_neg]; exact hd i)
          (fun i => by rw [Int.natAbs_neg]; exact he i)
          (fun i => by rw [Int.natAbs_neg]; exact hL0 i)
          (fun i j => by rw [Int.natAbs_neg]; exact hG i j) a r l s
          ((sat_neg c0 g0 d e L0 G a r l s).mpr hsat)
          (fun f => by
            rw [fam0_neg, famL_neg, ev_neg]
            have := hall' f
            omega)
        exact ⟨a', r', l', s', (sat_neg c0 g0 d e L0 G a' r' l' s').mp h1,
          fun i => by have := h2 i; unfold lBound; omega⟩
      · push Not at hall hall'
        obtain ⟨a', r', l', s', h1, h2⟩ := case_mixed hpoly hgcd hM c0 g0 d e L0 G
          hc0 hg0 hd he hL0 hG a r l s hsat hall' hall
        exact ⟨a', r', l', s', h1, fun i => by have := h2 i; unfold lBound; omega⟩
  obtain ⟨a1, r1, l1, s1, hsat1, hl1⟩ := hstep
  obtain ⟨a2, r2, s2, hsat2, hb, hs2⟩ := bounded_ars hlin hM c0 g0 d e L0 G hc0 hg0 hd he hL0
    hG a1 r1 l1 s1 hsat1 hl1
  refine ⟨a2, r2, l1, s2, hsat2, fun i => ?_, ?_⟩
  · have := hb i
    have := hl1 i
    unfold satBound
    omega
  · unfold satBound
    omega

/-! Normalization of the input -/

def coefAt (w : List SignedCoefficient) (i : ℕ) : ℤ := ((w[i]?).map decode).getD 0

theorem coefAt_bound (w : List SignedCoefficient) (M : ℕ) (h : ∀ c ∈ w, (decode c).natAbs ≤ M)
    (i : ℕ) : (coefAt w i).natAbs ≤ M := by
  unfold coefAt
  cases h' : w[i]? with
  | none => simp
  | some c =>
    simp only [Option.map_some, Option.getD_some]
    exact h c (List.mem_of_getElem? h')

theorem dot_eq {n : ℕ} (w : List SignedCoefficient) (v : Fin n → ℤ) :
    dot w v = ∑ i : Fin n, coefAt w i * v i := by
  induction n generalizing w with
  | zero => simp [dot]
  | succ n ih =>
    cases w with
    | nil => simp [dot, coefAt]
    | cons c cs =>
      have h := ih cs (fun i => v i.succ)
      rw [Fin.sum_univ_succ]
      simp only [dot, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons] at h ⊢
      rw [h]
      simp [coefAt]

theorem feas_iff {n : ℕ} (c0 κ : ℤ) (d e γ : Fin n → ℤ) (G : Fin n → Fin n → ℤ)
    (a r l : Fin n → ℤ) (k : ℤ) :
    (c0 + κ * k + ∑ i, d i * r i + ∑ i, e i * l i = ∑ i, a i * (γ i + ∑ j, G i j * l j)) ↔
    ev c0 e l = (-κ) * (k - ∑ i, a i)
      + ∑ i, (a i * ev (γ i - κ) (G i) l - d i * r i) := by
  have h : ∑ i, (a i * ev (γ i - κ) (G i) l - d i * r i)
      = ∑ i, a i * (γ i + ∑ j, G i j * l j) - κ * ∑ i, a i - ∑ i, d i * r i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold ev
    ring
  rw [h]
  unfold ev
  constructor <;> intro h' <;> linarith

def mainWitnessBound (n M : ℕ) : ℕ := (n + 1) * satBound n (2 * M)

theorem feasible_has_bounded_witness
    (hlin : ∀ {p d M : ℕ}, 1 ≤ M →
      ∀ (H : Fin p → Fin d → ℤ) (c : Fin p → ℤ),
        (∀ i j, (H i j).natAbs ≤ M) → (∀ i, (c i).natAbs ≤ M) →
        ∀ (xStar : Fin d → ℕ), (∀ i, ∑ j : Fin d, H i j * (xStar j : ℤ) = c i) →
          ∃ x0 : Fin d → ℕ, (∀ i, ∑ j : Fin d, H i j * (x0 j : ℤ) = c i) ∧
            ∀ j, x0 j ≤ coneResBound d M)
    (hpoly : ∀ {n p M : ℕ}, 1 ≤ M →
      ∀ (Q : Fin p → Fin n → ℤ) (b : Fin p → ℤ),
        (∀ i j, (Q i j).natAbs ≤ M) → (∀ i, (b i).natAbs ≤ M) →
        ∀ (lStar : Fin n → ℤ), (∀ i, ∑ j : Fin n, Q i j * lStar j ≤ b i) →
          ∃ (b0 : Fin n → ℤ) (r : ℕ) (u : Fin r → Fin n → ℤ) (tStar : Fin r → ℕ),
            r ≤ 2 * n + p ∧
            (∀ j, lStar j = b0 j + ∑ k : Fin r, (tStar k : ℤ) * u k j) ∧
            (∀ t : Fin r → ℕ, ∀ i, ∑ j : Fin n, Q i j * (b0 j + ∑ k : Fin r, (t k : ℤ) * u k j) ≤ b i) ∧
            (∀ j, (b0 j).natAbs ≤ polyConeBound n p M) ∧
            (∀ k j, (u k j).natAbs ≤ polyConeBound n p M))
    (hgcd : ∀ {r m M : ℕ}, 1 ≤ M →
      ∀ (A0 : Fin m → ℤ) (LA : Fin m → Fin r → ℤ) (B0 : ℤ) (LB : Fin r → ℤ),
        (∀ i, (A0 i).natAbs ≤ M) → (∀ i j, (LA i j).natAbs ≤ M) →
        B0.natAbs ≤ M → (∀ j, (LB j).natAbs ≤ M) →
        ∀ (tStar : Fin r → ℕ),
          (∀ d : ℤ, (∀ i : Fin m, d ∣ (A0 i + ∑ j : Fin r, LA i j * (tStar j : ℤ))) →
            d ∣ (B0 + ∑ j : Fin r, LB j * (tStar j : ℤ))) →
          ∃ t : Fin r → ℕ,
            (∀ j, t j ≤ affineGcdBound r m M) ∧
            (∀ d : ℤ, (∀ i : Fin m, d ∣ (A0 i + ∑ j : Fin r, LA i j * (t j : ℤ))) →
              d ∣ (B0 + ∑ j : Fin r, LB j * (t j : ℤ))))
    (input : Coefficients) (M : ℕ) (hM : 1 ≤ M)
    (hc0 : (decode input.1).natAbs ≤ M)
    (hck : (decode input.2.1).natAbs ≤ M)
    (hcr : ∀ c ∈ input.2.2.1, (decode c).natAbs ≤ M)
    (hcl : ∀ c ∈ input.2.2.2.1, (decode c).natAbs ≤ M)
    (hrows : ∀ row ∈ input.2.2.2.2, (decode row.1).natAbs ≤ M ∧ ∀ c ∈ row.2, (decode c).natAbs ≤ M)
    (hfeas : Feasible input) :
    ∃ (a r l : Fin input.2.2.2.2.length → ℤ) (k : ℤ),
      (∀ i, (a i).natAbs ≤ mainWitnessBound input.2.2.2.2.length M ∧
            (r i).natAbs ≤ mainWitnessBound input.2.2.2.2.length M ∧
            (l i).natAbs ≤ mainWitnessBound input.2.2.2.2.length M) ∧
      k.natAbs ≤ mainWitnessBound input.2.2.2.2.length M ∧
      (List.ofFn a).sum ≤ k ∧
      (∀ i, 0 ≤ a i ∧ 0 ≤ r i ∧ r i ≤ a i * l i) ∧
      decode input.1 + decode input.2.1 * k + dot input.2.2.1 r + dot input.2.2.2.1 l =
        (List.ofFn fun i : Fin input.2.2.2.2.length =>
          let row := input.2.2.2.2.get i
          a i * (decode row.1 + dot row.2 l)).sum := by
  obtain ⟨c0p, kp, rW, lW, rows⟩ := input
  obtain ⟨a, r, l, k, hk, hpos, heq⟩ := hfeas
  simp only [dot_eq, List.sum_ofFn] at hk heq ⊢
  rw [feas_iff] at heq
  have hc0' : (decode c0p).natAbs ≤ M := hc0
  have hck' : (decode kp).natAbs ≤ M := hck
  have hrow : ∀ i : Fin rows.length, (decode (rows.get i).1).natAbs ≤ M ∧
      ∀ j : ℕ, (coefAt (rows.get i).2 j).natAbs ≤ M := fun i =>
    ⟨(hrows _ (List.get_mem rows i)).1,
      coefAt_bound _ M (hrows _ (List.get_mem rows i)).2⟩
  obtain ⟨a', r', l', s', ⟨hs', hpos', heq'⟩, hb, hsb⟩ :=
    sat_bounded hlin hpoly hgcd (M := 2 * M) (by omega) (decode c0p) (- decode kp)
      (fun i => coefAt rW i) (fun i => coefAt lW i)
      (fun i => decode (rows.get i).1 - decode kp) (fun i j => coefAt (rows.get i).2 j)
      (by omega) (by omega)
      (fun i => by have := coefAt_bound rW M hcr i; omega)
      (fun i => by have := coefAt_bound lW M hcl i; omega)
      (fun i => by have := (hrow i).1; omega)
      (fun i j => by have := (hrow i).2 j; omega)
      a r l (k - ∑ i, a i) ⟨by omega, hpos, heq⟩
  have hsum : (∑ i, a' i).natAbs ≤ rows.length * satBound rows.length (2 * M) := by
    have := natAbs_sum_le_card a' (satBound rows.length (2 * M)) (fun i => (hb i).1)
    rwa [Fintype.card_fin] at this
  have hle : satBound rows.length (2 * M) ≤ mainWitnessBound rows.length M :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨a', r', l', ∑ i, a' i + s', fun i => ?_, ?_, ?_, hpos', ?_⟩
  · have := hb i
    omega
  · have h1 := Int.natAbs_add_le (∑ i, a' i) s'
    have h2 : mainWitnessBound rows.length M
        = rows.length * satBound rows.length (2 * M) + satBound rows.length (2 * M) := by
      unfold mainWitnessBound
      ring
    omega
  · omega
  · rw [feas_iff, add_sub_cancel_left]
    exact heq'

end Mo156457.Part3

namespace Mo156457.Final

open Mo156457.Part1 Mo156457.Part3

private theorem primrec_coneResBound_comp {α : Type*} [Primcodable α]
    {fd fM : α → ℕ} (hd : Primrec fd) (hM : Primrec fM) :
    Primrec (fun a => Mo156457.Part3.coneResBound (fd a) (fM a)) := by
  unfold Mo156457.Part3.coneResBound
  have hd1 : Primrec (fun a => fd a + 1) := Primrec.nat_add.comp hd (Primrec.const 1)
  have hd2 : Primrec (fun a => fd a + 2) := Primrec.nat_add.comp hd (Primrec.const 2)
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp hd2 (primrec_factorial.comp hd1))
    (primrec_pow.comp hM hd1)

private theorem primrec_polyConeBound_comp {α : Type*} [Primcodable α]
    {fn fp fM : α → ℕ} (hn : Primrec fn) (hp : Primrec fp) (hM : Primrec fM) :
    Primrec (fun a => Mo156457.Part3.polyConeBound (fn a) (fp a) (fM a)) := by
  unfold Mo156457.Part3.polyConeBound
  exact primrec_coneResBound_comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hn) hp) hM

private theorem primrec_affineGcdBound_comp {α : Type*} [Primcodable α]
    {fr fm fM : α → ℕ} (hr : Primrec fr) (hm : Primrec fm) (hM : Primrec fM) :
    Primrec (fun a => Mo156457.Part3.affineGcdBound (fr a) (fm a) (fM a)) := by
  unfold Mo156457.Part3.affineGcdBound
  have hadd := @Primrec.nat_add
  have hmul := @Primrec.nat_mul
  have hM2 : Primrec (fun a => fM a * fM a) := hmul.comp hM hM
  have h2M2 : Primrec (fun a => 2 * (fM a * fM a)) := hmul.comp (Primrec.const 2) hM2
  have hr1 : Primrec (fun a => fr a + 1) := hadd.comp hr (Primrec.const 1)
  have hr2 : Primrec (fun a => fr a + 2) := hadd.comp hr (Primrec.const 2)
  have hrf : Primrec (fun a => (fr a + 1).factorial) := primrec_factorial.comp hr1
  have hr2f : Primrec (fun a => (fr a + 2) * (fr a + 1).factorial) := hmul.comp hr2 hrf
  have hM1 : Primrec (fun a => fM a + 1) := hadd.comp hM (Primrec.const 1)
  have ht1 : Primrec (fun a => (fr a + 2) * (fr a + 1).factorial * fM a ^ (fr a + 1)) :=
    hmul.comp hr2f (primrec_pow.comp hM hr1)
  have hrM2 : Primrec (fun a => fr a * (fM a * fM a)) := hmul.comp hr hM2
  have h2rM2 : Primrec (fun a => 2 * (fr a * (fM a * fM a))) := hmul.comp (Primrec.const 2) hrM2
  have htermA : Primrec (fun a => (fM a + fr a * (fM a * (2 * (fr a * (fM a * fM a))))) * fM a) :=
    hmul.comp (hadd.comp hM (hmul.comp hr (hmul.comp hM h2rM2))) hM
  have hbase2 : Primrec (fun a => fM a + (2 * (fM a * fM a) + 2 * fM a) * fM a) :=
    hadd.comp hM (hmul.comp (hadd.comp h2M2 (hmul.comp (Primrec.const 2) hM)) hM)
  have htermB : Primrec (fun a =>
      (fr a + 2) * (fr a + 1).factorial * (fM a + (2 * (fM a * fM a) + 2 * fM a) * fM a) ^ (fr a + 1)) :=
    hmul.comp hr2f (primrec_pow.comp hbase2 hr1)
  have hP : Primrec (fun a => (fM a * (2 * (fM a * fM a))) ^ (fM a + 1)) :=
    primrec_pow.comp (hmul.comp hM h2M2) hM1
  have h2P : Primrec (fun a => 2 * (fM a * (2 * (fM a * fM a))) ^ (fM a + 1)) :=
    hmul.comp (Primrec.const 2) hP
  have htermC : Primrec (fun a =>
      (2 * ((fM a + fr a * (fM a * (2 * (fM a * (2 * (fM a * fM a))) ^ (fM a + 1)))) * fM a)) *
        (fM a * (2 * (fM a * fM a))) ^ (fM a + 1)) :=
    hmul.comp
      (hmul.comp (Primrec.const 2) (hmul.comp (hadd.comp hM (hmul.comp hr (hmul.comp hM h2P))) hM))
      hP
  exact hadd.comp
    (hadd.comp
      (hadd.comp (hadd.comp (hadd.comp hm ht1) hM) h2M2)
      (hadd.comp (hadd.comp h2rM2 htermA) htermB))
    (hadd.comp h2P htermC)

private theorem primrec_shortBound_comp {α : Type*} [Primcodable α]
    {fn fM fL : α → ℕ} (hn : Primrec fn) (hM : Primrec fM) (hL : Primrec fL) :
    Primrec (fun a => shortBound (fn a) (fM a) (fL a)) := by
  unfold shortBound
  exact primrec_coneResBound_comp
    (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_add.comp hn (Primrec.nat_add.comp hn hn)))
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp hM (Primrec.nat_mul.comp hn (Primrec.nat_mul.comp hM hL))) hL)

private theorem primrec_case1R_comp {α : Type*} [Primcodable α]
    {fn fM : α → ℕ} (hn : Primrec fn) (hM : Primrec fM) :
    Primrec (fun a => case1R (fn a) (fM a)) := by
  unfold case1R
  exact primrec_polyConeBound_comp hn
    (Primrec.nat_add.comp hn (Primrec.const (1 + 1)))
    (Primrec.nat_mul.comp (Primrec.const 2) hM)

private theorem primrec_case1Bound_comp {α : Type*} [Primcodable α]
    {fn fM : α → ℕ} (hn : Primrec fn) (hM : Primrec fM) :
    Primrec (fun a => case1Bound (fn a) (fM a)) := by
  unfold case1Bound
  have hR := primrec_case1R_comp hn hM
  have h2M : Primrec (fun a => 2 * fM a) := Primrec.nat_mul.comp (Primrec.const 2) hM
  have hr : Primrec (fun a => 2 * fn a + (fn a + (1 + 1))) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hn)
      (Primrec.nat_add.comp hn (Primrec.const (1 + 1)))
  have hm : Primrec (fun a => 1 + (fn a + (fn a + fn a))) :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_add.comp hn (Primrec.nat_add.comp hn hn))
  have hM1 : Primrec (fun a => 2 * fM a + fn a * (2 * fM a * case1R (fn a) (fM a))) :=
    Primrec.nat_add.comp h2M (Primrec.nat_mul.comp hn (Primrec.nat_mul.comp h2M hR))
  exact Primrec.nat_add.comp hR
    (Primrec.nat_mul.comp hr (Primrec.nat_mul.comp (primrec_affineGcdBound_comp hr hm hM1) hR))

private theorem primrec_linBound_comp {α : Type*} [Primcodable α]
    {fn fr fM2 fAbd : α → ℕ} (hn : Primrec fn) (hr : Primrec fr)
    (hM2 : Primrec fM2) (hAbd : Primrec fAbd) :
    Primrec (fun a => linBound (fn a) (fr a) (fM2 a) (fAbd a)) := by
  unfold linBound
  exact primrec_coneResBound_comp
    (Primrec.nat_add.comp hr
      (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_add.comp hn (Primrec.nat_add.comp hn hn))))
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp hM2
        (Primrec.nat_mul.comp (Primrec.nat_add.comp hn (Primrec.const 1)) (Primrec.nat_mul.comp hAbd hM2)))
      hAbd)

private theorem primrec_core2Rp_comp {α : Type*} [Primcodable α]
    {fn fM2 : α → ℕ} (hn : Primrec fn) (hM2 : Primrec fM2) :
    Primrec (fun a => core2Rp (fn a) (fM2 a)) := by
  unfold core2Rp
  exact primrec_polyConeBound_comp
    (Primrec.nat_add.comp hn hn)
    (Primrec.nat_add.comp hn (Primrec.nat_add.comp hn (Primrec.nat_add.comp hn (Primrec.nat_add.comp hn (Primrec.const (1 + 1))))))
    (Primrec.nat_add.comp (Primrec.nat_add.comp hM2 (Primrec.nat_mul.comp hM2 hM2)) (Primrec.const 1))

private theorem primrec_abd2_comp {α : Type*} [Primcodable α]
    {fn fr fM2 : α → ℕ} (hn : Primrec fn) (hr : Primrec fr) (hM2 : Primrec fM2) :
    Primrec (fun a => abd2 (fn a) (fr a) (fM2 a)) := by
  unfold abd2
  have hRp := primrec_core2Rp_comp hn hM2
  have hnn : Primrec (fun a => fn a + fn a) := Primrec.nat_add.comp hn hn
  have hrp : Primrec (fun a => 2 * (fn a + fn a) + (fn a + (fn a + (fn a + (fn a + (1 + 1)))))) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hnn)
      (Primrec.nat_add.comp hn (Primrec.nat_add.comp hn (Primrec.nat_add.comp hn (Primrec.nat_add.comp hn (Primrec.const (1 + 1))))))
  have hm : Primrec (fun a => 1 + (fr a + fn a)) :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_add.comp hr hn)
  have hM3 : Primrec (fun a => fM2 a + (fn a + fn a) * (fM2 a * core2Rp (fn a) (fM2 a))) :=
    Primrec.nat_add.comp hM2 (Primrec.nat_mul.comp hnn (Primrec.nat_mul.comp hM2 hRp))
  exact Primrec.nat_add.comp hRp
    (Primrec.nat_mul.comp hrp (Primrec.nat_mul.comp (primrec_affineGcdBound_comp hrp hm hM3) hRp))

private theorem primrec_coreBound_comp {α : Type*} [Primcodable α]
    {fn fr fM2 : α → ℕ} (hn : Primrec fn) (hr : Primrec fr) (hM2 : Primrec fM2) :
    Primrec (fun a => coreBound (fn a) (fr a) (fM2 a)) := by
  unfold coreBound
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp hM2 (primrec_linBound_comp hn hr hM2 hM2))
    (primrec_linBound_comp hn hr hM2 (primrec_abd2_comp hn hr hM2))

private theorem primrec_case2R_comp {α : Type*} [Primcodable α]
    {fn fM : α → ℕ} (hn : Primrec fn) (hM : Primrec fM) :
    Primrec (fun a => case2R (fn a) (fM a)) := by
  unfold case2R
  exact primrec_polyConeBound_comp hn
    (Primrec.nat_add.comp hn
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_add.comp hn hn)) (Primrec.const 1)))
    (Primrec.nat_mul.comp (Primrec.const 2) hM)

private theorem primrec_case2M_comp {α : Type*} [Primcodable α]
    {fn fM : α → ℕ} (hn : Primrec fn) (hM : Primrec fM) :
    Primrec (fun a => case2M (fn a) (fM a)) := by
  unfold case2M
  have hR := primrec_case2R_comp hn hM
  have h2M : Primrec (fun a => 2 * fM a) := Primrec.nat_mul.comp (Primrec.const 2) hM
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp h2M (Primrec.nat_mul.comp hn (Primrec.nat_mul.comp h2M hR))) hR

private theorem primrec_case2Bound_comp {α : Type*} [Primcodable α]
    {fn fM : α → ℕ} (hn : Primrec fn) (hM : Primrec fM) :
    Primrec (fun a => case2Bound (fn a) (fM a)) := by
  unfold case2Bound
  have hR := primrec_case2R_comp hn hM
  have hM2 := primrec_case2M_comp hn hM
  have hr : Primrec (fun a => 2 * fn a + (fn a + (1 + (fn a + fn a) + 1))) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hn)
      (Primrec.nat_add.comp hn
        (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_add.comp hn hn)) (Primrec.const 1)))
  exact Primrec.nat_add.comp hR
    (Primrec.nat_mul.comp hr (Primrec.nat_mul.comp (primrec_coreBound_comp hn hr hM2) hR))

private theorem primrec_lBound_comp {α : Type*} [Primcodable α]
    {fn fM : α → ℕ} (hn : Primrec fn) (hM : Primrec fM) :
    Primrec (fun a => lBound (fn a) (fM a)) := by
  unfold lBound
  exact Primrec.nat_add.comp (primrec_case1Bound_comp hn hM) (primrec_case2Bound_comp hn hM)

private theorem primrec_satBound_comp {α : Type*} [Primcodable α]
    {fn fM : α → ℕ} (hn : Primrec fn) (hM : Primrec fM) :
    Primrec (fun a => satBound (fn a) (fM a)) := by
  unfold satBound
  have hL := primrec_lBound_comp hn hM
  exact Primrec.nat_add.comp hL (primrec_shortBound_comp hn hM hL)

theorem primrec_B :
    Primrec (fun input : OMA.S_mo_156457.Coefficients =>
      mainWitnessBound (inputDim input) (inputMaxCoeff input)) := by
  unfold mainWitnessBound
  exact Primrec.nat_mul.comp
    (Primrec.nat_add.comp primrec_inputDim (Primrec.const 1))
    (primrec_satBound_comp primrec_inputDim
      (Primrec.nat_mul.comp (Primrec.const 2) primrec_inputMaxCoeff))

end Mo156457.Final

theorem OMA.solution : type_of% @OMA.S_mo_156457.main :=
  Mo156457.Part1.computablePred_feasible_of_primrec_bound
    (fun input => Mo156457.Part3.mainWitnessBound
      (Mo156457.Part1.inputDim input) (Mo156457.Part1.inputMaxCoeff input))
    Mo156457.Final.primrec_B
    (fun input hfeas =>
      Mo156457.Part3.feasible_has_bounded_witness
        (fun hM H c hH hc xStar hsol => Mo156457.Part1.integer_linear_bounded_sol hM H c hH hc xStar hsol)
        (fun hM Q b hQ hb lStar hsol => Mo156457.Part1.polyhedron_cone_decomp hM Q b hQ hb lStar hsol)
        (fun hM A0 LA B0 LB hA0 hLA hB0 hLB tStar hdiv =>
          Mo156457.Part2.affine_gcd_bounded
            (fun hM' H' c' hH' hc' xS' hS' => Mo156457.Part1.integer_linear_bounded_sol hM' H' c' hH' hc' xS' hS')
            hM A0 LA B0 LB hA0 hLA hB0 hLB tStar hdiv)
        input (Mo156457.Part1.inputMaxCoeff input)
        (Mo156457.Part1.one_le_inputMaxCoeff input)
        (Mo156457.Part1.coeffAbs_const_le input)
        (Mo156457.Part1.coeffAbs_kWeight_le input)
        (fun _ hc => Mo156457.Part1.coeffAbs_rWeights_le input hc)
        (fun _ hc => Mo156457.Part1.coeffAbs_lWeights_le input hc)
        (fun _ hrow => Mo156457.Part1.coeffAbs_rows_le input hrow)
        hfeas)
