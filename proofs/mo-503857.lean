import OMAStatements.S_mo_503857
import Mathlib

/-!
Proof of mo-503857. Key steps: the edge matrix is the incidence matrix times the anchor matrix;
connectivity gives an integer left inverse, so the incidence determinant is a unit; a minimum
spanning tree minimises the product of lengths by an exchange argument read off a nonzero
term of the Leibniz expansion; the regular tetrahedron shows that the path tree (a minimum tree)
has worse amplification than the star tree.
-/

namespace OMA503857Aux

open Matrix OMA.S_mo_503857

variable {n : ℕ}

lemma action_apply (A : Square n) (x : Point n) (i : Fin n) :
    (action A x) i = ∑ j, A i j * x j := rfl

lemma action_mul (A B : Square n) (x : Point n) : action (A * B) x = action A (action B x) := by
  ext i
  simp only [action_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

lemma action_one (x : Point n) : action (1 : Square n) x = x := by
  ext i
  simp [action_apply, Matrix.one_apply]

lemma sum_succ_ind (h : Fin (n+1) → ℝ) (u : Fin (n+1)) :
    ∑ k : Fin n, (if u = k.succ then (1:ℝ) else 0) * (h k.succ - h 0) = h u - h 0 := by
  rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨k, rfl⟩
  · simp [(Fin.succ_ne_zero _).symm]
  · simp [Fin.succ_inj]

def incZ (E : Edges n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (if (E i).2 = j.succ then 1 else 0) - (if (E i).1 = j.succ then 1 else 0)

lemma inc_mul (E : Edges n) (h : Fin (n+1) → ℝ) (i : Fin n) :
    ∑ k, ((incZ E).map (Int.cast : ℤ → ℝ)) i k * (h k.succ - h 0) = h (E i).2 - h (E i).1 := by
  have h1 := sum_succ_ind h (E i).2
  have h2 := sum_succ_ind h (E i).1
  simp only [Matrix.map_apply, incZ]
  rw [show h (E i).2 - h (E i).1 = (h (E i).2 - h 0) - (h (E i).1 - h 0) by ring, ← h1, ← h2,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs <;> simp

lemma rows_eq (v : Vertices n) (E : Edges n) :
    rows v E = (incZ E).map (Int.cast : ℤ → ℝ) * anchor v := by
  ext i j
  rw [Matrix.mul_apply]
  exact (inc_mul E (fun u => v u j) i).symm

/-- integer coefficients expressing vertex differences along edges -/
def IntComb (v : Vertices n) (E : Edges n) (a b : Fin (n+1)) : Prop :=
  ∃ c : Fin n → ℤ, ∀ j, v b j - v a j = ∑ i, (c i : ℝ) * rows v E i j

lemma intComb_of_eqv (v : Vertices n) (E : Edges n) {a b : Fin (n+1)}
    (h : Relation.EqvGen (edgeStep E) a b) : IntComb v E a b := by
  induction h with
  | rel a b hab =>
    obtain ⟨i, h1, h2⟩ := hab
    refine ⟨Pi.single i 1, fun j => ?_⟩
    simp [Pi.single_apply, rows, h1, h2]
  | refl a => exact ⟨0, fun j => by simp⟩
  | symm a b _ ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨-c, fun j => ?_⟩
    have := hc j
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    linarith
  | trans a b d _ _ ih1 ih2 =>
    obtain ⟨c1, hc1⟩ := ih1
    obtain ⟨c2, hc2⟩ := ih2
    refine ⟨c1 + c2, fun j => ?_⟩
    have := hc1 j
    have := hc2 j
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    linarith

lemma det_cast (M : Matrix (Fin n) (Fin n) ℤ) : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) := by
  have := (Int.castRingHom ℝ).map_det M
  simpa using this.symm

lemma map_mul_cast (M N : Matrix (Fin n) (Fin n) ℤ) :
    (M * N).map (Int.cast : ℤ → ℝ) = M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply]

lemma det_rows_conn (v : Vertices n) (E : Edges n) (hE : edgeConnected E) :
    |(rows v E).det| = |(anchor v).det| := by
  classical
  have hc : ∀ i : Fin n, IntComb v E 0 i.succ := fun i => intComb_of_eqv v E (hE i.succ)
  choose c hc using hc
  let M' : Matrix (Fin n) (Fin n) ℤ := fun i k => c i k
  have hA : anchor v = M'.map (Int.cast : ℤ → ℝ) * rows v E := by
    ext i j
    rw [Matrix.mul_apply]
    exact hc i j
  by_cases hdet : (anchor v).det = 0
  · have : (rows v E).det = 0 := by
      rw [rows_eq, Matrix.det_mul, hdet, mul_zero]
    rw [this, hdet]
  have hu : IsUnit (anchor v) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have hprod : (M' * incZ E).map (Int.cast : ℤ → ℝ) = 1 := by
    rw [map_mul_cast]
    have h3 : anchor v = (M'.map (Int.cast : ℤ → ℝ) * (incZ E).map (Int.cast : ℤ → ℝ)) * anchor v := by
      rw [Matrix.mul_assoc, ← rows_eq, ← hA]
    have h4 := congrArg (fun X => X * (anchor v)⁻¹) h3
    simp only [Matrix.mul_assoc] at h4
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.mul_one] at h4
    exact h4.symm
  have hdetZ : (M' * incZ E).det = 1 := by
    have := congrArg Matrix.det hprod
    rw [det_cast, Matrix.det_one] at this
    exact_mod_cast this
  rw [Matrix.det_mul] at hdetZ
  have hinc : (incZ E).det = 1 ∨ (incZ E).det = -1 := Int.eq_one_or_neg_one_of_mul_eq_one' hdetZ |>.elim
    (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  rw [rows_eq, Matrix.det_mul, abs_mul]
  rw [det_cast]
  rcases hinc with h | h <;> simp [h]

lemma det_rows_not_conn (v : Vertices n) (E : Edges n) (hE : ¬ edgeConnected E) :
    (rows v E).det = 0 := by
  classical
  obtain ⟨u, hu⟩ := not_forall.1 hE
  let g : Fin (n+1) → ℝ := fun w => if Relation.EqvGen (edgeStep E) 0 w then 0 else 1
  have hg0 : g 0 = 0 := by simp [g, Relation.EqvGen.refl]
  have hstep : ∀ i, g (E i).2 = g (E i).1 := by
    intro i
    have hr : Relation.EqvGen (edgeStep E) (E i).1 (E i).2 := Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩
    have : Relation.EqvGen (edgeStep E) 0 (E i).2 ↔ Relation.EqvGen (edgeStep E) 0 (E i).1 :=
      ⟨fun h => h.trans _ _ _ hr.symm, fun h => h.trans _ _ _ hr⟩
    simp only [g, this]
  rw [rows_eq, Matrix.det_mul]
  have : ((incZ E).map (Int.cast : ℤ → ℝ)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun k => g k.succ - g 0, ?_, ?_⟩
    · rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨k, rfl⟩
      · exact absurd (Relation.EqvGen.refl _) hu
      · intro h0
        have := congrFun h0 k
        simp [g, hu, hg0] at this
    · ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [inc_mul E g i, hstep, sub_self]
  rw [this, zero_mul]

end OMA503857Aux

namespace OMA503857Aux

open Matrix OMA.S_mo_503857

variable {n : ℕ}

lemma len_nonneg (v : Vertices n) (E : Edges n) (i : Fin n) : 0 ≤ edgeLength v E i := norm_nonneg _

lemma len_eq_zero (v : Vertices n) (E : Edges n) (i : Fin n) (h : edgeLength v E i = 0) :
    ∀ j, rows v E i j = 0 := by
  intro j
  have h' : (WithLp.toLp 2 (rows v E i) : Point n) = 0 := norm_eq_zero.1 h
  have := congrArg (fun p : Point n => p j) h'
  simpa using this

lemma ndet_eq (v : Vertices n) (E : Edges n) :
    (normalized v E).det = (∏ i, (edgeLength v E i)⁻¹) * (rows v E).det := by
  rw [normalized, Matrix.det_mul, Matrix.det_diagonal]

lemma rows_det_ne_of_conn (v : Vertices n) (E : Edges n) (hA : (anchor v).det ≠ 0)
    (hE : edgeConnected E) : (rows v E).det ≠ 0 := by
  intro h
  have := det_rows_conn v E hE
  rw [h, abs_zero] at this
  exact hA (abs_eq_zero.1 this.symm)

lemma len_pos (v : Vertices n) (E : Edges n) (hR : (rows v E).det ≠ 0) (i : Fin n) :
    0 < edgeLength v E i := by
  rcases (len_nonneg v E i).lt_or_eq with h | h
  · exact h
  · exact absurd (Matrix.det_eq_zero_of_row_eq_zero i (len_eq_zero v E i h.symm)) hR

lemma ndet_ne_iff (v : Vertices n) (E : Edges n) (hA : (anchor v).det ≠ 0) :
    (normalized v E).det ≠ 0 ↔ edgeConnected E := by
  constructor
  · intro h
    by_contra hE
    exact h (by rw [ndet_eq, det_rows_not_conn v E hE, mul_zero])
  · intro hE
    have hR := rows_det_ne_of_conn v E hA hE
    rw [ndet_eq]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 (fun i _ => inv_ne_zero (len_pos v E hR i).ne')) hR

lemma rows_det_ne_of_ndet (v : Vertices n) (E : Edges n) (h : (normalized v E).det ≠ 0) :
    (rows v E).det ≠ 0 := by
  intro h'
  exact h (by rw [ndet_eq, h', mul_zero])

lemma abs_ndet (v : Vertices n) (E : Edges n) (hA : (anchor v).det ≠ 0) (hE : edgeConnected E) :
    |(normalized v E).det| = |(anchor v).det| / ∏ i, edgeLength v E i := by
  rw [ndet_eq, abs_mul, det_rows_conn v E hE, Finset.prod_inv_distrib, abs_inv,
    abs_of_nonneg (Finset.prod_nonneg (fun i _ => len_nonneg v E i))]
  ring

lemma normalized_apply (v : Vertices n) (E : Edges n) (i j : Fin n) :
    normalized v E i j = (edgeLength v E i)⁻¹ * rows v E i j := by
  simp [normalized, Matrix.diagonal_mul]

lemma sqdist_sub (x : Point n) (p q : Point n) :
    sqdist x p - sqdist x q = 2 * ∑ j, (q j - p j) * x j - ((∑ j, (q j)^2) - ∑ j, (p j)^2) := by
  simp only [sqdist, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => by ring)

lemma edge_eq_iff (v : Vertices n) (E : Edges n) (x : Point n) (i : Fin n)
    (hl : edgeLength v E i ≠ 0) :
    (action (normalized v E) x) i = (rhs v E) i ↔
      sqdist x (v (E i).1) = sqdist x (v (E i).2) := by
  rw [action_apply]
  simp only [normalized_apply, rhs, rows, PiLp.toLp_apply]
  rw [← sub_eq_zero (a := sqdist x _), sqdist_sub]
  have hS : ∑ j, (edgeLength v E i)⁻¹ * (v (E i).2 j - v (E i).1 j) * x j =
      (edgeLength v E i)⁻¹ * ∑ j, (v (E i).2 j - v (E i).1 j) * x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hS]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    field_simp
    linarith

lemma equid_iff (v : Vertices n) (E : Edges n) (hA : (anchor v).det ≠ 0) (hE : edgeConnected E)
    (x : Point n) : Equidistant v x ↔ action (normalized v E) x = rhs v E := by
  have hR := rows_det_ne_of_conn v E hA hE
  constructor
  · intro h
    ext i
    exact (edge_eq_iff v E x i (len_pos v E hR i).ne').2 (h _ _)
  · intro h
    have hed : ∀ i, sqdist x (v (E i).1) = sqdist x (v (E i).2) := fun i =>
      (edge_eq_iff v E x i (len_pos v E hR i).ne').1 (by rw [h])
    have key0 : ∀ a b, Relation.EqvGen (edgeStep E) a b → sqdist x (v a) = sqdist x (v b) := by
      intro a b hg
      induction hg with
      | rel a b hab =>
        obtain ⟨i, h1, h2⟩ := hab
        rw [← h1, ← h2]; exact hed i
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b d _ _ ih1 ih2 => exact ih1.trans ih2
    have key : ∀ u, sqdist x (v 0) = sqdist x (v u) := fun u => key0 _ _ (hE u)
    intro i j
    rw [← key i, ← key j]

lemma ndet_unit (v : Vertices n) (E : Edges n) (hA : (anchor v).det ≠ 0) (hE : edgeConnected E) :
    IsUnit (normalized v E).det := isUnit_iff_ne_zero.2 ((ndet_ne_iff v E hA).2 hE)

lemma act_inv_act (A : Square n) (hA : IsUnit A.det) (x : Point n) :
    action A⁻¹ (action A x) = x := by
  rw [← action_mul, Matrix.nonsing_inv_mul _ hA, action_one]

lemma act_act_inv (A : Square n) (hA : IsUnit A.det) (x : Point n) :
    action A (action A⁻¹ x) = x := by
  rw [← action_mul, Matrix.mul_nonsing_inv _ hA, action_one]

lemma equid_iff' (v : Vertices n) (E : Edges n) (hA : (anchor v).det ≠ 0) (hE : edgeConnected E)
    (x : Point n) : Equidistant v x ↔ x = action (normalized v E)⁻¹ (rhs v E) := by
  rw [equid_iff v E hA hE]
  have hu := ndet_unit v E hA hE
  constructor
  · intro h; rw [← h, act_inv_act _ hu]
  · intro h; rw [h, act_act_inv _ hu]

end OMA503857Aux

namespace OMA503857Aux

open Matrix OMA.S_mo_503857

variable {n : ℕ}

def starE : Edges n := fun i => (0, i.succ)

lemma starE_conn : edgeConnected (starE (n := n)) := by
  intro u
  rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨k, rfl⟩
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ ⟨k, rfl, rfl⟩

lemma exists_min (f : Edges n → ℝ) : ∃ E, edgeConnected E ∧ ∀ F, edgeConnected F → f E ≤ f F := by
  classical
  obtain ⟨E, hE, hmin⟩ := (Finset.univ.filter edgeConnected).exists_min_image f
    ⟨starE, by simp [starE_conn]⟩
  exact ⟨E, (Finset.mem_filter.1 hE).2, fun F hF => hmin F (by simp [hF])⟩

lemma mst_prod (v : Vertices n) (E : Edges n) (hA : (anchor v).det ≠ 0) (hMin : MinimumTree v E)
    (F : Edges n) (hF : edgeConnected F) :
    ∏ i, edgeLength v E i ≤ ∏ i, edgeLength v F i := by
  classical
  have hRE := rows_det_ne_of_conn v E hA hMin.1
  have hRF := rows_det_ne_of_conn v F hA hF
  have huE : IsUnit (rows v E).det := isUnit_iff_ne_zero.2 hRE
  set C := rows v F * (rows v E)⁻¹ with hCdef
  have hC : rows v F = C * rows v E := by
    rw [hCdef, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huE, Matrix.mul_one]
  have hCdet : C.det ≠ 0 := by
    intro h; apply hRF; rw [hC, Matrix.det_mul, h, zero_mul]
  rw [Matrix.det_apply] at hCdet
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hCdet
  have hσ' : ∀ i, C (σ i) i ≠ 0 := by
    intro i h; apply hσ
    rw [Finset.prod_eq_zero (f := fun j => C (σ j) j) (Finset.mem_univ i) h, smul_zero]
  have hle : ∀ e, edgeLength v E e ≤ edgeLength v F (σ e) := by
    intro e
    set E' := Function.update E e (F (σ e)) with hE'
    have hrow : ∀ j, rows v F (σ e) j = (∑ k, C (σ e) k • rows v E k) j := by
      intro j
      rw [hC, Matrix.mul_apply, Finset.sum_apply]
      rfl
    have hrows : rows v E' = (rows v E).updateRow e (∑ k, C (σ e) k • rows v E k) := by
      ext i j
      by_cases hi : i = e
      · subst hi
        rw [Matrix.updateRow_self, ← hrow]
        simp [rows, E']
      · rw [Matrix.updateRow_ne hi]
        simp [rows, E', Function.update_of_ne hi]
    have hdet' : (rows v E').det ≠ 0 := by
      rw [hrows, Matrix.det_updateRow_sum, smul_eq_mul]
      exact mul_ne_zero (hσ' e) hRE
    have hconn : edgeConnected E' := by
      by_contra h; exact hdet' (det_rows_not_conn v E' h)
    have hsum := hMin.2 E' hconn
    have hrowsE' : ∀ i', rows v E' i' = if i' = e then rows v F (σ e) else rows v E i' := by
      intro i'
      funext j
      by_cases h : i' = e
      · subst h; simp [rows, E']
      · simp [rows, E', h]
    have hlen : edgeLength v E' = Function.update (edgeLength v E) e (edgeLength v F (σ e)) := by
      funext i
      by_cases hi : i = e
      · subst hi
        simp only [edgeLength, Function.update_self, hrowsE', if_true]
      · simp only [edgeLength, Function.update_of_ne hi, hrowsE', hi, if_false]
    rw [hlen, Finset.sum_update_of_mem (Finset.mem_univ e), Finset.sdiff_singleton_eq_erase,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)] at hsum
    linarith
  calc ∏ e, edgeLength v E e ≤ ∏ e, edgeLength v F (σ e) :=
        Finset.prod_le_prod (fun i _ => len_nonneg v E i) (fun i _ => hle i)
    _ = ∏ i, edgeLength v F i := Equiv.prod_comp σ _

lemma mst_det (v : Vertices n) (E : Edges n) (hA : (anchor v).det ≠ 0) (hMin : MinimumTree v E)
    (F : Edges n) : |(normalized v F).det| ≤ |(normalized v E).det| := by
  by_cases hF : edgeConnected F
  · rw [abs_ndet v F hA hF, abs_ndet v E hA hMin.1]
    have hRE := rows_det_ne_of_conn v E hA hMin.1
    exact div_le_div_of_nonneg_left (abs_nonneg _)
      (Finset.prod_pos (fun i _ => len_pos v E hRE i)) (mst_prod v E hA hMin F hF)
  · have : (normalized v F).det = 0 := by
      by_contra h; exact hF ((ndet_ne_iff v F hA).1 h)
    rw [this, abs_zero]; exact abs_nonneg _

lemma amp_iff (A : Square n) (hu : IsUnit A.det) (g : ℝ) (hg : 0 < g) :
    (∀ d : Point n, g * ‖d‖ ≤ ‖action A d‖) ↔ amplification A ≤ 1/g := by
  unfold amplification
  constructor
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    have := h (action A⁻¹ y)
    rw [act_act_inv A hu] at this
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hg]; linarith
  · intro h d
    have h1 := (action A⁻¹).le_opNorm (action A d)
    rw [act_inv_act A hu] at h1
    have h2 : ‖d‖ ≤ 1/g * ‖action A d‖ := h1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hg] at h2; linarith

lemma amp_K (A : Square n) (hu : IsUnit A.det) (r c : Point n) (hc : action A c = r) (K : ℝ)
    (hK : 0 ≤ K) :
    amplification A ≤ K ↔ ∀ e x : Point n, action A x = r + e → ‖x - c‖ ≤ K * ‖e‖ := by
  unfold amplification
  constructor
  · intro h e x hx
    have hxc : x - c = action A⁻¹ e := by
      have h1 := congrArg (action A⁻¹) hx
      rw [act_inv_act A hu, map_add, ← hc, act_inv_act A hu] at h1
      rw [h1]; abel
    rw [hxc]
    exact ((action A⁻¹).le_opNorm e).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ hK
    intro e
    have := h e (c + action A⁻¹ e) (by rw [map_add, hc, act_act_inv A hu])
    simpa using this

lemma amp_pert (A D : Square n) (hu : IsUnit A.det) (r c x e : Point n) (hc : action A c = r)
    (hx : action A x + action D x = r + e) (hlt : amplification A * ‖action D‖ < 1) :
    ‖x - c‖ ≤ amplification A * (‖e‖ + ‖action D‖ * ‖c‖) / (1 - amplification A * ‖action D‖) := by
  have hAx : action A x = r + e - action D x := eq_sub_of_add_eq hx
  have hxc : x - c = action A⁻¹ (e - action D x) := by
    have h1 : action A (x - c) = e - action D x := by rw [map_sub, hAx, hc]; abel
    rw [← h1, act_inv_act A hu]
  have ha : 0 ≤ amplification A := norm_nonneg _
  have hδ : 0 ≤ ‖action D‖ := norm_nonneg _
  have h1 : ‖x - c‖ ≤ amplification A * ‖e - action D x‖ := by
    rw [hxc]; exact (action A⁻¹).le_opNorm _
  have h2 : ‖e - action D x‖ ≤ ‖e‖ + ‖action D‖ * ‖x‖ :=
    (norm_sub_le _ _).trans (add_le_add_right ((action D).le_opNorm x) _)
  have h3 : ‖x‖ ≤ ‖c‖ + ‖x - c‖ := by
    calc ‖x‖ = ‖c + (x - c)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  rw [le_div_iff₀ (sub_pos.2 hlt)]
  nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h3 (mul_nonneg ha hδ)]

end OMA503857Aux

namespace OMA503857Aux

open Matrix OMA.S_mo_503857

lemma normsq_action {n : ℕ} (A : Square n) (d : Point n) :
    ‖action A d‖ ^ 2 = ∑ i, (∑ j, A i j * d j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [action_apply, Real.norm_eq_abs, sq_abs]

lemma normsq_pt {n : ℕ} (d : Point n) : ‖d‖ ^ 2 = ∑ j, (d j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma normalized_sq {n : ℕ} (v : Vertices n) (E : Edges n) (L : ℝ) (hL : ∀ i, edgeLength v E i = L)
    (d : Point n) : ∑ i, (∑ j, normalized v E i j * d j) ^ 2 =
      (L ^ 2)⁻¹ * ∑ i, (∑ j, rows v E i j * d j) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [normalized_apply, hL, mul_assoc, ← Finset.mul_sum]
  rw [mul_pow, inv_pow]

def tv : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

noncomputable def tetra : Vertices 3 := fun i => WithLp.toLp 2 (tv i)

def pathE : Edges 3 := ![(0, 1), (1, 2), (2, 3)]

def starF : Edges 3 := ![(0, 1), (0, 2), (0, 3)]

lemma tetra_apply (i : Fin 4) (j : Fin 3) : tetra i j = tv i j := rfl

lemma anchor_tetra : (anchor tetra).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  simp [anchor, tetra_apply, tv]
  norm_num

lemma lenPair (a b : Fin 4) (h : a ≠ b) :
    ‖(WithLp.toLp 2 (fun j => tetra b j - tetra a j) : Point 3)‖ = √8 := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  fin_cases a <;> fin_cases b <;> simp_all [Fin.sum_univ_three, tetra_apply, tv] <;> norm_num

lemma len_conn (E : Edges 3) (hE : edgeConnected E) (i : Fin 3) : edgeLength tetra E i = √8 := by
  have hR := rows_det_ne_of_conn tetra E anchor_tetra hE
  have hp := len_pos tetra E hR i
  have hne : (E i).1 ≠ (E i).2 := by
    intro h
    have : edgeLength tetra E i = 0 := by
      simp only [edgeLength]
      rw [show rows tetra E i = 0 from funext fun j => by simp [rows, h]]
      simp
    linarith
  exact lenPair _ _ hne

lemma pathE_conn : edgeConnected pathE := by
  intro u
  have r0 : Relation.EqvGen (edgeStep pathE) 0 1 := Relation.EqvGen.rel _ _ ⟨0, rfl, rfl⟩
  have r1 : Relation.EqvGen (edgeStep pathE) 1 2 := Relation.EqvGen.rel _ _ ⟨1, rfl, rfl⟩
  have r2 : Relation.EqvGen (edgeStep pathE) 2 3 := Relation.EqvGen.rel _ _ ⟨2, rfl, rfl⟩
  fin_cases u
  · exact Relation.EqvGen.refl _
  · exact r0
  · exact r0.trans _ _ _ r1
  · exact (r0.trans _ _ _ r1).trans _ _ _ r2

lemma starF_conn : edgeConnected starF := by
  intro u
  fin_cases u
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ ⟨0, rfl, rfl⟩
  · exact Relation.EqvGen.rel _ _ ⟨1, rfl, rfl⟩
  · exact Relation.EqvGen.rel _ _ ⟨2, rfl, rfl⟩

lemma pathE_min : MinimumTree tetra pathE := by
  refine ⟨pathE_conn, fun F hF => le_of_eq ?_⟩
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [len_conn _ pathE_conn, len_conn _ hF]

lemma sq8 : (√8 : ℝ) ^ 2 = 8 := Real.sq_sqrt (by norm_num)

lemma star_amp : amplification (normalized tetra starF) ≤ √2 := by
  have hu := ndet_unit tetra starF anchor_tetra starF_conn
  have h2 : (0:ℝ) < (√2)⁻¹ := by positivity
  have := (amp_iff (normalized tetra starF) hu (√2)⁻¹ h2).1
  rw [one_div, inv_inv] at this
  apply this
  intro d
  rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, mul_pow, normsq_action,
    normalized_sq tetra starF (√8) (len_conn _ starF_conn), normsq_pt, sq8, inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp [Fin.sum_univ_three, rows, starF, tetra_apply, tv]
  nlinarith [sq_nonneg (d 0 + d 1 + d 2)]

lemma path_amp : √2 < amplification (normalized tetra pathE) := by
  have hu := ndet_unit tetra pathE anchor_tetra pathE_conn
  have h2 : (0:ℝ) < (√2)⁻¹ := by positivity
  by_contra hle
  push Not at hle
  have := (amp_iff (normalized tetra pathE) hu (√2)⁻¹ h2).2 (by rw [one_div, inv_inv]; exact hle)
  have hd := this (WithLp.toLp 2 ![2, 1, 0])
  rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, mul_pow, normsq_action,
    normalized_sq tetra pathE (√8) (len_conn _ pathE_conn), normsq_pt, sq8, inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hd
  simp [Fin.sum_univ_three, rows, pathE, tetra_apply, tv] at hd
  norm_num at hd

end OMA503857Aux

open Matrix OMA.S_mo_503857 OMA503857Aux in
theorem OMA.solution : type_of% @OMA.S_mo_503857.main := by
  refine ⟨fun n v hA => ?_, ⟨tetra, pathE, starF, anchor_tetra, pathE_min, starF_conn,
    lt_of_le_of_lt star_amp path_amp⟩⟩
  refine ⟨fun E => ⟨ndet_ne_iff v E hA, fun hE => ⟨det_rows_conn v E hE, abs_ndet v E hA hE,
    fun x => equid_iff' v E hA hE x⟩⟩, ?_, fun E hMin F => mst_det v E hA hMin F, ?_, ?_⟩
  · obtain ⟨E, hE, hmin⟩ := exists_min (fun E => ∑ i, edgeLength v E i)
    exact ⟨E, hE, hmin⟩
  · exact exists_min (fun E => amplification (normalized v E))
  · intro E hE A
    have hu := ndet_unit v E hA hE
    exact ⟨fun g hg => amp_iff A hu g hg,
      fun c hc K hK => amp_K A hu (rhs v E) c ((equid_iff v E hA hE c).1 hc) K hK,
      fun c x e D hc hx hlt => amp_pert A D hu (rhs v E) c x e ((equid_iff v E hA hE c).1 hc) hx hlt⟩
