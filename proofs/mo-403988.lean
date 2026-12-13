import OMAStatements.S_mo_403988

open Matrix Finset

namespace OMA.S_mo_403988_Proof

private abbrev SL3 := Matrix.SpecialLinearGroup (Fin 3) ℤ

private def matL1 (A : Matrix (Fin 3) (Fin 3) ℤ) : ℝ :=
  ∑ r : Fin 3, ∑ c : Fin 3, (|A r c| : ℝ)

private lemma matL1_nonneg (A : Matrix (Fin 3) (Fin 3) ℤ) : 0 ≤ matL1 A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

private lemma matL1_pos_of_det_one {A : Matrix (Fin 3) (Fin 3) ℤ} (hdet : A.det = 1) :
    1 ≤ matL1 A := by
  by_contra hlt
  push Not at hlt
  have hzero : A = 0 := by
    ext r c
    have hle : (|A r c| : ℝ) ≤ matL1 A := by
      unfold matL1
      calc (|A r c| : ℝ) ≤ ∑ c' : Fin 3, (|A r c'| : ℝ) :=
            Finset.single_le_sum (f := fun c' => (|A r c'| : ℝ))
              (fun _ _ => by positivity) (Finset.mem_univ c)
        _ ≤ ∑ r' : Fin 3, ∑ c' : Fin 3, (|A r' c'| : ℝ) :=
            Finset.single_le_sum (f := fun r' => ∑ c' : Fin 3, (|A r' c'| : ℝ))
              (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.mem_univ r)
    have habs_lt : (|A r c| : ℝ) < 1 := lt_of_le_of_lt hle hlt
    have habs_int : |A r c| < 1 := by exact_mod_cast habs_lt
    have habs_nn : 0 ≤ |A r c| := abs_nonneg _
    exact abs_eq_zero.mp (by omega)
  rw [hzero, Matrix.det_zero] at hdet
  omega

private lemma matL1_mul_le (A B : Matrix (Fin 3) (Fin 3) ℤ) :
    matL1 (A * B) ≤ matL1 A * matL1 B := by
  unfold matL1
  have h1 : ∀ r c : Fin 3, (|(A * B) r c| : ℝ) ≤ ∑ k : Fin 3, (|A r k| : ℝ) * (|B k c| : ℝ) := by
    intro r c
    rw [Matrix.mul_apply, Int.cast_sum]
    have htri : |∑ k : Fin 3, ((A r k * B k c : ℤ) : ℝ)| ≤
        ∑ k : Fin 3, |((A r k * B k c : ℤ) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    refine le_trans htri (Finset.sum_le_sum fun k _ => ?_)
    rw [Int.cast_mul, abs_mul]
  calc
    ∑ r : Fin 3, ∑ c : Fin 3, (|(A * B) r c| : ℝ)
        ≤ ∑ r : Fin 3, ∑ c : Fin 3, ∑ k : Fin 3, (|A r k| : ℝ) * (|B k c| : ℝ) :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => h1 r c
    _ = ∑ r : Fin 3, ∑ k : Fin 3, (|A r k| : ℝ) * ∑ c : Fin 3, (|B k c| : ℝ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    _ ≤ ∑ r : Fin 3, ∑ k : Fin 3, (|A r k| : ℝ) * (∑ r' : Fin 3, ∑ c : Fin 3, (|B r' c| : ℝ)) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun k _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.single_le_sum (f := fun r' => ∑ c : Fin 3, (|B r' c| : ℝ))
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (Finset.mem_univ k)
    _ = (∑ r : Fin 3, ∑ k : Fin 3, (|A r k| : ℝ)) *
          (∑ r' : Fin 3, ∑ c : Fin 3, (|B r' c| : ℝ)) := by
          simp_rw [← Finset.sum_mul]

private noncomputable def qFn (x : SL3) : ℝ :=
  Real.log (matL1 x.1) - Real.log (matL1 (x⁻¹).1)

private lemma abs_qFn_mul_sub_le (x g : SL3) :
    |qFn (x * g) - qFn x| ≤ 2 * max (Real.log (matL1 g.1)) (Real.log (matL1 (g⁻¹).1)) := by
  have hx_pos : 0 < matL1 x.1 := lt_of_lt_of_le zero_lt_one (matL1_pos_of_det_one x.2)
  have hxi_pos : 0 < matL1 (x⁻¹).1 := lt_of_lt_of_le zero_lt_one (matL1_pos_of_det_one (x⁻¹).2)
  have hxg_pos : 0 < matL1 (x * g).1 := lt_of_lt_of_le zero_lt_one (matL1_pos_of_det_one (x * g).2)
  have hxgi_pos : 0 < matL1 ((x * g)⁻¹).1 :=
    lt_of_lt_of_le zero_lt_one (matL1_pos_of_det_one ((x * g)⁻¹).2)
  have hg_pos : 0 < matL1 g.1 := lt_of_lt_of_le zero_lt_one (matL1_pos_of_det_one g.2)
  have hgi_pos : 0 < matL1 (g⁻¹).1 := lt_of_lt_of_le zero_lt_one (matL1_pos_of_det_one (g⁻¹).2)
  have h1 : Real.log (matL1 (x * g).1) - Real.log (matL1 x.1) ≤ Real.log (matL1 g.1) := by
    have hle := matL1_mul_le x.1 g.1
    have hlog := Real.log_le_log hxg_pos hle
    rw [Real.log_mul (ne_of_gt hx_pos) (ne_of_gt hg_pos)] at hlog
    linarith
  have h2 : Real.log (matL1 x.1) - Real.log (matL1 (x * g).1) ≤ Real.log (matL1 (g⁻¹).1) := by
    have hxeq : x.1 = (x * g).1 * (g⁻¹).1 := by
      have : x = (x * g) * g⁻¹ := by group
      exact congrArg Subtype.val this
    have hle : matL1 x.1 ≤ matL1 (x * g).1 * matL1 (g⁻¹).1 := by
      rw [hxeq]; exact matL1_mul_le _ _
    have hlog := Real.log_le_log hx_pos hle
    rw [Real.log_mul (ne_of_gt hxg_pos) (ne_of_gt hgi_pos)] at hlog
    linarith
  have h3 : Real.log (matL1 ((x * g)⁻¹).1) - Real.log (matL1 (x⁻¹).1) ≤ Real.log (matL1 (g⁻¹).1) := by
    have heq : ((x * g)⁻¹).1 = (g⁻¹).1 * (x⁻¹).1 := by
      have : (x * g)⁻¹ = g⁻¹ * x⁻¹ := mul_inv_rev x g
      exact congrArg Subtype.val this
    have hle : matL1 ((x * g)⁻¹).1 ≤ matL1 (g⁻¹).1 * matL1 (x⁻¹).1 := by
      rw [heq]; exact matL1_mul_le _ _
    have hlog := Real.log_le_log hxgi_pos hle
    rw [Real.log_mul (ne_of_gt hgi_pos) (ne_of_gt hxi_pos)] at hlog
    linarith
  have h4 : Real.log (matL1 (x⁻¹).1) - Real.log (matL1 ((x * g)⁻¹).1) ≤ Real.log (matL1 g.1) := by
    have heq : (x⁻¹).1 = g.1 * ((x * g)⁻¹).1 := by
      have : x⁻¹ = g * (x * g)⁻¹ := by group
      exact congrArg Subtype.val this
    have hle : matL1 (x⁻¹).1 ≤ matL1 g.1 * matL1 ((x * g)⁻¹).1 := by
      rw [heq]; exact matL1_mul_le _ _
    have hlog := Real.log_le_log hxi_pos hle
    rw [Real.log_mul (ne_of_gt hg_pos) (ne_of_gt hxgi_pos)] at hlog
    linarith
  unfold qFn
  rw [abs_le]
  constructor
  · linarith [le_max_left (Real.log (matL1 g.1)) (Real.log (matL1 (g⁻¹).1)),
      le_max_right (Real.log (matL1 g.1)) (Real.log (matL1 (g⁻¹).1))]
  · linarith [le_max_left (Real.log (matL1 g.1)) (Real.log (matL1 (g⁻¹).1)),
      le_max_right (Real.log (matL1 g.1)) (Real.log (matL1 (g⁻¹).1))]

private def g0Mat : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 30, 900], ![0, 1, 30], ![0, 0, 1]]
private def g1Mat : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![900, 1, 30], ![30, 0, 1]]
private def g2Mat : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 30, 0], ![0, 1, 0], ![30, 900, 1]]

private def g0InvMat : Matrix (Fin 3) (Fin 3) ℤ := ![![1, -30, 0], ![0, 1, -30], ![0, 0, 1]]
private def g1InvMat : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![0, 1, -30], ![-30, 0, 1]]
private def g2InvMat : Matrix (Fin 3) (Fin 3) ℤ := ![![1, -30, 0], ![0, 1, 0], ![-30, 0, 1]]

private def g0 : SL3 := ⟨g0Mat, by decide⟩
private def g1 : SL3 := ⟨g1Mat, by decide⟩
private def g2 : SL3 := ⟨g2Mat, by decide⟩

private lemma g0_inv_val : (g0⁻¹).1 = g0InvMat := by
  let g0Inv : SL3 := ⟨g0InvMat, by decide⟩
  have h : g0 * g0Inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have heq : g0⁻¹ = g0Inv := inv_eq_of_mul_eq_one_right h
  exact congrArg Subtype.val heq

private lemma g1_inv_val : (g1⁻¹).1 = g1InvMat := by
  let g1Inv : SL3 := ⟨g1InvMat, by decide⟩
  have h : g1 * g1Inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have heq : g1⁻¹ = g1Inv := inv_eq_of_mul_eq_one_right h
  exact congrArg Subtype.val heq

private lemma g2_inv_val : (g2⁻¹).1 = g2InvMat := by
  let g2Inv : SL3 := ⟨g2InvMat, by decide⟩
  have h : g2 * g2Inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have heq : g2⁻¹ = g2Inv := inv_eq_of_mul_eq_one_right h
  exact congrArg Subtype.val heq

private lemma matL1_eq_cast (A : Matrix (Fin 3) (Fin 3) ℤ) (n : ℤ)
    (h : ∑ r : Fin 3, ∑ c : Fin 3, |A r c| = n) : matL1 A = (n : ℝ) := by
  unfold matL1
  have hcast : ((∑ r : Fin 3, ∑ c : Fin 3, |A r c| : ℤ) : ℝ) = (n : ℝ) := congrArg Int.cast h
  simpa [Int.cast_sum] using hcast

private lemma matL1_g0 : matL1 g0.1 = 963 :=
  matL1_eq_cast g0Mat 963 (by decide)

private lemma matL1_g1 : matL1 g1.1 = 963 :=
  matL1_eq_cast g1Mat 963 (by decide)

private lemma matL1_g2 : matL1 g2.1 = 963 :=
  matL1_eq_cast g2Mat 963 (by decide)

private lemma matL1_g0_inv : matL1 (g0⁻¹).1 = 63 := by
  rw [g0_inv_val]; exact matL1_eq_cast g0InvMat 63 (by decide)

private lemma matL1_g1_inv : matL1 (g1⁻¹).1 = 63 := by
  rw [g1_inv_val]; exact matL1_eq_cast g1InvMat 63 (by decide)

private lemma matL1_g2_inv : matL1 (g2⁻¹).1 = 63 := by
  rw [g2_inv_val]; exact matL1_eq_cast g2InvMat 63 (by decide)

private lemma col_bound_step {A B : Matrix (Fin 3) (Fin 3) ℤ} (c0 c1 c2 : Fin 3)
    (hcol : ∀ r : Fin 3, (A * B) r c2 = 900 * A r c0 + 30 * A r c1 + A r c2)
    (hlarge : matL1 A ≤ 3 * ∑ r : Fin 3, (|A r c0| : ℝ)) :
    269 * matL1 A ≤ matL1 (A * B) := by
  have hcol_le : ∑ r : Fin 3, (|(A * B) r c2| : ℝ) ≤ matL1 (A * B) := by
    unfold matL1
    refine Finset.sum_le_sum fun r _ => ?_
    exact Finset.single_le_sum (f := fun c => (|(A * B) r c| : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ c2)
  have htri : ∀ r : Fin 3,
      900 * (|A r c0| : ℝ) - 30 * (|A r c1| : ℝ) - (|A r c2| : ℝ) ≤ (|(A * B) r c2| : ℝ) := by
    intro r
    rw [hcol r]
    set a0 : ℝ := (A r c0 : ℝ)
    set a1 : ℝ := (A r c1 : ℝ)
    set a2 : ℝ := (A r c2 : ℝ)
    have hcast : ((900 * A r c0 + 30 * A r c1 + A r c2 : ℤ) : ℝ) = 900 * a0 + 30 * a1 + a2 := by
      push_cast; rfl
    rw [hcast]
    have h1 : |900 * a0| ≤ |900 * a0 + 30 * a1 + a2| + |30 * a1| + |a2| := by
      have ha : 900 * a0 = (900 * a0 + 30 * a1 + a2) + (-30 * a1) + (-a2) := by ring
      calc |900 * a0|
          = |(900 * a0 + 30 * a1 + a2) + (-30 * a1) + (-a2)| := by rw [← ha]
        _ ≤ |(900 * a0 + 30 * a1 + a2) + (-30 * a1)| + |-a2| := abs_add_le _ _
        _ ≤ |900 * a0 + 30 * a1 + a2| + |-30 * a1| + |-a2| := add_le_add (abs_add_le _ _) le_rfl
        _ = |900 * a0 + 30 * a1 + a2| + |30 * a1| + |a2| := by
            rw [abs_neg, show (-30 * a1 : ℝ) = -(30 * a1) by ring, abs_neg]
    have h900 : |900 * a0| = 900 * |a0| := by rw [abs_mul]; norm_num
    have h30 : |30 * a1| = 30 * |a1| := by rw [abs_mul]; norm_num
    linarith
  have hsum_tri :
      900 * (∑ r : Fin 3, (|A r c0| : ℝ)) - 30 * (∑ r : Fin 3, (|A r c1| : ℝ)) -
        (∑ r : Fin 3, (|A r c2| : ℝ)) ≤ ∑ r : Fin 3, (|(A * B) r c2| : ℝ) := by
    have hs := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => htri r
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
    exact hs
  have hc1_le : ∑ r : Fin 3, (|A r c1| : ℝ) ≤ matL1 A := by
    unfold matL1
    exact Finset.sum_le_sum fun r _ =>
      Finset.single_le_sum (f := fun c => (|A r c| : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ c1)
  have hc2_le : ∑ r : Fin 3, (|A r c2| : ℝ) ≤ matL1 A := by
    unfold matL1
    exact Finset.sum_le_sum fun r _ =>
      Finset.single_le_sum (f := fun c => (|A r c| : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ c2)
  linarith

private lemma row_bound_step {A B : Matrix (Fin 3) (Fin 3) ℤ} (r0 r1 r2 : Fin 3)
    (hrow : ∀ c : Fin 3, (B * A) r0 c = 900 * A r2 c + 30 * A r1 c + A r0 c)
    (hlarge : matL1 A ≤ 3 * ∑ c : Fin 3, (|A r2 c| : ℝ)) :
    269 * matL1 A ≤ matL1 (B * A) := by
  have hrow_le : ∑ c : Fin 3, (|(B * A) r0 c| : ℝ) ≤ matL1 (B * A) := by
    unfold matL1
    exact Finset.single_le_sum (f := fun r => ∑ c : Fin 3, (|(B * A) r c| : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ r0)
  have htri : ∀ c : Fin 3,
      900 * (|A r2 c| : ℝ) - 30 * (|A r1 c| : ℝ) - (|A r0 c| : ℝ) ≤ (|(B * A) r0 c| : ℝ) := by
    intro c
    rw [hrow c]
    set a2 : ℝ := (A r2 c : ℝ)
    set a1 : ℝ := (A r1 c : ℝ)
    set a0 : ℝ := (A r0 c : ℝ)
    have hcast : ((900 * A r2 c + 30 * A r1 c + A r0 c : ℤ) : ℝ) = 900 * a2 + 30 * a1 + a0 := by
      push_cast; rfl
    rw [hcast]
    have h1 : |900 * a2| ≤ |900 * a2 + 30 * a1 + a0| + |30 * a1| + |a0| := by
      have ha : 900 * a2 = (900 * a2 + 30 * a1 + a0) + (-30 * a1) + (-a0) := by ring
      calc |900 * a2|
          = |(900 * a2 + 30 * a1 + a0) + (-30 * a1) + (-a0)| := by rw [← ha]
        _ ≤ |(900 * a2 + 30 * a1 + a0) + (-30 * a1)| + |-a0| := abs_add_le _ _
        _ ≤ |900 * a2 + 30 * a1 + a0| + |-30 * a1| + |-a0| := add_le_add (abs_add_le _ _) le_rfl
        _ = |900 * a2 + 30 * a1 + a0| + |30 * a1| + |a0| := by
            rw [abs_neg, show (-30 * a1 : ℝ) = -(30 * a1) by ring, abs_neg]
    have h900 : |900 * a2| = 900 * |a2| := by rw [abs_mul]; norm_num
    have h30 : |30 * a1| = 30 * |a1| := by rw [abs_mul]; norm_num
    linarith
  have hsum_tri :
      900 * (∑ c : Fin 3, (|A r2 c| : ℝ)) - 30 * (∑ c : Fin 3, (|A r1 c| : ℝ)) -
        (∑ c : Fin 3, (|A r0 c| : ℝ)) ≤ ∑ c : Fin 3, (|(B * A) r0 c| : ℝ) := by
    have hs := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => htri c
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
    exact hs
  have hr1_le : ∑ c : Fin 3, (|A r1 c| : ℝ) ≤ matL1 A := by
    unfold matL1
    exact Finset.single_le_sum (f := fun r => ∑ c : Fin 3, (|A r c| : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ r1)
  have hr0_le : ∑ c : Fin 3, (|A r0 c| : ℝ) ≤ matL1 A := by
    unfold matL1
    exact Finset.single_le_sum (f := fun r => ∑ c : Fin 3, (|A r c| : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ r0)
  linarith

private def stepSet : Finset SL3 := {g0, g1, g2, g0⁻¹, g1⁻¹, g2⁻¹}

private lemma exists_up_step (x : SL3) :
    ∃ g ∈ stepSet, Real.log 2 ≤ qFn (x * g) - qFn x ∧
      qFn (x * g) - qFn x ≤ 2 * Real.log 963 := by
  have hsum : matL1 x.1 = (∑ r : Fin 3, (|x.1 r 0| : ℝ)) + (∑ r : Fin 3, (|x.1 r 1| : ℝ)) +
      (∑ r : Fin 3, (|x.1 r 2| : ℝ)) := by
    unfold matL1
    rw [Finset.sum_comm]
    simp [Fin.sum_univ_three]
  have hcase : matL1 x.1 ≤ 3 * (∑ r : Fin 3, (|x.1 r 0| : ℝ)) ∨
      matL1 x.1 ≤ 3 * (∑ r : Fin 3, (|x.1 r 1| : ℝ)) ∨
      matL1 x.1 ≤ 3 * (∑ r : Fin 3, (|x.1 r 2| : ℝ)) := by
    by_contra h
    push Not at h
    linarith
  have hfinish : ∀ (g : SL3), g ∈ stepSet → matL1 g.1 = 963 → matL1 (g⁻¹).1 = 63 →
      269 * matL1 x.1 ≤ matL1 (x * g).1 →
      ∃ g' ∈ stepSet, Real.log 2 ≤ qFn (x * g') - qFn x ∧
        qFn (x * g') - qFn x ≤ 2 * Real.log 963 := by
    intro g hg hmg hmgi hbig
    refine ⟨g, hg, ?_, ?_⟩
    · have hx_pos : 0 < matL1 x.1 := lt_of_lt_of_le zero_lt_one (matL1_pos_of_det_one x.2)
      have hxi_pos : 0 < matL1 (x⁻¹).1 := lt_of_lt_of_le zero_lt_one (matL1_pos_of_det_one (x⁻¹).2)
      have hxg_pos : 0 < matL1 (x * g).1 := lt_of_lt_of_le zero_lt_one (matL1_pos_of_det_one (x * g).2)
      have hxgi_pos : 0 < matL1 ((x * g)⁻¹).1 :=
        lt_of_lt_of_le zero_lt_one (matL1_pos_of_det_one ((x * g)⁻¹).2)
      have h1 : Real.log 269 + Real.log (matL1 x.1) ≤ Real.log (matL1 (x * g).1) := by
        rw [← Real.log_mul (by norm_num) (ne_of_gt hx_pos)]
        exact Real.log_le_log (by positivity) hbig
      have h2 : Real.log (matL1 ((x * g)⁻¹).1) ≤ Real.log 63 + Real.log (matL1 (x⁻¹).1) := by
        have heq : ((x * g)⁻¹).1 = (g⁻¹).1 * (x⁻¹).1 := congrArg Subtype.val (mul_inv_rev x g)
        have hle : matL1 ((x * g)⁻¹).1 ≤ 63 * matL1 (x⁻¹).1 := by
          rw [heq, ← hmgi]; exact matL1_mul_le _ _
        rw [← Real.log_mul (by norm_num) (ne_of_gt hxi_pos)]
        exact Real.log_le_log hxgi_pos hle
      have hlog2 : Real.log 2 ≤ Real.log 269 - Real.log 63 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        exact Real.log_le_log (by norm_num) (by norm_num)
      unfold qFn
      linarith
    · have hbd := abs_qFn_mul_sub_le x g
      rw [hmg, hmgi] at hbd
      have hmax : max (Real.log 963) (Real.log 63) = Real.log 963 :=
        max_eq_left (Real.log_le_log (by norm_num) (by norm_num))
      rw [hmax] at hbd
      exact (abs_le.mp hbd).2
  rcases hcase with h0 | h1 | h2
  · refine hfinish g0 (by simp [stepSet]) matL1_g0 matL1_g0_inv ?_
    exact col_bound_step (A := x.1) (B := g0Mat) 0 1 2 (fun r => by
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      change x.1 r 0 * 900 + x.1 r 1 * 30 + x.1 r 2 * 1 = _
      ring) h0
  · refine hfinish g1 (by simp [stepSet]) matL1_g1 matL1_g1_inv ?_
    exact col_bound_step (A := x.1) (B := g1Mat) 1 2 0 (fun r => by
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      change x.1 r 0 * 1 + x.1 r 1 * 900 + x.1 r 2 * 30 = _
      ring) h1
  · refine hfinish g2 (by simp [stepSet]) matL1_g2 matL1_g2_inv ?_
    exact col_bound_step (A := x.1) (B := g2Mat) 2 0 1 (fun r => by
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      change x.1 r 0 * 30 + x.1 r 1 * 1 + x.1 r 2 * 900 = _
      ring) h2

private lemma exists_down_step (x : SL3) :
    ∃ g ∈ stepSet, Real.log 2 ≤ qFn x - qFn (x * g) ∧
      qFn x - qFn (x * g) ≤ 2 * Real.log 963 := by
  set y := x⁻¹
  have hsum : matL1 y.1 = (∑ c : Fin 3, (|y.1 0 c| : ℝ)) + (∑ c : Fin 3, (|y.1 1 c| : ℝ)) +
      (∑ c : Fin 3, (|y.1 2 c| : ℝ)) := by
    unfold matL1
    simp [Fin.sum_univ_three]
  have hcase : matL1 y.1 ≤ 3 * (∑ c : Fin 3, (|y.1 2 c| : ℝ)) ∨
      matL1 y.1 ≤ 3 * (∑ c : Fin 3, (|y.1 0 c| : ℝ)) ∨
      matL1 y.1 ≤ 3 * (∑ c : Fin 3, (|y.1 1 c| : ℝ)) := by
    by_contra h
    push Not at h
    linarith
  have hfinish : ∀ (g : SL3), g⁻¹ ∈ stepSet → matL1 g.1 = 963 → matL1 (g⁻¹).1 = 63 →
      269 * matL1 y.1 ≤ matL1 (g.1 * y.1) →
      ∃ h ∈ stepSet, Real.log 2 ≤ qFn x - qFn (x * h) ∧
        qFn x - qFn (x * h) ≤ 2 * Real.log 963 := by
    intro g hg hmg hmgi hbig
    refine ⟨g⁻¹, hg, ?_, ?_⟩
    · have hx_pos : 0 < matL1 x.1 := lt_of_lt_of_le zero_lt_one (matL1_pos_of_det_one x.2)
      have hxi_pos : 0 < matL1 y.1 := lt_of_lt_of_le zero_lt_one (matL1_pos_of_det_one y.2)
      have hxh_pos : 0 < matL1 (x * g⁻¹).1 :=
        lt_of_lt_of_le zero_lt_one (matL1_pos_of_det_one (x * g⁻¹).2)
      have hxhi_eq : ((x * g⁻¹)⁻¹).1 = g.1 * y.1 := by
        have : (x * g⁻¹)⁻¹ = g * x⁻¹ := by group
        exact congrArg Subtype.val this
      have h1 : Real.log (matL1 (x * g⁻¹).1) ≤ Real.log 63 + Real.log (matL1 x.1) := by
        have hle : matL1 (x * g⁻¹).1 ≤ matL1 x.1 * 63 := by
          rw [← hmgi]; exact matL1_mul_le x.1 (g⁻¹).1
        rw [← Real.log_mul (by norm_num) (ne_of_gt hx_pos), mul_comm 63]
        exact Real.log_le_log hxh_pos hle
      have h2 : Real.log 269 + Real.log (matL1 y.1) ≤ Real.log (matL1 ((x * g⁻¹)⁻¹).1) := by
        rw [hxhi_eq, ← Real.log_mul (by norm_num) (ne_of_gt hxi_pos)]
        exact Real.log_le_log (by positivity) hbig
      have hlog2 : Real.log 2 ≤ Real.log 269 - Real.log 63 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        exact Real.log_le_log (by norm_num) (by norm_num)
      unfold qFn
      linarith
    · have hbd := abs_qFn_mul_sub_le x g⁻¹
      rw [inv_inv, hmg, hmgi] at hbd
      have hmax : max (Real.log 63) (Real.log 963) = Real.log 963 :=
        max_eq_right (Real.log_le_log (by norm_num) (by norm_num))
      rw [hmax] at hbd
      linarith [(abs_le.mp hbd).1]
  rcases hcase with h2 | h0 | h1
  · refine hfinish g0 (by simp [stepSet]) matL1_g0 matL1_g0_inv ?_
    exact row_bound_step (A := y.1) (B := g0Mat) 0 1 2 (fun c => by
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      change 1 * y.1 0 c + 30 * y.1 1 c + 900 * y.1 2 c = _
      ring) h2
  · refine hfinish g1 (by simp [stepSet]) matL1_g1 matL1_g1_inv ?_
    exact row_bound_step (A := y.1) (B := g1Mat) 1 2 0 (fun c => by
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      change 900 * y.1 0 c + 1 * y.1 1 c + 30 * y.1 2 c = _
      ring) h0
  · refine hfinish g2 (by simp [stepSet]) matL1_g2 matL1_g2_inv ?_
    exact row_bound_step (A := y.1) (B := g2Mat) 2 0 1 (fun c => by
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      change 30 * y.1 0 c + 900 * y.1 1 c + 1 * y.1 2 c = _
      ring) h1

private lemma main_proof :
    ∀ d : MetricSpace SL3,
    (∀ g x y : SL3, d.dist (g * x) (g * y) = d.dist x y) →
    (∀ r : ℝ, Set.Finite {g : SL3 | d.dist 1 g ≤ r}) →
    ∃ q : SL3 → ℝ, ∃ K : ℝ, 0 < K ∧
      ∀ R : ℝ, 0 < R → ∃ S : ℝ, 0 < S ∧
        ∀ x : SL3,
          (∀ z : SL3, d.dist x z < R → |q z - q x| < S) ∧
          (∀ y : ℝ, |y - q x| < R →
            ∃ z : SL3, d.dist x z < S ∧ |y - q z| < K) := by
  intro d hlinv hprop
  have hdist_nn : ∀ a b : SL3, 0 ≤ d.dist a b := fun a b => @dist_nonneg SL3 d.toPseudoMetricSpace a b
  have hdist_tri : ∀ a b c : SL3, d.dist a c ≤ d.dist a b + d.dist b c :=
    fun a b c => d.dist_triangle a b c
  have hdist_self : ∀ a : SL3, d.dist a a = 0 := fun a => d.dist_self a
  set M : ℝ := 2 * Real.log 963
  set K : ℝ := M + 1
  have hM_pos : 0 < M := mul_pos two_pos (Real.log_pos (by norm_num))
  have hK_pos : 0 < K := by linarith
  have hδ_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨qFn, K, hK_pos, ?_⟩
  intro R hR
  have hfin_ball : Set.Finite {g : SL3 | d.dist 1 g ≤ R} := hprop R
  let ballFin : Finset SL3 := hfin_ball.toFinset
  let lipBound : SL3 → ℝ := fun g => 2 * max (Real.log (matL1 g.1)) (Real.log (matL1 (g⁻¹).1))
  let S1 : ℝ := (∑ g ∈ ballFin, lipBound g) + 1
  let Dstep : ℝ := (∑ g ∈ stepSet, d.dist 1 g) + 1
  have hDstep_pos : 0 < Dstep := by
    have hnn : 0 ≤ ∑ g ∈ stepSet, d.dist 1 g := Finset.sum_nonneg fun g _ => hdist_nn 1 g
    linarith
  have hstep_le : ∀ g ∈ stepSet, d.dist 1 g ≤ Dstep := by
    intro g hg
    have h1 : d.dist 1 g ≤ ∑ g' ∈ stepSet, d.dist 1 g' :=
      Finset.single_le_sum (f := fun g' => d.dist 1 g') (fun g' _ => hdist_nn 1 g') hg
    linarith
  let Nmax : ℕ := Nat.ceil (R / Real.log 2) + 1
  let S : ℝ := max S1 ((Nmax : ℝ) * Dstep + 1)
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨S, hS_pos, fun x => ⟨?_, ?_⟩⟩
  · intro z hxz
    set g := x⁻¹ * z
    have hdg : d.dist 1 g ≤ R := by
      have heq : d.dist 1 g = d.dist x z := by
        have h1 := hlinv x 1 g
        simpa [g] using h1.symm
      rw [heq]
      exact le_of_lt hxz
    have hg_mem : g ∈ ballFin := hfin_ball.mem_toFinset.mpr hdg
    have hbd : |qFn z - qFn x| ≤ lipBound g := by
      have h1 := abs_qFn_mul_sub_le x g
      have hxg : x * g = z := by simp [g]
      rw [hxg] at h1
      exact h1
    have hsum_ge : lipBound g ≤ ∑ g' ∈ ballFin, lipBound g' := by
      refine Finset.single_le_sum (f := lipBound) (fun g' _ => ?_) hg_mem
      have h1 : 0 ≤ Real.log (matL1 g'.1) := Real.log_nonneg (matL1_pos_of_det_one g'.2)
      unfold lipBound
      linarith [le_max_left (Real.log (matL1 g'.1)) (Real.log (matL1 (g'⁻¹).1))]
    have hS1_le : S1 ≤ S := le_max_left _ _
    linarith
  · intro y hy
    have hwalk_up : ∀ (k : ℕ) (x0 : SL3),
        qFn x0 ≤ y → y - qFn x0 ≤ (k : ℝ) * Real.log 2 →
        ∃ z : SL3, d.dist x0 z ≤ (k : ℝ) * Dstep ∧ |y - qFn z| < K := by
      intro k
      induction k with
      | zero =>
        intro x0 hle hdiff
        refine ⟨x0, by simp, ?_⟩
        rw [abs_of_nonneg (by linarith)]
        simp only [Nat.cast_zero, zero_mul] at hdiff
        linarith
      | succ k ih =>
        intro x0 hle hdiff
        by_cases hclose : y - qFn x0 < K
        · refine ⟨x0, by rw [hdist_self]; positivity, ?_⟩
          rw [abs_of_nonneg (by linarith)]
          exact hclose
        · push Not at hclose
          obtain ⟨g, hg, hlo, hhi⟩ := exists_up_step x0
          by_cases hcross : y < qFn (x0 * g)
          · refine ⟨x0 * g, ?_, ?_⟩
            · have hd1 : d.dist x0 (x0 * g) = d.dist 1 g := by
                have := hlinv x0 1 g; simpa using this
              rw [hd1]
              have hge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
                rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.cast_nonneg (α := ℝ) k]
              nlinarith [hstep_le g hg]
            · rw [abs_lt]
              constructor <;> linarith
          · push Not at hcross
            have hdiff' : y - qFn (x0 * g) ≤ (k : ℝ) * Real.log 2 := by
              rw [Nat.cast_add, Nat.cast_one] at hdiff
              linarith
            obtain ⟨z, hz_dist, hz_close⟩ := ih (x0 * g) hcross hdiff'
            refine ⟨z, ?_, hz_close⟩
            have hd1 : d.dist x0 (x0 * g) = d.dist 1 g := by
              have := hlinv x0 1 g; simpa using this
            have htri := hdist_tri x0 (x0 * g) z
            rw [hd1] at htri
            rw [Nat.cast_add, Nat.cast_one]
            linarith [hstep_le g hg]
    have hwalk_down : ∀ (k : ℕ) (x0 : SL3),
        y ≤ qFn x0 → qFn x0 - y ≤ (k : ℝ) * Real.log 2 →
        ∃ z : SL3, d.dist x0 z ≤ (k : ℝ) * Dstep ∧ |y - qFn z| < K := by
      intro k
      induction k with
      | zero =>
        intro x0 hle hdiff
        refine ⟨x0, by simp, ?_⟩
        rw [abs_of_nonpos (by linarith)]
        simp only [Nat.cast_zero, zero_mul] at hdiff
        linarith
      | succ k ih =>
        intro x0 hle hdiff
        by_cases hclose : qFn x0 - y < K
        · refine ⟨x0, by rw [hdist_self]; positivity, ?_⟩
          rw [abs_of_nonpos (by linarith)]
          linarith
        · push Not at hclose
          obtain ⟨g, hg, hlo, hhi⟩ := exists_down_step x0
          by_cases hcross : qFn (x0 * g) < y
          · refine ⟨x0 * g, ?_, ?_⟩
            · have hd1 : d.dist x0 (x0 * g) = d.dist 1 g := by
                have := hlinv x0 1 g; simpa using this
              rw [hd1]
              have hge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
                rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.cast_nonneg (α := ℝ) k]
              nlinarith [hstep_le g hg]
            · rw [abs_lt]
              constructor <;> linarith
          · push Not at hcross
            have hdiff' : qFn (x0 * g) - y ≤ (k : ℝ) * Real.log 2 := by
              rw [Nat.cast_add, Nat.cast_one] at hdiff
              linarith
            obtain ⟨z, hz_dist, hz_close⟩ := ih (x0 * g) hcross hdiff'
            refine ⟨z, ?_, hz_close⟩
            have hd1 : d.dist x0 (x0 * g) = d.dist 1 g := by
              have := hlinv x0 1 g; simpa using this
            have htri := hdist_tri x0 (x0 * g) z
            rw [hd1] at htri
            rw [Nat.cast_add, Nat.cast_one]
            linarith [hstep_le g hg]
    have hR_le : R ≤ (Nmax : ℝ) * Real.log 2 := by
      have hceil : R / Real.log 2 ≤ (Nat.ceil (R / Real.log 2) : ℝ) := Nat.le_ceil _
      have h1 : R ≤ (Nat.ceil (R / Real.log 2) : ℝ) * Real.log 2 := (div_le_iff₀ hδ_pos).mp hceil
      have h2 : (Nat.ceil (R / Real.log 2) : ℝ) ≤ (Nmax : ℝ) := by
        exact_mod_cast Nat.le_succ _
      nlinarith
    have hS_ge : (Nmax : ℝ) * Dstep < S := by
      have h1 : (Nmax : ℝ) * Dstep + 1 ≤ S := le_max_right _ _
      linarith
    rcases le_total (qFn x) y with hle | hge
    · obtain ⟨z, hzd, hzc⟩ := hwalk_up Nmax x hle (by linarith [(abs_lt.mp hy).2])
      exact ⟨z, lt_of_le_of_lt hzd hS_ge, hzc⟩
    · obtain ⟨z, hzd, hzc⟩ := hwalk_down Nmax x hge (by linarith [(abs_lt.mp hy).1])
      exact ⟨z, lt_of_le_of_lt hzd hS_ge, hzc⟩

end OMA.S_mo_403988_Proof

theorem OMA.solution : type_of% @OMA.S_mo_403988.main :=
  OMA.S_mo_403988_Proof.main_proof
