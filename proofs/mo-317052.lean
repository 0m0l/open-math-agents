import OMAStatements.S_mo_317052

-- Adapted from the Apache-2.0 open batch PR #187088 by xor2k.

/-!
The upper bound uses a maximizer of the absolute product of the inner products,
as in the optimal plank theorem. Along a great circle through the maximizer,
comparison with a suitably shifted cosine gives a polynomial root count.
The lower bound comes from equally spaced directions in one plane.
-/

open OMA.S_mo_317052
open scoped RealInnerProductSpace
open Polynomial

noncomputable section

private def E (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  simp [E, add_mul, Complex.exp_add]

private lemma E_pow (x : ℝ) (n : ℕ) : E x ^ n = E ((n : ℝ) * x) := by
  simp [E, Complex.exp_nat_mul, mul_assoc]

private lemma E_cos (x : ℝ) :
    E x * (Real.cos x : ℂ) = (E (2 * x) + 1) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, ← Complex.ofReal_neg]
  change E x * ((E x + E (-x)) / 2) = _
  rw [mul_div_assoc', mul_add, ← E_add, ← E_add]
  simp [E, two_mul]

private lemma E_sin (x : ℝ) :
    E x * (Real.sin x : ℂ) = (-Complex.I) * (E (2 * x) - 1) / 2 := by
  rw [Complex.ofReal_sin, Complex.sin, ← Complex.ofReal_neg]
  change E x * ((E (-x) - E x) * Complex.I / 2) = _
  have h₁ : E x * E x = E (2 * x) := by rw [← E_add, two_mul]
  have h₂ : E x * E (-x) = 1 := by rw [← E_add, add_neg_cancel]; simp [E]
  rw [mul_div_assoc', ← mul_assoc, mul_sub, h₂, h₁]
  ring

private lemma alternating_roots {N : ℕ} (hN : 0 < N) (F : ℝ → ℝ)
    (hF : Continuous F) (hbound : ∀ t, |F t| ≤ 1) (hzero : F 0 = 1)
    {r : ℝ} (hr : 0 < r) (hr' : r < Real.pi / (2 * N)) (hz : F r = 0) :
    ∃ c A : ℝ, ∃ t : Option (Fin N) → ℝ,
      Function.Injective t ∧ (∀ i, t i ∈ Set.Ioo c (c + Real.pi)) ∧
      (∀ i, F (t i) - A * Real.cos (N * (t i - c)) = 0) ∧
      F c - A * Real.cos (N * (c - c)) ≠ 0 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let d : ℝ := Real.pi / (2 * N)
  have he : (N : ℝ) * d = Real.pi / 2 := by dsimp [d]; field_simp
  let c : ℝ := (r - d) / 2
  have hc : c < 0 := by dsimp [c]; linarith
  have hrc : r - c < d := by dsimp [c]; linarith
  have hθ : (N : ℝ) * (0 - c) ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ⟨mul_pos hn (by linarith), ?_⟩
    rw [← he]
    exact mul_lt_mul_of_pos_left (by linarith) hn
  let k := Real.cos (N * (0 - c))
  have hk : 0 < k := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hk' : k < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
  let A := (1 + k) / (2 * k)
  have hA : 1 < A := (lt_div_iff₀ (by positivity)).2 (by linarith)
  have hAk : A * k = (1 + k) / 2 := by dsimp [A]; field_simp
  let G := fun t : ℝ => F t - A * Real.cos (N * (t - c))
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hGc : G c < 0 := by
    simpa [G] using (show F c - A < 0 by linarith [(abs_le.mp (hbound c)).2])
  have hG0 : 0 < G 0 := by change 0 < F 0 - A * k; rw [hzero, hAk]; linarith
  have hGr : G r < 0 := by
    have hh : 0 < Real.cos (N * (r - c)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hn (show 0 < r - c by linarith), Real.pi_pos],
        he ▸ mul_lt_mul_of_pos_left hrc hn⟩
    change F r - A * Real.cos (N * (r - c)) < 0
    rw [hz, zero_sub, neg_lt_zero]
    exact mul_pos (by linarith) hh
  have ivt : ∀ {a b : ℝ}, a < b → (G a < 0 ∧ 0 < G b ∨ 0 < G a ∧ G b < 0) →
      ∃ t ∈ Set.Ioo a b, G t = 0 := by
    intro a b hab hs
    rcases hs with hs | hs
    · exact intermediate_value_Ioo hab.le hG.continuousOn ⟨hs.1, hs.2⟩
    · exact intermediate_value_Ioo' hab.le hG.continuousOn ⟨hs.2, hs.1⟩
  let q := fun j : ℕ => c + (j : ℝ) * (Real.pi / N)
  have hq : StrictMono q := by
    intro j l hjl
    exact add_lt_add_right (mul_lt_mul_of_pos_right (show (j : ℝ) < l by exact_mod_cast hjl)
      (show 0 < Real.pi / (N : ℝ) by positivity)) _
  have hq0 : q 0 = c := by simp [q]
  have hqN : q N = c + Real.pi := by dsimp [q]; field_simp
  have hqr : r < q 1 := by
    have hh : Real.pi / (N : ℝ) = 2 * d := by dsimp [d]; ring
    simp [q, hh]
    linarith
  have hsign (j : ℕ) : G (q j) = F (q j) - A * (-1 : ℝ) ^ j := by
    have hh : (N : ℝ) * (q j - c) = (j : ℝ) * Real.pi := by dsimp [q]; field_simp; ring
    simp [G, hh, Real.cos_nat_mul_pi]
  have hcross (j : ℕ) : G (q j) < 0 ∧ 0 < G (q (j + 1)) ∨
      0 < G (q j) ∧ G (q (j + 1)) < 0 := by
    have hj := abs_le.mp (hbound (q j))
    have hj' := abs_le.mp (hbound (q (j + 1)))
    rw [hsign, hsign, pow_succ]
    rcases (show (-1 : ℝ) ^ j = 1 ∨ (-1 : ℝ) ^ j = -1 from by
      exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 (by simp [abs_pow])) with h | h
    · left; rw [h]; constructor <;> linarith
    · right; rw [h]; constructor <;> linarith
  -- The first interval has two crossings before the next extremum of the cosine.
  obtain ⟨extra, hextra, hezero⟩ := ivt hr (Or.inr ⟨hG0, hGr⟩)
  have hchoose (j : Fin N) : ∃ t ∈ Set.Ioo (q j) (q (j + 1)),
      G t = 0 ∧ (j.val = 0 → t < 0) := by
    by_cases hj : j.val = 0
    · obtain ⟨u, hu, huz⟩ := ivt hc (Or.inl ⟨hGc, hG0⟩)
      exact ⟨u, ⟨by simpa [hj, hq0] using hu.1, by simpa [hj] using hu.2.trans (hr.trans hqr)⟩, huz,
        fun _ => hu.2⟩
    · obtain ⟨u, hu, huz⟩ := ivt (hq (Nat.lt_succ_self j.val)) (hcross j.val)
      exact ⟨u, hu, huz, fun h => (hj h).elim⟩
  choose u hu huz hu0 using hchoose
  have hsep (i j : Fin N) (hij : i < j) : u i < u j :=
    (hu i).2.trans_le ((hq.monotone (show i.val + 1 ≤ j.val from hij)).trans (hu j).1.le)
  have hdiff (j : Fin N) : extra ≠ u j := by
    by_cases hj : j.val = 0
    · exact ne_of_gt ((hu0 j hj).trans hextra.1)
    · exact ne_of_lt (hextra.2.trans (hqr.trans_le ((hq.monotone (by omega : 1 ≤ j.val)).trans
        (hu j).1.le)))
  refine ⟨c, A, fun i => i.elim extra u, ?_, ?_, ?_, ne_of_lt hGc⟩
  · intro i j hij
    cases i <;> cases j
    · rfl
    · exact (hdiff _ hij).elim
    · exact (hdiff _ hij.symm).elim
    · congr 1
      exact (show StrictMono u from hsep).injective hij
  · intro i
    cases i with
    | none =>
      exact ⟨hc.trans hextra.1, hextra.2.trans (hqr.trans_le (hqN ▸ hq.monotone hN))⟩
    | some j =>
      exact ⟨(hq0 ▸ hq.monotone (Nat.zero_le j.val)).trans_lt (hu j).1,
        (hu j).2.trans_le (hqN ▸ hq.monotone j.isLt)⟩
  · intro i
    cases i
    · exact hezero
    · exact huz _

private def linearTrig (a b : ℝ) : ℂ[X] :=
  C (((a : ℂ) - (b : ℂ) * Complex.I) / 2) * X +
    C (((a : ℂ) + (b : ℂ) * Complex.I) / 2)

private lemma linearTrig_degree (a b : ℝ) : (linearTrig a b).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · simp

private lemma linearTrig_eval (a b t : ℝ) :
    (linearTrig a b).eval (E (2 * t)) = E t * ((a * Real.cos t + b * Real.sin t : ℝ) : ℂ) := by
  simp only [linearTrig, eval_add, eval_mul, eval_C, eval_X, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination -(a : ℂ) * E_cos t - (b : ℂ) * E_sin t

/-- At a point of maximum modulus the product has no zero within a half-step. -/
private lemma no_close_zero {N : ℕ} (hN : 0 < N) (a b : Fin N → ℝ) (s : ℝ)
    {r : ℝ} (hr : 0 < r) (hr' : r < Real.pi / (2 * N))
    (hbound : ∀ t, |s * ∏ i, (a i * Real.cos t + b i * Real.sin t)| ≤ 1)
    (hzero : s * ∏ i, (a i * Real.cos 0 + b i * Real.sin 0) = 1)
    (hz : s * ∏ i, (a i * Real.cos r + b i * Real.sin r) = 0) : False := by
  classical
  let F := fun t : ℝ => s * ∏ i, (a i * Real.cos t + b i * Real.sin t)
  have hF : Continuous F := by dsimp [F]; fun_prop
  obtain ⟨c, A, t, htinj, htm, htz, hc⟩ := alternating_roots hN F hF hbound hzero hr hr' hz
  -- Multiplication by exp(i N t) makes the difference a polynomial in exp(2 i t).
  let L := linearTrig (Real.cos (N * c)) (Real.sin (N * c))
  let P : ℂ[X] := C (s : ℂ) * (∏ i, linearTrig (a i) (b i)) -
    C (A : ℂ) * L.comp (X ^ N)
  have hdeg : P.natDegree ≤ N := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
      exact (Finset.sum_le_sum (fun i _ => linearTrig_degree (a i) (b i))).trans
        (by simp)
    · refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
      simpa using Nat.mul_le_mul_right N (linearTrig_degree (Real.cos (N * c)) (Real.sin (N * c)))
  have heval (x : ℝ) : P.eval (E (2 * x)) =
      E x ^ N * ((F x - A * Real.cos (N * (x - c)) : ℝ) : ℂ) := by
    have hex : E (2 * x) ^ N = E (2 * (N * x)) := by rw [E_pow]; congr 1; ring
    simp only [P, eval_sub, eval_mul, eval_C, eval_prod, linearTrig_eval, eval_comp, eval_pow,
      eval_X, L]
    rw [hex, linearTrig_eval, ← E_pow]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcos : Real.cos (N * (x - c)) =
        Real.cos (N * c) * Real.cos (N * x) + Real.sin (N * c) * Real.sin (N * x) := by
      rw [mul_sub, Real.cos_sub]
      ring
    rw [hcos]
    simp only [F, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_prod]
    ring
  have hp : P ≠ 0 := by
    intro hp
    have hh := heval c
    rw [hp, eval_zero] at hh
    exact (mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
      (Complex.ofReal_ne_zero.mpr hc)) hh.symm
  let f : Option (Fin N) → ℂ := fun i => E (2 * t i)
  have hf : Function.Injective f := by
    intro i j hij
    apply htinj
    have hm (i : Option (Fin N)) : 2 * t i ∈ Set.Ico (2 * c) (2 * (c + Real.pi)) :=
      ⟨by linarith [(htm i).1], by linarith [(htm i).2]⟩
    have hh := Circle.exp_injOn_Ico (a := 2 * c) (b := 2 * (c + Real.pi))
      (by linarith) (hm i) (hm j) (Subtype.ext hij)
    linarith
  have hsub : Finset.univ.image f ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hp]
    change P.eval (E (2 * t i)) = 0
    rw [heval, htz]
    simp
  have hh := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le P.roots)
  rw [Finset.card_image_of_injective _ hf] at hh
  simp only [Finset.card_univ, Fintype.card_option, Fintype.card_fin] at hh
  exact Nat.not_succ_le_self _ (hh.trans ((card_roots' P).trans hdeg))

private abbrev V := EuclideanSpace ℝ (Fin 3)
private abbrev S := Metric.sphere (0 : V) 1

private lemma unit_norm (x : S) : ‖(x : V)‖ = 1 := by
  have h := Metric.mem_sphere.mp x.property
  rwa [dist_zero_right] at h

private lemma unit_mem {x : V} (hx : ‖x‖ = 1) : x ∈ S := by
  simpa [Metric.mem_sphere, dist_zero_right] using hx

private def circleVec (x y : V) (t : ℝ) : V := Real.cos t • x + Real.sin t • y

private lemma inner_circle (p x y : V) (t : ℝ) :
    ⟪p, circleVec x y t⟫ = ⟪p, x⟫ * Real.cos t + ⟪p, y⟫ * Real.sin t := by
  simp [circleVec, inner_add_right, real_inner_smul_right, mul_comm]

private lemma circle_unit {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫ = 0) (t : ℝ) : ‖circleVec x y t‖ = 1 := by
  have hh : ⟪y, x⟫ = 0 := (real_inner_comm x y).trans hxy
  have h : ‖circleVec x y t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_circle]
    simp only [circleVec, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hx, hy, hxy, hh, one_pow, mul_one, mul_zero, zero_add, add_zero]
    nlinarith [Real.sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg (circleVec x y t)]

private lemma avoids {N : ℕ} (p : Fin N → S) (s : Finset (Fin N)) :
    ∃ x : V, ∀ i ∈ s, ⟪(p i : V), x⟫ ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨x, hx⟩ := ih
    let bad : Fin N → ℝ := fun i => -⟪(p i : V), x⟫ / ⟪(p i : V), (p j : V)⟫
    obtain ⟨t, ht⟩ := (Set.finite_range bad).exists_notMem
    refine ⟨x + t • (p j : V), fun i hi h => ?_⟩
    rw [inner_add_right, real_inner_smul_right] at h
    by_cases hden : ⟪(p i : V), (p j : V)⟫ = 0
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [real_inner_self_eq_norm_sq, unit_norm] at hden
        norm_num at hden
      · exact hx i hi (by simpa [hden] using h)
    · apply ht
      refine ⟨i, ?_⟩
      exact ((eq_div_iff hden).2 (by linarith)).symm

private lemma product_max {N : ℕ} (hN : 0 < N) (p : Fin N → S) :
    ∃ x : S, (∏ i, ⟪(p i : V), (x : V)⟫) ≠ 0 ∧
      ∀ y : S, |∏ i, ⟪(p i : V), (y : V)⟫| ≤ |∏ i, ⟪(p i : V), (x : V)⟫| := by
  obtain ⟨w, hw⟩ := avoids p Finset.univ
  have hw0 : w ≠ 0 := by
    intro he
    exact hw ⟨0, hN⟩ (Finset.mem_univ _) (by simp [he])
  let v : V := ‖w‖⁻¹ • w
  have hnv : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hprod : (∏ i, ⟪(p i : V), v⟫) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    rw [show v = ‖w‖⁻¹ • w from rfl, real_inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw0)) (hw i hi)
  let f := fun y : V => |∏ i, ⟪(p i : V), y⟫|
  have hf : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn
    ⟨v, unit_mem hnv⟩ hf.continuousOn
  have hpos : 0 < f x := (abs_pos.mpr hprod).trans_le (hmax (unit_mem hnv))
  exact ⟨⟨x, hx⟩, abs_pos.mp hpos, fun y => hmax y.property⟩

private lemma halfStep (N : ℕ) (hN : 0 < N) :
    Real.pi / (2 * N) ∈ Set.Ioc 0 (Real.pi / 2) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨by positivity, ?_⟩
  apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
  linarith

private lemma upper_inner {N : ℕ} (hN : 0 < N) (p : Fin N → S) :
    ∃ x : S, ∀ i, Real.sin (Real.pi / (2 * N)) ≤ |⟪(p i : V), (x : V)⟫| := by
  obtain ⟨x, hx, hmax⟩ := product_max hN p
  refine ⟨x, fun j => ?_⟩
  by_contra! hj
  let a := fun i => ⟪(p i : V), (x : V)⟫
  let α := a j
  let m := |α|
  have hα : α ≠ 0 := (Finset.prod_ne_zero_iff.mp hx) j (Finset.mem_univ _)
  have hm : 0 < m := abs_pos.mpr hα
  have hm1 : m < 1 := hj.trans_le (Real.sin_le_one _)
  let r := Real.arcsin m
  have hr0 : 0 < r := by
    have hh := Real.arcsin_lt_arcsin (x := 0) (by norm_num) hm hm1.le
    simpa [r] using hh
  have hr : r < Real.pi / (2 * N) := by
    have hh := halfStep N hN
    rw [← Real.arcsin_sin (by linarith [hh.1, Real.pi_pos]) hh.2]
    exact Real.arcsin_lt_arcsin (by linarith) hj (Real.sin_le_one _)
  have hsr : Real.sin r = m := Real.sin_arcsin (by linarith) hm1.le
  let C₀ := Real.cos r
  have hC : 0 < C₀ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], hr.trans_le (halfStep N hN).2⟩
  have hC2 : C₀ ^ 2 = 1 - α ^ 2 := by
    have h := Real.sin_sq_add_cos_sq r
    rw [hsr, show m ^ 2 = α ^ 2 from sq_abs α] at h
    dsimp [C₀]
    linarith
  let w : V := (p j : V) - α • (x : V)
  have hxw : ⟪(x : V), w⟫ = 0 := by
    rw [show w = (p j : V) - α • (x : V) from rfl, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, unit_norm, real_inner_comm (p j : V) (x : V)]
    simp [α, a]
  have hpw : ⟪(p j : V), w⟫ = C₀ ^ 2 := by
    rw [show w = (p j : V) - α • (x : V) from rfl, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, unit_norm, hC2]
    change 1 ^ 2 - α * α = 1 - α ^ 2
    ring
  have hnw : ‖w‖ = C₀ := by
    have hh : ‖w‖ ^ 2 = C₀ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => arg 2; change (p j : V) - α • (x : V)
      rw [inner_sub_left, real_inner_smul_left, hpw, hxw]
      ring
    nlinarith [norm_nonneg w]
  let v : V := (-α / (m * C₀)) • w
  have hnv : ‖v‖ = 1 := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_mul, hnw,
      abs_of_pos hm, abs_of_pos hC]
    change m / (m * C₀) * C₀ = 1
    field_simp
  have hxv : ⟪(x : V), v⟫ = 0 := by simp [v, real_inner_smul_right, hxw]
  let b := fun i => ⟪(p i : V), v⟫
  have hroot : a j * Real.cos r + b j * Real.sin r = 0 := by
    rw [hsr]
    change α * C₀ + ⟪(p j : V), (-α / (m * C₀)) • w⟫ * m = 0
    rw [real_inner_smul_right, hpw]
    field_simp
    ring
  let s : ℝ := (∏ i, a i)⁻¹
  apply no_close_zero hN a b s hr0 hr
  · intro t
    let y : S := ⟨circleVec (x : V) v t, unit_mem (circle_unit (unit_norm x) hnv hxv t)⟩
    have hh := hmax y
    change |∏ i, ⟪(p i : V), circleVec (x : V) v t⟫| ≤ |∏ i, a i| at hh
    simp only [inner_circle] at hh
    dsimp [s]
    rw [abs_mul, abs_inv, ← div_eq_inv_mul, div_le_one (abs_pos.mpr hx)]
    exact hh
  · simpa [s] using inv_mul_cancel₀ hx
  · rw [Finset.prod_eq_zero (Finset.mem_univ j) hroot, mul_zero]

private def axis (i : Fin 3) : V := EuclideanSpace.single i 1

private lemma axis_unit (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis]

/-- Equally spaced projective directions in a plane attain the opposite bound. -/
private lemma lower_inner {N : ℕ} (hN : 0 < N) :
    ∃ p : Fin N → S, ∀ x : S, ∃ i, |⟪(p i : V), (x : V)⟫| ≤ Real.sin (Real.pi / (2 * N)) := by
  let δ : ℝ := Real.pi / N
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hNd : (N : ℝ) * δ = Real.pi := by
    have hn : (N : ℝ) ≠ 0 := by positivity
    dsimp [δ]
    field_simp
  have hd2 : δ / 2 = Real.pi / (2 * N) := by dsimp [δ]; ring
  let θ := fun i : Fin N => ((i.val : ℝ) + 1 / 2) * δ
  have horth : ⟪axis 0, axis 1⟫ = 0 := by
    simp [axis, EuclideanSpace.inner_single_left]
  refine ⟨fun i => ⟨circleVec (axis 0) (axis 1) (θ i),
    unit_mem (circle_unit (axis_unit _) (axis_unit _) horth _)⟩, fun x => ?_⟩
  let z : ℂ := ⟨(x : V) 0, (x : V) 1⟩
  have hnz : ‖z‖ ≤ 1 := by
    have hh := EuclideanSpace.norm_sq_eq (x : V)
    rw [unit_norm x, Fin.sum_univ_three] at hh
    have hz := Complex.sq_norm z
    rw [Complex.normSq_apply] at hz
    change ‖z‖ ^ 2 = (x : V) 0 * (x : V) 0 + (x : V) 1 * (x : V) 1 at hz
    simp only [Real.norm_eq_abs, sq_abs] at hh
    nlinarith [sq_nonneg ((x : V) 2)]
  have inner_eq (i : Fin N) : ⟪circleVec (axis 0) (axis 1) (θ i), (x : V)⟫ =
      ‖z‖ * Real.cos (θ i - z.arg) := by
    rw [real_inner_comm, inner_circle, Real.cos_sub]
    have h₀ : ⟪(x : V), axis 0⟫ = z.re := by simp [z, axis, EuclideanSpace.inner_single_right]
    have h₁ : ⟪(x : V), axis 1⟫ = z.im := by simp [z, axis, EuclideanSpace.inner_single_right]
    rw [h₀, h₁, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
    ring
  let u := toIcoMod Real.pi_pos 0 (z.arg + Real.pi / 2)
  have hu : u ∈ Set.Ico 0 Real.pi := by
    simpa [u] using toIcoMod_mem_Ico Real.pi_pos 0 (z.arg + Real.pi / 2)
  let k := ⌊u / δ⌋
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (div_nonneg hu.1 hd.le)
  have hkN : k < (N : ℤ) := by
    have h : (k : ℝ) < N := (Int.floor_le _).trans_lt ((div_lt_iff₀ hd).mpr (hNd ▸ hu.2))
    exact_mod_cast h
  let i : Fin N := ⟨k.toNat, by omega⟩
  have hik : (i.val : ℝ) = (k : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk0
  have hu₀ : (k : ℝ) * δ ≤ u := (le_div_iff₀ hd).mp (Int.floor_le _)
  have hu₁ : u < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  have hnear : |θ i - u| ≤ δ / 2 := by
    rw [abs_le]
    dsimp [θ]
    rw [hik]
    constructor <;> linarith
  let j := toIcoDiv Real.pi_pos 0 (z.arg + Real.pi / 2)
  have hj : z.arg + Real.pi / 2 - u = (j : ℝ) * Real.pi := by
    rw [← zsmul_eq_mul]
    exact self_sub_toIcoMod Real.pi_pos 0 (z.arg + Real.pi / 2)
  have hcos : |Real.cos (θ i - z.arg)| = |Real.sin (θ i - u)| := by
    rw [show θ i - z.arg = (θ i - u + Real.pi / 2) - (j : ℝ) * Real.pi by linarith,
      Real.cos_sub_int_mul_pi, Real.cos_add_pi_div_two, abs_mul, abs_neg, abs_zpow]
    simp
  refine ⟨i, ?_⟩
  change |⟪circleVec (axis 0) (axis 1) (θ i), (x : V)⟫| ≤ _
  rw [inner_eq, abs_mul, abs_of_nonneg (norm_nonneg _), hcos]
  refine (mul_le_of_le_one_left (abs_nonneg _) hnz).trans ?_
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (hnear.trans (by
    rw [hd2]; linarith [(halfStep N hN).2, Real.pi_pos])), ← hd2]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg (θ i - u), Real.pi_pos])
    (hd2 ▸ (halfStep N hN).2) hnear

private lemma dist_upper {p n : V} {d : ℝ} (hd : d ∈ Set.Ioc 0 (Real.pi / 2))
    (h : Real.sin d ≤ |⟪p, n⟫|) : projDist p n ≤ Real.cos d := by
  have hs : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd.1.le
    (by linarith [hd.2, Real.pi_pos])
  have hc : 0 ≤ Real.cos d := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hd.1, Real.pi_pos], hd.2⟩
  have hsq := (sq_le_sq₀ hs (abs_nonneg _)).mpr h
  rw [sq_abs] at hsq
  exact (Real.sqrt_le_left hc).2 (by linarith [Real.sin_sq_add_cos_sq d])

private lemma dist_lower {p n : V} {d : ℝ} (hd : d ∈ Set.Ioc 0 (Real.pi / 2))
    (h : |⟪p, n⟫| ≤ Real.sin d) : Real.cos d ≤ projDist p n := by
  have hs : 0 ≤ Real.sin d := (abs_nonneg _).trans h
  have hc : 0 ≤ Real.cos d := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hd.1, Real.pi_pos], hd.2⟩
  have hsq := (sq_le_sq₀ (abs_nonneg _) hs).mpr h
  rw [sq_abs] at hsq
  exact (Real.le_sqrt hc (by linarith [Real.sin_sq_add_cos_sq d, sq_nonneg (Real.cos d)])).2
    (by linarith [Real.sin_sq_add_cos_sq d])

theorem OMA.solution : type_of% @OMA.S_mo_317052.main := by
  intro N hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let n₀ : S := ⟨axis 0, unit_mem (axis_unit 0)⟩
  have : Nonempty S := ⟨n₀⟩
  let d : ℝ := Real.pi / (2 * N)
  have hd := halfStep N hN
  let f := fun (p : Fin N → S) (n : S) (i : Fin N) => projDist (p i : V) (n : V)
  have h1 (p : Fin N → S) (n : S) (i : Fin N) : f p n i ≤ 1 :=
    (Real.sqrt_le_left (by norm_num)).2 (by nlinarith [sq_nonneg ⟪(p i : V), (n : V)⟫])
  have hb (p : Fin N → S) (n : S) : BddAbove (Set.range (f p n)) :=
    ⟨1, Set.forall_mem_range.mpr (h1 p n)⟩
  have hl (p : Fin N → S) : BddBelow (Set.range (fun n => ⨆ i, f p n i)) := by
    refine ⟨0, Set.forall_mem_range.mpr (fun n => ?_)⟩
    exact (Real.sqrt_nonneg _).trans (le_ciSup (hb p n) ⟨0, hN⟩)
  change (⨆ p, ⨅ n, ⨆ i, f p n i) = Real.cos d
  apply le_antisymm
  · apply ciSup_le
    intro p
    obtain ⟨n, hn⟩ := upper_inner hN p
    exact (ciInf_le (hl p) n).trans (ciSup_le fun i => dist_upper hd (hn i))
  · obtain ⟨p, hp⟩ := lower_inner hN
    have ht (p : Fin N → S) : (⨅ n, ⨆ i, f p n i) ≤ 1 :=
      (ciInf_le (hl p) n₀).trans (ciSup_le fun i => h1 p n₀ i)
    refine le_trans ?_ (le_ciSup ⟨1, Set.forall_mem_range.mpr ht⟩ p)
    apply le_ciInf
    intro n
    obtain ⟨i, hi⟩ := hp n
    exact (dist_lower hd hi).trans (le_ciSup (hb p n) i)
