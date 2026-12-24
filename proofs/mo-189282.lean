import OMAStatements.S_mo_189282

open OMA.S_mo_189282
open MvPolynomial
namespace OMA.P_mo_189282

abbrev E := Fin 3 → ℝ

lemma poly_deriv (f : MvPolynomial (Fin 3) ℝ) (y : E) :
    ∃ d : E →L[ℝ] ℝ, HasStrictFDerivAt (fun z : E => aeval z f) d y ∧
      ∀ i : Fin 3, d (Pi.single i 1) = polyGrad f y i := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, ?_⟩
    · simpa using (hasStrictFDerivAt_const (𝕜 := ℝ) a y)
    · intro i; simp [polyGrad]
  | add p q hp hq =>
    obtain ⟨d, hd, hda⟩ := hp
    obtain ⟨e, he, hea⟩ := hq
    refine ⟨d + e, ?_, ?_⟩
    · simpa only [map_add] using hd.fun_add he
    · intro i
      simp only [polyGrad] at hda hea
      simp [polyGrad, hda, hea]
  | mul_X p j hp =>
    obtain ⟨d, hd, hda⟩ := hp
    let e : E →L[ℝ] ℝ := ContinuousLinearMap.proj j
    refine ⟨aeval y p • e + y j • d, ?_, ?_⟩
    · simpa [e, Pi.mul_def] using hd.mul e.hasStrictFDerivAt
    · intro i
      simp only [polyGrad] at hda
      by_cases h : i = j
      · subst j
        simp [e, polyGrad, pderiv_mul, hda] <;> ring
      · simp [e, Pi.single_eq_of_ne (Ne.symm h), polyGrad, pderiv_mul,
          pderiv_X_of_ne (Ne.symm h), hda]

lemma dist_deriv (x y : E) :
    ∃ d : E →L[ℝ] ℝ, HasStrictFDerivAt (sqDist x) d y ∧
      ∀ i : Fin 3, d (Pi.single i 1) = 2 * (y i - x i) := by
  classical
  let d : Fin 3 → E →L[ℝ] ℝ := fun i => (2 * (y i - x i)) • ContinuousLinearMap.proj i
  refine ⟨∑ i, d i, ?_, ?_⟩
  · unfold sqDist
    apply HasStrictFDerivAt.fun_sum
    intro i hi
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasStrictFDerivAt (x := y)
    simpa [d, nsmul_eq_mul] using (h.sub_const (x i)).pow 2
  · intro i
    simp [d, Pi.single_apply, mul_ite, Finset.sum_ite_eq']

lemma sq_nonneg (x y : E) : 0 ≤ sqDist x y := by
  unfold sqDist; positivity

lemma sq_zero (x y : E) (h : sqDist x y = 0) : x = y := by
  funext i
  have hle := Finset.single_le_sum (f := fun j => (y j - x j)^2)
    (fun j _ => _root_.sq_nonneg (y j - x j)) (Finset.mem_univ i)
  unfold sqDist at h
  rw [h] at hle
  nlinarith

lemma sphere_mem (y : E) : y ∈ zeroSet spherePoly ↔ ∑ i, y i ^ 2 = 1 := by
  simp [zeroSet, spherePoly, Fin.sum_univ_three, sub_eq_zero]

lemma ell_grad (a y : E) (i : Fin 3) :
    polyGrad (ellipsoidPoly a) y i = 2 * a i * y i := by
  classical
  simp [polyGrad, ellipsoidPoly, map_sub, map_sum, pderiv_mul, pderiv_pow, pderiv_X,
    Pi.single_apply, apply_ite, mul_ite, Finset.sum_ite_eq', mul_assoc, mul_comm, mul_left_comm]

lemma sphere_grad (y : E) (i : Fin 3) : polyGrad spherePoly y i = 2 * y i := by
  have hs : spherePoly = ellipsoidPoly (fun _ => 1) := by
    simp [spherePoly, ellipsoidPoly, Fin.sum_univ_three, add_assoc]
  rw [hs, ell_grad]
  ring

lemma unit_scale (x y : E) (c : ℝ) (hc : ∀ i, x i = c * y i)
    (hy : ∑ i, y i ^ 2 = 1) : sqDist 0 x = c^2 := by
  simp only [sqDist, Pi.zero_apply, sub_zero]
  simp_rw [hc, mul_pow, ← Finset.mul_sum]
  rw [hy, mul_one]

lemma dist_scale (x p y : E) (c : ℝ) (hc : ∀ i, x i = c * p i)
    (hp : ∑ i, p i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1) :
    sqDist x y - sqDist x p = c * sqDist p y := by
  simp only [Fin.sum_univ_three] at hp hy
  simp only [sqDist, Fin.sum_univ_three, hc]
  linear_combination (1-c) * (hy - hp)

lemma sphere_part : IsCompact (zeroSet spherePoly) ∧ (zeroSet spherePoly).Nonempty ∧
    (∀ x : E, x ≠ 0 →
      let r : ℝ := Real.sqrt (sqDist 0 x)
      let yPos : E := fun i => x i / r
      let yNeg : E := fun i => -x i / r
      yPos ≠ yNeg ∧
      {y ∈ zeroSet spherePoly | ∃ lam : ℝ, ∀ i : Fin 3,
        y i - x i = lam * polyGrad spherePoly y i} = {yPos, yNeg} ∧
      (∀ y ∈ zeroSet spherePoly, sqDist x yPos ≤ sqDist x y ∧ sqDist x y ≤ sqDist x yNeg) ∧
      (∀ y ∈ zeroSet spherePoly, sqDist x y = sqDist x yPos → y = yPos)) ∧
    (∀ y ∈ zeroSet spherePoly, sqDist 0 y = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun y : E => ∑ i : Fin 3, y i ^ 2) := by fun_prop
    have hs : IsClosed (zeroSet spherePoly) := by
      convert (isClosed_singleton (x := (1 : ℝ))).preimage hc using 1
      ext y; simp [sphere_mem]
    apply (isCompact_pi_infinite (s := fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1)
      (fun _ => isCompact_Icc)).of_isClosed_subset hs
    intro y hy
    rw [sphere_mem] at hy
    intro i
    have hl := Finset.single_le_sum (f := fun j => y j ^ 2)
      (fun j _ => _root_.sq_nonneg (y j)) (Finset.mem_univ i)
    rw [hy] at hl
    exact ⟨by nlinarith, by nlinarith⟩
  · refine ⟨Pi.single 0 1, ?_⟩
    simp [sphere_mem, Pi.single_apply, Fin.sum_univ_three]
  · intro x hx
    let r := Real.sqrt (sqDist 0 x)
    let p : E := fun i => x i / r
    let n : E := fun i => -x i / r
    change p ≠ n ∧ _ ∧ _ ∧ _
    have hr2 : r^2 = sqDist 0 x := Real.sq_sqrt (sq_nonneg _ _)
    have hr : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (sq_nonneg _ _) (fun h => hx (sq_zero _ _ h.symm).symm))
    have hpX : ∀ i, x i = r * p i := by intro i; dsimp [p]; field_simp
    have hnX : ∀ i, x i = -r * n i := by intro i; dsimp [n]; field_simp
    have hp : ∑ i, p i ^ 2 = 1 := by
      have h := hr2
      simp only [sqDist, Pi.zero_apply, sub_zero] at h
      simp_rw [hpX, mul_pow, ← Finset.mul_sum] at h
      exact (mul_left_cancel₀ (pow_ne_zero _ hr.ne') (by simpa using h.symm))
    have hn : ∑ i, n i ^ 2 = 1 := by
      have hh : ∀ i, n i ^ 2 = p i ^ 2 := by intro i; dsimp [n,p]; ring
      simpa only [hh] using hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      apply hx
      funext i
      have h1 := hpX i
      have h2 := hnX i
      rw [← h] at h2
      have hh : p i = 0 := by nlinarith
      simp [h1, hh]
    · ext y
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, sphere_mem]
      constructor
      · rintro ⟨hy, l, hl⟩
        have hc : ∀ i, x i = (1-2*l) * y i := by
          intro i; specialize hl i; rw [sphere_grad] at hl; linarith
        have hh := unit_scale x y (1-2*l) hc hy
        rw [← hr2] at hh
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
        · left; funext i
          change y i = x i / r
          apply (eq_div_iff hr.ne').2
          rw [hc i, h]; ring
        · right; funext i
          change y i = -x i / r
          apply (eq_div_iff hr.ne').2
          rw [hc i, h]; ring
      · rintro (rfl | rfl)
        · refine ⟨hp, (1-r)/2, fun i => ?_⟩
          change p i - x i = (1-r)/2 * polyGrad spherePoly p i
          rw [sphere_grad, hpX i]; ring
        · refine ⟨hn, (1+r)/2, fun i => ?_⟩
          change n i - x i = (1+r)/2 * polyGrad spherePoly n i
          rw [sphere_grad, hnX i]; ring
    · intro y hy
      rw [sphere_mem] at hy
      have h1 := dist_scale x p y r hpX hp hy
      have h2 := dist_scale x n y (-r) hnX hn hy
      constructor <;> nlinarith [mul_nonneg hr.le (sq_nonneg p y), mul_nonneg hr.le (sq_nonneg n y)]
    · intro y hy he
      have h := dist_scale x p y r hpX hp ((sphere_mem y).mp hy)
      rw [he, sub_self] at h
      exact (sq_zero p y ((mul_eq_zero.mp h.symm).resolve_left hr.ne')).symm
  · intro y hy
    simpa [sqDist] using (sphere_mem y).mp hy

lemma secular_part (a x : E) (ha : ∀ i, 0 < a i) :
    (secularPoly a x).natDegree = 6 ∧
    (∀ y ∈ zeroSet (ellipsoidPoly a), ∀ lam : ℝ,
      (∀ i : Fin 3, y i - x i = lam * polyGrad (ellipsoidPoly a) y i) →
      (secularPoly a x).eval lam = 0 ∧
      ((∀ i, x i ≠ 0) →
        ∀ i : Fin 3, 1 - 2 * lam * a i ≠ 0 ∧ y i = x i / (1 - 2 * lam * a i))) := by
  classical
  constructor
  · let q : Fin 3 → Polynomial ℝ := fun i => (1 - Polynomial.C (2*a i) * Polynomial.X)^2
    have hd : ∀ i, (q i).natDegree = 2 := by
      intro i
      have h := Polynomial.natDegree_C_mul_X (2*a i) (mul_ne_zero (by norm_num) (ha i).ne')
      dsimp [q]
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_sub_eq_right_of_natDegree_lt]
      · omega
      · rw [h, Polynomial.natDegree_one]; decide
    have hne : ∀ i, q i ≠ 0 := by
      intro i hi; simpa [hi] using hd i
    have hprod : (∏ i, q i).natDegree = 6 := by
      rw [Polynomial.natDegree_prod _ _ (fun i _ => hne i)]
      simp [hd]
    unfold secularPoly
    change ((∑ i : Fin 3, Polynomial.C (a i * x i ^ 2) *
      ∏ j ∈ Finset.univ.erase i, q j) - (∏ j, q j)).natDegree = 6
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt, hprod]
    rw [hprod]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := 4) fun i hi => ?_) (by decide)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_prod _ _ (fun j _ => hne j)]
    simp [hd, Finset.card_erase_of_mem]
  · intro y hy l hl
    have hsum : ∑ i, a i * y i ^ 2 = 1 := by
      simpa [zeroSet, ellipsoidPoly, sub_eq_zero] using hy
    have hc : ∀ i, x i = y i * (1-2*l*a i) := by
      intro i; specialize hl i; rw [ell_grad] at hl; linarith
    constructor
    · simp only [secularPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_prod]
      let b : Fin 3 → ℝ := fun i => (1-2*a i*l)^2
      change (∑ i : Fin 3, (a i * x i^2) * ∏ j ∈ Finset.univ.erase i, b j) - ∏ j, b j = 0
      have ht : ∀ i : Fin 3, x i^2 = y i^2 * b i := by intro i; rw [hc i]; dsimp [b]; ring
      simp_rw [ht]
      have H : ∀ i : Fin 3, a i * (y i^2 * b i) * (∏ j ∈ Finset.univ.erase i, b j) =
          (a i * y i^2) * ∏ j, b j := by
        intro i
        rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)]
        ring
      simp_rw [H, ← Finset.sum_mul, hsum, one_mul, sub_self]
    · intro hx i
      have hne : 1 - 2*l*a i ≠ 0 := by
        intro h; apply hx i; rw [hc i, h, mul_zero]
      exact ⟨hne, (eq_div_iff hne).2 (hc i).symm⟩

end OMA.P_mo_189282

open OMA.P_mo_189282

theorem OMA.solution : type_of% @OMA.S_mo_189282.main := by
  refine ⟨?_, ?_, sphere_part, secular_part⟩
  · intro f hn hk x hx
    have hcont : Continuous (sqDist x) := by unfold sqDist; fun_prop
    obtain ⟨y, hy, hm⟩ := hk.exists_isMinOn hn hcont.continuousOn
    refine ⟨y, hy, hm, lt_of_le_of_ne (sq_nonneg x y) ?_⟩
    intro h
    exact hx ((sq_zero x y h.symm) ▸ hy)
  · intro f x y hy hm hg
    obtain ⟨d, hd, hda⟩ := poly_deriv f y
    obtain ⟨e, he, hea⟩ := dist_deriv x y
    have hy' : aeval y f = 0 := hy
    have hex : IsLocalExtrOn (sqDist x) {z : E | aeval z f = aeval y f} y := by
      rw [hy']
      exact Or.inl hm
    obtain ⟨a,b,hab,h⟩ := hex.exists_multipliers_of_hasStrictFDerivAt_1d hd he
    have hcoord (i : Fin 3) : a * polyGrad f y i + b * (2 * (y i - x i)) = 0 := by
      have hh := congrArg (fun m : E →L[ℝ] ℝ => m (Pi.single i 1)) h
      simpa [hda, hea] using hh
    have hb : b ≠ 0 := by
      intro hz
      have ha : a ≠ 0 := by intro ha; exact hab (by simp [ha,hz])
      apply hg
      funext i
      have hh := hcoord i
      simp [hz, ha] at hh
      exact hh
    refine ⟨-a / (2*b), fun i => ?_⟩
    have hh := hcoord i
    field_simp
    linarith
