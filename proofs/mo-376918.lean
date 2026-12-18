import OMAStatements.S_mo_376918

open OMA.S_mo_376918

lemma lin_pt {A : Type} [NonUnitalNonAssocCommRing A] [Module ℝ A] [IsCommJordan A]
    (a b d w : A) :
    (a * ((b * d) * w) - (b * d) * (a * w)) + (b * ((d * a) * w) - (d * a) * (b * w))
      + (d * ((a * b) * w) - (a * b) * (d * w)) = 0 := by
  have h := two_nsmul_lie_lmul_lmul_add_add_eq_zero a b d
  have h2 := DFunLike.congr_fun h w
  simp [Ring.lie_def, AddMonoid.End.mulLeft, AddMonoid.End.coe_mul] at h2
  have h3 : (2 : ℝ) • ((a * ((b * d) * w) - (b * d) * (a * w)) +
      (b * ((d * a) * w) - (d * a) * (b * w))
      + (d * ((a * b) * w) - (a * b) * (d * w))) = 0 := by
    rw [two_smul, ← two_nsmul]
    exact h2
  rcases smul_eq_zero.mp h3 with h4 | h4
  · norm_num at h4
  · exact h4

lemma comm_orth {A : Type} [NonUnitalNonAssocCommRing A] [Module ℝ A] [IsCommJordan A]
    (a b : A) (ha : a * a = a) (hab : a * b = 0) (w : A) :
    a * (b * w) = b * (a * w) := by
  have h := lin_pt a a b w
  have hba : b * a = 0 := by rw [mul_comm]; exact hab
  rw [hab, hba, ha] at h
  simp only [zero_mul, mul_zero, sub_zero, zero_add, add_zero] at h
  have h' : b * (a * w) - a * (b * w) = 0 := by
    simpa using h
  exact (sub_eq_zero.mp h').symm

lemma cubic_idem {A : Type} [NonUnitalNonAssocCommRing A] [Module ℝ A] [IsCommJordan A]
    (a : A) (ha : a * a = a) (y : A) :
    (2 : ℝ) • (a * (a * (a * y))) - (3 : ℝ) • (a * (a * y)) + a * y = 0 := by
  have h := lin_pt a a y a
  have t1 : a * ((a * y) * a) = a * (a * (a * y)) := by rw [mul_comm (a * y) a]
  have t2 : (a * y) * (a * a) = a * (a * y) := by rw [ha, mul_comm]
  have t3 : a * ((y * a) * a) = a * (a * (a * y)) := by rw [mul_comm y a, mul_comm (a * y) a]
  have t4 : (y * a) * (a * a) = a * (a * y) := by rw [ha, mul_comm y a, mul_comm]
  have t5 : y * ((a * a) * a) = a * y := by rw [ha, ha, mul_comm]
  have t6 : (a * a) * (y * a) = a * (a * y) := by rw [ha, mul_comm y a]
  rw [t1, t2, t3, t4, t5, t6] at h
  linear_combination (norm := module) h

lemma sq_pos {A : Type} [AddCommGroup A] [Module ℝ A] (B : LinearMap.BilinForm ℝ A)
    (hp : ∀ y, y ≠ 0 → 0 < B y y) (E : A → A)
    (hid : ∀ y, E (E y) = E y) (hE : ∀ x y, B (E x) y = B x (E y)) (y : A) :
    0 ≤ B (E y) y ∧ (B (E y) y = 0 → E y = 0) := by
  have h1 : B (E y) y = B (E y) (E y) := by
    calc B (E y) y = B (E (E y)) y := by rw [hid]
      _ = B (E y) (E y) := hE (E y) y
  rw [h1]
  refine ⟨?_, ?_⟩
  · by_cases h : E y = 0
    · rw [h]; simp
    · exact (hp _ h).le
  · intro h0
    by_contra hne
    exact absurd h0 (hp _ hne).ne'

lemma pos_F {A : Type} [AddCommGroup A] [Module ℝ A] (B : LinearMap.BilinForm ℝ A)
    (hp : ∀ y, y ≠ 0 → 0 < B y y) (F : A →ₗ[ℝ] A)
    (hF : ∀ x y, B (F x) y = B x (F y))
    (hc : ∀ y, (2 : ℝ) • F (F (F y)) - (3 : ℝ) • F (F y) + F y = 0) (y : A) :
    0 ≤ B (F y) y ∧ (B (F y) y = 0 → F y = 0) := by
  have h1 := sq_pos B hp (fun y => (2 : ℝ) • F (F y) - F y) (by
    intro y
    simp only [map_sub, map_smul]
    linear_combination (norm := module) (2 : ℝ) • hc (F y) + hc y) (by
    intro x y
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hF, smul_eq_mul]
    ) y
  have h2 := sq_pos B hp (fun y => (4 : ℝ) • F y - (4 : ℝ) • F (F y)) (by
    intro y
    simp only [map_sub, map_smul]
    linear_combination (norm := module) (8 : ℝ) • hc (F y) - (4 : ℝ) • hc y) (by
    intro x y
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hF, smul_eq_mul]
    ) y
  have h3 : B (F y) y = B ((2 : ℝ) • F (F y) - F y) y + (1 / 2 : ℝ) * B ((4 : ℝ) • F y - (4 : ℝ) • F (F y)) y := by
    have : F y = ((2 : ℝ) • F (F y) - F y) + (1 / 2 : ℝ) • ((4 : ℝ) • F y - (4 : ℝ) • F (F y)) := by
      module
    conv_lhs => rw [this]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  refine ⟨by rw [h3]; positivity, ?_⟩
  intro h0
  rw [h3] at h0
  have e1 : B ((2 : ℝ) • F (F y) - F y) y = 0 := by linarith
  have e2 : B ((4 : ℝ) • F y - (4 : ℝ) • F (F y)) y = 0 := by linarith
  have f1 := a2 e1
  have f2 := b2 e2
  have : F y = ((2 : ℝ) • F (F y) - F y) + (1 / 2 : ℝ) • ((4 : ℝ) • F y - (4 : ℝ) • F (F y)) := by
    module
  rw [this, f1, f2]
  simp

open Polynomial in
lemma eig_mem {A : Type} [AddCommGroup A] [Module ℝ A] {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : A →ₗ[ℝ] A) (s : ι → ℝ)
    (hdec : ∀ y, ∃ w : ι → A, y = ∑ p, w p ∧ ∀ p, T (w p) = s p • w p) (μ : ℝ) (y : A)
    (hy : y ≠ 0) (hT : T y = μ • y) : ∃ p, μ = s p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw, hws⟩ := hdec y
  have h1 : (aeval T (∏ p, (X - C (s p)) : ℝ[X])) y = 0 := by
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hq : (∏ p, (X - C (s p)) : ℝ[X]) =
        (∏ p' ∈ Finset.univ.erase p, (X - C (s p'))) * (X - C (s p)) := by
      rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ (fun p' => (X - C (s p') : ℝ[X]))
        (Finset.mem_univ p)).symm
    rw [hq, map_mul, Module.End.mul_apply]
    have : (aeval T (X - C (s p) : ℝ[X])) (w p) = 0 := by
      simp [hws p, Module.algebraMap_end_apply]
    rw [this]; simp
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hT] at h1
  have h2 : (∏ p, (X - C (s p)) : ℝ[X]).eval μ ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun p _ => ?_
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (hcon p)
  rcases smul_eq_zero.mp h1 with h | h
  · exact h2 h
  · exact hy h

theorem OMA.solution : type_of% @OMA.S_mo_376918.main := by
  intro A _ _ _ _ _ B _ hp hassoc e he r c hidem horth hsum lam x hx
  obtain ⟨F, hFdef⟩ : ∃ F : Fin r → A →ₗ[ℝ] A, ∀ k y, F k y = c k * y :=
    ⟨fun k => LinearMap.mulLeft ℝ (c k), fun k y => rfl⟩
  have hcomm : ∀ i j y, F i (F j y) = F j (F i y) := by
    intro i j y
    by_cases h : i = j
    · rw [h]
    · rw [hFdef, hFdef, hFdef, hFdef]
      exact comm_orth (c i) (c j) (hidem i) (horth i j h) y
  have hcub : ∀ k y, (2 : ℝ) • F k (F k (F k y)) - (3 : ℝ) • F k (F k y) + F k y = 0 := by
    intro k y
    simp only [hFdef]
    exact cubic_idem (c k) (hidem k) y
  have hsym : ∀ k x y, B (F k x) y = B x (F k y) := by
    intro k x y
    rw [hFdef, hFdef]
    exact hassoc _ _ _
  have hsumF : ∀ y, ∑ k, F k y = y := by
    intro y
    simp only [hFdef]
    rw [← Finset.sum_mul, hsum, he]
  have hposi := fun k y => pos_F B hp (F k) (hsym k) (hcub k) y
  have hZ : ∀ (y : A) (S : Finset (Fin r)), ∑ k ∈ S, B (F k y) y = B y y →
      ∀ k, k ∉ S → F k y = 0 := by
    intro y S hS k hk
    have htot : ∑ k, B (F k y) y = B y y := by
      have := congrArg (fun v => B v y) (hsumF y)
      simp only [map_sum, LinearMap.sum_apply] at this
      exact this
    have h0 : ∑ k ∈ Finset.univ \ S, B (F k y) y = 0 := by
      have := Finset.sum_sdiff (f := fun k => B (F k y) y) (Finset.subset_univ S)
      linarith
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => (hposi k y).1)).mp h0 k
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)
    exact (hposi k y).2 h1
  have hE1 : ∀ i y, F i ((2 : ℝ) • F i (F i y) - F i y) = (2 : ℝ) • F i (F i y) - F i y := by
    intro i y
    simp only [map_sub, map_smul]
    linear_combination (norm := module) hcub i y
  have hE1o : ∀ i k y, k ≠ i → F k ((2 : ℝ) • F i (F i y) - F i y) = 0 := by
    intro i k y hki
    exact hZ _ {i} (by rw [Finset.sum_singleton, hE1]) k (by simpa using hki)
  have hhalf : ∀ i j y, j ≠ i → (2 : ℝ) • F i (F i (F j y)) = F i (F j y) := by
    intro i j y hji
    have h0 := hE1o i j y hji
    simp only [map_sub, map_smul] at h0
    have c1 := hcomm i j y
    have c2 := hcomm i j (F i y)
    rw [c1, c2]
    linear_combination (norm := module) h0
  obtain ⟨G, hGdef⟩ : ∃ G : Fin r → Fin r → A → A, ∀ i j y,
      G i j y = (2 : ℝ) • F i (F j y) - (if i = j then F i y else 0) :=
    ⟨fun i j y => (2 : ℝ) • F i (F j y) - (if i = j then F i y else 0), fun _ _ _ => rfl⟩
  have hG : ∀ i j y k, F k (G i j y) =
      (((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2 : ℝ) • G i j y := by
    intro i j y k
    rw [hGdef]
    by_cases hij : i = j
    · subst hij
      simp only [if_true]
      by_cases hk : k = i
      · subst hk
        rw [hE1]
        simp only [if_true]
        norm_num
      · rw [hE1o i k y hk]
        simp [hk]
    · simp only [hij, if_false, sub_zero]
      have hvi : F i ((2 : ℝ) • F i (F j y)) = (1 / 2 : ℝ) • ((2 : ℝ) • F i (F j y)) := by
        rw [map_smul, hhalf i j y (Ne.symm hij)]
        module
      have hvj : F j ((2 : ℝ) • F i (F j y)) = (1 / 2 : ℝ) • ((2 : ℝ) • F i (F j y)) := by
        rw [hcomm i j y, map_smul, hhalf j i y hij]
        module
      by_cases hki : k = i
      · subst hki
        rw [hvi]
        simp [hij]
      · by_cases hkj : k = j
        · subst hkj
          rw [hvj]
          simp [hki]
        · have hsum2 : ∑ m ∈ ({i, j} : Finset (Fin r)), B (F m ((2 : ℝ) • F i (F j y)))
              ((2 : ℝ) • F i (F j y)) = B ((2 : ℝ) • F i (F j y)) ((2 : ℝ) • F i (F j y)) := by
            rw [Finset.sum_pair hij, hvi, hvj]
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
            ring
          have := hZ _ _ hsum2 k (by simp [hki, hkj])
          rw [this]
          simp [hki, hkj]
  have hGsum : ∀ y, ∑ i, ∑ j, G i j y = y := by
    intro y
    have h1 : ∀ i, ∑ j, G i j y = F i y := by
      intro i
      simp only [hGdef, Finset.sum_sub_distrib, ← Finset.smul_sum, ← map_sum, hsumF,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      module
    simp only [h1]
    exact hsumF y
  have part1 : ∀ y : A, ∃ w : Fin r → Fin r → A, y = ∑ i, ∑ j, w i j ∧
      ∀ i j k, c k * w i j =
        (((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2 : ℝ) • w i j := by
    intro y
    refine ⟨fun i j => G i j y, (hGsum y).symm, fun i j k => ?_⟩
    rw [← hFdef]
    exact hG i j y k
  have part2 : ∀ (i j : Fin r) (w : A),
      (∀ k, c k * w = (((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2 : ℝ) • w) →
      x * w = ((lam i + lam j) / 2) • w := by
    intro i j w hw
    rw [hx, Finset.sum_mul]
    simp only [smul_mul_assoc, hw, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    have h1 : ∀ k, lam k * (((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2 : ℝ) =
        (if k = i then lam k else 0) / 2 + (if k = j then lam k else 0) / 2 := by
      intro k
      split_ifs <;> ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    ring
  refine ⟨part1, part2, ?_⟩
  intro μ y hy hxy
  have := eig_mem (LinearMap.mulLeft ℝ x) (fun p : Fin r × Fin r => (lam p.1 + lam p.2) / 2) ?_ μ y hy
    (by rw [LinearMap.mulLeft_apply]; exact hxy)
  · obtain ⟨p, hp⟩ := this
    exact ⟨p.1, p.2, hp⟩
  · intro y'
    obtain ⟨w, hw1, hw2⟩ := part1 y'
    refine ⟨fun p => w p.1 p.2, ?_, ?_⟩
    · rw [Fintype.sum_prod_type]; exact hw1
    · intro p
      rw [LinearMap.mulLeft_apply]
      exact part2 p.1 p.2 _ (fun k => hw2 p.1 p.2 k)
