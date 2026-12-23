import OMAStatements.S_mo_204138

open OMA.S_mo_204138
open Polynomial Polynomial.Chebyshev

namespace OMA.P_mo_204138

lemma sufficient {b : Bool} {a z c r : ℝ} {d : ℕ} (p : ℝ[X])
    (hd : p.natDegree ≤ d) (h0 : p.eval 0 = 0)
    (hp : ∀ t ∈ Set.Icc a z, p.eval t ∈ Set.Icc c r) :
    degreeSuffices b a z c r d := by
  intro n S₀ S₁ hu hh f hf hg hn
  exact ⟨p, hd, fun x hx => by rw [hf x hx, h0], fun x hx => hp _ (hg x hx)⟩

lemma sample {b : Bool} {a z c r : ℝ} {d m : ℕ}
    (h : degreeSuffices b a z c r d) (v : Fin m → ℝ)
    (hv : ∀ i, v i ∈ Set.Icc a z)
    (hn : b = true → ∃ i j, v i ≠ v j) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ p.eval 0 = 0 ∧
      ∀ i, p.eval (v i) ∈ Set.Icc c r := by
  classical
  let u : Fin m → Fin m → ℝ := fun i j => if j = i then 1 else 0
  let S₁ := Set.range u
  let S₀ := cube m \ S₁
  have hu : S₁ ⊆ cube m := by
    rintro _ ⟨i, rfl⟩ j
    by_cases hj : j = i <;> simp [u, hj]
  have hzero : (fun _ : Fin m => (0 : ℝ)) ∈ S₀ := by
    refine ⟨fun j => Or.inl rfl, ?_⟩
    rintro ⟨i, hi⟩
    have := congrFun hi i
    simp [u] at this
  let f : MvPolynomial (Fin m) ℝ :=
    ∑ i, MvPolynomial.C (v i) * ∏ j, (if j = i then MvPolynomial.X j else 1 - MvPolynomial.X j)
  have he (x : Fin m → ℝ) (hx : x ∈ cube m) (i : Fin m) :
      (MvPolynomial.eval x (∏ j, (if j = i then MvPolynomial.X j else 1 - MvPolynomial.X j))) =
        if x = u i then 1 else 0 := by
    rw [MvPolynomial.eval_prod]
    split_ifs with hxi
    · subst x
      apply Finset.prod_eq_one
      intro j hj
      by_cases hji : j = i <;> simp [u, hji]
    · obtain ⟨j, hj⟩ : ∃ j, x j ≠ u i j := by
        by_contra! hh
        exact hxi (funext hh)
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      have hj' := hx j
      by_cases hji : j = i <;> simp [u, hji] at hj ⊢ <;> aesop
  have hh (x : Fin m → ℝ) (hx : x ∈ cube m) :
      MvPolynomial.eval x f = ∑ i, v i * (if x = u i then 1 else 0) := by
    simp only [f, MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, he x hx]
  have hi (i : Fin m) : MvPolynomial.eval (u i) f = v i := by
    rw [hh _ (hu (Set.mem_range_self i))]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      have hne : u i ≠ u j := by
        intro h
        have := congrFun h i
        simp [u, Ne.symm hji] at this
      simp [hne]
    · simp
  have hz (x : Fin m → ℝ) (hx : x ∈ S₀) : MvPolynomial.eval x f = 0 := by
    rw [hh _ hx.1]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : x ≠ u i := fun hx' => hx.2 ⟨i, hx'.symm⟩
    simp [hne]
  obtain ⟨p, hp, hp0, hp1⟩ := h m S₀ S₁
    (Set.diff_union_of_subset hu) Set.disjoint_sdiff_left f hz
    (by rintro x ⟨i,rfl⟩; simpa [hi] using hv i)
    (by intro hb; obtain ⟨i,j,hij⟩ := hn hb
        exact ⟨u i, Set.mem_range_self i, u j, Set.mem_range_self j, by simpa [hi] using hij⟩)
  exact ⟨p, hp, by simpa only [hz _ hzero] using hp0 _ hzero,
    fun i => by simpa [hi] using hp1 _ (Set.mem_range_self i)⟩

lemma bound_nodes {d : ℕ} {p : ℝ[X]} {x : ℝ} (hx : 1 ≤ x)
    (hp : p.natDegree ≤ d) (hb : ∀ i ≤ d, |p.eval (node d i)| ≤ 1) :
    p.eval x ≤ (T ℝ (d : ℤ)).eval x := by
  let s := Finset.range (d+1)
  have hj := (strictAntiOn_node d).injOn
  have hd : p.degree < s.card := by
    simpa [s] using (degree_le_of_natDegree_le hp).trans_lt
      (show (d : WithBot ℕ) < (↑(d+1) : WithBot ℕ) by exact_mod_cast Nat.lt_succ_self d)
  have ht : (T ℝ (d : ℤ)).degree < s.card := by
    simp only [degree_T, Int.natAbs_natCast, s, Finset.card_range]
    exact_mod_cast Nat.lt_succ_self d
  nth_rewrite 1 [Lagrange.eq_interpolate hj hd]
  nth_rewrite 1 [Lagrange.eq_interpolate hj ht]
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ d := by simpa [s] using hi
  let w := (Lagrange.basis s (node d) i).eval x
  have hw : 0 ≤ (-1 : ℝ)^i * w := by
    have hd := zero_lt_prod_node_sub_node hi'
    dsimp [w, Lagrange.basis, Lagrange.basisDivisor]
    simp only [eval_prod, eval_mul, eval_C, eval_sub, eval_X]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hnum : 0 ≤ ∏ j ∈ s.erase i, (x - node d j) :=
      Finset.prod_nonneg fun j hj => sub_nonneg.mpr ((node_mem_Icc (n := d) (i := j)).2.trans hx)
    have hden : 0 < (-1 : ℝ)^i * ∏ j ∈ s.erase i, (node d i - node d j) := hd
    have hsign : (-1 : ℝ)^i * (∏ j ∈ s.erase i, (node d i - node d j))⁻¹ ≥ 0 := by
      have h' := inv_pos.mpr hden
      rw [mul_inv, ← inv_pow, inv_neg_one] at h'
      exact h'.le
    calc
      _ = ((-1 : ℝ)^i * (∏ j ∈ s.erase i, (node d i - node d j))⁻¹) *
           ∏ j ∈ s.erase i, (x - node d j) := by ring
      _ ≥ 0 := mul_nonneg hsign hnum
  have hpb : (-1 : ℝ)^i * p.eval (node d i) ≤ 1 := by
    apply le_of_abs_le
    simpa [abs_mul] using hb i hi'
  have he := mul_le_mul_of_nonneg_right hpb hw
  have hs : (-1 : ℝ)^i * (-1)^i = 1 := by rw [← mul_pow]; norm_num
  rw [eval_T_real_node (Finset.mem_Iic.mpr hi')]
  change p.eval (node d i) * w ≤ (-1 : ℝ)^i * w
  calc
    _ = ((-1 : ℝ)^i * p.eval (node d i)) * ((-1)^i * w) := by rw [mul_mul_mul_comm, hs, one_mul]
    _ ≤ 1 * ((-1)^i * w) := he
    _ = _ := one_mul _

lemma affine_deg (a b : ℝ) : (C a * X + C b).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (by simpa using (natDegree_C_mul_le a (X : ℝ[X])))

lemma forward {e r : ℝ} (he : 0 < e) (he' : e < 1) (hr : 1 < r) (d : ℕ) :
    degreeSuffices true (1-e) (1+e) 1 r d ↔
      r+1 ≤ (r-1) * (T ℝ (d : ℤ)).eval (1/e) := by
  have hx : 1 ≤ 1/e := (le_div_iff₀ he).mpr (by linarith)
  constructor
  · intro h
    let v : Fin (d+2) → ℝ := fun i => if i.val ≤ d then 1 - e * node d i.val else 1+e
    have hv (i : Fin (d+2)) : v i ∈ Set.Icc (1-e) (1+e) := by
      dsimp [v]
      split_ifs
      · have hn := node_mem_Icc (n := d) (i := i.val)
        exact ⟨by nlinarith [hn.2], by nlinarith [hn.1]⟩
      · exact ⟨by linarith, le_rfl⟩
    have hn : ∃ i j, v i ≠ v j := by
      refine ⟨⟨0, by omega⟩, ⟨d+1, by omega⟩, ?_⟩
      dsimp [v]
      simp [node_eq_one, show ¬ d+1 ≤ d by omega]
      linarith
    obtain ⟨p, hp, hp0, hpb⟩ := sample h v hv (fun _ => hn)
    let q := C (1/(r-1)) * (C (r+1) - C 2 * p.comp (C (-e) * X + 1))
    have hq : q.natDegree ≤ d := by
      apply (natDegree_C_mul_le _ _).trans
      apply (natDegree_sub_le _ _).trans
      simp only [natDegree_C, zero_le, max_eq_right]
      apply (natDegree_C_mul_le _ _).trans
      apply natDegree_comp_le.trans
      have ha : (C (-e) * X + 1 : ℝ[X]).natDegree ≤ 1 := by simpa using affine_deg (-e) 1
      exact (Nat.mul_le_mul hp ha).trans (by simp)
    have hqe (t : ℝ) : q.eval t = (r+1-2*p.eval (1-e*t))/(r-1) := by
      simp [q, eval_comp, div_eq_mul_inv]
      ring
    have hqb (i : ℕ) (hi : i ≤ d) : |q.eval (node d i)| ≤ 1 := by
      have hh := hpb ⟨i, by omega⟩
      simp only [v, hi, if_true] at hh
      rw [hqe, abs_le]
      exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith [hh.2]),
        (div_le_iff₀ (by linarith)).mpr (by linarith [hh.1])⟩
    have h := bound_nodes hx hq hqb
    rw [hqe, show 1-e*(1/e)=0 by field_simp; ring, hp0] at h
    have H := (div_le_iff₀ (show 0 < r-1 by linarith)).mp h
    simpa [mul_comm] using H
  · intro h
    let t := (T ℝ (d : ℤ)).eval (1/e)
    have ht : 1 ≤ t := one_le_eval_T_real _ hx
    let p := C ((r+1)/2) * (1 - C (1/t) * (T ℝ (d : ℤ)).comp (C (-1/e) * X + C (1/e)))
    have hp : p.natDegree ≤ d := by
      apply (natDegree_C_mul_le _ _).trans
      apply (natDegree_sub_le _ _).trans
      simp only [natDegree_one, zero_le, max_eq_right]
      apply (natDegree_C_mul_le _ _).trans
      apply natDegree_comp_le.trans
      rw [natDegree_T, Int.natAbs_natCast]
      exact (Nat.mul_le_mul_left d (affine_deg (-1/e) (1/e))).trans (by simp)
    refine sufficient p hp ?_ ?_
    · simp only [p, eval_mul, eval_C, eval_sub, eval_one, eval_comp, eval_add, eval_X, mul_zero, zero_add]
      change (r+1)/2 * (1 - 1/t*t) = 0
      have ht0 : t ≠ 0 := by linarith
      rw [div_mul_cancel₀ _ ht0, sub_self, mul_zero]
    · intro y hy
      have hz : -1 ≤ -1/e*y+1/e ∧ -1/e*y+1/e ≤ 1 := by
        constructor
        · rw [show -1/e*y+1/e = (1-y)/e by ring]
          exact (le_div_iff₀ he).mpr (by linarith [hy.2])
        · rw [show -1/e*y+1/e = (1-y)/e by ring]
          exact (div_le_iff₀ he).mpr (by linarith [hy.1])
      have hT := eval_T_real_mem_Icc (d : ℤ) hz
      simp only [p, eval_mul, eval_C, eval_sub, eval_one, eval_comp, eval_add, eval_X]
      change 1 ≤ (r+1)/2 * (1 - 1/t * _) ∧ _ ≤ r
      have ht0 : 0 < t := by linarith
      have hh : r+1 ≤ (r-1)*t := h
      set w := (T ℝ (d : ℤ)).eval (-1/e*y+1/e)
      have H1 := mul_le_mul_of_nonneg_left hT.1 (show 0 ≤ r+1 by linarith)
      have H2 := mul_le_mul_of_nonneg_left hT.2 (show 0 ≤ r+1 by linarith)
      constructor <;> apply le_of_mul_le_mul_right _ ht0 <;>
        field_simp [ne_of_gt ht0] <;> nlinarith [H1,H2]

end OMA.P_mo_204138

open OMA.P_mo_204138

theorem OMA.solution : type_of% @OMA.S_mo_204138.main := by
  intro e he he'
  have he0 : 0 < e := by linarith
  let r := endpoint e
  have he1 : 0 < 3*e-1 := by linarith
  have hratio : 1 < (1+e)/(3*e-1) := (lt_div_iff₀ he1).mpr (by linarith)
  have hratio3 : (1+e)/(3*e-1) ≤ 3 := (div_le_iff₀ he1).mpr (by linarith)
  have hr : 1 < r := by dsimp [r, endpoint]; nlinarith
  have hr9 : r ≤ 9 := by dsimp [r, endpoint]; nlinarith
  refine ⟨forward he0 he' hr, ?_⟩
  have hcrit : (1-e)*r ≤ 1+e ↔ (3/5 : ℝ) ≤ e := by
    change (1-e)*((1+e)/(3*e-1))^2 ≤ 1+e ↔ _
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos he1)]
    constructor
    · intro h
      by_contra! hh
      nlinarith [mul_pos (show 0 < (1+e)*e by positivity) (show 0 < 3-5*e by linarith)]
    · intro h
      nlinarith [mul_nonneg (show 0 ≤ (1+e)*e by positivity) (show 0 ≤ 5*e-3 by linarith)]
  have hlin : (1-e)*r ≤ 1+e → degreeSuffices false 1 r (1-e) (1+e) 1 := by
    intro h
    refine sufficient (C (1-e)*X) ((natDegree_C_mul_le _ _).trans (by simp)) (by simp) ?_
    intro x hx
    simp only [eval_mul, eval_C, eval_X]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hquad : degreeSuffices false 1 r (1-e) (1+e) 2 := by
    let p := C (4*(1+e)/(r+1)^2) * (X * (C (r+1)-X))
    refine sufficient p ?_ (by simp [p]) ?_
    · apply (natDegree_C_mul_le _ _).trans
      apply natDegree_mul_le.trans
      have hh : (C (r+1)-X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      simpa using Nat.add_le_add_left hh 1
    · intro x hx
      simp only [p, eval_mul, eval_C, eval_X, eval_sub]
      have hs : 0 < (r+1)^2 := by positivity
      have h1 : r ≤ x*(r+1-x) := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
      have h2 : 4*(x*(r+1-x)) ≤ (r+1)^2 := by nlinarith [sq_nonneg (2*x-r-1)]
      have h3 : (r+1)^2 ≤ 12*r := by nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ 9-r by linarith)]
      have h4 : (1-e)* (r+1)^2 ≤ 4*(1+e)*r := by
        calc
          _ ≤ (1-e)*(12*r) := mul_le_mul_of_nonneg_left h3 (by linarith)
          _ ≤ _ := by nlinarith
      change 1-e ≤ _ ∧ _ ≤ 1+e
      constructor
      · rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ hs).mpr (by nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*(1+e) by positivity)])
      · rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ hs).mpr (by nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1+e by positivity)])
  have hnecessary (d : ℕ) (h : degreeSuffices false 1 r (1-e) (1+e) d) :
      d ≠ 0 ∧ (d ≤ 1 → (1-e)*r ≤ 1+e) := by
    let v : Fin 2 → ℝ := fun i => if i = 0 then 1 else r
    obtain ⟨p,hp,hp0,hpb⟩ := sample h v
      (fun i => by fin_cases i <;> simp [v, hr.le]) (by simp)
    have h1 : p.eval 1 ∈ Set.Icc (1-e) (1+e) := by simpa [v] using hpb 0
    have h2 : p.eval r ∈ Set.Icc (1-e) (1+e) := by simpa [v] using hpb 1
    constructor
    · intro hd
      have hp' := eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
      rw [hp'] at hp0 h1
      simp at hp0 h1
      linarith [h1.1]
    · intro hd
      obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (hp.trans hd)
      simp at hp0 h1 h2
      nlinarith [h1.1,h2.2]
  by_cases h : (3/5 : ℝ) ≤ e
  · rw [if_pos h]
    exact ⟨hlin (hcrit.mpr h), fun d hd => by have := (hnecessary d hd).1; omega⟩
  · rw [if_neg h]
    refine ⟨hquad, fun d hd => ?_⟩
    have H := hnecessary d hd
    by_contra! hh
    exact h (hcrit.mp (H.2 (by omega)))
