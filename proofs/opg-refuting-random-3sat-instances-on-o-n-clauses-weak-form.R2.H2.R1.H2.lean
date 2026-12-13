import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1

-- Step opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R1.H2: hypothesis H2 of reduction opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R1
-- Credit: @MK-Henry
-- Method: weighted second moment at density 5. A clause with t true literals gets weight
-- w(t) = 10, 44, 30, 24 for t = 0, 1, 2, 3 (mean 32 under a uniform clause, so the weighted count
-- Z of all assignments has mean 2^n 32^m). Under these weights a clause is unsatisfied with
-- probability 5/128, so the weighted count of assignments with at most 79n/400 unsatisfied
-- clauses keeps at least half of the mean (weighted Chebyshev). For two assignments agreeing on
-- k variables the pair weight is 8(1024n^3 + 75n(2k-n)^2 + 49(2k-n)^3); with the entropy series
-- and a tangent bound for r^4 one gets C(n,k) f(r)^(5n) <= 2^n, hence E Z^2 <= (n+1) (E Z)^2.
-- Cauchy-Schwarz then shows that a fraction 1/(4(n+1)) of the instances has an assignment within
-- 79n/400 unsatisfied clauses. The optimum changes by at most 1 per clause, so an exponential
-- (McDiarmid type) concentration bound, proved by induction over the clauses with Hoeffding's
-- lemma, moves the mean of the optimum and then the majority to within n/400 of that, which is
-- below the budget n/5. Valid for n >= 10^15.


open Finset

namespace FeigeH2

-- McDiarmid-type exponential concentration for functions with bounded differences
-- on a product of finite sets, stated as counting statements.

-- Hoeffding chord bound: for y in [-1, 1], exp (l y) lies below the chord of exp
-- between -l and l.
lemma hoeffding_pt (l y : ℝ) (hy : |y| ≤ 1) :
    Real.exp (l * y) ≤ (1 - y) / 2 * Real.exp (-l) + (1 + y) / 2 * Real.exp l := by
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  have key := convexOn_exp.2 (Set.mem_univ (-l)) (Set.mem_univ l)
    (show (0:ℝ) ≤ (1 - y) / 2 by linarith) (show (0:ℝ) ≤ (1 + y) / 2 by linarith)
    (by ring)
  simp only [smul_eq_mul] at key
  have e : (1 - y) / 2 * -l + (1 + y) / 2 * l = l * y := by ring
  rw [e] at key
  exact key

variable {C : Type*} [Fintype C] [Nonempty C]

-- Averaged Hoeffding lemma: centered values in [-1, 1].
lemma hoeffding_sum (d : C → ℝ) (hd : ∀ c, |d c| ≤ 1) (h0 : ∑ c, d c = 0) (l : ℝ) :
    ∑ c, Real.exp (l * d c) ≤ (Fintype.card C : ℝ) * Real.exp (l ^ 2 / 2) := by
  have e : ∀ c, (1 - d c) / 2 * Real.exp (-l) + (1 + d c) / 2 * Real.exp l
      = Real.cosh l + d c * ((Real.exp l - Real.exp (-l)) / 2) := by
    intro c; rw [Real.cosh_eq]; ring
  calc ∑ c, Real.exp (l * d c)
      ≤ ∑ c, ((1 - d c) / 2 * Real.exp (-l) + (1 + d c) / 2 * Real.exp l) :=
        Finset.sum_le_sum (fun c _ => hoeffding_pt l (d c) (hd c))
    _ = ∑ c, (Real.cosh l + d c * ((Real.exp l - Real.exp (-l)) / 2)) :=
        Finset.sum_congr rfl (fun c _ => e c)
    _ = (Fintype.card C : ℝ) * Real.cosh l := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, add_zero,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card C : ℝ) * Real.exp (l ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq l) (by positivity)

theorem exp_bound : ∀ (m : ℕ) (f : (Fin m → C) → ℝ),
    (∀ x i c, |f (Function.update x i c) - f x| ≤ 1) → ∀ l : ℝ,
    ∑ x, Real.exp (l * f x) ≤ (Fintype.card C : ℝ) ^ m *
      Real.exp (l * ((∑ x, f x) / (Fintype.card C : ℝ) ^ m) + l ^ 2 * m / 2)
  | 0, f, _, l => by
    have hu : ∀ F : (Fin 0 → C) → ℝ, ∑ x, F x = F Fin.elim0 := by
      intro F
      rw [Fintype.sum_eq_single Fin.elim0]
      intro x hx
      exact absurd (funext (fun i => Fin.elim0 i)) hx
    rw [hu, hu]
    simp
  | m + 1, f, hf, l => by
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card C : ℝ) := ⟨_, rfl⟩
    rw [← hN]
    have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
    have hNm : 0 < N ^ m := pow_pos hNpos m
    have hsum : ∀ F : (Fin (m+1) → C) → ℝ,
        ∑ x, F x = ∑ c : C, ∑ y : Fin m → C, F (Fin.cons c y) := by
      intro F
      rw [← (Fin.consEquiv (fun _ : Fin (m+1) => C)).sum_comp, Fintype.sum_prod_type]
      rfl
    let g : C → (Fin m → C) → ℝ := fun c y => f (Fin.cons c y)
    have hg : ∀ c, ∀ y i c', |g c (Function.update y i c') - g c y| ≤ 1 := by
      intro c y i c'
      simp only [g, Fin.cons_update]
      exact hf _ _ _
    let A : C → ℝ := fun c => (∑ y, g c y) / N ^ m
    have IH : ∀ c, ∑ y, Real.exp (l * g c y) ≤ N ^ m * Real.exp (l * A c + l ^ 2 * m / 2) := by
      intro c
      have h := exp_bound m (g c) (hg c) l
      rw [← hN] at h
      exact h
    have hA : ∀ c c', |A c - A c'| ≤ 1 := by
      intro c c'
      have e : A c - A c' = (∑ y, (g c y - g c' y)) / N ^ m := by
        simp only [A, Finset.sum_sub_distrib, sub_div]
      rw [e, abs_div, abs_of_pos hNm, div_le_one hNm]
      calc |∑ y, (g c y - g c' y)| ≤ ∑ y, |g c y - g c' y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y : Fin m → C, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro y _
          have h := hf (Fin.cons c y) 0 c'
          rw [Fin.update_cons_zero] at h
          rw [abs_sub_comm]
          exact h
        _ = N ^ m := by simp [hN, Fintype.card_fun]
    have hfA : ∑ x, f x = N ^ m * ∑ c, A c := by
      rw [hsum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      show ∑ y, g c y = N ^ m * ((∑ y, g c y) / N ^ m)
      rw [mul_div_cancel₀ _ hNm.ne']
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (∑ x, f x) / N ^ (m+1) := ⟨_, rfl⟩
    rw [← hμ]
    have hμA : μ = (∑ c, A c) / N := by
      rw [hμ, hfA, pow_succ, mul_div_mul_left _ _ hNm.ne']
    have hAμ : ∀ c, |A c - μ| ≤ 1 := by
      intro c
      have e : A c - μ = (∑ c', (A c - A c')) / N := by
        rw [hμA, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← hN, sub_div, mul_div_cancel_left₀ _ hNpos.ne']
      rw [e, abs_div, abs_of_pos hNpos, div_le_one hNpos]
      calc |∑ c', (A c - A c')| ≤ ∑ c', |A c - A c'| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c' : C, (1:ℝ) := Finset.sum_le_sum (fun c' _ => hA c c')
        _ = N := by simp [hN]
    have hd0 : ∑ c, (A c - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, hμA,
        mul_div_cancel₀ _ hNpos.ne', sub_self]
    have hH : ∑ c, Real.exp (l * (A c - μ)) ≤ N * Real.exp (l ^ 2 / 2) := by
      have h := hoeffding_sum (fun c => A c - μ) hAμ hd0 l
      rw [← hN] at h
      exact h
    have hE0 : 0 ≤ N ^ m * Real.exp (l * μ + l ^ 2 * m / 2) := by positivity
    rw [hsum]
    calc ∑ c, ∑ y, Real.exp (l * f (Fin.cons c y))
        ≤ ∑ c, N ^ m * Real.exp (l * A c + l ^ 2 * m / 2) :=
          Finset.sum_le_sum (fun c _ => IH c)
      _ = N ^ m * Real.exp (l * μ + l ^ 2 * m / 2) * ∑ c, Real.exp (l * (A c - μ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ N ^ m * Real.exp (l * μ + l ^ 2 * m / 2) * (N * Real.exp (l ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hH hE0
      _ = N ^ (m+1) * Real.exp (l * μ + l ^ 2 * ((m+1:ℕ):ℝ) / 2) := by
          have e : l * μ + l ^ 2 * ((m+1:ℕ):ℝ) / 2 = (l * μ + l ^ 2 * m / 2) + l ^ 2 / 2 := by
            push_cast; ring
          rw [e, Real.exp_add (l * μ + l ^ 2 * m / 2) (l ^ 2 / 2)]
          ring

theorem upper_tail (m : ℕ) (hm : 0 < m) (f : (Fin m → C) → ℝ)
    (hf : ∀ x i c, |f (Function.update x i c) - f x| ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    (#(univ.filter (fun x => (∑ y, f y) / (Fintype.card C : ℝ) ^ m + s ≤ f x)) : ℝ) ≤
      (Fintype.card C : ℝ) ^ m * Real.exp (-(s ^ 2 / (2 * m))) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = s / m := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl]; exact div_nonneg hs hmR.le
  have hE := exp_bound m f hf l
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (∑ y, f y) / (Fintype.card C : ℝ) ^ m := ⟨_, rfl⟩
  rw [← hμ]
  rw [← hμ] at hE
  have hcount : (#(univ.filter (fun x => μ + s ≤ f x)) : ℝ) * Real.exp (l * (μ + s)) ≤
      ∑ x, Real.exp (l * f x) := by
    calc (#(univ.filter (fun x => μ + s ≤ f x)) : ℝ) * Real.exp (l * (μ + s))
        = ∑ x ∈ univ.filter (fun x => μ + s ≤ f x), Real.exp (l * (μ + s)) := by simp
      _ ≤ ∑ x ∈ univ.filter (fun x => μ + s ≤ f x), Real.exp (l * f x) := by
          apply Finset.sum_le_sum
          intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx' hl0)
      _ ≤ ∑ x, Real.exp (l * f x) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro x _ _
          positivity
  have hkey : l * μ + l ^ 2 * m / 2 = l * (μ + s) + -(s ^ 2 / (2 * m)) := by
    have hm0 : (m:ℝ) ≠ 0 := hmR.ne'
    rw [hl]
    field_simp <;> ring
  have h2 : (#(univ.filter (fun x => μ + s ≤ f x)) : ℝ) * Real.exp (l * (μ + s)) ≤
      ((Fintype.card C : ℝ) ^ m * Real.exp (-(s ^ 2 / (2 * m)))) * Real.exp (l * (μ + s)) := by
    calc (#(univ.filter (fun x => μ + s ≤ f x)) : ℝ) * Real.exp (l * (μ + s))
        ≤ ∑ x, Real.exp (l * f x) := hcount
      _ ≤ (Fintype.card C : ℝ) ^ m * Real.exp (l * μ + l ^ 2 * m / 2) := hE
      _ = ((Fintype.card C : ℝ) ^ m * Real.exp (-(s ^ 2 / (2 * m)))) *
            Real.exp (l * (μ + s)) := by
          rw [hkey, Real.exp_add]
          ring
  exact le_of_mul_le_mul_right h2 (Real.exp_pos _)

theorem lower_tail (m : ℕ) (hm : 0 < m) (f : (Fin m → C) → ℝ)
    (hf : ∀ x i c, |f (Function.update x i c) - f x| ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    (#(univ.filter (fun x => f x ≤ (∑ y, f y) / (Fintype.card C : ℝ) ^ m - s)) : ℝ) ≤
      (Fintype.card C : ℝ) ^ m * Real.exp (-(s ^ 2 / (2 * m))) := by
  have hf' : ∀ x i c, |-f (Function.update x i c) - -f x| ≤ 1 := by
    intro x i c
    have h := hf x i c
    rw [abs_sub_comm] at h
    rw [neg_sub_neg]
    exact h
  have h := upper_tail m hm (fun x => -f x) hf' s hs
  have e : univ.filter (fun x => f x ≤ (∑ y, f y) / (Fintype.card C : ℝ) ^ m - s)
      = univ.filter (fun x => (∑ y, -f y) / (Fintype.card C : ℝ) ^ m + s ≤ -f x) := by
    apply Finset.filter_congr
    intro x _
    rw [Finset.sum_neg_distrib, neg_div]
    constructor
    · intro hh
      linarith
    · intro hh
      linarith
  rw [e]
  exact h

end FeigeH2


open Finset

namespace FeigeH2

/-- Polynomial inequality: `5 (f r - 1) ≤ r^2/2 + r^4/12 + r^6/30` for all real `r`. -/
lemma poly_aux (r : ℝ) :
    375/1024 * r^2 + 245/1024 * r^3 ≤ r^2/2 + r^4/12 + r^6/30 := by
  have hP : 0 ≤ 137/1024 - 245/1024 * r + r^2/12 + r^4/30 := by
    have h1 : 0 ≤ (r - 7/8)^2 * (r^2 + 7/4*r + 147/64) := by
      apply mul_nonneg (sq_nonneg _)
      nlinarith [sq_nonneg (r + 7/8)]
    nlinarith [h1, sq_nonneg (r - 27636/30720)]
  have h2 := mul_nonneg (sq_nonneg r) hP
  nlinarith [h2]

/-- Series lower bound for the binary entropy defect. -/
lemma J_lower (r : ℝ) (hr : |r| < 1) :
    r^2/2 + r^4/12 + r^6/30 ≤
      (1/2) * Real.log (1 - r^2) + (r/2) * (Real.log (1 + r) - Real.log (1 - r)) := by
  have hs : |r^2| < 1 := by
    rw [abs_pow]
    have h0 := abs_nonneg r
    nlinarith
  have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one hs).mul_left (-(1/2:ℝ))
  have h2 := (Real.hasSum_log_sub_log_of_abs_lt_one hr).mul_left (r/2)
  have h3 := h1.add h2
  have hg : ∀ k : ℕ, (-(1/2:ℝ)) * ((r^2)^(k+1) / ((k:ℝ)+1)) +
      r/2 * (2 * (1/(2*(k:ℝ)+1)) * r^(2*k+1))
      = (r^2)^(k+1) * (1 / ((2*(k:ℝ)+1) * (2*(k:ℝ)+2))) := by
    intro k
    have ha : (0:ℝ) < (k:ℝ)+1 := by positivity
    have hb : (0:ℝ) < 2*(k:ℝ)+1 := by positivity
    have hc : (0:ℝ) < 2*(k:ℝ)+2 := by positivity
    have e1 : r * r^(2*k+1) = (r^2)^(k+1) := by
      rw [← pow_succ', ← pow_mul]
      ring_nf
    rw [← e1]
    field_simp
    ring
  have h4 : HasSum (fun k : ℕ => (r^2)^(k+1) * (1 / ((2*(k:ℝ)+1) * (2*(k:ℝ)+2))))
      ((1/2) * Real.log (1 - r^2) + (r/2) * (Real.log (1 + r) - Real.log (1 - r))) := by
    have ef : (fun k : ℕ => (r^2)^(k+1) * (1 / ((2*(k:ℝ)+1) * (2*(k:ℝ)+2)))) =
        (fun k : ℕ => (-(1/2:ℝ)) * ((r^2)^(k+1) / ((k:ℝ)+1)) +
          r/2 * (2 * (1/(2*(k:ℝ)+1)) * r^(2*k+1))) :=
      funext fun k => (hg k).symm
    have es : (1/2) * Real.log (1 - r^2) + (r/2) * (Real.log (1 + r) - Real.log (1 - r)) =
        (-(1/2:ℝ)) * -Real.log (1 - r^2) + r/2 * (Real.log (1 + r) - Real.log (1 - r)) := by
      ring
    rw [ef, es]
    exact h3
  have h5 := sum_le_hasSum (range 3) (fun i _ => by positivity) h4
  have e : ∑ i ∈ range 3, (r^2)^(i+1) * (1 / ((2*(i:ℝ)+1) * (2*(i:ℝ)+2)))
      = r^2/2 + r^4/12 + r^6/30 := by
    simp only [sum_range_succ, sum_range_zero]
    push_cast
    ring
  rw [e] at h5
  exact h5

/-- Combined analytic inequality. -/
lemma key_r (r : ℝ) (hr : |r| < 1) :
    5 * ((1 + 75/1024 * r^2 + 49/1024 * r^3) - 1) ≤
      (1 + r)/2 * Real.log (1 + r) + (1 - r)/2 * Real.log (1 - r) := by
  have hA : 0 < 1 + r := by
    have := neg_abs_le r
    linarith
  have hB : 0 < 1 - r := by
    have := le_abs_self r
    linarith
  have hlog : Real.log (1 - r^2) = Real.log (1 + r) + Real.log (1 - r) := by
    rw [← Real.log_mul hA.ne' hB.ne']
    congr 1
    ring
  have h1 := J_lower r hr
  have h2 := poly_aux r
  rw [hlog] at h1
  nlinarith [h1, h2]

theorem pair_term_bound (n k : ℕ) (hk : k ≤ n) (hn : 0 < n) :
    (n.choose k : ℝ) * (1024 * (n:ℝ)^3 + 75 * n * (2*k - n)^2 + 49 * (2*k - n)^3) ^ (5*n) ≤
      2 ^ n * (1024 * (n:ℝ)^3) ^ (5*n) := by
  set N : ℝ := (n:ℝ) with hNdef
  set K : ℝ := (k:ℝ) with hKdef
  have hN : 0 < N := by
    rw [hNdef]
    exact_mod_cast hn
  have hN0 : N ≠ 0 := hN.ne'
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact Nat.cast_nonneg k
  have hKN : K ≤ N := by
    rw [hKdef, hNdef]
    exact_mod_cast hk
  set r : ℝ := (2*K - N)/N with hrdef
  have hNr : N * r = 2*K - N := by
    rw [hrdef]
    exact mul_div_cancel₀ _ hN0
  set f : ℝ := 1 + 75/1024 * r^2 + 49/1024 * r^3 with hfdef
  have hpoly : 1024 * N^3 + 75 * N * (2*K - N)^2 + 49 * (2*K - N)^3 = 1024 * N^3 * f := by
    rw [hfdef, ← hNr]
    ring
  have key : (n.choose k : ℝ) * f^(5*n) ≤ 2^n := by
    rcases Nat.eq_zero_or_pos k with h0 | hkpos
    · -- k = 0
      have hK : K = 0 := by
        rw [hKdef, h0, Nat.cast_zero]
      have hr : r = -1 := by
        rw [hrdef, hK, div_eq_iff hN0]
        ring
      have hf : f = 1050/1024 := by
        rw [hfdef, hr]
        norm_num
      have hc : n.choose k = 1 := by
        rw [h0, Nat.choose_zero_right]
      rw [hc, Nat.cast_one, one_mul, hf, pow_mul]
      apply pow_le_pow_left₀ (by norm_num)
      norm_num
    rcases Nat.lt_or_ge k n with hlt | hge
    · -- interior
      have hKpos : 0 < K := by
        rw [hKdef]
        exact_mod_cast hkpos
      have hKltN : K < N := by
        rw [hKdef, hNdef]
        exact_mod_cast hlt
      have hr : |r| < 1 := by
        rw [hrdef, abs_lt]
        constructor
        · rw [lt_div_iff₀ hN]
          linarith
        · rw [div_lt_iff₀ hN]
          linarith
      have hA : 1 + r = 2 * K / N := by
        rw [eq_div_iff hN0]
        linear_combination hNr
      have hB : 1 - r = 2 * (N - K) / N := by
        rw [eq_div_iff hN0]
        linear_combination (-1:ℝ) * hNr
      have hApos : 0 < 1 + r := by
        rw [hA]
        exact div_pos (mul_pos two_pos hKpos) hN
      have hBpos : 0 < 1 - r := by
        rw [hB]
        apply div_pos _ hN
        linarith
      have hfpos : 0 < f := by
        have h1 : 0 ≤ r^2 := sq_nonneg r
        have h2 : -1 ≤ r := by
          have := neg_abs_le r
          linarith
        have h5 : -1 ≤ r^3 := by
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ r + 1)
            (by nlinarith [sq_nonneg (r - 1/2)] : (0:ℝ) ≤ r^2 - r + 1)]
        rw [hfdef]
        nlinarith
      have hcast : ((n - k : ℕ) : ℝ) = N - K := by
        rw [Nat.cast_sub hk, hNdef, hKdef]
      have hlogf : Real.log f ≤ f - 1 := Real.log_le_sub_one_of_pos hfpos
      have hkr := key_r r hr
      have hKeq : N * ((1 + r)/2) = K := by
        linear_combination hNr / 2
      have hNKeq : N * ((1 - r)/2) = N - K := by
        linear_combination (-1/2:ℝ) * hNr
      have hfle : f^(5*n) ≤ (1 + r)^k * (1 - r)^(n-k) := by
        rw [← Real.log_le_log_iff (pow_pos hfpos _)
          (mul_pos (pow_pos hApos _) (pow_pos hBpos _))]
        rw [Real.log_mul (pow_pos hApos _).ne' (pow_pos hBpos _).ne', Real.log_pow,
          Real.log_pow, Real.log_pow]
        have e1 : ((5*n : ℕ) : ℝ) = 5 * N := by
          rw [hNdef]
          norm_num
        have e2 : ((k : ℕ) : ℝ) = K := hKdef.symm
        rw [e1, e2, hcast]
        have hstep : 5 * N * Real.log f ≤ N * (5 * (f - 1)) := by
          nlinarith [mul_le_mul_of_nonneg_left hlogf hN.le]
        have hstep2 : N * (5 * (f - 1)) ≤
            N * ((1 + r)/2 * Real.log (1 + r) + (1 - r)/2 * Real.log (1 - r)) := by
          refine mul_le_mul_of_nonneg_left ?_ hN.le
          exact hkr
        have hexp : N * ((1 + r)/2 * Real.log (1 + r) + (1 - r)/2 * Real.log (1 - r)) =
            K * Real.log (1 + r) + (N - K) * Real.log (1 - r) := by
          linear_combination (Real.log (1 + r)) * hKeq + (Real.log (1 - r)) * hNKeq
        linarith
      have hbin : K^k * (N-K)^(n-k) * (n.choose k : ℝ) ≤ N^n := by
        have h := add_pow K (N - K) n
        rw [show K + (N - K) = N by ring] at h
        rw [h]
        apply Finset.single_le_sum
          (f := fun m => K^m * (N-K)^(n-m) * (n.choose m : ℝ))
        · intro i _
          have hNK : 0 ≤ N - K := by linarith
          exact mul_nonneg (mul_nonneg (pow_nonneg hK0 _) (pow_nonneg hNK _))
            (Nat.cast_nonneg _)
        · exact Finset.mem_range.mpr (by omega)
      have hpow : (1 + r)^k * (1 - r)^(n-k) = 2^n * (K^k * (N-K)^(n-k)) / N^n := by
        rw [hA, hB, div_pow, div_pow, mul_pow, mul_pow]
        have h2 : (2:ℝ)^n = 2^k * 2^(n-k) := by
          rw [← pow_add, Nat.add_sub_cancel' hk]
        have hNn : N^n = N^k * N^(n-k) := by
          rw [← pow_add, Nat.add_sub_cancel' hk]
        rw [h2, hNn]
        ring
      calc (n.choose k : ℝ) * f^(5*n) ≤ (n.choose k : ℝ) * ((1 + r)^k * (1 - r)^(n-k)) :=
            mul_le_mul_of_nonneg_left hfle (Nat.cast_nonneg _)
        _ = 2^n * (K^k * (N-K)^(n-k) * (n.choose k : ℝ)) / N^n := by
            rw [hpow]
            ring
        _ ≤ 2^n := by
            rw [div_le_iff₀ (pow_pos hN _)]
            exact mul_le_mul_of_nonneg_left hbin (by positivity)
    · -- k = n
      have hkn : k = n := le_antisymm hk hge
      have hK : K = N := by
        rw [hKdef, hNdef, hkn]
      have hr : r = 1 := by
        rw [hrdef, hK, div_eq_iff hN0]
        ring
      have hf : f = 1148/1024 := by
        rw [hfdef, hr]
        norm_num
      have hc : n.choose k = 1 := by
        rw [hkn, Nat.choose_self]
      rw [hc, Nat.cast_one, one_mul, hf, pow_mul]
      apply pow_le_pow_left₀ (by norm_num)
      norm_num
  rw [hpoly]
  have e : (n.choose k : ℝ) * (1024 * N^3 * f)^(5*n) =
      ((n.choose k : ℝ) * f^(5*n)) * (1024 * N^3)^(5*n) := by
    rw [mul_pow (1024 * N^3) f]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right key
    (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg hN.le _)) _)

end FeigeH2


open Finset

namespace FeigeH2

/-! ## C. Clause weights and their sums -/

section Weights

variable {n : ℕ}

-- number of true entries of a pattern of three truth values
def ntp (p : Fin 3 → Bool) : ℕ := #(univ.filter (fun j : Fin 3 => p j = true))

-- weights 10, 44, 30, 24 for 0, 1, 2, 3 true literals (mean 32)
def wt (k : ℕ) : ℝ := if k = 0 then 10 else if k = 1 then 44 else if k = 2 then 30 else 24

-- the truth pattern of a clause under an assignment
def tau (a : Fin n → Bool) (c : Fin 3 → Fin n × Bool) : Fin 3 → Bool :=
  fun j => decide (a (c j).1 = (c j).2)

def W (c : Fin 3 → Fin n × Bool) (a : Fin n → Bool) : ℝ := wt (ntp (tau a c))

lemma sum_cons_bool {R : Type*} [AddCommMonoid R] (k : ℕ) (G : (Fin (k+1) → Bool) → R) :
    ∑ p, G p = ∑ c : Bool, ∑ y : Fin k → Bool, G (Fin.cons c y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_fin3 {R : Type*} [AddCommMonoid R] (F : (Fin 3 → Bool) → R) :
    ∑ p, F p = ∑ x : Bool, ∑ y : Bool, ∑ z : Bool, F ![x, y, z] := by
  rw [sum_cons_bool]
  apply Finset.sum_congr rfl; intro x _
  rw [sum_cons_bool]
  apply Finset.sum_congr rfl; intro y _
  rw [sum_cons_bool]
  apply Finset.sum_congr rfl; intro z _
  rw [Fintype.sum_eq_single ![]]
  · rfl
  · intro w hw
    exact absurd (funext (fun i => Fin.elim0 i)) hw

lemma ntp_vec (x y z : Bool) : ntp ![x, y, z] = x.toNat + y.toNat + z.toNat := by
  cases x <;> cases y <;> cases z <;> decide

lemma beq_vec (x y z u v w : Bool) :
    (fun j => (![x, y, z] j == ![u, v, w] j)) = ![x == u, y == v, z == w] := by
  funext j
  fin_cases j <;> rfl

lemma pat_eval (F : ℕ → ℝ) : ∑ p, F (ntp p) = F 0 + 3 * F 1 + 3 * F 2 + F 3 := by
  rw [sum_fin3]
  simp only [Fintype.sum_bool, ntp_vec, Bool.toNat_true, Bool.toNat_false]
  norm_num
  ring

-- flipping signs so that the truth value of a literal becomes its sign
def flipE (a : Fin n → Bool) : Fin n × Bool ≃ Fin n × Bool where
  toFun x := (x.1, decide (a x.1 = x.2))
  invFun x := (x.1, if x.2 then a x.1 else !a x.1)
  left_inv x := by
    rcases x with ⟨v, s⟩
    cases h : a v <;> cases s <;> simp [h]
  right_inv x := by
    rcases x with ⟨v, t⟩
    cases h : a v <;> cases t <;> simp [h]

def splitE : (Fin 3 → Fin n × Bool) ≃ (Fin 3 → Fin n) × (Fin 3 → Bool) where
  toFun c := (fun j => (c j).1, fun j => (c j).2)
  invFun q := fun j => (q.1 j, q.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

lemma sum_sign (F : (Fin 3 → Fin n) → (Fin 3 → Bool) → ℝ) :
    ∑ c : Fin 3 → Fin n × Bool, F (fun j => (c j).1) (fun j => (c j).2) =
      ∑ vs : Fin 3 → Fin n, ∑ p : Fin 3 → Bool, F vs p := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv splitE _ _ (fun c => rfl)

lemma sum_single (a : Fin n → Bool) (F : (Fin 3 → Bool) → ℝ) :
    ∑ c : Fin 3 → Fin n × Bool, F (tau a c) = (n:ℝ) ^ 3 * ∑ p, F p := by
  have e1 : ∑ c : Fin 3 → Fin n × Bool, F (tau a c) =
      ∑ c : Fin 3 → Fin n × Bool, F (fun j => (c j).2) :=
    Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (flipE a)) _ _ (fun c => rfl)
  rw [e1, sum_sign (fun _ p => F p), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Fintype.card_fun]

lemma flip_aux (x y s : Bool) :
    decide (y = s) = (decide (x = s) == decide (x = y)) := by
  cases x <;> cases y <;> cases s <;> rfl

lemma sum_fib3 (g : Fin n → Bool) (H : (Fin 3 → Bool) → ℝ) :
    ∑ vs : Fin 3 → Fin n, H (fun j => g (vs j)) =
      ∑ q, (∏ j, (#(univ.filter (fun v => g v = q j)) : ℝ)) * H q := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun vs : Fin 3 → Fin n => fun j => g (vs j))
    (f := fun vs => H (fun j => g (vs j)))]
  apply Finset.sum_congr rfl
  intro q _
  have hc : ∀ vs ∈ univ.filter (fun vs : Fin 3 → Fin n => (fun j => g (vs j)) = q),
      H (fun j => g (vs j)) = H q := by
    intro vs hvs
    rw [(Finset.mem_filter.mp hvs).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hset : univ.filter (fun vs : Fin 3 → Fin n => (fun j => g (vs j)) = q) =
      Fintype.piFinset (fun j => univ.filter (fun v => g v = q j)) := by
    ext vs
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hset, Fintype.card_piFinset]
  push_cast
  rfl

-- the agreement count of two assignments
def agr (a b : Fin n → Bool) : ℕ := #(univ.filter (fun v => a v = b v))

lemma card_agr_false (a b : Fin n → Bool) :
    (#(univ.filter (fun v => decide (a v = b v) = false)) : ℝ) = n - agr a b := by
  have h := @Finset.card_filter_add_card_filter_not _ univ (fun v => a v = b v) _ _
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have e : univ.filter (fun v => decide (a v = b v) = false) = univ.filter (fun v => ¬ a v = b v) := by
    ext v; simp
  rw [e, agr]
  have : ((#(univ.filter (fun v => a v = b v)) + #(univ.filter (fun v => ¬ a v = b v)) : ℕ) : ℝ) = n := by
    rw [h]
  push_cast at this
  linarith

lemma card_agr_true (a b : Fin n → Bool) :
    (#(univ.filter (fun v => decide (a v = b v) = true)) : ℝ) = agr a b := by
  rw [agr]; congr 2; ext v; simp

lemma card_agr_true' (a b : Fin n → Bool) :
    (#(univ.filter (fun v => a v = b v)) : ℝ) = agr a b := rfl

lemma card_agr_false' (a b : Fin n → Bool) :
    (#(univ.filter (fun v => ¬ a v = b v)) : ℝ) = n - agr a b := by
  rw [← card_agr_false a b]
  congr 2
  ext v
  simp

lemma sum_pair (a b : Fin n → Bool) (F : (Fin 3 → Bool) → (Fin 3 → Bool) → ℝ) :
    ∑ c : Fin 3 → Fin n × Bool, F (tau a c) (tau b c) =
      ∑ p : Fin 3 → Bool, ∑ q : Fin 3 → Bool,
        (∏ j, (if q j then (agr a b : ℝ) else (n:ℝ) - agr a b)) *
          F p (fun j => (p j == q j)) := by
  have hc : ∀ t : Bool, (#(univ.filter (fun v => decide (a v = b v) = t)) : ℝ) =
      if t then (agr a b : ℝ) else (n:ℝ) - agr a b := by
    intro t
    cases t
    · rw [card_agr_false]; simp
    · rw [card_agr_true]; simp
  have e1 : ∑ c : Fin 3 → Fin n × Bool, F (tau a c) (tau b c) =
      ∑ c : Fin 3 → Fin n × Bool, F (fun j => (c j).2)
        (fun j => ((c j).2 == decide (a (c j).1 = b (c j).1))) := by
    apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (flipE a))
    intro c
    congr 1
    funext j
    exact flip_aux _ _ _
  rw [e1, sum_sign (fun vs p => F p (fun j => (p j == decide (a (vs j) = b (vs j)))))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [sum_fib3 (fun v => decide (a v = b v)) (fun q => F p (fun j => (p j == q j)))]
  simp only [hc]

theorem sum_W (a : Fin n → Bool) : ∑ c, W c a = 256 * (n:ℝ) ^ 3 := by
  unfold W
  rw [sum_single a (fun p => wt (ntp p)), pat_eval]
  norm_num [wt]
  ring

-- the indicator of an unsatisfied clause
def un (c : Fin 3 → Fin n × Bool) (a : Fin n → Bool) : ℝ := if ntp (tau a c) = 0 then 1 else 0

theorem sum_W_un (a : Fin n → Bool) : ∑ c, W c a * un c a = 10 * (n:ℝ) ^ 3 := by
  unfold W un
  rw [sum_single a (fun p => wt (ntp p) * (if ntp p = 0 then 1 else 0)),
    pat_eval (fun k => wt k * (if k = 0 then 1 else 0))]
  norm_num [wt] <;> ring

theorem sum_W_cent (a : Fin n → Bool) : ∑ c, W c a * (un c a - 5/128) = 0 := by
  unfold W un
  rw [sum_single a (fun p => wt (ntp p) * ((if ntp p = 0 then 1 else 0) - 5/128)),
    pat_eval (fun k => wt k * ((if k = 0 then 1 else 0) - 5/128))]
  norm_num [wt]

theorem sum_W_var (a : Fin n → Bool) :
    ∑ c, W c a * (un c a - 5/128) ^ 2 = 256 * (n:ℝ) ^ 3 * ((5/128) * (123/128)) := by
  unfold W un
  rw [sum_single a (fun p => wt (ntp p) * ((if ntp p = 0 then 1 else 0) - 5/128) ^ 2),
    pat_eval (fun k => wt k * ((if k = 0 then 1 else 0) - 5/128) ^ 2)]
  norm_num [wt]
  ring

theorem sum_WW (a b : Fin n → Bool) :
    ∑ c, W c a * W c b = 8 * (1024 * (n:ℝ) ^ 3 + 75 * n * (2 * agr a b - n) ^ 2 +
      49 * (2 * agr a b - n) ^ 3) := by
  unfold W
  rw [sum_pair a b (fun p q => wt (ntp p) * wt (ntp q))]
  simp only [sum_fin3]
  simp only [Fintype.sum_bool, beq_vec, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    ntp_vec, beq_self_eq_true, Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.not_false,
    Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, ite_true, ite_false]
  norm_num [wt]
  ring

end Weights

end FeigeH2

namespace FeigeH2

open Finset
open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

/-! ## D. Sums over instances: first and second moment -/

section Moments

variable {n m : ℕ}

lemma sum_prod_eq (g : Fin m → (Fin 3 → Fin n × Bool) → ℝ) :
    ∑ I : Fin m → Fin 3 → Fin n × Bool, ∏ i, g i (I i) = ∏ i, ∑ c, g i c := by
  rw [Finset.prod_univ_sum (fun _ => univ) g, Fintype.piFinset_univ]

lemma sum_prod_pow (g : (Fin 3 → Fin n × Bool) → ℝ) :
    ∑ I : Fin m → Fin 3 → Fin n × Bool, ∏ i, g (I i) = (∑ c, g c) ^ m := by
  rw [sum_prod_eq (fun _ c => g c), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

-- the weight of an assignment, and the weighted count of assignments
def Zw (I : Fin m → Fin 3 → Fin n × Bool) (a : Fin n → Bool) : ℝ := ∏ i, W (I i) a

def Z (I : Fin m → Fin 3 → Fin n × Bool) : ℝ := ∑ a, Zw I a

lemma W_nonneg (c : Fin 3 → Fin n × Bool) (a : Fin n → Bool) : 0 ≤ W c a := by
  unfold W wt
  split_ifs <;> norm_num

lemma Zw_nonneg (I : Fin m → Fin 3 → Fin n × Bool) (a : Fin n → Bool) : 0 ≤ Zw I a :=
  Finset.prod_nonneg (fun i _ => W_nonneg _ _)

theorem sum_Zw (a : Fin n → Bool) :
    ∑ I : Fin m → Fin 3 → Fin n × Bool, Zw I a = (256 * (n:ℝ) ^ 3) ^ m := by
  unfold Zw
  rw [sum_prod_pow (fun c => W c a), sum_W]

theorem sum_Z2 :
    ∑ I : Fin m → Fin 3 → Fin n × Bool, Z I ^ 2 =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, (∑ c, W c a * W c b) ^ m := by
  have h : ∀ I : Fin m → Fin 3 → Fin n × Bool,
      Z I ^ 2 = ∑ a, ∑ b, ∏ i, (W (I i) a * W (I i) b) := by
    intro I
    unfold Z Zw
    rw [sq, Finset.sum_mul_sum]
    simp only [← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun I _ => h I), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact sum_prod_pow (fun c => W c a * W c b)

theorem card_bool_fun_eq_choose {Q : Type*} [Fintype Q] [DecidableEq Q] (r : ℕ) :
    #(univ.filter (fun y : Q → Bool => #(univ.filter (fun q => y q = true)) = r)) =
      (Fintype.card Q).choose r := by
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  apply Finset.card_bij (fun y _ => univ.filter (fun q => y q = true))
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    simp [Finset.mem_powersetCard, hy]
  · intro y1 _ y2 _ h
    funext q
    have := congrArg (fun s => q ∈ s) h
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
    cases h1 : y1 q <;> cases h2 : y2 q <;> simp_all
  · intro s hs
    refine ⟨fun q => decide (q ∈ s), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      exact (Finset.mem_powersetCard.mp hs).2
    · ext q; simp

def agrE (a : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun b := fun v => decide (a v = b v)
  invFun d := fun v => if d v then a v else !a v
  left_inv b := by
    funext v
    cases h : a v <;> cases h' : b v <;> simp [h, h']
  right_inv d := by
    funext v
    cases h : a v <;> cases h' : d v <;> simp [h, h']

theorem sum_agr (a : Fin n → Bool) (h : ℕ → ℝ) :
    ∑ b, h (agr a b) = ∑ k ∈ range (n+1), (n.choose k : ℝ) * h k := by
  have e : ∑ b, h (agr a b) = ∑ d : Fin n → Bool, h (#(univ.filter (fun v => d v = true))) := by
    apply Fintype.sum_equiv (agrE a)
    intro b
    congr 1
    unfold agr
    congr 1
    ext v
    simp [agrE]
  rw [e, ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (n+1))
    (g := fun d : Fin n → Bool => #(univ.filter (fun v => d v = true)))]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_congr rfl (g := fun _ => h k) (fun d hd => by rw [(Finset.mem_filter.mp hd).2])]
    rw [Finset.sum_const, nsmul_eq_mul, card_bool_fun_eq_choose, Fintype.card_fin]
  · intro d _
    rw [Finset.mem_range]
    have := Finset.card_le_univ (univ.filter (fun v => d v = true))
    rw [Fintype.card_fin] at this
    omega

theorem sum_Z2_le (hn : 0 < n) :
    ∑ I : Fin (5*n) → Fin 3 → Fin n × Bool, Z I ^ 2 ≤
      2 ^ n * ((n:ℝ) + 1) * 2 ^ n * (8192 * (n:ℝ) ^ 3) ^ (5*n) := by
  rw [sum_Z2]
  simp only [sum_WW]
  have hb : ∀ a : Fin n → Bool, ∑ b, (8 * (1024 * (n:ℝ) ^ 3 + 75 * n * (2 * (agr a b : ℝ) - n) ^ 2 +
      49 * (2 * (agr a b : ℝ) - n) ^ 3)) ^ (5*n) ≤ ((n:ℝ) + 1) * 2 ^ n * (8192 * (n:ℝ) ^ 3) ^ (5*n) := by
    intro a
    rw [sum_agr a (fun k => (8 * (1024 * (n:ℝ) ^ 3 + 75 * n * (2 * (k:ℝ) - n) ^ 2 +
      49 * (2 * (k:ℝ) - n) ^ 3)) ^ (5*n))]
    calc _ ≤ ∑ k ∈ range (n+1), (2:ℝ) ^ n * (8192 * (n:ℝ) ^ 3) ^ (5*n) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hpt := pair_term_bound n k hk' hn
          have h8 : (0:ℝ) ≤ 8 ^ (5*n) := by positivity
          calc (n.choose k : ℝ) * (8 * (1024 * (n:ℝ) ^ 3 + 75 * n * (2 * (k:ℝ) - n) ^ 2 +
                49 * (2 * (k:ℝ) - n) ^ 3)) ^ (5*n)
              = 8 ^ (5*n) * ((n.choose k : ℝ) * (1024 * (n:ℝ) ^ 3 + 75 * n * (2 * (k:ℝ) - n) ^ 2 +
                49 * (2 * (k:ℝ) - n) ^ 3) ^ (5*n)) := by rw [mul_pow]; ring
            _ ≤ 8 ^ (5*n) * (2 ^ n * (1024 * (n:ℝ) ^ 3) ^ (5*n)) :=
                mul_le_mul_of_nonneg_left hpt h8
            _ = (2:ℝ) ^ n * (8192 * (n:ℝ) ^ 3) ^ (5*n) := by
                rw [show (8192 * (n:ℝ) ^ 3) ^ (5*n) = 8 ^ (5*n) * (1024 * (n:ℝ) ^ 3) ^ (5*n) by
                  rw [← mul_pow]; congr 1; ring]
                ring
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  calc _ ≤ ∑ _a : Fin n → Bool, ((n:ℝ) + 1) * 2 ^ n * (8192 * (n:ℝ) ^ 3) ^ (5*n) :=
        Finset.sum_le_sum (fun a _ => hb a)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        ring

end Moments

/-! ## E. The planted count: few unsatisfied clauses under the weights -/

section Planted

variable {n m : ℕ}

-- the number of clauses an assignment leaves unsatisfied
def U (I : Fin m → Fin 3 → Fin n × Bool) (a : Fin n → Bool) : ℕ :=
  #(univ.filter (fun i => ntp (tau a (I i)) = 0))

lemma U_eq (I : Fin m → Fin 3 → Fin n × Bool) (a : Fin n → Bool) :
    (U I a : ℝ) = ∑ i, un (I i) a := by
  unfold U un
  rw [Finset.card_filter]
  push_cast
  rfl

lemma cross (a : Fin n → Bool) (i j : Fin m) :
    ∑ I : Fin m → Fin 3 → Fin n × Bool, Zw I a * ((un (I i) a - 5/128) * (un (I j) a - 5/128)) =
      if i = j then (256 * (n:ℝ) ^ 3 * ((5/128) * (123/128))) * (256 * (n:ℝ) ^ 3) ^ (m - 1)
      else 0 := by
  have hprod : ∀ I : Fin m → Fin 3 → Fin n × Bool,
      Zw I a * ((un (I i) a - 5/128) * (un (I j) a - 5/128)) =
        ∏ k, (W (I k) a * ((if k = i then un (I k) a - 5/128 else 1) *
          (if k = j then un (I k) a - 5/128 else 1))) := by
    intro I
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq' univ i,
      Finset.prod_ite_eq' univ j]
    simp [Zw]
  calc _ = ∑ I : Fin m → Fin 3 → Fin n × Bool, ∏ k, (W (I k) a *
          ((if k = i then un (I k) a - 5/128 else 1) * (if k = j then un (I k) a - 5/128 else 1))) :=
        Finset.sum_congr rfl (fun I _ => hprod I)
    _ = ∏ k, ∑ c, (W c a * ((if k = i then un c a - 5/128 else 1) *
          (if k = j then un c a - 5/128 else 1))) :=
        sum_prod_eq (fun k c => W c a * ((if k = i then un c a - 5/128 else 1) *
          (if k = j then un c a - 5/128 else 1)))
    _ = _ := by
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, Fintype.prod_eq_mul_prod_compl i]
          have h1 : ∑ c, (W c a * ((if i = i then un c a - 5/128 else 1) *
              (if i = i then un c a - 5/128 else 1))) =
              256 * (n:ℝ) ^ 3 * ((5/128) * (123/128)) := by
            simp only [if_pos rfl, ← sq]
            exact sum_W_var a
          have h2 : ∀ k ∈ ({i}ᶜ : Finset (Fin m)), ∑ c, (W c a * ((if k = i then un c a - 5/128 else 1) *
              (if k = i then un c a - 5/128 else 1))) = 256 * (n:ℝ) ^ 3 := by
            intro k hk
            have hki : k ≠ i := by simpa using hk
            simp only [if_neg hki, mul_one]
            exact sum_W a
          rw [h1, Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_compl,
            Finset.card_singleton, Fintype.card_fin]
        · rw [if_neg hij]
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp only [if_pos rfl, if_neg hij, mul_one]
          exact sum_W_cent a

theorem sum_dev (a : Fin n → Bool) :
    ∑ I : Fin m → Fin 3 → Fin n × Bool, Zw I a * ((U I a : ℝ) - 5/128 * m) ^ 2 =
      m * ((256 * (n:ℝ) ^ 3 * ((5/128) * (123/128))) * (256 * (n:ℝ) ^ 3) ^ (m - 1)) := by
  have hI : ∀ I : Fin m → Fin 3 → Fin n × Bool, Zw I a * ((U I a : ℝ) - 5/128 * m) ^ 2 =
      ∑ i, ∑ j, Zw I a * ((un (I i) a - 5/128) * (un (I j) a - 5/128)) := by
    intro I
    rw [U_eq]
    have e : (∑ i, un (I i) a) - 5/128 * (m:ℝ) = ∑ i, (un (I i) a - 5/128) := by
      rw [Finset.sum_sub_distrib]
      simp
      ring
    rw [e, sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun I _ => hI I), Finset.sum_comm]
  simp only [fun i => Finset.sum_comm (s := (univ : Finset (Fin m → Fin 3 → Fin n × Bool)))
    (t := (univ : Finset (Fin m))) (f := fun I j => Zw I a * ((un (I i) a - 5/128) *
      (un (I j) a - 5/128)))]
  simp only [cross, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_Zw_bad (a : Fin n → Bool) (T : ℝ) (hT : 5/128 * (m:ℝ) < T) :
    ∑ I : Fin m → Fin 3 → Fin n × Bool, (if T < (U I a : ℝ) then Zw I a else 0) ≤
      m * ((256 * (n:ℝ) ^ 3 * ((5/128) * (123/128))) * (256 * (n:ℝ) ^ 3) ^ (m - 1)) /
        (T - 5/128 * m) ^ 2 := by
  have hpos : 0 < (T - 5/128 * (m:ℝ)) ^ 2 := pow_pos (by linarith) 2
  rw [le_div_iff₀ hpos, ← sum_dev a, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro I _
  split_ifs with h
  · have h1 : T - 5/128 * (m:ℝ) ≤ (U I a : ℝ) - 5/128 * m := by linarith
    have h2 : (T - 5/128 * (m:ℝ)) ^ 2 ≤ ((U I a : ℝ) - 5/128 * m) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    exact mul_le_mul_of_nonneg_left h2 (Zw_nonneg I a)
  · rw [zero_mul]
    exact mul_nonneg (Zw_nonneg I a) (sq_nonneg _)

-- the weighted count of assignments with at most T unsatisfied clauses
noncomputable def Zs (T : ℝ) (I : Fin m → Fin 3 → Fin n × Bool) : ℝ :=
  ∑ a, if (U I a : ℝ) ≤ T then Zw I a else 0

theorem sum_Zs_ge (T : ℝ) (hT : 5/128 * (m:ℝ) < T) :
    2 ^ n * ((256 * (n:ℝ) ^ 3) ^ m - m * ((256 * (n:ℝ) ^ 3 * ((5/128) * (123/128))) *
      (256 * (n:ℝ) ^ 3) ^ (m - 1)) / (T - 5/128 * m) ^ 2) ≤
      ∑ I : Fin m → Fin 3 → Fin n × Bool, Zs T I := by
  unfold Zs
  rw [Finset.sum_comm]
  have ha : ∀ a : Fin n → Bool, (256 * (n:ℝ) ^ 3) ^ m - m * ((256 * (n:ℝ) ^ 3 * ((5/128) * (123/128))) *
      (256 * (n:ℝ) ^ 3) ^ (m - 1)) / (T - 5/128 * m) ^ 2 ≤
      ∑ I : Fin m → Fin 3 → Fin n × Bool, (if (U I a : ℝ) ≤ T then Zw I a else 0) := by
    intro a
    have e : ∑ I : Fin m → Fin 3 → Fin n × Bool, (if (U I a : ℝ) ≤ T then Zw I a else 0) =
        ∑ I : Fin m → Fin 3 → Fin n × Bool, Zw I a -
          ∑ I : Fin m → Fin 3 → Fin n × Bool, (if T < (U I a : ℝ) then Zw I a else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro I _
      split_ifs with h1 h2 h2
      · exfalso; linarith
      · ring
      · ring
      · exfalso; push_neg at h1 h2; linarith
    rw [e, sum_Zw]
    linarith [sum_Zw_bad a T hT]
  calc _ = ∑ _a : Fin n → Bool, ((256 * (n:ℝ) ^ 3) ^ m - m * ((256 * (n:ℝ) ^ 3 *
        ((5/128) * (123/128))) * (256 * (n:ℝ) ^ 3) ^ (m - 1)) / (T - 5/128 * m) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp [Fintype.card_fun]
    _ ≤ _ := Finset.sum_le_sum (fun a _ => ha a)

lemma Zs_nonneg (T : ℝ) (I : Fin m → Fin 3 → Fin n × Bool) : 0 ≤ Zs T I := by
  unfold Zs
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact Zw_nonneg I a
  · exact le_refl 0

lemma Zs_le (T : ℝ) (I : Fin m → Fin 3 → Fin n × Bool) : Zs T I ≤ Z I := by
  unfold Zs Z
  apply Finset.sum_le_sum
  intro a _
  split_ifs
  · exact le_refl _
  · exact Zw_nonneg I a

theorem cauchy_good (T : ℝ) :
    (∑ I : Fin m → Fin 3 → Fin n × Bool, Zs T I) ^ 2 ≤
      (#(univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool => ∃ a, (U I a : ℝ) ≤ T)) : ℝ) *
        ∑ I : Fin m → Fin 3 → Fin n × Bool, Z I ^ 2 := by
  set B := univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool => ∃ a, (U I a : ℝ) ≤ T) with hB
  have h1 : ∑ I ∈ B, Zs T I = ∑ I : Fin m → Fin 3 → Fin n × Bool, Zs T I := by
    apply Finset.sum_filter_of_ne
    intro I _ hI
    by_contra hno
    apply hI
    unfold Zs
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg]
    intro ha
    exact hno ⟨a, ha⟩
  rw [← h1]
  calc (∑ I ∈ B, Zs T I) ^ 2 ≤ (#B : ℝ) * ∑ I ∈ B, Zs T I ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (#B : ℝ) * ∑ I : Fin m → Fin 3 → Fin n × Bool, Z I ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc ∑ I ∈ B, Zs T I ^ 2 ≤ ∑ I ∈ B, Z I ^ 2 := by
              apply Finset.sum_le_sum
              intro I _
              exact pow_le_pow_left₀ (Zs_nonneg T I) (Zs_le T I) 2
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => sq_nonneg _)

theorem numSat_add_U (I : Fin m → Fin 3 → Fin n × Bool) (a : Fin n → Bool) :
    numSat I a + U I a = m := by
  have e : univ.filter (fun i => ntp (tau a (I i)) = 0) =
      univ.filter (fun i : Fin m => ¬ ∃ k : Fin 3, a (I i k).1 = (I i k).2) := by
    ext i
    simp [ntp, tau, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  unfold U numSat
  rw [e]
  have h := @Finset.card_filter_add_card_filter_not _ univ
    (fun i : Fin m => ∃ k : Fin 3, a (I i k).1 = (I i k).2) _ _
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

end Planted

/-! ## F. The optimum and assembly -/

section Assembly

variable {n m : ℕ}

def G (I : Fin m → Fin 3 → Fin n × Bool) : ℕ := univ.sup (fun a : Fin n → Bool => numSat I a)

theorem G_attained (I : Fin m → Fin 3 → Fin n × Bool) : ∃ a, numSat I a = G I := by
  obtain ⟨a, _, h⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin n → Bool)) univ_nonempty
    (fun a => numSat I a)
  exact ⟨a, h.symm⟩

theorem le_G (I : Fin m → Fin 3 → Fin n × Bool) (a : Fin n → Bool) : numSat I a ≤ G I :=
  Finset.le_sup (f := fun a : Fin n → Bool => numSat I a) (mem_univ a)

theorem numSat_update_le (I : Fin m → Fin 3 → Fin n × Bool) (j : Fin m) (c : Fin 3 → Fin n × Bool)
    (a : Fin n → Bool) : numSat (Function.update I j c) a ≤ numSat I a + 1 := by
  unfold numSat
  calc #(univ.filter (fun j' : Fin m => ∃ k : Fin 3, a ((Function.update I j c) j' k).1 =
          ((Function.update I j c) j' k).2))
      ≤ #(insert j (univ.filter (fun j' : Fin m => ∃ k : Fin 3, a (I j' k).1 = (I j' k).2))) := by
        apply Finset.card_le_card
        intro j' hj'
        by_cases h : j' = j
        · simp [h]
        · simp only [mem_filter, mem_univ, true_and, Function.update_of_ne h] at hj'
          simp [h, hj']
    _ ≤ _ := Finset.card_insert_le _ _

theorem G_bd (I : Fin m → Fin 3 → Fin n × Bool) (j : Fin m) (c : Fin 3 → Fin n × Bool) :
    |((G (Function.update I j c) : ℕ) : ℝ) - (G I : ℝ)| ≤ 1 := by
  have h1 : G (Function.update I j c) ≤ G I + 1 := by
    obtain ⟨a, ha⟩ := G_attained (Function.update I j c)
    rw [← ha]
    exact (numSat_update_le I j c a).trans (Nat.add_le_add_right (le_G I a) 1)
  have h2 : G I ≤ G (Function.update I j c) + 1 := by
    obtain ⟨a, ha⟩ := G_attained I
    rw [← ha]
    have e : I = Function.update (Function.update I j c) j (I j) := by simp
    calc numSat I a = numSat (Function.update (Function.update I j c) j (I j)) a := by
          conv_lhs => rw [e]
      _ ≤ numSat (Function.update I j c) a + 1 := numSat_update_le _ j (I j) a
      _ ≤ G (Function.update I j c) + 1 := Nat.add_le_add_right (le_G _ a) 1
  rw [abs_le]
  constructor
  · have : (G I : ℝ) ≤ (G (Function.update I j c) : ℝ) + 1 := by exact_mod_cast h2
    linarith
  · have : (G (Function.update I j c) : ℝ) ≤ (G I : ℝ) + 1 := by exact_mod_cast h1
    linarith

set_option maxHeartbeats 1600000 in
theorem main_count (d : ℕ) (hd : d = 5) (n : ℕ) (hn : 10 ^ 15 ≤ n) :
    (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) <
      2 * ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
        ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ) := by
  subst hd
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hnR : (10:ℝ) ^ 15 ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn0
  haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  set m := 5 * n with hm
  have hm0 : 0 < m := by omega
  have hmR : (m:ℝ) = 5 * n := by rw [hm]; push_cast; ring
  -- sizes
  set N : ℝ := (Fintype.card (Fin 3 → Fin n × Bool) : ℝ) with hN
  have hN8 : N = 8 * (n:ℝ) ^ 3 := by
    rw [hN]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring
  have hOm : (Fintype.card (Fin m → Fin 3 → Fin n × Bool) : ℝ) = N ^ m := by
    rw [hN, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  set Om : ℝ := (Fintype.card (Fin m → Fin 3 → Fin n × Bool) : ℝ) with hOmdef
  set S : ℝ := 256 * (n:ℝ) ^ 3 with hS
  have hSpos : 0 < S := by positivity
  set T : ℝ := 79 * (n:ℝ) / 400 with hT
  have hTm : 5/128 * (m:ℝ) < T := by rw [hmR, hT]; linarith
  -- first moment of the planted count
  have hS1 : S ^ m = S * S ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hZs := sum_Zs_ge (n := n) (m := m) T hTm
  rw [← hS] at hZs
  have heps : (m:ℝ) * ((S * ((5/128) * (123/128))) * S ^ (m - 1)) / (T - 5/128 * m) ^ 2 ≤ S ^ m / 2 := by
    have hd2 : 0 < (T - 5/128 * (m:ℝ)) ^ 2 := pow_pos (by linarith) 2
    have hP : 0 < S * S ^ (m - 1) := mul_pos hSpos (pow_pos hSpos _)
    have key : (m:ℝ) * ((S * ((5/128) * (123/128))) * S ^ (m - 1)) =
        ((m:ℝ) * ((5/128) * (123/128))) * (S * S ^ (m - 1)) := by ring
    rw [div_le_iff₀ hd2, hS1, key]
    have hcoef : (m:ℝ) * ((5/128) * (123/128)) ≤ (T - 5/128 * m) ^ 2 / 2 := by
      rw [hmR, hT]
      have hsq : (79 * (n:ℝ) / 400 - 5/128 * (5 * n)) = 7 * n / 3200 := by ring
      rw [hsq]
      have h := mul_le_mul_of_nonneg_left hnR (le_of_lt hnpos)
      first | linarith | nlinarith [h]
    calc ((m:ℝ) * ((5/128) * (123/128))) * (S * S ^ (m - 1))
        ≤ ((T - 5/128 * m) ^ 2 / 2) * (S * S ^ (m - 1)) := mul_le_mul_of_nonneg_right hcoef hP.le
      _ = S * S ^ (m - 1) / 2 * (T - 5/128 * m) ^ 2 := by ring
  have hZs2 : 2 ^ n * (S ^ m / 2) ≤ ∑ I : Fin m → Fin 3 → Fin n × Bool, Zs T I := by
    refine le_trans ?_ hZs
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  -- second moment
  have hZ2 := sum_Z2_le (n := n) hn0
  have hCS := cauchy_good (n := n) (m := m) T
  set B := univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool => ∃ a, (U I a : ℝ) ≤ T) with hB
  have hSq : S ^ 2 = N * (8192 * (n:ℝ) ^ 3) := by rw [hN8, hS]; ring
  have hB1 : Om / 4 ≤ (#B : ℝ) * ((n:ℝ) + 1) := by
    have hK : 0 < (2:ℝ) ^ n * 2 ^ n * (8192 * (n:ℝ) ^ 3) ^ m := by positivity
    have hlhs : (2 ^ n * (S ^ m / 2)) ^ 2 = ((2:ℝ) ^ n * 2 ^ n * (8192 * (n:ℝ) ^ 3) ^ m) * (Om / 4) := by
      have e1 : (2 ^ n * (S ^ m / 2)) ^ 2 = (2:ℝ) ^ n * 2 ^ n * (S ^ 2) ^ m / 4 := by ring
      rw [e1, hSq, mul_pow, hOm]
      ring
    have h3 : (2 ^ n * (S ^ m / 2)) ^ 2 ≤ (#B : ℝ) * (2 ^ n * ((n:ℝ) + 1) * 2 ^ n * (8192 * (n:ℝ) ^ 3) ^ m) := by
      calc (2 ^ n * (S ^ m / 2)) ^ 2 ≤ (∑ I : Fin m → Fin 3 → Fin n × Bool, Zs T I) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hZs2 2
        _ ≤ _ := hCS
        _ ≤ _ := mul_le_mul_of_nonneg_left hZ2 (Nat.cast_nonneg _)
    rw [hlhs] at h3
    have h4 : ((2:ℝ) ^ n * 2 ^ n * (8192 * (n:ℝ) ^ 3) ^ m) * (Om / 4) ≤
        ((2:ℝ) ^ n * 2 ^ n * (8192 * (n:ℝ) ^ 3) ^ m) * ((#B : ℝ) * ((n:ℝ) + 1)) := by
      calc _ ≤ _ := h3
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 hK
  have hOmpos : 0 < Om := by rw [hOm, hN8]; positivity
  -- concentration of the optimum
  set f : (Fin m → Fin 3 → Fin n × Bool) → ℝ := fun I => (G I : ℝ) with hf
  have hfb : ∀ x i c, |f (Function.update x i c) - f x| ≤ 1 := fun x i c => G_bd x i c
  set s : ℝ := (n:ℝ) / 800 with hs
  have hs0 : 0 ≤ s := by positivity
  have hup := upper_tail (C := Fin 3 → Fin n × Bool) m hm0 f hfb s hs0
  have hlo := lower_tail (C := Fin 3 → Fin n × Bool) m hm0 f hfb s hs0
  rw [← hN] at hup hlo
  rw [← hOm] at hup hlo
  set E : ℝ := Real.exp (-(s ^ 2 / (2 * m))) with hE
  set μ : ℝ := (∑ y, f y) / Om with hμ
  have hE0 : 0 < E := Real.exp_pos _
  have hEsmall : 4 * ((n:ℝ) + 1) * E < 1 := by
    have hx : s ^ 2 / (2 * m) = (n:ℝ) / 6400000 := by
      rw [hs, hmR]
      field_simp
      ring
    rw [hE, hx, Real.exp_neg]
    have hq := Real.quadratic_le_exp_of_nonneg (x := (n:ℝ) / 6400000) (by positivity)
    have hbig : 4 * ((n:ℝ) + 1) < 1 + (n:ℝ) / 6400000 + ((n:ℝ) / 6400000) ^ 2 / 2 := by
      have h := mul_le_mul_of_nonneg_left hnR (le_of_lt hnpos)
      first | linarith | nlinarith [h]
    have hex : 0 < Real.exp ((n:ℝ) / 6400000) := Real.exp_pos _
    rw [← div_eq_mul_inv, div_lt_one hex]
    linarith
  have hE2 : Om * E < Om / 2 := by
    have h0 := mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hE0.le
    have h4 : 4 * E ≤ 4 * ((n:ℝ) + 1) * E := by linarith
    have hE' : E < 1 / 2 := by linarith
    have := mul_lt_mul_of_pos_left hE' hOmpos
    linarith
  -- the mean is large
  have hmean : (m:ℝ) - T < μ + s := by
    by_contra hcon
    push_neg at hcon
    have hsub : B ⊆ univ.filter (fun x => μ + s ≤ f x) := by
      intro I hI
      obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hI).2
      have hsum := numSat_add_U I a
      have hle := le_G I a
      have h1 : (m:ℝ) - T ≤ (G I : ℝ) := by
        have : ((numSat I a : ℕ) : ℝ) + (U I a : ℝ) = m := by exact_mod_cast hsum
        have : ((numSat I a : ℕ) : ℝ) ≤ (G I : ℝ) := by exact_mod_cast hle
        linarith
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      show μ + s ≤ (G I : ℝ)
      linarith
    have hcB : (#B : ℝ) ≤ Om * E := le_trans (by exact_mod_cast Finset.card_le_card hsub) hup
    have h5 : Om / 4 ≤ Om * E * ((n:ℝ) + 1) :=
      hB1.trans (mul_le_mul_of_nonneg_right hcB (by positivity))
    have h6 : Om * (4 * ((n:ℝ) + 1) * E) < Om * 1 := mul_lt_mul_of_pos_left hEsmall hOmpos
    linarith
  -- most instances are near the mean
  have hcompl : (#(univ.filter (fun x => f x ≤ μ - s)) : ℝ) +
      (#(univ.filter (fun x => ¬ f x ≤ μ - s)) : ℝ) = Om := by
    have h := @Finset.card_filter_add_card_filter_not _ (univ : Finset (Fin m → Fin 3 → Fin n × Bool))
      (fun x => f x ≤ μ - s) _ _
    rw [Finset.card_univ] at h
    rw [hOmdef]
    exact_mod_cast h
  have hsubg : univ.filter (fun x => ¬ f x ≤ μ - s) ⊆
      univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
        ∃ a : Fin n → Bool, (1-1/((5:ℕ):ℚ)^2)*((m:ℕ):ℚ) ≤ (numSat I a:ℚ)) := by
    intro I hI
    have hI' : μ - s < (G I : ℝ) := by
      have h0 : ¬ (G I : ℝ) ≤ μ - s := (Finset.mem_filter.mp hI).2
      linarith
    obtain ⟨a, ha⟩ := G_attained I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨a, ?_⟩
    have hG : (24:ℝ) * n < 5 * (G I : ℝ) := by
      rw [hmR, hT, hs] at hmean
      linarith
    have hGn : 24 * n < 5 * G I := by exact_mod_cast hG
    rw [ha]
    have hGq : (24:ℚ) * n < 5 * (G I : ℚ) := by exact_mod_cast hGn
    have hmQ : ((m:ℕ):ℚ) = 5 * n := by rw [hm]; push_cast; ring
    rw [hmQ]
    push_cast
    norm_num
    linarith
  have hfin : Om < 2 * (#(univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
        ∃ a : Fin n → Bool, (1-1/((5:ℕ):ℚ)^2)*((m:ℕ):ℚ) ≤ (numSat I a:ℚ))) : ℝ) := by
    have h1 : (#(univ.filter (fun x => ¬ f x ≤ μ - s)) : ℝ) ≤
        (#(univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
          ∃ a : Fin n → Bool, (1-1/((5:ℕ):ℚ)^2)*((m:ℕ):ℚ) ≤ (numSat I a:ℚ))) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubg
    linarith
  rw [hOmdef] at hfin
  have hnat : Fintype.card (Fin m → Fin 3 → Fin n × Bool) <
      2 * #(univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
        ∃ a : Fin n → Bool, (1-1/((5:ℕ):ℚ)^2)*((m:ℕ):ℚ) ≤ (numSat I a:ℚ))) := by
    exact_mod_cast hfin
  exact_mod_cast hnat

theorem H2_proof : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1.H2 := by
  intro d hd
  apply Filter.Eventually.frequently
  rw [Filter.eventually_atTop]
  exact ⟨10 ^ 15, fun n hn => main_count d hd n hn⟩

end Assembly

end FeigeH2

theorem OMA.solution : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1.H2 :=
  FeigeH2.H2_proof
