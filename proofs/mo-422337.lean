import OMAStatements.S_mo_422337

namespace OMA.S_mo_422337

open scoped BigOperators Topology
open Filter

lemma airyAbove (n i j : ℕ) (h : i < j) : airyRecurrence n i j = 0 := by
  induction i generalizing j with
  | zero => simp [airyRecurrence, show j ≠ 0 by omega]
  | succ i ih =>
    rw [airyRecurrence, if_neg (show j ≠ 0 by omega), ih (j - 1) (by omega),
      ih j (by omega)]
    ring

lemma airyDiagonal (n i : ℕ) : airyRecurrence n i i = 1 := by
  induction i with
  | zero => simp [airyRecurrence]
  | succ i ih => simp [airyRecurrence, ih, airyAbove n i (i + 1) (by omega)]

noncomputable def airyWeight (n m i j : ℕ) : ℝ := 1 + (n : ℝ) * j - (m : ℝ) * i

lemma airyCast (n m i j : ℕ) (hn : (m : ℤ) = (n : ℤ) - 1) :
    (airyRecurrence n (i + 1) j : ℝ) =
      (if j = 0 then 0 else (airyRecurrence n i (j - 1) : ℝ)) +
        airyWeight n m i j * (airyRecurrence n i j : ℝ) := by
  have hm : (m : ℝ) = (n : ℝ) - 1 := by exact_mod_cast hn
  by_cases hj : j = 0 <;> simp [airyRecurrence, hj, airyWeight, hm]

noncomputable def airyTerm (n m : ℕ) (u : ℝ → ℝ) (i j : ℕ) (c y : ℝ) : ℝ :=
  c * ((n : ℝ)^j / (m : ℝ)^i) * Real.rpow y (airyWeight n m i j / (m : ℝ)) *
    iteratedDeriv j u (Real.rpow y ((n : ℝ) / (m : ℝ)))

lemma airyTermDeriv (n m : ℕ) (hm : (m : ℝ) ≠ 0) (u : ℝ → ℝ)
    (i j : ℕ) (c : ℝ) {y : ℝ} (hy : 0 < y)
    (hu : DifferentiableAt ℝ (iteratedDeriv j u) (Real.rpow y ((n : ℝ) / (m : ℝ)))) :
    HasDerivAt (airyTerm n m u i j c)
      (airyTerm n m u (i + 1) j (airyWeight n m i j * c) y +
        airyTerm n m u (i + 1) (j + 1) c y) y := by
  let a : ℝ := (n : ℝ) / (m : ℝ)
  let e : ℝ := airyWeight n m i j / (m : ℝ)
  have ha := Real.hasDerivAt_rpow_const (p := a) (Or.inl hy.ne')
  have he := Real.hasDerivAt_rpow_const (p := e) (Or.inl hy.ne')
  have h := (he.const_mul (c * ((n : ℝ)^j / (m : ℝ)^i))).fun_mul (hu.hasDerivAt.comp y ha)
  refine h.congr_deriv ?_
  have he₁ : airyWeight n m (i + 1) j / (m : ℝ) = e - 1 := by
    dsimp [e, airyWeight]
    push_cast
    field_simp
    ring
  have he₂ : airyWeight n m (i + 1) (j + 1) / (m : ℝ) = e + (a - 1) := by
    dsimp [e, a, airyWeight]
    push_cast
    field_simp
    ring
  have hp : Real.rpow y (e + (a - 1)) = Real.rpow y e * Real.rpow y (a - 1) :=
    Real.rpow_add hy _ _
  simp only [airyTerm, he₁, he₂, hp, iteratedDeriv_succ, Function.comp_apply, pow_succ]
  dsimp [a, e]
  field_simp

lemma airyStep (n m : ℕ) (hn : (m : ℤ) = (n : ℤ) - 1) (u : ℝ → ℝ) (i : ℕ) (y : ℝ) :
    (∑ j ∈ Finset.range (i + 1),
      (airyTerm n m u (i + 1) j (airyWeight n m i j * (airyRecurrence n i j : ℝ)) y +
        airyTerm n m u (i + 1) (j + 1) (airyRecurrence n i j : ℝ) y)) =
    ∑ j ∈ Finset.range (i + 2), airyTerm n m u (i + 1) j (airyRecurrence n (i + 1) j : ℝ) y := by
  let f (j : ℕ) := airyTerm n m u (i + 1) j (airyWeight n m i j * (airyRecurrence n i j : ℝ)) y
  let g (j : ℕ) := airyTerm n m u (i + 1) j (if j = 0 then 0 else (airyRecurrence n i (j - 1) : ℝ)) y
  have hf : f (i + 1) = 0 := by simp [f, airyTerm, airyAbove n i (i + 1) (by omega)]
  have hg : g 0 = 0 := by simp [g, airyTerm]
  have hgs (j : ℕ) : g (j + 1) = airyTerm n m u (i + 1) (j + 1) (airyRecurrence n i j : ℝ) y := by
    simp [g]
  simp_rw [airyCast n m i _ hn]
  trans ∑ j ∈ Finset.range (i + 2), (f j + g j)
  · simp only [Finset.sum_add_distrib]
    rw [Finset.sum_range_succ f (i + 1), Finset.sum_range_succ' g (i + 1), hf, hg, add_zero, add_zero]
    simp only [hgs, f]
  · apply Finset.sum_congr rfl
    intro j hj
    dsimp [f, g, airyTerm]
    ring

lemma airyExpansion (n m : ℕ) (hn : (m : ℤ) = (n : ℤ) - 1) (hm : (m : ℝ) ≠ 0)
    (u : ℝ → ℝ) (hu : ∀ j < m, DifferentiableOn ℝ (iteratedDeriv j u) (Set.Ioi (0 : ℝ)))
    (i : ℕ) (hi : i ≤ m) (y : ℝ) (hy : 0 < y) :
    iteratedDeriv i (fun t => Real.rpow t (1 / (m : ℝ)) * u (Real.rpow t ((n : ℝ) / (m : ℝ)))) y =
      ∑ j ∈ Finset.range (i + 1), airyTerm n m u i j (airyRecurrence n i j : ℝ) y := by
  induction i generalizing y with
  | zero => simp [airyTerm, airyRecurrence, airyWeight]
  | succ i ih =>
    rw [iteratedDeriv_succ]
    have hy' : Set.Ioi (0 : ℝ) ∈ 𝓝 y := isOpen_Ioi.mem_nhds hy
    have h := HasDerivAt.fun_sum (u := Finset.range (i + 1)) (fun j hj =>
      airyTermDeriv n m hm u i j (airyRecurrence n i j : ℝ) hy
        ((hu j (by have := Finset.mem_range.mp hj; omega)).differentiableAt
          (isOpen_Ioi.mem_nhds (show Real.rpow y ((n : ℝ) / (m : ℝ)) ∈ Set.Ioi (0 : ℝ) from
            Real.rpow_pos_of_pos hy _))))
    rw [← airyStep n m hn u i y]
    apply (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [hy'] with t ht
    exact ih (by omega) t ht

lemma airyReverse (m : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range m, f j) = ∑ k ∈ Finset.Icc 1 m, f (m - k) := by
  refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro j hj l hl h
    simp only [Finset.mem_range] at hj hl
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [show m - (m - j) = j by have := Finset.mem_range.mp hj; omega]

lemma airyNormalizedTerm (n m : ℕ) (hn : (n : ℝ) ≠ 0) (hm : (m : ℝ) ≠ 0)
    (hnm : (n : ℝ) = (m : ℝ) + 1) (u : ℝ → ℝ) (y : ℝ) (hy : 0 < y) (c : ℝ)
    (k : ℕ) (hk : k ≤ m) :
    let a : ℝ := (n : ℝ) / (m : ℝ)
    let b : ℝ := 1 / (m : ℝ)
    let x := Real.rpow y a
    airyTerm n m u m (m - k) c y =
      (y * Real.rpow y b * a ^ m) * (c / (n : ℝ)^k * (iteratedDeriv (m - k) u x / x ^ k)) := by
  intro a b x
  have hx : x ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  have hpow : x ^ k = Real.rpow y (a * (k : ℝ)) := by
    change (Real.rpow y a) ^ k = Real.rpow y (a * (k : ℝ))
    exact (Real.rpow_natCast _ _).symm.trans (Real.rpow_mul hy.le _ _).symm
  have he : airyWeight n m m (m-k) / (m : ℝ) + a * (k : ℝ) = 1 + b := by
    dsimp [airyWeight, a, b]
    rw [Nat.cast_sub hk, hnm]
    field_simp
    ring
  have hf : Real.rpow y (airyWeight n m m (m-k) / (m : ℝ)) * x ^ k = y * Real.rpow y b := by
    rw [hpow]
    calc
      _ = Real.rpow y (airyWeight n m m (m-k) / (m : ℝ) + a * (k : ℝ)) := (Real.rpow_add hy _ _).symm
      _ = Real.rpow y (1 + b) := congrArg (Real.rpow y) he
      _ = _ := by
        change y ^ (1 + b) = y * y ^ b
        rw [Real.rpow_add hy, Real.rpow_one]
  have hc : (n : ℝ)^(m-k) / (m : ℝ)^m = a^m / (n : ℝ)^k := by
    dsimp [a]
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ hn)).2
    rw [div_mul_eq_mul_div, ← pow_add, Nat.sub_add_cancel hk]
  rw [airyTerm, hc, (eq_div_iff (pow_ne_zero k hx)).2 hf]
  change c * (a ^ m / (n : ℝ)^k) * (y * Real.rpow y b / x ^ k) * iteratedDeriv (m - k) u x = _
  ring

end OMA.S_mo_422337

open OMA.S_mo_422337
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_422337.main := by
  intro n hn u hu y hy m a b x ψ
  have hnm : m + 1 = n := by dsimp [m]; omega
  have hi : (m : ℤ) = (n : ℤ) - 1 := by
    have h : (m : ℤ) + 1 = (n : ℤ) := by exact_mod_cast hnm
    omega
  have hr : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hnm.symm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let F := y * Real.rpow y b * a ^ m
  let T (k : ℕ) := airyTerm n m u m (m - k) (airyRecurrence n m (m - k) : ℝ) y
  let S (k : ℕ) := ((airyNumerator n k : ℝ) / (n : ℝ)^k) * (negIteratedDeriv (m - k) u x / x^k)
  change negIteratedDeriv m ψ y - y * ψ y =
    F * (negIteratedDeriv m u x - (∑ k ∈ Finset.Icc 1 m, S k) - ((m : ℝ) / (n : ℝ))^m * u x)
  have hex : iteratedDeriv m ψ y = (∑ k ∈ Finset.Icc 1 m, T k) + T 0 := by
    calc
      _ = ∑ j ∈ Finset.range (m + 1), airyTerm n m u m j (airyRecurrence n m j : ℝ) y :=
        airyExpansion n m hi hm0 u hu m le_rfl y hy
      _ = _ := by rw [Finset.sum_range_succ, airyReverse]; rfl
  have hT (k : ℕ) (hk : k ≤ m) : T k =
      F * ((airyRecurrence n m (m - k) : ℝ) / (n : ℝ)^k * (iteratedDeriv (m - k) u x / x^k)) :=
    airyNormalizedTerm n m hn0 hm0 hr u y hy _ k hk
  have hlead : (-1 : ℝ)^m * T 0 = F * negIteratedDeriv m u x := by
    rw [hT 0 (Nat.zero_le m)]
    simp only [Nat.sub_zero, airyDiagonal, Int.cast_one, pow_zero, div_one, one_mul, negIteratedDeriv]
    ring
  have hS (k : ℕ) (hk : k ∈ Finset.Icc 1 m) : (-1 : ℝ)^m * T k = -(F * S k) := by
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    have hs : (-1 : ℝ)^m = -((-1 : ℝ)^(k - 1) * (-1 : ℝ)^(m - k)) := by
      calc
        _ = (-1 : ℝ)^((k - 1 + (m - k)) + 1) := congrArg (fun j : ℕ => (-1 : ℝ)^j) (by omega)
        _ = _ := by rw [pow_succ, pow_add]; ring
    rw [hT k hk₂, hs]
    have hnum : (airyNumerator n k : ℝ) = (-1 : ℝ)^(k - 1) * (airyRecurrence n m (m - k) : ℝ) := by
      simp [airyNumerator, hk₁, show k ≤ n - 1 from hk₂, m]
    dsimp only [S, negIteratedDeriv]
    rw [hnum]
    ring
  have hsum : (-1 : ℝ)^m * (∑ k ∈ Finset.Icc 1 m, T k) = -(F * (∑ k ∈ Finset.Icc 1 m, S k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hS
  have hderiv : negIteratedDeriv m ψ y = F * (negIteratedDeriv m u x - ∑ k ∈ Finset.Icc 1 m, S k) := by
    change (-1 : ℝ)^m * iteratedDeriv m ψ y = _
    rw [hex, mul_add, hsum, hlead]
    ring
  have hpow : a^m * ((m : ℝ) / (n : ℝ))^m = 1 := by
    have ha : a * ((m : ℝ) / (n : ℝ)) = 1 := by
      dsimp [a]
      field_simp
    rw [← mul_pow, ha, one_pow]
  have hpot : F * (((m : ℝ) / (n : ℝ))^m * u x) = y * ψ y := by
    change y * Real.rpow y b * a^m * (((m : ℝ) / (n : ℝ))^m * u x) = y * (Real.rpow y b * u x)
    calc
      _ = y * Real.rpow y b * (a^m * ((m : ℝ) / (n : ℝ))^m) * u x := by ring
      _ = _ := by rw [hpow, mul_one, mul_assoc]
  rw [hderiv, ← hpot]
  ring