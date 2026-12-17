import OMAStatements.S_mo_311956

namespace OMA.LacAux

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def truncPoly (p : ℕ) [Fact p.Prime] (N : ℕ) : Polynomial ℚ_[p] :=
  ∑ n ∈ Finset.range N, Polynomial.C ((p : ℚ_[p]) ^ (n + 1)) * Polynomial.X ^ (n + 1).factorial

lemma truncPoly_eval (N : ℕ) (x : ℚ_[p]) :
    (truncPoly p N).eval x = ∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ (n + 1) * x ^ (n + 1).factorial := by
  simp [truncPoly, Polynomial.eval_finsetSum]

lemma truncPoly_natDegree_le (N : ℕ) : (truncPoly p N).natDegree ≤ N.factorial := by
  unfold truncPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro n hn
  have hn' : n + 1 ≤ N := Finset.mem_range.1 hn
  calc (Polynomial.C ((p : ℚ_[p]) ^ (n + 1)) * Polynomial.X ^ (n + 1).factorial).natDegree
      ≤ (n + 1).factorial := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        simp
    _ ≤ N.factorial := Nat.factorial_le hn'

lemma norm_p_le_half : ‖(p : ℚ_[p])‖ ≤ 1 / 2 := by
  rw [Padic.norm_p]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  rw [one_div]
  exact inv_anti₀ (by norm_num) h2

lemma term_norm_le (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖(p : ℚ_[p]) ^ (n + 1) * x ^ (n + 1).factorial‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖x‖ ^ (n + 1).factorial := by
  rw [norm_mul, norm_pow, norm_pow]
  gcongr
  exact norm_p_le_half

lemma hasSum_half : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  have h := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  have e1 : (fun i : ℕ => 1 / 2 * (1 / 2 : ℝ) ^ i) = fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) := by
    funext n
    rw [pow_succ, mul_comm]
  have e2 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [e1, e2] at h
  exact h

lemma term_le_half (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖(p : ℚ_[p]) ^ (n + 1) * x ^ (n + 1).factorial‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  refine (term_norm_le x hx n).trans ?_
  have : ‖x‖ ^ (n + 1).factorial ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  calc (1 / 2 : ℝ) ^ (n + 1) * ‖x‖ ^ (n + 1).factorial ≤ (1 / 2 : ℝ) ^ (n + 1) * 1 := by gcongr
    _ = _ := mul_one _

lemma summable_terms (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    Summable (fun n : ℕ => (p : ℚ_[p]) ^ (n + 1) * x ^ (n + 1).factorial) := by
  exact Summable.of_norm_bounded hasSum_half.summable (term_le_half x hx)

lemma norm_lacunary_le (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖OMA.S_mo_311956.lacunary p x‖ ≤ 1 := by
  unfold OMA.S_mo_311956.lacunary
  exact tsum_of_norm_bounded hasSum_half (term_le_half x hx)

lemma norm_trunc_le (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) (N : ℕ) : ‖(truncPoly p N).eval x‖ ≤ 1 := by
  rw [truncPoly_eval]
  calc ‖∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ (n + 1) * x ^ (n + 1).factorial‖
      ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => term_le_half x hx n)
    _ ≤ 1 := sum_le_hasSum (Finset.range N) (fun i _ => by positivity) hasSum_half

lemma tail_bound (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) (N : ℕ) :
    ‖OMA.S_mo_311956.lacunary p x - (truncPoly p N).eval x‖ ≤ ‖x‖ ^ (N + 1).factorial := by
  have hsum := summable_terms x hx
  have hsplit : (∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ (n + 1) * x ^ (n + 1).factorial) +
      ∑' n : ℕ, (p : ℚ_[p]) ^ (n + N + 1) * x ^ (n + N + 1).factorial =
      ∑' n : ℕ, (p : ℚ_[p]) ^ (n + 1) * x ^ (n + 1).factorial := hsum.sum_add_tsum_nat_add N
  unfold OMA.S_mo_311956.lacunary
  rw [truncPoly_eval, ← hsplit, add_sub_cancel_left]
  have hs : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * ‖x‖ ^ (N + 1).factorial)
      (1 * ‖x‖ ^ (N + 1).factorial) := hasSum_half.mul_right _
  rw [one_mul] at hs
  refine tsum_of_norm_bounded hs ?_
  intro n
  refine (term_norm_le x hx (n + N)).trans ?_
  have h1 : (1 / 2 : ℝ) ^ (n + N + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : ‖x‖ ^ (n + N + 1).factorial ≤ ‖x‖ ^ (N + 1).factorial :=
    pow_le_pow_of_le_one (norm_nonneg _) hx (Nat.factorial_le (by omega))
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

lemma pow_sub_pow_norm_le (y y' : ℚ_[p]) (hy : ‖y‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) (j : ℕ) :
    ‖y ^ j - y' ^ j‖ ≤ (j : ℝ) * ‖y - y'‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : y ^ (j + 1) - y' ^ (j + 1) = y * (y ^ j - y' ^ j) + (y - y') * y' ^ j := by ring
    rw [e]
    have h1 : ‖y * (y ^ j - y' ^ j)‖ ≤ (j : ℝ) * ‖y - y'‖ := by
      rw [norm_mul]
      calc ‖y‖ * ‖y ^ j - y' ^ j‖ ≤ 1 * ((j : ℝ) * ‖y - y'‖) := by
            gcongr
        _ = _ := one_mul _
    have h2 : ‖(y - y') * y' ^ j‖ ≤ ‖y - y'‖ := by
      rw [norm_mul, norm_pow]
      calc ‖y - y'‖ * ‖y'‖ ^ j ≤ ‖y - y'‖ * 1 := by
            gcongr
            exact pow_le_one₀ (norm_nonneg _) hy'
        _ = _ := mul_one _
    calc ‖y * (y ^ j - y' ^ j) + (y - y') * y' ^ j‖
        ≤ ‖y * (y ^ j - y' ^ j)‖ + ‖(y - y') * y' ^ j‖ := norm_add_le _ _
      _ ≤ (j : ℝ) * ‖y - y'‖ + ‖y - y'‖ := add_le_add h1 h2
      _ = ((j + 1 : ℕ) : ℝ) * ‖y - y'‖ := by push_cast; ring

lemma lipschitz_snd (P : MvPolynomial (Fin 2) ℚ_[p]) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x y y' : ℚ_[p], ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖y'‖ ≤ 1 →
      ‖MvPolynomial.eval ![x, y] P - MvPolynomial.eval ![x, y'] P‖ ≤ C * ‖y - y'‖ := by
  classical
  refine ⟨∑ s ∈ P.support, ‖P.coeff s‖ * (s 1 : ℝ), ?_, ?_⟩
  · exact Finset.sum_nonneg fun s hs => mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  · intro x y y' hx hy hy'
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro s hs
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    calc
      ‖P.coeff s * (x ^ s 0 * y ^ s 1) -
          P.coeff s * (x ^ s 0 * y' ^ s 1)‖ =
          ‖P.coeff s‖ * ‖x‖ ^ s 0 * ‖y ^ s 1 - y' ^ s 1‖ := by
            rw [show P.coeff s * (x ^ s 0 * y ^ s 1) -
                P.coeff s * (x ^ s 0 * y' ^ s 1) =
                (P.coeff s * x ^ s 0) * (y ^ s 1 - y' ^ s 1) by ring]
            simp only [norm_mul, norm_pow]
      _ ≤ ‖P.coeff s‖ * 1 * ((s 1 : ℝ) * ‖y - y'‖) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg x) hx) (norm_nonneg _)
        · exact pow_sub_pow_norm_le y y' hy hy' (s 1)
        · exact norm_nonneg _
        · positivity
      _ = (‖P.coeff s‖ * (s 1 : ℝ)) * ‖y - y'‖ := by ring

lemma eval_aeval_poly (P : MvPolynomial (Fin 2) ℚ_[p]) (g : Fin 2 → Polynomial ℚ_[p]) (t : ℚ_[p]) :
    (MvPolynomial.aeval g P).eval t = MvPolynomial.eval (fun i => (g i).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

lemma natDegree_aeval_le (P : MvPolynomial (Fin 2) ℚ_[p]) (F : Polynomial ℚ_[p]) (K : ℕ)
    (hK : 1 ≤ K) (hF : F.natDegree ≤ K) :
    (MvPolynomial.aeval ![Polynomial.X, F] P).natDegree ≤ P.totalDegree * K := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.algebraMap_eq]
  have hddeg : d 0 + d 1 ≤ P.totalDegree := by
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using MvPolynomial.le_totalDegree hd
  calc
    (Polynomial.C (P.coeff d) * (Polynomial.X ^ d 0 * F ^ d 1)).natDegree
        ≤ (Polynomial.X ^ d 0 * F ^ d 1).natDegree := Polynomial.natDegree_C_mul_le _ _
    _ ≤ (Polynomial.X ^ d 0 : Polynomial ℚ_[p]).natDegree + (F ^ d 1).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ d 0 + d 1 * F.natDegree :=
      Nat.add_le_add (Polynomial.natDegree_X_pow_le _) Polynomial.natDegree_pow_le
    _ ≤ d 0 + d 1 * K := Nat.add_le_add_left (Nat.mul_le_mul_left _ hF) _
    _ ≤ (d 0 + d 1) * K := by nlinarith
    _ ≤ P.totalDegree * K := Nat.mul_le_mul_right K hddeg

lemma eq_zero_of_fibers (P : MvPolynomial (Fin 2) ℚ_[p]) (A : Set ℚ_[p]) (hA : A.Infinite)
    (h : ∀ x ∈ A, {y : ℚ_[p] | MvPolynomial.eval ![x, y] P = 0}.Infinite) : P = 0 := by
  have e₁ (x y : ℚ_[p]) :
      (MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] P).eval y =
        MvPolynomial.eval ![x, y] P := by
    rw [eval_aeval_poly]
    have hf : (fun i => (![Polynomial.C x, Polynomial.X] i).eval y) = ![x, y] := by
      funext i
      fin_cases i <;> simp
    rw [hf]
  have e₂ (x y : ℚ_[p]) :
      (MvPolynomial.aeval ![Polynomial.X, Polynomial.C y] P).eval x =
        MvPolynomial.eval ![x, y] P := by
    rw [eval_aeval_poly]
    have hf : (fun i => (![Polynomial.X, Polynomial.C y] i).eval x) = ![x, y] := by
      funext i
      fin_cases i <;> simp
    rw [hf]
  have h₁ : ∀ x ∈ A, ∀ y : ℚ_[p], MvPolynomial.eval ![x, y] P = 0 := by
    intro x hx
    have hQ : MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (h x hx).mono
      intro y hy
      change (MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] P).eval y = 0
      rw [e₁]
      exact hy
    intro y
    rw [← e₁, hQ]
    simp
  have h₂ : ∀ x y : ℚ_[p], MvPolynomial.eval ![x, y] P = 0 := by
    intro x y
    have hQ : MvPolynomial.aeval ![Polynomial.X, Polynomial.C y] P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply hA.mono
      intro t ht
      change (MvPolynomial.aeval ![Polynomial.X, Polynomial.C y] P).eval t = 0
      rw [e₂]
      exact h₁ t ht y
    rw [← e₂, hQ]
    simp
  haveI : Infinite ℚ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℚ_[p]) Nat.cast_injective
  apply MvPolynomial.funext
  intro z
  have hz : z = ![z 0, z 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hz, h₂]
  simp

lemma exists_trunc_ne_zero (P : MvPolynomial (Fin 2) ℚ_[p]) (hP : P ≠ 0) (D : ℕ) :
    ∃ N, D ≤ N ∧ MvPolynomial.aeval ![Polynomial.X, truncPoly p N] P ≠ 0 := by
  classical
  by_contra h
  have hz : ∀ N, D ≤ N → MvPolynomial.aeval ![Polynomial.X, truncPoly p N] P = 0 := by
    intro N hN
    by_contra hne
    exact h ⟨N, hN, hne⟩
  apply hP
  apply eq_zero_of_fibers P (Set.range (fun m : ℕ => ((m + 1 : ℕ) : ℚ_[p])))
  · apply Set.infinite_range_of_injective
    intro a b hab
    exact Nat.add_right_cancel (Nat.cast_injective hab)
  · rintro x ⟨m, rfl⟩
    let g : ℕ → ℕ := fun N => ∑ n ∈ Finset.range N, p ^ (n + 1) * (m + 1) ^ (n + 1).factorial
    have hg : StrictMono g := by
      apply strictMono_nat_of_lt_succ
      intro N
      dsimp [g]
      rw [Finset.sum_range_succ]
      have hp0 : 0 < p := hp.out.pos
      have ht : 0 < p ^ (N + 1) * (m + 1) ^ (N + 1).factorial := by positivity
      omega
    have he : ∀ N, (truncPoly p N).eval ((m + 1 : ℕ) : ℚ_[p]) = (g N : ℚ_[p]) := by
      intro N
      simp [truncPoly_eval, g]
    apply Set.infinite_of_injective_forall_mem
      (f := fun N : ℕ => (truncPoly p (N + D)).eval ((m + 1 : ℕ) : ℚ_[p]))
    · intro a b hab
      dsimp only at hab
      rw [he, he] at hab
      exact Nat.add_right_cancel (hg.injective (Nat.cast_injective hab))
    · intro N
      change MvPolynomial.eval ![((m + 1 : ℕ) : ℚ_[p]),
        (truncPoly p (N + D)).eval ((m + 1 : ℕ) : ℚ_[p])] P = 0
      have hh := congrArg (Polynomial.eval ((m + 1 : ℕ) : ℚ_[p])) (hz (N + D) (by omega))
      rw [eval_aeval_poly] at hh
      have hf : (fun i => Polynomial.eval ((m + 1 : ℕ) : ℚ_[p])
          (![Polynomial.X, truncPoly p (N + D)] i)) =
          ![((m + 1 : ℕ) : ℚ_[p]), (truncPoly p (N + D)).eval ((m + 1 : ℕ) : ℚ_[p])] := by
        funext i
        fin_cases i <;> simp
      simpa only [hf, Polynomial.eval_zero] using hh

namespace CodexW39515

lemma bound (G : Polynomial ℚ_[p]) (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖G.eval x‖ ≤ ∑ i ∈ Finset.range (G.natDegree + 1), ‖G.coeff i‖ := by
  rw [Polynomial.eval_eq_sum_range]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)

end CodexW39515

lemma dominance (H : Polynomial ℚ_[p]) (hH : H ≠ 0) (M : ℕ) (hM : H.natDegree < M)
    (E : ℚ_[p] → ℚ_[p]) (C : ℝ) (hE : ∀ x : ℚ_[p], ‖x‖ ≤ 1 → ‖E x‖ ≤ C * ‖x‖ ^ M) :
    ∃ x : ℚ_[p], ‖x‖ ≤ 1 ∧ H.eval x + E x ≠ 0 := by
  let m := H.natTrailingDegree
  have hm : m + 1 ≤ M := by
    have := H.natTrailingDegree_le_natDegree
    dsimp [m]
    omega
  obtain ⟨G, hG⟩ : ∃ G : Polynomial ℚ_[p], H = Polynomial.X ^ m * G :=
    Polynomial.X_pow_dvd_iff.mpr (fun i hi =>
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi)
  let a := G.coeff 0
  have ha : a ≠ 0 := by
    have hc : H.trailingCoeff = a := by
      change H.coeff m = G.coeff 0
      rw [hG]
      simpa using Polynomial.coeff_X_pow_mul G m 0
    rw [← hc]
    exact fun h => hH (Polynomial.trailingCoeff_eq_zero.mp h)
  let B : ℝ := ∑ i ∈ Finset.range (G.divX.natDegree + 1), ‖G.divX.coeff i‖
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i hi => norm_nonneg _)
  let D := B + |C| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hap : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpn : ‖(p : ℚ_[p])‖ < 1 := lt_of_le_of_lt norm_p_le_half (by norm_num)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hap hD) hpn
  let x : ℚ_[p] := (p : ℚ_[p]) ^ k
  have hx0 : x ≠ 0 := pow_ne_zero _ hp0
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hx : ‖x‖ ≤ 1 := by
    dsimp [x]
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hpn.le
  have hsmall : D * ‖x‖ < ‖a‖ := by
    have : ‖x‖ < ‖a‖ / D := by simpa [x, norm_pow] using hk
    simpa [mul_comm] using (lt_div_iff₀ hD).mp this
  refine ⟨x, hx, ?_⟩
  intro hz
  have hs : G.eval x = G.divX.eval x * x + a := by
    have := congrArg (Polynomial.eval x) (Polynomial.divX_mul_X_add G)
    simpa [a] using this.symm
  have hh : H.eval x = x ^ m * (G.divX.eval x * x + a) := by
    rw [hG, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hs]
  have heq : x ^ m * a = -(E x) - x ^ m * (G.divX.eval x * x) := by
    rw [hh] at hz
    linear_combination hz
  have hbound := CodexW39515.bound G.divX x hx
  have hpow : ‖x‖ ^ M ≤ ‖x‖ ^ (m + 1) :=
    pow_le_pow_of_le_one (norm_nonneg _) hx hm
  have hE' : ‖E x‖ ≤ |C| * ‖x‖ ^ (m + 1) := calc
    ‖E x‖ ≤ C * ‖x‖ ^ M := hE x hx
    _ ≤ |C| * ‖x‖ ^ M := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (norm_nonneg _) _)
    _ ≤ |C| * ‖x‖ ^ (m + 1) := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
  have hmain : ‖x‖ ^ m * ‖a‖ ≤ (B + |C|) * ‖x‖ ^ (m + 1) := calc
    ‖x‖ ^ m * ‖a‖ = ‖x ^ m * a‖ := by simp only [norm_mul, norm_pow]
    _ = ‖-(E x) - x ^ m * (G.divX.eval x * x)‖ := congrArg norm heq
    _ ≤ ‖E x‖ + ‖x‖ ^ m * (‖G.divX.eval x‖ * ‖x‖) := by
      simpa [norm_mul, norm_pow] using norm_sub_le (-(E x)) (x ^ m * (G.divX.eval x * x))
    _ ≤ |C| * ‖x‖ ^ (m + 1) + ‖x‖ ^ m * (B * ‖x‖) := by
      gcongr
    _ = (B + |C|) * ‖x‖ ^ (m + 1) := by rw [pow_succ]; ring
  have hstrict : (B + |C|) * ‖x‖ < ‖a‖ := by
    dsimp [D] at hsmall
    nlinarith
  have hfinal := mul_lt_mul_of_pos_left hstrict (pow_pos hxp m)
  rw [pow_succ] at hmain
  nlinarith

lemma part_two (P : MvPolynomial (Fin 2) ℚ_[p]) (hP : P ≠ 0) :
    ∃ x : ℚ_[p], ‖x‖ ≤ 1 ∧ MvPolynomial.eval ![x, OMA.S_mo_311956.lacunary p x] P ≠ 0 := by
  obtain ⟨C, hC0, hC⟩ := lipschitz_snd P
  obtain ⟨N, hDN, hN⟩ := exists_trunc_ne_zero P hP P.totalDegree
  set H := MvPolynomial.aeval ![Polynomial.X, truncPoly p N] P with hHdef
  have hdeg : H.natDegree < (N + 1).factorial := by
    have h1 := natDegree_aeval_le P (truncPoly p N) N.factorial (Nat.factorial_pos N)
      (truncPoly_natDegree_le N)
    calc H.natDegree ≤ P.totalDegree * N.factorial := h1
      _ < (N + 1) * N.factorial := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos N)
      _ = (N + 1).factorial := (Nat.factorial_succ N).symm
  have hHx : ∀ x, H.eval x = MvPolynomial.eval ![x, (truncPoly p N).eval x] P := by
    intro x
    rw [hHdef, eval_aeval_poly]
    have hfun : (fun i => Polynomial.eval x (![Polynomial.X, truncPoly p N] i)) =
        ![x, Polynomial.eval x (truncPoly p N)] := by
      funext i
      fin_cases i <;> simp
    rw [hfun]
  obtain ⟨x, hx, hne⟩ := dominance H hN ((N + 1).factorial) hdeg
    (fun x => MvPolynomial.eval ![x, OMA.S_mo_311956.lacunary p x] P - H.eval x) C (by
      intro x hx
      rw [hHx]
      calc _ ≤ C * ‖OMA.S_mo_311956.lacunary p x - (truncPoly p N).eval x‖ :=
            hC x _ _ hx (norm_lacunary_le x hx) (norm_trunc_le x hx N)
        _ ≤ C * ‖x‖ ^ (N + 1).factorial := by
            gcongr
            exact tail_bound x hx N)
  refine ⟨x, hx, ?_⟩
  simpa using hne

lemma natCast_infinite : (Set.range (fun m : ℕ => (m : ℚ_[p]))).Infinite :=
  Set.infinite_range_of_injective Nat.cast_injective

lemma part_three : ¬ ∃ g : (Fin 2 → ℚ_[p]) → ℚ_[p], OMA.S_mo_311956.SatisfiesRationalEquation p g ∧
    ∀ z : Fin 2 → ℚ_[p], OMA.S_mo_311956.OnUnitBidisc z →
      (g z = 0 ↔ z 1 = OMA.S_mo_311956.lacunary p (z 0)) := by
  rintro ⟨g, ⟨P, Q, hQ, hPQ⟩, hg⟩
  have hP0 : P = 0 := by
    by_contra hP
    obtain ⟨x, hx, hne⟩ := part_two P hP
    apply hne
    have hz : OMA.S_mo_311956.OnUnitBidisc (![x, OMA.S_mo_311956.lacunary p x]) := by
      intro i
      fin_cases i
      · simpa using hx
      · simpa using norm_lacunary_le x hx
    have hgz : g ![x, OMA.S_mo_311956.lacunary p x] = 0 := (hg _ hz).2 (by simp)
    rw [← hPQ _ hz, hgz, mul_zero]
  apply hQ
  apply eq_zero_of_fibers Q (Set.range (fun m : ℕ => (m : ℚ_[p]))) natCast_infinite
  rintro x ⟨m, rfl⟩
  have hinf : ((Set.range (fun n : ℕ => (n : ℚ_[p]))) \
      {OMA.S_mo_311956.lacunary p (m : ℚ_[p])}).Infinite :=
    natCast_infinite.sdiff (Set.finite_singleton _)
  refine hinf.mono ?_
  rintro y ⟨⟨n, rfl⟩, hne⟩
  show MvPolynomial.eval _ Q = 0
  have hz : OMA.S_mo_311956.OnUnitBidisc (![(m : ℚ_[p]), (n : ℚ_[p])]) := by
    intro i
    fin_cases i
    · simpa using Padic.norm_int_le_one (p := p) (m : ℤ)
    · simpa using Padic.norm_int_le_one (p := p) (n : ℤ)
  have hg' : g ![(m : ℚ_[p]), (n : ℚ_[p])] ≠ 0 := by
    intro h0
    exact hne (by simpa using (hg _ hz).1 h0)
  have := hPQ _ hz
  rw [hP0, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right hg'

end OMA.LacAux

theorem OMA.solution : type_of% @OMA.S_mo_311956.main := by
  intro p _
  refine ⟨fun x hx => ⟨OMA.LacAux.summable_terms x hx, OMA.LacAux.norm_lacunary_le x hx⟩,
    fun P hP => OMA.LacAux.part_two P hP, OMA.LacAux.part_three⟩
