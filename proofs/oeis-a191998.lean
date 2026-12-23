import OMAStatements.S_oeis_a191998

open scoped Topology BigOperators
open Filter Finset ArithmeticFunction OMA.S_oeis_a191998

namespace A191998

noncomputable def chi (n : ℕ) : ℝ := ZMod.χ₄ (n : ZMod 4)
noncomputable def u (n : ℕ) : ℝ := chi n * (n : ℝ)⁻¹
noncomputable def x (n : ℕ) : ℝ := chi n / ((n : ℝ)-1)

lemma chi_bound (n : ℕ) : |chi n| ≤ 1 := by
  rw [chi, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

lemma chi_mul (m n : ℕ) : chi (m * n) = chi m * chi n := by
  simp only [chi, Nat.cast_mul, map_mul, Int.cast_mul]

lemma chi_e (k : ℕ) : chi (2*k) = 0 := by
  rw [chi, ZMod.χ₄_nat_eq_if_mod_four, if_pos (by omega), Int.cast_zero]

lemma chi_o (k : ℕ) : chi (2*k+1) = (-1 : ℝ)^k := by
  unfold chi
  rw [ZMod.χ₄_eq_neg_one_pow (by omega), show (2*k+1)/2 = k by omega]
  push_cast
  rfl

lemma alt_sum (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ range N, chi n * f n) = ∑ k ∈ range (N/2), (-1 : ℝ)^k * f (2*k+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one N with h | h
    · have he : N = 2*(N/2) := by omega
      rw [show (N+1)/2 = N/2 by omega]
      have hχ : chi N = 0 := by rw [he]; exact chi_e _
      simp [hχ]
    · have hχ : chi N = (-1 : ℝ)^(N/2) := by
        conv_lhs => rw [show N = 2*(N/2)+1 by omega]
        exact chi_o _
      rw [hχ, show (N+1)/2 = N/2+1 by omega, sum_range_succ, show 2*(N/2)+1 = N by omega]

lemma alt_error {f : ℕ → ℝ} {l : ℝ} (h : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ)^i * f i) atTop (𝓝 l))
    (ha : Antitone f) (n : ℕ) : |(∑ i ∈ range n, (-1 : ℝ)^i * f i) - l| ≤ f n := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
  · have hl := ha.alternating_series_le_tendsto h k
    have hu := ha.tendsto_le_alternating_series h k
    rw [sum_range_succ, pow_mul, show (-1 : ℝ)^2 = 1 by norm_num, one_pow, one_mul] at hu
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith
  · have hl := ha.alternating_series_le_tendsto h (k+1)
    have hu := ha.tendsto_le_alternating_series h k
    rw [show 2*(k+1) = 2*k+1+1 by omega, sum_range_succ, pow_succ, pow_mul,
      show (-1 : ℝ)^2 = 1 by norm_num, one_pow, one_mul, neg_mul, one_mul] at hl
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith

lemma range_succ_eq (N : ℕ) : range (N+1) = insert 0 (Icc 1 N) := by
  ext n
  simp only [mem_range, mem_insert, mem_Icc]
  omega

lemma sum_range_eq (f : ℕ → ℝ) (h : f 0 = 0) (N : ℕ) :
    (∑ i ∈ range (N+1), f i) = ∑ i ∈ Icc 1 N, f i := by
  rw [range_succ_eq, sum_insert (by simp), h, zero_add]

lemma harmonic_error (N : ℕ) :
    |(∑ n ∈ Icc 1 N, u n) - Real.pi / 4| ≤ ((N : ℝ)+1)⁻¹ := by
  have h0 : u 0 = 0 := by simp [u]
  rw [← sum_range_eq u h0]
  simp only [u, alt_sum]
  let f : ℕ → ℝ := fun k => ((2*k+1 : ℕ) : ℝ)⁻¹
  have ha : Antitone f := by
    intro a b hab
    dsimp [f]
    exact inv_anti₀ (by positivity) (by exact_mod_cast (show 2*a+1 ≤ 2*b+1 by omega))
  have hh : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ)^i * f i) atTop (𝓝 (Real.pi/4)) := by
    simpa only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, div_eq_mul_inv] using Real.tendsto_sum_pi_div_four
  refine (alt_error hh ha ((N+1)/2)).trans ?_
  exact inv_anti₀ (by positivity) (by exact_mod_cast (show N+1 ≤ 2*((N+1)/2)+1 by omega))

lemma log_bounded : ∃ M : ℝ, ∀ N : ℕ, |∑ n ∈ Icc 1 N, u n * Real.log n| ≤ M := by
  have h0 : (fun n : ℕ => u n * Real.log n) 0 = 0 := by simp [u]
  simp_rw [← sum_range_eq (fun n : ℕ => u n * Real.log n) h0]
  have he (n : ℕ) : u n * Real.log n = chi n * (Real.log n / n) := by unfold u; rw [div_eq_mul_inv]; ring
  simp_rw [he, alt_sum]
  let f : ℕ → ℝ := fun k => Real.log (2*(k+1)+1 : ℝ) / (2*(k+1)+1 : ℝ)
  have ha : Antitone f := by
    intro a b hab
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    apply Real.log_div_self_antitoneOn
    · change Real.exp 1 ≤ 2*((a : ℝ)+1)+1
      linarith [Nat.cast_nonneg (α := ℝ) a]
    · change Real.exp 1 ≤ 2*((b : ℝ)+1)+1
      linarith [Nat.cast_nonneg (α := ℝ) b]
    · change 2*((a : ℝ)+1)+1 ≤ 2*((b : ℝ)+1)+1
      linarith
  have ht : Tendsto f atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have harg : Tendsto (fun k : ℕ => (2*(k+1)+1 : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
      change (k : ℝ) ≤ 2*((k : ℝ)+1)+1
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hh.comp harg
  obtain ⟨l, hl⟩ := ha.tendsto_alternating_series_of_tendsto_zero ht
  refine ⟨|l| + f 0, fun N => ?_⟩
  let g : ℕ → ℝ := fun k => (-1 : ℝ)^k * (Real.log ((2*k+1:ℕ):ℝ) / ((2*k+1:ℕ):ℝ))
  change |∑ k ∈ range ((N+1)/2), g k| ≤ _
  have hg : g 0 = 0 := by simp [g]
  cases (N+1)/2 with
  | zero =>
    simp only [range_zero, sum_empty, abs_zero]
    exact add_nonneg (abs_nonneg _) (by dsimp [f]; positivity)
  | succ K =>
    rw [sum_range_succ', hg, add_zero]
    have he' : (∑ k ∈ range K, g (k+1)) = -(∑ k ∈ range K, (-1 : ℝ)^k * f k) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro k hk
      simp [g, f, pow_succ, Nat.cast_add, Nat.cast_mul]
    rw [he', abs_neg]
    have h := (alt_error hl ha K).trans (ha (Nat.zero_le K))
    have h' := abs_add_le ((∑ k ∈ range K, (-1 : ℝ)^k * f k) - l) l
    rw [sub_add_cancel] at h'
    linarith

lemma reindex (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, ∑ ab ∈ n.divisorsAntidiagonal, f ab.1 ab.2) =
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N / a), f a b := by
  classical
  rw [sum_sigma' (Icc 1 N) Nat.divisorsAntidiagonal (fun _ ab => f ab.1 ab.2),
    sum_sigma' (Icc 1 N) (fun a => Icc 1 (N/a)) f]
  apply sum_bij (fun x _ => (⟨x.2.1, x.2.2⟩ : Sigma fun _ : ℕ => ℕ))
  · intro ⟨n, a, b⟩ hx
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    obtain ⟨⟨hn, hnN⟩, hab, _⟩ := hx
    have ha : 0 < a := by by_contra! hh; simp [show a = 0 by omega] at hab; omega
    have hb : 0 < b := by by_contra! hh; simp [show b = 0 by omega] at hab; omega
    refine ⟨⟨ha, ?_⟩, hb, (Nat.le_div_iff_mul_le ha).2 ?_⟩
    · nlinarith
    · simpa [mul_comm, hab] using hnN
  · intro ⟨n,a,b⟩ hx ⟨m,c,d⟩ hy h
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hx hy
    have h₁ := congrArg Sigma.fst h
    have h₂ := congrArg (fun x : Sigma fun _ : ℕ => ℕ => x.2) h
    dsimp at h₁ h₂
    subst c
    subst d
    have : n = m := hx.2.1.symm.trans hy.2.1
    subst m
    rfl
  · intro ⟨a,b⟩ hx
    simp only [mem_sigma, mem_Icc] at hx
    obtain ⟨⟨ha, _⟩, hb, hbN⟩ := hx
    refine ⟨⟨a*b, a,b⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal]
    have hp : 0 < a*b := Nat.mul_pos ha hb
    exact ⟨⟨hp, by simpa [mul_comm] using (Nat.le_div_iff_mul_le ha).1 hbN⟩, trivial, hp.ne'⟩
  · intros
    rfl

lemma conv_identity (N : ℕ) :
    (∑ n ∈ Icc 1 N, u n * Real.log n) =
    ∑ a ∈ Icc 1 N, (u a * vonMangoldt a) * (∑ b ∈ Icc 1 (N/a), u b) := by
  simp_rw [mul_sum]
  rw [← reindex]
  apply sum_congr rfl
  intro n hn
  rw [← vonMangoldt_sum, mul_sum, Nat.sum_divisorsAntidiagonal (fun a b => u a * vonMangoldt a * u b)]
  apply sum_congr rfl
  intro a ha
  have h := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
  have hu (a b : ℕ) : u (a*b) = u a * u b := by
    simp only [u, chi_mul, Nat.cast_mul, mul_inv_rev]
    ring
  calc
    _ = u (a*(n/a)) * vonMangoldt a := by rw [h]
    _ = _ := by rw [hu]; ring

lemma convolution_bound : ∃ M : ℝ, ∀ N : ℕ, |∑ n ∈ range N, u n * vonMangoldt n| ≤ M := by
  obtain ⟨M, hM⟩ := log_bounded
  let c : ℝ := Real.pi / 4
  let K : ℝ := Real.log 4 + 4
  have hc : 0 < c := by dsimp [c]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let H (N : ℕ) := ∑ n ∈ Icc 1 N, u n
  let v (a : ℕ) := u a * vonMangoldt a
  have herr (N : ℕ) (hN : 0 < N) : |∑ a ∈ Icc 1 N, v a * (H (N/a) - c)| ≤ K := by
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    have hpoint (a : ℕ) (ha : a ∈ Icc 1 N) : |v a * (H (N/a) - c)| ≤ vonMangoldt a / (N : ℝ) := by
      have ha0 : 0 < a := (mem_Icc.mp ha).1
      have har : (0 : ℝ) < a := by exact_mod_cast ha0
      have hd : (N : ℝ) < (a : ℝ) * ((↑(N/a) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ N ha0
      have hrec : ((↑(N/a) : ℝ) + 1)⁻¹ ≤ (a : ℝ) / N := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hn, one_mul]
        exact hd.le
      have hb : |H (N/a) - c| ≤ (a : ℝ)/N := (harmonic_error (N/a)).trans hrec
      have hv : |v a| ≤ (a : ℝ)⁻¹ * vonMangoldt a := by
        simp only [v, u, abs_mul, abs_of_nonneg (inv_nonneg.mpr har.le), abs_of_nonneg (@vonMangoldt_nonneg a)]
        exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right (chi_bound a) (inv_nonneg.mpr har.le)) vonMangoldt_nonneg
      rw [abs_mul]
      refine (mul_le_mul hv hb (abs_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    have hs : (∑ a ∈ Icc 1 N, vonMangoldt a) ≤ K * N := by
      have he : Icc 0 N = insert 0 (Icc 1 N) := by
        ext i
        simp only [mem_Icc, mem_insert]
        omega
      have ht := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) hn.le
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, he, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add] at ht
      exact ht
    calc
      _ ≤ ∑ a ∈ Icc 1 N, |v a * (H (N/a) - c)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Icc 1 N, vonMangoldt a / (N : ℝ) := sum_le_sum hpoint
      _ ≤ K := by rw [← sum_div, div_le_iff₀ hn]; exact hs
  have hbound (N : ℕ) : |∑ n ∈ Icc 1 N, v n| ≤ (M+K)/c := by
    by_cases hN : N = 0
    · subst N
      simp only [show Icc (1 : ℕ) 0 = ∅ by decide, sum_empty, abs_zero]
      exact div_nonneg (add_nonneg ((abs_nonneg _).trans (hM 0)) hK) hc.le
    rw [le_div_iff₀ hc, ← abs_of_pos hc, ← abs_mul, sum_mul]
    have he : (∑ n ∈ Icc 1 N, v n * c) = (∑ n ∈ Icc 1 N, u n * Real.log n) - ∑ n ∈ Icc 1 N, v n * (H (N/n) - c) := by
      rw [conv_identity, ← sum_sub_distrib]
      apply sum_congr rfl
      intro n hn
      change _ = v n * H (N/n) - _
      ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add (hM N) (herr N (Nat.pos_of_ne_zero hN)))
  refine ⟨(M+K)/c, fun N => ?_⟩
  cases N with
  | zero => simp only [range_zero, sum_empty, abs_zero]; exact (abs_nonneg _).trans (hbound 0)
  | succ N =>
    exact (congrArg abs (sum_range_eq v (by simp [v]) N)).le.trans (hbound N)

lemma nonprime_sum : Summable (fun n : ℕ => (if n.Prime then 0 else vonMangoldt n) / (n : ℝ)) := by
  convert vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1) using 1
  ext n
  have h : (n : ZMod 1) = 0 := Subsingleton.elim _ _
  by_cases hp : n.Prime <;> simp [hp, vonMangoldt.residueClass, h]

lemma primes_filter (N : ℕ) : Nat.primesLE N = (range (N+1)).filter Nat.Prime := by
  ext i
  simp [Nat.mem_primesLE]

lemma prime_convergence :
    ∃ L : ℝ, Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesLE N, u p) atTop (𝓝 L) := by
  classical
  obtain ⟨M,hM⟩ := convolution_bound
  let b : ℕ → ℝ := fun n => (if n.Prime then 0 else vonMangoldt n) / (n : ℝ)
  let z : ℕ → ℝ := fun n => if n.Prime then u n * Real.log n else 0
  have hzb (N : ℕ) : ‖∑ n ∈ range N, z n‖ ≤ M + ∑' n, b n := by
    have hb (n : ℕ) : 0 ≤ b n := by
      change 0 ≤ (if n.Prime then 0 else vonMangoldt n) / (n : ℝ)
      split_ifs <;> positivity
    have he (n : ℕ) : |z n - u n * vonMangoldt n| ≤ b n := by
      by_cases hp : n.Prime
      · simp [z, b, hp, vonMangoldt_apply_prime hp]
      · rw [show z n = 0 by simp [z, hp], zero_sub, abs_neg, u]
        simp only [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)), abs_of_nonneg (@vonMangoldt_nonneg n)]
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (chi_bound n) (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))) (@vonMangoldt_nonneg n)
        simpa [b, hp, div_eq_mul_inv, mul_comm] using h
    rw [Real.norm_eq_abs]
    calc
      |∑ n ∈ range N, z n| ≤ |∑ n ∈ range N, u n * vonMangoldt n| + |∑ n ∈ range N, (z n - u n * vonMangoldt n)| := by
        rw [sum_sub_distrib]
        simpa using abs_add_le (∑ n ∈ range N, u n * vonMangoldt n) ((∑ n ∈ range N, z n) - (∑ n ∈ range N, u n * vonMangoldt n))
      _ ≤ M + ∑' n, b n := add_le_add (hM N) ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => he n).trans (nonprime_sum.sum_le_tsum _ fun n _ => hb n)))
  let f : ℕ → ℝ := fun n => (Real.log (max n 2 : ℕ))⁻¹
  have ha : Antitone f := by
    intro a b hab
    exact inv_anti₀ (Real.log_pos (by exact_mod_cast (show 1 < max a 2 by omega)))
      (Real.log_le_log (by positivity) (by exact_mod_cast max_le_max hab (le_refl 2)))
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp _)
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    exact_mod_cast le_max_left n 2
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (ha.cauchySeq_series_mul_of_tendsto_zero_of_bounded hf hzb)
  refine ⟨L, ?_⟩
  have hh := hL.comp (tendsto_add_atTop_nat 1)
  refine hh.congr fun N => ?_
  change (∑ i ∈ range (N+1), f i • z i) = _
  rw [primes_filter, sum_filter]
  apply sum_congr rfl
  intro i hi
  by_cases hp : i.Prime
  · simp only [z, f, hp, if_true, smul_eq_mul, max_eq_left hp.two_le]
    have hn : Real.log (i : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    field_simp
  · simp [z, hp]

lemma log_factor (p : ℕ) (hp : p.Prime) : 0 < 1-x p ∧ |Real.log (1-x p) + u p| ≤ 10 / (p : ℝ)^2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  by_cases h2 : p = 2
  · subst p
    have hχ : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide
    norm_num [u, x, chi, hχ]
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from by have := hp.two_le; omega)
  have hd : 0 < (p : ℝ)-1 := by linarith
  have h1 : |x p| ≤ 1/2 := by
    rw [x, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    linarith [chi_bound p]
  have h2' : |x p| ≤ 2/(p : ℝ) := by
    calc
      _ ≤ 1/((p : ℝ)-1) := by rw [x, abs_div, abs_of_pos hd]; gcongr; exact chi_bound p
      _ ≤ _ := by rw [div_le_div_iff₀ hd hp0]; linarith
  have hpos : 0 < 1-x p := by linarith [le_abs_self (x p)]
  refine ⟨hpos, ?_⟩
  have ht := Real.abs_log_sub_add_sum_range_le (x := x p) (by linarith) 1
  norm_num [sum_range_succ] at ht
  have hsq : |x p| ^ 2 ≤ (2/(p : ℝ)) ^ 2 := by gcongr
  have hmajor : |x p|^2 / (1-|x p|) ≤ 8 / (p : ℝ)^2 := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have hb : (2 / (p : ℝ)) ^ 2 * (p : ℝ)^2 = 4 := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (p : ℝ))]
  have hdiff : |u p - x p| ≤ 2 / (p : ℝ)^2 := by
    have he : u p - x p = -(chi p) / ((p : ℝ)*((p : ℝ)-1)) := by
      unfold u x
      field_simp
      <;> ring
    rw [he, abs_div, abs_neg, abs_of_pos (mul_pos hp0 hd)]
    rw [div_le_div_iff₀ (mul_pos hp0 hd) (by positivity)]
    have hb := mul_le_mul_of_nonneg_right (chi_bound p) (sq_nonneg (p : ℝ))
    nlinarith [mul_nonneg hp0.le (show 0 ≤ (p : ℝ) - 2 by linarith)]
  have hs := abs_add_le (x p + Real.log (1-x p)) (u p - x p)
  rw [show x p + Real.log (1-x p) + (u p - x p) = Real.log (1-x p) + u p by ring] at hs
  rw [sq_abs] at hmajor
  calc
    _ ≤ _ := hs.trans (add_le_add (ht.trans hmajor) hdiff)
    _ = _ := by rw [← add_div]; norm_num

abbrev only_square : Unique {x : ZMod 2 // x ^ 2 = -1} := by
  refine ⟨⟨⟨1, by decide⟩⟩, ?_⟩
  rintro ⟨x, hx⟩
  apply Subtype.ext
  change x = (1 : ZMod 2)
  decide +revert

lemma root_formula (p : ℕ) (hp : p.Prime) : (rootCount p : ℤ) = 1 + ZMod.χ₄ (p : ZMod 4) := by
  let : Fact p.Prime := ⟨hp⟩
  have he : rootCount p = Nat.card {x : ZMod p // x ^ 2 = -1} := by
    unfold rootCount
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [eq_neg_iff_add_eq_zero])
  rw [he]
  by_cases h : p = 2
  · subst p
    have hχ : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide
    rw [hχ, add_zero]
    let := only_square
    rw [Nat.card_unique]
    rfl
  · have hs := legendreSym.card_sqrts p h (-1)
    have hcard : Nat.card {x : ZMod p // x ^ 2 = -1} = {x : ZMod p | x ^ 2 = (↑(-1 : ℤ) : ZMod p)}.toFinset.card := by
      rw [Set.toFinset_card]
      have heq : ({x : ZMod p // x ^ 2 = -1} : Type) = ↑{x : ZMod p | x ^ 2 = (↑(-1 : ℤ) : ZMod p)} := by
        simp only [Int.cast_neg, Int.cast_one]
        rfl
      rw [heq, Nat.card_eq_fintype_card]
    rw [hcard, hs, legendreSym.at_neg_one, add_comm]
    exact h

lemma factor_eq {p : ℕ} (hp : p.Prime) :
    (1 - (rootCount p : ℝ) / p) / (1 - 1 / (p : ℝ)) = 1 - x p := by
  have hc := congrArg (fun x : ℤ => (x : ℝ)) (root_formula p hp)
  push_cast at hc
  change (rootCount p : ℝ) = 1 + chi p at hc
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hn : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  rw [hc, x, show 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p by field_simp]
  field_simp
  ring

lemma product_limit : ∃ C : ℝ, Tendsto hardyLittlewoodPartialProduct atTop (𝓝 C) := by
  classical
  obtain ⟨L,hL⟩ := prime_convergence
  let e (p : ℕ) := if p.Prime then Real.log (1-x p) + u p else 0
  have hsum : Summable e := by
    have hs : Summable (fun p : ℕ => 10 / (p : ℝ)^2) := by
      simp only [div_eq_mul_inv]
      apply Summable.mul_left
      exact (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ)))
    apply Summable.of_norm_bounded hs
    intro p
    by_cases hp : p.Prime
    · simpa [e, hp, Real.norm_eq_abs] using (log_factor p hp).2
    · simp only [e, hp, if_false, norm_zero]
      positivity
  have ht := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlogs : Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesLE N, Real.log (1-x p)) atTop (𝓝 ((∑' p, e p) - L)) := by
    refine (ht.sub hL).congr fun N => ?_
    change (∑ p ∈ range (N+1), e p) - (∑ p ∈ Nat.primesLE N, u p) = _
    have hf : (∑ p ∈ range (N+1), e p) = ∑ p ∈ Nat.primesLE N, (Real.log (1-x p) + u p) := by
      rw [primes_filter, sum_filter]
    rw [hf, sum_add_distrib, add_sub_cancel_right]
  have hexp := (Real.continuous_exp.continuousAt (x := (∑' p, e p) - L)).tendsto.comp hlogs
  refine ⟨Real.exp ((∑' p, e p) - L), hexp.congr fun N => ?_⟩
  change Real.exp (∑ p ∈ Nat.primesLE N, Real.log (1-x p)) = _
  unfold hardyLittlewoodPartialProduct
  have hpos (p : ℕ) (hp : p ∈ Nat.primesLE N) : 0 < 1-x p := (log_factor p (Nat.mem_primesLE.mp hp).2).1
  have hlprod : Real.log (∏ p ∈ Nat.primesLE N, (1-x p)) = ∑ p ∈ Nat.primesLE N, Real.log (1-x p) :=
    Real.log_prod (fun p hp => (hpos p hp).ne')
  rw [← hlprod, Real.exp_log (prod_pos hpos)]
  exact prod_congr rfl fun p hp => (factor_eq (Nat.mem_primesLE.mp hp).2).symm

lemma finish {C : ℝ} (hC : Tendsto hardyLittlewoodPartialProduct atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (r n : ℝ)) atTop (𝓝 C) := by
  have he (n : ℕ) : (r n : ℝ) = hardyLittlewoodPartialProduct (Nat.nth Nat.Prime n) := by
    simp only [r, hardyLittlewoodPartialProduct, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    apply Finset.prod_congr rfl
    intro p hp
    exact (factor_eq (Nat.mem_primesLE.mp hp).2).symm
  simp_rw [he]
  exact hC.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

end A191998

theorem OMA.solution : type_of% @OMA.S_oeis_a191998.main := by
  obtain ⟨C, hC⟩ := A191998.product_limit
  exact ⟨C, hC, A191998.finish hC⟩