import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

open Filter Real Finset

/-- The weight `log n * n ^ (-t)`. -/
noncomputable def F (t : ℝ) (n : ℕ) : ℝ := Real.log (n : ℝ) * (n : ℝ) ^ (-t)

lemma ne_one_of_prim {d : ℕ} [NeZero d] (hd : 2 < d) {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 : χ.conductor = 1 := by
    rw [h]
    exact DirichletCharacter.conductor_one
  rw [DirichletCharacter.isPrimitive_def] at hχ
  omega

/-- Partial sums of a nontrivial Dirichlet character are bounded by the modulus. -/
lemma norm_sum_range_le {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) (n : ℕ) :
    ‖∑ i ∈ range n, ψ (i : ZMod N)‖ ≤ N := by
  have hper : ∀ k, ∑ i ∈ range (k * N), ψ (i : ZMod N) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
      have : ∑ x ∈ range N, ψ ((k * N + x : ℕ) : ZMod N) = ∑ x ∈ range N, ψ (x : ZMod N) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        push_cast
        simp
      rw [this]
      have h0 : ∑ a : ZMod N, ψ a = 0 := MulChar.sum_eq_zero_of_ne_one hψ
      rw [← h0]
      exact (Finset.sum_bij (fun (x : ℕ) _ => (x : ZMod N))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb hab => by
          simp only [Finset.mem_range] at ha hb
          exact (ZMod.natCast_eq_natCast_iff' a b N).1 hab |> fun h => by
            rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h)
        (fun b _ => ⟨b.val, by simpa using ZMod.val_lt b, by simp⟩)
        (fun _ _ => rfl))
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < N ∧ n = k * N + r :=
    ⟨n / N, n % N, Nat.mod_lt _ hNpos, by rw [mul_comm]; exact (Nat.div_add_mod n N).symm⟩
  rw [Finset.sum_range_add, hper, zero_add]
  calc ‖∑ x ∈ range r, ψ ((k * N + x : ℕ) : ZMod N)‖
      ≤ ∑ x ∈ range r, ‖ψ ((k * N + x : ℕ) : ZMod N)‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ range r, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        exact DirichletCharacter.norm_le_one ψ _
    _ = r := by simp
    _ ≤ N := by exact_mod_cast hr.le

/-- Abel summation identity. -/
lemma abel_id (a : ℕ → ℝ) (b : ℕ → ℂ) (K : ℕ) :
    ∑ i ∈ range K, b i * (a i : ℂ) = (a K : ℂ) * (∑ j ∈ range K, b j) +
      ∑ i ∈ range K, ((a i - a (i + 1) : ℝ) : ℂ) * (∑ j ∈ range (i + 1), b j) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun i => ((a i - a (i + 1) : ℝ) : ℂ) * (∑ j ∈ range (i + 1), b j)),
      Finset.sum_range_succ b K]
    push_cast
    ring

/-- Abel bound for an antitone nonnegative weight. -/
lemma abel_bound (a : ℕ → ℝ) (b : ℕ → ℂ) (C : ℝ) (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i)
    (hb : ∀ k, ‖∑ i ∈ range k, b i‖ ≤ C) (K : ℕ) :
    ‖∑ i ∈ range K, b i * (a i : ℂ)‖ ≤ C * a 0 := by
  rw [abel_id]
  have hd : ∀ i, 0 ≤ a i - a (i + 1) := fun i => sub_nonneg.2 (ha (Nat.le_succ i))
  calc _ ≤ ‖(a K : ℂ) * (∑ j ∈ range K, b j)‖ +
        ‖∑ i ∈ range K, ((a i - a (i + 1) : ℝ) : ℂ) * (∑ j ∈ range (i + 1), b j)‖ :=
          norm_add_le _ _
    _ ≤ a K * C + ∑ i ∈ range K, (a i - a (i + 1)) * C := by
        refine add_le_add ?_ ?_
        · rw [norm_mul, Complex.norm_of_nonneg (ha0 K)]
          exact mul_le_mul_of_nonneg_left (hb K) (ha0 K)
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_mul, Complex.norm_of_nonneg (hd i)]
          exact mul_le_mul_of_nonneg_left (hb _) (hd i)
    _ = C * a 0 := by rw [← Finset.sum_mul, Finset.sum_range_sub' a K]; ring

lemma head_bound {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (f : ℕ → ℝ)
    (hf0 : ∀ n, 0 ≤ f n) (N : ℕ) :
    ‖∑ n ∈ range N, χ (n : ZMod d) * (f n : ℂ)‖ ≤ ∑ n ∈ range N, f n := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_of_nonneg (hf0 n)]
  exact mul_le_of_le_one_left (hf0 n) (DirichletCharacter.norm_le_one χ _)

lemma split_bound {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) (f : ℕ → ℝ)
    (hf0 : ∀ n, 0 ≤ f n) (M : ℕ) (hanti : ∀ m n, M ≤ m → m ≤ n → f n ≤ f m) (N : ℕ) :
    ‖∑ n ∈ range N, χ (n : ZMod d) * (f n : ℂ)‖ ≤ ∑ n ∈ range M, f n + 2 * d * f M := by
  have htail : 0 ≤ 2 * (d : ℝ) * f M := mul_nonneg (by positivity) (hf0 M)
  rcases le_or_gt N M with h | h
  · calc _ ≤ ∑ n ∈ range N, f n := head_bound χ f hf0 N
      _ ≤ ∑ n ∈ range M, f n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun n _ _ => hf0 n)
      _ ≤ _ := le_add_of_nonneg_right htail
  · obtain ⟨K, rfl⟩ : ∃ K, N = M + K := ⟨N - M, by omega⟩
    rw [Finset.sum_range_add]
    refine (norm_add_le _ _).trans (add_le_add (head_bound χ f hf0 M) ?_)
    have hb : ∀ k, ‖∑ i ∈ range k, χ ((M + i : ℕ) : ZMod d)‖ ≤ 2 * d := by
      intro k
      have e := Finset.sum_range_add (fun n : ℕ => χ (n : ZMod d)) M k
      have e2 : ∑ i ∈ range k, χ ((M + i : ℕ) : ZMod d) =
          ∑ n ∈ range (M + k), χ (n : ZMod d) - ∑ n ∈ range M, χ (n : ZMod d) := by
        rw [e]; ring
      rw [e2]
      calc _ ≤ ‖∑ n ∈ range (M + k), χ (n : ZMod d)‖ + ‖∑ n ∈ range M, χ (n : ZMod d)‖ :=
            norm_sub_le _ _
        _ ≤ d + d := add_le_add (norm_sum_range_le χ hχ _) (norm_sum_range_le χ hχ _)
        _ = 2 * d := by ring
    exact abel_bound (fun i => f (M + i)) (fun i => χ ((M + i : ℕ) : ZMod d)) (2 * d)
      (fun i j hij => hanti _ _ (by omega) (by omega)) (fun i => hf0 _) hb K

lemma rpow_neg_le {x D t : ℝ} (hx : 1 ≤ x) (hxD : x ≤ D) (ht1 : 1 - 1 / Real.log D ≤ t)
    (ht2 : t ≤ 1) (hL : 0 < Real.log D) : x ^ (-t) ≤ exp 1 / x := by
  have hx0 : 0 < x := by linarith
  have hD1 : 1 ≤ D := hx.trans hxD
  have hD0 : 0 < D := by linarith
  have e1 : x ^ (-t) = x ^ (1 - t) * x ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  rw [e1, Real.rpow_neg_one, ← div_eq_mul_inv]
  gcongr ?_ / _
  calc x ^ (1 - t) ≤ D ^ (1 - t) := Real.rpow_le_rpow hx0.le hxD (by linarith)
    _ ≤ D ^ (1 / Real.log D) := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
    _ = exp 1 := by rw [Real.rpow_def_of_pos hD0, mul_one_div_cancel hL.ne']

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

open Real Finset OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  set t0 : ℝ := 1 - 1 / Real.log 3 with ht0def
  set M0 : ℕ := ⌈exp t0⁻¹⌉₊ with hM0def
  have hM0nn : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) < 14 + (M0 : ℝ) * M0 + 14 * M0 := by positivity
  refine ⟨14 + (M0 : ℝ) * M0 + 14 * M0, hA0, ?_⟩
  intro d _ hd χ hχ _ t ht1 ht2 N
  have hχ1 : χ ≠ 1 := ne_one_of_prim hd hχ
  show ‖∑ n ∈ range N, χ (n : ZMod d) * ((F t n : ℝ) : ℂ)‖ ≤ _
  have he3 : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hL3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (exp_pos 1) he3
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
  have hdpos : (0 : ℝ) < d := by linarith
  have hLd : Real.log 3 ≤ Real.log d := Real.log_le_log (by norm_num) hd3
  set L : ℝ := Real.log d with hLdef
  have hL1 : 1 < L := lt_of_lt_of_le hL3 hLd
  have hLpos : 0 < L := by linarith
  have hinvL : 1 / L < 1 := by rw [div_lt_one hLpos]; exact hL1
  have htpos : 0 < t := by linarith
  have hf0 : ∀ n, 0 ≤ F t n := fun n =>
    mul_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hanti_gen : ∀ M : ℕ, exp t⁻¹ ≤ M → ∀ m n, M ≤ m → m ≤ n → F t n ≤ F t m := by
    intro M hM m n hm hmn
    have key := Real.log_div_self_rpow_antitoneOn htpos
    have hmR : exp t⁻¹ ≤ (m : ℝ) := hM.trans (by exact_mod_cast hm)
    have hnR : exp t⁻¹ ≤ (n : ℝ) := hmR.trans (by exact_mod_cast hmn)
    have h := key hmR hnR (by exact_mod_cast hmn)
    simp only at h
    unfold F
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv,
      ← div_eq_mul_inv]
    exact h
  have hfle : ∀ n : ℕ, F t n ≤ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      calc F t n = Real.log n * (n : ℝ) ^ (-t) := rfl
        _ ≤ Real.log n * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)) (Real.log_natCast_nonneg n)
        _ ≤ n := by rw [mul_one]; exact Real.log_le_self (Nat.cast_nonneg n)
  rcases le_or_gt 8 d with h8 | h8
  · -- large modulus: cut at M = d
    have hd8 : (8 : ℝ) ≤ d := by exact_mod_cast h8
    have hexp2 : exp 2 ≤ 8 := by
      have : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith [Real.exp_one_lt_d9, exp_pos 1]
    have hL2 : 2 ≤ L := by
      rw [← Real.log_exp 2]; exact Real.log_le_log (exp_pos 2) (hexp2.trans hd8)
    have hinvL2 : 1 / L ≤ t := by
      have : 1 / L ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL2
      linarith
    have hMd : exp t⁻¹ ≤ (d : ℕ) := by
      have hti : t⁻¹ ≤ L := by
        have := inv_anti₀ (by positivity : (0 : ℝ) < 1 / L) hinvL2
        rwa [one_div, inv_inv] at this
      calc exp t⁻¹ ≤ exp L := Real.exp_le_exp.mpr hti
        _ = d := Real.exp_log hdpos
    have hbound := split_bound χ hχ1 (F t) hf0 d (hanti_gen d hMd) N
    have hfn1 : ∀ n : ℕ, 1 ≤ n → n ≤ d → F t n ≤ L * (exp 1 / n) := by
      intro n hn hnd
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hndR : (n : ℝ) ≤ d := by exact_mod_cast hnd
      have hlog : Real.log n ≤ L := Real.log_le_log (by linarith) hndR
      have hp := rpow_neg_le hn1 hndR ht1 ht2 hLpos
      calc F t n = Real.log n * (n : ℝ) ^ (-t) := rfl
        _ ≤ L * (exp 1 / n) := mul_le_mul hlog hp (by positivity) hLpos.le
    have hfn : ∀ n ∈ range d, F t n ≤ 2 * exp 1 * L * (1 / ((n : ℝ) + 1)) := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hc : 0 ≤ 2 * exp 1 * L * (1 / ((n : ℝ) + 1)) :=
        mul_nonneg (mul_nonneg (by positivity) hLpos.le) (by positivity)
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · have : F t 0 = 0 := by simp [F]
        rw [this]; exact hc
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
        have h2 : 1 / (n : ℝ) ≤ 2 / ((n : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        calc F t n ≤ L * (exp 1 / n) := hfn1 n hnpos hn.le
          _ = exp 1 * L * (1 / n) := by ring
          _ ≤ exp 1 * L * (2 / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg (exp_pos 1).le hLpos.le)
          _ = 2 * exp 1 * L * (1 / ((n : ℝ) + 1)) := by ring
    have hH : ∑ n ∈ range d, (1 / ((n : ℝ) + 1)) = (harmonic d : ℝ) := by
      simp [harmonic]
    have hsum : ∑ n ∈ range d, F t n ≤ 2 * exp 1 * L * (1 + L) := by
      calc ∑ n ∈ range d, F t n ≤ ∑ n ∈ range d, 2 * exp 1 * L * (1 / ((n : ℝ) + 1)) :=
            Finset.sum_le_sum hfn
        _ = 2 * exp 1 * L * (harmonic d : ℝ) := by rw [← Finset.mul_sum, hH]
        _ ≤ 2 * exp 1 * L * (1 + L) :=
            mul_le_mul_of_nonneg_left (harmonic_le_one_add_log d)
              (mul_nonneg (mul_nonneg (by norm_num) (exp_pos 1).le) hLpos.le)
    have hfd : F t d ≤ L * (exp 1 / d) := hfn1 d (by omega) le_rfl
    have htail : 2 * (d : ℝ) * F t d ≤ 2 * exp 1 * L := by
      calc 2 * (d : ℝ) * F t d ≤ 2 * d * (L * (exp 1 / d)) :=
            mul_le_mul_of_nonneg_left hfd (by positivity)
        _ = 2 * exp 1 * L := by field_simp
    have h1 : 2 * exp 1 * L * (1 + L) + 2 * exp 1 * L ≤ 4 * exp 1 * L ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (exp_pos 1).le hLpos.le) (sub_nonneg.2 hL2)]
    have h2 : 4 * exp 1 * L ^ 2 ≤ 12 * L ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 12 - 4 * exp 1) (sq_nonneg L)]
    have h3 : 12 * L ^ 2 ≤ (14 + (M0 : ℝ) * M0 + 14 * M0) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
    linarith
  · -- small modulus: cut at the fixed point M0
    have hd7 : (d : ℝ) ≤ 7 := by exact_mod_cast (show d ≤ 7 by omega)
    have ht0 : t0 ≤ t := by
      have : 1 / L ≤ 1 / Real.log 3 := one_div_le_one_div_of_le (by linarith) hLd
      rw [ht0def]; linarith
    have ht0pos : 0 < t0 := by
      rw [ht0def]
      have : 1 / Real.log 3 < 1 := by rw [div_lt_one (by linarith)]; exact hL3
      linarith
    have hM0 : exp t⁻¹ ≤ (M0 : ℝ) := by
      calc exp t⁻¹ ≤ exp t0⁻¹ := Real.exp_le_exp.mpr (inv_anti₀ ht0pos ht0)
        _ ≤ M0 := Nat.le_ceil _
    have hbound := split_bound χ hχ1 (F t) hf0 M0 (hanti_gen M0 hM0) N
    have hsum : ∑ n ∈ range M0, F t n ≤ (M0 : ℝ) * M0 := by
      calc ∑ n ∈ range M0, F t n ≤ ∑ _n ∈ range M0, (M0 : ℝ) :=
            Finset.sum_le_sum fun n hn =>
              (hfle n).trans (by exact_mod_cast (Finset.mem_range.1 hn).le)
        _ = (M0 : ℝ) * M0 := by simp
    have htail : 2 * (d : ℝ) * F t M0 ≤ 14 * M0 := by
      have := mul_le_mul (by linarith : 2 * (d : ℝ) ≤ 2 * 7) (hfle M0) (hf0 _) (by norm_num)
      linarith
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    have hfin : (14 + (M0 : ℝ) * M0 + 14 * M0) ≤ (14 + (M0 : ℝ) * M0 + 14 * M0) * L ^ 2 :=
      le_mul_of_one_le_right hA0.le hL2
    linarith
