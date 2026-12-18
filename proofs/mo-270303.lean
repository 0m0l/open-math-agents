import OMAStatements.S_mo_270303

open OMA.S_mo_270303
open Finset

private lemma C_nonneg (u v : ℂ) (K : ℕ) : 0 ≤ C u v K := by
  unfold C
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma norm_R_le_C_of_le (u v : ℂ) {K k : ℕ} (hk : k ≤ K) :
    ‖R u v k‖ ≤ C u v K := by
  unfold C
  exact Finset.single_le_sum (fun j _ => norm_nonneg (R u v j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

private lemma prod_pow_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (r : ℝ) (f : ι → ℕ) :
    (∏ i ∈ s, r ^ f i) = r ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, pow_add]

private lemma norm_R_step_le (u v : ℂ) (hv : ∀ j : ℕ, v + (j : ℂ) ≠ 0)
    (t : ℝ) (ht : 1 < t) (K : ℕ)
    (hbound : ‖u‖ + t * ‖v‖ ≤ (t - 1) * (K : ℝ)) {k : ℕ} (hk : K ≤ k) :
    ‖(u + (k : ℂ)) / (v + (k : ℂ))‖ ≤ t := by
  have ht0 : 0 ≤ t := by linarith
  have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have htk : (t - 1) * (K : ℝ) ≤ (t - 1) * (k : ℝ) :=
    mul_le_mul_of_nonneg_left hk' (by linarith)
  have hk_norm : (k : ℝ) ≤ ‖v + (k : ℂ)‖ + ‖v‖ := by
    calc
      (k : ℝ) = ‖(k : ℂ)‖ := by simp
      _ = ‖(v + (k : ℂ)) - v‖ := by
        congr 1
        ring
      _ ≤ ‖v + (k : ℂ)‖ + ‖v‖ := norm_sub_le _ _
  have hdenmul : t * (k : ℝ) ≤ t * (‖v + (k : ℂ)‖ + ‖v‖) :=
    mul_le_mul_of_nonneg_left hk_norm ht0
  have huv : ‖u‖ + (k : ℝ) ≤ t * ‖v + (k : ℂ)‖ := by
    nlinarith
  have hnorm : ‖u + (k : ℂ)‖ ≤ t * ‖v + (k : ℂ)‖ := by
    calc
      ‖u + (k : ℂ)‖ ≤ ‖u‖ + ‖(k : ℂ)‖ := norm_add_le _ _
      _ = ‖u‖ + (k : ℝ) := by simp
      _ ≤ t * ‖v + (k : ℂ)‖ := huv
  rw [norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr (hv k))).2 hnorm

private lemma norm_R_le (u v : ℂ) (hv : ∀ j : ℕ, v + (j : ℂ) ≠ 0)
    (t : ℝ) (ht : 1 < t) (K : ℕ)
    (hbound : ‖u‖ + t * ‖v‖ ≤ (t - 1) * (K : ℝ)) (k : ℕ) :
    ‖R u v k‖ ≤ C u v K * t ^ k := by
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 1 ≤ t := le_of_lt ht
  have hC : 0 ≤ C u v K := C_nonneg u v K
  have hgeom : ∀ n : ℕ, ‖R u v (K + n)‖ ≤ C u v K * t ^ n := by
    intro n
    induction n with
    | zero => simpa using norm_R_le_C_of_le u v (le_refl K)
    | succ n ih =>
      change ‖R u v (K + n) * ((u + (K + n : ℕ)) / (v + (K + n : ℕ)))‖ ≤
        C u v K * t ^ (n + 1)
      rw [norm_mul, pow_succ]
      have hstep := norm_R_step_le u v hv t ht K hbound (k := K + n) (by omega)
      have hmul := mul_le_mul ih hstep (norm_nonneg _)
        (mul_nonneg hC (pow_nonneg ht0 n))
      simpa only [mul_assoc] using hmul
  by_cases hk : k ≤ K
  · calc
      ‖R u v k‖ ≤ C u v K := norm_R_le_C_of_le u v hk
      _ = C u v K * 1 := by ring
      _ ≤ C u v K * t ^ k :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ ht1) hC
  · have hKk : K ≤ k := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hKk
    calc
      ‖R u v (K + n)‖ ≤ C u v K * t ^ n := hgeom n
      _ ≤ C u v K * t ^ (K + n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by omega)) hC

private lemma norm_L_le {d : ℕ} (a : ℂ) (b c x : Fin d → ℂ)
    (hc : ∀ i (j : ℕ), c i + (j : ℂ) ≠ 0) (t : ℝ) (ht : 1 < t) (K : ℕ)
    (ha : ‖a‖ + t ≤ (t - 1) * (K : ℝ))
    (hb : ∀ i, ‖b i‖ + t * ‖c i‖ ≤ (t - 1) * (K : ℝ)) (m : ℕ) :
    ‖L a b c x m‖ ≤
      (C a 1 K * ∏ i, C (b i) (c i) K) * (t ^ 2 * ∑ i, ‖x i‖) ^ m := by
  classical
  have ht0 : 0 ≤ t := by linarith
  have h1 : ∀ j : ℕ, (1 : ℂ) + (j : ℂ) ≠ 0 := by
    intro j
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j) : ((j + 1 : ℕ) : ℂ) ≠ 0)
  have hRa : ∀ k : ℕ, ‖R a 1 k‖ ≤ C a 1 K * t ^ k :=
    norm_R_le a 1 h1 t ht K (by simpa using ha)
  have hRb : ∀ i (k : ℕ), ‖R (b i) (c i) k‖ ≤ C (b i) (c i) K * t ^ k :=
    fun i => norm_R_le (b i) (c i) (hc i) t ht K (hb i)
  let P : ℝ := ∏ i, C (b i) (c i) K
  let D : ℝ := C a 1 K * P
  have hCa : 0 ≤ C a 1 K := C_nonneg a 1 K
  have hterm : ∀ k ∈ (univ : Finset (Fin d)).piAntidiag m,
      ‖(Nat.multinomial univ k : ℂ) * R a 1 m *
        ∏ i, (R (b i) (c i) (k i) * x i ^ k i)‖ ≤
      D * t ^ (2 * m) *
        ((Nat.multinomial univ k : ℝ) * ∏ i, ‖x i‖ ^ k i) := by
    intro k hk
    have hkm : ∑ i, k i = m := by
      simpa using (Finset.mem_piAntidiag.mp hk)
    have hprod : (∏ i, (‖R (b i) (c i) (k i)‖ * ‖x i‖ ^ k i)) ≤
        (P * t ^ m) * ∏ i, ‖x i‖ ^ k i := by
      calc
        (∏ i, (‖R (b i) (c i) (k i)‖ * ‖x i‖ ^ k i)) ≤
            ∏ i, ((C (b i) (c i) K * t ^ k i) * ‖x i‖ ^ k i) := by
          apply Finset.prod_le_prod
          · intro i _
            exact mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
          · intro i _
            exact mul_le_mul_of_nonneg_right (hRb i (k i))
              (pow_nonneg (norm_nonneg _) _)
        _ = (P * t ^ m) * ∏ i, ‖x i‖ ^ k i := by
          dsimp [P]
          simp only [Finset.prod_mul_distrib]
          rw [prod_pow_sum (univ : Finset (Fin d)) t k, hkm]
    simp only [norm_mul, norm_prod, norm_pow, norm_natCast]
    calc
      (Nat.multinomial univ k : ℝ) * ‖R a 1 m‖ *
          (∏ i, (‖R (b i) (c i) (k i)‖ * ‖x i‖ ^ k i)) ≤
          (Nat.multinomial univ k : ℝ) * (C a 1 K * t ^ m) *
            ((P * t ^ m) * ∏ i, ‖x i‖ ^ k i) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hRa m) (Nat.cast_nonneg _)
        · exact hprod
        · exact Finset.prod_nonneg fun i _ =>
            mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
        · exact mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg hCa (pow_nonneg ht0 m))
      _ = D * t ^ (2 * m) *
          ((Nat.multinomial univ k : ℝ) * ∏ i, ‖x i‖ ^ k i) := by
        dsimp [D]
        rw [two_mul, pow_add]
        ring
  unfold L
  calc
    ‖∑ k ∈ (univ : Finset (Fin d)).piAntidiag m,
        (Nat.multinomial univ k : ℂ) * R a 1 m *
          ∏ i, (R (b i) (c i) (k i) * x i ^ k i)‖ ≤
        ∑ k ∈ (univ : Finset (Fin d)).piAntidiag m,
          ‖(Nat.multinomial univ k : ℂ) * R a 1 m *
            ∏ i, (R (b i) (c i) (k i) * x i ^ k i)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ (univ : Finset (Fin d)).piAntidiag m,
          D * t ^ (2 * m) *
            ((Nat.multinomial univ k : ℝ) * ∏ i, ‖x i‖ ^ k i) :=
      Finset.sum_le_sum hterm
    _ = D * (t ^ 2 * ∑ i, ‖x i‖) ^ m := by
      rw [← Finset.mul_sum]
      have hmulti :
          (∑ k ∈ (univ : Finset (Fin d)).piAntidiag m,
            (Nat.multinomial univ k : ℝ) * ∏ i, ‖x i‖ ^ k i) =
          (∑ i, ‖x i‖) ^ m := by
        symm
        simpa using
          (Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Fin d))
            (fun i => ‖x i‖) m)
      rw [hmulti, mul_pow, ← pow_mul]
      ring

private lemma summable_and_tail_of_bound (f : ℕ → ℂ) (D q : ℝ) (N : ℕ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hbound : ∀ m, ‖f m‖ ≤ D * q ^ m) :
    Summable f ∧ ‖(∑' m, f m) - ∑ m ∈ range N, f m‖ ≤
      D * q ^ N / (1 - q) := by
  have hgeom : Summable (fun m : ℕ => D * q ^ m) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left D
  have hs : Summable f :=
    Summable.of_norm_bounded (g := fun m => D * q ^ m) hgeom (fun m => hbound m)
  have hgeomN : Summable (fun n : ℕ => (D * q ^ N) * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (D * q ^ N)
  have hshift : ∀ n : ℕ, ‖f (n + N)‖ ≤ (D * q ^ N) * q ^ n := by
    intro n
    calc
      ‖f (n + N)‖ ≤ D * q ^ (n + N) := hbound (n + N)
      _ = (D * q ^ N) * q ^ n := by
        rw [pow_add]
        ring
  have hnormshift : Summable (fun n : ℕ => ‖f (n + N)‖) := by
    apply Summable.of_norm_bounded (g := fun n => (D * q ^ N) * q ^ n) hgeomN
    intro n
    simpa only [Real.norm_eq_abs, abs_norm] using hshift n
  have htail : ‖∑' n, f (n + N)‖ ≤ D * q ^ N / (1 - q) := by
    calc
      ‖∑' n, f (n + N)‖ ≤ ∑' n, ‖f (n + N)‖ :=
        norm_tsum_le_tsum_norm hnormshift
      _ ≤ ∑' n, (D * q ^ N) * q ^ n :=
        Summable.tsum_le_tsum hshift hnormshift hgeomN
      _ = D * q ^ N / (1 - q) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  refine ⟨hs, ?_⟩
  have heq : (∑' m, f m) - ∑ m ∈ range N, f m = ∑' n, f (n + N) := by
    rw [← Summable.sum_add_tsum_nat_add N hs]
    abel
  rw [heq]
  exact htail

theorem OMA.solution : type_of% @OMA.S_mo_270303.main := by
  classical
  intro d a b c x hc t K N ht q hq ha hb
  have hq0 : 0 ≤ q := by
    change 0 ≤ t ^ 2 * ∑ i, ‖x i‖
    exact mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  apply summable_and_tail_of_bound (L a b c x)
    (C a 1 K * ∏ i, C (b i) (c i) K) q N hq0 hq
  intro m
  exact norm_L_le a b c x hc t ht K ha hb m
