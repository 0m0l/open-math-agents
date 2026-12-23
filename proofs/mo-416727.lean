import OMAStatements.S_mo_416727

open OMA.S_mo_416727 Complex
open scoped ComplexOrder

namespace OMA.P_mo_416727

lemma coprime_level (n : ℕ) : n.Coprime 9 ↔ ¬3 ∣ n := by
  change n.Coprime (3 ^ 2) ↔ _
  rw [Nat.coprime_pow_right_iff (by decide : 0 < 2), Nat.coprime_comm]
  exact Nat.prime_three.coprime_iff_not_dvd

lemma series_eq {a : ℕ → ℂ} (ha : a 0 = 0) (s : ℂ) :
    dirichletSeries a s = LSeries a s := by
  simp only [dirichletSeries, LSeries, LSeries.term_def₀ ha]

lemma series_ne_zero {a : ℕ → ℂ} (h0 : a 0 = 0) (h1 : a 1 = 1)
    (ha : ∀ n, 0 ≤ a n) {M : ℝ} (hbound : ∀ n ≠ 0, ‖a n‖ ≤ M)
    (x : ℝ) (hx : 1 < x) : dirichletSeries a x ≠ 0 := by
  rw [series_eq h0, LSeries]
  apply ne_of_gt
  exact (LSeriesSummable_of_bounded_of_one_lt_real hbound hx).tsum_pos
    (fun n => LSeries.term_nonneg (ha n) x) 1
    (LSeries.term_pos one_ne_zero (by rw [h1]; exact zero_lt_one) x)

lemma fast_series (t : ℂ) (s : ℂ) :
    dirichletSeries (fun n => if 3 ∣ n then (n : ℂ) ^ n else t) s = 0 := by
  apply tsum_eq_zero_of_not_summable
  intro h
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp h.tendsto_atTop_zero 1 zero_lt_one
  obtain ⟨m, hm⟩ := exists_nat_gt s.re
  let n := 3 * (k + m + 1)
  have hn : 0 < n := by dsimp [n]; omega
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by dsimp [n]; omega)
  have hb := hk n (by dsimp [n]; omega)
  have hd : 3 ∣ n := dvd_mul_right 3 _
  change dist ((if 3 ∣ n then (n : ℂ) ^ n else t) * (n : ℂ) ^ (-s)) 0 < 1 at hb
  rw [dist_zero_right, if_pos hd, norm_mul, norm_pow, norm_natCast,
    norm_natCast_cpow_of_pos hn, ← Real.rpow_natCast, ← Real.rpow_add (by positivity)] at hb
  have hbase : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow := Real.rpow_le_rpow_of_exponent_le hbase
    (show 0 ≤ (n : ℝ) + (-s).re by rw [neg_re]; linarith)
  rw [Real.rpow_zero] at hpow
  exact (not_lt_of_ge hpow) hb

lemma witness : ∃ D : SymSquareData, ¬Squarefree D.N ∧ IsPrincipalChi D := by
  classical
  let t : ℝ := (1 + Real.sqrt 5) / 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht2 : (t : ℂ) ^ 2 - 1 = t := by
    have h : t ^ 2 - 1 = t := by
      dsimp [t]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    exact_mod_cast h
  let Φ : ZMod 3 → ℂ := fun z => if z = 0 then 0 else if z = 1 then t else -(t : ℂ)
  let a : ℕ → ℂ := fun n => if n = 1 then 1 else Φ n
  let c : ℕ → ℂ := fun n => if (n : ZMod 3) = 0 then 0 else 1
  have h3 (p : ℕ) (hp : p.Prime) (h : ¬p ∣ 9) : (p : ZMod 3) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff p 3).mp hz
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    subst p
    exact h (by decide)
  have ha0 : a 0 = 0 := by simp [a, Φ]
  have ha1 : a 1 = 1 := by simp [a]
  have hc (n : ℕ) : c n = if n.Coprime 9 then 1 else 0 := by
    by_cases hd : 3 ∣ n <;> simp [c, ZMod.natCast_eq_zero_iff, coprime_level, hd]
  have hsq (n : ℕ) : a (n ^ 2) = if n = 1 then 1 else if (n : ZMod 3) = 0 then 0 else (t : ℂ) := by
    have hz : ∀ z : ZMod 3, z ^ 2 = if z = 0 then 0 else 1 := by decide
    by_cases h : n = 1
    · simp [h, a]
    have hn : n ^ 2 ≠ 1 := by
      intro he
      have := Nat.dvd_of_mod_eq_zero (show 1 % n = 0 by rw [← he]; simp [pow_two])
      exact h (Nat.dvd_one.mp this)
    rw [if_neg h]
    simp only [a, if_neg hn, Nat.cast_pow, hz]
    split <;> simp [Φ, *]
  have hsquare : ¬Squarefree (9 : ℕ) := by
    change ¬Squarefree ((3 : ℕ) ^ 2)
    rw [Nat.squarefree_pow_iff (by decide : (3 : ℕ) ≠ 1) (by decide : (2 : ℕ) ≠ 0)]
    simp
  have hb (n : ℕ) : ‖a n‖ ≤ max 1 t := by
    simp only [a, Φ]
    split_ifs <;> simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hsum (s : ℂ) (hs : 1 < s.re) : LSeriesSummable a s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hb n) hs
  have hcont : ∃ cont : ℂ → ℂ, Differentiable ℂ cont ∧
      ∀ s, 1 < s.re → cont s = dirichletSeries a s := by
    let d : ℕ → ℂ := (1 - (t : ℂ)) • LSeries.delta
    have hd (s : ℂ) : LSeriesSummable d s := by
      apply LSeriesSummable.smul
      exact (summable_congr (LSeries.term_delta s)).2 (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).summable
    have he : a = (fun n : ℕ => Φ n) + d := by
      ext n
      by_cases hn : n = 1 <;> simp [a, Φ, d, LSeries.delta, hn]
    refine ⟨fun s => ZMod.LFunction Φ s + (1 - (t : ℂ)), ?_, ?_⟩
    · apply Differentiable.add_const
      apply ZMod.differentiable_LFunction_of_sum_zero
      have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
      rw [hu]
      rw [Finset.sum_insert (show (0 : ZMod 3) ∉ {1, 2} by decide),
        Finset.sum_insert (show (1 : ZMod 3) ∉ {2} by decide), Finset.sum_singleton]
      simp [Φ, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
    · intro s hs
      rw [series_eq ha0, he, LSeries_add (ZMod.LSeriesSummable_of_one_lt_re Φ hs) (hd s),
        ← ZMod.LFunction_eq_LSeries Φ hs]
      simp [d, LSeries_smul, LSeries_delta]
  choose b hbroot using fun n : ℕ =>
    IsAlgClosed.exists_pow_nat_eq (a n ^ 2 - 4) (by decide : 0 < 2)
  let u : ℕ → ℂ := fun n => (a n + b n) / 2
  let v : ℕ → ℂ := fun n => (a n - b n) / 2
  let F : ℕ → ℂ → ℂ := fun p s => if p ∣ 9 then 0 else
    (1 - u p ^ 2 * (p : ℂ) ^ (-s))⁻¹ * (1 - c p * (p : ℂ) ^ (-s))⁻¹ *
    (1 - v p ^ 2 * (p : ℂ) ^ (-s))⁻¹
  have hf (p : ℕ) : u p * v p = 1 := by
    dsimp [u, v]
    linear_combination -(hbroot p) / 4
  refine ⟨{
    weight := 1, weight_pos := by decide, N := 9, N_pos := by decide
    chi := c
    chi_mul := ?_, chi_periodic := ?_
    chi_eq_zero_of_not_coprime := fun n h => by simp [hc, h]
    chi_ne_zero_of_coprime := fun n h => by simp [hc, h]
    lam := a, lam_zero := ha0, lam_one := ha1, alpha := u, beta := v
    satake_add := fun p _ _ => by dsimp [u, v]; ring
    satake_mul := fun p hp hd => by simp [hf, c, h3 p hp hd]
    lam_sq_prime := ?_
    summable_lam := fun s hs =>
      (summable_congr (LSeries.term_def₀ ha0 s)).1 (hsum s hs)
    entire_continuation := hcont
    locFac := F
    locFac_unramified := fun p s _ hp => if_neg hp
    symSqL := fun _ => 0
    symSqL_euler := fun s _ => (tprod_of_exists_eq_zero ⟨3, by norm_num [F, Nat.prime_three]⟩).symm
    locFac_of_squarefree := fun h => (hsquare h).elim
    series_of_squarefree := fun h => (hsquare h).elim
    locFac_ne_of_not_squarefree := ?_
    series_ne_of_not_squarefree := ?_
    exists_symSq_coeffs := ?_
    }, hsquare, hc⟩
  · intro m n
    simp only [c, Nat.cast_mul, mul_eq_zero]
    split_ifs <;> simp_all
  · intro m n h
    have hm : m % 3 = n % 3 := by omega
    simp only [c, (ZMod.natCast_eq_natCast_iff' m n 3).2 hm]
  · intro p hp hd
    have hu : u p + v p = a p := by dsimp [u, v]; ring
    have ha : a p ^ 2 = (t : ℂ) ^ 2 := by
      simp [a, hp.ne_one, Φ, h3 p hp hd]
    simp only [hsq, hp.ne_one, if_false, h3 p hp hd, c]
    linear_combination -ht2 - ha - congrArg (fun x : ℂ => x ^ 2) hu + 2 * hf p
  · intro _
    refine ⟨3, Nat.prime_three, by decide, ?_, 2, by norm_num, ?_⟩
    · intro r hr
      have h := dvd_pow_self 3 (by omega : r ≠ 0)
      have hz := (ZMod.natCast_eq_zero_iff (3 ^ r) 3).2 h
      have hne : 3 ^ r ≠ 1 := fun he => by rw [he] at h; norm_num at h
      simp only [a, if_neg hne, Φ, hz, if_true]
    · norm_num [F, show (2 : ℂ) + 1 = (3 : ℕ) by norm_num, cpow_neg, cpow_natCast]
  · intro _
    have h4 : dirichletSeries (fun n => c n ^ 2) (4 : ℝ) ≠ 0 :=
      series_ne_zero (a := fun n => c n ^ 2) (M := 1)
        (by simp [c]) (by simp [c]) (fun n => by dsimp [c]; split <;> simp)
        (fun n _ => by dsimp [c]; split <;> simp) 4 (by norm_num)
    have h2 : dirichletSeries (fun n => a (n ^ 2)) (2 : ℝ) ≠ 0 :=
      series_ne_zero (by simp [ha0]) (by simp [ha1])
        (fun n => by rw [hsq]; split_ifs <;> simp [ht]) (fun n _ => hb (n ^ 2))
        2 (by norm_num)
    refine ⟨2, by norm_num, Ne.symm (mul_ne_zero ?_ ?_)⟩
    · convert h4 using 2 <;> norm_num
    · convert h2 using 2 <;> norm_num
  · refine ⟨fun n => if 3 ∣ n then (n : ℂ) ^ n else t, fun s _ => (fast_series t s).symm, ?_⟩
    intro p hp hd
    have h := h3 p hp hd
    simp [hsq, hp.ne_one, h, ← ZMod.natCast_eq_zero_iff]

end OMA.P_mo_416727

theorem OMA.solution : type_of% @OMA.S_mo_416727.main := by
  obtain ⟨D, h, hc⟩ := OMA.P_mo_416727.witness
  obtain ⟨p, hp, hd, _, hs⟩ := D.locFac_ne_of_not_squarefree h
  exact ⟨⟨D, h, hc, p, hp, hd, hs⟩, ⟨D, h, D.series_ne_of_not_squarefree h⟩,
    fun E => E.exists_symSq_coeffs⟩
