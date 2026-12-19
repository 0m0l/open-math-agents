import OMAReductions.R_mo_306499_R1_H4_R1

/-! The small-power weights, exceptional transitions and boundedness argument
are adapted from StefanSpengler's merged proof of mo-306499.R1.H3.
For a large power the divisor product has subexponential size, and the
proper-divisor sum is small enough to contract the weighted logarithm. -/

namespace OMA.Aux_mo_306499_R1_H3

open Finset

theorem nonpow_two : ∀ b k : ℕ, b ^ k = 2 → k = 1 := fun _ _ h =>
  (Nat.prime_two.pow_eq_iff.mp h).2

/-- Without overlap the product over the union splits. -/
theorem prod_formula {a g : ℕ} (ha : 2 ≤ a) (h : g < a) :
    ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x
      = (∏ d ∈ g.divisors, d) * a ^ (∑ e ∈ g.properDivisors, e) := by
  have hdisj : Disjoint g.divisors (g.properDivisors.image (fun e => a ^ e)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx'
    have h1 : a ^ e ≤ g := Nat.divisor_le hx
    have h2 : 0 < e := Nat.pos_of_mem_properDivisors he
    have h3 : a ≤ a ^ e := Nat.le_self_pow h2.ne' a
    omega
  rw [Finset.prod_union hdisj,
    Finset.prod_image (fun x _ y _ hxy => Nat.pow_right_injective ha hxy),
    Finset.prod_pow_eq_pow_sum]

/-- The weight of a power. -/
def wt (g : ℕ) : ℕ :=
  if g = 6 then 103 else if g = 12 then 100 else if g % 2 = 1 then 70 else 100

theorem wt_le (g : ℕ) : wt g ≤ 103 := by
  unfold wt
  split_ifs <;> norm_num

theorem wt_ge (g : ℕ) : 70 ≤ wt g := by
  unfold wt
  split_ifs <;> norm_num

/-- Every allowed step contracts the weighted size. -/
theorem weight_step : ∀ g ∈ Finset.Icc 2 17, ∀ g' ∈ Finset.Icc 2 17,
    (g = 6 → ¬ 3 ∣ g') → (g = 12 → ¬ 2 ∣ g') →
    100 * (∑ e ∈ g.properDivisors, e) * wt g' ≤ 99 * g * wt g := by
  decide

theorem prod_divisors_le : ∀ g ∈ Finset.Icc 2 17, ∏ d ∈ g.divisors, d ≤ 1728 := by
  decide

theorem prod_divisors_six : ∏ d ∈ Nat.divisors 6, d = 36 := by decide

theorem sum_properDivisors_six : ∑ e ∈ Nat.properDivisors 6, e = 6 := by decide

theorem prod_divisors_twelve : ∏ d ∈ Nat.divisors 12, d = 1728 := by decide

theorem sum_properDivisors_twelve : ∑ e ∈ Nat.properDivisors 12, e = 16 := by decide

theorem factorization_36 : (36 : ℕ).factorization 2 = 2 := by
  have h : (36 : ℕ) = 2 ^ 2 * 3 ^ 2 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
  simp

theorem factorization_1728 : (1728 : ℕ).factorization 3 = 3 := by
  have h : (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
  simp

/-- If `c ^ k = P * b ^ k` then `k` divides every exponent of `P`. -/
theorem dvd_factorization_of_pow_eq {c b P k : ℕ} (q : ℕ) (hP : P ≠ 0) (hb : b ≠ 0)
    (h : c ^ k = P * b ^ k) : k ∣ P.factorization q := by
  have h1 := congrArg (fun x => x.factorization q) h
  simp only [Nat.factorization_pow, Nat.factorization_mul hP (pow_ne_zero _ hb),
    Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at h1
  have h2 : k ∣ P.factorization q + k * b.factorization q := ⟨_, h1.symm⟩
  have h3 := Nat.dvd_sub h2 (Dvd.intro _ rfl : k ∣ k * b.factorization q)
  rwa [Nat.add_sub_cancel] at h3

/-- `36 * a ^ 6` is not a perfect power with exponent divisible by `3`. -/
theorem not_three_dvd_after_six {a a' g' : ℕ} (ha : a ≠ 0) (h : a' ^ g' = 36 * a ^ 6) :
    ¬ 3 ∣ g' := by
  rintro ⟨m, rfl⟩
  have h' : (a' ^ m) ^ 3 = 36 * (a ^ 2) ^ 3 := by
    rw [← pow_mul, ← pow_mul, mul_comm m 3]
    exact h
  have h3 := dvd_factorization_of_pow_eq 2 (by norm_num) (pow_ne_zero 2 ha) h'
  rw [factorization_36] at h3
  omega

/-- `1728 * a ^ 16` is not a perfect power with even exponent. -/
theorem not_two_dvd_after_twelve {a a' g' : ℕ} (ha : a ≠ 0) (h : a' ^ g' = 1728 * a ^ 16) :
    ¬ 2 ∣ g' := by
  rintro ⟨m, rfl⟩
  have h' : (a' ^ m) ^ 2 = 1728 * (a ^ 8) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm m 2]
    exact h
  have h3 := dvd_factorization_of_pow_eq 3 (by norm_num) (pow_ne_zero 8 ha) h'
  rw [factorization_1728] at h3
  omega

/-- One step of the weighted size. -/
theorem step_bound (w w' s g : ℕ) (logP C L L' : ℝ) (hg : 0 < g) (hw' : w' ≤ 103)
    (hlogP0 : 0 ≤ logP) (hlogP : logP ≤ C) (hL : 0 ≤ L)
    (hstep : 100 * s * w' ≤ 99 * g * w) (hrec : L' = logP + ((s : ℝ) / (g : ℝ)) * L) :
    (w' : ℝ) * L' ≤ 103 * C + 99 / 100 * ((w : ℝ) * L) := by
  have hw'R : (w' : ℝ) ≤ 103 := by exact_mod_cast hw'
  have hw'0 : (0 : ℝ) ≤ (w' : ℝ) := Nat.cast_nonneg w'
  have h1 : (w' : ℝ) * logP ≤ 103 * C := by nlinarith
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hst : (100 : ℝ) * (s : ℝ) * (w' : ℝ) ≤ 99 * (g : ℝ) * (w : ℝ) := by exact_mod_cast hstep
  have h2 : (w' : ℝ) * ((s : ℝ) / (g : ℝ)) ≤ 99 / 100 * (w : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hgR]
    nlinarith
  calc (w' : ℝ) * L' = (w' : ℝ) * logP + ((w' : ℝ) * ((s : ℝ) / (g : ℝ))) * L := by
        rw [hrec]
        ring
    _ ≤ 103 * C + (99 / 100 * (w : ℝ)) * L :=
        add_le_add h1 (mul_le_mul_of_nonneg_right h2 hL)
    _ = 103 * C + 99 / 100 * ((w : ℝ) * L) := by ring

end OMA.Aux_mo_306499_R1_H3

open OMA.Aux_mo_306499_R1_H3
open Finset

private lemma card_divisor_bound (g : ℕ) : g.divisors.card ≤ 2 * g.sqrt := by
  classical
  let S := Icc 1 g.sqrt
  have hsub : g.divisors ⊆ S ∪ S.image (g / ·) := by
    intro d hd
    have hdpos := Nat.pos_of_mem_divisors hd
    by_cases hsmall : d ≤ g.sqrt
    · exact mem_union_left _ (mem_Icc.mpr ⟨hdpos, hsmall⟩)
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hpair : g / d * d = g := Nat.div_mul_cancel hdvd
    have hqpos : 0 < g / d := Nat.div_pos (Nat.divisor_le hd) hdpos
    have hqle : g / d ≤ g.sqrt := by
      by_contra! hq
      have hprod := Nat.mul_le_mul (show g.sqrt + 1 ≤ g / d by omega) (show g.sqrt + 1 ≤ d by omega)
      have hsqrt : g < (g.sqrt + 1) * (g.sqrt + 1) := Nat.lt_succ_sqrt g
      rw [hpair] at hprod
      omega
    exact mem_union_right _ (mem_image.mpr ⟨_, mem_Icc.mpr ⟨hqpos, hqle⟩,
      Nat.div_eq_of_eq_mul_left hqpos (by rw [mul_comm]; exact hpair.symm)⟩)
  calc
    _ ≤ (S ∪ S.image (g / ·)).card := card_le_card hsub
    _ ≤ S.card + (S.image (g / ·)).card := card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left card_image_le _
    _ = 2 * g.sqrt := by simp [S, Nat.card_Icc, two_mul]

private lemma log_divisor_bound {g : ℕ} (hg : 0 < g) :
    Real.log ((∏ d ∈ g.divisors, d : ℕ) : ℝ) ≤ (g : ℝ) / 50 + 400 * Real.log 400 ^ 2 := by
  let x : ℝ := g
  let y : ℝ := Real.sqrt x
  have hx : (1 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (Nat.succ_le_of_lt hg)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y ^ 2 = x := Real.sq_sqrt (by linarith)
  have hcast : (g.sqrt : ℝ) ≤ y := by
    change (g.sqrt : ℝ) ≤ Real.sqrt (g : ℝ)
    have h := Nat.sqrt_le' g
    exact (Real.le_sqrt (by positivity) (by positivity)).2 (by exact_mod_cast h)
  have hcard : (g.divisors.card : ℝ) ≤ 2 * y := by
    have h : (g.divisors.card : ℝ) ≤ 2 * (g.sqrt : ℝ) := by exact_mod_cast card_divisor_bound g
    linarith
  have hsum : Real.log ((∏ d ∈ g.divisors, d : ℕ) : ℝ) ≤ (g.divisors.card : ℝ) * Real.log x := by
    rw [Nat.cast_prod, Real.log_prod (fun d hd => by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')]
    calc
      _ ≤ ∑ _ ∈ g.divisors, Real.log x :=
        Finset.sum_le_sum fun d hd =>
          Real.log_le_log (by exact_mod_cast Nat.pos_of_mem_divisors hd) (by dsimp [x]; exact_mod_cast Nat.divisor_le hd)
      _ = _ := by simp
  have hlog : Real.log x ≤ y / 200 + 2 * Real.log 400 := by
    have hyp : 0 < y := Real.sqrt_pos.2 (by linarith)
    have hw := Real.log_le_sub_one_of_pos (show 0 < y / 400 by positivity)
    rw [Real.log_div hyp.ne' (by norm_num)] at hw
    rw [← hy2, Real.log_pow]
    push_cast
    linarith
  have hlog0 := Real.log_nonneg hx
  calc
    _ ≤ (g.divisors.card : ℝ) * Real.log x := hsum
    _ ≤ (2 * y) * Real.log x := mul_le_mul_of_nonneg_right hcard hlog0
    _ ≤ (2 * y) * (y / 200 + 2 * Real.log 400) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (g : ℝ) / 50 + 400 * Real.log 400 ^ 2 := by
      change _ ≤ x / 50 + _
      nlinarith [sq_nonneg (y / 10 - 20 * Real.log 400)]

private lemma union_product_bound {a g : ℕ} (ha : 2 ≤ a) :
    (∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x)
      ≤ (∏ x ∈ g.divisors, x) * a ^ (∑ e ∈ g.properDivisors, e) := by
  classical
  let D := g.divisors
  let I := g.properDivisors.image (fun e => a ^ e)
  have H : (∏ x ∈ D ∩ I, x) ≠ 0 :=
    prod_ne_zero_iff.mpr fun x hx => (Nat.pos_of_mem_divisors (mem_inter.mp hx).1).ne'
  change _ ≤ (∏ x ∈ D, x) * _
  have hpow : (∏ x ∈ I, x) = a ^ (∑ e ∈ g.properDivisors, e) := by
    dsimp [I]
    rw [prod_image (fun _ _ _ _ he => Nat.pow_right_injective ha he), prod_pow_eq_pow_sum]
  rw [← hpow, ← prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero H)

private lemma weight_small (g g' : ℕ) (hg : g ∈ Icc 2 17)
    (h6 : g = 6 → ¬ 3 ∣ g') (h12 : g = 12 → ¬ 2 ∣ g') :
    100 * (∑ e ∈ g.properDivisors, e) * wt g' ≤ 99 * g * wt g := by
  by_cases h' : g' = 6
  · subst g'
    exact weight_step g hg 6 (by decide) h6 h12
  by_cases ho : g' % 2 = 1
  · have hwt : wt g' = wt 5 := by simp [wt, h', ho, show g' ≠ 12 by omega]
    rw [hwt]
    exact weight_step g hg 5 (by decide) (fun _ => by decide) (fun _ => by decide)
  · have hwt : wt g' = wt 2 := by simp [wt, h', ho]
    rw [hwt]
    refine weight_step g hg 2 (by decide) (fun _ => by decide) (fun h => ?_)
    exact False.elim (h12 h (Nat.dvd_of_mod_eq_zero (by omega)))

open Filter

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_mo_306499_R1_H4_R1.H3 := by
  classical
  intro f hF n _ hK
  obtain ⟨K, hK⟩ := hK
  have hf1 : f 1 = 1 := by
    simpa using hF 2 0 nonpow_two
  by_contra hcon
  have hne : ∀ k p : ℕ, 0 < p → f^[k + p] n ≠ f^[k] n := fun k p hp h => hcon ⟨k, p, hp, h⟩
  have hne1 (k : ℕ) : f^[k] n ≠ 1 := by
    intro h
    apply hne k 1 one_pos
    rw [Function.iterate_succ_apply', h, hf1]
  have hinj : Function.Injective (fun k => f^[k] n) := by
    intro i j hij
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · refine hne i (j - i) (by omega) ?_
      rw [Nat.add_sub_cancel' h.le]
      exact hij.symm
    · refine hne j (i - j) (by omega) ?_
      rw [Nat.add_sub_cancel' h.le]
      exact hij
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hinj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop (17 ^ 17 : ℕ)))
  let J := max K M
  choose b g hcases hbnp hbeq using fun i : ℕ => hK (J + i)
    ((le_max_left K M).trans (Nat.le_add_right J i))
  have hb2 (i : ℕ) : 2 ≤ b i := by
    by_contra! h
    interval_cases hb : b i
    · exact (by decide : (2 : ℕ) ≠ 1) (hbnp i 0 2 (by simp [hb]))
    · exact (by decide : (2 : ℕ) ≠ 1) (hbnp i 1 2 (by simp [hb]))
  have hbig (i : ℕ) (h17 : g i ≤ 17) : 17 < b i := by
    by_contra! h
    have h1 : f^[J + i] n ≤ 17 ^ 17 := by
      rw [hbeq]
      exact (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by norm_num) h17)
    have h2 := hM (J + i) ((le_max_right K M).trans (Nat.le_add_right J i))
    exact (not_lt_of_ge h1) h2
  have hg2 (i : ℕ) : 2 ≤ g i := by
    by_contra h
    have h01 : g i = 0 ∨ g i = 1 := by omega
    rcases h01 with h0 | h1
    · apply hne1 (J + i)
      rw [hbeq, h0, pow_zero]
    · apply hne1 (J + i + 1)
      rw [Function.iterate_succ_apply', hbeq, h1, hF (b i) 1 (hbnp i)]
      simp
  let P (i : ℕ) := ∏ d ∈ (g i).divisors, d
  let s (i : ℕ) := ∑ e ∈ (g i).properDivisors, e
  have horbit (i : ℕ) : b (i + 1) ^ g (i + 1) =
      ∏ x ∈ (g i).divisors ∪ (g i).properDivisors.image (fun e => b i ^ e), x := by
    rw [← hbeq (i + 1), ← add_assoc, Function.iterate_succ_apply', hbeq i,
      hF (b i) (g i) (hbnp i)]
  have hrecSmall (i : ℕ) (h17 : g i ≤ 17) :
      b (i + 1) ^ g (i + 1) = P i * b i ^ s i := by
    rw [horbit i]
    exact prod_formula (hb2 i) (h17.trans_lt (hbig i h17))
  have hrecAll (i : ℕ) : b (i + 1) ^ g (i + 1) ≤ P i * b i ^ s i := by
    rw [horbit i]
    exact union_product_bound (hb2 i)
  let L (i : ℕ) := (g i : ℝ) * Real.log (b i : ℝ)
  have hbR (i : ℕ) : (2 : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hb2 i
  have hL0 (i : ℕ) : 0 ≤ L i :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [hbR i]))
  have hP1 (i : ℕ) : (1 : ℝ) ≤ P i := by
    exact_mod_cast (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr
      (fun d hd => (Nat.pos_of_mem_divisors hd).ne')) : 1 ≤ P i)
  have hlogNext (i : ℕ) :
      Real.log ((b (i+1) : ℝ) ^ g (i+1)) = L (i+1) := Real.log_pow _ _
  have hlogRhs (i : ℕ) :
      Real.log ((P i : ℝ) * (b i : ℝ) ^ s i) =
        Real.log (P i : ℝ) + (s i : ℝ) / (g i : ℝ) * L i := by
    have hg0 : (g i : ℝ) ≠ 0 := by exact_mod_cast (by have := hg2 i; omega : g i ≠ 0)
    rw [Real.log_mul (by linarith [hP1 i]) (pow_ne_zero _ (by linarith [hbR i])),
      Real.log_pow]
    dsimp only [L]
    field_simp
  have hLrec (i : ℕ) :
      L (i+1) ≤ Real.log (P i : ℝ) + (s i : ℝ) / (g i : ℝ) * L i := by
    rw [← hlogNext i, ← hlogRhs i]
    exact Real.log_le_log (pow_pos (by linarith [hbR (i+1)]) _)
      (by exact_mod_cast hrecAll i)
  have hLrecSmall (i : ℕ) (h17 : g i ≤ 17) :
      L (i+1) = Real.log (P i : ℝ) + (s i : ℝ) / (g i : ℝ) * L i := by
    rw [← hlogNext i, ← hlogRhs i]
    congr 1
    exact_mod_cast hrecSmall i h17
  let C := max (Real.log 1728) (400 * Real.log 400 ^ 2)
  have hC0 : 0 ≤ C := (Real.log_nonneg (by norm_num)).trans (le_max_left _ _)
  have hstep (i : ℕ) : (wt (g (i+1)) : ℝ) * L (i+1) ≤
      103 * C + 99 / 100 * ((wt (g i) : ℝ) * L i) := by
    by_cases h17 : g i ≤ 17
    · have hmem := mem_Icc.mpr ⟨hg2 i, h17⟩
      have hP2 : (P i : ℝ) ≤ 1728 := by exact_mod_cast prod_divisors_le (g i) hmem
      have hb0 : b i ≠ 0 := by have := hb2 i; omega
      have ht6 (h6 : g i = 6) : ¬ 3 ∣ g (i + 1) := by
        have h := hrecSmall i h17
        dsimp only [P, s] at h
        rw [h6, prod_divisors_six, sum_properDivisors_six] at h
        exact not_three_dvd_after_six hb0 h
      have ht12 (h12 : g i = 12) : ¬ 2 ∣ g (i + 1) := by
        have h := hrecSmall i h17
        dsimp only [P, s] at h
        rw [h12, prod_divisors_twelve, sum_properDivisors_twelve] at h
        exact not_two_dvd_after_twelve hb0 h
      exact step_bound _ _ _ _ _ _ _ _ (by have := hg2 i; omega) (wt_le _)
        (Real.log_nonneg (hP1 i)) ((Real.log_le_log (by linarith [hP1 i]) hP2).trans (le_max_left _ _))
        (hL0 i) (weight_small _ _ hmem ht6 ht12) (hLrecSmall i h17)
    have hlogP : Real.log (P i : ℝ) ≤ (g i : ℝ) / 50 + C :=
      (log_divisor_bound (by have := hg2 i; omega)).trans (add_le_add (le_refl _) (le_max_right _ _))
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (b i : ℝ) := by
      have h0 := Real.log_two_gt_d9
      exact (by linarith : (1/2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log (by norm_num) (hbR i))
    have hgL : (g i : ℝ) / 50 ≤ L i / 25 := by
      dsimp [L]
      nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (g i) : (0:ℝ) ≤ (g i:ℝ))]
    have hgR : 0 < (g i : ℝ) := by exact_mod_cast (by have := hg2 i; omega : 0 < g i)
    have hratio : 0 ≤ (s i : ℝ) / (g i : ℝ) := by positivity
    have hW0 : 0 ≤ (wt (g (i+1)) : ℝ) := by positivity
    have hW : (wt (g (i+1)) : ℝ) ≤ 103 := by exact_mod_cast wt_le (g (i+1))
    have hcoef : (wt (g (i+1)) : ℝ) * ((s i : ℝ) / (g i : ℝ) + 1 / 25) ≤
        99 / 100 * (wt (g i) : ℝ) := by
      rcases hcases i with hsmall | ⟨hodd, hdiv⟩ | ⟨heven, hdiv⟩
      · exact (h17 hsmall).elim
      · have hrat : (s i : ℝ) / (g i : ℝ) ≤ 3 / 5 := by
          apply (div_le_iff₀ hgR).2
          have hr : (5 : ℝ) * (s i : ℝ) ≤ 3 * (g i : ℝ) := by exact_mod_cast hdiv
          linarith
        have hweight : wt (g i) = 70 := by
          simp [wt, hodd, show g i ≠ 6 by omega, show g i ≠ 12 by omega]
        rw [hweight]
        calc
          (wt (g (i+1)) : ℝ) * ((s i : ℝ) / (g i : ℝ) + 1 / 25) ≤
              103 * (3 / 5 + 1 / 25) := by gcongr
          _ ≤ _ := by norm_num
      · have hrat : (s i : ℝ) / (g i : ℝ) ≤ 9 / 10 := by
          apply (div_le_iff₀ hgR).2
          have hr : (10 : ℝ) * (s i : ℝ) ≤ 9 * (g i : ℝ) := by exact_mod_cast hdiv
          linarith
        have hweight : wt (g i) = 100 := by
          simp [wt, heven, show g i ≠ 6 by omega]
        rw [hweight]
        calc
          (wt (g (i+1)) : ℝ) * ((s i : ℝ) / (g i : ℝ) + 1 / 25) ≤
              103 * (9 / 10 + 1 / 25) := by gcongr
          _ ≤ _ := by norm_num
    have hnext : L (i+1) ≤ C + ((s i : ℝ) / (g i : ℝ) + 1/25) * L i := by
      have h := hLrec i
      linarith
    calc
      _ ≤ (wt (g (i+1)) : ℝ) * (C + ((s i : ℝ) / (g i : ℝ) + 1/25) * L i) :=
        mul_le_mul_of_nonneg_left hnext hW0
      _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_right hW hC0
        have h2 := mul_le_mul_of_nonneg_right hcoef (hL0 i)
        linarith only [h1, h2]
  let B := max ((wt (g 0) : ℝ) * L 0) (10300 * C)
  have hB1 : (wt (g 0) : ℝ) * L 0 ≤ B := le_max_left _ _
  have hB2 : 10300 * C ≤ B := le_max_right _ _
  have hV (i : ℕ) : (wt (g i) : ℝ) * L i ≤ B := by
    induction i with
    | zero => exact hB1
    | succ i ih => linarith [hstep i]
  have hbound (i : ℕ) : f^[J + i] n ≤ ⌊Real.exp (B / 70)⌋₊ := by
    apply Nat.le_floor
    rw [hbeq i]
    push_cast
    have hpos : (0 : ℝ) < (b i : ℝ) ^ g i := pow_pos (by linarith [hbR i]) _
    rw [← Real.log_le_iff_le_exp hpos, Real.log_pow]
    change L i ≤ B / 70
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 70)]
    have h70 : (70 : ℝ) ≤ (wt (g i) : ℝ) := by exact_mod_cast wt_ge (g i)
    nlinarith [hV i, hL0 i]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hinj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop ⌊Real.exp (B / 70)⌋₊))
  exact (not_lt_of_ge (hbound N)) (hN (J+N) (Nat.le_add_left _ _))
