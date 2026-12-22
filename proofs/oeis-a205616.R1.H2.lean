import OMAReductions.R_oeis_a205616_R1

-- Step oeis-a205616.R1.H2: hypothesis H2 of reduction oeis-a205616.R1
-- Credit: @survexman

open Real in
theorem gb_real_main_inequality {x : ℝ} (x_large : (2048 : ℝ) ≤ x) :
    x * (2 * x) ^ (√(2 * x) + 40) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ := fun x => log x + √(2 * x) * log (2 * x) + 40 * log (2 * x) - log 4 / 3 * x
  have hf' : ∀ x, 0 < x → 0 < x * (2 * x) ^ (√(2 * x) + 40) / 4 ^ (x / 3) := fun x h =>
    div_pos (mul_pos h (rpow_pos_of_pos (mul_pos two_pos h) _)) (rpow_pos_of_pos four_pos _)
  have hf : ∀ x, 0 < x → f x = log (x * (2 * x) ^ (√(2 * x) + 40) / 4 ^ (x / 3)) := by
    intro x h5
    have h6 := mul_pos (zero_lt_two' ℝ) h5
    have h7 := rpow_pos_of_pos h6 (√(2 * x) + 40)
    rw [log_div (mul_pos h5 h7).ne' (rpow_pos_of_pos four_pos _).ne', log_mul h5.ne' h7.ne',
      log_rpow h6, log_rpow zero_lt_four]
    simp only [f]
    ring
  have h5 : 0 < x := lt_of_lt_of_le (by norm_num1) x_large
  rw [← div_le_one (rpow_pos_of_pos four_pos x), ← div_div_eq_mul_div, ← rpow_sub four_pos, ←
    mul_div 2 x, mul_div_left_comm, ← mul_one_sub, (by norm_num1 : (1 : ℝ) - 2 / 3 = 1 / 3),
    mul_one_div, ← log_nonpos_iff (hf' x h5).le, ← hf x h5]
  have h : ConcaveOn ℝ (Set.Ioi 0.5) f := by
    apply ConcaveOn.sub
    · apply ConcaveOn.add
      · apply ConcaveOn.add
        · exact strictConcaveOn_log_Ioi.concaveOn.subset
            (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi 0.5)
        convert!
          ((strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap ((2 : ℝ) • LinearMap.id)))
          using 1
        ext x
        simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
          LinearMap.id_coe, id_eq, smul_eq_mul]
        rw [← mul_lt_mul_iff_right₀ (two_pos)]
        norm_num1
        rfl
      · have hc : ConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ => log (2 * x)) := by
          convert!
            ((strictConcaveOn_log_Ioi.concaveOn.comp_linearMap ((2 : ℝ) • LinearMap.id)))
            using 1
          ext x
          simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
            LinearMap.id_coe, id_eq, smul_eq_mul]
          constructor <;> intro h <;> linarith
        exact (hc.subset (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi 0.5)).smul (by norm_num)
    apply ConvexOn.smul
    · refine div_nonneg (log_nonneg (by norm_num1)) (by norm_num1)
    · exact convexOn_id (convex_Ioi (0.5 : ℝ))
  suffices ∃ x1 x2, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
    obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
    exact (h.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
  refine ⟨18, 2048, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
  · have : √(2 * 18 : ℝ) = 6 := (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonneg_iff (by positivity), this, one_le_div (by positivity)]
    have e1 : ((2 : ℝ) * 18) ^ ((6 : ℝ) + 40) = (36 : ℝ) ^ (46 : ℕ) := by
      rw [← rpow_natCast]; norm_num
    have e2 : (4 : ℝ) ^ ((18 : ℝ) / 3) = (4 : ℝ) ^ (6 : ℕ) := by
      rw [← rpow_natCast]; norm_num
    rw [e1, e2]
    norm_num
  · have : √(2 * 2048) = 64 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonpos_iff (hf' _ (by norm_num1)).le, this,
        div_le_one (by positivity)]
    have e1 : ((2 : ℝ) * 2048) ^ ((64 : ℝ) + 40) = (2 : ℝ) ^ (1248 : ℝ) := by
      rw [show ((2 : ℝ) * 2048) = 2 ^ (12 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
      norm_num
    have e2 : (4 : ℝ) ^ ((2048 : ℝ) / 3) = (2 : ℝ) ^ ((4096 : ℝ) / 3) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
      norm_num
    have e3 : (2048 : ℝ) = (2 : ℝ) ^ (11 : ℝ) := by norm_num
    rw [e1, e2, e3, ← rpow_add (by norm_num)]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num

open Nat in
theorem gb_main_inequality {n : ℕ} (n_large : 2048 ≤ n) :
    n * (2 * n) ^ (sqrt (2 * n) + 40) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  rw [← @cast_le ℝ]
  simp only [cast_mul, cast_pow, ← Real.rpow_natCast, cast_ofNat, cast_add]
  refine _root_.trans ?_ (gb_real_main_inequality (by exact_mod_cast n_large))
  gcongr
  · have n2_pos : 1 ≤ 2 * n := by omega
    exact_mod_cast n2_pos
  · exact_mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num1
  · exact cast_div_le.trans (by norm_cast)

open Nat in
theorem gb_centralBinom_le (n : ℕ) (n_large : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let f x := x ^ n.centralBinom.factorization x
  have h0 : ∏ x ∈ Finset.range (2 * n + 1), f x = centralBinom n :=
    n.prod_pow_factorization_centralBinom
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * n + 1)) (· ≤ n)] at h0
  rw [← h0]
  have hA : ∏ x ∈ Finset.range (2 * n / 3 + 1), f x =
      ∏ x ∈ (Finset.range (2 * n + 1)).filter (· ≤ n), f x := by
    apply Finset.prod_subset
    · intro x hx
      simp only [Finset.mem_range, Finset.mem_filter] at hx ⊢
      omega
    intro x hx h2x
    simp only [Finset.mem_range, Finset.mem_filter] at hx h2x
    have h3 : 2 * n < 3 * x := by omega
    by_cases hp : x.Prime
    · simp only [f]
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hx.2 h3, Nat.pow_zero]
    · simp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom hp, Nat.pow_zero]
  rw [← hA]
  apply mul_le_mul'
  · -- copy of Mathlib's bound
    let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · let B := (Finset.range (2 * n + 1)).filter (fun x => ¬ x ≤ n)
    have hB : ∏ x ∈ B.filter Nat.Prime, f x = ∏ x ∈ B, f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    have hBe : B.filter Nat.Prime = (Finset.Ioc n (2 * n)).filter Nat.Prime := by
      ext x
      simp only [B, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
    show ∏ x ∈ B, f x ≤ _
    rw [← hB, hBe]
    refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
    rw [Finset.prod_const]

theorem gb_count_split (n : ℕ) :
    Nat.primeCounting n + ((Finset.Ioc n (2 * n)).filter Nat.Prime).card =
      Nat.primeCounting (2 * n) := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [← Finset.card_filter_add_card_filter_not
    (s := (Finset.range (2 * n + 1)).filter Nat.Prime) (· ≤ n)]
  congr 2
  · ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h2⟩
  · ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h3⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, h2⟩

theorem many_primes_large (n : ℕ) (hn : 2048 ≤ n) :
    41 ≤ Nat.primeCounting (2 * n) - Nat.primeCounting n := by
  have hs := gb_count_split n
  set k := ((Finset.Ioc n (2 * n)).filter Nat.Prime).card with hk
  by_contra hlt
  have hk40 : k ≤ 40 := by omega
  have h1 : 4 ^ n < n * Nat.centralBinom n :=
    Nat.four_pow_lt_mul_centralBinom n (by omega)
  have h2 := gb_centralBinom_le n (by omega)
  rw [← hk] at h2
  have h3 : (2 * n) ^ k ≤ (2 * n) ^ 40 := Nat.pow_le_pow_right (by omega) hk40
  have h4 := gb_main_inequality hn
  have h5 : n * Nat.centralBinom n ≤ n * (2 * n) ^ (Nat.sqrt (2 * n) + 40) * 4 ^ (2 * n / 3) := by
    calc n * Nat.centralBinom n
        ≤ n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ 40) := by
          gcongr; exact h2.trans (by gcongr)
      _ = n * (2 * n) ^ (Nat.sqrt (2 * n) + 40) * 4 ^ (2 * n / 3) := by ring
  omega

open OMA.S_oeis_a205616

namespace A205616H2

def tdp (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 => if p < d * d then true else if p % d = 0 then false else tdp p (d + 1) f

def isP (p : ℕ) : Bool := 2 ≤ p && tdp p 2 p

theorem tdp_spec (p : ℕ) : ∀ f d, 2 ≤ d → p < d + f →
    (tdp p d f = true ↔ ∀ e, d ≤ e → e * e ≤ p → ¬ e ∣ p) := by
  intro f
  induction f with
  | zero =>
    intro d hd hf
    simp only [tdp, true_iff]
    intro e he hee
    have : e ≤ e * e := Nat.le_mul_self e
    omega
  | succ f ih =>
    intro d hd hf
    simp only [tdp]
    by_cases h1 : p < d * d
    · simp only [h1, if_true, true_iff]
      intro e he hee
      have : d * d ≤ e * e := Nat.mul_le_mul he he
      omega
    · simp only [h1, if_false]
      by_cases h2 : p % d = 0
      · simp only [h2, if_true, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨d, le_refl d, by omega, by push Not; exact Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · intro h e he hee
          rcases Nat.eq_or_lt_of_le he with rfl | hlt
          · intro hdv; exact h2 (Nat.mod_eq_zero_of_dvd hdv)
          · exact h e hlt hee
        · intro h e he hee
          exact h e (by omega) hee

theorem isP_iff (p : ℕ) : isP p = true ↔ p.Prime := by
  unfold isP
  rw [Bool.and_eq_true, decide_eq_true_iff]
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, ht⟩
    refine ⟨h2, fun m hm hms => ?_⟩
    exact (tdp_spec p p 2 le_rfl (by omega)).1 ht m hm (Nat.le_sqrt.1 hms)
  · rintro ⟨h2, ht⟩
    refine ⟨h2, (tdp_spec p p 2 le_rfl (by omega)).2 fun e he hee => ht e he (Nat.le_sqrt.2 hee)⟩

/-- pairs (R_n, n) of the Ramanujan primes used -/
def P : List (ℕ × ℕ) :=
  [(2, 1), (11, 2), (17, 3), (29, 4), (41, 5), (47, 6), (59, 7), (67, 8), (71, 9), (97, 10),
   (101, 11), (107, 12), (127, 13), (149, 14), (167, 16), (179, 17), (227, 19), (229, 20),
   (233, 21), (239, 22), (263, 24), (269, 25), (281, 26), (311, 28), (347, 29), (349, 30),
   (431, 36), (491, 41)]

def okAt (x h : ℕ) : Bool :=
  P.all (fun rn => (!(decide (rn.1 ≤ x)) || decide (rn.2 ≤ h)) && (!(decide (x + 1 = rn.1)) || decide (h < rn.2)))

def loop : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f + 1, x, cx, cy => okAt x (cx - cy) &&
      loop f (x + 1) (cx + (if isP (x + 1) then 1 else 0))
        (if (x + 1) % 2 = 0 then cy + (if isP ((x + 1) / 2) then 1 else 0) else cy)

theorem pc_succ (x : ℕ) :
    Nat.primeCounting (x + 1) = Nat.primeCounting x + (if isP (x + 1) then 1 else 0) := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  by_cases h : (x + 1).Prime
  · have := (isP_iff (x + 1)).2 h
    simp [h, this]
  · have : isP (x + 1) = false := by
      cases hh : isP (x + 1)
      · rfl
      · exact absurd ((isP_iff _).1 hh) h
    simp [h, this]

theorem half_succ (x : ℕ) :
    Nat.primeCounting ((x + 1) / 2) = (if (x + 1) % 2 = 0 then
      Nat.primeCounting (x / 2) + (if isP ((x + 1) / 2) then 1 else 0)
      else Nat.primeCounting (x / 2)) := by
  by_cases h : (x + 1) % 2 = 0
  · rw [if_pos h]
    have : (x + 1) / 2 = x / 2 + 1 := by omega
    rw [this, pc_succ]
  · rw [if_neg h]
    have : (x + 1) / 2 = x / 2 := by omega
    rw [this]

theorem loop_sound : ∀ f x, loop f x (Nat.primeCounting x) (Nat.primeCounting (x / 2)) = true →
    ∀ y, x ≤ y → y < x + f →
      okAt y (Nat.primeCounting y - Nat.primeCounting (y / 2)) = true := by
  intro f
  induction f with
  | zero => intro x _ y h1 h2; omega
  | succ f ih =>
    intro x h y h1 h2
    simp only [loop, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · rw [← pc_succ, ← half_succ] at h
      exact ih (x + 1) h.2 y hlt (by omega)

theorem loop_ok : loop 4098 0 0 0 = true := by decide +kernel

theorem okAt_all (y : ℕ) (hy : y ≤ 4097) :
    okAt y (Nat.primeCounting y - Nat.primeCounting (y / 2)) = true :=
  loop_sound 4098 0 (by simpa using loop_ok) y (Nat.zero_le _) (by omega)

theorem large (x : ℕ) (hx : 4096 ≤ x) :
    41 ≤ Nat.primeCounting x - Nat.primeCounting (x / 2) := by
  have h := many_primes_large (x / 2) (by omega)
  have : Nat.primeCounting (2 * (x / 2)) ≤ Nat.primeCounting x :=
    Nat.monotone_primeCounting (by omega)
  omega

theorem ram_of_mem (r n : ℕ) (hm : (r, n) ∈ P) : IsRamanujan r := by
  have hP : ∀ rn ∈ P, 1 ≤ rn.2 ∧ rn.2 ≤ 41 ∧ 1 ≤ rn.1 ∧ rn.1 ≤ 4097 := by decide
  obtain ⟨h1, h41, hr1, hr⟩ := hP _ hm
  have hok : ∀ y ≤ 4097, ((!(decide (r ≤ y)) || decide (n ≤ Nat.primeCounting y - Nat.primeCounting (y / 2))) &&
      (!(decide (y + 1 = r)) || decide (Nat.primeCounting y - Nat.primeCounting (y / 2) < n))) = true := by
    intro y hy
    have := okAt_all y hy
    unfold okAt at this
    exact List.all_eq_true.1 this (r, n) hm
  refine ⟨n, h1, ?_, ?_⟩
  · intro x hx
    by_cases hx4 : x ≤ 4097
    · have := hok x hx4
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at this
      rcases this.1 with h | h
      · exact absurd hx h
      · exact h
    · have := large x (by omega); omega
  · intro R hR
    by_contra hlt
    push Not at hlt
    have h1' := hR (r - 1) (by omega)
    have := hok (r - 1) (by omega)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at this
    rcases this.2 with h | h
    · exact h (by omega)
    · omega

def RL : List ℕ := P.map Prod.fst

theorem ram_of_RL (r : ℕ) (h : r ∈ RL) : IsRamanujan r := by
  unfold RL at h
  obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.1 h
  exact ram_of_mem a b hm

def chk (m : ℕ) : Bool :=
  (List.range (m + 1)).all fun p => !(isP p) || !(isP (m - p)) || decide (p ∈ RL) || decide (m - p ∈ RL)

theorem of_chk (m : ℕ) (hm : chk m = true) (hpos : 0 < m) (he : Even m) :
    m ∈ {m : ℕ | 0 < m ∧ Even m ∧ ¬ ∃ p q : ℕ, IsNonRamanujanPrime p ∧ IsNonRamanujanPrime q ∧ p + q = m} := by
  refine ⟨hpos, he, ?_⟩
  rintro ⟨p, q, ⟨hp, hpr⟩, ⟨hq, hqr⟩, rfl⟩
  have := List.all_eq_true.1 hm p (List.mem_range.2 (by omega))
  have hq' : p + q - p = q := by omega
  rw [hq'] at this
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, (isP_iff p).2 hp,
    (isP_iff q).2 hq] at this
  rcases this with ((h | h) | h) | h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact hpr (ram_of_RL p h)
  · exact hqr (ram_of_RL q h)

theorem allchk : [2, 4, 52, 70, 100, 124, 130, 148, 208, 232, 238, 292, 352, 418, 628].all chk = true := by
  decide +kernel

end A205616H2

open OMA.S_oeis_a205616 A205616H2 in
theorem OMA.solution : OMA.R_oeis_a205616_R1.H2 := by
  unfold OMA.R_oeis_a205616_R1.H2
  intro m hm
  have hl : m ∈ [2, 4, 52, 70, 100, 124, 130, 148, 208, 232, 238, 292, 352, 418, 628] := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
  have hc := List.all_eq_true.1 allchk m hl
  have hpe : 0 < m ∧ Even m := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
  exact of_chk m hc hpe.1 hpe.2
