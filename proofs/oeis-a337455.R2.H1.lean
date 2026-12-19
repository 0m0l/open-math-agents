-- Credit: @longvvy
import OMAReductions.R_oeis_a337455_R2

section Helpers

open Finset

/-! ### Part 1: Basic properties of `ArithmeticFunction.cardFactors` and `primeFactors` -/

private lemma prod_dvd_of_pairwise_coprime {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) :
    (∏ i ∈ s, f i) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : f a ∣ n := hdvd a (mem_insert_self a s)
    have h2 : (∏ i ∈ s, f i) ∣ n :=
      ih (fun i hi j hj hij => hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
         (fun i hi => hdvd i (mem_insert_of_mem hi))
    have hcop_prod : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd h1 h2

private lemma nodup_of_prime_squarefree_prod :
    ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → Squarefree l.prod → l.Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hpr, hsq => by
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_prime_squarefree_prod l (fun p hp => hpr p (by simp [hp]))
      (hsq.squarefree_of_dvd (by rw [List.prod_cons]; exact dvd_mul_left _ _))⟩
    intro ha
    have hdvd_l : a ∣ l.prod := List.dvd_prod ha
    have hsq_dvd : a * a ∣ (a :: l).prod := by
      rw [List.prod_cons]
      exact Nat.mul_dvd_mul_left a hdvd_l
    exact (hpr a (by simp)).ne_one (Nat.isUnit_iff.mp (hsq a hsq_dvd))

private lemma cardFactors_eq_primeFactors_card_of_squarefree {m : ℕ}
    (hm : m ≠ 0) (hsq : Squarefree m) :
    ArithmeticFunction.cardFactors m = m.primeFactors.card := by
  rw [ArithmeticFunction.cardFactors_apply]
  have hnodup : m.primeFactorsList.Nodup :=
    nodup_of_prime_squarefree_prod m.primeFactorsList
      (fun p hp => Nat.prime_of_mem_primeFactorsList hp)
      (by rwa [Nat.prod_primeFactorsList hm])
  have h1 : m.primeFactors = m.primeFactorsList.toFinset := rfl
  rw [h1, List.toFinset_card_of_nodup hnodup]

private lemma cardFactors_le_self (m : ℕ) : ArithmeticFunction.cardFactors m ≤ m := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ArithmeticFunction.cardFactors_apply]
    have hpow : 2 ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod := by
      have hle : ∀ p ∈ m.primeFactorsList, 2 ≤ p := fun p hp =>
        (Nat.prime_of_mem_primeFactorsList hp).two_le
      generalize m.primeFactorsList = l at hle ⊢
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.length_cons, List.prod_cons, pow_succ']
        exact Nat.mul_le_mul (hle a (by simp)) (ih fun p hp => hle p (by simp [hp]))
    rw [Nat.prod_primeFactorsList hm] at hpow
    exact le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hpow

/-! ### Part 2: Counting multiples and odd squarefree integers in `(x, 2x]` -/

private lemma card_filter_dvd_Ioc (x d : ℕ) (hd : 0 < d) :
    ((Ioc x (2 * x)).filter (fun m => d ∣ m)).card = 2 * x / d - x / d := by
  have hbij : (Ioc x (2 * x)).filter (fun m => d ∣ m) =
      (Ioc (x / d) (2 * x / d)).image (fun k => k * d) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, by ring⟩
      · rw [Nat.div_lt_iff_lt_mul hd]; linarith
      · rw [Nat.le_div_iff_mul_le hd]; linarith
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨k, by ring⟩⟩
      · exact (Nat.div_lt_iff_lt_mul hd).mp h1
      · exact (Nat.le_div_iff_mul_le hd).mp h2
  rw [hbij, card_image_of_injective _ (fun _ _ hab => Nat.eq_of_mul_eq_mul_right hd hab),
    Nat.card_Ioc]

private lemma card_filter_dvd_Ioc_le (x d : ℕ) (hd : 0 < d) :
    (((Ioc x (2 * x)).filter (fun m => d ∣ m)).card : ℝ) ≤ (x : ℝ) / (d : ℝ) + 1 := by
  rw [card_filter_dvd_Ioc x d hd]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Nat.cast_sub (Nat.div_le_div_right (by omega))]
  have h1 : ((2 * x / d : ℕ) : ℝ) ≤ 2 * ((x : ℝ) / (d : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self (2 * x) d
  have h2 : (x : ℝ) / (d : ℝ) - 1 < ((x / d : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]
    have hlt : (x : ℝ) < ((d * (x / d + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ x hd
    push_cast at hlt
    linarith
  linarith

private lemma card_filter_dvd_Ioc_ge (x d : ℕ) (hd : 0 < d) :
    (x : ℝ) / (d : ℝ) - 1 ≤ (((Ioc x (2 * x)).filter (fun m => d ∣ m)).card : ℝ) := by
  rw [card_filter_dvd_Ioc x d hd]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Nat.cast_sub (Nat.div_le_div_right (by omega))]
  have h1 : 2 * ((x : ℝ) / (d : ℝ)) - 1 < ((2 * x / d : ℕ) : ℝ) := by
    rw [← mul_div_assoc, sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]
    have hlt : ((2 * x : ℕ) : ℝ) < ((d * (2 * x / d + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ (2 * x) hd
    push_cast at hlt
    linarith
  have h2 : ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self x d
  linarith

private lemma sum_inv_odd_sq_le (K : ℕ) :
    ∑ k ∈ Icc 1 K, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) ≤ 1 / 4 := by
  have hterm : ∀ k ∈ Icc 1 K,
      (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) ≤
        (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
    have hpos1 : (0 : ℝ) < (k : ℝ) := by linarith
    have hpos2 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hpos3 : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 2 := by positivity
    have hdiff : (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
        1 / (4 * (k : ℝ) * ((k : ℝ) + 1)) := by
      field_simp
      ring
    rw [hdiff, div_le_div_iff₀ hpos3 (by positivity)]
    nlinarith
  have hval : ∀ n : ℕ,
      ∑ k ∈ Icc 1 n, ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      have hs : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext a; simp only [mem_Icc, mem_insert]; omega
      rw [hs, sum_insert (by simp), ihm]
      push_cast
      ring
  calc ∑ k ∈ Icc 1 K, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)
      ≤ ∑ k ∈ Icc 1 K, (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) :=
        sum_le_sum hterm
    _ = (1 / 4 : ℝ) * ∑ k ∈ Icc 1 K, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
        rw [← mul_sum]
    _ = (1 / 4 : ℝ) * (1 - 1 / ((K : ℝ) + 1)) := by rw [hval K]
    _ ≤ 1 / 4 := by
        have : (0 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by positivity
        linarith

private lemma card_odd_Ioc_ge (x : ℕ) :
    x / 2 ≤ ((Ioc x (2 * x)).filter (fun m => Odd m)).card := by
  have hsub : (Ico ((x + 1) / 2) x).image (fun k => 2 * k + 1) ⊆
      (Ioc x (2 * x)).filter (fun m => Odd m) := by
    intro m hm
    rcases mem_image.mp hm with ⟨k, hk, rfl⟩
    rw [mem_Ico] at hk
    rw [mem_filter, mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ (fun _ _ hab => by omega), Nat.card_Ico] at hcard
  omega

private lemma card_odd_squarefree_Ioc_ge (x : ℕ) (hx : 1000 ≤ x) :
    (x : ℝ) / 5 ≤ (((Ioc x (2 * x)).filter (fun m => Odd m ∧ Squarefree m)).card : ℝ) := by
  classical
  let oddSet := (Ioc x (2 * x)).filter (fun m => Odd m)
  let oddSqf := (Ioc x (2 * x)).filter (fun m => Odd m ∧ Squarefree m)
  let K := (2 * x).sqrt
  have hsub : oddSet \ oddSqf ⊆
      (Icc 1 K).biUnion (fun k => (Ioc x (2 * x)).filter (fun m => (2 * k + 1) ^ 2 ∣ m)) := by
    intro m hm
    rw [mem_sdiff] at hm
    have hm_ioc : m ∈ Ioc x (2 * x) := (mem_filter.mp hm.1).1
    have hm_odd : Odd m := (mem_filter.mp hm.1).2
    have hnsq : ¬ Squarefree m := fun h => hm.2 (mem_filter.mpr ⟨hm_ioc, hm_odd, h⟩)
    rw [Squarefree] at hnsq
    push Not at hnsq
    obtain ⟨d, hd_dvd, hd_nu⟩ := hnsq
    have hd_ne0 : d ≠ 0 := by
      rintro rfl
      have := zero_dvd_iff.mp hd_dvd
      have := (mem_Ioc.mp hm_ioc).1
      omega
    have hd_ge2 : 2 ≤ d := by
      have hd_ne1 : d ≠ 1 := fun h => hd_nu (h ▸ isUnit_one)
      omega
    have hd_odd : Odd d := by
      rcases Nat.even_or_odd d with ⟨r, hr⟩ | ho
      · exfalso
        have h2m : 2 ∣ m := dvd_trans ⟨r * d, by rw [hr]; ring⟩ hd_dvd
        rcases hm_odd with ⟨t, ht⟩
        omega
      · exact ho
    rcases hd_odd with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by omega
    have hm_le : m ≤ 2 * x := (mem_Ioc.mp hm_ioc).2
    have hm_pos : 0 < m := by have := (mem_Ioc.mp hm_ioc).1; omega
    have hsq_le : (2 * k + 1) ^ 2 ≤ 2 * x := by
      have : (2 * k + 1) ^ 2 ∣ m := by simpa [pow_two] using hd_dvd
      exact le_trans (Nat.le_of_dvd hm_pos this) hm_le
    have hk_le : k ≤ K := by
      have h1 : 2 * k + 1 ≤ K := Nat.le_sqrt.mpr (by simpa [pow_two] using hsq_le)
      omega
    rw [mem_biUnion]
    exact ⟨k, mem_Icc.mpr ⟨hk1, hk_le⟩, mem_filter.mpr ⟨hm_ioc, by simpa [pow_two] using hd_dvd⟩⟩
  have hbad_le : ((oddSet \ oddSqf).card : ℝ) ≤ (x : ℝ) / 4 + (K : ℝ) := by
    have h1 : (oddSet \ oddSqf).card ≤
        ∑ k ∈ Icc 1 K, ((Ioc x (2 * x)).filter (fun m => (2 * k + 1) ^ 2 ∣ m)).card :=
      le_trans (card_le_card hsub) card_biUnion_le
    have h2 : ((oddSet \ oddSqf).card : ℝ) ≤
        ∑ k ∈ Icc 1 K, (((Ioc x (2 * x)).filter (fun m => (2 * k + 1) ^ 2 ∣ m)).card : ℝ) := by
      exact_mod_cast h1
    have h3 : ∑ k ∈ Icc 1 K, (((Ioc x (2 * x)).filter (fun m => (2 * k + 1) ^ 2 ∣ m)).card : ℝ) ≤
        ∑ k ∈ Icc 1 K, ((x : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) + 1) := by
      refine sum_le_sum fun k _ => ?_
      have := card_filter_dvd_Ioc_le x ((2 * k + 1) ^ 2) (by positivity)
      push_cast at this
      exact this
    have h4 : ∑ k ∈ Icc 1 K, ((x : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) + 1) =
        (x : ℝ) * (∑ k ∈ Icc 1 K, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)) + (K : ℝ) := by
      rw [sum_add_distrib, sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul,
        mul_one, mul_sum]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      ring
    have h5 := sum_inv_odd_sq_le K
    have hx_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    nlinarith
  have hodd_sub : oddSqf ⊆ oddSet := fun m hm =>
    mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.1⟩
  have hcard_eq : oddSet.card = oddSqf.card + (oddSet \ oddSqf).card := by
    have := card_sdiff_add_card_eq_card hodd_sub
    omega
  have hodd_ge : (x : ℝ) / 2 - 1 ≤ (oddSet.card : ℝ) := by
    have hdiv : (x : ℝ) / 2 - 1 ≤ ((x / 2 : ℕ) : ℝ) := by
      have : (x : ℝ) ≤ 2 * ((x / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show x ≤ 2 * (x / 2) + 1 by omega)
      linarith
    have h' : ((x / 2 : ℕ) : ℝ) ≤ (oddSet.card : ℝ) := by exact_mod_cast card_odd_Ioc_ge x
    linarith
  have hK_le : (K : ℝ) + 1 ≤ (x : ℝ) / 20 := by
    have hK_nat : 20 * (K + 1) ≤ x := by
      have hK_sq : K * K ≤ 2 * x := Nat.sqrt_le (2 * x)
      by_contra hlt
      push Not at hlt
      have : x - 19 ≤ 20 * K := by omega
      have hsq1 : (20 * K) ^ 2 ≤ 400 * (2 * x) := by nlinarith
      have hsq2 : (x - 19) ^ 2 ≤ (20 * K) ^ 2 := Nat.pow_le_pow_left this 2
      nlinarith
    have : (20 : ℝ) * ((K : ℝ) + 1) ≤ (x : ℝ) := by exact_mod_cast hK_nat
    linarith
  have hcard_eq_r : (oddSet.card : ℝ) = (oddSqf.card : ℝ) + ((oddSet \ oddSqf).card : ℝ) := by
    exact_mod_cast hcard_eq
  linarith

/-! ### Part 3: Elementary Mertens bounds for `∑_{p ≤ y} 1/p` -/

private def primesUpTo (y : ℕ) : Finset ℕ := (Icc 2 y).filter Nat.Prime

private noncomputable def M (y : ℕ) : ℝ := ∑ p ∈ primesUpTo y, (1 : ℝ) / (p : ℝ)

private lemma log_succ_le_harmonic (y : ℕ) :
    Real.log ((y + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Icc 1 y, (1 : ℝ) / (n : ℝ) := by
  induction y with
  | zero => simp
  | succ y ih =>
    have hsplit : Icc 1 (y + 1) = insert (y + 1) (Icc 1 y) := by
      ext a; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp)]
    have hstep : Real.log ((y + 2 : ℕ) : ℝ) - Real.log ((y + 1 : ℕ) : ℝ) ≤
        1 / ((y + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have h1 : ((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ) = 1 + 1 / ((y + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [h1]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((y + 1 : ℕ) : ℝ) by positivity)
      linarith
    linarith

private lemma harmonic_le_euler_prod (y : ℕ) :
    ∑ n ∈ Icc 1 y, (1 : ℝ) / (n : ℝ) ≤
      ∏ p ∈ primesUpTo y, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  classical
  have hgeom : ∀ p ∈ primesUpTo y,
      ∑ k ∈ range (y + 1), ((1 : ℝ) / (p : ℝ)) ^ k ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    have hr1 : (1 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    rw [geom_sum_eq (ne_of_lt hr1)]
    have hdenom : (0 : ℝ) < 1 - 1 / (p : ℝ) := by linarith
    have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (y + 1) := by positivity
    have hneg : (((1 : ℝ) / (p : ℝ)) ^ (y + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
        (1 - ((1 : ℝ) / (p : ℝ)) ^ (y + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    rw [hneg, div_eq_mul_inv]
    calc (1 - ((1 : ℝ) / (p : ℝ)) ^ (y + 1)) * (1 - (1 : ℝ) / (p : ℝ))⁻¹
        ≤ 1 * (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
          gcongr
          linarith
      _ = (1 - (1 : ℝ) / (p : ℝ))⁻¹ := one_mul _
  have hprod_le : ∏ p ∈ primesUpTo y, ∑ k ∈ range (y + 1), ((1 : ℝ) / (p : ℝ)) ^ k ≤
      ∏ p ∈ primesUpTo y, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    refine prod_le_prod (fun p _ => sum_nonneg fun k _ => by positivity) hgeom
  refine le_trans ?_ hprod_le
  rw [Finset.prod_sum]
  let Φ : ℕ → ∀ p ∈ primesUpTo y, ℕ := fun n p _ => n.factorization p
  have hΦ_mem : ∀ n ∈ Icc 1 y, Φ n ∈ (primesUpTo y).pi (fun _ => range (y + 1)) := by
    intro n hn
    rw [mem_pi]
    intro p hp
    rw [mem_range]
    have hn_pos : 0 < n := (mem_Icc.mp hn).1
    have hn_le : n ≤ y := (mem_Icc.mp hn).2
    have hp_prime : p.Prime := (mem_filter.mp hp).2
    have hpow : 2 ^ (n.factorization p) ≤ n := by
      have h1 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
        Nat.pow_le_pow_left hp_prime.two_le _
      have h2 : p ^ (n.factorization p) ≤ n :=
        Nat.le_of_dvd hn_pos (Nat.ordProj_dvd n p)
      exact le_trans h1 h2
    have hlt : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
    dsimp only [Φ]
    omega
  have hΦ_inj : Set.InjOn Φ (Icc 1 y : Set ℕ) := by
    intro a ha b hb hab
    have ha_pos : a ≠ 0 := Nat.ne_of_gt (mem_Icc.mp ha).1
    have hb_pos : b ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hb).1
    have ha_le : a ≤ y := (mem_Icc.mp ha).2
    have hb_le : b ≤ y := (mem_Icc.mp hb).2
    apply Nat.factorization_inj ha_pos hb_pos
    ext p
    by_cases hp : p.Prime
    · by_cases hpy : p ≤ y
      · have hpmem : p ∈ primesUpTo y := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hpy⟩, hp⟩
        exact congrFun (congrFun hab p) hpmem
      · have hpa : ¬ p ∣ a := fun hd => hpy (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ha_pos) hd) ha_le)
        have hpb : ¬ p ∣ b := fun hd => hpy (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hb_pos) hd) hb_le)
        rw [Nat.factorization_eq_zero_of_not_dvd hpa, Nat.factorization_eq_zero_of_not_dvd hpb]
    · rw [Nat.factorization_eq_zero_of_not_prime a hp, Nat.factorization_eq_zero_of_not_prime b hp]
  have hΦ_val : ∀ n ∈ Icc 1 y,
      ∏ p ∈ (primesUpTo y).attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (Φ n p.1 p.2) = (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn_pos : 0 < n := (mem_Icc.mp hn).1
    have hn_le : n ≤ y := (mem_Icc.mp hn).2
    have hprod_nat : ∏ p ∈ primesUpTo y, p ^ (n.factorization p) = n := by
      have hsub : n.primeFactors ⊆ primesUpTo y := by
        intro p hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.two_le, le_trans (Nat.le_of_dvd hn_pos hp_dvd) hn_le⟩, hp_pr⟩
      rw [← Finset.prod_subset hsub]
      · exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn_pos)
      · intro p _ hpnot
        have : n.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff]
          simpa [Nat.support_factorization] using hpnot
        simp [this]
    have h1 : ∏ p ∈ (primesUpTo y).attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (n.factorization p.1) =
        ∏ p ∈ primesUpTo y, ((1 : ℝ) / (p : ℝ)) ^ (n.factorization p) :=
      Finset.prod_attach (primesUpTo y) (fun p => ((1 : ℝ) / (p : ℝ)) ^ (n.factorization p))
    change ∏ p ∈ (primesUpTo y).attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (n.factorization p.1) = (1 : ℝ) / (n : ℝ)
    rw [h1]
    simp only [one_div, inv_pow, Finset.prod_inv_distrib]
    congr 1
    have hcast : (∏ p ∈ primesUpTo y, (p : ℝ) ^ (n.factorization p)) =
        ((∏ p ∈ primesUpTo y, p ^ (n.factorization p) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine prod_congr rfl fun p _ => by push_cast; rfl
    rw [hcast, hprod_nat]
  calc ∑ n ∈ Icc 1 y, (1 : ℝ) / (n : ℝ)
      = ∑ n ∈ Icc 1 y, ∏ p ∈ (primesUpTo y).attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (Φ n p.1 p.2) :=
        sum_congr rfl fun n hn => (hΦ_val n hn).symm
    _ = ∑ g ∈ (Icc 1 y).image Φ, ∏ p ∈ (primesUpTo y).attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (g p.1 p.2) := by
        rw [Finset.sum_image hΦ_inj]
    _ ≤ ∑ g ∈ (primesUpTo y).pi (fun _ => range (y + 1)),
          ∏ p ∈ (primesUpTo y).attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (g p.1 p.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ => prod_nonneg fun p _ => by positivity)
        intro g hg
        rcases mem_image.mp hg with ⟨n, hn, rfl⟩
        exact hΦ_mem n hn

private lemma sum_inv_prime_sq_le (y : ℕ) :
    ∑ p ∈ primesUpTo y, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 2 := by
  classical
  let oddP := (primesUpTo y).filter (fun p => p ≠ 2)
  let g : ℕ → ℕ := fun p => (p - 1) / 2
  have hodd_le : ∑ p ∈ oddP, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 4 := by
    have hinj : Set.InjOn g (oddP : Set ℕ) := by
      intro a ha b hb hab
      have ha_pr : a.Prime := (mem_filter.mp (mem_filter.mp ha).1).2
      have hb_pr : b.Prime := (mem_filter.mp (mem_filter.mp hb).1).2
      have ha_ne2 : a ≠ 2 := (mem_filter.mp ha).2
      have hb_ne2 : b ≠ 2 := (mem_filter.mp hb).2
      rcases ha_pr.odd_of_ne_two ha_ne2 with ⟨ka, rfl⟩
      rcases hb_pr.odd_of_ne_two hb_ne2 with ⟨kb, rfl⟩
      dsimp only [g] at hab
      omega
    have hsub : oddP.image g ⊆ Icc 1 y := by
      intro k hk
      rcases mem_image.mp hk with ⟨p, hp, rfl⟩
      have hp_pr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
      have hp_le : p ≤ y := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
      have hp_ne2 : p ≠ 2 := (mem_filter.mp hp).2
      have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
      dsimp only [g]
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hrewrite : ∑ k ∈ oddP.image g, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) =
        ∑ p ∈ oddP, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      rw [Finset.sum_image hinj]
      refine sum_congr rfl fun p hp => ?_
      have hp_pr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
      have hp_ne2 : p ≠ 2 := (mem_filter.mp hp).2
      rcases hp_pr.odd_of_ne_two hp_ne2 with ⟨k, rfl⟩
      have hk : g (2 * k + 1) = k := by dsimp only [g]; omega
      rw [hk]
      push_cast
      ring
    rw [← hrewrite]
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      (sum_inv_odd_sq_le y)
  by_cases h2 : 2 ∈ primesUpTo y
  · have hpart : primesUpTo y = insert 2 oddP := by
      ext p
      simp only [oddP, mem_insert, mem_filter]
      constructor
      · intro hp
        by_cases hp2 : p = 2
        · exact Or.inl hp2
        · exact Or.inr ⟨hp, hp2⟩
      · rintro (rfl | ⟨hp, _⟩)
        · exact h2
        · exact hp
    rw [hpart, sum_insert (by simp [oddP])]
    norm_num at hodd_le ⊢
    linarith
  · have heq : primesUpTo y = oddP := by
      ext p
      simp only [oddP, mem_filter, iff_self_and]
      intro hp hp2
      exact h2 (hp2 ▸ hp)
    rw [heq]
    linarith

private lemma M_ge_log_log (y : ℕ) (hy : 2 ≤ y) :
    Real.log (Real.log (y : ℝ)) - 1 ≤ M y := by
  have hy_gt1 : (1 : ℝ) < (y : ℝ) := by exact_mod_cast (show 1 < y by omega)
  have hlogy_pos : (0 : ℝ) < Real.log (y : ℝ) := Real.log_pos hy_gt1
  have h1 : Real.log (y : ℝ) ≤ ∏ p ∈ primesUpTo y, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    have hlog_le : Real.log (y : ℝ) ≤ Real.log ((y + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (show y ≤ y + 1 by omega))
    exact le_trans hlog_le (le_trans (log_succ_le_harmonic y) (harmonic_le_euler_prod y))
  have hprod_pos : ∀ p ∈ primesUpTo y, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    have hlt : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact inv_ne_zero (by linarith)
  have h2 : Real.log (Real.log (y : ℝ)) ≤ ∑ p ∈ primesUpTo y, -Real.log (1 - (1 : ℝ) / (p : ℝ)) := by
    have hlog := Real.log_le_log hlogy_pos h1
    rw [Real.log_prod hprod_pos] at hlog
    simpa [Real.log_inv] using hlog
  have h3 : ∑ p ∈ primesUpTo y, -Real.log (1 - (1 : ℝ) / (p : ℝ)) ≤
      M y + 2 * ∑ p ∈ primesUpTo y, (1 : ℝ) / ((p : ℝ) ^ 2) := by
    rw [M, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    have hu_le : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h1mu : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by linarith
    have hlog_le : -Real.log (1 - (1 : ℝ) / (p : ℝ)) ≤
        ((1 : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) := by
      rw [← Real.log_inv]
      have hpos : (0 : ℝ) < (1 - (1 : ℝ) / (p : ℝ))⁻¹ := inv_pos.mpr h1mu
      have hsub := Real.log_le_sub_one_of_pos hpos
      have heq : (1 - (1 : ℝ) / (p : ℝ))⁻¹ - 1 =
          ((1 : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) := by
        have hne : 1 - (1 : ℝ) / (p : ℝ) ≠ 0 := ne_of_gt h1mu
        rw [div_eq_mul_inv, eq_comm]
        calc ((1 : ℝ) / (p : ℝ)) * (1 - (1 : ℝ) / (p : ℝ))⁻¹
            = (1 - (1 - (1 : ℝ) / (p : ℝ))) * (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by ring
          _ = (1 - (1 : ℝ) / (p : ℝ))⁻¹ - 1 := by rw [sub_mul, one_mul, mul_inv_cancel₀ hne]
      linarith
    have hrat : ((1 : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) ≤
        (1 : ℝ) / (p : ℝ) + 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
      rw [div_le_iff₀ h1mu]
      have hsq_pos : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ 2 := by positivity
      have : (1 : ℝ) / ((p : ℝ) ^ 2) = ((1 : ℝ) / (p : ℝ)) ^ 2 := by ring
      rw [this]
      nlinarith
    linarith
  have h4 := sum_inv_prime_sq_le y
  linarith

private lemma prod_primesUpTo_le (n : ℕ) : ∏ p ∈ primesUpTo n, p ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | k
    · simp [primesUpTo]
    · simp [primesUpTo]
    · decide
    · set n := k + 3
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hne : ¬ n.Prime := by
          have h2dvd : 2 ∣ n := ⟨m, by omega⟩
          intro hp
          rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
        have heq : primesUpTo n = primesUpTo (n - 1) := by
          ext p
          simp only [primesUpTo, mem_filter, mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_cases hpn : p = n
            · exfalso; exact hne (hpn ▸ hp)
            · omega
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [heq]
        exact le_trans (ih (n - 1) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      · have hm1 : 1 ≤ m := by omega
        have hsplit : primesUpTo (2 * m + 1) =
            primesUpTo (m + 1) ∪ (primesUpTo (2 * m + 1) \ primesUpTo (m + 1)) := by
          refine (Finset.union_sdiff_of_subset ?_).symm
          intro p hp
          simp only [primesUpTo, mem_filter, mem_Icc] at hp ⊢
          exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
        have hdisj : Disjoint (primesUpTo (m + 1)) (primesUpTo (2 * m + 1) \ primesUpTo (m + 1)) :=
          disjoint_sdiff
        rw [hm, hsplit, Finset.prod_union hdisj]
        have h1 : ∏ p ∈ primesUpTo (m + 1), p ≤ 4 ^ (m + 1) := ih (m + 1) (by omega)
        have h2 : ∏ p ∈ (primesUpTo (2 * m + 1) \ primesUpTo (m + 1)), p ≤ 4 ^ m := by
          have hdvd_each : ∀ p ∈ (primesUpTo (2 * m + 1) \ primesUpTo (m + 1)),
              p ∣ Nat.choose (2 * m + 1) m := by
            intro p hp
            rw [mem_sdiff] at hp
            have hp_pr : p.Prime := (mem_filter.mp hp.1).2
            have hp_le : p ≤ 2 * m + 1 := (mem_Icc.mp (mem_filter.mp hp.1).1).2
            have hp_gt : m + 1 < p := by
              by_contra hle
              push Not at hle
              exact hp.2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.two_le, hle⟩, hp_pr⟩)
            have hfact := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
            rw [show 2 * m + 1 - m = m + 1 by omega] at hfact
            have hp_dvd_top : p ∣ (2 * m + 1).factorial := hp_pr.dvd_factorial.mpr hp_le
            rw [← hfact] at hp_dvd_top
            have hnd1 : ¬ p ∣ m.factorial := by
              rw [hp_pr.dvd_factorial]; omega
            have hnd2 : ¬ p ∣ (m + 1).factorial := by
              rw [hp_pr.dvd_factorial]; omega
            have hcop1 : Nat.Coprime p m.factorial := hp_pr.coprime_iff_not_dvd.mpr hnd1
            have hcop2 : Nat.Coprime p (m + 1).factorial := hp_pr.coprime_iff_not_dvd.mpr hnd2
            have h1 := hcop2.dvd_of_dvd_mul_right hp_dvd_top
            exact hcop1.dvd_of_dvd_mul_right h1
          have hprod_dvd : ∏ p ∈ (primesUpTo (2 * m + 1) \ primesUpTo (m + 1)), p ∣
              Nat.choose (2 * m + 1) m := by
            refine prod_dvd_of_pairwise_coprime _ _ _ ?_ hdvd_each
            intro p hp q hq hpq
            have hp_pr : p.Prime := (mem_filter.mp (mem_sdiff.mp hp).1).2
            have hq_pr : q.Prime := (mem_filter.mp (mem_sdiff.mp hq).1).2
            exact (Nat.coprime_primes hp_pr hq_pr).mpr hpq
          have hchoose_pos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
          have hchoose_le : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
            have hsum := Nat.sum_range_choose (2 * m + 1)
            have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
              have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
              rwa [show 2 * m + 1 - m = m + 1 by omega] at this
            have hpair : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
                ∑ i ∈ range (2 * m + 2), Nat.choose (2 * m + 1) i := by
              have hsub2 : ({m, m + 1} : Finset ℕ) ⊆ range (2 * m + 2) := by
                intro i hi
                simp only [mem_insert, mem_singleton] at hi
                rw [mem_range]; omega
              have hle := Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun i => Nat.choose (2 * m + 1) i) hsub2 (fun _ _ _ => Nat.zero_le _)
              simpa [Finset.sum_pair (by omega : m ≠ m + 1)] using hle
            rw [hsym, hsum] at hpair
            have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
              rw [pow_succ', show (4 : ℕ) ^ m = (2 ^ 2) ^ m by rfl, ← pow_mul]
            omega
          exact le_trans (Nat.le_of_dvd hchoose_pos hprod_dvd) hchoose_le
        calc (∏ p ∈ primesUpTo (m + 1), p) * (∏ p ∈ (primesUpTo (2 * m + 1) \ primesUpTo (m + 1)), p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul h1 h2
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; ring_nf

private lemma sum_log_primesUpTo_le (n : ℕ) :
    ∑ p ∈ primesUpTo n, Real.log (p : ℝ) ≤ 2 * (n : ℝ) := by
  have hpos : ∀ p ∈ primesUpTo n, (p : ℝ) ≠ 0 := by
    intro p hp
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_filter.mp hp).2.pos)
  rw [← Real.log_prod hpos]
  have hprod_pos : (0 : ℝ) < ∏ p ∈ primesUpTo n, (p : ℝ) :=
    prod_pos fun p hp => Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
  have hle : ∏ p ∈ primesUpTo n, (p : ℝ) ≤ (4 : ℝ) ^ n := by
    rw [← Nat.cast_prod]
    exact_mod_cast prod_primesUpTo_le n
  have hlog : Real.log (∏ p ∈ primesUpTo n, (p : ℝ)) ≤ (n : ℝ) * Real.log 4 := by
    calc Real.log (∏ p ∈ primesUpTo n, (p : ℝ))
        ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hprod_pos hle
      _ = (n : ℝ) * Real.log 4 := Real.log_pow 4 n
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    push_cast
    linarith
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

private lemma chebyshev_S_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ primesUpTo n, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + 2 := by
  have hdvd_each : ∀ p ∈ primesUpTo n, p ^ (n / p) ∣ n.factorial := by
    intro p hp
    have hp_pos : 0 < p := (mem_filter.mp hp).2.pos
    have hsub : (Icc 1 (n / p)).image (fun k => k * p) ⊆ Icc 1 n := by
      intro m hm
      rcases mem_image.mp hm with ⟨k, hk, rfl⟩
      rw [mem_Icc] at hk ⊢
      exact ⟨Nat.mul_pos hk.1 hp_pos, (Nat.le_div_iff_mul_le hp_pos).mp hk.2⟩
    have hprod_dvd : ∏ m ∈ (Icc 1 (n / p)).image (fun k => k * p), m ∣ ∏ m ∈ Icc 1 n, m :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hfact : ∏ m ∈ Icc 1 n, m = n.factorial := by
      clear hp hp_pos hsub hprod_dvd hn
      induction n with
      | zero => simp
      | succ k ih =>
        have hs : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
          ext a; simp only [mem_Icc, mem_insert]; omega
        rw [hs, prod_insert (by simp), ih, Nat.factorial_succ]
    rw [hfact, Finset.prod_image (fun _ _ _ _ hab => Nat.eq_of_mul_eq_mul_right hp_pos hab),
      Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel (n / p) 1] at hprod_dvd
    exact dvd_trans (dvd_mul_left _ _) hprod_dvd
  have hprod_dvd : ∏ p ∈ primesUpTo n, p ^ (n / p) ∣ n.factorial := by
    refine prod_dvd_of_pairwise_coprime _ _ _ ?_ hdvd_each
    intro p hp q hq hpq
    have hp_pr := (mem_filter.mp hp).2
    have hq_pr := (mem_filter.mp hq).2
    exact ((Nat.coprime_primes hp_pr hq_pr).mpr hpq).pow _ _
  have hfact_le : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have hprod_le : ∏ p ∈ primesUpTo n, p ^ (n / p) ≤ n ^ n :=
    le_trans (Nat.le_of_dvd (Nat.factorial_pos n) hprod_dvd) hfact_le
  have hprod_pos : (0 : ℝ) < ∏ p ∈ primesUpTo n, ((p : ℝ) ^ (n / p)) :=
    prod_pos fun p hp => pow_pos (Nat.cast_pos.mpr (mem_filter.mp hp).2.pos) _
  have hprod_le_r : ∏ p ∈ primesUpTo n, ((p : ℝ) ^ (n / p)) ≤ (n : ℝ) ^ n := by
    have : (∏ p ∈ primesUpTo n, ((p : ℝ) ^ (n / p))) = ((∏ p ∈ primesUpTo n, p ^ (n / p) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine prod_congr rfl fun p _ => by push_cast; rfl
    rw [this]
    exact_mod_cast hprod_le
  have hlog := Real.log_le_log hprod_pos hprod_le_r
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_filter.mp hp).2.pos))),
    Real.log_pow] at hlog
  simp_rw [Real.log_pow] at hlog
  have hlower : (n : ℝ) * (∑ p ∈ primesUpTo n, Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ primesUpTo n, Real.log (p : ℝ)) ≤
      ∑ p ∈ primesUpTo n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun p hp => ?_
    have hp_pos : 0 < p := (mem_filter.mp hp).2.pos
    have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
    have hdiv : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hlt : (n : ℝ) < ((p * (n / p + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ n hp_pos
      push_cast at hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hp_r]
      linarith
    have heq : (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
        ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hdiv hlogp_nn
  have htheta := sum_log_primesUpTo_le n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  nlinarith

private lemma M_le_log_log (y : ℕ) (hy : 2 ≤ y) :
    M y ≤ Real.log (Real.log (y : ℝ)) + 10 := by
  let S : ℕ → ℝ := fun k => ∑ p ∈ primesUpTo k, Real.log (p : ℝ) / (p : ℝ)
  have hS_step : ∀ k : ℕ, 2 ≤ k →
      S k - S (k - 1) = if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0 := by
    intro k hk
    by_cases hkp : k.Prime
    · have hpart : primesUpTo k = insert k (primesUpTo (k - 1)) := by
        ext p
        simp only [primesUpTo, mem_insert, mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hpk : p = k
          · exact Or.inl hpk
          · exact Or.inr ⟨⟨h1, by omega⟩, hp⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨hk, le_rfl⟩, hkp⟩
          · exact ⟨⟨h1, by omega⟩, hp⟩
      have hnot : k ∉ primesUpTo (k - 1) := by
        simp only [primesUpTo, mem_filter, mem_Icc]; omega
      simp only [S, hpart, sum_insert hnot, hkp, ↓reduceIte]
      ring
    · have heq : primesUpTo k = primesUpTo (k - 1) := by
        ext p
        simp only [primesUpTo, mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          refine ⟨⟨h1, ?_⟩, hp⟩
          by_cases hpk : p = k
          · exact absurd (hpk ▸ hp) hkp
          · omega
        · rintro ⟨⟨h1, h2⟩, hp⟩
          exact ⟨⟨h1, by omega⟩, hp⟩
      simp only [S, heq, hkp, ↓reduceIte, sub_self]
  have hM_eq : M y = ∑ k ∈ Icc 2 y, (S k - S (k - 1)) / Real.log (k : ℝ) := by
    rw [M, primesUpTo, Finset.sum_filter]
    refine sum_congr rfl fun k hk => ?_
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    rw [hS_step k hk2]
    split_ifs with hkp
    · have hlog_pos : 0 < Real.log (k : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < k by omega))
      field_simp [ne_of_gt hlog_pos]
    · simp
  have habel : ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ Icc 2 n, (S k - S (k - 1)) / Real.log (k : ℝ) =
        S n / Real.log (n : ℝ) +
          ∑ k ∈ Icc 2 (n - 1), S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm1 : m = 1
      · subst hm1
        have hS1 : S 1 = 0 := by simp [S, primesUpTo]
        simp [hS1]
      · have hm2 : 2 ≤ m := by omega
        have hs1 : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
          ext a; simp only [mem_Icc, mem_insert]; omega
        have hs2 : Icc 2 m = insert m (Icc 2 (m - 1)) := by
          ext a; simp only [mem_Icc, mem_insert]; omega
        have hnot1 : m + 1 ∉ Icc 2 m := by simp only [mem_Icc]; omega
        have hnot2 : m ∉ Icc 2 (m - 1) := by simp only [mem_Icc]; omega
        rw [hs1, sum_insert hnot1, ih hm2, show m + 1 - 1 = m by omega,
          hs2, sum_insert hnot2]
        ring
  rw [hM_eq, habel y hy]
  have hS_bound : ∀ k : ℕ, 2 ≤ k → S k ≤ Real.log (k : ℝ) + 2 :=
    fun k hk => chebyshev_S_le k (by omega)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_lt : Real.log (2 : ℝ) < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hlogy_ge : Real.log 2 ≤ Real.log (y : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hy)
  have hlogy_pos : (0 : ℝ) < Real.log (y : ℝ) := by linarith
  have hterm1 : S y / Real.log (y : ℝ) ≤ 1 + 2 * (1 / Real.log 2) := by
    have h1 := hS_bound y hy
    have h2 : S y / Real.log (y : ℝ) ≤ (Real.log (y : ℝ) + 2) / Real.log (y : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hlogy_pos)
    have h3 : (Real.log (y : ℝ) + 2) / Real.log (y : ℝ) = 1 + 2 / Real.log (y : ℝ) := by
      field_simp [ne_of_gt hlogy_pos]
    have h4 : 2 / Real.log (y : ℝ) ≤ 2 / Real.log 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hlogy_ge
    have h5 : 2 / Real.log 2 = 2 * (1 / Real.log 2) := by ring
    linarith
  have hsum_le :
      ∑ k ∈ Icc 2 (y - 1), S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Icc 2 (y - 1),
          ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
            2 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
    refine sum_le_sum fun k hk => ?_
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have hlogk_pos : 0 < Real.log (k : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < k + 1 by omega))
    have hlog_mono : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (show k ≤ k + 1 by omega))
    have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
      have : 1 / Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.log (k : ℝ) :=
        one_div_le_one_div_of_le hlogk_pos hlog_mono
      linarith
    have h1 := mul_le_mul_of_nonneg_right (hS_bound k hk2) hdiff_nn
    have hlog_part : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
      have heq : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hlogk_pos, ne_of_gt hlogk1_pos]
      rw [heq]
      have hu_pos : 0 < Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := div_pos hlogk_pos hlogk1_pos
      have hlog_u := Real.log_le_sub_one_of_pos hu_pos
      rw [Real.log_div (ne_of_gt hlogk_pos) (ne_of_gt hlogk1_pos)] at hlog_u
      linarith
    linarith
  have htele1 : ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ Icc 2 (n - 1), (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
        Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm1 : m = 1
      · subst hm1; simp
      · have hm2 : 2 ≤ m := by omega
        rw [show m + 1 - 1 = m by omega]
        have hs : Icc 2 m = insert m (Icc 2 (m - 1)) := by
          ext a; simp only [mem_Icc, mem_insert]; omega
        have hnot : m ∉ Icc 2 (m - 1) := by simp only [mem_Icc]; omega
        rw [hs, sum_insert hnot, ih hm2]
        ring
  have htele2 : ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ Icc 2 (n - 1), (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        1 / Real.log 2 - 1 / Real.log (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm1 : m = 1
      · subst hm1; simp
      · have hm2 : 2 ≤ m := by omega
        rw [show m + 1 - 1 = m by omega]
        have hs : Icc 2 m = insert m (Icc 2 (m - 1)) := by
          ext a; simp only [mem_Icc, mem_insert]; omega
        have hnot : m ∉ Icc 2 (m - 1) := by simp only [mem_Icc]; omega
        rw [hs, sum_insert hnot, ih hm2]
        ring
  rw [sum_add_distrib, ← mul_sum, htele1 y hy, htele2 y hy] at hsum_le
  have hloglog2 : -1 ≤ Real.log (Real.log 2) := by
    have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log 2) :=
      Real.log_le_log (by norm_num) (le_of_lt hlog2_gt)
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    linarith
  have hinv_log2 : 1 / Real.log 2 < 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hinv_logy_nn : 0 ≤ 1 / Real.log (y : ℝ) := by positivity
  linarith

/-! ### Part 4: Turán second moment on `(x, 2x]` and final assembly -/

private def omY (y m : ℕ) : ℕ := ((primesUpTo y).filter (fun p => p ∣ m)).card

private lemma omY_le_om (y m : ℕ) (hm : m ≠ 0) : omY y m ≤ m.primeFactors.card := by
  refine card_le_card fun p hp => ?_
  rw [mem_filter] at hp
  exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp.1).2, hp.2, hm⟩

private lemma om_le_omY_add_two (x m : ℕ) (hx : 1000 ≤ x) (hm : m ∈ Ioc x (2 * x)) :
    m.primeFactors.card ≤ omY x.sqrt m + 2 := by
  set y := x.sqrt
  have hm_pos : 0 < m := by have := (mem_Ioc.mp hm).1; omega
  have hm_ne0 : m ≠ 0 := Nat.ne_of_gt hm_pos
  have hm_le : m ≤ 2 * x := (mem_Ioc.mp hm).2
  let small := m.primeFactors.filter (fun p => p ≤ y)
  let big := m.primeFactors.filter (fun p => y < p)
  have hsmall_eq : small = (primesUpTo y).filter (fun p => p ∣ m) := by
    ext p
    simp only [small, primesUpTo, mem_filter, mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hdvd, _⟩, hle⟩
      exact ⟨⟨⟨hp.two_le, hle⟩, hp⟩, hdvd⟩
    · rintro ⟨⟨⟨_, hle⟩, hp⟩, hdvd⟩
      exact ⟨⟨hp, hdvd, hm_ne0⟩, hle⟩
  have hsplit : m.primeFactors.card = small.card + big.card := by
    have hu : m.primeFactors = small ∪ big := by
      ext p
      simp only [small, big, mem_union, mem_filter]
      constructor
      · intro hp
        by_cases hpy : p ≤ y
        · exact Or.inl ⟨hp, hpy⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hd : Disjoint small big := by
      rw [disjoint_left]
      intro p hp1 hp2
      have := (mem_filter.mp hp1).2
      have := (mem_filter.mp hp2).2
      omega
    rw [hu, card_union_of_disjoint hd]
  have hbig_le : big.card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hy_ge : 31 ≤ y := Nat.le_sqrt.mpr (by omega)
    have hprod_ge : (y + 1) ^ 3 ≤ ∏ p ∈ big, p := by
      have h1 : (y + 1) ^ 3 ≤ (y + 1) ^ big.card := Nat.pow_le_pow_right (by omega) hgt
      have h2 : (y + 1) ^ big.card ≤ ∏ p ∈ big, p := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod' fun p hp => by have := (mem_filter.mp hp).2; omega
      exact le_trans h1 h2
    have hprod_dvd : ∏ p ∈ big, p ∣ m := by
      refine prod_dvd_of_pairwise_coprime _ _ _ ?_
        (fun p hp => Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)
      intro p hp q hq hpq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
        (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mpr hpq
    have hprod_le : ∏ p ∈ big, p ≤ 2 * x := le_trans (Nat.le_of_dvd hm_pos hprod_dvd) hm_le
    have hx_lt : x < (y + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt x
      simpa [pow_two] using this
    have hcube : 2 * x < (y + 1) ^ 3 := by
      have : (y + 1) ^ 3 = (y + 1) * (y + 1) ^ 2 := by ring
      nlinarith
    omega
  rw [hsplit, hsmall_eq]
  exact Nat.add_le_add_left hbig_le _

private lemma turan_second_moment (x : ℕ) (hx : 1000 ≤ x) :
    ∑ m ∈ Ioc x (2 * x), ((omY x.sqrt m : ℝ) - M x.sqrt) ^ 2 ≤
      (x : ℝ) * (M x.sqrt + 4) := by
  set y := x.sqrt
  set P := primesUpTo y
  set I := Ioc x (2 * x)
  have hI_card : I.card = x := by rw [Nat.card_Ioc]; omega
  have hP_card : (P.card : ℝ) ≤ (y : ℝ) := by
    have : P.card ≤ y := le_trans (card_filter_le _ _) (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hM_nn : 0 ≤ M y := sum_nonneg fun p _ => by positivity
  have hM_le_y : M y ≤ (y : ℝ) := by
    have h1 : M y ≤ ∑ _p ∈ P, (1 : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_le
      exact div_le_one_of_le₀ hp1 (by linarith)
    rw [sum_const, nsmul_eq_mul, mul_one] at h1
    exact le_trans h1 hP_card
  have hy_sq : (y : ℝ) ^ 2 ≤ (x : ℝ) := by
    have : y ^ 2 ≤ x := by simpa [pow_two] using Nat.sqrt_le x
    exact_mod_cast this
  have hy_le_x : (y : ℝ) ≤ (x : ℝ) := by
    have : y ≤ x := Nat.sqrt_le_self x
    exact_mod_cast this
  have homY_eq : ∀ m : ℕ, (omY y m : ℝ) = ∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0) := by
    intro m
    rw [omY, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun p _ => by split_ifs <;> simp
  have hfirst_eq : ∑ m ∈ I, (omY y m : ℝ) =
      ∑ p ∈ P, ((I.filter (fun m => p ∣ m)).card : ℝ) := by
    simp_rw [homY_eq]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun m _ => by split_ifs <;> simp
  have hfirst_ge : (x : ℝ) * M y - (y : ℝ) ≤ ∑ m ∈ I, (omY y m : ℝ) := by
    rw [hfirst_eq]
    have h1 : ∑ p ∈ P, ((x : ℝ) / (p : ℝ) - 1) ≤
        ∑ p ∈ P, ((I.filter (fun m => p ∣ m)).card : ℝ) :=
      sum_le_sum fun p hp => card_filter_dvd_Ioc_ge x p (mem_filter.mp hp).2.pos
    have h2 : ∑ p ∈ P, ((x : ℝ) / (p : ℝ) - 1) = (x : ℝ) * M y - (P.card : ℝ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, M, mul_sum]
      congr 1
      refine sum_congr rfl fun p _ => by ring
    linarith
  have hsecond_le : ∑ m ∈ I, (omY y m : ℝ) ^ 2 ≤
      (x : ℝ) * M y + (y : ℝ) + (x : ℝ) * (M y) ^ 2 + (y : ℝ) ^ 2 := by
    have hexpand : ∑ m ∈ I, (omY y m : ℝ) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P,
          ((I.filter (fun m => p ∣ m ∧ q ∣ m)).card : ℝ) := by
      have hsq : ∀ m : ℕ, (omY y m : ℝ) ^ 2 =
          ∑ p ∈ P, ∑ q ∈ P, (if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0) := by
        intro m
        rw [homY_eq m, pow_two, sum_mul_sum]
        refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
        by_cases hp : p ∣ m <;> by_cases hq : q ∣ m <;> simp [hp, hq]
      simp_rw [hsq]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun m _ => by split_ifs <;> simp
    rw [hexpand]
    have hinner : ∀ p ∈ P,
        ∑ q ∈ P, ((I.filter (fun m => p ∣ m ∧ q ∣ m)).card : ℝ) ≤
          ((x : ℝ) / (p : ℝ) + 1) +
            ∑ q ∈ P, ((x : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) := by
      intro p hp
      have hp_pr := (mem_filter.mp hp).2
      have hsplit : ∑ q ∈ P, ((I.filter (fun m => p ∣ m ∧ q ∣ m)).card : ℝ) =
          ((I.filter (fun m => p ∣ m)).card : ℝ) +
            ∑ q ∈ P.erase p, ((I.filter (fun m => p ∣ m ∧ q ∣ m)).card : ℝ) := by
        rw [← add_sum_erase _ _ hp]
        congr 1
        congr 2
        ext m; simp
      rw [hsplit]
      have hdiag : ((I.filter (fun m => p ∣ m)).card : ℝ) ≤ (x : ℝ) / (p : ℝ) + 1 :=
        card_filter_dvd_Ioc_le x p hp_pr.pos
      have hoff : ∑ q ∈ P.erase p, ((I.filter (fun m => p ∣ m ∧ q ∣ m)).card : ℝ) ≤
          ∑ q ∈ P, ((x : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) := by
        have h1 : ∑ q ∈ P.erase p, ((I.filter (fun m => p ∣ m ∧ q ∣ m)).card : ℝ) ≤
            ∑ q ∈ P.erase p, ((x : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) := by
          refine sum_le_sum fun q hq => ?_
          have hqp : q ≠ p := (mem_erase.mp hq).1
          have hq_pr := (mem_filter.mp (mem_erase.mp hq).2).2
          have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hqp.symm
          have hfilt : I.filter (fun m => p ∣ m ∧ q ∣ m) = I.filter (fun m => p * q ∣ m) := by
            ext m
            simp only [mem_filter, and_congr_right_iff]
            intro _
            exact ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
              fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩
          rw [hfilt]
          have := card_filter_dvd_Ioc_le x (p * q) (Nat.mul_pos hp_pr.pos hq_pr.pos)
          push_cast at this
          exact this
        exact le_trans h1 (Finset.sum_le_sum_of_subset_of_nonneg (erase_subset p P)
          fun q _ _ => by positivity)
      linarith
    have hsum_all := sum_le_sum hinner
    rw [sum_add_distrib] at hsum_all
    have hpart1 : ∑ p ∈ P, ((x : ℝ) / (p : ℝ) + 1) ≤ (x : ℝ) * M y + (y : ℝ) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, M, mul_sum]
      have : ∑ p ∈ P, (x : ℝ) / (p : ℝ) = ∑ p ∈ P, (x : ℝ) * (1 / (p : ℝ)) :=
        sum_congr rfl fun p _ => by ring
      linarith
    have hpart2 : ∑ p ∈ P, ∑ q ∈ P, ((x : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) ≤
        (x : ℝ) * (M y) ^ 2 + (y : ℝ) ^ 2 := by
      have heq : ∑ p ∈ P, ∑ q ∈ P, ((x : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) =
          (x : ℝ) * (M y) ^ 2 + (P.card : ℝ) ^ 2 := by
        simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
        rw [← pow_two]
        congr 1
        rw [M, pow_two, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun q _ => by ring
      rw [heq]
      have : (P.card : ℝ) ^ 2 ≤ (y : ℝ) ^ 2 := by nlinarith
      linarith
    linarith
  have hexp_var : ∑ m ∈ I, ((omY y m : ℝ) - M y) ^ 2 =
      (∑ m ∈ I, (omY y m : ℝ) ^ 2) - 2 * M y * (∑ m ∈ I, (omY y m : ℝ)) +
        (x : ℝ) * (M y) ^ 2 := by
    have hsub : ∀ m : ℕ, ((omY y m : ℝ) - M y) ^ 2 =
        (omY y m : ℝ) ^ 2 - 2 * M y * (omY y m : ℝ) + (M y) ^ 2 := fun m => by ring
    simp_rw [hsub, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, hI_card, nsmul_eq_mul]
  rw [hexp_var]
  have h1 : 2 * M y * ((x : ℝ) * M y - (y : ℝ)) ≤ 2 * M y * (∑ m ∈ I, (omY y m : ℝ)) :=
    mul_le_mul_of_nonneg_left hfirst_ge (by linarith)
  have h2 : 2 * (y : ℝ) * M y ≤ 2 * (x : ℝ) := by
    have : (y : ℝ) * M y ≤ (y : ℝ) ^ 2 := by nlinarith
    linarith
  nlinarith

end Helpers

theorem OMA.solution : OMA.R_oeis_a337455_R2.H1 := by
  classical
  unfold OMA.R_oeis_a337455_R2.H1
  refine ⟨40, 10, 1000, fun x hx => ?_⟩
  let om := fun n : ℕ => n.primeFactors.card
  let output := fun n : ℕ => n + ArithmeticFunction.cardFactors n
  let center := fun x : ℕ => ⌊Real.log (Real.log x)⌋₊
  let rad := fun x A : ℕ => A * ((center x).sqrt + 1)
  let levels := fun x A : ℕ => Finset.Icc (center x - rad x A) (center x + rad x A)
  let good := fun x A : ℕ =>
    (Finset.Ioc x (2 * x)).filter
      (fun m => Odd m ∧ ArithmeticFunction.cardFactors m = om m ∧
        om m ∈ levels x A ∧ output m ≤ 4 * x)
  change x ≤ 10 * (good x 40).card
  set y := x.sqrt
  have hy_ge : 31 ≤ y := Nat.le_sqrt.mpr (by omega)
  have hy2 : 2 ≤ y := by omega
  have hlogx_gt1 : 1 < Real.log (x : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have he := Real.exp_one_lt_d9
    have hx_r : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    linarith
  have hloglogx_nn : 0 ≤ Real.log (Real.log (x : ℝ)) := Real.log_nonneg (le_of_lt hlogx_gt1)
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hloglog_le : Real.log (Real.log (y : ℝ)) ≤ Real.log (Real.log (x : ℝ)) :=
    Real.log_le_log hlogy_pos
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.sqrt_le_self x))
  have hloglog_ge : Real.log (Real.log (x : ℝ)) - 2 ≤ Real.log (Real.log (y : ℝ)) := by
    have hx_le_y3 : x ≤ y ^ 3 := by
      have h1 : x < (y + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt x
      have h2 : (y + 1) ^ 2 ≤ y ^ 3 := by nlinarith
      omega
    have hlogx_le : Real.log (x : ℝ) ≤ 3 * Real.log (y : ℝ) := by
      calc Real.log (x : ℝ)
          ≤ Real.log ((y : ℝ) ^ 3) := Real.log_le_log (by positivity) (by exact_mod_cast hx_le_y3)
        _ = 3 * Real.log (y : ℝ) := by rw [Real.log_pow]; norm_num
    have hll : Real.log (Real.log (x : ℝ)) ≤ Real.log (3 * Real.log (y : ℝ)) :=
      Real.log_le_log (by linarith) hlogx_le
    rw [Real.log_mul (by norm_num) (ne_of_gt hlogy_pos)] at hll
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    linarith
  have hM_upper : M y ≤ (center x : ℝ) + 11 := by
    have h1 := M_le_log_log y hy2
    have h2 : Real.log (Real.log (x : ℝ)) - 1 < (center x : ℝ) := by
      have := Nat.lt_floor_add_one (Real.log (Real.log (x : ℝ)))
      linarith
    linarith
  have hM_lower : (center x : ℝ) - 3 ≤ M y := by
    have h1 := M_ge_log_log y hy2
    have h2 : (center x : ℝ) ≤ Real.log (Real.log (x : ℝ)) :=
      Nat.floor_le hloglogx_nn
    linarith
  set r : ℕ := (center x).sqrt + 1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hc_lt_r2 : (center x : ℝ) + 1 ≤ (r : ℝ) ^ 2 := by
    have hnat : center x + 1 ≤ r ^ 2 := by
      have := Nat.lt_succ_sqrt (center x)
      have : center x < r ^ 2 := by simpa [r, pow_two] using this
      omega
    exact_mod_cast hnat
  let bad := (Finset.Ioc x (2 * x)).filter (fun m => ¬ (om m ∈ levels x 40))
  have hbad_le : (bad.card : ℝ) ≤ (x : ℝ) / 10 := by
    have hmarkov : (bad.card : ℝ) * (729 * (r : ℝ) ^ 2) ≤
        ∑ m ∈ Finset.Ioc x (2 * x), ((omY y m : ℝ) - M y) ^ 2 := by
      have hterm : ∀ m ∈ bad, 729 * (r : ℝ) ^ 2 ≤ ((omY y m : ℝ) - M y) ^ 2 := by
        intro m hm
        have hm_ioc : m ∈ Finset.Ioc x (2 * x) := (Finset.mem_filter.mp hm).1
        have hm_not : ¬ (om m ∈ levels x 40) := (Finset.mem_filter.mp hm).2
        have hm_ne0 : m ≠ 0 := by have := (Finset.mem_Ioc.mp hm_ioc).1; omega
        have hom1 : (omY y m : ℝ) ≤ (om m : ℝ) := by exact_mod_cast omY_le_om y m hm_ne0
        have hom2 : (om m : ℝ) ≤ (omY y m : ℝ) + 2 := by exact_mod_cast om_le_omY_add_two x m hx hm_ioc
        have hrad_eq : rad x 40 = 40 * r := rfl
        have hdist : 40 * (r : ℝ) < |(om m : ℝ) - (center x : ℝ)| := by
          simp only [levels, Finset.mem_Icc, not_and_or, not_le, hrad_eq] at hm_not
          rcases hm_not with hlt | hgt
          · have hnat : om m + 40 * r < center x := by omega
            have hr_cast : (om m : ℝ) + 40 * (r : ℝ) < (center x : ℝ) := by exact_mod_cast hnat
            rw [abs_of_neg (by linarith)]
            linarith
          · have hr_cast : (center x : ℝ) + 40 * (r : ℝ) < (om m : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]
            linarith
        have hdist2 : 27 * (r : ℝ) ≤ |(omY y m : ℝ) - M y| := by
          rcases le_or_gt 0 ((om m : ℝ) - (center x : ℝ)) with hnn | hneg
          · rw [abs_of_nonneg hnn] at hdist
            have hge : 27 * (r : ℝ) ≤ (omY y m : ℝ) - M y := by linarith
            exact le_trans hge (le_abs_self _)
          · rw [abs_of_neg hneg] at hdist
            have hge : 27 * (r : ℝ) ≤ M y - (omY y m : ℝ) := by linarith
            rw [abs_sub_comm]
            exact le_trans hge (le_abs_self _)
        have hsq := sq_le_sq' (by linarith) hdist2
        have : (27 * (r : ℝ)) ^ 2 = 729 * (r : ℝ) ^ 2 := by ring
        nlinarith [sq_abs ((omY y m : ℝ) - M y)]
      calc (bad.card : ℝ) * (729 * (r : ℝ) ^ 2)
          = ∑ _m ∈ bad, (729 * (r : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ bad, ((omY y m : ℝ) - M y) ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ∑ m ∈ Finset.Ioc x (2 * x), ((omY y m : ℝ) - M y) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
    have hturan := turan_second_moment x hx
    have hM_bound : M y + 4 ≤ 15 * (r : ℝ) ^ 2 := by linarith
    have hx_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    have hcomb : (bad.card : ℝ) * (729 * (r : ℝ) ^ 2) ≤ (x : ℝ) * (15 * (r : ℝ) ^ 2) :=
      le_trans hmarkov (le_trans hturan (mul_le_mul_of_nonneg_left hM_bound hx_nn))
    have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := sq_pos_of_pos hr_pos
    nlinarith
  let oddSqf := (Finset.Ioc x (2 * x)).filter (fun m => Odd m ∧ Squarefree m)
  have hsub : oddSqf ⊆ good x 40 ∪ bad := by
    intro m hm
    rw [Finset.mem_union]
    have hm_ioc : m ∈ Finset.Ioc x (2 * x) := (Finset.mem_filter.mp hm).1
    have hm_odd : Odd m := (Finset.mem_filter.mp hm).2.1
    have hm_sqf : Squarefree m := (Finset.mem_filter.mp hm).2.2
    have hm_ne0 : m ≠ 0 := by have := (Finset.mem_Ioc.mp hm_ioc).1; omega
    have hm_le : m ≤ 2 * x := (Finset.mem_Ioc.mp hm_ioc).2
    by_cases hlev : om m ∈ levels x 40
    · left
      refine Finset.mem_filter.mpr ⟨hm_ioc, hm_odd,
        cardFactors_eq_primeFactors_card_of_squarefree hm_ne0 hm_sqf, hlev, ?_⟩
      have := cardFactors_le_self m
      dsimp only [output]
      omega
    · right
      exact Finset.mem_filter.mpr ⟨hm_ioc, hlev⟩
  have hcard_le : (oddSqf.card : ℝ) ≤ ((good x 40).card : ℝ) + (bad.card : ℝ) := by
    have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    exact_mod_cast this
  have hoddSqf_ge := card_odd_squarefree_Ioc_ge x hx
  have hfinal_r : (x : ℝ) ≤ 10 * ((good x 40).card : ℝ) := by linarith
  exact_mod_cast hfinal_r
