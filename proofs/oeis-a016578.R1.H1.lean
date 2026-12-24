-- Credit: @GusEllerm
import OMAReductions.R_oeis_a016578_R1
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace OMA.P_oeis_a016578_R1_H1

open Finset Filter

private def pi (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter Nat.Prime).card

private def innerCnt (q : ℕ) : ℕ :=
  ((Finset.range (Nat.sqrt (q ^ 3) + 1)).filter (fun p => p.Prime ∧ q ∣ p - 1)).card

private def smallQ (x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q ^ 3 ≤ x ^ 2)

private lemma exists_prime_recip_sum_ge (C : ℝ) :
    ∃ R : ℕ, C ≤ ∑ r ∈ (Finset.range (R + 1)).filter Nat.Prime, (1 : ℝ) / r := by
  by_contra h
  push Not at h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := max C 0)
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n) ?_
  intro n
  have hsum : ∑ i ∈ Finset.range n,
      Set.indicator {p | p.Prime} (fun k : ℕ => (1 : ℝ) / k) i =
      ∑ r ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / r := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.Prime <;> simp [Set.indicator, hi]
  rw [hsum]
  have hsub : (Finset.range n).filter Nat.Prime ⊆ (Finset.range (n + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ n))
  have hle : ∑ r ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / r ≤
      ∑ r ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  exact le_trans hle (le_trans (le_of_lt (h n)) (le_max_left _ _))

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hs]

private lemma totient_primorial_div_le_exp (R : ℕ) :
    (Nat.totient (primorial R) : ℝ) / (primorial R : ℝ) ≤
      Real.exp (- ∑ p ∈ (Finset.range (R + 1)).filter Nat.Prime, (1 : ℝ) / p) := by
  let S := (Finset.range (R + 1)).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hPeq : primorial R = ∏ p ∈ S, p := rfl
  rw [hPeq, totient_prod_primes S hS]
  push_cast
  rw [← Finset.prod_div_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod ?_ ?_
  · intro p hp
    have hp2 : 2 ≤ p := (hS p hp).two_le
    have hpos : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by positivity
    have hden : (0 : ℝ) ≤ (p : ℝ) := by positivity
    exact div_nonneg hpos hden
  · intro p hp
    have hp2 : 2 ≤ p := (hS p hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have heq : ((p - 1 : ℕ) : ℝ) / (p : ℝ) = -(1 / (p : ℝ)) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      field_simp [hp0]
      ring
    rw [heq]
    exact Real.add_one_le_exp (-(1 / (p : ℝ)))

private lemma exists_primorial_ratio_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, (Nat.totient (primorial R) : ℝ) / (primorial R : ℝ) < δ := by
  obtain ⟨R, hR⟩ := exists_prime_recip_sum_ge (-Real.log δ + 1)
  refine ⟨R, lt_of_le_of_lt (totient_primorial_div_le_exp R) ?_⟩
  have hlt : - ∑ p ∈ (Finset.range (R + 1)).filter Nat.Prime, (1 : ℝ) / p < Real.log δ := by
    linarith
  calc
    Real.exp (- ∑ p ∈ (Finset.range (R + 1)).filter Nat.Prime, (1 : ℝ) / p)
        < Real.exp (Real.log δ) := Real.exp_lt_exp.mpr hlt
    _ = δ := Real.exp_log hδ

private lemma innerCnt_sieve_le (P q : ℕ) (hP : 0 < P) (hq : q.Prime) (hPq : P < q) :
    innerCnt q ≤ (Nat.sqrt q / P + 1) * Nat.totient P := by
  have hcopq : Nat.Coprime q P :=
    hq.coprime_iff_not_dvd.mpr fun hd => not_le_of_gt hPq (Nat.le_of_dvd hP hd)
  let K := Nat.sqrt q / P + 1
  let A := (Finset.range (Nat.sqrt (q ^ 3) + 1)).filter (fun p => p.Prime ∧ q ∣ p - 1)
  let B := Finset.range K ×ˢ ((Finset.range P).filter (fun t => Nat.Coprime t P))
  have hcardB : B.card = K * Nat.totient P := by
    rw [Finset.card_product, Finset.card_range]
    congr 1
    rw [Nat.totient]
    refine congrArg Finset.card (Finset.filter_congr fun t _ => Nat.coprime_comm)
  rw [← hcardB]
  unfold innerCnt
  refine Finset.card_le_card_of_injOn (fun p => ((p - 1) / q / P, p % P)) ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpr, hpp, hqdvd⟩
    have hple : p ≤ Nat.sqrt (q ^ 3) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr)
    have hp2 : 2 ≤ p := hpp.two_le
    set m := (p - 1) / q
    have hmq : m * q = p - 1 := Nat.div_mul_cancel hqdvd
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm_zero : m = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hm0)
      rw [hm_zero, zero_mul] at hmq
      omega
    have hq_pos : 0 < q := hq.pos
    have hmq_le : m * q ≤ Nat.sqrt (q ^ 3) := by omega
    have hm_sq : m ^ 2 ≤ q := by
      have hsq : (m * q) ^ 2 ≤ q ^ 3 := by
        calc
          (m * q) ^ 2 ≤ (Nat.sqrt (q ^ 3)) ^ 2 := Nat.pow_le_pow_left hmq_le 2
          _ ≤ q ^ 3 := Nat.sqrt_le' (q ^ 3)
      have hq2 : 0 < q ^ 2 := by positivity
      have hmul : m ^ 2 * q ^ 2 ≤ q * q ^ 2 := by
        calc
          m ^ 2 * q ^ 2 = (m * q) ^ 2 := by ring
          _ ≤ q ^ 3 := hsq
          _ = q * q ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right hmul hq2
    have hm_le : m ≤ Nat.sqrt q := Nat.le_sqrt'.mpr hm_sq
    have hdiv_lt : m / P < K := Nat.lt_succ_of_le (Nat.div_le_div_right hm_le)
    have hqp : q < p := by
      have : 1 * q ≤ m * q := Nat.mul_le_mul_right q hm1
      omega
    have hPp : P < p := lt_trans hPq hqp
    have hcop_pP : Nat.Coprime p P :=
      hpp.coprime_iff_not_dvd.mpr fun hd => not_le_of_gt hPp (Nat.le_of_dvd hP hd)
    have hcop_mod : Nat.Coprime (p % P) P := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hcop_pP
      exact hcop_pP
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hdiv_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hP), hcop_mod⟩⟩
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_filter.mp hp1 with ⟨_, hpp1, hq1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨_, hpp2, hq2⟩
    set m1 := (p1 - 1) / q
    set m2 := (p2 - 1) / q
    have hdiv_eq : m1 / P = m2 / P := congrArg Prod.fst heq
    have hmod_eq : p1 % P = p2 % P := congrArg Prod.snd heq
    have hp1_eq : m1 * q + 1 = p1 := by
      have h : m1 * q = p1 - 1 := Nat.div_mul_cancel hq1
      have h2 := hpp1.two_le
      omega
    have hp2_eq : m2 * q + 1 = p2 := by
      have h : m2 * q = p2 - 1 := Nat.div_mul_cancel hq2
      have h2 := hpp2.two_le
      omega
    have hz1 : ((m1 : ZMod P) * (q : ZMod P) + 1) = (p1 : ZMod P) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod P) hp1_eq
    have hz2 : ((m2 : ZMod P) * (q : ZMod P) + 1) = (p2 : ZMod P) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod P) hp2_eq
    have hpz : (p1 : ZMod P) = (p2 : ZMod P) :=
      (ZMod.natCast_eq_natCast_iff' p1 p2 P).mpr hmod_eq
    have hmulz : (m1 : ZMod P) * (q : ZMod P) = (m2 : ZMod P) * (q : ZMod P) := by
      have : (m1 : ZMod P) * (q : ZMod P) + 1 = (m2 : ZMod P) * (q : ZMod P) + 1 := by
        rw [hz1, hz2, hpz]
      exact add_right_cancel this
    have : NeZero P := ⟨Nat.ne_of_gt hP⟩
    have hu : IsUnit (q : ZMod P) := (ZMod.isUnit_iff_coprime q P).mpr hcopq
    have hmz : (m1 : ZMod P) = (m2 : ZMod P) := hu.mul_right_cancel hmulz
    have hm_mod : m1 % P = m2 % P := (ZMod.natCast_eq_natCast_iff' m1 m2 P).mp hmz
    have hm_eq : m1 = m2 := by
      rw [← Nat.div_add_mod m1 P, ← Nat.div_add_mod m2 P, hdiv_eq, hm_mod]
    rw [← hp1_eq, ← hp2_eq, hm_eq]

private lemma pi_lower_bound (n : ℕ) (hn : 8 ≤ n) :
    n ≤ 4 * (Nat.log 2 n + 1) * pi n := by
  let m := n / 2
  have hm_pos : 0 < m := by omega
  have h2m_le : 2 * m ≤ n := by omega
  have hn1_le : n - 1 ≤ 2 * m := by omega
  have hcb : 4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m :=
    Nat.four_pow_le_two_mul_add_one_mul_central_binom m
  have hcb_pos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  have hcb_le_pow : Nat.choose (2 * m) m ≤ n ^ pi n := by
    have hprod : ∏ p ∈ (Nat.choose (2 * m) m).primeFactors,
        p ^ (Nat.choose (2 * m) m).factorization p = Nat.choose (2 * m) m :=
      Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hcb_pos)
    have hsub : (Nat.choose (2 * m) m).primeFactors ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ Nat.choose (2 * m) m := Nat.dvd_of_mem_primeFactors hp
      have hfact_pos : 1 ≤ (Nat.choose (2 * m) m).factorization p :=
        Nat.Prime.factorization_pos_of_dvd hpp (Nat.ne_of_gt hcb_pos) hpdvd
      have hple : p ≤ 2 * m := by
        calc
          p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (Nat.choose (2 * m) m).factorization p :=
            Nat.pow_le_pow_right hpp.pos hfact_pos
          _ ≤ 2 * m := Nat.pow_factorization_choose_le (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
    calc
      Nat.choose (2 * m) m
          = ∏ p ∈ (Nat.choose (2 * m) m).primeFactors,
              p ^ (Nat.choose (2 * m) m).factorization p := hprod.symm
      _ ≤ ∏ _p ∈ (Nat.choose (2 * m) m).primeFactors, n := by
            refine Finset.prod_le_prod' fun p _ =>
              le_trans (Nat.pow_factorization_choose_le (by omega)) h2m_le
      _ = n ^ (Nat.choose (2 * m) m).primeFactors.card := Finset.prod_const n
      _ ≤ n ^ pi n := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
  have hlog_ub : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) :=
    Nat.lt_pow_succ_log_self (by decide) n
  have hn_ub : n ≤ 2 ^ (Nat.log 2 n + 1) := by omega
  have h2pow : 2 ^ (n - 1) ≤ 2 ^ ((Nat.log 2 n + 1) * (pi n + 1)) := by
    calc
      2 ^ (n - 1) ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) hn1_le
      _ = 4 ^ m := by rw [pow_mul]; norm_num
      _ ≤ (2 * m + 1) * Nat.choose (2 * m) m := hcb
      _ ≤ (n + 1) * n ^ pi n := Nat.mul_le_mul (by omega) hcb_le_pow
      _ ≤ 2 ^ (Nat.log 2 n + 1) * (2 ^ (Nat.log 2 n + 1)) ^ pi n :=
            Nat.mul_le_mul hlog_ub (Nat.pow_le_pow_left hn_ub _)
      _ = 2 ^ ((Nat.log 2 n + 1) * (pi n + 1)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            ring
  have hlin : n - 1 ≤ (Nat.log 2 n + 1) * (pi n + 1) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow
  have hpi_pos : 1 ≤ pi n := by
    have h2mem : 2 ∈ (Finset.range (n + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    exact Finset.card_pos.mpr ⟨2, h2mem⟩
  have h1 : pi n + 1 ≤ 2 * pi n := by omega
  have h2 : n ≤ 2 * (n - 1) := by omega
  calc
    n ≤ 2 * (n - 1) := h2
    _ ≤ 2 * ((Nat.log 2 n + 1) * (pi n + 1)) := Nat.mul_le_mul_left 2 hlin
    _ ≤ 2 * ((Nat.log 2 n + 1) * (2 * pi n)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h1)
    _ = 4 * (Nat.log 2 n + 1) * pi n := by ring

private lemma pi_upper_bound (y : ℕ) (hy : 16 ≤ y) :
    pi y * (Nat.log 2 y / 2) ≤ 3 * y := by
  let a := Nat.sqrt y
  let k := Nat.log 2 y / 2
  have ha_ge : 2 ^ k ≤ a := by
    refine Nat.le_sqrt'.mpr ?_
    calc
      (2 ^ k) ^ 2 = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ Nat.log 2 y := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ y := Nat.pow_log_le_self 2 (by omega)
  let S_all := (Finset.range (y + 1)).filter Nat.Prime
  let S_hi := S_all.filter (fun p => a < p)
  let S_lo := S_all.filter (fun p => p ≤ a)
  have hpart : pi y = S_hi.card + S_lo.card := by
    have hdisj : Disjoint S_hi S_lo := by
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    have hunion : S_hi ∪ S_lo = S_all := by
      ext p
      simp only [S_hi, S_lo, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hp : a < p
        · exact Or.inl ⟨h, hp⟩
        · exact Or.inr ⟨h, by omega⟩
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hcard
    exact hcard
  have hlo_le : S_lo.card ≤ a := by
    have hsub : S_lo ⊆ Finset.Icc 2 a := by
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have hpp := (Finset.mem_filter.mp h1.1).2
      exact Finset.mem_Icc.mpr ⟨hpp.two_le, h1.2⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  have hhi_pow : (2 ^ k) ^ S_hi.card ≤ 2 ^ (2 * y) := by
    have hsub : S_hi ⊆ S_all := Finset.filter_subset _ _
    have hprod_le : (2 ^ k) ^ S_hi.card ≤ ∏ p ∈ S_hi, p := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod' fun p hp => ?_
      have hpa : a < p := (Finset.mem_filter.mp hp).2
      omega
    have hprod_all : ∏ p ∈ S_hi, p ≤ primorial y := by
      change ∏ p ∈ S_hi, p ≤ ∏ p ∈ S_all, p
      exact Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
        (Finset.mem_filter.mp hp).2.one_le
    calc
      (2 ^ k) ^ S_hi.card ≤ ∏ p ∈ S_hi, p := hprod_le
      _ ≤ primorial y := hprod_all
      _ ≤ 4 ^ y := primorial_le_four_pow y
      _ = 2 ^ (2 * y) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hhi_lin : k * S_hi.card ≤ 2 * y := by
    rw [← pow_mul] at hhi_pow
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hhi_pow
  have hk_le_a : k ≤ a := le_trans (Nat.lt_two_pow_self.le) ha_ge
  have hka_le : k * a ≤ y := by
    calc
      k * a ≤ a * a := Nat.mul_le_mul_right a hk_le_a
      _ ≤ y := Nat.sqrt_le y
  have hlo_lin : k * S_lo.card ≤ y := le_trans (Nat.mul_le_mul_left k hlo_le) hka_le
  change pi y * k ≤ 3 * y
  rw [hpart, Nat.add_mul]
  linarith

private noncomputable def cubeRootFloor (x : ℕ) : ℕ :=
  Nat.find (⟨x, by rw [show (x + 1) ^ 3 = x ^ 3 + 3 * x ^ 2 + 3 * x + 1 by ring]; omega⟩ :
    ∃ m : ℕ, x ^ 2 < (m + 1) ^ 3)

private lemma cubeRootFloor_cube_le (x : ℕ) : (cubeRootFloor x) ^ 3 ≤ x ^ 2 := by
  unfold cubeRootFloor
  generalize_proofs hex
  cases hm : Nat.find hex with
  | zero => simp
  | succ k =>
    have hlt : k < Nat.find hex := by omega
    have hnot := Nat.find_min hex hlt
    omega

private lemma lt_cubeRootFloor_succ_cube (x : ℕ) : x ^ 2 < (cubeRootFloor x + 1) ^ 3 := by
  unfold cubeRootFloor
  generalize_proofs hex
  exact Nat.find_spec hex

private lemma cubeRootFloor_mul_sqrt_le (x : ℕ) :
    cubeRootFloor x * Nat.sqrt (cubeRootFloor x) ≤ x := by
  set M := cubeRootFloor x
  have hsq : (M * Nat.sqrt M) ^ 2 ≤ x ^ 2 := by
    calc
      (M * Nat.sqrt M) ^ 2 = M ^ 2 * (Nat.sqrt M) ^ 2 := by ring
      _ ≤ M ^ 2 * M := Nat.mul_le_mul_left _ (Nat.sqrt_le' M)
      _ = M ^ 3 := by ring
      _ ≤ x ^ 2 := cubeRootFloor_cube_le x
  by_contra hlt
  push Not at hlt
  have hstrict : x ^ 2 < (M * Nat.sqrt M) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
  omega

private lemma cubeRootFloor_log_ge (x : ℕ) (hx : 4096 ≤ x) :
    Nat.log 2 x / 2 ≤ Nat.log 2 (cubeRootFloor x) := by
  set M := cubeRootFloor x
  set k := Nat.log 2 x
  have hk12 : 12 ≤ k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have hge : 2 ^ (k / 2) ≤ M := by
    by_contra hlt
    push Not at hlt
    have hM1 : M + 1 ≤ 2 ^ (k / 2) := hlt
    have h1 : (M + 1) ^ 3 ≤ 2 ^ (3 * (k / 2)) := by
      calc
        (M + 1) ^ 3 ≤ (2 ^ (k / 2)) ^ 3 := Nat.pow_le_pow_left hM1 3
        _ = 2 ^ (3 * (k / 2)) := by rw [← pow_mul, mul_comm]
    have h2 : 2 ^ (2 * k) ≤ x ^ 2 := by
      calc
        2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ x ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2
    have h3 : 2 ^ (3 * (k / 2)) ≤ 2 ^ (2 * k) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : x ^ 2 < (M + 1) ^ 3 := lt_cubeRootFloor_succ_cube x
    omega
  have hMpos : M ≠ 0 := by
    have : 0 < 2 ^ (k / 2) := by positivity
    omega
  exact (Nat.le_log_iff_pow_le (by decide) hMpos).mpr hge

private lemma cubeRootFloor_ge_16 (x : ℕ) (hx : 4096 ≤ x) : 16 ≤ cubeRootFloor x := by
  have h := lt_cubeRootFloor_succ_cube x
  by_contra hlt
  push Not at hlt
  have : (cubeRootFloor x + 1) ^ 3 ≤ 16 ^ 3 := Nat.pow_le_pow_left hlt 3
  nlinarith

private lemma two_pow_ge_cube (m : ℕ) (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      have hk10 : 10 ≤ k := hk
      have h1 : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by nlinarith
      nlinarith
    calc
      (k + 1) ^ 3 ≤ 2 * k ^ 3 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm

private theorem main_proof : OMA.R_oeis_a016578_R1.H1 := by
  unfold OMA.R_oeis_a016578_R1.H1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_primorial_ratio_lt (show 0 < ε / 100 by positivity)
  set P := primorial R
  have hP_pos : 0 < P := primorial_pos R
  let C_P : ℕ := (P + 1) * (P ^ 2 + 1)
  -- Choose threshold X so that remainder term < ε / 3
  obtain ⟨K0, hK0⟩ := exists_nat_gt ((48 * ((C_P : ℝ) + 1) + 48 * (P : ℝ)) / ε)
  let N0 : ℕ := max 4096 (2 ^ (3 * (max K0 10 + 1)))
  refine ⟨N0, fun x hx => ?_⟩
  have hx4096 : 4096 ≤ x := le_trans (le_max_left _ _) hx
  have hxK : 2 ^ (3 * (max K0 10 + 1)) ≤ x := le_trans (le_max_right _ _) hx
  rw [Real.dist_eq, sub_zero]
  set num : ℝ := ∑ q ∈ smallQ x, (innerCnt q : ℝ)
  set den : ℝ := (pi x : ℝ)
  have hnum_nonneg : 0 ≤ num :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hpi_lo_nat : x ≤ 4 * (Nat.log 2 x + 1) * pi x := pi_lower_bound x (by omega)
  have hpi_pos_nat : 0 < pi x := by
    by_contra h0
    have : pi x = 0 := by omega
    rw [this, mul_zero] at hpi_lo_nat
    omega
  have hden_pos : 0 < den := by dsimp only [den]; exact_mod_cast hpi_pos_nat
  have hratio_nonneg : 0 ≤ num / den := div_nonneg hnum_nonneg (le_of_lt hden_pos)
  change |num / den| < ε
  rw [abs_of_nonneg hratio_nonneg]
  set M := cubeRootFloor x
  have hM16 : 16 ≤ M := cubeRootFloor_ge_16 x hx4096
  have hM_sub : smallQ x ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨_, hqp, hq3⟩
    have hq_le : q ≤ M := by
      by_contra hgt
      push Not at hgt
      have : (M + 1) ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hgt 3
      have hlt : x ^ 2 < (M + 1) ^ 3 := lt_cubeRootFloor_succ_cube x
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqp⟩
  -- Split smallQ x into q ≤ P and P < q
  have hsplit : num =
      (∑ q ∈ (smallQ x).filter (fun q => q ≤ P), (innerCnt q : ℝ)) +
      (∑ q ∈ (smallQ x).filter (fun q => ¬ q ≤ P), (innerCnt q : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (smallQ x) (fun q => q ≤ P) _).symm
  -- Bound q ≤ P part by C_P
  have hpart1 : ∑ q ∈ (smallQ x).filter (fun q => q ≤ P), (innerCnt q : ℝ) ≤ (C_P : ℝ) := by
    have hcard : ((smallQ x).filter (fun q => q ≤ P)).card ≤ P + 1 := by
      have hsub : (smallQ x).filter (fun q => q ≤ P) ⊆ Finset.range (P + 1) := fun q hq =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hq).2)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hterm : ∀ q ∈ (smallQ x).filter (fun q => q ≤ P), (innerCnt q : ℝ) ≤ (P ^ 2 + 1 : ℕ) := by
      intro q hq
      have hqP : q ≤ P := (Finset.mem_filter.mp hq).2
      have hle : innerCnt q ≤ P ^ 2 + 1 := by
        have h1 : innerCnt q ≤ Nat.sqrt (q ^ 3) + 1 :=
          le_trans (Finset.card_filter_le _ _) (by simp)
        have h2 : Nat.sqrt (q ^ 3) ≤ P ^ 2 := by
          have hq3_le : q ^ 3 ≤ (P ^ 2) ^ 2 := by
            calc
              q ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left hqP 3
              _ ≤ P ^ 4 := Nat.pow_le_pow_right hP_pos (by decide)
              _ = (P ^ 2) ^ 2 := by ring
          calc
            Nat.sqrt (q ^ 3) ≤ Nat.sqrt ((P ^ 2) ^ 2) := Nat.sqrt_le_sqrt hq3_le
            _ = P ^ 2 := by rw [sq, Nat.sqrt_eq]
        omega
      exact_mod_cast hle
    calc
      ∑ q ∈ (smallQ x).filter (fun q => q ≤ P), (innerCnt q : ℝ)
          ≤ ∑ _q ∈ (smallQ x).filter (fun q => q ≤ P), ((P ^ 2 + 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum hterm
      _ = (((smallQ x).filter (fun q => q ≤ P)).card : ℝ) * ((P ^ 2 + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((P + 1 : ℕ) : ℝ) * ((P ^ 2 + 1 : ℕ) : ℝ) := by
            gcongr
      _ = (C_P : ℝ) := by
            simp only [C_P, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  -- Bound P < q part using fixed-primorial sieve
  have hpart2 : ∑ q ∈ (smallQ x).filter (fun q => ¬ q ≤ P), (innerCnt q : ℝ) ≤
      ((Nat.totient P : ℝ) / (P : ℝ)) * (Nat.sqrt M : ℝ) * (pi M : ℝ) +
        (P : ℝ) * (pi M : ℝ) := by
    have hcard_hi : ((smallQ x).filter (fun q => ¬ q ≤ P)).card ≤ pi M :=
      Finset.card_le_card (Finset.Subset.trans (Finset.filter_subset _ _) hM_sub)
    have hP_real_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
    have hterm : ∀ q ∈ (smallQ x).filter (fun q => ¬ q ≤ P),
        (innerCnt q : ℝ) ≤ ((Nat.totient P : ℝ) / (P : ℝ)) * (Nat.sqrt M : ℝ) + (P : ℝ) := by
      intro q hq
      have hq_mem := (Finset.mem_filter.mp hq).1
      have hq_gt : P < q := Nat.lt_of_not_ge (Finset.mem_filter.mp hq).2
      have hq_prime : q.Prime := (Finset.mem_filter.mp hq_mem).2.1
      have hq_leM : q ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hM_sub hq_mem)).1)
      have hsieve := innerCnt_sieve_le P q hP_pos hq_prime hq_gt
      have hdiv_real : ((Nat.sqrt q / P : ℕ) : ℝ) ≤ (Nat.sqrt M : ℝ) / (P : ℝ) := by
        rw [le_div_iff₀ hP_real_pos]
        have h1 : Nat.sqrt q / P * P ≤ Nat.sqrt q := Nat.div_mul_le_self _ _
        have h2 : Nat.sqrt q ≤ Nat.sqrt M := Nat.sqrt_le_sqrt hq_leM
        exact_mod_cast le_trans h1 h2
      have htot_le : (Nat.totient P : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.totient_le P
      have hsieve_r : (innerCnt q : ℝ) ≤
          (((Nat.sqrt q / P : ℕ) : ℝ) + 1) * (Nat.totient P : ℝ) := by
        exact_mod_cast hsieve
      calc
        (innerCnt q : ℝ)
            ≤ (((Nat.sqrt q / P : ℕ) : ℝ) + 1) * (Nat.totient P : ℝ) := hsieve_r
        _ = ((Nat.sqrt q / P : ℕ) : ℝ) * (Nat.totient P : ℝ) + (Nat.totient P : ℝ) := by ring
        _ ≤ ((Nat.sqrt M : ℝ) / (P : ℝ)) * (Nat.totient P : ℝ) + (P : ℝ) := by
              have htot_nn : (0 : ℝ) ≤ (Nat.totient P : ℝ) := by positivity
              nlinarith
        _ = ((Nat.totient P : ℝ) / (P : ℝ)) * (Nat.sqrt M : ℝ) + (P : ℝ) := by ring
    calc
      ∑ q ∈ (smallQ x).filter (fun q => ¬ q ≤ P), (innerCnt q : ℝ)
          ≤ ∑ _q ∈ (smallQ x).filter (fun q => ¬ q ≤ P),
              (((Nat.totient P : ℝ) / (P : ℝ)) * (Nat.sqrt M : ℝ) + (P : ℝ)) :=
            Finset.sum_le_sum hterm
      _ = (((smallQ x).filter (fun q => ¬ q ≤ P)).card : ℝ) *
            (((Nat.totient P : ℝ) / (P : ℝ)) * (Nat.sqrt M : ℝ) + (P : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (pi M : ℝ) * (((Nat.totient P : ℝ) / (P : ℝ)) * (Nat.sqrt M : ℝ) + (P : ℝ)) := by
            have hnonneg : 0 ≤ ((Nat.totient P : ℝ) / (P : ℝ)) * (Nat.sqrt M : ℝ) + (P : ℝ) := by
              positivity
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_hi) hnonneg
      _ = ((Nat.totient P : ℝ) / (P : ℝ)) * (Nat.sqrt M : ℝ) * (pi M : ℝ) +
            (P : ℝ) * (pi M : ℝ) := by ring
  -- Now bound (Nat.sqrt M * pi M) / pi x ≤ 64
  set k := Nat.log 2 x
  have hk12 : 12 ≤ k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have hlogM : k / 2 ≤ Nat.log 2 M := cubeRootFloor_log_ge x hx4096
  have hpiM_ub : pi M * (Nat.log 2 M / 2) ≤ 3 * M := pi_upper_bound M hM16
  have hpiM_ub2 : pi M * (k / 4) ≤ 3 * M :=
    le_trans (Nat.mul_le_mul_left (pi M) (by omega : k / 4 ≤ Nat.log 2 M / 2)) hpiM_ub
  have hratio_main : (Nat.sqrt M : ℝ) * (pi M : ℝ) / den ≤ 64 := by
    rw [div_le_iff₀ hden_pos]
    have hnat : Nat.sqrt M * pi M ≤ 64 * pi x := by
      have h1 : (Nat.sqrt M * pi M) * (k / 4) ≤ 3 * (M * Nat.sqrt M) := by
        calc
          (Nat.sqrt M * pi M) * (k / 4) = Nat.sqrt M * (pi M * (k / 4)) := by ring
          _ ≤ Nat.sqrt M * (3 * M) := Nat.mul_le_mul_left _ hpiM_ub2
          _ = 3 * (M * Nat.sqrt M) := by ring
      have h2 : 3 * (M * Nat.sqrt M) ≤ 3 * x :=
        Nat.mul_le_mul_left 3 (cubeRootFloor_mul_sqrt_le x)
      have h3 : 3 * x ≤ 12 * (k + 1) * pi x := by
        have := pi_lower_bound x (by omega)
        nlinarith
      have h4 : 12 * (k + 1) ≤ 64 * (k / 4) := by omega
      have h5 : (Nat.sqrt M * pi M) * (k / 4) ≤ (64 * pi x) * (k / 4) := by
        calc
          (Nat.sqrt M * pi M) * (k / 4) ≤ 3 * (M * Nat.sqrt M) := h1
          _ ≤ 3 * x := h2
          _ ≤ 12 * (k + 1) * pi x := h3
          _ ≤ (64 * (k / 4)) * pi x := Nat.mul_le_mul_right _ h4
          _ = (64 * pi x) * (k / 4) := by ring
      exact Nat.le_of_mul_le_mul_right h5 (by omega : 0 < k / 4)
    dsimp only [den]
    exact_mod_cast hnat
  -- Bound main term < 2 * ε / 3
  have hmain_lt :
      ((Nat.totient P : ℝ) / (P : ℝ)) * (Nat.sqrt M : ℝ) * (pi M : ℝ) / den < 2 * ε / 3 := by
    have h1 : ((Nat.totient P : ℝ) / (P : ℝ)) * (Nat.sqrt M : ℝ) * (pi M : ℝ) / den =
        ((Nat.totient P : ℝ) / (P : ℝ)) * ((Nat.sqrt M : ℝ) * (pi M : ℝ) / den) := by ring
    rw [h1]
    have hratio_nn : 0 ≤ (Nat.sqrt M : ℝ) * (pi M : ℝ) / den := by positivity
    calc
      ((Nat.totient P : ℝ) / (P : ℝ)) * ((Nat.sqrt M : ℝ) * (pi M : ℝ) / den)
          ≤ ((Nat.totient P : ℝ) / (P : ℝ)) * 64 := by
            exact mul_le_mul_of_nonneg_left hratio_main (by positivity)
      _ < (ε / 100) * 64 := by linarith
      _ < 2 * ε / 3 := by linarith
  -- Bound remainder term ((C_P + P * pi M) / den) < ε / 3
  have hk_big : 3 * (max K0 10 + 1) ≤ k :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hxK
  have hrem_lt : ((C_P : ℝ) + (P : ℝ) * (pi M : ℝ)) / den < ε / 3 := by
    rw [div_lt_iff₀ hden_pos]
    -- Show pi M ≤ M and (k + 1) * M ≤ x / (k / 3)
    have hpiM_le_M : pi M ≤ M := by
      unfold pi
      have hsub : (Finset.range (M + 1)).filter Nat.Prime ⊆ Finset.Icc 2 M := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hr, hpp⟩
        exact Finset.mem_Icc.mpr ⟨hpp.two_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hc
      omega
    -- M ≤ 2 ^ (2 * k / 3 + 2) and x ≥ 2 ^ k
    have hM_le_pow : M ≤ 2 ^ (2 * k / 3 + 2) := by
      by_contra hgt
      push Not at hgt
      have h1 : (2 ^ (2 * k / 3 + 2)) ^ 3 < M ^ 3 :=
        Nat.pow_lt_pow_left hgt (by decide)
      have h2 : x ^ 2 < (2 ^ (k + 1)) ^ 2 :=
        Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) x) (by decide)
      have h3 : (2 ^ (k + 1)) ^ 2 ≤ (2 ^ (2 * k / 3 + 2)) ^ 3 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h4 : M ^ 3 ≤ x ^ 2 := cubeRootFloor_cube_le x
      omega
    set m := k / 3
    have hm10 : 10 ≤ m := by omega
    have hmK0 : K0 < m := by
      have h1 : max K0 10 + 1 ≤ m := by omega
      have h2 : K0 ≤ max K0 10 := le_max_left K0 10
      omega
    have h2m_cube : m ^ 3 ≤ 2 ^ m := two_pow_ge_cube m hm10
    have hx_ge_2k : 2 ^ k ≤ x := Nat.pow_log_le_self 2 (by omega)
    have hM_mul_2m : M * 2 ^ m ≤ 4 * x := by
      have h1 : M * 2 ^ m ≤ 2 ^ (2 * k / 3 + 2 + m) := by
        rw [pow_add]
        exact Nat.mul_le_mul_right _ hM_le_pow
      have h2 : 2 ^ (2 * k / 3 + 2 + m) ≤ 2 ^ (k + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
      omega
    have hM_mul_m3 : M * m ^ 3 ≤ 4 * x :=
      le_trans (Nat.mul_le_mul_left M h2m_cube) hM_mul_2m
    have h1_mul_m3 : m ^ 3 ≤ 4 * x :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < M)) hM_mul_m3
    have hk1_le : k + 1 ≤ 4 * m := by omega
    -- Now in Nat: (C_P + P * pi M) * (4 * (k + 1)) * m ≤ (16 * C_P + 16 * P) * ...
    -- Even cleaner: (C_P + P * M) * (k + 1) * m ≤ (C_P + P * M) * (4 * m^2) ≤ ...
    -- Since M ≥ 1 and m ≥ 10: (C_P + P * M) * (4 * (k + 1)) * m ≤ (C_P + P) * 16 * M * m^2
    -- Wait: (k + 1) * m ≤ 4 * m^2, and m^2 * m = m^3! Wait we need ONE extra factor of m to beat k+1!
    -- YES! We have m^3 ≤ 4 * x / M, so M * (k + 1) * m ≤ M * 4 * m^2 ≤ M * m^3 ≤ 4 * x!!
    have hkey_M : M * (k + 1) * m ≤ 4 * x := by
      have h1 : (k + 1) * m ≤ m ^ 3 := by
        calc
          (k + 1) * m ≤ (4 * m) * m := Nat.mul_le_mul_right m hk1_le
          _ ≤ (m * m) * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_right m (by omega))
          _ = m ^ 3 := by ring
      calc
        M * (k + 1) * m = M * ((k + 1) * m) := by ring
        _ ≤ M * m ^ 3 := Nat.mul_le_mul_left M h1
        _ ≤ 4 * x := hM_mul_m3
    have hkey_1 : (k + 1) * m ≤ 4 * x :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < M)) (by simpa [mul_assoc] using hkey_M)
    have hpi_x_real : (x : ℝ) ≤ 4 * ((k : ℝ) + 1) * den := by
      dsimp only [den]
      exact_mod_cast hpi_lo_nat
    have hkey_M_r : (M : ℝ) * ((k : ℝ) + 1) * (m : ℝ) ≤ 4 * (x : ℝ) := by exact_mod_cast hkey_M
    have hkey_1_r : ((k : ℝ) + 1) * (m : ℝ) ≤ 4 * (x : ℝ) := by exact_mod_cast hkey_1
    have hpiM_r : (pi M : ℝ) ≤ (M : ℝ) := by exact_mod_cast hpiM_le_M
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hM_bound : (M : ℝ) * (m : ℝ) ≤ 16 * den := by
      have h1 : (M : ℝ) * (m : ℝ) * ((k : ℝ) + 1) ≤ 16 * den * ((k : ℝ) + 1) := by
        nlinarith
      exact le_of_mul_le_mul_right h1 hk1_pos
    have h1_bound : (m : ℝ) ≤ 16 * den := by
      have h1 : (m : ℝ) * ((k : ℝ) + 1) ≤ 16 * den * ((k : ℝ) + 1) := by
        nlinarith
      exact le_of_mul_le_mul_right h1 hk1_pos
    have hm_gt : (48 * ((C_P : ℝ) + 1) + 48 * (P : ℝ)) / ε < (m : ℝ) :=
      lt_trans hK0 (by exact_mod_cast hmK0)
    have hm_mul : 48 * ((C_P : ℝ) + 1) + 48 * (P : ℝ) < ε * (m : ℝ) := by
      have h := (div_lt_iff₀ hε).mp hm_gt
      linarith only [h]
    have hsum_m : ((C_P : ℝ) + (P : ℝ) * (pi M : ℝ)) * (m : ℝ) ≤
        (16 * (C_P : ℝ) + 16 * (P : ℝ)) * den := by
      have hP_nn : (0 : ℝ) ≤ (P : ℝ) := by positivity
      have hCP_nn : (0 : ℝ) ≤ (C_P : ℝ) := by positivity
      have h1 : (C_P : ℝ) * (m : ℝ) ≤ (C_P : ℝ) * (16 * den) :=
        mul_le_mul_of_nonneg_left h1_bound hCP_nn
      have h2 : (P : ℝ) * ((pi M : ℝ) * (m : ℝ)) ≤ (P : ℝ) * (16 * den) := by
        have hpm : (pi M : ℝ) * (m : ℝ) ≤ (M : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hpiM_r (le_of_lt hm_pos)
        exact mul_le_mul_of_nonneg_left (le_trans hpm hM_bound) hP_nn
      linarith only [h1, h2]
    have h48 : 3 * (16 * (C_P : ℝ) + 16 * (P : ℝ)) < ε * (m : ℝ) := by
      linarith only [hm_mul]
    have hmul_lt : ((C_P : ℝ) + (P : ℝ) * (pi M : ℝ)) * (m : ℝ) < (ε / 3 * den) * (m : ℝ) := by
      have h3 : (16 * (C_P : ℝ) + 16 * (P : ℝ)) < ε / 3 * (m : ℝ) := by linarith only [h48]
      have h4 : (16 * (C_P : ℝ) + 16 * (P : ℝ)) * den < (ε / 3 * (m : ℝ)) * den :=
        mul_lt_mul_of_pos_right h3 hden_pos
      linarith only [hsum_m, h4]
    exact lt_of_mul_lt_mul_right hmul_lt (le_of_lt hm_pos)
  have htotal : num / den ≤
      ((Nat.totient P : ℝ) / (P : ℝ)) * (Nat.sqrt M : ℝ) * (pi M : ℝ) / den +
        ((C_P : ℝ) + (P : ℝ) * (pi M : ℝ)) / den := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
    linarith only [hsplit, hpart1, hpart2]
  linarith only [htotal, hmain_lt, hrem_lt]

end OMA.P_oeis_a016578_R1_H1

theorem OMA.solution : OMA.R_oeis_a016578_R1.H1 := OMA.P_oeis_a016578_R1_H1.main_proof
