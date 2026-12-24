import OMAReductions.R_arxiv_2106_14953_R1

/-!
# Power-free sums of proper divisors at exponents two and three

Split divisibility tests at a fixed prime cutoff. Finite-prime agreement comes
from reciprocal primes in arithmetic progressions. The two square-tail estimates
use elementary divisor bounds, multiplicative residue counting in dyadic boxes,
and an explicit Selberg upper-bound sieve for intermediate prime squares.

The small-prime argument follows Pollack and Singha Roy, *Powerfree sums of
proper divisors*, arXiv:2106.14953. The registered exponent split is credited
to @DevinWatson; the statement was registered by @max-otc.
-/
-- Credit: @WahajAB


namespace PowerfreeCRT
open Finset

/-- An interval residue count differs from its main term by at most
one; use both ends of the mathematical ceiling. -/
theorem residue_discrepancy_rat {L U m v : ℕ} (hLU : L ≤ U) (hm : 0 < m) :
    |(((Ico L U).filter (fun n => n ≡ v [MOD m])).card : ℚ) -
      ((U : ℚ) - (L : ℚ)) / m| ≤ 1 := by
  have hEq := Nat.Ico_filter_modEq_card L U hm v
  let a : ℚ := ((L : ℚ) - v) / m
  let b : ℚ := ((U : ℚ) - v) / m
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hab : a ≤ b := by
    dsimp [a,b]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hLU) _) hm'.le
  have hs : (0 : ℤ) ≤ ⌈b⌉ - ⌈a⌉ := sub_nonneg.mpr (Int.ceil_mono hab)
  change (((Ico L U).filter (fun n => n ≡ v [MOD m])).card : ℤ) =
    max (⌈b⌉ - ⌈a⌉) 0 at hEq
  rw [max_eq_left hs] at hEq
  have he : (((Ico L U).filter (fun n => n ≡ v [MOD m])).card : ℚ) =
      (⌈b⌉ : ℚ) - (⌈a⌉ : ℚ) := by exact_mod_cast hEq
  have hdiff : b - a = ((U : ℚ) - L) / m := by
    dsimp [a,b]
    rw [← sub_div, sub_sub_sub_cancel_right]
  rw [he, ← hdiff]
  apply abs_le.mpr
  constructor <;> linarith [Int.le_ceil a, Int.le_ceil b, Int.ceil_lt_add_one a,
    Int.ceil_lt_add_one b]

/-- The sifting count in one progression and with d∣n is one residue
class modulo md, provided d is coprime to the original modulus. -/
theorem progression_multiples_discrepancy {L U m v d : ℕ}
    (hLU : L ≤ U) (hm : 0 < m) (hd : 0 < d) (hmd : m.Coprime d) :
    |((((Ico L U).filter (fun n => n ≡ v [MOD m])).filter (fun n => d ∣ n)).card : ℝ) -
      ((U : ℝ) - (L : ℝ)) / ((m : ℝ) * (d : ℝ))| ≤ 1 := by
  let c := Nat.chineseRemainder (a := v) (b := 0) hmd
  have hclass : ∀ n : ℕ, (n ≡ v [MOD m]) ∧ d ∣ n ↔ n ≡ c.val [MOD m*d] := by
    intro n
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hmd]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨h.trans c.prop.1.symm, h'.modEq_zero_nat.trans c.prop.2.symm⟩
    · rintro ⟨h,h'⟩
      exact ⟨h.trans c.prop.1, Nat.modEq_zero_iff_dvd.mp (h'.trans c.prop.2)⟩
  have hset : ((Ico L U).filter (fun n => n ≡ v [MOD m])).filter (fun n => d ∣ n) =
      (Ico L U).filter (fun n => n ≡ c.val [MOD m*d]) := by
    ext n
    simp only [mem_filter]
    rw [and_assoc, hclass]
  rw [hset]
  have h := residue_discrepancy_rat (m := m*d) (v := c.val) hLU (Nat.mul_pos hm hd)
  have hR : ((|( (((Ico L U).filter (fun n => n ≡ c.val [MOD m*d])).card : ℚ) -
        ((U : ℚ) - (L : ℚ)) / ((m*d : ℕ) : ℚ))| : ℚ) : ℝ) ≤ (1 : ℝ) := by
    exact_mod_cast h
  push_cast at hR
  exact hR

/-- Selberg's squared-divisor weight in a fixed residue class, with
an explicit AP count error. This does not choose the optimized weights. -/
theorem primes_progression_weight_bound {L U m v Z : ℕ} (hLU : L ≤ U)
    (hm : 0 < m) (hZ : Z < L) (D : Finset ℕ) (w : ℕ → ℝ)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ Z ∧ m.Coprime d) (h1 : 1 ∈ D) (hw : w 1 = 1) :
    ((((Ico L U).filter (fun n => n ≡ v [MOD m])).filter Nat.Prime).card : ℝ) ≤
      (((U : ℝ) - L) / m) *
        (∑ d ∈ D, ∑ e ∈ D, w d * w e / (Nat.lcm d e : ℝ)) +
      (∑ d ∈ D, |w d|)^2 := by
  classical
  let S := (Ico L U).filter (fun n => n ≡ v [MOD m])
  let P := S.filter Nat.Prime
  let F := fun n : ℕ => ∑ d ∈ D, if d ∣ n then w d else 0
  have hprime : ∀ n ∈ P, F n = 1 := by
    intro n hn
    obtain ⟨hnS, hp⟩ := mem_filter.mp hn
    have hnL := (mem_Ico.mp (mem_filter.mp hnS).1).1
    have hnd (d : ℕ) (hd : d ∈ D) : (if d ∣ n then w d else 0) =
        if d = 1 then 1 else 0 := by
      by_cases hh : d ∣ n
      · rcases (Nat.dvd_prime hp).mp hh with rfl | he
        · simp [hw]
        · have hz := (hD d hd).2.1
          omega
      · have hne : d ≠ 1 := fun he => hh (he ▸ one_dvd n)
        simp [if_neg hh, if_neg hne]
    dsimp [F]
    exact (sum_congr rfl hnd).trans (by simp [h1])
  have hmaj : (P.card : ℝ) ≤ ∑ n ∈ S, (F n)^2 := by
    calc
      _ = ∑ n ∈ P, (F n)^2 := by
        symm
        calc
          _ = ∑ n ∈ P, (1 : ℝ) := sum_congr rfl (fun n hn => by rw [hprime n hn]; simp)
          _ = _ := by simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  let c := (((U : ℝ) - L) / m)
  let G := fun d e : ℕ => ((S.filter (fun n => d.lcm e ∣ n)).card : ℝ)
  have hswap : (∑ n ∈ S, (F n)^2) = ∑ d ∈ D, ∑ e ∈ D, w d * w e * G d e := by
    simp only [F, pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    rw [sum_comm]
    apply sum_congr rfl
    intro e he
    have hcount : G d e = ∑ x ∈ S, if d.lcm e ∣ x then (1 : ℝ) else 0 := by
      rw [← sum_filter]
      simp [G]
    rw [hcount, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    by_cases hd' : d ∣ n <;> by_cases he' : e ∣ n <;>
      simp [Nat.lcm_dvd_iff, hd', he', mul_comm]

  have hlocal (d e : ℕ) (hd : d ∈ D) (he : e ∈ D) :
      w d * w e * G d e ≤ c * (w d * w e / (d.lcm e : ℝ)) + |w d| * |w e| := by
    obtain ⟨hd0, hdZ, hmd⟩ := hD d hd
    obtain ⟨he0, heZ, hme⟩ := hD e he
    have hco : m.Coprime (d.lcm e) :=
      (hmd.mul_right hme).of_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have hp : 0 < d.lcm e := Nat.lcm_pos hd0 he0
    have hden : (d.lcm e : ℝ) ≠ 0 := by positivity
    have h := progression_multiples_discrepancy (v := v) hLU hm hp hco
    have h' : |G d e - c / (d.lcm e : ℝ)| ≤ 1 := by
      simpa only [G, S, c, div_div] using h
    have ha : w d * w e * (G d e - c / (d.lcm e : ℝ)) ≤ |w d| * |w e| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left h' (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
        (mul_one _)
    rw [show c * (w d * w e / (d.lcm e : ℝ)) =
      w d * w e * (c / (d.lcm e : ℝ)) by ring]
    linarith
  change (P.card : ℝ) ≤ _
  apply hmaj.trans
  rw [hswap]
  refine (sum_le_sum fun d hd => sum_le_sum fun e he => hlocal d e hd he).trans_eq ?_
  simp only [sum_add_distrib, ← mul_sum, pow_two, c, ← sum_mul]

end PowerfreeCRT

namespace PowerfreeOptimize
open Finset
open scoped BigOperators

/-- Finite incidence inversion for the divisor intervals. -/
theorem invert_weights (D : Finset ℕ) (μ y : ℕ → ℝ) (l : ℕ)
    (hμ : ∀ j ∈ D, (∑ d ∈ D, if l ∣ d ∧ d ∣ j then μ d else 0) =
      if l = j then μ l else 0) :
    (∑ d ∈ D, if l ∣ d then μ d * (∑ j ∈ D, if d ∣ j then y j else 0) else 0) =
      if l ∈ D then μ l * y l else 0 := by
  calc
    _ = ∑ d ∈ D, ∑ j ∈ D, if l ∣ d ∧ d ∣ j then μ d * y j else 0 := by
      refine sum_congr rfl fun d _ => ?_
      by_cases h : l ∣ d
      · simp only [h, if_true, true_and, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      · simp [h]
    _ = ∑ j ∈ D, (∑ d ∈ D, if l ∣ d ∧ d ∣ j then μ d else 0) * y j := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
    _ = ∑ j ∈ D, (if l = j then μ l else 0) * y j := by
      exact sum_congr rfl (fun j hj => by rw [hμ j hj])
    _ = _ := by
      simp [ite_mul]

/-- The Selberg choice gives the desired main term once the divisor
quadratic is written with totient weights. -/
theorem normalized_quadratic (D : Finset ℕ) (μ : ℕ → ℝ)
    (hD : ∀ d ∈ D, 0 < d) (hne : D.Nonempty)
    (hunit : ∀ d ∈ D, μ d ^ 2 = 1)
    (hμ : ∀ l ∈ D, ∀ j ∈ D, (∑ d ∈ D, if l ∣ d ∧ d ∣ j then μ d else 0) =
      if l = j then μ l else 0) :
    let H : ℝ := ∑ j ∈ D, ((Nat.totient j : ℝ)⁻¹)
    let y := fun j : ℕ => ((Nat.totient j : ℝ)⁻¹) / H
    let a := fun d : ℕ => μ d * (∑ j ∈ D, if d ∣ j then y j else 0)
    (∑ l ∈ D, (Nat.totient l : ℝ) * (∑ d ∈ D, if l ∣ d then a d else 0)^2) = H⁻¹ := by
  dsimp only
  let H : ℝ := ∑ j ∈ D, ((Nat.totient j : ℝ)⁻¹)
  let y : ℕ → ℝ := fun j => ((Nat.totient j : ℝ)⁻¹) / H
  have hpos (j : ℕ) (hj : j ∈ D) : (0 : ℝ) < Nat.totient j := by
    exact_mod_cast Nat.totient_pos.mpr (hD j hj)
  have hH : 0 < H := sum_pos (fun j hj => inv_pos.mpr (hpos j hj)) hne
  change (∑ l ∈ D, (Nat.totient l : ℝ) *
    (∑ d ∈ D, if l ∣ d then μ d * (∑ j ∈ D, if d ∣ j then y j else 0) else 0)^2) = H⁻¹
  calc
    _ = ∑ l ∈ D, ((Nat.totient l : ℝ)⁻¹) * (H⁻¹)^2 := by
      refine sum_congr rfl fun l hl => ?_
      rw [invert_weights D μ y l (hμ l hl), if_pos hl, mul_pow, hunit l hl, one_mul]
      have ht := (hpos l hl).ne'
      dsimp [y]
      field_simp
    _ = H⁻¹ := by rw [← sum_mul]; change H * (H⁻¹)^2 = H⁻¹; field_simp

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The cancellation applies to the literal Möbius function whenever
the finite support contains all divisors of each supported integer. -/
theorem moebius_interval (D : Finset ℕ) (l j : ℕ) (hl : 0 < l) (_hj : j ∈ D)
    (hsq : Squarefree j) (hclosed : ∀ d, d ∣ j → d ∈ D) :
    (∑ d ∈ D, if l ∣ d ∧ d ∣ j then (ArithmeticFunction.moebius d : ℝ) else 0) =
      if l = j then (ArithmeticFunction.moebius l : ℝ) else 0 := by
  by_cases hlj : l ∣ j
  · obtain ⟨k, hk⟩ := hlj
    have hk0 : k ≠ 0 := by
      intro h
      exact hsq.ne_zero (by simp [hk,h])
    let e : ℕ ↪ ℕ := ⟨fun x => l*x, mul_right_injective₀ hl.ne'⟩
    have hset : D.filter (fun d => l ∣ d ∧ d ∣ j) = k.divisors.map e := by
      ext d
      constructor
      · intro hd
        obtain ⟨_, ⟨t, rfl⟩, h⟩ := mem_filter.mp hd
        apply mem_map.mpr
        exact ⟨t, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hl (hk ▸ h), hk0⟩, rfl⟩
      · intro hd
        obtain ⟨t, ht, rfl⟩ := mem_map.mp hd
        have htk := Nat.dvd_of_mem_divisors ht
        change l*t ∈ D.filter (fun d => l ∣ d ∧ d ∣ j)
        have hh : l*t ∣ j := by rw [hk]; exact Nat.mul_dvd_mul_left l htk
        exact mem_filter.mpr ⟨hclosed _ hh, dvd_mul_right _ _, hh⟩
    rw [← sum_filter, hset, sum_map]
    have hCop := Nat.coprime_of_squarefree_mul (hk ▸ hsq)
    have hsum : ∑ t ∈ k.divisors, (ArithmeticFunction.moebius t : ℝ) =
        if k = 1 then 1 else 0 := by
      have hx := congrArg (fun g : ArithmeticFunction ℤ => g k)
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply] at hx
      simpa only [ArithmeticFunction.one_apply, Int.cast_sum, Int.cast_ite, Int.cast_one,
        Int.cast_zero] using congrArg (Int.cast : ℤ → ℝ) hx
    calc
      _ = ∑ t ∈ k.divisors, (ArithmeticFunction.moebius l : ℝ) * (ArithmeticFunction.moebius t : ℝ) := by
        refine sum_congr rfl fun t ht => ?_
        change ((ArithmeticFunction.moebius (l * t) : ℤ) : ℝ) = _
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
          (hCop.of_dvd_right (Nat.dvd_of_mem_divisors ht)), Int.cast_mul]
      _ = _ := by
        rw [← mul_sum, hsum]
        have H : l = j ↔ k = 1 := by
          constructor
          · intro h
            apply mul_left_cancel₀ hl.ne'
            simpa only [mul_one, ← hk] using h.symm
          · intro h
            simp [hk, h]
        by_cases hh : k = 1
        · simp [hh, H.mpr hh]
        · simp [hh, mt H.mp hh]
  · have hne : l ≠ j := fun h => hlj (h ▸ dvd_rfl)
    rw [if_neg hne]
    exact sum_eq_zero fun d _ => if_neg (fun h : l ∣ d ∧ d ∣ j => hlj (h.1.trans h.2))

/-- Expand the gcd kernel by summing the totients of common divisors. -/
theorem gcd_quadratic (D : Finset ℕ) (a : ℕ → ℝ)
    (hD : ∀ d ∈ D, 0 < d) (hclosed : ∀ j ∈ D, ∀ l, l ∣ j → l ∈ D) :
    (∑ d ∈ D, ∑ e ∈ D, a d * a e * (d.gcd e : ℝ)) =
      ∑ l ∈ D, (Nat.totient l : ℝ) * (∑ d ∈ D, if l ∣ d then a d else 0)^2 := by
  have hg (d e : ℕ) (hd : d ∈ D) :
      (d.gcd e : ℝ) = ∑ l ∈ D, if l ∣ d ∧ l ∣ e then (Nat.totient l : ℝ) else 0 := by
    rw [← sum_filter]
    have hne : d.gcd e ≠ 0 := (Nat.gcd_pos_of_pos_left e (hD d hd)).ne'
    have hh : D.filter (fun l => l ∣ d ∧ l ∣ e) = (d.gcd e).divisors := by
      ext l
      rw [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun x => ⟨x.2,hne⟩,fun x => ⟨hclosed d hd l x.1.1,x.1⟩⟩
    rw [hh]
    exact_mod_cast (Nat.sum_totient _).symm
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ l ∈ D, if l ∣ d ∧ l ∣ e then
        (Nat.totient l : ℝ) * (a d * a e) else 0 := by
      refine sum_congr rfl fun d hd => sum_congr rfl fun e _ => ?_
      rw [hg d e hd, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    _ = ∑ l ∈ D, ∑ d ∈ D, ∑ e ∈ D, if l ∣ d ∧ l ∣ e then
        (Nat.totient l : ℝ) * (a d * a e) else 0 := by
      conv_lhs => arg 2; ext d; rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun l _ => ?_
      rw [pow_two, sum_mul, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      by_cases hd : l ∣ d <;> by_cases he : l ∣ e <;> simp [hd, he]

/-- Exact useful Selberg weights for a divisor-closed square-free
support, with |w d| ≤ d and exact main term 1/G. -/
theorem exists_normalized_weights (D : Finset ℕ) (h1 : 1 ∈ D)
    (hD : ∀ d ∈ D, 0 < d ∧ Squarefree d)
    (hclosed : ∀ j ∈ D, ∀ d, d ∣ j → d ∈ D) :
    ∃ w : ℕ → ℝ, w 1 = 1 ∧ (∀ d ∈ D, |w d| ≤ d) ∧
      (∑ d ∈ D, ∑ e ∈ D, w d * w e / (d.lcm e : ℝ)) =
        (∑ j ∈ D, ((Nat.totient j : ℝ)⁻¹))⁻¹ := by
  let H : ℝ := ∑ j ∈ D, ((Nat.totient j : ℝ)⁻¹)
  let y : ℕ → ℝ := fun j => ((Nat.totient j : ℝ)⁻¹) / H
  let m : ℕ → ℝ := fun j => ArithmeticFunction.moebius j
  let a : ℕ → ℝ := fun d => m d * (∑ j ∈ D, if d ∣ j then y j else 0)
  let w : ℕ → ℝ := fun d => (d : ℝ) * a d
  have ht (j : ℕ) (hj : j ∈ D) : (0 : ℝ) < Nat.totient j := by
    exact_mod_cast Nat.totient_pos.mpr (hD j hj).1
  have hH : 0 < H := sum_pos (fun j hj => inv_pos.mpr (ht j hj)) ⟨1,h1⟩
  have hy : ∑ j ∈ D, y j = 1 := by
    dsimp only [y]
    simp only [div_eq_mul_inv]
    rw [← sum_mul]
    change H * H⁻¹ = 1
    exact mul_inv_cancel₀ hH.ne'
  have ham (d : ℕ) (hd : d ∈ D) : |m d| = 1 := by
    have hh := ArithmeticFunction.abs_moebius_eq_one_of_squarefree (hD d hd).2
    dsimp [m]
    exact_mod_cast hh
  refine ⟨w, ?_, ?_, ?_⟩
  · simpa [w, a, m] using hy
  · intro d hd
    have hys (j : ℕ) (hj : j ∈ D) : 0 ≤ y j := div_nonneg (inv_nonneg.mpr (ht j hj).le) hH.le
    have h₀ : 0 ≤ ∑ j ∈ D, if d ∣ j then y j else 0 :=
      sum_nonneg (fun j hj => by split_ifs <;> simp [hys j hj])
    have hUpper : (∑ j ∈ D, if d ∣ j then y j else 0) ≤ 1 := by
      rw [←hy]
      exact sum_le_sum fun j hj => by split_ifs <;> simp [hys j hj]
    dsimp only [w,a]
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), ham d hd, one_mul,
      abs_of_nonneg h₀]
    exact mul_le_of_le_one_right (Nat.cast_nonneg d) hUpper 
  · have hn : ∀ d ∈ D, 0 < d := fun d hd => (hD d hd).1
    have hsq (d : ℕ) (hd : d ∈ D) : m d ^ 2 = 1 := by
      dsimp [m]
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hD d hd).2
    have Hquad := normalized_quadratic D m hn ⟨1,h1⟩ hsq
      (fun l hl j hj => moebius_interval D l j (hn l hl) hj (hD j hj).2 (hclosed j hj))
    have hg := gcd_quadratic D a hn hclosed
    change _ = H⁻¹
    calc
      _ = ∑ d ∈ D, ∑ e ∈ D, a d * a e * (d.gcd e : ℝ) := by
        refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
        have hlcm : (0 : ℝ) < d.lcm e := by exact_mod_cast Nat.lcm_pos (hn d hd) (hn e he)
        have hgl : ((d.gcd e : ℕ) : ℝ) * (d.lcm e : ℝ) = (d : ℝ) * (e : ℝ) := by
          exact_mod_cast Nat.gcd_mul_lcm d e
        dsimp [w]
        apply (div_eq_iff hlcm.ne').mpr
        rw [mul_assoc (a d * a e), hgl]
        ring
      _ = _ := hg.trans Hquad

end PowerfreeOptimize

namespace PowerfreeOptimize
open Finset

/-- Optimized short-progression sieve before estimating the harmonic
normalizing factor made of square-free integers coprime to m. -/
theorem primes_progression_optimized_bound {L U m v Z : ℕ} (hLU : L ≤ U)
    (hm : 0 < m) (hZ : Z < L) (hZ1 : 1 ≤ Z) :
    let D := (Icc 1 Z).filter (fun d => Squarefree d ∧ m.Coprime d)
    (((((Ico L U).filter (fun n => n ≡ v [MOD m])).filter Nat.Prime).card : ℕ) : ℝ) ≤
      (((U : ℝ) - L) / m) * (∑ d ∈ D, ((Nat.totient d : ℝ)⁻¹))⁻¹ + (Z : ℝ)^4 := by
  dsimp only
  classical
  let D := (Icc 1 Z).filter (fun d => Squarefree d ∧ m.Coprime d)
  have hD (d : ℕ) (hd : d ∈ D) : 0 < d ∧ d ≤ Z ∧ Squarefree d ∧ m.Coprime d := by
    obtain ⟨hA,hB⟩ := mem_filter.mp hd
    exact ⟨(mem_Icc.mp hA).1, (mem_Icc.mp hA).2, hB⟩
  have h1 : 1 ∈ D := by simp [D,hZ1]
  have hclosed : ∀ j ∈ D, ∀ d, d ∣ j → d ∈ D := by
    intro j hj d hd
    obtain ⟨hj0,hjZ,hjS,hjC⟩ := hD j hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hj0, (Nat.le_of_dvd hj0 hd).trans hjZ⟩,?_⟩
    exact ⟨hjS.squarefree_of_dvd hd, hjC.of_dvd_right hd⟩
  obtain ⟨w, hw, hmag, hmain⟩ := exists_normalized_weights D h1
    (fun d hd => ⟨(hD d hd).1, (hD d hd).2.2.1⟩) hclosed
  have h := PowerfreeCRT.primes_progression_weight_bound (v := v) hLU hm hZ D w
    (fun d hd => ⟨(hD d hd).1, (hD d hd).2.1, (hD d hd).2.2.2⟩) h1 hw
  rw [hmain] at h
  have hcard : D.card ≤ Z := by
    have hcard' := card_le_card (filter_subset (fun d => Squarefree d ∧ m.Coprime d) (Icc 1 Z))
    simpa using hcard'
  have hweights : (∑ d ∈ D, |w d|) ≤ (Z : ℝ)^2 := by
    calc
      _ ≤ ∑ d ∈ D, (Z : ℝ) := sum_le_sum fun d hd => (hmag d hd).trans (by exact_mod_cast (hD d hd).2.1)
      _ = (D.card : ℝ) * Z := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
  have he := pow_le_pow_left₀ (sum_nonneg fun d _ => abs_nonneg (w d)) hweights 2
  rw [← pow_mul] at he
  exact h.trans (add_le_add_right he _)

end PowerfreeOptimize

namespace PowerfreeHarmonic
open Finset

private noncomputable def H (Z : ℕ) : ℝ := ∑ n ∈ Icc 1 Z, (n : ℝ)⁻¹

private theorem H_nonneg (Z : ℕ) : 0 ≤ H Z := sum_nonneg fun n _ => by positivity

private theorem H_mono {A B : ℕ} (hab : A ≤ B) : H A ≤ H B :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hab) (fun _ _ _ => by positivity)

private theorem harmonic_multiples (Z : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ Icc 1 Z, if d ∣ n then (n : ℝ)⁻¹ else 0) = (d : ℝ)⁻¹ * H (Z / d) := by
  let e : ℕ ↪ ℕ := ⟨fun q => d*q, mul_right_injective₀ hd.ne'⟩
  have heq : (Icc 1 Z).filter (fun n => d ∣ n) = (Icc 1 (Z/d)).map e := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn,⟨q,rfl⟩⟩ := mem_filter.mp hn
      have hq : 1 ≤ q := by
        have ha := (mem_Icc.mp hn).1
        by_contra h
        have hp : q=0 := by omega
        simp [hp] at ha
      refine mem_map.mpr ⟨q,mem_Icc.mpr ⟨hq,?_⟩, rfl⟩
      exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using (mem_Icc.mp hn).2)
    · intro hn
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hn
      obtain ⟨hq0,hqZ⟩ := mem_Icc.mp hq
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hq0,?_⟩,dvd_mul_right _ _⟩
      change d*q ≤ Z
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hqZ
  rw [← sum_filter, heq, sum_map]
  simp [e, H, Nat.cast_mul, mul_sum, mul_comm]

private theorem harmonic_multiples_le (Z : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ Icc 1 Z, if d ∣ n then (n : ℝ)⁻¹ else 0) ≤ (d : ℝ)⁻¹ * H Z := by
  rw [harmonic_multiples Z hd]
  exact mul_le_mul_of_nonneg_left (H_mono (Nat.div_le_self _ _)) (by positivity)

private theorem square_telescope (Z : ℕ) (hZ : 2 ≤ Z) :
    ∑ n ∈ Icc 2 Z, ((n : ℝ)^2)⁻¹ ≤ 3/4 - (Z : ℝ)⁻¹ := by
  induction Z, hZ using Nat.le_induction with
  | base => norm_num [Finset.Icc_self]
  | succ Z hZ ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hZ' : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
    have hstep : (((Z+1 : ℕ) : ℝ)^2)⁻¹ ≤ (Z : ℝ)⁻¹ - (((Z+1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      have hpos : 0 < (Z : ℝ)+1 := by positivity
      rw [inv_sub_inv hZ'.ne' hpos.ne']
      have H : (Z : ℝ) * ((Z : ℝ) + 1) ≤ ((Z : ℝ) + 1)^2 := by
        nlinarith
      simpa only [add_sub_cancel_left, one_div] using inv_anti₀ (mul_pos hZ' hpos) H
    linarith

/-- A weighted count of square-free integers not divisible by one
prime, using only the union bound and a telescoping square sum. -/
theorem squarefree_coprime_harmonic_lower {Z p : ℕ} (hZ : 2 ≤ Z)
    (hp : p.Prime) (hp7 : 7 ≤ p) :
    H Z / 10 ≤ ∑ n ∈ (Icc 1 Z).filter (fun n => Squarefree n ∧ ¬ p ∣ n),
      (n : ℝ)⁻¹ := by
  classical
  let weight := fun n : ℕ => (n : ℝ)⁻¹
  let S := Icc 1 Z
  let T := Icc 2 Z
  have hhit : ∀ n ∈ S, ¬ (Squarefree n ∧ ¬ p ∣ n) →
      p ∣ n ∨ ∃ q ∈ T, q^2 ∣ n := by
    intro n hn h
    by_cases hpn : p ∣ n
    · exact Or.inl hpn
    · right
      have hns : ¬ Squarefree n := fun hf => h ⟨hf,hpn⟩
      rw [Nat.squarefree_iff_prime_squarefree] at hns
      push Not at hns
      obtain ⟨q,hq,hqn⟩ := hns
      have hn0 : 0 < n := (mem_Icc.mp hn).1
      have hqtop := Nat.le_of_dvd hn0 hqn
      have hqN : q ≤ n := (Nat.le_mul_of_pos_right _ hq.pos).trans hqtop
      exact ⟨q,mem_Icc.mpr ⟨hq.two_le,hqN.trans (mem_Icc.mp hn).2⟩,by simpa [pow_two]⟩
  have hpoint (n : ℕ) (hn : n ∈ S) :
      weight n ≤ (if Squarefree n ∧ ¬p ∣ n then weight n else 0) +
        (if p ∣ n then weight n else 0) +
        ∑ q ∈ T, if q^2 ∣ n then weight n else 0 := by
    have hw : 0 ≤ weight n := by positivity
    have hsum : 0 ≤ ∑ q ∈ T, if q^2 ∣ n then weight n else 0 :=
      sum_nonneg fun _ _ => by split_ifs <;> simp [hw]
    by_cases hnP : Squarefree n ∧ ¬p ∣ n
    · simp only [if_pos hnP]
      linarith [show 0 ≤ (if p ∣ n then weight n else 0) by split_ifs <;> simp [hw]]
    · have H' := hhit n hn hnP
      rcases H' with hpn | ⟨q,hq,hqn⟩
      · simp only [if_neg hnP, if_pos hpn, zero_add]
        linarith
      · have hqsum : weight n ≤ ∑ j ∈ T, if j^2 ∣ n then weight n else 0 := by
          have hqsum' := single_le_sum (f := fun j => if j^2 ∣ n then weight n else 0)
            (fun j _ => by split_ifs <;> simp [hw]) hq
          simpa [hqn] using hqsum'
        simp only [if_neg hnP, zero_add]
        linarith [show 0 ≤ (if p ∣ n then weight n else 0) by split_ifs <;> simp [hw]]
  have hsum := sum_le_sum hpoint
  simp only [sum_add_distrib] at hsum
  rw [sum_comm (s := S) (t := T)] at hsum
  have hsqsum : (∑ q ∈ T, ∑ n ∈ S, if q^2 ∣ n then weight n else 0) ≤ (3/4) * H Z := by
    calc
      _ ≤ ∑ q ∈ T, (((q : ℝ)^2)⁻¹) * H Z := by
        refine sum_le_sum fun q hq => ?_
        have hq0 : 0 < q := (by decide : 0 < 2).trans_le (mem_Icc.mp hq).1
        simpa [S,weight] using harmonic_multiples_le Z (pow_pos hq0 2)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((square_telescope Z hZ).trans (sub_le_self _ (by positivity))) (H_nonneg Z)
  have hps : (∑ n ∈ S, if p ∣ n then weight n else 0) ≤ (1/7 : ℝ) * H Z := by
    refine (harmonic_multiples_le Z hp.pos).trans ?_
    exact mul_le_mul_of_nonneg_right (by
      have hr : (7 : ℝ) ≤ p := by exact_mod_cast hp7
      simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 7) hr) (H_nonneg Z)
  change H Z ≤ _ at hsum
  rw [← sum_filter] at hsum
  linarith [H_nonneg Z]

end PowerfreeHarmonic

namespace PowerfreeHarmonic
open Finset

private theorem H_eq_harmonic (Z : ℕ) : H Z = (harmonic Z : ℝ) := by
  let e : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
  have h : (Icc 1 Z) = (range Z).map e := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn0,hnZ⟩ := mem_Icc.mp hn
      exact mem_map.mpr ⟨n-1,mem_range.mpr (by omega),Nat.sub_add_cancel hn0⟩
    · intro hn
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hn
      have hqZ := mem_range.mp hq
      exact mem_Icc.mpr (show 1 ≤ q+1 ∧ q+1 ≤ Z by omega)
  rw [H,h,sum_map,harmonic]
  simp [e, Nat.succ_eq_add_one]

/-- Explicit Selberg upper-bound sieve for any residue class modulo
a positive power of a prime ≥ 7. The interval must start above the
sieve limit Z; the error is exactly controlled by Z⁴. -/
theorem primes_prime_power_progression_bound {L U p k v Z : ℕ}
    (hLU : L ≤ U) (hp : p.Prime) (hp7 : 7 ≤ p) (hk : 0 < k)
    (hZ : Z < L) (hZ2 : 2 ≤ Z) :
    (((Ico L U).filter (fun n => n ≡ v [MOD p^k] ∧ n.Prime)).card : ℝ) ≤
      10 * ((U : ℝ) - L) / (((p^k : ℕ) : ℝ) * Real.log (Z+1)) + (Z : ℝ)^4 := by
  classical
  let m := p^k
  let D := (Icc 1 Z).filter (fun d => Squarefree d ∧ m.Coprime d)
  let G : ℝ := ∑ d ∈ D, ((Nat.totient d : ℝ)⁻¹)
  have hmc (d : ℕ) : m.Coprime d ↔ ¬ p ∣ d := by
    rw [← hp.coprime_iff_not_dvd]
    constructor
    · intro hc
      exact hc.of_dvd_left (dvd_pow_self p hk.ne')
    · exact fun hc => hc.pow_left k
  have hD : D = (Icc 1 Z).filter (fun d => Squarefree d ∧ ¬p ∣ d) := by
    ext n
    simp [D,hmc]
  have hg₀ := squarefree_coprime_harmonic_lower hZ2 hp hp7
  have hg : H Z / 10 ≤ G := by
    refine hg₀.trans ?_
    rw [← hD]
    apply sum_le_sum
    intro d hd
    exact inv_anti₀
      (by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1)
      (by exact_mod_cast Nat.totient_le d)
  have hlog : Real.log ((Z : ℝ) + 1) ≤ H Z := by
    rw [H_eq_harmonic]
    simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic Z
  have hlogpos : 0 < Real.log ((Z : ℝ) + 1) := by
    apply Real.log_pos
    have h : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
    linarith
  have hinv : G⁻¹ ≤ 10 / Real.log ((Z : ℝ) + 1) := by
    have hPos : 0 < Real.log ((Z : ℝ) + 1) / 10 := by positivity
    have H1 := inv_anti₀ hPos ((div_le_div_of_nonneg_right hlog (by norm_num : (0 : ℝ) ≤ 10)).trans hg)
    simpa only [inv_div] using H1
  have h := PowerfreeOptimize.primes_progression_optimized_bound (v := v) hLU
      (pow_pos hp.pos k) hZ (by omega : 1 ≤ Z)
  simp only [filter_filter] at h
  change _ ≤ _
  refine h.trans (add_le_add_left ?_ _)
  have hnum : 0 ≤ (U : ℝ) - L := sub_nonneg.mpr (by exact_mod_cast hLU)
  have hcomp := mul_le_mul_of_nonneg_left hinv
    (div_nonneg hnum (Nat.cast_nonneg m))
  convert hcomp using 1; ring

end PowerfreeHarmonic

namespace PowerfreeCongruence

/-- If p² does not divide C, one power of p is lost at most,
and no power is lost unless p already divides C. -/
theorem square_congruence_unique {p A C x y : ℕ} (hp : p.Prime)
    (hC : ¬ p^2 ∣ C) (hx : p^2 ∣ x*A + (A+C)) (hy : p^2 ∣ y*A + (A+C)) :
    Nat.ModEq (if p ∣ C then p else p^2) x y := by
  have hmod : Nat.ModEq (p^2) (x*A) (y*A) :=
    Nat.ModEq.add_right_cancel' (A+C) (hx.modEq_zero_nat.trans hy.zero_modEq_nat)
  have hpPow : p ∣ p^2 := by rw [pow_two]; exact dvd_mul_right p p
  have hnoA : ¬ p^2 ∣ A := by
    intro h
    have hab : p^2 ∣ A+C :=
      (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h x)).mpr hx
    exact hC ((Nat.dvd_add_iff_right h).mpr hab)
  by_cases ha : p ∣ A
  · have hC' : p ∣ C := by
      have hab : p ∣ A+C :=
        (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right ha x)).mpr (hpPow.trans hx)
      exact (Nat.dvd_add_iff_right ha).mpr hab
    obtain ⟨k, hk⟩ := ha
    have hk' : ¬ p ∣ k := by
      rintro ⟨t, ht⟩
      exact hnoA ⟨t, by rw [hk, ht, pow_two, Nat.mul_assoc]⟩
    rw [if_pos hC']
    have hnew : Nat.ModEq (p*p) ((x*k)*p) ((y*k)*p) := by
      simpa [pow_two, hk, mul_assoc, mul_comm p k] using hmod
    exact (hnew.mul_right_cancel' hp.ne_zero).cancel_right_of_coprime
      (hp.coprime_iff_not_dvd.mpr hk')
  · have hxy : Nat.ModEq (p^2) x y := hmod.cancel_right_of_coprime
      ((hp.coprime_iff_not_dvd.mpr ha).pow_left _)
    by_cases hC' : p ∣ C
    · simpa [hC'] using hxy.of_dvd hpPow
    · simpa [hC'] using hxy

/-- A dyadic interval contains at most M/m+1 integers in a given
residue; use the quotient of its translated index as an injection. -/
theorem card_interval_residue_le {m M L a : ℕ} (_hm : 0 < m) :
    ((Finset.Ico L (L + M)).filter (fun x => Nat.ModEq m x a)).card ≤ M/m + 1 := by
  classical
  let S := (Finset.Ico L (L + M)).filter (fun x => Nat.ModEq m x a)
  let f := fun x : ℕ => (x-L)/m
  have hmap : ∀ x ∈ S, f x ∈ Finset.range (M/m+1) := by
    intro x hx
    have hxb := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1)
    have h : (x-L)/m ≤ M/m := Nat.div_le_div_right (show x-L ≤ M by omega)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
  have hInj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y := by
    intro x hx y hy h
    obtain ⟨hxB, hxa⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyB, hya⟩ := Finset.mem_filter.mp hy
    have hxl := (Finset.mem_Ico.mp hxB).1
    have hyl := (Finset.mem_Ico.mp hyB).1
    have hrem : (x-L) % m = (y-L) % m :=
      Nat.ModEq.sub hxl hyl (hxa.trans hya.symm) Nat.ModEq.rfl
    change (x-L)/m = (y-L)/m at h
    have hdecomp : x-L = y-L := by
      rw [← Nat.mod_add_div (x-L) m, ← Nat.mod_add_div (y-L) m, hrem, h]
    omega
  calc
    S.card ≤ (Finset.range (M/m+1)).card :=
      Finset.card_le_card_of_injOn f hmap hInj
    _ = M/m+1 := Finset.card_range _

end PowerfreeCongruence

namespace PowerfreeMid
open Finset

/-- For any fixed cofactor C, a prime-square constraint on q A + A + C
charges the loss of one p-power only if p already divides C. -/
theorem prime_square_class_bound {L U p A C Z : ℕ} (hLU : L ≤ U)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hC : ¬ p^2 ∣ C)
    (hZ : Z < L) (hZ2 : 2 ≤ Z) :
    let e : ℕ := if p ∣ C then 1 else 2
    (((Ico L U).filter (fun q => q.Prime ∧ p^2 ∣ q*A + (A+C))).card : ℝ) ≤
      10 * ((U : ℝ) - L) / (((p^e : ℕ) : ℝ) * Real.log (Z+1)) + (Z : ℝ)^4 := by
  let T := (Ico L U).filter (fun q => q.Prime ∧ p^2 ∣ q*A + (A+C))
  let e : ℕ := if p ∣ C then 1 else 2
  change (T.card : ℝ) ≤ _
  have he : 0 < e := by dsimp [e]; split_ifs <;> decide
  by_cases hne : T.Nonempty
  · obtain ⟨v,hv⟩ := hne
    have hvD := (mem_filter.mp hv).2.2
    have hsub : T ⊆ (Ico L U).filter (fun q => q ≡ v [MOD p^e] ∧ q.Prime) := by
      intro q hq
      obtain ⟨hqR,hqp,hqD⟩ := mem_filter.mp hq
      have hh := PowerfreeCongruence.square_congruence_unique hp hC hqD hvD
      have hqV : Nat.ModEq (p^e) q v := by
        by_cases h : p ∣ C <;> simpa [e,h] using hh
      exact mem_filter.mpr ⟨hqR,hqV,hqp⟩
    have hcard : (T.card : ℝ) ≤ (((Ico L U).filter
        (fun q => q ≡ v [MOD p^e] ∧ q.Prime)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    exact hcard.trans (PowerfreeHarmonic.primes_prime_power_progression_bound
      (v := v) hLU hp hp7 he hZ hZ2)
  · have hE := not_nonempty_iff_eq_empty.mp hne
    rw [hE,card_empty,Nat.cast_zero]
    have hlen : 0 ≤ (U : ℝ) - L := sub_nonneg.mpr (by exact_mod_cast hLU)
    have hz : (1 : ℝ) < Z+1 := by
      have hz' : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
      linarith
    have hl := Real.log_nonneg hz.le
    positivity

private theorem cofactor_weight {K p : ℕ} (hp : 0 < p) :
    (∑ C ∈ Icc 1 K, (C : ℝ)⁻¹ * ((p : ℝ)⁻¹ ^ 2 +
      (if p ∣ C then (p : ℝ)⁻¹ else 0))) ≤
      2 * PowerfreeHarmonic.H K * (p : ℝ)⁻¹ ^ 2 := by
  let S := Icc 1 K
  let A : ℝ := (p : ℝ)⁻¹
  change (∑ C ∈ S, (C : ℝ)⁻¹ * (A^2 + (if p ∣ C then A else 0))) ≤
    2 * PowerfreeHarmonic.H K * A^2
  have hb : (∑ C ∈ S, if p ∣ C then (C : ℝ)⁻¹ else 0) ≤ A * PowerfreeHarmonic.H K :=
    PowerfreeHarmonic.harmonic_multiples_le K hp
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ = PowerfreeHarmonic.H K * A^2 +
        (∑ C ∈ S, if p ∣ C then (C : ℝ)⁻¹ else 0) * A := by
      simp only [mul_add, sum_add_distrib, ← sum_mul]
      rw [show (∑ i ∈ S, (i : ℝ)⁻¹) = PowerfreeHarmonic.H K by rfl]
      congr 1
      rw [sum_mul]
      apply sum_congr rfl
      intro C hC
      split_ifs <;> simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hb hA
      nlinarith

/-- Sum the fixed-cofactor progression bounds over all cofactors up
to K. The singular congruence contributes no extra inverse-prime
power after the additional constraint p∣C is counted. -/
theorem prime_square_cofactor_bound {L N K p Z : ℕ} (A : ℕ → ℕ)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hZ : Z < L) (hZ2 : 2 ≤ Z) :
    (∑ C ∈ Icc 1 K, if p^2 ∣ C then 0 else
      (((Ico L (N/C+1)).filter (fun q => q.Prime ∧
        p^2 ∣ q*(A C) + (A C+C))).card : ℝ)) ≤
      (20 * (N : ℝ) / Real.log (Z+1)) * PowerfreeHarmonic.H K * (p : ℝ)⁻¹^2 +
      (K : ℝ) * (Z : ℝ)^4 := by
  classical
  let A' : ℝ := (p : ℝ)⁻¹
  let V : ℝ := 10 * (N : ℝ) / Real.log (Z+1)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog : 0 < Real.log ((Z : ℝ)+1) := by
    apply Real.log_pos
    have hz : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
    linarith
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  have hz' : 0 ≤ (Z : ℝ)^4 := by positivity
  have hlocal (C : ℕ) (hC : C ∈ Icc 1 K) :
      (if p^2 ∣ C then (0 : ℝ) else (((Ico L (N/C+1)).filter (fun q =>
        q.Prime ∧ p^2 ∣ q*(A C) + (A C+C))).card : ℝ)) ≤
        V * ((C : ℝ)⁻¹ * (A'^2 + (if p ∣ C then A' else 0))) + (Z : ℝ)^4 := by
    have hc : (0 : ℝ) < C := by exact_mod_cast (mem_Icc.mp hC).1
    have hI : 0 ≤ (if p ∣ C then A' else 0) := by split_ifs <;> simp [hA']
    have hpos : 0 ≤ V * ((C : ℝ)⁻¹ * (A'^2 + (if p ∣ C then A' else 0))) + (Z : ℝ)^4 := by
      positivity
    by_cases h : p^2 ∣ C
    · simpa [h] using hpos
    rw [if_neg h]
    by_cases hh : L ≤ N/C+1
    · have hcount := prime_square_class_bound (A := A C) hh hp hp7 h hZ hZ2
      have hlen : ((N/C+1 : ℕ) : ℝ) - L ≤ (N : ℝ) / C := by
        have hl : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
        have hc' : ((N/C : ℕ) : ℝ) ≤ (N : ℝ) / C := Nat.cast_div_le
        push_cast
        linarith
      have hpwr : 0 < (((p ^ (if p ∣ C then 1 else 2) : ℕ) : ℝ) * Real.log (Z+1)) := by positivity
      have hb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by norm_num : (0 : ℝ) ≤ 10)) hpwr.le
      apply hcount.trans
      apply add_le_add_left
      refine hb.trans ?_
      by_cases hpC : p ∣ C
      · simp only [if_pos hpC, pow_one, A']
        have hbase : 10 * ((N : ℝ) / C) / ((p : ℝ) * Real.log (Z + 1)) =
            V * ((C : ℝ)⁻¹ * ((p : ℝ)⁻¹)) := by dsimp [V]; ring
        rw [hbase]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)) hV
      · simp only [if_neg hpC, add_zero, A']
        push_cast
        dsimp [V]
        ring_nf
        rfl
    · have ht : Ico L (N/C+1) = ∅ := Finset.Ico_eq_empty (by omega)
      simpa [ht] using hpos
  have hsum := sum_le_sum fun C hC => hlocal C hC
  simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  have hmain := mul_le_mul_of_nonneg_left (cofactor_weight (K := K) hp.pos) hV
  refine hsum.trans ((add_le_add_left hmain _).trans_eq ?_)
  dsimp only [V,A']
  ring

private theorem square_tail_aux {B P : ℕ} (hB : 0 < B) (hBP : B ≤ P) :
    (∑ q ∈ Icc (B+1) P, ((q : ℝ)^2)⁻¹) ≤ (B : ℝ)⁻¹ - (P : ℝ)⁻¹ := by
  induction P, hBP using Nat.le_induction with
  | base =>
    have he : Icc (B+1) B = ∅ := Finset.Icc_eq_empty (by omega)
    simp
  | succ P hP ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hP' : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    have hstep : (((P+1 : ℕ) : ℝ)^2)⁻¹ ≤ (P : ℝ)⁻¹ - (((P+1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      have hpos : 0 < (P : ℝ)+1 := by positivity
      rw [inv_sub_inv hP'.ne' hpos.ne']
      have H : (P : ℝ) * ((P : ℝ) + 1) ≤ ((P : ℝ) + 1)^2 := by nlinarith
      simpa only [add_sub_cancel_left, one_div] using inv_anti₀ (mul_pos hP' hpos) H
    linarith

private theorem square_tail {B P : ℕ} (hB : 0 < B) :
    (∑ q ∈ Icc (B+1) P, ((q : ℝ)^2)⁻¹) ≤ (B : ℝ)⁻¹ := by
  by_cases h : B ≤ P
  · exact (square_tail_aux hB h).trans (sub_le_self _ (by positivity))
  · have he : Icc (B+1) P = ∅ := Finset.Icc_eq_empty (by omega)
    rw [he,sum_empty]
    positivity

/-- Counting certificates for all intermediate large primes, where
B<p≤P, with the local square-divisor exception on the input removed. -/
theorem prime_square_intermediate_budget {L N K B P Z : ℕ} (A : ℕ → ℕ)
    (hB : 6 ≤ B) (hZ : Z < L) (hZ2 : 2 ≤ Z) :
    (∑ p ∈ (Icc (B+1) P).filter Nat.Prime, ∑ C ∈ Icc 1 K, if p^2 ∣ C then 0 else
      (((Ico L (N/C+1)).filter (fun q => q.Prime ∧
        p^2 ∣ q*(A C)+(A C+C))).card : ℝ)) ≤
      (20 * (N : ℝ) / Real.log (Z+1)) * PowerfreeHarmonic.H K * (B : ℝ)⁻¹ +
      (P : ℝ) * (K : ℝ) * (Z : ℝ)^4 := by
  let D := (Icc (B+1) P).filter Nat.Prime
  let v := (20 * (N : ℝ) / Real.log (Z+1)) * PowerfreeHarmonic.H K
  let w := (K : ℝ) * (Z : ℝ)^4
  have hlog : 0 ≤ Real.log ((Z : ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) Z])
  have hv : 0 ≤ v := by
    dsimp [v]
    exact mul_nonneg (div_nonneg (by positivity) hlog) (PowerfreeHarmonic.H_nonneg K)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have h1 : ∀ p ∈ D, 7 ≤ p ∧ p.Prime := by
    intro p hp;
    obtain ⟨hb,hp'⟩ := mem_filter.mp hp
    exact ⟨by have h := (mem_Icc.mp hb).1; omega, hp'⟩
  have hloc := sum_le_sum (s := D) (fun p hp => prime_square_cofactor_bound (K := K) (N := N) A (h1 p hp).2 (h1 p hp).1 hZ hZ2)
  rw [mul_assoc (P : ℝ)]
  change _ ≤ v * (B : ℝ)⁻¹ + (P : ℝ) * w
  refine hloc.trans ?_
  change (∑ p ∈ D, (v * (p : ℝ)⁻¹ ^ 2 + w)) ≤ v * (B : ℝ)⁻¹ + (P : ℝ) * w
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hv
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
    simpa only [inv_pow] using (square_tail (B := B) (P := P) (by omega))
  · apply mul_le_mul_of_nonneg_right _ hw
    have hh : D.card ≤ P := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hh

/-- Project intermediate-square certificates back to the counted
inputs. This does not charge multiplicity of the hidden witnesses. -/
theorem intermediate_input_bound {L N K B P Z : ℕ} (A : ℕ → ℕ) (S : Finset ℕ)
    (hB : 6 ≤ B) (hZ : Z < L) (hZ2 : 2 ≤ Z)
    (hcover : ∀ n ∈ S, ∃ p C q : ℕ, p.Prime ∧ B < p ∧ p ≤ P ∧
      1 ≤ C ∧ C ≤ K ∧ ¬p^2 ∣ C ∧ q.Prime ∧ L ≤ q ∧
      C*q = n ∧ n ≤ N ∧ p^2 ∣ q*(A C)+(A C+C)) :
    (S.card : ℝ) ≤
      (20 * (N : ℝ) / Real.log (Z+1)) * PowerfreeHarmonic.H K * (B : ℝ)⁻¹ +
      (P : ℝ) * (K : ℝ) * (Z : ℝ)^4 := by
  classical
  let D := (Icc (B+1) P).filter Nat.Prime
  let Q := fun p C : ℕ => if p^2 ∣ C then ∅ else
    (Ico L (N/C+1)).filter (fun q => q.Prime ∧ p^2 ∣ q*(A C)+(A C+C))
  let T := fun p : ℕ => (Icc 1 K).biUnion (fun C => (Q p C).image fun q => C*q)
  let U := D.biUnion T
  have hsub : S ⊆ U := by
    intro n hn
    obtain ⟨p,C,q,hp,hpb,hpP,hC,hCK,hCp,hq,hqL,hnEq,hnN,hdiv⟩ := hcover n hn
    have hqU : q < N/C+1 := Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le hC).mpr (by simpa [mul_comm,hnEq] using hnN))
    have hpD : p ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨hpb,hpP⟩,hp⟩
    have hqQ : q ∈ Q p C := by
      dsimp only [Q]
      rw [if_neg hCp]
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hqL,hqU⟩,hq,hdiv⟩
    exact mem_biUnion.mpr ⟨p,hpD,mem_biUnion.mpr ⟨C,mem_Icc.mpr ⟨hC,hCK⟩,
      mem_image.mpr ⟨q,hqQ,hnEq⟩⟩⟩
  have hcard : S.card ≤ ∑ p ∈ D, ∑ C ∈ Icc 1 K, (Q p C).card := by
    calc
      _ ≤ U.card := card_le_card hsub
      _ ≤ ∑ p ∈ D, (T p).card := card_biUnion_le
      _ ≤ _ := sum_le_sum fun p _ => card_biUnion_le.trans
        (sum_le_sum fun C _ => card_image_le)
  have hreal : (S.card : ℝ) ≤ ∑ p ∈ D, ∑ C ∈ Icc 1 K, ((Q p C).card : ℝ) := by
    exact_mod_cast hcard
  simp only [Q, apply_ite (f := card), card_empty, Nat.cast_ite, Nat.cast_zero] at hreal
  exact hreal.trans (prime_square_intermediate_budget A hB hZ hZ2)

end PowerfreeMid

namespace PowerfreePrimeWindows
open Filter Asymptotics Finset
open scoped Topology
open Nat Real

/-- Chebyshev's elementary lower bound in a form suited to wide
geometric windows, without a prime number theorem. -/
theorem eventually_theta_half :
    ∀ᶠ x : ℝ in atTop, (Real.log 2/2)*x ≤ Chebyshev.theta x := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ho := (isLittleO_log_rpow_atTop (r := (1/2 : ℝ)) (by norm_num)).bound
    (show 0 < Real.log 2 / 16 by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (16 : ℝ), ho] with x hx hx16 ho'
  have hx0 : 0 ≤ x := by linarith
  have hlam : Real.log x ≤ (Real.log 2 / 16) * Real.sqrt x := by
    simp only [Real.norm_eq_abs, ←Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg x),
      abs_of_nonneg (Real.log_nonneg hx)] at ho'
    exact ho'
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have hs1 : 1 ≤ Real.sqrt x := by
    simpa using Real.sqrt_le_sqrt hx
  have hsl : Real.sqrt x ≤ x := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg x) (show 0 ≤ Real.sqrt x - 1 by linarith)]
  have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hxplus : Real.log (x+2) ≤ Real.log 3 + Real.log x := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : x ≠ 0)]
    exact Real.log_le_log (by positivity) (by linarith)
  have ha : Real.log x ≤ (Real.log 2 / 16) * x :=
    hlam.trans (mul_le_mul_of_nonneg_left hsl (by positivity))
  have hb : Real.sqrt x * Real.log x ≤ (Real.log 2 / 16) * x := by
    calc
      _ ≤ Real.sqrt x * ((Real.log 2 / 16) * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hlam (Real.sqrt_nonneg _)
      _ = (Real.log 2 / 16) * (Real.sqrt x * Real.sqrt x) := by ring
      _ = _ := by rw [hs]
  have hc := Chebyshev.theta_ge' hx
  have hd := mul_le_mul_of_nonneg_right hx16 h2.le
  linarith

private theorem theta_window (a b : ℕ) (hab : a ≤ b) :
    (∑ p ∈ (Nat.primesLE b \ Nat.primesLE a), Real.log p) =
      Chebyshev.theta b - Chebyshev.theta a := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    sum_sdiff_eq_sub (Nat.primesLE_mono hab)]

/-- Compare harmonic prime mass to Chebyshev mass within a window. -/
theorem prime_window_weight (a b : ℕ) (ha : 1 < a) (hab : a ≤ b) :
    let S := Nat.primesLE b \ Nat.primesLE a
    (Chebyshev.theta b - Chebyshev.theta a) / ((b : ℝ) * Real.log b) ≤
      (∑ p ∈ S, (p : ℝ)⁻¹) ∧
    (∑ p ∈ S, (p : ℝ)⁻¹) ≤
      (Chebyshev.theta b - Chebyshev.theta a) / ((a : ℝ) * Real.log a) := by
  let S := Nat.primesLE b \ Nat.primesLE a
  change _ ≤ (∑ p ∈ S, (p : ℝ)⁻¹) ∧ (∑ p ∈ S, (p : ℝ)⁻¹) ≤ _
  have haR : (1 : ℝ) < a := by exact_mod_cast ha
  have hbR : (1 : ℝ) < b := haR.trans_le (by exact_mod_cast hab)
  have haP : 0 < (a : ℝ) * Real.log a := mul_pos (by linarith) (Real.log_pos haR)
  have hbP : 0 < (b : ℝ) * Real.log b := mul_pos (by linarith) (Real.log_pos hbR)
  have hS (p : ℕ) (hp : p ∈ S) : (a : ℝ) ≤ p ∧ (p : ℝ) ≤ b := by
    obtain ⟨hb,ha'⟩ := mem_sdiff.mp hp
    obtain ⟨hbp,hpp⟩ := Nat.mem_primesLE.mp hb
    exact ⟨by exact_mod_cast (le_of_lt (lt_of_not_ge
      (fun h => ha' (Nat.mem_primesLE.mpr ⟨h,hpp⟩)))),
      by exact_mod_cast hbp⟩
  rw [← theta_window a b hab]
  change (∑ p ∈ S, Real.log p) / ((b : ℝ) * Real.log b) ≤ _ ∧
    _ ≤ (∑ p ∈ S, Real.log p) / ((a : ℝ) * Real.log a)
  simp only [div_eq_mul_inv, sum_mul]
  constructor
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨hpA,hpB⟩ := hS p hp
    have hr : (1 : ℝ) < p := haR.trans_le hpA
    have hl := Real.log_le_log (by linarith : (0:ℝ)<p) hpB
    have hp0 : 0 < (p : ℝ) := by linarith
    have hprod : (p : ℝ) * Real.log p ≤ (b : ℝ) * Real.log b :=
      mul_le_mul hpB hl (Real.log_pos hr).le (by linarith)
    have h : Real.log p / ((b : ℝ) * Real.log b) ≤ 1 / (p : ℝ) := (div_le_div_iff₀ hbP hp0).mpr (by simpa [mul_comm] using hprod)
    simpa [div_eq_mul_inv, one_mul] using h
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨hpA,_⟩ := hS p hp
    have hr : (1 : ℝ) < p := haR.trans_le hpA
    have hl := Real.log_le_log (by linarith : (0:ℝ)<a) hpA
    have hp0 : 0 < (p : ℝ) := by linarith
    have hprod : (a : ℝ) * Real.log a ≤ (p : ℝ) * Real.log p :=
      mul_le_mul hpA hl (Real.log_pos haR).le hp0.le
    have h : 1 / (p : ℝ) ≤ Real.log p / ((a : ℝ) * Real.log a) := (div_le_div_iff₀ hp0 haP).mpr (by simpa [mul_comm] using hprod)
    simpa [div_eq_mul_inv, one_mul] using h

/-- Uniform upper bound on the reciprocal-prime mass of a dyadic bin. -/
theorem prime_dyadic_upper (n : ℕ) (hn : 1 < n) :
    (∑ p ∈ (Nat.primesLE (2*n) \ Nat.primesLE n), (p : ℝ)⁻¹) ≤
      2 * Real.log 4 / Real.log n := by
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hab : n ≤ 2*n := by omega
  have h := (prime_window_weight n (2*n) hn hab).2
  refine h.trans ?_
  have hθ := Chebyshev.theta_le_log4_mul_x (x := ((2*n : ℕ) : ℝ)) (by positivity)
  have hs := Chebyshev.theta_nonneg (n : ℝ)
  have h₁ : Chebyshev.theta (↑(2*n) : ℝ) - Chebyshev.theta (n : ℝ) ≤
     2 * Real.log 4 * (n : ℝ) := by push_cast at hθ ⊢; nlinarith
  have hc := div_le_div_of_nonneg_right h₁ (mul_nonneg hn0.le (Real.log_pos h1).le)
  convert hc using 1
  field_simp

/-- Every large multiplicative window of ratio sixteen has a positive
Chebyshev-scale reciprocal-prime mass. -/
theorem eventually_prime_wide_lower :
    ∀ᶠ n : ℕ in atTop,
      (3 * Real.log 2) / (8 * Real.log ((16*n : ℕ) : ℝ)) ≤
        (∑ p ∈ (Nat.primesLE (16*n) \ Nat.primesLE n), (p : ℝ)⁻¹) := by
  have hh : Tendsto (fun n : ℕ => ((16*n : ℕ) : ℝ)) atTop atTop := by
    have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun n => ?_) h
    exact_mod_cast (by omega : n ≤ 16*n)
  filter_upwards [hh.eventually eventually_theta_half, eventually_ge_atTop (2 : ℕ)] with n ht hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) hn0.le
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  rw [hlog] at hθ
  have h₁ : 6 * Real.log 2 * (n : ℝ) ≤
     Chebyshev.theta (↑(16*n) : ℝ) - Chebyshev.theta (n : ℝ) := by
    push_cast at ht ⊢
    nlinarith
  have hab : n ≤ 16*n := by omega
  have hn' : (1 : ℝ) < (↑(16*n) : ℝ) := by exact_mod_cast (by omega : 1 < 16*n)
  have h := (prime_window_weight n (16*n) (by omega) hab).1
  refine le_trans ?_ h
  have hh := div_le_div_of_nonneg_right h₁
    (mul_nonneg (by positivity : 0 ≤ (↑(16*n) : ℝ)) (Real.log_pos hn').le)
  convert hh using 1
  push_cast
  field_simp; ring

/-- Harmonic mass of a window splits exactly at any intermediate cut. -/
noncomputable def mass (a b : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE b \ Nat.primesLE a), (p : ℝ)⁻¹

theorem mass_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    mass a c = mass a b + mass b c := by
  unfold mass
  rw [sum_sdiff_eq_sub (Nat.primesLE_mono (hab.trans hbc)),
    sum_sdiff_eq_sub (Nat.primesLE_mono hab), sum_sdiff_eq_sub (Nat.primesLE_mono hbc)]
  ring

/-- The cost of a log-width is at most its number of dyadic bins
times the first-bin upper bound. -/
theorem dyadic_many_upper (a J : ℕ) (ha : 1 < a) :
    mass a (2^J*a) ≤ (J : ℝ) * (2 * Real.log 4 / Real.log a) := by
  induction J with
  | zero => simp [mass]
  | succ J ih =>
    let b := 2^J*a
    have hab : a ≤ b := by
      change a ≤ _ * a
      exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    have hbc : b ≤ 2*b := by omega
    have hba : 1 < b := ha.trans_le hab
    have hlog : Real.log a ≤ Real.log b := Real.log_le_log
      (by exact_mod_cast ha.trans' (by decide : 0 < 1)) (by exact_mod_cast hab)
    have hlogA : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
    have hlogB : 0 < Real.log b := hlogA.trans_le hlog
    have h := (prime_dyadic_upper b hba).trans
      (div_le_div_of_nonneg_left (by positivity) hlogA hlog)
    have hs : 2^(J+1)*a = 2*b := by dsimp [b]; ring
    rw [hs, mass_split hab hbc, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih h

/-- A stack of fixed-ratio wide bins supplies a lower bound on
prime reciprocal mass depending only on the final log scale. -/
theorem eventually_wide_many_lower :
    ∀ᶠ a : ℕ in atTop, ∀ J : ℕ,
      (J : ℝ) * ((3 * Real.log 2) / (8 * Real.log ((16^J*a : ℕ) : ℝ))) ≤
        mass a (16^J*a) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_prime_wide_lower
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2 : ℕ)] with a haN ha J
  induction J with
  | zero => simp [mass]
  | succ J ih =>
    let b := 16^J*a
    have hab : a ≤ b := by
      change a ≤ _ * a
      exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    have hbc : b ≤ 16*b := by omega
    have hlog : Real.log b ≤ Real.log ((16*b : ℕ) : ℝ) := Real.log_le_log
      (by exact_mod_cast (by omega : 0 < b)) (by exact_mod_cast hbc)
    have hlogB : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
    have hm : (3 * Real.log 2) / (8 * Real.log ((16*b : ℕ) : ℝ)) ≤
      (3 * Real.log 2) / (8 * Real.log b) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hM : (3 * Real.log 2) / (8 * Real.log ((16*b : ℕ) : ℝ)) ≤ mass b (16*b) :=
      hN b (haN.trans hab)
    have hs : 16^(J+1)*a = (16*b : ℕ) := by dsimp [b]; ring
    rw [hs, mass_split hab hbc, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg J)).trans ih) hM

theorem eventually_wide_harmonic_lower :
    ∀ᶠ a : ℕ in atTop, ∀ J : ℕ,
      ((3 * Real.log 2) / 8) *
        (∑ i ∈ range J, (Real.log ((16^(i+1)*a : ℕ) : ℝ))⁻¹) ≤ mass a (16^J*a) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_prime_wide_lower
  filter_upwards [eventually_ge_atTop N] with a haN J
  induction J with
  | zero => simp [mass]
  | succ J ih =>
    let b := 16^J*a
    have hab : a ≤ b := by
      change a ≤ _ * a
      exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    have hbc : b ≤ 16*b := by omega
    have hM : ((3 * Real.log 2) / 8) * (Real.log ((16*b : ℕ) : ℝ))⁻¹ ≤ mass b (16*b) := by
      have he : ((3 * Real.log 2) / 8) * (Real.log ((16*b : ℕ) : ℝ))⁻¹ =
          (3 * Real.log 2) / (8 * Real.log ((16*b : ℕ) : ℝ)) := by
        simp only [div_eq_mul_inv, mul_inv, mul_assoc]
      rw [he]
      exact hN b (haN.trans hab)
    have hs : 16^(J+1)*a = (16*b : ℕ) := by dsimp [b]; ring
    rw [sum_range_succ, mul_add, hs, mass_split hab hbc]
    exact add_le_add ih hM

/-- Lower integral comparison for a shifted harmonic sum. -/
theorem affine_harmonic_lower {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (J : ℕ) :
    (Real.log (A + ((J : ℝ) + 1)*B) - Real.log (A+B)) / B ≤
      ∑ i ∈ range J, (A+((i : ℝ)+1)*B)⁻¹ := by
  induction J with
  | zero => simp
  | succ J ih =>
    let t := A+((J : ℝ)+1)*B
    have ht : 0 < t := by dsimp [t]; positivity
    have htt : 0 < t+B := by positivity
    have hlog := Real.log_le_sub_one_of_pos (x := (t+B)/t) (by positivity)
    rw [Real.log_div htt.ne' ht.ne'] at hlog
    have hrat : (t+B)/t-1 = B/t := by field_simp; ring
    rw [hrat] at hlog
    have hstep : (Real.log (t+B) - Real.log t)/B ≤ t⁻¹ := by
      apply (div_le_iff₀ hB).mpr
      simpa only [div_eq_mul_inv, mul_comm] using hlog
    have hs : A + (((J+1 : ℕ) : ℝ) + 1)*B = t+B := by push_cast; dsimp [t]; ring
    rw [sum_range_succ, hs]
    change (Real.log (t+B) - Real.log (A+B))/B ≤
      (∑ i ∈ range J, (A+((i : ℝ)+1)*B)⁻¹) + t⁻¹
    have htel : (Real.log (t+B) - Real.log (A+B))/B =
        (Real.log (t+B) - Real.log t)/B + (Real.log t - Real.log (A+B))/B := by ring
    rw [htel]
    exact add_le_add hstep ih |>.trans_eq (add_comm _ _)

/-- A log-of-log lower bound on reciprocal-prime mass in growing
geometric windows, derived only from the Chebyshev estimates. -/
theorem eventually_wide_log_lower :
    ∀ᶠ a : ℕ in atTop, ∀ J : ℕ,
      ((3 * Real.log 2) / 8) *
        ((Real.log (Real.log a + ((J : ℝ)+1)*Real.log 16) -
          Real.log (Real.log a + Real.log 16)) / Real.log 16) ≤ mass a (16^J*a) := by
  filter_upwards [eventually_wide_harmonic_lower,eventually_ge_atTop (2 : ℕ)] with a ha ha2 J
  have haR : (1 : ℝ) < a := by exact_mod_cast (by omega : 1 < a)
  have hA : 0 < Real.log a := Real.log_pos haR
  have hB : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have h₂ : 0 < (3 * Real.log 2) / 8 := by positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (affine_harmonic_lower hA hB J) h₂.le).trans ?_
  have he (i : ℕ) : Real.log ((16^(i+1)*a : ℕ) : ℝ) =
      Real.log a + ((i : ℝ)+1)*Real.log 16 := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  simpa only [he] using ha J

/-- The prime harmonic mass of a finite log interval. The bin need
not be an interval of consecutive primes. -/
theorem prime_log_diameter_upper (S : Finset ℕ) (B : ℕ) (D : ℝ)
    (hB : 1 < B) (hD : 0 ≤ D)
    (hp : ∀ p ∈ S, B < p ∧ p.Prime)
    (hdiam : ∀ p ∈ S, ∀ q ∈ S, Real.log q - Real.log p ≤ D) :
    (∑ q ∈ S, (q : ℝ)⁻¹) ≤ (D / Real.log 2 + 2) * (2 * Real.log 4 / Real.log B) := by
  classical
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogB : 0 < Real.log B := Real.log_pos (by exact_mod_cast hB)
  have hc : 0 ≤ 2 * Real.log 4 / Real.log B := by positivity [Real.log_pos (by norm_num : (1:ℝ)<4)]
  by_cases hS : S.Nonempty
  · let p := S.min' hS
    let A := p-1
    let j := ⌈D / Real.log 2 + 1⌉₊
    have hpS : p ∈ S := S.min'_mem hS
    have hAp : A+1 = p := by dsimp [A]; have h := (hp p hpS).1; omega
    have hBA : B ≤ A := by dsimp [A]; have h := (hp p hpS).1; omega
    have hA1 : 1 < A := hB.trans_le hBA
    have ha : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
    have hpa : (p : ℝ) ≤ 2*(A : ℝ) := by exact_mod_cast (by omega : p ≤ 2*A)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hp p hpS).2.pos
    have hshift : Real.log p ≤ Real.log A + Real.log 2 := by
      have h := Real.log_le_log hp0 hpa
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha.ne'] at h
      linarith
    have hj : D / Real.log 2 + 1 ≤ (j : ℝ) := Nat.le_ceil _
    have hj' : (j : ℝ) ≤ D / Real.log 2 + 2 := by
      have z : 0 ≤ D / Real.log 2 + 1 := by positivity
      have H := (Nat.ceil_lt_add_one z).le
      dsimp [j]
      linarith
    have hJ : D + Real.log 2 ≤ (j : ℝ) * Real.log 2 := by
      have H := mul_le_mul_of_nonneg_right hj h2.le
      rw [add_mul, div_mul_cancel₀ _ h2.ne', one_mul] at H
      exact H
    have hs : S ⊆ Nat.primesLE (2^j*A) \ Nat.primesLE A := by
      intro q hq
      have hpq : p ≤ q := S.min'_le q hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (hp q hq).2.pos
      have hCA : (0 : ℝ) < ((2^j*A : ℕ) : ℝ) := by positivity
      have hlog : Real.log q ≤ Real.log ((2^j*A : ℕ) : ℝ) := by
        have h := hdiam p hpS q hq
        push_cast
        rw [Real.log_mul (by positivity) ha.ne', Real.log_pow]
        linarith
      have hQA : q ≤ 2^j*A := by
        exact_mod_cast (Real.log_le_log_iff hq0 hCA).mp hlog
      exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hQA, (hp q hq).2⟩,
        fun hh => by have := (Nat.mem_primesLE.mp hh).1; omega⟩
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
    refine (dyadic_many_upper A j hA1).trans ?_
    have hlog : Real.log B ≤ Real.log A :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < B)) (by exact_mod_cast hBA)
    have hn4 : 0 ≤ 2 * Real.log 4 := by positivity [Real.log_pos (by norm_num : (1:ℝ)<4)]
    exact mul_le_mul hj' (div_le_div_of_nonneg_left hn4 hlogB hlog) (by positivity) (by linarith)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
    exact mul_nonneg (by positivity) hc

end PowerfreePrimeWindows

namespace PowerfreePairs
open Finset
noncomputable section

/-- A union bound for witnessing prime pairs, charged by the product
of the two reciprocal prime weights. Here n is the integer index +1. -/
theorem pair_density_bound (N : ℕ) (S T : Finset ℕ) (R : ℕ → ℕ → Prop)
    [DecidableRel R] (E : Finset ℕ)
    (hE : E ⊆ range N)
    (hS : ∀ p ∈ S, Nat.Prime p) (hT : ∀ q ∈ T, Nat.Prime q)
    (hne : ∀ p ∈ S, ∀ q ∈ T, R p q → p ≠ q)
    (hcov : ∀ n ∈ E, ∃ p ∈ S, ∃ q ∈ T, R p q ∧ p ∣ n+1 ∧ q ∣ n+1) :
    (E.card : ℝ) ≤
      (N : ℝ) * ∑ p ∈ S, (p : ℝ)⁻¹ * ∑ q ∈ T.filter (R p), (q : ℝ)⁻¹ := by
  classical
  let U := fun p q : ℕ => (range N).filter (fun n => p*q ∣ n+1)
  let C := S.biUnion (fun p => (T.filter (R p)).biUnion (U p))
  have hsub : E ⊆ C := by
    intro n hn
    obtain ⟨p,hp,q,hq,hpq,hdp,hdq⟩ := hcov n hn
    have hc := (Nat.coprime_primes (hS p hp) (hT q hq)).mpr (hne p hp q hq hpq)
    exact mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,hpq⟩,
      mem_filter.mpr ⟨hE hn,hc.mul_dvd_of_dvd_of_dvd hdp hdq⟩⟩⟩
  have hcnt : E.card ≤ ∑ p ∈ S, ∑ q ∈ T.filter (R p), (U p q).card :=
    ((card_le_card hsub).trans card_biUnion_le).trans
      (sum_le_sum fun p _ => card_biUnion_le)
  have hr : (E.card : ℝ) ≤ ∑ p ∈ S, ∑ q ∈ T.filter (R p), ((U p q).card : ℝ) := by
    exact_mod_cast hcnt
  refine hr.trans ?_
  simp only [mul_sum]
  refine sum_le_sum fun p hp => ?_
  refine sum_le_sum fun q hq => ?_
  dsimp only [U]
  rw [Nat.card_multiples]
  exact (Nat.cast_div_le (α := ℝ)).trans_eq (by
    simp [Nat.cast_mul, div_eq_mul_inv, mul_comm])

/-- The weighted pair count is small as soon as each partner fiber
has small reciprocal mass. Finite and exact, not a density heuristic. -/
theorem pair_density_bound_uniform (N : ℕ) (S T : Finset ℕ) (R : ℕ → ℕ → Prop)
    [DecidableRel R] (E : Finset ℕ)
    (hE : E ⊆ range N)
    (hS : ∀ p ∈ S, Nat.Prime p) (hT : ∀ q ∈ T, Nat.Prime q)
    (hne : ∀ p ∈ S, ∀ q ∈ T, R p q → p ≠ q)
    (hcov : ∀ n ∈ E, ∃ p ∈ S, ∃ q ∈ T, R p q ∧ p ∣ n+1 ∧ q ∣ n+1)
    (δ : ℝ) (hF : ∀ p ∈ S, ∑ q ∈ T.filter (R p), (q : ℝ)⁻¹ ≤ δ) :
    (E.card : ℝ) ≤ (N : ℝ) * (∑ p ∈ S, (p : ℝ)⁻¹) * δ := by
  refine (pair_density_bound N S T R E hE hS hT hne hcov).trans ?_
  rw [mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hF p hp) (by positivity)

end
end PowerfreePairs

namespace PowerfreePairs
open Finset Real Filter
noncomputable section

def near (W i j p q : ℕ) : Prop :=
    p ≠ q ∧ q^j < W*p^i ∧ p^i < W*q^j

instance (W i j : ℕ) : DecidableRel (near W i j) :=
  fun p q => by unfold near; infer_instance

/-- The logarithms of two partners of one fixed prime lie in a short
interval; the exponent j can only shrink its width. -/
theorem near_fiber_diameter {W i j p q r : ℕ} (hW : 0 < W) (hj : 0 < j)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hq' : near W i j p q) (hr' : near W i j p r) :
    Real.log r - Real.log q ≤ 2 * Real.log W := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hpre :
      (p : ℝ)^i < (W : ℝ)*(q : ℝ)^j ∧ (r : ℝ)^j < (W : ℝ)*(p : ℝ)^i := by
    exact ⟨by exact_mod_cast hq'.2.2, by exact_mod_cast hr'.2.1⟩
  have hl := Real.log_lt_log (pow_pos hp0 _) hpre.1
  have hu := Real.log_lt_log (pow_pos hr0 _) hpre.2
  rw [Real.log_mul hW0.ne' (pow_pos hq0 _).ne',Real.log_pow,Real.log_pow] at hl
  rw [Real.log_mul hW0.ne' (pow_pos hp0 _).ne',Real.log_pow,Real.log_pow] at hu
  have hh : (j : ℝ) * (Real.log r - Real.log q) < 2 * Real.log W := by linarith
  have hlog : 0 ≤ Real.log (W : ℝ) := Real.log_natCast_nonneg W
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hj)
  by_contra! h
  have hz : 0 ≤ Real.log r - Real.log q := by linarith
  have hmul := mul_le_mul_of_nonneg_right hj' hz
  linarith

/-- Exact finite pair exception count for one exponent pair. -/
theorem one_resonance_bound {N B W i j : ℕ} (hB : 1 < B) (hW : 0 < W) (hj : 0 < j)
    (E : Finset ℕ) (hE : E ⊆ range N)
    (hcov : ∀ n ∈ E, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ B < q ∧
      p ∣ n+1 ∧ q ∣ n+1 ∧ near W i j p q) :
    (E.card : ℝ) ≤ (N : ℝ) *
      ((Real.log N / Real.log 2 + 2) * (2 * Real.log 4 / Real.log B)) *
      ((2 * Real.log W / Real.log 2 + 2) * (2 * Real.log 4 / Real.log B)) := by
  classical
  let S := (Nat.primesLE N).filter (fun p => B < p)
  have hSp : ∀ p ∈ S, B < p ∧ p.Prime :=
    fun p hp => ⟨(mem_filter.mp hp).2, (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩
  have hF (p : ℕ) (hp : p ∈ S) :
      ∑ q ∈ S.filter (near W i j p), (q : ℝ)⁻¹ ≤
        (2 * Real.log W / Real.log 2 + 2) * (2 * Real.log 4 / Real.log B) := by
    apply PowerfreePrimeWindows.prime_log_diameter_upper _ B _ hB (by positivity [Real.log_natCast_nonneg W])
    · intro q hq
      exact hSp q (mem_filter.mp hq).1
    · intro q hq r hr
      exact near_fiber_diameter hW hj (hSp p hp).2.pos
        (hSp q (mem_filter.mp hq).1).2.pos (hSp r (mem_filter.mp hr).1).2.pos
        (mem_filter.mp hq).2 (mem_filter.mp hr).2
  have hcov' : ∀ n ∈ E, ∃ p ∈ S, ∃ q ∈ S, near W i j p q ∧ p ∣ n+1 ∧ q ∣ n+1 := by
    intro n hn
    obtain ⟨p,q,hp,hq,hBp,hBq,hdp,hdq,hnear⟩ := hcov n hn
    have hnN := Nat.succ_le_of_lt (mem_range.mp (hE hn))
    have hS' (t : ℕ) (ht : t.Prime) (htB : B < t) (htd : t ∣ n+1) : t ∈ S :=
      mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by positivity) htd).trans hnN,ht⟩, htB⟩
    exact ⟨p,hS' p hp hBp hdp,q,hS' q hq hBq hdq,hnear,hdp,hdq⟩
  have hpair := pair_density_bound_uniform N S S (near W i j) E hE
    (fun p hp => (hSp p hp).2) (fun p hp => (hSp p hp).2)
    (fun _ _ _ _ h => h.1) hcov' _ hF
  refine hpair.trans ?_
  have hM : ∑ q ∈ S, (q : ℝ)⁻¹ ≤
      (Real.log N / Real.log 2 + 2) * (2 * Real.log 4 / Real.log B) := by
    apply PowerfreePrimeWindows.prime_log_diameter_upper _ B _ hB (Real.log_natCast_nonneg N) hSp
    intro p hp q hq
    have hqN := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).1
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (hSp q hq).2.pos
    have hqNR : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN
    have hlo := Real.log_le_log hq0 hqNR
    linarith [Real.log_natCast_nonneg p]
  have hB' : 0 < Real.log B := Real.log_pos (by exact_mod_cast hB)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 ≤ (2 * Real.log W / Real.log 2 + 2) * (2 * Real.log 4 / Real.log B) := by
    positivity [Real.log_natCast_nonneg W,Real.log_pos (by norm_num : (1:ℝ)<4)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)) hd

def far (n A W K : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n → A < p → A < q → p ≠ q →
    ∀ i j : ℕ, 0 < i → i ≤ K → 0 < j → j ≤ K → W*p^i ≤ q^j ∨ W*q^j ≤ p^i

theorem all_resonance_bound {N B W K : ℕ} (hB : 1 < B) (hW : 0 < W)
    (E : Finset ℕ) (hE : E ⊆ range N)
    (hF : ∀ n ∈ E, ¬ far (n+1) B W K) :
    (E.card : ℝ) ≤ (K : ℝ)^2 * ((N : ℝ) *
      ((Real.log N / Real.log 2 + 2) * (2 * Real.log 4 / Real.log B)) *
      ((2 * Real.log W / Real.log 2 + 2) * (2 * Real.log 4 / Real.log B))) := by
  classical
  let I := Icc 1 K
  let P := fun i j n : ℕ => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ B < q ∧
        p ∣ n+1 ∧ q ∣ n+1 ∧ near W i j p q
  let T := fun i j => (range N).filter (P i j)
  let U := I.biUnion (fun i => I.biUnion fun j => T i j)
  have hsub : E ⊆ U := by
    intro n hn
    have h := hF n hn
    unfold far at h
    push Not at h
    obtain ⟨p,q,hp,hq,hdp,hdq,hBp,hBq,hpq,i,j,hi,hiK,hj,hjK,h1,h2⟩ := h
    have hP : P i j n :=
      ⟨p,q,hp,hq,hBp,hBq,hdp,hdq,hpq,h1,h2⟩
    exact mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨hi,hiK⟩,mem_biUnion.mpr
      ⟨j,mem_Icc.mpr ⟨hj,hjK⟩,mem_filter.mpr ⟨hE hn,hP⟩⟩⟩
  have hcard : E.card ≤ ∑ i ∈ I, ∑ j ∈ I, (T i j).card := by
    calc
      _ ≤ U.card := card_le_card hsub
      _ ≤ ∑ i ∈ I, (I.biUnion fun j => T i j).card := card_biUnion_le
      _ ≤ _ := sum_le_sum fun _ _ => card_biUnion_le
  have hreal : (E.card : ℝ) ≤ ∑ i ∈ I, ∑ j ∈ I, ((T i j).card : ℝ) := by exact_mod_cast hcard
  refine hreal.trans ((sum_le_sum fun i hi => sum_le_sum fun j hj =>
    one_resonance_bound hB hW (mem_Icc.mp hj).1 (T i j)
      (filter_subset _ _) (fun n hn => (mem_filter.mp hn).2)).trans_eq ?_)
  simp [I,Nat.card_Icc,nsmul_eq_mul,pow_two,mul_assoc]

/-- Simultaneous separation of all small power pairs with explicit
log-scale budgets. -/
theorem scaled_resonance_bound {N B W K : ℕ} {v w : ℝ}
    (hv : 1 ≤ v) (hw : 1 ≤ w) (hB : 1 < B) (hW : 0 < W)
    (hN : 2*w*Real.log 2 ≤ Real.log N)
    (hLB : Real.log N / (2*v) ≤ Real.log B)
    (hLW : Real.log W ≤ Real.log N / w)
    (E : Finset ℕ) (hE : E ⊆ range N) (hF : ∀ n ∈ E, ¬ far (n+1) B W K) :
    (E.card : ℝ) ≤ (N : ℝ) * (384 * (K : ℝ)^2 * v^2 / w) := by
  let t := Real.log N
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hv0 : 0 < v := by linarith
  have hw0 : 0 < w := by linarith
  have ht : 0 < t := (by positivity : 0 < 2*w*l).trans_le hN
  have hB0 : 0 < Real.log B := Real.log_pos (by exact_mod_cast hB)
  have hlog4 : Real.log 4 = 2 * l := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num [l]
  have hT₁ : t/l + 2 ≤ 2*t/l := by
    have hh : 2*l ≤ t := by linarith [mul_le_mul_of_nonneg_right hw hl.le]
    apply (le_div_iff₀ hl).mpr
    rw [add_mul, div_mul_cancel₀ _ hl.ne']
    linarith
  have hT₂ : 2 * Real.log W/l + 2 ≤ 3*t/(w*l) := by
    have hh : 2*Real.log W*w ≤ 2*t := by
      have H := (le_div_iff₀ hw0).mp hLW
      linarith
    apply (le_div_iff₀ (mul_pos hw0 hl)).mpr
    rw [add_mul, mul_comm w l, ← mul_assoc, div_mul_cancel₀ _ hl.ne']
    nlinarith [hN]
  have hT₃ : 2 * Real.log 4 / Real.log B ≤ 8*v*l/t := by
    have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*l)
      (div_pos ht (by positivity : 0 < 2*v)) hLB
    calc
      _ = (4*l) / Real.log B := by rw [hlog4]; ring
      _ ≤ (4*l) / (t/(2*v)) := h
      _ = _ := by rw [div_div_eq_mul_div]; ring
  have hm : (t/l+2)*(2*Real.log 4/Real.log B) ≤ 16*v := by
    have h := mul_le_mul hT₁ hT₃ (by positivity [Real.log_pos (by norm_num : (1:ℝ)<4)])
      (by positivity : 0 ≤ 2*t/l)
    refine h.trans_eq ?_
    field_simp
    ring
  have hf : (2*Real.log W/l+2)*(2*Real.log 4/Real.log B) ≤ 24*v/w := by
    have h := mul_le_mul hT₂ hT₃ (by positivity [Real.log_pos (by norm_num : (1:ℝ)<4)])
      (by positivity : 0 ≤ 3*t/(w*l))
    refine h.trans_eq ?_
    field_simp
    ring
  refine (all_resonance_bound hB hW E hE hF).trans ?_
  have h := mul_le_mul hm hf
    (by positivity [Real.log_natCast_nonneg W, Real.log_pos (by norm_num : (1:ℝ)<4)])
    (by positivity : 0 ≤ 16*v)
  change _ ≤ _
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (K : ℝ)^2*(N : ℝ) by positivity)
  convert hh using 1 <;> ring

def bucket (N v : ℕ) : ℕ := 16^(Nat.log 16 N / v)

theorem log_bucket_upper {N v : ℕ} (hN : 0 < N) (hv : 0 < v) :
    Real.log (bucket N v) ≤ Real.log N / v := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hl : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hb := Nat.pow_log_le_self 16 hN.ne'
  have hb' := Real.log_le_log (x := ((16^(Nat.log 16 N) : ℕ) : ℝ))
    (by positivity) (by exact_mod_cast hb : ((16^(Nat.log 16 N) : ℕ) : ℝ) ≤ N)
  push_cast at hb'
  rw [Real.log_pow] at hb'
  have hle : ((Nat.log 16 N / v : ℕ) : ℝ) * v ≤ Nat.log 16 N := by
    exact_mod_cast Nat.div_mul_le_self (Nat.log 16 N) v
  have hmult := mul_le_mul_of_nonneg_right hle hl.le
  dsimp [bucket]
  push_cast
  rw [Real.log_pow]
  apply (le_div_iff₀ hvR).mpr
  nlinarith

theorem log_bucket_lower {N v : ℕ} (hN : 0 < N) (hv : 0 < v)
    (ht : 2*(v : ℝ)*Real.log 16 ≤ Real.log N) :
    Real.log N / (2*(v : ℝ)) ≤ Real.log (bucket N v) := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hl : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have H := Nat.lt_pow_succ_log_self (b := 16) (by decide) N
  have H' := Real.log_lt_log (x := (N : ℝ)) (by exact_mod_cast hN)
    (by exact_mod_cast H : (N : ℝ) < ((16^((Nat.log 16 N).succ) : ℕ) : ℝ))
  push_cast at H'
  rw [Real.log_pow] at H'
  simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one] at H'
  have hh := Nat.lt_mul_div_succ (Nat.log 16 N) hv
  have hhR : (Nat.log 16 N : ℝ) + 1 ≤ (v : ℝ) * (((Nat.log 16 N / v : ℕ) : ℝ)+1) := by
    exact_mod_cast Nat.succ_le_of_lt hh
  have hmult := mul_le_mul_of_nonneg_right hhR hl.le
  dsimp [bucket]
  push_cast
  rw [Real.log_pow]
  apply (div_le_iff₀ (by positivity : 0 < 2*(v : ℝ))).mpr
  nlinarith

/-- For fixed integer bucket parameters and exponent cap, the
separation exceptions have uniformly small proportion eventually. -/
theorem eventually_bucket_far {v w K L : ℕ}
    (hv : 0 < v) (hw : 0 < w) (_hL : 0 < L)
    (hbudget : 384*K^2*v^2*L ≤ w) :
    ∀ᶠ N : ℕ in atTop, ∀ E : Finset ℕ,
      E ⊆ range N →
      (∀ n ∈ E, ¬ far (n+1) (bucket N v) (bucket N w) K) →
      (L : ℝ) * E.card ≤ N := by
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop (2*(v : ℝ)*Real.log 16)),
    hlog.eventually (eventually_ge_atTop (2*(w : ℝ)*Real.log 2)),
    eventually_ge_atTop (1 : ℕ)] with N hNv hNw hN E hE hF
  have hLB := log_bucket_lower hN hv hNv
  have hLW := log_bucket_upper hN hw
  have ht : 0 < Real.log N := (by positivity [Real.log_pos (by norm_num : (1:ℝ)<16)] :
    0 < 2*(v : ℝ)*Real.log 16).trans_le hNv
  have hB : 1 < bucket N v := by
    have hpos : 0 < Real.log (bucket N v) := (div_pos ht (by positivity)).trans_le hLB
    exact_mod_cast ((Real.log_pos_iff (Nat.cast_nonneg (bucket N v))).mp hpos)
  have hW : 0 < bucket N w := by simp [bucket]
  have H := scaled_resonance_bound hvR hwR hB hW hNw hLB hLW E hE hF
  have hbud : (384 : ℝ)*(K : ℝ)^2*(v : ℝ)^2*(L : ℝ) ≤ w := by exact_mod_cast hbudget
  have hwR0 : (0 : ℝ) < w := by linarith
  have hcoeff : (L : ℝ) * (384 * (K : ℝ)^2 * (v : ℝ)^2 / (w : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hwR0).mpr
    nlinarith
  calc
    _ ≤ (L : ℝ) * ((N : ℝ) * (384 * (K : ℝ)^2 * (v : ℝ)^2 / (w : ℝ))) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = (N : ℝ) * ((L : ℝ) * (384 * (K : ℝ)^2 * (v : ℝ)^2 / (w : ℝ))) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hcoeff

end
end PowerfreePairs

namespace PowerfreeMid
open Finset Filter Real
open PowerfreePairs

/-- The intermediate-square finite bound becomes an arbitrarily small
proportion at the integer cutoffs used for prime-profile coverage. -/
theorem eventually_intermediate_bucket_bound {a w R : ℕ} (ha : 0 < a) (hR : 0 < R)
    (haw : 4*a ≤ w) (A : ℕ → ℕ) :
    ∃ B : ℕ, 6 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ n ∈ S, ∃ p C q : ℕ, p.Prime ∧ B < p ∧ p ≤ bucket N w ∧
        1 ≤ C ∧ C ≤ N/bucket N a ∧ ¬p^2 ∣ C ∧ q.Prime ∧ bucket N a ≤ q ∧
        C*q = n ∧ n ≤ N ∧ p^2 ∣ q*(A C)+(A C+C)) →
      (R : ℝ) * S.card ≤ N := by
  let z : ℕ := 32*a
  let B : ℕ := max 6 (160*z*R)
  refine ⟨B,le_max_left _ _,?_⟩
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hz : 0 < z := by dsimp [z]; omega
  have hw : 0 < w := by omega
  have hzR : (0 : ℝ) < z := by exact_mod_cast hz
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hLog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  let T : ℝ := max 1
    (max (2*(z : ℝ)*Real.log 16) (max (2*(a : ℝ)*Real.log 16) (8*(a : ℝ)*Real.log (2*(R : ℝ)))))
  filter_upwards [hLog.eventually (eventually_ge_atTop T),eventually_ge_atTop (1 : ℕ)] with N hT hN S hS
  let X := (N : ℝ)
  let t := Real.log X
  let Q := bucket N a
  let P := bucket N w
  let Z := bucket N z
  let K := N/Q
  have ht1 : 1 ≤ t := (le_max_left _ _).trans hT
  have ht : 0 < t := by linarith
  have hta : 2*(a : ℝ)*Real.log 16 ≤ t := by
    have h := le_max_left (2*(a : ℝ)*Real.log 16) (8*(a : ℝ)*Real.log (2*(R : ℝ)))
    exact ((h.trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT
  have htz : 2*(z : ℝ)*Real.log 16 ≤ t :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have htR : 8*(a : ℝ)*Real.log (2*(R : ℝ)) ≤ t :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT
  have hQlo : t/(2*(a : ℝ)) ≤ Real.log Q := log_bucket_lower hN ha hta
  have hZlo : t/(2*(z : ℝ)) ≤ Real.log Z := log_bucket_lower hN hz htz
  have hZhi : Real.log Z ≤ t/(z : ℝ) := log_bucket_upper hN hz
  have hPhi : Real.log P ≤ t/(w : ℝ) := log_bucket_upper hN hw
  have hQpos : (0 : ℝ) < Q := by dsimp [Q,bucket]; positivity
  have hPpos : (0 : ℝ) < P := by dsimp [P,bucket]; positivity
  have hZpos : (0 : ℝ) < Z := by dsimp [Z,bucket]; positivity
  have hZ2 : 2 ≤ Z := by
    have hp := (div_pos ht (by positivity : 0 < 2*(z : ℝ))).trans_le hZlo
    have h := (Real.log_pos_iff hZpos.le).mp hp
    exact_mod_cast (show (1 : ℝ) < Z from h)
  have hzEq : (z : ℝ) = 32*(a : ℝ) := by unfold z; push_cast; rfl
  have hw4 : 4*(a : ℝ) ≤ w := by exact_mod_cast haw
  have hPquarter := hPhi.trans (div_le_div_of_nonneg_left ht.le
    (by positivity : 0 < 4*(a : ℝ)) hw4)
  have h8a : 0 < (8*(a : ℝ)) := by positivity
  have hRlog : Real.log (2*(R : ℝ)) ≤ t/(8*(a : ℝ)) :=
    (le_div_iff₀ h8a).mpr (by simpa [mul_comm] using htR)
  have hZL : Z < Q := by
    have h := div_lt_div_of_pos_left ht (by positivity : 0 < 2*(a : ℝ))
      (show 2*(a : ℝ) < z by rw [hzEq]; linarith)
    exact_mod_cast (Real.log_lt_log_iff hZpos hQpos).mp (hZhi.trans_lt (h.trans_le hQlo))
  have hEP : (2*(R : ℝ))*(P : ℝ)*(Z : ℝ)^4 ≤ (Q : ℝ) := by
    apply (Real.log_le_log_iff (by positivity) hQpos).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hPpos.ne',
      Real.log_pow]
    have htop := add_le_add (add_le_add hRlog hPquarter)
      (mul_le_mul_of_nonneg_left hZhi (by norm_num : (0:ℝ)≤4))
    refine htop.trans ?_
    rw [hzEq]
    refine le_trans (le_of_eq ?_) hQlo
    field_simp
    ring
  have hErr : (P : ℝ)*(K : ℝ)*(Z : ℝ)^4 ≤ X/(2*(R : ℝ)) := by
    have hKQ : (K : ℝ)*(Q : ℝ) ≤ X := by
      change (K : ℝ)*(Q : ℝ) ≤ (N : ℝ)
      exact_mod_cast (show K*Q ≤ N from Nat.div_mul_le_self N Q)
    apply (le_div_iff₀ (by positivity : 0 < 2*(R : ℝ))).mpr
    have H := (mul_le_mul_of_nonneg_left hEP (Nat.cast_nonneg K)).trans hKQ
    convert H using 1; ring
  have hH : PowerfreeHarmonic.H K ≤ 2*t := by
    have hkN : K ≤ N := Nat.div_le_self _ _
    rw [PowerfreeHarmonic.H_eq_harmonic]
    have hb := harmonic_le_one_add_log K
    have hk : Real.log K ≤ t := by
      by_cases hzero : K = 0
      · simp [hzero,ht.le]
      · change Real.log (K : ℝ) ≤ Real.log (N : ℝ)
        exact Real.log_le_log
          (by exact_mod_cast Nat.pos_of_ne_zero hzero) (by exact_mod_cast hkN)
    linarith
  have hden : t/(2*(z : ℝ)) ≤ Real.log ((Z : ℝ)+1) :=
    hZlo.trans (Real.log_le_log hZpos (by linarith))
  have hden0 : 0 < t/(2*(z : ℝ)) := div_pos ht (by positivity)
  have hmain : (20*X/Real.log ((Z : ℝ)+1))*PowerfreeHarmonic.H K*(B : ℝ)⁻¹ ≤
      X/(2*(R : ℝ)) := by
    have ha₁ := div_le_div_of_nonneg_left (by positivity : 0 ≤ 20*X) hden0 hden
    have hbpos : (0 : ℝ) < B := by exact_mod_cast (by dsimp [B]; omega : 0 < B)
    have hbb : (160 : ℝ)*z*R ≤ B := by exact_mod_cast (le_max_right 6 (160*z*R))
    have hc := mul_le_mul ha₁ hH (PowerfreeHarmonic.H_nonneg K)
      (by positivity : 0 ≤ 20*X/(t/(2*(z : ℝ))))
    have hh := mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hbpos.le)
    calc
      _ ≤ (20*X/(t/(2*(z : ℝ))))*(2*t)*(B : ℝ)⁻¹ := hh
      _ = (80*X*(z : ℝ))/(B : ℝ) := by field_simp; ring
      _ ≤ X/(2*(R : ℝ)) := by
        apply (div_le_div_iff₀ hbpos (by positivity : 0 < 2*(R : ℝ))).mpr
        have hd := mul_le_mul_of_nonneg_right hbb (show 0 ≤ X by positivity)
        nlinarith
  have H := intermediate_input_bound A S (le_max_left 6 (160*z*R)) hZL hZ2 hS
  have hTot : (S.card : ℝ) ≤ X/(2*(R : ℝ)) + X/(2*(R : ℝ)) :=
    H.trans (add_le_add hmain hErr)
  have hN2 : X/(2*(R : ℝ)) + X/(2*(R : ℝ)) = X/R := by ring
  rw [hN2] at hTot
  simpa [X,mul_comm] using (le_div_iff₀ hR').mp hTot

end PowerfreeMid

namespace PowerfreeMid
open Finset Filter Real PowerfreePairs

def simple (n q : ℕ) : Prop := q.Prime ∧ q ∣ n ∧ ¬q^2 ∣ n

/-- Input squares outside the fixed cutoff cost at most N/B. -/
theorem input_square_sparse {B N : ℕ} (hB : 0 < B) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ ∃ p : ℕ, B < p ∧ p^2 ∣ n) :
    (S.card : ℝ) ≤ (N : ℝ)/B := by
  classical
  let T := S.image (fun n => n-1)
  have hcard : T.card = S.card := by
    apply card_image_of_injOn
    intro n hn u hu he
    have h₁ := (hS n hn).1
    have h₂ := (hS u hu).1
    change n-1 = u-1 at he
    omega
  let P := Icc (B+1) N
  let V := P.biUnion (fun p => (range N).filter fun n => p^2 ∣ n+1)
  have hs : T ⊆ V := by
    intro u hu
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
    obtain ⟨hn0,hnN,p,hp,hpn⟩ := hS n hn
    have hpp : 0 < p := by omega
    have hpN : p ≤ N := (Nat.le_mul_of_pos_right _ hpp).trans
      ((Nat.le_of_dvd hn0 (by simpa [pow_two] using hpn)).trans hnN)
    exact mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨hp,hpN⟩,mem_filter.mpr
      ⟨mem_range.mpr (by omega),(Nat.sub_add_cancel hn0).symm ▸ hpn⟩⟩
  have hNat : S.card ≤ ∑ p ∈ P, (N/p^2 : ℕ) := by
    rw [← hcard]
    refine ((card_le_card hs).trans card_biUnion_le).trans_eq ?_
    exact sum_congr rfl (fun p _ => Nat.card_multiples N (p^2))
  have hh : (S.card : ℝ) ≤ ∑ p ∈ P, ((N/p^2 : ℕ) : ℝ) := by exact_mod_cast hNat
  calc
    _ ≤ ∑ p ∈ P, ((N/p^2 : ℕ) : ℝ) := hh
    _ ≤ ∑ p ∈ P, (N : ℝ)*((p : ℝ)^2)⁻¹ := by
      refine sum_le_sum fun p _ => ?_
      have h : ((N/p^2 : ℕ) : ℝ) ≤ (N : ℝ) / ((p^2 : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at h
      exact h.trans_eq (div_eq_mul_inv _ _)
    _ ≤ _ := by
      rw [←mul_sum,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (square_tail hB) (by positivity)

noncomputable def shellCount (s : ℕ → ℕ) (B N : ℕ) : ℕ := by
  classical
  exact ((Ico (N/2) N).filter (fun n => ∃ p : ℕ, p.Prime ∧ B<p ∧ p^2 ∣ s n)).card

/-- Join the two output ranges and the input-square and high-prime
exceptions on a dyadic shell. The large-window theorem and the
divisor-sum identity are isolated as exact interfaces. -/
theorem shell_join (s : ℕ → ℕ)
    (hlarge : ∀ R : ℕ, 0 < R → ∃ a w : ℕ, 0<a ∧ 4*a ≤ w ∧ ∃ N₀ : ℕ, ∀ N,
      N₀ ≤ N →
      (∀ S : Finset ℕ, (∀ n ∈ S, 0<n ∧ n≤N ∧ ¬∃ q : ℕ, simple n q ∧ bucket N a < q) →
        R*S.card ≤ N) ∧
      (∀ S : Finset ℕ, (∀ n ∈ S, n∈Ico (N/2) N ∧
        ∃ d : ℕ, d.Prime ∧ bucket N w ≤ d ∧ d^2 ∣ s n) → R*S.card ≤ 11*N))
    (hatom : ∀ n N a p q : ℕ, 0 < n → n ≤ N → simple n q → bucket N a < q →
        ¬p^2 ∣ n → p^2 ∣ s n →
        ∃ C : ℕ, n=q*C ∧ 1≤C ∧ C ≤ N/bucket N a ∧ ¬p^2 ∣ C ∧
          p^2 ∣ q*(s C)+(s C+C)) :
    ∀ ε : ℝ, 0 < ε → ∃ B N₀ : ℕ, ∀ N ≥ N₀,
      (shellCount s B N : ℝ) ≤ ε*N := by
  classical
  intro ε hε
  obtain ⟨R,hR⟩ := exists_nat_gt (14 / ε)
  have hR0 : (0 : ℝ) < R := (by positivity : 0 < 14 / ε).trans hR
  have hRn : 0 < R := by exact_mod_cast hR0
  have hεR : 14 ≤ ε*(R : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hR
    nlinarith
  obtain ⟨a,w,ha,haw,N₀,hN₀⟩ := hlarge R hRn
  obtain ⟨B₀,hB₀,hmid⟩ := eventually_intermediate_bucket_bound ha hRn haw s
  let B := max R B₀
  have hB : 0 < B := hRn.trans_le (le_max_left _ _)
  have hBR : (R : ℝ) ≤ B := by exact_mod_cast (le_max_left R B₀)
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp hmid
  refine ⟨B,max 2 (max N₀ N₁),fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN0 : N₀ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN1 : N₁ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  let E := (Ico (N/2) N).filter (fun n => ∃ p : ℕ, p.Prime ∧ B<p ∧ p^2 ∣ s n)
  let Ebig := E.filter (fun n => ∃ p : ℕ, p.Prime ∧ bucket N w≤p ∧ p^2 ∣ s n)
  let Eq := E.filter (fun n => ¬∃ q : ℕ, simple n q ∧ bucket N a<q)
  let Ein := E.filter (fun n => ∃ p : ℕ, B<p ∧ p^2 ∣ n)
  let Emid := E.filter (fun n => ∃ p C q : ℕ, p.Prime ∧ B₀<p ∧ p≤bucket N w ∧
    1≤C ∧ C≤N/bucket N a ∧ ¬p^2∣C ∧ q.Prime ∧ bucket N a≤q ∧
    C*q=n ∧ n≤N ∧ p^2 ∣ q*(s C)+(s C+C))
  have hE (n : ℕ) (hn : n ∈ E) : 0<n ∧ n≤N :=
    ⟨by have := (mem_Ico.mp (mem_filter.mp hn).1).1; omega,
      (mem_Ico.mp (mem_filter.mp hn).1).2.le⟩
  have hb : (R : ℝ)*Ebig.card ≤ 11*(N : ℝ) := by
    exact_mod_cast (hN₀ N hN0).2 Ebig
      (fun n hn => ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
  have hq : (R : ℝ)*Eq.card ≤ N := by
    exact_mod_cast (hN₀ N hN0).1 Eq
      (fun n hn => ⟨(hE n (mem_filter.mp hn).1).1,(hE n (mem_filter.mp hn).1).2,
        (mem_filter.mp hn).2⟩)
  have hi : (R : ℝ)*Ein.card ≤ N := by
    have h := input_square_sparse hB Ein (fun n hn =>
      ⟨(hE n (mem_filter.mp hn).1).1,(hE n (mem_filter.mp hn).1).2,(mem_filter.mp hn).2⟩)
    have h' := (le_div_iff₀ (by exact_mod_cast hB : (0:ℝ)<B)).mp h
    simpa [mul_comm] using (mul_le_mul_of_nonneg_left hBR (by positivity : (0:ℝ)≤Ein.card)).trans h'
  have hm : (R : ℝ)*Emid.card ≤ N :=
    hN₁ N hN1 Emid (fun _ hn => (mem_filter.mp hn).2)
  have hs : E ⊆ ((Ebig∪Eq)∪Ein)∪Emid := by
    intro n hn
    obtain ⟨p,hp,hpB,hps⟩ := (mem_filter.mp hn).2
    by_cases hbig : bucket N w ≤ p
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn,p,hp,hbig,hps⟩))))))
    by_cases hin : p^2 ∣ n
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hn,p,hpB,hin⟩))))
    by_cases hq' : ∃ q : ℕ, simple n q ∧ bucket N a<q
    · obtain ⟨q,hqp,hqA⟩ := hq'
      obtain ⟨C,hC,hC1,hCN,hCp,hpσ⟩ := hatom n N a p q (hE n hn).1 (hE n hn).2 hqp hqA hin hps
      have hpB₀ : B₀ < p := (le_max_right R B₀).trans_lt hpB
      exact mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨hn,p,C,q,hp,hpB₀,(not_le.mp hbig).le,hC1,hCN,hCp,hqp.1,hqA.le,
          by simpa [mul_comm] using hC.symm,(hE n hn).2,hpσ⟩))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hn,hq'⟩))))))
  have hcn : E.card ≤ ((Ebig.card + Eq.card) + Ein.card) + Emid.card := by
    refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hc : (E.card : ℝ) ≤ ((Ebig.card : ℝ) + Eq.card) + Ein.card + Emid.card := by exact_mod_cast hcn
  have hRN := mul_le_mul_of_nonneg_left hc hR0.le
  have h14 : (R : ℝ)*E.card ≤ 14*N := by linarith [hb,hq,hi,hm,hRN]
  have hN' := mul_le_mul_of_nonneg_right hεR (Nat.cast_nonneg (α:=ℝ) N)
  change (E.card : ℝ) ≤ ε*N
  nlinarith

end PowerfreeMid

namespace PowerfreeMoments
open Finset
noncomputable section

def primeMass (S : Finset ℕ) : ℝ := ∑ p ∈ S, (p : ℝ)⁻¹

def hits (S : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ S, if p ∣ n+1 then 1 else 0

/-- Exact raw moments for the number of selected prime divisors. -/
theorem first_moment (S : Finset ℕ) (N : ℕ) :
    (∑ n ∈ range N, hits S n) = ∑ p ∈ S, ((N/p : ℕ) : ℝ) := by
  unfold hits
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.card_multiples]

private theorem second_moment_form (S : Finset ℕ) (N : ℕ) :
    (∑ n ∈ range N, hits S n ^ 2) =
      ∑ p ∈ S, ∑ q ∈ S, ((N/(p.lcm q) : ℕ) : ℝ) := by
  simp only [hits,pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  have h (n : ℕ) :
      ((if q ∣ n+1 then 1 else 0) * (if p ∣ n+1 then 1 else 0) : ℝ) =
        (if p.lcm q ∣ n+1 then 1 else 0) := by
    by_cases h₁ : p ∣ n+1 <;> by_cases h₂ : q ∣ n+1 <;> simp [Nat.lcm_dvd_iff,h₁,h₂]
  simp_rw [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.card_multiples]

/-- The centered second moment loses only a linear cardinal error;
the off-diagonal floor errors have the favorable sign. -/
theorem centered_bound (S : Finset ℕ) (N : ℕ)
    (hp : ∀ p ∈ S, p.Prime) :
    (∑ n ∈ range N, (hits S n - primeMass S)^2) ≤
      (N : ℝ) * primeMass S + 2 * primeMass S * S.card := by
  let M := primeMass S
  have hM : 0 ≤ M := sum_nonneg fun p _ => by positivity
  have hlow : (N : ℝ) * M - S.card ≤ ∑ n ∈ range N, hits S n := by
    rw [first_moment]
    dsimp only [M,primeMass]
    rw [mul_sum, show (S.card : ℝ) = ∑ _ ∈ S, (1 : ℝ) by simp, ← sum_sub_distrib]
    refine sum_le_sum fun p hpm => ?_
    have hpr : (0 : ℝ) < p := by exact_mod_cast (hp p hpm).pos
    have hd : (N : ℝ) < p * (((N / p : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ N (hp p hpm).pos
    have hdiv : (N : ℝ)/p < (((N/p : ℕ) : ℝ)+1) :=
      (div_lt_iff₀ hpr).mpr (by simpa [mul_comm] using hd)
    simpa [div_eq_mul_inv] using (sub_le_iff_le_add.mpr hdiv.le)
  have hup : (∑ n ∈ range N, hits S n ^ 2) ≤ (N : ℝ)*(M^2+M) := by
    rw [second_moment_form]
    have hb (p q : ℕ) (hpm : p ∈ S) (hqm : q ∈ S) :
        ((N/(p.lcm q) : ℕ) : ℝ) ≤ (N : ℝ) *
           ((p : ℝ)⁻¹*(q : ℝ)⁻¹ + if p=q then (p : ℝ)⁻¹ else 0) := by
      by_cases he : p = q
      · subst q
        rw [Nat.lcm_self, if_pos rfl]
        have h := @Nat.cast_div_le ℝ _ _ _ N p
        have hn := Nat.cast_nonneg (α:=ℝ) N
        exact h.trans (by
          rw [div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left _ hn
          exact le_add_of_nonneg_left (by positivity))
      · have hc : p.Coprime q := (Nat.coprime_primes (hp p hpm) (hp q hqm)).mpr he
        rw [hc.lcm_eq_mul,if_neg he,add_zero]
        have h := @Nat.cast_div_le ℝ _ _ _ N (p*q)
        simpa [Nat.cast_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
    refine (sum_le_sum fun p hpm => sum_le_sum fun q hqm => hb p q hpm hqm).trans_eq ?_
    simp only [← mul_sum, sum_add_distrib, sum_ite_eq]
    have hI : (∑ x ∈ S, if x ∈ S then (x : ℝ)⁻¹ else 0) = M :=
      sum_congr rfl fun p hp => if_pos hp
    rw [hI, ← sum_mul]
    change (N : ℝ)*(M*M+M) = _
    rw [pow_two]
  change (∑ n ∈ range N, (hits S n - M)^2) ≤ (N : ℝ) * M + 2 * M * S.card
  have hidentity : (∑ n ∈ range N, (hits S n - M)^2) =
        (∑ n ∈ range N, hits S n ^ 2) - 2*M*(∑ n ∈ range N, hits S n) + N*M^2 := by
    calc
      _ = ∑ n ∈ range N, ((hits S n)^2 - 2*M*hits S n + M^2) := by
        exact sum_congr rfl (fun _ _ => by ring)
      _ = _ := by simp [sum_add_distrib, sum_sub_distrib, ← mul_sum, nsmul_eq_mul]
  rw [hidentity]
  have hx := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 2*M by positivity)
  linarith

/-- The number of inputs having at most t selected prime divisors. -/
theorem few_selected_prime_factors (S : Finset ℕ) (N : ℕ) {t : ℝ}
    (hp : ∀ p ∈ S, p.Prime) (ht : t < primeMass S) :
    (((range N).filter (fun n => hits S n ≤ t)).card : ℝ) ≤
      ((N : ℝ) * primeMass S + 2 * primeMass S * S.card) /
        (primeMass S - t)^2 := by
  classical
  let T := (range N).filter (fun n => hits S n ≤ t)
  let M := primeMass S
  have htM : t < M := ht
  have hpos : 0 < (M - t)^2 := sq_pos_of_pos (sub_pos.mpr htM)
  change (T.card : ℝ) ≤ _
  apply (le_div_iff₀ hpos).mpr
  calc
    _ = ∑ n ∈ T, (M - t)^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ n ∈ T, (hits S n - M)^2 := by
      refine sum_le_sum fun n hn => ?_
      have h := (mem_filter.mp hn).2
      have hnt : M-t ≤ M - hits S n := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hnt) (show 0 ≤ (M-t)+(M-hits S n) by linarith)]
    _ ≤ ∑ n ∈ range N, (hits S n - M)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := centered_bound S N hp

end

end PowerfreeMoments

namespace PowerfreeSpacing

/-- A prime in the dyadic interval cannot divide any positive even
integer at or below the upper endpoint. -/
theorem dyadic_prime_not_dvd_even {R p t : ℕ}
    (hR : 1 < R) (hp : p.Prime) (hRp : R < p)
    (ht : 0 < t) (h2t : t ≤ 2 * R) (he : Even t) :
    ¬ p ∣ t := by
  rintro hd
  obtain ⟨v, hv⟩ := he
  have hvR : v ≤ R := by omega
  have hv0 : 0 < v := by omega
  have hmul : t = 2 * v := by omega
  rw [hmul, hp.dvd_mul] at hd
  rcases hd with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · have := Nat.le_of_dvd hv0 h
    omega

/-- Equality of two cross-products already fixes the prime tuple up
to permutation: numerators all reduce without cancellation. -/
theorem prime_tuples_perm_of_cross_eq {R : ℕ} {u v U V : List ℕ}
    (hR : 1 < R)
    (hu : ∀ p ∈ u, p.Prime ∧ R < p)
    (hv : ∀ p ∈ v, p.Prime ∧ R < p)
    (hU : ∀ a ∈ U, 0 < a ∧ a ≤ 2 * R ∧ Even a)
    (hV : ∀ a ∈ V, 0 < a ∧ a ≤ 2 * R ∧ Even a)
    (h : u.prod * V.prod = v.prod * U.prod) : u.Perm v := by
  have hc (ps ss : List ℕ) (hp : ∀ p ∈ ps, p.Prime ∧ R < p)
      (hs : ∀ s ∈ ss, 0 < s ∧ s ≤ 2 * R ∧ Even s) :
      ps.prod.Coprime ss.prod := by
    refine Nat.coprime_list_prod_left_iff.mpr fun p hpm => ?_
    refine Nat.coprime_list_prod_right_iff.mpr fun a ham => ?_
    obtain ⟨hpp, hRp⟩ := hp p hpm
    obtain ⟨ha0, haR, haE⟩ := hs a ham
    exact hpp.coprime_iff_not_dvd.mpr (dyadic_prime_not_dvd_even hR hpp hRp ha0 haR haE)
  have huv : u.prod ∣ v.prod := (hc u U hu hU).dvd_of_dvd_mul_right (h ▸ dvd_mul_right _ _)
  have hvu : v.prod ∣ u.prod := (hc v V hv hV).dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right _ _)
  have hprod : u.prod = v.prod := Nat.dvd_antisymm huv hvu
  exact (Nat.primeFactorsList_unique hprod (fun p hp => (hu p hp).1)).trans
    (Nat.primeFactorsList_unique rfl (fun p hp => (hv p hp).1)).symm

/-- Distinct fractions in one residue fiber are separated by the
modulus divided by the product of the two positive denominators. -/
theorem residue_fraction_spacing {m a b c d : ℕ} (_hm : 0 < m)
    (hb : 0 < b) (hd : 0 < d)
    (hmod : Nat.ModEq m (a * d) (c * b)) (hne : a * d ≠ c * b) :
    (m : ℝ) / ((b : ℝ) * (d : ℝ)) ≤
      |(a : ℝ) / (b : ℝ) - (c : ℝ) / (d : ℝ)| := by
  have split (x y : ℕ) (hxy : x < y) (h : Nat.ModEq m x y) :
      (m : ℝ) ≤ (y : ℝ) - (x : ℝ) := by
    have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) h.dvd'
    have hc : (m : ℝ) ≤ ((y - x : ℕ) : ℝ) := by exact_mod_cast hh
    rwa [Nat.cast_sub hxy.le] at hc
  have habs : (m : ℝ) ≤ |(a : ℝ) * d - (b : ℝ) * c| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hh := split _ _ h hmod
      push_cast at hh
      rw [mul_comm (b : ℝ), abs_sub_comm]
      exact hh.trans (le_abs_self _)
    · have hh := split _ _ h hmod.symm
      push_cast at hh
      rw [mul_comm (b : ℝ)]
      exact hh.trans (le_abs_self _)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_sub_div _ _ hbR.ne' hdR.ne', abs_div, abs_of_pos (mul_pos hbR hdR)]
  exact div_le_div_of_nonneg_right habs (mul_nonneg hbR.le hdR.le)

private theorem interval_list_bound (δ : ℝ) (hδ : 0 ≤ δ) (l : List ℝ)
    (hsep : l.Pairwise (fun x y => x + δ ≤ y)) (a b : ℝ) (hab : a ≤ b)
    (hbox : ∀ x ∈ l, a ≤ x ∧ x ≤ b) :
    ((l.length : ℝ) - 1) * δ ≤ b - a := by
  induction l generalizing a with
  | nil => simp only [List.length_nil, Nat.cast_zero, zero_sub, neg_mul, one_mul]; linarith
  | cons x l ih =>
    cases l with
    | nil => simpa using sub_nonneg.mpr hab
    | cons y l =>
      obtain ⟨hxy, hp⟩ := List.pairwise_cons.mp hsep
      have hx := hbox x (by simp)
      have hy := hbox y (by simp)
      have hyGap := hxy y (by simp)
      have htail : ∀ z ∈ y :: l, x + δ ≤ z ∧ z ≤ b := fun z hz =>
        ⟨hxy z hz, (hbox z (List.mem_cons_of_mem _ hz)).2⟩
      have H := ih hp (x + δ) (hyGap.trans hy.2) htail
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at H ⊢
      linarith

/-- Cardinal bound for a finite, equally separated interval. -/
theorem interval_finset_bound (S : Finset ℝ) {δ a b : ℝ} (hδ : 0 ≤ δ) (hab : a ≤ b)
    (hbox : ∀ x ∈ S, a ≤ x ∧ x ≤ b)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    ((S.card : ℝ) - 1) * δ ≤ b - a := by
  classical
  let l := S.sort
  have hlin : ∀ x, x ∈ l ↔ x ∈ S := fun _ => Finset.mem_sort (s := S) (· ≤ ·)
  have hp := (S.sortedLT_sort).pairwise
  have hgap : l.Pairwise (fun x y => x + δ ≤ y) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hlt := List.pairwise_iff_getElem.mp hp i j hi hj hij
    have hx := hlin _ |>.mp (List.getElem_mem hi)
    have hy := hlin _ |>.mp (List.getElem_mem hj)
    have hdist := hsep _ hx _ hy (ne_of_lt hlt)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hdist
    linarith
  simpa [l] using interval_list_bound δ hδ l hgap a b hab
    (fun x hx => hbox x ((hlin x).mp hx))

/-- The interval's separated fractions each carry at most k! orderings. -/
theorem residue_fiber_card_bound (T : Finset (List ℕ)) (shift : List ℕ → List ℕ)
    {R m k U : ℕ} {a b : ℝ} (hR : 1 < R) (hm : 0 < m) (hU : 0 < U)
    (hab : a ≤ b)
    (ht : ∀ l ∈ T, l.length = k ∧ ∀ p ∈ l, p.Prime ∧ R < p)
    (hs : ∀ l ∈ T, ∀ t ∈ shift l, 0 < t ∧ t ≤ 2 * R ∧ Even t)
    (hD : ∀ l ∈ T, 0 < (shift l).prod ∧ (shift l).prod ≤ U)
    (hbox : ∀ l ∈ T, a ≤ (l.prod : ℝ) / (shift l).prod ∧
      (l.prod : ℝ) / (shift l).prod ≤ b)
    (hmod : ∀ l ∈ T, ∀ l' ∈ T,
      Nat.ModEq m (l.prod * (shift l').prod) (l'.prod * (shift l).prod)) :
    (T.card : ℝ) ≤ (k.factorial : ℝ) * (1 + (b - a) * ((U : ℝ) ^ 2) / m) := by
  classical
  let f : List ℕ → ℝ := fun l => (l.prod : ℝ) / (shift l).prod
  let S : Finset ℝ := T.image f
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  let δ : ℝ := (m : ℝ) / (U : ℝ)^2
  have hδ : 0 < δ := div_pos hm' (sq_pos_of_pos hU')
  have hgap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x-y| := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨l', hl', rfl⟩
    have H := (hD l hl).1
    have H' := (hD l' hl').1
    have HR : (0 : ℝ) < (shift l).prod := by exact_mod_cast H
    have HR' : (0 : ℝ) < (shift l').prod := by exact_mod_cast H'
    have hne : l.prod * (shift l').prod ≠ l'.prod * (shift l).prod := by
      intro he
      apply hxy
      exact (div_eq_div_iff HR.ne' HR'.ne').mpr (by exact_mod_cast he)
    have hbound : ((shift l).prod : ℝ) * (shift l').prod ≤ (U : ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul (by exact_mod_cast (hD l hl).2) (by exact_mod_cast (hD l' hl').2)
        HR'.le hU'.le
    exact (div_le_div_of_nonneg_left hm'.le (mul_pos HR HR') hbound).trans
      (residue_fraction_spacing hm H H' (hmod l hl l' hl') hne)
  have hbS : ∀ x ∈ S, a ≤ x ∧ x ≤ b := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
    exact hbox l hl
  have hpack := interval_finset_bound S hδ.le hab hbS hgap
  have hcardS : (S.card : ℝ) ≤ 1 + (b - a) * ((U : ℝ)^2) / m := by
    have tmp := (le_div_iff₀ hδ).mpr hpack
    dsimp [δ] at tmp
    rw [div_div_eq_mul_div] at tmp
    linarith
  have hlocal : ∀ x ∈ S, (T.filter (fun l => f l = x)).card ≤ k.factorial := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
    have hsub : T.filter (fun p => f p = f l) ⊆ l.permutations.toFinset := by
      intro p hp
      obtain ⟨hpT, hpeq⟩ := Finset.mem_filter.mp hp
      have hpos : (0 : ℝ) < (shift p).prod := by exact_mod_cast (hD p hpT).1
      have hpos' : (0 : ℝ) < (shift l).prod := by exact_mod_cast (hD l hl).1
      have he := (div_eq_div_iff hpos.ne' hpos'.ne').mp hpeq
      refine List.mem_toFinset.mpr (List.mem_permutations.mpr ?_)
      exact prime_tuples_perm_of_cross_eq hR (ht p hpT).2 (ht l hl).2 (hs p hpT) (hs l hl)
        (by exact_mod_cast he)
    calc
      _ ≤ l.permutations.toFinset.card := Finset.card_le_card hsub
      _ ≤ l.permutations.length := List.toFinset_card_le _
      _ = k.factorial := by rw [List.length_permutations, (ht l hl).1]
  have htS : T.card ≤ S.card * k.factorial := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := S)
      (fun x hx => Finset.mem_image_of_mem f hx)]
    simpa using Finset.sum_le_sum hlocal
  have hcast : (T.card : ℝ) ≤ (S.card : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast htS
  have hn : 0 ≤ ((k.factorial : ℕ) : ℝ) := by positivity
  simpa [mul_comm] using hcast.trans (mul_le_mul_of_nonneg_right hcardS hn)

/-- Products of the literal fractions p/(p+1) lie near 1. -/
theorem plus_ratio_bounds {R : ℕ} (hR : 1 < R) (l : List ℕ)
    (hp : ∀ p ∈ l, p.Prime ∧ R < p ∧ p < 2 * R) :
    0 < (l.map Nat.succ).prod ∧ (l.map Nat.succ).prod ≤ (2*R)^l.length ∧
    1 - (l.length : ℝ) / R ≤ (l.prod : ℝ) / (l.map Nat.succ).prod ∧
    (l.prod : ℝ) / (l.map Nat.succ).prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hpr, hRp, hpR⟩ := hp p (by simp)
    obtain ⟨hpos, hD, hlo, hhi⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have hpp : (0 : ℝ) ≤ p := by positivity
    have hpp1 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have hRR : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    have hRp1 : (R : ℝ) ≤ ((p+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : R ≤ p+1)
    have ratio_hi : (p : ℝ) / ((p + 1 : ℕ) : ℝ) ≤ 1 := by
      apply (div_le_iff₀ hpp1).mpr
      push_cast
      linarith
    have ratio_close : 1 - (p : ℝ) / ((p + 1 : ℕ) : ℝ) ≤ 1 / R := by
      have hh : 1 - (p : ℝ) / ((p + 1 : ℕ) : ℝ) = 1 / ((p + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      rw [hh]
      exact div_le_div_of_nonneg_left zero_le_one hRR hRp1
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_eq_add_one]
    refine ⟨Nat.mul_pos (by omega) hpos, ?_, ?_, ?_⟩
    · rw [pow_succ, Nat.mul_comm ((2*R)^l.length)]
      exact Nat.mul_le_mul (by omega) hD
    · push_cast only [Nat.cast_mul, Nat.cast_succ]
      rw [mul_div_mul_comm]
      let x : ℝ := (p : ℝ) / ((p : ℝ) + 1)
      let y : ℝ := (l.prod : ℝ) / (l.map Nat.succ).prod
      change 1 - ((l.length : ℝ) + 1) / R ≤ x * y
      have hy : 0 ≤ 1-y := sub_nonneg.mpr hhi
      have hx := mul_le_of_le_one_left hy ratio_hi
      rw [add_div]
      push_cast at hx
      change x * (1-y) ≤ 1-y at hx
      push_cast at ratio_close
      change 1-x ≤ 1 / (R : ℝ) at ratio_close
      change 1 - (l.length : ℝ) / R ≤ y at hlo
      linarith
    · push_cast only [Nat.cast_mul]
      rw [mul_div_mul_comm]
      exact mul_le_one₀ ratio_hi (by positivity) hhi

/-- Exact literal bound for k-tuples of primes in the same residue
fiber of the product of p/(p+1). No coprimality to m is needed once
the cross-product congruence is available. -/
theorem plus_cross_fiber_card_bound (T : Finset (List ℕ)) {R m k : ℕ}
    (hR : 1 < R) (hm : 0 < m)
    (ht : ∀ l ∈ T, l.length = k ∧ ∀ p ∈ l, p.Prime ∧ R < p ∧ p < 2 * R)
    (hmod : ∀ l ∈ T, ∀ l' ∈ T, Nat.ModEq m
      (l.prod * (l'.map Nat.succ).prod) (l'.prod * (l.map Nat.succ).prod)) :
    (T.card : ℝ) ≤ (k.factorial : ℝ) *
      (1 + ((k : ℝ) / R) * (((2 * R)^k : ℕ) : ℝ)^2 / m) := by
  have hRR : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hb := @residue_fiber_card_bound T (List.map Nat.succ) R m k ((2*R)^k)
    (1 - (k : ℝ) / R) 1 hR hm (pow_pos (by omega) _)
    (sub_le_self _ (div_nonneg (by positivity) hRR.le))
    (fun l hl => ⟨(ht l hl).1, fun p hp => ⟨((ht l hl).2 p hp).1, ((ht l hl).2 p hp).2.1⟩⟩)
  have heven : ∀ l ∈ T, ∀ t ∈ l.map Nat.succ, 0 < t ∧ t ≤ 2*R ∧ Even t := by
    intro l hl t ht'
    rcases List.mem_map.mp ht' with ⟨p, hpl, rfl⟩
    obtain ⟨hP, hRP, hpR⟩ := (ht l hl).2 p hpl
    obtain ⟨x, hx⟩ := hP.odd_of_ne_two (by omega)
    exact ⟨by omega, by omega, ⟨x+1, by omega⟩⟩
  specialize hb heven
    (fun l hl => by
      have h := plus_ratio_bounds hR l (ht l hl).2
      exact ⟨h.1, (ht l hl).1 ▸ h.2.1⟩)
    (fun l hl => by
      have h := plus_ratio_bounds hR l (ht l hl).2
      exact ⟨(ht l hl).1 ▸ h.2.2.1, h.2.2.2⟩)
    hmod
  convert hb using 2; ring

/-- Index-tuples version for composition of the convolution shifts. -/
theorem plus_tuple_fiber_card_bound {R m k : ℕ} (T : Finset (Fin k → ℕ))
    (hR : 1 < R) (hm : 0 < m)
    (ht : ∀ s ∈ T, ∀ i, (s i).Prime ∧ R < s i ∧ s i < 2*R)
    (hmod : ∀ s ∈ T, ∀ t ∈ T, Nat.ModEq m
       ((∏ i, s i) * (∏ i, (t i + 1))) ((∏ i, t i) * (∏ i, (s i + 1)))) :
    (T.card : ℝ) ≤ (k.factorial : ℝ) *
      (1 + ((k : ℝ) / R) * (((2 * R)^k : ℕ) : ℝ)^2 / m) := by
  classical
  let U := T.image List.ofFn
  have hcard : U.card = T.card :=
    Finset.card_image_of_injective T List.ofFn_injective
  have ht' : ∀ l ∈ U, l.length = k ∧ ∀ p ∈ l, p.Prime ∧ R < p ∧ p < 2 * R := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨s, hs, rfl⟩
    exact ⟨List.length_ofFn, List.forall_mem_ofFn_iff.mpr (ht s hs)⟩
  have hmod' : ∀ l ∈ U, ∀ l' ∈ U, Nat.ModEq m
      (l.prod * (l'.map Nat.succ).prod) (l'.prod * (l.map Nat.succ).prod) := by
    intro l hl l' hl'
    rcases Finset.mem_image.mp hl with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hl' with ⟨t, ht', rfl⟩
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply, Nat.succ_eq_add_one]
    exact hmod s hs t ht'
  rw [← hcard]
  exact plus_cross_fiber_card_bound U hR hm ht' hmod'

end PowerfreeSpacing

open Finset

namespace PowerfreeEnergy

/-- Nonnegative integral log-convex sequences admit endpoint interpolation. -/
theorem interpolate (E : ℕ → ℕ) (h : ∀ i, E (i+1) ^ 2 ≤ E i * E (i+2))
    (k : ℕ) : E 1 ^ (k+1) ≤ E 0 ^ k * E (k+1) := by
  have step (i : ℕ) : E 1 * E i ≤ E 0 * E (i+1) := by
    induction i with
    | zero => simp [Nat.mul_comm]
    | succ i ih =>
      have hi := h i
      rcases Nat.eq_zero_or_pos (E i) with he | hp
      · rw [he, zero_mul, sq] at hi
        have hz := Nat.eq_zero_of_le_zero hi
        have hn : E (i+1) = 0 := (mul_eq_zero.mp hz).elim id id
        rw [hn, mul_zero]
        exact Nat.zero_le _
      apply Nat.le_of_mul_le_mul_left _ hp
      calc
        E i * (E 1 * E (i+1)) = (E 1 * E i) * E (i+1) := by ring
        _ ≤ (E 0 * E (i+1)) * E (i+1) := Nat.mul_le_mul_right _ ih
        _ = E 0 * E (i+1) ^ 2 := by ring
        _ ≤ E 0 * (E i * E (i+2)) := Nat.mul_le_mul_left _ hi
        _ = E i * (E 0 * E (i+2)) := by ring
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      E 1 ^ (k+2) = E 1 ^ (k+1) * E 1 := pow_succ _ _
      _ ≤ (E 0 ^ k * E (k+1)) * E 1 := Nat.mul_le_mul_right _ ih
      _ = E 0 ^ k * (E 1 * E (k+1)) := by ring
      _ ≤ E 0 ^ k * (E 0 * E (k+2)) := Nat.mul_le_mul_left _ (step (k+1))
      _ = E 0 ^ (k+1) * E (k+2) := by ring

variable {D : Type*} {G : D → Type*} {R : D → Type*}

def pair [Fintype D] [∀ d, Fintype (G d)] (u v : ∀ d, G d → ℕ) : ℕ :=
  ∑ d, ∑ g, u d g * v d g

def step [∀ d, CommGroup (G d)] [∀ d, Fintype (R d)]
    (a : ∀ d, R d → G d) (u : ∀ d, G d → ℕ) (d : D) (g : G d) : ℕ :=
  ∑ r, u d (a d r * g)

section Dot

variable [Fintype D] [∀ d, Fintype (G d)]

theorem pair_comm (u v : ∀ d, G d → ℕ) : pair u v = pair v u := by
  unfold pair
  simp_rw [Nat.mul_comm (u _ _)]

theorem cs (u v : ∀ d, G d → ℕ) : pair u v ^ 2 ≤ pair u u * pair v v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Sigma G ↦ u i.1 i.2) (fun i ↦ v i.1 i.2)
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sigma] at h
  simpa only [pair, sq] using h

variable [∀ d, CommGroup (G d)] [∀ d, Fintype (R d)]

theorem adjoint (a : ∀ d, R d → G d) (u v : ∀ d, G d → ℕ) :
    pair (step a u) v = pair u (step (fun d r ↦ (a d r)⁻¹) v) := by
  unfold pair step
  apply sum_congr rfl
  intro d _
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (G d)))]
  apply sum_congr rfl
  intro r _
  apply Fintype.sum_equiv (Equiv.mulLeft (a d r))
  intro g
  change _ = u d (a d r * g) * v d ((a d r)⁻¹ * (a d r * g))
  rw [inv_mul_cancel_left]

end Dot

variable [∀ d, CommGroup (G d)] [∀ d, Fintype (R d)]

theorem step_comm (a b : ∀ d, R d → G d) (u : ∀ d, G d → ℕ) :
    step a (step b u) = step b (step a u) := by
  funext d g
  unfold step
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (b _ _)]

section Normal

variable [Fintype D] [∀ d, Fintype (G d)]

theorem normal (a : ∀ d, R d → G d) (u : ∀ d, G d → ℕ) :
    pair (step (fun d r ↦ (a d r)⁻¹) u) (step (fun d r ↦ (a d r)⁻¹) u) =
      pair (step a u) (step a u) := by
  let b : ∀ d, R d → G d := fun d r ↦ (a d r)⁻¹
  calc
    _ = pair (step a (step b u)) u := (adjoint a (step b u) u).symm
    _ = pair (step b (step a u)) u := by rw [step_comm]
    _ = pair u (step b (step a u)) := pair_comm _ _
    _ = _ := (adjoint a u (step a u)).symm

theorem power_cs (a : ∀ d, R d → G d) (P Q : ∀ d, G d → ℕ) (k : ℕ) :
    pair P (step a Q) ^ (2 * (k+1)) ≤
      pair P P ^ (k+1) * pair Q Q ^ k * pair ((step a)^[k+1] Q) ((step a)^[k+1] Q) := by
  let E (i : ℕ) := pair ((step a)^[i] Q) ((step a)^[i] Q)
  have h (i : ℕ) : E (i+1) ^ 2 ≤ E i * E (i+2) := by
    let u := (step a)^[i] Q
    let b : ∀ d, R d → G d := fun d r ↦ (a d r)⁻¹
    have h₀ := cs u (step b (step a u))
    rw [show pair u (step b (step a u)) = pair (step a u) (step a u) from
      (adjoint a u (step a u)).symm, normal a (step a u)] at h₀
    dsimp only [E]
    rw [Function.iterate_succ_apply' (step a) (i+1), Function.iterate_succ_apply' (step a) i]
    exact h₀
  have hi : pair (step a Q) (step a Q) ^ (k+1) ≤
      pair Q Q ^ k * pair ((step a)^[k+1] Q) ((step a)^[k+1] Q) := interpolate E h k
  rw [pow_mul, mul_assoc]
  refine (Nat.pow_le_pow_left (cs P (step a Q)) (k+1)).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ hi

end Normal

/-- The iterated step counts all ordered k-tuples of labels, with repetitions. -/
theorem expand (a : ∀ d, R d → G d) (Q : ∀ d, G d → ℕ) (d : D) (k : ℕ) (g : G d) :
    (step a)^[k] Q d g = ∑ r : Fin k → R d, Q d ((∏ i, a d (r i)) * g) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (∑ r, (step a)^[k] Q d (a d r * g)) = _
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) ↦ R d))
        (fun s ↦ Q d ((∏ i, a d (s i)) * g)), Fintype.sum_prod_type]
    apply sum_congr rfl
    intro r _
    rw [ih]
    apply sum_congr rfl
    intro s _
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv, mul_assoc, mul_left_comm]

variable [∀ d, Fintype (G d)]

theorem mass (a : ∀ d, R d → G d) (Q : ∀ d, G d → ℕ) (d : D) (k : ℕ) :
    (∑ g, (step a)^[k] Q d g) = Fintype.card (R d) ^ k * ∑ g, Q d g := by
  simp_rw [expand]
  rw [sum_comm]
  have hs (r : Fin k → R d) :
      (∑ g, Q d ((∏ i, a d (r i)) * g)) = ∑ g, Q d g :=
    Equiv.sum_comp (Equiv.mulLeft _) (Q d)
  simp_rw [hs]
  simp

variable [∀ d, DecidableEq (G d)]

theorem atom (a : ∀ d, R d → G d) (Q : ∀ d, G d → ℕ) (d : D) (k L : ℕ)
    (hL : ∀ g : G d, #{s : Fin k → R d | (∏ i, a d (s i)) = g} ≤ L)
    (g : G d) : (step a)^[k] Q d g ≤ L * ∑ h, Q d h := by
  rw [expand]
  calc
    _ = ∑ h : G d, ∑ r : Fin k → R d,
        if (∏ i, a d (r i)) = h then Q d (h * g) else 0 := by
      rw [sum_comm]
      simp
    _ ≤ ∑ h : G d, L * Q d (h * g) := by
      apply sum_le_sum
      intro h _
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hL h)
    _ = _ := by
      rw [← mul_sum]
      exact congrArg (L * ·) (Equiv.sum_comp (Equiv.mulRight g) (Q d))

variable [Fintype D]

/-- Finite integral convolution bound over any family of finite abelian groups.
The incidence count and every right-hand side term are unnormalized counts.
Only the maximum number of ordered tuples giving one product is required. -/
theorem incidence (a : ∀ d, R d → G d) (P Q : ∀ d, G d → ℕ) (L : D → ℕ)
    (k : ℕ) (hk : 0 < k)
    (hL : ∀ d, ∀ g : G d, #{s : Fin k → R d | (∏ i, a d (s i)) = g} ≤ L d) :
    (∑ d, ∑ g, P d g * ∑ r, Q d (a d r * g)) ^ (2 * k) ≤
      (∑ d, ∑ g, P d g ^ 2) ^ k * (∑ d, ∑ g, Q d g ^ 2) ^ (k-1) *
        ∑ d, L d * Fintype.card (R d) ^ k * (∑ g, Q d g) ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hp : pair P P = ∑ d, ∑ g, P d g ^ 2 := by simp [pair, sq]
  have hq : pair Q Q = ∑ d, ∑ g, Q d g ^ 2 := by simp [pair, sq]
  rw [← hp, ← hq, Nat.succ_sub_one]
  refine (power_cs a P Q n).trans (Nat.mul_le_mul_left _ ?_)
  unfold pair
  apply sum_le_sum
  intro d _
  calc
    _ ≤ ∑ g, (L d * ∑ h, Q d h) * (step a)^[n+1] Q d g := by
      apply sum_le_sum
      intro g _
      exact Nat.mul_le_mul_right _ (atom a Q d (n+1) (L d) (hL d) g)
    _ = _ := by
      rw [← mul_sum, mass, Nat.succ_eq_add_one]
      ring

end PowerfreeEnergy

namespace PowerfreeEnergy

section Histogram

variable {G : Type*} [Fintype G] [DecidableEq G]

def hist (A : Finset ℕ) (u : ℕ → Prop) [DecidablePred u] (p : ℕ → G)
    (g : G) : ℕ := ∑ x ∈ A, if u x then if p x = g then 1 else 0 else 0

theorem hist_mul (A : Finset ℕ) (u : ℕ → Prop) [DecidablePred u] (p : ℕ → G)
    (F : G → ℕ) :
    (∑ g, hist A u p g * F g) = ∑ x ∈ A, if u x then F (p x) else 0 := by
  unfold hist
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hu : u x <;> simp [hu]

theorem hist_mass (A : Finset ℕ) (u : ℕ → Prop) [DecidablePred u] (p : ℕ → G) :
    (∑ g, hist A u p g) ≤ A.card := by
  simpa only [mul_one, ← Finset.card_filter] using
    (hist_mul A u p (fun _ ↦ 1)).le.trans (by
      rw [← Finset.card_filter]
      exact card_filter_le _ _)

theorem hist_collisions (A : Finset ℕ) (u : ℕ → Prop) [DecidablePred u] (p : ℕ → G)
    (c : ℕ → ℕ → Prop) [∀ x, DecidablePred (c x)]
    (h : ∀ x y, u x → u y → p y = p x → c x y) :
    (∑ g, hist A u p g ^ 2) ≤ ∑ x ∈ A, ∑ y ∈ A, if c x y then 1 else 0 := by
  simp_rw [sq]
  rw [hist_mul A u p (hist A u p)]
  apply sum_le_sum
  intro x _
  split_ifs with hx
  · unfold hist
    apply sum_le_sum
    intro y _
    by_cases hy : u y
    · by_cases hh : p y = p x
      · simp [hy, hh, h x y hx hy hh]
      · simp [hy, hh]
    · simp [hy]
  · exact Nat.zero_le _

variable [CommGroup G]

theorem hist_step (R A B : Finset ℕ)
    (w u v : ℕ → Prop) [DecidablePred w] [DecidablePred u] [DecidablePred v]
    (a p q : ℕ → G) (c : ℕ → ℕ → ℕ → Prop) [∀ r x, DecidablePred (c r x)]
    (h : ∀ r x y, c r x y → w r ∧ u x ∧ v y ∧ q y = a r * p x) :
    (∑ r ∈ R, ∑ x ∈ A, ∑ y ∈ B, if c r x y then 1 else 0) ≤
      ∑ g, hist A u p g * ∑ r : ↥(R.filter w), hist B v q (a r * g) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset G))]
  rw [sum_coe_sort (R.filter w) (fun r ↦ ∑ g, hist A u p g * hist B v q (a r * g)),
    Finset.sum_filter]
  apply sum_le_sum
  intro r _
  rw [hist_mul A u p (fun g ↦ hist B v q (a r * g))]
  by_cases hw : w r
  · rw [if_pos hw]
    apply sum_le_sum
    intro x _
    by_cases hx : u x
    · rw [if_pos hx]
      unfold hist
      apply sum_le_sum
      intro y _
      by_cases hc : c r x y
      · obtain ⟨-, -, hy, hxy⟩ := h r x y hc
        simp [hc, hy, hxy]
      · simp [hc]
    · have hn (y : ℕ) : ¬c r x y := fun hc ↦ hx (h r x y hc).2.1
      simp [hn, hx]
  · have hn (x y : ℕ) : ¬c r x y := fun hc ↦ hw (h r x y hc).1
    simp [hn, hw]

end Histogram

section Modular

def unitAt (m x : ℕ) : (ZMod m)ˣ :=
  if h : x.Coprime m then ZMod.unitOfCoprime x h else 1

theorem unitAt_val {m x : ℕ} (h : x.Coprime m) :
    (unitAt m x : ZMod m) = (x : ZMod m) := by
  rw [unitAt, dif_pos h, ZMod.coe_unitOfCoprime]

abbrev valid (m : ℕ) (f : ℕ → ℕ) (x : ℕ) : Prop :=
  Nat.Coprime x m ∧ Nat.Coprime (f x) m

def quotient (m : ℕ) (x y : ℕ) : (ZMod m)ˣ := unitAt m x / unitAt m y

theorem equal_ratio {m x y u v : ℕ} (hx : x.Coprime m) (hy : y.Coprime m)
    (hu : u.Coprime m) (hv : v.Coprime m)
    (he : quotient m x y = quotient m u v) : x * v ≡ u * y [MOD m] := by
  have hp : unitAt m x * unitAt m v = unitAt m u * unitAt m y :=
    div_eq_div_iff_mul_eq_mul.mp he
  have h := congrArg (fun z : (ZMod m)ˣ ↦ (z : ZMod m)) hp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Units.val_mul, unitAt_val hx, unitAt_val hy, unitAt_val hu, unitAt_val hv,
    Nat.cast_mul] using h

abbrev hit (d : ℕ) (f t : ℕ → ℕ) (r x y : ℕ) : Prop :=
  Nat.Coprime (x * y * r) d ∧ f x * f y * t r ≡ x * y * r [MOD d ^ 2]

theorem hit_units (d : ℕ) (f t : ℕ → ℕ) (r x y : ℕ) (h : hit d f t r x y) :
    valid (d^2) t r ∧ valid (d^2) f x ∧ valid (d^2) f y ∧
      quotient (d^2) (f y) y = quotient (d^2) r (t r) * quotient (d^2) x (f x) := by
  let m := d^2
  have hc : Nat.Coprime (x * y * r) m := h.1.pow_right 2
  have he : ((f x * f y * t r : ℕ) : ZMod m) = ((x * y * r : ℕ) : ZMod m) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h.2
  have hf : Nat.Coprime (f x * f y * t r) m := by
    rw [← ZMod.isUnit_iff_coprime, he, ZMod.isUnit_iff_coprime]
    exact hc
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left] at hc hf
  obtain ⟨⟨hx, hy⟩, hr⟩ := hc
  obtain ⟨⟨hfx, hfy⟩, ht⟩ := hf
  refine ⟨⟨hr, ht⟩, ⟨hx, hfx⟩, ⟨hy, hfy⟩, ?_⟩
  change unitAt m (f y) / unitAt m y = unitAt m r / unitAt m (t r) *
    (unitAt m x / unitAt m (f x))
  rw [div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  simp only [Units.val_mul, unitAt_val hx, unitAt_val hy, unitAt_val hr, unitAt_val hfx,
    unitAt_val hfy, unitAt_val ht]
  simp only [Nat.cast_mul] at he
  exact (show (f y : ZMod m) * (t r * (f x : ZMod m)) =
    (f x : ZMod m) * f y * t r by ring).trans (he.trans (by ring))

theorem prod_ratio_val {m k : ℕ} (x : Fin k → ℕ) (hx : ∀ i, (x i).Coprime m) :
    ((∏ i, unitAt m (x i)) : (ZMod m)ˣ).val = ((∏ i, x i : ℕ) : ZMod m) := by
  rw [Nat.cast_prod]
  rw [Units.coe_prod]
  apply prod_congr rfl
  exact fun i _ ↦ unitAt_val (hx i)

theorem equal_prod {m k : ℕ} (t : ℕ → ℕ) (x y : Fin k → ℕ)
    (hx : ∀ i, valid m t (x i)) (hy : ∀ i, valid m t (y i))
    (he : (∏ i, quotient m (x i) (t (x i))) = ∏ i, quotient m (y i) (t (y i))) :
    (∏ i, x i) * (∏ i, t (y i)) ≡ (∏ i, y i) * (∏ i, t (x i)) [MOD m] := by
  simp only [quotient, Finset.prod_div_distrib, div_eq_div_iff_mul_eq_mul] at he
  have h := congrArg (fun z : (ZMod m)ˣ ↦ (z : ZMod m)) he
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have h₁ := prod_ratio_val x (fun i ↦ (hx i).1)
  have h₂ := prod_ratio_val y (fun i ↦ (hy i).1)
  have h₃ := prod_ratio_val (fun i ↦ t (x i)) (fun i ↦ (hx i).2)
  have h₄ := prod_ratio_val (fun i ↦ t (y i)) (fun i ↦ (hy i).2)
  simpa only [Nat.cast_mul, Units.val_mul, h₁, h₂, h₃, h₄] using h

end Modular

/-- Input to the analytic packing estimate. -/
def Packed (D R : Finset ℕ) (t : ℕ → ℕ) (k L : ℕ) : Prop :=
  ∀ d ∈ D, ∀ S : Finset (Fin k → ℕ),
    (∀ s ∈ S, ∀ i, s i ∈ R) →
    (∀ s ∈ S, ∀ u ∈ S, Nat.ModEq (d^2)
      ((∏ i, s i) * (∏ i, t (u i))) ((∏ i, u i) * (∏ i, t (s i)))) →
    S.card ≤ L

abbrev shifts (d : ℕ) (R : Finset ℕ) (t : ℕ → ℕ) : Finset ℕ :=
  R.filter (valid (d^2) t)

theorem packed_unit_bound {D R : Finset ℕ} {t : ℕ → ℕ} {k L : ℕ}
    (hp : Packed D R t k L) (d : ℕ) (hd : d ∈ D) (g : (ZMod (d^2))ˣ) :
    #{s : Fin k → ↥(shifts d R t) |
        (∏ i, quotient (d^2) (s i) (t (s i))) = g} ≤ L := by
  let S := univ.filter (fun s : Fin k → ↥(shifts d R t) ↦
    (∏ i, quotient (d^2) (s i) (t (s i))) = g)
  let lift : (Fin k → ↥(shifts d R t)) → Fin k → ℕ := fun s i ↦ (s i).val
  have hi : Function.Injective lift := by
    intro s u h
    funext i
    exact Subtype.ext (congrFun h i)
  change S.card ≤ L
  rw [← card_image_of_injective S hi]
  apply hp d hd
  · intro s hs i
    obtain ⟨u, -, rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp (u i).property).1
  · intro s hs u hu
    obtain ⟨s, hs₀, rfl⟩ := mem_image.mp hs
    obtain ⟨u, hu₀, rfl⟩ := mem_image.mp hu
    exact equal_prod t (lift s) (lift u)
      (fun i ↦ (mem_filter.mp (s i).property).2)
      (fun i ↦ (mem_filter.mp (u i).property).2)
      (Eq.trans (mem_filter.mp hs₀).2 (Eq.symm (mem_filter.mp hu₀).2))

/-- All ordered pairs with equal ratios by cross-multiplication, even nonunits. -/
def collisions (D A : Finset ℕ) (f : ℕ → ℕ) : ℕ :=
  #((D ×ˢ A ×ˢ A).filter fun p ↦
    Nat.ModEq (p.1^2) (f p.2.1 * p.2.2) (f p.2.2 * p.2.1))

/-- The actual ordered quadruples (d,r,x,y) passing the modular test. -/
def box (D R A B : Finset ℕ) (f t : ℕ → ℕ) : ℕ :=
  #((D ×ˢ R ×ˢ A ×ˢ B).filter fun p ↦
    hit p.1 f t p.2.1 p.2.2.1 p.2.2.2)

theorem collisions_eq (D A : Finset ℕ) (f : ℕ → ℕ) :
    collisions D A f = ∑ d : ↥D, ∑ x ∈ A, ∑ y ∈ A,
      if Nat.ModEq (d.val^2) (f x * y) (f y * x) then 1 else 0 := by
  rw [collisions, card_filter]
  simp only [Finset.sum_product]
  exact (sum_coe_sort D (fun d ↦ ∑ x ∈ A, ∑ y ∈ A,
    if Nat.ModEq (d^2) (f x * y) (f y * x) then 1 else 0)).symm

theorem box_eq (D R A B : Finset ℕ) (f t : ℕ → ℕ) :
    box D R A B f t = ∑ d : ↥D, ∑ r ∈ R, ∑ x ∈ A, ∑ y ∈ B,
      if hit d.val f t r x y then 1 else 0 := by
  rw [box, card_filter]
  simp only [Finset.sum_product]
  exact (sum_coe_sort D (fun d ↦ ∑ r ∈ R, ∑ x ∈ A, ∑ y ∈ B,
    if hit d f t r x y then 1 else 0)).symm

/-- Literal finite dyadic incidence inequality. The sizes below are actual cardinalities,
not endpoint estimates. No primality, multiplicativity or asymptotic hypothesis is implicit. -/
theorem box_bound {D R A B : Finset ℕ} {f t : ℕ → ℕ} {k L : ℕ}
    (hd : ∀ d ∈ D, 0 < d) (hk : 0 < k) (hp : Packed D R t k L) :
    box D R A B f t ^ (2*k) ≤
      collisions D A f ^ k * collisions D B f ^ (k-1) *
        (D.card * (L * R.card ^ k * B.card ^ 2)) := by
  let _ : ∀ d : ↥D, NeZero (d.val^2) := fun d ↦ ⟨(pow_pos (hd d.val d.property) 2).ne'⟩
  let G (d : ↥D) := (ZMod (d.val^2))ˣ
  let S (d : ↥D) := ↥(shifts d.val R t)
  let a : ∀ d : ↥D, S d → G d := fun d r ↦ quotient (d.val^2) r (t r)
  let P : ∀ d : ↥D, G d → ℕ := fun d ↦
    hist A (valid (d.val^2) f) (fun x ↦ quotient (d.val^2) x (f x))
  let Q : ∀ d : ↥D, G d → ℕ := fun d ↦
    hist B (valid (d.val^2) f) (fun y ↦ quotient (d.val^2) (f y) y)
  have hbox : box D R A B f t ≤ ∑ d, ∑ g, P d g * ∑ r, Q d (a d r * g) := by
    rw [box_eq]
    apply sum_le_sum
    intro d _
    exact hist_step R A B (valid (d.val^2) t) (valid (d.val^2) f)
      (valid (d.val^2) f) (fun r ↦ quotient (d.val^2) r (t r))
      (fun x ↦ quotient (d.val^2) x (f x)) (fun y ↦ quotient (d.val^2) (f y) y)
      (hit d.val f t) (hit_units d.val f t)
  have hpA : (∑ d, ∑ g, P d g ^ 2) ≤ collisions D A f := by
    rw [collisions_eq]
    apply sum_le_sum
    intro d _
    apply hist_collisions A (valid (d.val^2) f) (fun x ↦ quotient (d.val^2) x (f x))
    intro x y hx hy he
    have hm := equal_ratio hy.1 hy.2 hx.1 hx.2 he
    rwa [Nat.mul_comm y, Nat.mul_comm x] at hm
  have hpB : (∑ d, ∑ g, Q d g ^ 2) ≤ collisions D B f := by
    rw [collisions_eq]
    apply sum_le_sum
    intro d _
    apply hist_collisions B (valid (d.val^2) f) (fun y ↦ quotient (d.val^2) (f y) y)
    intro x y hx hy he
    exact equal_ratio hx.2 hx.1 hy.2 hy.1 he.symm
  have hs : (∑ d : ↥D, L * Fintype.card (S d) ^ k * (∑ g, Q d g) ^ 2) ≤
      D.card * (L * R.card ^ k * B.card ^ 2) := by
    calc
      _ ≤ ∑ _d : ↥D, L * R.card ^ k * B.card ^ 2 := by
        apply sum_le_sum
        intro d _
        have hS : Fintype.card (S d) ≤ R.card := by
          rw [Fintype.card_coe]
          exact card_filter_le _ _
        have hQ : (∑ g, Q d g) ≤ B.card :=
          hist_mass B (valid (d.val^2) f) (fun y ↦ quotient (d.val^2) (f y) y)
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS k))
          (Nat.pow_le_pow_left hQ 2)
      _ = _ := by simp
  have hi := incidence a P Q (fun _ ↦ L) k hk
    (fun d ↦ packed_unit_bound hp d.val d.property)
  exact ((Nat.pow_le_pow_left hbox (2*k)).trans hi).trans
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hpA k)
      (Nat.pow_le_pow_left hpB (k-1))) hs)

/-- Explicit dyadic estimate for the positive shift. All parameters are finite and
the only assumptions are the displayed lower size, prime support, and k positivity. -/
theorem plus_dyadic_box {D R A B : Finset ℕ} {f : ℕ → ℕ} {k M H : ℕ}
    (hd : ∀ d ∈ D, M ≤ d) (hM : 0 < M) (hH : 1 < H) (hk : 0 < k)
    (hr : ∀ r ∈ R, r.Prime ∧ H < r ∧ r < 2*H) :
    (box D R A B f (fun r ↦ r+1) : ℝ) ^ (2*k) ≤
      (collisions D A f : ℝ) ^ k * (collisions D B f : ℝ) ^ (k-1) *
        ((D.card : ℝ) * (((k.factorial : ℝ) *
          (1 + ((k : ℝ) / H) * (((2*H)^k : ℕ) : ℝ)^2 / (M : ℝ)^2)) *
          (R.card : ℝ) ^ k * (B.card : ℝ) ^ 2)) := by
  let C : ℝ := (k.factorial : ℝ) *
    (1 + ((k : ℝ) / H) * (((2*H)^k : ℕ) : ℝ)^2 / (M : ℝ)^2)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hd' : ∀ d ∈ D, 0 < d := fun d h ↦ lt_of_lt_of_le hM (hd d h)
  have hpack : Packed D R (fun r ↦ r+1) k ⌊C⌋₊ := by
    intro d h S hs he
    have h₀ := PowerfreeSpacing.plus_tuple_fiber_card_bound S hH (pow_pos (hd' d h) 2)
      (fun s u i ↦ hr (s i) (hs s u i)) he
    apply Nat.le_floor
    refine h₀.trans ?_
    unfold C
    rw [Nat.cast_pow d 2]
    have hle : (M : ℝ) ≤ d := by exact_mod_cast hd d h
    gcongr
  have hnat := box_bound (A := A) (B := B) (f := f) hd' hk hpack
  have hreal := Nat.cast_le (α := ℝ) |>.mpr hnat
  push_cast only [Nat.cast_mul, Nat.cast_pow] at hreal
  refine hreal.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Nat.floor_le hc

end PowerfreeEnergy

namespace PowerfreeEnergy

/-- Equality of two ratios pins the second input once its gcd is known. -/
theorem recover_eq {x y u v : ℕ} (hx : 0 < x)
    (he : u * y = v * x) (hg : x.gcd u = y.gcd v) : x = y := by
  have hh : x.gcd u * y = y.gcd v * x := by
    rw [← Nat.gcd_mul_right, ← Nat.gcd_mul_right, he, Nat.mul_comm x y]
  rw [← hg] at hh
  exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left u hx) hh.symm

theorem equal_card {A : Finset ℕ} {f : ℕ → ℕ} {G : ℕ}
    (ha : ∀ x ∈ A, 0 < x) (hg : ∀ x ∈ A, x.gcd (f x) ≤ G)
    {x : ℕ} (hx : 0 < x) : #{y ∈ A | f x * y = f y * x} ≤ G := by
  have h : #{y ∈ A | f x * y = f y * x} ≤ #(Icc 1 G) := by
    refine card_le_card_of_injOn (fun y ↦ y.gcd (f y)) ?_ ?_
    · intro y hy
      have hyA := (mem_filter.mp hy).1
      exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left (f y) (ha y hyA), hg y hyA⟩
    intro y hy z hz heq
    obtain ⟨hyA, hyx⟩ := mem_filter.mp hy
    obtain ⟨_, hzx⟩ := mem_filter.mp hz
    apply recover_eq (ha y hyA) _ heq
    apply Nat.eq_of_mul_eq_mul_right hx
    calc
      f y * z * x = f y * x * z := by ring
      _ = f x * y * z := by rw [hyx]
      _ = f x * z * y := by ring
      _ = f z * x * y := by rw [hzx]
      _ = f z * y * x := by ring
  simpa [Nat.card_Icc] using h

theorem det_card {D : Finset ℕ} {x y : ℕ} (hne : x ≠ y) :
    #{d ∈ D | x ≡ y [MOD d^2]} ≤ (Nat.dist x y).divisors.card := by
  apply card_le_card
  intro d hd
  have hmod := (mem_filter.mp hd).2
  have hh : x ≡ y [MOD d] := hmod.of_dvd (by rw [sq]; exact dvd_mul_right _ _)
  rw [Nat.mem_divisors]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [Nat.dist_eq_sub_of_le h.le]
    exact ⟨(Nat.modEq_iff_dvd' h.le).mp hh, (Nat.sub_pos_of_lt h).ne'⟩
  · rw [Nat.dist_eq_sub_of_le_right h.le]
    exact ⟨(Nat.modEq_iff_dvd' h.le).mp hh.symm, (Nat.sub_pos_of_lt h).ne'⟩

theorem collision_bound (D : Finset ℕ) {A : Finset ℕ} {f : ℕ → ℕ} {G T : ℕ}
    (ha : ∀ x ∈ A, 0 < x) (hg : ∀ x ∈ A, x.gcd (f x) ≤ G)
    (ht : ∀ x ∈ A, ∀ y ∈ A, (Nat.dist (f x * y) (f y * x)).divisors.card ≤ T) :
    collisions D A f ≤ T * A.card ^ 2 + G * A.card * D.card := by
  have hpair (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) :
      (∑ d ∈ D, if f x * y ≡ f y * x [MOD d^2] then 1 else 0) ≤
      T + if f x * y = f y * x then D.card else 0 := by
    rw [← card_filter]
    split_ifs with h
    · exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
    · exact (det_card h).trans (ht x hx y hy)
  rw [collisions, card_filter]
  simp only [Finset.sum_product]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _x ∈ A, (A.card * T + G * D.card) := by
      apply sum_le_sum
      intro x hx
      rw [Finset.sum_comm]
      refine (sum_le_sum (hpair x hx)).trans ?_
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (equal_card ha hg (ha x hx))) _
    _ = _ := by rw [sum_const, smul_eq_mul]; ring

/-- Explicit finite version of the subpower divisor bound. -/
theorem divisor_power (n j : ℕ) (hj : 0 < j) :
    n.divisors.card ^ j ≤ (j^j)^(2^j) * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_pow hj.ne']
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1)^j ≤
      (if p < 2^j then j^j else 1) * p ^ n.factorization p := by
    let e := n.factorization p
    have hp₂ : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
    split_ifs with hlt
    · calc
        (e+1)^j ≤ (j * 2^(e/j))^j := by
          apply Nat.pow_le_pow_left
          exact (Nat.lt_mul_div_succ e hj).trans_le (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
        _ = j^j * 2^(e/j*j) := by rw [mul_pow, pow_mul]
        _ ≤ j^j * p^e := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hp₂ _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self e j)))
    · rw [one_mul]
      calc
        (e+1)^j ≤ (2^e)^j := Nat.pow_le_pow_left Nat.lt_two_pow_self _
        _ = (2^j)^e := by rw [← pow_mul, Nat.mul_comm e, pow_mul]
        _ ≤ p^e := Nat.pow_le_pow_left (le_of_not_gt hlt) _
  have hsmall : #{p ∈ n.primeFactors | p < 2^j} ≤ 2^j := by
    refine (card_le_card (t := range (2^j)) ?_).trans (card_range _).le
    exact fun _ h ↦ mem_range.mpr (mem_filter.mp h).2
  rw [Nat.card_divisors hn.ne', ← Finset.prod_pow]
  refine (Finset.prod_le_prod' hlocal).trans ?_
  rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne',
    ← Finset.prod_filter, Finset.prod_const]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (pow_pos hj j) hsmall)

theorem collision_bound_cut (D : Finset ℕ) {A : Finset ℕ} {f : ℕ → ℕ} {G T j N : ℕ}
    (ha : ∀ x ∈ A, 0 < x) (hg : ∀ x ∈ A, x.gcd (f x) ≤ G)
    (hN : ∀ x ∈ A, x ≤ N ∧ f x ≤ N)
    (hj : 0 < j) (ht : (j^j)^(2^j) * N^2 ≤ T^j) :
    collisions D A f ≤ T * A.card ^ 2 + G * A.card * D.card := by
  apply collision_bound D ha hg
  intro x hx y hy
  have hxy : f x * y ≤ N^2 := by
    rw [sq]
    exact Nat.mul_le_mul (hN x hx).2 (hN y hy).1
  have hyx : f y * x ≤ N^2 := by
    rw [sq]
    exact Nat.mul_le_mul (hN y hy).2 (hN x hx).1
  have hd : Nat.dist (f x * y) (f y * x) ≤ N^2 := by
    unfold Nat.dist
    omega
  have hp := (divisor_power (Nat.dist (f x * y) (f y * x)) j hj).trans
    ((Nat.mul_le_mul_left _ hd).trans ht)
  by_contra! h
  exact (Nat.pow_lt_pow_left h hj.ne').not_ge hp

/-- Determinant energy with completely explicit finite losses. -/
theorem collision_budget {D A : Finset ℕ} {f : ℕ → ℕ} {G T j N U : ℕ}
    (hd : D.card ≤ U) (ha : A.card ≤ U)
    (hx : ∀ x ∈ A, 0 < x ∧ x.gcd (f x) ≤ G ∧ x ≤ N ∧ f x ≤ N)
    (hj : 0 < j) (ht : (j^j)^(2^j) * N^2 ≤ T^j) :
    collisions D A f ≤ (T+G) * U^2 := by
  refine (collision_bound_cut D (f := f) (G := G) (fun x u ↦ (hx x u).1)
    (fun x u ↦ (hx x u).2.1) (fun x u ↦ (hx x u).2.2) hj ht).trans ?_
  calc
    _ ≤ T * U^2 + G * U * U := by gcongr
    _ = _ := by ring

theorem gain_arithmetic {M H Z : ℝ} {k : ℕ}
    (hm : 0 < M) (hh : 0 < H) (h₁ : Z * M ≤ H^k) (h₂ : Z * H^k ≤ M * H) :
    Z * M * (1 + (k / H) * ((2 * H)^k)^2 / M^2) * H^k ≤
      H^(2*k) * (1 + k * 4^k) := by
  have hpow : ((2 * H)^k)^2 = 4^k * (H^k)^2 := by
    rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  rw [hpow]
  have hr : Z * H^k / (M * H) ≤ 1 := (div_le_one (mul_pos hm hh)).mpr h₂
  calc
    _ = (Z * M) * H^k + (Z * H^k / (M * H)) * k * (4^k * (H^k)^2) := by
      field_simp
    _ ≤ H^k * H^k + 1 * k * (4^k * (H^k)^2) := by gcongr
    _ = _ := by rw [Nat.mul_comm 2 k, pow_mul]; ring

/-- A fully explicit finite power saving for dyadic positive-shift coincidences.
The divisor exponent j and the tuple length k are independent parameters.
There are no assumptions on f beyond the displayed size and gcd bounds. -/
theorem dyadic_gain {D R A B : Finset ℕ} {f : ℕ → ℕ} {k j M H U V G T N Z : ℕ}
    (hM : 0 < M) (hH : 1 < H) (hk : 0 < k) (hj : 0 < j)
    (hd : ∀ d ∈ D, M ≤ d) (hr : ∀ r ∈ R, r.Prime ∧ H < r ∧ r < 2*H)
    (hxs : ∀ x ∈ A ∪ B, 0 < x ∧ x.gcd (f x) ≤ G ∧ x ≤ N ∧ f x ≤ N)
    (hD : D.card ≤ M) (hR : R.card ≤ H) (hA : A.card ≤ U) (hB : B.card ≤ V)
    (hU : M ≤ U) (hV : M ≤ V) (ht : (j^j)^(2^j) * N^2 ≤ T^j)
    (h₁ : Z * M ≤ H^k) (h₂ : Z * H^k ≤ M * H) :
    Z * box D R A B f (fun r ↦ r+1) ^ (2*k) ≤
      (U*V*H)^(2*k) * (T+G)^(2*k-1) * k.factorial * (1 + k * 4^k) := by
  have hu : collisions D A f ≤ (T+G) * U^2 := collision_budget
    (hD.trans hU) hA (fun x hx ↦ hxs x (mem_union_left _ hx)) hj ht
  have hv : collisions D B f ≤ (T+G) * V^2 := collision_budget
    (hD.trans hV) hB (fun x hx ↦ hxs x (mem_union_right _ hx)) hj ht
  have hU' : (collisions D A f : ℝ) ≤ ((T:ℝ)+G) * (U:ℝ)^2 := by exact_mod_cast hu
  have hV' : (collisions D B f : ℝ) ≤ ((T:ℝ)+G) * (V:ℝ)^2 := by exact_mod_cast hv
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hh : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hs := gain_arithmetic (k := k) (Z := Z) hm hh (by exact_mod_cast h₁)
    (by exact_mod_cast h₂)
  have hb := plus_dyadic_box (A := A) (B := B) (f := f) hd hM hH hk hr
  push_cast only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hb
  have hkd : k+(k-1) = 2*k-1 := by omega
  have hu2 : ((U:ℝ)^2)^k = (U:ℝ)^(2*k) := (pow_mul _ _ _).symm
  have hv2 : ((V:ℝ)^2)^(k-1) * (V:ℝ)^2 = (V:ℝ)^(2*k) := by
    rw [← pow_succ, Nat.sub_add_cancel hk, ← pow_mul]
  have hreal : (Z:ℝ) * (box D R A B f (fun r ↦ r+1) : ℝ) ^ (2*k) ≤
      ((U:ℝ)*V*H)^(2*k) * ((T:ℝ)+G)^(2*k-1) * k.factorial * (1 + (k:ℝ) * 4^k) := by
    calc
      _ ≤ (Z:ℝ) * ((((T:ℝ)+G)*U^2)^k * (((T:ℝ)+G)*V^2)^(k-1) *
          ((M:ℝ) * (((k.factorial : ℝ) *
            (1 + ((k : ℝ) / H) * ((2 * (H:ℝ))^k)^2 / (M:ℝ)^2)) *
            (H:ℝ)^k * (V:ℝ)^2))) := by
        refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (Z:ℝ))).trans ?_
        gcongr
      _ = ((U:ℝ)^(2*k) * (V:ℝ)^(2*k) * ((T:ℝ)+G)^(2*k-1) * k.factorial) *
          ((Z:ℝ) * M * (1 + ((k:ℝ) / H) * ((2 * (H:ℝ))^k)^2 / (M:ℝ)^2) * (H:ℝ)^k) := by
        rw [← hkd, pow_add, ← hu2, ← hv2, mul_pow (((T:ℝ)+G)) _ k,
          mul_pow (((T:ℝ)+G)) _ (k-1)]
        ring
      _ ≤ ((U:ℝ)^(2*k) * (V:ℝ)^(2*k) * ((T:ℝ)+G)^(2*k-1) * k.factorial) *
          ((H:ℝ)^(2*k) * (1 + (k:ℝ) * 4^k)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by rw [mul_pow ((U:ℝ)*V), mul_pow (U:ℝ)]; ring
  exact_mod_cast hreal

end PowerfreeEnergy

open Finset

namespace PowerfreeRoot

/-- A repeated coefficient can be stripped prime-by-prime without CRT,
even when it shares factors with the other multiplier. -/
theorem common_divisor_transfer {a t u v : ℕ} (h : a ∣ u * t)
    (hg : a.gcd u = a.gcd v) : a ∣ v * t := by
  have hh : a ∣ a.gcd u * t := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (Nat.dvd_mul_right a t) h
  rw [hg] at hh
  exact hh.trans (mul_dvd_mul_right (Nat.gcd_dvd_right a v) t)

theorem mixed {a b w x y z : ℕ} (hx : w * x^2 ≡ b [MOD a])
    (hy : w * y^2 ≡ b [MOD a]) (hxy : x ≤ y)
    (hg : a.gcd (y-x) = a.gcd (z-x)) :
    (z-x) * (w * (y+x)) ≡ 0 [MOD a] := by
  have h : a ∣ w * y^2 - w * x^2 :=
    (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left w (Nat.pow_le_pow_left hxy 2))).mp
      (hx.trans hy.symm)
  rw [← Nat.mul_sub, Nat.sq_sub_sq, ← mul_assoc, mul_comm (w * (y+x))] at h
  exact Nat.modEq_zero_iff_dvd.mpr (common_divisor_transfer h hg)

/-- Within a gcd class, the doubled roots are congruent modulo a/gcd(a,b).
Neither b nor w needs to be positive or a unit. -/
theorem doubled {a b w x y z : ℕ} (ha : 0 < a) (hx : w * x^2 ≡ b [MOD a])
    (hy : w * y^2 ≡ b [MOD a]) (hz : w * z^2 ≡ b [MOD a])
    (hxy : x ≤ y) (hxz : x ≤ z) (hg : a.gcd (y-x) = a.gcd (z-x)) :
    2*y ≡ 2*z [MOD a / a.gcd b] := by
  have h := (mixed hx hy hxy hg).trans (mixed hx hz hxz hg.symm).symm
  have h' : w * x^2 * (2*y) ≡ w * x^2 * (2*z) [MOD a] := by
    apply (h.mul_left x).add_left_cancel
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hxy
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hxz
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    apply congrArg (fun n : ℕ ↦ n % a)
    ring
  exact Nat.ModEq.cancel_left_div_gcd ha
    (((hx.symm.mul_right (2*y)).trans h').trans (hx.mul_right (2*z)))

theorem eq_of_floor {m r s : ℕ} (hm : r ≡ s [MOD m]) (he : r / m = s / m) :
    r = s := by
  calc
    r = m * (r/m) + r%m := (Nat.div_add_mod r m).symm
    _ = m * (s/m) + s%m := by rw [he, show r%m = s%m from hm]
    _ = s := Nat.div_add_mod s m

/-- General interval estimate for roots of w y² ≡ b (mod a). All zero
coefficients except a=0 are allowed, and primality is not required. -/
theorem square_interval {a b w L U : ℕ} (S : Finset ℕ)
    (ha : 0 < a) (hs : ∀ y ∈ S, L ≤ y ∧ y ≤ U)
    (hr : ∀ y ∈ S, w * y^2 ≡ b [MOD a]) :
    S.card ≤ a.divisors.card * (2 * (U-L) / (a / a.gcd b) + 1) := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp
  let x := S.min' hn
  have hx : x ∈ S := S.min'_mem hn
  let F (y : ℕ) := (a.gcd (y-x), 2 * (y-L) / (a / a.gcd b))
  rw [← Nat.card_Iic, ← Finset.card_product]
  refine card_le_card_of_injOn F ?_ ?_
  · intro y hy
    apply mem_product.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left .., ha.ne'⟩,
      mem_Iic.mpr (Nat.div_le_div_right
        (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hs y hy).2 L)))⟩
  intro y hy z hz he
  have h := doubled ha (hr x hx) (hr y hy) (hr z hz) (S.min'_le y hy)
    (S.min'_le z hz) (congrArg Prod.fst he)
  have hm : 2*(y-L) ≡ 2*(z-L) [MOD a / a.gcd b] := by
    rw [Nat.mul_sub, Nat.mul_sub]
    exact Nat.ModEq.sub (Nat.mul_le_mul_left 2 (hs y hy).1)
      (Nat.mul_le_mul_left 2 (hs z hz).1) h (Nat.ModEq.refl _)
  have heq := eq_of_floor hm (congrArg Prod.snd he)
  have hyL := (hs y hy).1
  have hzL := (hs z hz).1
  omega

/-- If the modulus vanishes we are solving equality. The all-zero case is the
only one in which the equality puts no restriction on the roots. -/
theorem square_zero {b w : ℕ} (S : Finset ℕ) (h : w ≠ 0 ∨ b ≠ 0)
    (hr : ∀ y ∈ S, w * y^2 ≡ b [MOD 0]) : S.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have h₁ := Nat.modEq_zero_iff.mp (hr x hx)
  have h₂ := Nat.modEq_zero_iff.mp (hr y hy)
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hp
    · simp at h₁ h
      exact (h h₁.symm).elim
    · exact hp
  have he := Nat.eq_of_mul_eq_mul_left hw (h₁.trans h₂.symm)
  rcases lt_trichotomy x y with hxy | heq | hyx
  · exact ((Nat.pow_lt_pow_left hxy (by decide : 2 ≠ 0)).ne he).elim
  · exact heq
  · exact ((Nat.pow_lt_pow_left hyx (by decide : 2 ≠ 0)).ne he.symm).elim

theorem large_fixed_floor {a b L U W : ℕ} (Q D : Finset ℕ) (ha : 0 < a) (hL : 0 < L)
    (hd : ∀ d ∈ D, L ≤ d ∧ d ≤ U)
    (hq : ∀ q ∈ Q, 0 < q*a + b ∧ (q*a + b) / L^2 ≤ W) :
    #((Q ×ˢ D).filter fun z ↦ z.2^2 ∣ z.1*a + b) ≤
      W * (a.divisors.card * (2 * (U-L) / (a / a.gcd b) + 1)) := by
  let S := (Q ×ˢ D).filter fun z ↦ z.2^2 ∣ z.1*a + b
  let R := (Icc 1 W ×ˢ D).filter fun z ↦ z.1 * z.2^2 ≡ b [MOD a]
  let F (p : ℕ × ℕ) := ((p.1*a + b) / p.2^2, p.2)
  have he (p : ℕ × ℕ) (hp : p ∈ S) : (F p).1 * p.2^2 = p.1*a + b :=
    Nat.div_mul_cancel (mem_filter.mp hp).2
  have hinj : S.card ≤ R.card := by
    refine card_le_card_of_injOn F ?_ ?_
    · intro p hp
      obtain ⟨hm, hv⟩ := mem_filter.mp hp
      obtain ⟨hQ, hD⟩ := mem_product.mp hm
      obtain ⟨hp₁, hp₂⟩ := hq _ hQ
      have hpos := pow_pos (lt_of_lt_of_le hL (hd _ hD).1) 2
      have hlow : 0 < (F p).1 := Nat.div_pos (Nat.le_of_dvd hp₁ hv) hpos
      have hhigh : (F p).1 ≤ W := by
        exact (Nat.div_le_div_left (Nat.pow_le_pow_left (hd _ hD).1 2) (pow_pos hL 2)).trans hp₂
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hlow, hhigh⟩, hD⟩, ?_⟩
      change (F p).1 * p.2^2 ≡ b [MOD a]
      rw [he p hp, Nat.add_comm]
      exact Nat.add_mul_mod_self_right b p.1 a
    intro p hp t ht h
    have h₂ : (F p).2 = (F t).2 := congrArg Prod.snd h
    change p.2 = t.2 at h₂
    have h₁ : p.1 * a + b = t.1 * a + b := by
      rw [← he p hp, ← he t ht, h, h₂]
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right ha (Nat.add_right_cancel h₁)) h₂
  refine hinj.trans ?_
  unfold R
  rw [card_filter, sum_product]
  calc
    _ ≤ ∑ _w ∈ Icc 1 W, a.divisors.card * (2 * (U-L) / (a / a.gcd b) + 1) := by
      apply sum_le_sum
      intro w _
      change (∑ d ∈ D, if w * d^2 ≡ b [MOD a] then 1 else 0) ≤ _
      rw [← card_filter]
      exact square_interval _ ha (fun d h ↦ hd d (mem_filter.mp h).1)
        (fun d h ↦ (mem_filter.mp h).2)
    _ = _ := by simp [sum_const, Nat.card_Icc]

/-- Loss from replacing a reduced modulus by a uniform lower size for a and
an upper bound for gcd(a,b). -/
theorem reduce_price {a b G A : ℕ} (hA : 0 < A) (ha : A ≤ a)
    (hg : a.gcd b ≤ G) (u : ℕ) :
    u / (a / a.gcd b) ≤ u * G / A := by
  apply (Nat.le_div_iff_mul_le hA).mpr
  calc
    _ ≤ u / (a / a.gcd b) * a := Nat.mul_le_mul_left _ ha
    _ = u / (a / a.gcd b) * (a / a.gcd b) * a.gcd b := by
      rw [Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left a b)]
    _ ≤ _ := Nat.mul_le_mul (Nat.div_mul_le_self _ _) hg

def large_box (C Q D : Finset ℕ) (a b : ℕ → ℕ) : ℕ :=
  #((C ×ˢ Q ×ˢ D).filter fun z ↦ (z.2.2)^2 ∣ z.2.1 * a z.1 + b z.1)

/-- A large square divisor estimate with the original, unstripped coefficients,
allowing arbitrary moduli and all gcd overlaps. -/
theorem large_bound_floor {C Q D : Finset ℕ} {a b : ℕ → ℕ} {A G T L U W : ℕ}
    (hA : 0 < A) (hL : 0 < L) (hd : ∀ d ∈ D, L ≤ d ∧ d ≤ U)
    (hc : ∀ x ∈ C, A ≤ a x ∧ (a x).gcd (b x) ≤ G ∧ (a x).divisors.card ≤ T)
    (hq : ∀ x ∈ C, ∀ q ∈ Q, 0 < q*a x + b x ∧ (q*a x + b x) / L^2 ≤ W) :
    large_box C Q D a b ≤ C.card * (W * (T * (2 * (U-L) * G / A + 1))) := by
  rw [large_box, card_filter, sum_product]
  calc
    _ ≤ ∑ _x ∈ C, W * (T * (2 * (U-L) * G / A + 1)) := by
      apply sum_le_sum
      intro x hx
      change (∑ z ∈ Q ×ˢ D, if z.2^2 ∣ z.1 * a x + b x then 1 else 0) ≤ _
      rw [← card_filter]
      obtain ⟨ha, hg, ht⟩ := hc x hx
      refine (large_fixed_floor Q D (lt_of_lt_of_le hA ha) hL hd (hq x hx)).trans ?_
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ht
        (Nat.add_le_add_right (reduce_price hA ha hg _) _))
    _ = _ := by simp

end PowerfreeRoot

open Finset

namespace PowerfreeShell

/-- The proper-divisor sum used in the original powerfree question. -/
def s (n : ℕ) : ℕ := ∑ d ∈ Nat.properDivisors n, d

def total (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, d

theorem total_eq (n : ℕ) : total n = s n + n :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self

theorem total_prime {q : ℕ} (hq : q.Prime) : total q = q + 1 := by
  rw [total_eq, s, Nat.sum_properDivisors_eq_one_iff_prime.mpr hq, Nat.add_comm]

theorem total_mul {x y : ℕ} (hc : x.Coprime y) : total (x*y) = total x * total y :=
  hc.sum_divisors_mul

theorem prime_step {q c : ℕ} (hp : q.Prime) (hc : q.Coprime c) :
    s (q*c) = q*s c + total c := by
  have h := total_mul hc
  rw [total_eq (q*c), total_prime hp] at h
  apply Nat.add_right_cancel (m := q*c)
  rw [h, total_eq]
  ring

theorem gcd_grow {x y G : ℕ} (hpos : 0 < x*y) (hc : x.Coprime y)
    (hg : (x*y).gcd (total (x*y)) ≤ G) : x.gcd (total x) ≤ G := by
  apply le_trans _ hg
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos)
  rw [total_mul hc]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _))
    ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))

theorem gcd_rewrite (x : ℕ) : (s x).gcd (total x) = x.gcd (total x) := by
  rw [total_eq, Nat.gcd_self_add_right, Nat.gcd_add_self_right, Nat.gcd_comm]

theorem total_le (x : ℕ) : total x ≤ x.divisors.card * x := by
  refine le_trans (b := ∑ _d ∈ x.divisors, x) ?_ ?_
  · apply sum_le_sum
    intro d hd
    obtain ⟨h, hn⟩ := Nat.mem_divisors.mp hd
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h
  · simp

theorem support_price {c r : ℕ} (hc : 0 < c) (hr : 1 < r) (hd : r ∣ c) :
    c ≤ r * s c := by
  have hx : c/r ∈ c.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hd, Nat.div_lt_self hc hr⟩
  have hp : c/r ≤ s c := single_le_sum (f := fun d ↦ d) (fun _ _ ↦ Nat.zero_le _) hx
  exact (Nat.mul_div_cancel' hd).symm.le.trans (Nat.mul_le_mul_left r hp)

theorem avoid_prime {n d G : ℕ} (hn : 0 < n) (hd : d.Prime) (h : d^2 ∣ s n)
    (hg : n.gcd (total n) ≤ G) (hgd : G < d) : n.Coprime d := by
  apply Nat.Coprime.symm
  apply hd.coprime_iff_not_dvd.mpr
  intro hdn
  have hds : d ∣ s n := (show d ∣ d^2 by rw [sq]; exact dvd_mul_right _ _).trans h
  have hc : d ∣ n.gcd (total n) :=
    Nat.dvd_gcd hdn (by rw [total_eq]; exact Nat.dvd_add hds hdn)
  exact hgd.not_ge ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn) hc).trans hg)

theorem residue {x y r d : ℕ} (hr : r.Prime) (hxy : x.Coprime y) (hr' : (x*y).Coprime r)
    (hd : d^2 ∣ s (x*y*r)) :
    total x * total y * (r+1) ≡ x*y*r [MOD d^2] := by
  rw [← total_mul hxy, ← total_prime hr, ← total_mul hr', total_eq]
  simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right (x*y*r)

structure Budget where
  N : ℕ
  G : ℕ
  T : ℕ
  Z : ℕ
  F : ℕ
  j : ℕ
  hN : 1 < N
  hG : 0 < G
  hT : 0 < T
  hZ : 0 < Z
  hj : 0 < j
  divisorCost : (j^j)^(2^j) * (N^2)^2 ≤ T^j

/-- Shell endpoints are the integer lower half and the exclusive upper limit. -/
def Regular (p : Budget) (n : ℕ) : Prop :=
  n ∈ Ico (p.N / 2) p.N ∧ n.gcd (total n) ≤ p.G

theorem regular_pos {p : Budget} {n : ℕ} (hn : Regular p n) : 0 < n := by
  have hN := p.hN
  have hl := (mem_Ico.mp hn.1).1
  omega

/-- One simple-prime slot withheld after a unitary three-way split. -/
structure Small (p : Budget) where
  M : ℕ
  H : ℕ
  U : ℕ
  V : ℕ
  k : ℕ
  hM : p.G < M
  hH : 1 < H
  hU : M ≤ U
  hV : M ≤ V
  hk : 0 < k
  size : U*V*H ≤ p.N
  lo : p.Z*M ≤ H^k
  hi : p.Z*H^k ≤ M*H
  cost : p.F^(2*k) * ((p.T+p.G)^(2*k-1) * k.factorial * (1+k*4^k)) ≤ p.Z

/-- The alternative reconstruction at the largest simple prime. -/
structure Large (p : Budget) where
  M : ℕ
  Q : ℕ
  hM : 0 < M
  hQ : 0 < Q
  split : p.N*p.Z ≤ Q*M^2
  cost : p.F*(27*p.T^2) ≤ p.Z

def Small.covers {p : Budget} (l : Small p) (n : ℕ) : Prop :=
  ∃ d r x y : ℕ, n = x*y*r ∧ d.Prime ∧ d^2 ∣ s n ∧
    d ∈ Ico l.M (2*l.M) ∧ r.Prime ∧ l.H < r ∧ r < 2*l.H ∧
    x ∈ Ico l.U (2*l.U) ∧ y ∈ Ico l.V (2*l.V) ∧
    x.Coprime y ∧ (x*y).Coprime r

def Large.covers {p : Budget} (l : Large p) (n : ℕ) : Prop :=
  ∃ d q c r : ℕ, n = q*c ∧ d^2 ∣ s n ∧ d ∈ Ico l.M (2*l.M) ∧
    q ∈ Ico l.Q (2*l.Q) ∧ q.Prime ∧ q.Coprime c ∧ 1 < r ∧ r ∣ c ∧
    p.G*p.Z*r ≤ l.M

variable {p : Budget}

theorem price_small {W : ℕ} (l : Small p)
    (h : p.Z * W ^ (2*l.k) ≤ (l.U*l.V*l.H)^(2*l.k) *
      (p.T+p.G)^(2*l.k-1) * l.k.factorial * (1+l.k*4^l.k)) :
    p.F * W ≤ p.N := by
  let B := (p.T+p.G)^(2*l.k-1) * l.k.factorial * (1+l.k*4^l.k)
  have h' : p.Z * W ^ (2*l.k) ≤ p.N^(2*l.k) * B := by
    refine h.trans ?_
    calc
      _ = (l.U*l.V*l.H)^(2*l.k) * B := by unfold B; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l.size _)
  have he : (p.F * W)^(2*l.k) ≤ p.N^(2*l.k) := by
    apply Nat.le_of_mul_le_mul_left _ p.hZ
    calc
      _ = p.F^(2*l.k) * (p.Z * W^(2*l.k)) := by rw [mul_pow]; ring
      _ ≤ p.F^(2*l.k) * (p.N^(2*l.k) * B) := Nat.mul_le_mul_left _ h'
      _ = (p.F^(2*l.k) * B) * p.N^(2*l.k) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ l.cost
  by_contra! hlt
  exact (Nat.pow_lt_pow_left hlt (Nat.mul_ne_zero (by decide) l.hk.ne')).not_ge he

theorem price_large_aux {X G T Z Q M A P W J : ℕ}
    (hq : 0 < Q) (hm : 0 < M) (ha : 0 < A)
    (h₁ : X*Z ≤ Q*M^2) (h₂ : X*G*Z ≤ 4*Q*M*A)
    (hp : P*Q ≤ X) (hw : W*M^2 ≤ 3*T*X) (hj : J*A ≤ 2*M*G) :
    Z * (P * (W * (T * (J+1)))) ≤ 27*T^2*X := by
  have e₁ : Z*P*W*T ≤ 3*T^2*X := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Q*M^2 by positivity)
    calc
      _ = Z * (P*Q) * (W*M^2) * T := by ring
      _ ≤ Z * X * (3*T*X) * T := by gcongr
      _ = 3*T^2*X * (X*Z) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₁
  have e₂ : Z*P*W*T*J ≤ 24*T^2*X := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Q*M^2*A by positivity)
    calc
      _ = Z * (P*Q) * (W*M^2) * T * (J*A) := by ring
      _ ≤ Z * X * (3*T*X) * T * (2*M*G) := by gcongr
      _ = 6*T^2*X*M * (X*G*Z) := by ring
      _ ≤ 6*T^2*X*M * (4*Q*M*A) := Nat.mul_le_mul_left _ h₂
      _ = _ := by ring
  calc
    _ = Z*P*W*T*J + Z*P*W*T := by ring
    _ ≤ 24*T^2*X + 3*T^2*X := Nat.add_le_add e₂ e₁
    _ = _ := by ring

def Large.lower (l : Large p) : ℕ := p.N * p.G * p.Z / (4*l.Q*l.M) + 1

theorem price_large (l : Large p) {W : ℕ}
    (hw : W ≤ p.N/l.Q * (3*p.T*p.N / l.M^2 * (p.T *
      (2*(2*l.M-l.M)*p.G / l.lower + 1)))) : p.F*W ≤ p.N := by
  have hlo : p.N * p.G * p.Z ≤ 4*l.Q*l.M*l.lower :=
    (Nat.lt_mul_div_succ _ (Nat.mul_pos (Nat.mul_pos (by decide) l.hQ) l.hM)).le
  have h : p.Z*W ≤ 27*p.T^2*p.N := by
    refine (Nat.mul_le_mul_left p.Z hw).trans ?_
    rw [show 2*l.M - l.M = l.M by omega]
    exact price_large_aux l.hQ l.hM (Nat.succ_pos _) l.split hlo
      (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  apply Nat.le_of_mul_le_mul_left _ p.hZ
  calc
    _ = p.F * (p.Z * W) := by ring
    _ ≤ p.F * (27*p.T^2*p.N) := Nat.mul_le_mul_left _ h
    _ = p.F*(27*p.T^2)*p.N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ l.cost

def dyadic (m : ℕ) := Ico m (2*m)

theorem dyadic_card (m : ℕ) : (dyadic m).card = m := by
  rw [dyadic, Nat.card_Ico]
  omega

def factorBand (p : Budget) (m : ℕ) : Finset ℕ :=
  (dyadic m).filter fun x ↦ 0 < x ∧ x ≤ p.N ∧ x.gcd (total x) ≤ p.G

def markerBand (H : ℕ) : Finset ℕ :=
  (dyadic H).filter fun r ↦ r.Prime ∧ H < r

def cofactorBand (p : Budget) (l : Large p) : Finset ℕ :=
  (Icc 1 (p.N/l.Q)).filter fun x ↦ l.lower ≤ s x ∧ x.gcd (total x) ≤ p.G

theorem factor_mem {m n x y : ℕ} (hn : Regular p n) (he : n = x*y)
    (hxy : x.Coprime y) (hx : x ∈ dyadic m) : x ∈ factorBand p m := by
  subst n
  have hp := regular_pos hn
  have hd : x ∣ x*y := dvd_mul_right _ _
  exact mem_filter.mpr ⟨hx, Nat.pos_of_dvd_of_pos hd hp,
    (Nat.le_of_dvd hp hd).trans (mem_Ico.mp hn.1).2.le, gcd_grow hp hxy hn.2⟩

theorem cofactor_mem {l : Large p} {n q c r : ℕ} (hn : Regular p n) (he : n = q*c)
    (hq : q ∈ dyadic l.Q) (hc : q.Coprime c) (hr : 1 < r) (hrc : r ∣ c)
    (hm : p.G*p.Z*r ≤ l.M) : c ∈ cofactorBand p l := by
  have hn₁ := regular_pos hn
  have hcp := Nat.pos_of_dvd_of_pos (show c ∣ n by rw [he]; exact dvd_mul_left _ _) hn₁
  have hg : c.gcd (total c) ≤ p.G := by
    have he' : n = c*q := he.trans (Nat.mul_comm q c)
    rw [he'] at hn
    exact gcd_grow (regular_pos hn) hc.symm hn.2
  obtain ⟨hq₁, hq₂⟩ := mem_Ico.mp hq
  obtain ⟨hl, hu⟩ := mem_Ico.mp hn.1
  have h₁ : c ≤ p.N / l.Q := by
    rw [Nat.le_div_iff_mul_le l.hQ, Nat.mul_comm c]
    exact (Nat.mul_le_mul_right _ hq₁).trans (he ▸ hu.le)
  have h₂ : p.N < 4*l.Q*c := by
    have h₃ : q*c + c ≤ 2*l.Q*c := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right c (show q+1 ≤ 2*l.Q from hq₂)
    rw [show 4*l.Q*c = 2*(2*l.Q*c) by ring]
    omega
  have h₄ : l.lower ≤ s c := by
    unfold Large.lower
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.mul_pos (by decide) l.hQ) l.hM)).mpr
    calc
      _ < 4*l.Q*c * p.G * p.Z := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right h₂ p.hG) p.hZ
      _ ≤ 4*l.Q*(r*s c) * p.G * p.Z := by gcongr; exact support_price hcp hr hrc
      _ = s c * (4*l.Q*(p.G*p.Z*r)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hcp, h₁⟩, h₄, hg⟩

def Small.raw (l : Small p) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (dyadic l.M ×ˢ markerBand l.H ×ˢ factorBand p l.U ×ˢ factorBand p l.V).filter
    fun t ↦ PowerfreeEnergy.hit t.1 total (fun r ↦ r+1) t.2.1 t.2.2.1 t.2.2.2

def Large.raw (l : Large p) : Finset (ℕ × ℕ × ℕ) :=
  (cofactorBand p l ×ˢ dyadic l.Q ×ˢ dyadic l.M).filter
    fun t ↦ t.2.2 ^ 2 ∣ t.2.1 * s t.1 + total t.1

def Small.products (l : Small p) : Finset ℕ :=
  l.raw.image (fun t ↦ t.2.2.1 * t.2.2.2 * t.2.1)

def Large.products (l : Large p) : Finset ℕ :=
  l.raw.image (fun t ↦ t.2.1 * t.1)

theorem Small.mem_products {l : Small p} {n : ℕ} (hn : Regular p n) (hc : l.covers n) :
    n ∈ l.products := by
  obtain ⟨d, r, x, y, he, hd, hs, hD, hr, hr₁, hr₂, hx, hy, hxy, hr'⟩ := hc
  have hxy' := Nat.coprime_mul_iff_left.mp hr'
  have hx' : x ∈ factorBand p l.U :=
    factor_mem hn (he.trans (Nat.mul_assoc _ _ _)) (hxy.mul_right hxy'.1) hx
  have hy' : y ∈ factorBand p l.V :=
    factor_mem hn (he.trans (by ring : x*y*r = y*(x*r))) (hxy.symm.mul_right hxy'.2) hy
  have hrM : r ∈ markerBand l.H :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨hr₁.le, hr₂⟩, hr, hr₁⟩
  have hc := avoid_prime (regular_pos hn) hd hs hn.2 (l.hM.trans_le (mem_Ico.mp hD).1)
  apply mem_image.mpr
  refine ⟨(d,r,x,y), mem_filter.mpr ⟨?_, ?_⟩, he.symm⟩
  · exact mem_product.mpr ⟨hD, mem_product.mpr ⟨hrM, mem_product.mpr ⟨hx', hy'⟩⟩⟩
  · rw [he] at hc hs
    exact ⟨hc, residue hr hxy hr' hs⟩

theorem Large.mem_products {l : Large p} {n : ℕ} (hn : Regular p n) (hc : l.covers n) :
    n ∈ l.products := by
  obtain ⟨d, q, c, r, he, hs, hD, hQ, hq, hc, hr, hrc, hm⟩ := hc
  have hv := cofactor_mem (l := l) hn he hQ hc hr hrc hm
  rw [he, prime_step hq hc] at hs
  exact mem_image.mpr ⟨(c,q,d), mem_filter.mpr
    ⟨mem_product.mpr ⟨hv, mem_product.mpr ⟨hQ, hD⟩⟩, hs⟩, he.symm⟩

theorem tau_small {n : ℕ} (p : Budget) (hn : n ≤ p.N^2) : n.divisors.card ≤ p.T := by
  have h₂ : n ≤ (p.N^2)^2 := hn.trans (Nat.le_self_pow (by decide) _)
  have hs := (PowerfreeEnergy.divisor_power n p.j p.hj).trans
    ((Nat.mul_le_mul_left _ h₂).trans p.divisorCost)
  by_contra! h
  exact (Nat.pow_lt_pow_left h p.hj.ne').not_ge hs

theorem Small.bound (l : Small p) : p.F * l.products.card ≤ p.N := by
  refine (Nat.mul_le_mul_left _ (card_image_le (s := l.raw)
    (f := fun t ↦ t.2.2.1 * t.2.2.2 * t.2.1))).trans ?_
  apply price_small l
  have hfact {m : ℕ} {x : ℕ} (hx : x ∈ factorBand p m) :
      0 < x ∧ x.gcd (total x) ≤ p.G ∧ x ≤ p.N^2 ∧ total x ≤ p.N^2 := by
    obtain ⟨_, hxp, hxN, hg⟩ := mem_filter.mp hx
    refine ⟨hxp, hg, hxN.trans (Nat.le_self_pow (by decide) _), ?_⟩
    rw [sq]
    exact (total_le x).trans (Nat.mul_le_mul ((Nat.card_divisors_le_self x).trans hxN) hxN)
  exact PowerfreeEnergy.dyadic_gain (D := dyadic l.M) (R := markerBand l.H)
    (A := factorBand p l.U) (B := factorBand p l.V) (f := total)
    (p.hG.trans l.hM) l.hH l.hk p.hj (fun _ h ↦ (mem_Ico.mp h).1)
    (fun _ h ↦ ⟨(mem_filter.mp h).2.1, (mem_filter.mp h).2.2,
      (mem_Ico.mp (mem_filter.mp h).1).2⟩)
    (fun _ h ↦ (mem_union.mp h).elim (fun ha ↦ hfact ha) (fun hb ↦ hfact hb))
    (dyadic_card _).le ((card_filter_le _ _).trans (dyadic_card _).le)
    ((card_filter_le _ _).trans (dyadic_card _).le)
    ((card_filter_le _ _).trans (dyadic_card _).le)
    l.hU l.hV p.divisorCost l.lo l.hi

theorem Large.bound (l : Large p) : p.F * l.products.card ≤ p.N := by
  refine (Nat.mul_le_mul_left _ (card_image_le (s := l.raw)
    (f := fun t ↦ t.2.1 * t.1))).trans ?_
  apply price_large l
  have hcN {x : ℕ} (hx : x ∈ cofactorBand p l) : x ≤ p.N :=
    (mem_Icc.mp (mem_filter.mp hx).1).2.trans (Nat.div_le_self _ _)
  have hc : (cofactorBand p l).card ≤ p.N/l.Q := by
    apply (card_filter_le _ _).trans
    simp [Nat.card_Icc]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
  apply PowerfreeRoot.large_bound_floor (a := s) (b := total) (Q := dyadic l.Q)
    (D := dyadic l.M) (Nat.succ_pos _) l.hM
  · intro d hd
    exact ⟨(mem_Ico.mp hd).1, (mem_Ico.mp hd).2.le⟩
  · intro x hx
    obtain ⟨_, hl, hg⟩ := mem_filter.mp hx
    have htx : total x ≤ p.N^2 := by
      rw [sq]
      exact (total_le x).trans (Nat.mul_le_mul ((Nat.card_divisors_le_self x).trans
        (hcN hx)) (hcN hx))
    rw [total_eq] at htx
    exact ⟨hl, (gcd_rewrite x).le.trans hg, tau_small p ((Nat.le_add_right _ _).trans htx)⟩
  intro x hx q hq
  have hpos : 0 < x := (mem_Icc.mp (mem_filter.mp hx).1).1
  have hxb := (mem_Icc.mp (mem_filter.mp hx).1).2
  have hmul : x*l.Q ≤ p.N := (Nat.le_div_iff_mul_le l.hQ).mp hxb
  have htot : total x ≤ p.T*x := (total_le x).trans
    (Nat.mul_le_mul_right x (tau_small p ((hcN hx).trans (Nat.le_self_pow (by decide) _))))
  have hs : s x ≤ total x := by rw [total_eq]; exact Nat.le_add_right _ _
  have hq' : q ≤ 2*l.Q := (mem_Ico.mp hq).2.le
  constructor
  · have htp : 0 < total x := by rw [total_eq]; omega
    omega
  · apply Nat.div_le_div_right
    calc
      _ ≤ 2*l.Q*(p.T*x) + p.T*x := Nat.add_le_add (Nat.mul_le_mul hq' (hs.trans htot)) htot
      _ = 2*p.T*(x*l.Q) + p.T*x := by ring
      _ ≤ 2*p.T*p.N + p.T*p.N := Nat.add_le_add (Nat.mul_le_mul_left _ hmul)
        (Nat.mul_le_mul_left _ (hcN hx))
      _ = _ := by ring

def Small.code (l : Small p) := (l.M,l.H,l.U,l.V)
def Large.code (l : Large p) := (l.M,l.Q)

theorem Small.same_products {l u : Small p} (h : l.code = u.code) :
    l.products = u.products := by
  simp only [Small.code, Prod.mk.injEq] at h
  unfold Small.products Small.raw
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem Large.same_products {l u : Large p} (h : l.code = u.code) :
    l.products = u.products := by
  simp only [Large.code, Prod.mk.injEq] at h
  unfold Large.products Large.raw cofactorBand Large.lower
  rw [h.1, h.2]

/-- A descriptor can have many proofs and auxiliary parameters. Only its
visible scale code may be charged in the cardinality estimate. -/
theorem coded_union {I L : Type*} (C : Finset I) (S : Finset ℕ)
    (code : L → I) (items : L → Finset ℕ)
    (same : ∀ {l u : L}, code l = code u → items l = items u)
    (price : ∀ l : L, p.F * (items l).card ≤ p.N) :
    ∃ V : Finset ℕ, p.F * V.card ≤ C.card * p.N ∧
      ∀ n ∈ S, ∀ l : L, code l ∈ C → n ∈ items l → n ∈ V := by
  classical
  let cells (i : I) := S.filter (fun n ↦ ∃ l, code l = i ∧ n ∈ items l)
  refine ⟨C.biUnion cells, ?_, ?_⟩
  · calc
      _ ≤ p.F * ∑ i ∈ C, (cells i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _i ∈ C, p.N := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro i _
        by_cases he : ∃ l, code l = i
        · obtain ⟨l, hl⟩ := he
          refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (price l)
          intro n hn
          obtain ⟨u, hu, hnu⟩ := (mem_filter.mp hn).2
          rw [same (hl.trans hu.symm)]
          exact hnu
        · have hem : cells i = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro n hn
            obtain ⟨l, hl, -⟩ := (mem_filter.mp hn).2
            exact he ⟨l, hl⟩
          simp [hem]
      _ = _ := by simp
  intro n hn l hc hl
  exact mem_biUnion.mpr ⟨code l, hc, mem_filter.mpr ⟨hn, l, rfl, hl⟩⟩

/-- The two-regime finite shell estimate. No costs are paid for the hidden prime
witnesses, the number of possible factorizations, or the convolution length. -/
theorem shell_bound (p : Budget) (B S : Finset ℕ)
    (h : ∀ n ∈ S, Regular p n ∧
      ((∃ l : Small p, l.M ∈ B ∧ l.H ∈ B ∧ l.U ∈ B ∧ l.V ∈ B ∧ l.covers n) ∨
       (∃ l : Large p, l.M ∈ B ∧ l.Q ∈ B ∧ l.covers n))) :
    p.F * S.card ≤ (B.card^4 + B.card^2) * p.N := by
  obtain ⟨V, hV, v⟩ := coded_union (p := p) (B ×ˢ B ×ˢ B ×ˢ B) S
    Small.code Small.products Small.same_products Small.bound
  obtain ⟨W, hW, w⟩ := coded_union (p := p) (B ×ˢ B) S
    Large.code Large.products Large.same_products Large.bound
  have hcov : S ⊆ V ∪ W := by
    intro n hn
    obtain ⟨hr, hr'⟩ := h n hn
    apply mem_union.mpr
    rcases hr' with ⟨l, hM, hH, hU, hV', hcn⟩ | ⟨l, hM, hQ, hcn⟩
    · exact Or.inl (v n hn l (mem_product.mpr
        ⟨hM, mem_product.mpr ⟨hH, mem_product.mpr ⟨hU,hV'⟩⟩⟩) (Small.mem_products hr hcn))
    · exact Or.inr (w n hn l (mem_product.mpr ⟨hM, hQ⟩) (Large.mem_products hr hcn))
  calc
    _ ≤ p.F * (V.card + W.card) := Nat.mul_le_mul_left _
      ((card_le_card hcov).trans (card_union_le _ _))
    _ ≤ (B ×ˢ B ×ˢ B ×ˢ B).card * p.N + (B ×ˢ B).card * p.N := by
      rw [Nat.mul_add]
      exact Nat.add_le_add hV hW
    _ = _ := by simp only [card_product]; ring

end PowerfreeShell

open Finset
namespace PowerfreeShell

def base (x : ℕ) := 2 ^ Nat.log 2 x
def headers (X : ℕ) := (range (Nat.log 2 X + 1)).image (fun j ↦ 2^j : ℕ → ℕ)

theorem base_positive (x : ℕ) : 0 < base x := by unfold base; positivity

theorem base_le {x : ℕ} (h : 0 < x) : base x ≤ x :=
  Nat.pow_log_le_self 2 h.ne'

theorem base_upper (x : ℕ) : x < 2 * base x := by
  simpa only [base, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) x

theorem base_mono {x y : ℕ} (h : x ≤ y) : base x ≤ base y :=
  Nat.pow_le_pow_right (by decide) (Nat.log_mono_right h)

theorem base_idem (x : ℕ) : base (base x) = base x := by
  unfold base
  rw [Nat.log_pow (by decide : 1 < 2)]

theorem header {x X : ℕ} (h : x ≤ X) : base x ∈ headers X :=
  mem_image.mpr ⟨Nat.log 2 x, mem_range.mpr (Nat.succ_le_succ (Nat.log_mono_right h)), rfl⟩

theorem header_card (X : ℕ) : (headers X).card ≤ Nat.log 2 X + 1 :=
  card_image_le.trans (card_range _).le

theorem base_prime {r : ℕ} (hr : r.Prime) (hr₂ : 2 < r) : 1 < base r ∧ base r < r := by
  constructor
  · have := base_upper r
    omega
  apply lt_of_le_of_ne (base_le hr.pos)
  intro he
  have hd : r ∣ 2 ^ Nat.log 2 r := he.symm.dvd
  exact hr₂.ne' ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd))

def Aperture (Z M K H : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ K ∧ Z * M ≤ H^k ∧ Z * H^k ≤ M * H

theorem aperture_obstruction {Z M K H : ℕ} (hz : 0 < Z) (hm : Z < M)
    (hcap : Z * M ≤ H^K) (hbad : ¬ Aperture Z M K H) :
    ∃ i : ℕ, 0 < i ∧ i ≤ K ∧ M < Z * H^i ∧ H^i < Z * M := by
  let ex : ∃ k : ℕ, Z*M ≤ H^k := ⟨K, hcap⟩
  let k := Nat.find ex
  have hk : Z*M ≤ H^k := Nat.find_spec ex
  have hkK : k ≤ K := Nat.find_min' ex hcap
  have hk₀ : 0 < k := by
    by_contra! h
    have hkz : k = 0 := by omega
    rw [hkz, pow_zero] at hk
    have hle := Nat.mul_le_mul_right M (show 1 ≤ Z from hz)
    omega
  have hbad' : M*H < Z*H^k :=
    lt_of_not_ge (fun h ↦ hbad ⟨k,hk₀,hkK,hk,h⟩)
  have hpred : H^(k-1) < Z*M :=
    lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  have hlast : M < Z*H^(k-1) := by
    by_contra! h
    apply hbad'.not_ge
    have h' := Nat.mul_le_mul_right H h
    rwa [Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel hk₀] at h'
  refine ⟨k-1, ?_, by omega, hlast, hpred⟩
  by_contra! h
  rw [show k-1 = 0 by omega, pow_zero, mul_one] at hlast
  omega

def Separated (Z K r t : ℕ) : Prop :=
  ∀ i j : ℕ, 0 < i → i ≤ K → 0 < j → j ≤ K →
    Z^2 * 2^K * r^i ≤ t^j ∨ Z^2 * 2^K * t^j ≤ r^i

theorem lower_sep {Z K r t i j : ℕ} (hr : 0 < r) (hj : j ≤ K)
    (h : Z^2 * 2^K * r^i ≤ t^j) : Z^2 * (base r)^i ≤ (base t)^j := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^K by positivity)
  calc
    _ = Z^2 * 2^K * (base r)^i := by ring
    _ ≤ Z^2 * 2^K * r^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (base_le hr) _)
    _ ≤ t^j := h
    _ ≤ (2*base t)^j := Nat.pow_le_pow_left (base_upper t).le _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)

theorem base_cap {Z M K r N : ℕ} (hm : M ≤ N) (hc : 2^K * Z * N ≤ r^K) :
    Z*M ≤ (base r)^K := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^K by positivity)
  calc
    _ ≤ 2^K * Z * N := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hm
    _ ≤ r^K := hc
    _ ≤ (2*base r)^K := Nat.pow_le_pow_left (base_upper r).le _
    _ = _ := mul_pow ..

theorem aperture_pair {Z M K r t N : ℕ} (hz : 0 < Z) (hm : Z < M)
    (hmN : M ≤ N) (hr : 0 < r) (ht : 0 < t)
    (hcr : 2^K * Z * N ≤ r^K) (hct : 2^K * Z * N ≤ t^K)
    (hsep : Separated Z K r t) :
    Aperture Z M K (base r) ∨ Aperture Z M K (base t) := by
  by_contra! h
  obtain ⟨i, hi, hiK, hi₁, hi₂⟩ :=
    aperture_obstruction hz hm (base_cap hmN hcr) h.1
  obtain ⟨j, hj, hjK, hj₁, hj₂⟩ :=
    aperture_obstruction hz hm (base_cap hmN hct) h.2
  rcases hsep i j hi hiK hj hjK with hrt | htr
  · have hu := Nat.mul_lt_mul_of_pos_left hi₁ hz
    rw [← Nat.mul_assoc, ← sq] at hu
    exact hj₂.not_ge (hu.le.trans (lower_sep hr hjK hrt))
  · have hu := Nat.mul_lt_mul_of_pos_left hj₁ hz
    rw [← Nat.mul_assoc, ← sq] at hu
    exact hi₂.not_ge (hu.le.trans (lower_sep ht hiK htr))

/-- An exact prime label, as opposed to a prime divisor of higher multiplicity. -/
def Simple (n q : ℕ) : Prop := q.Prime ∧ q ∣ n ∧ ¬ q^2 ∣ n

theorem Simple.coprime {n q m : ℕ} (h : Simple n q) (he : n = q*m) : q.Coprime m := by
  apply h.1.coprime_iff_not_dvd.mpr
  intro hd
  apply h.2.2
  rw [he, sq]
  exact Nat.mul_dvd_mul_left _ hd

def Capped (n q E : ℕ) : Prop :=
  ∀ v j : ℕ, v.Prime → 0 < j → v^j ∣ n → v ≠ q → E * v^j ≤ q

theorem balance_add {a b c q E : ℕ} (hc : 0 < c)
    (hab : a.Coprime b) (hcc : (a*b).Coprime c)
    (hcq : E*c ≤ q) (ha : E*a ≤ q*b) (hb : E*b ≤ q*a) :
    ∃ a' b', a'*b' = a*b*c ∧ a'.Coprime b' ∧ E*a' ≤ q*b' ∧ E*b' ≤ q*a' := by
  obtain ⟨hac,hbc⟩ := Nat.coprime_mul_iff_left.mp hcc
  rcases le_total a b with h | h
  · refine ⟨a*c, b, by ring, hab.mul_left hbc.symm, ?_, ?_⟩
    · rw [mul_comm a, ← mul_assoc]
      exact Nat.mul_le_mul hcq h
    · exact hb.trans (Nat.mul_le_mul_left q (Nat.le_mul_of_pos_right a hc))
  · refine ⟨a, b*c, by ring, hab.mul_right hac, ?_, ?_⟩
    · exact ha.trans (Nat.mul_le_mul_left q (Nat.le_mul_of_pos_right b hc))
    · rw [mul_comm b, ← mul_assoc]
      exact Nat.mul_le_mul hcq h

theorem balance {m q E a b : ℕ} (hm : 0 < m) (hab : a.Coprime b)
    (hcm : (a*b).Coprime m) (ha : E*a ≤ q*b) (hb : E*b ≤ q*a)
    (hcap : ∀ v j : ℕ, v.Prime → 0 < j → v^j ∣ m → E * v^j ≤ q) :
    ∃ x y, x*y = a*b*m ∧ x.Coprime y ∧ E*x ≤ q*y ∧ E*y ≤ q*x := by
  induction m using Nat.recOnPrimePow generalizing a b with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | one => exact ⟨a, b, by rw [Nat.mul_one], hab, ha, hb⟩
  | prime_pow_mul m v j hv hvm hj ih =>
    obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_right.mp hcm
    obtain ⟨x,y,he,hxy,hx,hy⟩ := balance_add (pow_pos hv.pos j) hab h₁
      (hcap v j hv hj (dvd_mul_right _ _)) ha hb
    have hr : (x*y).Coprime m := by
      rw [he]
      exact h₂.mul_left ((hv.coprime_iff_not_dvd.mpr hvm).pow_left j)
    obtain ⟨X,Y,hprod,hh,hX,hY⟩ := ih (Nat.pos_of_mul_pos_left hm) hxy hr hx hy
      (fun u i hu hi hd ↦ hcap u i hu hi (hd.trans (dvd_mul_left _ _)))
    refine ⟨X,Y,?_,hh,hX,hY⟩
    rw [hprod, he, Nat.mul_assoc]

theorem split_off {n q b r E : ℕ} (hn : 0 < n) (hq : Simple n q)
    (hb : Simple n b) (hr : Simple n r) (hbq : b < q) (hrb : r < b)
    (he : E ≤ b) (hc : Capped n q E) :
    ∃ x y, n = x*y*r ∧ x.Coprime y ∧ (x*y).Coprime r ∧ E*x ≤ q*y ∧ E*y ≤ q*x := by
  have hqb := (Nat.coprime_primes hq.1 hb.1).mpr hbq.ne'
  have hrq := (Nat.coprime_primes hq.1 hr.1).mpr (hrb.trans hbq).ne'
  have hbr := (Nat.coprime_primes hb.1 hr.1).mpr hrb.ne'
  obtain ⟨m, hm⟩ := (hrq.mul_left hbr).mul_dvd_of_dvd_of_dvd
    (hqb.mul_dvd_of_dvd_of_dvd hq.2.1 hb.2.1) hr.2.1
  have hm₁ : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hn : 0 < q*b*r*m)
  have hqr := hq.coprime (m := b*r*m) (hm.trans (by ring))
  have hbr' := hb.coprime (m := q*r*m) (hm.trans (by ring))
  have hcm := (hqr.of_dvd_right (dvd_mul_left m (b*r))).mul_left
    (hbr'.of_dvd_right (dvd_mul_left m (q*r)))
  have hcap (v j : ℕ) (hv : v.Prime) (hj : 0 < j) (hd : v^j ∣ m) : E*v^j ≤ q := by
    have hmn : m ∣ n := by rw [hm]; exact dvd_mul_left _ _
    apply hc v j hv hj (hd.trans hmn)
    intro heq
    subst v
    exact (hq.1.coprime_iff_not_dvd.mp
      (hqr.of_dvd_right (dvd_mul_left m (b*r)))) ((dvd_pow_self _ hj.ne').trans hd)
  have hh₁ : E*q ≤ q*b := by rw [Nat.mul_comm E]; exact Nat.mul_le_mul_left _ he
  have hh₂ : E*b ≤ q*q := Nat.mul_le_mul (he.trans hbq.le) hbq.le
  obtain ⟨x,y,hprod,hxy,hx,hy⟩ := balance hm₁ hqb hcm hh₁ hh₂ hcap
  have hes : n = x*y*r := hm.trans (by rw [hprod]; ring)
  exact ⟨x, y, hes, hxy, (hr.coprime (hes.trans (Nat.mul_comm _ _))).symm, hx, hy⟩

theorem split_lower {N Z E M n q x y r : ℕ} (hn : 0 < n) (hl : N/2 ≤ n)
    (he : n = x*y*r) (hy : E*y ≤ q*x) (hE : 0 < E) (hbig : 6*Z*r ≤ E)
    (hcase : base q*M^2 ≤ N*Z) : M ≤ x := by
  have hN : N ≤ 3*n := by omega
  have hh : n*E ≤ q*x^2*r := by
    rw [he]
    calc
      _ = E*y*x*r := by ring
      _ ≤ q*x*x*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hy)
      _ = _ := by ring
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (base_positive q) hE)
  calc
    _ = base q*M^2*E := by ring
    _ ≤ 3*n*Z*E := Nat.mul_le_mul_right _ (hcase.trans (Nat.mul_le_mul_right _ hN))
    _ = 3*Z*(n*E) := by ring
    _ ≤ 3*Z*(q*x^2*r) := Nat.mul_le_mul_left _ hh
    _ ≤ 3*Z*((2*base q)*x^2*r) := by gcongr; exact (base_upper q).le
    _ = base q*(6*Z*r)*x^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbig)

def Marker (N G Z K E n d r : ℕ) : Prop :=
  Simple n r ∧ 2 < r ∧ 6*Z*r ≤ E ∧ 2*G*Z*r ≤ d ∧ 2^K * Z * N ≤ r^K

theorem marker_lt {N G Z K E n d r b : ℕ} (hz : 0 < Z)
    (h : Marker N G Z K E n d r) (hb : E ≤ b) : r < b := by
  have h₁ : 6*r ≤ E := (Nat.mul_le_mul_right r (show 6 ≤ 6*Z by omega)).trans h.2.2.1
  have h₂ := h.2.1
  omega

theorem marker_cost {N G Z K E n d r : ℕ} (hG : 0 < G) (hZ : 0 < Z)
    (h : Marker N G Z K E n d r) :
    G*Z*r < base d ∧ G < base d ∧ Z < base d := by
  have ht : G*Z*r < base d := by
    have hp := h.2.2.2.1.trans_lt (base_upper d)
    rw [show 2*G*Z*r = 2*(G*Z*r) by ring] at hp
    omega
  have hr := h.1.1.pos
  exact ⟨ht, ((Nat.le_mul_of_pos_right G hZ).trans
    (Nat.le_mul_of_pos_right (G*Z) hr)).trans_lt ht, ((Nat.le_mul_of_pos_left Z hG).trans
    (Nat.le_mul_of_pos_right (G*Z) hr)).trans_lt ht⟩

theorem cofactor_marker {n q r : ℕ} (hq : Simple n q) (hr : Simple n r) (hrq : r < q) :
    ∃ c, n = q*c ∧ q.Coprime c ∧ r ∣ c := by
  obtain ⟨c,hc⟩ := hq.2.1
  have hrn := hr.2.1
  rw [hc] at hrn
  exact ⟨c, hc, hq.coprime hc, ((Nat.coprime_primes hr.1 hq.1).mpr
    hrq.ne).dvd_of_dvd_mul_left hrn⟩

variable {p : Budget} {K E n q b d r : ℕ}

/-- A prime profile sufficient to cover a single large-square exception. -/
def Exposed (p : Budget) (K E n : ℕ) : Prop :=
  ∃ q b d r t : ℕ, Simple n q ∧ Simple n b ∧ E ≤ b ∧ b < q ∧ Capped n q E ∧
    d.Prime ∧ d^2 ∣ s n ∧ Marker p.N p.G p.Z K E n d r ∧
    Marker p.N p.G p.Z K E n d t ∧ Separated p.Z K r t

def Priced (p : Budget) (K : ℕ) : Prop :=
  p.F*(27*p.T^2) ≤ p.Z ∧ ∀ k : ℕ, 0 < k → k ≤ K →
    p.F^(2*k) * ((p.T+p.G)^(2*k-1) * k.factorial * (1+k*4^k)) ≤ p.Z

theorem square_size (hn : Regular p n) (hq : Simple n q) (hd : d.Prime) (hs : d^2 ∣ s n) :
    base d ≤ p.N := by
  have hpos := regular_pos hn
  have hgt : 1 < n := hq.1.one_lt.trans_le (Nat.le_of_dvd hpos hq.2.1)
  have hsn : 0 < s n := single_le_sum (f := fun v : ℕ ↦ v) (fun _ _ ↦ Nat.zero_le _)
    (Nat.one_mem_properDivisors_iff_one_lt.mpr hgt)
  have hle : d^2 ≤ n^2 := by
    refine (Nat.le_of_dvd hsn hs).trans ?_
    rw [sq]
    have hst : s n ≤ total n := by rw [total_eq]; exact Nat.le_add_right _ _
    exact hst.trans ((total_le n).trans (Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)))
  exact (base_le hd.pos).trans (((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hle).trans
    (mem_Ico.mp hn.1).2.le)

theorem small_from_marker (hcost : Priced p K) (hn : Regular p n)
    (hq : Simple n q) (hb : Simple n b) (he : E ≤ b) (hbq : b < q) (hc : Capped n q E)
    (hd : d.Prime) (hs : d^2 ∣ s n) (hm : Marker p.N p.G p.Z K E n d r)
    (hcase : base q * (base d)^2 ≤ p.N*p.Z) (hap : Aperture p.Z (base d) K (base r)) :
    ∃ l : Small p, l.M ∈ headers p.N ∧ l.H ∈ headers p.N ∧ l.U ∈ headers p.N ∧
      l.V ∈ headers p.N ∧ l.covers n := by
  obtain ⟨k,hk,hkK,hlo,hhi⟩ := hap
  have hpos := regular_pos hn
  have hN := (mem_Ico.mp hn.1).2.le
  have hrb := marker_lt p.hZ hm he
  obtain ⟨x,y,hxy,hcp,hcr,hx,hy⟩ := split_off hpos hq hb hm.1 hbq hrb he hc
  have hE : 0 < E :=
    (Nat.mul_pos (Nat.mul_pos (by decide) p.hZ) hm.1.1.pos).trans_le hm.2.2.1
  have hx₀ : base d ≤ x :=
    split_lower hpos (mem_Ico.mp hn.1).1 hxy hy hE hm.2.2.1 hcase
  have hy₀ : base d ≤ y :=
    split_lower hpos (mem_Ico.mp hn.1).1
      (hxy.trans (by ring : x*y*r = y*x*r)) hx hE hm.2.2.1 hcase
  have hx₁ : base d ≤ base x := (base_idem d).symm.le.trans (base_mono hx₀)
  have hy₁ : base d ≤ base y := (base_idem d).symm.le.trans (base_mono hy₀)
  have hxp := (base_positive d).trans_le hx₀
  have hyp := (base_positive d).trans_le hy₀
  have hxN : x ≤ p.N := (Nat.le_of_dvd hpos (by
    rw [hxy, Nat.mul_assoc]; exact dvd_mul_right x _)).trans hN
  have hyN : y ≤ p.N := (Nat.le_of_dvd hpos (by
    rw [hxy, Nat.mul_comm x y, Nat.mul_assoc]; exact dvd_mul_right y _)).trans hN
  have hrN := (Nat.le_of_dvd hpos hm.1.2.1).trans hN
  have hsize : base x * base y * base r ≤ p.N :=
    (Nat.mul_le_mul (Nat.mul_le_mul (base_le hxp) (base_le hyp))
      (base_le hm.1.1.pos)).trans (hxy.symm.le.trans hN)
  obtain ⟨hH,hH'⟩ := base_prime hm.1.1 hm.2.1
  let l : Small p := ⟨base d, base r, base x, base y, k,
    (marker_cost p.hG p.hZ hm).2.1, hH, hx₁, hy₁, hk, hsize, hlo, hhi, hcost.2 k hk hkK⟩
  have hdh : base d ∈ headers p.N := by
    rw [← base_idem d]
    exact header (square_size hn hq hd hs)
  exact ⟨l, hdh, header hrN, header hxN, header hyN,
    d, r, x, y, hxy, hd, hs, mem_Ico.mpr ⟨base_le hd.pos, base_upper d⟩,
    hm.1.1, hH', base_upper r, mem_Ico.mpr ⟨base_le hxp, base_upper x⟩,
    mem_Ico.mpr ⟨base_le hyp, base_upper y⟩, hcp, hcr⟩

theorem descriptor (hcost : Priced p K) (hn : Regular p n) (hex : Exposed p K E n) :
    (∃ l : Small p, l.M ∈ headers p.N ∧ l.H ∈ headers p.N ∧ l.U ∈ headers p.N ∧
      l.V ∈ headers p.N ∧ l.covers n) ∨
    (∃ l : Large p, l.M ∈ headers p.N ∧ l.Q ∈ headers p.N ∧ l.covers n) := by
  obtain ⟨q,b,d,r,t,hq,hb,he,hbq,hc,hd,hs,hr,ht,hsep⟩ := hex
  have hmN := square_size hn hq hd hs
  rcases le_total (base q*(base d)^2) (p.N*p.Z) with hcase | hcase
  · left
    have hap := aperture_pair p.hZ (marker_cost p.hG p.hZ hr).2.2 hmN hr.1.1.pos
      ht.1.1.pos hr.2.2.2.2 ht.2.2.2.2 hsep
    exact hap.elim (small_from_marker hcost hn hq hb he hbq hc hd hs hr hcase)
      (small_from_marker hcost hn hq hb he hbq hc hd hs ht hcase)
  right
  obtain ⟨c,hnc,hqc,hrc⟩ := cofactor_marker hq hr.1 ((marker_lt p.hZ hr he).trans hbq)
  let l : Large p :=
    ⟨base d, base q, base_positive d, base_positive q, hcase, hcost.1⟩
  have hqN := (Nat.le_of_dvd (regular_pos hn) hq.2.1).trans (mem_Ico.mp hn.1).2.le
  have hdh : base d ∈ headers p.N := by
    rw [← base_idem d]
    exact header hmN
  exact ⟨l, hdh, header hqN, d,q,c,r,hnc,hs,
    mem_Ico.mpr ⟨base_le hd.pos, base_upper d⟩,
    mem_Ico.mpr ⟨base_le hq.1.pos, base_upper q⟩,hq.1,hqc,hr.1.1.one_lt,hrc,
    (marker_cost p.hG p.hZ hr).1.le⟩

/-- Dyadic counting estimate depending only on the stated prime profile.
The two extra simple markers are allowed to depend on each input and square. -/
theorem profile_bound (p : Budget) (S : Finset ℕ) (hcost : Priced p K)
    (h : ∀ n ∈ S, Regular p n ∧ ∃ E, Exposed p K E n) :
    p.F*S.card ≤ ((Nat.log 2 p.N + 1)^4 + (Nat.log 2 p.N + 1)^2) * p.N := by
  have hm := header_card p.N
  refine (shell_bound p (headers p.N) S ?_).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.pow_le_pow_left hm 4)
      (Nat.pow_le_pow_left hm 2)))
  intro n hn
  obtain ⟨hr,E,hex⟩ := h n hn
  exact ⟨hr, descriptor hcost hr hex⟩

end PowerfreeShell

open Finset
namespace PowerfreeShell
/-- A finite valuation comparison for arbitrary N, V and any prime up to V. -/
theorem factorial_valuation {p V : ℕ} (N : ℕ) (hp : p.Prime) (hV : p ≤ V) :
    V * N.factorial.factorization p ≤ (4*N) * V.factorial.factorization p := by
  have hx := hp.two_le
  have h1 : p * N.factorial.factorization p ≤ 2*N := by
    calc
      _ ≤ (2*(p-1))*N.factorial.factorization p :=
        Nat.mul_le_mul_right _ (by omega)
      _ = 2*(N - (p.digits N).sum) := by
        rw [Nat.mul_assoc, Nat.sub_one_mul_factorization_factorial hp]
      _ ≤ 2*N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : V/p ≤ V.factorial.factorization p := by
    have hx := Nat.factorial_dvd_factorial (Nat.mul_div_le V p)
    have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero _)).mpr hx p
    rw [Nat.factorization_factorial_mul hp] at h
    exact le_trans (Nat.le_add_left _ _) h
  have h3 : V ≤ 2 * (V.factorial.factorization p) * p := by
    have hv : 0 < V/p := Nat.div_pos hV hp.pos
    calc
      _ ≤ (V/p + 1) * p := (Nat.lt_mul_div_succ V hp.pos).le.trans_eq (Nat.mul_comm _ _)
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ (2 * V.factorial.factorization p * p) * N.factorial.factorization p :=
      Nat.mul_le_mul_right _ h3
    _ ≤ 2 * V.factorial.factorization p * (2*N) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
    _ = _ := by ring

/-- Entirely integral smooth-part estimate, valid for any divisors g n. -/
theorem smooth_trim {N V L : ℕ} (S : Finset ℕ) (g : ℕ → ℕ) (hv : 1 < V)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ g n ∣ n ∧ V^L ≤ g n ∧
      ∀ p, Nat.Prime p → p ∣ g n → p ≤ V) : L * S.card ≤ 4*N := by
  let P := ∏ n ∈ S, g n
  have pd : P ∣ N.factorial := by
    rw [← prod_Ico_id_eq_factorial]
    refine (prod_dvd_prod_of_dvd g (fun n ↦ n) fun n h ↦ (hs n h).2.2.1).trans
      (prod_dvd_prod_of_subset _ _ _ ?_)
    intro n hn
    exact mem_Ico.mpr ⟨(hs n hn).1, Nat.lt_succ_of_le (hs n hn).2.1⟩
  have p0 : P ≠ 0 := by
    exact ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero _) pd
  have pe : P^V ∣ V.factorial^(4*N) := by
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ p0)
      (pow_ne_zero _ (Nat.factorial_ne_zero _))).mp
    intro p hp
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hh : p ∣ P
    · obtain ⟨x,hx,hg⟩ := (hp.prime.dvd_finsetProd_iff g).mp hh
      exact (Nat.mul_le_mul_left V
        ((Nat.factorization_le_iff_dvd p0 (Nat.factorial_ne_zero _)).mpr pd p)).trans
        (factorial_valuation N hp ((hs x hx).2.2.2.2 p hp hg))
    · rw [Nat.factorization_eq_zero_of_not_dvd hh, Nat.mul_zero]; exact Nat.zero_le _
  have pl : V^(L*S.card) ≤ P := by
    rw [pow_mul, ← prod_const]
    exact prod_le_prod' fun n h ↦ (hs n h).2.2.2.1
  apply Nat.le_of_mul_le_mul_right _ (show 0 < V by omega)
  apply (Nat.pow_le_pow_iff_right hv).mp
  calc
    _ = (V^(L*S.card))^V := pow_mul _ _ _
    _ ≤ P^V := Nat.pow_le_pow_left pl _
    _ ≤ V.factorial^(4*N) := Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _) pe
    _ ≤ (V^V)^(4*N) := Nat.pow_le_pow_left (Nat.factorial_le_pow _) _
    _ = _ := by rw [← pow_mul, Nat.mul_comm V (4*N)]

theorem square_decrement (N x : ℕ) (hx : 0 < x) :
    N/(x+1)^2 + N/(x+1) ≤ N/x := by
  apply (Nat.le_div_iff_mul_le hx).mpr
  have h : N/(x+1)^2 * (x+1) ≤ N/(x+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    rw [Nat.mul_assoc, ← sq]; exact Nat.div_mul_le_self _ _
  have h' := Nat.div_mul_le_self N (x+1)
  rw [Nat.mul_add, Nat.mul_one] at h h'
  rw [Nat.add_mul]
  exact le_trans (Nat.add_le_add_right (le_trans (Nat.le_add_right _ _) h) _)
    (le_trans (le_of_eq (Nat.add_comm _ _)) h')

theorem square_telescoping (N x y : ℕ) (hx : 0 < x) :
    (∑ t ∈ Ico (x+1) (y+1), N/t^2) ≤ N/x := by
  by_cases h : x ≤ y
  · suffices (∑ t ∈ Ico (x+1) (y+1), N/t^2) + N/y ≤ N/x from
      (Nat.le_add_right _ _).trans this
    induction y, h using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Ico_succ_top (Nat.succ_le_succ hm), Nat.add_assoc]
      exact le_trans (Nat.add_le_add_left (square_decrement N m (hx.trans_le hm)) _) ih
  · rw [Ico_eq_empty_of_le (by omega), sum_empty]; exact Nat.zero_le _

/-- No integer above U has its square dividing n. -/
def SquareBound (U n : ℕ) : Prop := ∀ d, d^2 ∣ n → d ≤ U

def Squarefull (z : ℕ) : Prop := ∀ p, Nat.Prime p → p ∣ z → p^2 ∣ z

theorem squarefull_le {n U z : ℕ} (hn : 0 < n) (hb : SquareBound U n)
    (hz : z ∣ n) (hf : Squarefull z) : z ≤ U^3 := by
  obtain ⟨a,b,h,ha⟩ := Nat.sq_mul_squarefree z
  subst z
  have hb0 : b ≠ 0 := by
    intro h
    subst b
    simp [hn.ne'] at hz
  have ha' : a.primeFactors ⊆ b.primeFactors := by
    intro p hp
    obtain ⟨hpr,hpa,_⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, hb0⟩
    by_contra hpb
    have h₁ := (hpr.coprime_iff_not_dvd.mpr hpb).pow_left 2 |>.pow_right 2
    have h₂ := h₁.dvd_of_dvd_mul_left (hf _ hpr (dvd_mul_of_dvd_right hpa _))
    rw [sq] at h₂
    exact (Nat.squarefree_iff_prime_squarefree.mp ha p hpr) h₂
  have hab : a ∣ b := by
    rw [← Nat.prod_primeFactors_of_squarefree ha]
    exact (prod_dvd_prod_of_subset _ _ _ ha').trans (Nat.prod_primeFactors_dvd b)
  have h₁ := hb b ((dvd_mul_right _ _).trans hz)
  calc
    _ ≤ b^2 * b := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hab)
    _ = b^3 := (pow_succ _ 2).symm
    _ ≤ _ := Nat.pow_le_pow_left h₁ _

theorem square_discard {U N : ℕ} (hU : 0 < U) (S : Finset ℕ)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ ¬ SquareBound U n) : S.card ≤ N/U := by
  let T (d : ℕ) := (Icc 1 (N/d^2)).image (fun k ↦ d^2*k)
  have h : S ⊆ (Ico (U+1) (N+1)).biUnion T := by
    intro n hn
    obtain ⟨h₀,h₁,h₂⟩ := hs n hn
    unfold SquareBound at h₂
    push Not at h₂
    obtain ⟨d,hd,hd'⟩ := h₂
    have hd0 : 0 < d := by omega
    have hdN := (Nat.le_of_dvd h₀ hd).trans h₁
    have hd₁ := Nat.le_self_pow (by decide : 2 ≠ 0) d
    apply mem_biUnion.mpr
    refine ⟨d,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    apply mem_image.mpr
    refine ⟨n/d^2, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₀ hd) (by positivity),
      Nat.div_le_div_right h₁⟩,Nat.mul_div_cancel' hd⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  refine le_trans ?_ (square_telescoping N U N hU)
  exact sum_le_sum fun d _ ↦ card_image_le.trans (by simp)

theorem squarefull_discard {U N : ℕ} (hU : 0 < U) (S : Finset ℕ)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ ∃ z, z ∣ n ∧ Squarefull z ∧ U^3 < z) :
    S.card ≤ N/U := by
  refine square_discard hU S ?_
  intro n hn
  obtain ⟨h₀,h₁,z,hz,hf,h₂⟩ := hs n hn
  exact ⟨h₀,h₁,fun hb ↦ h₂.not_ge (squarefull_le h₀ hb hz hf)⟩

theorem powered_block_le {n U r j : ℕ} (hn : 0 < n) (hb : SquareBound U n)
    (hr : r.Prime) (hj : 2 ≤ j) (hd : r^j ∣ n) : r^j ≤ U^3 := by
  refine squarefull_le hn hb hd ?_
  intro p hp h
  have he := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h)
  rw [he]; exact Nat.pow_dvd_pow _ hj

theorem total_powered_le {n U r j : ℕ} (hn : 0 < n) (hb : SquareBound U n)
    (hr : r.Prime) (hj : 2 ≤ j) (hd : r^j ∣ n) : total (r^j) ≤ U^6 := by
  have hx := powered_block_le hn hb hr hj hd
  calc
    _ ≤ (r^j).divisors.card * r^j := total_le _
    _ ≤ U^3*U^3 := Nat.mul_le_mul ((Nat.card_divisors_le_self _).trans hx) hx
    _ = _ := by ring

theorem large_supplier {n U p : ℕ} (hp : p.Prime) (ht : U^6 < p)
    (hn : 0 < n) (hb : SquareBound U n) (hd : p ∣ total n) :
    ∃ r, Nat.Prime r ∧ r ∣ n ∧ p ∣ r+1 := by
  induction n using Nat.recOnPrimePow with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | one =>
    have h : total 1 = 1 := by simp [total]
    rw [h] at hd
    exact (hp.not_dvd_one hd).elim
  | prime_pow_mul n r j hr hrn hj ih =>
    rw [total_mul ((hr.coprime_iff_not_dvd.mpr hrn).pow_left j)] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · by_cases he : j = 1
      · subst j
        rw [pow_one,total_prime hr] at h
        rw [pow_one]
        exact ⟨r,hr,dvd_mul_right _ _,h⟩
      have h₀ : 0 < total (r^j) := by
        rw [total_eq]; exact Nat.add_pos_right _ (pow_pos hr.pos _)
      exact (ht.not_ge ((Nat.le_of_dvd h₀ h).trans
        (total_powered_le hn hb hr (show 2 ≤ j by omega) (dvd_mul_right _ _)))).elim
    · obtain ⟨u,hu,hun,hp'⟩ := ih (Nat.pos_of_mul_pos_left hn)
        (fun d hdn ↦ hb d (hdn.trans (dvd_mul_left _ _))) h
      exact ⟨u,hu,hun.trans (dvd_mul_left _ _),hp'⟩

def providerCell (N p i : ℕ) : Finset ℕ :=
  ((Ico (2^i) (2 * 2^i)) ×ˢ (Icc 1 (2*N/(p^2 * 2^i)))).image
    fun ht ↦ p*(p*ht.1-1)*ht.2

theorem provider_cell_count (N p i : ℕ) : (providerCell N p i).card ≤ 2*N/p^2 := by
  apply card_image_le.trans
  rw [card_product, Nat.card_Ico, Nat.card_Icc, Nat.add_sub_cancel,
    show 2 * 2^i - 2^i = (2:ℕ)^i by omega, ← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

theorem provider_cell_hit {N n p r : ℕ} (hn : 0 < n) (hN : n ≤ N) (hp : p.Prime)
    (hr : 0 < r) (h1 : p ∣ n) (h2 : r ∣ n) (h3 : p ∣ r+1) :
    ∃ i ∈ range (Nat.log 2 N + 1), n ∈ providerCell N p i := by
  have hc : p.Coprime r := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp h3)
  obtain ⟨t,he⟩ := hc.mul_dvd_of_dvd_of_dvd h1 h2
  obtain ⟨h,hh⟩ := h3
  have ht : 0 < t := Nat.pos_of_mul_pos_left (he ▸ hn : 0 < p*r*t)
  have hh₀ : 0 < h := Nat.pos_of_mul_pos_left (hh ▸ Nat.succ_pos r : 0 < p*h)
  have hh₁ : h ≤ N := by
    have h₀ := Nat.mul_le_mul_right h hp.two_le
    have hrN := (Nat.le_of_dvd hn h2).trans hN
    omega
  let i := Nat.log 2 h
  have hi : 2^i ≤ h := Nat.pow_log_le_self _ hh₀.ne'
  have hu : h < 2*2^i := by
    have hv := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h
    rw [pow_succ, Nat.mul_comm] at hv
    exact hv
  have hcost : t ≤ 2*N/(p^2 * 2^i) := by
    apply (Nat.le_div_iff_mul_le (by have := hp.pos; positivity)).mpr
    calc
      _ = p*(p*2^i)*t := by ring
      _ ≤ p*(p*h)*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi))
      _ ≤ p*(2*r)*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 2*(p*r*t) := by ring
      _ ≤ _ := by rw [← he]; exact Nat.mul_le_mul_left _ hN
  refine ⟨i,mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hh₁)),?_⟩
  refine mem_image.mpr ⟨(h,t), mem_product.mpr
      ⟨mem_Ico.mpr ⟨hi,hu⟩,mem_Icc.mpr ⟨ht,hcost⟩⟩,?_⟩
  change p*(p*h-1)*t = n
  rw [← hh, Nat.add_sub_cancel, ← he]

theorem provider_count {N V : ℕ} (hv : 0 < V) (S : Finset ℕ)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ ∃ p, Nat.Prime p ∧ V < p ∧ p ∣ n ∧
      ∃ r, 0 < r ∧ r ∣ n ∧ p ∣ r+1) :
    S.card ≤ (Nat.log 2 N + 1) * (2*N/V) := by
  let T (i : ℕ) := (Ico (V+1) (N+1)).biUnion (fun p ↦ providerCell N p i)
  have h : S ⊆ (range (Nat.log 2 N + 1)).biUnion T := by
    intro n hn
    obtain ⟨h₀,h₁,p,hp,hv',hpn,r,hr,hrn,hsu⟩ := hs n hn
    obtain ⟨i,hi,hc⟩ := provider_cell_hit h₀ h₁ hp hr hpn hrn hsu
    have hp' := (Nat.le_of_dvd h₀ hpn).trans h₁
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
        ⟨p,mem_Ico.mpr ⟨hv',Nat.lt_succ_of_le hp'⟩,hc⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  refine le_trans (b := ∑ _i ∈ range (Nat.log 2 N + 1), 2*N/V) ?_ (by simp)
  refine sum_le_sum fun i _ ↦ card_biUnion_le.trans ?_
  exact le_trans (sum_le_sum fun p _ ↦ provider_cell_count N p i)
    (square_telescoping _ _ _ hv)

/-- A finite simultaneous trim. The sigma function is the literal divisor sum.
No statistic about the distribution of the prime factors of n is assumed. -/
theorem gcd_square_trim {N U V L G : ℕ} (hu : 0 < U) (hv : 1 < V)
    (huv : U^6 ≤ V) (hl : 0 < L) (hg : V^L ≤ G) (S : Finset ℕ)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ ¬ (SquareBound U n ∧ n.gcd (total n) ≤ G)) :
    S.card ≤ N/U + (Nat.log 2 N + 1)*(2*N/V) + 4*N/L := by
  classical
  let g : ℕ → ℕ := fun n ↦ n.gcd (total n)
  let rich : ℕ → Prop := fun n ↦ ∃ p, Nat.Prime p ∧ V < p ∧ p ∣ g n
  let S₁ := S.filter fun n ↦ ¬ SquareBound U n
  let S₂ := S.filter fun n ↦ SquareBound U n ∧ rich n
  let S₃ := S.filter fun n ↦ SquareBound U n ∧ ¬ rich n
  have hb : S ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro n hn
    simp only [S₁,S₂,S₃,mem_union,mem_filter,hn,true_and]
    by_cases h : SquareBound U n
    · rcases em (rich n) with hh|hh
      · exact Or.inl (Or.inr ⟨h,hh⟩)
      · exact Or.inr ⟨h,hh⟩
    exact Or.inl (Or.inl h)
  have h₁ : S₁.card ≤ N/U := by
    refine square_discard hu _ ?_
    intro n hn
    obtain ⟨h,hb'⟩ := mem_filter.mp hn
    exact ⟨(hs n h).1,(hs n h).2.1,hb'⟩
  have h₂ : S₂.card ≤ (Nat.log 2 N+1)*(2*N/V) := by
    refine provider_count (by omega) _ ?_
    intro n hn
    obtain ⟨h,hb',p,hp,hv',hpg⟩ := mem_filter.mp hn
    obtain ⟨h₀,hN,_⟩ := hs n h
    have hpn := hpg.trans (Nat.gcd_dvd_left n (total n))
    have hps := hpg.trans (Nat.gcd_dvd_right n (total n))
    obtain ⟨r,hr,hrn,hpr⟩ := large_supplier hp (huv.trans_lt hv') h₀ hb' hps
    exact ⟨h₀,hN,p,hp,hv',hpn,r,hr.pos,hrn,hpr⟩
  have h₃ : S₃.card ≤ 4*N/L := by
    apply (Nat.le_div_iff_mul_le hl).mpr
    rw [Nat.mul_comm]
    refine smooth_trim _ g hv ?_
    intro n hn
    obtain ⟨h,hb',hsmall⟩ := mem_filter.mp hn
    obtain ⟨h₀,hN,hnot⟩ := hs n h
    have hbig : G < g n := lt_of_not_ge (fun hh ↦ hnot ⟨hb',hh⟩)
    exact ⟨h₀,hN,Nat.gcd_dvd_left n _,hg.trans hbig.le,
      fun p hp hpg ↦ le_of_not_gt fun ht ↦ hsmall ⟨p,hp,ht,hpg⟩⟩
  exact (card_le_card hb).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂)) h₃))

/-- Useful one-parameter variant. For any fixed L, with U=L and V≥2L(log₂ N+1),
provided V≥L⁶ and G≥V^L, the exceptional fraction is at most 6/L. -/
theorem gcd_square_density {N L V G : ℕ} (hl : 0 < L) (hv : 1 < V)
    (huv : L^6 ≤ V) (hscale : 2*L*(Nat.log 2 N + 1) ≤ V)
    (hg : V^L ≤ G) (S : Finset ℕ)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ ¬ (SquareBound L n ∧ n.gcd (total n) ≤ G)) :
    L * S.card ≤ 6*N := by
  apply le_trans (Nat.mul_le_mul_left _ (gcd_square_trim hl hv huv hl hg S hs))
  have h : L*((Nat.log 2 N + 1)*(2*N/V)) ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ hscale).trans (Nat.mul_div_le _ _)
  rw [Nat.mul_add,Nat.mul_add]
  have h₁ := Nat.mul_div_le N L
  have h₂ := Nat.mul_div_le (4*N) L
  omega

/-- Elementary polynomial versus geometric comparison with a concrete threshold. -/
theorem sq_vs_two {z : ℕ} (hz : 4 ≤ z) : z^2 ≤ 2^z := by
  induction z, hz using Nat.le_induction with
  | base => decide
  | succ z hz ih =>
    rw [pow_succ]
    exact le_trans (by nlinarith : (z+1)^2 ≤ z^2*2) (Nat.mul_le_mul_right _ ih)

/-- A power of the integer logarithm is eventually below the chosen fraction
of the available binary exponent. No real logarithms are used. -/
theorem poly_vs_budget {l d v : ℕ} (hd : 0 < d) (hv : 0 < v)
    (hl : 4*(d*v)*(d*v) ≤ l) : (l+1)^d ≤ 2^(l/v) := by
  let t := l/(d*v)
  have hh : 4*(d*v) ≤ t := (Nat.le_div_iff_mul_le (Nat.mul_pos hd hv)).mpr hl
  have h₀ : 4 ≤ t := by have := Nat.mul_pos hd hv; omega
  have h₁ : l+1 ≤ t^2 := by
    have h₂ : l+1 ≤ (d*v)*(t+1) := Nat.lt_mul_div_succ l (Nat.mul_pos hd hv)
    exact le_trans h₂ (by nlinarith [Nat.mul_pos hd hv])
  calc
    _ ≤ (2^t)^d := Nat.pow_le_pow_left (h₁.trans (sq_vs_two h₀)) _
    _ ≤ 2^(l/v) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le hv).mpr
        (by rw [Nat.mul_assoc]; exact Nat.div_mul_le_self _ _))

theorem budget_divisor_cost {N v : ℕ} (hv : 0 < v)
    (hl : 6*v + 4 + ((6*v)^(6*v))^(2^(6*v)) ≤ Nat.log 2 N) :
    ((6*v)^(6*v))^(2^(6*v)) * (N^2)^2 ≤ (2^(Nat.log 2 N/v))^(6*v) := by
  let l := Nat.log 2 N
  let j := 6*v
  let c := (j^j)^(2^j)
  have hc : j+4+c ≤ l := hl
  have hN : N ≤ 2^(l+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have he : c + ((l+1)*2)*2 ≤ l/v * (6*v) := by
    have h₁ := Nat.div_add_mod l v
    have h₂ := Nat.mod_lt l hv
    rw [show l/v*(6*v) = 6*(v*(l/v)) by ring]
    dsimp [j] at hc
    omega
  calc
    _ ≤ 2^c * ((2^(l+1))^2)^2 := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hN _) _)
    _ ≤ (2^(l/v))^(6*v) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by simpa only [Nat.mul_assoc] using he)

theorem budget_price (K t : ℕ) (ht : 27 ≤ t) (hf : K.factorial ≤ t)
    (hw : 1+K*4^K ≤ t) :
    t * (27*t^2) ≤ t^(6*K+4) ∧ ∀ k : ℕ, 0 < k → k ≤ K →
    t^(2*k) * ((t+t)^(2*k-1) * k.factorial * (1+k*4^k)) ≤ t^(6*K+4) := by
  have ht₀ : 0 < t := by omega
  constructor
  · calc
      _ ≤ t * (t*t^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)
      _ = t^4 := by ring
      _ ≤ t^(6*K+4) := Nat.pow_le_pow_right ht₀ (by omega)
  intro k _ hk
  have he : (t+t)^(2*k-1) ≤ t^(4*K) := by
    calc
      _ ≤ (t^2)^(2*k-1) := Nat.pow_le_pow_left (by nlinarith) _
      _ ≤ t^(4*K) := by rw [← pow_mul]; exact Nat.pow_le_pow_right ht₀ (by omega)
  have hz : 1+k*4^k ≤ t :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul hk
      (Nat.pow_le_pow_right (by decide : 0 < 4) hk)) _) hw
  calc
    _ ≤ t^(2*K) * (t^(4*K)*t*t) := Nat.mul_le_mul
      (Nat.pow_le_pow_right ht₀ (by omega))
      (Nat.mul_le_mul (Nat.mul_le_mul he ((Nat.factorial_le hk).trans hf)) hz)
    _ = t^(2*K + ((4*K+1)+1)) := by simp only [pow_add, pow_one]
    _ ≤ _ := Nat.pow_le_pow_right ht₀ (by omega)

def guardHeight (L N : ℕ) : ℕ := L^6 + 2*L*(Nat.log 2 N + 1)

def marginHeight (L N : ℕ) : ℕ :=
  L * ((Nat.log 2 N + 1)^4 + (Nat.log 2 N + 1)^2)

theorem height_compare {L N d t : ℕ}
    (hl : L^6 + 2*L ≤ Nat.log 2 N) (hd : 2*L + 5 ≤ d)
    (ht : (Nat.log 2 N + 1)^d ≤ t) :
    (guardHeight L N)^L ≤ t ∧ marginHeight L N ≤ t := by
  let l := Nat.log 2 N
  have h₀ : L^6 + 2*L ≤ l+1 := hl.trans (Nat.le_succ _)
  have hv : guardHeight L N ≤ (l+1)^2 := by
    calc
      _ ≤ (L^6 + 2*L) * (l+1) := by
        unfold guardHeight
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
      _ ≤ (l+1)^2 := by rw [sq]; exact Nat.mul_le_mul_right _ h₀
  constructor
  · refine le_trans (Nat.pow_le_pow_left hv _) (le_trans ?_ ht)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hm : marginHeight L N ≤ (l+1)^5 := by
    calc
      _ ≤ L * ((l+1)^4 + (l+1)^4) := Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 4)) _)
      _ = (2*L) * (l+1)^4 := by ring
      _ ≤ (l+1)*(l+1)^4 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact hm.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) (show 5 ≤ d by omega)).trans ht)

/-- A single budget meeting the divisor, mixed-box, marker and trim prices.
The condition p.Z^B ≤ N permits an arbitrarily small fixed exponent on p.Z. -/
structure Prepared (p : Budget) (N K L B : ℕ) : Prop where
  size : p.N = N
  priced : Priced p K
  guard : (guardHeight L N)^L ≤ p.G
  margin : marginHeight L N ≤ p.F
  common : p.F = p.G
  divisor : p.G = p.T
  lower : 27 ≤ p.G
  mono : p.G ≤ p.Z
  upper : p.Z^B ≤ N

/-- Integer-only eventual budget, for each fixed K,L and B. -/
theorem prepare (K L B : ℕ) (hb : 0 < B) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ p : Budget, Prepared p N K L B := by
  let a := 6*K+4
  let v := a*B
  let d := 2*L+5
  have ha : 0 < a := by unfold a; omega
  have hv : 0 < v := Nat.mul_pos ha hb
  have hd : 0 < d := by unfold d; omega
  let h₁ := 4*(d*v)*(d*v)
  let h₂ := 6*v + 4 + ((6*v)^(6*v))^(2^(6*v))
  let h₃ := 27 + K.factorial + (1+K*4^K) + (L^6+2*L)
  refine ⟨2^(h₁+h₂+h₃),fun N hN ↦ ?_⟩
  have hlog : h₁+h₂+h₃ ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hN
  have h3 : 27 + K.factorial + (1+K*4^K) + (L^6+2*L) ≤ Nat.log 2 N :=
    (Nat.le_add_left _ _).trans hlog
  have hn : 1 < N := by
    have hp : 1 ≤ h₁+h₂+h₃ := by unfold h₃; omega
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hp
    exact lt_of_lt_of_le (by decide : 1 < 2^1) (hh.trans hN)
  let t := 2^(Nat.log 2 N/v)
  have ht : (Nat.log 2 N + 1)^d ≤ t := poly_vs_budget hd hv
    (le_trans (Nat.le_add_right _ _) ((Nat.le_add_right _ _).trans hlog))
  have hl : Nat.log 2 N + 1 ≤ t := (Nat.le_self_pow hd.ne' _).trans ht
  have ht₀ : 0 < t := Nat.succ_pos _ |>.trans_le hl
  have hi : 27 ≤ t := by omega
  have hdc := budget_divisor_cost hv ((Nat.le_add_left h₂ h₁).trans
    ((Nat.le_add_right _ _).trans hlog))
  let p : Budget :=
    ⟨N,t,t,t^a,t,6*v,hn,ht₀,ht₀,pow_pos ht₀ _,by omega,hdc⟩
  obtain ⟨hg,hf⟩ := height_compare (show L^6+2*L ≤ Nat.log 2 N by omega)
    (show 2*L+5 ≤ d by rfl) ht
  refine ⟨p,rfl,budget_price K t hi (by omega) (by omega),hg,hf,rfl,rfl,hi,
    Nat.le_self_pow ha.ne' _,?_⟩
  change ((2^(Nat.log 2 N/v))^a)^B ≤ N
  rw [← pow_mul, ← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self (Nat.log 2 N) v)).trans
    (Nat.pow_log_le_self _ (by omega))

/-- Conditional on the prime geometry of the shell. The 6N price covers both
squarefull and gcd exceptions. The profile itself costs the final N. -/
theorem Prepared.shell {N K L B : ℕ} {p : Budget} (h : Prepared p N K L B)
    (hl : 0 < L) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ∈ Ico (N/2) N ∧
      (SquareBound L n → Regular p n → ∃ E, Exposed p K E n)) : L*S.card ≤ 7*N := by
  classical
  have hN : 1 < N := h.size ▸ p.hN
  let Q (n : ℕ) := SquareBound L n ∧ n.gcd (total n) ≤ p.G
  let J := S.filter Q
  let H := S.filter fun n ↦ ¬Q n
  have hj : L*J.card ≤ N := by
    let M := ((Nat.log 2 N + 1)^4 + (Nat.log 2 N + 1)^2)
    have hm : 0 < M := by unfold M; positivity
    have hbound : p.F*J.card ≤ M*N := by
      have hcov : ∀ n ∈ J, Regular p n ∧ ∃ E, Exposed p K E n := by
        intro n hn
        obtain ⟨hn',hb,hg⟩ := mem_filter.mp hn
        have hr : Regular p n :=
          ⟨by rw [h.size]; exact (hs n hn').1,hg⟩
        exact ⟨hr,(hs n hn').2 hb hr⟩
      have hh := profile_bound p J h.priced hcov
      rw [h.size] at hh
      exact hh
    exact Nat.le_of_mul_le_mul_left (calc
      M*(L*J.card) = L*M*J.card := by ring
      _ ≤ p.F*J.card := Nat.mul_le_mul_right _ h.margin
      _ ≤ M*N := hbound) hm
  have hh : L*H.card ≤ 6*N := by
    have hu : 1 < guardHeight L N := by
      unfold guardHeight
      exact lt_of_lt_of_le (show 1 < 2*L by omega) ((Nat.le_mul_of_pos_right _
        (show 0 < Nat.log 2 N + 1 by omega)).trans (Nat.le_add_left _ _))
    refine gcd_square_density hl hu (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      h.guard H ?_
    intro n hn
    obtain ⟨hn',hb⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hs n hn').1
    exact ⟨by omega,h₂.le,hb⟩
  have he : J.card + H.card = S.card := card_filter_add_card_filter_not Q
  rw [← he, Nat.mul_add]
  omega

/-- The finite analytic/counting junction. No regularity is imposed on n unless
it is passed the explicit square-divisor and gcd filters. -/
theorem prepared_profiles (K L B : ℕ) (hl : 0 < L) (hb : 0 < B) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ p : Budget, Prepared p N K L B ∧
      ∀ S : Finset ℕ, (∀ n ∈ S, n ∈ Ico (N/2) N ∧
        (SquareBound L n → Regular p n → ∃ E, Exposed p K E n)) → L*S.card ≤ 7*N := by
  obtain ⟨N₀,hN⟩ := prepare K L B hb
  refine ⟨N₀,fun N h ↦ ?_⟩
  obtain ⟨p,hp⟩ := hN N h
  exact ⟨p,hp,hp.shell hl⟩


end PowerfreeShell

namespace PowerfreeShell
open Finset

def bucket (N u : ℕ) : ℕ := 16^(Nat.log 16 N / u)

def Far (n A W K : ℕ) : Prop :=
  ∀ r t : ℕ, r.Prime → t.Prime → r ∣ n → t ∣ n → A < r → A < t → r ≠ t →
    ∀ i j : ℕ, 0 < i → i ≤ K → 0 < j → j ≤ K →
      W*r^i ≤ t^j ∨ W*t^j ≤ r^i

def PairIn (n A B : ℕ) : Prop :=
  ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ∣ n ∧ t ∣ n ∧ A < r ∧ A < t ∧
    r ≤ B ∧ t ≤ B ∧ r ≠ t

theorem bucket_pos (N u : ℕ) : 0 < bucket N u := pow_pos (by decide) _

theorem bucket_mono {N u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
    bucket N v ≤ bucket N u :=
  Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left huv hu)

theorem bucket_le {N : ℕ} (u : ℕ) (hn : 0 < N) : bucket N u ≤ N :=
  (Nat.pow_le_pow_right (by decide : 0 < 16) (Nat.div_le_self _ _)).trans
    (Nat.pow_log_le_self _ hn.ne')

theorem bucket_advance {N u h : ℕ} (hu : 0 < u) (hn : 16^(h*u) ≤ N) :
    h ≤ Nat.log 16 N/u :=
  (Nat.le_div_iff_mul_le hu).mpr (Nat.le_log_of_pow_le (by decide) hn)

theorem bucket_growth {N u h : ℕ} (hu : 0 < u) (hn : 16^(h*u) ≤ N) :
    h < bucket N u := by
  refine lt_of_lt_of_le Nat.lt_two_pow_self ?_
  exact (Nat.pow_le_pow_left (by decide : 2 ≤ 16) _).trans
    (Nat.pow_le_pow_right (by decide) (bucket_advance hu hn))

theorem bucket_mul {N u v h : ℕ} (hu : 0 < u) (hvu : h*u ≤ v) :
    (bucket N v)^h ≤ bucket N u := by
  unfold bucket
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < 16)
  apply (Nat.le_div_iff_mul_le hu).mpr
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ hvu).trans (Nat.div_mul_le_self _ _)

theorem bucket_cover {N u : ℕ} (hu : 0 < u) (hn : 16^u ≤ N) : N ≤ (bucket N u)^(2*u) := by
  have hr : u ≤ Nat.log 16 N := Nat.le_log_of_pow_le (by decide) hn
  refine le_trans (Nat.lt_pow_succ_log_self (by decide : 1 < 16) N).le ?_
  unfold bucket
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < 16)
  have h₁ := Nat.div_add_mod (Nat.log 16 N) u
  have h₂ := Nat.mod_lt (Nat.log 16 N) hu
  have h₃ := Nat.mul_le_mul_left u (Nat.div_pos hr hu)
  rw [show Nat.log 16 N/u * (2*u) = 2*(u*(Nat.log 16 N/u)) by ring]
  omega

end PowerfreeShell

namespace PowerfreeShell
open PowerfreePrimeWindows PowerfreeMoments Finset

theorem window_hits {a b n : ℕ} (h : ¬PairIn (n+1) a b) :
    hits (Nat.primesLE b \ Nat.primesLE a) n ≤ 1 := by
  rw [hits, sum_boole]
  suffices #{p ∈ Nat.primesLE b \ Nat.primesLE a | p ∣ n+1} ≤ 1 by exact_mod_cast this
  apply le_of_not_gt
  intro hh
  obtain ⟨r,hr,t,ht,hne⟩ := one_lt_card.mp hh
  obtain ⟨hr',hrn⟩ := mem_filter.mp hr
  obtain ⟨ht',htn⟩ := mem_filter.mp ht
  obtain ⟨hrb,hra⟩ := mem_sdiff.mp hr'
  obtain ⟨htb,hta⟩ := mem_sdiff.mp ht'
  obtain ⟨hrb',hrp⟩ := Nat.mem_primesLE.mp hrb
  obtain ⟨htb',htp⟩ := Nat.mem_primesLE.mp htb
  exact h ⟨r,t,hrp,htp,hrn,htn,lt_of_not_ge (fun hu ↦ hra (Nat.mem_primesLE.mpr ⟨hu,hrp⟩)),
    lt_of_not_ge (fun hu ↦ hta (Nat.mem_primesLE.mpr ⟨hu,htp⟩)),hrb',htb',hne⟩

theorem window_exception {N a b L : ℕ} (hl : 0 < L) (hb : b ≤ N)
    (hM : 12*(L : ℝ) ≤ mass a b) (S : Finset ℕ)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ ¬PairIn n a b) : L*S.card ≤ N := by
  let P := Nat.primesLE b \ Nat.primesLE a
  have hp (p : ℕ) (h : p ∈ P) := Nat.mem_primesLE.mp (mem_sdiff.mp h).1
  have hc : P.card ≤ N := by
    have hs' : P ⊆ Icc 1 N := fun p h ↦
      mem_Icc.mpr ⟨(hp p h).2.pos,(hp p h).1.trans hb⟩
    exact (card_le_card hs').trans (by simp)
  let M := primeMass P
  have hM' : 12*(L : ℝ) ≤ M := hM
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have h₂ : (2:ℝ) ≤ M := by linarith
  have h₀ : 0 < M := by linarith
  have h₁ : (1:ℝ) < M := by linarith
  let H := (range N).filter fun n ↦ hits P n ≤ 1
  have hs' : S.card ≤ H.card := by
    apply card_le_card_of_injOn (fun n ↦ n-1)
    · intro n hn
      obtain ⟨hpos,hN,hpair⟩ := hs n hn
      exact mem_filter.mpr ⟨mem_range.mpr (by change n-1 < N; omega),
        window_hits (by rwa [Nat.sub_add_cancel hpos])⟩
    · intro n hn t ht he
      have hn' := (hs n hn).1
      have ht' := (hs t ht).1
      change n-1 = t-1 at he
      omega
  have hcount : (S.card : ℝ) ≤ (N*M+2*M*P.card)/(M-1)^2 :=
    le_trans (by exact_mod_cast hs' : (S.card : ℝ) ≤ H.card)
      (few_selected_prime_factors P N (fun p h ↦ (hp p h).2) h₁)
  have hcard : (P.card : ℝ) ≤ N := by exact_mod_cast hc
  have hcost : (L:ℝ)*S.card ≤ N := by
    apply le_trans (mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg L))
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr h₁))).mpr
    calc
      _ ≤ (L:ℝ)*(N*M+2*M*N) := by gcongr
      _ = N*((12*(L:ℝ))*M/4) := by ring
      _ ≤ N*(M*M/4) := by gcongr
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 3*M-2 by linarith)]
  exact_mod_cast hcost

theorem log_width {l M u v : ℕ} (hu : 0 < u) (hv : 0 < v) (h : 2*M*u ≤ v)
    (hl : v ≤ l) : M*(l/v+1) ≤ l/u := by
  have hx : 1 ≤ l/v := Nat.div_pos hl hv
  apply (Nat.le_div_iff_mul_le hu).mpr
  calc
    _ ≤ M*(2*(l/v))*u := Nat.mul_le_mul_right u (Nat.mul_le_mul_left _ (by omega))
    _ = l/v * (2*M*u) := by ring
    _ ≤ l/v * v := Nat.mul_le_mul_left _ h
    _ ≤ l := Nat.div_mul_le_self _ _

theorem mass_log_width {a x y J L M : ℕ}
    (hM : Real.exp (128*L) ≤ (M : ℝ)) (hxy : M*(x+1) ≤ y)
    (he : a = 16^x) (hj : J+x = y) :
    12*(L:ℝ) ≤ ((3 * Real.log 2) / 8) *
      ((Real.log (Real.log a + ((J : ℝ)+1)*Real.log 16) -
        Real.log (Real.log a + Real.log 16)) / Real.log 16) := by
  have hlog : Real.log a = (x:ℝ)*Real.log 16 := by
    rw [he]; push_cast; rw [Real.log_pow]
  have hj' : (J:ℝ)+x = y := by exact_mod_cast hj
  have hxy' : (M:ℝ)*(x+1) ≤ y := by exact_mod_cast hxy
  have h₀ : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have h₂ : Real.log 16 = 4*Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  have ha : 0 < Real.log a + Real.log 16 := by rw [hlog]; positivity
  have hb : 0 < Real.log a + ((J:ℝ)+1)*Real.log 16 := by rw [hlog]; positivity
  have h₁ : 128*(L:ℝ) ≤ Real.log (Real.log a + ((J:ℝ)+1)*Real.log 16) -
      Real.log (Real.log a + Real.log 16) := by
    rw [← Real.log_div hb.ne' ha.ne']
    refine (Real.le_log_iff_exp_le (div_pos hb ha)).mpr (le_trans hM ?_)
    apply (le_div_iff₀ ha).mpr
    rw [hlog]
    calc
      _ = ((M:ℝ)*(x+1))*Real.log 16 := by ring
      _ ≤ (((J:ℝ)+x)+1)*Real.log 16 := mul_le_mul_of_nonneg_right
        (by linarith) h₀.le
      _ = _ := by ring
  rw [← mul_div_assoc]
  apply (le_div_iff₀ h₀).mpr
  have hbound := mul_le_mul_of_nonneg_left h₁ h₀.le
  rw [h₂] at hbound ⊢
  linarith

/-- Each prescribed upper bucket admits a fixed lower bucket where almost all
inputs have two distinct prime divisors. The upper bucket may be 1 (giving
prime scales as high as 16^floor(log₁₆ N)). -/
theorem prepare_window (L u : ℕ) (hl : 0 < L) (hu : 0 < u) :
    ∃ v : ℕ, 2*u ≤ v ∧ ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      ∀ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ n ≤ N ∧
        ¬PairIn n (bucket N v) (bucket N u)) → L*S.card ≤ N := by
  obtain ⟨M,hM⟩ := exists_nat_gt (Real.exp (128*L))
  have hm : (0:ℝ) < M := (Real.exp_pos _).trans hM
  have hm' : 0 < M := by exact_mod_cast hm
  let v := 2*M*u
  have hv : 0 < v := by unfold v; positivity
  have huv : 2*u ≤ v := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.mp eventually_wide_log_lower
  refine ⟨v,huv,16^((t+1)*v),fun N hN S hs ↦ ?_⟩
  have hN' : 0 < N := (pow_pos (by decide : 0 < 16) _).trans_le hN
  have hh : (t+1)*v ≤ Nat.log 16 N := Nat.le_log_of_pow_le (by decide) hN
  let x := Nat.log 16 N/v
  let y := Nat.log 16 N/u
  have hxy : x ≤ y := Nat.div_le_div_left (by omega : u ≤ v) hu
  have hx : t ≤ bucket N v := le_trans (Nat.le_succ t) (bucket_growth hv hN).le
  have hx' : M*(x+1) ≤ y := log_width hu hv (le_refl _)
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hh)
  have hj : y-x+x = y := Nat.sub_add_cancel hxy
  have hy : 16^(y-x)*bucket N v = bucket N u := by
    change 16^(y-x)*16^x = 16^y
    rw [← pow_add, hj]
  apply window_exception hl (bucket_le u hN') _ S hs
  rw [← hy]
  exact (mass_log_width hM.le hx' rfl hj).trans (ht (bucket N v) hx (y-x))

end PowerfreeShell

namespace PowerfreeShell
open Finset

theorem simple_of_high {n L r : ℕ} (hb : SquareBound L n) (hr : r.Prime)
    (hd : r ∣ n) (hl : L < r) : Simple n r := ⟨hr,hd,fun hh ↦ hl.not_ge (hb r hh)⟩

/-- Two distinct high labels and the absence of high close pairs suffice:
the high labels used to witness existence need not be the leading two. -/
theorem top_pair {L n A B E : ℕ} (hn : 0 < n) (hb : SquareBound L n)
    (hL : L^3 ≤ A) (he : 0 < E)
    (hin : PairIn n A B) (hfar : Far n A E 1) :
    ∃ q b : ℕ, Simple n q ∧ Simple n b ∧ A < b ∧ b < q ∧ Capped n q E := by
  obtain ⟨r,t,hr,ht,hrn,htn,har,hat,_,_,hrt⟩ := hin
  have hpf {p : ℕ} (hpr : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpr,hd,hn.ne'⟩
  have hne : n.primeFactors.Nonempty := ⟨r,hpf hr hrn⟩
  let q := n.primeFactors.max' hne
  have hmax {p : ℕ} (hpr : p.Prime) (hd : p ∣ n) : p ≤ q :=
    le_max' n.primeFactors p (hpf hpr hd)
  obtain ⟨hq,hqn,_⟩ := Nat.mem_primeFactors.mp (max'_mem n.primeFactors hne)
  have hsmall : ∃ b, Nat.Prime b ∧ b ∣ n ∧ A < b ∧ b < q := by
    rcases lt_or_gt_of_ne hrt with h|h
    · exact ⟨r,hr,hrn,har,h.trans_le (hmax ht htn)⟩
    exact ⟨t,ht,htn,hat,h.trans_le (hmax hr hrn)⟩
  obtain ⟨b,hbp,hbn,hab,hbq⟩ := hsmall
  have hla : L ≤ A := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hL
  have haq := hab.trans hbq
  have hgap {v : ℕ} (hv : v.Prime) (hvn : v ∣ n) (hav : A < v) (hvq : v < q) :
      E*v ≤ q := by
    have h := hfar v q hv hq hvn hqn hav haq hvq.ne 1 1 (by decide) (by decide)
      (by decide) (by decide)
    simp only [pow_one] at h
    exact h.resolve_right (fun hh ↦ hvq.not_ge ((Nat.le_mul_of_pos_left q he).trans hh))
  have hall : E*A ≤ q := (Nat.mul_le_mul_left E hab.le).trans (hgap hbp hbn hab hbq)
  refine ⟨q,b,simple_of_high hb hq hqn (hla.trans_lt haq),
    simple_of_high hb hbp hbn (hla.trans_lt hab),hab,hbq,?_⟩
  intro v j hv hj hd hvq
  by_cases h : j = 1
  · rw [h,pow_one] at hd ⊢
    rcases le_or_gt v A with h'|h'
    · exact (Nat.mul_le_mul_left _ h').trans hall
    exact hgap hv hd h' ((hmax hv hd).lt_of_ne hvq)
  exact (Nat.mul_le_mul_left E
    ((powered_block_le hn hb hv (show 2 ≤ j by omega) hd).trans hL)).trans hall

/-- The separation and marker conditions follow from an elementary
hierarchy of integer powers; none of these labels is fixed in advance. -/
theorem expose_pair {p : Budget} {K L n A B E U M W d : ℕ}
    (hn : 0 < n) (hb : SquareBound L n) (hL : L^3 ≤ A) (he : 0 < E) (hea : E ≤ A)
    (h₁ : PairIn n A B) (hf₁ : Far n A E 1)
    (h₂ : PairIn n M U) (hf₂ : Far n M W K)
    (hlw : L < W) (hwm : W ≤ M) (hmu : M ≤ U) (hue : U^2 ≤ E)
    (hcover : W*p.N ≤ M^K) (hz : 27 ≤ p.Z) (hg : p.G ≤ p.Z)
    (hz₄ : p.Z^4 ≤ W) (h₂k : 2^(2*K) ≤ W)
    (hd : d.Prime) (hed : E ≤ d) (hds : d^2 ∣ s n) :
    Exposed p K E n := by
  obtain ⟨q,b,hq,hbp,hab,hbq,hcap⟩ := top_pair hn hb hL he h₁ hf₁
  obtain ⟨r,t,hr,ht,hrn,htn,hmr,hmt,hru,htu,hrt⟩ := h₂
  have hzz : 0 < p.Z := p.hZ
  have hz₂ : p.Z^2 ≤ W := (Nat.pow_le_pow_right hzz (by decide : 2 ≤ 4)).trans hz₄
  have hz₁ : p.Z ≤ W := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hz₂
  have hs : p.Z^2*2^K ≤ W := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have ht' : ((2:ℕ)^K)^2 ≤ W := by rw [← pow_mul, Nat.mul_comm K 2]; exact h₂k
    rw [mul_pow, ← pow_mul]
    exact (Nat.mul_le_mul hz₄ ht').trans (sq W).symm.le
  have hu : W ≤ U := hwm.trans hmu
  have hlow : 6*p.Z ≤ U :=
    (Nat.mul_le_mul_right _ (show 6 ≤ p.Z by omega)).trans
      ((sq _).symm.le.trans (hz₂.trans hu))
  have hhigh : 2*p.G*p.Z ≤ U := by
    calc
      _ ≤ p.Z*p.Z*p.Z :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : 2 ≤ p.Z) hg)
      _ = p.Z^3 := by ring
      _ ≤ p.Z^4 := Nat.pow_le_pow_right hzz (by decide)
      _ ≤ U := hz₄.trans hu
  have hmark {v : ℕ} (hv : v.Prime) (hvn : v ∣ n) (hmv : M < v) (hvu : v ≤ U) :
      Marker p.N p.G p.Z K E n d v := by
    refine ⟨simple_of_high hb hv hvn (hlw.trans (hwm.trans_lt hmv)),by omega,?_,?_,?_⟩
    · exact (Nat.mul_le_mul hlow hvu).trans ((sq _).symm.le.trans hue)
    · exact (Nat.mul_le_mul hhigh hvu).trans ((sq _).symm.le.trans (hue.trans hed))
    · have hx : 2^K*p.Z ≤ W := by
        rw [Nat.mul_comm]
        exact (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans hs
      exact (Nat.mul_le_mul_right _ hx).trans
        (hcover.trans (Nat.pow_le_pow_left hmv.le _))
  refine ⟨q,b,d,r,t,hq,hbp,(hea.trans hab.le),hbq,hcap,hd,hds,
    hmark hr hrn hmr hru,hmark ht htn hmt htu,?_⟩
  intro i j hi hiK hj hjK
  exact (hf₂ r t hr ht hrn htn hmr hmt hrt i j hi hiK hj hjK).imp
    (fun h ↦ (Nat.mul_le_mul_right _ hs).trans h)
    (fun h ↦ (Nat.mul_le_mul_right _ hs).trans h)

/-- Witnesses from the two finite-window and two close-pair estimates. -/
def Survey (N a w u v D n : ℕ) : Prop :=
  PairIn n (bucket N a) (bucket N 1) ∧
  Far n (bucket N a) (bucket N w) 1 ∧
  PairIn n (bucket N v) (bucket N u) ∧
  Far n (bucket N v) (bucket N D) (2*v+1)

structure Indices (a w u v D : ℕ) : Prop where
  pos : 0 < a
  high : 4*a ≤ w
  band : 2*w ≤ u
  low : u ≤ v
  last : v ≤ D

def surveyStart (L v D : ℕ) : ℕ :=
  16^((1 + L^3 + 2^(2*(2*v+1))) * D)

theorem survey_start {L a w u v D N : ℕ} (hi : Indices a w u v D)
    (hN : surveyStart L v D ≤ N) :
    16^v ≤ N ∧ 16^D ≤ N ∧ L^3 < bucket N D ∧ 2^(2*(2*v+1)) ≤ bucket N D := by
  obtain ⟨ha,hw,hu,hv,hd⟩ := hi
  have hd' : 0 < D := by omega
  have hh := bucket_growth hd' hN
  have hdN : 16^D ≤ N := le_trans (Nat.pow_le_pow_right (by decide : 0 < 16)
    (Nat.le_mul_of_pos_left _ (show 0 < 1+L^3+2^(2*(2*v+1)) by positivity))) hN
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 16) hd).trans hdN,hdN,lt_of_le_of_lt ((Nat.le_add_left _ _).trans
    (Nat.le_add_right _ _)) hh,(Nat.le_add_left _ _).trans hh.le⟩

/-- Passage from two prime windows and the two separation events to
the literal hypotheses of the shell counting lemma. -/
theorem survey_exposes {L a w u v D N n d : ℕ} {p : Budget}
    (hi : Indices a w u v D) (hN : surveyStart L v D ≤ N)
    (hprep : Prepared p N (2*v+1) L (8*D))
    (hn : 0 < n) (hb : SquareBound L n) (hs : Survey N a w u v D n)
    (hd : d.Prime) (hed : bucket N w ≤ d) (hds : d^2 ∣ s n) :
    Exposed p (2*v+1) (bucket N w) n := by
  obtain ⟨hvN, hdN,hLW,h2k⟩ := survey_start hi hN
  obtain ⟨ha,hw,hu,hv,hD⟩ := hi
  have hwp : 0 < w := by omega
  have hup : 0 < u := by omega
  have hvp : 0 < v := by omega
  have hDp : 0 < D := by omega
  have h₄ : p.Z^4 ≤ bucket N D := by
    apply (Nat.pow_le_pow_iff_left (show 2*D ≠ 0 by omega)).mp
    rw [← pow_mul,show 4*(2*D)=8*D by ring]
    exact hprep.upper.trans (bucket_cover hDp hdN)
  have hcov : bucket N D * p.N ≤ (bucket N v)^(2*v+1) := by
    rw [hprep.size,pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul (bucket_cover hvp hvN) (bucket_mono hvp hD)
  have hA : L^3 ≤ bucket N a := hLW.le.trans (bucket_mono ha (by omega : a ≤ D))
  have hW : L < bucket N D := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans_lt hLW
  exact expose_pair hn hb hA (bucket_pos _ _) (bucket_mono ha (by omega))
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hW (bucket_mono hvp hD)
    (bucket_mono hup hv) (bucket_mul hwp hu) hcov
    (hprep.lower.trans hprep.mono) hprep.mono h₄ h2k hd hed hds

/-- The leading simple prime also certifies the size bound needed to
attach a prime-square arithmetic-progression estimate. -/
theorem survey_head {L a w u v D N n : ℕ} (hi : Indices a w u v D)
    (hN : surveyStart L v D ≤ N)
    (hn : 0 < n) (hb : SquareBound L n) (hs : Survey N a w u v D n) :
    ∃ q : ℕ, Simple n q ∧ bucket N a < q ∧ (bucket N w)^4 < q := by
  have hLW := (survey_start hi hN).2.2.1
  obtain ⟨ha,hw,hu,hv,hD⟩ := hi
  have hA : L^3 ≤ bucket N a := hLW.le.trans (bucket_mono ha (by omega : a ≤ D))
  obtain ⟨q,b,hq,_,hab,hbq,_⟩ :=
    top_pair hn hb hA (bucket_pos _ _) hs.1 hs.2.1
  exact ⟨q,hq,hab.trans hbq,(bucket_mul ha hw).trans_lt (hab.trans hbq)⟩

/-- Unit-coordinate shell-loss budget. -/
def Rare (L N c : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ n ≤ N ∧ ¬P n) → L*S.card ≤ c*N

theorem Rare.and {L N c d : ℕ} {P Q : ℕ → Prop}
    (hp : Rare L N c P) (hq : Rare L N d Q) : Rare L N (c+d) (fun n ↦ P n ∧ Q n) := by
  classical
  intro S hS
  have h₁ : L*(S.filter fun n ↦ ¬P n).card ≤ c*N := by
    apply hp
    intro n hn
    obtain ⟨hs,hnot⟩ := mem_filter.mp hn
    exact ⟨(hS n hs).1,(hS n hs).2.1,hnot⟩
  have h₂ : L*(S.filter P).card ≤ d*N := by
    apply hq
    intro n hn
    obtain ⟨hs,h⟩ := mem_filter.mp hn
    exact ⟨(hS n hs).1,(hS n hs).2.1,fun hh ↦ (hS n hs).2.2 ⟨h,hh⟩⟩
  rw [← card_filter_add_card_filter_not P, Nat.mul_add, Nat.add_comm, Nat.add_mul]
  exact Nat.add_le_add h₁ h₂

theorem rare_far {v w K L : ℕ} (hv : 0 < v) (hw : 0 < w) (hl : 0 < L)
    (hbudget : 384*K^2*v^2*L ≤ w) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → Rare L N 1 (fun n ↦ Far n (bucket N v) (bucket N w) K) := by
  obtain ⟨N₀,hN⟩ := Filter.eventually_atTop.mp
    (PowerfreePairs.eventually_bucket_far hv hw hl hbudget)
  refine ⟨N₀,fun N hn S hs ↦ ?_⟩
  let f : ℕ → ℕ := fun n ↦ n-1
  have hi : Set.InjOn f ↑S := by
    intro x hx y hy he
    have hx' := (hs x hx).1
    have hy' := (hs y hy).1
    unfold f at he
    omega
  have he : S.image f ⊆ range N := by
    intro x hx
    obtain ⟨n,hn',rfl⟩ := mem_image.mp hx
    obtain ⟨h₀,h₁,_⟩ := hs n hn'
    exact mem_range.mpr (by unfold f; omega)
  have hfar : ∀ n ∈ S.image f, ¬PowerfreePairs.far (n+1)
      (PowerfreePairs.bucket N v) (PowerfreePairs.bucket N w) K := by
    intro x hx
    obtain ⟨n,hn',rfl⟩ := mem_image.mp hx
    rw [show f n + 1 = n from Nat.sub_add_cancel (hs n hn').1]
    exact (hs n hn').2.2
  have h := hN N hn _ he hfar
  rw [card_image_of_injOn hi] at h
  rw [Nat.one_mul]
  exact_mod_cast h

theorem rare_simple {L N a : ℕ} (hl : 0 < L) (hb : 2*L ≤ bucket N a)
    (hp : Rare (2*L) N 1 (fun n ↦ PairIn n (bucket N a) (bucket N 1))) :
    Rare L N 1 (fun n ↦ ∃ q, Simple n q ∧ bucket N a < q) := by
  have hsq : Rare (2*L) N 1 (SquareBound (2*L)) := by
    intro S hs
    exact (Nat.mul_le_mul_left _ (square_discard (by omega) S hs)).trans
      ((Nat.mul_div_le _ _).trans (Nat.one_mul _).symm.le)
  intro S hs
  have h : (2*L)*S.card ≤ (1+1)*N := by
    apply (hp.and hsq)
    intro n hn
    obtain ⟨h₀,h₁,h₂⟩ := hs n hn
    refine ⟨h₀,h₁,?_⟩
    rintro ⟨⟨q,_,hq,_,hqn,_,ha,_⟩,hsq'⟩
    exact h₂ ⟨q,simple_of_high hsq' hq hqn (hb.trans_lt ha),ha⟩
  rw [Nat.mul_assoc] at h
  omega

theorem choose_survey (L : ℕ) (hl : 0 < L) :
    ∃ a w u v D : ℕ, Indices a w u v D ∧ ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      Rare L N 1 (fun n ↦ ∃ q, Simple n q ∧ bucket N a < q) ∧
      Rare L N 4 (Survey N a w u v D) := by
  obtain ⟨a,ha,N₁,h₁⟩ := prepare_window (2*L) 1 (by omega) (by decide)
  let w := 4*a + 384*1^2*a^2*L
  let u := 2*w
  have hw : 4*a ≤ w := Nat.le_add_right _ _
  have hw' : 0 < w := by omega
  have hu : 0 < u := by unfold u; omega
  obtain ⟨v,hv,N₂,h₂⟩ := prepare_window L u hl hu
  have hv' : 0 < v := by omega
  let D := v + 384*(2*v+1)^2*v^2*L
  have hD : v ≤ D := Nat.le_add_right _ _
  have hD' := hv'.trans_le hD
  obtain ⟨N₃,h₃⟩ := rare_far (v := a) (K := 1) (by omega) hw' hl
    (Nat.le_add_left _ _)
  obtain ⟨N₄,h₄⟩ := rare_far (v := v) (K := 2*v+1) hv' hD' hl
    (Nat.le_add_left _ _)
  refine ⟨a,w,u,v,D,⟨by omega,hw,le_refl _,by omega,hD⟩,
    N₁+N₂+N₃+N₄+16^((2*L)*a),fun N hn ↦ ?_⟩
  have hn' : N₁+N₂+N₃+N₄ ≤ N := (Nat.le_add_right _ _).trans hn
  have hp : Rare (2*L) N 1 (fun n ↦ PairIn n (bucket N a) (bucket N 1)) := by
    simpa [Rare] using h₁ N (by omega)
  have hq : Rare L N 1 (fun n ↦ PairIn n (bucket N a) (bucket N 1)) := by
    intro S hs
    exact (Nat.mul_le_mul_right _ (show L ≤ 2*L by omega)).trans (hp _ hs)
  have hr : Rare L N 1 (fun n ↦ PairIn n (bucket N v) (bucket N u)) := by
    simpa [Rare] using h₂ N (by omega)
  exact ⟨rare_simple hl (bucket_growth (by omega : 0 < a)
    (show 16^((2*L)*a) ≤ N by omega)).le hp,
      hq.and ((h₃ N (by omega)).and (hr.and (h₄ N (by omega))))⟩

/-- All large prime-square divisors of the proper-divisor sum are covered.
The same window also gives a simple prime above the intermediate AP threshold. -/
theorem large_square_windows (L : ℕ) (hl : 0 < L) :
    ∃ a w : ℕ, 0 < a ∧ 4*a ≤ w ∧ ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      (∀ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ n ≤ N ∧
        ¬∃ q : ℕ, Simple n q ∧ bucket N a < q) → L*S.card ≤ N) ∧
      (∀ S : Finset ℕ, (∀ n ∈ S, n ∈ Ico (N/2) N ∧
        ∃ d : ℕ, d.Prime ∧ bucket N w ≤ d ∧ d^2 ∣ s n) → L*S.card ≤ 11*N) := by
  classical
  obtain ⟨a,w,u,v,D,hi,N₁,h₁⟩ := choose_survey L hl
  have hd : 0 < D := by
    obtain ⟨ha,hw,hu,hv,hD⟩ := hi
    omega
  obtain ⟨N₂,h₂⟩ := prepared_profiles (2*v+1) L (8*D) hl (by omega)
  refine ⟨a,w,hi.pos,hi.high,N₁+N₂+surveyStart L v D,fun N hN ↦ ?_⟩
  obtain ⟨hsim,hsv⟩ := h₁ N (by omega)
  obtain ⟨p,hp,hshell⟩ := h₂ N (by omega)
  constructor
  · intro S hs
    simpa using hsim S hs
  intro S hS
  have hn : 1 < N := hp.size ▸ p.hN
  have hg : L * (S.filter (Survey N a w u v D)).card ≤ 7*N := by
    apply hshell
    intro n hn'
    obtain ⟨h,hs⟩ := mem_filter.mp hn'
    obtain ⟨hx,d,hpr,hdw,hds⟩ := hS n h
    have hpos := (mem_Ico.mp hx).1
    refine ⟨hx,fun hb _ ↦ ⟨bucket N w,?_⟩⟩
    exact survey_exposes hi (by omega) hp (by omega) hb hs hpr hdw hds
  have hb : L * (S.filter fun n ↦ ¬Survey N a w u v D n).card ≤ 4*N := by
    apply hsv
    intro n hn'
    obtain ⟨h,hs⟩ := mem_filter.mp hn'
    obtain ⟨h₀,h₁'⟩ := mem_Ico.mp (hS n h).1
    exact ⟨by omega,h₁'.le,hs⟩
  rw [← card_filter_add_card_filter_not (Survey N a w u v D),Nat.mul_add]
  omega

theorem intermediate_atom {n N a p q : ℕ} (hn : n ≤ N) (hq : Simple n q)
    (ha : bucket N a < q) (h₁ : ¬p^2 ∣ n) (h₂ : p^2 ∣ s n) :
    ∃ C : ℕ, n = q*C ∧ C ≤ N/bucket N a ∧ ¬ p^2 ∣ C ∧
      s n = q*s C + (s C+C) ∧ p^2 ∣ q*s C + (s C+C) := by
  obtain ⟨C,hC⟩ := hq.2.1
  have hh : s n = q*s C + (s C+C) := by
    rw [hC, prime_step hq.1 (hq.coprime hC), total_eq]
  refine ⟨C,hC,(Nat.le_div_iff_mul_le (bucket_pos N a)).mpr ?_,?_,hh,hh ▸ h₂⟩
  · rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right C ha.le).trans (hC ▸ hn)
  · intro hp
    exact h₁ (hp.trans (hC ▸ dvd_mul_left C q))


end PowerfreeShell

open Filter
open scoped Topology
open ArithmeticFunction ArithmeticFunction.vonMangoldt

/-- The reciprocal primes in any unit class have divergent sum. -/
theorem apPrimeReciprocal_notSummable {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ ↦ if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0) := by
  intro H
  let F : ℝ → ℕ → ℝ := fun x n ↦ (x - 1) * (residueClass a n / (n : ℝ) ^ x)
  let b : ℕ → ℝ := fun n ↦
    (if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0) +
    (if n.Prime then 0 else residueClass a n) / n
  have hs : Summable b := H.add (summable_residueClass_non_primes_div a)
  have hp (n : ℕ) : Tendsto (fun x ↦ F x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [F]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h : ContinuousAt (fun x : ℝ ↦ F x n) 1 := by
      dsimp [F]
      fun_prop (disch := positivity)
    simpa [F] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hb : ∀ᶠ x in 𝓝[>] (1 : ℝ), ∀ n, ‖F x n‖ ≤ b n := by
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx n
    have ht : 0 < x - 1 := sub_pos.mpr hx.1
    dsimp only [F, b]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (div_nonneg
      (residueClass_nonneg a n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)))]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    by_cases hpr : n.Prime
    · by_cases he : (n : ZMod q) = a
      · simp only [hpr, he, and_self, if_true, zero_div, add_zero]
        rw [show residueClass a n = Real.log n by
          simp [residueClass, Set.indicator, he, vonMangoldt_apply_prime hpr]]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (Real.rpow_pos_of_pos hn' x)).mpr
        rw [mul_comm (x - 1)]
        refine ((le_div_iff₀ ht).mp (Real.log_le_rpow_div hn'.le ht)).trans ?_
        rw [Real.rpow_sub hn', Real.rpow_one]
        exact le_of_eq (by ring)
      · simp [hpr, he, residueClass, Set.indicator]
    · simp only [hpr, false_and, if_false, zero_add]
      apply le_trans (mul_le_of_le_one_left
        (div_nonneg (residueClass_nonneg a n) (Real.rpow_nonneg hn'.le x))
        (show x - 1 ≤ 1 by linarith [hx.2]))
      refine div_le_div_of_nonneg_left (residueClass_nonneg a n) hn' ?_
      conv_lhs => rw [← Real.rpow_one n]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_cast) hx.1.le
  have hlim : Tendsto (fun x ↦ ∑' n, F x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ ↦ 0) hs hp hb
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have hlimC : Tendsto (fun x : ℝ ↦ (x - 1) * C) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ ↦ x) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h.sub_const 1).mul_const C
  have hge : (q.totient : ℝ)⁻¹ ≤ (0 : ℝ) + 0 := by
    refine ge_of_tendsto (hlim.add hlimC) ?_
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx
    change _ ≤ (∑' n, F x n) + (x - 1) * C
    dsimp only [F]
    rw [tsum_mul_left]
    have h := mul_le_mul_of_nonneg_left (hC hx) (sub_pos.mpr hx.1).le
    rw [mul_sub, mul_div_cancel₀ _ (sub_pos.mpr hx.1).ne'] at h
    linarith
  have hpos : 0 < (q.totient : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)))
  linarith

namespace PowerfreeFixed
open Filter Finset Real PowerfreeMoments
noncomputable section

def ap (d p : ℕ) : Prop := p.Prime ∧ d ∣ p+1

instance (d : ℕ) : DecidablePred (ap d) := fun p => by unfold ap; infer_instance

theorem ap_divergent {d : ℕ} (hd : 0 < d) :
    ¬ Summable (fun p : ℕ => if ap d p then (p : ℝ)⁻¹ else 0) := by
  let : NeZero d := ⟨hd.ne'⟩
  have he (p : ℕ) : (p : ZMod d) = -1 ↔ d ∣ p+1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one]
    exact eq_neg_iff_add_eq_zero
  simpa only [ap, he, one_div] using
    apPrimeReciprocal_notSummable (q := d) (a := (-1 : ZMod d)) isUnit_one.neg

/-- Arbitrarily large finite reciprocal mass after a fixed cutoff. -/
theorem mass_after_cutoff {d : ℕ} (hd : 0 < d) (R : ℕ) (m : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, R < p ∧ ap d p) ∧ m < primeMass S := by
  classical
  by_contra! h
  apply ap_divergent hd
  let f : ℕ → ℝ := fun p => if ap d p then (p : ℝ)⁻¹ else 0
  let c : ℝ := ∑ p ∈ range (R+1), f p
  have hf : ∀ p, 0 ≤ f p := fun p => by dsimp [f]; split_ifs <;> positivity
  apply summable_of_sum_le (c := m+c) hf
  intro T
  let S := T.filter (fun p => R < p ∧ ap d p)
  have hs : (∑ p ∈ S, f p) = primeMass S := by
    simp only [primeMass, f]
    exact sum_congr rfl (fun p hp => if_pos (mem_filter.mp hp).2.2)
  have hS : ∀ p ∈ S, R < p ∧ ap d p := fun p hp => (mem_filter.mp hp).2
  have ht : (∑ p ∈ T, f p) = (∑ p ∈ S, f p) + (∑ p ∈ T.filter (fun p => p ≤ R), f p) := by
    have hHi : (∑ p ∈ S, f p) = ∑ p ∈ T, if R < p ∧ ap d p then f p else 0 := sum_filter _ _
    have hLo : (∑ p ∈ T.filter (fun p => p ≤ R), f p) = ∑ p ∈ T, if p ≤ R then f p else 0 := sum_filter _ _
    rw [hHi, hLo, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    by_cases ha : R < p
    · have ho : ¬p ≤ R := not_le.mpr ha
      by_cases hb : ap d p <;> simp [f,ha,hb,ho]
    · have hlo : p ≤ R := not_lt.mp ha
      simp [ha,hlo]
  rw [ht, hs]
  exact add_le_add (h S hS) (sum_le_sum_of_subset_of_nonneg
    (fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)) (fun p _ _ => hf p))
private theorem square_tail_aux {B P : ℕ} (hB : 0 < B) (hBP : B ≤ P) :
    (∑ q ∈ Icc (B+1) P, ((q : ℝ)^2)⁻¹) ≤ (B : ℝ)⁻¹ - (P : ℝ)⁻¹ := by
  induction P, hBP using Nat.le_induction with
  | base =>
    have he : Icc (B+1) B = ∅ := Finset.Icc_eq_empty (by omega)
    simp
  | succ P hP ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hP' : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    have hstep : (((P+1 : ℕ) : ℝ)^2)⁻¹ ≤ (P : ℝ)⁻¹ - (((P+1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      have hpos : 0 < (P : ℝ)+1 := by positivity
      rw [inv_sub_inv hP'.ne' hpos.ne']
      have H : (P : ℝ) * ((P : ℝ) + 1) ≤ ((P : ℝ) + 1)^2 := by nlinarith
      simpa only [add_sub_cancel_left, one_div] using inv_anti₀ (mul_pos hP' hpos) H
    linarith

private theorem square_tail {B P : ℕ} (hB : 0 < B) :
    (∑ q ∈ Icc (B+1) P, ((q : ℝ)^2)⁻¹) ≤ (B : ℝ)⁻¹ := by
  by_cases h : B ≤ P
  · exact (square_tail_aux hB h).trans (sub_le_self _ (by positivity))
  · have he : Icc (B+1) P = ∅ := Finset.Icc_eq_empty (by omega)
    rw [he,sum_empty]
    positivity


/-- Every fixed divisor d divides p+1 for a simple prime p of almost
every integer n, with a bound uniform in the eventual finite prefix. -/
theorem eventually_simple_ap {d L : ℕ} (hd : 0 < d) (hL : 0 < L) :
    ∀ᶠ N : ℕ in atTop, ∀ E : Finset ℕ, E ⊆ range N →
      (∀ n ∈ E, ¬ ∃ q : ℕ, ap d q ∧ q ∣ n+1 ∧ ¬ q^2 ∣ n+1) →
      (L : ℝ) * E.card ≤ N := by
  classical
  let R := 2*L
  obtain ⟨S,hS,hM⟩ := mass_after_cutoff hd R (4 * (L : ℝ))
  let M := primeMass S
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hM0 : 0 < M := by change 4*(L : ℝ) < M at hM; linarith
  have hR : 0 < R := by dsimp [R]; omega
  filter_upwards [eventually_ge_atTop (2*S.card)] with N hN E hE hF
  let T₀ := (range N).filter (fun n => hits S n ≤ 0)
  let T₂ := S.biUnion (fun p => (range N).filter fun n => p^2 ∣ n+1)
  have hsub : E ⊆ T₀ ∪ T₂ := by
    intro n hn
    have hbad := hF n hn
    by_cases hp : ∃ p ∈ S, p ∣ n+1
    · obtain ⟨p,hpS,hpn⟩ := hp
      have hpq : p^2 ∣ n+1 := by by_contra h; exact hbad ⟨p,(hS p hpS).2,hpn,h⟩
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨p,hpS,mem_filter.mpr ⟨hE hn,hpq⟩⟩))
    · have hz : hits S n = 0 :=
        sum_eq_zero (fun p hpm => if_neg (fun h => hp ⟨p,hpm,h⟩))
      exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hE hn,hz.le⟩))
  have hT₀ : (T₀.card : ℝ) ≤ 2*(N : ℝ)/M := by
    have hh := few_selected_prime_factors S N (fun p hp => (hS p hp).2.1) hM0
    change (T₀.card : ℝ) ≤ ((N : ℝ)*M+2*M*S.card)/(M-0)^2 at hh
    simp only [sub_zero] at hh
    refine hh.trans ?_
    have hnR : (2 : ℝ)*S.card ≤ N := by exact_mod_cast hN
    calc
      _ ≤ ((N : ℝ)*M+(N : ℝ)*M)/M^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        have h := mul_le_mul_of_nonneg_left hnR hM0.le
        nlinarith
      _ = _ := by field_simp; ring
  have hT₂ : (T₂.card : ℝ) ≤ (N : ℝ)/R := by
    have hc : T₂.card ≤ ∑ p ∈ S, (N / p^2 : ℕ) := by
      refine card_biUnion_le.trans_eq ?_
      exact sum_congr rfl (fun p _ => Nat.card_multiples N (p^2))
    calc
      _ ≤ ∑ p ∈ S, ((N / p^2 : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ ∑ p ∈ S, (N : ℝ) * ((p : ℝ)^2)⁻¹ := by
        refine sum_le_sum fun p hp => ?_
        have hh : ((N / p^2 : ℕ) : ℝ) ≤ (N : ℝ) / ((p^2 : ℕ) : ℝ) := Nat.cast_div_le
        push_cast at hh
        exact hh.trans_eq (div_eq_mul_inv _ _)
      _ ≤ _ := by
        rw [← mul_sum, div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        let H := S.sup id
        have hS' : S ⊆ Icc (R+1) H := by
          intro p hp
          exact mem_Icc.mpr ⟨(hS p hp).1,le_sup (f := id) hp⟩
        exact (sum_le_sum_of_subset_of_nonneg hS' (fun p _ _ => by positivity)).trans
          (square_tail (P := H) hR)
  have hb : (E.card : ℝ) ≤ (T₀.card : ℝ) + (T₂.card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le T₀ T₂)
  have hA : (2*L : ℝ)*(T₀.card : ℝ) ≤ N := by
    have h := (le_div_iff₀ hM0).mp hT₀
    have h' := mul_le_mul_of_nonneg_left hM.le (Nat.cast_nonneg (α:=ℝ) T₀.card)
    nlinarith
  have hB : (2*L : ℝ)*(T₂.card : ℝ) ≤ N := by
    have h := (le_div_iff₀ (by exact_mod_cast hR : (0:ℝ)<R)).mp hT₂
    push_cast [R] at h
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hb hL'.le]

end
end PowerfreeFixed

namespace PowerfreeShell
open Finset

/-- Dyadic shell control yields a global count bound with a fixed
small-input error. No asymptotic interchange is needed. -/
theorem dyadic_recursion_bound (F : ℕ → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (N₀ : ℕ) (hsmall : ∀ N < N₀, F N ≤ N₀)
    (hzero : F 0 ≤ N₀)
    (hstep : ∀ N ≥ N₀, F N ≤ F (N/2) + η * N) :
    ∀ N : ℕ, F N ≤ 2 * η * N + N₀ := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N < N₀
    · exact (hsmall N hN).trans (le_add_of_nonneg_left (by positivity))
    by_cases h0 : N = 0
    · simpa [h0] using hzero
    · have hhalf : N/2 < N := by omega
      have hh : ((N/2 : ℕ) : ℝ) * 2 ≤ N := by exact_mod_cast (by omega : N/2*2 ≤ N)
      have hh' := mul_le_mul_of_nonneg_left hh hη
      have hI := ih (N/2) hhalf
      have hS := hstep N (by omega)
      linarith

private theorem disjoint_range_shell (N : ℕ) :
    Disjoint (range (N/2)) (Ico (N/2) N) := by
  refine Finset.disjoint_left.mpr fun a ha hb => ?_
  exact (not_le_of_gt (mem_range.mp ha)) (mem_Ico.mp hb).1

private theorem range_eq_range_union_shell (N : ℕ) :
    range N = range (N/2) ∪ Ico (N/2) N := by
  ext n
  simp only [mem_range, mem_union, mem_Ico]
  omega

/-- The same cutoffs that bound the shell also bound cumulative bad
counts, after increasing the tolerance and taking larger N. -/
theorem cumulative_of_shell (P : ℕ → ℕ → Prop) [DecidableRel P]
    (h : ∀ ε : ℝ, 0 < ε → ∃ B N₀ : ℕ, ∀ N ≥ N₀,
      (((Ico (N/2) N).filter (P B)).card : ℝ) ≤ ε * N) :
    ∀ ε : ℝ, 0 < ε → ∃ B N₀ : ℕ, ∀ N ≥ N₀,
      (((range N).filter (P B)).card : ℝ) / N < ε := by
  intro ε hε
  obtain ⟨B, N₀, hB⟩ := h (ε/4) (by positivity)
  let F : ℕ → ℝ := fun N => (((range N).filter (P B)).card : ℝ)
  have hsmall : ∀ N < N₀, F N ≤ N₀ := by
    intro N hN
    have hb := (card_filter_le (range N) (P B)).trans (card_range N ▸ hN.le)
    dsimp [F]
    exact_mod_cast hb
  have hstep : ∀ N ≥ N₀, F N ≤ F (N/2) + (ε/4) * N := by
    intro N hN
    have hcount : F N = F (N/2) + (((Ico (N/2) N).filter (P B)).card : ℝ) := by
      have hdisj := (disjoint_range_shell N).mono (filter_subset (P B) (range (N/2))) (filter_subset (P B) (Ico (N/2) N))
      have hcard : ((range N).filter (P B)).card =
          ((range (N/2)).filter (P B)).card + ((Ico (N/2) N).filter (P B)).card := by
        rw [range_eq_range_union_shell N, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
      dsimp [F]
      exact_mod_cast hcard
    rw [hcount]
    exact add_le_add_right (hB N hN) _
  have hbound := dyadic_recursion_bound F (show 0 ≤ ε/4 by positivity) N₀ hsmall
    (by simp [F]) hstep
  obtain ⟨M,hM⟩ := exists_nat_gt (2 * (N₀ : ℝ) / ε + 1)
  refine ⟨B, M, fun N hN => ?_⟩
  have hmR : (M : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by
    have hh : 0 ≤ 2 * (N₀ : ℝ) / ε := by positivity
    linarith [hM.trans_le hmR]
  have hc : (N₀ : ℝ) < (ε/2)*N := by
    have hh : 2 * (N₀ : ℝ) / ε < N := by linarith [hM.trans_le hmR]
    have ht := (div_lt_iff₀ hε).mp hh
    linarith
  change F N / N < ε
  apply (div_lt_iff₀ hNpos).mpr
  linarith [hbound N]

end PowerfreeShell

namespace OMA.PowerfreeSmallPrimePrivate

open ArithmeticFunction OMA.S_arxiv_2106_14953

theorem dvd_sigma_of_single_prime {q n d : ℕ}
    (hq : q.Prime) (hq₁ : q ∣ n) (hq₂ : ¬ q ^ 2 ∣ n) (hd : d ∣ q + 1) :
    d ∣ sigma 1 n := by
  obtain ⟨m, rfl⟩ := hq₁
  have hn : ¬ q ∣ m := by
    rintro ⟨c, rfl⟩
    exact hq₂ ⟨c, by rw [pow_two, mul_assoc]⟩
  have hc : q.Coprime m := hq.coprime_iff_not_dvd.mpr hn
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  have hsig : sigma 1 q = q + 1 := by
    rw [sigma_one_apply, hq.divisors, Finset.sum_pair hq.ne_one.symm, Nat.add_comm]
  rw [hsig]
  exact dvd_mul_of_dvd_left hd _

theorem dvd_input_iff_dvd_proper_sum {n d : ℕ} (h : d ∣ sigma 1 n) :
    d ∣ n ↔ d ∣ s n := by
  have hsum : d ∣ s n + n := by
    simpa only [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, s] using h
  constructor
  · intro hn
    simpa using Nat.dvd_sub hsum hn
  · intro hs
    simpa using Nat.dvd_sub hsum hs

end OMA.PowerfreeSmallPrimePrivate

/-!
# Split the two small power-free exponents at a prime cutoff

At each fixed cutoff, only finitely many prime-power divisibility tests
need to agree. Outside that cutoff it suffices to control large prime
squares, both in the proper-divisor sum and in the input. Taking the
larger of the two tail cutoffs yields a union bound for the exceptions.
The two tail goals use exponent two for both parent exponents.
-/


namespace PowerfreeFinalBridge

open Filter Topology Finset OMA.S_arxiv_2106_14953

private theorem count_eq_card (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ({n : ℕ | n < N ∧ P n}).ncard = ((Finset.range N).filter P).card := by
  have heq : ({n : ℕ | n < N ∧ P n} : Set ℕ) =
      ↑((Finset.range N).filter P) := by
    ext n
    simp
  rw [heq, Set.ncard_coe_finset]

private theorem rate_mono {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (N : ℕ) :
    (({n : ℕ | n < N ∧ P n}).ncard : ℝ) / N ≤
      (({n : ℕ | n < N ∧ Q n}).ncard : ℝ) / N := by
  classical
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [count_eq_card, count_eq_card]
  exact_mod_cast (Finset.card_le_card (by
    intro n hn
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hr, h n hp⟩) :
    ((Finset.range N).filter P).card ≤ ((Finset.range N).filter Q).card)

private theorem rate_le_one (P : ℕ → Prop) {N : ℕ} (hN : 0 < N) :
    (({n : ℕ | n < N ∧ P n}).ncard : ℝ) / N ≤ 1 := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  apply (div_le_one hNr).2
  rw [count_eq_card]
  exact_mod_cast (show ((Finset.range N).filter P).card ≤ N from
    by simpa using Finset.card_le_card (Finset.filter_subset P (Finset.range N)))

private theorem nonzero_of_noTail {B m : ℕ}
    (h : ¬ ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ m) : m ≠ 0 := by
  intro hm
  subst m
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  exact h ⟨p, hp, by omega, dvd_zero _⟩

private theorem full_agreement {k B n : ℕ} (hk : 2 ≤ k)
    (hS : ¬ ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ ¬ (p ^ k ∣ n ↔ p ^ k ∣ s n))
    (hT : ¬ ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ s n)
    (hN : ¬ ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n) :
    Powerfree k n ↔ Powerfree k (s n) := by
  classical
  have hd (p : ℕ) (hp : p.Prime) : p ^ k ∣ n ↔ p ^ k ∣ s n := by
    by_cases hpB : p ≤ B
    · exact not_not.mp (fun hh => hS ⟨p, hp, hpB, hh⟩)
    · have hbig : B < p := lt_of_not_ge hpB
      have hn : ¬ p ^ k ∣ n :=
        fun hd => hN ⟨p, hp, hbig, (Nat.pow_dvd_pow p hk).trans hd⟩
      have hs : ¬ p ^ k ∣ s n :=
        fun hd => hT ⟨p, hp, hbig, (Nat.pow_dvd_pow p hk).trans hd⟩
      exact iff_of_false hn hs
  constructor
  · intro h
    exact ⟨nonzero_of_noTail hT, fun p hp hs => h.2 p hp ((hd p hp).2 hs)⟩
  · intro h
    exact ⟨nonzero_of_noTail hN, fun p hp hn => h.2 p hp ((hd p hp).1 hn)⟩

private theorem covered_rate {G P Q R : ℕ → Prop} {N : ℕ} (hN : 0 < N)
    (h : ∀ n, G n ∨ P n ∨ Q n ∨ R n) :
    1 ≤ (({n : ℕ | n < N ∧ G n}).ncard : ℝ) / N +
      (({n : ℕ | n < N ∧ P n}).ncard : ℝ) / N +
      (({n : ℕ | n < N ∧ Q n}).ncard : ℝ) / N +
      (({n : ℕ | n < N ∧ R n}).ncard : ℝ) / N := by
  classical
  let A := (Finset.range N).filter G
  let B := (Finset.range N).filter P
  let C := (Finset.range N).filter Q
  let D := (Finset.range N).filter R
  have hs : Finset.range N ⊆ A ∪ B ∪ C ∪ D := by
    intro n hn
    rcases h n with hg | hp | hq | hr <;>
      simp_all [A, B, C, D]
  have hA := Finset.card_le_card hs
  have hB := Finset.card_union_le (A ∪ B ∪ C) D
  have hC := Finset.card_union_le (A ∪ B) C
  have hD := Finset.card_union_le A B
  simp only [Finset.card_range] at hA
  have hn : N ≤ A.card + B.card + C.card + D.card := by omega
  have hc : (N : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) + (D.card : ℝ) := by
    exact_mod_cast hn
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hd := div_le_div_of_nonneg_right hc hNr.le
  rw [div_self hNr.ne'] at hd
  simpa only [count_eq_card, A, B, C, D, add_div] using hd

private theorem card_positive_multiples (d N : ℕ) (_hd : 0 < d) :
    ((Finset.range N).filter (fun n => 0 < n ∧ d ^ 2 ∣ n)).card ≤ (N - 1) / d ^ 2 := by
  classical
  let F := (Finset.range N).filter (fun n => 0 < n ∧ d ^ 2 ∣ n)
  have hpos (n : ℕ) (hn : n ∈ F) : 0 < n / d ^ 2 := by
    obtain ⟨_, hnpos, hdvd⟩ := Finset.mem_filter.mp hn
    have he := Nat.div_mul_cancel hdvd
    by_contra h
    have hz : n / d ^ 2 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt h)
    rw [hz, zero_mul] at he
    exact hnpos.ne' he.symm
  have hc := Finset.card_le_card_of_injOn (s := F)
    (t := Finset.range ((N - 1) / d ^ 2)) (fun n => n / d ^ 2 - 1) ?_ ?_
  · simpa [F] using hc
  · intro n hn
    have hnlt := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hq : n / d ^ 2 ≤ (N - 1) / d ^ 2 :=
      Nat.div_le_div_right (by omega)
    change n / d ^ 2 - 1 ∈ Finset.range ((N - 1) / d ^ 2)
    exact Finset.mem_range.mpr (by have := hpos n hn; omega)
  · intro n hn m hm he
    have hp := hpos n hn
    have hq := hpos m hm
    have hEq : n / d ^ 2 = m / d ^ 2 := by
      change n / d ^ 2 - 1 = m / d ^ 2 - 1 at he
      omega
    calc
      n = (n / d ^ 2) * d ^ 2 := (Nat.div_mul_cancel (Finset.mem_filter.mp hn).2.2).symm
      _ = (m / d ^ 2) * d ^ 2 := by rw [hEq]
      _ = m := Nat.div_mul_cancel (Finset.mem_filter.mp hm).2.2

private theorem inverse_square_step (a : ℕ) (ha : 0 < a) :
    (1 : ℝ) / (((a + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ) := by
  push_cast
  have hap : (0 : ℝ) < a := by exact_mod_cast ha
  have happ : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hrew : (1 : ℝ) / (a : ℝ) - 1 / ((a : ℝ) + 1) =
      1 / ((a : ℝ) * ((a : ℝ) + 1)) := by
    field_simp [hap.ne', happ.ne']; ring
  rw [hrew]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

private theorem inverse_square_sum (B K : ℕ) (hB : 0 < B) :
    ∑ i ∈ Finset.range K, (1 : ℝ) / (((B + i + 1 : ℕ) : ℝ) ^ 2) ≤
      1 / (B : ℝ) - 1 / ((B + K : ℕ) : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ (1 / (B : ℝ) - 1 / ((B + K : ℕ) : ℝ)) +
          (1 / ((B + K : ℕ) : ℝ) - 1 / ((B + K + 1 : ℕ) : ℝ)) :=
        add_le_add ih (inverse_square_step (B + K) (by omega))
      _ = _ := by
        rw [show B + K.succ = B + K + 1 by omega]
        ring

private theorem input_square_count (B N : ℕ) (hB : 0 < B) :
    (({n : ℕ | n < N ∧ ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n}).ncard : ℝ) ≤
      1 + (N : ℝ) / (B : ℝ) := by
  classical
  rw [count_eq_card]
  let F := (Finset.range N).filter (fun n => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n)
  let A : ℕ → Finset ℕ := fun i =>
    (Finset.range N).filter (fun n => 0 < n ∧ (B + i + 1) ^ 2 ∣ n)
  let C := (Finset.range N).biUnion A
  have hF : F ⊆ insert 0 C := by
    intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    obtain ⟨hr, p, hp, hpB, hd⟩ := Finset.mem_filter.mp hn
    have hnpos : 0 < n := by omega
    have hpelt : p < N :=
      lt_of_le_of_lt (Nat.le_of_dvd hnpos ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd))
        (Finset.mem_range.mp hr)
    let i := p - (B + 1)
    have hi : i ∈ Finset.range N := Finset.mem_range.mpr (by dsimp [i]; omega)
    have hep : B + i + 1 = p := by dsimp [i]; omega
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨i, hi, Finset.mem_filter.mpr ⟨hr, hnpos, ?_⟩⟩
    simpa only [hep] using hd
  have hinc := Finset.card_le_card hF
  have hC : C.card ≤ ∑ i ∈ Finset.range N, (N - 1) / (B + i + 1) ^ 2 := by
    unfold C
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
    intro i _
    exact card_positive_multiples (B + i + 1) N (by omega)
  have hn : F.card ≤ 1 + ∑ i ∈ Finset.range N, (N - 1) / (B + i + 1) ^ 2 := by
    have hin := Finset.card_insert_le 0 C
    omega
  have hn' : (F.card : ℝ) ≤
      1 + ∑ i ∈ Finset.range N, (((N - 1) / (B + i + 1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hn
  change (F.card : ℝ) ≤ _
  apply hn'.trans
  apply add_le_add_right
  calc
    _ ≤ ∑ i ∈ Finset.range N, (N : ℝ) * (1 / (((B + i + 1 : ℕ) : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum ?_
      intro i _
      rw [mul_one_div]
      apply (le_div_iff₀ (by positivity)).2
      exact_mod_cast (Nat.div_mul_le_self (N - 1) ((B + i + 1) ^ 2)).trans (Nat.sub_le N 1)
    _ = (N : ℝ) * ∑ i ∈ Finset.range N, (1 : ℝ) / (((B + i + 1 : ℕ) : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * (1 / (B : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (inverse_square_sum B N hB).trans (sub_le_self _ (by positivity))
    _ = (N : ℝ) / (B : ℝ) := mul_one_div ..

private theorem inputTail :
    ∀ ε : ℝ, 0 < ε → ∃ B N₀ : ℕ, ∀ N ≥ N₀,
      (({n : ℕ | n < N ∧ ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n}).ncard : ℝ) / N < ε := by
  intro ε hε
  obtain ⟨B, hB⟩ := exists_nat_gt ((2 : ℝ) / ε)
  have hBr : (0 : ℝ) < B := lt_trans (by positivity) hB
  have hBn : 0 < B := by exact_mod_cast hBr
  have hBsmall : (1 : ℝ) / (B : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hBr).2
    have h := (div_lt_iff₀ hε).1 hB
    linarith
  refine ⟨B, B, ?_⟩
  intro N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (hBn.trans_le hN)
  have hcele := div_le_div_of_nonneg_right (input_square_count B N hBn) hNr.le
  have hsim : (1 + (N : ℝ) / B) / N = 1 / (N : ℝ) + 1 / (B : ℝ) := by
    field_simp [hNr.ne', hBr.ne']
  rw [hsim] at hcele
  have hNB : (1 : ℝ) / (N : ℝ) ≤ 1 / (B : ℝ) :=
    one_div_le_one_div_of_le hBr (by exact_mod_cast hN)
  linarith

/-- Agreement off a density-zero set at each fixed finite prime cutoff. -/
def H1 : Prop :=
  ∀ k B : ℕ, (k = 2 ∨ k = 3) →
    Tendsto (fun N : ℕ =>
      (({n : ℕ | n < N ∧
        ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ ¬ (p ^ k ∣ n ↔ p ^ k ∣ s n)}).ncard : ℝ) / N)
      atTop (nhds 0)

/-- The large-prime-square tail in the proper-divisor sum has vanishing upper density. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B N₀ : ℕ, ∀ N ≥ N₀,
    (({n : ℕ | n < N ∧ ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ s n}).ncard : ℝ) / N < ε

theorem assemble : H1 → H2 → OMA.R_arxiv_2106_14953_R1.H1 := by
  intro hsmall hsTail k hk
  have hk' : 2 ≤ k := by rcases hk with rfl | rfl <;> omega
  let G : ℕ → Prop := fun n => Powerfree k n ↔ Powerfree k (s n)
  change Tendsto (fun N : ℕ => (({n : ℕ | n < N ∧ G n}).ncard : ℝ) / N)
    atTop (nhds 1)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    let ε : ℝ := (1 - a) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨B₂, N₂, h₂⟩ := hsTail ε hε
    obtain ⟨B₃, N₃, h₃⟩ := inputTail ε hε
    let B := max B₂ B₃
    let P : ℕ → Prop :=
      fun n => ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ ¬ (p ^ k ∣ n ↔ p ^ k ∣ s n)
    let Q : ℕ → Prop := fun n => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ s n
    let R : ℕ → Prop := fun n => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n
    have htS : ∀ᶠ N : ℕ in atTop, (({n : ℕ | n < N ∧ P n}).ncard : ℝ) / N < ε :=
      (tendsto_order.1 (hsmall k B hk)).2 ε hε
    filter_upwards [htS, eventually_ge_atTop N₂, eventually_ge_atTop N₃,
      eventually_ge_atTop (1 : ℕ)] with N hnS hn₂ hn₃ hn₁
    have hm₂ := rate_mono (P := Q)
      (Q := fun n => ∃ p : ℕ, p.Prime ∧ B₂ < p ∧ p ^ 2 ∣ s n)
      (fun _ ⟨p, hp, hb, hd⟩ =>
        ⟨p, hp, lt_of_le_of_lt (le_max_left B₂ B₃) hb, hd⟩) N
    have hm₃ := rate_mono (P := R)
      (Q := fun n => ∃ p : ℕ, p.Prime ∧ B₃ < p ∧ p ^ 2 ∣ n)
      (fun _ ⟨p, hp, hb, hd⟩ =>
        ⟨p, hp, lt_of_le_of_lt (le_max_right B₂ B₃) hb, hd⟩) N
    have h₂' := lt_of_le_of_lt hm₂ (h₂ N hn₂)
    have h₃' := lt_of_le_of_lt hm₃ (h₃ N hn₃)
    have hc : ∀ n, G n ∨ P n ∨ Q n ∨ R n := by
      classical
      intro n
      by_cases hs : P n
      · exact Or.inr (Or.inl hs)
      by_cases hT : Q n
      · exact Or.inr (Or.inr (Or.inl hT))
      by_cases hN : R n
      · exact Or.inr (Or.inr (Or.inr hN))
      exact Or.inl (full_agreement hk' hs hT hN)
    have hsum := covered_rate (N := N) (by omega) hc
    dsimp [ε] at *
    linarith
  · intro a ha
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
    exact lt_of_le_of_lt (rate_le_one G (by omega)) ha

end PowerfreeFinalBridge

namespace PowerfreeFinalBridge

open Filter Topology Finset OMA.S_arxiv_2106_14953

private theorem fixed_cutoff_count (k B L : ℕ) (hL : 0 < L) :
    ∀ᶠ N : ℕ in atTop, (L : ℝ) *
      ({n : ℕ | n < N ∧ ∃ p, p.Prime ∧ p ≤ B ∧
        ¬ (p^k ∣ n ↔ p^k ∣ s n)}).ncard ≤ N := by
  classical
  let d := B.factorial^k
  have hd : 0 < d := Nat.pow_pos (Nat.factorial_pos B)
  filter_upwards [PowerfreeFixed.eventually_simple_ap hd hL] with N hN
  let Q : ℕ → Prop := fun n => ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ ¬(p^k ∣ n ↔ p^k ∣ s n)
  let S := (range N).filter Q
  let T := S.image (fun n => n-1)
  have hS (n : ℕ) (hn : n ∈ S) : 0<n := by
    by_contra! hn0
    have h0 : n=0 := by omega
    have h := (mem_filter.mp hn).2
    subst n
    simp [Q,s] at h
  have hcard : T.card = S.card := card_image_of_injOn (by
    intro n hn m hm he
    have hn0 := hS n hn
    have hm0 := hS m hm
    change n-1 = m-1 at he
    omega)
  have hsub : T ⊆ range N := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by have := mem_range.mp (mem_filter.mp hn).1; omega)
  have hap : ∀ n ∈ T, ¬ ∃ q, PowerfreeFixed.ap d q ∧ q ∣ n+1 ∧ ¬q^2 ∣ n+1 := by
    intro n hn h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    have h0 := hS m hm
    rw [Nat.sub_add_cancel h0] at h
    obtain ⟨q,⟨hq,hqd⟩,hqm,hq2⟩ := h
    obtain ⟨p,hp,hpB,hbad⟩ := (mem_filter.mp hm).2
    have hdp : p^k ∣ d := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpB) k
    exact hbad (OMA.PowerfreeSmallPrimePrivate.dvd_input_iff_dvd_proper_sum
      (OMA.PowerfreeSmallPrimePrivate.dvd_sigma_of_single_prime hq hqm hq2 (hdp.trans hqd)))
  rw [count_eq_card]
  change (L : ℝ) * S.card ≤ N
  rw [← hcard]
  exact hN T hsub hap

theorem fixed_cutoff : H1 := by
  intro k B _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨L,hL⟩ := exists_nat_gt (1 / ε)
  have hf : (0 : ℝ) < L := (by positivity : 0 < 1/ε).trans hL
  have hL0 : 0 < L := by exact_mod_cast hf
  have hLε : 1 < (L : ℝ)*ε := (div_lt_iff₀ hε).mp hL
  filter_upwards [fixed_cutoff_count k B L hL0,eventually_ge_atTop (1 : ℕ)] with N hcount hN
  let C := ({n : ℕ | n < N ∧ ∃ p, p.Prime ∧ p ≤ B ∧
        ¬ (p^k ∣ n ↔ p^k ∣ s n)}).ncard
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  change dist ((C : ℝ)/N) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hn).mpr
  change (L : ℝ)*C ≤ N at hcount
  have h := mul_lt_mul_of_pos_right hLε hn
  nlinarith

theorem output_tail : H2 := by
  classical
  have hlarge := PowerfreeShell.large_square_windows
  have h := PowerfreeMid.shell_join PowerfreeShell.s hlarge (fun n N a p q hn hnN hq hqA hp hs => by
    obtain ⟨C,hC,hCN,hCp,_,hpd⟩ :=
      PowerfreeShell.intermediate_atom (n := n) (N := N) (a := a) (p := p) (q := q)
        hnN hq hqA hp hs
    have hC1 : 1 ≤ C := by
      by_contra hc0
      have : C = 0 := by omega
      simp [this] at hC
      omega
    exact ⟨C,hC,hC1,hCN,hCp,hpd⟩)
  let P : ℕ → ℕ → Prop := fun B n => ∃ p : ℕ, p.Prime ∧ B<p ∧ p^2 ∣ s n
  let : DecidableRel P := Classical.decRel _
  have hc : ∀ ε : ℝ, 0 < ε → ∃ B N₀ : ℕ, ∀ N ≥ N₀,
      (((Ico (N/2) N).filter (P B)).card : ℝ) ≤ ε*N := by
    intro ε hε
    obtain ⟨B,N₀,hB⟩ := h ε hε
    refine ⟨B,N₀,fun N hN => ?_⟩
    have heq : ((Ico (N/2) N).filter (P B)).card =
        PowerfreeMid.shellCount PowerfreeShell.s B N := by
      unfold PowerfreeMid.shellCount
      congr 1
    rw [heq]
    exact hB N hN
  have hcum := PowerfreeShell.cumulative_of_shell P hc
  intro ε hε
  obtain ⟨B,N₀,hB⟩ := hcum ε hε
  refine ⟨B,N₀,fun N hN => ?_⟩
  simpa [P,count_eq_card] using hB N hN

end PowerfreeFinalBridge


theorem OMA.solution : OMA.R_arxiv_2106_14953_R1.H1 :=
  PowerfreeFinalBridge.assemble PowerfreeFinalBridge.fixed_cutoff PowerfreeFinalBridge.output_tail
