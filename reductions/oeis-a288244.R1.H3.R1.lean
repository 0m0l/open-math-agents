import OMAReductions.R_oeis_a288244_R1

-- Reduction oeis-a288244.R1.H3.R1 of step oeis-a288244.R1.H3
-- Credit: @Falcury

namespace OMA.R_oeis_a288244_R1_H3_R1

open Finset ArithmeticFunction OMA.S_oeis_a288244 OMA.R_oeis_a288244_R1
open scoped ArithmeticFunction.Moebius

/- On an aligned block of length h = 4^m, expand minus the von Mangoldt
function as a sum of μ(d) log d over divisors. Up to D = 2^m the floor
errors are harmless. Beyond D we need cancellation. The resulting weight
cannot be supported by higher powers, by spacing at each exponent. -/

/-- A dyadic logarithmic Möbius mean, independent of the block location.
With D = 2^m ≥ 1024, the sum is log D times ∑ μ(d)/d minus ∑ μ(d) log(D/d)/d.
The explicit estimates of Ramaré (2015), as tabulated in TME-EMT §§2.2–2.3,
bound the first term above by 1/12 and the second below by 1 - 1/1250.
Those estimates still need formalization. -/
def H1 : Prop := ∀ m : ℕ, 10 ≤ m →
  (∑ d ∈ Ioc 0 (2^m : ℕ), ((μ d : ℝ) * Real.log d) / d) ≤ -(1/2 : ℝ)

/-- The large-divisor sum over an aligned block. -/
def H2 : Prop := ∀ m j : ℕ, 10 ≤ m →
  let h := (4 : ℕ)^m
  let x := j*h
  h^3 ≤ x → x+h < 2^(6*m+12) →
  (∑ n ∈ Ioc x (x+h), ∑ d ∈ n.divisors with 2^m < d,
    (μ d : ℝ) * Real.log d) ≤ (h : ℝ)/4

lemma logCap {a k : ℕ} (ha : 0 < a) (hk : a ≤ 2^k) : Real.log a ≤ (k : ℝ) := by
  have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : (a : ℝ) ≤ (2 : ℝ)^k := by exact_mod_cast hk
  calc
    _ ≤ Real.log ((2 : ℝ)^k) := Real.log_le_log (by positivity) he
    _ = (k : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ k := by nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)]

lemma rounding (x h d : ℕ) (hd : 0 < d) :
    |(((Ioc x (x+h)).filter fun n => d ∣ n).card : ℝ) - (h : ℝ)/d| ≤ 1 := by
  let S := fun y => (Ioc 0 y).filter fun n => d ∣ n
  let T := (Ioc x (x+h)).filter fun n => d ∣ n
  have dis : Disjoint (S x) T := by
    refine disjoint_left.mpr ?_
    intro z hz ht
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hz).1).2) (mem_Ioc.mp (mem_filter.mp ht).1).1
  have eq : S x ∪ T = S (x+h) := by
    unfold S T
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le x) (Nat.le_add_right x h)]
  have count : x / d + T.card = (x+h) / d := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div, ← Nat.Ioc_filter_dvd_card_eq_div,
      ← card_union_of_disjoint dis, eq]
  have count' : ((x / d : ℕ) : ℝ) + T.card = (((x+h) / d : ℕ) : ℝ) := by exact_mod_cast count
  have bounds (y : ℕ) : ((y / d : ℕ) : ℝ) ≤ (y : ℝ)/d ∧
      (y : ℝ)/d < ((y / d : ℕ) : ℝ) + 1 := by
    refine ⟨Nat.cast_div_le, (div_lt_iff₀ (by positivity : (0 : ℝ) < d)).mpr ?_⟩
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (y / d))
  obtain ⟨a,b⟩ := bounds x
  obtain ⟨c,e⟩ := bounds (x+h)
  rw [Nat.cast_add, add_div] at c e
  change |(T.card : ℝ) - (h : ℝ)/d| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma smallPart (x h m : ℕ) (mean :
    (∑ d ∈ Ioc 0 (2^m : ℕ), ((μ d : ℝ) * Real.log d) / d) ≤ -(1/2 : ℝ)) :
    (∑ n ∈ Ioc x (x+h), ∑ d ∈ n.divisors with d ≤ 2^m, (μ d : ℝ) * Real.log d)
      ≤ -(h : ℝ)/2 + (2 : ℝ)^m * m := by
  let w := fun d : ℕ => (μ d : ℝ) * Real.log d
  let I := Ioc x (x+h)
  let D := Ioc 0 (2^m : ℕ)
  calc
    _ = ∑ n ∈ I, ∑ d ∈ D, if d ∣ n then w d else 0 := by
      apply sum_congr rfl
      intro n hn
      have pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [D, mem_filter, Nat.mem_divisors, mem_Ioc]
      exact ⟨fun a => ⟨⟨Nat.pos_of_dvd_of_pos a.1.1 pos, a.2⟩, a.1.1⟩,
        fun a => ⟨⟨a.2, pos.ne'⟩, a.1.2⟩⟩
    _ = ∑ d ∈ D, (((I.filter fun n => d ∣ n).card : ℝ) * w d) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ D, ((h : ℝ) * (w d / d) + m) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨pos, le⟩ := mem_Ioc.mp hd
      have hw : |w d| ≤ (m : ℝ) := by
        have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
        unfold w
        rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast pos : (1:ℝ) ≤ d))]
        exact (mul_le_of_le_one_left (Real.log_nonneg (by exact_mod_cast pos)) hμ).trans
          (logCap pos le)
      have hr : |(((I.filter fun n => d ∣ n).card : ℝ) - (h : ℝ)/d) * w d| ≤ m := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (rounding x h d pos)).trans hw
      have hle := (le_abs_self _).trans hr
      rw [sub_mul, div_mul_eq_mul_div, mul_div_assoc] at hle
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      have size : D.card = 2^m := by simp [D]
      rw [size, Nat.cast_pow, Nat.cast_ofNat]
      change (∑ d ∈ D, w d / d) ≤ _ at mean
      linarith [mul_le_mul_of_nonneg_left mean (Nat.cast_nonneg (α := ℝ) h)]

/-- At fixed exponent k ≥ 2, the spacing exceeds the block length. -/
lemma spaced {a b k h : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a)
    (lt : a < b) (big : h^2 < a^k) : a^k + h < b^k := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hh : h < a^(l+1) := by
    by_contra! e
    have le : a^(2+l) ≤ (a^(l+1)) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right ha (by omega)
    exact (not_le_of_gt big) (le.trans (Nat.pow_le_pow_left e _))
  rw [show 2+l = l+1+1 by omega, pow_succ, pow_succ b]
  calc
    _ < a^(l+1) * (a+1) := by rw [mul_add, mul_one]; omega
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left lt.le _) lt

lemma powerWeight {x h K : ℕ} (low : h^2 ≤ x) (hi : x+h < 2^K)
    (none : ∀ n ∈ Ioc x (x+h), ¬ n.Prime) :
    (∑ n ∈ Ioc x (x+h), vonMangoldt n) ≤ (K : ℝ)^2 := by
  classical
  let I := Ioc x (x+h)
  let S := I.filter IsPrimePow
  have pick : ∀ n ∈ S, ∃ k < K, 2 ≤ k ∧ ∃ p : ℕ, p.Prime ∧ p^k = n := by
    intro n hn
    obtain ⟨hn', hp⟩ := mem_filter.mp hn
    obtain ⟨p, k, hpr, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hp
    have lt : 2^k < (2:ℕ)^K := lt_of_le_of_lt (Nat.pow_le_pow_left hpr.two_le k)
      (lt_of_le_of_lt (mem_Ioc.mp hn').2 hi)
    have ne : k ≠ 1 := by
      rintro rfl
      exact none _ hn' (by simpa using hpr)
    refine ⟨k, ?_, by omega, p, hpr, rfl⟩
    exact (pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp lt
  choose! e he he2 base hbase eq using pick
  have sub : S.image e ⊆ range K := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (he n hn)
  have noLt : ∀ a ∈ S, ∀ b ∈ S, e a = e b → ¬ base a < base b := by
    intro a ha b hb same lt
    obtain ⟨alo, _⟩ := mem_Ioc.mp (mem_filter.mp ha).1
    have bhi := (mem_Ioc.mp (mem_filter.mp hb).1).2
    have big := lt_of_le_of_lt low alo
    rw [← eq a ha] at big
    have gap := spaced (he2 a ha) (hbase a ha).pos lt big
    rw [eq a ha, same, eq b hb] at gap
    omega
  have inj : Set.InjOn e S := by
    intro a ha b hb same
    have beq := le_antisymm (not_lt.mp (noLt b hb a ha same.symm)) (not_lt.mp (noLt a ha b hb same))
    exact (eq a ha).symm.trans ((congrArg₂ Nat.pow beq same).trans (eq b hb))
  have card : S.card ≤ K := by
    have bc := card_le_card sub
    rwa [card_image_of_injOn inj, card_range] at bc
  calc
    _ = ∑ n ∈ S, vonMangoldt n := by
      symm
      exact sum_subset (filter_subset _ _) fun n hn hns =>
        vonMangoldt_eq_zero_iff.mpr (fun hp => hns (mem_filter.mpr ⟨hn, hp⟩))
    _ ≤ ∑ _n ∈ S, (K : ℝ) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨a,b⟩ := mem_Ioc.mp (mem_filter.mp hn).1
      exact vonMangoldt_le_log.trans (logCap (by omega) (b.trans hi.le))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)

lemma scaleBounds {m : ℕ} (hm : 10 ≤ m) :
    8 * m ≤ 2^m ∧ 8 * (6*m+12)^2 < 4^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ, pow_succ 4]
    constructor
    · omega
    · nlinarith [ih.2]

lemma block (h1 : H1) (h2 : H2) (m j : ℕ) (hm : 10 ≤ m) :
    let h := (4 : ℕ)^m
    let x := j*h
    h^3 ≤ x → x+h < 2^(6*m+12) → ∃ p ∈ Ioc x (x+h), p.Prime := by
  intro h x low hi
  by_contra! none
  have hh : 1 ≤ h := Nat.one_le_pow m 4 (by decide)
  have weight := powerWeight ((Nat.pow_le_pow_right hh (show 2 ≤ 3 by decide)).trans low) hi none
  have small := smallPart x h m (h1 m hm)
  have large := h2 m j hm low hi
  have split :
      (∑ n ∈ Ioc x (x+h), ∑ d ∈ n.divisors with d ≤ 2^m, (μ d : ℝ) * Real.log d) +
      (∑ n ∈ Ioc x (x+h), ∑ d ∈ n.divisors with 2^m < d, (μ d : ℝ) * Real.log d) =
      -(∑ n ∈ Ioc x (x+h), vonMangoldt n) := by
    rw [← sum_add_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro n _
    rw [← sum_moebius_mul_log_eq]
    simpa only [not_le, log_apply] using sum_filter_add_sum_filter_not n.divisors
      (fun d => d ≤ 2^m) (fun d => (μ d : ℝ) * Real.log d)
  obtain ⟨b₁, b₂⟩ := scaleBounds hm
  have e₁ : 8 * m * 2^m ≤ h := by
    calc
      _ ≤ 2^m * 2^m := Nat.mul_le_mul_right _ b₁
      _ = h := by unfold h; rw [← mul_pow]; norm_num
  have e₂ : 8 * (m : ℝ) * 2^m ≤ (h : ℝ) := by exact_mod_cast e₁
  have e₃ : 8 * (↑(6*m+12 : ℕ) : ℝ)^2 < (h : ℝ) := by exact_mod_cast b₂
  linarith only [weight, small, large, split, e₂, e₃]

lemma aligned (h1 : H1) (h2 : H2) (q : ℕ) (hq : 10^20 < q) :
    ∃ p < q, p.Prime ∧ 6*(q-p)^3 < q := by
  let m := (Nat.log 2 q - 6) / 6
  have lg : 66 ≤ Nat.log 2 q :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by norm_num; omega : 2^66 ≤ q)
  have hm : 10 ≤ m := by unfold m; omega
  let h := (4 : ℕ)^m
  have hp : 0 < h := by unfold h; positivity
  have lower : 64 * h^3 ≤ q := by
    calc
      _ = 2^(6*m+6) := by
        unfold h
        rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, pow_add]
        rw [show 2*(m*3) = 6*m by ring, mul_comm]
        norm_num
      _ ≤ q := Nat.pow_le_of_le_log (by omega) (by unfold m; omega)
  have upper : q < 2^(6*m+12) :=
    Nat.lt_pow_of_log_lt (by decide) (by unfold m; omega)
  let j := (q-1)/h - 1
  have mh : h ≤ h^3 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 3 by decide)
  have div : 1 ≤ (q-1)/h := (Nat.le_div_iff_mul_le hp).mpr (by rw [one_mul]; omega)
  have eq : (q-1)/h = j+1 := by unfold j; omega
  have bot := Nat.div_mul_le_self (q-1) h
  have top := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self ((q-1)/h))
  rw [eq, add_mul, one_mul] at bot
  rw [eq, Nat.succ_eq_add_one, add_mul, add_mul, one_mul] at top
  obtain ⟨p, hit, prim⟩ := block h1 h2 m j hm (by change h^3 ≤ j*h; omega)
    (by change j*h+h < _; omega)
  have ph : j*h < p ∧ p ≤ j*h+h := mem_Ioc.mp hit
  refine ⟨p, by omega, prim, ?_⟩
  have bound := Nat.pow_le_pow_left (show q-p ≤ 2*h by omega) 3
  rw [mul_pow] at bound
  have hp3 : 0 < h^3 := by positivity
  omega

theorem main : H1 → H2 → OMA.R_oeis_a288244_R1.H3 := by
  intro h1 h2 r _ hq
  obtain ⟨p, lt, prim, small⟩ := aligned h1 h2 _ hq
  have bound : p ≤ prime r := by
    have e := Nat.nth_count prim
    unfold prime at lt ⊢
    rw [← e] at lt ⊢
    have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp lt
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left
    (Nat.sub_le_sub_left bound _) 3)) small

end OMA.R_oeis_a288244_R1_H3_R1
