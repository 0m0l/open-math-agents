import OMAReductions.R_Erdos1052_erdos_1052_R48
import Mathlib

/-!
# Goto's bound for unitary perfect numbers

Takeshi Goto, *Upper bounds for unitary perfect numbers and unitary harmonic numbers*
(2007), DOI 10.1216/rmjm/1194275935, gives the number-theoretic bound.
For the denominator inequality we adapt the comparison argument in
Pace P. Nielsen, *Odd perfect numbers, Diophantine equations, and upper bounds*
(2015), Lemmas 1.2 and 1.4, DOI 10.1090/S0025-5718-2015-02941-X.
The unitary-divisor product argument is adapted from the canonical R1 reduction
by @adammcarter. The proof concerns the R48.H1 size bound.
-/

namespace Goto

/-- Ordered rangeProduct product over indices strictly below the supplied length. -/
def rangeProduct (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => rangeProduct f n * f n

private theorem prefix_pos (f : Nat → Nat) (n : Nat) (hf : ∀ i < n, 0 < f i) :
    0 < rangeProduct f n := by
  induction n with
  | zero => simp [rangeProduct]
  | succ n ih =>
    exact Nat.mul_pos (ih (fun i hi => hf i (by omega))) (hf n (by omega))

private theorem prefix_split (f : Nat → Nat) (j d : Nat) :
    rangeProduct f (j+d) = rangeProduct f j * rangeProduct (fun i => f (j+i)) d := by
  induction d with
  | zero => simp [rangeProduct]
  | succ d ih =>
    change rangeProduct f (j+d) * f (j+d) = _
    rw [ih]
    simp [rangeProduct, Nat.mul_assoc]

private theorem prefix_predecessors_lt (f : Nat → Nat) {n : Nat} (hn : 0 < n)
    (hf : ∀ i < n, 1 < f i) : rangeProduct (fun i => f i - 1) n < rangeProduct f n := by
  cases n with
  | zero => omega
  | succ n =>
    have hle : rangeProduct (fun i => f i - 1) n ≤ rangeProduct f n := by
      induction n with
      | zero => simp [rangeProduct]
      | succ n ih =>
        exact Nat.mul_le_mul (ih (by omega) (fun i hi => hf i (by omega))) (Nat.sub_le _ _)
    have hpos := prefix_pos f n (fun i hi => Nat.lt_trans (by decide) (hf i (by omega)))
    have hlast := hf n (by omega)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hle)
      (Nat.mul_lt_mul_of_pos_left (show f n - 1 < f n by omega) hpos)

private def tower (a i : Nat) := (a + 1) ^ (2 ^ i)
private def refTerm (a i : Nat) := tower a i + 1

private theorem tower_succ (a i : Nat) : tower a (i+1) = tower a i * tower a i := by
  simp only [tower, Nat.pow_succ 2 i, Nat.pow_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem ref_identities (a r : Nat) :
    a * rangeProduct (refTerm a) r + 1 = tower a r ∧
    (a+1) * rangeProduct (fun i => refTerm a i - 1) r = tower a r := by
  induction r with
  | zero => simp [rangeProduct, tower]
  | succ r ih =>
    rcases ih with ⟨h₁,h₂⟩
    simp only [rangeProduct, refTerm, Nat.add_sub_cancel, tower_succ]
    constructor
    · rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, ← h₁]
      grind
    · simp only [refTerm, Nat.add_sub_cancel] at h₂
      rw [← Nat.mul_assoc, h₂]

/-- The monotone-product comparison used in Nielsen's argument. -/
def ProductComparison : Prop :=
  ∀ (r : Nat) (x y : Nat → Nat), (∀ i < r, 1 < x i) → (∀ i < r, 1 < y i) →
  (∀ i j, i ≤ j → j < r → x i ≤ x j) → (∀ i j, i ≤ j → j < r → y i ≤ y j) →
  (∀ k ≤ r, rangeProduct x k ≤ rangeProduct y k) →
  rangeProduct (fun i => x i - 1) r * rangeProduct y r ≤
    rangeProduct (fun i => y i - 1) r * rangeProduct x r

/-- A denominator bound for exact products of rational factors. -/
theorem nielsen_bound (compare : ProductComparison) (r a b : Nat) (y : Nat → Nat)
    (ha : 0 < a) (hab : a < b) (hy : ∀ i < r, 1 < y i)
    (hmy : ∀ i j, i ≤ j → j < r → y i ≤ y j)
    (hbal : b * rangeProduct (fun i => y i - 1) r = a * rangeProduct y r) :
    a * rangeProduct y r < (a + 1) ^ (2 ^ r) := by
  induction r using Nat.strongRecOn generalizing a b y with
  | ind r ih =>
    by_cases hcut : ∃ j, 0 < j ∧ j < r ∧ a * rangeProduct y j + 1 ≤ tower a j
    · obtain ⟨j,hj,hjr,hsmall⟩ := hcut
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hjr)
      have hd : 0 < d := by omega
      let t : Nat → Nat := fun i => y (j+i)
      let A := a * rangeProduct y j
      let B := b * rangeProduct (fun i => y i - 1) j
      have ht : ∀ i < d, 1 < t i := fun i hi => hy (j+i) (by omega)
      have hmt : ∀ i k, i ≤ k → k < d → t i ≤ t k :=
        fun i k hik hk => hmy _ _ (by omega) (by omega)
      have hA : 0 < A := Nat.mul_pos ha (prefix_pos y j (fun i hi => by
        have := hy i (by omega)
        omega))
      have hB : 0 < B := Nat.mul_pos (by omega) (prefix_pos _ j (fun i hi => by
        have := hy i (by omega)
        change 0 < y i - 1
        omega))
      have heq : B * rangeProduct (fun i => t i - 1) d = A * rangeProduct t d := by
        rw [prefix_split _ j d, prefix_split y j d] at hbal
        simpa [B, A, t, Nat.mul_assoc] using hbal
      have hlt := prefix_predecessors_lt t hd ht
      have hAB : A < B := by
        apply Nat.lt_of_mul_lt_mul_right (a := rangeProduct t d)
        rw [← heq]
        exact Nat.mul_lt_mul_of_pos_left hlt hB
      have htail := ih d (by omega) A B t hA hAB ht hmt heq
      rw [prefix_split y j d, ← Nat.mul_assoc]
      apply Nat.lt_of_lt_of_le htail
      calc
        (A+1) ^ (2^d) ≤ (tower a j) ^ (2^d) := Nat.pow_le_pow_left hsmall _
        _ = (a+1) ^ (2 ^ (j+d)) := by rw [tower, ← Nat.pow_mul, ← Nat.pow_add]
    · apply Classical.byContradiction
      intro hlarge
      have hgoal : tower a r ≤ a * rangeProduct y r := Nat.le_of_not_gt hlarge
      have hprefix : ∀ k ≤ r, rangeProduct (refTerm a) k ≤ rangeProduct y k := by
        intro k hk
        by_cases hzero : k = 0
        · subst k
          exact Nat.le_refl _
        apply Nat.le_of_mul_le_mul_left _ ha
        have he := (ref_identities a k).1
        by_cases heq : k = r
        · subst k
          omega
        have hk' : k < r := by omega
        have hn : ¬ a * rangeProduct y k + 1 ≤ tower a k := fun h =>
          hcut ⟨k,by omega,hk',h⟩
        omega
      have hz : ∀ i < r, 1 < refTerm a i := by
        intro i _
        exact Nat.succ_lt_succ (Nat.pow_pos (n := 2^i) (show 0 < a+1 by omega))
      have hmz : ∀ i j, i ≤ j → j < r → refTerm a i ≤ refTerm a j := by
        intro i j hij _
        exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega : 0 < a+1)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hij)) 1
      have hc := compare r (refTerm a) y hz hy hmz hmy hprefix
      let P := rangeProduct (refTerm a) r
      let Q := rangeProduct (fun i => refTerm a i - 1) r
      let Y := rangeProduct y r
      let V := rangeProduct (fun i => y i - 1) r
      have hY : 0 < Y := prefix_pos y r (fun i hi => Nat.lt_trans (by decide) (hy i hi))
      have hbound : ((a+1)*Q)*Y ≤ (a*P)*Y :=
        calc ((a+1)*Q)*Y = (a+1)*(Q*Y) := Nat.mul_assoc _ _ _
             _ ≤ b*(V*P) := Nat.mul_le_mul (by omega) hc
             _ = (b*V)*P := (Nat.mul_assoc _ _ _).symm
             _ = (a*Y)*P := congrArg (fun n => n * P) hbal
             _ = (a*P)*Y := by ac_rfl
      have hbad := Nat.le_of_mul_le_mul_right hbound hY
      obtain ⟨h₁,h₂⟩ := ref_identities a r
      change (a+1) * rangeProduct (fun i => refTerm a i - 1) r ≤ a * rangeProduct (refTerm a) r at hbad
      omega

end Goto

namespace Goto

theorem rangeProduct_congr (f g : Nat → Nat) (n : Nat)
    (h : ∀ i < n, f i = g i) : rangeProduct f n = rangeProduct g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rangeProduct, rangeProduct, h n (by omega), ih (fun i hi => h i (by omega))]

theorem rangeProduct_mul (f g : Nat → Nat) (n : Nat) :
    rangeProduct (fun i => f i * g i) n = rangeProduct f n * rangeProduct g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rangeProduct, ih]
    ac_rfl

theorem rangeProduct_pow (f : Nat → Nat) (n e : Nat) :
    rangeProduct (fun i => f i ^ e) n = rangeProduct f n ^ e := by
  induction n with
  | zero => simp [rangeProduct]
  | succ n ih => simp [rangeProduct, ih, Nat.mul_pow]

private theorem peel_weight (n : Nat) (f w : Nat → Nat) (b c : Nat) (hbc : b ≤ c)
    (hmin : ∀ i < n, c ≤ w i) :
    rangeProduct (fun i => f i ^ (w i - b)) n =
      rangeProduct (fun i => f i ^ (w i - c)) n * rangeProduct f n ^ (c-b) := by
  calc rangeProduct (fun i => f i ^ (w i - b)) n =
        rangeProduct (fun i => f i ^ (w i - c) * f i ^ (c-b)) n := by
          apply rangeProduct_congr
          intro i hi
          rw [← Nat.pow_add]
          have := hmin i hi
          congr 1
          omega
       _ = _ := by rw [rangeProduct_mul, rangeProduct_pow]

private theorem weight_base (n : Nat) (f g w : Nat → Nat) (b : Nat)
    (descending : ∀ i j, i ≤ j → j < n → w j ≤ w i)
    (hmin : ∀ i < n, b ≤ w i)
    (hprefix : ∀ k ≤ n, rangeProduct f k ≤ rangeProduct g k) :
    rangeProduct (fun i => f i ^ (w i - b)) n ≤ rangeProduct (fun i => g i ^ (w i - b)) n := by
  induction n generalizing b with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have hwb : b ≤ w n := hmin n (by omega)
    have hw : ∀ i < n+1, w n ≤ w i :=
      fun i hi => descending i n (by omega) (by omega)
    have hsmall := ih (w n) (fun i j hij hj => descending i j hij (by omega))
      (fun i hi => hw i (by omega)) (fun k hk => hprefix k (by omega))
    rw [peel_weight (n+1) f w b (w n) hwb hw, peel_weight (n+1) g w b (w n) hwb hw]
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (hprefix (n+1) (Nat.le_refl _)) _)
    simpa only [rangeProduct, Nat.sub_self, Nat.pow_zero, Nat.mul_one] using hsmall

/-- Nonincreasing natural weights preserve weak prefix-product domination. -/
theorem nielsen_weight_nat (r : Nat) (A B w : Nat → Nat)
    (descending : ∀ i j, i ≤ j → j < r → w j ≤ w i)
    (hprefix : ∀ k ≤ r, rangeProduct A k ≤ rangeProduct B k) :
    rangeProduct (fun i => A i ^ w i) r ≤ rangeProduct (fun i => B i ^ w i) r := by
  simpa only [Nat.sub_zero] using weight_base r A B w 0 descending (fun _ _ => Nat.zero_le _) hprefix

end Goto

namespace Goto

/-- Discrete weighted two-variable AM–GM with a prescribed integral mean. -/
theorem nielsen_amgm (k A B C : Nat) (h : k * A + C = (k + 1) * B) :
    A ^ k * C ≤ B ^ (k + 1) := by
  induction k generalizing A B C with
  | zero => simpa using Nat.le_of_eq h
  | succ k ih =>
    have lift (E : Nat) (hE : k*A+E=(k+1)*B) (hp : A*C ≤ B*E) :
        A ^ (k + 1) * C ≤ B ^ (k + 1 + 1) := calc
      A ^ (k + 1) * C = A ^ k * (A * C) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ A ^ k * (B * E) := Nat.mul_le_mul_left _ hp
      _ = (A ^ k * E) * B := by ac_rfl
      _ ≤ B ^ (k+1) * B := Nat.mul_le_mul_right _ (ih A B E hE)
      _ = _ := (Nat.pow_succ ..).symm
    rcases Nat.le_total A B with hab | hba
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hab
      subst B
      have hc : C = A + (k+2)*e := by grind
      apply lift (A+(k+1)*e) (by grind)
      have hid : (A+e)*(A+(k+1)*e) = A*C + (k+1)*e*e := by grind
      omega
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hba
      subst A
      have hc : C + (k+1)*e = B := by grind
      apply lift (C+e) (by grind)
      have hle : C ≤ B := by omega
      have := Nat.mul_le_mul_left e hle
      grind

/-- The supporting inequality, after clearing denominators. -/
theorem nielsen_term (x y : Nat) (hx : 1 < x) (hy : 1 < y) :
    ((x-1)*y)^(y-1) * y ≤ ((y-1)*x)^(y-1) * x := by
  let a := x-1
  let d := y-1
  have hxa : x=a+1 := by dsimp [a]; omega
  have hyd : y=d+1 := by dsimp [d]; omega
  have hd : 0 < d := by dsimp [d];omega
  have h := nielsen_amgm d (a*y) (d*x) (y*d) (by grind)
  change (a*y)^d*y ≤ (d*x)^d*x
  apply Nat.le_of_mul_le_mul_right (c:=d) _ hd
  calc
    ((a*y)^d*y)*d = (a*y)^d * (y*d) := Nat.mul_assoc .. 
    _ ≤ (d*x)^(d+1) := h
    _ = ((d*x)^d*x)*d := by rw [Nat.pow_succ]; ac_rfl

end Goto

namespace Goto

private theorem major_product_pos (f : Nat → Nat) (r : Nat)
    (hf : ∀ i < r, 0 < f i) : 0 < rangeProduct f r := by
  induction r with
  | zero => exact Nat.zero_lt_one
  | succ r ih => exact Nat.mul_pos (ih fun i hi => hf i (by omega)) (hf r (by omega))

private theorem major_product_le (f g : Nat → Nat) (r : Nat) (h : ∀ i < r, f i ≤ g i) :
    rangeProduct f r ≤ rangeProduct g r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih => exact Nat.mul_le_mul (ih fun i hi => h i (by omega)) (h r (by omega))

private theorem major_dvd_prod (f : Nat → Nat) (r i : Nat) (hi : i < r) : f i ∣ rangeProduct f r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : i = r
    · subst i; exact Nat.dvd_mul_left .. 
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right ..)

/-- Multiply the pointwise supporting inequalities at a common power
and cancel the product with nonincreasing integral weights. -/
theorem productComparison_nat : ProductComparison := by
  intro r x y hx hy _ hmy hp
  let d (i : Nat) := y i - 1
  let D := rangeProduct d r
  let w (i : Nat) := D / d i
  let A (i : Nat) := (x i - 1) * y i
  let B (i : Nat) := (y i - 1) * x i
  have hd (i) (hi : i < r) : 0 < d i := by have := hy i hi; dsimp [d]; omega
  have hD : 0 < D := major_product_pos d r hd
  have hw (i j) (hij : i ≤ j) (hj : j < r) : w j ≤ w i := by
    apply Nat.div_le_div_left (Nat.sub_le_sub_right (hmy i j hij hj) 1)
    exact hd i (by omega)
  have hg := nielsen_weight_nat r x y w hw hp
  have hEach i (hi : i < r) : A i ^ D * y i ^ w i ≤ B i ^ D * x i ^ w i := by
    have hdvd : d i ∣ D := major_dvd_prod d r i hi
    have he : d i * w i = D := by
      dsimp [w]; rw [Nat.mul_comm]; exact Nat.div_mul_cancel hdvd
    have ht : A i ^ d i * y i ≤ B i ^ d i * x i := nielsen_term (x i) (y i) (hx i hi) (hy i hi)
    have h := Nat.pow_le_pow_left ht (w i)
    simpa only [Nat.mul_pow, ← Nat.pow_mul, he] using h
  have h := major_product_le _ _ r hEach
  rw [rangeProduct_mul,rangeProduct_mul,rangeProduct_pow,rangeProduct_pow] at h
  have hpos : 0 < rangeProduct (fun i => y i ^ w i) r :=
    major_product_pos _ _ fun i hi => Nat.pow_pos (by have := hy i hi; omega)
  have hb := Nat.le_of_mul_le_mul_right (Nat.le_trans h (Nat.mul_le_mul_left _ hg)) hpos
  have hAB := (Nat.pow_le_pow_iff_left (Nat.ne_zero_of_lt hD)).1 hb
  change rangeProduct (fun i => (x i - 1) * y i) r ≤
    rangeProduct (fun i => (y i - 1) * x i) r at hAB
  simpa only [rangeProduct_mul] using hAB

end Goto

namespace Goto

-- The unitary divisor product formula below follows @adammcarter, OMA reduction R1
-- (blob 10c01c7ff558c9e08596993653aaa0a764ad4189).
-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

/-- The denominators in the product equation are the full prime powers plus one. -/
theorem unitary_denominators {k n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hk : (n.primeFactors.erase 2).card ≤ k) :
    ∃ s : Finset ℕ, s.card ≤ k + 1 ∧ (∀ y ∈ s, 1 < y) ∧
      (∏ y ∈ s, (y - 1)) = n ∧ (∏ y ∈ s, y) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hpos.ne'
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn (fun p : ℕ => p ^ n.factorization p + 1) n.primeFactors := by
    intro p hp q hq he
    have he' : p ^ n.factorization p = q ^ n.factorization q := Nat.add_right_cancel he
    have hpf := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    rw [he', Nat.primeFactors_prime_pow (hexp q hq).ne' (Nat.prime_of_mem_primeFactors hq)] at hpf
    exact (Finset.singleton_inj.mp hpf).symm
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p + 1), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    have := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
    omega
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have := pow_pos (Nat.prime_of_mem_primeFactors hp).pos (n.factorization p)
    omega
  · rw [Finset.prod_image hinj]
    simpa only [Nat.add_sub_cancel] using prod_primeFactors_pow_self hpos.ne'
  · rw [Finset.prod_image hinj]
    simpa only [Nat.add_comm 1] using hsum

/-- An increasing enumeration of a finite set, extended outside the index range. -/
noncomputable def denomAt (s : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < s.card then s.orderEmbOfFin rfl ⟨i, h⟩ else 2

theorem denomAt_mem (s : Finset ℕ) {i : ℕ} (hi : i < s.card) : denomAt s i ∈ s := by
  simpa only [denomAt, dif_pos hi] using s.orderEmbOfFin_mem rfl ⟨i, hi⟩

theorem denomAt_mono (s : Finset ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < s.card) :
    denomAt s i ≤ denomAt s j := by
  have hi := lt_of_le_of_lt hij hj
  simp only [denomAt, dif_pos hi, dif_pos hj]
  exact (s.orderEmbOfFin rfl).monotone (show (⟨i, hi⟩ : Fin s.card) ≤ ⟨j, hj⟩ from hij)

/-- Both products over the enumeration are the products used to extract the factors. -/
theorem prod_denomAt (s : Finset ℕ) (g : ℕ → ℕ) :
    (∏ i ∈ Finset.range s.card, g (denomAt s i)) = ∏ y ∈ s, g y := by
  rw [← Fin.prod_univ_eq_prod_range (fun i => g (denomAt s i))]
  calc
    (∏ i : Fin s.card, g (denomAt s i)) =
        ∏ i : Fin s.card, g (s.orderEmbOfFin rfl i) := by
      apply Finset.prod_congr rfl
      intro i _
      simp [denomAt, i.isLt]
    _ = ∏ y ∈ s, g y := by
      conv_rhs => rw [← s.map_orderEmbOfFin_univ (h := rfl)]
      rw [Finset.prod_map]
      rfl

end Goto

namespace Goto

theorem rangeProduct_eq_prod_range (f : ℕ → ℕ) (m : ℕ) :
    rangeProduct f m = ∏ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp [rangeProduct]
  | succ m ih => rw [rangeProduct, ih, Finset.prod_range_succ]

end Goto

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R48.H1 := by
  intro k n hn hk
  obtain ⟨s, hcard, hpositive, hminus, hprod⟩ := Goto.unitary_denominators hn hk
  let y := Goto.denomAt s
  have hden : Goto.rangeProduct y s.card = 2 * n := by
    rw [Goto.rangeProduct_eq_prod_range]
    exact (Goto.prod_denomAt s id).trans hprod
  have hnum : Goto.rangeProduct (fun i => y i - 1) s.card = n := by
    rw [Goto.rangeProduct_eq_prod_range]
    exact (Goto.prod_denomAt s (fun v => v - 1)).trans hminus
  have h := Goto.nielsen_bound Goto.productComparison_nat s.card 1 2 y
    (by decide) (by decide) (fun i hi => hpositive _ (Goto.denomAt_mem s hi))
    (fun i j hij hj => Goto.denomAt_mono s hij hj) (by rw [hnum, hden, Nat.one_mul])
  rw [Nat.one_mul, hden] at h
  apply Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (show n ≤ 2 * n by omega) h)
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hcard)
