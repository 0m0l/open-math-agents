import OMAReductions.R_mo_516812_R2
import Mathlib

-- Reduction mo-516812.R2.H1.R1 of step mo-516812.R2.H1
-- Credit: @kumagi

namespace OMA.R_mo_516812_R2_H1_R1


/-!
The lower half of the deletions lies in an interval shorter than the
gap between successive squares at its lower endpoint. For every fixed
exponent r ≥ 2 there is at most one r-th power there, and its squared
von Mangoldt weight is at most (log R)^2 / r^2. Summing over r bounds
the total contribution of proper prime powers without any distribution
hypothesis. The lemma no_uniform_length also shows that no finite list
of even lengths works in every even base. Selberg's symmetry identity separates the remaining analytic
problem into a signed divisor sum and a nonnegative convolution.
-/

open Finset OMA.S_mo_516812 ArithmeticFunction
open scoped ArithmeticFunction Classical

/-- Selberg's identity by Möbius inversion of the log-square function. -/
lemma selberg (n : ℕ) :
    (∑ d ∈ n.divisors, (moebius d : ℝ) * Real.log (n / d : ℕ)^2) =
      Λ n * Real.log n + (Λ * Λ) n := by
  let F : ArithmeticFunction ℝ := ⟨fun x => Λ x * Real.log x, by simp⟩
  let G : ArithmeticFunction ℝ := F + Λ * Λ
  have aux (m : ℕ) : (G * zeta) m = Real.log m ^ 2 := by
    unfold G
    rw [add_mul, mul_assoc, vonMangoldt_mul_zeta, ArithmeticFunction.add_apply,
      coe_mul_zeta_apply, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b => Λ a * ArithmeticFunction.log b),
      ← sum_add_distrib]
    calc
      _ = ∑ i ∈ m.divisors, Λ i * Real.log m := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨hd, hm⟩ := Nat.mem_divisors.mp hi
        have hi' : (i : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm)).ne'
        change Λ i * Real.log i + Λ i * Real.log (m / i : ℕ) = _
        rw [Nat.cast_div hd hi', Real.log_div (by exact_mod_cast hm) hi']
        ring
      _ = _ := by rw [← sum_mul, vonMangoldt_sum, sq]
  have inv : ((moebius : ArithmeticFunction ℝ) * (G * zeta)) n = G n := by
    rw [mul_comm, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun i j => (moebius : ArithmeticFunction ℝ) i * (G * zeta) j)] at inv
  simp only [intCoe_apply, aux] at inv
  exact inv

/-- The correction involves only proper divisors. Its second summand
removes the excess weight on repeated prime factors. -/
lemma corrected {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, (moebius d : ℝ) * Real.log (n / d : ℕ)^2) =
      (∑ d ∈ n.properDivisors, Λ d * (Λ (n/d) + Λ n)) + (Λ n)^2 := by
  have hs : (∑ d ∈ n.divisors, Λ d * (Λ (n/d) + Λ n)) =
      (Λ * Λ) n + Real.log n * Λ n := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, vonMangoldt_sum,
      ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => Λ i * Λ j)]
  have he : n.divisors.erase n = n.properDivisors := by
    ext d
    rw [mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]
    exact ⟨fun h => ⟨h.2.1, lt_of_le_of_ne (Nat.le_of_dvd hn h.2.1) h.1⟩,
      fun h => ⟨h.2.ne, h.1, hn.ne'⟩⟩
  rw [← add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩),
    he, Nat.div_self hn, vonMangoldt_apply_one, zero_add] at hs
  rw [selberg]
  linarith only [hs]


/-- On a proper factorization, the correction only needs the two
factor weights. Common prime support causes a second contribution. -/
lemma bilinear_weight {x y : ℕ} (hy : y ≠ 1) :
    Λ x * (Λ y + Λ (x*y)) =
      (if x.Coprime y then 1 else 2 : ℝ) * Λ x * Λ y := by
  by_cases hx : Λ x = 0
  · simp [hx]
  by_cases hxy : Λ (x*y) = 0
  · rw [hxy, add_zero]
    by_cases hy' : Λ y = 0
    · simp [hy']
    have hcop : x.Coprime y := by
      obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hx)
      obtain ⟨q, c, hq, hc, rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hy')
      by_cases he : p = q
      · subst q
        exact ((vonMangoldt_eq_zero_iff.mp hxy) ((isPrimePow_nat_iff _).mpr
          ⟨p, a+c, hp, by omega, pow_add p a c⟩)).elim
      exact (((Nat.coprime_primes hp hq).mpr he).pow_left _).pow_right _
    rw [if_pos hcop, one_mul]
  obtain ⟨p, r, hp, hr, he⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hxy)
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp (show x ∣ p^r by rw [he]; exact dvd_mul_right _ _)
  obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow hp).mp (show y ∣ p^r by rw [he]; exact dvd_mul_left _ _)
  have ha0 : a ≠ 0 := by rintro rfl; simp [ha] at hx
  have hc0 : c ≠ 0 := by rintro rfl; simp [hc] at hy
  have hn : ¬x.Coprime y := Nat.not_coprime_of_dvd_of_dvd hp.one_lt
    (by rw [ha]; exact dvd_pow_self _ ha0) (by rw [hc]; exact dvd_pow_self _ hc0)
  rw [if_neg hn, ← he, hc, vonMangoldt_apply_pow hc0, vonMangoldt_apply_pow hr.ne']
  ring

/-- Selberg weight minus a convolution supported on composite inputs
is exactly the squared von Mangoldt weight. -/
lemma signal {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, (moebius d : ℝ) * Real.log (n / d : ℕ)^2) =
      (∑ d ∈ n.properDivisors, (if d.Coprime (n/d) then 1 else 2 : ℝ) * Λ d * Λ (n/d))
        + (Λ n)^2 := by
  rw [corrected hn]
  refine congrArg (fun w => w + (Λ n)^2) (sum_congr rfl ?_)
  intro d hd
  obtain ⟨hdn, hlt⟩ := Nat.mem_properDivisors.mp hd
  have hy : n / d ≠ 1 := by
    intro he
    have hmul := Nat.mul_div_cancel' hdn
    rw [he, mul_one] at hmul
    exact hlt.ne hmul
  have h := bilinear_weight (x := d) hy
  rwa [Nat.mul_div_cancel' hdn] at h

lemma row_bound {m b k : ℕ} (hb : 2 ≤ b) (hk : k < m) :
    (b^(m-1))^2 + b^k ≤ R (2*m) b := by
  have low : b^k ≤ R (2*m-1) b :=
    single_le_sum (f := fun i => b^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have high : (b^(m-1))^2 ≤ b^(2*m-1) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hR : R (2*m) b = R (2*m-1) b + b^(2*m-1) := by
    unfold R
    conv_lhs => rw [show 2*m = 2*m-1+1 by omega, sum_range_succ]
  omega

lemma power_gap {x y r w : ℕ} (hr : 2 ≤ r) (hw : 0 < w) (hx : w^2 ≤ x^r)
    (hxy : x < y) : x^r + w ≤ y^r := by
  have xp : 0 < x := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_pow (by omega : r ≠ 0)] at hx
    exact (not_lt.mpr hx) (by positivity)
  have hsq : w^2 ≤ (x^(r-1))^2 := by
    rw [← pow_mul]
    exact hx.trans (Nat.pow_le_pow_right xp (by omega))
  have hw' : w ≤ x^(r-1) := by
    by_contra! h
    exact (not_lt.mpr hsq) (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
  have eq : x^(r-1)*x = x^r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  calc
    x^r + w ≤ x^(r-1)*(x+1) := by rw [mul_add, eq, mul_one]; omega
    _ ≤ y^(r-1)*y := Nat.mul_le_mul (Nat.pow_le_pow_left hxy.le _) hxy
    _ = y^r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]

/-- The bound holds for arbitrary powers, even with composite roots. -/
lemma spacing {m b k l r x y : ℕ} (hb : 2 ≤ b) (hk : k < m) (hl : l < m)
    (hr : 2 ≤ r) (hx : R (2*m) b - b^k = x^r)
    (hy : R (2*m) b - b^l = y^r) : k = l := by
  have h₁ := row_bound hb hk
  have h₂ := row_bound hb hl
  have hw : 0 < b^(m-1) := by positivity
  have hk' := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : k ≤ m-1)
  have hl' := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : l ≤ m-1)
  have he : x = y := by
    rcases lt_trichotomy x y with h | h | h
    · have := power_gap hr hw (by omega : (b^(m-1))^2 ≤ x^r) h
      have : 0 < b^l := by positivity
      omega
    · exact h
    · have := power_gap hr hw (by omega : (b^(m-1))^2 ≤ y^r) h
      have : 0 < b^k := by positivity
      omega
  rw [he] at hx
  rcases lt_trichotomy k l with h | h | h
  · have := Nat.pow_lt_pow_right hb h
    omega
  · exact h
  · have := Nat.pow_lt_pow_right hb h
    omega


lemma inverse_square_budget (L : ℝ) (S : Finset ℕ) :
    ∑ i ∈ S, (L / ((i : ℝ)+2))^2 ≤ L^2 := by
  let f := fun i : ℕ => L^2 / ((i : ℝ)+1)
  have bound (i : ℕ) : (L / ((i : ℝ)+2))^2 ≤ f i - f (i+1) := by
    unfold f
    push_cast
    rw [add_assoc, one_add_one_eq_two]
    field_simp
    nlinarith [sq_nonneg L]
  let n := S.sup id + 1
  have hsub : S ⊆ range n := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  calc
    _ ≤ ∑ i ∈ range n, (L / ((i : ℝ)+2))^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ i ∈ range n, (f i - f (i+1)) := sum_le_sum (fun i _ => bound i)
    _ = f 0 - f n := sum_range_sub' f n
    _ ≤ f 0 := sub_le_self _ (by unfold f; positivity)
    _ = _ := by simp [f]

lemma power_weight {N p j : ℕ} (hp : p.Prime) (hle : p^(j+2) ≤ N) :
    (Λ (p^(j+2)))^2 ≤ (Real.log N / ((j : ℝ)+2))^2 := by
  rw [vonMangoldt_apply_pow (by omega : j+2 ≠ 0), vonMangoldt_apply_prime hp]
  have hpos := hp.pos
  have hlog := Real.log_le_log (by positivity : 0 < ((p^(j+2) : ℕ) : ℝ))
    (Nat.cast_le.mpr hle)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_ofNat, mul_comm] at hlog
  have hn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.pos)
  exact pow_le_pow_left₀ hn ((le_div_iff₀ (by positivity : 0 < (j : ℝ)+2)).mpr hlog) _

/-- With no primes in this half row, all positive weights must come
from proper powers. The bound is independent of the number of digits. -/
lemma row_budget {b m : ℕ} (hb : 2 ≤ b)
    (h : ∀ k ∈ Ico 1 m, ¬ (R (2*m) b - b^k).Prime) :
    ∑ k ∈ Ico 1 m, (Λ (R (2*m) b - b^k))^2 ≤ Real.log (R (2*m) b)^2 := by
  let N := R (2*m) b
  let S := (Ico 1 m).filter (fun k => Λ (N - b^k) ≠ 0)
  have hex : ∀ k ∈ S, ∃ j p : ℕ, p.Prime ∧ N - b^k = p^(j+2) := by
    intro k hk
    obtain ⟨hmem, hnon⟩ := mem_filter.mp hk
    obtain ⟨p, r, hp, hr, he⟩ :=
      (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hnon)
    have hr1 : r ≠ 1 := by
      rintro rfl
      rw [pow_one] at he
      exact h k hmem (he ▸ hp)
    exact ⟨r-2, p, hp, by rw [Nat.sub_add_cancel (by omega : 2 ≤ r)]; exact he.symm⟩
  choose! e p he using hex
  have hinj : Set.InjOn e ↑S := by
    intro i hi j hj hij
    have hi' := (mem_Ico.mp (mem_filter.mp hi).1).2
    have hj' := (mem_Ico.mp (mem_filter.mp hj).1).2
    have hx := (he i hi).2
    rw [hij] at hx
    exact spacing hb hi' hj' (by omega) hx (he j hj).2
  calc
    _ = ∑ k ∈ S, (Λ (N - b^k))^2 := by
      apply (sum_subset (filter_subset _ _) ?_).symm
      intro k hk hnot
      have hz : Λ (N - b^k) = 0 := by
        by_contra hn
        exact hnot (mem_filter.mpr ⟨hk, hn⟩)
      change Λ (N - b^k) ^ 2 = 0
      simp [hz]
    _ ≤ ∑ k ∈ S, (Real.log N / ((e k : ℝ)+2))^2 := by
      refine sum_le_sum fun k hk => ?_
      rw [(he k hk).2]
      exact power_weight (he k hk).1 ((he k hk).2 ▸ Nat.sub_le N (b^k))
    _ = ∑ j ∈ S.image e, (Real.log N / ((j : ℝ)+2))^2 := by rw [sum_image hinj]
    _ ≤ _ := inverse_square_budget _ _


/-- The length in the target cannot be bounded uniformly, even if
one can choose the deleted position freely. For every finite search
window, arbitrarily large even bases defeat the entire search. -/
lemma no_uniform_length (B L : ℕ) :
    ∃ b : ℕ, L ≤ b ∧ 19 ≤ b ∧ Even b ∧ ∀ n k : ℕ, 4 ≤ n → n ≤ B →
      Even n → 1 ≤ k → k ≤ n-2 → ¬(R n b - b^k).Prime := by
  let A := ∏ i ∈ range (B+1), (2*i+1)
  have hodd : Odd A := prod_induction (fun i : ℕ => 2*i+1) Odd
    (fun _ _ ha hb => ha.mul hb) odd_one (fun i _ => ⟨i, rfl⟩)
  let M := A * (2*(L+10)+1)
  have hM : 2*(L+10)+1 ≤ M :=
    Nat.le_mul_of_pos_left _ (by have := Nat.odd_iff.mp hodd; omega)
  have hE : Even (M+1) := (hodd.mul (show Odd (2*(L+10)+1) from ⟨_, rfl⟩)).add_one
  refine ⟨M+1, by omega, by omega, hE, ?_⟩
  intro n k hn hnB he _ hk hp
  have hdiv : n-1 ∣ M := by
    obtain ⟨j, hj⟩ := he
    have hmem : j-1 ∈ range (B+1) := mem_range.mpr (by omega)
    have hd : 2*(j-1)+1 ∣ A := dvd_prod_of_mem (fun i => 2*i+1) hmem
    rw [show n-1 = 2*(j-1)+1 by omega]
    exact dvd_mul_of_dvd_left hd _
  have hbase : ((M+1 : ℕ) : ZMod (n-1)) = 1 := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff M (n-1)).mpr hdiv, Nat.cast_one, zero_add]
  have hlow : (M+1)^k ≤ R (n-1) (M+1) :=
    single_le_sum (f := fun i => (M+1)^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have hR : R n (M+1) = R (n-1) (M+1) + (M+1)^(n-1) := by
    unfold R
    conv_lhs => rw [show n = n-1+1 by omega, sum_range_succ]
  have hd : n-1 ∣ R n (M+1) - (M+1)^k := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : (M+1)^k ≤ R n (M+1))]
    have hcast : (n : ZMod (n-1)) = 1 := by
      calc
        _ = ((n-1+1 : ℕ) : ZMod (n-1)) :=
          congrArg (fun x : ℕ => (x : ZMod (n-1))) (by omega)
        _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
    simp [R, Nat.cast_sum, hbase, hcast]
  have hbig : n-1 < (M+1)^(n-1) := Nat.lt_pow_self (by omega)
  have := hp.eq_one_or_self_of_dvd _ hd
  omega

/-- Any prescribed finite range of small primes can be excluded from
all the deletions on a single progression of even lengths. -/
lemma presieve {b : ℕ} (hb : 2 ≤ b) (P t k : ℕ) (hk : 1 ≤ k)
    (hkm : k < P.factorial * t) (p : ℕ) (hp : p.Prime) (hle : p ≤ P) :
    ¬p ∣ R (2*(P.factorial*t)) b - b^k := by
  let _ : Fact p.Prime := ⟨hp⟩
  let n := 2*(P.factorial*t)
  have ht (a : ℕ) (ha : 0 < a) (ha' : a ≤ P) : a ∣ n :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.dvd_factorial ha ha') t) 2
  have hsub : b^k ≤ R n b := (Nat.le_add_left _ _).trans (row_bound hb hkm)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hsub, Nat.cast_pow, sub_eq_zero]
  change (R n b : ZMod p) ≠ (b : ZMod p)^k
  have hs : (R n b : ZMod p) = ∑ i ∈ range n, (b : ZMod p)^i := by
    simp [R]
  by_cases hz : (b : ZMod p) = 0
  · have hn : n ≠ 0 := by unfold n; omega
    have he := geom_sum_mul (b : ZMod p) n
    rw [hs, hz, zero_pow (by omega : k ≠ 0)]
    rw [hz, zero_pow hn] at he
    intro habs
    rw [habs, zero_mul, zero_sub, eq_neg_iff_add_eq_zero] at he
    simp at he
  have hzero : (R n b : ZMod p) = 0 := by
    rw [hs]
    by_cases he : (b : ZMod p) = 1
    · simpa [he] using (ZMod.natCast_eq_zero_iff n p).mpr (ht p hp.pos hle)
    have hpow : (b : ZMod p)^n = 1 := by
      obtain ⟨j, hj⟩ := ht (p-1) (by have := hp.one_lt; omega) (by omega)
      rw [hj, pow_mul, ZMod.pow_card_sub_one_eq_one hz, one_pow]
    have hmul := geom_sum_mul (b : ZMod p) n
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr he)
  rw [hzero]
  exact (pow_ne_zero _ hz).symm


/-- The unconditional comparison on any progression with no prime
deletion. Use the corrected identity on each digit and the entire
proper-power budget only once per row. -/
lemma comparison {b : ℕ} (hb : 2 ≤ b) (D X : ℕ)
    (hn : ∀ t ∈ Icc 2 X, ∀ k ∈ Ico 1 (D*t),
      ¬(R (2*(D*t)) b - b^k).Prime) :
    (∑ t ∈ Icc 2 X, ∑ k ∈ Ico 1 (D*t),
        let N := R (2*(D*t)) b - b^k
        ∑ d ∈ N.divisors, (moebius d : ℝ) * Real.log (N / d : ℕ)^2) ≤
    (∑ t ∈ Icc 2 X, ∑ k ∈ Ico 1 (D*t),
        let N := R (2*(D*t)) b - b^k
        ∑ d ∈ N.properDivisors, (if d.Coprime (N/d) then 1 else 2 : ℝ) * Λ d * Λ (N/d)) +
    (∑ t ∈ Icc 2 X, Real.log (R (2*(D*t)) b)^2) := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have hrow := row_budget hb (hn t ht)
  refine le_trans ?_ (add_le_add le_rfl hrow)
  rw [← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have hk' := (mem_Ico.mp hk).2
  have hN : 0 < R (2*(D*t)) b - b^k := by
    have := row_bound hb hk'
    have hpos : 0 < (b^(D*t-1))^2 := by positivity
    omega
  exact (signal hN).le

/-- Growth of the second Selberg weight on progressions that avoid
all small primes. The cutoff P may depend on b. No primality of the
deletions is required in either input. -/
def H1 : Prop :=
  ∀ b : ℕ, 19 ≤ b → Even b → ∃ P : ℕ, ∀ D : ℕ, 0 < D →
    (∀ t k : ℕ, 1 ≤ k → k < D*t → ∀ p : ℕ, p.Prime → p ≤ P →
      ¬p ∣ R (2*(D*t)) b - b^k) →
    ∀ Y : ℕ, ∃ X : ℕ, Y ≤ X ∧
      4 * (∑ t ∈ Icc 2 X, Real.log (R (2*(D*t)) b)^2) <
      ∑ t ∈ Icc 2 X, ∑ k ∈ Ico 1 (D*t),
        let N := R (2*(D*t)) b - b^k
        ∑ d ∈ N.divisors, (moebius d : ℝ) * Real.log (N / d : ℕ)^2

/-- The nonnegative bilinear correction takes at most three quarters
of the second Selberg weight on long initial segments. -/
def H2 : Prop :=
  ∀ b : ℕ, 19 ≤ b → Even b → ∀ D : ℕ, 0 < D → ∃ Y : ℕ, ∀ X : ℕ, Y ≤ X →
    4 * (∑ t ∈ Icc 2 X, ∑ k ∈ Ico 1 (D*t),
        let N := R (2*(D*t)) b - b^k
        ∑ d ∈ N.properDivisors, (if d.Coprime (N/d) then 1 else 2 : ℝ) * Λ d * Λ (N/d)) ≤
    3 * (∑ t ∈ Icc 2 X, ∑ k ∈ Ico 1 (D*t),
        let N := R (2*(D*t)) b - b^k
        ∑ d ∈ N.divisors, (moebius d : ℝ) * Real.log (N / d : ℕ)^2)

theorem main : H1 → H2 → OMA.R_mo_516812_R2.H1 := by
  intro growth bilinear b hb he
  obtain ⟨P, hg⟩ := growth b hb he
  let D := P.factorial
  have hd : 0 < D := Nat.factorial_pos P
  obtain ⟨Y, hy⟩ := bilinear b hb he D hd
  obtain ⟨X, hx, hm⟩ := hg D hd (presieve (by omega) P) Y
  by_contra h
  have hn : ∀ t ∈ Icc 2 X, ∀ k ∈ Ico 1 (D*t), ¬(R (2*(D*t)) b - b^k).Prime := by
    intro t ht k hk hp
    have ht' := (mem_Icc.mp ht).1
    obtain ⟨hk₁, hk₂⟩ := mem_Ico.mp hk
    have hdt : t ≤ D*t := Nat.le_mul_of_pos_left t hd
    exact h ⟨2*(D*t), k, by omega, Nat.even_mul.mpr (.inl (by decide)), hk₁, by omega, hp⟩
  have hc := comparison (by omega : 2 ≤ b) D X hn
  linarith only [hc, hm, hy X hx]

end OMA.R_mo_516812_R2_H1_R1
