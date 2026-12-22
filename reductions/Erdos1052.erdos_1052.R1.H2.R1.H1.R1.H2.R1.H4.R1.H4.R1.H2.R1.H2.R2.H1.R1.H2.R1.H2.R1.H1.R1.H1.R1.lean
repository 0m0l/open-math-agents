import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# The largest remaining prime when the 23-adic exponent is 2048 modulo 4096

Let `R` contain the prime factors outside 2, 23, and the twelve forced simple primes.
The product formula for the unitary divisor sum determines both unknown exponents
from `R`. The 2-adic exponent is 40 plus the sum of the 2-adic valuations of
`r + 1` over `R`, and the 23-adic exponent is 5 plus the corresponding 23-adic sum.

The fixed primes contribute enough to the abundancy ratio to force every prime of
`R` above 127045. A largest such prime cannot divide any factor `r + 1` from a
simple odd prime, so it divides one of the two prime-power contributions. The
two remaining bounds are stated entirely in terms of finite sets of primes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open scoped BigOperators


/-- Bound the 2-adic exponent when the largest residual prime divides the binary contribution. -/
def H1 : Prop :=
  let fixed : Finset ℕ := {3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16927}
  let core := insert 2 (insert 23 fixed)
  let fixedProd := ∏ r ∈ fixed, r
  let fixedSumProd := ∏ r ∈ fixed, (r + 1)
  let residualVal := fun (R : Finset ℕ) (p : ℕ) => ∑ r ∈ R, (r + 1).factorization p
  let twoExp := fun (R : Finset ℕ) => 40 + residualVal R 2
  let oddExp := fun (R : Finset ℕ) => 5 + residualVal R 23
  let Admissible := fun (R : Finset ℕ) =>
    (∀ r ∈ R, r.Prime ∧ r ∉ core ∧ r % 3 = 1 ∧ r % 5 ≠ 4) ∧
    oddExp R % 4096 = 2048 ∧ twoExp R % 20 ≠ 10 ∧ twoExp R % 28 ≠ 14 ∧
    twoExp R % 4 = 2 ∧ ¬ 3 ∣ twoExp R ∧
    (2 ^ twoExp R + 1) * (23 ^ oddExp R + 1) * fixedSumProd * (∏ r ∈ R, (r + 1)) =
      2 * (2 ^ twoExp R * 23 ^ oddExp R * fixedProd * (∏ r ∈ R, r))
  ∃ A : ℕ, ∀ (R : Finset ℕ) (t : ℕ), Admissible R → t ∈ R →
    (∀ r ∈ R, r ≤ t) → t ∣ 2 ^ twoExp R + 1 → twoExp R ≤ A

/-- Bound the 2-adic exponent when the largest residual prime comes only from the 23-power contribution. -/
def H2 : Prop :=
  let fixed : Finset ℕ := {3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16927}
  let core := insert 2 (insert 23 fixed)
  let fixedProd := ∏ r ∈ fixed, r
  let fixedSumProd := ∏ r ∈ fixed, (r + 1)
  let residualVal := fun (R : Finset ℕ) (p : ℕ) => ∑ r ∈ R, (r + 1).factorization p
  let twoExp := fun (R : Finset ℕ) => 40 + residualVal R 2
  let oddExp := fun (R : Finset ℕ) => 5 + residualVal R 23
  let Admissible := fun (R : Finset ℕ) =>
    (∀ r ∈ R, r.Prime ∧ r ∉ core ∧ r % 3 = 1 ∧ r % 5 ≠ 4) ∧
    oddExp R % 4096 = 2048 ∧ twoExp R % 20 ≠ 10 ∧ twoExp R % 28 ≠ 14 ∧
    twoExp R % 4 = 2 ∧ ¬ 3 ∣ twoExp R ∧
    (2 ^ twoExp R + 1) * (23 ^ oddExp R + 1) * fixedSumProd * (∏ r ∈ R, (r + 1)) =
      2 * (2 ^ twoExp R * 23 ^ oddExp R * fixedProd * (∏ r ∈ R, r))
  ∃ A : ℕ, ∀ (R : Finset ℕ) (t : ℕ), Admissible R → t ∈ R →
    (∀ r ∈ R, r ≤ t) → ¬ t ∣ 2 ^ twoExp R + 1 →
    t ∣ 23 ^ oddExp R + 1 → twoExp R ≤ A

section

set_option maxRecDepth 10000 in
/-- The forced simple primes already contribute almost two to the abundancy ratio.
Consequently every remaining prime exceeds 127045. -/
theorem residual_prime_lower_bound :
    let fixed : Finset ℕ := {3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16927}
    let core := insert 2 (insert 23 fixed)
    let fixedProd := ∏ r ∈ fixed, r
    let fixedSumProd := ∏ r ∈ fixed, (r + 1)
    let residualVal := fun (R : Finset ℕ) (p : ℕ) => ∑ r ∈ R, (r + 1).factorization p
    let twoExp := fun (R : Finset ℕ) => 40 + residualVal R 2
    let oddExp := fun (R : Finset ℕ) => 5 + residualVal R 23
    let Admissible := fun (R : Finset ℕ) =>
      (∀ r ∈ R, r.Prime ∧ r ∉ core ∧ r % 3 = 1 ∧ r % 5 ≠ 4) ∧
      oddExp R % 4096 = 2048 ∧ twoExp R % 20 ≠ 10 ∧ twoExp R % 28 ≠ 14 ∧
      twoExp R % 4 = 2 ∧ ¬ 3 ∣ twoExp R ∧
      (2 ^ twoExp R + 1) * (23 ^ oddExp R + 1) * fixedSumProd * (∏ r ∈ R, (r + 1)) =
        2 * (2 ^ twoExp R * 23 ^ oddExp R * fixedProd * (∏ r ∈ R, r))
    ∀ {R : Finset ℕ}, Admissible R → ∀ {r : ℕ}, r ∈ R → 127045 < r := by
  intro fixed core fixedProd fixedSumProd residualVal twoExp oddExp Admissible R had r hr
  obtain ⟨hprime, _, _, _, _, _, hbalance⟩ := had
  let L := 2 ^ twoExp R * 23 ^ oddExp R * (∏ q ∈ R.erase r, q)
  let U := (2 ^ twoExp R + 1) * (23 ^ oddExp R + 1) * (∏ q ∈ R.erase r, (q + 1))
  have hprod : 0 < ∏ q ∈ R.erase r, q :=
    Finset.prod_pos fun q hq => (hprime q (Finset.mem_of_mem_erase hq)).1.pos
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hprod
  have hLU : L ≤ U :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
      (Finset.prod_le_prod' fun q _ => Nat.le_succ q)
  have hcancel : fixedSumProd * (r + 1) * L ≤ 2 * fixedProd * r * L := calc
    fixedSumProd * (r + 1) * L ≤ fixedSumProd * (r + 1) * U := Nat.mul_le_mul_left _ hLU
    _ = 2 * fixedProd * r * L := by
      rw [← R.mul_prod_erase (fun q : ℕ => q + 1) hr,
        ← R.mul_prod_erase (fun q : ℕ => q) hr] at hbalance
      simpa only [L, U, mul_comm, mul_left_comm, mul_assoc] using hbalance
  have h := Nat.le_of_mul_le_mul_right hcancel hL
  change 308992521207713736920383094784 * (r + 1) ≤
    2 * 154497476670865730957225625045 * r at h
  omega

set_option maxRecDepth 10000 in
private theorem fixedVal :
    let fixed : Finset ℕ := {3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16927}
    let fixedSumProd := ∏ r ∈ fixed, (r + 1)
    ∀ {p k : ℕ}, p.Prime → p ^ k ∣ fixedSumProd → ¬ p ^ (k + 1) ∣ fixedSumProd →
      fixedSumProd.factorization p = k := by
  intro fixed fixedSumProd p k hp hlo hhi
  have hne : fixedSumProd ≠ 0 := by decide
  have h := (hp.pow_dvd_iff_le_factorization hne).mp hlo
  have h' := mt (hp.pow_dvd_iff_le_factorization hne).mpr hhi
  omega

set_option maxRecDepth 10000 in
private theorem fixedVal2 :
    let fixed : Finset ℕ := {3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16927}
    let fixedSumProd := ∏ r ∈ fixed, (r + 1)
    fixedSumProd.factorization 2 = 40 := by
  intro fixed fixedSumProd
  exact fixedVal Nat.prime_two (by decide) (by decide)

set_option maxRecDepth 10000 in
private theorem fixedVal23 :
    let fixed : Finset ℕ := {3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16927}
    let fixedSumProd := ∏ r ∈ fixed, (r + 1)
    fixedSumProd.factorization 23 = 5 := by
  intro fixed fixedSumProd
  exact fixedVal (by decide) (by decide) (by decide)

private theorem no_two_seed_23 (v : ℕ) : ¬ 23 ∣ 2 ^ v + 1 := by
  have hperiod : 2 ^ 11 ≡ 1 [MOD 23] := by decide
  have he : v = v % 11 + 11 * (v / 11) := (Nat.mod_add_div _ _).symm
  have hmod : 2 ^ v + 1 ≡ 2 ^ (v % 11) + 1 [MOD 23] := by
    conv_lhs => rw [he, pow_add, pow_mul]
    simpa using ((Nat.ModEq.refl (2 ^ (v % 11))).mul (hperiod.pow (v / 11))).add (Nat.ModEq.refl 1)
  have hn : ∀ i : Fin 11, ¬ 23 ∣ 2 ^ i.val + 1 := by decide
  intro hdiv
  exact hn ⟨v % 11, Nat.mod_lt _ (by decide)⟩ ((hmod.dvd_iff (dvd_refl 23)).mp hdiv)

private theorem seedVal2 {e : ℕ} (he : e % 4096 = 2048) :
    (23 ^ e + 1).factorization 2 = 1 := by
  have hev : e = 2 * (e / 2) := by omega
  have h4 : 23 ^ e + 1 ≡ 2 [MOD 4] := by
    rw [hev, pow_mul]
    have h : 23 ^ 2 ≡ 1 [MOD 4] := by decide
    simpa using (h.pow (e / 2)).add (Nat.ModEq.refl 1)
  have hrem : (23 ^ e + 1) % 4 = 2 := h4
  have hd2 : 2 ∣ 23 ^ e + 1 := by omega
  have hnd4 : ¬ 2 ^ 2 ∣ 23 ^ e + 1 := by norm_num; omega
  have hn : 23 ^ e + 1 ≠ 0 := by positivity
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn (k := 1)).mp (by simpa using hd2)
  have hlt : ¬ 2 ≤ (23 ^ e + 1).factorization 2 :=
    fun h => hnd4 ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h)
  omega

private theorem no_residual_factor {R : Finset ℕ} {t : ℕ} (ht : t.Prime) (ht2 : t ≠ 2)
    (hp : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hmax : ∀ r ∈ R, r ≤ t) :
    ¬ t ∣ ∏ r ∈ R, (r + 1) := by
  intro h
  obtain ⟨r, hr, hd⟩ := (ht.prime.dvd_finsetProd_iff _).mp h
  obtain ⟨k, hk⟩ := (hp r hr).1.odd_of_ne_two (hp r hr).2
  have hrid : r + 1 = 2 * (k + 1) := by omega
  have hdiv : t ∣ 2 * (k + 1) := hrid ▸ hd
  have htlarge := ht.two_le
  rcases ht.dvd_mul.mp hdiv with he | he
  · exact ht2 ((Nat.dvd_prime Nat.prime_two).mp he |>.resolve_left ht.ne_one)
  · have := Nat.le_of_dvd (by omega : 0 < k + 1) he
    have := hmax r hr
    omega

private theorem splitProduct :
    let fixed : Finset ℕ := {3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16927}
    let core := insert 2 (insert 23 fixed)
    ∀ {n : ℕ}, core ⊆ n.primeFactors → ∀ f : ℕ → ℕ,
      (∏ r ∈ n.primeFactors, f r) =
        f 2 * f 23 * (∏ r ∈ fixed, f r) * (∏ r ∈ n.primeFactors \ core, f r) := by
  intro fixed core n hc f
  rw [← Finset.prod_sdiff (f := f) hc]
  have h2 : 2 ∉ insert 23 fixed := by decide
  have h23 : 23 ∉ fixed := by decide
  simp only [core, Finset.prod_insert h2, Finset.prod_insert h23]
  ring

set_option maxRecDepth 10000 in
private theorem balance_valuation :
    let fixed : Finset ℕ := {3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16927}
    let fixedSumProd := ∏ r ∈ fixed, (r + 1)
    let residualVal := fun (R : Finset ℕ) (p : ℕ) => ∑ r ∈ R, (r + 1).factorization p
    let twoExp := fun (R : Finset ℕ) => 40 + residualVal R 2
    let oddExp := fun (R : Finset ℕ) => 5 + residualVal R 23
    ∀ {n v e : ℕ} {R : Finset ℕ}, n ≠ 0 → 0 < v → e % 4096 = 2048 →
      (2 ^ v + 1) * (23 ^ e + 1) * fixedSumProd * (∏ r ∈ R, (r + 1)) = 2 * n →
      n.factorization 2 = twoExp R ∧ n.factorization 23 = oddExp R := by
  intro fixed fixedSumProd residualVal twoExp oddExp n v e R hn hv he hb
  have hprod : (∏ r ∈ R, (r + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intros; positivity)
  have hfixed : fixedSumProd ≠ 0 := by decide
  have hl (p : ℕ) := congrArg (fun m : ℕ => m.factorization p) hb
  have hparts (p : ℕ) : (2 ^ v + 1).factorization p + (23 ^ e + 1).factorization p +
      fixedSumProd.factorization p + residualVal R p = (2 : ℕ).factorization p + n.factorization p := by
    have h := hl p
    have hx : 2 ^ v + 1 ≠ 0 := by positivity
    have hy : 23 ^ e + 1 ≠ 0 := by positivity
    simp only [Nat.factorization_mul (mul_ne_zero (mul_ne_zero hx hy) hfixed) hprod,
      Nat.factorization_mul (mul_ne_zero hx hy) hfixed,
      Nat.factorization_mul hx hy,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn, Finsupp.add_apply,
      Nat.factorization_prod_apply (S := R) (g := fun r : ℕ => r + 1) (by intros; positivity)] at h
    exact h
  have h2 : ¬ 2 ∣ 2 ^ v + 1 := by
    have hd := dvd_pow_self 2 (Nat.ne_of_gt hv)
    omega
  have h23 : ¬ 23 ∣ 23 ^ e + 1 := by
    have hd := dvd_pow_self 23 (show e ≠ 0 by omega)
    omega
  constructor
  · have h := hparts 2
    rw [Nat.factorization_eq_zero_of_not_dvd h2, seedVal2 he, fixedVal2] at h
    have hbase : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
    rw [hbase] at h
    unfold twoExp
    omega
  · have h := hparts 23
    rw [Nat.factorization_eq_zero_of_not_dvd (no_two_seed_23 v),
      Nat.factorization_eq_zero_of_not_dvd h23, fixedVal23] at h
    have hbase : (2 : ℕ).factorization 23 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [hbase] at h
    unfold oddExp
    omega

end

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  let fixed : Finset ℕ := {3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16927}
  let core := insert 2 (insert 23 fixed)
  let fixedProd := ∏ r ∈ fixed, r
  let fixedSumProd := ∏ r ∈ fixed, (r + 1)
  let residualVal := fun (R : Finset ℕ) (p : ℕ) => ∑ r ∈ R, (r + 1).factorization p
  let twoExp := fun (R : Finset ℕ) => 40 + residualVal R 2
  let oddExp := fun (R : Finset ℕ) => 5 + residualVal R 23
  let Admissible := fun (R : Finset ℕ) =>
    (∀ r ∈ R, r.Prime ∧ r ∉ core ∧ r % 3 = 1 ∧ r % 5 ≠ 4) ∧
    oddExp R % 4096 = 2048 ∧ twoExp R % 20 ≠ 10 ∧ twoExp R % 28 ≠ 14 ∧
    twoExp R % 4 = 2 ∧ ¬ 3 ∣ twoExp R ∧
    (2 ^ twoExp R + 1) * (23 ^ oddExp R + 1) * fixedSumProd * (∏ r ∈ R, (r + 1)) =
      2 * (2 ^ twoExp R * 23 ^ oddExp R * fixedProd * (∏ r ∈ R, r))
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hrep he h20 h28 h4 hd3 hd5 hres h3 hchain hd16927
  have hn0 := hn.2.ne'
  have hvn := Nat.factorization_def n Nat.prime_two
  have hv : 0 < n.factorization 2 := by omega
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos hv.ne', hn0⟩
  have h23 : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, Nat.dvd_of_factorization_pos (by omega : n.factorization 23 ≠ 0), hn0⟩
  have hf : fixed ⊆ n.primeFactors := by
    intro r hr
    have hp : ∀ i ∈ fixed, Nat.Prime i := by
      intro i hi
      simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    refine Nat.mem_primeFactors.mpr ⟨hp r hr, ?_, hn0⟩
    have hfset : fixed = ({3, 5, 16927} : Finset ℕ) ∪
        {7, 13, 103, 367, 733, 823, 4231, 8191, 8461} := by decide
    rw [hfset, Finset.mem_union] at hr
    rcases hr with hsmall | hrest
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hsmall
      rcases hsmall with rfl | rfl | rfl
      · exact hd3
      · exact hd5
      · exact hd16927
    · exact hchain r hrest
  have hc : core ⊆ n.primeFactors := by
    simpa [core, Finset.insert_subset_iff] using And.intro h2 (And.intro h23 hf)
  let R := n.primeFactors \ core
  have hr (r : ℕ) (hr : r ∈ R) := Finset.mem_sdiff.mp hr
  have simple (r : ℕ) (hr : r ∈ n.primeFactors) (h2r : r ≠ 2) (h23r : r ≠ 23) :
      n.factorization r = 1 := by
    have hp := Nat.prime_of_mem_primeFactors hr
    have hle := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h => h23r ((hrep r).mp
      ⟨hp, h2r, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have sf (r : ℕ) (hr : r ∈ fixed) : n.factorization r = 1 := by
    exact simple r (hf hr) (fun h => by subst r; exact (by decide : 2 ∉ fixed) hr)
      (fun h => by subst r; exact (by decide : 23 ∉ fixed) hr)
  have sr (r : ℕ) (hm : r ∈ R) : n.factorization r = 1 :=
    simple r (hr r hm).1 (fun h => (hr r hm).2 (by simp [core, h]))
      (fun h => (hr r hm).2 (by simp [core, h]))
  have hbal : (2 ^ n.factorization 2 + 1) * (23 ^ n.factorization 23 + 1) *
      fixedSumProd * (∏ r ∈ R, (r + 1)) = 2 * n := by
    have h := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    rw [splitProduct hc] at h
    have hs : (∏ r ∈ fixed, (1 + r ^ n.factorization r)) = fixedSumProd :=
      Finset.prod_congr rfl (by intro r h; simp [sf r h, add_comm])
    have hs' : (∏ r ∈ R, (1 + r ^ n.factorization r)) = ∏ r ∈ R, (r + 1) :=
      Finset.prod_congr rfl (by intro r h; simp [sr r h, add_comm])
    rw [hs, hs'] at h
    simpa only [add_comm 1] using h
  obtain ⟨hvR, heR⟩ := balance_valuation hn0 hv he hbal
  change n.factorization 2 = twoExp R at hvR
  change n.factorization 23 = oddExp R at heR
  have hnR : 2 ^ n.factorization 2 * 23 ^ n.factorization 23 * fixedProd * (∏ r ∈ R, r) = n := by
    have h := (Nat.prod_primeFactors_pow_factorization hn0).symm
    rw [splitProduct hc] at h
    have hs : (∏ r ∈ fixed, r ^ n.factorization r) = fixedProd :=
      Finset.prod_congr rfl (by intro r h; simp [sf r h])
    have hs' : (∏ r ∈ R, r ^ n.factorization r) = ∏ r ∈ R, r :=
      Finset.prod_congr rfl (by intro r h; simp [sr r h])
    exact (congrArg₂ (fun x y : ℕ => 2 ^ n.factorization 2 * 23 ^ n.factorization 23 * x * y)
      hs hs').symm.trans h
  have hmem (r : ℕ) (hm : r ∈ R) : r.Prime ∧ r ∉ core ∧ r % 3 = 1 ∧ r % 5 ≠ 4 := by
    obtain ⟨hp, ho⟩ := hr r hm
    exact ⟨Nat.prime_of_mem_primeFactors hp, ho, hres r hp
      (fun h => ho (by simp [core, h])) (fun h => ho (by simp [core, fixed, h]))
      (fun h => ho (by simp [core, fixed, h])) (fun h => ho (by simp [core, h]))⟩
  have hval : padicValNat 2 n = twoExp R := hvn.symm.trans hvR
  have had : Admissible R := by
    refine ⟨hmem, heR ▸ he, hval ▸ h20, hval ▸ h28, hval ▸ h4, hval ▸ h3, ?_⟩
    rw [← hvR, ← heR, hnR, hbal]
  have hne : R.Nonempty := by
    by_contra! hempty
    have : oddExp R = 5 := by simp [hempty, oddExp, residualVal]
    omega
  let t := R.max' hne
  have htm : t ∈ R := Finset.max'_mem _ _
  have hmax : ∀ r ∈ R, r ≤ t := fun _ h => Finset.le_max' _ _ h
  obtain ⟨htp, htcore, _⟩ := hmem t htm
  have htd : t ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (hr t htm).1) 2
  rw [← hbal] at htd
  have hnr : ¬ t ∣ ∏ r ∈ R, (r + 1) :=
    no_residual_factor htp (fun h => htcore (by simp [core, h]))
      (fun r h => ⟨(hmem r h).1, fun heq => (hr r h).2 (by simp [core, heq])⟩) hmax
  rw [hvR, heR] at htd
  simp only [htp.dvd_mul] at htd
  rw [hval]
  by_cases hbin : t ∣ 2 ^ twoExp R + 1
  · exact (hA R t had htm hmax hbin).trans (le_max_left _ _)
  · have hodd : t ∣ 23 ^ oddExp R + 1 := by
      have hnf : ¬ t ∣ fixedSumProd := by
        intro hd
        obtain ⟨q, hq, hqdiv⟩ := (htp.prime.dvd_finsetProd_iff (fun q : ℕ => q + 1)).mp hd
        have hfixed : ∀ y ∈ fixed, y ≤ 16927 := by decide
        have hlow := residual_prime_lower_bound had htm
        have hbound := Nat.le_of_dvd (by omega : 0 < q + 1) hqdiv
        have := hfixed q hq
        omega
      exact ((htd.resolve_right hnr).resolve_right hnf).resolve_left hbin
    exact (hB R t had htm hmax hbin hodd).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
