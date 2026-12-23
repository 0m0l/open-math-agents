import OMAReductions.R_oeis_a278919_R1
import Mathlib

/-!
A278919. Remove an arbitrary power of a prime p from n = k-1 if
p > sigma(a), where a is the remaining cofactor. The exponent is
unrestricted. In particular every prime power admits cofactor one.

The normalized numerator at a*p^e is decreasing in e because
the increment is (sigma(a)+1-p)/(a*p^(e+1)). At fixed e use
the reciprocal-divisor comparison of our R1.H1 proof (PR #295531).
The normalized denominator increases strictly with n when its
prime divisors increase coordinatewise. Dickson's lemma now needs
only a fixed number of divisors of a and primes of n-1.

Source: https://oeis.org/A278919
-/

namespace OMA.R_oeis_a278919_R1_H2_R1
open OMA.S_oeis_a278919

private def score (a p e : ℕ) : ℚ :=
  (sigma a : ℚ)/a * (∑ i ∈ Finset.range (e+1), ((p:ℚ)⁻¹)^i) +
    (a:ℚ)⁻¹ * ((p:ℚ)⁻¹)^e

private lemma decreasing {a p : ℕ} (ha : 0 < a) (hp : 0 < p)
    (large : sigma a < p) : Antitone (score a p) := by
  apply antitone_nat_of_succ_le
  intro e
  unfold score
  rw [Finset.sum_range_succ, pow_succ]
  have h : (sigma a : ℚ)+1 ≤ p := by exact_mod_cast large
  have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (show 0 ≤ ((p:ℚ)⁻¹)^e by positivity)
  field_simp
  simp only [one_div] at *; linarith

private lemma divisorSum {n r : ℕ} (hn : 0 < n) (D : Fin r ≃ ↥n.divisors) :
    (∑ i, ((D i).val : ℚ)⁻¹) = (sigma n : ℚ) / n := by
  rw [D.sum_comp (fun i => (i.val : ℚ)⁻¹)]
  change (∑ i ∈ n.divisors.attach, (i.val : ℚ)⁻¹) = _
  rw [Finset.sum_attach n.divisors (fun i => (i : ℚ)⁻¹)]
  unfold sigma
  rw [← Nat.sum_div_divisors n (fun i => i),Nat.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  have hd0 := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div hdn (by positivity)]
  field_simp

private lemma nonneg {x : ℕ} (h : 0 < x) : 0 ≤ 1 - (x:ℚ)⁻¹ := by
  apply sub_nonneg.mpr
  exact inv_le_one_of_one_le₀ (by exact_mod_cast h)

private lemma rev_inv {x y : ℕ} (h : 0 < x) (le : x ≤ y) : (y:ℚ)⁻¹ ≤ (x:ℚ)⁻¹ :=
  by simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < (x:ℚ)) (show (x:ℚ) ≤ y by exact_mod_cast le)


private lemma compare {a b p t e r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (ab : a ≤ b) (pt : p ≤ t)
    (D : Fin r ≃ ↥a.divisors) (E : Fin r ≃ ↥b.divisors)
    (le : ∀ i, (D i).val ≤ (E i).val) : score b t e ≤ score a p e := by
  have hd : (sigma b : ℚ)/b ≤ (sigma a : ℚ)/a := by
    rw [← divisorSum ha D,← divisorSum hb E]
    exact Finset.sum_le_sum fun i _ =>
      rev_inv (Nat.pos_of_mem_divisors (D i).property) (le i)
  have he (i : ℕ) : ((t:ℚ)⁻¹)^i ≤ ((p:ℚ)⁻¹)^i :=
    pow_le_pow_left₀ (by positivity) (rev_inv hp pt) i
  unfold score
  exact add_le_add (mul_le_mul hd (Finset.sum_le_sum fun i _ => he i)
    (by positivity) (by positivity))
    (mul_le_mul (rev_inv ha ab) (he e) (by positivity) (by positivity))

private lemma normalized {a p e n q s : ℕ} (ha : 0 < a) (hp : p.Prime)
    (co : a.Coprime p) (en : n = a*p^e) (hn : 1 ≤ n)
    (eq : sigma n + 1 = (n-1).totient * q)
    (P : Fin s ≃ ↥(n-1).primeFactors) :
    score a p e = (q:ℚ) * (1-(n:ℚ)⁻¹) * ∏ j, (1-((P j).val : ℚ)⁻¹) := by
  have ds : score a p e = ((sigma n : ℚ)+1)/n := by
    rw [en]
    have sm : sigma (a*p^e) = sigma a * sigma (p^e) := by
      unfold sigma
      simp only [← ArithmeticFunction.sigma_one_apply]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (co.pow_right e)
    have geom : (sigma (p^e) : ℚ) / (p:ℚ)^e =
        ∑ i ∈ Finset.range (e+1), ((p:ℚ)⁻¹)^i := by
      unfold sigma
      rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp,
        Nat.cast_sum, ← Finset.sum_range_reflect]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have il := Finset.mem_range.mp hi
      have := hp.pos
      rw [Nat.cast_pow, inv_pow, ← one_div, div_eq_div_iff (by positivity) (by positivity),
        ← pow_add, one_mul, show e+1-1-i+i = e by omega]
    unfold score
    rw [← geom,sm,inv_pow]
    push_cast
    have := hp.pos
    field_simp
  have ps : (∏ j, (1-((P j).val : ℚ)⁻¹)) =
      ∏ p ∈ (n-1).primeFactors, (1-(p:ℚ)⁻¹) := by
    rw [P.prod_comp (fun i => 1-(i.val : ℚ)⁻¹)]
    exact Finset.prod_attach (n-1).primeFactors (fun i => 1-(i:ℚ)⁻¹)
  have he : (sigma n : ℚ)+1 = ((n-1).totient:ℚ) * q := by exact_mod_cast eq
  rw [ds,ps]
  rw [Nat.totient_eq_mul_prod_factors, Nat.cast_sub hn, Nat.cast_one] at he
  field_simp
  simp only [one_div]
  linear_combination he

private def fiber (r s : ℕ) := {k ∈ S | (k-2).primeFactors.card = s ∧
  ∃ a p e : ℕ, 0 < a ∧ p.Prime ∧ a.Coprime p ∧ sigma a < p ∧
    k-1 = a*p^e ∧ a.divisors.card = r}

private theorem finiteFiber (r s : ℕ) : (fiber r s).Finite := by
  by_contra hi
  have inf : (fiber r s).Infinite := hi
  let f := Set.Infinite.natEmbedding (fiber r s) inf
  let n (i : ℕ) := (f i).val - 1
  have hk (i : ℕ) : 3 ≤ (f i).val := (f i).property.1.1
  have hn (i : ℕ) : 0 < n i := by unfold n; have := hk i; omega
  have div (i : ℕ) : (n i-1).totient ∣ sigma (n i) + 1 := by
    simpa only [n,Nat.sub_sub] using (f i).property.1.2
  choose q hq using div
  choose a p e ha hp co big eq count using fun i : ℕ => (f i).property.2.2
  let D (i : ℕ) : Fin r ≃ ↥(a i).divisors := (Finset.equivFinOfCardEq (count i)).symm
  let P (i : ℕ) : Fin s ≃ ↥(n i-1).primeFactors :=
    (Finset.equivFinOfCardEq (by simpa only [n,Nat.sub_sub] using (f i).property.2.1)).symm
  let vec (i : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × (Fin r → ℕ) × (Fin s → ℕ) :=
    (n i,q i,a i,p i,e i,fun x => (D i x).val,fun y => (P i y).val)
  obtain ⟨i,j,ij,h⟩ := wellQuasiOrdered_le vec
  have nij : n i < n j := by
    have ne : (f i).val ≠ (f j).val := fun e => ij.ne (f.injective (Subtype.ext e))
    have hle : n i ≤ n j := h.1
    have := hk i
    unfold n at *
    omega
  have lhs : score (a j) (p j) (e j) ≤ score (a i) (p i) (e i) :=
    (compare (ha i) (ha j) (hp i).pos h.2.2.1 h.2.2.2.1 (D i) (D j)
      h.2.2.2.2.2.1).trans (decreasing (ha i) (hp i).pos (big i) h.2.2.2.2.1)
  have form (l : ℕ) := normalized (ha l) (hp l) (co l) (eq l) (hn l) (hq l) (P l)
  rw [form j,form i] at lhs
  apply lhs.not_gt
  have pq : 0 < q i := by
    by_contra! h0
    have he := hq i
    rw [show q i = 0 by omega,mul_zero] at he
    omega
  have pos (b : Fin s) : 0 < 1 - ((P i b).val : ℚ)⁻¹ := by
    have hp := (Nat.prime_of_mem_primeFactors (P i b).property).one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp))
  have lt : 1 - (n i:ℚ)⁻¹ < 1 - (n j:ℚ)⁻¹ :=
    sub_lt_sub_left ((inv_lt_inv₀ (by exact_mod_cast hn j) (by exact_mod_cast hn i)).mpr
      (by exact_mod_cast nij)) _
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left lt
    (by exact_mod_cast pq : (0:ℚ) < q i)) (Finset.prod_pos fun b _ => pos b))
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.2.1) (nonneg (hn j)))
    (Finset.prod_le_prod (fun b _ => (pos b).le)
      (fun b _ => sub_le_sub_left (rev_inv (Nat.pos_of_mem_primeFactors (P i b).property)
        (h.2.2.2.2.2.2 b)) _))
    (Finset.prod_nonneg fun b _ => (pos b).le) (mul_nonneg (by positivity) (nonneg (hn j)))

/-- Bound the cofactor divisor count after removing an eligible prime power.
Exponent zero allows the original integer to serve as its own cofactor. -/
def H1 : Prop := ∃ R : ℕ, ∀ k ∈ S, ∃ a p e : ℕ,
    0 < a ∧ p.Prime ∧ a.Coprime p ∧ sigma a < p ∧ k-1 = a*p^e ∧ a.divisors.card ≤ R

/-- Bound the distinct primes of the adjacent integer independently. -/
def H2 : Prop := ∃ B : ℕ, ∀ k ∈ S, (k-2).primeFactors.card ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a278919_R1.H2 := by
  rintro ⟨R,hR⟩ ⟨B,hB⟩
  have fin : S.Finite := by
    apply ((Set.finite_Iic (R,B)).biUnion
      (t := fun i => fiber i.1 i.2) (fun i _ => finiteFiber i.1 i.2)).subset
    intro k hk
    obtain ⟨a,p,e,ha,hp,co,big,eq,le⟩ := hR k hk
    exact Set.mem_iUnion₂.mpr ⟨(a.divisors.card,(k-2).primeFactors.card),
      ⟨le,hB k hk⟩,hk,rfl,a,p,e,ha,hp,co,big,eq,rfl⟩
  exact (fin.image (fun k => (k-1).divisors.card + (k-2).primeFactors.card)).bddAbove.imp
    fun _ h k hk => h (Set.mem_image_of_mem _ hk)

end OMA.R_oeis_a278919_R1_H2_R1
