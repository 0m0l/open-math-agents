import OMAReductions.R_oeis_a275345_R3
import Mathlib


namespace DivisorSpectrum
open ArithmeticFunction Polynomial
open scoped zeta

/-- Ordered factorizations with `k+1` slots, expressed in prime exponents. -/
def count (s : Multiset ℕ) (k : ℕ) : ℕ :=
  (s.map (fun e => (e+k).choose k)).prod

theorem zeta_power_prime {p : ℕ} (hp : p.Prime) (k e : ℕ) :
    (ζ ^ (k+1)) (p^e) = (e+k).choose k := by
  induction k generalizing e with
  | zero => simp [zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
  | succ k ih =>
    rw [pow_succ _ (k+1), mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simpa [ih, Nat.add_assoc] using Nat.sum_range_add_choose e k

def sig (n : ℕ) : Multiset ℕ := n.primeFactors.val.map n.factorization

theorem zeta_power (n : ℕ) (hn : n ≠ 0) (k : ℕ) : (ζ^(k+1)) n = count (sig n) k := by
  rw [(isMultiplicative_zeta.pow (k := k+1)).multiplicative_factorization _ hn]
  unfold count sig
  rw [Multiset.map_map]
  exact Finset.prod_congr n.support_factorization (fun _ h => zeta_power_prime (Nat.prime_of_mem_primeFactors h) _ _)

private theorem ratio (s : Multiset ℕ) (k : ℕ) :
    count s (k+1) * (k+1)^s.card = count s k * (s.map (fun e => e+(k+1))).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [count]
  | cons e s ih =>
    have he := Nat.add_one_mul_choose_eq (e+k) k
    simp only [count, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ,
      ← Nat.add_assoc] at *
    calc
      _ = ((e+k+1).choose (k+1) * (k+1)) * (count s (k+1) * (k+1)^s.card) := by unfold count; ac_rfl
      _ = ((e+k+1) * (e+k).choose k) * (count s k * (s.map (fun e => e+k+1)).prod) := by rw [← he]; exact congrArg _ ih
      _ = _ := by unfold count; ac_rfl

private theorem count_pos (s : Multiset ℕ) (k : ℕ) : 0 < count s k := by
  induction s using Multiset.induction_on with
  | empty => simp [count]
  | cons e s ih => simpa only [count,Multiset.map_cons,Multiset.prod_cons] using Nat.mul_pos (Nat.choose_pos (Nat.le_add_left k e)) ih

private noncomputable def spectrumPoly (s : Multiset ℕ) : ℤ[X] :=
  ((s.map (fun e : ℕ => -(e:ℤ))).map (fun a => (X : ℤ[X]) - C a)).prod

private theorem eval_spec (s : Multiset ℕ) (k : ℕ) :
    (spectrumPoly s).eval (k:ℤ) = ((s.map (fun e => e+k)).prod : ℕ) := by
  induction s using Multiset.induction_on with
  | empty => simp [spectrumPoly]
  | cons e s ih =>
    simp only [spectrumPoly, Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C, Nat.cast_mul, Nat.cast_add, sub_neg_eq_add] at *
    rw [ih, add_comm (k:ℤ) e]

private theorem decode_card {s t : Multiset ℕ} (hcard : s.card = t.card)
    (h : ∀ k, count s k = count t k) : s = t := by
  have heval (k : ℕ) : (spectrumPoly s).eval ((k+1:ℕ):ℤ) = (spectrumPoly t).eval ((k+1:ℕ):ℤ) := by
    rw [eval_spec,eval_spec]
    have eq := (ratio s k).symm.trans (by rw [h (k+1),hcard,ratio t])
    rw [h k] at eq
    exact_mod_cast Nat.eq_of_mul_eq_mul_left (count_pos t k) eq
  have eqpoly := (spectrumPoly s).eq_of_infinite_eval_eq (spectrumPoly t)
    ((Set.infinite_range_of_injective (f := fun k : ℕ => ((k+1:ℕ):ℤ)) (by intro a b hab; dsimp at hab; omega)).mono
      (by rintro _ ⟨k,rfl⟩; exact heval k))
  have hr := congrArg Polynomial.roots eqpoly
  change (spectrumPoly s).roots = (spectrumPoly t).roots at hr
  unfold spectrumPoly at hr
  rw [Polynomial.roots_multiset_prod_X_sub_C,Polynomial.roots_multiset_prod_X_sub_C] at hr
  exact Multiset.map_injective (f := fun e : ℕ => -(e:ℤ)) (by intro a b h; dsimp at h; omega) hr

private theorem count_pad (s : Multiset ℕ) (a k : ℕ) :
    count (s + Multiset.replicate a 0) k = count s k := by simp [count]

theorem decode {s t : Multiset ℕ} (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ k, count s k = count t k) : s = t := by
  have hp := decode_card (s := s + Multiset.replicate t.card 0) (t := t + Multiset.replicate s.card 0)
    (by simp [Nat.add_comm]) (fun k => by simpa [count_pad] using h k)
  ext e
  by_cases he : e = 0
  · subst e; simp [hs,ht]
  · simpa [Multiset.count_replicate,Ne.symm he] using congrArg (Multiset.count e) hp

theorem zeta_powers_identify (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    (∀ k : ℕ, (ζ^(k+1)) m = (ζ^(k+1)) n) ↔ sig m = sig n := by
  have hz (u : ℕ) : 0 ∉ sig u := by
    simp only [sig,Multiset.mem_map,Finset.mem_val,not_exists,not_and]
    exact fun p hp => Finsupp.mem_support_iff.mp (Nat.support_factorization u ▸ hp)
  simp only [zeta_power _ hm,zeta_power _ hn]
  exact ⟨decode (hz m) (hz n),fun h _ => by rw [h]⟩

end DivisorSpectrum
namespace DivisorSpectrum
open ArithmeticFunction Matrix
open scoped zeta PowerSeries
noncomputable section
abbrev S := PowerSeries ℂ
private abbrev t : S := PowerSeries.X
private abbrev U : S := 1-t
abbrev granvik := OMA.S_oeis_a275345.B
def series (n : ℕ) : S := PowerSeries.mk (fun k => ((ζ^k) n : ℕ))
end
end DivisorSpectrum
namespace DivisorSpectrum
open Matrix Polynomial ArithmeticFunction
open scoped PowerSeries zeta
noncomputable section

/-- Equality of characteristic polynomials after adjoining enough eigenvalues 1
    to bring both polynomials to the same degree. -/
def sameSpectrum (m n : ℕ) : Prop :=
  (granvik m).charpoly * (X-1)^n = (granvik n).charpoly * (X-1)^m

private theorem polynomial_reverse (n : ℕ) : ((X-1 : ℂ[X])^n).reverse = (1-X)^n := by
  have h : (X-1 : ℂ[X]).reverse = 1-X := by
    have hd : (X-1 : ℂ[X]).natDegree=1 := by simpa using natDegree_X_sub_C (1:ℂ)
    rw [Polynomial.reverse, hd, reflect_sub]; simp
  induction n with
  | zero => simp [Polynomial.reverse]
  | succ n ih => rw [pow_succ,pow_succ (1-X),reverse_mul_of_domain,ih,h]

private theorem reverse_test (m n : ℕ) : sameSpectrum m n ↔
    ((granvik m).charpolyRev : S) * U^n = ((granvik n).charpolyRev : S) * U^m := by
  let p := (granvik m).charpoly * (X-1)^n
  let q := (granvik n).charpoly * (X-1)^m
  have degree (a b : ℕ) : ((granvik a).charpoly * (X-1)^b).natDegree = a+b := by
    have hnz : (X-1 : ℂ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:ℂ)
    have hd : (X-1 : ℂ[X]).natDegree=1 := by simpa using natDegree_X_sub_C (1:ℂ)
    rw [natDegree_mul (charpoly_monic _).ne_zero (pow_ne_zero _ hnz),charpoly_natDegree_eq_dim,natDegree_pow,hd]; simp
  have hr : sameSpectrum m n ↔ p.reverse = q.reverse := by
    constructor
    · exact congrArg Polynomial.reverse
    · intro h
      unfold Polynomial.reverse at h
      change p = q
      have hd : p.natDegree=q.natDegree := (degree m n).trans ((Nat.add_comm _ _).trans (degree n m).symm)
      rw [hd] at h
      simpa using congrArg (Polynomial.reflect q.natDegree) h
  rw [hr, ← Polynomial.coe_inj (R:=ℂ)]
  simp [p,q,reverse_mul_of_domain,polynomial_reverse,Matrix.reverse_charpoly,Polynomial.coe_sub,
    Polynomial.coe_pow,Polynomial.coe_mul]

private theorem series_test (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    sameSpectrum m n ↔ series m = series n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have det_identity (k : ℕ) : U * ((granvik (k+1)).charpolyRev : S) = (1-t*U*series (k+1))*U^(k+1) := OMA.R_oeis_a275345_R3.determinant_formula k
  rw [reverse_test]
  have hu : U ≠ 0 := by
    intro h; have h' := congrArg (PowerSeries.constantCoeff (R:=ℂ)) h; simp at h'
  have hx : (t:S) ≠ 0 := PowerSeries.X_ne_zero
  have fac : U * (((granvik (m+1)).charpolyRev:S)*U^(n+1)) =
      (1-t*U*series (m+1))*(U^(m+1)*U^(n+1)) := by rw [← mul_assoc,det_identity]; ring
  have gac : U * (((granvik (n+1)).charpolyRev:S)*U^(m+1)) =
      (1-t*U*series (n+1))*(U^(m+1)*U^(n+1)) := by rw [← mul_assoc,det_identity]; ring
  have hnz := mul_ne_zero (pow_ne_zero (m+1) hu) (pow_ne_zero (n+1) hu)
  rw [← mul_right_inj' hu,fac,gac,mul_left_inj' hnz,sub_right_inj,mul_right_inj' (mul_ne_zero hx hu)]

private theorem series_eq_iff (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) : series m = series n ↔ sig m = sig n := by
  constructor
  · intro h; apply (zeta_powers_identify m n hm hn).mp
    intro k; have hc := congrArg (PowerSeries.coeff (k+1)) h
    simp only [series,PowerSeries.coeff_mk] at hc; exact_mod_cast hc
  · intro h
    have empty (a : ℕ) (ha : a ≠ 0) : sig a = 0 ↔ a=1 := by simp [sig,ha]
    have he : m=1 ↔ n=1 := by rw [← empty m hm,← empty n hn,h]
    ext k; simp only [series,PowerSeries.coeff_mk]; cases k with
    | zero => simp [ArithmeticFunction.one_apply,he]
    | succ k => rw [(zeta_powers_identify m n hm hn).mpr h k]

/-- The non-unit eigenvalues, counted with their algebraic multiplicities,
    determine and are determined by the multiset of prime exponents. -/
theorem spectrum_identifies_signature (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    sameSpectrum m n ↔ sig m = sig n := (series_test m n hm hn).trans (series_eq_iff m n hm.ne' hn.ne')

end
end DivisorSpectrum

theorem OMA.solution : OMA.R_oeis_a275345_R3.H2 := fun m n hm hn =>
  ⟨DivisorSpectrum.spectrum_identifies_signature m n hm hn,DivisorSpectrum.zeta_powers_identify m n hm.ne' hn.ne'⟩
