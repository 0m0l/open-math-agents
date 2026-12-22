import OMAReductions.R_mo_491655_R1_H1_R1
import Mathlib

-- Adapted from proofs/mo-491655.R1.H2.lean on open-math-agents main (Apache-2.0)

section
open LaurentPolynomial
namespace MO491655
variable {R : Type*} [CommRing R]
lemma toLaurent_coeff_nat (q : Polynomial R) (n : ℕ) : (Polynomial.toLaurent q).coeff (n:ℤ) = q.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective _ n

lemma coeff_T_mul (k : ℤ) (f : LaurentPolynomial R) (n : ℤ) : (T k * f).coeff n = f.coeff (n - k) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]; congr 1; ring

lemma coeff_C_mul' (c : R) (f : LaurentPolynomial R) (n : ℤ) : (C c * f).coeff n = c * f.coeff n := by
  rw [← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]; simp
end MO491655
end

section

/-!
# MO-491655 unified core, layer 0: central quadratic identity

Shared by H1 and H2: the registered `seq` coefficient, the bridge CT_z(α+βz+γ/z)^(p-1),
the threshold half-power identity and the pencil lemma all reduce to the two lemmas here.
-/

open Polynomial Finset

namespace MO491655

variable {R : Type*} [CommRing R]

lemma sum_range_even (n : ℕ) (g : ℕ → R) (hg : ∀ l ≤ n, ¬ Even l → g l = 0) :
    ∑ l ∈ range (n+1), g l = ∑ j ∈ range (n/2+1), g (2*j) := by
  symm
  rw [← Finset.sum_image (s := range (n/2+1)) (g := fun j => 2*j) (f := g)
    (by intro x _ y _ h; simpa using h)]
  apply Finset.sum_subset
  · intro l hl; simp only [mem_image, mem_range] at hl ⊢; obtain ⟨j, hj, rfl⟩ := hl; omega
  · intro l hl hl'; simp only [mem_range] at hl; apply hg l (by omega); rintro ⟨j, rfl⟩; apply hl'
    simp only [mem_image, mem_range]; exact ⟨j, by omega, by ring⟩

lemma coeff_even_part (a c : R) (l : ℕ) :
    ((C a * X^2 + C c)^l).coeff l = if Even l then (l.choose (l/2) : R) * (a*c)^(l/2) else 0 := by
  rw [add_pow, finsetSum_coeff]
  have : ∀ i ∈ range (l+1), ((C a * X^2)^i * (C c)^(l-i) * (l.choose i : R[X])).coeff l
      = if l = 2*i then (l.choose i : R) * a^i * c^(l-i) else 0 := by
    intro i _
    rw [show (C a * X^2)^i * (C c)^(l-i) * (l.choose i : R[X])
        = C ((l.choose i : R) * a^i * c^(l-i)) * X^(2*i) by simp only [map_mul, map_pow, map_natCast]; ring,
      coeff_C_mul_X_pow]
  rw [sum_congr rfl this]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [sum_eq_single j]
    · simp only [if_pos (show j + j = 2*j by ring), show (j+j)/2 = j by omega,
        show j + j - j = j by omega, mul_pow]; ring
    · intro i _ hi; rw [if_neg]; omega
    · intro hj; simp only [mem_range] at hj; omega
  · apply sum_eq_zero; intro i _; rw [if_neg]; rintro rfl; exact h ⟨i, by ring⟩

/-- Coefficient of `X^n` in `(aX²+bX+c)^n`: the registered `seq` shape. -/
theorem coeff_trinomial (a b c : R) (n : ℕ) :
    ((C a * X^2 + C b * X + C c)^n).coeff n =
      ∑ j ∈ range (n/2+1), (n.choose (2*j) * Nat.centralBinom j : R) * (a*c)^j * b^(n-2*j) := by
  rw [show C a * X^2 + C b * X + C c = C b * X + (C a * X^2 + C c) by ring, add_pow,
    finsetSum_coeff]
  have : ∀ k ∈ range (n+1), ((C b * X)^k * (C a * X^2 + C c)^(n-k) * (n.choose k : R[X])).coeff n
      = (n.choose k : R) * b^k * ((C a * X^2 + C c)^(n-k)).coeff (n-k) := by
    intro k hk
    rw [show (C b * X)^k * (C a * X^2 + C c)^(n-k) * (n.choose k : R[X])
        = X^k * (C ((n.choose k : R) * b^k) * (C a * X^2 + C c)^(n-k)) by
          simp only [map_mul, map_pow, map_natCast]; ring,
      coeff_X_pow_mul', if_pos (by simp at hk; omega), coeff_C_mul]
  rw [sum_congr rfl this, ← sum_range_reflect]
  simp only [coeff_even_part]
  simp only [Nat.add_sub_cancel]
  rw [sum_range_even n]
  · apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
    have h1 : n - (n - 2*j) = 2*j := by omega
    rw [h1, if_pos ⟨j, by ring⟩, show 2*j/2 = j by omega, Nat.choose_symm (by omega : 2*j ≤ n),
      Nat.centralBinom_eq_two_mul_choose]; ring
  · intro l hln hl
    rw [show n - (n - l) = l by omega, if_neg hl, mul_zero]

/-! ## Characteristic p -/

section CharP
variable {p : ℕ} [Fact p.Prime]

-- The next four lemmas are the public helpers of the kernel-checked reduction `mo-491655.R1_1.lean`.
theorem cast_ne {k : ℕ} (hk : k<p) (h0 : k≠0) : (k:ZMod p)≠0 := by
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  exact fun hd => (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd).not_gt hk

theorem choose_top (k : ℕ) (hk : k < p) : ((p-1).choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : k < p := by omega
    have hz := cast_ne hk (Nat.succ_ne_zero k)
    have h := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.choose_succ_right_eq (p-1) k)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (show k≤p-1 by omega),Nat.cast_sub (show 1 ≤ p by omega),ZMod.natCast_self,
      zero_sub,ih h1] at h
    apply mul_right_cancel₀ hz
    simp only [Nat.cast_succ]
    calc
      _ = (-1:ZMod p)^k * (-1-(k:ZMod p)) := h
      _ = _ := by simp only [pow_succ]; ring

theorem half_mod (m : ℕ) (hm : 2*m+1=p) : 2*(m:ZMod p) = -1 := by
  have h := congrArg (fun t:ℕ => (t:ZMod p)) hm
  push_cast at h
  rw [ZMod.natCast_self] at h
  linear_combination h

theorem central_half (m : ℕ) (hm : 2*m+1=p) (k : ℕ) (hk : k ≤ m) :
    (Nat.centralBinom k : ZMod p) = (-4)^k*(m.choose k:ZMod p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz := cast_ne (p:=p) (k:=k+1) (by omega) (by omega)
    have hc := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    have hb := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.choose_succ_right_eq m k)
    have hh := half_mod m hm
    push_cast [Nat.cast_sub (by omega : k ≤ m)] at hc hb
    rw [ih (by omega)] at hc
    apply mul_left_cancel₀ hz
    simp only [Nat.cast_succ,pow_succ]
    calc
      _ = 2*(2*(k:ZMod p)+1)*((-4)^k*(m.choose k:ZMod p)) := hc
      _ = _ := by
        linear_combination 2*((-4:ZMod p)^k)*(m.choose k:ZMod p)*hh + 4*((-4:ZMod p)^k)*hb

/-- Transport a natural-number congruence mod p into any characteristic-p ring. -/
lemma cast_of_zmod [CharP R p] {u v : ℕ} {w : ℤ} (h : (u : ZMod p) = w * (v : ZMod p)) :
    (u : R) = w * (v : R) := by
  have := congrArg (ZMod.castHom (dvd_refl p) R) h
  simpa using this

/-- Central quadratic identity (P02.1): `[u^(p-1)](au²+bu+c)^(p-1) = (b²-4ac)^((p-1)/2)`
in every commutative ring of characteristic `p`. -/
theorem central_quadratic [CharP R p] (m : ℕ) (hm : 2*m+1 = p) (a b c : R) :
    ((C a * X^2 + C b * X + C c)^(2*m)).coeff (2*m) = (b^2 - 4*a*c)^m := by
  rw [coeff_trinomial, show 2*m/2 = m by omega,
    show b^2 - 4*a*c = (-4*(a*c)) + b^2 by ring, add_pow]
  apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  have key : (((2*m).choose (2*j) * Nat.centralBinom j : ℕ) : ZMod p)
      = ((-4)^j : ℤ) * (m.choose j : ZMod p) := by
    push_cast
    rw [show 2*m = p-1 by omega, choose_top (2*j) (by omega), central_half m hm j (by omega)]
    simp [pow_mul]
  have := cast_of_zmod (R := R) key
  push_cast at this
  rw [this, show 2*m - 2*j = 2*(m-j) by omega, pow_mul]; ring

end CharP

/-! ## The quadratic pencil (P02.Pencil) -/

/-- `C_m(A,B) = [u^m](u²+Au+B)^m`. -/
def Cm (m : ℕ) (A B : R) : R :=
  ∑ j ∈ range (m/2+1), (m.choose (2*j) * Nat.centralBinom j : R) * A^(m-2*j) * B^j

lemma Cm_eq_coeff (m : ℕ) (A B : R) :
    Cm m A B = ((C 1 * X^2 + C A * X + C B)^m).coeff m := by
  rw [coeff_trinomial, Cm]; apply sum_congr rfl; intros; ring

lemma Cm_neg (m : ℕ) (A B : R) : Cm m (-A) B = (-1)^m * Cm m A B := by
  rw [Cm, Cm, mul_sum]; apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  rw [neg_pow A, show (-1:R)^m = (-1)^(m-2*j) * ((-1)^2)^j by
    rw [← pow_mul, ← pow_add, show m - 2*j + 2*j = m by omega]]
  simp; ring

open Polynomial.Bivariate in
lemma coeff_swap (P : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [(monomial n).map_add, map_add, coeff_add, hf, hg]
    | monomial k r =>
      rw [Bivariate.swap_monomial_monomial]; simp only [coeff_monomial]
      by_cases h1 : k = i <;> by_cases h2 : n = j <;> simp [h1, h2, coeff_monomial]

open Polynomial.Bivariate in
/-- Pencil lemma (P02.Pencil). For quadratics f, g over a ring of characteristic p = 2m+1,
`[u^(p-1)](fg)^m = C_m(4L, Δf·Δg)` with `4L = 4ah+4cd-2be`. No splitting or GL₂ covariance. -/
theorem pencil {p : ℕ} [Fact p.Prime] [CharP R p] (m : ℕ) (hm : 2*m+1 = p) (a b c d e h : R) :
    (((C a * X^2 + C b * X + C c) * (C d * X^2 + C e * X + C h))^m).coeff (2*m)
      = Cm m (4*a*h + 4*c*d - 2*b*e) ((b^2-4*a*c)*(e^2-4*d*h)) := by
  set f : R[X] := C a * X^2 + C b * X + C c with hf
  set g : R[X] := C d * X^2 + C e * X + C h with hg
  set F : R[X][Y] := C (C a + X * C d) * Y^2 + C (C b + X * C e) * Y + C (C c + X * C h) with hF
  -- inner extraction: F is the quadratic f + T g in Y over R[T]
  have hA := central_quadratic (R := R[X]) m hm (C a + X * C d) (C b + X * C e) (C c + X * C h)
  have hD : (C b + X * C e)^2 - 4*(C a + X * C d)*(C c + X * C h)
      = C (e^2-4*d*h) * X^2 + C (-(4*a*h + 4*c*d - 2*b*e)) * X + C (b^2-4*a*c) := by
    simp only [map_sub, map_mul, map_pow, map_neg, map_add, map_ofNat]; ring
  rw [hD] at hA
  -- outer extraction after swapping the two variables
  have hS : Bivariate.swap F = Y * C g + C f := by
    simp only [hF, map_add, map_mul, map_pow, Bivariate.swap_C_C, Bivariate.swap_X,
      Bivariate.swap_Y]
    rw [hf, hg]; simp only [map_add, map_mul, map_pow]; ring_nf
  have hT : ((Bivariate.swap F)^(2*m)).coeff m = ((2*m).choose m : R[X]) * (f*g)^m := by
    rw [hS, add_pow, finsetSum_coeff]
    have : ∀ k ∈ range (2*m+1), ((Y * C g)^k * (C f)^(2*m-k) * ((2*m).choose k : R[X][Y])).coeff m
        = if m = k then ((2*m).choose k : R[X]) * g^k * f^(2*m-k) else 0 := by
      intro k _
      rw [show (Y * C g)^k * (C f)^(2*m-k) * ((2*m).choose k : R[X][Y])
          = C (((2*m).choose k : R[X]) * g^k * f^(2*m-k)) * Y^k by
            simp only [map_mul, map_pow, map_natCast]; ring, coeff_C_mul_X_pow]
    rw [sum_congr rfl this, sum_ite_eq, if_pos (by simp; omega), show 2*m-m = m by omega]; ring_nf
  have hE := coeff_swap (F^(2*m)) m (2*m)
  rw [map_pow, hT, hA] at hE
  rw [show ((2*m).choose m : R[X]) = C ((2*m).choose m : R) by simp, coeff_C_mul] at hE
  have hc : (((2*m).choose m : ℕ) : R) = ((-1)^m : ℤ) * ((1:ℕ) : R) :=
    cast_of_zmod (p := p) (by rw [show 2*m = p-1 by omega, choose_top m (by omega)]; simp)
  push_cast at hc
  rw [hc, coeff_trinomial] at hE
  have hN : Cm m (-(4*a*h + 4*c*d - 2*b*e)) ((b^2-4*a*c)*(e^2-4*d*h))
      = ∑ j ∈ range (m/2+1), (m.choose (2*j) * Nat.centralBinom j : R) *
          ((e^2-4*d*h)*(b^2-4*a*c))^j * (-(4*a*h + 4*c*d - 2*b*e))^(m-2*j) := by
    rw [Cm]; apply sum_congr rfl; intros; ring
  rw [← hN, Cm_neg] at hE
  have h1 : ((-1:R)^m)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-1:R)^m * hE - (((f*g)^m).coeff (2*m) - Cm m (4*a*h + 4*c*d - 2*b*e)
    ((b^2-4*a*c)*(e^2-4*d*h))) * h1

/-- Weighted homogeneity `C_m(λA, λ²B) = λ^m C_m(A,B)` (used for the 16- and -16c-rescalings). -/
lemma Cm_smul (m : ℕ) (l A B : R) : Cm m (l*A) (l^2*B) = l^m * Cm m A B := by
  rw [Cm, Cm, mul_sum]; apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  rw [show l^m = l^(m-2*j) * (l^2)^j by rw [← pow_mul, ← pow_add]; congr 1; omega]; ring

end MO491655

end

section
open Polynomial Finset

namespace MO491655

variable {S : Type*} [CommRing S]

lemma coeff_pow_add_CX (P : S[X]) (e : S) (n : ℕ) :
    ((P + C e * X)^n).coeff n = ∑ k ∈ range (n+1), (n.choose k : S) * e^(n-k) * (P^k).coeff k := by
  rw [add_pow, finsetSum_coeff]; apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  rw [show P^k * (C e * X)^(n-k) * (n.choose k : S[X]) = C ((n.choose k : S) * e^(n-k)) * P^k * X^(n-k) by
    simp only [map_mul, map_pow, map_natCast]; ring, coeff_mul_X_pow', if_pos (by omega), coeff_C_mul,
    show n - (n-k) = k by omega]

variable {F : Type*} [CommRing F]

noncomputable def α0 : F[X] := (1+X)*(X+2)
noncomputable def β0 : F[X] := 2*(1+X)

noncomputable def Nk (F : Type*) [CommRing F] (k : ℕ) : F :=
  ∑ j ∈ range (k+1), ((k.choose j)^2 : F) * (((α0 : F[X])^(k-j) * β0^j).coeff k)^2

end MO491655
end

section

/-!
# Pairing: the diagonal numbers through the pencil

`Σ_k (τz)^{2m-k} A_k(z) B_k(z) = [u^{2m}](f g)^m = C_m(4L, δ)` over `F[τ][z]`, where
`A_k = [x^k](x²+(3+2z)x+2+2z)^k`, `B_k = [y^k](zy²+(3z+2)y+2+2z)^k`, and `[z^k](A_k B_k) = N_k`.
-/

open Polynomial Finset

namespace MO491655

variable {B : Type*} [CommRing B]

lemma coeff_sum_monomials (a : ℕ → B) (n j : ℕ) :
    (∑ i ∈ range (n+1), C (a i) * X^i).coeff j = if j < n+1 then a j else 0 := by
  rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]; simp [mem_range]

lemma coeff_mul_sums (a b : ℕ → B) (k : ℕ) :
    ((∑ i ∈ range (k+1), C (a i) * X^i) * (∑ l ∈ range (k+1), C (b l) * X^l)).coeff k
      = ∑ i ∈ range (k+1), a i * b (k-i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [coeff_sum_monomials, coeff_sum_monomials, if_pos hi, if_pos (by omega)]

lemma coeff_mul_sums_rev (a b : ℕ → B) (n : ℕ) :
    ((∑ k ∈ range (n+1), C (a k) * X^(n-k)) * (∑ l ∈ range (n+1), C (b l) * X^l)).coeff n
      = ∑ k ∈ range (n+1), a k * b k := by
  have e : ∑ k ∈ range (n+1), C (a k) * X^(n-k) = ∑ i ∈ range (n+1), C (a (n-i)) * X^i := by
    rw [← sum_range_reflect]; apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
    rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]
  rw [e, coeff_mul_sums, ← sum_range_reflect]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]

lemma coeff_add_smul_pow (P Q : B[X]) (t : B) (k n : ℕ) :
    ((P + C t * Q)^k).coeff n = ∑ i ∈ range (k+1), (k.choose i : B) * t^i * (P^(k-i) * Q^i).coeff n := by
  rw [add_comm, add_pow, finsetSum_coeff]; apply sum_congr rfl; intro i _
  rw [show (C t * Q)^i * P^(k-i) * (k.choose i : B[X]) = C ((k.choose i : B) * t^i) * (P^(k-i) * Q^i) by
    simp only [map_mul, map_pow, map_natCast]; ring, coeff_C_mul]

variable {p : ℕ} [Fact p.Prime] [CharP B p]

lemma quad_expand (m : ℕ) (hm : 2*m+1 = p) (r s u : B) :
    ((r - u)^2 - 4*s)^m = ∑ k ∈ range (2*m+1),
      ((2*m).choose k : B) * (-u)^(2*m-k) * ((X^2 + C r * X + C s)^k).coeff k := by
  have h := central_quadratic (R := B) m hm 1 (r - u) s
  rw [show C 1 * X^2 + C (r - u) * X + C s = (X^2 + C r * X + C s) + C (-u) * X by
    simp only [map_one, map_sub, map_neg]; ring, coeff_pow_add_CX, mul_one] at h
  exact h.symm

lemma quad_expand2 (m : ℕ) (hm : 2*m+1 = p) (q r s u c : B) :
    ((u*r - c)^2 - 4*(u*q)*(u*s))^m = ∑ k ∈ range (2*m+1),
      ((2*m).choose k : B) * (-c)^(2*m-k) * u^k * ((C q * X^2 + C r * X + C s)^k).coeff k := by
  have h := central_quadratic (R := B) m hm (u*q) (u*r - c) (u*s)
  rw [show C (u*q) * X^2 + C (u*r - c) * X + C (u*s) = C u * (C q * X^2 + C r * X + C s) + C (-c) * X by
    simp only [map_mul, map_sub, map_neg]; ring, coeff_pow_add_CX] at h
  rw [← h]; apply sum_congr rfl; intro k _
  rw [mul_pow, ← C_pow, coeff_C_mul]; ring

section Concrete
variable {F : Type*} [CommRing F]

/-- Coordinates on `E₁ = F[τ][z]`: `z = X`, `τ = C X`. -/
noncomputable abbrev zz : F[X][X] := X
noncomputable abbrev tt : F[X][X] := C X

noncomputable def Axk (F : Type*) [CommRing F] (k : ℕ) : F[X][X] :=
  ((X^2 + C (3 + 2*zz) * X + C (2 + 2*zz) : (F[X][X])[X])^k).coeff k
noncomputable def Ayk (F : Type*) [CommRing F] (k : ℕ) : F[X][X] :=
  ((C zz * X^2 + C (3*zz + 2) * X + C (2 + 2*zz) : (F[X][X])[X])^k).coeff k

lemma coeff_map_C_pow (P : B[X]) (k : ℕ) : ((P.map (C : B →+* B[X]))^k).coeff k = C ((P^k).coeff k) := by
  rw [← Polynomial.map_pow, coeff_map]

omit [Fact p.Prime] in
lemma nf_f (r s : F[X][X]) :
    (C 1 * X^2 + C (-2*r) * X + C (r^2-4*s) : (F[X][X])[X]) = (C r - X)^2 - 4 * C s := by
  simp only [map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat]; ring

omit [Fact p.Prime] in
lemma nf_g (s r' c q : F[X][X]) :
    (C (r'^2-4*q*s) * X^2 + C (-2*r'*c) * X + C (c^2) : (F[X][X])[X])
      = (X * C r' - C c)^2 - 4*(X * C q)*(X * C s) := by
  simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat]; ring

variable [CharP F p]

/-- Pairing identity: `Σ_k (τz)^{2m-k} A_k B_k = C_m(4L, δ)` (pencil applied to the two
central-quadratic generating functions). -/
theorem pairing (m : ℕ) (hm : 2*m+1 = p) :
    let r : F[X][X] := 3 + 2*zz
    let s : F[X][X] := 2 + 2*zz
    let r' : F[X][X] := 3*zz + 2
    let c : F[X][X] := tt * zz
    ∑ k ∈ range (2*m+1), c^(2*m-k) * Axk F k * Ayk F k
      = Cm m (4*1*c^2 + 4*(r^2-4*s)*(r'^2-4*zz*s) - 2*(-2*r)*(-2*r'*c))
          (((-2*r)^2 - 4*1*(r^2-4*s)) * ((-2*r'*c)^2 - 4*(r'^2-4*zz*s)*c^2)) := by
  intro r s r' c
  have hP := pencil (R := F[X][X]) (p := p) m hm 1 (-2*r) (r^2-4*s) (r'^2-4*zz*s) (-2*r'*c) (c^2)
  rw [← hP]
  have hf := quad_expand (B := (F[X][X])[X]) m hm (C r) (C s) X
  have hg := quad_expand2 (B := (F[X][X])[X]) m hm (C zz) (C r') (C s) X (C c)
  rw [show ((C 1 * X^2 + C (-2*r) * X + C (r^2-4*s)) * (C (r'^2-4*zz*s) * X^2 + C (-2*r'*c) * X + C (c^2)))^m
      = ((C r - X)^2 - 4 * C s)^m * ((X * C r' - C c)^2 - 4*(X * C zz)*(X * C s))^m by
        rw [nf_f, nf_g]; exact mul_pow (M := (F[X][X])[X]) _ _ _,
    hf, hg]
  have e1 : ∀ k, ((X^2 + C (C r) * X + C (C s) : ((F[X][X])[X])[X])^k).coeff k = C (Axk F k) := by
    intro k
    rw [show (X^2 + C (C r) * X + C (C s) : ((F[X][X])[X])[X])
        = (X^2 + C r * X + C s : (F[X][X])[X]).map C by simp, coeff_map_C_pow]; rfl
  have e2 : ∀ k, ((C (C zz) * X^2 + C (C r') * X + C (C s) : ((F[X][X])[X])[X])^k).coeff k = C (Ayk F k) := by
    intro k
    rw [show (C (C zz) * X^2 + C (C r') * X + C (C s) : ((F[X][X])[X])[X])
        = (C zz * X^2 + C r' * X + C s : (F[X][X])[X]).map C by simp, coeff_map_C_pow]; rfl
  simp only [e1, e2]
  rw [show ∑ k ∈ range (2*m+1), ((2*m).choose k : (F[X][X])[X]) * (-X)^(2*m-k) * C (Axk F k)
      = ∑ k ∈ range (2*m+1), C (((2*m).choose k : F[X][X]) * (-1)^(2*m-k) * Axk F k) * X^(2*m-k) by
        apply sum_congr rfl; intros; simp only [map_mul, map_pow, map_neg, map_one,
          map_natCast]; ring,
    show ∑ k ∈ range (2*m+1), ((2*m).choose k : (F[X][X])[X]) * (-C c)^(2*m-k) * X^k * C (Ayk F k)
      = ∑ k ∈ range (2*m+1), C (((2*m).choose k : F[X][X]) * (-c)^(2*m-k) * Ayk F k) * X^k by
        apply sum_congr rfl; intros; simp only [map_mul, map_pow, map_neg, map_natCast]; ring,
    coeff_mul_sums_rev]
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  have hb : ((2*m).choose k : F[X][X]) = (-1)^k := by
    have := cast_of_zmod (R := F[X][X]) (p := p) (u := (2*m).choose k) (v := 1) (w := (-1)^k)
      (by rw [show 2*m = p-1 by omega, choose_top k (by omega)]; simp)
    simpa using this
  rw [hb, neg_pow c]
  have sq1 : ∀ j : ℕ, ((-1 : F[X][X])^j)^2 = 1 := fun j => by
    rw [← pow_mul]; exact Even.neg_one_pow (α := F[X][X]) (n := j*2) ⟨j, by ring⟩
  have : ((-1 : F[X][X])^k)^2 * ((-1)^(2*m-k))^2 = 1 := by rw [sq1, sq1, one_mul]
  linear_combination (-(c^(2*m-k) * Axk F k * Ayk F k)) * this

end Concrete

end MO491655

end

section

/-! # `[z^k](A_k B_k) = N_k` and the threshold polynomial `G(τ) = [z^{2m}] C_m(4L, δ)` -/

open Polynomial Finset

namespace MO491655

variable {F : Type*} [CommRing F]

noncomputable abbrev ρ : F →+* F[X][X] := (C : F[X] →+* F[X][X]).comp (C : F →+* F[X])

noncomputable def Xki (F : Type*) [CommRing F] (k i : ℕ) : F := (((α0 : F[X])^(k-i) * β0^i)).coeff k

lemma Axk_eq (k : ℕ) : Axk F k = ∑ i ∈ range (k+1), C (C ((k.choose i : F) * Xki F k i)) * X^i := by
  rw [Axk, show (X^2 + C (3 + 2*zz) * X + C (2 + 2*zz) : (F[X][X])[X])
      = (α0 : F[X]).map ρ + C zz * (β0 : F[X]).map ρ by
        simp [α0, β0, map_ofNat]; ring, coeff_add_smul_pow]
  apply sum_congr rfl; intro i _
  rw [← Polynomial.map_pow, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map, Xki]
  simp only [ρ, RingHom.coe_comp, Function.comp_apply, map_mul, map_natCast]; ring

lemma Ayk_eq (k : ℕ) : Ayk F k = ∑ l ∈ range (k+1), C (C ((k.choose l : F) * Xki F k (k-l))) * X^l := by
  rw [Ayk, show (C zz * X^2 + C (3*zz + 2) * X + C (2 + 2*zz) : (F[X][X])[X])
      = (β0 : F[X]).map ρ + C zz * (α0 : F[X]).map ρ by
        simp [α0, β0, map_ofNat]; ring, coeff_add_smul_pow]
  apply sum_congr rfl; intro l hl; simp only [mem_range] at hl
  rw [← Polynomial.map_pow, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map, Xki,
    show k - (k - l) = l by omega, mul_comm ((β0 : F[X])^(k-l))]
  simp only [ρ, RingHom.coe_comp, Function.comp_apply, map_mul, map_natCast]; ring

lemma diag_AB (k : ℕ) : (Axk F k * Ayk F k).coeff k = C (Nk F k) := by
  rw [Axk_eq, Ayk_eq, coeff_mul_sums, Nk, map_sum]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [show k - (k - i) = i by omega, Nat.choose_symm (by omega : i ≤ k)]
  simp only [Xki, map_mul, map_pow, map_natCast]; ring

/-- The threshold polynomial `G(τ) = Σ_{k≤2m} N_k τ^{2m-k}`. -/
noncomputable def Gt (F : Type*) [CommRing F] (m : ℕ) : F[X] :=
  ∑ k ∈ range (2*m+1), C (Nk F k) * X^(2*m-k)

variable {p : ℕ} [Fact p.Prime] [CharP F p]

theorem Gt_eq_pencil (m : ℕ) (hm : 2*m+1 = p) :
    let r : F[X][X] := 3 + 2*zz
    let s : F[X][X] := 2 + 2*zz
    let r' : F[X][X] := 3*zz + 2
    let c : F[X][X] := tt * zz
    Gt F m = (Cm m (4*1*c^2 + 4*(r^2-4*s)*(r'^2-4*zz*s) - 2*(-2*r)*(-2*r'*c))
          (((-2*r)^2 - 4*1*(r^2-4*s)) * ((-2*r'*c)^2 - 4*(r'^2-4*zz*s)*c^2))).coeff (2*m) := by
  intro r s r' c
  rw [← pairing (F := F) m hm, finsetSum_coeff, Gt]
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  rw [show c^(2*m-k) * Axk F k * Ayk F k = C (X^(2*m-k)) * (Axk F k * Ayk F k * X^(2*m-k)) by
      simp only [c, tt, zz, map_pow]; ring,
    coeff_C_mul, coeff_mul_X_pow', if_pos (by omega), show 2*m - (2*m-k) = k by omega, diag_AB]
  ring

end MO491655

end

section

/-!
# Outer extraction: `[z^{2m}] C_m(4L, δ) = [w^m] (w-4)^m K(w)`

With `w = z + 2 + z⁻¹`: `4L = z²·4L̃(w)`, `δ = z⁴·δ̃(w)`, so by homogeneity
`C_m(4L,δ) = z^{2m} K(w)`, `K = C_m(4L̃, δ̃)`; then `CT_z w^k = C(2k,k) = [w^m](w-4)^m w^k` for `k ≤ 2m`.
-/

open Polynomial Finset

namespace MO491655

variable {R : Type*} [CommRing R]

lemma Cm_map {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) (A B : R) :
    f (Cm m A B) = Cm m (f A) (f B) := by
  simp [Cm, map_sum, map_mul, map_pow, map_natCast]

lemma Cm_natDegree_le (m : ℕ) (A B : R[X]) (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 1) :
    (Cm m A B).natDegree ≤ 2*m := by
  apply natDegree_sum_le_of_forall_le; intro j hj; simp only [mem_range] at hj
  have h1 : ((m.choose (2*j) * Nat.centralBinom j : ℕ) : R[X]).natDegree ≤ 0 := by
    rw [natDegree_natCast]
  have := natDegree_mul_le_of_le (natDegree_mul_le_of_le h1 (natDegree_pow_le_of_le (m-2*j) hA))
    (natDegree_pow_le_of_le j hB)
  push_cast at this
  calc _ ≤ 0 + 2*(m-2*j) + 1*j := by simpa [mul_comm] using this
    _ ≤ 2*m := by omega

/-- `w = z + 2 + z⁻¹` in Laurent polynomials. -/
noncomputable abbrev wL : LaurentPolynomial R := LaurentPolynomial.T 1 + 2 + LaurentPolynomial.T (-1)

lemma wL_pow (k : ℕ) : (wL : LaurentPolynomial R)^k
    = LaurentPolynomial.T (-(k:ℤ)) * toLaurent ((1 + X : R[X])^(2*k)) := by
  have hw : (wL : LaurentPolynomial R) = LaurentPolynomial.T (-1) * toLaurent ((1 + X : R[X])^2) := by
    have hu : (LaurentPolynomial.T 1 : LaurentPolynomial R) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]; norm_num
    simp only [map_pow, map_add, map_one, Polynomial.toLaurent_X]
    linear_combination (-(LaurentPolynomial.T 1 : LaurentPolynomial R) - 2) * hu
  rw [hw, mul_pow, LaurentPolynomial.T_pow, ← map_pow, ← pow_mul, mul_comm 2 k]; congr 2; ring

lemma ct_wL_pow (k : ℕ) : ((wL : LaurentPolynomial R)^k).coeff 0 = (Nat.centralBinom k : R) := by
  rw [wL_pow, coeff_T_mul, zero_sub, neg_neg, toLaurent_coeff_nat, coeff_one_add_X_pow,
    Nat.centralBinom_eq_two_mul_choose]

variable {p : ℕ} [Fact p.Prime] [CharP R p]

lemma centralBinom_vanish (m : ℕ) (hm : 2*m+1 = p) (k : ℕ) (hk1 : m < k) (hk2 : k < p) :
    (Nat.centralBinom k : ZMod p) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hc := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    have hz := cast_ne (p:=p) (k:=k+1) hk2 (by omega)
    push_cast at hc
    apply (mul_eq_zero.mp _).resolve_left hz
    push_cast; rw [hc]
    rcases Nat.lt_or_ge m k with h | h
    · rw [ih h (by omega)]; ring
    · have : k = m := by omega
      subst this
      have : (2*(k:ZMod p)+1) = 0 := by
        have := congrArg (fun t:ℕ => (t:ZMod p)) hm; push_cast at this; rw [this]; exact ZMod.natCast_self p
      rw [this]; ring

/-- `CT_z K(w) = [w^m](w-4)^m K(w)` for `deg K ≤ 2m`. -/
theorem ct_w (m : ℕ) (hm : 2*m+1 = p) (K : R[X]) (hK : K.natDegree ≤ 2*m) :
    (Polynomial.eval₂ LaurentPolynomial.C wL K).coeff 0 = ((X - C 4)^m * K).coeff m := by
  rw [eval₂_eq_sum_range' _ (show K.natDegree < 2*m+1 by omega)]
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply]
  simp only [coeff_C_mul', ct_wL_pow]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show 2*m+1 = (m+1) + m by omega, sum_range_add]
  rw [show ∑ x ∈ range m, K.coeff (m+1+x) * (Nat.centralBinom (m+1+x) : R) = 0 by
    apply sum_eq_zero; intro x hx; simp only [mem_range] at hx
    have := cast_of_zmod (R := R) (p := p) (u := Nat.centralBinom (m+1+x)) (v := 0) (w := 0)
      (by rw [centralBinom_vanish m hm _ (by omega) (by omega)]; simp)
    simp at this; rw [this, mul_zero], add_zero]
  rw [← sum_range_reflect]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [show m + 1 - 1 - i = m - i by omega, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  have := cast_of_zmod (R := R) (p := p) (u := Nat.centralBinom (m-i)) (v := m.choose (m-i))
    (w := (-4)^(m-i)) (by rw [central_half m hm _ (by omega)]; push_cast; ring)
  rw [this, Nat.choose_symm (by omega)]; push_cast; ring

section Compose
variable {F : Type*} [CommRing F] [CharP F p]

/-- `K_τ(w) = C_m(4(4w²+4(1-3τ)w+(τ-1)²), 1024τ²w)` over `F[τ]`. -/
noncomputable def Kt (F : Type*) [CommRing F] (m : ℕ) : (F[X])[X] :=
  Cm m (4*(4*X^2 + 4*(1 - 3*C X)*X + (C X - 1)^2)) (1024*(C X)^2*X)

theorem Gt_eq_K (m : ℕ) (hm : 2*m+1 = p) : Gt F m = ((X - C 4)^m * Kt F m).coeff m := by
  rw [Gt_eq_pencil (F := F) m hm]
  set ψ : (F[X])[X] →+* LaurentPolynomial F[X] := eval₂RingHom LaurentPolynomial.C wL
  set Z : LaurentPolynomial F[X] := LaurentPolynomial.T 1
  have hu : Z * LaurentPolynomial.T (-1) = 1 := by simp only [Z, ← LaurentPolynomial.T_add]; norm_num
  have hw : Z * wL = (1 + Z)^2 := by simp only [wL]; linear_combination hu
  have hψX : ψ X = wL := by simp [ψ]
  have hψC : ∀ a, ψ (C a) = LaurentPolynomial.C a := fun a => by simp [ψ]
  have hz : toLaurent (zz : F[X][X]) = Z := Polynomial.toLaurent_X
  have ht : toLaurent (tt : F[X][X]) = LaurentPolynomial.C X := Polynomial.toLaurent_C _
  set τ : LaurentPolynomial F[X] := LaurentPolynomial.C X
  have hA : toLaurent ((4*1*(tt*zz)^2 + 4*((3+2*zz)^2-4*(2+2*zz))*((3*zz+2)^2-4*zz*(2+2*zz))
      - 2*(-2*(3+2*zz))*(-2*(3*zz+2)*(tt*zz))) : F[X][X])
      = Z^2 * ψ (4*(4*X^2 + 4*(1 - 3*C X)*X + (C X - 1)^2)) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg, hz, ht, hψX, hψC]
    linear_combination (-(16*(Z*wL + (1+Z)^2) + 16*(1 - 3*τ)*Z)) * hw
  have hδ : toLaurent ((((-2*(3+2*zz))^2 - 4*1*((3+2*zz)^2-4*(2+2*zz)))
      * ((-2*(3*zz+2)*(tt*zz))^2 - 4*((3*zz+2)^2-4*zz*(2+2*zz))*(tt*zz)^2)) : F[X][X])
      = (Z^2)^2 * ψ (1024*(C X)^2*X) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg, hz, ht, hψX, hψC]
    linear_combination (-1024*τ^2*Z^3) * hw
  rw [← toLaurent_coeff_nat, Cm_map, hA, hδ, Cm_smul, ← Cm_map, ← pow_mul, LaurentPolynomial.T_pow,
    coeff_T_mul]
  rw [show ((2*m : ℕ) : ℤ) - ((2*m : ℕ) : ℤ) * 1 = 0 by ring]
  exact ct_w m hm (Kt F m) (Cm_natDegree_le m _ _ (by compute_degree!) (by compute_degree!))

end Compose

end MO491655

end

section

/-!
# Directional reduction of the H2 core (dual numbers instead of multivariable calculus)

`R(a,b,c) = [w^m](w-4)^m C_m(w²+aw+c, bw)` is natural in the coefficient ring. Evaluating it over
square-zero extensions with one or two infinitesimals gives, with `H = R(-2,4,0)`,
`D_S = ∂ along (a,a²)`, `D_F = ∂ along (h-4,h²)` at the base point:
`Σ_{k<p} (8k+5) N_k = -(3H - 20 D_S - 4 D_F)`.
-/

open Polynomial Finset TrivSqZeroExt

namespace MO491655

noncomputable def Rf {A : Type*} [CommRing A] (m : ℕ) (a b c : A) : A :=
  ((X - C 4)^m * Cm m (X^2 + C a * X + C c) (C b * X)).coeff m

lemma Rf_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (m : ℕ) (a b c : A) :
    f (Rf m a b c) = Rf m (f a) (f b) (f c) := by
  have h4 : f 4 = 4 := map_ofNat f 4
  rw [Rf, Rf, ← coeff_map, Polynomial.map_mul, ← coe_mapRingHom, Cm_map]
  simp [h4]

section Dual
variable {F : Type*} [Field F]

abbrev D1 (F : Type*) [Field F] := TrivSqZeroExt F F
abbrev D2 (F : Type*) [Field F] := TrivSqZeroExt F (F × F)

/-- Base value and the two directional derivatives. -/
noncomputable def Hv (F : Type*) [Field F] (m : ℕ) : F := Rf m (-2) 4 0
noncomputable def DS (F : Type*) [Field F] (m : ℕ) : F :=
  (Rf (A := D1 F) m (inl (-2) + inr 1) (inl 4 + inr (-4)) 0).snd
noncomputable def DF (F : Type*) [Field F] (m : ℕ) : F :=
  (Rf (A := D1 F) m (inl (-2) + inr 1) (inl 4 + inr 4) 0).snd

lemma threshold_dir (m : ℕ) (h2 : (2:F) ≠ 0) :
    (Rf (A := D1 F) m (inl (-2) + inr (-3)) (inl 4 + inr 8) 0).snd = -(5/2) * DS F m - (1/2) * DF F m := by
  let L : (F × F) →ₗ[F] F := -(5/2 : F) • LinearMap.fst F F F - (1/2 : F) • LinearMap.snd F F F
  let σ := (TrivSqZeroExt.map L).toRingHom
  let π1 := (TrivSqZeroExt.map (LinearMap.fst F F F)).toRingHom
  let π2 := (TrivSqZeroExt.map (LinearMap.snd F F F)).toRingHom
  set y := Rf (A := D2 F) m (inl (-2) + inr (1,1)) (inl 4 + inr (-4,4)) 0
  have hσ : σ y = Rf (A := D1 F) m (inl (-2) + inr (-3)) (inl 4 + inr 8) 0 := by
    have hh : (2:F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
    rw [Rf_map]; congr 1
    · ext
      · simp [σ]
      · simp [σ, L, div_eq_mul_inv]; linear_combination (-3:F) * hh
    · ext
      · simp [σ]
      · simp [σ, L, div_eq_mul_inv]; linear_combination (8:F) * hh
    · simp
  have h1 : π1 y = Rf (A := D1 F) m (inl (-2) + inr 1) (inl 4 + inr (-4)) 0 := by
    rw [Rf_map]; simp [π1]
  have h2' : π2 y = Rf (A := D1 F) m (inl (-2) + inr 1) (inl 4 + inr 4) 0 := by
    rw [Rf_map]; simp [π2]
  rw [← hσ, DS, DF, ← h1, ← h2']
  simp [σ, π1, π2, L]

end Dual

section Taylor
variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [CharP F p] in
@[simp] lemma fst_ofNat' (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : TrivSqZeroExt F F).fst = OfNat.ofNat n := rfl
omit [Fact p.Prime] [CharP F p] in
@[simp] lemma snd_ofNat' (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : TrivSqZeroExt F F).snd = 0 := rfl

omit [Fact p.Prime] [CharP F p] in
lemma eps_pow (n : ℕ) : (inl 1 + inr 1 : D1 F)^n = inl 1 + inr (n:F) := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp; ring

/-- `G(τ) = 16^m R(1-3τ, 4τ², (τ-1)²/4)`. -/
lemma Gt_eq_Rf (m : ℕ) (hm : 2*m+1 = p) (h4 : (4:F) ≠ 0) :
    Gt F m = C ((16:F)^m) * Rf m (1 - 3*X) (4*X^2) (C 4⁻¹ * (X-1)^2) := by
  have hi : (4:F) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
  rw [Gt_eq_K (F := F) m hm, Kt, Rf, ← coeff_C_mul]
  have hA : (4*(4*X^2 + 4*(1 - 3*C X)*X + (C X - 1)^2) : F[X][X])
      = 16 * (X^2 + C (1 - 3*X) * X + C (C 4⁻¹ * (X-1)^2)) := by
    have : (C (C (4:F)⁻¹) : F[X][X]) * 4 = 1 := by
      rw [show (4 : F[X][X]) = C (C 4) by rw [map_ofNat C, map_ofNat C], ← C_mul, ← C_mul, mul_comm, hi]; simp
    simp only [map_mul, map_sub, map_one, map_pow, map_ofNat]
    linear_combination (-4 * (C X - 1)^2) * this
  have hB : (1024*(C X)^2*X : F[X][X]) = 16^2 * (C (4*X^2) * X) := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  have hC : (C (C ((16:F)^m)) : F[X][X]) = 16^m := by
    rw [map_pow, map_pow, map_ofNat C, map_ofNat C]
  rw [hA, hB, Cm_smul, hC, ← mul_assoc, mul_comm _ ((16:F[X][X])^m), mul_assoc]


lemma sums_of_dirs (m : ℕ) (hm : 2*m+1 = p) (h2 : (2:F) ≠ 0) :
    (∑ k ∈ range (2*m+1), Nk F k = (16:F)^m * Hv F m) ∧
    (∑ k ∈ range (2*m+1), Nk F k * ((2*m - k : ℕ) : F)
      = (16:F)^m * (-(5/2) * DS F m - (1/2) * DF F m)) := by
  have h4 : (4:F) ≠ 0 := by
    have : (4:F) = 2*2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  let φ : F[X] →+* D1 F := eval₂RingHom (inlHom F F) (inl 1 + inr 1)
  have hG := congrArg φ (Gt_eq_Rf (F := F) m hm h4)
  rw [map_mul, Rf_map] at hG
  have ha : φ (1 - 3*X) = inl (-2) + inr (-3) := by ext <;> (simp [φ]; try norm_num)
  have hb : φ (4*X^2) = inl 4 + inr 8 := by
    simp only [φ, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_ofNat]
    ext <;> (simp; try norm_num)
  have hX1 : φ (X - 1) = inr 1 := by ext <;> simp [φ]
  have hc : φ (C 4⁻¹ * (X-1)^2) = 0 := by
    rw [map_mul, map_pow, hX1, pow_two, inr_mul_inr]; simp
  rw [ha, hb, hc] at hG
  set y := Rf (A := D1 F) m (inl (-2) + inr (-3)) (inl 4 + inr 8) 0 with hy
  have hy1 : y.fst = Hv F m := by
    have := Rf_map (A := D1 F) (fstHom F F F).toRingHom m (inl (-2) + inr (-3)) (inl 4 + inr 8) 0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fstHom_apply] at this
    rw [this, Hv]; simp
  have hy2 : y.snd = -(5/2) * DS F m - (1/2) * DF F m := threshold_dir m h2
  have hφC : ∀ a : F, φ (C a) = inl a := fun a => by simp [φ]
  have hφX : φ X = inl 1 + inr 1 := by simp [φ]
  have hfst := congrArg TrivSqZeroExt.fst hG
  have hsnd := congrArg TrivSqZeroExt.snd hG
  simp only [Gt, map_sum, map_mul, map_pow, hφC, hφX, eps_pow, fst_sum, snd_sum, fst_mul, snd_mul,
    fst_inl, snd_inl, fst_add, snd_add, fst_inr, snd_inr, smul_eq_mul,
    zero_add, add_zero, mul_one,
    fst_pow, snd_pow, smul_zero, mul_zero, hy1, hy2] at hfst hsnd
  exact ⟨hfst, hsnd⟩

end Taylor
end MO491655
end

section

/-!
# Finite Legendre/Clausen square in characteristic `p = 2m+1`

`A(x) = Σ C(m,2j) C(2j,j) (x/4)^j` (so `Cm m 1 B = A(4B)`) and `W(z) = Σ C(m,j)² C(m,2j) z^j` satisfy
`A(x)² = W(4x(1-x))` in `K[X]`. Proof: coefficient recurrences ⇒ θ-ODEs; `A²` satisfies the symmetric
square `L₃`; `L₃(W∘z) = (1-2x)·(L_W W)∘z` (fixed identity); uniqueness at `x = 0` (indicial `8n³`).
-/

open Polynomial Finset

namespace MO491655

variable {K : Type*} [Field K]

noncomputable def th (P : K[X]) : K[X] := X * derivative P

lemma coeff_th (P : K[X]) (n : ℕ) : (th P).coeff n = n * P.coeff n := by
  rcases n with _ | n
  · simp [th]
  · rw [th, coeff_X_mul, coeff_derivative]; push_cast; ring

lemma coeff_sum_mono (c : ℕ → K) (N n : ℕ) (hc : ∀ j, N ≤ j → c j = 0) :
    (∑ j ∈ range N, C (c j) * X^j).coeff n = c n := by
  rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  rw [sum_ite_eq]; split_ifs with h
  · rfl
  · simp only [mem_range, not_lt] at h; exact (hc n h).symm

lemma th2_eq (P : K[X]) : th (th P) = X * derivative P + X^2 * derivative (derivative P) := by
  simp only [th, derivative_mul, derivative_X]; ring
lemma th3_eq (P : K[X]) : th (th (th P)) = X * derivative P + 3 * X^2 * derivative (derivative P)
    + X^3 * derivative (derivative (derivative P)) := by
  rw [th, th2_eq]; simp only [derivative_mul, derivative_add, derivative_X, derivative_X_pow]
  simp only [Nat.cast_ofNat, map_ofNat]; ring

/-- Symmetric square of the Legendre operator (cleared, divided by 32). -/
noncomputable def L3op (Y : K[X]) : K[X] :=
  8 * X^2 * (1 - X)^2 * derivative (derivative (derivative Y))
  + 24 * X * (1 - X) * (1 - 2*X) * derivative (derivative Y)
  + (8 * (1 - 2*X)^2 - 22 * X * (1 - X)) * derivative Y - 3 * (1 - 2*X) * Y

lemma L3op_sub (P Q : K[X]) : L3op (P - Q) = L3op P - L3op Q := by
  simp only [L3op, derivative_sub]; ring

/-- `L₃ = x⁻¹(8θ³ + x(-16θ³-24θ²-14θ-3) + x²(8θ³+24θ²+22θ+6))`. -/
lemma X_mul_L3op (E : K[X]) : X * L3op E = 8 * th (th (th E))
    + X * (-16 * th (th (th E)) - 24 * th (th E) - 14 * th E - 3 * E)
    + X^2 * (8 * th (th (th E)) + 24 * th (th E) + 22 * th E + 6 * E) := by
  rw [th3_eq, th2_eq, L3op, th]; ring


/-- Legendre operator in D-form. -/
noncomputable def E2op (A : K[X]) : K[X] :=
  16 * X * (1 - X) * derivative (derivative A) + 16 * (1 - 2*X) * derivative A - 3 * A
/-- Third-order operator annihilating `W`, in D-form. -/
noncomputable def EWop (W : K[X]) : K[X] :=
  32 * X^2 * (1 - X) * derivative (derivative (derivative W))
  + (96 * X - 144 * X^2) * derivative (derivative W) + (32 - 102 * X) * derivative W - 3 * W

/-- Symmetric square. -/
lemma L3op_sq (A : K[X]) : L3op (A^2) = (3 * X * (1 - X) * derivative A + (1 - 2*X) * A) * E2op A
    + X * (1 - X) * A * derivative (E2op A) := by
  rw [sq]
  simp only [L3op, E2op, derivative_mul, derivative_sub, derivative_add, derivative_X,
    derivative_one, derivative_ofNat]
  ring

/-- Pull-back along `z = 4x - 4x²`. -/
lemma L3op_comp (W : K[X]) : L3op (W.comp (4 * X - 4 * X^2)) =
    (1 - 2*X) * (EWop W).comp (4 * X - 4 * X^2) := by
  set z : K[X] := 4 * X - 4 * X^2 with hzdef
  have d1 : derivative z = 4 - 8 * X := by
    rw [hzdef, derivative_sub, derivative_mul, derivative_mul, derivative_X_sq]
    simp only [derivative_ofNat, derivative_X]; rw [show (C 2 : K[X]) = 2 from map_ofNat C 2]; ring
  have d2 : derivative (4 - 8 * X : K[X]) = -8 := by
    rw [derivative_sub, derivative_mul]; simp
  have d3 : derivative (-8 : K[X]) = 0 := by rw [derivative_neg]; simp
  have hc : ∀ Q : K[X], derivative (Q.comp z) = (4 - 8 * X) * (derivative Q).comp z := by
    intro Q; rw [derivative_comp, d1]
  have y1 := hc W
  have y2 : derivative (derivative (W.comp z)) = -8 * (derivative W).comp z
      + (4 - 8 * X)^2 * (derivative (derivative W)).comp z := by
    rw [y1, derivative_mul, d2, hc]; ring
  have y3 : derivative (derivative (derivative (W.comp z))) = -24 * (4 - 8 * X) * (derivative (derivative W)).comp z
      + (4 - 8 * X)^3 * (derivative (derivative (derivative W))).comp z := by
    rw [y2, derivative_add, derivative_mul, derivative_mul, derivative_pow, d2, hc, hc]
    simp only [derivative_neg, derivative_ofNat, neg_zero, zero_mul, zero_add, Nat.cast_ofNat, map_ofNat]; ring
  rw [L3op, y3, y2, y1, EWop]
  simp only [mul_comp, add_comp, sub_comp, pow_comp, ofNat_comp, one_comp]
  rw [show (X : K[X]).comp z = z from X_comp, hzdef]; ring

lemma X_mul_cancel {P Q : K[X]} (h : X * P = X * Q) : P = Q := mul_left_cancel₀ X_ne_zero h

lemma L3_unique {p : ℕ} [Fact p.Prime] [CharP K p] (h2 : (2:K) ≠ 0) (E : K[X])
    (hdeg : E.natDegree < p) (h0 : E.coeff 0 = 0) (hL : L3op E = 0) : E = 0 := by
  have key := X_mul_L3op E
  rw [hL, mul_zero] at key
  have hall : ∀ n, E.coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases lt_or_ge n p with hnp | hnp
      · rcases n with _ | n
        · exact h0
        · have hc := congrArg (fun q => q.coeff (n+1)) key
          simp only [coeff_zero, coeff_add, coeff_X_mul, show (8 : K[X]) = C 8 from rfl,
            show (16 : K[X]) = C 16 from rfl, show (24 : K[X]) = C 24 from rfl,
            show (14 : K[X]) = C 14 from rfl, show (3 : K[X]) = C 3 from rfl,
            show (22 : K[X]) = C 22 from rfl, show (6 : K[X]) = C 6 from rfl, coeff_C_mul, coeff_sub,
            coeff_th, ← C_neg, ih n (by omega)] at hc
          rcases n with _ | k
          · simp [coeff_X_pow_mul'] at hc
            have : (8:K) ≠ 0 := by rw [show (8:K) = 2*2*2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
            exact hc.resolve_left this
          · rw [show k + 1 + 1 = k + 2 by ring, coeff_X_pow_mul', if_pos (by omega),
              show k + 2 - 2 = k by omega] at hc
            simp only [coeff_add, coeff_C_mul, coeff_th, ih k (by omega)] at hc
            have hn : ((k+2 : ℕ) : K) ≠ 0 := by
              rw [Ne, CharP.cast_eq_zero_iff K p]; intro hd
              exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
            have h8 : (8:K) ≠ 0 := by rw [show (8:K) = 2*2*2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
            have : (8 * ((k+2:ℕ):K)^3) * E.coeff (k+2) = 0 := by push_cast at hc ⊢; linear_combination -hc
            exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h8 (pow_ne_zero _ hn))
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  ext n; simp [hall n]

section CharP
variable {p m : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- `a_j = C(m,2j) C(2j,j) 4^{-j}`. -/
noncomputable def aS (K : Type*) [Field K] (m j : ℕ) : K := (m.choose (2*j) * Nat.centralBinom j : K) * (4:K)⁻¹^j
/-- `w_j = C(m,j)² C(m,2j)`. -/
noncomputable def wS (K : Type*) [Field K] (m j : ℕ) : K := (m.choose j : K)^2 * m.choose (2*j)

omit hp in
lemma two_cast_sub (hm : 2*m+1 = p) {k : ℕ} (hk : k ≤ m) : 2 * ((m - k : ℕ) : K) = -(2*k+1) := by
  have : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
  push_cast [Nat.cast_sub hk] at this ⊢; linear_combination this

omit hp in
lemma aS_rec (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) (n : ℕ) :
    16 * ((n:K)+1)^2 * aS K m (n+1) = (4*n+1) * (4*n+3) * aS K m n := by
  have h4 : (4:K) * 4⁻¹ = 1 := mul_inv_cancel₀ (by rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h2 h2)
  have hc := congrArg (fun t : ℕ => (t:K)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at hc
  have e1 := Nat.choose_succ_right_eq m (2*n)
  have e2 := Nat.choose_succ_right_eq m (2*n+1)
  have hcast : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
  push_cast at hcast
  unfold aS
  rcases le_or_gt (2*n+1) m with h | h
  · have c1 := congrArg (fun t : ℕ => (t:K)) e1
    have c2 := congrArg (fun t : ℕ => (t:K)) e2
    push_cast [Nat.cast_sub (by omega : 2*n ≤ m), Nat.cast_sub h] at c1 c2
    rw [show 2*(n+1) = 2*n+1+1 by ring, pow_succ]
    set i := (4:K)⁻¹
    set cb0 := (Nat.centralBinom n : K)
    set C0 := (m.choose (2*n) : K); set C1 := (m.choose (2*n+1) : K); set C2 := (m.choose (2*n+1+1) : K)
    linear_combination (16 * i * i^n * ((n:K)+1) * C2) * hc + (16 * i * i^n * (2*(n:K)+1) * cb0) * c2
      + (16 * i * i^n * cb0 * ((m:K) - (2*n+1))) * c1
      + (4 * i^n * cb0 * C0 * ((m:K) - (2*n+1)) * ((m:K) - 2*n)) * h4
      + (i^n * cb0 * C0 * (2*(m:K) + 1 - 8*n - 4)) * hcast
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < 2*(n+1))]
    rcases lt_or_eq_of_le (show m ≤ 2*n by omega) with h' | h'
    · rw [Nat.choose_eq_zero_of_lt h']; simp
    · subst h'
      push_cast at hcast
      have : (4*(n:K)+1) = 0 := by linear_combination hcast
      rw [this]; simp

omit hp in
lemma wS_rec (hm : 2*m+1 = p) (n : ℕ) :
    32 * ((n:K)+1)^3 * wS K m (n+1) = (2*n+1) * (4*n+1) * (4*n+3) * wS K m n := by
  have hcast : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
  push_cast at hcast
  have e0 := Nat.choose_succ_right_eq m n
  have e1 := Nat.choose_succ_right_eq m (2*n)
  have e2 := Nat.choose_succ_right_eq m (2*n+1)
  unfold wS
  rcases le_or_gt (2*n+1) m with h | h
  · have d1 := congrArg (fun t : ℕ => (t:K)) e0
    have c1 := congrArg (fun t : ℕ => (t:K)) e1
    have c2 := congrArg (fun t : ℕ => (t:K)) e2
    push_cast [Nat.cast_sub (by omega : n ≤ m), Nat.cast_sub (by omega : 2*n ≤ m), Nat.cast_sub h] at d1 c1 c2
    have ha : (2*(n:K)+1) ≠ 0 := by
      have : ((2*n+1 : ℕ) : K) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff K p]; intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
      push_cast at this; exact this
    apply mul_left_cancel₀ ha
    rw [show 2*(n+1) = 2*n+1+1 by ring]
    set Cn := (m.choose n : K); set Cn1 := (m.choose (n+1) : K)
    set C0 := (m.choose (2*n) : K); set C1 := (m.choose (2*n+1) : K); set C2 := (m.choose (2*n+1+1) : K)
    set M := 2*(m:K)+1; set a := 2*(n:K)+1; set b := 4*(n:K)+1; set c := 4*(n:K)+3
    linear_combination
      (16 * (((n:K)+1) * Cn1 + Cn * ((m:K) - n)) * ((2*(n:K)+2) * (2*n+1) * C2)) * d1
      + (16 * Cn^2 * ((m:K) - n)^2 * (2*(n:K)+1)) * c2
      + (16 * Cn^2 * ((m:K) - n)^2 * ((m:K) - (2*n+1))) * c1
      + (Cn^2 * C0 * (M^3 - (b+c+2*a)*M^2 + (b*c + 2*a*(b+c) + a^2)*M - 2*a*b*c - a^2*(b+c))) * hcast
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < 2*(n+1))]
    rcases lt_or_eq_of_le (show m ≤ 2*n by omega) with h' | h'
    · rw [Nat.choose_eq_zero_of_lt h']; simp
    · subst h'
      push_cast at hcast
      have : (4*(n:K)+1) = 0 := by linear_combination hcast
      rw [this]; simp

noncomputable def Apol (K : Type*) [Field K] (m : ℕ) : K[X] := ∑ j ∈ range (m+1), C (aS K m j) * X^j
noncomputable def Wpol (K : Type*) [Field K] (m : ℕ) : K[X] := ∑ j ∈ range (m+1), C (wS K m j) * X^j

omit hp [CharP K p] in
lemma Apol_coeff (n : ℕ) : (Apol K m).coeff n = aS K m n := by
  unfold Apol; rw [coeff_sum_mono]
  intro j hj; unfold aS; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
omit hp [CharP K p] in
lemma Wpol_coeff (n : ℕ) : (Wpol K m).coeff n = wS K m n := by
  unfold Wpol; rw [coeff_sum_mono]
  intro j hj; unfold wS; rw [Nat.choose_eq_zero_of_lt (by omega : m < j)]; simp

omit hp in
lemma A_theta (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) :
    16 * th (th (Apol K m)) = X * (16 * th (th (Apol K m)) + 16 * th (Apol K m) + 3 * Apol K m) := by
  ext n
  rcases n with _ | n
  · simp [coeff_th]
  · rw [coeff_X_mul]
    simp only [show (16 : K[X]) = C 16 from rfl, show (3 : K[X]) = C 3 from rfl, coeff_add, coeff_C_mul,
      coeff_th, Apol_coeff]
    push_cast
    linear_combination aS_rec hm h2 n

omit hp in
lemma W_theta (hm : 2*m+1 = p) :
    32 * th (th (th (Wpol K m))) = X * (32 * th (th (th (Wpol K m))) + 48 * th (th (Wpol K m))
      + 22 * th (Wpol K m) + 3 * Wpol K m) := by
  ext n
  rcases n with _ | n
  · simp [coeff_th]
  · rw [coeff_X_mul]
    simp only [show (32 : K[X]) = C 32 from rfl, show (48 : K[X]) = C 48 from rfl,
      show (22 : K[X]) = C 22 from rfl, show (3 : K[X]) = C 3 from rfl, coeff_add, coeff_C_mul,
      coeff_th, Wpol_coeff]
    push_cast
    linear_combination wS_rec (K := K) hm n


omit hp in
lemma A_ode (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) : E2op (Apol K m) = 0 := by
  have h := A_theta (K := K) hm h2
  rw [th2_eq, th] at h
  apply X_mul_cancel; rw [mul_zero]; unfold E2op; linear_combination h

omit hp in
lemma W_ode (hm : 2*m+1 = p) : EWop (Wpol K m) = 0 := by
  have h := W_theta (K := K) hm
  rw [th3_eq, th2_eq, th] at h
  apply X_mul_cancel; rw [mul_zero]; unfold EWop; linear_combination h

omit hp [CharP K p] in
lemma Apol_natDegree : (Apol K m).natDegree ≤ m := by
  unfold Apol; apply natDegree_sum_le_of_forall_le; intro j hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simp at hj; omega)
omit hp [CharP K p] in
lemma Wpol_natDegree : (Wpol K m).natDegree ≤ m := by
  unfold Wpol; apply natDegree_sum_le_of_forall_le; intro j hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simp at hj; omega)

/-- Finite Clausen/Legendre square: `A(x)² = W(4x(1-x))` in characteristic `p = 2m+1`. -/
theorem legendre_sq (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) :
    Apol K m ^ 2 = (Wpol K m).comp (4 * X - 4 * X^2) := by
  rw [← sub_eq_zero]
  apply L3_unique (p := p) h2
  · have hz : (4 * X - 4 * X^2 : K[X]).natDegree ≤ 2 := by compute_degree
    have h1 : (Apol K m ^ 2).natDegree ≤ 2*m :=
      natDegree_pow_le.trans (by have := Apol_natDegree (K := K) (m := m); nlinarith)
    have h3 : ((Wpol K m).comp (4 * X - 4 * X^2)).natDegree ≤ 2*m :=
      natDegree_comp_le.trans (by have := Wpol_natDegree (K := K) (m := m); nlinarith)
    exact (natDegree_sub_le _ _).trans_lt (by omega)
  · rw [coeff_sub, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_pow, eval_comp]
    simp only [eval_sub, eval_mul, eval_X, eval_pow]; norm_num
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, Apol_coeff, Wpol_coeff]
    simp [aS, wS]
  · rw [L3op_sub, L3op_sq, L3op_comp, A_ode hm h2, W_ode hm]; simp

end CharP

end MO491655

end

section

/-!
# Franel-type binomial identities over `ℕ` (Vandermonde only)

- `choose_swap`: `C(n,x) C(n-x,y) = C(n,y) C(n-y,x)`.
- `saal`: `Σ_j C(a,j) C(b,j) C(a+b+j,j) = C(a+b,a)²` (special Saalschütz), by two Vandermondes.
- `franel_macmahon`: `Σ_l C(k,l)³ = Σ_j C(k,j) C(k-j,j) C(k+j,j) 2^(k-2j)`.
-/

open Finset

namespace MO491655

lemma choose_swap (n x y : ℕ) : n.choose x * (n-x).choose y = n.choose y * (n-y).choose x := by
  by_cases h : x + y ≤ n
  · have h1 := Nat.choose_mul (n := n) (k := x+y) (s := x) (by omega)
    have h2 := Nat.choose_mul (n := n) (k := x+y) (s := y) (by omega)
    rw [← Nat.choose_symm_add] at h2
    rw [show x + y - x = y by omega] at h1; rw [show x + y - y = x by omega] at h2
    rw [← h1, ← h2]
  · have hl : n.choose x * (n-x).choose y = 0 := by
      rcases le_or_gt x n with hx | hx
      · rw [Nat.choose_eq_zero_of_lt (n := n-x) (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt hx, zero_mul]
    have hr : n.choose y * (n-y).choose x = 0 := by
      rcases le_or_gt y n with hy | hy
      · rw [Nat.choose_eq_zero_of_lt (n := n-y) (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt hy, zero_mul]
    rw [hl, hr]

/-- Vandermonde in range form: `C(m+n,k) = Σ_{i≤k} C(m,i) C(n,k-i)`. -/
lemma vand (m n k : ℕ) : (m+n).choose k = ∑ i ∈ range (k+1), m.choose i * n.choose (k-i) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- `C(n+j,j) = Σ_i C(n,i) C(j,i)`. -/
lemma choose_add_self (n j : ℕ) : (n+j).choose j = ∑ i ∈ range (j+1), n.choose i * j.choose i := by
  rw [vand]; apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [Nat.choose_symm (by omega)]

/-- `Σ_i C(a,i) C(b,i) = C(a+b,a)`. -/
lemma vand_sq (a b : ℕ) : ∑ i ∈ range (a+1), a.choose i * b.choose i = (a+b).choose a := by
  rw [vand, ← sum_range_reflect]; apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [show a + 1 - 1 - i = a - i by omega, Nat.choose_symm (by omega : i ≤ a)]

/-- Inner Vandermonde: `Σ_j C(a,j) C(j,i) C(b,j) = C(a,i) C(a+b-i,a)` for `i ≤ a`. -/
lemma saal_inner (a b i : ℕ) (hi : i ≤ a) :
    ∑ j ∈ range (a+1), a.choose j * j.choose i * b.choose j = a.choose i * (a+b-i).choose a := by
  rw [← sum_range_add_sum_Ico _ (by omega : i ≤ a+1)]
  rw [sum_eq_zero (fun j hj => by
    simp only [mem_range] at hj; rw [Nat.choose_eq_zero_of_lt hj]; ring), zero_add,
    sum_Ico_eq_sum_range]
  have h1 : ∀ k ∈ range (a+1-i), a.choose (i+k) * (i+k).choose i * b.choose (i+k)
      = a.choose i * ((a-i).choose k * b.choose (i+k)) := by
    intro k hk
    rw [Nat.choose_mul (by omega), show i + k - i = k by omega]; ring
  rw [sum_congr rfl h1, ← mul_sum]
  congr 1
  rw [show a + b - i = (a-i) + b by omega, vand]
  rw [← sum_subset (range_subset_range.2 (by omega : a - i + 1 ≤ a + 1)) (fun x hx hx' => by
    simp only [mem_range, not_lt] at hx hx'
    rw [Nat.choose_eq_zero_of_lt (by omega : a - i < x)]; ring)]
  rw [show a + 1 - i = a - i + 1 by omega, ← sum_range_reflect]
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  rw [show a - i + 1 - 1 - k = a - i - k by omega, Nat.choose_symm (by omega : k ≤ a - i),
    show i + (a - i - k) = a - k by omega]

/-- Special Saalschütz: `Σ_j C(a,j) C(b,j) C(a+b+j,j) = C(a+b,a)²`. -/
theorem saal (a b : ℕ) :
    ∑ j ∈ range (a+1), a.choose j * b.choose j * (a+b+j).choose j = (a+b).choose a ^ 2 := by
  calc ∑ j ∈ range (a+1), a.choose j * b.choose j * (a+b+j).choose j
      = ∑ j ∈ range (a+1), ∑ i ∈ range (a+1), (a+b).choose i * (a.choose j * j.choose i * b.choose j) := by
        apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
        rw [choose_add_self, mul_sum]
        rw [← sum_subset (range_subset_range.2 (by omega : j + 1 ≤ a + 1)) (fun i hi hi' => by
          simp only [mem_range, not_lt] at hi hi'
          rw [Nat.choose_eq_zero_of_lt (by omega : j < i)]; ring)]
        apply sum_congr rfl; intros; ring
    _ = ∑ i ∈ range (a+1), (a+b).choose i * (a.choose i * (a+b-i).choose a) := by
        rw [sum_comm]; apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
        rw [← mul_sum, saal_inner a b i (by omega)]
    _ = ∑ i ∈ range (a+1), (a+b).choose a * (a.choose i * b.choose i) := by
        apply sum_congr rfl; intro i hi
        have := choose_swap (a+b) i a
        rw [show a + b - a = b by omega] at this
        calc (a+b).choose i * (a.choose i * (a+b-i).choose a)
            = a.choose i * ((a+b).choose i * (a+b-i).choose a) := by ring
          _ = a.choose i * ((a+b).choose a * b.choose i) := by rw [this]
          _ = _ := by ring
    _ = (a+b).choose a ^ 2 := by rw [← mul_sum, vand_sq]; ring

/-- `Σ_l C(k,l) C(l,j) C(k-l,j) = C(k,2j) C(2j,j) 2^(k-2j)`. -/
lemma franel_inner (k j : ℕ) :
    ∑ l ∈ range (k+1), k.choose l * l.choose j * (k-l).choose j
      = k.choose (2*j) * (2*j).choose j * 2^(k-2*j) := by
  by_cases hj : 2*j ≤ k
  · rw [Nat.choose_mul (by omega), show 2*j - j = j by omega]
    rw [← sum_range_add_sum_Ico _ (by omega : j ≤ k+1)]
    rw [sum_eq_zero (fun l hl => by
      simp only [mem_range] at hl; rw [Nat.choose_eq_zero_of_lt hl]; ring), zero_add, sum_Ico_eq_sum_range]
    have h1 : ∀ x ∈ range (k+1-j), k.choose (j+x) * (j+x).choose j * (k-(j+x)).choose j
        = k.choose j * (k-j).choose j * (k-2*j).choose x := by
      intro x hx
      rw [Nat.choose_mul (by omega), show j + x - j = x by omega, mul_assoc,
        show k - (j+x) = (k-j) - x by omega, choose_swap (k-j) x j, show k - j - j = k - 2*j by omega]
      ring
    rw [sum_congr rfl h1, ← mul_sum, ← Nat.sum_range_choose]
    congr 1
    rw [sum_subset (range_subset_range.2 (by omega : k - 2*j + 1 ≤ k + 1 - j)) (fun x hx hx' => by
      simp only [mem_range, not_lt] at hx hx'
      exact Nat.choose_eq_zero_of_lt (by omega))]
  · rw [Nat.choose_eq_zero_of_lt (by omega : k < 2*j), zero_mul, zero_mul]
    apply sum_eq_zero; intro l hl; simp only [mem_range] at hl
    rcases le_or_gt j l with h | h
    · rw [Nat.choose_eq_zero_of_lt (by omega : k - l < j)]; ring
    · rw [Nat.choose_eq_zero_of_lt h]; ring

/-- Franel/MacMahon: `Σ_l C(k,l)³ = Σ_j C(k,2j) C(2j,j) C(k+j,j) 2^(k-2j)`. -/
theorem franel (k : ℕ) :
    ∑ l ∈ range (k+1), k.choose l ^ 3
      = ∑ j ∈ range (k+1), k.choose (2*j) * (2*j).choose j * (k+j).choose j * 2^(k-2*j) := by
  calc ∑ l ∈ range (k+1), k.choose l ^ 3
      = ∑ l ∈ range (k+1), ∑ j ∈ range (k+1), k.choose l * l.choose j * (k-l).choose j * (k+j).choose j := by
        apply sum_congr rfl; intro l hl; simp only [mem_range] at hl
        have := saal l (k-l)
        rw [show l + (k-l) = k by omega] at this
        rw [show k.choose l ^ 3 = k.choose l * k.choose l ^ 2 by ring, ← this, mul_sum]
        rw [sum_subset (range_subset_range.2 (by omega : l + 1 ≤ k + 1)) (fun j hj hj' => by
          simp only [mem_range, not_lt] at hj hj'
          rw [Nat.choose_eq_zero_of_lt (by omega : l < j)]; ring)]
        apply sum_congr rfl; intros; ring
    _ = _ := by
        rw [sum_comm]; apply sum_congr rfl; intro j hj
        rw [← sum_mul, franel_inner]; ring

lemma strehl_inner (n j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ range (n+1), n.choose k ^ 2 * (k.choose j * k.choose (n-j)) = n.choose j ^ 3 := by
  rw [← sum_range_add_sum_Ico _ (by omega : j ≤ n+1)]
  rw [sum_eq_zero (fun k hk => by
    simp only [mem_range] at hk; rw [Nat.choose_eq_zero_of_lt hk]; ring), zero_add, sum_Ico_eq_sum_range]
  have h1 : ∀ t ∈ range (n+1-j), n.choose (j+t) ^ 2 * ((j+t).choose j * (j+t).choose (n-j))
      = n.choose j ^ 2 * ((n-j).choose t * j.choose (n-j-t)) := by
    intro t ht; simp only [mem_range] at ht
    have a1 : n.choose (j+t) * (j+t).choose j = n.choose j * (n-j).choose t := by
      rw [Nat.choose_mul (n := n) (k := j+t) (s := j) (by omega), show j + t - j = t by omega]
    have a2 : n.choose (j+t) * (j+t).choose (n-j) = n.choose j * j.choose (n-j-t) := by
      by_cases h : n - j ≤ j + t
      · rw [Nat.choose_mul (n := n) (k := j+t) (s := n-j) h, Nat.choose_symm hj, show n - (n-j) = j by omega,
          ← Nat.choose_symm (by omega : j + t - (n-j) ≤ j), show j - (j + t - (n-j)) = n - j - t by omega]
      · rw [Nat.choose_eq_zero_of_lt (by omega : j + t < n - j), Nat.choose_eq_zero_of_lt (by omega : j < n-j-t)]; ring
    calc n.choose (j+t) ^ 2 * ((j+t).choose j * (j+t).choose (n-j))
        = (n.choose (j+t) * (j+t).choose j) * (n.choose (j+t) * (j+t).choose (n-j)) := by ring
      _ = _ := by rw [a1, a2]; ring
  rw [sum_congr rfl h1, ← mul_sum, show n + 1 - j = (n-j) + 1 by omega]
  have := vand (n-j) j (n-j)
  rw [show n - j + j = n by omega, Nat.choose_symm hj] at this
  rw [← this]; ring

/-- Strehl: `Σ_k C(n,k)² C(2k,n) = Σ_l C(n,l)³`. -/
theorem strehl (n : ℕ) :
    ∑ k ∈ range (n+1), n.choose k ^ 2 * (2*k).choose n = ∑ l ∈ range (n+1), n.choose l ^ 3 := by
  calc ∑ k ∈ range (n+1), n.choose k ^ 2 * (2*k).choose n
      = ∑ k ∈ range (n+1), ∑ j ∈ range (n+1), n.choose k ^ 2 * (k.choose j * k.choose (n-j)) := by
        apply sum_congr rfl; intro k hk; rw [two_mul, vand, mul_sum]
    _ = _ := by
        rw [sum_comm]; apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
        exact strehl_inner n j (by omega)

end MO491655

end

section

/-!
# The fibre identity `5 D_F = -H`

`G(h) := R(h-4, h², 0)` expanded exactly (`G_expand`), then reduced in characteristic `p = 2m+1`
via MacMahon/Strehl and a Vandermonde regrouping to `W(-1/4)`; the CM relation closes it.
-/

open Polynomial Finset

namespace MO491655

section Expand
variable {A : Type*} [CommRing A]

lemma G_term (m j : ℕ) (hj : 2*j ≤ m) (h : A) :
    ((X - C 4)^m * ((X^2 + C (h-4) * X)^(m-2*j) * (C (h^2) * X)^j)).coeff m
      = ∑ i ∈ range (m-2*j+1), ((m-2*j).choose i * (2*m-2*j-i).choose j : A) * (-4)^(2*m-3*j-i)
          * h^(2*j+i) := by
  have e1 : (X^2 + C (h-4) * X : A[X]) = X * (C h + (X + C (-4))) := by
    simp only [map_sub, map_neg, map_ofNat]; ring
  have e2 : (X - C 4 : A[X]) = X + C (-4) := by simp [sub_eq_add_neg]
  have : ∀ P : A[X], (X + C (-4))^m * ((X * P)^(m-2*j) * (C (h^2) * X)^j)
      = C ((h^2)^j) * X^(m-j) * ((X + C (-4))^m * P^(m-2*j)) := by
    intro P; rw [show m - j = (m-2*j) + j by omega, pow_add]; simp only [map_pow]; ring
  rw [e1, e2, this, add_pow (C h) (X + C (-4)), mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
    show m - (m-j) = j by omega, mul_sum, finsetSum_coeff, mul_sum]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [show (X + C (-4) : A[X])^m * ((C h)^i * (X + C (-4))^(m-2*j-i) * ((m-2*j).choose i : A[X]))
      = C (h^i * ((m-2*j).choose i : A)) * (X + C (-4))^(2*m-2*j-i) by
    rw [show 2*m-2*j-i = m + (m-2*j-i) by omega, pow_add, map_mul, map_natCast, C_pow]; ring]
  rw [coeff_C_mul, coeff_X_add_C_pow, show 2*m-2*j-i-j = 2*m-3*j-i by omega]
  ring

/-- T1: exact expansion of `G(h) = R(h-4, h², 0)` in any commutative ring. -/
theorem G_expand (m : ℕ) (h : A) :
    Rf m (h-4) (h^2) 0 = ∑ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : A)
        * (-4)^(2*m-3*j-i) * h^(2*j+i) := by
  rw [Rf, Cm, map_zero, add_zero, mul_sum, finsetSum_coeff]
  apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  rw [show ((X - C 4)^m * ((m.choose (2*j) : A[X]) * (Nat.centralBinom j : A[X])
      * (X^2 + C (h-4) * X)^(m-2*j) * (C (h^2) * X)^j))
      = C ((m.choose (2*j) : A) * Nat.centralBinom j) * ((X - C 4)^m * ((X^2 + C (h-4) * X)^(m-2*j)
        * (C (h^2) * X)^j)) by simp only [map_mul, map_natCast]; ring]
  rw [coeff_C_mul, G_term m j (by omega), mul_sum]
  apply sum_congr rfl; intros; ring

end Expand

section Sums
variable {M : Type*} [AddCommMonoid M]

lemma sum_extend (F : ℕ → M) {N N' : ℕ} (hN : N ≤ N') (h1 : ∀ n, N ≤ n → F n = 0) :
    ∑ n ∈ range N, F n = ∑ n ∈ range N', F n :=
  sum_subset (range_subset_range.2 hN) (fun n _ hn => h1 n (by simpa using hn))

lemma sum_shift (F : ℕ → M) (k N N' : ℕ) (h0 : ∀ n < k, F n = 0) (h1 : ∀ n, N ≤ n → F n = 0)
    (hN : N ≤ k + N') : ∑ n ∈ range N, F n = ∑ t ∈ range N', F (k+t) := by
  rw [sum_extend F hN h1, sum_range_add, sum_eq_zero (fun n hn => h0 n (by simpa using hn)), zero_add]

end Sums

/-- `Σ_t C(a,t) C(a,j+t) = C(2a, a-j)` for `j ≤ a`. -/
lemma vand_shift (a j : ℕ) (hj : j ≤ a) :
    ∑ t ∈ range (a+1), a.choose t * a.choose (j+t) = (2*a).choose (a-j) := by
  rw [two_mul, vand, sum_extend (N := a - j + 1) (N' := a + 1) _ (by omega) (fun i hi => by
    rw [Nat.choose_eq_zero_of_lt (by omega : a < j + i)]; ring) |>.symm]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [← Nat.choose_symm (by omega : j + i ≤ a), show a - (j+i) = a - j - i by omega]

/-- Vandermonde collapse over `ℕ`. -/
lemma collapse_nat (m j : ℕ) (hj : 2*j ≤ m) :
    ∑ k ∈ range (m+1), m.choose k ^ 2 * (m-k).choose j * k.choose j
      = m.choose j ^ 2 * (2*(m-j)).choose (m-j-j) := by
  rw [sum_shift _ j (m+1) (m-j+1) (fun n hn => by rw [Nat.choose_eq_zero_of_lt hn]; ring)
    (fun n hn => by rw [Nat.choose_eq_zero_of_lt (by omega : m < n)]; ring) (by omega)]
  have h1 : ∀ t ∈ range (m-j+1), m.choose (j+t) ^ 2 * (m-(j+t)).choose j * (j+t).choose j
      = m.choose j ^ 2 * ((m-j).choose t * (m-j).choose (j+t)) := by
    intro t ht
    have a1 : m.choose (j+t) * (j+t).choose j = m.choose j * (m-j).choose t := by
      rw [Nat.choose_mul (n := m) (k := j+t) (s := j) (by omega), show j + t - j = t by omega]
    have a2 := choose_swap m (j+t) j
    calc m.choose (j+t) ^ 2 * (m-(j+t)).choose j * (j+t).choose j
        = (m.choose (j+t) * (j+t).choose j) * (m.choose (j+t) * (m-(j+t)).choose j) := by ring
      _ = _ := by rw [a1, a2]; ring
  rw [sum_congr rfl h1, ← mul_sum, vand_shift _ _ (by omega)]

lemma collapse_zero (m j : ℕ) (hj : m < 2*j) :
    ∑ k ∈ range (m+1), m.choose k ^ 2 * (m-k).choose j * k.choose j = 0 := by
  apply sum_eq_zero; intro k hk
  rcases lt_or_ge k j with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m - k < j)]; ring

/-- `k ↔ m-k` symmetry: `2 Σ k a_k = m Σ a_k`. -/
lemma collapse_weight (m j : ℕ) :
    2 * ∑ k ∈ range (m+1), k * (m.choose k ^ 2 * (m-k).choose j * k.choose j)
      = m * ∑ k ∈ range (m+1), m.choose k ^ 2 * (m-k).choose j * k.choose j := by
  have hr := sum_range_reflect (fun k => k * (m.choose k ^ 2 * (m-k).choose j * k.choose j)) (m+1)
  have h1 : ∀ k ∈ range (m+1), (m + 1 - 1 - k) * (m.choose (m+1-1-k) ^ 2 * (m-(m+1-1-k)).choose j
      * (m+1-1-k).choose j) = (m - k) * (m.choose k ^ 2 * (m-k).choose j * k.choose j) := by
    intro k hk; simp only [mem_range] at hk
    rw [show m + 1 - 1 - k = m - k by omega, show m - (m-k) = k by omega, Nat.choose_symm (by omega)]; ring
  rw [sum_congr rfl h1] at hr
  rw [two_mul]; nth_rewrite 1 [← hr]; rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  rw [← add_mul, show m - k + k = m by omega]

lemma regroup_nat (m k j : ℕ) :
    m.choose (k+j) * (k+j).choose k ^ 2 * (2*k).choose (k+j)
      = m.choose k * (m-k).choose j * Nat.centralBinom k * k.choose j := by
  have a1 : m.choose (k+j) * (k+j).choose k = m.choose k * (m-k).choose j := by
    rw [Nat.choose_mul (n := m) (k := k+j) (s := k) (by omega), show k + j - k = j by omega]
  have a2 : (2*k).choose (k+j) * (k+j).choose k = Nat.centralBinom k * k.choose j := by
    rw [Nat.choose_mul (n := 2*k) (k := k+j) (s := k) (by omega), show k + j - k = j by omega,
      show 2*k - k = k by omega, Nat.centralBinom_eq_two_mul_choose]
  calc m.choose (k+j) * (k+j).choose k ^ 2 * (2*k).choose (k+j)
      = (m.choose (k+j) * (k+j).choose k) * ((2*k).choose (k+j) * (k+j).choose k) := by ring
    _ = _ := by rw [a1, a2]; ring

section CharP
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
lemma cast_ne_K {k : ℕ} (hk : k < p) (h0 : k ≠ 0) : (k : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]; intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)

omit [Fact p.Prime] in
/-- Reflected binomial: `C(p-1-a, j) ≡ (-1)^j C(a+j, j)`. -/
lemma choose_refl (hm : 2*m+1 = p) (a j : ℕ) (h : a + j ≤ 2*m) :
    ((2*m - a).choose j : K) = (-1)^j * ((a+j).choose j : K) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hcast : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
    have e1 := congrArg (fun t : ℕ => (t:K)) (Nat.choose_succ_right_eq (2*m-a) j)
    have e2 := congrArg (fun t : ℕ => (t:K)) (Nat.add_one_mul_choose_eq (a+j) j)
    push_cast [Nat.cast_sub (by omega : a ≤ 2*m), Nat.cast_sub (by omega : j ≤ 2*m - a)] at e1 e2 hcast
    have hj : ((j+1 : ℕ) : K) ≠ 0 := cast_ne_K (by omega) (by omega)
    push_cast at hj
    apply mul_left_cancel₀ hj
    rw [ih (by omega)] at e1
    rw [show a + (j+1) = a + j + 1 by ring]
    linear_combination e1 - (-1:K)^j * e2 + (-1:K)^j * ((a+j).choose j : K) * hcast

/-- `C(m,k) ≡ C(2k,k) (-1/4)^k`. -/
lemma choose_half (hm : 2*m+1 = p) (k : ℕ) (hk : k ≤ m) :
    (Nat.centralBinom k : K) * (-4 : K)⁻¹^k = m.choose k := by
  have h := cast_of_zmod (R := K) (u := Nat.centralBinom k) (v := m.choose k) (w := (-4)^k)
    (by push_cast; exact central_half m hm k hk)
  have h4 : (-4 : K) ≠ 0 := by
    have : ((2:ℕ) : K) ≠ 0 := cast_ne_K (p := p) (by have := (Fact.out : p.Prime).two_le; omega) (by norm_num)
    rw [show (-4:K) = -(2*2) by norm_num]; push_cast at this; exact neg_ne_zero.2 (mul_ne_zero this this)
  rw [h]; push_cast; rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h4, one_pow, one_mul]

omit [Fact p.Prime] in
/-- Collapse in characteristic `p`: `Σ_k C(m,k)² C(m-k,j) C(k,j) ≡ (-1)^m w_j`. -/
lemma collapse (hm : 2*m+1 = p) (j : ℕ) :
    ∑ k ∈ range (m+1), (m.choose k ^ 2 * (m-k).choose j * k.choose j : K)
      = (-1)^m * (m.choose j ^ 2 * m.choose (2*j)) := by
  have hc : ∀ N : ℕ, (∑ k ∈ range (m+1), (m.choose k ^ 2 * (m-k).choose j * k.choose j : K))
      = ((∑ k ∈ range (m+1), m.choose k ^ 2 * (m-k).choose j * k.choose j : ℕ) : K) := by
    intro _; push_cast; rfl
  rw [hc 0]
  rcases le_or_gt (2*j) m with h | h
  · rw [collapse_nat m j h]; push_cast
    have := choose_refl (K := K) hm (2*j) (m-2*j) (by omega)
    rw [show 2*m - 2*j = 2*(m-j) by omega, show 2*j + (m-2*j) = m by omega,
      Nat.choose_symm (by omega : 2*j ≤ m)] at this
    rw [show m - j - j = m - 2*j by omega, this]
    have : (-1:K)^m = (-1)^(m-2*j) := by
      rw [show m = (m-2*j) + 2*j by omega, pow_add, pow_mul]; simp
    rw [this]; ring
  · rw [collapse_zero m j h, Nat.choose_eq_zero_of_lt h]; simp

/-- Franel side to `W`, weight `αn+β`: `4 Σ_n C(m,n) (-1/4)^n (αn+β) f_n = (-1)^m Σ_j (4αj+4β-α) w_j (-1/4)^j`. -/
theorem franel_to_W_gen (hm : 2*m+1 = p) (α β : K) :
    4 * ∑ n ∈ range (m+1), (m.choose n : K) * (-4:K)⁻¹^n * (α*n+β)
        * ∑ l ∈ range (n+1), (n.choose l : K)^3
      = (-1)^m * ∑ j ∈ range (m+1), (4*α*j+4*β-α) * ((m.choose j : K)^2 * m.choose (2*j)) * (-4:K)⁻¹^j := by
  set x := (-4:K)⁻¹
  have hcast : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
  push_cast at hcast
  -- Strehl
  have hS : ∀ n, ∑ l ∈ range (n+1), (n.choose l : K)^3
      = ∑ k ∈ range (n+1), (n.choose k : K)^2 * ((2*k).choose n : K) := by
    intro n; have := congrArg (fun t : ℕ => (t:K)) (strehl n); push_cast at this; exact this.symm
  simp_rw [hS, mul_sum]
  -- extend k to range (m+1), swap, shift n = k + j
  have e1 : ∀ n ∈ range (m+1), ∑ k ∈ range (n+1), 4 * ((m.choose n : K) * x^n * (α*n+β)
      * ((n.choose k : K)^2 * ((2*k).choose n : K)))
      = ∑ k ∈ range (m+1), 4 * ((m.choose n : K) * x^n * (α*n+β) * ((n.choose k : K)^2 * ((2*k).choose n : K))) := by
    intro n hn; simp only [mem_range] at hn
    exact sum_extend _ (by omega) (fun k hk => by rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]; simp)
  rw [sum_congr rfl e1, sum_comm]
  have e2 : ∀ k ∈ range (m+1), ∑ n ∈ range (m+1), 4 * ((m.choose n : K) * x^n * (α*n+β)
      * ((n.choose k : K)^2 * ((2*k).choose n : K)))
      = ∑ j ∈ range (m+1), x^j * (4 * ((α*k+α*j+β) * (m.choose k ^ 2 * (m-k).choose j * k.choose j : K))) := by
    intro k hk; simp only [mem_range] at hk
    rw [sum_shift _ k (m+1) (m+1) (fun n hn => by rw [Nat.choose_eq_zero_of_lt hn]; simp)
      (fun n hn => by rw [Nat.choose_eq_zero_of_lt (by omega : m < n)]; simp) (by omega)]
    apply sum_congr rfl; intro j hj
    have r := congrArg (fun t : ℕ => (t:K)) (regroup_nat m k j); push_cast at r
    have hh := choose_half (K := K) hm k (by omega)
    rw [pow_add]; push_cast
    linear_combination (4 * x^k * x^j * (α*(k:K)+α*j+β)) * r
      + (4 * x^j * (α*(k:K)+α*j+β) * ((m-k).choose j : K) * (k.choose j : K) * (m.choose k : K)) * hh
  rw [sum_congr rfl e2, sum_comm]
  apply sum_congr rfl; intro j hj
  rw [← mul_sum]
  have w := congrArg (fun t : ℕ => (t:K)) (collapse_weight m j); push_cast at w
  have c := collapse (K := K) hm j
  set a : ℕ → K := fun k => (m.choose k ^ 2 * (m-k).choose j * k.choose j : K) with ha
  have hsplit : ∑ k ∈ range (m+1), 4 * ((α*(k:K)+α*j+β) * a k)
      = 2*α * (2 * ∑ k ∈ range (m+1), (k:K) * a k) + (4*α*j+4*β) * ∑ k ∈ range (m+1), a k := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intros; ring
  rw [hsplit, w, c]
  linear_combination (α * x^j * (-1:K)^m * ((m.choose j : K)^2 * m.choose (2*j))) * hcast

theorem franel_to_W (hm : 2*m+1 = p) :
    4 * ∑ n ∈ range (m+1), (m.choose n : K) * (-4:K)⁻¹^n * (5*n+2)
        * ∑ l ∈ range (n+1), (n.choose l : K)^3
      = (-1)^m * ∑ j ∈ range (m+1), (20*j+3) * ((m.choose j : K)^2 * m.choose (2*j)) * (-4:K)⁻¹^j := by
  rw [franel_to_W_gen hm 5 2]; congr 2; ext j; ring

open TrivSqZeroExt in
/-- `2(5 D_F + H)` as the weighted `T1` double sum at `h = 2`. -/
theorem fibre_dsum (m : ℕ) :
    2 * (5 * DF K m + Hv K m) = ∑ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : K)
        * (-4)^(2*m-3*j-i) * (2^(2*j+i) * (5*((2*j+i : ℕ) : K)+2)) := by
  have hH : Hv K m = Rf m ((2:K)-4) (2^2) 0 := by rw [Hv]; norm_num
  have hD : DF K m = (Rf m ((inl 2 + inr 1 : D1 K) - 4) ((inl 2 + inr 1)^2) 0).snd := by
    rw [DF]; congr 3
    · ext <;> simp; norm_num
    · ext <;> simp [pow_two] <;> norm_num
  rw [hH, hD, G_expand, G_expand, snd_sum, mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro j hj
  rw [snd_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro i hi
  set n := 2*j+i
  simp only [snd_mul, fst_mul, snd_pow, fst_pow, fst_natCast, snd_natCast, fst_add, snd_add, fst_inl,
    snd_inl, fst_inr, snd_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    fst_neg, snd_neg, fst_ofNat', snd_ofNat', neg_zero, zero_add, add_zero, mul_zero, zero_mul, mul_one,
    nsmul_eq_mul]
  rcases n with _ | n
  · simp; ring
  · simp only [Nat.add_one_sub_one, Nat.pred_eq_sub_one, pow_succ]; push_cast; ring

lemma neg4_ne (hm : 2*m+1 = p) : (-4 : K) ≠ 0 := by
  have : ((2:ℕ) : K) ≠ 0 := cast_ne_K (p := p) (by have := (Fact.out : p.Prime).two_le; omega) (by norm_num)
  rw [show (-4:K) = -(2*2) by norm_num]; push_cast at this; exact neg_ne_zero.2 (mul_ne_zero this this)

/-- From the `T1` double sum to the Franel sum (mod-p reflection of `C(2m-n,j)`). -/
theorem dsum_to_franel_gen (hm : 2*m+1 = p) (α β : K) :
    ∑ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : K)
        * (-4)^(2*m-3*j-i) * (2^(2*j+i) * (α*((2*j+i : ℕ) : K)+β))
      = 16^m * ∑ n ∈ range (m+1), (m.choose n : K) * (-4:K)⁻¹^n * (α*n+β)
          * ∑ l ∈ range (n+1), (n.choose l : K)^3 := by
  set x := (-4:K)⁻¹
  have h4 := neg4_ne (K := K) hm
  have hx : ∀ j : ℕ, x^j * (-1)^j * 4^j = 1 := by
    intro j; rw [← mul_pow, ← mul_pow, show x * (-1) * 4 = (-4)⁻¹ * (-4) by ring, inv_mul_cancel₀ h4, one_pow]
  set g : ℕ → ℕ → K := fun n j => (m.choose n : K) * x^n * (α*n+β)
    * ((n.choose (2*j) * Nat.centralBinom j * (n+j).choose j : K) * 2^(n-2*j)) with hg
  -- termwise
  have step1 : ∀ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : K)
        * (-4)^(2*m-3*j-i) * (2^(2*j+i) * (α*((2*j+i : ℕ) : K)+β))
      = 16^m * ∑ n ∈ range (m+1), g n j := by
    intro j hj; simp only [mem_range] at hj
    rw [sum_shift (fun n => g n j) (2*j) (m+1) (m-2*j+1)
      (fun n hn => by simp only [hg]; rw [Nat.choose_eq_zero_of_lt hn]; simp)
      (fun n hn => by simp only [hg]; rw [Nat.choose_eq_zero_of_lt (by omega : m < n)]; simp) (by omega),
      mul_sum]
    apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
    simp only [hg]
    have c1 := congrArg (fun t : ℕ => (t:K))
      (Nat.choose_mul (n := m) (k := 2*j+i) (s := 2*j) (by omega))
    rw [show 2*j+i-2*j = i by omega] at c1; push_cast at c1
    have c2 := choose_refl (K := K) hm (2*j+i) j (by omega)
    rw [show 2*m-(2*j+i) = 2*m-2*j-i by omega] at c2
    have c3 : (-4:K)^(2*m-3*j-i) = 16^m * x^(2*j+i) * x^j := by
      rw [show 2*m-3*j-i = 2*m-(2*j+i+j) by omega, pow_sub₀ _ h4 (by omega), pow_mul]
      simp only [x, inv_pow, pow_add, mul_inv]; norm_num; ring
    have c4 : (2:K)^(2*j+i) = 2^(2*j+i-2*j) * 4^j := by
      rw [show 2*j+i-2*j = i by omega, pow_add, pow_mul]; norm_num; ring
    rw [c2, c3, c4]; push_cast
    linear_combination (16^m * x^(2*j+i) * 2^(2*j+i-2*j) * (α*(2*(j:K)+i)+β) * (Nat.centralBinom j : K)
      * ((2*j+i+j).choose j : K)) * ((m.choose (2*j) : K) * ((m-2*j).choose i : K) * hx j - c1)
  rw [sum_congr rfl step1, ← mul_sum]
  congr 1
  rw [sum_extend (fun j => ∑ n ∈ range (m+1), g n j) (N' := m+1) (by omega) (fun j hj => by
    apply sum_eq_zero; intro n hn; simp only [mem_range] at hn; simp only [hg]
    rw [Nat.choose_eq_zero_of_lt (by omega : n < 2*j)]; simp), sum_comm]
  apply sum_congr rfl; intro n hn; simp only [mem_range] at hn
  have hf := congrArg (fun t : ℕ => (t:K)) (franel n); push_cast at hf
  rw [hf, mul_sum]; symm
  rw [sum_extend _ (N' := m+1) (by omega) (fun j hj => by
    rw [Nat.choose_eq_zero_of_lt (by omega : n < 2*j)]; simp)]
  apply sum_congr rfl; intro j hj; simp only [hg, Nat.centralBinom_eq_two_mul_choose]

theorem dsum_to_franel (hm : 2*m+1 = p) :
    ∑ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : K)
        * (-4)^(2*m-3*j-i) * (2^(2*j+i) * (5*((2*j+i : ℕ) : K)+2))
      = 16^m * ∑ n ∈ range (m+1), (m.choose n : K) * (-4:K)⁻¹^n * (5*n+2)
          * ∑ l ∈ range (n+1), (n.choose l : K)^3 := dsum_to_franel_gen hm 5 2

/-- `H` as a Legendre value: `H = 16^m (-1)^m W(-1/4)` in characteristic `p = 2m+1`. -/
theorem H_eq_W (hm : 2*m+1 = p) :
    Hv K m = 16^m * ((-1)^m * ∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j)) * (-4:K)⁻¹^j) := by
  have h4 : (4:K) ≠ 0 := by
    have := neg4_ne (K := K) hm; intro h; apply this; rw [h, neg_zero]
  have hF := franel_to_W_gen (K := K) hm 0 1
  have hD := dsum_to_franel_gen (K := K) hm 0 1
  have hH : Hv K m = Rf m ((2:K)-4) (2^2) 0 := by rw [Hv]; norm_num
  rw [hH, G_expand]
  simp only [zero_mul, zero_add, mul_one, sub_zero] at hF hD
  rw [hD]
  simp only [mul_assoc] at hF ⊢
  apply mul_left_cancel₀ h4
  rw [mul_left_comm, hF]
  simp only [mul_sum]; apply sum_congr rfl; intros; ring

end CharP

end MO491655

end

section

/-!
# Lagrange residue identity and the CM substitution lemma in the coordinate `t = 1/X`

For `τ = t·σ` with `σ(0)` a unit and `ψ = σ⁻¹`, `[tⁿ] Φ(τ)·τ'·ψ^(n+1) = [uⁿ]Φ` (for `n` below the
characteristic). With the map equation `F(t)τ'² = λ σ F(τ)` and Frobenius `(σ/τ')^p = 1 + O(t^p)` this gives
`[t^(m+e)] F^m ψ^e = λ^m [t^(m+e)] F^m` (`e` arbitrary with `m+e < p`): the doc's Laurent-residue
substitution lemma, with no Laurent series.
-/

open PowerSeries

namespace MO491655

variable {K : Type*} [Field K]


lemma D_X_mul (σ : K⟦X⟧) : (PowerSeries.derivative K) (X * σ) = σ + X * (PowerSeries.derivative K) σ := by
  rw [Derivation.leibniz]; simp; ring

lemma D_inv (σ ψ : K⟦X⟧) (h : σ * ψ = 1) : (PowerSeries.derivative K) ψ = -(ψ^2 * (PowerSeries.derivative K) σ) := by
  have h1 := congrArg (PowerSeries.derivative K) h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h1
  simp only [smul_eq_mul] at h1
  linear_combination ψ * h1 - (PowerSeries.derivative K) ψ * h

lemma lagrange_mono (σ ψ : K⟦X⟧) (h : σ * ψ = 1) (n j : ℕ)
    (hn : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k:K) ≠ 0) :
    coeff n ((X*σ)^j * (PowerSeries.derivative K) (X*σ) * ψ^(n+1)) = if j = n then 1 else 0 := by
  rw [D_X_mul]
  have hsplit : (X*σ)^j * (σ + X * (PowerSeries.derivative K) σ) * ψ^(n+1) = X^j * (σ^j * (σ + X * (PowerSeries.derivative K) σ) * ψ^(n+1)) := by ring
  rw [hsplit, coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · subst h2
    have : σ^j * (σ + X * (PowerSeries.derivative K) σ) * ψ^(j+1) = (σ*ψ)^(j+1) + X * ((PowerSeries.derivative K) σ * ψ * (σ*ψ)^j) := by ring
    rw [Nat.sub_self, this, h]; simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = j + k := ⟨n - j, by omega⟩
    have hk : 1 ≤ k := by omega
    rw [show j + k - j = k by omega]
    have hY : σ^j * (σ + X * (PowerSeries.derivative K) σ) * ψ^(j+k+1)
        = (σ*ψ)^(j+1) * ψ^k + X * ((PowerSeries.derivative K) σ * ψ^(k+1)) * (σ*ψ)^j := by ring
    rw [hY, h, one_pow, one_pow, one_mul, mul_one, map_add]
    have hDk : (PowerSeries.derivative K) (ψ^k) = -((k:K⟦X⟧) * ((PowerSeries.derivative K) σ * ψ^(k+1))) := by
      rw [Derivation.leibniz_pow, D_inv σ ψ h]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]; push_cast; ring
    have hc : (k:K) * coeff k (X * ((PowerSeries.derivative K) σ * ψ^(k+1))) = - ((k:K) * coeff k (ψ^k)) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
      rw [coeff_succ_X_mul]
      have := congrArg (coeff k') hDk
      rw [coeff_derivative, map_neg, ← map_natCast (C (R := K)), coeff_C_mul] at this
      push_cast at this ⊢
      linear_combination this
    have hk0 : (k:K) ≠ 0 := hn k hk (by omega)
    apply mul_left_cancel₀ hk0
    rw [mul_add, hc]; simp
  · omega
  · rfl

lemma lagrange_poly (σ ψ : K⟦X⟧) (h : σ * ψ = 1) (n : ℕ)
    (hn : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k:K) ≠ 0) (Φ : Polynomial K) :
    coeff n (Polynomial.aeval (X*σ) Φ * (PowerSeries.derivative K) (X*σ) * ψ^(n+1)) = Φ.coeff n := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, Finset.sum_mul, map_sum]
  simp_rw [smul_mul_assoc, LinearMap.map_smul, lagrange_mono σ ψ h n _ hn, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h1
  · rfl
  · simp only [Finset.mem_range, not_lt] at h1
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma coeff_mul_one_add_X_pow (A B : K⟦X⟧) {n p : ℕ} (hn : n < p) :
    coeff n (A * (1 + X^p * B)) = coeff n A := by
  rw [mul_add, mul_one, map_add, show A * (X^p * B) = X^p * (A * B) by ring, coeff_X_pow_mul']
  simp [show ¬ p ≤ n by omega]

/-- Substitution lemma (t-coordinate form). -/
theorem cm_subst {p m : ℕ} [hp : Fact p.Prime] [CharP K p] (hm : 2*m+1 = p)
    (σ ψ : K⟦X⟧) (h : σ * ψ = 1) (F : Polynomial K) (l : K)
    (hmap : (F : K⟦X⟧) * (PowerSeries.derivative K) (X*σ)^2 = C l * σ * Polynomial.aeval (X*σ) F)
    (e : ℕ) (he : m + e < p) :
    coeff (m+e) ((F : K⟦X⟧)^m * ψ^e) = l^m * (F^m).coeff (m+e) := by
  set τ' := (PowerSeries.derivative K) (X*σ) with hτ'
  have hσ0 : constantCoeff σ * constantCoeff ψ = 1 := by rw [← map_mul, h, map_one]
  have hτ0 : constantCoeff τ' = constantCoeff σ := by
    rw [hτ', D_X_mul]; simp
  have hτne : constantCoeff τ' ≠ 0 := by
    rw [hτ0]; intro h0; rw [h0, zero_mul] at hσ0; exact zero_ne_one hσ0
  set ω := τ'⁻¹ with hω
  have hτω : τ' * ω = 1 := PowerSeries.mul_inv_cancel τ' hτne
  -- `σω = 1 + Xχ`
  have hc1 : constantCoeff (σ * ω - 1) = 0 := by
    have h2 : constantCoeff τ' * constantCoeff ω = 1 := by rw [← map_mul, hτω, map_one]
    rw [map_sub, map_mul, map_one, ← hτ0, h2, sub_self]
  obtain ⟨χ, hχ⟩ := (PowerSeries.X_dvd_iff).2 hc1
  have : CharP K⟦X⟧ p := charP_of_injective_algebraMap (PowerSeries.C_injective) p
  have hE : (σ * ω)^p = 1 + X^p * χ^p := by
    rw [show σ * ω = 1 + X * χ by linear_combination hχ, add_pow_char, one_pow, mul_pow]
  -- the map equation to the m-th power
  have hmap' : (F : K⟦X⟧)^m * τ'^(2*m) = C (l^m) * σ^m * (Polynomial.aeval (X*σ) F)^m := by
    rw [pow_mul, ← mul_pow, hmap, map_pow]; ring
  have key : (F : K⟦X⟧)^m * ψ^e
      = C (l^m) * (Polynomial.aeval (X*σ) (F^m) * τ' * ψ^(m+e+1)) * (σ * ω)^p := by
    rw [← hm]
    calc (F : K⟦X⟧)^m * ψ^e = (F : K⟦X⟧)^m * (τ' * ω)^(2*m+1) * (σ*ψ)^(m+1) * ψ^e := by
          rw [hτω, h]; ring
      _ = ((F : K⟦X⟧)^m * τ'^(2*m)) * τ' * ω^(2*m+1) * (σ*ψ)^(m+1) * ψ^e := by ring
      _ = _ := by rw [hmap']; simp only [map_pow]; ring
  have hn : ∀ k : ℕ, 1 ≤ k → k ≤ m + e → (k:K) ≠ 0 := by
    intro k hk1 hk2 h0
    rw [CharP.cast_eq_zero_iff K p] at h0
    exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)
  rw [key, hE, coeff_mul_one_add_X_pow _ _ he, coeff_C_mul, lagrange_poly σ ψ h _ hn]

end MO491655

end

section

/-!
# CM certificates for `f = X³ - (150+45s)X + (900+280s)`, `s² = 5`

The doc's cubic `X³ + aX + b` rescaled by `X ↦ X/(2s)` so that all certificates lie in `ℤ[s]`.
Polynomials here are in `t = 1/X` (`Ft = t³ f(1/t)`), except `fv` (in `X`, with parameter `v = 2u`).
Certificates generated by `unified/scripts/cm_t.py` (exact arithmetic, multipliers for `s² = 5`).
-/

open Polynomial

namespace MO491655

variable {K : Type*} [Field K] (s : K)

/-- Reversed cubic `t³ f(1/t)`. -/
noncomputable def Ft : K[X] := 1 - C (150 + 45*s) * X^2 + C (900 + 280*s) * X^3
noncomputable def kt : K[X] := 1 - C (15 + 5*s) * X + C (65 + 42*s) * X^2
noncomputable def nt : K[X] := 1 - C (30 + 10*s) * X + C (1200 + 450*s) * X^2
  - C (20250 + 10550*s) * X^3 + C (176125 + 89700*s) * X^4 - C (540000 + 279000*s) * X^5
noncomputable def dkt : K[X] := - C (15 + 5*s) + 2 * C (65 + 42*s) * X
noncomputable def dnt : K[X] := - C (30 + 10*s) + 2 * C (1200 + 450*s) * X
  - 3 * C (20250 + 10550*s) * X^2 + 4 * C (176125 + 89700*s) * X^3 - 5 * C (540000 + 279000*s) * X^4
noncomputable def dFt : K[X] := - 2 * C (150 + 45*s) * X + 3 * C (900 + 280*s) * X^2

lemma dkt_eq : derivative (kt s) = dkt s := by
  simp only [kt, dkt, derivative_add, derivative_sub, derivative_one, derivative_C_mul_X,
    derivative_C_mul_X_pow]; simp only [map_add, map_mul, map_ofNat, Nat.cast_ofNat]; ring
lemma dnt_eq : derivative (nt s) = dnt s := by
  simp only [nt, dnt, derivative_add, derivative_sub, derivative_one, derivative_C_mul_X,
    derivative_C_mul_X_pow]; simp only [map_add, map_mul, map_ofNat, Nat.cast_ofNat]; ring
lemma dFt_eq : derivative (Ft s) = dFt s := by
  simp only [Ft, dFt, derivative_add, derivative_sub, derivative_one,
    derivative_C_mul_X_pow]; simp only [map_add, map_mul, map_ofNat, Nat.cast_ofNat]; ring

variable {s}

lemma hS (hs : s^2 = 5) : (C s : K[X])^2 = 5 := by rw [← map_pow, hs]; exact map_ofNat C 5

/-- Map equation `f r'² = -5 f(r)`, `r = -n/(5k²)`, in the coordinate `t`, denominators cleared. -/
lemma map_cert (hs : s^2 = 5) :
    Ft s * (kt s^2 * nt s + X * (2 * kt s * dkt s * nt s - kt s^2 * dnt s))^2
      = kt s^2 * (nt s^3 - 25 * C (150 + 45*s) * X^2 * kt s^4 * nt s
          - 125 * C (900 + 280*s) * X^3 * kt s^6) := by
  simp only [Ft, kt, nt, dkt, dnt, map_add, map_mul, map_ofNat]
  set S : K[X] := C s
  linear_combination (338892819874560000*X^19*S^7 + 3562244376062400000*X^19*S^6 + 13304634801192000000*X^19*S^5 + 6359914129590000000*X^19*S^4 - 91951407566550000000*X^19*S^3 - 270129969969187500000*X^19*S^2 - 305570063747812500000*X^19*S - 126854267916796875000*X^19 - 322755066547200000*X^18*S^7 - 3717672190999200000*X^18*S^6 - 15523094186019000000*X^18*S^5 - 12004538260050000000*X^18*S^4 + 102070629596587500000*X^18*S^3 + 335861948091656250000*X^18*S^2 + 406990632138632812500*X^18*S + 179051799483984375000*X^18 + 134481277728000000*X^17*S^7 + 1725398994039840000*X^17*S^6 + 8131529518320600000*X^17*S^5 + 8866296901656000000*X^17*S^4 - 50752875307162500000*X^17*S^3 - 190506798647681250000*X^17*S^2 - 248788299728695312500*X^17*S - 116435943964687500000*X^17 - 32019351840000000*X^16*S^7 - 467452436761800000*X^16*S^6 - 2518147324439730000*X^16*S^5 - 3628610885636100000*X^16*S^4 + 14882433135743250000*X^16*S^3 + 65288647420183437500*X^16*S^2 + 92528312350770703125*X^16*S + 46255875477550781250*X^16 + 4764784500000000*X^15*S^7 + 81422864885880000*X^15*S^6 + 509913660045420000*X^15*S^5 + 937621868527275000*X^15*S^4 - 2858785550309500000*X^15*S^3 - 15101230431400781250*X^15*S^2 - 23396317523264843750*X^15*S - 12543808471570312500*X^15 - 453789000000000*X^14*S^7 - 9434956365450000*X^14*S^6 - 70289340686500500*X^14*S^5 - 161518805262805000*X^14*S^4 + 381918282748968750*X^14*S^3 + 2499178401583406250*X^14*S^2 + 4258734599967656250*X^14*S + 2456980064989453125*X^14 + 27011250000000*X^13*S^7 + 722872188750000*X^13*S^6 + 6617619468765500*X^13*S^5 + 18698444393779500*X^13*S^4 - 38127944309542500*X^13*S^3 - 307825343621193750*X^13*S^2 - 577465784709937500*X^13*S - 358886399927343750*X^13 - 918750000000*X^12*S^7 - 34703017187500*X^12*S^6 - 410163985318875*X^12*S^5 - 1385786046286250*X^12*S^4 + 3309205438151250*X^12*S^3 + 29366574049853125*X^12*S^2 + 59870302096218750*X^12*S + 39898426419296875*X^12 + 13671875000*X^11*S^7 + 888152343750*X^11*S^6 + 14822883671250*X^11*S^5 + 52691796366000*X^11*S^4 - 302056081501000*X^11*S^3 - 2298753302471250*X^11*S^2 - 4899242941525000*X^11*S - 3443620188281250*X^11 - 5105468750*X^10*S^6 - 172689900000*X^10*S^5 + 602322777100*X^10*S^4 + 27811866755400*X^10*S^3 + 159006423820250*X^10*S^2 + 333830399992500*X^10*S + 239391107309375*X^10 - 175781250*X^9*S^6 - 7059093750*X^9*S^5 - 175339714500*X^9*S^4 - 2066450994600*X^9*S^3 - 10070676224250*X^9*S^2 - 20410505718750*X^9*S - 14490998850000*X^9 + 217265625*X^8*S^5 + 8127326250*X^8*S^4 + 105294360450*X^8*S^3 + 548868068550*X^8*S^2 + 1163271979500*X^8*S + 847062851250*X^8 - 142537500*X^7*S^4 - 3248496500*X^7*S^3 - 22670189190*X^7*S^2 - 57977282350*X^7*S - 48496581000*X^7 + 250000*X^6*S^4 + 48806250*X^6*S^3 + 611597950*X^6*S^2 + 2216240850*X^6*S + 2406061375*X^6 - 150000*X^5*S^3 - 8618250*X^5*S^2 - 56022940*X^5*S - 88982550*X^5 + 33125*X^4*S^2 + 759375*X^4*S + 2141025*X^4 - 3250*X^3*S - 27810*X^3 + 125*X^2) * hS hs

end MO491655
end

section

/-!
# CM relations for `K = [X^(p-1)] f^m`, `B = [X^(p-2)] f^m` (t-coordinate)

`σ = -5 k̃²/ñ` (so `τ = tσ = 1/r`), `ψ = σ⁻¹`. The substitution lemma gives `K = (-5)^m K` and
`[t^(m+1)] F^m ψ = (-5)^m B`; the `g`-certificate gives `[t^(m+1)] F^m ψ + B = (6+2s) K`.
-/

open PowerSeries

namespace MO491655

variable {K : Type*} [Field K] {s : K}


lemma cc_nt : constantCoeff (nt s : K⟦X⟧) = 1 := by
  rw [Polynomial.constantCoeff_coe]; simp [nt]
lemma cc_kt : constantCoeff (kt s : K⟦X⟧) = 1 := by
  rw [Polynomial.constantCoeff_coe]; simp [kt]

/-- `ν = ñ⁻¹`, `κ = k̃⁻¹`. -/
noncomputable def νs (s : K) : K⟦X⟧ := (nt s : K⟦X⟧)⁻¹
noncomputable def κs (s : K) : K⟦X⟧ := (kt s : K⟦X⟧)⁻¹
noncomputable def σs (s : K) : K⟦X⟧ := C (-5) * (kt s : K⟦X⟧)^2 * νs s
noncomputable def ψs (s : K) : K⟦X⟧ := -C (5⁻¹) * (nt s : K⟦X⟧) * κs s^2

lemma hν (s : K) : (nt s : K⟦X⟧) * νs s = 1 := PowerSeries.mul_inv_cancel _ (by rw [cc_nt]; exact one_ne_zero)
lemma hκ (s : K) : (kt s : K⟦X⟧) * κs s = 1 := PowerSeries.mul_inv_cancel _ (by rw [cc_kt]; exact one_ne_zero)

lemma hσψ (h5 : (5:K) ≠ 0) : σs s * ψs s = 1 := by
  have h5' : (5 : K⟦X⟧) * C (5⁻¹) = 1 := by
    rw [show (5 : K⟦X⟧) = C 5 from (map_ofNat C 5).symm, ← map_mul, mul_inv_cancel₀ h5, map_one]
  simp only [σs, ψs, map_neg, show (C (5:K) : K⟦X⟧) = 5 from map_ofNat C 5]
  linear_combination (5 * C (5⁻¹) * (nt s * νs s) * (kt s * κs s + 1)) * hκ s
    + 5 * C (5⁻¹) * hν s + h5'

lemma hmap (hs : s^2 = 5) :
    (Ft s : K⟦X⟧) * (PowerSeries.derivative K) (X * σs s)^2 = C (-5) * σs s * Polynomial.aeval (X * σs s) (Ft s) := by
  have hP := congrArg (Polynomial.coeToPowerSeries.ringHom : Polynomial K →+* K⟦X⟧) (map_cert hs)
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X] at hP
  have hDν : (PowerSeries.derivative K) (νs s) = -(νs s^2 * (PowerSeries.derivative K) (nt s)) := D_inv _ _ (hν s)
  have hA : Polynomial.aeval (X * σs s) (Ft s)
      = 1 - (150 + 45 * C s) * (X * σs s)^2 + (900 + 280 * C s) * (X * σs s)^3 := by
    simp only [Ft, map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
      PowerSeries.algebraMap_eq, map_ofNat]
  have hD5 : (PowerSeries.derivative K) (5 : K⟦X⟧) = 0 := by rw [← map_ofNat C 5]; exact derivative_C
  rw [hA, D_X_mul]
  simp only [σs, hD5, Derivation.leibniz, Derivation.leibniz_pow, hDν, derivative_coe, dkt_eq, dnt_eq,
    smul_eq_mul, nsmul_eq_mul, map_neg, Nat.cast_ofNat,
    show (C (5:K) : K⟦X⟧) = 5 from map_ofNat C 5, show 2 - 1 = 1 from rfl, pow_one]
  set k := (kt s : K⟦X⟧); set n := (nt s : K⟦X⟧); set dk := (dkt s : K⟦X⟧)
  set dn := (dnt s : K⟦X⟧); set ν := νs s; set F := (Ft s : K⟦X⟧); set S := (C s : K⟦X⟧)
  have hn : n * ν = 1 := hν s
  linear_combination
    (F * ((-5 * k^2 * ν + X * (-5 * k^2 * -(ν^2 * dn) + ν * (-5 * (2 * (k * dk)))))
      - 5 * ν^2 * (k^2 * n + X * (2 * k * dk * n - k^2 * dn))) * 5 * ν * (k^2 + 2 * X * k * dk)
     + 25 * k^2 * (ν * (n^2 * ν^2 + n * ν + 1) - 25 * (150 + 45 * S) * X^2 * k^4 * ν^3)) * hn
    + 25 * ν^4 * hP

omit [Field K] in
lemma D_ofNat' {K : Type*} [Field K] (n : ℕ) [n.AtLeastTwo] :
    PowerSeries.derivative K (no_index (OfNat.ofNat n : K⟦X⟧)) = 0 := by
  rw [← map_ofNat C n]; exact derivative_C

section CharP
variable {p m : ℕ} [Fact p.Prime] [CharP K p]

/-- Substitution lemma applied: `K = (-5)^m K`, `[t^(m+1)] F^m ψ = (-5)^m B`. -/
theorem cm_subst_KB (hm : 2*m+1 = p) (hs : s^2 = 5) (h5 : (5:K) ≠ 0) :
    (Ft s ^ m).coeff m = (-5)^m * (Ft s ^ m).coeff m ∧
    coeff (m+1) ((Ft s : K⟦X⟧)^m * ψs s) = (-5)^m * (Ft s ^ m).coeff (m+1) := by
  have h1 := cm_subst hm (σs s) (ψs s) (hσψ h5) (Ft s) (-5) (hmap hs) 0 (show m + 0 < p by omega)
  have h2 := cm_subst hm (σs s) (ψs s) (hσψ h5) (Ft s) (-5) (hmap hs) 1 (show m + 1 < p by have := (Fact.out : p.Prime).two_le; omega)
  rw [pow_zero, mul_one, ← Polynomial.coe_pow, Polynomial.coeff_coe] at h1
  rw [pow_one] at h2
  exact ⟨by simpa using h1, h2⟩

end CharP
end MO491655
end

section

/-!
# CM conclusion in terms of `Cm`

`K̂(v) = [X^(p-1)] fv^m` with `fv = X³ - 15(3v+10)X + 20s(9v+14)` equals `Cm m (12s) (45(2-v))` by the
shift `X ↦ X + 4s` (coefficient `p-1` is shift-invariant in degree `≤ 2p-2`). At `v = s` the CM relations
and the `v`-certificate give `20 q q' = -3 s q²` for `q(v) = Cm m 1 ((2-v)/16)` at `v = s`.
-/

open Polynomial Finset

namespace MO491655

section Shift
variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [CharP A p]

/-- `[X^(p-1)]` is invariant under `X ↦ X + c` in degree `≤ 2p-2`. -/
lemma coeff_comp_shift (P : A[X]) (hP : P.natDegree ≤ 2*p - 2) (c : A) :
    (P.comp (X + C c)).coeff (p-1) = P.coeff (p-1) := by
  have hp2 := hp.out.two_le
  rw [comp_eq_sum_left, Polynomial.sum_over_range' _ (by simp) (2*p-1) (by omega), finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_add_C_pow]
  rw [Finset.sum_eq_single (p-1)]
  · simp
  · intro i hi hne
    simp only [mem_range] at hi
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · have hdvd : p ∣ i.choose (p-1) := by
        have := hp.out.dvd_choose_add (a := p-1) (b := i-(p-1)) (by omega) (by omega) (by omega)
        rwa [show p - 1 + (i - (p-1)) = i by omega] at this
      rw [(CharP.cast_eq_zero_iff A p _).2 hdvd]; simp
  · intro h; simp only [mem_range, not_lt] at h; omega

end Shift

section Family
variable {A : Type*} [CommRing A]

/-- The CM family in the coordinate `v = 2u` (rescaled by `X ↦ X/(2s)`). -/
noncomputable def fv (s v : A) : A[X] := X^3 - C (15*(3*v+10)) * X + C (20*s*(9*v+14))

lemma fv_shift {s : A} (hs : s^2 = 5) (v : A) :
    (fv s v).comp (X + C (4*s)) = X * (C 1 * X^2 + C (12*s) * X + C (45*(2-v))) := by
  have hS : (C s : A[X])^2 = 5 := by rw [← map_pow, hs]; exact map_ofNat C 5
  simp only [fv, sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp]
  simp only [map_mul, map_add, map_sub, map_ofNat, map_one]
  linear_combination (48 * X + 64 * C s) * hS

lemma fv_natDegree (s v : A) : (fv s v).natDegree ≤ 3 := by
  unfold fv; compute_degree!

variable {p m : ℕ} [Fact p.Prime] [CharP A p]

theorem Khat_eq (hm : 2*m+1 = p) {s : A} (hs : s^2 = 5) (v : A) :
    ((fv s v)^m).coeff (2*m) = Cm m (12*s) (45*(2-v)) := by
  have hdeg : ((fv s v)^m).natDegree ≤ 2*p - 2 :=
    (natDegree_pow_le).trans (by
      have := Nat.mul_le_mul_left m (fv_natDegree s v); omega)
  rw [show 2*m = p - 1 by omega, ← coeff_comp_shift _ hdeg (4*s), pow_comp, fv_shift hs, mul_pow,
    show p - 1 = m + m by omega, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel, Cm_eq_coeff]

end Family

section Field
variable {K : Type*} [Field K] {s : K}

noncomputable def fhat (s : K) : K[X] := X^3 - C (150 + 45*s) * X + C (900 + 280*s)

lemma fv_self (hs : s^2 = 5) : fv s s = fhat s := by
  unfold fv fhat
  rw [show 15*(3*s+10) = 150 + 45*s by ring, show 20*s*(9*s+14) = 900 + 280*s by linear_combination 180*hs]

lemma fhat_natDegree (s : K) : (fhat s).natDegree ≤ 3 := by unfold fhat; compute_degree!

lemma Ft_reflect (s : K) : Ft s = reflect 3 (fhat s) := by
  have h : fhat s = X^3 + C (-(150 + 45*s)) * X^1 + C (900 + 280*s) := by
    unfold fhat; rw [map_neg, pow_one]; ring
  rw [h, reflect_add, reflect_add, reflect_monomial, reflect_C_mul, reflect_monomial, reflect_C,
    revAt_le (by norm_num), revAt_le (by norm_num), Ft, map_neg]
  norm_num; ring

lemma reflect_pow3 (f : K[X]) (hf : f.natDegree ≤ 3) (k : ℕ) :
    reflect (3*k) (f^k) = (reflect 3 f)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show 3*(k+1) = 3*k + 3 by ring,
      reflect_mul _ _ ((natDegree_pow_le).trans (by have := Nat.mul_le_mul_left k hf; omega)) hf, ih,
      pow_succ]

lemma Ft_pow_coeff (s : K) (m j : ℕ) (hj : j ≤ 3*m) :
    (Ft s ^ m).coeff j = (fhat s ^ m).coeff (3*m - j) := by
  rw [Ft_reflect, ← reflect_pow3 _ (fhat_natDegree s), coeff_reflect, revAt_le hj]


end Field
lemma Cm_rescale {A : Type*} [CommRing A] {s c : A} (hs : s^2 = 5) (hc : 16 * c = 1) (v : A) :
    Cm m (12*s) (45*(2-v)) = (12*s)^m * Cm m 1 (c * (2-v)) := by
  rw [← Cm_smul, mul_one]; congr 1
  linear_combination (-(45:A)*(2-v)) * hc - 144 * c * (2-v) * hs

end MO491655
end

section

/-!
# Closing the fibre identity: CM relation ⇒ `Σ (20j+3) w_j (-1/4)^j = 0` ⇒ `5 D_F = -H`
-/

open Polynomial Finset TrivSqZeroExt

namespace MO491655

section Dual
variable {K : Type*} [Field K]

/-- Values and first derivative through dual numbers. -/
lemma aeval_dual (P : K[X]) (x e : K) :
    (aeval (inl x + inr e : TrivSqZeroExt K K) P).snd = e * (derivative P).eval x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, snd_add, hP, hQ, derivative_add, eval_add]; ring
  | monomial n a =>
    simp only [aeval_monomial, derivative_monomial, eval_monomial, snd_mul, snd_pow, fst_pow,
      algebraMap_eq_inl, fst_inl, snd_inl, fst_add, snd_add, fst_inr, snd_inr, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_add, add_zero, nsmul_eq_mul]
    rcases n with _ | n
    · simp
    · simp; ring

variable {R : Type*} [CommRing R] [Algebra K R]

/-- `Cm m 1 B = A(4B)`. -/
lemma Cm_eq_Apol (m : ℕ) (h4 : (4:K) ≠ 0) (B : R) : Cm m (1:R) B = aeval (4*B) (Apol K m) := by
  rw [Cm, Apol, map_sum]
  rw [sum_extend _ (N' := m+1) (by omega) (fun j hj => by
    rw [Nat.choose_eq_zero_of_lt (by omega : m < 2*j)]; simp)]
  apply sum_congr rfl; intro j hj
  rw [map_mul, aeval_C, map_pow, aeval_X, aS, one_pow, mul_one, mul_pow]
  have : algebraMap K R (4⁻¹) * 4 = 1 := by
    rw [show (4:R) = algebraMap K R 4 from (map_ofNat _ 4).symm, ← map_mul, inv_mul_cancel₀ h4, map_one]
  have hj' : (algebraMap K R 4⁻¹)^j * 4^j = 1 := by rw [← mul_pow, this, one_pow]
  simp only [map_mul, map_pow, map_natCast]
  linear_combination (-((m.choose (2*j) : R) * (Nat.centralBinom j : R) * B^j)) * hj'

end Dual

section CharP
variable {K : Type*} [Field K] {s : K} {p m : ℕ} [Fact p.Prime] [CharP K p]

lemma W_weighted (z : K) :
    ∑ j ∈ range (m+1), (20*(j:K)+3) * ((m.choose j : K)^2 * m.choose (2*j)) * z^j
      = 20 * z * (derivative (Wpol K m)).eval z + 3 * (Wpol K m).eval z := by
  rw [Wpol, derivative_sum, eval_finsetSum, eval_finsetSum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro j hj
  rw [derivative_C_mul_X_pow, eval_C_mul, eval_C_mul, eval_X_pow, eval_X_pow, wS]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_one_sub_one, pow_succ]; push_cast; ring


end CharP
end MO491655
namespace MO491655
section Assembly
variable {p m : ℕ} [hp : Fact p.Prime]
lemma fibre_eq_W {K : Type*} [Field K] [CharP K p] (hm : 2*m+1 = p) :
    8 * (5 * DF K m + Hv K m) = 16^m * ((-1)^m
      * ∑ j ∈ range (m+1), (20*(j:K)+3) * ((m.choose j : K)^2 * m.choose (2*j)) * (-4:K)⁻¹^j) := by
  rw [← franel_to_W (K := K) hm, show (8:K) * (5 * DF K m + Hv K m) = 4 * (2 * (5 * DF K m + Hv K m)) by ring,
    fibre_dsum, dsum_to_franel (K := K) hm]; ring
end Assembly
end MO491655
end

section

/-!
# The section identity `100 D_S = 19 H`

`R(a, a², 0) = Σ_n c_n a^(m-n)`, `V(x) = Σ c_n x^n`; telescoping gives the third-order operator
`L V = 0`; the symmetric-square invariant `I` is constant, `I(0) = 0` via the Legendre square, and at
`x = -1/2` it forces `25 V' = 6 V` once `H ≠ 0`.
-/

open Polynomial Finset

namespace MO491655

/-- `T(n,r) = C(m,2n+2r) C(2n+2r,n+r) C(m-2n-2r,n) C(m,r)`. -/
def Ts (m n r : ℕ) : ℕ :=
  m.choose (2*n+2*r) * Nat.centralBinom (n+r) * (m-2*n-2*r).choose n * m.choose r

section Expand
variable {A : Type*} [CommRing A]

lemma S_term (m j : ℕ) (hj : 2*j ≤ m) (a : A) :
    ((X - C 4)^m * ((X^2 + C a * X + C 0)^(m-2*j) * (C (a^2) * X)^j)).coeff m
      = ∑ t ∈ range (j+1), ((m-2*j).choose t * m.choose (j-t) : A) * (-4)^(m-(j-t)) * a^(m-t) := by
  have e1 : (X^2 + C a * X + C 0 : A[X]) = X * (X + C a) := by simp; ring
  have e2 : (X - C 4 : A[X]) = X + C (-4) := by simp [sub_eq_add_neg]
  have : (X + C (-4))^m * ((X * (X + C a))^(m-2*j) * (C (a^2) * X)^j)
      = C ((a^2)^j) * X^(m-j) * ((X + C a)^(m-2*j) * (X + C (-4))^m) := by
    rw [show m - j = (m-2*j) + j by omega, pow_add, mul_pow (X : A[X])]; simp only [map_pow]; ring
  rw [e1, e2, this, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
    show m - (m-j) = j by omega, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  apply sum_congr rfl; intro t ht; simp only [mem_range] at ht
  rw [coeff_X_add_C_pow, coeff_X_add_C_pow]
  by_cases htn : t ≤ m - 2*j
  · rw [show m - t = 2*j + (m-2*j-t) by omega, pow_add, ← pow_mul]; push_cast; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m - 2*j < t)]; simp

/-- Exact expansion of `R(a, a², 0)`. -/
theorem S_expand (m : ℕ) (a : A) :
    Rf m a (a^2) 0 = ∑ n ∈ range (m+1), ∑ r ∈ range (m+1), (Ts m n r : A) * (-4)^(m-r) * a^(m-n) := by
  rw [Rf, Cm, mul_sum, finsetSum_coeff]
  have h1 : ∀ j ∈ range (m/2+1), ((X - C 4)^m * ((m.choose (2*j) : A[X]) * (Nat.centralBinom j : A[X])
      * (X^2 + C a * X + C 0)^(m-2*j) * (C (a^2) * X)^j)).coeff m
      = ∑ t ∈ range (j+1), (m.choose (2*j) * Nat.centralBinom j : A)
          * (((m-2*j).choose t * m.choose (j-t) : A) * (-4)^(m-(j-t)) * a^(m-t)) := by
    intro j hj; simp only [mem_range] at hj
    rw [show ((X - C 4)^m * ((m.choose (2*j) : A[X]) * (Nat.centralBinom j : A[X])
        * (X^2 + C a * X + C 0)^(m-2*j) * (C (a^2) * X)^j))
        = C ((m.choose (2*j) : A) * Nat.centralBinom j) * ((X - C 4)^m * ((X^2 + C a * X + C 0)^(m-2*j)
          * (C (a^2) * X)^j)) by simp only [map_mul, map_natCast]; ring]
    rw [coeff_C_mul, S_term m j (by omega), mul_sum]
  rw [sum_congr rfl h1, range_eq_Ico]
  simp_rw [range_eq_Ico]
  rw [← sum_Ico_Ico_comm, ← range_eq_Ico, ← range_eq_Ico]
  have h2 : ∀ t ∈ range (m/2+1), ∑ j ∈ Ico t (m/2+1), (m.choose (2*j) * Nat.centralBinom j : A)
      * (((m-2*j).choose t * m.choose (j-t) : A) * (-4)^(m-(j-t)) * a^(m-t))
      = ∑ r ∈ Ico 0 (m+1), (Ts m t r : A) * (-4)^(m-r) * a^(m-t) := by
    intro t ht; simp only [mem_range] at ht
    rw [sum_Ico_eq_sum_range, ← range_eq_Ico, sum_extend _ (N' := m+1) (by omega) (fun r hr => by
      rw [Nat.choose_eq_zero_of_lt (by omega : m < 2*(t+r))]; simp)]
    apply sum_congr rfl; intro r hr
    rw [Ts, show 2*(t+r) = 2*t+2*r by ring, show m - (2*t+2*r) = m-2*t-2*r by omega,
      show t + r - t = r by omega]; push_cast; ring
  rw [sum_congr rfl h2, sum_extend _ (N' := m+1) (by omega) (fun t ht => by
    apply sum_eq_zero; intro r hr; rw [Ts, Nat.choose_eq_zero_of_lt (by omega : m < 2*t+2*r)]; simp)]
  apply sum_congr rfl; intro t ht; rw [← range_eq_Ico]

end Expand

section Ratios
open Nat

lemma Ts_zero {m n r : ℕ} (h : m < 3*n+2*r) : Ts m n r = 0 := by
  unfold Ts
  rcases lt_or_ge m (2*n+2*r) with h1 | h1
  · rw [Nat.choose_eq_zero_of_lt h1]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m - 2*n - 2*r < n)]; ring

/-- Factorial form: `T(n,r) (n+r)!² n! (m-3n-2r)! r! (m-r)! = m!²`. -/
lemma Ts_fact (m n r : ℕ) (h : 3*n+2*r ≤ m) :
    Ts m n r * ((n+r)! ^ 2 * n ! * (m-3*n-2*r)! * r ! * (m-r)!) = m ! ^ 2 := by
  have a1 := Nat.choose_mul_factorial_mul_factorial (by omega : 2*n+2*r ≤ m)
  have a2 := Nat.choose_mul_factorial_mul_factorial (by omega : n+r ≤ 2*(n+r))
  have a3 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ m-2*n-2*r)
  have a4 := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ m)
  rw [show 2*(n+r) - (n+r) = n+r by omega] at a2
  rw [show m - 2*n - 2*r - n = m - 3*n - 2*r by omega] at a3
  calc Ts m n r * ((n+r)! ^ 2 * n ! * (m-3*n-2*r)! * r ! * (m-r)!)
      = (m.choose (2*n+2*r) * ((2*(n+r)).choose (n+r) * (n+r)! * (n+r)!)
          * ((m-2*n-2*r).choose n * n ! * (m-3*n-2*r)!)) * (m.choose r * r ! * (m-r)!) := by
        unfold Ts Nat.centralBinom; ring
    _ = m ! ^ 2 := by
        rw [a2, a3, a4, show 2*(n+r) = 2*n+2*r by ring, show m - 2*n - 2*r = m - (2*n+2*r) by omega,
          a1]; ring

lemma fact_pos' (n : ℕ) : 0 < n ! := Nat.factorial_pos n

/-- Ratio `T(k+2,r)/T(k,r)`. -/
lemma Ts_ratio1 (m k r : ℕ) :
    Ts m (k+2) r * ((k+2)*(k+1)*(r+k+1)^2*(r+k+2)^2) = Ts m k r * (m-3*k-2*r).descFactorial 6 := by
  by_cases h : 3*(k+2)+2*r ≤ m
  · have e1 := Ts_fact m (k+2) r h
    have e2 := Ts_fact m k r (by omega)
    have hd := Nat.factorial_mul_descFactorial (by omega : 6 ≤ m-3*k-2*r)
    rw [show m - 3*k - 2*r - 6 = m - 3*(k+2) - 2*r by omega] at hd
    have f1 : (k+2+r)! = (r+k+2)*(r+k+1)*(k+r)! := by
      rw [show k+2+r = (k+r+1)+1 by ring, Nat.factorial_succ, Nat.factorial_succ]; ring_nf
    have f2 : (k+2)! = (k+2)*(k+1)*k ! := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (fact_pos' (k+r)) 2) (fact_pos' k)) (fact_pos' (m-3*(k+2)-2*r))) (fact_pos' r))
      (fact_pos' (m-r)))
    calc Ts m (k+2) r * ((k+2)*(k+1)*(r+k+1)^2*(r+k+2)^2)
          * ((k+r)! ^ 2 * k ! * (m-3*(k+2)-2*r)! * r ! * (m-r)!)
        = Ts m (k+2) r * ((k+2+r)! ^ 2 * (k+2)! * (m-3*(k+2)-2*r)! * r ! * (m-r)!) := by
          rw [f1, f2]; ring
      _ = m ! ^ 2 := e1
      _ = Ts m k r * ((k+r)! ^ 2 * k ! * (m-3*k-2*r)! * r ! * (m-r)!) := e2.symm
      _ = _ := by rw [← hd]; ring
  · rw [Ts_zero (by omega : m < 3*(k+2)+2*r), zero_mul]
    rcases lt_or_ge m (3*k+2*r) with h' | h'
    · rw [Ts_zero h', zero_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), mul_zero]

/-- Ratio `T(k+1,r)/T(k,r)`. -/
lemma Ts_ratio2 (m k r : ℕ) :
    Ts m (k+1) r * ((k+1)*(r+k+1)^2) = Ts m k r * (m-3*k-2*r).descFactorial 3 := by
  by_cases h : 3*(k+1)+2*r ≤ m
  · have e1 := Ts_fact m (k+1) r h
    have e2 := Ts_fact m k r (by omega)
    have hd := Nat.factorial_mul_descFactorial (by omega : 3 ≤ m-3*k-2*r)
    rw [show m - 3*k - 2*r - 3 = m - 3*(k+1) - 2*r by omega] at hd
    have f1 : (k+1+r)! = (r+k+1)*(k+r)! := by
      rw [show k+1+r = (k+r)+1 by ring, Nat.factorial_succ]; ring_nf
    have f2 : (k+1)! = (k+1)*k ! := Nat.factorial_succ k
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (fact_pos' (k+r)) 2) (fact_pos' k)) (fact_pos' (m-3*(k+1)-2*r))) (fact_pos' r))
      (fact_pos' (m-r)))
    calc Ts m (k+1) r * ((k+1)*(r+k+1)^2)
          * ((k+r)! ^ 2 * k ! * (m-3*(k+1)-2*r)! * r ! * (m-r)!)
        = Ts m (k+1) r * ((k+1+r)! ^ 2 * (k+1)! * (m-3*(k+1)-2*r)! * r ! * (m-r)!) := by
          rw [f1, f2]; ring
      _ = m ! ^ 2 := e1
      _ = Ts m k r * ((k+r)! ^ 2 * k ! * (m-3*k-2*r)! * r ! * (m-r)!) := e2.symm
      _ = _ := by rw [← hd]; ring
  · rw [Ts_zero (by omega : m < 3*(k+1)+2*r), zero_mul]
    rcases lt_or_ge m (3*k+2*r) with h' | h'
    · rw [Ts_zero h', zero_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), mul_zero]

/-- Ratio `T(k,r+1)/T(k,r)` (without the sign/power of `-4`). -/
lemma Ts_ratio3 (m k r : ℕ) :
    Ts m k (r+1) * ((r+1)*(r+k+1)^2) = Ts m k r * ((m-3*k-2*r).descFactorial 2 * (m-r)) := by
  by_cases h : 3*k+2*(r+1) ≤ m
  · have e1 := Ts_fact m k (r+1) h
    have e2 := Ts_fact m k r (by omega)
    have hd := Nat.factorial_mul_descFactorial (by omega : 2 ≤ m-3*k-2*r)
    rw [show m - 3*k - 2*r - 2 = m - 3*k - 2*(r+1) by omega] at hd
    have f1 : (k+(r+1))! = (r+k+1)*(k+r)! := by
      rw [show k+(r+1) = (k+r)+1 by ring, Nat.factorial_succ]; ring_nf
    have f2 : (r+1)! = (r+1)*r ! := Nat.factorial_succ r
    have f3 : (m-r)! = (m-r)*(m-(r+1))! := by
      rw [show m - r = (m-(r+1))+1 by omega, Nat.factorial_succ]
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (fact_pos' (k+r)) 2) (fact_pos' k)) (fact_pos' (m-3*k-2*(r+1)))) (fact_pos' r))
      (fact_pos' (m-(r+1))))
    calc Ts m k (r+1) * ((r+1)*(r+k+1)^2)
          * ((k+r)! ^ 2 * k ! * (m-3*k-2*(r+1))! * r ! * (m-(r+1))!)
        = Ts m k (r+1) * ((k+(r+1))! ^ 2 * k ! * (m-3*k-2*(r+1))! * (r+1)! * (m-(r+1))!) := by
          rw [f1, f2]; ring
      _ = m ! ^ 2 := e1
      _ = Ts m k r * ((k+r)! ^ 2 * k ! * (m-3*k-2*r)! * r ! * (m-r)!) := e2.symm
      _ = _ := by rw [← hd, f3]; ring
  · rw [Ts_zero (by omega : m < 3*k+2*(r+1)), zero_mul]
    rcases lt_or_ge m (3*k+2*r) with h' | h'
    · rw [Ts_zero h', zero_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), zero_mul, mul_zero]

end Ratios

section Tel
variable {K : Type*} [Field K]

/-- Telescoper polynomial. -/
def Ptel (k r : K) : K := 256*r^4+(1056*k+560)*r^3+(1504*k^2+1712*k+432)*r^2
  +(720*k^3+1512*k^2+996*k+202)*r+216*k^3+500*k^2+334*k+65

/-- One telescoping step (the fixed rational certificate), with `m = -1/2`. -/
lemma tel_step (h2 : (2:K) ≠ 0) (k r m T0 T1 T2 T3 : K) (hcast : 2*m+1 = 0)
    (hk2 : k+2 ≠ 0) (hk1 : k+1 ≠ 0) (hr1 : r+k+1 ≠ 0) (hr2 : r+k+2 ≠ 0) (hr : r+1 ≠ 0)
    (e1 : T2 * ((k+2)*(k+1)*(r+k+1)^2*(r+k+2)^2) = T0 * ((m-3*k-2*r)*(m-3*k-2*r-1)*(m-3*k-2*r-2)
      *(m-3*k-2*r-3)*(m-3*k-2*r-4)*(m-3*k-2*r-5)))
    (e2 : T1 * ((k+1)*(r+k+1)^2) = T0 * ((m-3*k-2*r)*(m-3*k-2*r-1)*(m-3*k-2*r-2)))
    (e3 : T3 * (-4*(r+1)*(r+k+1)^2) = T0 * ((m-3*k-2*r)*(m-3*k-2*r-1)*(m-r))) :
    2*(k+2)*(k+1)*(2*k+3) * T2 + (3*(k+1)+116*(k+1)^3) * T1 + 3*(2*k+1)*(6*k+1)*(6*k+5) * T0
      = (r+1) * Ptel k (r+1) / (r+k+2)^2 * T3 - r * Ptel k r / (r+k+1)^2 * T0 := by
  have hm : m = -2⁻¹ := by field_simp; linear_combination hcast
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K) = 2*2 by ring]; exact mul_ne_zero h2 h2
  rw [eq_div_of_mul_eq (by simp [*]) e1, eq_div_of_mul_eq (by simp [*]) e2,
    eq_div_of_mul_eq (by simp [*]) e3, hm, Ptel, Ptel]
  field_simp
  ring

end Tel

section Rec
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
lemma cast_desc (a j : ℕ) : ((a.descFactorial j : ℕ) : K) = ∏ i ∈ range j, ((a:K) - i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, ih, mul_comm]
    by_cases h : j ≤ a
    · rw [Nat.cast_sub h]
    · have : a.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
      rw [this, Nat.cast_zero] at ih; rw [← ih]; ring

variable (K) in
noncomputable def TK (m n r : ℕ) : K := (Ts m n r : K) * (-4)^(m-r)
variable (K) in
noncomputable def cS (m n : ℕ) : K := ∑ r ∈ range (m+1), TK K m n r

/-- Three-term recurrence for the section coefficients (telescoping over `r`). -/
theorem rec_sec (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) (k : ℕ) :
    2*((k:K)+2)*(k+1)*(2*k+3) * cS K m (k+2) + (3*((k:K)+1)+116*((k:K)+1)^3) * cS K m (k+1)
      + 3*(2*(k:K)+1)*(6*k+1)*(6*k+5) * cS K m k = 0 := by
  have hcast : 2*(m:K)+1 = 0 := by
    have := CharP.cast_eq_zero K p; rw [← hm] at this; push_cast at this; exact this
  set F : ℕ → K := fun r => (r:K) * Ptel (k:K) r / ((r:K)+k+1)^2 * TK K m k r with hF
  have step : ∀ r ∈ range (m+1), 2*((k:K)+2)*(k+1)*(2*k+3) * TK K m (k+2) r
      + (3*((k:K)+1)+116*((k:K)+1)^3) * TK K m (k+1) r + 3*(2*(k:K)+1)*(6*k+1)*(6*k+5) * TK K m k r
      = F (r+1) - F r := by
    intro r hr; simp only [mem_range] at hr
    by_cases hk : 3*k+2*r ≤ m
    · have hne : ∀ j : ℕ, j < p → j ≠ 0 → (j:K) ≠ 0 := fun j hj h0 => cast_ne_K hj h0
      have hrm : r < m ∨ m = 0 := by omega
      have m0 : m ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
      have hpow : ((-4:K))^(m-r) = (-4)^(m-(r+1)) * (-4) := by
        rw [← pow_succ, show m - (r+1) + 1 = m - r by omega]
      have r1 := congrArg (fun t : ℕ => (t:K) * (-4)^(m-r)) (Ts_ratio1 m k r)
      have r2 := congrArg (fun t : ℕ => (t:K) * (-4)^(m-r)) (Ts_ratio2 m k r)
      have r3 := congrArg (fun t : ℕ => (t:K) * (-4)^(m-r)) (Ts_ratio3 m k r)
      have hl : ((m - 3*k - 2*r : ℕ) : K) = m - 3*k - 2*r := by
        rw [show m - 3*k - 2*r = m - (3*k+2*r) by omega, Nat.cast_sub hk]; push_cast; ring
      have hmr : ((m - r : ℕ) : K) = m - r := Nat.cast_sub (by omega)
      simp only [Nat.cast_mul, cast_desc, prod_range_succ, prod_range_zero, Nat.cast_pow,
        Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, hl, hmr, Nat.cast_zero, sub_zero, one_mul] at r1 r2 r3
      have := tel_step h2 (k:K) (r:K) (m:K) (TK K m k r) (TK K m (k+1) r) (TK K m (k+2) r) (TK K m k (r+1))
        hcast (by have := hne (k+2) (by omega) (by omega); push_cast at this; exact this)
        (by have := hne (k+1) (by omega) (by omega); push_cast at this; exact this)
        (by have := hne (r+k+1) (by omega) (by omega); push_cast at this; exact this)
        (by have := hne (r+k+2) (by omega) (by omega); push_cast at this; exact this)
        (by have := hne (r+1) (by omega) (by omega); push_cast at this; exact this)
        (by simp only [TK]; linear_combination r1) (by simp only [TK]; linear_combination r2)
        (by simp only [TK]; rw [hpow] at r3 ⊢; linear_combination r3)
      rw [this, hF]; push_cast; ring
    · simp only [hF, TK]
      rw [Ts_zero (by omega : m < 3*(k+2)+2*r), Ts_zero (by omega : m < 3*(k+1)+2*r),
        Ts_zero (by omega : m < 3*k+2*r), Ts_zero (by omega : m < 3*k+2*(r+1))]; simp
  have hsum := sum_congr rfl step
  rw [sum_range_sub F] at hsum
  simp only [cS, mul_sum, ← sum_add_distrib]
  rw [hsum]
  simp only [hF, TK, Nat.cast_zero, zero_mul, zero_div, sub_zero]
  rw [Ts, Nat.choose_eq_zero_of_lt (by omega : m < m+1)]; simp

end Rec

section ODE
variable {K : Type*} [Field K]

noncomputable def Dsec : K[X] := X + 29*X^2 + 54*X^3
/-- Twice the monic symmetric-square operator, cleared. -/
noncomputable def M2op (V : K[X]) : K[X] :=
  4 * Dsec * derivative (derivative (derivative V)) + 6 * derivative Dsec * derivative (derivative V)
  + (119 + 678*X) * derivative V + 15 * V
/-- Four times the invariant `I = D(2VV''-V'²) + D'VV' + (3/4)(10x+1)V²`. -/
noncomputable def I4 (V : K[X]) : K[X] :=
  4 * Dsec * (2 * V * derivative (derivative V) - (derivative V)^2) + 4 * derivative Dsec * V * derivative V
  + 3 * (10*X + 1) * V^2

lemma Dsec_deriv : derivative (Dsec : K[X]) = 1 + 58*X + 162*X^2 := by
  unfold Dsec; simp only [derivative_add, derivative_mul, derivative_X, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, map_ofNat]; ring

lemma I4_deriv (V : K[X]) : derivative (I4 V) = 2 * V * M2op V := by
  have d2 : derivative (derivative (Dsec : K[X])) = 58 + 324*X := by
    rw [Dsec_deriv]; simp only [derivative_add, derivative_mul, derivative_X, derivative_X_pow,
      derivative_ofNat, derivative_one]; simp only [Nat.cast_ofNat, map_ofNat]; ring
  unfold I4 M2op
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
    derivative_ofNat, derivative_one, d2, Nat.cast_ofNat, map_ofNat]
  rw [Dsec_deriv]; ring

lemma M2_theta (V : K[X]) : X^2 * M2op V = 4 * th (th (th V)) - 6 * th (th V) + 2 * th V
    + X * (3 * th V + 116 * th (th (th V)))
    + 3 * X^2 * (72 * th (th (th V)) + 108 * th (th V) + 46 * th V + 5 * V) := by
  rw [th3_eq, th2_eq, M2op, th, Dsec_deriv, Dsec]; ring

end ODE

section SecODE
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

lemma cS_zero {n : ℕ} (h : m < 3*n) : cS K m n = 0 := by
  unfold cS TK; apply sum_eq_zero; intro r hr; rw [Ts_zero (by omega)]; simp

variable (K) in
noncomputable def Vsec (m : ℕ) : K[X] := ∑ n ∈ range (m+1), C (cS K m n) * X^n

omit [Fact p.Prime] [CharP K p] in
lemma Vsec_coeff (n : ℕ) : (Vsec K m).coeff n = cS K m n := by
  unfold Vsec; rw [coeff_sum_mono]; intro j hj; exact cS_zero (by omega)

omit [Fact p.Prime] [CharP K p] in
lemma Vsec_natDegree : (Vsec K m).natDegree ≤ m/3 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro n hn
  rw [Vsec_coeff]; exact cS_zero (by omega)

/-- `V` satisfies the third-order (symmetric-square) equation. -/
theorem sec_ode (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) : M2op (Vsec K m) = 0 := by
  have key : X^2 * M2op (Vsec K m) = 0 := by
    rw [M2_theta]; ext n
    simp only [show (4 : K[X]) = C 4 from rfl, show (6 : K[X]) = C 6 from rfl,
      show (2 : K[X]) = C 2 from rfl, show (3 : K[X]) = C 3 from rfl, show (116 : K[X]) = C 116 from rfl,
      show (72 : K[X]) = C 72 from rfl, show (108 : K[X]) = C 108 from rfl,
      show (46 : K[X]) = C 46 from rfl, show (5 : K[X]) = C 5 from rfl, mul_assoc,
      coeff_add, coeff_sub, coeff_C_mul, coeff_th, Vsec_coeff, coeff_zero]
    rcases n with _ | _ | k
    · simp
    · simp [coeff_X_pow_mul', coeff_th, Vsec_coeff]; ring
    · rw [coeff_X_mul, coeff_X_pow_mul', if_pos (by omega), show k + 2 - 2 = k by omega]
      simp only [coeff_add, coeff_C_mul, coeff_th, Vsec_coeff]
      have := rec_sec (K := K) hm h2 k
      push_cast; linear_combination this
  exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero 2 X_ne_zero)


end SecODE
section EvalW
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]
omit [Fact p.Prime] [CharP K p] in
lemma Wd_eval (z : K) : z * (derivative (Wpol K m)).eval z
    = ∑ j ∈ range (m+1), (j:K) * ((m.choose j : K)^2 * m.choose (2*j)) * z^j := by
  rw [Wpol, derivative_sum, eval_finsetSum, mul_sum]
  apply sum_congr rfl; intro j hj
  rw [derivative_C_mul_X_pow, eval_C_mul, eval_X_pow, wS]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_one_sub_one, pow_succ]; push_cast; ring

omit [Fact p.Prime] [CharP K p] in
lemma W_eval (z : K) : (Wpol K m).eval z = ∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j)) * z^j := by
  rw [Wpol, eval_finsetSum]; apply sum_congr rfl; intros; rw [eval_C_mul, eval_X_pow, wS]

end EvalW
section Link
open TrivSqZeroExt
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

variable (K) in
/-- Reversed section polynomial: `R(a,a²,0) = U(a)`. -/
noncomputable def Usec (m : ℕ) : K[X] := ∑ n ∈ range (m+1), C (cS K m n) * X^(m-n)

omit [Fact p.Prime] [CharP K p] in
lemma Rf_Usec {R : Type*} [CommRing R] [Algebra K R] (a : R) : Rf m a (a^2) 0 = aeval a (Usec K m) := by
  rw [S_expand, Usec, map_sum]; apply sum_congr rfl; intro n hn
  rw [map_mul, aeval_C, map_pow, aeval_X, cS, map_sum, sum_mul]; apply sum_congr rfl; intros
  simp only [TK, map_mul, map_pow, map_neg, map_natCast, map_ofNat]

omit [Fact p.Prime] [CharP K p] in
lemma Usec_eval (u x : K) (hux : u * x = 1) : (Usec K m).eval u = u^m * (Vsec K m).eval x := by
  rw [Usec, Vsec, eval_finsetSum, eval_finsetSum, mul_sum]; apply sum_congr rfl; intro n hn
  simp only [mem_range] at hn
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  rw [eval_C_mul, eval_C_mul, eval_X_pow, eval_X_pow, show n + k - n = k by omega]
  have hp : u^n * x^n = 1 := by rw [← mul_pow, hux, one_pow]
  linear_combination (-(cS K (n+k) n * u^k)) * hp

omit [Fact p.Prime] [CharP K p] in
lemma Usec_deriv (u x : K) (hux : u * x = 1) : u * (derivative (Usec K m)).eval u
    = m * (Usec K m).eval u - u^m * (x * (derivative (Vsec K m)).eval x) := by
  rw [Usec, Vsec, derivative_sum, derivative_sum, eval_finsetSum, eval_finsetSum, eval_finsetSum]
  simp only [mul_sum]; rw [← sum_sub_distrib]
  apply sum_congr rfl; intro n hn
  simp only [mem_range] at hn
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  simp only [derivative_C_mul_X_pow, eval_C_mul, eval_X_pow, show n + k - n = k by omega]
  have hp : u^n * x^n = 1 := by rw [← mul_pow, hux, one_pow]
  set c := cS K (n+k) n
  rcases n with _ | n <;> rcases k with _ | k
  · simp
  · simp only [Nat.add_one_sub_one]; push_cast; ring
  · simp only [Nat.add_one_sub_one]; push_cast
    linear_combination (c * ((n:K)+1)) * hp
  · simp only [Nat.add_one_sub_one]; push_cast
    linear_combination (c * ((n:K)+1) * u^(k+1)) * hp

/-- Section values through `U`: `H = U(-2)`, `D_S = U'(-2)`. -/
lemma Hv_Usec : Hv K m = (Usec K m).eval (-2) := by
  rw [Hv, show (4:K) = (-2)^2 by norm_num, Rf_Usec (K := K), coe_aeval_eq_eval]

omit [Fact p.Prime] [CharP K p] in
lemma DS_Usec : DS K m = (derivative (Usec K m)).eval (-2) := by
  rw [DS, show (inl 4 + inr (-4) : D1 K) = (inl (-2) + inr 1)^2 by ext <;> simp <;> norm_num, Rf_Usec (K := K),
    aeval_dual, one_mul]

end Link
end MO491655
end

-- DirectBridge
section
open Polynomial Finset

namespace MO491655

lemma mixed_ct_laurent {F : Type*} [CommRing F] (i j : ℕ) :
    (((1 + LaurentPolynomial.T 1 : LaurentPolynomial F)^i
      * (1 + LaurentPolynomial.T (-1))^j).coeff 0) = ((i + j).choose i : F) := by
  have hm : (1 + LaurentPolynomial.T (-1) : LaurentPolynomial F)
      = LaurentPolynomial.T (-1) * (1 + LaurentPolynomial.T 1) := by
    rw [mul_add, mul_one, ← LaurentPolynomial.T_add]
    norm_num [LaurentPolynomial.T_zero, add_comm]
  rw [hm, mul_pow, LaurentPolynomial.T_pow, mul_neg_one, mul_left_comm, ← pow_add,
    coeff_T_mul, zero_sub, neg_neg]
  have h1 : (1 + LaurentPolynomial.T 1 : LaurentPolynomial F)^(i + j)
      = Polynomial.toLaurent ((1 + X : F[X])^(i + j)) := by
    simp
  rw [h1, toLaurent_coeff_nat, coeff_one_add_X_pow, Nat.choose_symm_add]

lemma a_eq_Nk (F : Type*) [CommRing F] (k : ℕ) :
    (OMA.S_mo_491655.a k : F) = Nk F k := by
  let Q : (F[X])[X] := ((1 + X) * (X + 2 + 2 * C X))^k
  let P : F[X] := Q.coeff k
  let c : ℕ → F := fun j => (k.choose j : F) * (((α0 : F[X])^(k - j) * β0^j).coeff k)
  have hP1 : P = ∑ j ∈ range (k + 1), C (c j) * X^j := by
    have hQ : Q = ((α0 : F[X]).map C + C X * (β0 : F[X]).map C)^k := by
      simp only [Q, α0, β0, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one,
        Polynomial.map_ofNat, map_X]
      ring
    rw [show P = Q.coeff k from rfl, hQ, coeff_add_smul_pow]
    apply sum_congr rfl; intro j _
    rw [← Polynomial.map_pow, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map]
    simp only [c, map_mul, map_natCast]
    ring
  have hP2 : P = ∑ i ∈ range (k + 1), C ((k.choose i : F)^2 * 2^i) * (1 + X)^i := by
    have hQ : Q = (1 + X)^k * (X + C (2 * (1 + X)))^k := by
      simp only [Q, mul_pow, map_mul, map_add, map_one, map_ofNat]
      ring
    rw [show P = Q.coeff k from rfl, hQ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
    rw [coeff_one_add_X_pow, coeff_X_add_C_pow, show k - (k - i) = i by omega,
      Nat.choose_symm (by omega : i ≤ k)]
    simp only [map_mul, map_pow, map_natCast, map_ofNat, mul_pow]
    ring
  let φm : F[X] →+* LaurentPolynomial F :=
    Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))
  have hL1 : (Polynomial.toLaurent P * φm P).coeff 0 = Nk F k := by
    rw [hP1, map_sum, map_sum, Finset.sum_mul]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Nk]
    apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
    rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum]
    simp only [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single j]
    · simp only [φm, map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
        Polynomial.coe_eval₂RingHom, eval₂_C, eval₂_X, LaurentPolynomial.T_pow, mul_one, mul_neg_one]
      have hmul : LaurentPolynomial.C (c j) * LaurentPolynomial.T (j : ℤ)
            * (LaurentPolynomial.C (c j) * LaurentPolynomial.T (-(j : ℤ)))
          = LaurentPolynomial.C (c j * c j) * LaurentPolynomial.T 0 := by
        calc LaurentPolynomial.C (c j) * LaurentPolynomial.T (j : ℤ)
              * (LaurentPolynomial.C (c j) * LaurentPolynomial.T (-(j : ℤ)))
            = (LaurentPolynomial.C (c j) * LaurentPolynomial.C (c j))
              * (LaurentPolynomial.T (j : ℤ) * LaurentPolynomial.T (-(j : ℤ))) := by ring
          _ = LaurentPolynomial.C (c j * c j) * LaurentPolynomial.T ((j : ℤ) + -(j : ℤ)) := by
              rw [← map_mul, ← LaurentPolynomial.T_add]
          _ = LaurentPolynomial.C (c j * c j) * LaurentPolynomial.T 0 := by simp
      rw [hmul, LaurentPolynomial.T_zero, mul_one, ← LaurentPolynomial.single_eq_C]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, c]
      ring
    · intro l hl hne; simp only [mem_range] at hl
      simp only [φm, map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
        Polynomial.coe_eval₂RingHom, eval₂_C, eval₂_X, LaurentPolynomial.T_pow, mul_one, mul_neg_one]
      have hmul : LaurentPolynomial.C (c j) * LaurentPolynomial.T (j : ℤ)
            * (LaurentPolynomial.C (c l) * LaurentPolynomial.T (-(l : ℤ)))
          = LaurentPolynomial.C (c j * c l) * LaurentPolynomial.T ((j : ℤ) - l) := by
        calc LaurentPolynomial.C (c j) * LaurentPolynomial.T (j : ℤ)
              * (LaurentPolynomial.C (c l) * LaurentPolynomial.T (-(l : ℤ)))
            = (LaurentPolynomial.C (c j) * LaurentPolynomial.C (c l))
              * (LaurentPolynomial.T (j : ℤ) * LaurentPolynomial.T (-(l : ℤ))) := by ring
          _ = LaurentPolynomial.C (c j * c l) * LaurentPolynomial.T ((j : ℤ) + -(l : ℤ)) := by
              rw [← map_mul, ← LaurentPolynomial.T_add]
          _ = LaurentPolynomial.C (c j * c l) * LaurentPolynomial.T ((j : ℤ) - l) := by
              rw [sub_eq_add_neg]
      rw [hmul, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, if_neg (by omega)]
    · intro hj'; exact absurd hj (by simpa [mem_range] using hj')
  have hL2 : (Polynomial.toLaurent P * φm P).coeff 0 = (OMA.S_mo_491655.a k : F) := by
    rw [hP2, map_sum, map_sum, Finset.sum_mul, OMA.S_mo_491655.a]
    simp only [Int.cast_sum, Int.cast_natCast, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply sum_congr rfl; intro i _
    rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum]
    simp only [Finsupp.finsetSum_apply]
    apply sum_congr rfl; intro j _
    simp only [φm, map_mul, map_pow, map_add, map_one, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
      Polynomial.coe_eval₂RingHom, eval₂_C, eval₂_X]
    have hmul : LaurentPolynomial.C (k.choose i : F)^2 * LaurentPolynomial.C (2 : F)^i
          * (1 + LaurentPolynomial.T 1)^i
          * (LaurentPolynomial.C (k.choose j : F)^2 * LaurentPolynomial.C (2 : F)^j
            * (1 + LaurentPolynomial.T (-1))^j)
        = LaurentPolynomial.C (((k.choose i : F)^2 * 2^i) * ((k.choose j : F)^2 * 2^j))
          * ((1 + LaurentPolynomial.T 1)^i * (1 + LaurentPolynomial.T (-1))^j) := by
      simp only [map_mul, map_pow]; ring
    rw [hmul, coeff_C_mul', mixed_ct_laurent]
    push_cast
    rw [pow_add]; ring
  rw [← hL2, hL1]

end MO491655
end

-- InertProof
section
open Polynomial Finset
open scoped NumberTheorySymbols

namespace MO491655

lemma neg5_pow_inert (p m : ℕ) [Fact p.Prime] (hm : 2*m+1 = p)
    (h : p%20=11 ∨ p%20=13 ∨ p%20=17 ∨ p%20=19) : ((-5:ℤ):ZMod p)^m = -1 := by
  have hp : Odd p := ⟨m, by omega⟩
  have hp2 : p / 2 = m := by omega
  have key : legendreSym p (-5) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    have e : (-5:ℤ) = (-1)*((5:ℕ):ℤ) := by norm_num
    rw [e, jacobiSym.mul_left, jacobiSym.at_neg_one hp,
      jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hp, jacobiSym.mod_left (p:ℤ) 5]
    rcases h with h|h|h|h
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 1 := by omega
      rw [this]; norm_num
    · rw [ZMod.χ₄_nat_one_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 3 := by omega
      rw [this]; norm_num
    · rw [ZMod.χ₄_nat_one_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 2 := by omega
      rw [this]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 4 := by omega
      rw [this]; norm_num
  have := legendreSym.eq_pow p (-5)
  rw [key, hp2] at this
  simpa using this.symm

lemma inert_Hv_DF_zero_K {K : Type*} [Field K] {s : K} {p m : ℕ} [Fact p.Prime] [CharP K p]
    (hm : 2*m+1 = p) (hs : s^2 = 5) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0)
    (hm1 : (-5:K)^m = -1) : Hv K m = 0 ∧ DF K m = 0 := by
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h2 h2
  have h8 : (8:K) ≠ 0 := by rw [show (8:K) = 2*4 by norm_num]; exact mul_ne_zero h2 h4
  have h16ne : (16:K) ≠ 0 := by rw [show (16:K) = 4*4 by norm_num]; exact mul_ne_zero h4 h4
  have h16 : (16:K) * 16⁻¹ = 1 := mul_inv_cancel₀ h16ne
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs; exact h5 hs.symm
  have h12s : (12:K) * s ≠ 0 := mul_ne_zero (by
    rw [show (12:K) = 4*3 by norm_num]; exact mul_ne_zero h4 h3) hs0
  have hsub := (cm_subst_KB (K := K) (s := s) hm hs h5).1
  rw [Ft_pow_coeff s m m (by omega), show 3*m - m = 2*m by omega, hm1] at hsub
  have hKh0 : (fhat s ^ m).coeff (2*m) = 0 := by
    have : (2:K) * (fhat s ^ m).coeff (2*m) = 0 := by linear_combination hsub
    exact (mul_eq_zero.1 this).resolve_left h2
  have hK : (fhat s ^ m).coeff (2*m) = (12*s)^m * Cm m (1:K) (16⁻¹ * (2 - s)) := by
    rw [← Cm_rescale hs h16 s, ← Khat_eq hm hs s, fv_self hs]
  rw [hK] at hKh0
  have hq0 : Cm m (1:K) (16⁻¹ * (2 - s)) = 0 :=
    (mul_eq_zero.1 hKh0).resolve_left (pow_ne_zero m h12s)
  set x0 : K := (2 - s) / 4
  have hA0 : (Apol K m).eval x0 = 0 := by
    rw [← hq0, Cm_eq_Apol m h4, coe_aeval_eq_eval]; congr 1
    simp only [x0]; field_simp [h4, h16ne]; ring
  have hz : 4 * x0 - 4 * x0^2 = (-4:K)⁻¹ := by
    simp only [x0]; field_simp; linear_combination (-1:K) * hs
  have hL := legendre_sq (K := K) hm h2
  have e0 := congrArg (eval x0) hL
  simp only [eval_pow, eval_comp, eval_sub, eval_mul, eval_X, eval_ofNat] at e0
  rw [hz, hA0] at e0
  have hW0 : (Wpol K m).eval (-4:K)⁻¹ = 0 := by simpa using e0.symm
  have e1 := congrArg (fun P => eval x0 (derivative P)) hL
  simp only [derivative_pow, derivative_comp, derivative_sub, derivative_mul, derivative_X,
    derivative_ofNat, eval_mul, eval_pow, eval_comp, eval_sub, eval_X, eval_ofNat, eval_C,
    zero_mul, zero_add, mul_one] at e1
  have hx0 : 4 - 4 * (((2:ℕ):K) * x0 ^ (2-1)) = 2 * s := by
    have hi : (4:K) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
    simp only [x0, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one, div_eq_mul_inv]
    linear_combination (2*s - 4) * hi
  rw [hz, hx0, hA0] at e1
  simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one, mul_zero, zero_mul] at e1
  have hWd0 : (derivative (Wpol K m)).eval (-4:K)⁻¹ = 0 :=
    (mul_eq_zero.1 e1.symm).resolve_left (mul_ne_zero h2 hs0)
  have hHv0 : Hv K m = 0 := by
    rw [H_eq_W hm, ← W_eval, hW0]; ring
  have hDF0 : DF K m = 0 := by
    have hfib := fibre_eq_W (K := K) hm
    rw [W_weighted, hW0, hWd0, hHv0] at hfib
    simp only [mul_zero, add_zero] at hfib
    have h40 : (8:K) * 5 * DF K m = 0 := by linear_combination hfib
    exact (mul_eq_zero.1 h40).resolve_left (mul_ne_zero h8 h5)
  exact ⟨hHv0, hDF0⟩

lemma inert_Hv_DF_zero (p m : ℕ) [hp : Fact p.Prime] (hm : 2*m+1 = p)
    (hc : p%20=11 ∨ p%20=13 ∨ p%20=17 ∨ p%20=19) :
    Hv (ZMod p) m = 0 ∧ DF (ZMod p) m = 0 := by
  have hp11 : 11 ≤ p := by rcases hc with h | h | h | h <;> omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 2) (by omega) (by norm_num); simpa using this
  have h3 : (3 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 3) (by omega) (by norm_num); simpa using this
  have h5 : (5 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 5) (by omega) (by norm_num); simpa using this
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  have hf : Function.Injective f := f.injective
  have : CharP K p := charP_of_injective_algebraMap hf p
  have hK : ∀ n : ℕ, (n : ZMod p) ≠ 0 → (n : K) ≠ 0 := fun n hn => by
    rw [← map_natCast f]; exact (map_ne_zero_iff f hf).2 hn
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) (by norm_num : 0 < 2)
  have hm1 : (-5:K)^m = -1 := by
    have := congrArg f (neg5_pow_inert p m hm hc)
    simpa [f, map_pow, map_neg, map_ofNat] using this
  obtain ⟨hH, hDF⟩ := inert_Hv_DF_zero_K (K := K) (s := s) hm hs
    (by simpa using hK 2 (by simpa using h2))
    (by simpa using hK 3 (by simpa using h3))
    (by simpa using hK 5 (by simpa using h5)) hm1
  have hH' : f (Hv (ZMod p) m) = 0 := by
    rw [Hv, Rf_map, ← hH, Hv]; simp [f, map_ofNat]
  have hDF' : f (DF (ZMod p) m) = 0 := by
    let fD : D1 (ZMod p) →+* D1 K :=
      { toFun := fun x => TrivSqZeroExt.inl (f x.fst) + TrivSqZeroExt.inr (f x.snd)
        map_one' := by ext <;> simp
        map_mul' := fun x y => by
          ext
          · simp; ring
          · simp [TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop]; ring
        map_zero' := by ext <;> simp
        map_add' := fun x y => by ext <;> simp <;> ring }
    have hmap := Rf_map fD m (TrivSqZeroExt.inl (-2) + TrivSqZeroExt.inr 1)
      (TrivSqZeroExt.inl 4 + TrivSqZeroExt.inr 4) 0
    have hsnd := congrArg TrivSqZeroExt.snd hmap
    have he1 : fD (TrivSqZeroExt.inl (-2) + TrivSqZeroExt.inr 1)
        = TrivSqZeroExt.inl (-2 : K) + TrivSqZeroExt.inr 1 := by ext <;> simp [fD, map_ofNat]
    have he2 : fD (TrivSqZeroExt.inl 4 + TrivSqZeroExt.inr 4)
        = TrivSqZeroExt.inl (4 : K) + TrivSqZeroExt.inr 4 := by ext <;> simp [fD, map_ofNat]
    rw [he1, he2, map_zero] at hsnd
    simp only [fD, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at hsnd
    exact hsnd.trans hDF
  exact ⟨(map_eq_zero_iff f hf).1 hH', (map_eq_zero_iff f hf).1 hDF'⟩

lemma Vsec_ne_zero (p m : ℕ) [hp : Fact p.Prime] (hm : 2*m+1 = p) (hp11 : 11 ≤ p) :
    Vsec (ZMod p) m ≠ 0 := by
  set q := m / 3
  have hm5 : 5 ≤ m := by omega
  have hT0_ne : (Ts m q 0 : ZMod p) ≠ 0 := by
    intro h0
    have hfac := congrArg (fun t : ℕ => (t : ZMod p)) (Ts_fact m q 0 (by omega))
    push_cast at hfac
    rw [h0, zero_mul] at hfac
    have hmfac : (m.factorial : ZMod p) = 0 := sq_eq_zero_iff.mp hfac.symm
    rw [ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial hp.out] at hmfac
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 2) (by omega) (by norm_num); simpa using this
  have h5 : (5 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 5) (by omega) (by norm_num); simpa using this
  have hneg4 : (-4 : ZMod p) ≠ 0 := by
    rw [show (-4 : ZMod p) = -(2 * 2) by norm_num]
    exact neg_ne_zero.2 (mul_ne_zero h2 h2)
  have hcoeff_ne : (Vsec (ZMod p) m).coeff q ≠ 0 := by
    rw [Vsec_coeff, cS]
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2m
    · rw [Finset.sum_eq_single 0]
      · simp only [TK, Nat.sub_zero]
        exact mul_ne_zero hT0_ne (pow_ne_zero m hneg4)
      · intro r _ hr0
        simp only [TK]
        rw [Ts_zero (by omega), Nat.cast_zero, zero_mul]
      · intro h; simp at h
    · rw [Finset.sum_eq_single 0]
      · simp only [TK, Nat.sub_zero]
        exact mul_ne_zero hT0_ne (pow_ne_zero m hneg4)
      · intro r _ hr0
        simp only [TK]
        rw [Ts_zero (by omega), Nat.cast_zero, zero_mul]
      · intro h; simp at h
    · have hsum : ∑ r ∈ range (m + 1), TK (ZMod p) m q r
          = TK (ZMod p) m q 0 + TK (ZMod p) m q 1 := by
        rw [show m + 1 = 2 + (m - 1) by omega, Finset.sum_range_add]
        have htail : ∑ x ∈ range (m - 1), TK (ZMod p) m q (2 + x) = 0 := by
          apply Finset.sum_eq_zero; intro x _
          simp only [TK]
          rw [Ts_zero (by omega), Nat.cast_zero, zero_mul]
        rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
      rw [hsum]
      intro hzero
      have hrat := congrArg (fun t : ℕ => (t : ZMod p)) (Ts_ratio3 m q 0)
      have hdesc : (m - 3 * q - 2 * 0).descFactorial 2 = 2 := by
        rw [show m - 3 * q - 2 * 0 = 2 by omega]; decide
      rw [hdesc] at hrat
      push_cast at hrat
      have hpow : (-4 : ZMod p)^m = (-4)^(m - 1) * (-4) := by
        rw [← pow_succ, show m - 1 + 1 = m by omega]
      have hcast : 2 * (m : ZMod p) + 1 = 0 := by
        have := congrArg (fun t : ℕ => (t : ZMod p)) hm
        push_cast at this; rw [ZMod.natCast_self] at this; exact this
      have hm_eq : (m : ZMod p) = 3 * (q : ZMod p) + 2 := by
        have := congrArg (fun t : ℕ => (t : ZMod p)) (show m = 3 * q + 2 by omega)
        push_cast at this; exact this
      have h6q5 : 6 * (q : ZMod p) + 5 = 0 := by linear_combination hcast - 2 * hm_eq
      have hprod : (-10 : ZMod p) * (-4 : ZMod p)^(m - 1) * (Ts m q 0 : ZMod p) = 0 := by
        simp only [TK, Nat.sub_zero] at hzero
        rw [hpow] at hzero
        linear_combination 9 * ((q : ZMod p) + 1)^2 * hzero
          - 9 * (-4 : ZMod p)^(m - 1) * hrat
          - 18 * (-4 : ZMod p)^(m - 1) * (Ts m q 0 : ZMod p) * hm_eq
          + (-4 : ZMod p)^(m - 1) * (Ts m q 0 : ZMod p) * (6 * (q : ZMod p) - 2) * h6q5
      have h10 : (-10 : ZMod p) ≠ 0 := by
        rw [show (-10 : ZMod p) = -(2 * 5) by norm_num]
        exact neg_ne_zero.2 (mul_ne_zero h2 h5)
      exact mul_ne_zero (mul_ne_zero h10 (pow_ne_zero _ hneg4)) hT0_ne hprod
  intro hV0
  rw [hV0, coeff_zero] at hcoeff_ne
  exact hcoeff_ne rfl

lemma M2op_no_double_root_half (p m : ℕ) [hp : Fact p.Prime] (hm : 2*m+1 = p) (hp11 : 11 ≤ p)
    (V : (ZMod p)[X]) (hVne : V ≠ 0) (hdeg : V.natDegree ≤ m / 3) (hode : M2op V = 0)
    (hV0 : V.eval (-2⁻¹ : ZMod p) = 0) :
    (derivative V).eval (-2⁻¹ : ZMod p) ≠ 0 := by
  intro hV1
  set x0 : ZMod p := -2⁻¹
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 2) (by omega) (by norm_num); simpa using this
  have h5 : (5 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 5) (by omega) (by norm_num); simpa using this
  have hx0 : 2 * x0 + 1 = 0 := by simp only [x0]; field_simp; ring
  have hCx0 : 2 * (C x0 : (ZMod p)[X]) + 1 = 0 := by
    rw [show (2 * C x0 + 1 : (ZMod p)[X]) = C (2 * x0 + 1) by simp [map_ofNat], hx0, map_zero]
  set Q : (ZMod p)[X] := V.comp (X + C x0) with hQdef
  have hQne : Q ≠ 0 := by
    intro h0
    apply hVne
    have hcomp : Q.comp (X - C x0) = V := by
      rw [hQdef, comp_assoc]
      have : (X + C x0 : (ZMod p)[X]).comp (X - C x0) = X := by simp
      rw [this, comp_X]
    rw [h0, zero_comp] at hcomp
    exact hcomp.symm
  have hQdeg : Q.natDegree ≤ m / 3 := by
    have h1 : (X + C x0 : (ZMod p)[X]).natDegree ≤ 1 := by compute_degree!
    exact natDegree_comp_le.trans (by nlinarith)
  have hder : ∀ P : (ZMod p)[X], derivative (P.comp (X + C x0)) = (derivative P).comp (X + C x0) := by
    intro P; rw [derivative_comp]; simp
  have hQ0 : Q.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, hQdef, eval_comp]; simp [hV0]
  have hQ1 : Q.coeff 1 = 0 := by
    have h1 : (derivative Q).coeff 0 = Q.coeff 1 := by simp [coeff_derivative]
    rw [← h1, coeff_zero_eq_eval_zero, hQdef, hder, eval_comp]; simp [hV1]
  set r := Q.natTrailingDegree
  have hr_ne : Q.coeff r ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQne
  have hr_lt : ∀ j < r, Q.coeff j = 0 := fun j hj =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have : r = 0 ∨ r = 1 := by omega
    rcases this with hr0 | hr1
    · rw [hr0] at hr_ne; exact hr_ne hQ0
    · rw [hr1] at hr_ne; exact hr_ne hQ1
  have hr_le : r ≤ m / 3 := Q.natTrailingDegree_le_natDegree.trans hQdeg
  obtain ⟨k, hk⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have hcomp := congrArg (fun P : (ZMod p)[X] => P.comp (X + C x0)) hode
  simp only [M2op, zero_comp, add_comp, mul_comp, ofNat_comp, X_comp] at hcomp
  simp only [← hder, ← hQdef] at hcomp
  rw [hder Dsec] at hcomp
  have hD1 : 4 * (Dsec : (ZMod p)[X]).comp (X + C x0) = 50 * X - 208 * X^2 + 216 * X^3 := by
    simp only [Dsec, add_comp, mul_comp, pow_comp, ofNat_comp, X_comp]
    linear_combination (324 * X^2 + (324 * C x0 - 46) * X + (108 * C x0^2 + 4 * C x0)) * hCx0
  have hD2 : 6 * (derivative (Dsec : (ZMod p)[X])).comp (X + C x0) = 75 - 624 * X + 972 * X^2 := by
    rw [Dsec_deriv]
    simp only [add_comp, mul_comp, pow_comp, ofNat_comp, one_comp, X_comp]
    linear_combination (972 * X + (486 * C x0 - 69)) * hCx0
  have hD3 : (119 + 678 * (X + C x0) : (ZMod p)[X]) = -220 + 678 * X := by
    linear_combination 339 * hCx0
  simp only [Nat.cast_ofNat] at hcomp
  rw [hD1, hD2, hD3] at hcomp
  have hc := congrArg (fun P : (ZMod p)[X] => P.coeff k) hcomp
  have hq_lt : ∀ j < k + 2, Q.coeff j = 0 := fun j hj => hr_lt j (by omega)
  have hd1 : ∀ j < k + 1, (derivative Q).coeff j = 0 := by
    intro j hj; rw [coeff_derivative, hq_lt (j + 1) (by omega), zero_mul]
  have hd2 : ∀ j < k, (derivative (derivative Q)).coeff j = 0 := by
    intro j hj; rw [coeff_derivative, hd1 (j + 1) (by omega), zero_mul]
  have hd3 : ∀ j, j + 1 < k → (derivative (derivative (derivative Q))).coeff j = 0 := by
    intro j hj; rw [coeff_derivative, hd2 (j + 1) (by omega), zero_mul]
  have hc_Q : Q.coeff k = 0 := hq_lt k (by omega)
  have hc_Q1 : (derivative Q).coeff k = 0 := hd1 k (by omega)
  have hc_XQ1 : (X * derivative Q).coeff k = 0 := by
    rcases k with _ | k'
    · simp
    · rw [coeff_X_mul]; exact hd1 k' (by omega)
  have hc_XQ2 : (X * derivative (derivative Q)).coeff k = 0 := by
    rcases k with _ | k'
    · simp
    · rw [coeff_X_mul]; exact hd2 k' (by omega)
  have hc_X2Q2 : (X^2 * derivative (derivative Q)).coeff k = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · exact hd2 (k - 2) (by omega)
    · rfl
  have hc_X2Q3 : (X^2 * derivative (derivative (derivative Q))).coeff k = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · exact hd3 (k - 2) (by omega)
    · rfl
  have hc_X3Q3 : (X^3 * derivative (derivative (derivative Q))).coeff k = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · exact hd3 (k - 3) (by omega)
    · rfl
  have hc_Q2 : (derivative (derivative Q)).coeff k
      = ((k : ZMod p) + 1) * ((k : ZMod p) + 2) * Q.coeff (k + 2) := by
    rw [coeff_derivative, coeff_derivative]; push_cast; ring
  have hc_XQ3 : (X * derivative (derivative (derivative Q))).coeff k
      = (k : ZMod p) * ((k : ZMod p) + 1) * ((k : ZMod p) + 2) * Q.coeff (k + 2) := by
    rcases k with _ | k'
    · simp
    · rw [coeff_X_mul, coeff_derivative, coeff_derivative, coeff_derivative]; push_cast; ring
  have hexpand :
      (50 * X - 208 * X^2 + 216 * X^3) * derivative (derivative (derivative Q))
        + (75 - 624 * X + 972 * X^2) * derivative (derivative Q)
        + (-220 + 678 * X) * derivative Q + 15 * Q
      = C 50 * (X * derivative (derivative (derivative Q)))
        - C 208 * (X^2 * derivative (derivative (derivative Q)))
        + C 216 * (X^3 * derivative (derivative (derivative Q)))
        + C 75 * derivative (derivative Q)
        - C 624 * (X * derivative (derivative Q))
        + C 972 * (X^2 * derivative (derivative Q))
        - C 220 * derivative Q
        + C 678 * (X * derivative Q)
        + C 15 * Q := by
    simp only [map_ofNat]; ring
  rw [hexpand] at hc
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero,
    hc_XQ3, hc_X2Q3, hc_X3Q3, hc_Q2, hc_XQ2, hc_X2Q2, hc_Q1, hc_XQ1, hc_Q] at hc
  have hind : (25 : ZMod p) * ((k : ZMod p) + 1) * ((k : ZMod p) + 2) * (2 * (k : ZMod p) + 3)
      * Q.coeff (k + 2) = 0 := by
    linear_combination hc
  have h25 : (25 : ZMod p) ≠ 0 := by
    rw [show (25 : ZMod p) = 5 * 5 by norm_num]; exact mul_ne_zero h5 h5
  have hk1 : ((k : ZMod p) + 1) ≠ 0 := by
    have := cast_ne (p := p) (k := k + 1) (by omega) (by omega); push_cast at this; exact this
  have hk2 : ((k : ZMod p) + 2) ≠ 0 := by
    have := cast_ne (p := p) (k := k + 2) (by omega) (by omega); push_cast at this; exact this
  have h2k3 : (2 * (k : ZMod p) + 3) ≠ 0 := by
    have := cast_ne (p := p) (k := 2 * k + 3) (by omega) (by omega); push_cast at this; exact this
  rw [← hk] at hind
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h25 hk1) hk2) h2k3) hr_ne hind

lemma inert_DS_ne_zero (p m : ℕ) [hp : Fact p.Prime] (hm : 2*m+1 = p) (hp11 : 11 ≤ p)
    (hH : Hv (ZMod p) m = 0) : DS (ZMod p) m ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 2) (by omega) (by norm_num); simpa using this
  have hux : (-2 : ZMod p) * (-2⁻¹ : ZMod p) = 1 := by field_simp
  have hU := Usec_eval (K := ZMod p) (m := m) (-2) (-2⁻¹) hux
  have hD := Usec_deriv (K := ZMod p) (m := m) (-2) (-2⁻¹) hux
  rw [← Hv_Usec, hH] at hU hD
  rw [← DS_Usec] at hD
  have hV0 : (Vsec (ZMod p) m).eval (-2⁻¹) = 0 := by
    have hpow : (-2 : ZMod p)^m ≠ 0 := pow_ne_zero m (neg_ne_zero.2 h2)
    exact (mul_eq_zero.1 hU.symm).resolve_left hpow
  have hV1 : (derivative (Vsec (ZMod p) m)).eval (-2⁻¹) ≠ 0 :=
    M2op_no_double_root_half p m hm hp11 (Vsec (ZMod p) m)
      (Vsec_ne_zero p m hm hp11) Vsec_natDegree (sec_ode hm h2) hV0
  intro hDS
  rw [hDS, mul_zero, mul_zero, zero_sub] at hD
  have hpow : (-2 : ZMod p)^m ≠ 0 := pow_ne_zero m (neg_ne_zero.2 h2)
  have hx0 : (-2⁻¹ : ZMod p) ≠ 0 := neg_ne_zero.2 (inv_ne_zero h2)
  exact mul_ne_zero (mul_ne_zero hpow hx0) hV1 (by linear_combination hD)

theorem H1_inert : OMA.R_mo_491655_R1_H1_R1.H1 := by
  intro p hp hc
  have : Fact p.Prime := ⟨hp⟩
  have hp11 : 11 ≤ p := by rcases hc with h | h | h | h <;> omega
  have hodd : p % 2 = 1 := by rcases hc with h | h | h | h <;> omega
  set m := p / 2
  have hm : 2 * m + 1 = p := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 2) (by omega) (by norm_num); simpa using this
  have h5 : (5 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 5) (by omega) (by norm_num); simpa using this
  obtain ⟨hH0, hDF0⟩ := inert_Hv_DF_zero p m hm hc
  have hDSne : DS (ZMod p) m ≠ 0 := inert_DS_ne_zero p m hm hp11 hH0
  obtain ⟨hsum0, hsum1⟩ := sums_of_dirs (F := ZMod p) m hm h2
  rw [hH0, mul_zero] at hsum0
  rw [hDF0, mul_zero, sub_zero] at hsum1
  have hcast : 2 * (m : ZMod p) + 1 = 0 := by
    have := congrArg (fun t : ℕ => (t : ZMod p)) hm
    push_cast at this; rw [ZMod.natCast_self] at this; exact this
  have hrange : range p = range (2 * m + 1) := by rw [hm]
  have ha0 : (∑ n ∈ range p, (OMA.S_mo_491655.a n : ZMod p)) = 0 := by
    rw [hrange]
    have : (∑ n ∈ range (2*m+1), (OMA.S_mo_491655.a n : ZMod p))
        = ∑ n ∈ range (2*m+1), Nk (ZMod p) n := by
      apply sum_congr rfl; intro n _; exact a_eq_Nk (ZMod p) n
    exact this.trans hsum0
  have ha1 : (∑ n ∈ range p, ((n : ℤ) * OMA.S_mo_491655.a n : ZMod p)) ≠ 0 := by
    rw [hrange]
    have hrewrite : (∑ n ∈ range (2*m+1), ((n : ℤ) * OMA.S_mo_491655.a n : ZMod p))
        = - (∑ n ∈ range (2*m+1), Nk (ZMod p) n * ((2*m - n : ℕ) : ZMod p))
          - (∑ n ∈ range (2*m+1), Nk (ZMod p) n) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      apply sum_congr rfl; intro n hn; simp only [mem_range] at hn
      rw [Nat.cast_sub (by omega), a_eq_Nk (ZMod p) n]; push_cast
      linear_combination (Nk (ZMod p) n) * hcast
    have hval : (∑ n ∈ range (2*m+1), ((n : ℤ) * OMA.S_mo_491655.a n : ZMod p))
        = (16 : ZMod p)^m * (5 / 2) * DS (ZMod p) m := by
      rw [hrewrite, hsum1, hsum0]; ring
    have h16 : (16 : ZMod p)^m ≠ 0 := pow_ne_zero m (by
      rw [show (16 : ZMod p) = 2^4 by norm_num]; exact pow_ne_zero 4 h2)
    have h52 : (5 / 2 : ZMod p) ≠ 0 := div_ne_zero h5 h2
    rw [hval]
    exact mul_ne_zero (mul_ne_zero h16 h52) hDSne
  refine ⟨?_, ?_⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa [Int.cast_sum] using ha0)
  · intro hdvd
    exact ha1 (by simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd)

end MO491655
end

theorem OMA.solution : OMA.R_mo_491655_R1_H1_R1.H1 := MO491655.H1_inert
