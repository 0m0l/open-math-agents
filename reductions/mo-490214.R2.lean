import OMAStatements.S_mo_490214
import Mathlib

/-!
# Faulhaber gcds in the squared centered coordinate

Write D = X(X+1) and W = X+1/2. The odd-index and even-index Faulhaber
polynomials respectively have the forms D² P(W²) and D W Q(W²).
The three remaining steps concern common complex zeros of P and Q.
The original parity factors and exceptional pair are also treated in the
project's first reduction. This reduction removes the reflection symmetry
and proves two further infinite families: gcd(F₄,Fₖ) is associated to F₁
when k ≡ 3 mod 4, and gcd(F₅,Fₖ) is associated to F₃ in the same class.
For these families the only possible extra squared coordinate is 7/12 or 3/4.
A bound from the Fourier series of the Bernoulli polynomial rules out both.
-/

namespace OMA.R_mo_490214_R2

open Polynomial OMA.S_mo_490214


private theorem at_zero (k : ℕ) : (faulhaber k).eval 0 = 0 := by
  simp [faulhaber]

private theorem at_neg_one {k : ℕ} (hk : 1 < k) : (faulhaber k).eval (-1) = 0 := by
  simp [faulhaber, bernoulli_eq_bernoulli'_of_ne_one (by omega : k+1 ≠ 1)]

private theorem diff_formula (k : ℕ) :
    derivative (faulhaber k) = (Polynomial.bernoulli k).comp (X + 1) := by
  simp only [faulhaber, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
    sub_zero, derivative_comp, derivative_add, derivative_X, derivative_one, add_zero, one_mul,
    derivative_bernoulli_add_one, mul_comp, add_comp, natCast_comp, one_comp]
  have hh : (↑k + 1 : ℚ[X]) = C ((k+1 : ℕ) : ℚ) := by simp
  rw [hh, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]

private theorem at_half {k : ℕ} (hk : 1 < k) (he : k % 2 = 0) :
    (faulhaber k).eval (-(1/2)) = 0 := by
  have hodd : Odd (k+1) := Nat.odd_iff.mpr (by omega)
  have h := bernoulli_eval_one_sub (k+1) (1/2)
  norm_num at h
  rw [hodd.neg_one_pow] at h
  have hb : (Polynomial.bernoulli (k+1)).eval (1/2) = 0 := by linarith
  norm_num [faulhaber, hb, bernoulli'_eq_zero_of_odd hodd (by omega)]

private theorem twice {p : ℚ[X]} {a : ℚ} (h : p.eval a = 0)
    (hd : p.derivative.eval a = 0) : (X - C a)^2 ∣ p := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr h
  have hq' : q.eval a = 0 := by simpa [hq,derivative_mul,derivative_sub] using hd
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hq'
  exact ⟨r, by rw [hq,hr]; ring⟩

private theorem forced_one {k : ℕ} (hk : 1 < k) :
    X * (X+1) ∣ faulhaber k := by
  have hp (a b : ℚ) (h : a ≠ b) := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
  have h0 := dvd_iff_isRoot.mpr (at_zero k)
  have h1 := dvd_iff_isRoot.mpr (at_neg_one hk)
  simpa using (hp 0 (-1) (by norm_num)).mul_dvd h0 h1

private theorem forced_odd {k : ℕ} (hk : 1 < k) (ho : k % 2 = 1) :
    X^2 * (X+1)^2 ∣ faulhaber k := by
  have odd := Nat.odd_iff.mpr ho
  have h0 := twice (at_zero k) (by simp [diff_formula, bernoulli'_eq_zero_of_odd odd hk])
  have h1 := twice (at_neg_one hk) (by simp [diff_formula, bernoulli_eq_zero_of_odd odd hk])
  have hp := isCoprime_X_sub_C_of_isUnit_sub (R := ℚ) (a := 0) (b := -1) (by norm_num)
  simpa using hp.pow.mul_dvd h0 h1

private theorem forced_even {k : ℕ} (hk : 1 < k) (he : k % 2 = 0) :
    X * (X+1) * (X + C (1/2)) ∣ faulhaber k := by
  have hp (a b : ℚ) (h : a ≠ b) := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
  have h0 := dvd_iff_isRoot.mpr (at_zero k)
  have h1 := dvd_iff_isRoot.mpr (at_neg_one hk)
  have h2 := dvd_iff_isRoot.mpr (at_half hk he)
  have h01 := (hp 0 (-1) (by norm_num)).mul_dvd h0 h1
  have h12 := ((hp 0 (-(1/2)) (by norm_num)).mul_left (hp (-1) (-(1/2)) (by norm_num))).mul_dvd h01 h2
  simpa [sub_neg_eq_add] using h12

private theorem diff_step (k : ℕ) (x : ℚ) :
    (faulhaber k).eval (x+1) = (faulhaber k).eval x + (x+1)^k := by
  simp only [faulhaber,eval_mul,eval_C,eval_sub,eval_comp,eval_add,eval_X,eval_one]
  rw [show x+1+1 = 1+(x+1) by ring, bernoulli_eval_one_add]
  simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one]
  field_simp
  ring

private theorem identify (k : ℕ) (p : ℚ[X]) (h0 : p.eval 0 = 0)
    (hs : ∀ x : ℚ, p.eval (x+1) = p.eval x + (x+1)^k) : faulhaber k = p := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨n,rfl⟩
  change (faulhaber k).eval (n : ℚ) = p.eval (n : ℚ)
  induction n with
  | zero => simpa [at_zero] using h0.symm
  | succ n ih => rw [Nat.cast_succ, diff_step, hs, ih]

private noncomputable abbrev D : ℚ[X] := X*(X+1)
private noncomputable abbrev W : ℚ[X] := X+C (1/2)
private theorem D_ne : D ≠ 0 := mul_ne_zero X_ne_zero (by
  intro h; have := congrArg (eval (0 : ℚ)) h; simp at this)
private theorem W_ne : W ≠ 0 := by
  intro h; have := congrArg (eval (0 : ℚ)) h; norm_num [W] at this

private theorem low_one : faulhaber 1 = C (1/2)*D := by
  apply identify <;> simp [D]
  intro x; ring
private theorem low_two : faulhaber 2 = C (1/3)*(D*W) := by
  apply identify <;> simp [D,W]
  intro x; ring
private theorem low_three : faulhaber 3 = C (1/4)*D^2 := by
  apply identify <;> simp [D]
  intro x; ring

private theorem reflect_f (k : ℕ) (hk : 1 < k) :
    (faulhaber k).comp (-1-X) = (-1)^(k+1) * faulhaber k := by
  apply Polynomial.funext; intro x
  have hb := bernoulli_eval_one_sub (k+1) (x+1)
  rw [show 1-(x+1) = -x by ring] at hb
  have hconst : (-1:ℚ)^(k+1) * bernoulli' (k+1) = bernoulli' (k+1) := by
    rcases Nat.even_or_odd (k+1) with he | ho
    · simp [he.neg_one_pow]
    · simp [bernoulli'_eq_zero_of_odd ho (by omega)]
  simp [faulhaber,eval_comp] at *
  rw [show -1-x+1 = -x by ring]
  linear_combination (↑k+1 : ℚ)⁻¹ * (hb + hconst)

private theorem split_square (p : ℚ[X]) :
    ∃ a b : ℚ[X], p = a.comp (X^2) + X*b.comp (X^2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,b,ha⟩ := hp
    obtain ⟨c,d,hc⟩ := hq
    exact ⟨a+c,b+d,by rw [ha,hc,add_comp,add_comp]; ring⟩
  | monomial n r =>
    rcases Nat.even_or_odd n with ⟨j,hj⟩ | ⟨j,hj⟩
    · exact ⟨C r*X^j,0,by rw [← C_mul_X_pow_eq_monomial]; simp only [mul_comp,C_comp,X_comp,pow_comp,zero_comp,mul_zero,add_zero]; rw [hj]; ring⟩
    · exact ⟨0,C r*X^j,by rw [← C_mul_X_pow_eq_monomial]; simp only [mul_comp,C_comp,X_comp,pow_comp,zero_comp,zero_add]; rw [hj]; ring⟩

private theorem half_representation (p : ℚ[X]) (hs : p.comp (-1-X) = p) :
    ∃ q : ℚ[X], p = q.comp (W^2) := by
  let r := p.comp (X-C (1/2))
  have hr : r.comp (-X) = r := by
    have h := congrArg (fun f : ℚ[X] => f.comp (X-C (1/2))) hs
    change (p.comp (X-C (1/2))).comp (-X) = p.comp (X-C (1/2))
    rw [comp_assoc, sub_comp, X_comp, C_comp]
    change (p.comp (-1-X)).comp (X-C (1/2)) = _ at h
    rw [comp_assoc, sub_comp, neg_comp, one_comp, X_comp] at h
    have hh : C (1/2 : ℚ)+C (1/2) = (1:ℚ[X]) := by rw [← map_add]; norm_num
    rw [show (-X-C (1/2) : ℚ[X]) = -1-(X-C (1/2)) by linear_combination -hh]
    exact h
  obtain ⟨a,b,hab⟩ := split_square r
  rw [hab] at hr
  simp [comp_assoc] at hr
  have hzero : X * b.comp (X^2) = 0 := by
    have he : (2:ℚ[X]) * (X*b.comp (X^2)) = 0 := by linear_combination -hr
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  rw [hzero,add_zero] at hab
  have h := congrArg (fun f : ℚ[X] => f.comp W) hab
  exact ⟨a,by simpa [r,W,comp_assoc] using h⟩

private theorem odd_shape {k : ℕ} (hk : 1 < k) (ho : k % 2 = 1) :
    ∃ p : ℚ[X], faulhaber k = D^2 * p.comp (W^2) := by
  have hd : D^2 ∣ faulhaber k := by simpa [D,mul_pow] using forced_odd hk ho
  obtain ⟨r,hr⟩ := hd
  have h := reflect_f k hk
  rw [hr,mul_comp,pow_comp,(Nat.even_iff.mpr (by omega : (k+1) % 2 = 0)).neg_one_pow,one_mul] at h
  have hd' : D.comp (-1-X) = D := by simp [D]; ring
  rw [hd'] at h
  obtain ⟨p,hp⟩ := half_representation r (mul_left_cancel₀ (pow_ne_zero _ D_ne) h)
  exact ⟨p,by rw [hr,hp]⟩

private theorem even_shape {k : ℕ} (hk : 1 < k) (he : k % 2 = 0) :
    ∃ p : ℚ[X], faulhaber k = D*W * p.comp (W^2) := by
  obtain ⟨r,hr⟩ := forced_even hk he
  change faulhaber k = D*W*r at hr
  have h := reflect_f k hk
  rw [hr,mul_comp,(Nat.odd_iff.mpr (by omega : (k+1) % 2 = 1)).neg_one_pow,neg_one_mul] at h
  have hw : (D*W).comp (-1-X) = -(D*W) := by
    have hh : C (1/2 : ℚ)+C (1/2) = (1:ℚ[X]) := by rw [← map_add]; norm_num
    have hd' : D.comp (-1-X) = D := by simp [D]; ring
    rw [mul_comp,hd']; simp only [W,add_comp,X_comp,C_comp]
    linear_combination D*hh
  rw [hw,neg_mul,neg_inj] at h
  obtain ⟨p,hp⟩ := half_representation r (mul_left_cancel₀ (mul_ne_zero D_ne W_ne) h)
  exact ⟨p,by rw [hr,hp]⟩

private theorem even_B_ne {k : ℕ} (hk : 1 < k) (he : k % 2 = 0) : _root_.bernoulli k ≠ 0 := by
  obtain ⟨j,hj⟩ := Nat.even_iff.mpr he
  have e : k = 2*j := by omega
  subst k
  intro hz
  have h := hasSum_zeta_nat (by omega : j ≠ 0)
  have hle := h.summable.le_tsum (1 : ℕ) (fun n _ => by positivity)
  rw [h.tsum_eq] at hle
  rw [← e] at hle
  norm_num [hz] at hle

private theorem even_edge {k : ℕ} (hk : 1 < k) (he : k % 2 = 0) {q : ℚ[X]}
    (h : faulhaber k = D*W*q.comp (W^2)) : q.eval (1/4) ≠ 0 := by
  intro hz
  have hh := congrArg (fun p : ℚ[X] => p.derivative.eval 0) h
  simp [diff_formula,D,W,derivative_mul,derivative_add,derivative_comp, eval_comp] at hh
  norm_num at hh
  apply even_B_ne hk he
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega : k ≠ 1)]
  rw [hz,mul_zero] at hh
  exact hh

private theorem odd_center {k : ℕ} (hk : 1 < k) (ho : k % 2 = 1) {p : ℚ[X]}
    (hp : faulhaber k = D^2*p.comp (W^2)) : p.eval 0 ≠ 0 := by
  intro hz
  have he := congrArg (eval (-(1/2) : ℚ)) hp
  have hsum : (Polynomial.bernoulli (k+1)).eval (1/2) = _root_.bernoulli (k+1) := by
    norm_num [faulhaber,D,W,eval_comp,hz] at he
    rw [bernoulli_eq_bernoulli'_of_ne_one (by omega : k+1 ≠ 1)]
    simpa [sub_eq_zero,show (k:ℚ)+1 ≠ 0 by positivity] using he
  have hh := bernoulliFun_eval_half (k+1)
  have e : bernoulliFun (k+1) 2⁻¹ = (_root_.bernoulli (k+1) : ℝ) := by
    rw [bernoulliFun, ← hsum]
    change (Polynomial.map (algebraMap ℚ ℝ) _).eval _ = (algebraMap ℚ ℝ) _
    convert Polynomial.eval_map_apply (f := algebraMap ℚ ℝ) (p := Polynomial.bernoulli (k+1)) (1/2) using 2
    norm_num
  rw [e] at hh
  have hn : (_root_.bernoulli (k+1) : ℝ) ≠ 0 := by
    exact_mod_cast even_B_ne (k := k+1) (by omega) (by omega)
  have hpow : (1:ℝ) < 2^(k+1) := one_lt_pow₀ (by norm_num) (by omega)
  field_simp at hh
  linarith only [hh,hpow]

private theorem with_constant {a : ℚ} (ha : a ≠ 0) (p : ℚ[X]) : Associated p (C a*p) :=
  associated_unit_mul_right _ _ (ha.isUnit.map C)

private theorem common {d a b : ℚ[X]} (hab : IsCoprime a b) :
    Associated (gcd (d*a) (d*b)) d := by
  obtain ⟨u,v,hu⟩ := hab
  apply associated_of_dvd_dvd _ (dvd_gcd (dvd_mul_right ..) (dvd_mul_right ..))
  have hd : gcd (d*a) (d*b) ∣ u*(d*a) + v*(d*b) :=
    dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left ..) _) (dvd_mul_of_dvd_right (gcd_dvd_right ..) _)
  convert hd using 1
  linear_combination -d*hu

private theorem exceptional_pair :
    Associated (gcd (faulhaber 9) (faulhaber 10)) (D*(X^2+X-1)) := by
  let g := D*(X^2+X-1)
  let a : ℚ[X] := C (1/20)*D*(2*X^4+4*X^3-X^2-3*X+3)
  let b : ℚ[X] := C (1/66)*(2*X+1)*(3*X^6+9*X^5+2*X^4-11*X^3+3*X^2+10*X-5)
  have ha : faulhaber 9 = g*a := by
    apply identify <;> simp [g,a,D]
    intro x; ring
  have hb : faulhaber 10 = g*b := by
    apply identify <;> simp [g,b,D]
    intro x; ring
  rw [ha,hb]; apply common
  refine ⟨C (1/713)*(10848*X^6+32544*X^5+16904*X^4-20432*X^3+10972*X^2+26612*X-6920),
    C (1/3565)*(-59664*X^5-149160*X^4-68112*X^3+46992*X^2-68508*X-47058), ?_⟩
  apply Polynomial.funext
  intro x; simp [a,b,D]; ring


/-- The cosine series is maximized at zero. For degree divisible by four
the Fourier prefactor is negative, so the Bernoulli polynomial is minimized there. -/
private theorem B_min {k : ℕ} (hk : k % 4 = 3) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    aeval (0 : ℝ) (Polynomial.bernoulli (k+1)) ≤ aeval t (Polynomial.bernoulli (k+1)) := by
  let j := (k+1)/2
  have hj : j ≠ 0 := by dsimp [j]; omega
  have hj' : 2*j=k+1 := by dsimp [j]; omega
  have ho : Odd (j+1) := Nat.odd_iff.mpr (by dsimp [j]; omega)
  have a := hasSum_one_div_nat_pow_mul_cos hj ht
  have b := hasSum_one_div_nat_pow_mul_cos hj (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
  have hl := a.summable.tsum_le_tsum (g := fun n : ℕ => 1/(n:ℝ)^(2*j)*Real.cos (2*Real.pi*n*0))
    (fun n => by simp only [mul_zero,Real.cos_zero,mul_one]; exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)) b.summable
  rw [a.tsum_eq,b.tsum_eq,ho.neg_one_pow] at hl
  simp only [neg_mul,neg_div,neg_le_neg_iff,one_mul] at hl
  have hpos : (0:ℝ) < (2*Real.pi)^(2*j)/2/((2*j).factorial : ℝ) := by positivity
  rw [← hj']
  simpa only [Polynomial.eval_map_algebraMap] using (le_of_mul_le_mul_left hl hpos)

private theorem positive_unit {k : ℕ} (hk : k % 4 = 3) {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    0 < aeval t (faulhaber k) := by
  have hb := B_min hk (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩)
  have step := congrArg (fun f : ℚ[X] => aeval t f) (bernoulli_comp_one_add_X (k+1))
  simp [aeval_comp] at step
  have hconst : aeval (0:ℝ) (Polynomial.bernoulli (k+1)) =
      algebraMap ℚ ℝ ((Polynomial.bernoulli (k+1)).eval 1) := by
    rw [← map_zero (algebraMap ℚ ℝ),aeval_algebraMap_apply_eq_algebraMap_eval]
    rw [bernoulli_eval_zero,bernoulli_eval_one,bernoulli_eq_bernoulli'_of_ne_one (by omega : k+1≠1)]
  rw [hconst] at hb
  simp only [faulhaber,map_mul,aeval_C,map_sub,aeval_comp,map_add,aeval_X,map_one]
  apply mul_pos
  · norm_num; positivity
  · have hterm : 0 < ((k:ℝ)+1)*t^k := mul_pos (by positivity) (pow_pos ht.1 _)
    rw [add_comm t 1]
    linarith

/-- Pull nonvanishing back along the positive real inverse of the squared coordinate. -/
private theorem reduced_positive {k : ℕ} (hk : k % 4 = 3) {p : ℚ[X]}
    (hp : faulhaber k = D^2*p.comp (W^2)) {y : ℝ} (hy : 1/4 < y) (hy' : y ≤ 1) :
    aeval (y : ℂ) p ≠ 0 := by
  let t := Real.sqrt y - 1/2
  have sq := Real.sq_sqrt (by linarith : 0 ≤ y)
  have hn := Real.sqrt_nonneg y
  have ht : t ∈ Set.Ioc (0:ℝ) 1 := by constructor <;> dsimp [t] <;> nlinarith
  have h := positive_unit hk ht
  rw [hp,map_mul,aeval_comp,map_pow] at h
  have hw : (aeval t W)^2 = y := by simp [W,t]; nlinarith
  rw [map_pow, hw] at h
  intro hz
  have zero : aeval y p = 0 := by
    change aeval ((IsScalarTower.toAlgHom ℚ ℝ ℂ) y) p = 0 at hz
    rw [aeval_algHom_apply] at hz
    exact (map_eq_zero (IsScalarTower.toAlgHom ℚ ℝ ℂ)).mp hz
  rw [zero,mul_zero] at h
  exact lt_irrefl _ h

private theorem shape_four :
    faulhaber 4 = D*W*(C (1/5 : ℚ)*(X-C (7/12))).comp (W^2) := by
  apply identify <;> norm_num [D,W,eval_comp]
  intro x; ring

private theorem shape_five :
    faulhaber 5 = D^2*(C (1/6 : ℚ)*(X-C (3/4))).comp (W^2) := by
  apply identify <;> norm_num [D,W,eval_comp]
  intro x; ring

private theorem odd_choice {k : ℕ} (hk : 1<k) (ho : k % 2 = 1) :
    ∃ p : ℚ[X], faulhaber k = D^2*p.comp (W^2) ∧ (k = 3 → p = C (1/4)) := by
  by_cases h : k = 3
  · subst k; exact ⟨_, by rw [low_three,C_comp,mul_comm],fun _ => rfl⟩
  · obtain ⟨p,hp⟩ := odd_shape hk ho
    exact ⟨p,hp,fun he => (h he).elim⟩

private theorem even_choice {k : ℕ} (hk : 1<k) (he : k % 2 = 0) :
    ∃ p : ℚ[X], faulhaber k = D*W*p.comp (W^2) ∧ (k = 2 → p = C (1/3)) := by
  by_cases h : k = 2
  · subst k; exact ⟨_, by rw [low_two,C_comp,mul_comm],fun _ => rfl⟩
  · obtain ⟨p,hp⟩ := even_shape hk he
    exact ⟨p,hp,fun hn => (h hn).elim⟩

private theorem coprime_comp {p q : ℚ[X]} (h : ∀ z : ℂ, aeval z p ≠ 0 ∨ aeval z q ≠ 0) :
    IsCoprime (p.comp (W^2)) (q.comp (W^2)) := by
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mpr
  intro z; simp only [aeval_comp]; exact h _

private theorem rational_eval {r : ℚ} {p : ℚ[X]} (h : p.eval r ≠ 0) :
    aeval ((r : ℂ)) p ≠ 0 := by
  change aeval ((algebraMap ℚ ℂ) r) p ≠ 0
  rw [aeval_algebraMap_apply_eq_algebraMap_eval]
  exact (map_ne_zero (algebraMap ℚ ℂ)).mpr h

private theorem mixed_of_separated {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (ho : m % 2 = 1) (he : n % 2 = 0) {p q : ℚ[X]}
    (hp : faulhaber m = D^2*p.comp (W^2)) (hq : faulhaber n = D*W*q.comp (W^2))
    (h : ∀ y : ℂ, aeval y p ≠ 0 ∨ aeval y q ≠ 0) :
    Associated (gcd (faulhaber m) (faulhaber n)) (faulhaber 1) := by
  have edge : aeval (1/4 : ℂ) q ≠ 0 := by
    simpa using rational_eval (even_edge hn he hq)
  have center : aeval (0 : ℂ) p ≠ 0 := by
    simpa using rational_eval (odd_center hm ho hp)
  have hc : IsCoprime (D*p.comp (W^2)) (W*q.comp (W^2)) := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mpr
    intro z
    let w : ℂ := aeval z W
    have hd : aeval z D = w^2-1/4 := by
      simp [D,w]; ring
    simp only [map_mul,aeval_comp,map_pow,hd]
    change (w^2-1/4)*aeval (w^2) p ≠ 0 ∨ w*aeval (w^2) q ≠ 0
    by_cases hw : w = 0
    · left; simpa [hw] using (mul_ne_zero (by norm_num : (-(1/4) : ℂ) ≠ 0) center)
    by_cases hw' : w^2 = 1/4
    · right; rw [hw']; exact mul_ne_zero hw edge
    exact (h (w^2)).imp (mul_ne_zero (sub_ne_zero.mpr hw')) (mul_ne_zero hw)
  rw [hp,hq,low_one,pow_two,mul_assoc,mul_assoc D W]
  exact (common hc).trans (with_constant (by norm_num) _)

/-- Odd exponents above the first nontrivial one, in the squared centered variable. -/
def H1 : Prop :=
  ∀ m n : ℕ, 3 < m → m < n → m % 2 = 1 → n % 2 = 1 → ¬ (m = 5 ∧ n % 4 = 3) → ∀ p q : ℚ[X],
    faulhaber m = (X*(X+1))^2*p.comp ((X+C (1/2))^2) →
    faulhaber n = (X*(X+1))^2*q.comp ((X+C (1/2))^2) →
    ∀ z : ℂ, aeval z p ≠ 0 ∨ aeval z q ≠ 0

/-- Even exponents above two, with the cubic factor removed. -/
def H2 : Prop :=
  ∀ m n : ℕ, 2 < m → m < n → m % 2 = 0 → n % 2 = 0 → ∀ p q : ℚ[X],
    faulhaber m = X*(X+1)*(X+C (1/2))*p.comp ((X+C (1/2))^2) →
    faulhaber n = X*(X+1)*(X+C (1/2))*q.comp ((X+C (1/2))^2) →
    ∀ z : ℂ, aeval z p ≠ 0 ∨ aeval z q ≠ 0

/-- One odd exponent and one even exponent, outside the certified exceptional pair. -/
def H3 : Prop :=
  ∀ m n : ℕ, 3 < m → 2 < n → m % 2 = 1 → n % 2 = 0 → (m,n) ≠ (9,10) → ¬ (n = 4 ∧ m % 4 = 3) → ∀ p q : ℚ[X],
    faulhaber m = (X*(X+1))^2*p.comp ((X+C (1/2))^2) →
    faulhaber n = X*(X+1)*(X+C (1/2))*q.comp ((X+C (1/2))^2) →
    ∀ z : ℂ, aeval z p ≠ 0 ∨ aeval z q ≠ 0

/-- Every index congruent to three modulo four has exactly the predicted gcd with index four. -/
theorem gcd_four {k : ℕ} (hk : k % 4 = 3) :
    Associated (gcd (faulhaber 4) (faulhaber k)) (faulhaber 1) := by
  obtain ⟨p,hp⟩ := odd_shape (k:=k) (by omega) (by omega)
  rw [gcd_comm]
  apply mixed_of_separated (by omega) (by decide) (by omega) (by decide) hp shape_four
  intro z
  by_cases h : z = 7/12
  · left; rw [h]; simpa using reduced_positive hk hp (y:=7/12) (by norm_num) (by norm_num)
  · right; simpa using sub_ne_zero.mpr h

/-- The corresponding infinite odd--odd family with index five. -/
theorem gcd_five {k : ℕ} (hk : k % 4 = 3) :
    Associated (gcd (faulhaber 5) (faulhaber k)) (faulhaber 3) := by
  obtain ⟨q,hq⟩ := odd_shape (k:=k) (by omega) (by omega)
  rw [shape_five,hq,low_three]
  apply Associated.trans (common _) (with_constant (by norm_num) _)
  apply coprime_comp
  intro z
  by_cases h : z = 3/4
  · right; rw [h]; simpa using reduced_positive hk hq (y:=3/4) (by norm_num) (by norm_num)
  · left; simpa using sub_ne_zero.mpr h

private theorem odd_case (rest : H1) {m n : ℕ} (hm : 1 < m) (hlt : m < n)
    (ho : m % 2 = 1) (hn : n % 2 = 1) :
    Associated (gcd (faulhaber m) (faulhaber n)) (faulhaber 3) := by
  by_cases special : m = 5 ∧ n % 4 = 3
  · obtain ⟨rfl,hn4⟩ := special; exact gcd_five hn4
  obtain ⟨p,hp,h3⟩ := odd_choice hm ho
  obtain ⟨q,hq,-⟩ := odd_choice (lt_trans hm hlt) hn
  have h : ∀ z : ℂ, aeval z p ≠ 0 ∨ aeval z q ≠ 0 := by
    by_cases h : m = 3
    · intro z; left; rw [h3 h]; norm_num
    · exact rest m n (by omega) hlt ho hn special p q hp hq
  rw [hp,hq,low_three]
  exact (common (coprime_comp h)).trans (with_constant (by norm_num) _)

private theorem even_case (rest : H2) {m n : ℕ} (hm : 1 < m) (hlt : m < n)
    (he : m % 2 = 0) (hn : n % 2 = 0) :
    Associated (gcd (faulhaber m) (faulhaber n)) (faulhaber 2) := by
  obtain ⟨p,hp,h2⟩ := even_choice hm he
  obtain ⟨q,hq,-⟩ := even_choice (lt_trans hm hlt) hn
  have h : ∀ z : ℂ, aeval z p ≠ 0 ∨ aeval z q ≠ 0 := by
    by_cases h : m = 2
    · intro z; left; rw [h2 h]; norm_num
    · exact rest m n (by omega) hlt he hn p q hp hq
  rw [hp,hq,low_two]
  exact (common (coprime_comp h)).trans (with_constant (by norm_num) _)

private theorem mixed_case (rest : H3) {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (ho : m % 2 = 1) (he : n % 2 = 0) (hne : (m,n) ≠ (9,10)) :
    Associated (gcd (faulhaber m) (faulhaber n)) (faulhaber 1) := by
  by_cases special : n = 4 ∧ m % 4 = 3
  · obtain ⟨rfl,hm4⟩ := special; rw [gcd_comm]; exact gcd_four hm4
  obtain ⟨p,hp,h3⟩ := odd_choice hm ho
  obtain ⟨q,hq,h2⟩ := even_choice hn he
  have h : ∀ y : ℂ, aeval y p ≠ 0 ∨ aeval y q ≠ 0 := by
    by_cases hsmall : m = 3
    · intro y; left; rw [h3 hsmall]; norm_num
    by_cases hsmall' : n = 2
    · intro y; right; rw [h2 hsmall']; norm_num
    exact rest m n (by omega) (by omega) ho he hne special p q hp hq
  exact mixed_of_separated hm hn ho he hp hq h

private theorem expected_symm (m n : ℕ) : expectedGcd n m = expectedGcd m n := by
  simp only [expectedGcd]
  congr 1 <;> aesop

private theorem ordered (h₁ : H1) (h₂ : H2) (h₃ : H3) {m n : ℕ}
    (hm : 1 < m) (hlt : m < n) :
    Associated (gcd (faulhaber m) (faulhaber n)) (expectedGcd m n) := by
  by_cases hex : m = 9 ∧ n = 10
  · obtain ⟨rfl,rfl⟩ := hex; simpa [expectedGcd,D] using exceptional_pair
  have hne : ¬ ((m = 9 ∧ n = 10) ∨ (m = 10 ∧ n = 9)) := by omega
  rw [expectedGcd, if_neg hne]
  by_cases hmo : m % 2 = 1 <;> by_cases hno : n % 2 = 1
  · simpa [hmo,hno] using odd_case h₁ hm hlt hmo hno
  · have hne' : n % 2 = 0 := by omega
    simpa [hmo,hne'] using mixed_case h₃ hm (lt_trans hm hlt) hmo hne'
      (by intro heq; exact hex (Prod.mk.inj heq))
  · have hme : m % 2 = 0 := by omega
    rw [gcd_comm]
    simpa [hme,hno] using mixed_case h₃ (lt_trans hm hlt) hm hno hme
      (by intro heq; obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq; omega)
  · have hme : m % 2 = 0 := by omega
    have hne' : n % 2 = 0 := by omega
    simpa [hme,hne'] using even_case h₂ hm hlt hme hne'

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_490214.main := by
  intro h₁ h₂ h₃ m n hm hn hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered h₁ h₂ h₃ hm h
  · rw [gcd_comm, ← expected_symm m n]; exact ordered h₁ h₂ h₃ hn h

end OMA.R_mo_490214_R2
