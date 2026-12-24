import OMAReductions.R_OeisA245212_conjecture_R2_H2_R1

/-! Uniform divisor-count height at large rank or dyadic order. -/

section

/- Exact interval certificates for the mixed 7-smooth A245212 family.
An absent upper endpoint represents the limit at an unbounded exponent. -/
namespace OMA.Smooth245212
open Finset

def Y (p : ℕ) : Option ℕ → ℚ
  | none => 0
  | some e => (((p:ℚ)⁻¹^(e+1)-1)/((p:ℚ)⁻¹-1))/(e+1)

def X (p : ℕ) (e : Option ℕ) : ℚ := 1+(1-Y p e)/((p:ℚ)-1)

theorem y_avg {p : ℕ} (hp : 1<p) (e : ℕ) :
    Y p (some e)=(∑ i ∈ range (e+1), (p:ℚ)⁻¹^i)/((e:ℚ)+1) := by
  rw [geom_sum_eq (x := (p:ℚ)⁻¹) (by
    have : (1:ℚ)<p := by exact_mod_cast hp
    exact (inv_lt_one_of_one_lt₀ this).ne)]; rfl

theorem y_nonneg {p : ℕ} (hp : 1<p) (e : Option ℕ) : 0≤Y p e := by
  cases e with
  | none => rfl
  | some e => rw [y_avg hp]; positivity

theorem y_anti {p : ℕ} (hp : 1<p) : Antitone (fun e : ℕ => Y p (some e)) := by
  have pr : (1:ℚ)<p := by exact_mod_cast hp
  have lp := (inv_lt_one_of_one_lt₀ pr).le
  have pos : 0≤(p:ℚ)⁻¹ := by positivity
  apply antitone_nat_of_succ_le
  intro e
  simp only [y_avg hp,Nat.cast_add,Nat.cast_one]
  rw [sum_range_succ _ (e+1),div_le_div_iff₀ (by positivity) (by positivity)]
  have small : (∑ _i ∈ range (e+1), (p:ℚ)⁻¹^(e+1)) ≤ ∑ i∈range (e+1), (p:ℚ)⁻¹^i :=
    sum_le_sum (fun i hi => pow_le_pow_of_le_one pos lp (mem_range.mp hi).le)
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at small
  nlinarith only [small]

theorem y_one {p : ℕ} (hp : 1<p) (e : Option ℕ) : Y p e ≤ 1 := by
  cases e with
  | none => norm_num [Y]
  | some e =>
    have h := y_anti hp (Nat.zero_le e)
    simpa [y_avg hp] using h

structure Band where
  lo : ℕ
  hi : Option ℕ
  deriving DecidableEq

abbrev I := Fin 4
abbrev Box := I → Band
def prime (i : I) : ℕ := ![2,3,5,7] i
def score (e : I → ℕ) : ℚ :=
  (∏ i, X (prime i) (some (e i))) + ∏ i, Y (prime i) (some (e i))
def lower (b : Box) : ℚ :=
  (∏ i, X (prime i) (some (b i).lo)) + ∏ i, Y (prime i) (b i).hi
def upper (b : Box) : ℚ :=
  (∏ i, X (prime i) (b i).hi) + ∏ i, Y (prime i) (some (b i).lo)

inductive Tree
| leaf
| split (i : I) (cut : ℕ) (left right : Tree)

def left (b : Box) (i : I) (cut : ℕ) : Box := Function.update b i ⟨(b i).lo, some cut⟩
def right (b : Box) (i : I) (cut : ℕ) : Box := Function.update b i ⟨cut+1, (b i).hi⟩

end OMA.Smooth245212

end

section

/- Identification of the interval score with the original weighted sum. -/
namespace OMA.Smooth245212
open Finset ArithmeticFunction Nat
open scoped ArithmeticFunction.sigma Function

def W : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta
lemma w_mult : W.IsMultiplicative :=
  (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta
lemma w_apply (n : ℕ) : W n = ∑ d∈n.divisors, d*d.divisors.card := by
  rw [W,mul_zeta_apply]
  simp only [pmul_apply,id_apply,sigma_zero_apply]
lemma w_pow {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    W (p^e) = ∑ j ∈ range (e+1), p^j*(j+1) := by
  rw [w_apply,Nat.sum_divisors_prime_pow hp]
  simp [Nat.divisors_prime_pow hp]

private lemma weighted (p : ℚ) (e : ℕ) :
    (p-1)*(∑ j ∈ range (e+1), p^j*((j:ℚ)+1)) =
      ((e:ℚ)+1)*p^(e+1)-∑ j ∈ range (e+1), p^j := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ _ (e+1),sum_range_succ _ (e+1),mul_add,ih,pow_succ p (e+1)]
    push_cast; ring

theorem y_factor {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    Y p (some e)*(((e:ℚ)+1)*(p:ℚ)^e) = (σ 1 (p^e) : ℚ) := by
  have pn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [y_avg hp.one_lt,sigma_one_apply_prime_pow hp]
  push_cast
  calc
    _ = ∑ j ∈ range (e+1), (p:ℚ)⁻¹^j*(p:ℚ)^e := by rw [←sum_mul]; field_simp
    _ = ∑ j ∈ range (e+1), (p:ℚ)^(e-j) := by
      refine sum_congr rfl fun j hj => ?_
      have add : j+(e-j)=e := by have := mem_range.mp hj; omega
      calc
        _ = (p:ℚ)⁻¹^j*((p:ℚ)^j*(p:ℚ)^(e-j)) := by rw [←pow_add,add]
        _ = _ := by rw [inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ pn),one_mul]
    _ = _ := by simpa using sum_range_reflect (fun j => (p:ℚ)^j) (e+1)

theorem x_factor {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    X p (some e)*(((e:ℚ)+1)*(p:ℚ)^e) = (W (p^e) : ℚ) := by
  have y := y_factor hp e
  rw [sigma_one_apply_prime_pow hp] at y
  push_cast at y
  rw [w_pow hp]; push_cast
  have pp : (1:ℚ)<p := by exact_mod_cast hp.one_lt
  have h := weighted (p:ℚ) e
  rw [pow_succ] at h
  dsimp [X]
  field_simp [sub_ne_zero.mpr pp.ne']
  linear_combination -h - y

theorem different : Function.Injective prime := by decide

section General
variable {ι : Type*} [Fintype ι] (p : ι → ℕ)
def total (e : ι → ℕ) : ℕ := ∏ i, p i^(e i)
private def tax (e : ι → ℕ) : ℚ := ∏ i, (((e i:ℕ):ℚ)+1)*(p i:ℚ)^(e i)


end General

end OMA.Smooth245212

end

section

/- A uniform abundancy obstruction and the exclusion of constant
prime-exponent families in the A245212 divisor equality. -/
namespace OMA.Abundance245212
open OMA.Smooth245212 Finset ArithmeticFunction Nat
open scoped ArithmeticFunction.sigma

private theorem twice_weighted {p : ℕ} (hp : 1≤p) (e : ℕ) :
    (e+1)*(p^e+∑ i∈range (e+1),p^i) ≤
      2*(∑ i∈range (e+1),p^i*(i+1)) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have bound : (∑ i∈range (e+1), p^i) ≤ (e+1)*p^e := by
      calc
        _ ≤ ∑ _i∈range (e+1),p^e := sum_le_sum (fun i hi =>
          Nat.pow_le_pow_right hp (by have := mem_range.mp hi; omega))
        _ = _ := by simp
    rw [sum_range_succ _ (e+1),sum_range_succ _ (e+1)]
    linarith only [ih,bound]

theorem square_bound (n : ℕ) : (σ 0 n)^2*n*(σ 1 n) ≤ (W n)^2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    rw [sigma_zero_apply_prime_pow hp,sigma_one_apply_prime_pow hp,w_pow hp]
    have h := twice_weighted hp.pos e
    have hs := Nat.pow_le_pow_left h 2
    have am (u v : ℕ) : 4*u*v ≤ (u+v)^2 := by
      zify; nlinarith only [sq_nonneg ((u:ℤ)-v)]
    have haux := Nat.mul_le_mul_left ((e+1)^2) (am (p^e) (∑ i∈range (e+1),p^i))
    linarith only [haux,hs]
  | coprime a b _ _ cop ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime cop,
      isMultiplicative_sigma.map_mul_of_coprime cop,w_mult.map_mul_of_coprime cop]
    simpa only [mul_pow,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul ia ib

theorem balance {n : ℕ} (hn : n≠0)
    (eq : OeisA245212.a n=(σ 1 n:ℤ)) : W n+σ 1 n=2*n*(σ 0 n) := by
  have total : W n = n*n.divisors.card+∑ d∈n.properDivisors,d*d.divisors.card := by
    calc
      _ = ∑ d∈insert n n.properDivisors,d*d.divisors.card := by
        rw [Nat.insert_self_properDivisors hn,w_apply]
      _ = _ := sum_insert Nat.self_notMem_properDivisors
  unfold OeisA245212.a at eq
  zify at total ⊢
  simp only [sigma_zero_apply]
  linarith

theorem sigma_lt {n : ℕ} (hn : n≠0)
    (eq : OeisA245212.a n=(σ 1 n:ℤ)) : σ 1 n<4*n := by
  have tpos : 0<σ 0 n := by
    rw [sigma_zero_apply,card_pos]; exact ⟨n,Nat.mem_divisors_self _ hn⟩
  have spos : 0<σ 1 n := by
    rw [sigma_one_apply]; exact sum_pos' (fun _ _ => by omega)
      ⟨n,Nat.mem_divisors_self _ hn,by omega⟩
  have bal := balance hn eq
  have ww : W n < 2*n*(σ 0 n) := by omega
  have strict := (square_bound n).trans_lt (Nat.pow_lt_pow_left ww (by decide : 2≠0))
  by_contra! ge
  have bad := Nat.mul_le_mul_left ((σ 0 n)^2*n) ge
  linarith only [bad,strict]

private theorem tau_gt_one {n : ℕ} (h : 1<n) : 1<σ 0 n := by
  rw [sigma_zero_apply]
  have hs : ({1,n}:Finset ℕ) ⊆ n.divisors := by
    intro d hd; simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact one_mem_divisors.mpr (by omega)
    · exact mem_divisors_self _ (by omega)
  have := card_le_card hs
  have hc : 2≤n.divisors.card := by simpa [h.ne] using this
  omega

private theorem sigma_lt_twice_of_prime_tau (n : ℕ) :
    Nat.Prime (σ 0 n) → σ 1 n < 2*n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    intro ht; clear ht; rw [sigma_one_apply_prime_pow hp]
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ _ (e+1),pow_succ]
      have hh := Nat.mul_le_mul_left (p^e) hp.two_le
      omega
  | coprime a b ha hb cop _ _ =>
    rw [isMultiplicative_sigma.map_mul_of_coprime cop]
    intro h
    rcases Nat.prime_mul_iff.mp h with ⟨_,h⟩|⟨_,h⟩
    · have := tau_gt_one hb; omega
    · have := tau_gt_one ha; omega

theorem no_resonance {m p : ℕ} (hm : m≠0) (hp : Nat.Prime p) (cop : ¬p∣m)
    (eq : OeisA245212.a m=(σ 1 m:ℤ)) (resonant : p*(σ 1 m)=2*m*(σ 0 m)) :
    p=2 ∧ m=1 := by
  by_cases p2 : p=2
  · subst p; refine ⟨rfl,?_⟩
    by_contra! more
    have s : σ 1 m < (σ 0 m)*m := by
      rw [sigma_one_apply,sigma_zero_apply]
      calc
        _ < ∑ _i∈m.divisors,m := sum_lt_sum
          (fun i hi => le_of_dvd (by omega) (dvd_of_mem_divisors hi))
          ⟨1,one_mem_divisors.mpr hm,by omega⟩
        _ = _ := by simp
    linarith only [s,resonant]
  · have p2nd : ¬p∣2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have hdiv : p ∣ 2*m*(σ 0 m) := resonant ▸ dvd_mul_right _ _
    obtain ⟨k,hk⟩ := (hp.dvd_mul.mp hdiv).resolve_left
      (fun f => (hp.dvd_mul.mp f).elim p2nd cop)
    have can : p*(σ 1 m) = p*(2*m*k) := by rw [resonant,hk]; ring
    have sm := Nat.eq_of_mul_eq_mul_left hp.pos can
    have low := sigma_lt hm eq
    have tpos : 0<σ 0 m := by
      rw [sigma_zero_apply,Finset.card_pos]; exact ⟨m,mem_divisors_self _ hm⟩
    have k0 : 0<k := by by_contra! hz; simp [show k=0 by omega] at hk; omega
    have k1 : k=1 := by
      by_contra! h; have large := Nat.mul_le_mul_left (2*m) (show 2≤k by omega)
      linarith only [low,sm,large]
    rw [k1,mul_one] at hk sm
    have hlt := sigma_lt_twice_of_prime_tau m (hk ▸ hp)
    omega

theorem eq_of_balance {n : ℕ} (hn : n≠0) (bal : W n+σ 1 n=2*n*(σ 0 n)) :
    OeisA245212.a n=(σ 1 n:ℤ) := by
  have total : W n = n*n.divisors.card+∑ d∈n.properDivisors,d*d.divisors.card := by
    calc
      _ = ∑ d∈insert n n.properDivisors,d*d.divisors.card := by
        rw [Nat.insert_self_properDivisors hn,w_apply]
      _ = _ := sum_insert Nat.self_notMem_properDivisors
  rw [sigma_zero_apply] at bal
  unfold OeisA245212.a
  zify at total bal
  linarith

theorem y_strict {p : ℕ} (hp : 1<p) : StrictAnti (fun e : ℕ => Y p (some e)) := by
  have pp : (1:ℚ)<p := by exact_mod_cast hp
  have pos : 0<(p:ℚ)⁻¹ := by positivity
  have lt := inv_lt_one_of_one_lt₀ pp
  apply strictAnti_nat_of_succ_lt
  intro e
  simp only [y_avg hp,Nat.cast_add,Nat.cast_one]
  rw [sum_range_succ _ (e+1),div_lt_div_iff₀ (by positivity) (by positivity)]
  have small : (∑ _i ∈ range (e+1), (p:ℚ)⁻¹^(e+1)) < ∑ i∈range (e+1), (p:ℚ)⁻¹^i :=
    sum_lt_sum_of_nonempty (by simp) (fun _ hi =>
      pow_right_strictAnti₀ pos lt (mem_range.mp hi))
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at small
  linarith only [small]

end OMA.Abundance245212

end

section

/- Every prime-power divisor of an A245212 solution divides a nonzero
combination of the two divisor moments of its coprime cofactor. -/
namespace OMA.PrimePowerDiv245212
open Finset ArithmeticFunction OMA.Smooth245212 OMA.Abundance245212
open scoped ArithmeticFunction.sigma

theorem weighted {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p-1)*W (p^e)+σ 1 (p^e)=p*((e+1)*p^e) := by
  rw [w_pow hp,sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp; have := hp.one_lt; omega
  | succ e ih =>
    rw [sum_range_succ _ (e+1),sum_range_succ _ (e+1),mul_add,pow_succ]
    have add := Nat.sub_add_cancel (show 1≤p from hp.pos)
    nlinarith only [ih,congrArg (fun z:ℕ => z*(p^e*p)*(e+2)) add]


theorem nonzero {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hp2 : p≠2)
    (cop : m.Coprime p) (e : ℕ) (eq : OeisA245212.a (m*p^e)=(σ 1 (m*p^e):ℤ)) :
    (W m:ℤ)-((p:ℤ)-1)*(σ 1 m:ℤ)≠0 := by
  intro zero
  have same : W m=(p-1)*(σ 1 m) := by
    apply Nat.cast_inj (R:=ℤ) |>.mp
    push_cast [Nat.cast_sub hp.pos]; omega
  have b := balance (mul_ne_zero hm.ne' (pow_ne_zero _ hp.ne_zero)) eq
  rw [w_mult.map_mul_of_coprime (cop.pow_right e),
    isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right e),
    isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right e),
    sigma_zero_apply_prime_pow hp,same] at b
  have t := congrArg (fun v:ℕ => v*(σ 1 m)) (weighted hp e)
  have v : (p*(σ 1 m))*((e+1)*p^e)=(2*m*(σ 0 m))*((e+1)*p^e) := by
    nlinarith only [b,t]
  have res := Nat.eq_of_mul_eq_mul_right (show 0<(e+1)*p^e by have := hp.pos; positivity) v
  have mb : W m+σ 1 m=2*m*(σ 0 m) := by
    rw [←res,same]
    nlinarith only [congrArg (fun v:ℕ => v*(σ 1 m)) (Nat.sub_add_cancel hp.pos)]
  exact hp2 (no_resonance hm.ne' hp (hp.coprime_iff_not_dvd.mp cop.symm)
    (eq_of_balance hm.ne' mb) res).1


end OMA.PrimePowerDiv245212

end

section

/- Local exact divisor identities, taken directly from the formal OEIS
equality; these are the arithmetic inputs of the complementary-exponent bound. -/
namespace OMA.ComplementaryLocal245212
open Finset ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma

/-- Ordinary and weighted finite geometric sums, in a form that keeps
the two small residuals exactly. -/
theorem moments {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)*(σ 1 (p^e):ℤ)=p*(p:ℤ)^e-1 ∧
    ((p:ℤ)-1)^2*(W (p^e):ℤ)=p*((e+1)*(p-1)-1)*(p:ℤ)^e+1 := by
  have g : ((p:ℤ)-1)*(σ 1 (p^e):ℤ)=p*(p:ℤ)^e-1 := by
    rw [sigma_one_apply_prime_pow hp]
    push_cast
    rw [mul_comm ((p:ℤ)-1),geom_sum_mul,pow_succ,mul_comm]
  refine ⟨g,?_⟩
  have w := OMA.PrimePowerDiv245212.weighted hp e
  zify [Nat.cast_sub hp.pos] at w
  linear_combination ((p:ℤ)-1)*w-g

theorem binary (k : ℕ) :
    (σ 1 (2^k):ℤ)=(2:ℤ)^(k+1)-1 ∧ (W (2^k):ℤ)=1+k*(2:ℤ)^(k+1) := by
  have h := moments Nat.prime_two k
  norm_num at h
  rw [pow_succ]; constructor <;> nlinarith only [h.1,h.2]

end OMA.ComplementaryLocal245212

end

section

/- The divisor score strictly increases in one prime exponent as soon as
one other prime exponent is sufficiently large. -/
namespace OMA.CapOrder245212
open Finset OMA.Smooth245212 OMA.Abundance245212

private theorem geom (p : ℕ) (hp : 1<p) (e : ℕ) :
    (∑ i∈range (e+1),p^i)<2*p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ _ (e+1),pow_succ]
    have := Nat.mul_le_mul_left (p^e) (show 2≤p from hp)
    omega

theorem y_short {q : ℕ} (hq : Nat.Prime q) (e : ℕ) :
    Y q (some e)*((e:ℚ)+1)<2 := by
  have h := y_factor hq e
  have l : (ArithmeticFunction.sigma 1 (q^e):ℚ)<2*(q:ℚ)^e := by
    exact_mod_cast (show ArithmeticFunction.sigma 1 (q^e)<2*q^e by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]; exact geom q hq.one_lt e)
  apply lt_of_mul_lt_mul_right (a:= (q:ℚ)^e)
  · linarith only [h,l]
  · positivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end OMA.CapOrder245212

end

section

/- Cleared rational proxies for three independently moving odd prime powers. -/
namespace OMA.ThreeMovingLocal245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.Abundance245212
open scoped ArithmeticFunction.sigma

def den (p e : ℕ) (round : Bool) := if round then (e+1)*(p-1)^2 else e+1
def xn (p e : ℕ) (round : Bool) := if round then p*((e+1)*(p-1)-1) else e+1
def yn (p _e : ℕ) (round : Bool) := if round then p*(p-1) else 1
def xx (p e : ℕ) (b : Bool) : ℚ := (xn p e b:ℚ)/den p e b
def yy (p e : ℕ) (b : Bool) : ℚ := (yn p e b:ℚ)/den p e b

theorem den_pos {p : ℕ} (hp : 2≤p) (e) (b) : 0<den p e b := by
  have:0<p-1:=by omega
  cases b <;> simp [den]
  positivity

theorem quotients {p e : ℕ} (hp : p.Prime) :
    let u:ℚ:=(p:ℚ)-1
    let B:ℚ:=(e:ℚ)+1
    let P:ℚ:=(p:ℚ)^e
    let δ : ℚ:=1/(B*u^2*P)
    X p (some e) = xx p e true+δ ∧
    Y p (some e) = yy p e true-u*δ := by
  have p2:=hp.two_le
  have pp : (1:ℚ)<p:=by exact_mod_cast hp.one_lt
  have Bp : (0:ℚ)<(e:ℚ)+1:=by positivity
  have uu : (p-1)*(e+1)≥1:=Nat.mul_pos (by omega) (by omega)
  have uu' : 1≤(e+1)*(p-1):=by simpa [mul_comm] using uu
  have id:=OMA.ComplementaryLocal245212.moments hp e
  have w:((p:ℚ)-1)^2*W (p^e)=p*(((e:ℚ)+1)*(p-1)-1)*(p:ℚ)^e+1 := by exact_mod_cast id.2
  have s:((p:ℚ)-1)*σ 1 (p^e)=p*(p:ℚ)^e-1 := by exact_mod_cast id.1
  have x:=x_factor hp e
  have y:=y_factor hp e
  dsimp [xx,yy,xn,yn,den]
  push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub uu']
  constructor
  · field_simp [sub_ne_zero.mpr pp.ne',Bp.ne',(show (0:ℚ)<p by positivity).ne']
    linear_combination ((p:ℚ)-1)^2*x+w
  · field_simp [sub_ne_zero.mpr pp.ne',Bp.ne',(show (0:ℚ)<p by positivity).ne']
    linear_combination ((p:ℚ)-1)*y+s

theorem bounds {p e m : ℕ} (hp : p.Prime) (pe : 0<e) (mp : 0 < m) (sl : m≤e+1) (b : Bool) :
    1≤X p (some e) ∧ X p (some e)≤2 ∧ 0≤Y p (some e) ∧ Y p (some e)≤2/(m:ℚ) ∧
    1≤xx p e b ∧ xx p e b≤2 ∧ 0≤yy p e b ∧ yy p e b≤2/(m:ℚ) := by
  have pp : (2:ℚ)≤p := by exact_mod_cast hp.two_le
  have ep : (1:ℚ)≤e := by exact_mod_cast pe
  have md : (0:ℚ) < m := by exact_mod_cast mp
  have hl : (m:ℚ)≤(e:ℚ)+1 := by exact_mod_cast sl
  have bpos : (0:ℚ)<(e:ℚ)+1:=by positivity
  have ypos := y_nonneg hp.one_lt (some e)
  have ysm := y_one hp.one_lt (some e)
  have ub : Y p (some e)≤2/(m:ℚ) := (le_div_iff₀ md).mpr <|
    (mul_le_mul_of_nonneg_left hl ypos).trans (OMA.CapOrder245212.y_short hp e).le
  have xb : 1≤X p (some e) := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr ysm) (by linarith))
  have xb' : X p (some e)≤2 := by
    dsimp [X]
    suffices (1-Y p (some e))/((p:ℚ)-1)≤1 by linarith
    apply (div_le_one₀ (by linarith)).mpr;linarith
  refine ⟨xb,xb',ypos,ub,?_⟩
  cases b with
  | false =>
    have a0 : xx p e false=1 := by simp [xx,xn,den,bpos.ne']
    have b0 : yy p e false=1/((e:ℚ)+1) := by simp [yy,yn,den]
    rw [a0,b0]
    refine ⟨by norm_num,by norm_num,by positivity,(div_le_div_iff₀ bpos md).mpr ?_⟩
    linarith
  | true =>
    have u : (0:ℚ)<(p:ℚ)-1:=by linarith
    have yw : yy p e true=(p:ℚ)/(((e:ℚ)+1)*(p-1)) := by
      dsimp [yy,yn,den];push_cast [Nat.cast_sub hp.one_le];field_simp
    have yw2 : yy p e true≤2/(m:ℚ) := by
      rw [yw,div_le_div_iff₀ (mul_pos bpos u) md]
      nlinarith only [mul_le_mul_of_nonneg_left hl (show (0:ℚ)≤p by positivity),
        mul_nonneg bpos.le (sub_nonneg.mpr pp)]
    have d0 : 0≤1/(((e:ℚ)+1)*((p:ℚ)-1)^2*(p:ℚ)^e) := by positivity
    have one : 1≤xx p e true := by
      dsimp [xx,xn,den]
      push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub (Nat.mul_pos (by omega : 0<e+1) (by have:=hp.two_le;omega : 0<p-1))]
      rw [le_div_iff₀ (mul_pos bpos (sq_pos_of_pos u)),one_mul]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ep) u.le,pp]
    exact ⟨one,(by linarith only [(quotients hp (e:=e)).1,xb',d0]),by rw [yw];positivity,yw2⟩

/-- A rounded factor costs at most 2/p^e; a base omitted to infinity
costs at most 2/p. Both local moments obey the same estimate. -/
theorem error {p e N : ℕ} (hp : p.Prime) (he : 0<e) (hN : 0<N) (b : Bool)
    (space : N ≤ (if b then p^e else p)) :
    |X p (some e)-xx p e b|≤2/(N:ℚ) ∧ |Y p (some e)-yy p e b|≤2/(N:ℚ) := by
  let u:ℚ:=(p:ℚ)-1
  let B:ℚ:=(e:ℚ)+1
  let P:ℚ:=(p:ℚ)^e
  have ulo : 1≤u := by dsimp [u];linarith only [show (2:ℚ)≤p by exact_mod_cast hp.two_le]
  have blo : 1≤B := by dsimp [B];linarith only [Nat.cast_nonneg (α:=ℚ) e]
  have up : 0<u := by linarith
  have bp : 0<B := by linarith
  have pp : 0<P := pow_pos (by exact_mod_cast hp.pos) _
  have np : (0:ℚ)<N := by exact_mod_cast hN
  let d:=1/(B*u^2*P)
  have dp : 0≤d := by dsimp [d];positivity
  have pairs:=quotients hp (e:=e)
  change X p (some e)=xx p e true+d ∧ Y p (some e)=yy p e true-u*d at pairs
  cases b with
  | true =>
    change N≤p^e at space
    have sg : (N:ℚ)≤P:=by dsimp [P];exact_mod_cast space
    have du : u*d=1/(B*u*P) := by dsimp [d];field_simp
    have ud : u*d≤2/(N:ℚ) := by
      rw [du,div_le_div_iff₀ (by positivity) np]
      have big : P≤B*u*P := le_mul_of_one_le_left pp.le (one_le_mul_of_one_le_of_one_le blo ulo)
      linarith
    rw [pairs.1,pairs.2,add_sub_cancel_left,sub_sub_cancel_left,abs_neg,abs_of_nonneg dp,abs_of_nonneg (mul_nonneg up.le dp)]
    exact ⟨(le_mul_of_one_le_left dp ulo).trans ud,ud⟩
  | false =>
    change N≤p at space
    have small : (N:ℚ)≤2*u := by
      have pp : (2:ℚ)≤p:=by exact_mod_cast hp.two_le
      dsimp [u];linarith only [pp,show (N:ℚ)≤p by exact_mod_cast space]
    have frac : 1/u ≤ 2/(N:ℚ):= (div_le_div_iff₀ up np).mpr (by linarith)
    have xr:= (bounds hp he (by decide : 0<1) (by omega) false).1
    have xe : X p (some e)-1≤1/u := by dsimp [X,u];rw [add_sub_cancel_left];gcongr;exact sub_le_self _ (y_nonneg hp.one_lt _)
    have yupper : yy p e true-1/B=1/(B*u) := by
      dsimp [yy,yn,den,u,B];push_cast [Nat.cast_sub hp.one_le];field_simp [show (p:ℚ)-1≠0 from up.ne'];ring
    have lower : 1/B≤Y p (some e) := by
      apply (div_le_iff₀ bp).mpr
      apply le_of_mul_le_mul_right (a:=P) _ pp
      have big : (p:ℚ)^e ≤ σ 1 (p^e) := by
        exact_mod_cast (show p^e ≤ σ 1 (p^e) by rw [sigma_one_apply_prime_pow hp,Finset.sum_range_succ];omega)
      dsimp [B,P];nlinarith only [y_factor hp e,big]
    have pre : Y p (some e)-1/B≤1/(B*u) := by
      nlinarith only [pairs.2,yupper,mul_nonneg up.le dp]
    have s : 1/(B*u) ≤ 1/u := one_div_le_one_div_of_le up (le_mul_of_one_le_left up.le blo)
    have xx0 : xx p e false=1 := by simp [xx,xn,den,show (e:ℚ)+1≠0 by positivity]
    have yy0 : yy p e false=1/B := by simp [yy,yn,den,B]
    rw [xx0,yy0,abs_of_nonneg (sub_nonneg.mpr xr),abs_of_nonneg (sub_nonneg.mpr lower)]
    exact ⟨xe.trans frac,pre.trans (s.trans frac)⟩

end OMA.ThreeMovingLocal245212

end

section

/- Local rounding with one exactly retained prime allowed. -/
namespace OMA.TwoTallLocal245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.Abundance245212 OMA.ThreeMovingLocal245212
open scoped ArithmeticFunction.sigma
open OMA.ThreeMovingLocal245212 (quotients)

def Dn (p e : ℕ) : Option Bool → ℕ
  | none => (e+1)*p^e
  | some b => den p e b
def Nx (p e : ℕ) : Option Bool → ℕ
  | none => W (p^e)
  | some b => xn p e b
def Ny (p e : ℕ) : Option Bool → ℕ
  | none => σ 1 (p^e)
  | some b => yn p e b
def xx' (p e : ℕ) : Option Bool → ℚ
  | none => X p (some e)
  | some b => xx p e b
def yy' (p e : ℕ) : Option Bool → ℚ
  | none => Y p (some e)
  | some b => yy p e b
theorem Dpos {p : ℕ} (hp : p.Prime) (e : ℕ) (mode : Option Bool) : 0<Dn p e mode := by
  cases mode with
  | none =>exact Nat.mul_pos (Nat.succ_pos _) (pow_pos hp.pos _)
  | some b=>exact den_pos hp.two_le e b

theorem moments {p : ℕ} (hp : p.Prime) (e : ℕ) (mode : Option Bool) :
    xx' p e mode*(Dn p e mode:ℕ)=Nx p e mode ∧ yy' p e mode*(Dn p e mode:ℕ)=Ny p e mode := by
  cases mode with
  | none =>simpa [xx',yy',Dn,Nx,Ny,mul_assoc] using And.intro (x_factor hp e) (y_factor hp e)
  | some b=>
    have dp : (den p e b:ℚ)≠0:=by exact_mod_cast (den_pos hp.two_le e b).ne'
    simp [xx',yy',Dn,Nx,Ny,xx,yy,div_mul_cancel₀ _ dp]

theorem ranges {p e : ℕ} (hp : p.Prime) (pe : 0<e) (mode : Option Bool) :
    1≤xx' p e mode ∧ xx' p e mode≤2 ∧ 0≤yy' p e mode ∧ yy' p e mode≤2/((e:ℚ)+1) := by
  have a (b : Bool):=bounds hp pe (Nat.succ_pos e) (le_refl (e+1)) b
  cases mode with
  | none =>simpa [xx',yy'] using And.intro (a false).1 (And.intro (a false).2.1
      (And.intro (a false).2.2.1 (a false).2.2.2.1))
  | some b=>simpa [xx',yy'] using (a b).2.2.2.2

theorem move {p e f g m k : ℕ} (hp : p.Prime) (pe : 0<e) (mp : 0 < m)
    (ku : 0<k) (gu : 0<g) (fk : k*g≤f) (b : Bool)
    (small : b=true → 4*(p-1)<k*m)
    (x x' y y' : ℚ) (x0 : 1≤x) (x1 : 1≤x') (y0 : 0≤y) (y1 : 0≤y')
    (cap : (y*y')*(m:ℚ)≤4) :
    (f:ℚ)*xx p e b*x*x'+g*yy p e b*y*y' < f*X p (some e)*x*x'+g*Y p (some e)*y*y' := by
  have pp : (1:ℚ)<p:=by exact_mod_cast hp.one_lt
  have fg : (k:ℚ)*g≤f:=by exact_mod_cast fk
  have g0 : (0:ℚ)<g:=by exact_mod_cast gu
  have kp : (0:ℚ)<k:=by exact_mod_cast ku
  have fm : (0:ℚ)<f := lt_of_lt_of_le (mul_pos kp g0) fg
  have xl : (1:ℚ)≤x*x' := one_le_mul_of_one_le_of_one_le x0 x1
  have ylo := mul_nonneg y0 y1
  cases b with
  | false =>
    have ysum : 1/((e:ℚ)+1)≤Y p (some e) := by
      have id:=y_factor hp e
      have big : (p:ℚ)^e ≤ σ 1 (p^e) := by
        exact_mod_cast (show p^e ≤ σ 1 (p^e) by rw [sigma_one_apply_prime_pow hp,Finset.sum_range_succ];omega)
      apply (div_le_iff₀ (by positivity : (0:ℚ)<(e:ℚ)+1)).mpr
      apply le_of_mul_le_mul_right (a:=(p:ℚ)^e) _ (by positivity)
      nlinarith only [id,big]
    have ylt := y_strict hp.one_lt (show 0<e from pe)
    have xstrict : 1<X p (some e) := by
      dsimp [X];apply lt_add_of_pos_right;apply _root_.div_pos _ (by linarith)
      exact sub_pos.mpr (ylt.trans_le (y_one hp.one_lt _))
    have minus : 0<(f:ℚ)*(X p (some e)-1)*(x*x') := by positivity
    have plus := mul_nonneg (mul_nonneg g0.le (sub_nonneg.mpr ysum)) ylo
    have xx0 : xx p e false=1 := by simp [xx,xn,den,show (e:ℚ)+1≠0 by positivity]
    have yy0 : yy p e false=1/((e:ℚ)+1) := by simp [yy,yn,den]
    rw [xx0,yy0]
    nlinarith only [minus,plus]
  | true =>
    let u:ℚ:=(p:ℚ)-1
    let d:ℚ:=1/(((e:ℚ)+1)*u^2*(p:ℚ)^e)
    have dp : 0<d := by dsimp [d,u];positivity
    have us : (0:ℚ)≤u:=by dsimp [u];linarith
    have gate : 4*u < (k:ℚ)*m := by
      have sc : (4:ℚ)*((p-1:ℕ):ℚ)<k*(m:ℚ) := by exact_mod_cast small rfl
      simpa [u,Nat.cast_sub hp.one_le] using sc
    have unc : u*(y*y')<(k:ℚ) := by
      apply lt_of_mul_lt_mul_right (a:=(m:ℚ)) _ (by positivity)
      nlinarith only [gate,mul_le_mul_of_nonneg_left cap us]
    have diff : 0<(f:ℚ)*x*x'-g*u*y*y' := by
      nlinarith only [mul_lt_mul_of_pos_left unc g0,mul_le_mul_of_nonneg_left xl fm.le,fg]
    have q:=OMA.ThreeMovingLocal245212.quotients hp (e:=e)
    change X p (some e)=xx p e true+d ∧ Y p (some e)=yy p e true-u*d at q
    rw [q.1,q.2]
    nlinarith only [mul_pos dp diff]

end OMA.TwoTallLocal245212

end

section

/- Cleared moments and the restriction on every retained prime. -/
namespace OMA.FixedRankGap245212
open Nat Finset OMA.Smooth245212 OMA.TwoTallLocal245212

structure Family (r : ℕ) where
  p : Fin r→ℕ
  e : Fin r→ℕ
  k : ℕ
  L : ℕ
  prime : ∀i,(p i).Prime
  positive : ∀i,0<e i
  kp : 8≤k
  longest : ∃i,e i+1=L
  cap : ∀i,e i+1≤L
  inj : p.Injective

variable {r : ℕ}

def exactX (c : Family r) (i : Fin r) := X (c.p i) (some (c.e i))
def exactY (c : Family r) (i : Fin r) := Y (c.p i) (some (c.e i))
def x' (c : Family r) (b : Fin r→Option Bool) (i : Fin r) := xx' (c.p i) (c.e i) (b i)
def y' (c : Family r) (b : Fin r→Option Bool) (i : Fin r) := yy' (c.p i) (c.e i) (b i)
def dust (c : Family r) (b : Fin r→Option Bool) := ∏i,Dn (c.p i) (c.e i) (b i)
def NX (c : Family r) (b : Fin r→Option Bool) := ∏i,Nx (c.p i) (c.e i) (b i)
def NY (c : Family r) (b : Fin r→Option Bool) := ∏i,Ny (c.p i) (c.e i) (b i)
def score (f g : ℕ) (x y : Fin r→ℚ) := (f:ℚ)*(∏i,x i)+(g:ℚ)*(∏i,y i)

theorem dust_pos (c : Family r) (b : Fin r→Option Bool) : 0<dust c b :=
  prod_pos (fun i _=>Dpos (c.prime i) _ _)

theorem clear (c : Family r) (b : Fin r→Option Bool) (f g : ℕ) :
    score f g (x' c b) (y' c b)*dust c b=(f*NX c b+g*NY c b:ℕ) := by
  have w : (∏i,x' c b i)*(dust c b:ℚ)=NX c b := by
    dsimp [dust,NX,x'];push_cast;rw [←prod_mul_distrib]
    exact prod_congr rfl (fun i _=>(moments (c.prime i) (c.e i) (b i)).1)
  have s : (∏i,y' c b i)*(dust c b:ℚ)=NY c b := by
    dsimp [dust,NY,y'];push_cast;rw [←prod_mul_distrib]
    exact prod_congr rfl (fun i _=>(moments (c.prime i) (c.e i) (b i)).2)
  dsimp [score];push_cast
  linear_combination (f:ℚ)*w+(g:ℚ)*s

private theorem largest {c : Family r} {b : Fin r→Option Bool} {f g l : ℕ} (frac : f+g=(c.k+1)*l)
    (unit : ∀i,¬c.p i∣l) (hit : (f+g)*dust c b=f*NX c b+g*NY c b) :
    ∀i,b i=some true → c.p i≤ max (c.k+1) c.L := by
  classical
  let s:=univ.filter (fun j=>b j=some true)
  intro i hi
  have im : i∈s:=mem_filter.mpr ⟨mem_univ _,hi⟩
  obtain ⟨j,jm,top⟩:=s.exists_max_image c.p ⟨i,im⟩
  have sh: b j=some true := (mem_filter.mp jm).2
  let q:=c.p j
  have pr:=c.prime j
  have dn : q∣NX c b := by
    apply dvd_trans (b:=Nx (c.p j) (c.e j) (b j)) _ (dvd_prod_of_mem (fun i=>Nx (c.p i) (c.e i) (b i)) (mem_univ j))
    simp [Nx,OMA.ThreeMovingLocal245212.xn,sh,q]
  have ds : q∣NY c b := by
    apply dvd_trans (b:=Ny (c.p j) (c.e j) (b j)) _ (dvd_prod_of_mem (fun i=>Ny (c.p i) (c.e i) (b i)) (mem_univ j))
    simp [Ny,OMA.ThreeMovingLocal245212.yn,sh,q]
  have total : q∣(f+g)*dust c b := hit ▸ dvd_add (dvd_mul_of_dvd_right dn f) (dvd_mul_of_dvd_right ds g)
  apply (top _ im).trans
  by_contra! no
  change max (c.k+1) c.L < q at no
  rw [frac] at total
  rcases pr.dvd_mul.mp total with h|h
  · rcases pr.dvd_mul.mp h with small|bad
    · exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) small
    · exact unit j bad
  · obtain ⟨i',_,v⟩:=(pr.prime.dvd_finsetProd_iff _).mp h
    have le0:=c.cap i'
    have absent := Nat.not_dvd_of_pos_of_lt (by omega : 0<c.e i'+1) (by omega : c.e i'+1<q)
    change q∣Dn (c.p i') (c.e i') (b i') at v
    cases which : b i' with
    | none =>
      rw [which] at v
      rcases pr.dvd_mul.mp v with hit|hit
      · exact absent hit
      have same:=c.inj ((prime_dvd_prime_iff_eq pr (c.prime i')).mp (pr.dvd_of_dvd_pow hit))
      exact (by rw [←same,sh] at which; contradiction)
    | some bit =>
      cases bit with
      | false => rw [which] at v;exact absent v
      | true =>
        have mt : i'∈s:=mem_filter.mpr ⟨mem_univ _,which⟩
        have sz:=top i' mt
        rw [which] at v
        rcases pr.dvd_mul.mp v with bad|bad
        · exact absent bad
        · exact Nat.not_dvd_of_pos_of_lt (by have:=(c.prime i').two_le;omega : 0<c.p i'-1)
            (by omega) (pr.dvd_of_dvd_pow bad)

theorem retained {c : Family r} {b : Fin r→Option Bool} {f g l : ℕ} (frac : f+g=(c.k+1)*l)
    (unit : ∀i,¬c.p i∣l) (hit : (f+g)*dust c b=f*NX c b+g*NY c b) :
    ∀i,b i=some true → c.p i≤ max (c.k+1) c.L := largest frac unit hit

end OMA.FixedRankGap245212

end

section

/- Cleared moments and the restriction on every retained prime. -/
namespace OMA.SingleMovingGap245212
open Nat Finset OMA.Smooth245212 OMA.TwoTallLocal245212

structure Family where
  p : Fin 3→ℕ
  e : Fin 3→ℕ
  k : ℕ
  L : ℕ
  prime : ∀i,(p i).Prime
  positive : ∀i,0<e i
  kp : 8≤k
  longest : ∃i,e i+1=L
  cap : ∀i,e i+1≤L
  inj : p.Injective

def exactX (c : Family) (i : Fin 3) := X (c.p i) (some (c.e i))
def exactY (c : Family) (i : Fin 3) := Y (c.p i) (some (c.e i))
def x' (c : Family) (b : Fin 3→Option Bool) (i : Fin 3) := xx' (c.p i) (c.e i) (b i)
def y' (c : Family) (b : Fin 3→Option Bool) (i : Fin 3) := yy' (c.p i) (c.e i) (b i)
def score (f g : ℕ) (x y : Fin 3→ℚ) := (f:ℚ)*(∏i,x i)+(g:ℚ)*(∏i,y i)

end OMA.SingleMovingGap245212

end

section

/- Every prefix of three signed, rounded local moments is separated if
its shortest length squared dominates its longest length relative to k. -/
namespace OMA.ThreeMovingGap245212
open Nat Finset OMA.Smooth245212 OMA.ThreeMovingLocal245212

structure Family where
  p : Fin 3→ℕ
  e : Fin 3→ℕ
  k : ℕ
  m : ℕ
  L : ℕ
  prime : ∀i,(p i).Prime
  positive : ∀i,0<e i
  kp : 0<k
  mp : 0 < m
  lengths : ∀i,m≤e i+1 ∧ e i+1≤L
  comparable : 4*max k L < k*m^2

end OMA.ThreeMovingGap245212

end

section

/- Integer size comparisons for the general complementary-exponent bound. -/
namespace OMA.ComplementarySize245212

/-- An elementary integer substitute for d log b ≤ b/2 when
b≥16(d+1)². -/
theorem absorb {b d : ℕ} (big : 16*(d+1)^2≤b) : b^(2*d)≤2^b := by
  let s := b.sqrt
  have sl : (4*(d+1)) ≤ s := Nat.le_sqrt'.mpr (by nlinarith only [big])
  have slo : s^2≤b := Nat.sqrt_le' b
  have shi : b<(s+1)^2 := Nat.lt_succ_sqrt' b
  have bas : b≤2^(2*s) := calc
    _ ≤ 2*s^2+1 := by
      nlinarith only [shi, Nat.mul_le_mul_left s (show 2 ≤ s by omega)]
    _ ≤ _ := Nat.two_mul_sq_add_one_le_two_pow_two_mul s
  calc
    _ ≤ (2^(2*s))^(2*d) := Nat.pow_le_pow_left bas _
    _ = _ := (pow_mul _ _ _).symm
    _ ≤ 2^b := Nat.pow_le_pow_right (by decide)
      (by nlinarith only [slo,Nat.mul_le_mul_left s sl])


end OMA.ComplementarySize245212

end

section

/- Integer growth estimates and an empty multiplicative interval for three bases. -/
namespace OMA.ThreeMovingScalar245212

-- The larger exponent covers substitution of the exact dyadic numerator.

end OMA.ThreeMovingScalar245212

end

section

/- An explicit uniform distance from a rational target to Euler products
of bounded length, provided none of their subproducts hits the target. -/
namespace OMA.CofactorEulerSeparation245212
open Finset Nat

end OMA.CofactorEulerSeparation245212

end

section

/- Congruences for complete dyadic blocks in the weighted geometric sum. -/
namespace OMA.DyadicBlocks245212
open Finset Nat

end OMA.DyadicBlocks245212

end

section

/- Limits of the weighted divisor factors on odd fourth powers have odd
numerators. Finite products of them stay uniformly away from two. -/
namespace OMA.SquareCompact245212
open Finset Filter Topology OMA.Smooth245212

def OddNum (x : ℚ) := ∃ A B : ℕ, Odd A ∧ 0<B ∧ x=(A:ℚ)/B

theorem mul {x y : ℚ} (hx : OddNum x) (hy : OddNum y) : OddNum (x*y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  obtain ⟨c,d,hc,hd,rfl⟩ := hy
  exact ⟨a*c,b*d,ha.mul hc,Nat.mul_pos hb hd,by push_cast; ring⟩

end OMA.SquareCompact245212

end

section

/- For a fixed positive exponent vector there are finitely many choices of
prime bases at which a fixed positive combination of the two divisor products
can equal a given number. The products decrease when bases increase. -/
namespace OMA.FixedExponents245212
open Finset OMA.Smooth245212

theorem x_avg {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    X p (some e)=(∑ j∈range (e+1),((e-j+1:ℕ):ℚ)*(p:ℚ)⁻¹^j)/((e:ℚ)+1) := by
  have xf := x_factor hp e
  rw [w_pow hp] at xf
  push_cast at xf
  have nz : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  apply (eq_div_iff (by positivity)).2
  apply mul_right_cancel₀ (pow_ne_zero e nz)
  rw [mul_assoc,xf,sum_mul]
  rw [←sum_range_reflect (fun j => (p:ℚ)^j*((j:ℚ)+1)) (e+1)]
  refine sum_congr rfl fun j hj => ?_
  have h : j≤e := by have := mem_range.mp hj; omega
  have h' : e+1-1-j=e-j := by omega
  rw [h',Nat.cast_add,Nat.cast_one]
  have add : j+(e-j)=e := by omega
  have cancel : (p:ℚ)⁻¹^j*(p:ℚ)^e=(p:ℚ)^(e-j) := by
    calc
      _ = (p:ℚ)⁻¹^j*((p:ℚ)^j*(p:ℚ)^(e-j)) := by rw [←pow_add,add]
      _ = _ := by rw [inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ nz),one_mul]
  rw [mul_assoc,cancel,mul_comm]

end OMA.FixedExponents245212

end

section

/- Exact power of two in a weighted sum of divisors of an odd prime power. -/
namespace OMA.WeightVal245212
open Finset OMA.Smooth245212 OMA.DyadicBlocks245212
open scoped ArithmeticFunction.sigma

abbrev val (n : ℕ) := n.factorization 2

end OMA.WeightVal245212

end

section

/- A cofactor whose prime-power denominator survives in the weighted
moment forces another bounded prime and exponent in any fixed-rank extension. -/
namespace OMA.CohortAtom245212
open Nat Finset Filter Topology OMA.Smooth245212 OMA.SquareCompact245212
open scoped ArithmeticFunction.sigma

private def UnitNum (r : ℕ) (x : ℚ) := ∃ U V : ℕ, r.Coprime U ∧ 0<V ∧ x=(U:ℚ)/V

private theorem mul {r : ℕ} {x y : ℚ} (ux : UnitNum r x) (uy : UnitNum r y) : UnitNum r (x*y) := by
  obtain ⟨A,B,ca,hb,rfl⟩ := ux
  obtain ⟨U,V,cu,hv,rfl⟩ := uy
  exact ⟨A*U,B*V,ca.mul_right cu,Nat.mul_pos hb hv,by push_cast; ring⟩

private theorem cap {r p : ℕ} (pr : p.Prime) (cop : r.Coprime p) : UnitNum r (X p none) := by
  refine ⟨p,p-1,cop,by have := pr.one_lt; omega,?_⟩
  have pp : (1:ℚ)<p := by exact_mod_cast pr.one_lt
  simp only [X,Y,sub_zero,Nat.cast_sub pr.one_le,Nat.cast_one]
  field_simp [show (p:ℚ)-1≠0 by linarith]; ring

end OMA.CohortAtom245212

end

section

/- A fixed-rank family with no cross divisibility between its prime
bases and its exponent lengths is finite. The induction absorbs one
bounded prime power into the cofactor. -/
namespace OMA.CofactorCrossCount245212
open Finset Nat OMA.Smooth245212
open scoped ArithmeticFunction.sigma

structure Admissible {K : ℕ} (T : ℕ) (p e : Fin K→ℕ) : Prop where
  prime (i) : (p i).Prime
  odd (i) : Odd (p i)
  positive (i) : 0<e i
  distinct : Function.Injective p
  avoid (i) : ¬p i∣2*T
  cross (i j) : i≠j → ¬p i∣e j+1

end OMA.CofactorCrossCount245212

end

section

/- Finite original A245212 solutions of bounded odd-prime rank
when no odd prime divides another exponent length or the divisor count
of the fixed cofactor. -/
namespace OMA.CofactorCrossOriginal245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.CofactorCrossCount245212
open scoped ArithmeticFunction.sigma

theorem sigma_bound {h : ℕ} (pos : 0<h) : σ 1 h≤h*σ 0 h := by
  rw [sigma_one_apply,sigma_zero_apply,mul_comm]
  simpa using (sum_le_card_nsmul h.divisors (fun d : ℕ=>d) h (fun d hd=>
    Nat.le_of_dvd pos (Nat.mem_divisors.mp hd).1))

theorem normalized_extension {ι : Type*} [Fintype ι] {h : ℕ} {p e : ι→ℕ} (hh : 0<h) (pr : ∀i,(p i).Prime)
    (unique : Function.Injective p) (cop : ∀i,h.Coprime (p i))
    (eqn : OeisA245212.a (h*total p e)=(σ 1 (h*total p e):ℤ)) :
    ((W h:ℚ)/(h*σ 0 h:ℕ))*(∏i,X (p i) (some (e i)))+
      ((σ 1 h:ℚ)/(h*σ 0 h:ℕ))*(∏i,Y (p i) (some (e i)))=2 := by
  classical
  let z (i : ι):=p i^e i
  have pair : (↑(univ : Finset ι) : Set ι).Pairwise (fun i j=>(z i).Coprime (z j)) := by
    intro i _ j _ different
    exact (((coprime_primes (pr i) (pr j)).mpr (fun same=>different (unique same))).pow_left _).pow_right _
  have hc : h.Coprime (total p e) := coprime_prod_right_iff.mpr (fun i _=>(cop i).pow_right _)
  have nz : total p e≠0 := prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (pr i).ne_zero)
  have bal:=OMA.Abundance245212.balance (mul_ne_zero hh.ne' nz) eqn
  rw [w_mult.map_mul_of_coprime hc,isMultiplicative_sigma.map_mul_of_coprime hc,
    isMultiplicative_sigma.map_mul_of_coprime hc] at bal
  have wp:=IsMultiplicative.map_prod z w_mult univ pair
  have sp:=IsMultiplicative.map_prod z (isMultiplicative_sigma (k:=1)) univ pair
  have tp:=IsMultiplicative.map_prod z (isMultiplicative_sigma (k:=0)) univ pair
  change W (total p e)=_ at wp
  change σ 1 (total p e)=_ at sp
  change σ 0 (total p e)=_ at tp
  simp only [z,sigma_zero_apply_prime_pow (pr _)] at tp
  let mass : ℚ:=∏ i,(((e i:ℕ):ℚ)+1)*(p i:ℚ)^e i
  have tax : mass = (total p e:ℚ)*(σ 0 (total p e):ℚ) := by
    rw [tp,total];push_cast;dsimp [mass];rw [prod_mul_distrib];ring
  have positive : 0 < mass := by
    apply prod_pos
    intro i _
    have := (pr i).pos
    positivity
  have wprod : (∏ i,X (p i) (some (e i)))*mass=(W (total p e):ℚ) := by
    rw [wp,←prod_mul_distrib];push_cast
    exact prod_congr rfl (fun i _=>x_factor (pr i) (e i))
  have sprod : (∏ i,Y (p i) (some (e i)))*mass=(σ 1 (total p e):ℚ) := by
    rw [sp,←prod_mul_distrib];push_cast
    exact prod_congr rfl (fun i _=>y_factor (pr i) (e i))
  have D : 0<h*σ 0 h := Nat.mul_pos hh (sigma_pos 0 h hh.ne')
  have rat:=congrArg ((↑):ℕ→ℚ) bal
  push_cast at rat
  apply mul_right_cancel₀ (b:=mass) positive.ne'
  rw [add_mul,mul_assoc,mul_assoc,wprod,sprod,tax]
  field_simp [show ((h*σ 0 h:ℕ):ℚ)≠0 by exact_mod_cast D.ne']
  push_cast
  linear_combination rat

end OMA.CofactorCrossOriginal245212

end

section

/- An explicit whole-prime-power bound in the nonresonant case.
Replace large bases by 1 and small bases with large exponents by their
Euler limits. The explicitly separated subproduct cannot approximate a
solution this closely. -/
namespace OMA.CofactorEffectiveAtom245212
open Finset Nat OMA.Smooth245212 OMA.CofactorEulerSeparation245212

theorem product_error {ι : Type*} [DecidableEq ι] (s : Finset ι) (x z : ι→ℚ)
    {w : ℚ} (wp : 0≤w) (bounds : ∀i∈s,0≤x i ∧ x i≤2 ∧ 0≤z i ∧ z i≤2 ∧ |x i-z i|≤w) :
    |(∏i∈s,x i)-(∏i∈s,z i)| ≤ s.card*(2:ℚ)^s.card*w := by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s fresh ih=>
    let X:=∏j∈s,x j
    let Z:=∏j∈s,z j
    have b:=bounds i (mem_insert_self ..)
    have bs (j) (hj:j∈s):=bounds j (mem_insert_of_mem hj)
    have z0 : 0≤Z:=prod_nonneg (fun j hj=>(bs j hj).2.2.1)
    have z2 : Z≤(2:ℚ)^s.card := by
      simpa [Z] using prod_le_prod (fun j hj=>(bs j hj).2.2.1) (fun j hj=>(bs j hj).2.2.2.1)
    have old:=ih bs
    change |X-Z|≤_ at old
    rw [prod_insert fresh,prod_insert fresh,card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one,pow_succ]
    change |x i*X-z i*Z|≤_
    have tri:=abs_add_le (x i*(X-Z)) ((x i-z i)*Z)
    rw [show x i*(X-Z)+(x i-z i)*Z=x i*X-z i*Z by ring,abs_mul,abs_of_nonneg b.1,
      abs_mul,abs_of_nonneg z0] at tri
    have l:=mul_le_mul b.2.1 old (abs_nonneg _) (by decide : (0:ℚ)≤2)
    have r:=mul_le_mul b.2.2.2.2 z2 z0 wp
    nlinarith only [tri,l,r,mul_nonneg (pow_nonneg (by decide : (0:ℚ)≤2) s.card) wp]

end OMA.CofactorEffectiveAtom245212

end

section

/- An upper bound on the power of two in terms of each odd prime divisor. -/
namespace OMA.DyadicLeast245212
open Finset Nat ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma
open OMA.FixedExponents245212 (x_avg)

def term (p e : ℕ) : ℚ := (e:ℚ)/(((e:ℚ)+1)*p)

theorem x_two_terms {p e : ℕ} (hp : p.Prime) (he : 0<e) :
    1+term p e ≤ X p (some e) := by
  rw [OMA.FixedExponents245212.x_avg hp]
  apply (le_div_iff₀ (by positivity)).mpr
  let z (i : ℕ) := ((e-i+1:ℕ):ℚ)*(p:ℚ)⁻¹^i
  have sub : range 2⊆range (e+1) := range_subset_range.mpr (by omega)
  have b := sum_le_sum_of_subset_of_nonneg (f:=z) sub (fun _ _ _ => by dsimp [z]; positivity)
  refine le_trans ?_ b
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one,z,Nat.sub_zero,
    Nat.cast_add,Nat.cast_one,Nat.cast_sub (show 1≤e by omega)]
  have pp : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  unfold term
  field_simp
  ring_nf
  exact le_rfl





end OMA.DyadicLeast245212

end

section

/- Absolute bounds for the shortest of three moving odd prime exponents
if the longest is not too large. The dyadic exponent is unrestricted. -/
namespace OMA.ThreeMovingOriginal245212
open Nat Finset ArithmeticFunction OMA.ThreeMovingGap245212 OMA.ThreeMovingScalar245212
open OMA.Smooth245212 (total W)
open scoped ArithmeticFunction.sigma
open OMA.ComplementaryLocal245212 (binary)

def F (k : ℕ) := 1+k*2^(k+1)
def G (k : ℕ) := 2^(k+1)-1

end OMA.ThreeMovingOriginal245212

end

section

/- A negative contribution when a retained coordinate returns to its true
moment is dominated by the deficit of the dyadic linearization. -/
namespace OMA.SingleMovingLoss245212
open Nat Finset OMA.Smooth245212 OMA.TwoTallLocal245212 OMA.SingleMovingGap245212
open OMA.ThreeMovingLocal245212 (xx yy)
open OMA.ThreeMovingLocal245212 (quotients)
open OMA.DyadicLeast245212 (x_two_terms)

theorem single_lb {p e : ℕ} (hp : p.Prime) (he : 0<e) :
    1≤(2*(p:ℚ))*(X p (some e)-1) := by
  have r:=OMA.DyadicLeast245212.x_two_terms hp he
  change 1+(e:ℚ)/((e+1)*p)≤_ at r
  have z : 0<((e:ℚ)+1)*p := by have:=hp.pos;positivity
  have z' := (div_le_iff₀ z).mp (by linarith only [r] : (e:ℚ)/((e+1)*p)≤X p (some e)-1)
  have q : (1:ℚ)≤e:=by exact_mod_cast he
  by_contra! bad
  have mul:=mul_lt_mul_of_pos_right bad (by positivity : 0<(e:ℚ)+1)
  nlinarith only [z',q,mul]

theorem scalar {k p e : ℕ} (hk : 8≤k) (kp : k+1<p) (len : p≤e+1) :
    8*p*(2^(k+1)-1)≤p^e := by
  have k4 : 4≤k:=by omega
  have c : 16≤2^k := (by decide : 16≤2^4).trans (Nat.pow_le_pow_right (by decide) k4)
  have ep : k+1≤e:=by omega
  calc
    _ ≤ 8*p*(2^(k+1)) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = p*(2^k*16) := by rw [pow_succ];ring
    _ ≤ p*(2^k*2^k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c)
    _ = p*(2*2)^k := by rw [mul_pow]
    _ ≤ p*p^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = p^(k+1) := (pow_succ' ..).symm
    _ ≤ p^e := Nat.pow_le_pow_right (by omega) ep

/-- Returns a coordinate from any of the three proxy choices. The comparison
tests u*y*y' against k, keeping the product of the *other* ordinary factors. -/
theorem restore {p e k : ℕ} (hp : p.Prime) (ep : 0<e) (kp : 0<k) (mode : Option Bool)
    (x x' y y' allowance : ℚ) (xp : 1≤x) (xp' : 1≤x') (yp : 0≤y) (yp' : 0≤y')
    (yl : y*y'≤1) (dl : 0≤allowance)
    (bad : mode=some true → (k:ℚ)<((p:ℚ)-1)*(y*y') → 1/(p:ℚ)^e≤allowance) :
    (k:ℚ)*xx' p e mode*x*x'+yy' p e mode*y*y' ≤
    (k:ℚ)*X p (some e)*x*x'+Y p (some e)*y*y'+allowance := by
  cases mode with
  | none=> dsimp [xx',yy'];linarith
  | some t=>
    cases t with
    | false=>
      have v:=OMA.TwoTallLocal245212.move hp ep (by decide : 0 < (1:ℕ)) kp (by decide : 0<(1:ℕ))
        (le_refl (k*1)) false (by simp) x x' y y' xp xp' yp yp' (by norm_num;linarith)
      dsimp [xx',yy'];push_cast at v;linarith only [v,dl]
    | true=>
      let u:ℚ:=(p:ℚ)-1
      let H:ℚ:=(e:ℚ)+1
      let d:ℚ:=1/(H*u^2*(p:ℚ)^e)
      have u1 : 1≤u:=by dsimp [u];have z:=(by exact_mod_cast hp.two_le : (2:ℚ)≤p);linarith
      have h1 : 1≤H:=by dsimp [H];have z:=Nat.cast_nonneg (α:=ℚ) e;linarith
      have po : (0:ℚ)<(p:ℚ)^e:=pow_pos (by exact_mod_cast hp.pos) _
      have dpos : 0<d:=by dsimp [d];positivity
      have vk : 0≤(k:ℚ)*(x*x'):=mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
      have xy : 1≤x*x':=one_le_mul_of_one_le_of_one_le xp xp'
      have m:=OMA.ThreeMovingLocal245212.quotients hp (e:=e)
      change X p (some e)=xx p e true+d ∧ Y p (some e)=yy p e true-u*d at m
      change _*xx p e true*x*x'+yy p e true*y*y'≤_
      rw [m.1,m.2]
      by_cases good : u*(y*y')≤k
      · have more:=(mul_le_mul_of_nonneg_left xy (Nat.cast_nonneg (α:=ℚ) k))
        have dif : 0≤(k:ℚ)*x*x'-u*(y*y'):=by linarith [good,more]
        nlinarith only [mul_nonneg dpos.le dif,dl]
      · have limit:=bad rfl (lt_of_not_ge good)
        have ud : u*d=1/((H*u)*(p:ℚ)^e) := by dsimp [d];field_simp
        have abd : u*d≤1/(p:ℚ)^e := by
          rw [ud]
          exact one_div_le_one_div_of_le po (le_mul_of_one_le_left po.le (one_le_mul_of_one_le_of_one_le h1 u1))
        have loss:=mul_le_mul_of_nonneg_left yl (mul_nonneg (by linarith : 0≤u) dpos.le)
        nlinarith only [loss,abd,limit,mul_nonneg dpos.le vk]

end OMA.SingleMovingLoss245212

end

section

/- The actual dyadic deficit exceeds the total possible loss caused by
all risky rounded coordinates, without any comparability assumption. -/
namespace OMA.SingleMovingProxy245212
open Nat Finset OMA.SingleMovingGap245212 OMA.TwoTallLocal245212
open OMA.ThreeMovingOriginal245212 (G)
def deficit (c : Family) : ℚ := (c.k:ℚ)+1-score c.k 1 (exactX c) (exactY c)

theorem lower (c : Family) (link : deficit c*(G c.k:ℕ)=((c.k:ℚ)+1)*((∏i,exactX c i)-1)) (i) :
    1≤(2*(c.p i:ℚ))*(G c.k)*(deficit c) := by
  have xb j : 1≤exactX c j:=(ranges (c.prime j) (c.positive j) none).1
  have xi : exactX c i≤∏j,exactX c j := by
    rw [←prod_erase_mul (univ : Finset (Fin 3)) (exactX c) (mem_univ i)]
    exact le_mul_of_one_le_left (zero_le_one.trans (xb _)) (one_le_prod (fun j _=>xb j))
  have localBound:=OMA.SingleMovingLoss245212.single_lb (c.prime i) (c.positive i)
  change 1≤(2*(c.p i:ℚ))*(exactX c i-1) at localBound
  have xm : 0≤(∏j,exactX c j)-1:=by linarith only [xi,xb i]
  have more:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) c.k) xm
  have cc : 0≤2*(c.p i:ℚ):=by positivity
  nlinarith only [localBound,mul_le_mul_of_nonneg_left xi cc,mul_nonneg cc more,
    congrArg (fun z:ℚ=>2*(c.p i:ℚ)*z) link]

theorem positive (c : Family) (link : deficit c*(G c.k:ℕ)=((c.k:ℚ)+1)*((∏i,exactX c i)-1)) : 0<deficit c := by
  have h:=lower c link 0
  by_contra! n
  have t:=mul_nonpos_of_nonneg_of_nonpos (show 0≤2*(c.p 0:ℚ)*(G c.k:ℕ) by positivity) n
  linarith

end OMA.SingleMovingProxy245212

end

section

/- Integer growth estimates and an empty multiplicative interval for three bases and the third prime power. -/
namespace OMA.TwoTallScalar245212

def budget := 16^5

def base (k L : ℕ) := 128*(k+2)*(L+1)

-- The larger exponent covers substitution of the exact dyadic numerator.
def degree := (budget+4)*budget

end OMA.TwoTallScalar245212

end

section

/- Uniform integer separation for a finite list of odd prime powers. -/
namespace OMA.FixedRankStep245212
open Nat Finset OMA.TwoTallLocal245212 OMA.ThreeMovingLocal245212 OMA.FixedRankGap245212
open OMA.CofactorEffectiveAtom245212 (product_error)
variable {r : ℕ}

def cut (r x j : ℕ) := x^((3*r+4)^j)
def degree (r : ℕ) := (3*r+4)^(2*r+1)

theorem cut_succ (r x j : ℕ) : cut r x (j+1)=(cut r x j)^(3*r+4) := by
  simp only [cut,pow_succ (3*r+4),←pow_mul]

theorem cut_mono (r : ℕ) {x : ℕ} (hx : 1≤x) : Monotone (cut r x) :=
  fun _ _ z=>Nat.pow_le_pow_right hx (Nat.pow_le_pow_right (by omega) z)

theorem empty_band (x : ℕ) (hx : 1≤x) (p : Fin r ⊕ Fin r →ℕ) :
    ∃j : Fin (2*r+1),∀i, p i ≤ cut r x j.val ∨ cut r x (j.val+1) < p i := by
  by_contra! no
  choose f above below using no
  have inj:Function.Injective f := by
    intro j k eqn
    rcases lt_trichotomy j k with lt|eq|gt
    · have h := cut_mono r hx (show j.val+1≤k.val from lt)
      have impossible:=(below j).trans h
      rw [eqn] at impossible
      exact False.elim ((above k).not_ge impossible)
    · exact eq
    · have h := cut_mono r hx (show k.val+1≤j.val from gt)
      have impossible:=(below k).trans h
      rw [←eqn] at impossible
      exact False.elim ((above j).not_ge impossible)
  have h:=Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin,Fintype.card_sum] at h
  omega

theorem integer_gap (c : Family r) (bits : Fin r→Option Bool) (f g : ℕ)
    (different : (f+g)*dust c bits ≠ f*NX c bits+g*NY c bits) :
    (1:ℚ)≤|score f g (x' c bits) (y' c bits)-(f+g:ℕ)| * dust c bits := by
  let B:=dust c bits
  let T:=f*NX c bits+g*NY c bits
  let L:ℤ:=(T:ℤ)-((f+g)*B:ℕ)
  have nz : L≠0 := fun h => different (by exact_mod_cast (sub_eq_zero.mp h).symm)
  have la : (1:ℤ)≤|L| := by have:=abs_pos.mpr nz;omega
  have raw : (1:ℚ)≤|(T:ℚ)-((f+g)*B:ℕ)| := by dsimp [L] at la;exact_mod_cast la
  have ab:=congrArg (fun w:ℚ=>|w|) (show (score f g (x' c bits) (y' c bits)-(f+g:ℕ))*B =
      (T:ℚ)-((f+g)*B:ℕ) by rw [sub_mul];push_cast;rw [show score f g (x' c bits) (y' c bits)*B=(T:ℚ) from clear ..])
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg B : (0:ℚ)≤B)] at ab
  exact ab.trans_ge raw

theorem difference (c : Family r) (b : Fin r→Option Bool) (f g N : ℕ) (n0 : 0<N)
    (space : ∀ i t, b i=some t → N ≤ (if t then (c.p i)^(c.e i) else c.p i)) :
    |score f g (x' c b) (y' c b)-score f g (exactX c) (exactY c)|≤(2*r*2^r:ℕ)*((f:ℚ)+g)/N := by
  have bp i := ranges (c.prime i) (c.positive i) (b i)
  have ex i := ranges (c.prime i) (c.positive i) none
  have er (i) : |exactX c i-x' c b i|≤2/(N:ℚ) ∧ |exactY c i-y' c b i|≤2/(N:ℚ) := by
    cases h:b i with
    | none=>simp [exactX,x',exactY,y',h,xx',yy'];positivity
    | some t=>simpa [exactX,x',exactY,y',h,xx',yy'] using error (c.prime i) (c.positive i) n0 t (space i t h)
  have eps : (0:ℚ)≤2/N := by positivity
  have one i : 2/((c.e i:ℚ)+1)≤2 := div_le_self (by decide) (by have:=Nat.cast_nonneg (α:=ℚ) (c.e i);linarith)
  have x:=OMA.CofactorEffectiveAtom245212.product_error (univ:Finset (Fin r)) (exactX c) (x' c b) eps
    (fun i _=>⟨zero_le_one.trans (ex i).1,(ex i).2.1,zero_le_one.trans (bp i).1,(bp i).2.1,(er i).1⟩)
  have y:=OMA.CofactorEffectiveAtom245212.product_error (univ:Finset (Fin r)) (exactY c) (y' c b) eps
    (fun i _=>⟨(ex i).2.2.1,(ex i).2.2.2.trans (one i),(bp i).2.2.1,(bp i).2.2.2.trans (one i),(er i).2⟩)
  have cards : (univ:Finset (Fin r)).card=r:=Finset.card_fin _
  rw [cards] at x y
  change |(∏i,exactX c i)-(∏i,x' c b i)| ≤ (r:ℚ)*2^r*(2/N) at x
  change |(∏i,exactY c i)-(∏i,y' c b i)| ≤ (r:ℚ)*2^r*(2/N) at y
  dsimp [score]
  rw [abs_sub_comm]
  calc
    _ = |(f:ℚ)*((∏i,exactX c i)-∏i,x' c b i)+(g:ℚ)*((∏i,exactY c i)-∏i,y' c b i)| := by congr 1;ring
    _ ≤ _ := (abs_add_le ..).trans (by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg f : (0:ℚ)≤f),abs_mul,
        abs_of_nonneg (Nat.cast_nonneg g : (0:ℚ)≤g)]
      push_cast
      simp only [div_eq_mul_inv] at x y ⊢
      nlinarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg f : (0:ℚ)≤f),
        mul_le_mul_of_nonneg_left y (Nat.cast_nonneg g : (0:ℚ)≤g)])

theorem contradiction (c : Family r) (f g x : ℕ) (big : 128≤x) (cf : f+g≤x) (cl : c.L≤x) (errorCap : 2*r*2^r≤x)
    (separated : ∀ b, (f+g)*dust c b ≠ f*NX c b+g*NY c b)
    (close : |score f g (exactX c) (exactY c)-(f+g:ℕ)| ≤ 1/((x^(degree r):ℕ):ℚ)) : False := by
  let point : Fin r ⊕ Fin r → ℕ := Sum.elim c.p (fun i=>c.p i^c.e i)
  obtain ⟨j,band⟩:=empty_band x (by omega) point
  have bp (i:Fin r) := band (Sum.inl i)
  have bd (i:Fin r) := band (Sum.inr i)
  let Q:=cut r x j.val
  let N:=cut r x (j.val+1)
  let b (i:Fin r) : Option Bool := if c.p i^c.e i≤Q then none else some (decide (c.p i≤Q))
  have next : N=Q^(3*r+4) := cut_succ ..
  have xQ : x≤Q := by
    have old:=cut_mono r (show 1≤x by omega) (Nat.zero_le j.val)
    simpa [cut,Q] using old
  have np : 0<N := by rw [next];exact pow_pos (by omega) _
  have nb : N≤x^(degree r):=cut_mono r (by omega) (show j.val+1≤2*r+1 by omega)
  have space (i) (t:Bool) (mode:b i=some t) : N ≤ (if t then c.p i^c.e i else c.p i) := by
    dsimp [b] at mode
    split at mode
    next=>contradiction
    next off=>
      obtain rfl:=Option.some.inj mode
      by_cases lo : c.p i≤Q
      · simp [lo]
        exact ((bd i).resolve_left off).le
      · simp [lo]
        exact ((bp i).resolve_left lo).le
  have ds : dust c b≤Q^(3*r) := by
    have per i : Dn (c.p i) (c.e i) (b i)≤Q^3 := by
      have el := (c.cap i).trans (cl.trans xQ)
      by_cases exactMode : c.p i^c.e i≤Q
      · rw [show b i=none from if_pos exactMode]
        change (c.e i+1)*(c.p i^c.e i)≤Q^3
        exact
          (Nat.mul_le_mul el exactMode).trans (show Q*Q≤Q^3 by rw [←sq];exact Nat.pow_le_pow_right (by omega) (by decide))
      · by_cases keep:c.p i≤Q
        · simpa [b,exactMode,keep,Dn,den] using
            (Nat.mul_le_mul el (Nat.pow_le_pow_left (show c.p i-1≤Q by omega) 2)).trans_eq (by ring : Q*Q^2=Q^3)
        · simpa [b,exactMode,keep,Dn,den] using el.trans (Nat.le_self_pow (by decide : 3≠0) Q)
    dsimp [dust]
    exact (prod_le_prod' (fun i _=>per i)).trans_eq (by simp [←pow_mul])
  have nz:=separated b
  have iga:=integer_gap c b f g nz
  let orig:=score f g (exactX c) (exactY c)
  let approx:=score f g (x' c b) (y' c b)
  let W:ℚ:=(f+g:ℕ)
  have lite : |orig-W|≤1/(N:ℚ) := close.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast nb))
  have diff:=difference c b f g N np space
  change |approx-orig|≤_ at diff
  change (1:ℚ)≤|approx-W| * dust c b at iga
  have err : |approx-W| * (N:ℚ)≤(2*r*2^r:ℕ)*((f:ℚ)+g)+1 := by
    have t:=abs_sub_le approx orig W
    have wn : (0:ℚ)<N:=by exact_mod_cast np
    nlinarith only [mul_le_mul_of_nonneg_right t wn.le,(le_div_iff₀ wn).mp diff,(le_div_iff₀ wn).mp lite]
  have sep : N≤((2*r*2^r)*(f+g)+1)*dust c b := by
    have z : (N:ℚ)≤((2*r*2^r:ℕ)*((f:ℚ)+g)+1)*dust c b := by
      nlinarith only [mul_le_mul_of_nonneg_right iga (Nat.cast_nonneg N : (0:ℚ)≤N),
        mul_le_mul_of_nonneg_right err (Nat.cast_nonneg (dust c b) : (0:ℚ)≤_)]
    exact_mod_cast z
  have qr : 128≤Q:=big.trans xQ
  have cfq : f+g≤Q:=cf.trans xQ
  have rate : 2*r*2^r≤Q := errorCap.trans xQ
  have cf' : (2*r*2^r)*(f+g)+1<Q^3 := by
    have m:=Nat.mul_le_mul rate cfq
    have grow:=Nat.mul_le_mul_left (Q*Q) (show 2≤Q by omega)
    nlinarith only [m,grow,qr,Nat.mul_self_le_mul_self (show 2≤Q by omega)]
  have bad : N < Q^(3+3*r) := sep.trans_lt ((Nat.mul_lt_mul_of_lt_of_le cf' ds
    (pow_pos (by omega) _)).trans_eq (by rw [pow_add]))
  have natural : Q^(3+3*r)≤N:=next ▸ Nat.pow_le_pow_right (by omega) (by omega)
  omega

end OMA.FixedRankStep245212

end

section

/- A polynomial-width empty interval producing an exact mixed equality at any rank. -/
namespace OMA.FixedModeWitness245212
open Nat Finset OMA.TwoTallLocal245212 OMA.ThreeMovingLocal245212 OMA.FixedRankGap245212 OMA.FixedRankStep245212
open OMA.FixedRankStep245212 (integer_gap)
open OMA.FixedRankStep245212 (difference)
variable {r : ℕ}

theorem witness (c : Family r) (f g x : ℕ) (big : 128≤x) (cf : f+g≤x) (cl : c.L≤x) (errorCap : 2*r*2^r≤x)
    (actual : score f g (exactX c) (exactY c)=(f+g:ℕ)) :
    ∃ (b : Fin r→Option Bool) (Q : ℕ), x≤Q ∧ Q≤x^(degree r) ∧
      (∀i,b i=if c.p i^c.e i≤Q then none else some (decide (c.p i≤Q))) ∧
      (f+g)*dust c b=f*NX c b+g*NY c b := by
  have close : |score f g (exactX c) (exactY c)-(f+g:ℕ)| ≤ 1/((x^(degree r):ℕ):ℚ):=by
    rw [actual,sub_self,abs_zero];positivity
  let point : Fin r ⊕ Fin r → ℕ := Sum.elim c.p (fun i=>c.p i^c.e i)
  obtain ⟨j,band⟩:=empty_band x (by omega) point
  have bp (i:Fin r) := band (Sum.inl i)
  have bd (i:Fin r) := band (Sum.inr i)
  let Q:=cut r x j.val
  let N:=cut r x (j.val+1)
  let b (i:Fin r) : Option Bool := if c.p i^c.e i≤Q then none else some (decide (c.p i≤Q))
  have next : N=Q^(3*r+4) := cut_succ ..
  have xQ : x≤Q := by
    have old:=cut_mono r (show 1≤x by omega) (Nat.zero_le j.val)
    simpa [cut,Q] using old
  have np : 0<N := by rw [next];exact pow_pos (by omega) _
  have nb : N≤x^(degree r):=cut_mono r (by omega) (show j.val+1≤2*r+1 by omega)
  have space (i) (t:Bool) (mode:b i=some t) : N ≤ (if t then c.p i^c.e i else c.p i) := by
    dsimp [b] at mode
    split at mode
    next=>contradiction
    next off=>
      obtain rfl:=Option.some.inj mode
      by_cases lo : c.p i≤Q
      · simp [lo]
        exact ((bd i).resolve_left off).le
      · simp [lo]
        exact ((bp i).resolve_left lo).le
  have ds : dust c b≤Q^(3*r) := by
    have per i : Dn (c.p i) (c.e i) (b i)≤Q^3 := by
      have el := (c.cap i).trans (cl.trans xQ)
      by_cases exactMode : c.p i^c.e i≤Q
      · rw [show b i=none from if_pos exactMode]
        change (c.e i+1)*(c.p i^c.e i)≤Q^3
        exact
          (Nat.mul_le_mul el exactMode).trans (show Q*Q≤Q^3 by rw [←sq];exact Nat.pow_le_pow_right (by omega) (by decide))
      · by_cases keep:c.p i≤Q
        · simpa [b,exactMode,keep,Dn,den] using
            (Nat.mul_le_mul el (Nat.pow_le_pow_left (show c.p i-1≤Q by omega) 2)).trans_eq (by ring : Q*Q^2=Q^3)
        · simpa [b,exactMode,keep,Dn,den] using el.trans (Nat.le_self_pow (by decide : 3≠0) Q)
    dsimp [dust]
    exact (prod_le_prod' (fun i _=>per i)).trans_eq (by simp [←pow_mul])
  have below:=cut_mono r (show 1≤x by omega) (show j.val≤2*r+1 by omega)
  refine ⟨b,Q,xQ,below,fun _=>rfl,?_⟩
  by_contra nz
  have iga:=OMA.FixedRankStep245212.integer_gap c b f g nz
  let orig:=score f g (exactX c) (exactY c)
  let approx:=score f g (x' c b) (y' c b)
  let W:ℚ:=(f+g:ℕ)
  have lite : |orig-W|≤1/(N:ℚ) := close.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast nb))
  have diff:=OMA.FixedRankStep245212.difference c b f g N np space
  change |approx-orig|≤_ at diff
  change (1:ℚ)≤|approx-W| * dust c b at iga
  have err : |approx-W| * (N:ℚ)≤(2*r*2^r:ℕ)*((f:ℚ)+g)+1 := by
    have t:=abs_sub_le approx orig W
    have wn : (0:ℚ)<N:=by exact_mod_cast np
    nlinarith only [mul_le_mul_of_nonneg_right t wn.le,(le_div_iff₀ wn).mp diff,(le_div_iff₀ wn).mp lite]
  have sep : N≤((2*r*2^r)*(f+g)+1)*dust c b := by
    have z : (N:ℚ)≤((2*r*2^r:ℕ)*((f:ℚ)+g)+1)*dust c b := by
      nlinarith only [mul_le_mul_of_nonneg_right iga (Nat.cast_nonneg N : (0:ℚ)≤N),
        mul_le_mul_of_nonneg_right err (Nat.cast_nonneg (dust c b) : (0:ℚ)≤_)]
    exact_mod_cast z
  have qr : 128≤Q:=big.trans xQ
  have cfq : f+g≤Q:=cf.trans xQ
  have rate : 2*r*2^r≤Q := errorCap.trans xQ
  have cf' : (2*r*2^r)*(f+g)+1<Q^3 := by
    have m:=Nat.mul_le_mul rate cfq
    have grow:=Nat.mul_le_mul_left (Q*Q) (show 2≤Q by omega)
    nlinarith only [m,grow,qr,Nat.mul_self_le_mul_self (show 2≤Q by omega)]
  have bad : N < Q^(3+3*r) := sep.trans_lt ((Nat.mul_lt_mul_of_lt_of_le cf' ds
    (pow_pos (by omega) _)).trans_eq (by rw [pow_add]))
  have natural : Q^(3+3*r)≤N:=next ▸ Nat.pow_le_pow_right (by omega) (by omega)
  omega

end OMA.FixedModeWitness245212

end

section

/- Explicit polynomial control on the dyadic prime power in terms of
the largest odd exponent length alone. -/
namespace OMA.SingleMovingHeight245212
open Nat Finset ArithmeticFunction
open OMA.ThreeMovingOriginal245212 (G)
open OMA.TwoTallScalar245212 (base)
open OMA.SingleMovingGap245212 (Family)
open OMA.Smooth245212 (total)
open scoped ArithmeticFunction.sigma

def constant (D : ℕ) := 2^(16*(D+2)^2+8)+(16*128^D)^2

private theorem eliminate {k L D : ℕ}
    (h : 2^k ≤ 8*(k+1)*(base k L)^D) :
    2^k ≤ constant D*(L+1)^(2*D) := by
  have pos : 1≤(L+1)^(2*D):=Nat.one_le_pow _ _ (by omega)
  by_cases large : 16*(D+2)^2≤k+2
  · have grow:=OMA.ComplementarySize245212.absorb (b:=k+2) (d:=D+1) (by simpa [Nat.add_assoc] using large)
    let C : ℕ := 8*128^D
    have e : 2^k≤C*(k+2)^(D+1)*(L+1)^D := calc
      _ ≤ _ := h
      _ ≤ 8*(k+2)*(base k L)^D := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by simp only [base,mul_pow,C,pow_succ];ring
    have z:=Nat.pow_le_pow_left e 2
    have powers : ((k+2)^(D+1))^2 ≤ 2^k*4 := by
      rw [←pow_mul,mul_comm (D+1) 2,←show (2:ℕ)^(k+2)=2^k*4 by rw [pow_add];rfl]
      exact grow
    have w : 2^k*2^k ≤ 2^k*((16*128^D)^2*(L+1)^(2*D)) := calc
      _ = (2^k)^2 := (sq _).symm
      _ ≤ _ := z
      _ = C^2*((k+2)^(D+1))^2*((L+1)^D)^2 := by ring
      _ ≤ C^2*(2^k*4)*((L+1)^D)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powers)
      _ = _ := by rw [←pow_mul,mul_comm D 2];dsimp [C];ring
    exact (Nat.le_of_mul_le_mul_left w (Nat.two_pow_pos k)).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · have top : k≤16*(D+2)^2+8:=by omega
    have bounded := Nat.pow_le_pow_right (by decide : 1≤2) top
    exact bounded.trans ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ pos))

theorem all_k {k L D : ℕ}
    (coarse : 8≤k → G k < 8*(k+1)*(base k L)^D) :
    2^k ≤constant D*(L+1)^(2*D) := by
  by_cases hk : 8≤k
  · have h := coarse hk
    have ge : 2^k≤G k:=by
      have := Nat.two_pow_pos k
      dsimp [G];rw [pow_succ];omega
    exact eliminate (ge.trans h.le)
  · have : 2^k≤(2:ℕ)^8:=Nat.pow_le_pow_right (by decide) (by omega)
    have high : (2:ℕ)^8≤2^(16*(D+2)^2+8):=Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
    exact this.trans (high.trans ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _
      (pow_pos (by omega) _))))

end OMA.SingleMovingHeight245212

end

section

/- Exact and one-sided changes on restoring one coordinate, with arbitrary
values of the other two moments already multiplied together. -/
namespace OMA.MiddleChange245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.TwoTallLocal245212
open OMA.ThreeMovingLocal245212 (xx yy xn yn den)
open scoped ArithmeticFunction.sigma
open OMA.ThreeMovingLocal245212 (quotients)

def inc (p e f g : ℕ) (b : Option Bool) (x y : ℚ) :=
  (f:ℚ)*(X p (some e)-xx' p e b)*x+(g:ℚ)*(Y p (some e)-yy' p e b)*y

theorem exact_inc (p e f g : ℕ) (x y : ℚ) : inc p e f g none x y=0 := by
  simp [inc,xx',yy']

theorem dropped {p e f g : ℕ} (hp : p.Prime) (ep : 0<e) {x y : ℚ} (xo : 1≤x) (yo : 0≤y) :
    (f:ℚ)/(2*p)≤ inc p e f g (some false) x y := by
  have ps : (0:ℚ)<p:=by exact_mod_cast hp.pos
  have B : (0:ℚ)<(e:ℚ)+1:=by positivity
  have low:=OMA.SingleMovingLoss245212.single_lb hp ep
  have low' : 1/(2*(p:ℚ))≤X p (some e)-1 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [low])
  have xx : xx' p e (some false)=1:=by simp [xx',OMA.ThreeMovingLocal245212.xx,xn,den,B.ne']
  have yy : yy' p e (some false)=1/((e:ℚ)+1):=by simp [yy',OMA.ThreeMovingLocal245212.yy,yn,den]
  have ys : 1/((e:ℚ)+1)≤Y p (some e):=by
    have id:=y_factor hp e
    have high : (p:ℚ)^e≤σ 1 (p^e):=by
      exact_mod_cast (show p^e ≤ σ 1 (p^e) by rw [sigma_one_apply_prime_pow hp,sum_range_succ];omega)
    apply (div_le_iff₀ B).mpr
    apply le_of_mul_le_mul_right (a:=(p:ℚ)^e) _ (by positivity)
    nlinarith only [id,high]
  rw [inc,xx,yy]
  have dy:=mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℚ) g) (sub_nonneg.mpr ys)) yo
  have dx : (f:ℚ)*(X p (some e)-1)≥f/(2*p):=by
    rw [div_eq_mul_inv,←one_div]
    exact mul_le_mul_of_nonneg_left low' (by positivity)
  nlinarith only [dx,dy,mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℚ) f)
    (le_trans (by positivity) low')) (sub_nonneg.mpr xo)]

theorem retained {p e f g : ℕ} (hp : p.Prime) (x y : ℚ) :
    inc p e f g (some true) x y =
      ((f:ℚ)*x-g*((p:ℚ)-1)*y)/(((e:ℚ)+1)*((p:ℚ)-1)^2*(p:ℚ)^e) := by
  have z:=OMA.ThreeMovingLocal245212.quotients (e:=e) hp
  rw [inc,z.1,z.2]; dsimp [xx',yy'];ring

theorem retained_loss {p e f g : ℕ} (hp : p.Prime) {x y : ℚ} (xo : 0≤x) (yo : y≤1) :
    -(g:ℚ)/(p:ℚ)^e ≤ inc p e f g (some true) x y := by
  have pp : (2:ℚ)≤p:=by exact_mod_cast hp.two_le
  let u:ℚ:=(p:ℚ)-1
  have up : 1≤u:=by dsimp [u];linarith
  have ppw : 0<(p:ℚ)^e:=by positivity
  rw [retained hp]
  change _≤(_-g*u*y)/(((e:ℚ)+1)*u^2*(p:ℚ)^e)
  apply (div_le_div_iff₀ ppw (by positivity)).mpr
  have sz : u ≤ ((e:ℚ)+1)*u^2 := by
    nlinarith only [mul_nonneg (zero_le_one.trans up) (sub_nonneg.mpr up),mul_nonneg (Nat.cast_nonneg (α:=ℚ) e) (sq_nonneg u),up]
  have v := mul_le_mul_of_nonneg_left yo (mul_nonneg (Nat.cast_nonneg (α:=ℚ) g) (by linarith : 0≤u))
  nlinarith only [mul_le_mul_of_nonneg_right v ppw.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sz (Nat.cast_nonneg (α:=ℚ) g)) ppw.le,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℚ) f) xo) ppw.le]

theorem retained_gain {p e f g k L : ℕ} (hp : p.Prime) (hk : 8≤k) (fg : k*g≤f)
    (base : p≤L) (len : e+1≤L) {x y : ℚ} (xo : 1≤x) (yo : 0≤y) (short : y*L≤2) :
    (g:ℚ)/((L:ℚ)^3*(p:ℚ)^e) ≤ inc p e f g (some true) x y := by
  have pp : (1:ℚ)<p:=by exact_mod_cast hp.one_lt
  have lp : (0:ℚ)<L:=by exact_mod_cast (hp.pos.trans_le base)
  let u:ℚ:=(p:ℚ)-1
  have up : 0<u:=by dsimp [u];linarith
  have ub : u≤L:=by
    have v : (p:ℚ)≤L:=by exact_mod_cast base
    dsimp [u];linarith
  have ecap : (e:ℚ)+1≤L:=by exact_mod_cast len
  have dx : ((e:ℚ)+1)*u^2 ≤(L:ℚ)^3:=by
    calc
      _ ≤ (L:ℚ)*(L:ℚ)^2:=mul_le_mul ecap (pow_le_pow_left₀ up.le ub _) (sq_nonneg _) lp.le
      _ = _ := by ring
  have fk : (k:ℚ)*g≤f:=by exact_mod_cast fg
  have k8 : (8:ℚ)≤k:=by exact_mod_cast hk
  have ft : (g:ℚ)≤(f:ℚ)*x-g*u*y:=by
    nlinarith only [mul_le_mul_of_nonneg_left xo (Nat.cast_nonneg (α:=ℚ) f),
      mul_le_mul_of_nonneg_left short (Nat.cast_nonneg (α:=ℚ) g),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ub yo) (Nat.cast_nonneg (α:=ℚ) g),
      mul_le_mul_of_nonneg_right k8 (Nat.cast_nonneg (α:=ℚ) g),fk,Nat.cast_nonneg (α:=ℚ) g]
  rw [retained hp]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg g) (by dsimp [u] at *;positivity)
    (mul_le_mul_of_nonneg_right dx (by positivity))).trans (div_le_div_of_nonneg_right ft (by dsimp [u] at *;positivity))

end OMA.MiddleChange245212

end

section

/- Mixed score changes at an arbitrary rank, in any order of restoration. -/
namespace OMA.FixedModeRestore245212
open Nat Finset OMA.FixedRankGap245212 OMA.MiddleChange245212 OMA.TwoTallLocal245212
variable {r : ℕ} (c : Family r) (b : Fin r→Option Bool) (f g : ℕ)

def tag (s : Finset (Fin r)) (j : Fin r) := if j∈s then none else b j
def xx (s : Finset (Fin r)) (j : Fin r) := xx' (c.p j) (c.e j) (tag b s j)
def yy (s : Finset (Fin r)) (j : Fin r) := yy' (c.p j) (c.e j) (tag b s j)
def val (s : Finset (Fin r)) := score f g (xx c b s) (yy c b s)
def ox (s : Finset (Fin r)) (i : Fin r) := ∏j∈univ.erase i,xx c b s j
def oy (s : Finset (Fin r)) (i : Fin r) := ∏j∈univ.erase i,yy c b s j

theorem caps (s : Finset (Fin r)) (i : Fin r) : 1≤ox c b s i ∧ 0≤oy c b s i ∧ oy c b s i≤1 := by
  have range j:=ranges (c.prime j) (c.positive j) (tag b s j)
  have one j : yy c b s j≤1:=(range j).2.2.2.trans ((div_le_iff₀ (by positivity)).mpr (by
    have ep : (1:ℚ)≤c.e j:=by exact_mod_cast c.positive j
    linarith))
  exact ⟨one_le_prod (fun j _=>(range j).1),prod_nonneg (fun j _=>(range j).2.2.1),
    prod_le_one (fun j _=>(range j).2.2.1) (fun j _=>one j)⟩

theorem other_length (s : Finset (Fin r)) {i z : Fin r} (ne : z≠i) :
    oy c b s i*((c.e z:ℚ)+1)≤2 := by
  have range j:=ranges (c.prime j) (c.positive j) (tag b s j)
  have one j : yy c b s j≤1:=(range j).2.2.2.trans ((div_le_iff₀ (by positivity)).mpr (by
    have ep : (1:ℚ)≤c.e j:=by exact_mod_cast c.positive j
    linarith))
  let t:=(univ:Finset (Fin r)).erase i
  have zm : z∈t:=mem_erase.mpr ⟨ne,mem_univ _⟩
  have rest : ∏j∈t.erase z,yy c b s j≤1:=prod_le_one (fun j _=>(range j).2.2.1) (fun j _=>one j)
  have h : oy c b s i ≤ yy c b s z := by
    change ∏j∈t, yy c b s j≤ _
    rw [←prod_erase_mul t (yy c b s) zm]
    have h0 : 0≤yy c b s z:=(range z).2.2.1
    simpa only [one_mul] using mul_le_mul_of_nonneg_right rest h0
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans ((le_div_iff₀ (by positivity)).mp (range z).2.2.2)

theorem change (s : Finset (Fin r)) {i} (fresh : i∉s) :
    val c b f g (insert i s)-val c b f g s =
      inc (c.p i) (c.e i) f g (b i) (ox c b s i) (oy c b s i) := by
  have same (j : Fin r) (ji : j≠i) : tag b (insert i s) j=tag b s j:=by simp [tag,ji]
  have eqX : ox c b (insert i s) i=ox c b s i:=by
    apply prod_congr rfl;intro j hj;dsimp only [xx];rw [same j (ne_of_mem_erase hj)]
  have eqY : oy c b (insert i s) i=oy c b s i:=by
    apply prod_congr rfl;intro j hj;dsimp only [yy];rw [same j (ne_of_mem_erase hj)]
  have expand (t) : val c b f g t=(f:ℚ)*(ox c b t i*xx c b t i)+g*(oy c b t i*yy c b t i) := by
    dsimp only [val,score,ox,oy];rw [prod_erase_mul _ _ (mem_univ i),prod_erase_mul _ _ (mem_univ i)]
  rw [expand,expand,eqX,eqY]
  dsimp only [xx,yy,tag,inc];simp only [mem_insert_self,if_true,if_neg fresh]
  simp only [xx',yy']
  ring

theorem same (hit : (f+g)*dust c b=f*NX c b+g*NY c b)
    (actual : score f g (exactX c) (exactY c)=(f+g:ℕ)) :
    val c b f g (∅:Finset (Fin r))=val c b f g univ := by
  have clr:=clear c b f g
  rw [←hit] at clr
  push_cast at clr
  have dp : (0:ℚ)<dust c b:=by exact_mod_cast dust_pos c b
  have z:=mul_right_cancel₀ dp.ne' clr
  have eq : score f g (x' c b) (y' c b)=score f g (exactX c) (exactY c):=z.trans (by simpa only [Nat.cast_add] using actual.symm)
  have a : xx c b ∅=x' c b:=by funext j;simp [xx,tag,x']
  have d : yy c b ∅=y' c b:=by funext j;simp [yy,tag,y']
  have u : xx c b univ=exactX c:=by funext j;simp [xx,tag,xx',exactX]
  have w : yy c b univ=exactY c:=by funext j;simp [yy,tag,yy',exactY]
  simpa only [val,a,d,u,w] using eq

end OMA.FixedModeRestore245212

end

section

/- A retained short right-hand power cannot offset the loss at the unique
long coordinate, whether the middle base is larger or smaller than sqrt L. -/
namespace OMA.MiddlePower245212
open Nat

theorem right {k L q r b d : ℕ} (k0 : 256≤k) (q0 : 2≤q) (rb : r≤L)
    (slope : k*(d+1)<4*q) (sep : 16*(d+1)<b+1) (long : b+1=L) :
    L^3*r^d<q^b := by
  have qp : 1≤q:=by omega
  have high : L^3*r^d≤L^(d+3):=by
    rw [pow_add,mul_comm (L^d)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rb d)
  apply high.trans_lt
  by_cases near : L≤q^2
  · calc
      _ ≤ (q^2)^(d+3) := Nat.pow_le_pow_left near _
      _ = q^(2*(d+3)) := (pow_mul ..).symm
      _ < _ := Nat.pow_lt_pow_right (by omega) (by omega)
  · have qle : 4*(d+4)≤q:=by
      have := Nat.mul_le_mul_right (d+1) k0
      omega
    have h0 : 16*((d+3)+1)^2≤L:=by
      have h:=Nat.pow_le_pow_left qle 2
      nlinarith only [h,Nat.lt_of_not_ge near]
    have grow := OMA.ComplementarySize245212.absorb (b:=L) (d:=d+3) h0
    apply (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2≠0)).mp
    calc
      _ = L^(2*(d+3)):=by rw [mul_comm 2 (d+3),pow_mul]
      _ ≤ 2^L:=grow
      _ ≤ q^L:=Nat.pow_le_pow_left q0 _
      _ < q^(b*2):=Nat.pow_lt_pow_right (by omega) (by omega)
      _ = _ := pow_mul .. 

end OMA.MiddlePower245212

end

section

/- In a mixed exact equality at large dyadic order, only the longest odd
prime can be retained: every other local moment must be exact or dropped. -/
namespace OMA.FixedModeForce245212
open Nat Finset OMA.FixedRankGap245212 OMA.FixedModeRestore245212 OMA.MiddleChange245212
variable {r : ℕ}

theorem force (c : Family r) (b : Fin r→Option Bool) {f g : ℕ} (gp : 0<g)
    (fg : c.k*g≤f) (k0 : 256≤c.k) (v : Fin r) (long : c.e v+1=c.L) (move : b v≠none)
    (small : ∀i,b i=some true → c.p i≤c.L)
    (hit : (f+g)*dust c b=f*NX c b+g*NY c b)
    (actual : score f g (exactX c) (exactY c)=(f+g:ℕ)) :
    b v=some true ∧ (∀i,i≠v → b i≠some true) ∧
    (f:ℚ)*ox c b ∅ v≤(g:ℚ)*((c.p v:ℚ)-1)*oy c b ∅ v := by
  classical
  let V:=val c b f g
  have endEq : V ∅=V univ:=same c b f g hit actual
  have gain (s : Finset (Fin r)) {i} (iv : i≠v) (fr : i∉s) (keep : b i=some true) :
      (g:ℚ)/((c.L:ℚ)^3*(c.p i:ℚ)^c.e i)≤V (insert i s)-V s := by
    have bounds:=caps c b s i
    have ey:=other_length c b s iv.symm
    have len : (c.e v:ℚ)+1=c.L:=by exact_mod_cast long
    rw [len] at ey
    have z:=retained_gain (g:=g) (c.prime i) c.kp fg (small i keep) (c.cap i) bounds.1 bounds.2.1 ey
    change _≤val c b f g (insert i s)-val c b f g s
    rw [change c b f g s fr,keep]
    exact z
  have advance (s : Finset (Fin r)) {i} (iv : i≠v) (fr : i∉s) : V s≤V (insert i s) := by
    cases bi : b i with
    | none=>
      have diff:=change c b f g s fr
      rw [bi,exact_inc] at diff
      exact (sub_eq_zero.mp diff).symm.le
    | some tag=>
      cases tag with
      | true=>exact sub_nonneg.mp ((by positivity : (0:ℚ)≤g/((c.L:ℚ)^3*(c.p i:ℚ)^c.e i)).trans (gain s iv fr bi))
      | false=>
        have bounds:=caps c b s i
        have h:=dropped (f:=f) (g:=g) (c.prime i) (c.positive i) bounds.1 bounds.2.1
        have diff:=change c b f g s fr
        rw [bi] at diff
        change val c b f g s≤val c b f g (insert i s)
        apply sub_nonneg.mp
        rw [diff]
        exact (by positivity : (0:ℚ)≤ f/(2*(c.p i:ℚ))).trans h
  have endBound (s : Finset (Fin r)) (sv : v∈s) : V s≤V univ := by
    have h (t : Finset (Fin r)) : V s≤V (t∪s) := by
      induction t using Finset.induction_on with
      | empty=>simp
      | @insert i t fresh ih=>
        by_cases it : i∈t∪s
        · simpa only [insert_union,insert_eq_of_mem it] using ih
        · have iv : i≠v:=fun h=>it (h ▸ mem_union_right _ sv)
          simpa only [insert_union] using ih.trans (advance (t∪s) iv it)
    have union : (univ:Finset (Fin r))∪s=univ:=Finset.union_eq_left.mpr (subset_univ _)
    simpa only [union] using h univ
  have initial : V {v}≤V ∅:=(endBound _ (mem_singleton_self v)).trans_eq endEq.symm
  have base:=caps c b ∅ v
  have changeV : V {v}-V ∅=inc (c.p v) (c.e v) f g (b v) (ox c b ∅ v) (oy c b ∅ v):=by
    simpa only [insert_empty] using change c b f g ∅ (notMem_empty v)
  have fp : 0<f:=(Nat.mul_pos (show 0<c.k by omega) gp).trans_le fg
  have vv : b v=some true := by
    rcases Option.ne_none_iff_exists'.mp move with ⟨flag,fl⟩
    cases flag with
    | true=>exact fl
    | false=>
      have z:=dropped (f:=f) (g:=g) (c.prime v) (c.positive v) base.1 base.2.1
      rw [fl] at changeV
      have nz : 0<(f:ℚ)/(2*c.p v):=by have:=(c.prime v).pos;positivity
      linarith only [changeV,initial,z,nz]
  rw [vv] at changeV
  have p2 : (1:ℚ)<c.p v:=by exact_mod_cast (c.prime v).one_lt
  have den : 0<((c.e v:ℚ)+1)*((c.p v:ℚ)-1)^2*(c.p v:ℚ)^c.e v:=by positivity
  have formula:=retained (f:=f) (g:=g) (e:=c.e v) (c.prime v) (ox c b ∅ v) (oy c b ∅ v)
  have gap : (f:ℚ)*ox c b ∅ v≤g*((c.p v:ℚ)-1)*oy c b ∅ v:=by
    have low:=sub_nonpos.mpr initial
    rw [changeV,formula] at low
    exact sub_nonpos.mp (by simpa only [zero_mul] using (div_le_iff₀ den).mp low)
  refine ⟨vv,?_,gap⟩
  intro i iv keep
  have fr : i∉({v}:Finset (Fin r)):=by simpa
  have perk:=gain {v} iv fr keep
  have up:=(endBound (insert i {v}) (mem_insert_of_mem (mem_singleton_self v))).trans_eq endEq.symm
  have gl : 0<(g:ℚ)/((c.L:ℚ)^3*(c.p i:ℚ)^c.e i):=by
    have lp : 0<c.L:=by omega
    have pi:=(c.prime i).pos
    positivity
  have loss : V {v}-V ∅<0:=by linarith only [perk,up,gl]
  have neg : (f:ℚ)*ox c b ∅ v<g*((c.p v:ℚ)-1)*oy c b ∅ v:=by
    rw [changeV,formula] at loss
    exact sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ den).mp loss)
  have fk : (c.k:ℚ)*g≤f:=by exact_mod_cast fg
  have risk : (c.k:ℚ)<((c.p v:ℚ)-1)*oy c b ∅ v := by
    apply lt_of_mul_lt_mul_right (a:=(g:ℚ)) _ (by positivity)
    nlinarith only [neg,mul_le_mul_of_nonneg_left base.1 (Nat.cast_nonneg (α:=ℚ) f),fk]
  have ey:=other_length c b ∅ iv
  have ep : 0<(c.e i:ℚ)+1:=by positivity
  have slope : c.k*(c.e i+1)<4*c.p v:=by
    exact_mod_cast (show (c.k:ℚ)*((c.e i:ℚ)+1)<4*(c.p v:ℚ) by
      nlinarith only [mul_lt_mul_of_pos_right risk ep,
        mul_le_mul_of_nonneg_left ey (show 0≤(c.p v:ℚ)-1 by linarith),p2])
  have vl:=small v vv
  have sep : 16*(c.e i+1)<c.e v+1:=by
    have ks:=Nat.mul_le_mul_right (c.e i+1) k0
    omega
  have powers:=OMA.MiddlePower245212.right k0 (c.prime v).two_le (small i keep) slope sep long
  have powerq : (c.L:ℚ)^3*(c.p i:ℚ)^c.e i < (c.p v:ℚ)^c.e v:=by exact_mod_cast powers
  have cost:=retained_loss (f:=f) (g:=g) (e:=c.e v) (c.prime v) (zero_le_one.trans base.1) base.2.2
  have comp : (g:ℚ)/(c.p v:ℚ)^c.e v < g/((c.L:ℚ)^3*(c.p i:ℚ)^c.e i):=by
    apply div_lt_div_of_pos_left (by positivity) _ powerq
    have lp : 0<c.L:=by omega
    have pi:=(c.prime i).pos
    positivity
  rw [←changeV] at cost
  let P:ℚ:=g/(c.p v:ℚ)^c.e v
  let Q:ℚ:=g/((c.L:ℚ)^3*(c.p i:ℚ)^c.e i)
  have d : -P≤V {v}-V ∅:=by simpa only [P,neg_div] using cost
  change P<Q at comp
  change Q≤V (insert i {v})-V {v} at perk
  linarith only [d,comp,perk,up]

end OMA.FixedModeForce245212

end

section

/- The actual dyadic deficit exceeds the total possible loss caused by
all risky rounded coordinates, without any comparability assumption. -/
namespace OMA.FixedRankProxy245212
open Nat Finset OMA.FixedRankGap245212 OMA.TwoTallLocal245212
open OMA.ThreeMovingOriginal245212 (G)
variable {r : ℕ}

def deficit (c : Family r) : ℚ := (c.k:ℚ)+1-score c.k 1 (exactX c) (exactY c)

theorem lower (c : Family r) (link : deficit c*(G c.k:ℕ)=((c.k:ℚ)+1)*((∏i,exactX c i)-1)) (i) :
    1≤(2*(c.p i:ℚ))*(G c.k)*(deficit c) := by
  have xb j : 1≤exactX c j:=(ranges (c.prime j) (c.positive j) none).1
  have xi : exactX c i≤∏j,exactX c j := by
    rw [←prod_erase_mul (univ : Finset (Fin r)) (exactX c) (mem_univ i)]
    exact le_mul_of_one_le_left (zero_le_one.trans (xb _)) (one_le_prod (fun j _=>xb j))
  have localBound:=OMA.SingleMovingLoss245212.single_lb (c.prime i) (c.positive i)
  change 1≤(2*(c.p i:ℚ))*(exactX c i-1) at localBound
  have xm : 0≤(∏j,exactX c j)-1:=by linarith only [xi,xb i]
  have more:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) c.k) xm
  have cc : 0≤2*(c.p i:ℚ):=by positivity
  nlinarith only [localBound,mul_le_mul_of_nonneg_left xi cc,mul_nonneg cc more,
    congrArg (fun z:ℚ=>2*(c.p i:ℚ)*z) link]

set_option maxHeartbeats 1200000 in
/-- All coordinates apart from one longest coordinate have nonnegative
restoration, regardless of how many other coordinates there are. -/
theorem separated (c : Family r) (b : Fin r→Option Bool)
    (link : deficit c*(G c.k:ℕ)=((c.k:ℚ)+1)*((∏i,exactX c i)-1)) :
    (c.k+1)*dust c b ≠ c.k*NX c b+NY c b := by
  classical
  obtain ⟨v,vbig⟩:=c.longest
  have gd : 0<deficit c := by
    have h:=lower c link v
    by_contra! n
    have t:=mul_nonpos_of_nonneg_of_nonpos (show 0≤2*(c.p v:ℚ)*(G c.k:ℕ) by positivity) n
    linarith
  intro hit
  have scale:=retained (b:=b) (f:=c.k) (g:=1) (l:=1) (by simp)
    (fun i=>Nat.not_dvd_of_pos_of_lt (by decide) (c.prime i).one_lt) (by simpa using hit)
  let mix (s : Finset (Fin r)) (i : Fin r) := if i∈s then exactX c i else x' c b i
  let miy (s : Finset (Fin r)) (i : Fin r) := if i∈s then exactY c i else y' c b i
  let val (s : Finset (Fin r)):=score c.k 1 (mix s) (miy s)
  have adv (s : Finset (Fin r)) {i} (fresh : i∉s) :
      val s ≤ val (insert i s)+(if i=v then deficit c/4 else 0) := by
    have bound j : 1≤ mix s j ∧ 0≤ miy s j ∧ miy s j≤2/((c.e j:ℚ)+1) := by
      by_cases mem : j∈s
      · have w:=ranges (c.prime j) (c.positive j) none
        simpa only [mix,miy,if_pos mem,exactX,exactY,xx',yy'] using And.intro w.1 w.2.2
      · have w:=ranges (c.prime j) (c.positive j) (b j)
        simpa only [mix,miy,if_neg mem,x',y'] using And.intro w.1 w.2.2
    have size j : miy s j≤1 := (bound j).2.2.trans ((div_le_iff₀ (by positivity)).mpr (by
      have:= (by exact_mod_cast c.positive j : (1:ℚ)≤c.e j);linarith))
    let t:=(univ:Finset (Fin r)).erase i
    let xx:=∏j∈t,mix s j
    let yy:=∏j∈t,miy s j
    have x1 : 1≤xx:=one_le_prod (fun j _=>(bound j).1)
    have y0 : 0≤yy:=prod_nonneg (fun j _=>(bound j).2.1)
    have y1 : yy≤1:=prod_le_one (fun j _=>(bound j).2.1) (fun j _=>size j)
    have sameX : ∏j∈t,mix (insert i s) j=xx := Finset.prod_congr rfl (by
      intro j hj
      have ji:=ne_of_mem_erase hj
      simp [mix,Finset.mem_insert,ji])
    have sameY : ∏j∈t,miy (insert i s) j=yy := Finset.prod_congr rfl (by
      intro j hj
      have ji:=ne_of_mem_erase hj
      simp [miy,Finset.mem_insert,ji])
    have step:=OMA.SingleMovingLoss245212.restore (c.prime i) (c.positive i)
      (by have:=c.kp;omega : 0<c.k) (b i) xx 1 yy 1
      (if i=v then deficit c/4 else 0) x1 le_rfl y0 zero_le_one
      (by simpa only [mul_one] using y1) (by split <;> positivity)
    have bad (bit : b i=some true) (risk : (c.k:ℚ)<((c.p i:ℚ)-1)*(yy*1)) :
        1/(c.p i:ℚ)^(c.e i) ≤ if i=v then deficit c/4 else 0 := by
      simp only [mul_one] at risk
      have u0 : 0≤(c.p i:ℚ)-1:=by have z:=(by exact_mod_cast (c.prime i).one_le : (1:ℚ)≤c.p i);linarith
      have pk : c.k+1<c.p i := by
        have up:=mul_le_mul_of_nonneg_left y1 u0
        exact_mod_cast (show (c.k:ℚ)+1<c.p i by linarith only [up,risk])
      have pL : c.p i≤c.L:=by have:=scale i bit;omega
      have unique : i=v := by
        by_contra iv
        have vm : v∈t:=mem_erase.mpr ⟨Ne.symm iv,mem_univ _⟩
        have rest : ∏j∈t.erase v,miy s j≤1:=prod_le_one (fun j _=>(bound j).2.1) (fun j _=>size j)
        have yv : yy ≤ miy s v := by
          dsimp [yy];rw [←prod_erase_mul t (miy s) vm]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right rest (bound v).2.1
        have base : c.p i≤c.e v+1:=by omega
        have base' : (c.p i:ℚ)-1≤(c.e v:ℚ)+1:=by
          have u:(c.p i:ℚ)≤c.e v+1:=by exact_mod_cast base
          linarith
        have M:=(le_div_iff₀ (by positivity)).mp (bound v).2.2
        have g:=mul_le_mul_of_nonneg_left yv u0
        have h:=mul_le_mul_of_nonneg_right base' (bound v).2.1
        have k8 : (8:ℚ)≤c.k:=by exact_mod_cast c.kp
        nlinarith only [risk,g,h,M,k8]
      rw [if_pos unique]
      have len : c.p i≤c.e i+1:=by simpa [unique,vbig] using pL
      have pw:=OMA.SingleMovingLoss245212.scalar c.kp pk len
      have more:=lower c link i
      have pwq : 8*(c.p i:ℚ)*(G c.k)≤(c.p i:ℚ)^(c.e i):=by exact_mod_cast pw
      apply (div_le_iff₀ (by have:=(c.prime i).pos;positivity : (0:ℚ)<(c.p i:ℚ)^(c.e i))).mpr
      nlinarith only [more,mul_le_mul_of_nonneg_right pwq gd.le]
    have h:=step bad
    dsimp only [val,score];simp only [Nat.cast_one,one_mul]
    rw [←prod_erase_mul univ (mix s) (mem_univ i),←prod_erase_mul univ (miy s) (mem_univ i),
        ←prod_erase_mul univ (mix (insert i s)) (mem_univ i),←prod_erase_mul univ (miy (insert i s)) (mem_univ i)]
    change (c.k:ℚ)*(xx*mix s i)+yy*miy s i≤ _*(_*mix (insert i s) i)+_*miy (insert i s) i+_
    change (c.k:ℚ)*(xx*mix s i)+yy*miy s i≤
      c.k*((∏j∈t,mix (insert i s) j)*mix (insert i s) i)+
      (∏j∈t,miy (insert i s) j)*miy (insert i s) i+_
    rw [sameX,sameY]
    simpa only [mix,miy,if_neg fresh,mem_insert_self,if_true,exactX,exactY,x',y',mul_one,one_mul,
      mul_comm,mul_left_comm,mul_assoc] using h
  have sum (s : Finset (Fin r)) : val ∅ ≤ val s+(if v∈s then deficit c/4 else 0) := by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert i s fresh ih=>
      have h:=adv s fresh
      by_cases iv : i=v
      · subst i
        simpa [fresh] using ih.trans (by simpa [fresh] using h : val s+(if v∈s then deficit c/4 else 0) ≤ val (insert v s)+deficit c/4)
      · have adv0 : val s≤val (insert i s):=by simpa only [if_neg iv,add_zero] using h
        simpa only [Finset.mem_insert,Ne.symm iv,false_or] using ih.trans
          (add_le_add_left adv0 (if v∈s then deficit c/4 else 0))
  have a:=sum univ
  simp only [val,mix,miy,notMem_empty,if_false,mem_univ,if_true] at a
  have eq:=clear c b c.k 1
  simp only [one_mul] at eq
  rw [←hit] at eq
  push_cast at eq
  have dp : (0:ℚ)<dust c b:=by exact_mod_cast dust_pos c b
  have eq' : score c.k 1 (x' c b) (y' c b)=(c.k:ℚ)+1:=mul_right_cancel₀ dp.ne' eq
  dsimp only [deficit] at a gd
  linarith only [a,eq',gd]

end OMA.FixedRankProxy245212

end

section

/- The dyadic factor of every solution with three distinct odd primes
is polynomially bounded in the largest odd exponent length. -/
namespace OMA.FixedRankHeight245212
open Nat Finset ArithmeticFunction OMA.FixedRankGap245212 OMA.FixedRankStep245212
open OMA.ThreeMovingOriginal245212 (F G)
open OMA.TwoTallScalar245212 (base)
open OMA.Smooth245212 (total W)
open scoped ArithmeticFunction.sigma
open OMA.ComplementaryLocal245212 (binary)
variable {r : ℕ}

theorem identities (k : ℕ) : 0<G k ∧ F k+G k=(k+1)*2^(k+1) ∧ F k=k*G k+(k+1) := by
  have g:=Nat.two_pow_pos k
  dsimp [F,G];rw [pow_succ]
  have sub:=Nat.sub_add_cancel (show 1≤2^k*2 by omega)
  exact ⟨by omega,by nlinarith only [sub],by nlinarith only [congrArg (k*·) sub]⟩

theorem physical (c : Family r) (k : ℕ) (op : ∀i,Odd (c.p i)) (inj : c.p.Injective)
    (eqn : OeisA245212.a (2^k*total c.p c.e)=(σ 1 (2^k*total c.p c.e):ℤ)) :
    score (F k) (G k) (exactX c) (exactY c)=(F k+G k:ℕ) := by
  let t:=2^k*σ 0 (2^k)
  have t0 : 0<t := Nat.mul_pos (Nat.two_pow_pos k) (sigma_pos 0 _ (Nat.two_pow_pos k).ne')
  have norm:=OMA.CofactorCrossOriginal245212.normalized_extension (p:=c.p) (e:=c.e) (Nat.two_pow_pos k)
    c.prime inj (fun i=>(Nat.coprime_two_left.mpr (op i)).pow_left k) eqn
  change ((W (2^k):ℚ)/t)*(∏i,exactX c i)+((σ 1 (2^k):ℚ)/t)*(∏i,exactY c i)=2 at norm
  field_simp [show (t:ℚ)≠0 by exact_mod_cast t0.ne'] at norm
  have z0:=Nat.two_pow_pos (k+1)
  have gold : σ 1 (2^k)=G k := by
    dsimp [G];zify [Nat.cast_sub (show 1≤2^(k+1) from z0)]
    exact (OMA.ComplementaryLocal245212.binary k).1
  have fold : W (2^k)=F k := by exact_mod_cast (OMA.ComplementaryLocal245212.binary k).2
  have ht : 2*t=F k+G k := by
    dsimp [t];rw [sigma_zero_apply_prime_pow Nat.prime_two,(identities k).2.1,pow_succ];ring
  rw [gold,fold] at norm
  dsimp [score];rw [←ht];push_cast;linarith only [norm]

theorem coarse (c : Family r) (op : ∀i,Odd (c.p i))
    (eqn : OeisA245212.a (2^c.k*total c.p c.e)=(σ 1 (2^c.k*total c.p c.e):ℤ)) :
    G c.k < 2^r*(c.k+1)*((base c.k c.L)^(r+2))^(degree r) := by
  have exact:=physical c c.k op c.inj eqn
  let x:=(base c.k c.L)^(r+2)
  have toX : base c.k c.L≤x:=Nat.le_self_pow (by omega) _
  have big : 128≤x := by apply le_trans _ toX; dsimp [base];nlinarith only [Nat.zero_le (c.k*c.L),Nat.zero_le c.k,Nat.zero_le c.L]
  have cf : c.k+1≤x := by apply le_trans _ toX; dsimp [base];nlinarith only [Nat.zero_le (c.k*c.L),Nat.zero_le c.k,Nat.zero_le c.L]
  have cl : c.L≤x := by apply le_trans _ toX; dsimp [base];nlinarith only [Nat.zero_le (c.k*c.L),Nat.zero_le c.k,Nat.zero_le c.L]
  have dx : 1≤x:=by omega
  have r0 := (identities c.k).1
  let PX:=∏i,exactX c i
  let PY:=∏i,exactY c i
  have xb i := OMA.TwoTallLocal245212.ranges (c.prime i) (c.positive i) none
  have low : (1:ℚ)≤PX:=one_le_prod (fun i _=>(xb i).1)
  have top : PX≤(2:ℚ)^r := calc
    _ ≤ ∏_i:Fin r,(2:ℚ) := prod_le_prod (fun i _=>zero_le_one.trans (xb i).1) (fun i _=>(xb i).2.1)
    _ = _ := by norm_num
  have id : (G c.k:ℚ)*((c.k:ℚ)+1-score c.k 1 (exactX c) (exactY c))=((c.k:ℚ)+1)*(PX-1) := by
    change (F c.k:ℚ)*PX+(G c.k:ℚ)*PY=(F c.k+G c.k:ℕ) at exact
    change _*((c.k:ℚ)+1-((c.k:ℚ)*PX+(1:ℕ)*PY))=_
    have f : (F c.k:ℚ)=(c.k:ℚ)*G c.k+(c.k+1:ℕ) := by exact_mod_cast (identities c.k).2.2
    push_cast at f exact ⊢
    linear_combination -exact+(PX-1)*f
  have gp : (0:ℚ)<G c.k := by exact_mod_cast r0
  by_contra! ample
  have below : score c.k 1 (exactX c) (exactY c)≤(c.k+1:ℕ):=by
    push_cast
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (id ▸ mul_nonneg (by positivity) (sub_nonneg.mpr low)) gp)
  have close : |score c.k 1 (exactX c) (exactY c)-(c.k+1:ℕ)|≤1/((x^(degree r):ℕ):ℚ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr below),neg_sub]
    have h : (((c.k+1:ℕ):ℚ)-score c.k 1 (exactX c) (exactY c))*(x^(degree r):ℕ)≤1 := by
      apply le_of_mul_le_mul_left (a:=(G c.k:ℚ)) _ gp
      have g0 : (2:ℚ)^r*(c.k+1)*(x^(degree r):ℕ)≤G c.k:=by exact_mod_cast ample
      push_cast at g0 ⊢
      nlinarith only [congrArg (·*(x:ℚ)^(degree r)) id,g0,
        mul_le_mul_of_nonneg_right (show PX-1≤(2:ℚ)^r by linarith) (show 0≤((c.k:ℚ)+1)*x^(degree r) by positivity)]
    exact (le_div_iff₀ (by exact_mod_cast pow_pos dx (degree r) : (0:ℚ)<(x^(degree r):ℕ))).mpr h

  apply OMA.FixedRankStep245212.contradiction c c.k 1 x big cf cl ?_ ?_ close
  · have B : 4≤base c.k c.L := by dsimp [base];nlinarith only [Nat.zero_le (c.k*c.L),Nat.zero_le c.k,Nat.zero_le c.L]
    calc
      2*r*2^r ≤ 2*(2^r)*2^r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self).le))
      _ = 2*4^r := by rw [show (4:ℕ)=2*2 by decide,mul_pow];ring
      _ ≤ 4^r*4^2 := by nlinarith only [Nat.zero_le (4^r)]
      _ = 4^(r+2) := (pow_add ..).symm
      _ ≤ x := Nat.pow_le_pow_left B _
  intro b
  have link : OMA.FixedRankProxy245212.deficit c*(G c.k:ℕ)=((c.k:ℚ)+1)*((∏i,exactX c i)-1) := by
    simpa only [OMA.FixedRankProxy245212.deficit,mul_comm] using id
  simpa only [one_mul] using OMA.FixedRankProxy245212.separated c b link

/-- The explicit polynomial degree depends only on the number of odd primes. -/
def exponent (r : ℕ) := (r+2)*degree r+r

open OMA.SingleMovingHeight245212 (all_k)

/-- The full A245212 equality bounds its dyadic prime power polynomially in
the largest odd exponent length at every fixed positive support size. -/
theorem original {r : ℕ} (k L : ℕ) (p e : Fin r→ℕ) (prime : ∀i,(p i).Prime)
    (odd : ∀i,Odd (p i)) (distinct : p.Injective) (positive : ∀i,0<e i)
    (longest : ∃i,e i+1=L) (cap : ∀i,e i+1≤L)
    (eqn : OeisA245212.a (2^k*total p e)=(σ 1 (2^k*total p e):ℤ)) :
    2^k≤OMA.SingleMovingHeight245212.constant (exponent r)*(L+1)^(2*exponent r) := by
  apply OMA.SingleMovingHeight245212.all_k
  intro hk
  let c : Family r := ⟨p,e,k,L,prime,positive,hk,longest,cap,distinct⟩
  have z:=coarse c odd eqn
  change G k < 2^r*(k+1)*((base k L)^(r+2))^(degree r) at z
  apply z.trans_le
  let b:=base k L
  have hb : 2≤b := by dsimp [base,b];nlinarith only [Nat.zero_le (k*L),Nat.zero_le k,Nat.zero_le L]
  have h:=Nat.pow_le_pow_left hb r
  calc
    _ ≤ b^r*(k+1)*(b^(r+2))^(degree r) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ = (k+1)*b^(exponent r) := by rw [exponent,pow_add b ((r+2)*degree r) r,pow_mul];ring
    _ ≤ 8*(k+1)*b^(exponent r) := Nat.mul_le_mul_right _ (by omega)

end OMA.FixedRankHeight245212

end

section

/- Explicit thresholds for the exact dyadic coefficient and a long prime
power; all parameters outside the exponents are the rank and a ratio bound. -/
namespace OMA.FixedTallScalar245212
open Nat OMA.FixedRankHeight245212 OMA.FixedRankStep245212
open OMA.ThreeMovingOriginal245212 (F G)

def h (r : ℕ) := 12*exponent r+4
def threshold (r C : ℕ) := 128 + 2*r*2^r + OMA.SingleMovingHeight245212.constant (exponent r) +
  (C+1) + 16*(h r*degree r+2)^2

theorem scale {r C m k L : ℕ} (large : threshold r C ≤ m) (width : L≤C*m)
    (dyad : 2^k≤OMA.SingleMovingHeight245212.constant (exponent r)*(L+1)^(2*exponent r)) :
    let x:=m^h r
    128≤x ∧ F k+G k≤x ∧ L≤x ∧ 2*r*2^r≤x ∧
      ∀ p e : ℕ, 2≤p → m≤e+1 → x^(degree r)<p^e := by
  dsimp only
  have raw:=large
  dsimp only [threshold] at raw
  have three : 3 ≤ m:=by omega
  have m0 : 0 < m:=by omega
  have mh : m ≤ m^h r:=Nat.le_self_pow (by dsimp [h];omega) _
  have mc : C < m:=by omega
  have Len : L+1 ≤ m^3 := by
    have prod:=Nat.mul_lt_mul_of_pos_right mc m0
    exact (show L+1 ≤ m^2 by nlinarith only [width,prod]).trans
      (Nat.pow_le_pow_right m0 (by decide))
  have c0 : OMA.SingleMovingHeight245212.constant (exponent r) ≤ m:=by omega
  have kd : 2^k ≤ m^(6*exponent r+1) := by
    calc
      _ ≤ _ := dyad
      _ ≤ m*(m^3)^(2*exponent r) := Nat.mul_le_mul c0 (Nat.pow_le_pow_left Len _)
      _ = _ := by rw [←pow_mul,pow_succ,show 3*(2*exponent r)=6*exponent r by ring];ring
  have km : k+1≤2^k:=Nat.lt_two_pow_self
  have fg : F k+G k=(k+1)*2^(k+1) := by
    dsimp [F,G];have:=Nat.two_pow_pos (k+1)
    nlinarith only [Nat.sub_add_cancel (show 1≤2^(k+1) by omega)]
  refine ⟨(by omega : 128 ≤ m).trans mh,?_,(Nat.le_succ L).trans (Len.trans
    (Nat.pow_le_pow_right m0 (by dsimp [h];omega))),(by omega : 2*r*2^r ≤ m).trans mh,?_⟩
  · rw [fg,pow_succ]
    calc
      _ ≤ m^(6*exponent r+1)*(m^(6*exponent r+1)*m) :=
        Nat.mul_le_mul (km.trans kd) (Nat.mul_le_mul kd (by omega))
      _ = m^((6*exponent r+1)+(6*exponent r+1)+1) := by rw [pow_succ,pow_add];ring
      _ ≤ m^h r := Nat.pow_le_pow_right m0 (by dsimp [h];omega)
  · intro p e pp ell
    let J:=h r*degree r
    have cutoff : 16*((J+1)+1)^2 ≤ m:=by change 16*(h r*degree r+2)^2 ≤ m;omega
    have pwr:=OMA.ComplementarySize245212.absorb cutoff
    have bigger : 2*m^J < m^(2*(J+1)) := by
      have more:=Nat.pow_le_pow_right m0 (show J+1≤2*(J+1) by omega)
      exact (show 2*m^J < m^(J+1) by rw [_root_.pow_succ'];exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos m0 _)).trans_le more
    have z:=bigger.trans_le (pwr.trans (Nat.pow_le_pow_right (by decide) ell))
    rw [_root_.pow_succ'] at z
    have le:=Nat.lt_of_mul_lt_mul_left z
    exact (by simpa only [←pow_mul,J] using le : (m^h r)^degree r<2^e).trans_le (Nat.pow_le_pow_left pp e)

end OMA.FixedTallScalar245212

end

section

/- Every solution with large dyadic exponent and large maximum length has
an exact mixed equality with precisely one retained base, at the longest slot. -/
namespace OMA.FixedModeOriginal245212
open Nat Finset OMA.FixedRankGap245212 OMA.FixedModeRestore245212
open OMA.FixedTallScalar245212 (threshold h)
open OMA.FixedRankStep245212 (degree)
open OMA.ThreeMovingOriginal245212 (F G)
open scoped ArithmeticFunction.sigma
open OMA.Smooth245212 (total)
open OMA.FixedRankHeight245212 (identities)

def exponent (r : ℕ):=h r*degree r

theorem original {r : ℕ} (c : Family r) (odd : ∀i,Odd (c.p i))
    (klarge : 256≤c.k) (large : threshold r 1≤c.L)
    (v : Fin r) (long : c.e v+1=c.L)
    (eqn : OeisA245212.a (2^c.k*total c.p c.e)=(σ 1 (2^c.k*total c.p c.e):ℤ)) :
    ∃ (b : Fin r→Option Bool) (Q : ℕ), c.L≤Q ∧ Q≤c.L^exponent r ∧
    (∀i,b i=if c.p i^c.e i≤Q then none else some (decide (c.p i≤Q))) ∧
    (F c.k+G c.k)*dust c b=F c.k*NX c b+G c.k*NY c b ∧
    b v=some true ∧ (∀i,i≠v → b i≠some true) ∧
    (F c.k:ℚ)*ox c b ∅ v≤(G c.k:ℚ)*((c.p v:ℚ)-1)*oy c b ∅ v := by
  have dyad:=OMA.FixedRankHeight245212.original c.k c.L c.p c.e c.prime odd c.inj c.positive c.longest c.cap eqn
  have actual:=OMA.FixedRankHeight245212.physical c c.k odd c.inj eqn
  obtain ⟨big,coef,lc,rate,pow⟩:=OMA.FixedTallScalar245212.scale large (by simp only [one_mul,le_refl] : c.L≤1*c.L) dyad
  let x:=c.L^h r
  have post : x^(degree r)<c.p v^c.e v:=pow _ _ (c.prime v).two_le long.ge
  obtain ⟨b,Q,xQ,Qcap,rule,hit⟩:=OMA.FixedModeWitness245212.witness c (F c.k) (G c.k) x big coef lc rate actual
  have id:=OMA.FixedRankHeight245212.identities c.k
  have Fcap : c.k*G c.k≤F c.k:=by omega
  have unit (i) : ¬c.p i∣2^(c.k+1):=by
    intro dv
    have two:=(c.prime i).dvd_of_dvd_pow dv
    have g:=(c.prime i).odd_iff.mp (odd i)
    exact Nat.not_dvd_of_pos_of_lt (by decide) g two
  have kL : c.k+1≤c.L := by
    have dpos : 0<degree r:=pow_pos (by omega) _
    have xp : x≤x^(degree r):=Nat.le_self_pow dpos.ne' _
    have two : x^(degree r)<2^(c.e v):=pow 2 _ (by decide) long.ge
    have mul : 2^(c.k+1)≤F c.k+G c.k:=by rw [id.2.1];exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have less:=((mul.trans coef).trans xp).trans_lt two
    have exp : c.k+1<c.e v := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp less
    omega
  have base i (keep : b i=some true) : c.p i≤c.L:=by simpa [max_eq_right kL] using retained id.2.1 unit hit i keep
  have mv : b v≠none:=by rw [rule];simp [(Qcap.trans_lt post).not_ge]
  obtain ⟨keep,unique,negative⟩:=OMA.FixedModeForce245212.force c b id.1 Fcap klarge v long mv base hit actual
  exact ⟨b,Q,lc.trans xQ,by simpa only [x,exponent,pow_mul] using Qcap,rule,hit,keep,unique,negative⟩

end OMA.FixedModeOriginal245212

end

section

/- Natural-number coefficient factors for the uniquely retained prime:
the selected exact prefix, dropped divisor-count product, and the score. -/
namespace OMA.FixedModeProduct245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.FixedRankGap245212
open OMA.TwoTallLocal245212 OMA.ThreeMovingLocal245212
open OMA.ThreeMovingOriginal245212 (F G)
open scoped ArithmeticFunction.sigma Function
open OMA.ComplementaryLocal245212 (binary)
open OMA.FixedRankHeight245212 (identities)
variable {r : ℕ}

def exactSet (b : Fin r→Option Bool) := univ.filter (fun i=>b i=none)
def dropped (b : Fin r→Option Bool) := univ.filter (fun i=>b i=some false)
def pref (c : Family r) (b : Fin r→Option Bool) := 2^c.k*∏i∈exactSet b,c.p i^c.e i
def mult (c : Family r) (b : Fin r→Option Bool) := ∏i∈dropped b,(c.e i+1)

theorem partition {b : Fin r→Option Bool} {v : Fin r} (keep : b v=some true) (only : ∀i,i≠v → b i≠some true) :
    Disjoint (exactSet b) (dropped b) ∧ exactSet b∪dropped b=univ.erase v := by
  constructor
  · refine disjoint_left.mpr ?_;intro i h1 h2
    have a:=(mem_filter.mp h1).2;have z:=(mem_filter.mp h2).2
    simp_all
  · ext i
    by_cases iv : i=v
    · subst i;simp [exactSet,dropped,keep]
    · have n:=only i iv
      cases h : b i with
      | none=>simp [exactSet,dropped,h,iv]
      | some t=>cases t <;> simp_all [exactSet,dropped]

theorem prefix_moments (c : Family r) (odd : ∀i,Odd (c.p i)) (b : Fin r→Option Bool) :
    W (pref c b)=F c.k*(∏i∈exactSet b,W (c.p i^c.e i)) ∧
    σ 1 (pref c b)=G c.k*(∏i∈exactSet b,σ 1 (c.p i^c.e i)) ∧
    2*(pref c b)*(σ 0 (pref c b))=(F c.k+G c.k)*(∏i∈exactSet b,((c.e i+1)*c.p i^c.e i)) := by
  let s:=exactSet b
  let a i:=c.p i^c.e i
  have cop : (2^c.k).Coprime (∏i∈s,a i):=Nat.coprime_prod_right_iff.mpr (fun i _=>
    ((Nat.coprime_two_left.mpr (odd i)).pow_left _).pow_right _)
  have pw : (s:Set (Fin r)).Pairwise (Nat.Coprime on a):=fun i _ j _ ij=>
    (((Nat.coprime_primes (c.prime i) (c.prime j)).mpr (c.inj.ne ij)).pow_left _).pow_right _
  have Wp:=IsMultiplicative.map_prod a w_mult s pw
  have Sp:=IsMultiplicative.map_prod a (isMultiplicative_sigma (k:=1)) s pw
  have Tp:=IsMultiplicative.map_prod a (isMultiplicative_sigma (k:=0)) s pw
  have gf : σ 1 (2^c.k)=G c.k := by
    dsimp [G];zify [Nat.cast_sub (show 1≤2^(c.k+1) from Nat.two_pow_pos _)]
    exact (OMA.ComplementaryLocal245212.binary c.k).1
  have ff : W (2^c.k)=F c.k := by exact_mod_cast (OMA.ComplementaryLocal245212.binary c.k).2
  change W (2^c.k*∏i∈s,a i)=_ ∧ σ 1 (2^c.k*∏i∈s,a i)=_ ∧ 2*(2^c.k*∏i∈s,a i)*σ 0 (2^c.k*∏i∈s,a i)=_
  rw [w_mult.map_mul_of_coprime cop,isMultiplicative_sigma.map_mul_of_coprime cop,
    isMultiplicative_sigma.map_mul_of_coprime cop,ff,gf,Wp,Sp,Tp]
  refine ⟨rfl,rfl,?_⟩
  simp only [a,sigma_zero_apply_prime_pow (c.prime _),sigma_zero_apply_prime_pow Nat.prime_two,
    (OMA.FixedRankHeight245212.identities c.k).2.1,pow_succ 2,prod_mul_distrib,s]
  ring

theorem others (c : Family r) {b : Fin r→Option Bool} {v : Fin r} (keep : b v=some true)
    (only : ∀i,i≠v → b i≠some true) :
    (∏i∈univ.erase v,Dn (c.p i) (c.e i) (b i))=(∏i∈exactSet b,((c.e i+1)*c.p i^c.e i))*mult c b ∧
    (∏i∈univ.erase v,Nx (c.p i) (c.e i) (b i))=(∏i∈exactSet b,W (c.p i^c.e i))*mult c b ∧
    (∏i∈univ.erase v,Ny (c.p i) (c.e i) (b i))=∏i∈exactSet b,σ 1 (c.p i^c.e i) := by
  have ⟨dis,part⟩:=partition keep only
  have ed i (hi : i∈exactSet b) := (mem_filter.mp hi).2
  have dd i (hi : i∈dropped b) := (mem_filter.mp hi).2
  rw [←part]
  simp only [prod_union dis]
  have denE : (∏i∈exactSet b,Dn (c.p i) (c.e i) (b i))=_ :=
    prod_congr rfl (fun i hi=>show Dn (c.p i) (c.e i) (b i)=(c.e i+1)*c.p i^c.e i by rw [ed i hi];rfl)
  have denD : (∏i∈dropped b,Dn (c.p i) (c.e i) (b i))=mult c b:=
    prod_congr rfl (fun i hi=>by rw [dd i hi];rfl)
  have wxE : (∏i∈exactSet b,Nx (c.p i) (c.e i) (b i))=_ :=
    prod_congr rfl (fun i hi=>show Nx (c.p i) (c.e i) (b i)=W (c.p i^c.e i) by rw [ed i hi];rfl)
  have wxD : (∏i∈dropped b,Nx (c.p i) (c.e i) (b i))=mult c b:=
    prod_congr rfl (fun i hi=>by rw [dd i hi];rfl)
  have syE : (∏i∈exactSet b,Ny (c.p i) (c.e i) (b i))=_ :=
    prod_congr rfl (fun i hi=>show Ny (c.p i) (c.e i) (b i)=σ 1 (c.p i^c.e i) by rw [ed i hi];rfl)
  have syD : (∏i∈dropped b,Ny (c.p i) (c.e i) (b i))=1:=
    Finset.prod_eq_one (fun i hi=>by rw [dd i hi];rfl)
  rw [denE,denD,wxE,wxD,syE,syD,mul_one]
  exact ⟨rfl,rfl,rfl⟩

theorem equation (c : Family r) (odd : ∀i,Odd (c.p i)) {b : Fin r→Option Bool} {v : Fin r}
    (keep : b v=some true) (only : ∀i,i≠v → b i≠some true)
    (hit : (F c.k+G c.k)*dust c b=F c.k*NX c b+G c.k*NY c b) :
    let H:=2*(pref c b)*σ 0 (pref c b)
    let B:=c.e v+1; let C:=mult c b; let q:=c.p v; let u:=q-1
    H*B*C*u^2=q*(W (pref c b)*C*(B*u-1)+σ 1 (pref c b)*u) := by
  obtain ⟨av,sv,hv⟩:=prefix_moments c odd b
  obtain ⟨d,x,y⟩:=others c keep only
  dsimp only
  rw [av,sv,hv]
  unfold dust NX NY at hit
  rw [←prod_erase_mul _ _ (mem_univ v),←prod_erase_mul _ (fun i=>Nx _ _ _) (mem_univ v),
    ←prod_erase_mul _ (fun i=>Ny _ _ _) (mem_univ v)] at hit
  rw [d,x,y,keep] at hit
  simp only [Dn,Nx,Ny,den,xn,yn,if_true] at hit
  linear_combination hit

end OMA.FixedModeProduct245212

end

section

/- The restoration sign is strict. A dropped coordinate forces a strict
score increase; if none is dropped, equality is the excluded last-prime pole. -/
namespace OMA.FixedModeSign245212
open Finset Nat ArithmeticFunction OMA.Smooth245212 OMA.FixedRankGap245212 OMA.FixedModeRestore245212
open OMA.FixedModeProduct245212 OMA.TwoTallLocal245212
open OMA.ThreeMovingOriginal245212 (F G)
open scoped ArithmeticFunction.sigma

theorem drop_sign {r : ℕ} (c : Family r) {b : Fin r→Option Bool} {v : Fin r}
    {f g : ℕ} (fp : 0<f) (keep : b v=some true) (only : ∀i,i≠v → b i≠some true)
    (d : (dropped b).Nonempty) (hit : (f+g)*dust c b=f*NX c b+g*NY c b)
    (actual : score f g (exactX c) (exactY c)=(f+g:ℕ)) :
    (f:ℚ)*ox c b ∅ v<g*((c.p v:ℚ)-1)*oy c b ∅ v := by
  let V:=val c b f g
  have same:=OMA.FixedModeRestore245212.same c b f g hit actual
  have step (s : Finset (Fin r)) {i} (fr : i∉s) (drop : b i=some false) : V s<V (insert i s):=by
    have x:=caps c b s i
    have inc:=OMA.MiddleChange245212.dropped (f:=f) (g:=g) (c.prime i) (c.positive i) x.1 x.2.1
    have z:=change c b f g s fr
    rw [drop] at z
    have ni : 0<(f:ℚ)/(2*(c.p i:ℚ)):=by have:=(c.prime i).pos;positivity
    exact sub_pos.mp (z ▸ ni.trans_le inc)
  have adv (s : Finset (Fin r)) {i} (iv : i≠v) (fr : i∉s): V s≤V (insert i s):=by
    cases tag : b i with
    | none=>have q:=change c b f g s fr;rw [tag,OMA.MiddleChange245212.exact_inc] at q;exact (sub_eq_zero.mp q).symm.le
    | some t=>cases t with
      | false=>exact (step s fr tag).le
      | true=>exact False.elim (only i iv tag)
  have finish (s : Finset (Fin r)) (hv : v∈s) : V s≤V univ:=by
    have grow (t : Finset (Fin r)) : V s≤V (t∪s):=by
      induction t using Finset.induction_on with
      | empty=>simp
      | @insert i t fresh ih=>
        by_cases it : i∈t∪s
        · simpa only [insert_union,insert_eq_of_mem it] using ih
        · have iv : i≠v:=fun h=>it (h ▸ mem_union_right _ hv)
          simpa only [insert_union] using ih.trans (adv (t∪s) iv it)
    have union : (univ:Finset (Fin r))∪s=univ:=Finset.union_eq_left.mpr (subset_univ _)
    simpa only [union] using grow univ
  obtain ⟨i,im⟩:=d
  have fl : b i=some false:=(mem_filter.mp im).2
  have iv : i≠v:=by rintro rfl;simp_all
  have plus:=step {v} (by simpa using iv : i∉({v}:Finset (Fin r))) fl
  have minus : V {v}-V ∅<0:=sub_neg.mpr ((plus.trans_le
    (finish (insert i {v}) (mem_insert_of_mem (mem_singleton_self v)))).trans_eq same.symm)
  have formula:=change c b f g ∅ (notMem_empty v)
  rw [insert_empty,keep,OMA.MiddleChange245212.retained (c.prime v)] at formula
  have den : 0<((c.e v:ℚ)+1)*((c.p v:ℚ)-1)^2*(c.p v:ℚ)^c.e v:=by
    have : (1:ℚ)<c.p v:=by exact_mod_cast (c.prime v).one_lt
    positivity
  change val c b f g {v}-val c b f g ∅<0 at minus
  rw [formula] at minus
  exact sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ den).mp minus)

theorem side {r : ℕ} (c : Family r) (odd : ∀i,Odd (c.p i)) {b : Fin r→Option Bool} {v : Fin r}
    (keep : b v=some true) (only : ∀i,i≠v → b i≠some true)
    (weak : (F c.k:ℚ)*ox c b ∅ v≤(G c.k:ℚ)*((c.p v:ℚ)-1)*oy c b ∅ v)
    (hit : (F c.k+G c.k)*dust c b=F c.k*NX c b+G c.k*NY c b)
    (actual : score (F c.k) (G c.k) (exactX c) (exactY c)=(F c.k+G c.k:ℕ))
    (original : OeisA245212.a (2^c.k*total c.p c.e)=(σ 1 (2^c.k*total c.p c.e):ℤ)) :
    mult c b*W (pref c b)<(c.p v-1)*σ 1 (pref c b) := by
  let t:=(univ:Finset (Fin r)).erase v
  let de i:=Dn (c.p i) (c.e i) (b i)
  let D:=∏i∈t,de i
  have pos : (0:ℚ)<D:=by exact_mod_cast prod_pos (fun i _=>Dpos (c.prime i) _ (b i))
  have oxD : ox c b ∅ v*(D:ℚ)=((∏i∈t,Nx (c.p i) (c.e i) (b i)):ℕ) := by
    dsimp only [ox,xx,tag,notMem_empty,if_false,D];push_cast;rw [←prod_mul_distrib]
    exact prod_congr rfl (fun i _=>(moments (c.prime i) (c.e i) (b i)).1)
  have oyD : oy c b ∅ v*(D:ℚ)=((∏i∈t,Ny (c.p i) (c.e i) (b i)):ℕ) := by
    dsimp only [oy,yy,tag,notMem_empty,if_false,D];push_cast;rw [←prod_mul_distrib]
    exact prod_congr rfl (fun i _=>(moments (c.prime i) (c.e i) (b i)).2)
  have ⟨wp,sp,_⟩:=prefix_moments c odd b
  have ⟨_,x,y⟩:=others c keep only
  change (∏i∈t,_) = _ at x y
  rw [x] at oxD
  rw [y] at oyD
  have left : ((F c.k:ℚ)*ox c b ∅ v)*D=(mult c b*W (pref c b):ℕ):=by
    rw [mul_assoc,oxD,wp];push_cast;ring
  have right : ((G c.k:ℚ)*((c.p v:ℚ)-1)*oy c b ∅ v)*D=((c.p v-1)*σ 1 (pref c b):ℕ):=by
    rw [mul_assoc,oyD,sp];push_cast [Nat.cast_sub (c.prime v).pos];ring
  by_cases drop : (dropped b).Nonempty
  · have fp : 0<F c.k:=by dsimp [F];omega
    have sign:=drop_sign c fp keep only drop hit actual
    have z:=mul_lt_mul_of_pos_right sign pos
    rwa [left,right,Nat.cast_lt] at z
  · have emp : dropped b=∅:=not_nonempty_iff_eq_empty.mp drop
    have C : mult c b=1:=by simp [mult,emp]
    rw [C,one_mul]
    have le:=mul_le_mul_of_nonneg_right weak pos.le
    rw [left,right,C,one_mul,Nat.cast_le] at le
    refine lt_of_le_of_ne le ?_
    intro eq
    have part:=(partition keep only).2
    rw [emp,union_empty] at part
    have joined : pref c b*(c.p v)^c.e v=2^c.k*total c.p c.e:=by
      dsimp [pref,total];rw [part,mul_assoc,prod_erase_mul _ _ (mem_univ v)]
    have eqn : OeisA245212.a (pref c b*(c.p v)^c.e v)=(σ 1 (pref c b*(c.p v)^c.e v):ℤ):=by rwa [joined]
    have cop : (pref c b).Coprime (c.p v):=by
      dsimp only [pref];apply Nat.Coprime.mul_left
      · exact (Nat.coprime_two_left.mpr (odd v)).pow_left _
      · apply Nat.coprime_prod_left_iff.mpr
        intro i im
        have iv:=ne_of_mem_erase (part ▸ im)
        exact (((Nat.coprime_primes (c.prime i) (c.prime v)).mpr (c.inj.ne iv)).pow_left _)
    have pp : 0<pref c b:=mul_pos (Nat.two_pow_pos _) (prod_pos (fun i _=>pow_pos (c.prime i).pos _))
    have pn : c.p v≠2:=by have:=(c.prime v).odd_iff.mp (odd v);omega
    have no:=OMA.PrimePowerDiv245212.nonzero pp (c.prime v) pn cop (c.e v) eqn
    apply no
    have ez:=congrArg (fun x:ℕ=>(x:ℤ)) eq
    push_cast [Nat.cast_sub (c.prime v).pos] at ez
    exact sub_eq_zero.mpr ez

end OMA.FixedModeSign245212

end

section

/- The original equality produces the integer pole equation, strict side,
and a polynomially bounded exact cofactor at every fixed rank for k≥256. -/
namespace OMA.FixedModeArithmetic245212
open Nat Finset ArithmeticFunction OMA.FixedRankGap245212 OMA.FixedModeProduct245212
open OMA.Smooth245212 (W total)
open OMA.ThreeMovingOriginal245212 (F G)
open scoped ArithmeticFunction.sigma

def exponent (r : ℕ) := 2*OMA.FixedRankHeight245212.exponent r+1+
  OMA.FixedModeOriginal245212.exponent r*r

theorem rank_pref {r} (c : Family r) (b : Fin r→Option Bool) :
    (pref c b).primeFactors.card≤r+1 := by
  let s:=(univ : Finset (Fin r)).image c.p
  have cover : (pref c b).primeFactors⊆insert 2 s:=by
    intro z zm
    have pr:=prime_of_mem_primeFactors zm
    have dv:=dvd_of_mem_primeFactors zm
    obtain two|prod:=pr.dvd_mul.mp dv
    · have same:=(Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow two)
      exact mem_insert.mpr (Or.inl same)
    · obtain ⟨i,_,di⟩:=(pr.prime.dvd_finsetProd_iff _).mp prod
      have :=(Nat.prime_dvd_prime_iff_eq pr (c.prime i)).mp (pr.dvd_of_dvd_pow di)
      exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,this.symm⟩)
  have card : s.card=r:=by dsimp [s];rw [card_image_of_injective _ c.inj];simp
  exact (card_le_card cover).trans ((card_insert_le _ _).trans_eq (by rw [card]))

theorem small {r} (c : Family r) (odd : ∀i,Odd (c.p i)) (b : Fin r→Option Bool) {Q : ℕ}
    (large : OMA.FixedTallScalar245212.threshold r 1≤c.L)
    (Qcap : Q≤c.L^OMA.FixedModeOriginal245212.exponent r)
    (rule : ∀i,b i=if c.p i^c.e i≤Q then none else some (decide (c.p i≤Q)))
    (eqn : OeisA245212.a (2^c.k*total c.p c.e)=(σ 1 (2^c.k*total c.p c.e):ℤ)) :
    pref c b≤(c.L+1)^exponent r := by
  let E:=OMA.FixedRankHeight245212.exponent r
  let D:=OMA.FixedModeOriginal245212.exponent r
  let t:=c.L+1
  have e:=OMA.FixedRankHeight245212.original c.k c.L c.p c.e c.prime odd c.inj c.positive c.longest c.cap eqn
  have C : OMA.SingleMovingHeight245212.constant E≤t:=by
    dsimp only [OMA.FixedTallScalar245212.threshold] at large
    dsimp only [t,E];omega
  have two : 2^c.k≤t^(2*E+1):=e.trans (by rw [pow_succ'];exact Nat.mul_le_mul_right _ C)
  have per i (mem:i∈exactSet b) : c.p i^c.e i≤t^D:=by
    have none:=(mem_filter.mp mem).2
    rw [rule] at none
    have v : c.p i^c.e i≤Q:=by split at none <;> simp_all
    exact (v.trans Qcap).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have ec : (exactSet b).card≤r:=by simpa using card_le_card (subset_univ (exactSet b))
  have powers : (∏i∈exactSet b,c.p i^c.e i)≤t^(D*r):=by
    calc
      _ ≤ ∏_i∈exactSet b,t^D:=prod_le_prod' per
      _ = t^(D*(exactSet b).card):=by simp [←pow_mul]
      _ ≤ _:=Nat.pow_le_pow_right (by dsimp [t];omega) (Nat.mul_le_mul_left _ ec)
  rw [exponent,pow_add]
  exact Nat.mul_le_mul two powers

theorem original {r} (c : Family r) (odd : ∀i,Odd (c.p i))
    (klarge : 256≤c.k) (large : OMA.FixedTallScalar245212.threshold r 1≤c.L)
    (v : Fin r) (long : c.e v+1=c.L)
    (eqn : OeisA245212.a (2^c.k*total c.p c.e)=(σ 1 (2^c.k*total c.p c.e):ℤ)) :
    ∃ h q C : ℕ, 0<h ∧ h.primeFactors.card≤r+1 ∧ 2≤q ∧ 0<c.L ∧ 0<C ∧
      h≤(c.L+1)^exponent r ∧ C*W h<(q-1)*σ 1 h ∧
      (2*h*σ 0 h)*c.L*C*(q-1)^2=q*(W h*C*(c.L*(q-1)-1)+σ 1 h*(q-1)) := by
  obtain ⟨b,Q,_,Qcap,rule,hit,keep,only,weak⟩:=OMA.FixedModeOriginal245212.original c odd klarge large v long eqn
  have actual:=OMA.FixedRankHeight245212.physical c c.k odd c.inj eqn
  have hp : 0<pref c b:=mul_pos (Nat.two_pow_pos _) (prod_pos (fun i _=>pow_pos (c.prime i).pos _))
  have Cp : 0 < mult c b:=prod_pos (fun _ _=>Nat.succ_pos _)
  refine ⟨pref c b,c.p v,mult c b,hp,rank_pref c b,(c.prime v).two_le,by omega,Cp,
    small c odd b large Qcap rule eqn,OMA.FixedModeSign245212.side c odd keep only weak hit actual eqn,?_⟩
  simpa only [long] using equation c odd keep only hit

end OMA.FixedModeArithmetic245212

end

section

/- The fixed-support dyadic estimate directly on the original integer, without
an ordered factorization as input. The nonempty hypothesis removes pure powers of two. -/
namespace OMA.FixedRankInteger245212
open Nat Finset OMA.Smooth245212 OMA.FixedRankHeight245212
open scoped ArithmeticFunction.sigma

def support (n : ℕ) := n.primeFactors.erase 2
def longest (n : ℕ) := (support n).sup (fun p=>n.factorization p+1)
def polynomial (r L : ℕ) := OMA.SingleMovingHeight245212.constant (exponent r)*(L+1)^(2*exponent r)

end OMA.FixedRankInteger245212

end

section

/- A uniform one-sided integer gap for any number of factors of the form
g*z+1. The multiplier depends on the coefficients and the number of factors,
but not on the positive variables z or the numerator U. -/
namespace OMA.PositiveProductGap245212
open Finset
variable {ι : Type*} [DecidableEq ι]

def cost : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,A => 2*(A+1)*cost n (2*(A+1)^2)

private theorem cost_pos (n A : ℕ) : 0<cost n A := by
  induction n generalizing A with
  | zero => simp [cost]
  | succ n ih => exact Nat.mul_pos (by positivity) (ih _)

private theorem error {s : Finset ι} (g z : ι→ℕ) (m : ℕ)
    (lower : ∀i∈s, m≤z i) (positive : ∀i∈s, 0<z i) :
    let P:=∏i∈s,z i
    let Q:=∏i∈s,(g i*z i+1)
    let c:=∏i∈s,g i
    let A:=∏i∈s,(g i+1)
    c*P ≤ Q ∧ Q ≤ A*P ∧ m*Q ≤ m*(c*P)+A*P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have lo:=lower i (mem_insert_self ..)
    have po:=positive i (mem_insert_self ..)
    obtain ⟨lb,ub,err⟩:=ih (fun j hj=>lower j (mem_insert_of_mem hj))
      (fun j hj=>positive j (mem_insert_of_mem hj))
    simp only [prod_insert hi]
    refine ⟨?_,?_,?_⟩
    · have h:=Nat.mul_le_mul (Nat.le_succ (g i*z i)) lb
      simpa only [mul_comm,mul_assoc,mul_left_comm] using h
    · have h:=Nat.mul_le_mul (show g i*z i+1≤(g i+1)*z i by nlinarith only [po]) ub
      simpa only [mul_comm,mul_assoc,mul_left_comm] using h
    · have h:=Nat.mul_le_mul_left (g i*z i) err
      have small:=Nat.mul_le_mul lo ub
      nlinarith only [h,small]

theorem gap (n A : ℕ) (s : Finset ι) (g z : ι→ℕ) {U V R : ℕ}
    (count : s.card=n) (pos : ∀i∈s,0<z i) (rp : 0<R)
    (budget : V*(∏i∈s,(g i+1))≤A)
    (eqn : U*(∏i∈s,z i)=R+V*(∏i∈s,(g i*z i+1))) :
    (∏i∈s,z i)≤cost n A*R := by
  induction n generalizing A s U V with
  | zero =>
    have empty:=Finset.card_eq_zero.mp count
    simpa [empty,cost] using (show 1≤R from rp)
  | succ n ih =>
    by_cases small : ∃i∈s,z i≤2*(A+1)
    · obtain ⟨i,mem,lim⟩:=small
      let t:=s.erase i
      have mult (x : ι→ℕ) : x i*(∏j∈t,x j)=∏j∈s,x j := by
        rw [mul_comm];exact prod_erase_mul _ _ mem
      have zp:=pos i mem
      have cb : (V*(g i*z i+1))*(∏j∈t,(g j+1))≤2*(A+1)^2 := calc
        _ ≤ z i*(V*(∏j∈s,(g j+1))) := by
          rw [←mult (fun j=>g j+1)]
          have h:=Nat.mul_le_mul_left (V*(∏j∈t,(g j+1)))
            (show g i*z i+1≤z i*(g i+1) by nlinarith only [zp])
          simpa only [mul_comm,mul_assoc,mul_left_comm] using h
        _ ≤ 2*(A+1)*(A+1) := Nat.mul_le_mul lim (budget.trans (Nat.le_succ _))
        _ = _ := by ring
      have eq : (U*z i)*(∏j∈t,z j)=R+(V*(g i*z i+1))*(∏j∈t,(g j*z j+1)) := by
        rw [Nat.mul_assoc,Nat.mul_assoc,mult z,mult (fun j=>g j*z j+1)]
        exact eqn
      have smaller:=ih (2*(A+1)^2) t (by dsimp [t];rw [card_erase_of_mem mem,count];omega)
        (fun j hj=>pos j (mem_of_mem_erase hj)) cb eq
      rw [←mult z]
      exact (Nat.mul_le_mul lim smaller).trans_eq (by simp only [cost,Nat.mul_assoc])
    · have lo i (mem:i∈s) : 2*(A+1)≤z i:=by
        have no : ¬z i≤2*(A+1):=fun h=>small ⟨i,mem,h⟩
        omega
      obtain ⟨lb,_,err⟩:=error g z (2*(A+1)) lo pos
      let P:=∏i∈s,z i
      let Q:=∏i∈s,(g i*z i+1)
      let c:=∏i∈s,g i
      let B:=∏i∈s,(g i+1)
      change c*P≤Q at lb
      change 2*(A+1)*Q≤2*(A+1)*(c*P)+B*P at err
      change U*P=R+V*Q at eqn
      have uc : V*c<U := by
        by_contra! rev
        have h:=Nat.mul_le_mul_right P rev
        have l:=Nat.mul_le_mul_left V lb
        nlinarith only [h,l,eqn,rp]
      have h:=Nat.mul_le_mul_right P (Nat.succ_le_of_lt uc)
      have extra:=Nat.mul_le_mul_left V err
      have cap:=Nat.mul_le_mul_right P budget
      change V*B*P≤A*P at cap
      have joined:=Nat.mul_le_mul_left (2*(A+1)) h
      have id:=congrArg (2*(A+1)*·) eqn
      have pr : P≤2*R := by
        by_contra! bad
        have worse:=Nat.mul_lt_mul_of_pos_left bad (Nat.succ_pos A)
        nlinarith only [extra,cap,joined,id,worse,Nat.zero_le P]
      change P≤cost (n+1) A*R
      have big : 2≤cost (n+1) A:=
        calc
          2 ≤ 2*(A+1) := by omega
          _ ≤ _ := Nat.le_mul_of_pos_right _ (cost_pos n _)
      exact pr.trans (Nat.mul_le_mul_right R big)

end OMA.PositiveProductGap245212

end

section

/- Quantitative separation below rational targets for products of normalized
weighted divisor sums. The bound does not contain any prime power. -/
namespace OMA.WeightedUpperGap245212
open Nat Finset ArithmeticFunction OMA.Smooth245212
open scoped ArithmeticFunction.sigma
variable {ι : Type*} [DecidableEq ι]

def mass (p e : ℕ) := (e+1)*p^e
def coeff (p e : ℕ) := p*((e+1)*(p-1)-1)
def boundedCost (r V T B : ℕ) :=
  (T^r*(B^2)^r)*OMA.PositiveProductGap245212.cost r (V*(B*(T*B)+1)^r)

theorem local_moment {p : ℕ} (pr : p.Prime) (e : ℕ) :
    (p-1)^2*W (p^e)=coeff p e*p^e+1 := by
  have base : 1≤(e+1)*(p-1):=Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt pr.one_lt)
  unfold coeff
  zify [Nat.cast_sub pr.pos,Nat.cast_sub base]
  exact (OMA.ComplementaryLocal245212.moments pr e).2

theorem bounded {s : Finset ι} (p e : ι→ℕ) (V U R T B : ℕ)
    (pr : ∀i∈s,(p i).Prime) (base : ∀i∈s,p i≤B) (len : ∀i∈s,e i+1≤T) (rp : 0<R)
    (eqn : U*(∏i∈s,mass (p i) (e i))=R+V*(∏i∈s,W ((p i)^(e i)))) :
    (∏i∈s,mass (p i) (e i))≤boundedCost s.card V T B*R := by
  let z i:=p i^e i
  let g i:=coeff (p i) (e i)
  let L:=∏i∈s,(p i-1)^2
  let M:=∏i∈s,(e i+1)
  let P:=∏i∈s,z i
  let Wp:=∏i∈s,W (p i^e i)
  have mass_eq : (∏i∈s,mass (p i) (e i))=M*P:=by simp only [mass,prod_mul_distrib,M,P,z]
  have weights : L*Wp=∏i∈s,(g i*z i+1):=by
    dsimp only [L,Wp]
    rw [←prod_mul_distrib]; exact prod_congr rfl (fun i hi=>local_moment (pr i hi) _)
  have lpos : 0<L:=prod_pos fun i hi=>pow_pos (Nat.sub_pos_of_lt (pr i hi).one_lt) _
  have gb : V*(∏i∈s,(g i+1))≤V*(B*(T*B)+1)^s.card:=by
    apply Nat.mul_le_mul_left
    calc
      _ ≤ ∏_i∈s,(B*(T*B)+1) := by
        apply prod_le_prod'
        intro i hi
        exact Nat.succ_le_succ (Nat.mul_le_mul (base i hi) ((Nat.sub_le _ _).trans
          (Nat.mul_le_mul (len i hi) ((Nat.sub_le _ _).trans (base i hi)))))
      _ = _ := by simp
  have gap : (U*L*M)*P=L*R+V*(∏i∈s,(g i*z i+1)):=by
    rw [←weights]
    rw [mass_eq] at eqn
    change U*(M*P)=R+V*Wp at eqn
    nlinarith only [congrArg (L*·) eqn]
  have res:=OMA.PositiveProductGap245212.gap _ _ s g z rfl
    (fun i hi=>pow_pos (pr i hi).pos _) (Nat.mul_pos lpos rp) gb gap
  have lcap : L≤(B^2)^s.card:=calc
    L ≤ ∏_i∈s,B^2 := prod_le_prod' fun i hi=>Nat.pow_le_pow_left ((Nat.sub_le _ _).trans (base i hi)) _
    _ = _ := by simp
  have mcap : M≤T^s.card:=calc
    M ≤ ∏_i∈s,T := prod_le_prod' len
    _ = _ := by simp
  rw [mass_eq]
  have out:=Nat.mul_le_mul mcap res
  let C:=OMA.PositiveProductGap245212.cost s.card (V*(B*(T*B)+1)^s.card)
  change M*P≤T^s.card*(C*(L*R)) at out
  exact out.trans (by
    have h:=Nat.mul_le_mul_left (T^s.card*C*R) lcap
    simpa only [boundedCost,C,mul_assoc,mul_comm,mul_left_comm] using h)

theorem local_range {p : ℕ} (pr : p.Prime) (e : ℕ) :
    mass p e≤W (p^e) ∧ (p-1)*W (p^e)≤p*mass p e ∧ W (p^e)≤2*mass p e := by
  have identity:=OMA.PrimePowerDiv245212.weighted pr e
  have lower : mass p e≤W (p^e):=by
    rw [w_pow pr];unfold mass
    simpa only [mul_comm] using single_le_sum (f:=fun i=>p^i*(i+1)) (fun i _=>Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self e))
  have upper : (p-1)*W (p^e)≤p*mass p e:=by dsimp [mass];omega
  have nz : 0<p-1:=Nat.sub_pos_of_lt pr.one_lt
  have p2 : p≤(p-1)*2:=by omega
  have h:=upper.trans (Nat.mul_le_mul_right (mass p e) p2)
  exact ⟨lower,upper,Nat.le_of_mul_le_mul_left (by simpa only [mul_assoc] using h) nz⟩

-- The rank-r target gap survives adding one sufficiently large prime.
theorem large_step {U V A T x y p K E R : ℕ}
    (left : U*T=E+V*A) (coarse : A≤T*(2^p))
    (old : T≤K*E) {prime : ℕ} (strong : 2*K*V*2^p≤prime-1)
    (massbound : (prime-1)*y≤prime*x) (pr : 2≤prime)
    (full : U*(T*x)=R+V*(A*y)) : T*x≤(2*K)*R := by
  have den : 0<prime-1:=by omega
  have add:=Nat.sub_add_cancel (show 1≤prime by omega)
  have localDiff : (prime-1)*y≤(prime-1)*x+x:=by nlinarith only [massbound,congrArg (·*x) add]
  have rem:=Nat.mul_le_mul_left (V*A) localDiff
  have e:=congrArg (·*((prime-1)*x)) left
  have f:=congrArg ((prime-1)*·) full
  have gap : (prime-1)*E*x ≤ (prime-1)*R + V*A*x:=by nlinarith only [rem,e,f]
  have h:=Nat.mul_le_mul_left ((prime-1)*x) old
  have b:=Nat.mul_le_mul_left K gap
  have err:=Nat.mul_le_mul_left (2*K*V*x) coarse
  have top:=Nat.mul_le_mul_right (T*x) strong
  have goal : (prime-1)*(T*x)≤(prime-1)*((2*K)*R) := by
    nlinarith only [h,b,err,top]
  exact Nat.le_of_mul_le_mul_left goal den

end OMA.WeightedUpperGap245212

end

section

/- A rational strictly above the normalized weighted moment is separated
from it independently of all the prime bases and prime powers. -/
namespace OMA.WeightedUniformGap245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.WeightedUpperGap245212
open scoped ArithmeticFunction.sigma
variable {ι : Type*} [DecidableEq ι]

def cutoff (r x K : ℕ) := 2*K*x*2^r+2
def constant : ℕ→ℕ→ℕ
  | 0,_ => 1
  | r+1,x => let K:=constant r x; 2*K+boundedCost (r+1) x x (cutoff r x K)

theorem cost_mono (n : ℕ) : Monotone (OMA.PositiveProductGap245212.cost n) := by
  induction n with
  | zero => intro _ _ _;rfl
  | succ n ih =>
    intro a b le
    dsimp only [OMA.PositiveProductGap245212.cost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.succ_le_succ le))
      (ih (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.succ_le_succ le) 2)))

theorem bound (n x : ℕ) (s : Finset ι) (p e : ι→ℕ) {U V R : ℕ}
    (count : s.card=n) (pr : ∀i∈s,(p i).Prime) (len : ∀i∈s,e i+1≤x)
    (vx : V≤x) (rp : 0<R)
    (eqn : U*(∏i∈s,mass (p i) (e i))=R+V*(∏i∈s,W ((p i)^(e i)))) :
    (∏i∈s,mass (p i) (e i))≤constant n x*R := by
  induction n generalizing s R with
  | zero =>
    have empty:=card_eq_zero.mp count
    simpa [empty,constant] using (show 1≤R from rp)
  | succ n ih =>
    let K:=constant n x
    let B:=cutoff n x K
    by_cases low : ∀i∈s,p i≤B
    · have h:=bounded p e V U R x B pr low len rp eqn
      rw [count] at h
      have c : boundedCost (n+1) V x B ≤ boundedCost (n+1) x x B := by
        unfold boundedCost
        exact Nat.mul_le_mul_left _ (cost_mono _ (Nat.mul_le_mul_right _ vx))
      exact h.trans (Nat.mul_le_mul_right R (c.trans (Nat.le_add_left _ _)))
    push Not at low
    obtain ⟨i,mem,high⟩:=low
    let t:=s.erase i
    have card : t.card=n:=by dsimp [t];rw [card_erase_of_mem mem,count];omega
    let M j:=mass (p j) (e j)
    let A j:=W ((p j)^(e j))
    let P:=∏j∈t,M j
    let Q:=∏j∈t,A j
    have combine (f : ι→ℕ) : (∏j∈t,f j)*f i=∏j∈s,f j := prod_erase_mul _ _ mem
    change U*(∏j∈s,M j)=R+V*(∏j∈s,A j) at eqn
    rw [←combine M,←combine A] at eqn
    change U*(P*M i)=R+V*(Q*A i) at eqn
    have loc:=local_range (pr i mem) (e i)
    change M i≤A i ∧ (p i-1)*A i≤p i*M i ∧ _ at loc
    have pv : V*Q<U*P:=by
      by_contra! bad
      have h:=Nat.mul_le_mul bad loc.1
      nlinarith only [h,eqn,rp]
    let E:=U*P-V*Q
    have ep : 0<E:=Nat.sub_pos_of_lt pv
    have prev : U*P=E+V*Q:=(Nat.sub_add_cancel pv.le).symm
    have old : P≤K*E:=ih t card (fun j mj=>pr j (mem_of_mem_erase mj))
      (fun j mj=>len j (mem_of_mem_erase mj)) ep prev
    have coarse : Q≤P*2^n:=calc
      Q ≤ ∏j∈t,(2*M j) := prod_le_prod' fun j hj=>(local_range (pr j (mem_of_mem_erase hj)) (e j)).2.2
      _ = _ := by simp [prod_mul_distrib,card,P,mul_comm]
    have strong : 2*K*V*2^n≤p i-1:=by
      change 2*K*x*2^n+2<p i at high
      have h:=Nat.mul_le_mul_right (2^n) (Nat.mul_le_mul_left (2*K) vx)
      omega
    have lift:=large_step prev coarse old strong loc.2.1 (pr i mem).two_le eqn
    change (∏j∈s,M j)≤_
    rw [←combine M]
    exact lift.trans (Nat.mul_le_mul_right R (Nat.le_add_right _ _))

end OMA.WeightedUniformGap245212

end

section

/- A single polynomial controls every cofactor of bounded rank, without
fixing its bases, exponents, or numerator of the rational target. -/
namespace OMA.WeightedGapPolynomial245212
noncomputable section
open Nat Finset ArithmeticFunction Polynomial OMA.WeightedUpperGap245212
open OMA.Smooth245212 (W w_mult)
open scoped ArithmeticFunction.sigma Function

def localCost : ℕ→Polynomial ℕ→Polynomial ℕ
  | 0,_ => 1
  | n+1,A => 2*(A+1)*localCost n (2*(A+1)^2)

def fixed : ℕ→Polynomial ℕ
  | 0 => 1
  | r+1 => let K:=fixed r; let B:=2*K*X*2^r+2
           2*K+(X^(r+1)*(B^2)^(r+1))*localCost (r+1) (X*(B*(X*B)+1)^(r+1))

def envelope (r : ℕ) : Polynomial ℕ := ∑j∈range (r+1),fixed j

theorem evaluate_local (n x : ℕ) (A : Polynomial ℕ) :
    (localCost n A).eval x=OMA.PositiveProductGap245212.cost n (A.eval x) := by
  induction n generalizing A with
  | zero => simp [localCost,OMA.PositiveProductGap245212.cost]
  | succ n ih => simp [localCost,OMA.PositiveProductGap245212.cost,ih]

theorem evaluate_fixed (r x : ℕ) : (fixed r).eval x=OMA.WeightedUniformGap245212.constant r x := by
  induction r with
  | zero => simp [fixed,OMA.WeightedUniformGap245212.constant]
  | succ r ih => simp [fixed,evaluate_local,ih,OMA.WeightedUniformGap245212.constant,
      OMA.WeightedUniformGap245212.cutoff,boundedCost]

theorem eval_height (P : Polynomial ℕ) (x : ℕ) :
    P.eval x≤P.eval 1*(x+1)^P.natDegree := by
  rw [eval_eq_sum,eval_eq_sum]
  simp only [Polynomial.sum,one_pow,mul_one,sum_mul]
  refine sum_le_sum fun i hi=>Nat.mul_le_mul_left _ ?_
  exact (Nat.pow_le_pow_left (Nat.le_succ _) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (P.le_natDegree_of_mem_supp i hi))

theorem original {h U V R r x : ℕ} (hp : 0<h) (rank : h.primeFactors.card≤r)
    (len : ∀p∈h.primeFactors,h.factorization p+1≤x) (vx : V≤x) (rp : 0<R)
    (eqn : U*(h*σ 0 h)=R+V*W h) : h*σ 0 h≤(envelope r).eval x*R := by
  let s:=h.primeFactors
  let z (p:ℕ):=p^h.factorization p
  have repr : h=∏p∈s,z p:=Nat.prod_primeFactors_pow_factorization hp.ne'
  have pr (p) (mp:p∈s) := prime_of_mem_primeFactors mp
  have pair : (s:Set ℕ).Pairwise (Coprime on z):=by
    intro p mp q mq ne
    exact (((coprime_primes (pr p mp) (pr q mq)).mpr ne).pow_left _).pow_right _
  have weight:=IsMultiplicative.map_prod z w_mult s pair
  have tau:=IsMultiplicative.map_prod z (isMultiplicative_sigma (k:=0)) s pair
  rw [←repr] at weight tau
  have lengths : (∏p∈s,(h.factorization p+1))=σ 0 h := by
    rw [tau]
    exact prod_congr rfl (fun p mp=>(sigma_zero_apply_prime_pow (pr p mp)).symm)
  have mass_eq : (∏p∈s,mass p (h.factorization p))=h*σ 0 h := by
    simp only [mass,prod_mul_distrib]
    change (∏p∈s,(h.factorization p+1))*(∏p∈s,z p)=_
    rw [lengths,←repr,mul_comm]
  have ineq:=OMA.WeightedUniformGap245212.bound s.card x s id (fun p=>h.factorization p)
    (U:=U) rfl pr len vx rp (by
      change U*(∏i∈s,mass i (h.factorization i))=R+V*(∏i∈s,W (z i))
      rwa [mass_eq,←weight])
  change (∏p∈s,mass p (h.factorization p))≤_ at ineq
  rw [mass_eq] at ineq
  have inc : (fixed s.card).eval x≤(envelope r).eval x:=by
    simp only [envelope,eval_finsetSum]
    exact single_le_sum (f:=fun j=>(fixed j).eval x) (fun _ _=>Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le rank))
  rw [evaluate_fixed] at inc
  exact ineq.trans (Nat.mul_le_mul_right R inc)

end
end OMA.WeightedGapPolynomial245212

end

section

/- Removal of all cofactor prime bases from the pole bound of a retained
prime. The remaining exponent is polynomially bounded in log of the cofactor. -/
namespace OMA.ArbitraryMixedGap245212
noncomputable section
open Nat Finset ArithmeticFunction Polynomial OMA.WeightedGapPolynomial245212
open OMA.Smooth245212 (W)
open scoped ArithmeticFunction.sigma
open OMA.CofactorCrossOriginal245212 (sigma_bound)

def poly (r : ℕ) : Polynomial ℕ :=
  let K:=2*envelope r
  2*K+2*K*(2*(envelope r).comp (X+2*K))

private theorem equations {H A S B C q u : ℕ} (qv : q=u+1) (up : 0<u)
    (bp : 0<B) (cp : 0<C) (ss : S≤H) (side : C*A<u*S)
    (hit : H*B*C*u^2=q*(A*C*(B*u-1)+S*u)) :
    ∃ E Δ : ℕ, 0<E ∧ 0<Δ ∧ E+q*A=u*H ∧ Δ+A=H ∧ B*E≤q*H ∧ q*Δ=E+H := by
  have qp : 0<q:=by omega
  have bu:=Nat.sub_add_cancel (show 1≤B*u from Nat.mul_pos bp up)
  have raw : B*u*C*(H*u)+q*(A*C)=B*u*C*(A*q)+q*(u*S):=by
    nlinarith only [hit,congrArg (fun z : ℕ=>q*(A*C)*z) bu]
  have strict : A*q<H*u:=by
    by_contra! no
    have low:=Nat.mul_le_mul_left (B*u*C) no
    have sign:=Nat.mul_lt_mul_of_pos_left side qp
    nlinarith only [raw,low,sign]
  have ah : A<H:=by
    by_contra! no
    have bad:=Nat.mul_le_mul_right u no
    rw [qv,Nat.mul_add,Nat.mul_one] at strict
    omega
  let E:=H*u-A*q
  let Δ:=H-A
  have ee : E+q*A=u*H:=by
    dsimp only [E];rw [Nat.mul_comm q A,Nat.mul_comm u H,Nat.sub_add_cancel strict.le]
  have de : Δ+A=H:=Nat.sub_add_cancel ah.le
  have prod : B*u*C*E+q*(A*C)=q*(u*S):=by
    nlinarith only [raw,congrArg (fun z : ℕ=>B*u*C*z) ee]
  have main : (B*E*C)*u≤(q*S)*u:=by nlinarith only [prod,Nat.zero_le (q*(A*C))]
  have bare:=Nat.le_of_mul_le_mul_right main up
  refine ⟨E,Δ,Nat.sub_pos_of_lt strict,Nat.sub_pos_of_lt ah,ee,de,
    (Nat.le_mul_of_pos_right _ cp).trans (bare.trans (Nat.mul_le_mul_left q ss)),?_⟩
  nlinarith only [ee,congrArg (q*·) de,congrArg (·*H) qv]

theorem mixed {h q B C r : ℕ} (pos : 0<h) (rank : h.primeFactors.card≤r)
    (qg : 2≤q) (bp : 0<B) (cp : 0<C)
    (side : C*W h<(q-1)*σ 1 h)
    (hit : (2*h*σ 0 h)*B*C*(q-1)^2=q*(W h*C*(B*(q-1)-1)+σ 1 h*(q-1))) :
    B≤(poly r).eval (Nat.log 2 h+2) := by
  let x:=Nat.log 2 h+2
  let H:=2*(h*σ 0 h)
  let K:=2*(envelope r).eval x
  have lengths (p) (mem:p∈h.primeFactors) : h.factorization p+1≤x:=by
    have pow : 2^h.factorization p≤h:=(Nat.pow_le_pow_left (prime_of_mem_primeFactors mem).two_le _).trans
      (Nat.le_of_dvd pos (Nat.ordProj_dvd h p))
    have log:=Nat.le_log_of_pow_le (by decide : 1<(2:ℕ)) pow
    dsimp [x];omega
  have ss : σ 1 h≤H:=(OMA.CofactorCrossOriginal245212.sigma_bound pos).trans (by dsimp [H];omega)
  obtain ⟨E,Δ,ep,dp,ee,de,sb,id⟩:=equations (H:=H) (u:=q-1) (q:=q) (by omega) (by omega)
    bp cp ss side (by simpa only [H,mul_assoc] using hit)
  have rel (v t y z : ℕ) (yp : 0<y) (vz : v≤z) (xz : x≤z) (eqn : y+v*W h=t*H) :
      H≤(2*(envelope r).eval z)*y:=by
    have e : (t*2)*(h*σ 0 h)=y+v*W h:=by
      simpa only [H,mul_assoc] using eqn.symm
    have g:=OMA.WeightedGapPolynomial245212.original pos rank (fun p m=>(lengths p m).trans xz) vz yp e
    simpa only [H,mul_assoc] using Nat.mul_le_mul_left 2 g
  have first : H≤K*Δ:=rel 1 1 Δ x dp (by dsimp [x];omega) le_rfl (by simpa using de)
  change B≤(poly r).eval x
  simp only [poly,eval_add,eval_mul,eval_ofNat,eval_comp,eval_X]
  change B≤2*K+2*K*(2*(envelope r).eval (x+2*K))
  by_cases large : 2*K≤q
  · have high:=Nat.mul_le_mul_right Δ large
    have bound : q*Δ≤2*E:=by nlinarith only [high,id,first]
    have hq:=Nat.mul_le_mul_left q first
    have b:=Nat.mul_le_mul_left K bound
    have fin : B*E≤(2*K)*E:=by nlinarith only [sb,hq,b]
    exact (Nat.le_of_mul_le_mul_right fin ep).trans (Nat.le_add_right _ _)
  · have qz : q≤x+2*K:=by omega
    have close:=rel q (q-1) E (x+2*K) ep qz (Nat.le_add_right _ _) ee
    have hq:=Nat.mul_le_mul_left q close
    have fin : B*E≤(q*(2*(envelope r).eval (x+2*K)))*E:=by
      simpa only [mul_assoc] using sb.trans hq
    exact (Nat.le_of_mul_le_mul_right fin ep).trans
      ((Nat.mul_le_mul_right _ (by omega : q≤2*K)).trans (Nat.le_add_left _ _))

end
end OMA.ArbitraryMixedGap245212

end

section

/- Absolute length bound for an exact physical rounding with one retained
prime, any number of exact primes, and any number of discarded primes. -/
namespace OMA.ArbitraryMixedFinite245212
noncomputable section
open Nat ArithmeticFunction OMA.ArbitraryMixedGap245212 OMA.WeightedGapPolynomial245212
open OMA.Smooth245212 (W)
open scoped ArithmeticFunction.sigma

def cutoff (r D : ℕ) :=
  let F:=poly r
  let a:=F.eval 1+1
  let d:=F.natDegree
  a*(16*(d*D+1)^2+2*(a*D)+6)^d

theorem bounded {h q B C r D : ℕ} (pos : 0<h) (rank : h.primeFactors.card≤r)
    (qg : 2≤q) (bp : 0<B) (cp : 0<C) (small : h≤(B+1)^D)
    (side : C*W h<(q-1)*σ 1 h)
    (hit : (2*h*σ 0 h)*B*C*(q-1)^2=q*(W h*C*(B*(q-1)-1)+σ 1 h*(q-1))) :
    B≤cutoff r D := by
  let l:=Nat.log 2 h
  let F:=poly r
  let d:=F.natDegree
  let a:=F.eval 1+1
  let y:=l+3
  have base : B≤F.eval 1*y^d:=(mixed pos rank qg bp cp side hit).trans (eval_height _ _)
  have plus : B+1≤a*y^d:=by
    have one:=Nat.one_le_pow d y (by dsimp [y];omega)
    dsimp only [a];nlinarith only [base,one]
  have pot : 2^l≤2^(a*D)*y^(d*D):=calc
    _ ≤ h := Nat.pow_log_le_self 2 pos.ne'
    _ ≤ (B+1)^D := small
    _ ≤ (a*y^d)^D := Nat.pow_le_pow_left plus _
    _ = a^D*y^(d*D) := by rw [mul_pow,pow_mul]
    _ ≤ _ := by
      rw [pow_mul (2:ℕ) a D]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1<(2:ℕ))).le _)
  have bound : y≤16*(d*D+1)^2+2*(a*D)+6:=by
    by_cases big : 16*(d*D+1)^2≤y
    · have absorb:=OMA.ComplementarySize245212.absorb big
      have square:=Nat.pow_le_pow_left pot 2
      have hsq : (2^(a*D)*y^(d*D))^2=2^(2*(a*D))*y^(2*(d*D)):=by
        rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (a*D) 2,Nat.mul_comm (d*D) 2]
      have joined : 2^(2*l)≤2^(2*(a*D)+y):=by
        rw [pow_add]
        rw [hsq,←pow_mul,Nat.mul_comm l 2] at square
        exact square.trans (Nat.mul_le_mul_left _ absorb)
      have exp:=(pow_le_pow_iff_right₀ (a:=(2:ℕ)) (by decide)).mp joined
      dsimp only [y] at exp ⊢;omega
    · omega
  exact (Nat.le_succ B).trans (plus.trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left bound d)))

end
end OMA.ArbitraryMixedFinite245212

end

section

/- At each fixed rank all solutions with large dyadic valuation have bounded
odd exponent lengths. Consequently the dyadic valuation is always bounded;
the independently established fixed-dyadic-order height closes rank four. -/
namespace OMA.FixedModeClose245212
open Nat Finset OMA.FixedRankGap245212 OMA.FixedRankInteger245212
open OMA.Smooth245212 (total)
open scoped ArithmeticFunction.sigma

noncomputable section

def lengthCap (r : ℕ) := OMA.FixedTallScalar245212.threshold r 1+
  OMA.ArbitraryMixedFinite245212.cutoff (r+1) (OMA.FixedModeArithmetic245212.exponent r)
def kCap (r : ℕ) := 256+polynomial r (lengthCap r)

theorem high {r : ℕ} (c : Family r) (odd : ∀i,Odd (c.p i)) (klarge : 256≤c.k)
    (eqn : OeisA245212.a (2^c.k*total c.p c.e)=(σ 1 (2^c.k*total c.p c.e):ℤ)) : c.L≤lengthCap r := by
  by_cases big : OMA.FixedTallScalar245212.threshold r 1≤c.L
  · obtain ⟨v,vl⟩:=c.longest
    obtain ⟨h,q,C,hp,rank,qg,bp,cp,small,side,hit⟩:=OMA.FixedModeArithmetic245212.original c odd klarge big v vl eqn
    exact (OMA.ArbitraryMixedFinite245212.bounded hp rank qg bp cp small side hit).trans (Nat.le_add_left _ _)
  · exact (le_of_lt (lt_of_not_ge big)).trans (Nat.le_add_right _ _)

theorem orderBound {r k L : ℕ} (p e : Fin r→ℕ) (pr : ∀i,(p i).Prime) (odd : ∀i,Odd (p i))
    (inj : p.Injective) (ep : ∀i,0<e i) (longest : ∃i,e i+1=L) (cap : ∀i,e i+1≤L)
    (eqn : OeisA245212.a (2^k*total p e)=(σ 1 (2^k*total p e):ℤ)) :
    (256≤k → L≤lengthCap r) ∧ k≤kCap r := by
  have H (large : 256≤k) : L≤lengthCap r :=
    high (⟨p,e,k,L,pr,ep,by omega,longest,cap,inj⟩ : Family r) odd large eqn
  refine ⟨H,?_⟩
  by_cases large : 256≤k
  · have limit:=H large
    have b:=OMA.FixedRankHeight245212.original k L p e pr odd inj ep longest cap eqn
    have mono : polynomial r L≤polynomial r (lengthCap r):=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ limit) _)
    exact Nat.lt_two_pow_self.le.trans (b.trans (mono.trans (Nat.le_add_left _ _)))
  · exact (le_of_lt (lt_of_not_ge large)).trans (Nat.le_add_right _ _)

end
end OMA.FixedModeClose245212

end

section

/- Prefix identities with any physical dyadic order k. The numerical
state used to label local odd moments is independent of this k. -/
namespace OMA.FixedModeAnyProduct245212
open Nat Finset ArithmeticFunction OMA.Smooth245212 OMA.FixedRankGap245212
open OMA.FixedModeProduct245212 (exactSet dropped mult others partition)
open OMA.TwoTallLocal245212 OMA.ThreeMovingLocal245212
open OMA.ThreeMovingOriginal245212 (F G)
open scoped ArithmeticFunction.sigma Function
open OMA.ComplementaryLocal245212 (binary)
open OMA.FixedRankHeight245212 (identities)
variable {r : ℕ}
def pref (k : ℕ) (c : Family r) (b : Fin r→Option Bool) := 2^k*∏i∈exactSet b,c.p i^c.e i

theorem prefix_moments (k : ℕ) (c : Family r) (odd : ∀i,Odd (c.p i)) (b : Fin r→Option Bool) :
    W (pref k c b)=F k*(∏i∈exactSet b,W (c.p i^c.e i)) ∧
    σ 1 (pref k c b)=G k*(∏i∈exactSet b,σ 1 (c.p i^c.e i)) ∧
    2*(pref k c b)*(σ 0 (pref k c b))=(F k+G k)*(∏i∈exactSet b,((c.e i+1)*c.p i^c.e i)) := by
  let s:=exactSet b
  let a i:=c.p i^c.e i
  have cop : (2^k).Coprime (∏i∈s,a i):=Nat.coprime_prod_right_iff.mpr (fun i _=>
    ((Nat.coprime_two_left.mpr (odd i)).pow_left _).pow_right _)
  have pw : (s:Set (Fin r)).Pairwise (Nat.Coprime on a):=fun i _ j _ ij=>
    (((Nat.coprime_primes (c.prime i) (c.prime j)).mpr (c.inj.ne ij)).pow_left _).pow_right _
  have Wp:=IsMultiplicative.map_prod a w_mult s pw
  have Sp:=IsMultiplicative.map_prod a (isMultiplicative_sigma (k:=1)) s pw
  have Tp:=IsMultiplicative.map_prod a (isMultiplicative_sigma (k:=0)) s pw
  have gf : σ 1 (2^k)=G k := by
    dsimp [G];zify [Nat.cast_sub (show 1≤2^(k+1) from Nat.two_pow_pos _)]
    exact (OMA.ComplementaryLocal245212.binary k).1
  have ff : W (2^k)=F k := by exact_mod_cast (OMA.ComplementaryLocal245212.binary k).2
  change W (2^k*∏i∈s,a i)=_ ∧ σ 1 (2^k*∏i∈s,a i)=_ ∧ 2*(2^k*∏i∈s,a i)*σ 0 (2^k*∏i∈s,a i)=_
  rw [w_mult.map_mul_of_coprime cop,isMultiplicative_sigma.map_mul_of_coprime cop,
    isMultiplicative_sigma.map_mul_of_coprime cop,ff,gf,Wp,Sp,Tp]
  refine ⟨rfl,rfl,?_⟩
  simp only [a,sigma_zero_apply_prime_pow (c.prime _),sigma_zero_apply_prime_pow Nat.prime_two,
    (OMA.FixedRankHeight245212.identities k).2.1,pow_succ 2,prod_mul_distrib,s]
  ring

theorem equation (k : ℕ) (c : Family r) (odd : ∀i,Odd (c.p i)) {b : Fin r→Option Bool} {v : Fin r}
    (keep : b v=some true) (only : ∀i,i≠v → b i≠some true)
    (hit : (F k+G k)*dust c b=F k*NX c b+G k*NY c b) :
    let H:=2*(pref k c b)*σ 0 (pref k c b)
    let B:=c.e v+1; let C:=mult c b; let q:=c.p v; let u:=q-1
    H*B*C*u^2=q*(W (pref k c b)*C*(B*u-1)+σ 1 (pref k c b)*u) := by
  obtain ⟨av,sv,hv⟩:=prefix_moments k c odd b
  obtain ⟨d,x,y⟩:=others c keep only
  dsimp only
  rw [av,sv,hv]
  unfold dust NX NY at hit
  rw [←prod_erase_mul _ _ (mem_univ v),←prod_erase_mul _ (fun i=>Nx _ _ _) (mem_univ v),
    ←prod_erase_mul _ (fun i=>Ny _ _ _) (mem_univ v)] at hit
  rw [d,x,y,keep] at hit
  simp only [Dn,Nx,Ny,den,xn,yn,if_true] at hit
  linear_combination hit

end OMA.FixedModeAnyProduct245212

end

section

/- Strictness, without a restriction on the physical power of two. -/
namespace OMA.FixedModeAnySign245212
open Finset Nat ArithmeticFunction OMA.Smooth245212 OMA.FixedRankGap245212 OMA.FixedModeRestore245212
open OMA.FixedModeProduct245212 (exactSet dropped mult others partition)
open OMA.FixedModeSign245212 (drop_sign)
open OMA.FixedModeAnyProduct245212 OMA.TwoTallLocal245212
open OMA.ThreeMovingOriginal245212 (F G)
open scoped ArithmeticFunction.sigma
theorem side {r : ℕ} (k : ℕ) (c : Family r) (odd : ∀i,Odd (c.p i)) {b : Fin r→Option Bool} {v : Fin r}
    (keep : b v=some true) (only : ∀i,i≠v → b i≠some true)
    (weak : (F k:ℚ)*ox c b ∅ v≤(G k:ℚ)*((c.p v:ℚ)-1)*oy c b ∅ v)
    (hit : (F k+G k)*dust c b=F k*NX c b+G k*NY c b)
    (actual : score (F k) (G k) (exactX c) (exactY c)=(F k+G k:ℕ))
    (original : OeisA245212.a (2^k*total c.p c.e)=(σ 1 (2^k*total c.p c.e):ℤ)) :
    mult c b*W (pref k c b)<(c.p v-1)*σ 1 (pref k c b) := by
  let t:=(univ:Finset (Fin r)).erase v
  let de i:=Dn (c.p i) (c.e i) (b i)
  let D:=∏i∈t,de i
  have pos : (0:ℚ)<D:=by exact_mod_cast prod_pos (fun i _=>Dpos (c.prime i) _ (b i))
  have oxD : ox c b ∅ v*(D:ℚ)=((∏i∈t,Nx (c.p i) (c.e i) (b i)):ℕ) := by
    dsimp only [ox,xx,tag,notMem_empty,if_false,D];push_cast;rw [←prod_mul_distrib]
    exact prod_congr rfl (fun i _=>(moments (c.prime i) (c.e i) (b i)).1)
  have oyD : oy c b ∅ v*(D:ℚ)=((∏i∈t,Ny (c.p i) (c.e i) (b i)):ℕ) := by
    dsimp only [oy,yy,tag,notMem_empty,if_false,D];push_cast;rw [←prod_mul_distrib]
    exact prod_congr rfl (fun i _=>(moments (c.prime i) (c.e i) (b i)).2)
  have ⟨wp,sp,_⟩:=prefix_moments k c odd b
  have ⟨_,x,y⟩:=others c keep only
  change (∏i∈t,_) = _ at x y
  rw [x] at oxD
  rw [y] at oyD
  have left : ((F k:ℚ)*ox c b ∅ v)*D=(mult c b*W (pref k c b):ℕ):=by
    rw [mul_assoc,oxD,wp];push_cast;ring
  have right : ((G k:ℚ)*((c.p v:ℚ)-1)*oy c b ∅ v)*D=((c.p v-1)*σ 1 (pref k c b):ℕ):=by
    rw [mul_assoc,oyD,sp];push_cast [Nat.cast_sub (c.prime v).pos];ring
  by_cases drop : (dropped b).Nonempty
  · have fp : 0<F k:=by dsimp [F];omega
    have sign:=drop_sign c fp keep only drop hit actual
    have z:=mul_lt_mul_of_pos_right sign pos
    rwa [left,right,Nat.cast_lt] at z
  · have emp : dropped b=∅:=not_nonempty_iff_eq_empty.mp drop
    have C : mult c b=1:=by simp [mult,emp]
    rw [C,one_mul]
    have le:=mul_le_mul_of_nonneg_right weak pos.le
    rw [left,right,C,one_mul,Nat.cast_le] at le
    refine lt_of_le_of_ne le ?_
    intro eq
    have part:=(partition keep only).2
    rw [emp,union_empty] at part
    have joined : pref k c b*(c.p v)^c.e v=2^k*total c.p c.e:=by
      dsimp [pref,total];rw [part,mul_assoc,prod_erase_mul _ _ (mem_univ v)]
    have eqn : OeisA245212.a (pref k c b*(c.p v)^c.e v)=(σ 1 (pref k c b*(c.p v)^c.e v):ℤ):=by rwa [joined]
    have cop : (pref k c b).Coprime (c.p v):=by
      dsimp only [pref];apply Nat.Coprime.mul_left
      · exact (Nat.coprime_two_left.mpr (odd v)).pow_left _
      · apply Nat.coprime_prod_left_iff.mpr
        intro i im
        have iv:=ne_of_mem_erase (part ▸ im)
        exact (((Nat.coprime_primes (c.prime i) (c.prime v)).mpr (c.inj.ne iv)).pow_left _)
    have pp : 0<pref k c b:=mul_pos (Nat.two_pow_pos _) (prod_pos (fun i _=>pow_pos (c.prime i).pos _))
    have pn : c.p v≠2:=by have:=(c.prime v).odd_iff.mp (odd v);omega
    have no:=OMA.PrimePowerDiv245212.nonzero pp (c.prime v) pn cop (c.e v) eqn
    apply no
    have ez:=congrArg (fun x:ℕ=>(x:ℤ)) eq
    push_cast [Nat.cast_sub (c.prime v).pos] at ez
    exact sub_eq_zero.mpr ez

end OMA.FixedModeAnySign245212

end

section

/- The exponents in a small-dyadic-order restoration can be compared
without taking roots near the moving largest length L. -/
namespace OMA.FixedModeSmallPower245212
open Nat

private theorem bern (L j : ℕ) :
    (L+1)*(L+1)^j≤(L+1)*L^j+j*(L+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h:=Nat.mul_le_mul_right L ih
    rw [pow_succ,pow_succ]
    nlinarith only [h,Nat.zero_le (j*(L+1)^j)]

private theorem step (m L : ℕ) (h : m≤L) : (L+1)^m≤(m+1)*L^m := by
  have coeff : L+1+(m+1)*m≤(m+1)*(L+1):=by nlinarith only [Nat.mul_le_mul_left m h]
  have left:=Nat.mul_le_mul_right ((L+1)^m) coeff
  have right:=Nat.mul_le_mul_left (m+1) (bern L m)
  have out : (L+1)*(L+1)^m≤(L+1)*((m+1)*L^m):=by nlinarith only [left,right]
  exact Nat.le_of_mul_le_mul_left out (Nat.succ_pos _)

theorem compare {q L : ℕ} (qp : 1≤q) (le : q≤L) : L^(q-1)≤q^(L-1) := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => simp
  | succ d ih =>
    have eq : q+(d+1)-1=(q+d-1)+1:=by omega
    rw [eq,pow_succ]
    have s:=step (q-1) (q+d) (by omega)
    rw [Nat.sub_add_cancel qp] at s
    exact s.trans ((Nat.mul_le_mul_left q ih).trans_eq (Nat.mul_comm ..))

theorem slope {L q r b d : ℕ} (q0 : 2≤q) (qL : q≤L) (rL : r≤L)
    (long : b+1=L) (short : 32*(d+1)≤27*q) (big : 16*140^2≤L) :
    32*L^3*r^d<q^b := by
  have up : 32*L^3*r^d≤L^(d+4):=calc
    _ ≤ L*L^3*L^d := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_left rL _)
    _ = _ := by rw [pow_add];ring
  apply up.trans_lt
  by_cases large : 64≤q
  · have hp:=Nat.pow_lt_pow_right (by omega : 1<L) (show d+4<q-1 by omega)
    exact hp.trans_le (by simpa only [show L-1=b by omega] using compare (by omega : 1≤q) qL)
  · have tall : 16*((d+4)+1)^2≤L:= (Nat.mul_le_mul_left 16
        (Nat.pow_le_pow_left (by omega : d+4+1≤140) 2)).trans big
    have grow:=OMA.ComplementarySize245212.absorb tall
    apply (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2:ℕ)≠0)).mp
    calc
      (L^(d+4))^2=L^(2*(d+4)):=by rw [mul_comm 2 (d+4),pow_mul]
      _ ≤ 2^L:=grow
      _ ≤ q^L:=Nat.pow_le_pow_left q0 _
      _ < q^(b*2):=Nat.pow_lt_pow_right (by omega) (by omega)
      _ = (q^b)^2:=pow_mul ..

end OMA.FixedModeSmallPower245212

end

section

/- At bounded physical dyadic order, small exact dyadic coefficients replace
the dyadic proxy. The auxiliary state's k field need not equal physical k. -/
namespace OMA.FixedModeSmallSetup245212
open Nat Finset ArithmeticFunction OMA.FixedRankGap245212
open OMA.Smooth245212 (total)
open OMA.FixedRankStep245212 (degree)
open OMA.FixedTallScalar245212 (threshold h)
open OMA.ThreeMovingOriginal245212 (F G)
open scoped ArithmeticFunction.sigma
open OMA.FixedRankHeight245212 (identities)

def headroom := (2:ℕ)^270
def limit (r : ℕ) := threshold r 1+headroom+16*140^2

theorem scales {r k : ℕ} (c : Family r) (small : k<256) (large : limit r≤c.L)
    (v : Fin r) (long : c.e v+1=c.L) :
    let x:=c.L^h r
    128≤x ∧ c.L≤x ∧ 2*r*2^r≤x ∧ 8*(F k+G k)≤c.L ∧ F k+G k≤x ∧
      x^(degree r)<c.p v^c.e v := by
  have cutoff : threshold r 1≤c.L:=by dsimp only [limit] at large;omega
  have p0:=OMA.FixedTallScalar245212.scale (k:=0) cutoff (by simp only [one_mul,le_refl] : c.L≤1*c.L)
    (by rw [pow_zero];apply Nat.one_le_iff_ne_zero.mpr;dsimp only [OMA.SingleMovingHeight245212.constant];positivity)
  obtain ⟨big,_,cl,ec,p⟩:=p0
  have cf : 8*(F k+G k)≤c.L := by
    rw [(OMA.FixedRankHeight245212.identities k).2.1]
    have a : k+1≤2^8 := by norm_num;omega
    have b : 2^(k+1)≤2^256:=Nat.pow_le_pow_right (by decide) (by omega)
    have last : headroom≤c.L:=by dsimp only [limit] at large;omega
    apply le_trans _ last
    apply (Nat.mul_le_mul_left 8 (Nat.mul_le_mul a b)).trans
    decide +kernel
  exact ⟨big,cl,ec,cf,(by omega : F k+G k≤c.L).trans cl,p _ _ (c.prime v).two_le long.ge⟩

/-- One may exclude large retained primes using solely a bound on f+g. It is
convenient to rescale by eight so the metadata of the earlier proxy state can
be reused even for dyadic orders zero and one. -/
theorem base_le {r f g : ℕ} (c : Family r) {b : Fin r→Option Bool} (sum : 2≤f+g)
    (size : 8*(f+g)≤c.L) (hit : (f+g)*dust c b=f*NX c b+g*NY c b) :
    ∀i,b i=some true → c.p i≤c.L := by
  let aux : Family r:={c with k:=8*(f+g)-1,kp:=by omega}
  have frac : 8*f+8*g=(aux.k+1)*1:=by dsimp [aux];omega
  have other : (8*f+8*g)*dust aux b=(8*f)*NX aux b+(8*g)*NY aux b:=by
    change (8*f+8*g)*dust c b=(8*f)*NX c b+(8*g)*NY c b
    calc
      _ = 8*((f+g)*dust c b):=by ring
      _ = _:=by rw [hit];ring
  have sz : aux.k+1≤aux.L:=by dsimp [aux];omega
  intro i bit
  have yes:=retained (c:=aux) (f:=8*f) (g:=8*g) (l:=1) frac
    (fun i=>Nat.not_dvd_of_pos_of_lt (by decide) (c.prime i).one_lt) other i bit
  simpa only [max_eq_right sz] using yes

end OMA.FixedModeSmallSetup245212

end

section

/- Force a single retained prime using the uniform gain and slope at odd rank
at least five. These two numeric inequalities are applied separately. -/
namespace OMA.FixedModeSmallForce245212
open Nat Finset OMA.FixedRankGap245212 OMA.FixedModeRestore245212 OMA.MiddleChange245212
variable {r : ℕ}

theorem force (c : Family r) (b : Fin r→Option Bool) {f g : ℕ} (gp : 0<g)
    (fg : g≤f) (big : 16*140^2≤c.L) (v : Fin r) (long : c.e v+1=c.L) (move : b v≠none)
    (small : ∀i,b i=some true → c.p i≤c.L)
    (hit : (f+g)*dust c b=f*NX c b+g*NY c b)
    (actual : score f g (exactX c) (exactY c)=(f+g:ℕ))
    (gain : ∀ (s : Finset (Fin r)) {i}, i≠v → i∉s → b i=some true →
      (g:ℚ)/(32*(c.L:ℚ)^3*(c.p i:ℚ)^c.e i)≤
        val c b f g (insert i s)-val c b f g s)
    (risk : ∀ {i : Fin r}, i≠v →
      (f:ℚ)*ox c b ∅ v < g*((c.p v:ℚ)-1)*oy c b ∅ v →
      32*(c.e i+1)≤27*c.p v) :
    b v=some true ∧ (∀i,i≠v → b i≠some true) ∧
    (f:ℚ)*ox c b ∅ v≤(g:ℚ)*((c.p v:ℚ)-1)*oy c b ∅ v := by
  classical
  let V:=val c b f g
  have endEq : V ∅=V univ:=same c b f g hit actual
  have advance (s : Finset (Fin r)) {i} (iv : i≠v) (fr : i∉s) : V s≤V (insert i s) := by
    cases bi : b i with
    | none=>
      have diff:=change c b f g s fr
      rw [bi,exact_inc] at diff
      exact (sub_eq_zero.mp diff).symm.le
    | some tag=>
      cases tag with
      | true=>exact sub_nonneg.mp ((by positivity : (0:ℚ)≤g/(32*(c.L:ℚ)^3*(c.p i:ℚ)^c.e i)).trans (gain s iv fr bi))
      | false=>
        have bounds:=caps c b s i
        have h:=dropped (f:=f) (g:=g) (c.prime i) (c.positive i) bounds.1 bounds.2.1
        have diff:=change c b f g s fr
        rw [bi] at diff
        change val c b f g s≤val c b f g (insert i s)
        apply sub_nonneg.mp
        rw [diff]
        exact (by positivity : (0:ℚ)≤ f/(2*(c.p i:ℚ))).trans h
  have endBound (s : Finset (Fin r)) (sv : v∈s) : V s≤V univ := by
    have h (t : Finset (Fin r)) : V s≤V (t∪s) := by
      induction t using Finset.induction_on with
      | empty=>simp
      | @insert i t fresh ih=>
        by_cases it : i∈t∪s
        · simpa only [insert_union,insert_eq_of_mem it] using ih
        · have iv : i≠v:=fun h=>it (h ▸ mem_union_right _ sv)
          simpa only [insert_union] using ih.trans (advance (t∪s) iv it)
    have union : (univ:Finset (Fin r))∪s=univ:=Finset.union_eq_left.mpr (subset_univ _)
    simpa only [union] using h univ
  have initial : V {v}≤V ∅:=(endBound _ (mem_singleton_self v)).trans_eq endEq.symm
  have base:=caps c b ∅ v
  have changeV : V {v}-V ∅=inc (c.p v) (c.e v) f g (b v) (ox c b ∅ v) (oy c b ∅ v):=by
    simpa only [insert_empty] using change c b f g ∅ (notMem_empty v)
  have fp : 0<f:=gp.trans_le fg
  have vv : b v=some true := by
    rcases Option.ne_none_iff_exists'.mp move with ⟨flag,fl⟩
    cases flag with
    | true=>exact fl
    | false=>
      have z:=dropped (f:=f) (g:=g) (c.prime v) (c.positive v) base.1 base.2.1
      rw [fl] at changeV
      have nz : 0<(f:ℚ)/(2*c.p v):=by have:=(c.prime v).pos;positivity
      linarith only [changeV,initial,z,nz]
  rw [vv] at changeV
  have p2 : (1:ℚ)<c.p v:=by exact_mod_cast (c.prime v).one_lt
  have den : 0<((c.e v:ℚ)+1)*((c.p v:ℚ)-1)^2*(c.p v:ℚ)^c.e v:=by positivity
  have formula:=retained (f:=f) (g:=g) (e:=c.e v) (c.prime v) (ox c b ∅ v) (oy c b ∅ v)
  have gap : (f:ℚ)*ox c b ∅ v≤g*((c.p v:ℚ)-1)*oy c b ∅ v:=by
    have low:=sub_nonpos.mpr initial
    rw [changeV,formula] at low
    exact sub_nonpos.mp (by simpa only [zero_mul] using (div_le_iff₀ den).mp low)
  refine ⟨vv,?_,gap⟩
  intro i iv keep
  have fr : i∉({v}:Finset (Fin r)):=by simpa
  have perk:=gain {v} iv fr keep
  have up:=(endBound (insert i {v}) (mem_insert_of_mem (mem_singleton_self v))).trans_eq endEq.symm
  have gl : 0<(g:ℚ)/(32*(c.L:ℚ)^3*(c.p i:ℚ)^c.e i):=by
    have lp : 0<c.L:=by omega
    have pi:=(c.prime i).pos
    positivity
  have loss : V {v}-V ∅<0:=by linarith only [perk,up,gl]
  have neg : (f:ℚ)*ox c b ∅ v<g*((c.p v:ℚ)-1)*oy c b ∅ v:=by
    rw [changeV,formula] at loss
    exact sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ den).mp loss)
  have slope:=risk iv neg
  have powers:=OMA.FixedModeSmallPower245212.slope (c.prime v).two_le (small v vv) (small i keep) long slope big
  have powerq : (32:ℚ)*(c.L:ℚ)^3*(c.p i:ℚ)^c.e i < (c.p v:ℚ)^c.e v:=by exact_mod_cast powers
  have cost:=retained_loss (f:=f) (g:=g) (e:=c.e v) (c.prime v) (zero_le_one.trans base.1) base.2.2
  have comp : (g:ℚ)/(c.p v:ℚ)^c.e v < g/(32*(c.L:ℚ)^3*(c.p i:ℚ)^c.e i):=by
    apply div_lt_div_of_pos_left (by positivity) _ powerq
    have lp : 0<c.L:=by omega
    have pi:=(c.prime i).pos
    positivity
  rw [←changeV] at cost
  let P:ℚ:=g/(c.p v:ℚ)^c.e v
  let Q:ℚ:=g/(32*(c.L:ℚ)^3*(c.p i:ℚ)^c.e i)
  have d : -P≤V {v}-V ∅:=by simpa only [P,neg_div] using cost
  change P<Q at comp
  change Q≤V (insert i {v})-V {v} at perk
  linarith only [d,comp,perk,up]

end OMA.FixedModeSmallForce245212

end

section

/- Arithmetic conclusion for bounded physical k and large rank, using
only the two local strength estimates for a family with at least five slots. -/
namespace OMA.FixedModeShortArithmetic245212
open Nat Finset ArithmeticFunction OMA.FixedRankGap245212 OMA.FixedModeRestore245212
open OMA.FixedModeProduct245212 (dropped exactSet mult)
open OMA.FixedModeAnyProduct245212
open OMA.ThreeMovingOriginal245212 (F G)
open OMA.Smooth245212 (total W)
open scoped ArithmeticFunction.sigma
open OMA.FixedRankHeight245212 (identities)

def fixedExp (r : ℕ) := 1+OMA.FixedModeOriginal245212.exponent r*r

theorem weights (k : ℕ) : 0<G k ∧ G k≤F k := by
  refine ⟨(OMA.FixedRankHeight245212.identities k).1,?_⟩
  cases k with
  | zero=>decide
  | succ k=>
    rw [(OMA.FixedRankHeight245212.identities (k+1)).2.2]
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans (Nat.le_add_right _ _)

theorem rank_pref {r} (k : ℕ) (c : Family r) (b : Fin r→Option Bool) :
    (pref k c b).primeFactors.card≤r+1 := by
  let s:=(univ : Finset (Fin r)).image c.p
  have cover : (pref k c b).primeFactors⊆insert 2 s:=by
    intro z zm
    have pr:=prime_of_mem_primeFactors zm
    have dv:=dvd_of_mem_primeFactors zm
    obtain two|prod:=pr.dvd_mul.mp dv
    · have same:=(Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow two)
      exact mem_insert.mpr (Or.inl same)
    · obtain ⟨i,_,di⟩:=(pr.prime.dvd_finsetProd_iff _).mp prod
      have :=(Nat.prime_dvd_prime_iff_eq pr (c.prime i)).mp (pr.dvd_of_dvd_pow di)
      exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,this.symm⟩)
  have card : s.card=r:=by dsimp [s];rw [card_image_of_injective _ c.inj];simp
  exact (card_le_card cover).trans ((card_insert_le _ _).trans_eq (by rw [card]))

theorem small {r k} (c : Family r) (b : Fin r→Option Bool) {Q : ℕ}
    (two : 2^k≤c.L) (Qcap : Q≤c.L^OMA.FixedModeOriginal245212.exponent r)
    (rule : ∀i,b i=if c.p i^c.e i≤Q then none else some (decide (c.p i≤Q))) :
    pref k c b≤(c.L+1)^fixedExp r := by
  let D:=OMA.FixedModeOriginal245212.exponent r
  let t:=c.L+1
  have two : 2^k≤t^1:=by simpa only [pow_one] using two.trans (Nat.le_succ _)
  have per i (mem:i∈exactSet b) : c.p i^c.e i≤t^D:=by
    have none:=(mem_filter.mp mem).2
    rw [rule] at none
    have v : c.p i^c.e i≤Q:=by split at none <;> simp_all
    exact (v.trans Qcap).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have ec : (exactSet b).card≤r:=by simpa using card_le_card (subset_univ (exactSet b))
  have powers : (∏i∈exactSet b,c.p i^c.e i)≤t^(D*r):=by
    calc
      _ ≤ ∏_i∈exactSet b,t^D:=prod_le_prod' per
      _ = t^(D*(exactSet b).card):=by simp [←pow_mul]
      _ ≤ _:=Nat.pow_le_pow_right (by dsimp [t];omega) (Nat.mul_le_mul_left _ ec)
  rw [fixedExp,pow_add]
  exact Nat.mul_le_mul two powers

theorem bounded {r k} (c : Family r) (smallK : k<256)
    (odd : ∀i,Odd (c.p i)) (large : OMA.FixedModeSmallSetup245212.limit r≤c.L)
    (v : Fin r) (long : c.e v+1=c.L)
    (eqn : OeisA245212.a (2^k*total c.p c.e)=(σ 1 (2^k*total c.p c.e):ℤ))
    (localGain : ∀ (b : Fin r→Option Bool), (∀j,b j=some true → c.p j≤c.L) →
      ∀ (s : Finset (Fin r)) {i}, i≠v → i∉s → b i=some true →
        (G k:ℚ)/(32*(c.L:ℚ)^3*(c.p i:ℚ)^c.e i)≤
        val c b (F k) (G k) (insert i s)-val c b (F k) (G k) s)
    (localRisk : ∀ (b : Fin r→Option Bool) {i : Fin r}, i≠v →
      (F k:ℚ)*ox c b ∅ v<(G k:ℚ)*((c.p v:ℚ)-1)*oy c b ∅ v →
      32*(c.e i+1)≤27*c.p v) :
    c.L≤OMA.ArbitraryMixedFinite245212.cutoff (r+1) (fixedExp r) := by
  let x:=c.L^OMA.FixedTallScalar245212.h r
  obtain ⟨big,cl,rate,f8,coef,power⟩:=OMA.FixedModeSmallSetup245212.scales c smallK large v long
  have actual:=OMA.FixedRankHeight245212.physical c k odd c.inj eqn
  obtain ⟨b,Q,xQ,Qcap,rule,hit⟩:=OMA.FixedModeWitness245212.witness c (F k) (G k) x big coef cl rate actual
  have id:=OMA.FixedRankHeight245212.identities k
  have fg := (weights k).2
  have sum : 2≤F k+G k:=by omega
  have kept:=OMA.FixedModeSmallSetup245212.base_le c sum f8 hit
  have mv : b v≠none:=by rw [rule];simp [(Qcap.trans_lt power).not_ge]
  have tall : 16*140^2≤c.L:=by dsimp only [OMA.FixedModeSmallSetup245212.limit] at large;omega
  obtain ⟨keep,only,weak⟩:=OMA.FixedModeSmallForce245212.force c b id.1 fg tall v long mv kept hit actual
    (localGain b kept) (localRisk b)
  have hp : 0<pref k c b:=mul_pos (Nat.two_pow_pos _) (prod_pos (fun i _=>pow_pos (c.prime i).pos _))
  have cp : 0 < mult c b:=prod_pos (fun _ _=>Nat.succ_pos _)
  have two : 2^k≤c.L:=by
    have pow:=Nat.pow_le_pow_right (by decide : 0<2) (show k≤k+1 by omega)
    have mul : 2^(k+1)≤F k+G k:=by rw [id.2.1];exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact pow.trans (mul.trans (by omega))
  have qsmall : Q≤c.L^OMA.FixedModeOriginal245212.exponent r:=by simpa only [x,OMA.FixedModeOriginal245212.exponent,pow_mul] using Qcap
  apply OMA.ArbitraryMixedFinite245212.bounded hp (rank_pref k c b) (c.prime v).two_le (by omega) cp
    (small c b two qsmall rule) (OMA.FixedModeAnySign245212.side k c odd keep only weak hit actual eqn)
  simpa only [long] using equation k c odd keep only hit

end OMA.FixedModeShortArithmetic245212

end

section

/- With at least five odd factors the other ordinary moments make
every restoration away from the longest coordinate profitable, even at k=0. -/
namespace OMA.FixedModeSmallGain245212
open Nat Finset OMA.FixedRankGap245212 OMA.FixedModeRestore245212 OMA.MiddleChange245212
open OMA.TwoTallLocal245212
open OMA.Smooth245212 (Y)
open OMA.ThreeMovingLocal245212 (den)
open OMA.ThreeMovingLocal245212 (quotients)
variable {r : ℕ}

private theorem localY {p e : ℕ} (hp : p.Prime) (he : 0<e) (odd : Odd p) (mode : Option Bool) :
    yy' p e mode≤3/4 := by
  have pt:=hp.two_le
  obtain ⟨j,hj⟩:=odd
  have pr : (3:ℚ)≤p:=by exact_mod_cast (show 3≤p by omega)
  have ep : (1:ℚ)≤e:=by exact_mod_cast he
  have B : (0:ℚ)<(e:ℚ)+1:=by positivity
  have u : (0:ℚ)<(p:ℚ)-1:=by linarith
  have yn : ThreeMovingLocal245212.yy p e true = (p:ℚ)/(((e:ℚ)+1)*(p-1)) := by
    dsimp [ThreeMovingLocal245212.yy,OMA.ThreeMovingLocal245212.yn,den]
    push_cast [Nat.cast_sub hp.one_le];field_simp
  have yb : ThreeMovingLocal245212.yy p e true≤3/4 := by
    rw [yn,div_le_iff₀ (mul_pos B u)]
    nlinarith only [pr,mul_nonneg (sub_nonneg.mpr ep) u.le]
  rcases mode with _|b
  · have q:=(OMA.ThreeMovingLocal245212.quotients (e:=e) hp).2
    change Y p (some e)≤3/4
    have pw : 0<(p:ℚ)^e := by positivity
    have dn : 0≤1/(((e:ℚ)+1)*((p:ℚ)-1)^2*(p:ℚ)^e):=by positivity
    linarith only [q,mul_nonneg u.le dn,yb]
  · cases b
    · change ThreeMovingLocal245212.yy p e false≤_
      simp [ThreeMovingLocal245212.yy,OMA.ThreeMovingLocal245212.yn,den]
      rw [←one_div];apply (div_le_iff₀ B).mpr;linarith only [ep]
    · exact yb

theorem other_short (c : Family r) (odd : ∀i,Odd (c.p i)) (many : 5≤r)
    (b : Fin r→Option Bool) (s : Finset (Fin r)) {i z : Fin r} (ne : z≠i) :
    oy c b s i*((c.e z:ℚ)+1)≤27/32 := by
  let t:=(univ:Finset (Fin r)).erase i
  have zm : z∈t:=mem_erase.mpr ⟨ne,mem_univ _⟩
  have card : 3≤(t.erase z).card:=by
    rw [card_erase_of_mem zm];dsimp [t];rw [card_erase_of_mem (mem_univ _)]
    have count : (univ : Finset (Fin r)).card=r:=by simp
    rw [count];omega
  have nn (j) : 0≤FixedModeRestore245212.yy c b s j := (ranges (c.prime j) (c.positive j) (tag b s j)).2.2.1
  have rest : ∏j∈t.erase z,FixedModeRestore245212.yy c b s j≤27/64:=calc
    _ ≤ ∏ _j∈t.erase z,(3/4:ℚ) := prod_le_prod (fun j _=>nn j)
      (fun j _=>localY (c.prime j) (c.positive j) (odd j) (tag b s j))
    _ = (3/4:ℚ)^(t.erase z).card := by rw [prod_const]
    _ ≤ (3/4:ℚ)^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) card
    _ = _ := by norm_num
  have ex := (le_div_iff₀ (by positivity)).mp (ranges (c.prime z) (c.positive z) (tag b s z)).2.2.2
  change FixedModeRestore245212.yy c b s z*((c.e z:ℚ)+1)≤2 at ex
  change (∏j∈t,FixedModeRestore245212.yy c b s j)*_≤_
  rw [←prod_erase_mul t _ zm,mul_assoc]
  exact (mul_le_mul rest ex (mul_nonneg (nn z) (by positivity)) (by norm_num)).trans_eq (by norm_num)

theorem gain (c : Family r) (odd : ∀i,Odd (c.p i)) (many : 5≤r)
    (b : Fin r→Option Bool) {f g : ℕ} (fg : g≤f) (v : Fin r) (long : c.e v+1=c.L)
    (small : ∀i,b i=some true → c.p i≤c.L) (s : Finset (Fin r)) {i : Fin r}
    (iv : i≠v) (fr : i∉s) (keep : b i=some true) :
    (g:ℚ)/(32*(c.L:ℚ)^3*(c.p i:ℚ)^c.e i) ≤ val c b f g (insert i s)-val c b f g s := by
  have pp : (1:ℚ)<c.p i:=by exact_mod_cast (c.prime i).one_lt
  have base : (c.p i:ℚ)≤c.L:=by exact_mod_cast small i keep
  have lp : (0:ℚ)<c.L:=by linarith
  have el : (c.e i:ℚ)+1≤c.L:=by exact_mod_cast c.cap i
  have eqL : (c.e v:ℚ)+1=c.L:=by exact_mod_cast long
  have ey:=other_short c odd many b s iv.symm
  rw [eqL] at ey
  have bounds:=caps c b s i
  let u:ℚ:=(c.p i:ℚ)-1
  have up : 0<u:=by dsimp [u];linarith
  have ub : u≤c.L:=by dsimp [u];linarith
  have y : u*oy c b s i≤27/32:=by
    rw [mul_comm];exact (mul_le_mul_of_nonneg_left ub bounds.2.1).trans ey
  have gf : (g:ℚ)≤f:=by exact_mod_cast fg
  have num : (g:ℚ)/32≤f*ox c b s i-g*u*oy c b s i:=by
    nlinarith only [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℚ) g),
      mul_le_mul_of_nonneg_left bounds.1 (Nat.cast_nonneg (α:=ℚ) f),gf,Nat.cast_nonneg (α:=ℚ) g]
  have den : ((c.e i:ℚ)+1)*u^2 ≤(c.L:ℚ)^3:=by
    calc
      _ ≤ (c.L:ℚ)*(c.L:ℚ)^2:=mul_le_mul el (pow_le_pow_left₀ up.le ub _) (sq_nonneg _) lp.le
      _ = _ := by ring
  rw [change c b f g s fr,keep,retained (c.prime i)]
  change _≤(_-g*u*_)/(((c.e i:ℚ)+1)*u^2*(c.p i:ℚ)^c.e i)
  calc
    _ = ((g:ℚ)/32)/((c.L:ℚ)^3*(c.p i:ℚ)^c.e i) := by ring
    _ ≤ _ := (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right den (by positivity))).trans (div_le_div_of_nonneg_right num (by positivity))

theorem risk (c : Family r) (odd : ∀i,Odd (c.p i)) (many : 5≤r)
    (b : Fin r→Option Bool) {f g : ℕ} (gp : 0<g) (fg : g≤f) (v : Fin r) {i : Fin r}
    (iv : i≠v) (neg : (f:ℚ)*ox c b ∅ v < g*((c.p v:ℚ)-1)*oy c b ∅ v) :
    32*(c.e i+1)≤27*c.p v := by
  have p2 : (1:ℚ)<c.p v:=by exact_mod_cast (c.prime v).one_lt
  have ey:=other_short c odd many b ∅ iv
  have gf : (g:ℚ)≤f:=by exact_mod_cast fg
  have x:=mul_le_mul_of_nonneg_left (caps c b ∅ v).1 (Nat.cast_nonneg (α:=ℚ) f)
  have one : (1:ℚ)<((c.p v:ℚ)-1)*oy c b ∅ v:=by
    apply lt_of_mul_lt_mul_left (a:=(g:ℚ)) _ (by positivity)
    linarith only [gf,x,neg,mul_assoc (g:ℚ) ((c.p v:ℚ)-1) (oy c b ∅ v)]
  exact_mod_cast (show 32*((c.e i:ℚ)+1)≤27*(c.p v:ℚ) by
    nlinarith only [mul_lt_mul_of_pos_right one (by positivity : (0:ℚ)<(c.e i:ℚ)+1),
      mul_le_mul_of_nonneg_left ey (show 0≤(c.p v:ℚ)-1 by linarith),p2])

end OMA.FixedModeSmallGain245212

end

section

/- Every fixed positive number of distinct odd prime divisors gives only
finitely many possible solutions to the original divisor balance. -/
namespace OMA.FixedRankAbsolute245212
open Nat Finset ArithmeticFunction OMA.FixedRankGap245212 OMA.FixedRankInteger245212
open OMA.Smooth245212 (total)
open OMA.ThreeMovingOriginal245212 (F G)
open scoped ArithmeticFunction.sigma Function

noncomputable section

def lengthCap (r : ℕ) := OMA.FixedModeClose245212.lengthCap r +
  OMA.FixedModeSmallSetup245212.limit r +
  OMA.ArbitraryMixedFinite245212.cutoff (r+1) (OMA.FixedModeShortArithmetic245212.fixedExp r)

theorem lengths {r k L : ℕ} (many : 5≤r) (p e : Fin r→ℕ)
    (pr : ∀i,(p i).Prime) (odd : ∀i,Odd (p i)) (inj : p.Injective)
    (ep : ∀i,0<e i) (longest : ∃i,e i+1=L) (cap : ∀i,e i+1≤L)
    (eqn : OeisA245212.a (2^k*total p e)=(σ 1 (2^k*total p e):ℤ)) :
    L≤lengthCap r := by
  by_cases hi : 256≤k
  · have bound:=(OMA.FixedModeClose245212.orderBound p e pr odd inj ep longest cap eqn).1 hi
    dsimp only [lengthCap];omega
  by_cases big : OMA.FixedModeSmallSetup245212.limit r≤L
  · let c : Family r:=⟨p,e,8,L,pr,ep,by decide,longest,cap,inj⟩
    obtain ⟨v,vl⟩:=longest
    obtain ⟨gp,fg⟩:=OMA.FixedModeShortArithmetic245212.weights k
    have bound:=OMA.FixedModeShortArithmetic245212.bounded c (lt_of_not_ge hi) odd big v vl eqn
      (fun b small s _ iv fr bi=>OMA.FixedModeSmallGain245212.gain c odd many b fg v vl small s iv fr bi)
      (fun b _ iv neg=>OMA.FixedModeSmallGain245212.risk c odd many b gp fg v iv neg)
    change L≤_ at bound
    dsimp only [lengthCap];omega
  · dsimp only [lengthCap];omega

end
end OMA.FixedRankAbsolute245212

end

section

/- Convert the positive-coefficient gap expansion and mode separation to
a primitive recursive integer cap on the odd divisor count. -/
open Nat Finset ArithmeticFunction Polynomial
open OMA.Smooth245212 (total)
open scoped ArithmeticFunction.sigma

private theorem degree_eval (P : Polynomial ℕ) : P.natDegree≤P.eval 2 := by
  by_cases z : P=0
  · simp [z]
  have mem:=P.natDegree_mem_support_of_nonzero z
  have pos : 0<P.coeff P.natDegree:=Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp mem)
  rw [eval_eq_sum]
  change P.natDegree≤∑i∈P.support,P.coeff i*2^i
  exact Nat.lt_two_pow_self.le.trans ((Nat.le_mul_of_pos_left (2^P.natDegree) pos).trans
    (single_le_sum (f:=fun i=>P.coeff i*2^i) (fun _ _=>Nat.zero_le _) mem))

private theorem cost_rec (i A : ℕ) :
    Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>1) (fun _ f u=>2*(u+1)*f (2*(u+1)^2)) i A =
    OMA.PositiveProductGap245212.cost i A := by
  induction i generalizing A with
  | zero=>rfl
  | succ i ih=>simp only [OMA.PositiveProductGap245212.cost,ih]

private theorem dir_count {k m : ℕ} (odd : Odd m) (big : 1 < m)
    (regime : 5 ≤ m.primeFactors.card ∨ 256≤k)
    (eqn : OeisA245212.a (2^k*m)=(σ 1 (2^k*m):ℤ)) :
    m.divisors.card≤(OMA.FixedRankAbsolute245212.lengthCap m.primeFactors.card)^m.primeFactors.card := by
  classical
  let s:=m.primeFactors
  let P : Fin s.card ↪o ℕ:=s.orderEmbOfFin rfl
  let e (i : Fin s.card):=m.factorization (P i)
  let L:=s.sup (fun p=>m.factorization p+1)
  have mem (i : Fin s.card) : P i∈s:=s.orderEmbOfFin_mem rfl i
  have pr i := Nat.prime_of_mem_primeFactors (mem i)
  have op i : Odd (P i) := (pr i).odd_of_ne_two (fun h=>(Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (h ▸ Nat.dvd_of_mem_primeFactors (mem i))))
  have ep i : 0<e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (mem i))
  have lift : univ.map P.toEmbedding=s:=s.map_orderEmbOfFin_univ rfl
  have fac : (∏ q∈s,q^(m.factorization q))=m:=(Nat.prod_primeFactors_pow_factorization odd.pos.ne').symm
  rw [←lift,prod_map] at fac
  change total P e=m at fac
  have nonempty : s.Nonempty:=Nat.nonempty_primeFactors.mpr big
  obtain ⟨z,zm,zt⟩:=Finset.exists_mem_eq_sup s nonempty (fun q=>m.factorization q+1)
  obtain ⟨i,_,zi⟩:=Finset.mem_map.mp (lift.symm ▸ zm)
  change P i=z at zi
  have hit : ∃ j,e j+1=L:=⟨i,by change m.factorization (P i)+1=L;rw [zi];exact zt.symm⟩
  have cap i : e i+1≤L := Finset.le_sup (f:=fun q=>m.factorization q+1) (mem i)
  have actual : OeisA245212.a (2^k*total P e)=(σ 1 (2^k*total P e):ℤ):=by rwa [fac]
  have len : L≤OMA.FixedRankAbsolute245212.lengthCap s.card := by
    rcases regime with many|hi
    · exact OMA.FixedRankAbsolute245212.lengths many P e pr op P.injective ep hit cap actual
    · have a:=(OMA.FixedModeClose245212.orderBound P e pr op P.injective ep hit cap actual).1 hi
      exact a.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  rw [Nat.card_divisors odd.pos.ne']
  calc
    _ ≤ ∏_q∈s,OMA.FixedRankAbsolute245212.lengthCap s.card :=
      prod_le_prod' (fun q qm=>(Finset.le_sup (f:=fun t=>m.factorization t+1) qm).trans len)
    _ = _ := by simp [s]

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R2_H2_R1.H1 := by
  unfold OMA.R_OeisA245212_conjecture_R2_H2_R1.H1
  intro cost fixed envelope poly cut length k m odd big regime eqn
  have fx (j x : ℕ) : fixed j x=OMA.WeightedUniformGap245212.constant j x := by
    induction j generalizing x with
    | zero=>rfl
    | succ j ih=>
      let B:=2*fixed j x*x*2^j+2
      change 2*fixed j x+(x^(j+1)*(B^2)^(j+1))*cost (j+1) (x*(B*(x*B)+1)^(j+1))=_
      have co : cost (j+1)=OMA.PositiveProductGap245212.cost (j+1):=funext (cost_rec (j+1))
      simp only [B,ih,co,OMA.WeightedUniformGap245212.constant,OMA.WeightedUniformGap245212.cutoff,
        OMA.WeightedUpperGap245212.boundedCost]
  have env (j x : ℕ) : (OMA.WeightedGapPolynomial245212.envelope j).eval x=envelope j x := by
    simp [envelope,OMA.WeightedGapPolynomial245212.envelope,eval_finsetSum,
      OMA.WeightedGapPolynomial245212.evaluate_fixed,fx]
  have form (j x : ℕ) : (OMA.ArbitraryMixedGap245212.poly j).eval x=poly j x := by
    simp [poly,OMA.ArbitraryMixedGap245212.poly,eval_comp,env]
  have cutBig (j D : ℕ) : OMA.ArbitraryMixedFinite245212.cutoff j D≤cut j D := by
    let P:=OMA.ArbitraryMixedGap245212.poly j
    let a:=P.eval 1+1
    have de : P.natDegree≤poly j 2 := (degree_eval P).trans_eq (form j 2)
    have ao : a=poly j 1+1:=congrArg (·+1) (form j 1)
    change a*(16*(P.natDegree*D+1)^2+2*(a*D)+6)^P.natDegree≤_
    dsimp only [cut]
    rw [←ao]
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (by gcongr) _).trans
      (Nat.pow_le_pow_right (by positivity) de)
  have lengths (r : ℕ) : OMA.FixedRankAbsolute245212.lengthCap r≤length r := by
    have one:=cutBig (r+1) (OMA.FixedModeArithmetic245212.exponent r)
    have two:=cutBig (r+1) (OMA.FixedModeShortArithmetic245212.fixedExp r)
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left one _) _) two
  exact (dir_count odd big regime eqn).trans (Nat.pow_le_pow_left (lengths _) _)

end
