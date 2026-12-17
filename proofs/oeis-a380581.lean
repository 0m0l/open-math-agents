import OMAStatements.S_oeis_a380581

/-!
# The prime congruence for OEIS A380581

Peter Bala conjectured the result on January 27, 2025. Lien-Hung Su's
October 2026 preprint, Theorem 1.2, proves the stronger quartic-product tower
(https://doi.org/10.5281/zenodo.23696124). This independent prime-level proof
reduces the degree-p coefficient to a sum over positive solutions of a*x+b*y=p.
An explicit potential telescopes along the Euclidean substitutions.

Liouville-type reindexing of divisor convolutions appears in Huard, Ou,
Spearman and Williams, Theorem 1 (https://people.math.carleton.ca/~williams/papers/pdf/249.pdf).
The proof below establishes the prime-level congruence in the OEIS entry.
-/

/-! ## A permutation and a potential for the finite-field sum -/

namespace A380581Telescope
open Finset
abbrev Quad := ℕ × ℕ × ℕ × ℕ

def quadSet (p : ℕ) : Finset Quad :=
  ((Ico 1 p) ×ˢ ((Ico 1 p) ×ˢ ((Ico 1 p) ×ˢ (Ico 1 p)))).filter
    (fun t => t.1*t.2.2.1+t.2.1*t.2.2.2=p)

def weight (p : ℕ) [Fact p.Prime] (t : Quad) : ZMod p :=
  (t.1 : ZMod p)^4*(t.2.1 : ZMod p)^4/((t.2.2.1 : ZMod p)*(t.2.2.2 : ZMod p))

theorem mem_quadSet {p a b x y : ℕ} : (a,b,x,y) ∈ quadSet p ↔
    0<a ∧ 0<b ∧ 0<x ∧ 0<y ∧ a*x+b*y=p := by
  simp only [quadSet,mem_filter,mem_product,mem_Ico]
  constructor
  · omega
  · rintro ⟨ha,hb,hx,hy,he⟩
    have hax : 0<a*x := Nat.mul_pos ha hx
    have hby : 0<b*y := Nat.mul_pos hb hy
    have ha' := Nat.le_mul_of_pos_right a hx
    have hb' := Nat.le_mul_of_pos_right b hy
    have hx' := Nat.le_mul_of_pos_left x ha
    have hy' := Nat.le_mul_of_pos_left y hb
    omega

def nxt : Quad → Quad
  | (a,b,x,y) => if y<x then (a,b+a,x-y,y)
     else if x<y then (a+b,b,x,y-x) else (1,1,a,b)

def prv : Quad → Quad
  | (a,b,x,y) => if a<b then (a,b-a,x+y,y)
     else if b<a then (a-b,b,x,y+x) else (x,y,1,1)

private theorem eq_one_common {p u v w : ℕ} (hp : p.Prime)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) (he : u*(v+w)=p) : u=1 := by
  have hd : u ∣ p := ⟨v+w,he.symm⟩
  rcases (Nat.dvd_prime hp).mp hd with h|h
  · exact h
  · subst u
    nlinarith [show 2≤v+w by omega]

private theorem nxt_mem {p : ℕ} (hp : p.Prime) (t : Quad) (ht : t ∈ quadSet p) :
    nxt t ∈ quadSet p := by
  obtain ⟨a,b,x,y⟩ := t
  obtain ⟨ha,hb,hx,hy,he⟩ := mem_quadSet.mp ht
  by_cases h : y<x
  · simp only [nxt, if_pos h, mem_quadSet]
    refine ⟨ha,by omega,by omega,hy,?_⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h.le
    subst x
    simpa [Nat.add_sub_cancel_left, Nat.mul_add, Nat.add_mul, add_comm, add_left_comm, add_assoc] using he
  · by_cases h' : x<y
    · simp only [nxt, if_neg h, if_pos h', mem_quadSet]
      refine ⟨by omega,hb,hx,by omega,?_⟩
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h'.le
      subst y
      simpa [Nat.add_sub_cancel_left, Nat.mul_add, Nat.add_mul, add_comm, add_left_comm, add_assoc] using he
    · have hxy : x=y := by omega
      subst y
      have hxe : x=1 := eq_one_common hp hx ha hb (by nlinarith [he])
      subst x
      simpa [nxt,mem_quadSet,ha,hb] using he

private theorem prv_mem {p : ℕ} (hp : p.Prime) (t : Quad) (ht : t ∈ quadSet p) :
    prv t ∈ quadSet p := by
  obtain ⟨a,b,x,y⟩ := t
  obtain ⟨ha,hb,hx,hy,he⟩ := mem_quadSet.mp ht
  by_cases h : a<b
  · simp only [prv, if_pos h, mem_quadSet]
    refine ⟨ha,by omega,by omega,hy,?_⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h.le
    subst b
    simpa [Nat.add_sub_cancel_left,Nat.mul_add,Nat.add_mul,add_comm,add_left_comm,add_assoc] using he
  · by_cases h' : b<a
    · simp only [prv, if_neg h, if_pos h', mem_quadSet]
      refine ⟨by omega,hb,hx,by omega,?_⟩
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h'.le
      subst a
      simpa [Nat.add_sub_cancel_left,Nat.mul_add,Nat.add_mul,add_comm,add_left_comm,add_assoc] using he
    · have hab : a=b := by omega
      subst b
      have hae : a=1 := eq_one_common hp ha hx hy (by nlinarith [he])
      subst a
      simpa [prv,mem_quadSet,hx,hy] using he

private theorem prv_nxt {p : ℕ} (hp : p.Prime) (t : Quad) (ht : t ∈ quadSet p) :
    prv (nxt t)=t := by
  obtain ⟨a,b,x,y⟩ := t
  obtain ⟨ha,hb,hx,hy,he⟩ := mem_quadSet.mp ht
  by_cases h : y<x
  · simp [nxt,prv,h,show a<b+a by omega,Nat.sub_add_cancel h.le]
  · by_cases h' : x<y
    · simp [nxt,prv,h,h',show ¬a+b<b by omega,show b<a+b by omega,Nat.sub_add_cancel h'.le]
    · obtain rfl : x=y := by omega
      have : x=1 := eq_one_common hp hx ha hb (by nlinarith [he])
      subst x
      simp [nxt,prv]

private theorem nxt_prv {p : ℕ} (hp : p.Prime) (t : Quad) (ht : t ∈ quadSet p) :
    nxt (prv t)=t := by
  obtain ⟨a,b,x,y⟩ := t
  obtain ⟨ha,hb,hx,hy,he⟩ := mem_quadSet.mp ht
  by_cases h : a<b
  · simp [nxt,prv,h,show y<x+y by omega,Nat.sub_add_cancel h.le]
  · by_cases h' : b<a
    · simp [nxt,prv,h,h',show ¬y+x<x by omega,show x<y+x by omega,Nat.sub_add_cancel h'.le]
    · obtain rfl : a=b := by omega
      have : a=1 := eq_one_common hp ha hx hy (by nlinarith [he])
      subst a
      simp [nxt,prv]

private def potential (p : ℕ) [Fact p.Prime] (t : Quad) : ZMod p :=
  -((t.1 : ZMod p) / (t.2.2.2 : ZMod p))^2 *
  ((t.1 : ZMod p)*t.2.1*((t.1 : ZMod p)-t.2.1))^2

private theorem weight_identity {K : Type*} [Field K] {a b x y : K}
    (hx : x≠0) (hy : y≠0) (he : a*x+b*y=0) :
    a^4*b^4/(x*y) = -(a/y)^2*a^3*b^3 := by
  have hb : b/x= -(a/y) := by field_simp; linear_combination he
  calc
    _ = a^3*b^3*(a/y)*(b/x) := by ring
    _ = _ := by rw [hb]; ring

private theorem inc {p : ℕ} [Fact p.Prime] (t : Quad) (ht : t ∈ quadSet p) :
    4*weight p t = potential p (nxt t)-potential p t := by
  obtain ⟨a,b,x,y⟩ := t
  obtain ⟨ha,hb,hx,hy,he⟩ := mem_quadSet.mp ht
  have hlims := ht
  simp only [quadSet,mem_filter,mem_product,mem_Ico] at hlims
  have hnz (z : ℕ) (hz : 0<z) (hz' : z<p) : (z : ZMod p)≠0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt hz hz') ((ZMod.natCast_eq_zero_iff z p).mp h)
  have hxn := hnz x hx (by omega)
  have hyn := hnz y hy (by omega)
  have hmod : (a : ZMod p)*x+b*y=0 := by
    have hh := congrArg (fun z : ℕ => (z : ZMod p)) he
    simpa using hh
  simp only [weight]
  rw [weight_identity hxn hyn hmod]
  by_cases h : y<x
  · simp only [nxt,if_pos h,potential,Nat.cast_add]
    ring
  · by_cases h' : x<y
    · have hd := hnz (y-x) (by omega) (by omega)
      rw [Nat.cast_sub h'.le] at hd
      have hrat : ((a : ZMod p)+b)/((y : ZMod p)-x) = a/(y : ZMod p) := by
        apply (div_eq_div_iff hd hyn).2
        linear_combination hmod
      simp only [nxt,if_neg h,if_pos h',potential,Nat.cast_add,Nat.cast_sub h'.le]
      rw [hrat]
      ring
    · have hxy : x=y := by omega
      subst y
      have hxe : x=1 := eq_one_common (Fact.out : p.Prime) hx ha hb (by nlinarith [he])
      subst x
      have hab : (b : ZMod p) = -a := by
        simp only [Nat.cast_one,mul_one] at hmod
        linear_combination hmod
      simp [nxt,potential,hab]
      ring

theorem weighted_sum_eq_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ t ∈ quadSet p, weight p t = 0 := by
  have hp := (Fact.out : p.Prime)
  have hs : ∑ t ∈ quadSet p, potential p (nxt t) = ∑ t ∈ quadSet p, potential p t := by
    apply sum_bij' (fun t _ => nxt t) (fun t _ => prv t)
    · exact nxt_mem hp
    · exact prv_mem hp
    · exact prv_nxt hp
    · exact nxt_prv hp
    · intros; rfl
  have hh : (4:ZMod p)*(∑ t ∈ quadSet p, weight p t)=0 := by
    rw [mul_sum]
    calc
      _ = ∑ t ∈ quadSet p, (potential p (nxt t)-potential p t) :=
        sum_congr rfl (fun _ ht => inc _ ht)
      _ = 0 := by rw [sum_sub_distrib,hs,sub_self]
  have hn : (4:ZMod p)≠0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<4) (by omega : 4<p))
      ((ZMod.natCast_eq_zero_iff 4 p).mp h)
  exact (mul_eq_zero.mp hh).resolve_left hn


end A380581Telescope

/-! ## Writing the divisor convolution as a quadruple sum -/

namespace A380581Telescope
open Finset

private lemma within {a x n p : ℕ} (h : (a,x) ∈ n.divisorsAntidiagonal) (hn : n < p) :
    a ∈ Ico 1 p ∧ x ∈ Ico 1 p := by
  have ha := Nat.left_ne_zero_of_mem_divisorsAntidiagonal h
  have hx := Nat.right_ne_zero_of_mem_divisorsAntidiagonal h
  have he := (Nat.mem_divisorsAntidiagonal.mp h).1
  change a * x = n at he
  change a ≠ 0 at ha
  change x ≠ 0 at hx
  have h₁ := Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hx)
  have h₂ := Nat.le_mul_of_pos_left x (Nat.pos_of_ne_zero ha)
  simp only [mem_Ico]
  omega

private lemma expand_divisor {p n : ℕ} [Fact p.Prime] (hp : n ∈ Ico 1 p) :
    ((∑ d ∈ n.divisors, (d : ZMod p)^5) / (n : ZMod p)) =
    ∑ t ∈ n.divisorsAntidiagonal, (t.1 : ZMod p)^4 / (t.2 : ZMod p) := by
  rw [Finset.sum_div, ← Nat.sum_divisorsAntidiagonal (fun d _ => (d : ZMod p)^5 / (n : ZMod p))]
  apply sum_congr rfl
  rintro ⟨a,x⟩ ht
  obtain ⟨ha,hx⟩ := within ht (mem_Ico.mp hp).2
  have ha' : (a : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
  have he := (Nat.mem_divisorsAntidiagonal.mp ht).1
  change a*x=n at he
  rw [← he, Nat.cast_mul]
  simp only
  rw [pow_succ, mul_comm ((a : ZMod p)^4), mul_div_mul_left _ _ ha']

private lemma fiber_sum {p i : ℕ} [Fact p.Prime] (hi : i ∈ Ico 1 p) :
    (∑ t ∈ i.divisorsAntidiagonal ×ˢ (p-i).divisorsAntidiagonal,
      ((t.1.1 : ZMod p)^4 / (t.1.2 : ZMod p)) * ((t.2.1 : ZMod p)^4 / (t.2.2 : ZMod p))) =
    ∑ t ∈ (quadSet p).filter (fun t => t.1*t.2.2.1 = i), weight p t := by
  have h := mem_Ico.mp hi
  refine sum_bij' (fun t _ => (t.1.1,t.2.1,t.1.2,t.2.2))
    (fun t _ => ((t.1,t.2.2.1), (t.2.1,t.2.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a,x⟩, ⟨b,y⟩⟩ ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    obtain ⟨ha',hx'⟩ := within ha h.2
    obtain ⟨hb',hy'⟩ := within hb (by omega : p-i<p)
    have h1 : a*x=i := (Nat.mem_divisorsAntidiagonal.mp ha).1
    have h2 : b*y=p-i := (Nat.mem_divisorsAntidiagonal.mp hb).1
    simpa only [quadSet, mem_filter, mem_product] using
      And.intro (And.intro (And.intro ha' (And.intro hb' (And.intro hx' hy')))
        (show a*x+b*y=p by omega)) h1
  · rintro ⟨a,b,x,y⟩ ht
    simp only [quadSet, mem_filter, mem_product, mem_Ico] at ht
    simp only [mem_product, Nat.mem_divisorsAntidiagonal]
    omega
  · intros; rfl
  · intros; rfl
  · intros
    simp only [weight, div_mul_div_comm]

theorem divisor_convolution_eq_quad_sum {p : ℕ} [Fact p.Prime] :
    (∑ i ∈ Ico 1 p, ((∑ d ∈ i.divisors, (d : ZMod p)^5) / (i : ZMod p)) *
      ((∑ d ∈ (p-i).divisors, (d : ZMod p)^5) / ((p-i : ℕ) : ZMod p))) =
    ∑ t ∈ quadSet p, weight p t := by
  calc
    _ = ∑ i ∈ Ico 1 p, ∑ t ∈ (quadSet p).filter (fun t => t.1*t.2.2.1=i), weight p t := by
      apply sum_congr rfl
      intro i hi
      have h := mem_Ico.mp hi
      have hi' : p-i ∈ Ico 1 p := mem_Ico.mpr (by omega)
      rw [expand_divisor hi, expand_divisor hi', Finset.sum_mul_sum, ← fiber_sum hi, Finset.sum_product]
    _ = _ := sum_fiberwise_of_maps_to (by
      rintro ⟨a,b,x,y⟩ ht
      simp only [quadSet, mem_filter, mem_product, mem_Ico] at ht
      apply mem_Ico.mpr
      change 1 ≤ a*x ∧ a*x < p
      have hax : 0<a*x := Nat.mul_pos ht.1.1.1 ht.1.2.2.1.1
      have hby : 0<b*y := Nat.mul_pos ht.1.2.1.1 ht.1.2.2.2.1
      omega) _
end A380581Telescope

/-! ## Vanishing of the quadratic coefficient -/

namespace A380581Telescope
open Finset Polynomial

theorem square_coeff_prime_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (B : (ZMod (p^4))[X]) (h0 : B.coeff 0 = 0)
    (hB : ∀ i ∈ Ico 1 p, ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) (ZMod p) (B.coeff i) =
      (∑ d ∈ i.divisors, (d : ZMod p)^5) / (i : ZMod p)) :
    ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) (ZMod p) ((B^2).coeff p) = 0 := by
  rw [pow_two, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, ← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (by omega : 0 < p)]
  simp only [Nat.sub_self, Nat.sub_zero, h0, zero_mul, mul_zero, zero_add, add_zero, map_sum, map_mul]
  rw [← weighted_sum_eq_zero hp5, ← divisor_convolution_eq_quad_sum]
  apply sum_congr rfl
  intro i hi
  have h := mem_Ico.mp hi
  rw [hB i hi, hB (p-i) (mem_Ico.mpr (by omega))]


end A380581Telescope

/-! ## The logarithmic derivative of the finite Euler product -/

open Polynomial Finset
namespace A380581Bridge
noncomputable section
abbrev P := ℤ[X]
def E (f:P) : P := X*f.derivative
def S (n k:ℕ) : P := ∑ j ∈ range (n+1), (X^k)^j
def G (n:ℕ) : P := ∏ k ∈ Icc 1 n, (S n k)^(k^4)
def H (n:ℕ) : P := ∑ k ∈ Icc 1 n, (k:P)^5*(S n k-1)
private theorem E_mul (f g:P) : E (f*g)=E f*g+f*E g := by
  unfold E; rw [derivative_mul]; ring
private theorem E_sub (f g:P) : E (f-g)=E f-E g := by
  simp [E,mul_sub]
private theorem E_one : E 1=0 := by simp [E]
private theorem E_X (j:ℕ) : E (X^j)=(j:P)*X^j := by
  cases j with
  | zero => simp [E]
  | succ j =>
    unfold E
    rw [derivative_X_pow, Nat.add_one_sub_one, C_eq_natCast, pow_succ]
    ring
private theorem E_pow (f:P) (j:ℕ) : E (f^j)=(j:P)*f^(j-1)*E f := by
  simp only [E,derivative_pow,C_eq_natCast]; ring

private theorem local_factor {R:Type*} [CommRing R] (φ:P →+* R)
    {n k:ℕ} (hk:1≤k) (hzero:φ (X^(n+1))=0) :
    φ (E (S n k))=φ ((k:P)*(S n k)*(S n k-1)) := by
  have hh : S n k * (1-X^k) = 1-X^(k*(n+1)) := by
    simpa only [S,pow_mul] using geom_sum_mul_neg (X^k:P) (n+1)
  have hz : φ (X^(k*(n+1)))=0 := by
    rw [Nat.mul_comm, pow_mul,map_pow,hzero,zero_pow (by omega : k≠0)]
  have he := congrArg φ (congrArg E hh)
  simp only [E_mul,E_sub,E_one,E_X,map_add,map_sub,map_mul,map_neg,map_one,map_natCast,hz,
    mul_zero,zero_sub,neg_zero] at he
  have hm := congrArg φ hh
  simp only [map_mul,map_sub,map_one,hz,sub_zero] at hm
  simp only [map_mul,map_natCast,map_sub,map_one]
  linear_combination (φ (S n k))*he -
    (φ (E (S n k)))*hm - (k:R)*(φ (S n k))*hm


private theorem pow_rule {R:Type*} [CommRing R] {φ:P →+* R} {f:P} {l:R}
    (hl:φ (E f)=φ f*l) (j:ℕ) : φ (E (f^j))=φ (f^j)*((j:R)*l) := by
  induction j with
  | zero => simp [E_one]
  | succ j ih => rw [pow_succ,E_mul,map_add,map_mul,map_mul,ih,hl,Nat.cast_succ]; simp only [map_mul]; ring

private theorem prod_rule {R:Type*} [CommRing R] {φ:P →+* R} {s:Finset ℕ}
    {f:ℕ → P} {l:ℕ → R} (H:∀ k∈s, φ (E (f k))=φ (f k)*l k) :
    φ (E (∏ k∈s, f k))=φ (∏ k∈s,f k)*(∑ k∈s,l k) := by
  induction s using Finset.induction_on with
  | empty => simp [E_one]
  | @insert a s ha ih =>
    have h1 := H a (mem_insert_self ..)
    have h2 := ih fun k hk => H k (mem_insert_of_mem hk)
    rw [prod_insert ha,sum_insert ha,E_mul,map_add,map_mul,map_mul,h1,h2,map_mul]; ring

theorem euler_mapped {R:Type*} [CommRing R] (φ:P →+* R) (n:ℕ) (hzero:φ (X^(n+1))=0) :
    φ (E ((G n)^n)) = φ ((G n)^n)*((n:R)*φ (H n)) := by
  apply pow_rule
  unfold G H
  rw [map_sum]
  apply prod_rule
  intro k hk
  have h1 := local_factor φ (Finset.mem_Icc.mp hk).1 hzero
  have h2 : φ (E (S n k))=φ (S n k)*((k:R)*(φ (S n k)-1)) := by
    rw [h1]; simp only [map_mul,map_natCast,map_sub,map_one];ring
  rw [pow_rule h2]
  simp only [Nat.cast_pow,map_mul,map_pow,map_natCast,map_sub,map_one]
  ring

theorem euler_dvd (n:ℕ) :
    (X^(n+1):P) ∣ E ((G n)^n) - ((G n)^n)*((n:P)*H n) := by
  let I : Ideal P := Ideal.span {X^(n+1)}
  apply (Ideal.mem_span_singleton).mp
  change _ ∈ I
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  rw [map_sub,sub_eq_zero]
  have hz : Ideal.Quotient.mk I (X^(n+1))=0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))
  simpa only [map_mul,map_natCast] using euler_mapped (Ideal.Quotient.mk I) n hz


theorem coeff_E (f:P) (t:ℕ) : (E f).coeff t = (t:ℤ)*f.coeff t := by
  cases t with
  | zero => simp [E]
  | succ t => rw [E,coeff_X_mul,coeff_derivative]; push_cast;ring

theorem coeff_S {t n k:ℕ} (ht:t≤n) (hk:1≤k) :
    (S n k).coeff t = if k∣t then 1 else 0 := by
  classical
  simp only [S,finsetSum_coeff,← pow_mul,coeff_X_pow]
  by_cases hd : k∣t
  · obtain ⟨j,hj⟩ := hd
    rw [if_pos (show k∣t from ⟨j,hj⟩)]
    have hjn : j∈range (n+1) := by
      have := Nat.le_mul_of_pos_left j hk
      simp only [mem_range]; omega
    rw [Finset.sum_eq_single_of_mem j hjn]
    · simp [hj]
    · intro b hb hne
      have hh : k*b ≠ t := by
        rw [hj]; exact fun h => hne (Nat.eq_of_mul_eq_mul_left hk h)
      simp [Ne.symm hh]
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro j hj
    have hh : k*j ≠ t := fun h => hd ⟨j,h.symm⟩
    simp [Ne.symm hh]

def sigma5 (t:ℕ) : ℤ := ∑ d ∈ t.divisors, (d:ℤ)^5

theorem coeff_H {n t:ℕ} (ht:t≤n) : (H n).coeff t = sigma5 t := by
  classical
  unfold H sigma5
  simp only [finsetSum_coeff,← C_eq_natCast,← map_pow,coeff_C_mul,coeff_sub]
  by_cases hz:t=0
  · subst t
    simp only [Nat.divisors_zero,sum_empty,coeff_one_zero]
    apply sum_eq_zero
    intro k hk
    rw [coeff_S ht (mem_Icc.mp hk).1];simp
  · simp only [coeff_one,if_neg hz,sub_zero]
    trans ∑ k ∈ (Icc 1 n).filter (fun k => k∣t), (k:ℤ)^5
    · rw [Finset.sum_filter]
      apply sum_congr rfl
      intro k hk
      rw [coeff_S ht (mem_Icc.mp hk).1]
      split_ifs <;> simp
    · congr 1
      ext k
      simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,hz⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hz),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h.1).trans ht⟩,h.1⟩⟩

theorem euler_coeff {n t:ℕ} (ht:t≤n) :
    (t:ℤ)*((G n)^n).coeff t = ((G n)^n*((n:P)*H n)).coeff t := by
  have h := X_pow_dvd_iff.mp (euler_dvd n) t (by omega)
  rwa [coeff_sub,sub_eq_zero,coeff_E] at h


theorem euler_recurrence {n t:ℕ} (ht:t≤n) :
    (t:ℤ)*((G n)^n).coeff t =
      (n:ℤ)* ∑ k ∈ range (t+1), sigma5 k * ((G n)^n).coeff (t-k) := by
  rw [euler_coeff ht]
  have hpol : (G n)^n*((n:P)*H n)=C (n:ℤ)*(H n*(G n)^n) := by rw [C_eq_natCast];ring
  rw [hpol,coeff_C_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [coeff_H (n:=n) (t:=k) (by have := mem_range.mp hk;omega)]

theorem coeff_G_pow_zero (n:ℕ) : ((G n)^n).coeff 0=1 := by
  rw [coeff_zero_eq_eval_zero,eval_pow]
  suffices hg : (G n).eval 0 = 1 by simp [hg]
  unfold G
  rw [eval_prod]
  apply prod_eq_one
  intro k hk
  rw [eval_pow,← coeff_zero_eq_eval_zero,coeff_S (by omega) (mem_Icc.mp hk).1]
  simp

end
end A380581Bridge

/-! ## The catalog polynomial over the integers -/

open Polynomial Finset
namespace A380581Bridge
open OMA.S_oeis_a380581
theorem cast_g (n : ℕ) : (g n).map (Nat.castRingHom ℤ)=G n := by
  classical
  simp [g,G,S,pow_mul,Polynomial.map_prod,Polynomial.map_sum]
theorem cast_a (n : ℕ) : (a n:ℤ) = ((G n)^n).coeff n := by
  rw [← cast_g,← Polynomial.map_pow,Polynomial.coeff_map]
  rfl
end A380581Bridge

/-! ## Integration of the lower-degree coefficients -/

open Finset Polynomial
namespace A380581Bridge
noncomputable section
abbrev R4 (p:ℕ) := ZMod (p^4)
def H4 (p:ℕ) : (R4 p)[X] := (H p).map (Int.castRingHom (R4 p))
def B (p:ℕ) : (R4 p)[X] :=
  ∑ i ∈ Ico 1 p, monomial i ((i:R4 p)⁻¹ * (H4 p).coeff i)
theorem coeff_B (p i:ℕ) : (B p).coeff i =
    if i∈Ico 1 p then (i:R4 p)⁻¹ * (H4 p).coeff i else 0 := by
  classical
  simp [B,finsetSum_coeff,coeff_monomial]
theorem coeff_B_zero (p:ℕ) : (B p).coeff 0=0 := by simp [coeff_B]
theorem coeff_B_top (p:ℕ) : (B p).coeff p=0 := by simp [coeff_B]
theorem sigma5_prime {p:ℕ} (hp:p.Prime) : sigma5 p=1+(p:ℤ)^5 := by
  simp [sigma5,hp.divisors,Ne.symm hp.ne_one]
theorem coeff_H4 {p i:ℕ} (hi:i≤p) : (H4 p).coeff i=(sigma5 i:R4 p) := by
  simp [H4,coeff_H hi]
theorem mul_coeff_B {p i:ℕ} (hp:p.Prime) (hi:i∈Ico 1 p) :
    (i:R4 p)*(B p).coeff i = (sigma5 i:R4 p) := by
  rw [coeff_B,if_pos hi,←mul_assoc,ZMod.mul_inv_of_unit,one_mul,coeff_H4 (mem_Ico.mp hi).2.le]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr
    (Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
theorem coeff_B_reduce {p i:ℕ} [Fact p.Prime] (rho:R4 p →+* ZMod p) (hi:i∈Ico 1 p) :
    rho ((B p).coeff i) = (sigma5 i:ZMod p)/(i:ZMod p) := by
  have hp := Fact.out (p:=p.Prime)
  have hh := congrArg rho (mul_coeff_B hp hi)
  simp only [map_mul,map_natCast,map_intCast] at hh
  apply (eq_div_iff ?_).mpr (by rwa [mul_comm])
  exact (ZMod.natCast_eq_zero_iff i p).not.mpr
    (Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)

theorem H4_minus_antideriv_dvd {p:ℕ} (hp:p.Prime) :
    (X^(p+1):(R4 p)[X]) ∣ H4 p -
      (X*(B p).derivative + C (1+(p:R4 p)^5)*X^p) := by
  rw [X_pow_dvd_iff]
  intro t ht
  rw [coeff_sub,sub_eq_zero,coeff_add,coeff_C_mul_X_pow,coeff_H4 (by omega)]
  by_cases ht0:t=0
  · subst t
    simp [sigma5,Ne.symm hp.ne_zero]
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
    rw [coeff_X_mul,coeff_derivative]
    by_cases he:u+1=p
    · have hz : (B p).coeff (u+1)=0 := by rw [he,coeff_B_top]
      rw [hz,show u.succ=p by omega,sigma5_prime hp]
      simp
    · have hi : u+1∈Ico 1 p := mem_Ico.mpr ⟨by omega,by omega⟩
      have hh := mul_coeff_B hp hi
      simp only [Nat.cast_succ] at hh
      simpa [he,Ne.symm he,mul_comm] using hh.symm

end
end A380581Bridge

/-! ## The Euler equation over the integers modulo p to the fourth power -/

open Polynomial
namespace A380581Bridge
noncomputable section
def A4 (p:ℕ) : (R4 p)[X] := ((G p)^p).map (Int.castRingHom (R4 p))
theorem A4_euler_dvd (p:ℕ) : (X^(p+1):(R4 p)[X]) ∣
    X*(A4 p).derivative - (A4 p)*((p:(R4 p)[X])*H4 p) := by
  have h := Polynomial.map_dvd (Int.castRingHom (R4 p)) (euler_dvd p)
  unfold A4 H4
  rw [derivative_map]
  simpa [E] using h
theorem A4_zero (p:ℕ) : (A4 p).coeff 0=1 := by rw [A4,coeff_map,coeff_G_pow_zero,map_one]
theorem A4_top (p:ℕ) : (A4 p).coeff p=(OMA.S_oeis_a380581.a p:R4 p) := by
  rw [A4,coeff_map,←cast_a]; simp
end
end A380581Bridge

/-! ## The cubic exponential polynomial -/

open Polynomial

namespace A380581Lift
noncomputable section

variable {R : Type*} [CommRing R]

def euler (f : R[X]) : R[X] := X * f.derivative

private lemma euler_add (f g : R[X]) : euler (f+g) = euler f + euler g := by
  simp [euler, mul_add]

private lemma euler_sub (f g : R[X]) : euler (f-g) = euler f - euler g := by
  simp [euler, mul_sub]

private lemma euler_mul (f g : R[X]) : euler (f*g) = euler f*g + f*euler g := by
  simp only [euler, derivative_mul]
  ring

private lemma euler_scale (a : R) (f : R[X]) : euler (C a*f) = C a * euler f := by
  rw [euler_mul]
  simp [euler]

private lemma euler_Xpow (n : ℕ) : euler (X^n : R[X]) = C (n:R) * X^n := by
  cases n with
  | zero => simp [euler]
  | succ n =>
    rw [euler, derivative_X_pow]
    simp only [Nat.add_one_sub_one]
    rw [pow_succ X n]
    ring

/-- Six times the cubic truncation of exp(rB). -/
def exp3 (r : R) (B : R[X]) : R[X] :=
  C 6 + C (6*r)*B + C (3*r^2)*B^2 + C (r^3)*B^3

private lemma euler_exp3 (r : R) (hr : r^4=0) (B : R[X]) :
    euler (exp3 r B) = C r * exp3 r B * euler B := by
  have h₄ : (C r : R[X])^4 = 0 := by rw [← map_pow, hr, map_zero]
  have h₂ : euler (B^2) = 2*B*euler B := by rw [pow_two,euler_mul]; ring
  have h₃ : euler (B^3) = 3*B^2*euler B := by rw [pow_succ,euler_mul,h₂]; ring
  simp only [exp3,euler_add,euler_scale,h₂,h₃]
  simp only [map_mul,map_pow,map_ofNat]
  have hc : euler (C (6:R)) = 0 := by simp [euler]
  simp only [map_ofNat] at hc
  linear_combination hc - B^3 * euler B * h₄

def candidate (p : ℕ) (s : R) (B : R[X]) : R[X] :=
  exp3 (p:R) B + C 6 * (C s * X^p)

private lemma vanish_boundary {Q : Type*} [CommRing Q] (φ : R[X] →+* Q)
    (p : ℕ) (hφ : φ (X^(p+1)) = 0) (s : R) (f : R[X]) (hf : X ∣ f) :
    φ (C s * X^p) * φ f = 0 := by
  obtain ⟨g,rfl⟩ := hf
  rw [← map_mul, show (C s * X^p) * (X*g) = C s * X^(p+1) * g by rw [pow_succ]; ring]
  simp [hφ]

theorem candidate_ode (p : ℕ) (hp : 0 < p) (hr : (p:R)^4=0)
    (s : R) (B H : R[X]) (hB : B.coeff 0 = 0)
    (hH : (X^(p+1) : R[X]) ∣ H - (euler B + C s * X^p)) :
    (X^(p+1) : R[X]) ∣ euler (candidate p s B) - (p:R[X]) * candidate p s B * H := by
  let I : Ideal R[X] := Ideal.span {X^(p+1)}
  let φ := Ideal.Quotient.mk I
  have hφ : φ (X^(p+1))=0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))
  have hshift : φ H = φ (euler B) + φ (C s * X^p) := by
    have h := (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mpr (Ideal.mem_span_singleton.mpr hH)
    change φ (H - (euler B + C s * X^p))=0 at h
    simpa [map_add, map_sub, sub_eq_zero] using h
  have hb := vanish_boundary φ p hφ s B (X_dvd_iff.mpr hB)
  have hd := vanish_boundary φ p hφ s (euler B) (dvd_mul_right X _)
  have hx : (X:R[X]) ∣ C s * X^p := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hz := vanish_boundary φ p hφ s (C s * X^p) hx
  have hs : φ (exp3 (p:R) B) * φ (C s * X^p) = 6 * φ (C s * X^p) := by
    simp only [exp3, map_add, map_mul, map_pow, map_ofNat, map_natCast]
    simp only [map_mul, map_pow] at hb
    linear_combination (6*(p:R[X] ⧸ I) + 3*(p:R[X] ⧸ I)^2*(φ B) +
      (p:R[X] ⧸ I)^3*(φ B)^2) * hb
  have hdb : euler (C s * X^p) = (p:R[X]) * (C s * X^p) := by
    rw [euler_scale,euler_Xpow,C_eq_natCast]
    ring
  apply Ideal.mem_span_singleton.mp
  change _ ∈ I
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  change φ (_-_) = 0
  rw [map_sub,sub_eq_zero]
  simp only [candidate,euler_add,euler_scale,euler_exp3 _ hr,hdb]
  simp only [map_add,map_mul,map_pow,map_ofNat,map_natCast,hshift] at hs hd hz ⊢
  linear_combination -(p:R[X] ⧸ I)*hs - 6*(p:R[X] ⧸ I)*hd -
    6*(p:R[X] ⧸ I)*hz


end
end A380581Lift

/-! ## Uniqueness through degree p and the final congruence -/

namespace A380581LiftEnd

open Polynomial
theorem ode_end {p : ℕ} (hp : p.Prime)
    (P H : (ZMod (p^4))[X]) (hP : P.coeff 0 = 0) (hH : H.coeff 0 = 0)
    (hODE : X^(p+1) ∣ X*P.derivative-(p : (ZMod (p^4))[X])*P*H) :
    (p : ZMod (p^4))*P.coeff p=0 := by
  have hXH := X_dvd_iff.mpr hH
  have step {t : ℕ} (ht : t≤p) (htP : X^t ∣ P) : (t : ZMod (p^4))*P.coeff t=0 := by
    have hprod : X^(t+1) ∣ (p : (ZMod (p^4))[X])*P*H := by
      rw [pow_succ X t, mul_assoc (p : (ZMod (p^4))[X]) P H]
      exact dvd_mul_of_dvd_right (mul_dvd_mul htP hXH) _
    have h1 := X_pow_dvd_iff.mp hprod t (by omega)
    have h2 := X_pow_dvd_iff.mp hODE t (by omega)
    rw [coeff_sub,h1,sub_zero] at h2
    cases t with
    | zero => simp
    | succ t => simpa [coeff_X_mul,coeff_derivative,mul_comm] using h2
  have aux (t : ℕ) (ht : t ≤ p) : X^t ∣ P := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hprev := ih (show t ≤ p by omega)
      apply X_pow_dvd_iff.mpr
      intro d hd
      rcases lt_or_eq_of_le (show d≤t by omega) with hlt|rfl
      · exact X_pow_dvd_iff.mp hprev _ hlt
      · by_cases hz : d=0
        · simpa [hz] using hP
        · have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<4)).2
              (Nat.not_dvd_of_pos_of_lt (by omega : 0<d) (by omega : d<p))
          exact (hu.mul_right_eq_zero).mp (step (by omega) hprev)
  exact step (by omega) (aux p le_rfl)

theorem end_congruence {p : ℕ} (hp : p.Prime) (hp5 : 5≤p) (A : ℕ) (B C : ZMod (p^4))
    (hB : ZMod.castHom (dvd_pow_self p (by decide : 4≠0)) (ZMod p) B=0)
    (h : (p : ZMod (p^4))*(6*(A:ZMod (p^4))-
         (6*(1+(p:ZMod (p^4))^5)+3*(p:ZMod (p^4))^2*B+(p:ZMod (p^4))^3*C))=0) :
    A ≡ 1 [MOD p^3] := by
  have : NeZero (p^4) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : (B.val : ZMod p)=0 := by
    rw [ZMod.natCast_val]
    exact hB
  obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff B.val p).mp hv
  have hB' : B=(p : ZMod (p^4))*k := by
    conv_lhs => rw [← ZMod.natCast_zmod_val B,hk,Nat.cast_mul]
  rw [hB'] at h
  have hpow : (p : ZMod (p^4))^4=0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have h6 : ¬p∣6 := by
    intro hd
    have hh := Nat.le_of_dvd (by decide : 0<6) hd
    interval_cases p
    · exact (by decide : ¬5 ∣ 6) hd
    · exact (by decide : ¬Nat.Prime 6) hp
  have hu : IsUnit (6 : ZMod (p^4)) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<4)).2 h6
  have he : (p : ZMod (p^4))*(A : ZMod (p^4)) = (p : ZMod (p^4)) := by
    apply hu.mul_left_cancel
    linear_combination h + (6*(p:ZMod (p^4))^2 + 3*k + C)*hpow
  apply Nat.ModEq.mul_left_cancel' hp.ne_zero
  rw [← pow_succ']
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa using he

end A380581LiftEnd

/-! ## Proof of the prime-level conjecture -/

open Finset Polynomial
open A380581Bridge A380581Lift

theorem OMA.solution : type_of% @OMA.S_oeis_a380581.main := by
  intro p hp hp5
  let : Fact p.Prime := ⟨hp⟩
  let s : R4 p := 1+(p:R4 p)^5
  let T := candidate p s (B p)
  let D := C (6:R4 p) * A4 p - T
  have hr : (p:R4 p)^4=0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have hT := candidate_ode p hp.pos hr s (B p) (H4 p) (coeff_B_zero p) (H4_minus_antideriv_dvd hp)
  have hA := A4_euler_dvd p
  have hD : (X^(p+1) : (R4 p)[X]) ∣ X*D.derivative-(p:(R4 p)[X])*D*H4 p := by
    convert dvd_sub (dvd_mul_of_dvd_right hA (C (6:R4 p))) hT using 1
    simp only [D,T,euler, map_sub,derivative_C_mul]
    ring
  have hB0 := coeff_B_zero p
  have hBpow (j : ℕ) (hj : 0 < j) : ((B p)^j).coeff 0 = 0 :=
    X_dvd_iff.mp (dvd_trans (X_dvd_iff.mpr hB0) (dvd_pow_self _ (by omega)))
  have hT0 : T.coeff 0 = 6 := by
    simp only [T,candidate,exp3,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow]
    simp [hB0,hBpow 2 (by decide),hBpow 3 (by decide),Ne.symm hp.ne_zero]
  have hD0 : D.coeff 0 = 0 := by simp [D, A4_zero, hT0]
  have hH0 : (H4 p).coeff 0 = 0 := by simp [coeff_H4 (Nat.zero_le p),sigma5]
  have hd := A380581LiftEnd.ode_end hp D (H4 p) hD0 hH0 hD
  have hBtop := coeff_B_top p
  have hTtop : T.coeff p = 6*s + 3*(p:R4 p)^2*((B p)^2).coeff p +
      (p:R4 p)^3*((B p)^3).coeff p := by
    simp only [T,candidate,exp3,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow]
    simp [hp.ne_zero,hBtop]
    ring
  have hsq := A380581Telescope.square_coeff_prime_zero hp5 (B p) hB0 (by
    intro i hi
    rw [coeff_B_reduce _ hi]
    simp [sigma5])
  apply A380581LiftEnd.end_congruence hp hp5 _ _ _ hsq
  simpa only [D, coeff_sub, coeff_C_mul, A4_top, hTtop, s] using hd
