import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R1

-- Reduction OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H4.R1.H2.R1 of step OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H4.R1.H2
-- Credit: @para1lel

/-!
# Uniform bounds with the larger upper prime simple

Suppose n+12=p^a q as in @eruannaarte's H2 in #174257. We prove

    p≥7,    2≤a≤6,    q < p^12 (p^(a−1))^4 ≤ p^32.

For fixed p the two residual problems thus have only finitely many
candidates. The argument uses A=p^(a−1), F=p+q−1, T=n−φ(n)=F A and
X=n²−σ(n)φ(n). Factor n=D R v with D containing one fewer copy of
each repeated prime, R the product of those primes, v the product of
the simple primes. Then R ∣ D ∣ F and D ∣ p(p−1)A+12.

* For q≤p² the least prime r of D satisfies pq≤rF. If r²≤D and
  r≤p−2, then (p−r)r²≤p(p−1), impossible for p/2<r≤p−2. Hence D=R
  is prime and v=xy with x,y distinct primes. Eliminating x+y and xy
  gives a linear equation in A with positive coefficient divisible by
  four. Its size and a sharper lower bound when r>p give A<p^6.
* For q>p² and A≥p^6, weighted Cauchy gives X≤2A q² and forces a large
  weight at any repeated prime. Stripping its full power leaves too
  little weight for the remaining cototient. This contradiction also
  gives A<p^6.
* The identity pT−n=p(p−1)A+12 bounds the simple primes independently
  of q by comparing p φ(R) with (p−1)R. Equality is impossible as p∤R.

The weighted Cauchy, stripping and decomposition lemmas adapt our
#355882 and #356082. The two-simple-prime elimination builds on #355918.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R1_H2_R1

open Nat ArithmeticFunction OeisA56777
open scoped ArithmeticFunction.sigma

/-- Nearby upper primes force exactly one repeated base, with multiplicity two.
The exact linear elimination is included as a search constraint. -/
def H1 : Prop := ∀ n p q a r x y k : ℕ,
    Odd n → A n → p.Prime → q.Prime → 7≤p → p+4≤q → q≤p^2 →
    p%4=3 → q%4=3 → 2≤a → a≤6 → n+12=p^a*q →
    r.Prime → 5≤r → x.Prime → y.Prime → x≠y → r.Coprime (x*y) →
    n=r^2*(x*y) → r*k+1=p+q → p*q≤r*(p+q-1) → r≠p →
    r ∣ p*(p-1)*p^(a-1)+12 →
    (↑(p^(a-1):ℕ):ℤ) * (((q:ℤ)+2*p-1-(p-1:ℤ)*k)*r^2*(r-1:ℤ)-
      (p-1:ℤ)*(r+2)*(r*(p+q-1:ℤ)-p*q)) =
      ((p-1:ℤ)*(2*r^2+2*r+2)+q+1)*r^2*(r-1:ℤ)+12*(p-1:ℤ)*(r+2) →
    False

/-- In the separated range both a and q are bounded in terms of p.
D uses one fewer copy of each repeated prime and R is their radical. -/
def H2 : Prop := ∀ n p q a F D R v : ℕ,
    Odd n → A n → 3 ≤ n.primeFactors.card →
    8 ∣ n.totient → (n+12).totient%8=4 →
    1 ≤ (n.primeFactors.filter fun r => Odd (n.factorization r)).card →
    (n.primeFactors.filter fun r => Odd (n.factorization r)).card ≤ 2 →
    p.Prime → q.Prime → 7≤p → p+4≤q → p^2<q → p%4=3 → q%4=3 →
    2≤a → a≤6 → q<p^12*(p^(a-1))^4 → n+12=p^a*q → F+1=p+q →
    n=D*R*v → Squarefree R → R ∣ D → D ∣ F → 5≤R →
    (∀ t : ℕ, t.Prime → t ∣ D → t ∣ R) → (D*R).Coprime v →
    n.totient=D*R.totient*v.totient →
    D ∣ p*(p-1)*p^(a-1)+12 → 2*D≤p^2*p^(a-1) →
    F^2*p^(a-1) ≤ (D+2)*(p^2*p^(a-1)+q^2+p*q) →
    (v=1 ∨ v.Prime ∨ ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x<y ∧ v=x*y) →
    v≤(p^3*p^(a-1))^3 → False

namespace LargeSimple

variable {n m p q a b r x y v F D R A B k : ℕ}

/-- Weighted Cauchy for composing the two cototient bounds. -/
lemma combine (b c d f g x y : ℤ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hx : x^2 ≤ c*f) (hy : y^2 ≤ d*g) :
    (x*b+y)^2 ≤ (c+d)*(f*b^2+g) := by
  rcases hc.eq_or_lt with h|h
  · subst c
    have he : x=0 := by nlinarith
    rw [he]
    linarith only [hy,mul_nonneg (mul_nonneg hd hf) (sq_nonneg b)]
  rcases hd.eq_or_lt with h'|h'
  · subst d
    have he : y=0 := by nlinarith
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg b),mul_nonneg hc hg]
  apply le_of_mul_le_mul_left _ (mul_pos h h')
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ (c+d)*d*b^2 by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ (c+d)*c by positivity),
    sq_nonneg (d*b*x-c*y)]

lemma compose (a b f g s t c d : ℤ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) (hs : f ≤ s)
    (h1 : (a-f)^2 ≤ c*(a^2-s*f)) (h2 : (b-g)^2 ≤ d*(b^2-t*g))
    (h3 : 0 ≤ a^2-s*f) (h4 : 0 ≤ b^2-t*g) :
    (a*b-f*g)^2 ≤ (c+d)*((a*b)^2-(s*t)*(f*g)) ∧
    0 ≤ (a*b)^2-(s*t)*(f*g) := by
  have h5 : (f*(b-g))^2 ≤ d*(s*f*(b^2-t*g)) := by
    have hh : f^2 ≤ s*f := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg f),
      mul_le_mul_of_nonneg_right hh (mul_nonneg hd h4)]
  have h6 := mul_nonneg (mul_nonneg (hf.trans hs) hf) h4
  have h7 := combine b c d _ _ _ _ hc hd h3 h6 h1 h5
  constructor
  · rw [show a*b-f*g=(a-f)*b+f*(b-g) by ring]
    convert h7 using 1
    ring
  · linarith only [h6,mul_nonneg h3 (sq_nonneg b)]

lemma weight_mul {a b : ℕ} (ha : a≠0) (hb : b≠0) (hc : a.Coprime b) :
    (∑ x ∈ (a*b).primeFactors, x^((a*b).factorization x-1)) =
      (∑ x ∈ a.primeFactors, x^(a.factorization x-1)) +
      (∑ x ∈ b.primeFactors, x^(b.factorization x-1)) := by
  rw [Nat.primeFactors_mul ha hb,Nat.factorization_mul ha hb,
    Finset.sum_union hc.disjoint_primeFactors]
  congr 1
  · apply Finset.sum_congr rfl
    intro x hx
    have ht : x ∉ b.primeFactors := Finset.disjoint_left.mp hc.disjoint_primeFactors hx
    have hd : ¬ x∣b := fun hh => ht (Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primeFactors.mp hx).1,hh,hb⟩)
    rw [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,add_zero]
  · apply Finset.sum_congr rfl
    intro x hx
    have ht : x ∉ a.primeFactors := Finset.disjoint_right.mp hc.disjoint_primeFactors hx
    have hd : ¬ x∣a := fun hh => ht (Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primeFactors.mp hx).1,hh,ha⟩)
    rw [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,zero_add]

lemma prime_product (hp : p.Prime) :
    σ 1 (p^a)*(p-1)+1=p^(a+1) := by
  rw [sigma_one_apply_prime_pow hp]
  simpa [Nat.sub_add_cancel hp.one_le] using geom_sum_mul_add (p-1) (a+1)

lemma prime_defect (hp : p.Prime) :
    (p^(a+1))^2=σ 1 (p^(a+1))*(p^(a+1)).totient + p^a := by
  rw [Nat.totient_prime_pow_succ hp]
  have h1 := congrArg (p^a * ·) (prime_product (a:=a+1) hp)
  rw [show (p^(a+1))^2=p^a*p^(a+1+1) by ring,←h1]
  ring

lemma weighted_cauchy (n : ℕ) :
    ((n:ℤ)-n.totient)^2 ≤
      (↑(∑ x ∈ n.primeFactors, x^(n.factorization x-1)) : ℤ)*
      ((n:ℤ)^2-(σ 1 n:ℤ)*n.totient) ∧
    0 ≤ (n:ℤ)^2-(σ 1 n:ℤ)*n.totient := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p a hp ha =>
    cases a with
    | zero => omega
    | succ a =>
      have h1 : ((p^(a+1):ℕ):ℤ)^2-(σ 1 (p^(a+1)):ℤ)*(p^(a+1)).totient=↑(p^a:ℕ) := by
        rw [sub_eq_iff_eq_add]
        rw [add_comm (↑(p^a:ℕ):ℤ)]
        exact_mod_cast prime_defect (a:=a) hp
      rw [h1,Nat.primeFactors_prime_pow ha.ne' hp,Finset.sum_singleton,
        hp.factorization_pow,Finsupp.single_eq_same,Nat.add_sub_cancel,
        Nat.totient_prime_pow_succ hp]
      zify [hp.pos]
      constructor
      · rw [pow_succ]
        exact le_of_eq (by ring)
      · positivity
  | coprime a b ha hb hc iha ihb =>
    have hs : a.totient ≤ σ 1 a := by
      apply (Nat.totient_le a).trans
      rw [ArithmeticFunction.sigma_one_apply]
      exact Finset.single_le_sum (f:=id) (by intros;omega)
        (Nat.mem_divisors.mpr ⟨dvd_refl a,by omega⟩)
    rw [weight_mul (by omega) (by omega) hc,Nat.totient_mul hc,
      isMultiplicative_sigma.map_mul_of_coprime hc]
    simp only [Nat.cast_add,Nat.cast_mul]
    exact compose _ _ _ _ _ _ _ _ (by positivity) (by positivity)
      (by positivity) (by exact_mod_cast hs) iha.1 ihb.1 iha.2 ihb.2


/-- The repeated part of n is D R, where D contains one fewer
copy of each repeated prime, and R is their product. -/
lemma decompose (hn : n ≠ 0) :
    ∃ D R v : ℕ, n=D*R*v ∧ R ∣ D ∧ Squarefree R ∧ Squarefree v ∧
      (D*R).Coprime v ∧ (D*R).totient=D*R.totient ∧
      (∀ t : ℕ, t.Prime → t ∣ D → t ∣ R) ∧
      (∑ t ∈ n.primeFactors, t^(n.factorization t-1)) ≤
        (if D=1 then 0 else D)+v.primeFactors.card := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨1,1,1,by simp⟩
  | prime_pow p a hp ha =>
    have hs : Squarefree p := hp.prime.squarefree
    by_cases h : a=1
    · subst a
      refine ⟨1,1,p,by simp [hs,hp.primeFactors,hp.factorization]⟩
    obtain ⟨k,rfl⟩ : ∃ k, a=k+2 := ⟨a-2,by omega⟩
    refine ⟨p^(k+1),p,1,by ring,dvd_pow_self p (by omega),hs,
      squarefree_one,by simp,?_,fun t ht hd => ht.dvd_of_dvd_pow hd,?_⟩
    rw [←pow_succ,Nat.totient_prime_pow_succ hp,Nat.totient_prime hp]
    · rw [Nat.primeFactors_prime_pow (by omega) hp,Finset.sum_singleton,
        hp.factorization_pow,Finsupp.single_eq_same,if_neg (by
          exact ne_of_gt (one_lt_pow₀ hp.one_lt (by omega : k+1≠0)))]
      simp
  | coprime a b ha hb hc iha ihb =>
    rw [weight_mul (by omega) (by omega) hc]
    obtain ⟨A,r,x,rfl,hr,hs,hx,hcx,ht,hd,haW⟩ := iha (by omega)
    obtain ⟨C,s,y,rfl,hu,hv,hy,hcy,hw,he,hbW⟩ := ihb (by omega)
    have h₁ := (hc.of_dvd_left (dvd_mul_right _ _)).of_dvd_right (dvd_mul_right _ _)
    have h₂ := (hc.of_dvd_left (dvd_mul_left _ _)).of_dvd_right (dvd_mul_left _ _)
    have h₃ := (h₁.of_dvd_left (dvd_mul_left _ _)).of_dvd_right (dvd_mul_left _ _)
    refine ⟨A*C,r*s,x*y,by ring,Nat.mul_dvd_mul hr hu,
      Nat.squarefree_mul_iff.mpr ⟨h₃,hs,hv⟩,Nat.squarefree_mul_iff.mpr ⟨h₂,hx,hy⟩,?_,?_,?_,?_⟩
    · rw [show A*C*(r*s)=A*r*(C*s) by ring]
      exact (hcx.mul_right ((hc.of_dvd_left (dvd_mul_right _ _)).of_dvd_right
        (dvd_mul_left _ _))).mul_left
          (((hc.symm.of_dvd_left (dvd_mul_right _ _)).of_dvd_right
            (dvd_mul_left _ _)).mul_right hcy)
    · rw [show A*C*(r*s)=A*r*(C*s) by ring,Nat.totient_mul h₁,
        Nat.totient_mul h₃,ht,hw]
      ring
    · intro t hp ht'
      exact hp.dvd_mul.mpr ((hp.dvd_mul.mp ht').imp (hd t hp) (he t hp))
    · rw [Nat.primeFactors_mul hx.ne_zero hy.ne_zero,Finset.card_union_of_disjoint
        h₂.disjoint_primeFactors]
      have hA : 0<A := by by_contra! h; simp [show A=0 by omega] at ha
      have hC : 0<C := by by_contra! h; simp [show C=0 by omega] at hb
      have h₄ : (if A=1 then 0 else A)+(if C=1 then 0 else C) ≤
          (if A*C=1 then 0 else A*C) := by
        by_cases h : A=1
        · simp [h]
        by_cases h' : C=1
        · simp [h']
        have h₂A : 2≤A := by omega
        have h₂C : 2≤C := by omega
        rw [if_neg h,if_neg h',if_neg (by nlinarith only [h₂A,h₂C])]
        nlinarith only [h₂A,h₂C]
      omega

lemma simple_shape (hm : m ≠ 0) (hv : Squarefree v) (hc : m.Coprime v)
    (he : n=m*v)
    (h2 : (n.primeFactors.filter fun t => Odd (n.factorization t)).card ≤ 2) :
    v=1 ∨ v.Prime ∨
      ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x<y ∧ v=x*y := by
  have hsub : v.primeFactors ⊆ n.primeFactors.filter (fun t => Odd (n.factorization t)) := by
    intro t h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    have hnd : ¬ t ∣ m := hp.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left hd)
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · rw [he,Nat.primeFactors_mul hm hv.ne_zero]
      exact Finset.mem_union_right _ h
    rw [he,Nat.factorization_mul hm hv.ne_zero,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd,
      Nat.factorization_eq_one_of_squarefree hv hp hd]
    decide
  have hcard := (Finset.card_le_card hsub).trans h2
  interval_cases h : v.primeFactors.card
  · left
    conv_lhs => rw [←Nat.prod_primeFactors_of_squarefree hv,Finset.card_eq_zero.mp h]
    simp
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
    have hmx : x ∈ v.primeFactors := by simp [hx]
    have he' := Nat.prod_primeFactors_of_squarefree hv
    rw [hx,Finset.prod_singleton] at he'
    exact .inr (.inl (he' ▸ (Nat.mem_primeFactors.mp hmx).1))
  · obtain ⟨x,y,hne,hxy⟩ := Finset.card_eq_two.mp h
    have hmx : x ∈ v.primeFactors := by simp [hxy]
    have hmy : y ∈ v.primeFactors := by simp [hxy]
    have he' : v=x*y := by
      conv_lhs => rw [←Nat.prod_primeFactors_of_squarefree hv,hxy]
      simp [hne]
    have hx := (Nat.mem_primeFactors.mp hmx).1
    have hy := (Nat.mem_primeFactors.mp hmy).1
    right; right
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact ⟨x,y,hx,hy,hlt,he'⟩
    · exact ⟨y,x,hy,hx,hlt,by rwa [mul_comm]⟩

lemma chi (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (he : n+12=p^(a+1)*q^(b+1))
    (hφ : (n+12).totient=n.totient+12)
    (hσ : σ 1 (n+12)=σ 1 n+12) :
    (n:ℤ)^2-(σ 1 n:ℤ)*n.totient =
      ((p:ℤ)^a*q^b)*(p^2*p^a+q^2*q^b-1) +
      12*((σ 1 (n+12):ℤ)+(n+12).totient-2*(n+12)) := by
  have hc := (((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left (a+1)).pow_right (b+1)
  have h : ((n:ℤ)+12)^2-(σ 1 (n+12):ℤ)*(n+12).totient =
      ((p:ℤ)^a*q^b)*(p^2*p^a+q^2*q^b-1) := by
    have h₁ := prime_defect (a:=a) hp
    have h₂ := prime_defect (a:=b) hq
    rw [←show (↑(n+12:ℕ):ℤ)=n+12 by push_cast;rfl,he,
      Nat.totient_mul hc,isMultiplicative_sigma.map_mul_of_coprime hc]
    zify at h₁ h₂
    push_cast
    rw [show (↑(σ 1 (p^(a+1))):ℤ)*↑(σ 1 (q^(b+1)))*
      ((↑(p^(a+1)).totient:ℤ)*↑(q^(b+1)).totient) =
        (↑(σ 1 (p^(a+1)))*(↑(p^(a+1)).totient:ℤ))*
        (↑(σ 1 (q^(b+1)))*(↑(q^(b+1)).totient:ℤ)) by ring,
      eq_sub_of_add_eq h₁.symm,eq_sub_of_add_eq h₂.symm]
    ring
  zify at hφ hσ
  rw [hφ,hσ] at h ⊢
  linarith only [h]

lemma prime_sigma (hp : p.Prime) : σ 1 p = p+1 := by
  have h : σ 1 (p^1) = _ := sigma_one_apply_prime_pow hp
  simpa [Finset.sum_range_succ,add_comm] using h

lemma geometric (hq : q.Prime) (b : ℕ) :
    σ 1 (q^b)*(q-1)+1=q^(b+1) := by
  rw [sigma_one_apply_prime_pow hq]
  simpa [Nat.sub_add_cancel hq.one_le] using geom_sum_mul_add (q-1) (b+1)

/-- The cototient and the excess coincide at both endpoints. Write
F = p+q−1 and B = q^b when the larger prime has exponent b+1. -/
lemma jumps (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hF : F+1=p+q) (he : m+12=p*q^(b+1))
    (hφ : (m+12).totient=m.totient+12) (hσ : σ 1 (m+12)=σ 1 m+12) :
    m=m.totient+F*q^b ∧
    ((q:ℤ)-1)*((σ 1 m:ℤ)+m.totient-2*m) = ((p:ℤ)+2*q-1)*q^b-(p+1) := by
  have hc := ((Nat.coprime_primes hp hq).mpr hpq).pow_right (b+1)
  rw [he,Nat.totient_mul hc,Nat.totient_prime hp,Nat.totient_prime_pow_succ hq] at hφ
  rw [he,isMultiplicative_sigma.map_mul_of_coprime hc,prime_sigma hp] at hσ
  have hg := geometric hq (b+1)
  zify [hp.pos,hq.pos] at hφ hσ he hg hF
  push_cast [pow_succ] at he
  rw [pow_succ (q:ℤ) (b+1),pow_succ (q:ℤ) b] at hg
  constructor
  · zify
    linarith only [hφ,he,congrArg (fun z : ℤ => z*q^b) hF]
  · linarith only [congrArg (fun z : ℤ => ((p:ℤ)+1)*z) hg,
      congrArg (fun z : ℤ => ((q:ℤ)-1)*z) he,
      congrArg (fun z : ℤ => ((q:ℤ)-1)*z) hφ,
      congrArg (fun z : ℤ => ((q:ℤ)-1)*z) hσ]

lemma upper (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (hF : F+1=p+q) (he : n+12=p^(a+1)*q)
    (hφ : (n+12).totient=n.totient+12) (hσ : σ 1 (n+12)=σ 1 n+12) :
    n+12=p*q*p^a ∧ n=n.totient+F*p^a ∧
    ((p:ℤ)-1)*((σ 1 n:ℤ)+n.totient-2*n)=((q:ℤ)+2*p-1)*p^a-(q+1) := by
  exact ⟨by rw [he];ring,jumps hq hp hpq.ne' (show F+1=q+p by omega)
    (he.trans (mul_comm _ _)) hφ hσ⟩

/-- A zero-order upper bound for the excess using σ φ ≤ N². -/
lemma excess_upper {N k : ℕ} (hN : 1<N)
    (hn : N=p*q*B) (ht : N=N.totient+F*B)
    (h : k*F^2 ≤ p*q*(p*q-F)) :
    (k:ℤ)*((σ 1 N:ℤ)+N.totient-2*N) ≤ N := by
  have hφ := Nat.totient_pos.mpr (show 0<N by omega)
  have hb : 0<B := by by_contra! hh; simp [show B=0 by omega] at hn;omega
  have hf : F ≤ p*q := by apply le_of_mul_le_mul_right _ hb; omega
  have ht' : N.totient=(p*q-F)*B := by rw [Nat.sub_mul];omega
  have h₁ : k*(F*B)^2 ≤ N*N.totient := by
    rw [ht',hn]
    linarith only [Nat.mul_le_mul_right (B^2) h]
  zify at ht h₁
  rw [show (F:ℤ)*B=N-(N.totient:ℤ) by omega] at h₁
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < N.totient by omega)
  linarith only [h₁,mul_nonneg (show (0:ℤ) ≤ k by positivity) (weighted_cauchy N).2]

lemma excess_arithmetic (hp : 7≤p) (hq : 11≤q) (hF : F+1=p+q) :
    12*F^2 ≤ p*q*(p*q-F) := by
  have hf : F ≤ p*q := by nlinarith
  zify [hf]
  let u : ℤ := p-7
  let w : ℤ := q-11
  have hu : 0≤u := by dsimp [u]; omega
  have hw : 0≤w := by dsimp [w]; omega
  rw [show (F:ℤ)=p+q-1 by omega,show (p:ℤ)=7+u by dsimp [u]; omega,
    show (q:ℤ)=11+w by dsimp [w]; omega]
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma three_defect (hd : 3 ∣ n) (hnd : ¬9 ∣ n) :
    (n:ℤ)^2 ≤ 9*((n:ℤ)^2-(σ 1 n:ℤ)*n.totient) := by
  obtain ⟨m,rfl⟩ := hd
  have hc : (3:ℕ).Coprime m := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    intro h
    exact hnd (Nat.mul_dvd_mul_left 3 h))
  rw [Nat.totient_mul hc,isMultiplicative_sigma.map_mul_of_coprime hc,
    show σ 1 3=4 by decide,show Nat.totient 3=2 by decide]
  push_cast
  linarith only [(weighted_cauchy m).2]

lemma three_numeric (q A : ℤ) (hq : 7≤q) (ha : 3≤A) (h : 11≤q ∨ 9≤A) :
    9*(A*(9*A+q^2-1)+6*((q+5)*A-(q+1))) < (3*q*A-12)^2 := by
  rcases h with h|h
  · let u := q-11
    let v := A-3
    have hu : 0≤u := by dsimp [u];omega
    have hv : 0≤v := by dsimp [v];omega
    rw [show q=11+u by dsimp [u];omega,show A=3+v by dsimp [v];omega]
    apply sub_pos.mp
    ring_nf
    positivity
  · let u := q-7
    let v := A-9
    have hu : 0≤u := by dsimp [u];omega
    have hv : 0≤v := by dsimp [v];omega
    rw [show q=7+u by dsimp [u];omega,show A=9+v by dsimp [v];omega]
    apply sub_pos.mp
    ring_nf
    positivity

lemma first (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (hp4 : p%4=3) (hq4 : q%4=3) (hs : ¬Squarefree n)
    (he : n+12=p^(a+2)*q)
    (hφ : (n+12).totient=n.totient+12) (hσ : σ 1 (n+12)=σ 1 n+12) : 7≤p := by
  by_contra! h
  have h₃ : p=3 := by omega
  subst p
  have hq7 : 7≤q := by omega
  have h₉ : 9 ∣ n+12 := by
    rw [he,pow_add]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hl := three_defect (by omega : 3 ∣ n) (by omega)
  have hh : 11≤q ∨ 9≤3^(a+1) := by
    by_cases ha : a=0
    · subst a
      left
      by_contra! hh
      have hq' : q=7 := by omega
      rw [hq'] at he
      have hn : n=51 := by omega
      rw [hn] at hs
      exact hs ((Nat.squarefree_mul_iff (m:=3) (n:=17)).mpr ⟨by decide,
        Nat.prime_three.prime.squarefree,(by norm_num : Nat.Prime 17).prime.squarefree⟩)
    · right
      exact Nat.pow_le_pow_right (by decide : 0<3) (show 2≤a+1 by omega)
  obtain ⟨hn,_,hu⟩ := upper hp hq hpq (show q+2+1=3+q by omega) he hφ hσ
  have hχ := chi (b:=0) (a:=a+1) hp hq hpq (by simpa using he) hφ hσ
  have hχ' : (n:ℤ)^2-(σ 1 n:ℤ)*n.totient =
      3^(a+1)*(9*3^(a+1)+(q:ℤ)^2-1)+6*((q+5)*3^(a+1)-(q+1)) := by
    rw [hφ,hσ] at hχ
    norm_num at hχ hu
    linarith only [hχ,hu]
  have h₁ := three_numeric (q:ℤ) (3^(a+1)) (by omega)
    (by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<3) (show 1≤a+1 by omega)))
    (by exact_mod_cast hh)
  zify at hn
  have hn' : (n:ℤ)=3*q*3^(a+1)-12 := by linarith only [hn]
  rw [hχ',hn'] at hl
  exact (not_le_of_gt h₁) hl

lemma simple_card (h : v=1 ∨ v.Prime ∨
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x<y ∧ v=x*y) : v.primeFactors.card ≤ 2 := by
  rcases h with rfl|h|⟨x,y,hx,hy,_,rfl⟩
  · simp
  · simp [h.primeFactors]
  · rw [Nat.primeFactors_mul hx.ne_zero hy.ne_zero,hx.primeFactors,hy.primeFactors]
    exact (Finset.card_union_le _ _).trans (by simp)

lemma avoid (hp : p.Prime) (hp7 : 7≤p) (hd : p ∣ n+12) : ¬p ∣ n := by
  intro h
  have h₁ := (Nat.dvd_add_iff_right h).mpr hd
  rcases hp.dvd_mul.mp (show p ∣ 3*4 from h₁) with h'|h'
  · have := Nat.le_of_dvd (by decide : 0<3) h'
    omega
  · have := Nat.le_of_dvd (by decide : 0<4) h'
    omega

/-- Every common divisor of n and its totient divides the sum F and
the quantity p(p−1)A+12, independent of q. -/
lemma common (hp : p.Prime) (hp7 : 7≤p) (hF : F+1=p+q)
    (hn : n+12=p*q*p^a) (ht : n=n.totient+F*p^a)
    (hd : D ∣ n) (hd' : D ∣ n.totient) :
    D ∣ F ∧ D ∣ p*(p-1)*p^a+12 := by
  have hdp : ¬p ∣ n := avoid hp hp7 (by rw [hn,mul_assoc]; exact dvd_mul_right _ _)
  have hc := ((hp.coprime_iff_not_dvd.mpr hdp).symm.of_dvd_left hd).pow_right a
  have hf := hc.dvd_of_dvd_mul_right ((Nat.dvd_add_iff_right hd').mpr (ht ▸ hd))
  refine ⟨hf,?_⟩
  have h : n+(p*(p-1)*p^a+12)=p*F*p^a := by
    zify [hp.pos] at hn hF ⊢
    linarith only [hn,congrArg (fun z : ℤ => (p:ℤ)*z*p^a) hF]
  apply (Nat.dvd_add_iff_right hd).mpr
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hf _) _

lemma t_lower {n : ℕ} (hr : r.Prime) (hd : r∣n) :
    n ≤ r*(n-n.totient) := by
  obtain ⟨v,rfl⟩ := hd
  have aux : (r*v).totient + v ≤ r*v := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      by_cases hv : v = 0
      · simp [hv]
      by_cases hd : r ∣ v
      · obtain ⟨a,rfl⟩ := hd
        have ha : 0 < a := by by_contra! ht;simp [show a=0 by omega] at hv
        rw [Nat.totient_mul_of_prime_of_dvd hr (dvd_mul_right _ _),← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (ih a (by nlinarith [hr.two_le]))
      rw [Nat.totient_mul_of_prime_of_not_dvd hr hd]
      have hf := Nat.mul_le_mul_left (r-1) (Nat.totient_le v)
      zify [hr.pos] at hf ⊢
      linarith
  exact Nat.mul_le_mul_left r (by omega)

lemma repeated_lower (hp : p.Prime) (hpl : 7≤p)
    (hodd : Odd (p*q)) (hfo : Odd F) (ho : Odd n)
    (hn : n+12=p*q*A) (ht : n=n.totient+F*A) (ha : 7≤A)
    (hr : r.Prime) (hd : r^2 ∣ n) : p*q ≤ r*F ∧ r ≠ p := by
  have hnd := avoid hp hpl (n:=n) (by rw [hn,mul_assoc];exact dvd_mul_right _ _)
  have hrd := (dvd_pow_self r (by decide : (2:ℕ)≠0)).trans hd
  have hrp : r≠p := by rintro rfl;contradiction
  have hro : Odd r := Nat.odd_iff.mpr (hr.mod_two_eq_one_iff_ne_two.mpr (by
    rintro rfl
    have := Nat.odd_iff.mp ho
    omega))
  refine ⟨?_,hrp⟩
  have hle := t_lower hr hrd
  rw [show n-n.totient=F*A by omega] at hle
  by_contra! h
  have h₁ := Nat.odd_iff.mp hodd
  have h₂ := Nat.odd_iff.mp (hro.mul hfo)
  have h₃ : r*F+2 ≤ p*q := by omega
  have := Nat.mul_le_mul_right A h₃
  nlinarith only [hle,hn,this,ha]

lemma middle (p r : ℤ) (hp : 7≤p) (hr : p<2*r) (hr' : r+2≤p) :
    p*(p-1)<(p-r)*r^2 := by
  by_cases h : p=r+2
  · rw [h] at hp ⊢
    nlinarith
  let t := p-r-3
  let w := 2*r-p-1
  have ht : 0≤t := by dsimp [t];omega
  have hw : 0≤w := by dsimp [w];omega
  rw [show p=r+t+3 by dsimp [t];omega,show r=t+4+w by dsimp [t,w];omega]
  apply sub_pos.mp
  ring_nf
  positivity

lemma small_prime (hp : p.Prime) (hpl : 7≤p) (hpq : p<q) (hq : q≤p^2)
    (hodd : Odd (p*q)) (hfo : Odd F) (ho : Odd n) (hF : F+1=p+q)
    (hn : n+12=p*q*A) (ht : n=n.totient+F*A) (ha : 7≤A)
    (hd : D ∣ F) (hd5 : 5≤D) (hD : ∀ r : ℕ, r.Prime → r ∣ D → r^2 ∣ n) :
    D.Prime := by
  by_contra h
  let r := D.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hs : r^2 ≤ D := Nat.minFac_sq_le_self (by omega) h
  have hle := Nat.le_of_dvd (show 0<F by omega) hd
  have hrd := hD _ hr (Nat.minFac_dvd D)
  obtain ⟨hm,hne⟩ := repeated_lower hp hpl hodd hfo ho hn ht ha hr hrd
  have hr2 : p<2*r := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul hh (show F<2*q by omega).le]
  have hrp : r+2≤p := by
    have h₁ : r≤p := by nlinarith
    obtain ⟨v,hv⟩ := (dvd_pow_self r (by decide : (2:ℕ)≠0)).trans hrd
    rw [hv] at ho
    have := Nat.odd_iff.mp ho.of_mul_left
    have := Nat.odd_iff.mp hodd.of_mul_left
    omega
  have h₁ := middle p r (by omega) (by omega) (by omega)
  have h₂ := mul_le_mul_of_nonneg_left
    (show (r:ℤ)^2≤F by exact_mod_cast hs.trans hle)
    (show 0≤(p:ℤ)-r by omega)
  zify at hm hF
  linarith only [h₁,h₂,hm,congrArg (fun t : ℤ => (p:ℤ)*t) hF]

lemma lower (hf : F.Prime) (hx : x.Prime) (hy : y.Prime) (hne : x ≠ y)
    (hc : F.Coprime (x*y)) (he : m=F^2*(x*y)) (ht : m=m.totient+F*B) :
    (B:ℤ) = (x:ℤ)*y+(F-1:ℤ)*(x+y-1) ∧
    (σ 1 m:ℤ)+m.totient-2*m = B+(F+2:ℤ)*(x+y)+2*(F:ℤ)^2+F := by
  have hxy := (Nat.coprime_primes hx hy).mpr hne
  have hs : σ 1 (F^2) = F^2+F+1 := by
    rw [sigma_one_apply_prime_pow hf]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one]
    ring
  have hφ : m.totient = F*(F-1)*((x-1)*(y-1)) := by
    rw [he,Nat.totient_mul (hc.pow_left 2),Nat.totient_mul hxy,
      Nat.totient_prime hx,Nat.totient_prime hy,Nat.totient_prime_pow_succ hf 1,pow_one]
  have hσ : σ 1 m = (F^2+F+1)*((x+1)*(y+1)) := by
    rw [he,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left 2),
      isMultiplicative_sigma.map_mul_of_coprime hxy,hs,prime_sigma hx,prime_sigma hy]
  zify [hf.pos,hx.pos,hy.pos] at hφ hσ he ht
  have hb : (B:ℤ) = (x:ℤ)*y+(F-1:ℤ)*(x+y-1) := by
    apply mul_left_cancel₀ (show (F:ℤ) ≠ 0 by exact_mod_cast hf.ne_zero)
    linarith only [ht,he,hφ]
  exact ⟨hb, by linarith only [hb,hσ,hφ,he]⟩

lemma eliminate (p q r k x y A : ℤ)
    (hF : r*k+1=p+q)
    (hn : r^2*(x*y)+12=p*q*A)
    (ht : k*A=x*y+(r-1)*(x+y-1))
    (hu : (p-1)*(k*A+(r+2)*(x+y)+2*r^2+r)=(q+2*p-1)*A-(q+1)) :
    A*(((q+2*p-1)-(p-1)*k)*r^2*(r-1)-
      (p-1)*(r+2)*(r*(p+q-1)-p*q)) =
    ((p-1)*(2*r^2+2*r+2)+q+1)*r^2*(r-1)+12*(p-1)*(r+2) := by
  have hs : r^2*(r-1)*(x+y-1)=A*(r*(p+q-1)-p*q)+12 := by
    linear_combination -r^2*ht - hn + A*r*hF
  linear_combination -(r^2*(r-1))*hu + (p-1)*(r+2)*hs

lemma leading_lower (p q r k : ℤ) (hp : 7≤p) (hr : p+2≤r)
    (hk : 1≤k) (hf : r*k+1=p+q) :
    r^3 < ((q+2*p-1)-(p-1)*k)*r^2*(r-1)-
      (p-1)*(r+2)*(r*(p+q-1)-p*q) := by
  let u := p-7
  let v := r-p-2
  let w := k-1
  have hu : 0≤u := by dsimp [u];omega
  have hv : 0≤v := by dsimp [v];omega
  have hw : 0≤w := by dsimp [w];omega
  rw [show q=r*k+1-p by omega,show k=1+w by dsimp [w];omega,
    show r=p+2+v by dsimp [v];omega,show p=7+u by dsimp [u];omega]
  apply sub_pos.mp
  ring_nf
  positivity

lemma constant_bound (p q r t : ℤ) (hp : 7≤p) (hq : 0≤q) (hq' : q≤p^2)
    (hr : 5≤r) (h₁ : p≤t) (h₂ : r≤t) :
    ((p-1)*(2*r^2+2*r+2)+q+1)*r^2*(r-1)+12*(p-1)*(r+2) < 4*p*t^5 := by
  have hp0 : 0<p := by omega
  have hr0 : 0<r := by omega
  have ht : 0<t := by omega
  have h₃ : 2*p*t^5+(p^2+1)*t^3+12*p*(t+2) < 4*p*t^5 := by
    let u := p-7
    let v := t-p
    have hu : 0≤u := by dsimp [u];omega
    have hv : 0≤v := by dsimp [v];omega
    rw [show t=p+v by dsimp [v];omega,show p=7+u by dsimp [u];omega]
    apply sub_pos.mp
    ring_nf
    positivity
  have h₄ := mul_le_mul (show 2*(p-1)≤2*p by omega)
    (pow_le_pow_left₀ hr0.le h₂ 5) (by positivity) (by positivity)
  have h₅ := mul_le_mul (show q+1≤p^2+1 by omega)
    (pow_le_pow_left₀ hr0.le h₂ 3) (by positivity) (by positivity)
  have h₆ := mul_le_mul (show 12*(p-1)≤12*p by omega)
    (show r+2≤t+2 by omega) (by omega) (by positivity)
  linarith only [h₃,h₄,h₅,h₆,mul_nonneg (show 0≤2*(p-1)+(q+1) by omega)
    (sq_nonneg r)]

lemma size_from_identity (p q r k A : ℤ)
    (hp : 7≤p) (hq : p+4≤q) (hq' : q≤p^2) (hr : 5≤r)
    (hr' : r<p ∨ p+2≤r) (hk : 1≤k) (hf : r*k+1=p+q)
    (hpo : 2 ∣ p-1) (hqo : 2 ∣ q-1) (hro : 2 ∣ r-1)
    (ha : 0<A)
    (he : A*(((q+2*p-1)-(p-1)*k)*r^2*(r-1)-
      (p-1)*(r+2)*(r*(p+q-1)-p*q)) =
      ((p-1)*(2*r^2+2*r+2)+q+1)*r^2*(r-1)+12*(p-1)*(r+2)) : A<p^6 := by
  have hp0 : 0<p := by omega
  have hr0 : 0<r := by omega
  rcases hr' with h|h
  · have h₁ := constant_bound p q r p hp (by omega) hq' hr le_rfl h.le
    have h₂ : 0 < ((p-1)*(2*r^2+2*r+2)+q+1)*r^2*(r-1)+12*(p-1)*(r+2) := by
      have : 0<p-1 := by omega
      have : 0<r-1 := by omega
      have : 0<q := by omega
      positivity
    rw [←he] at h₂
    have h₃ := pos_of_mul_pos_right h₂ ha.le
    have hd : 4 ∣ ((q+2*p-1)-(p-1)*k)*r^2*(r-1)-
        (p-1)*(r+2)*(r*(p+q-1)-p*q) := by
      have h₅ : 2 ∣ (q+2*p-1)-(p-1)*k :=
        dvd_sub (by omega) (dvd_mul_of_dvd_left hpo _)
      have h₆ : 2 ∣ r*(p+q-1)-p*q := by
        rw [show r*(p+q-1)-p*q=(r-1)*(p+q-1)-(p-1)*(q-1) by ring]
        exact dvd_sub (dvd_mul_of_dvd_left hro _) (dvd_mul_of_dvd_left hpo _)
      exact dvd_sub (mul_dvd_mul (dvd_mul_of_dvd_left h₅ _) hro)
        (mul_dvd_mul (dvd_mul_of_dvd_left hpo _) h₆)
    have h₄ := mul_le_mul_of_nonneg_left (Int.le_of_dvd h₃ hd) ha.le
    linarith only [h₁,h₄,he]
  · have h₁ := constant_bound p q r r hp (by omega) hq' hr (by omega) le_rfl
    have h₂ := mul_lt_mul_of_pos_left (leading_lower p q r k hp h hk hf) ha
    have h₃ : 7*r ≤ 8*p^2 := by nlinarith [show r≤r*k by nlinarith]
    have h₄ : A<4*p*r^2 := by
      apply lt_of_mul_lt_mul_right _ (show 0≤r^3 by positivity)
      linarith only [h₁,h₂,he]
    linarith only [h₄,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₃ 2)
      (show 0≤4*p by positivity),mul_lt_mul_of_pos_right
      (show 256<49*p by omega) (show 0<p^5 by positivity)]

lemma two_primes {v : ℕ} (hf : F.Prime) (hv : Squarefree v) (hc : F.Coprime v)
    (he : m=F^2*v) (h3 : 3 ≤ m.primeFactors.card)
    (h2 : (m.primeFactors.filter fun t => Odd (m.factorization t)).card ≤ 2) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x ≠ y ∧ v=x*y := by
  have ht := pow_ne_zero 2 hf.ne_zero
  have he' : m.primeFactors = insert F v.primeFactors := by
    rw [he,Nat.primeFactors_mul ht hv.ne_zero,
      Nat.primeFactors_prime_pow (by decide : 2≠0) hf,Finset.singleton_union]
  have hsub : v.primeFactors ⊆ m.primeFactors.filter (fun t => Odd (m.factorization t)) := by
    intro t h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    have hnd : ¬ t ∣ F^2 := hp.coprime_iff_not_dvd.mp ((hc.pow_left 2).symm.of_dvd_left hd)
    refine Finset.mem_filter.mpr ⟨by rw [he']; exact Finset.mem_insert_of_mem h,?_⟩
    rw [he,Nat.factorization_mul ht hv.ne_zero,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd,
      Nat.factorization_eq_one_of_squarefree hv hp hd]
    decide
  rw [he'] at h3
  have hcard : v.primeFactors.card = 2 := by
    have := Finset.card_le_card hsub
    have := Finset.card_insert_le F v.primeFactors
    omega
  obtain ⟨x,y,hne,hxy⟩ := Finset.card_eq_two.mp hcard
  have hmx : x ∈ v.primeFactors := by simp [hxy]
  have hmy : y ∈ v.primeFactors := by simp [hxy]
  refine ⟨x,y,(Nat.mem_primeFactors.mp hmx).1,(Nat.mem_primeFactors.mp hmy).1,hne,?_⟩
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hv,hxy]
  simp [hne]

/-- If the two prime bases are close, the repeated part is one square.
Eliminating the two simple primes bounds the smaller base power. -/
lemma close_small (hp : p.Prime) (hpl : 7≤p) (hgap : p+4≤q) (hq : q≤p^2)
    (hodd : Odd (p*q)) (hfo : Odd F) (ho : Odd n) (hF : F+1=p+q)
    (hn : n+12=p*q*A) (ht : n=n.totient+F*A) (ha : 7≤A)
    (hu : ((p:ℤ)-1)*((σ 1 n:ℤ)+n.totient-2*n)=((q:ℤ)+2*p-1)*A-(q+1))
    (hd : D ∣ F) (hd5 : 5≤D) (hR5 : 5≤R)
    (he : n=D*R*v) (hrd : R ∣ D) (hs : Squarefree v) (hc : (D*R).Coprime v)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ D → r ∣ R)
    (h3 : 3 ≤ n.primeFactors.card)
    (h2 : (n.primeFactors.filter fun t => Odd (n.factorization t)).card ≤ 2) :
    A < p^6 ∧ D.Prime ∧ ∃ x y k : ℕ, x.Prime ∧ y.Prime ∧ x≠y ∧ D.Coprime (x*y) ∧
      n=D^2*(x*y) ∧ D*k+1=p+q ∧ p*q≤D*(p+q-1) ∧ D≠p ∧
      (A:ℤ)*(((q:ℤ)+2*p-1-(p-1:ℤ)*k)*D^2*(D-1:ℤ)-
        (p-1:ℤ)*(D+2)*(D*(p+q-1:ℤ)-p*q)) =
        ((p-1:ℤ)*(2*D^2+2*D+2)+q+1)*D^2*(D-1:ℤ)+12*(p-1:ℤ)*(D+2) := by
  have hd' : ∀ r : ℕ, r.Prime → r ∣ D → r^2 ∣ n := by
    intro r hr h
    rw [he,pow_two]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul h (hpr _ hr h)) _
  have hD := small_prime hp hpl (by omega) hq hodd hfo ho hF hn ht ha hd hd5 hd'
  obtain ⟨hbound,hneq⟩ := (repeated_lower hp hpl hodd hfo ho hn ht ha hD (hd' _ hD (dvd_refl _)))
  rw [show F=p+q-1 by omega] at hbound
  have hDo := Nat.odd_iff.mp (show Odd D from hD.odd_of_ne_two (by omega))
  have hpo := Nat.odd_iff.mp hodd.of_mul_left
  have hDR := (Nat.dvd_prime hD).mp hrd
  have : R=D := by omega
  subst R
  rw [←pow_two] at he
  have hc' := hc.of_dvd_left (dvd_mul_right _ _)
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := two_primes hD hs hc' he h3 h2
  obtain ⟨k,rfl⟩ := hd
  have hk : 1≤k := by by_contra! h; rw [show k=0 by omega,mul_zero] at hF;omega
  rw [mul_assoc] at ht
  obtain ⟨ht',hu'⟩ := lower hD hx hy hxy hc' he ht
  rw [hu'] at hu
  rw [he] at hn
  have hF' := hF
  zify at hn hF
  push_cast at ht' hu
  have h := eliminate p q D k x y A hF hn ht' hu
  have hqo := Nat.odd_iff.mp hodd.of_mul_right
  have h' := size_from_identity p q D k A (by omega) (by omega) (by exact_mod_cast hq)
    (by omega) (by omega) (by omega) hF (by omega) (by omega) (by omega) (by omega) h
  exact ⟨by exact_mod_cast h',hD,x,y,k,hx,hy,hxy,hc',he,hF',hbound,hneq,h⟩

lemma defect_control (hp : p.Prime) (hq : q.Prime) (hp7 : 7≤p) (hgap : p+4≤q)
    (hF : F+1=p+q) (he : n+12=p^(a+1)*q)
    (hφ : (n+12).totient=n.totient+12) (hσ : σ 1 (n+12)=σ 1 n+12) :
    (n:ℤ)^2-(σ 1 n:ℤ)*n.totient ≤ (p:ℤ)^a*(p^2*p^a+q^2+p*q) := by
  obtain ⟨hn,ht,_⟩ := upper hp hq (by omega) hF he hφ hσ
  have hu := excess_upper (k:=12) (by omega) hn
    (show n+12=(n+12).totient+F*p^a by omega)
    (excess_arithmetic hp7 (by omega) hF)
  have hχ := chi (a:=a) (b:=0) hp hq (by omega) (by simpa using he) hφ hσ
  zify at hn
  push_cast at hu hχ
  simp only [pow_zero,mul_one] at hχ
  linarith only [hχ,hu,hn,show (0:ℤ)≤(p:ℤ)^a by positivity]

lemma weight_control {W : ℕ} (ht : n=n.totient+F*A) (ha : 0<A)
    (hw : (∑ x ∈ n.primeFactors,x^(n.factorization x-1)) ≤ W)
    (hχ : (n:ℤ)^2-(σ 1 n:ℤ)*n.totient ≤ (A:ℤ)*(p^2*A+q^2+p*q)) :
    F^2*A ≤ W*(p^2*A+q^2+p*q) := by
  obtain ⟨hw₁,hw₂⟩ := weighted_cauchy n
  zify at ht hw ⊢
  push_cast at hw₁
  have h₁ := hw₁.trans (mul_le_mul_of_nonneg_right hw hw₂)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hχ (by positivity))
  rw [show (n:ℤ)-n.totient=F*(A:ℤ) by omega] at h₂
  apply le_of_mul_le_mul_right _ (show 0<(A:ℤ) by omega)
  linarith only [h₂]

lemma distant (hp : 7≤p) (hq : p^2<q) (hF : F+1=p+q)
    (ha : p^6 ≤ A) (hw : F^2*A ≤ (F+2)*(p^2*A+q^2+p*q)) :
    p^2*A+q^2+p*q ≤ 2*q^2 := by
  have hp0 : 0<p := by omega
  have hq0 : 0<q := by omega
  have hf : 0<F := by omega
  have h₁ : 2*p^2≤q := by
    by_contra! h
    have hx : (F+2)*p^2+q ≤ F^2 := by
      nlinarith [Nat.mul_le_mul (show 6+p^2≤F by omega) (le_refl F)]
    have hy : A ≤ (F+2)*(p+q) := by
      apply le_of_mul_le_mul_right _ hq0
      linarith only [hw,Nat.mul_le_mul_right A hx]
    have hz : (F+2)*(p+q) ≤ 3*p^2*(3*p^2) := by
      exact Nat.mul_le_mul (by nlinarith) (by nlinarith)
    have h₃ := Nat.mul_lt_mul_of_pos_right
      (show 9<p^2 by have := Nat.pow_le_pow_left hp 2;omega)
      (show 0<p^4 by positivity)
    linarith only [ha,hy,hz,h₃]
  have h₂ : A≤4*q := by
    have hx : 2*((F+2)*p^2) ≤ F^2 := by
      nlinarith [Nat.mul_le_mul (show 6+2*p^2≤F by omega) (le_refl F)]
    have hy : (F+2)*(p+q) ≤ 2*F^2 := by
      rw [←hF]
      nlinarith
    apply le_of_mul_le_mul_left _ (show 0<F^2 by positivity)
    linarith only [hw,Nat.mul_le_mul_right A hx,Nat.mul_le_mul_right q hy]
  have h₃ : 4*p^2+p≤q := by
    have := Nat.mul_le_mul_right (p^2) (show 20≤p^4 by
      have := Nat.pow_le_pow_left hp 4;omega)
    nlinarith
  linarith only [Nat.mul_le_mul_left (p^2) h₂,Nat.mul_le_mul_right q h₃]

lemma strip_defect {v : ℕ} (hx : x.Prime) (hc : x.Coprime v) (he : m=x^(k+1)*v) :
    (x:ℤ)*((m:ℤ)-m.totient)-m=((x:ℤ)-1)*x^(k+1)*((v:ℤ)-v.totient) ∧
    ((x:ℤ)^(k+1))^2*((v:ℤ)^2-(σ 1 v:ℤ)*v.totient) ≤
      (m:ℤ)^2-(σ 1 m:ℤ)*m.totient := by
  rw [he,Nat.totient_mul (hc.pow_left (k+1)),
    isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left (k+1))]
  constructor
  · rw [Nat.totient_prime_pow_succ hx]
    push_cast [hx.pos,pow_succ]
    ring
  · have h1 := mul_nonneg (weighted_cauchy (x^(k+1))).2
      (show (0:ℤ)≤(σ 1 v:ℤ)*v.totient by positivity)
    push_cast at h1 ⊢
    linarith only [h1]

lemma factor_bound (hx : x.Prime) (hc : x.Coprime v) (he : n=x^(k+1)*v) :
    (n:ℤ)^2 ≤ (x:ℤ)^2*x^k*((n:ℤ)^2-(σ 1 n:ℤ)*n.totient) := by
  have h : (x:ℤ)^k*(v:ℤ)^2 ≤ (n:ℤ)^2-(σ 1 n:ℤ)*n.totient := by
    rw [he,Nat.totient_mul (hc.pow_left (k+1)),
      isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left (k+1))]
    have h₁ := prime_defect (a:=k) hx
    zify at h₁
    have h₂ := mul_nonneg
      (show (0:ℤ)≤(σ 1 (x^(k+1)):ℤ)*(x^(k+1)).totient by positivity)
      (weighted_cauchy v).2
    push_cast
    linarith only [h₂,congrArg (fun z : ℤ => z*(v:ℤ)^2) h₁]
  have h₁ := mul_le_mul_of_nonneg_left h (show (0:ℤ)≤(x:ℤ)^2*x^k by positivity)
  conv_lhs => rw [show (n:ℤ)^2=(x:ℤ)^2*x^k*(x^k*(v:ℤ)^2) by rw [he];push_cast;ring]
  exact h₁

lemma strip_control {W : ℕ} (hx : x.Prime) (hc : x.Coprime v)
    (he : n=x^(k+1)*v) (hxp : p<x)
    (ht : (n:ℤ) < p*((n:ℤ)-n.totient)) (hp : 7≤p)
    (hw : (∑ t ∈ v.primeFactors,t^(v.factorization t-1)) ≤ W) :
    (n:ℤ)^2 ≤ (p:ℤ)^4*W*((n:ℤ)^2-(σ 1 n:ℤ)*n.totient) := by
  obtain ⟨hr,hχ⟩ := strip_defect hx hc he
  have hp0 : (0:ℤ)<p := by omega
  have h₁ : (n:ℤ) ≤ (p:ℤ)^2*x^(k+1)*(v-v.totient:ℤ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<(x:ℤ)-p by omega)
    have h₂ : (x:ℤ)-1 ≤ ((x:ℤ)-p)*p := by
      nlinarith [mul_nonneg (show (0:ℤ)≤(x:ℤ)-p-1 by omega)
        (show (0:ℤ)≤(p:ℤ)-1 by omega)]
    have h₃ : (0:ℤ)≤(v:ℤ)-v.totient := by have := Nat.totient_le v;omega
    linarith only [mul_le_mul_of_nonneg_left h₂
      (show (0:ℤ) ≤ (p:ℤ)*x^(k+1)*(v-v.totient:ℤ) by positivity),
      congrArg (fun z : ℤ => (p:ℤ)*z) hr,
      mul_lt_mul_of_pos_left ht (show (0:ℤ)<x by omega)]
  obtain ⟨hw₁,hw₂⟩ := weighted_cauchy v
  have h₄ := hw₁.trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hw) hw₂)
  linarith only [pow_le_pow_left₀ (show (0:ℤ)≤n by positivity) h₁ 2,
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (p:ℤ)^4*(x^(k+1):ℤ)^2 by positivity),
    mul_le_mul_of_nonneg_left hχ (show 0 ≤ (p:ℤ)^4*W by positivity)]

lemma lower_requirement {J : ℕ} (hp : 7≤p) (hq : p<q) (ha : 7≤A)
    (hn : n+12=p*q*A)
    (hχ : (n:ℤ)^2-(σ 1 n:ℤ)*n.totient ≤ 2*(A:ℤ)*q^2)
    (hJ : (n:ℤ)^2 ≤ (J:ℤ)*((n:ℤ)^2-(σ 1 n:ℤ)*n.totient)) :
    p^2*A ≤ 8*J := by
  have hq0 : 0<q := by omega
  have h₀ : p*q*A ≤ 2*n := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hp (show 7≤q by omega)) ha
    omega
  zify at h₀ ⊢
  apply le_of_mul_le_mul_right _ (show (0:ℤ)<(A:ℤ)*q^2 by positivity)
  linarith only [pow_le_pow_left₀ (by positivity) h₀ 2,
    hJ,mul_le_mul_of_nonneg_left hχ (show (0:ℤ)≤J by positivity)]

lemma concentration {w C : ℕ} (hp : 7≤p) (ha : p^6≤A)
    (hw : p^2*A ≤ 8*w^3) (hW : A ≤ 2*(w+C+2))
    (hd : 2*w*C ≤ p^2*A) (hs : p^2*A ≤ 8*(p^4*(C+2))) : False := by
  have hp0 : 0<p := by omega
  have ha0 : 0<A := lt_of_lt_of_le (by positivity) ha
  have h₁ : 5*p^2 ≤ 3*w := by
    by_contra! h
    have h₂ := Nat.pow_lt_pow_left h (by decide : (3:ℕ)≠0)
    have h₃ := Nat.mul_le_mul_right (p^6) (Nat.pow_le_pow_left hp 2)
    linarith only [hw,h₂,h₃,Nat.mul_le_mul_left (p^2) ha,show 0≤p^6 by positivity]
  have h₂ : 10*C≤3*A := by
    apply le_of_mul_le_mul_left _ (show 0<p^2 by positivity)
    linarith only [Nat.mul_le_mul_right C h₁,hd]
  have h₃ : 64≤A := by have := Nat.pow_le_pow_left hp 6;omega
  have h₄ : A≤6*w := by omega
  have h₅ : C≤3*p^2 := by
    apply le_of_mul_le_mul_left _ ha0
    linarith only [Nat.mul_le_mul_right C h₄,hd]
  have h₆ : (p^2)*A ≤ 32*p^6 := by
    have h₇ : C+2 ≤ 4*p^2 := by nlinarith
    linarith only [hs,Nat.mul_le_mul_left (p^4) h₇]
  have h₈ : 32<p^2 := by have := Nat.pow_le_pow_left hp 2;omega
  linarith only [h₆,Nat.mul_le_mul_left (p^2) ha,
    Nat.mul_lt_mul_of_pos_right h₈ (show 0<p^6 by positivity)]

/-- The simple-prime bound is inherited by each coprime factor. -/
lemma carrier (hn : m≠0) (he : n=r*m) (hc : r.Coprime m) (hr : r≠0)
    (hk : (n.primeFactors.filter fun t => Odd (n.factorization t)).card ≤ 2) :
    ∃ D : ℕ, D ∣ m ∧ D ∣ m.totient ∧
      (∑ t ∈ m.primeFactors,t^(m.factorization t-1)) ≤ D+2 := by
  have h₁ : (m.primeFactors.filter fun t => Odd (m.factorization t)) ⊆
      (n.primeFactors.filter fun t => Odd (n.factorization t)) := by
    intro t ht
    obtain ⟨hv,ho⟩ := Finset.mem_filter.mp ht
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hv
    have hnd := hp.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left hd)
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · rw [he,Nat.primeFactors_mul hr hn]
      exact Finset.mem_union_right _ hv
    rw [he,Nat.factorization_mul hr hn,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd,zero_add]
    exact ho
  obtain ⟨D,R,v,hv,_,_,hs,hc',hφ,_,hw⟩ := decompose hn
  have hdr : D*R≠0 := by intro h;rw [h,zero_mul] at hv;contradiction
  have h₂ := simple_card (simple_shape hdr hs hc' hv ((Finset.card_le_card h₁).trans hk))
  refine ⟨D,?_,?_,?_⟩
  · rw [hv,mul_assoc]
    exact dvd_mul_right _ _
  · rw [hv,Nat.totient_mul hc',hφ,mul_assoc]
    exact dvd_mul_right _ _
  · split at hw <;> omega

lemma split_weight (hx : x.Prime) (hc : x.Coprime m) (hm : m≠0)
    (he : n=x^(k+1)*m) (hd : D ∣ m) (hd' : D ∣ m.totient)
    (hw : (∑ t ∈ m.primeFactors,t^(m.factorization t-1)) ≤ D+2) :
    x^k*D ∣ n ∧ x^k*D ∣ n.totient ∧
      (∑ t ∈ n.primeFactors,t^(n.factorization t-1)) ≤ x^k+D+2 := by
  rw [he,Nat.totient_mul (hc.pow_left _),Nat.totient_prime_pow_succ hx,
    weight_mul (pow_ne_zero _ hx.ne_zero) hm (hc.pow_left _),
    Nat.primeFactors_prime_pow (by omega) hx,Finset.sum_singleton,
    hx.factorization_pow,Finsupp.single_eq_same,Nat.add_sub_cancel]
  exact ⟨Nat.mul_dvd_mul (pow_dvd_pow x (by omega)) hd,
    Nat.mul_dvd_mul (dvd_mul_right _ _) hd',by omega⟩

lemma cap_even (hp : 7≤p) (hpo : Odd p) (hfo : Odd F)
    (ha : 7≤A) (hd : D ∣ F) (hd' : D ∣ p*(p-1)*A+12) :
    2*D ≤ p^2*A := by
  have hDo : Odd D := by
    obtain ⟨t,ht⟩ := hd
    rw [ht] at hfo
    exact hfo.of_mul_left
  have h₀ : 2 ∣ p*(p-1)*A+12 := by
    have h₂ : 2 ∣ p-1 := by have := Nat.odd_iff.mp hpo;omega
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₂ _) _) (by decide)
  have h₁ := Nat.le_of_dvd (show 0<p*(p-1)*A+12 by omega)
    (hDo.coprime_two_left.mul_dvd_of_dvd_of_dvd h₀ hd')
  have h₂ := Nat.mul_le_mul hp ha
  zify [show 1≤p by omega] at h₁ h₂ ⊢
  linarith

lemma huge_gap (hp : p.Prime) (hp7 : 7≤p) (hgap : p+4≤q) (hq : p^2<q)
    (hodd : Odd (p*q)) (hfo : Odd F) (ho : Odd n) (hF : F+1=p+q)
    (hn : n+12=p*q*p^a) (ht : n=n.totient+F*p^a) (ha : p^6≤p^a)
    (hχ : (n:ℤ)^2-(σ 1 n:ℤ)*n.totient ≤ (p:ℤ)^a*(p^2*p^a+q^2+p*q))
    (hw₀ : (∑ t ∈ n.primeFactors,t^(n.factorization t-1)) ≤ F+2)
    (hd : x^2 ∣ n) (hx : x.Prime)
    (hk : (n.primeFactors.filter fun t => Odd (n.factorization t)).card ≤ 2) : False := by
  have ha7 : 7≤p^a := by have := Nat.pow_le_pow_left hp7 6;omega
  have ha0 : 0<p^a := by omega
  obtain ⟨h₀,hne⟩ := repeated_lower hp hp7 hodd hfo ho hn ht ha7 hx hd
  have hxp : p<x := by
    by_contra! h
    have h₁ : x+1≤p := by omega
    nlinarith [Nat.mul_le_mul_right F h₁]
  obtain ⟨u,hu⟩ := hd
  have hu0 : u≠0 := by
    rintro rfl
    have := Nat.odd_iff.mp ho
    simp [hu] at this
  obtain ⟨s,m,hnd,hv⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu0 x hx.ne_one
  have hc := hx.coprime_iff_not_dvd.mpr hnd
  have hm : m≠0 := by rintro rfl; simp [hv] at hu0
  have he : n=x^(s+1+1)*m := by rw [hu,hv];ring
  obtain ⟨C,hC,hφ,hW⟩ := carrier hm he (hc.pow_left _) (pow_ne_zero _ hx.ne_zero) hk
  obtain ⟨h₁,h₂,hw⟩ := split_weight hx hc hm he hC hφ hW
  obtain ⟨hf,hc'⟩ := common hp hp7 hF hn ht h₁ h₂
  have hcap := cap_even hp7 hodd.of_mul_left hfo ha7 hf hc'
  have hχ' : (n:ℤ)^2-(σ 1 n:ℤ)*n.totient ≤ (↑(p^a:ℕ):ℤ)*(p^2*↑(p^a:ℕ)+q^2+p*q) := by
    push_cast
    exact hχ
  have hweight := weight_control ht ha0 hw hχ'
  have hq' := distant hp7 hq hF ha (weight_control ht ha0 hw₀ hχ')
  have h₃ : p^a≤2*(x^(s+1)+C+2) := by
    apply le_of_mul_le_mul_right _ (show 0<q^2 from pow_pos (by omega) _)
    have h := Nat.mul_le_mul_left (x^(s+1)+C+2) hq'
    linarith only [hweight,h,Nat.mul_le_mul_right (p^a)
      (Nat.pow_le_pow_left (show q≤F by omega) 2)]
  have h₄ : (n:ℤ)^2-(σ 1 n:ℤ)*n.totient ≤ 2*(↑(p^a:ℕ):ℤ)*q^2 := by
    have h := Nat.mul_le_mul_left (p^a) hq'
    zify at h
    push_cast
    linarith only [hχ,h]
  have h₅ : p^2*p^a ≤ 8*(x^2*x^(s+1)) := by
    apply lower_requirement hp7 (by omega) ha7 hn h₄
    push_cast
    exact factor_bound hx hc he
  have h₆ : x≤x^(s+1) := by simpa using Nat.pow_le_pow_right hx.pos (show 1 ≤ s+1 by omega)
  have h₇ : p^2*p^a≤8*(x^(s+1))^3 := by
    linarith only [h₅,Nat.mul_le_mul_right (x^(s+1)) (Nat.pow_le_pow_left h₆ 2)]
  have h₈ : p^2*p^a ≤ 8*(p^4*(C+2)) := by
    apply lower_requirement hp7 (by omega) ha7 hn h₄
    push_cast
    have ht' : (n:ℤ) < p*((n:ℤ)-n.totient) := by
      zify at hn ht hF
      linarith only [hn,congrArg (fun z : ℤ => (p:ℤ)*z) ht,
        mul_le_mul_of_nonneg_right (show (q:ℤ)≤F by omega)
          (show 0≤(p:ℤ)*p^a by positivity)]
    have hh := strip_control hx hc he hxp ht' hp7 hW
    push_cast at hh
    exact hh
  exact concentration hp7 ha h₇ h₃ (by linarith only [hcap]) h₈

/-- Eliminating q from pT−n leaves a positive integer K.
Comparing φ(R)/R with (p−1)/p bounds the remaining simple factor(s)
independently of q. -/
lemma independent {K : ℕ}
    (hD : 0<D) (hR : ¬p ∣ R)
    (he : D*R*v+K+p*(D*R.totient*v.totient)=p*(D*R*v)) :
    v ≤ K ∨ v ≤ p*R*(v-v.totient) := by
  have hne : p*R ≠ R+p*R.totient := by
    intro h
    apply hR
    have h₁ : p ∣ R+p*R.totient := h ▸ dvd_mul_right p R
    exact (Nat.dvd_add_iff_left (dvd_mul_right p R.totient)).mpr h₁
  rcases lt_or_gt_of_ne hne with h|h
  · right
    apply le_of_mul_le_mul_left _ hD
    have h₁ := Nat.mul_le_mul_right (D*v) (show p*R+1≤R+p*R.totient from h)
    have h₂ := Nat.mul_le_mul_right (v-v.totient)
      (Nat.mul_le_mul_left (D*p) (Nat.totient_le R))
    zify [Nat.totient_le v] at h₁ h₂ he ⊢
    linarith only [h₁,h₂,he,show (0:ℤ)≤K by positivity]
  · left
    have h₁ := Nat.mul_le_mul_right (D*v) (show R+p*R.totient+1≤p*R from h)
    have h₂ := Nat.mul_le_mul_left (D*p*R.totient) (Nat.totient_le v)
    linarith only [h₁,h₂,he,Nat.le_mul_of_pos_left v hD]

lemma simple_volume {K : ℕ} (hp : p.Prime) (ha : 7≤A) (hD : 0<D) (hR : R≤D)
    (he : D*R*v+K+p*(D*R.totient*v.totient)=p*(D*R*v))
    (hnd : ¬p ∣ D*R*v) (hcomp : (D*R).Coprime v)
    (hshape : v=1 ∨ v.Prime ∨ ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x<y ∧ v=x*y)
    (hk : K ≤ p^2*A) (hd : 2*D≤p^2*A) : v≤(p^3*A)^3 := by
  let M := p^3*A
  have hm : 1≤M := by dsimp [M];exact Nat.mul_pos (pow_pos hp.pos _) (by omega)
  have hkm : K≤M := hk.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by decide)))
  have hpm : 2*(p*R)≤M := by
    dsimp [M]
    linarith only [Nat.mul_le_mul_left p (show 2*R≤p^2*A by omega)]
  have hR' : ¬p ∣ R := fun h => hnd
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hv := independent hD hR' he
  have hm' : M≤M^3 := by simpa using Nat.pow_le_pow_right hm (show 1≤3 by decide)
  rcases hshape with rfl|h|⟨x,y,hx,hy,hxy,rfl⟩
  · exact hm.trans hm'
  · apply le_trans _ hm'
    rw [Nat.totient_prime h,show v-(v-1)=1 by have := h.pos;omega,mul_one] at hv
    omega
  have hcx := (Nat.coprime_primes hx hy).mpr hxy.ne
  have hx' : x≤M := by
    rcases hv with h|h
    · exact (Nat.le_mul_of_pos_right x hy.pos).trans (h.trans hkm)
    have h₁ : x*y-(x*y).totient ≤ 2*y := by
      have h₀ := Nat.totient_le (x*y)
      rw [Nat.totient_mul hcx,Nat.totient_prime hx,Nat.totient_prime hy] at h₀ ⊢
      zify [hx.pos,hy.pos,h₀]
      linarith
    apply le_of_mul_le_mul_right _ hy.pos
    linarith only [h,Nat.mul_le_mul_left (p*R) h₁,Nat.mul_le_mul_right y hpm]
  have hRx := (hcomp.of_dvd_left (dvd_mul_left _ _)).of_dvd_right (dvd_mul_right _ _)
  have hRx' : ¬p ∣ R*x := by
    intro h
    apply hnd
    rw [show D*R*(x*y)=(R*x)*(D*y) by ring]
    exact dvd_mul_of_dvd_left h _
  have hey : D*(R*x)*y+K+p*(D*(R*x).totient*y.totient)=p*(D*(R*x)*y) := by
    rw [Nat.totient_mul hRx]
    rw [Nat.totient_mul hcx] at he
    convert he using 1 <;> ring
  have hy' : y≤M*x := by
    have h := independent hD hRx' hey
    rw [Nat.totient_prime hy,show y-(y-1)=1 by have := hy.pos;omega,mul_one] at h
    rcases h with h|h
    · exact h.trans (hkm.trans (Nat.le_mul_of_pos_right _ hx.pos))
    · linarith only [h,Nat.mul_le_mul_right x (show p*R≤M by omega)]
  have h := Nat.mul_le_mul hx' (hy'.trans (Nat.mul_le_mul_left M hx'))
  change x*y≤M^3
  linarith only [h]

lemma limit (hp : p.Prime) (hpl : 7≤p)
    (ha : 7≤A) (hD : 5≤D) (hR : R≤D) (hR5 : 5≤R) (hv : 0<v)
    (hF : F+1=p+q) (hn : n+12=p*q*A) (ht : n=n.totient+F*A)
    (he : n=D*R*v) (hφ : n.totient=D*R.totient*v.totient)
    (hcomp : (D*R).Coprime v)
    (hshape : v=1 ∨ v.Prime ∨ ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x<y ∧ v=x*y)
    (hd : 2*D≤p^2*A) :
    v≤(p^3*A)^3 ∧ q<p^12*A^4 := by
  have hnd := avoid hp hpl (n:=n) (by rw [hn,mul_assoc];exact dvd_mul_right _ _)
  let K := p*(p-1)*A+12
  have hk : K ≤ p^2*A := by
    dsimp [K]
    have h := Nat.mul_le_mul hpl ha
    zify [hp.pos] at h ⊢
    linarith only [h]
  have he' : D*R*v+K+p*(D*R.totient*v.totient)=p*(D*R*v) := by
    dsimp [K]
    rw [←he,←hφ]
    zify [hp.pos] at ht hn hF ⊢
    linarith only [hn,congrArg (fun z : ℤ => (p:ℤ)*z) ht,
      congrArg (fun z : ℤ => (p:ℤ)*A*z) hF]
  have hv' := simple_volume hp ha (by omega) hR he' (he ▸ hnd) hcomp hshape hk hd
  refine ⟨hv',?_⟩
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul hD hR5) (show 1≤v from hv)
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul hd (show 2*R≤p^2*A by omega)) hv'
  apply lt_of_mul_lt_mul_left _ (show 0≤p*A from Nat.zero_le _)
  linarith only [h₀,h₁,he,hn]

lemma size_of_repeated (ho : Odd n) (h : 9 ∣ n → False)
    (hpr : ∀ t : ℕ, t.Prime → t ∣ D → t ∣ R)
    (he : n=D*R*v) (hv : Squarefree v) (hs : ¬ Squarefree n) (hd : R ∣ D) :
    5 ≤ R ∧ 5 ≤ D := by
  have h₁ : D ≠ 1 := by
    intro hD
    rw [hD] at hd
    have hR := Nat.eq_one_of_dvd_one hd
    rw [hD,hR,one_mul,one_mul] at he
    have : n=v := he
    exact hs (this.symm ▸ hv)
  have h₂ := hpr _ (Nat.minFac_prime h₁) (Nat.minFac_dvd D)
  have h₃ := Nat.minFac_dvd D
  have h₄ := (Nat.mul_dvd_mul h₃ h₂).trans
    (show D*R ∣ n by rw [he];exact dvd_mul_right _ _)
  have h₅ : 5 ≤ D.minFac := by
    by_contra! hlt
    have hp := Nat.minFac_prime h₁
    have ho' := Nat.odd_iff.mp ho
    interval_cases D.minFac <;> first | exact h h₄ | omega | norm_num at hp
  have hpos : 0 < n := by have := Nat.odd_iff.mp ho;omega
  have hD : 0 < D := by by_contra! hh; simp [show D=0 by omega] at he;omega
  have hR : 0 < R := by by_contra! hh; simp [show R=0 by omega] at he;omega
  exact ⟨h₅.trans (Nat.le_of_dvd hR h₂),h₅.trans (Nat.le_of_dvd hD h₃)⟩

lemma no_nine (hp : p.Prime) (hq : q.Prime) (hp7 : 7≤p) (hgap : p+4≤q)
    (he : n+12=p^(a+2)*q) : ¬ 9 ∣ n := by
  intro h
  have h₃ : 3 ∣ n+12 := by omega
  rw [he] at h₃
  rcases Nat.prime_three.dvd_mul.mp h₃ with h|h
  · have := (Nat.dvd_prime hp).mp (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  · have := (Nat.dvd_prime hq).mp h
    omega

lemma power_six (hp : p.Prime) (h : p^(a+1)<p^6) : a+2≤6 := by
  by_contra! hh
  exact (not_le_of_gt h) (Nat.pow_le_pow_right hp.pos (by omega))

lemma finish (u₁ : H1) (u₂ : H2)
    (ho : Odd n) (hA : OeisA56777.A n) (hcard : 3 ≤ n.primeFactors.card) (hns : ¬Squarefree n)
    (h₈ : 8 ∣ n.totient) (h₄ : (n+12).totient%8=4)
    (hk₁ : 1 ≤ (n.primeFactors.filter fun t => Odd (n.factorization t)).card)
    (hk₂ : (n.primeFactors.filter fun t => Odd (n.factorization t)).card ≤ 2)
    (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (hp₄ : p%4=3) (hq₄ : q%4=3) (he : n+12=p^(a+2)*q) : False := by
  let F := p+q-1
  have hF : F+1=p+q := by dsimp [F];omega
  have hfo : Odd F := Nat.odd_iff.mpr (by omega)
  have hP : Odd (p*q) := (Nat.odd_iff.mpr (show p%2=1 by omega)).mul
    (Nat.odd_iff.mpr (by omega))
  have hgap : p+4≤q := by omega
  obtain ⟨_,hn,hφ,hσ⟩ := (show OeisA56777.A n from hA)
  have hp7 := first hp hq hpq hp₄ hq₄ hns he hφ hσ
  have ha7 : 7≤p^(a+1) := hp7.trans (by
    simpa using Nat.pow_le_pow_right hp.pos (show 1≤a+1 by omega))
  obtain ⟨hn',ht,hu⟩ := upper hp hq hpq hF he hφ hσ
  obtain ⟨D,R,v,hv,hRD,hsR,hsv,hcop,hφ',hpr,hw⟩ := decompose (by omega : n≠0)
  have htv : n.totient=D*R.totient*v.totient := by rw [hv,Nat.totient_mul hcop,hφ']
  have hd : D ∣ n := by rw [hv,mul_assoc];exact dvd_mul_right _ _
  have hd' : D ∣ n.totient := by rw [htv,mul_assoc];exact dvd_mul_right _ _
  obtain ⟨hDF,hK⟩ := common hp hp7 hF hn' ht hd hd'
  have hD := Nat.le_of_dvd (show 0<F by omega) hDF
  obtain ⟨hR5,hD5⟩ := size_of_repeated ho (no_nine hp hq hp7 hgap he)
    hpr hv hsv hns hRD
  have hR := Nat.le_of_dvd (show 0<D by omega) hRD
  rcases le_or_gt q (p^2) with hq'|hq'
  · obtain ⟨ha,hDP,x,y,k,hx,hy,hxy,hc,hv',hf,hr,hrp,heq⟩ :=
      close_small hp hp7 hgap hq' hP hfo ho hF hn' ht ha7
        (by push_cast;exact hu) hDF hD5 hR5 hv hRD hsv hcop hpr hcard hk₂
    exact u₁ n p q (a+2) D x y k ho hA hp hq hp7 hgap hq' hp₄ hq₄ (by omega)
      (power_six hp ha) he hDP hD5 hx hy hxy hc hv' hf hr hrp hK heq
  · have hshape := simple_shape (by positivity : D*R≠0) hsv hcop hv hk₂
    have hw₂ : (∑ t ∈ n.primeFactors,t^(n.factorization t-1)) ≤ D+2 := by
      rw [if_neg (by omega : D≠1)] at hw
      exact hw.trans (Nat.add_le_add_left (simple_card hshape) _)
    have hχ := defect_control hp hq hp7 hgap hF he hφ hσ
    have ha : p^(a+1)<p^6 := by
      by_contra! h
      let x := D.minFac
      have hx : x.Prime := Nat.minFac_prime (by omega)
      have hdx : x ∣ D := Nat.minFac_dvd D
      have hd' : x^2 ∣ n := by
        rw [hv,pow_two]
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul hdx (hpr x hx hdx)) _
      exact huge_gap hp hp7 hgap hq' hP hfo ho hF hn' ht h hχ
        (hw₂.trans (by omega)) hd' hx hk₂
    have hcap := cap_even hp7 hP.of_mul_left hfo ha7 hDF hK
    obtain ⟨hv',hqmax⟩ := limit hp hp7 ha7 hD5 hR hR5 (Nat.pos_of_ne_zero hsv.ne_zero)
      hF hn' ht hv htv hcop hshape hcap
    have hm := weight_control (p:=p) (q:=q) ht (pow_pos hp.pos _) hw₂
      (by push_cast;exact hχ)
    exact u₂ n p q (a+2) F D R v ho hA hcard h₈ h₄ hk₁ hk₂ hp hq hp7 hgap hq'
      hp₄ hq₄ (by omega) (power_six hp ha) hqmax he hF hv hsR hRD hDF hR5 hpr hcop htv
      hK hcap hm hshape hv'

end LargeSimple

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R1.H2 := by
  intro u₁ u₂ n p q a ho hA hc hns h₈ h₄ hk₁ hk₂ hp hq hpq hp₄ hq₄ ha he
  obtain ⟨a,rfl⟩ : ∃ t, a=t+2 := ⟨a-2,by omega⟩
  exact LargeSimple.finish u₁ u₂ ho hA hc hns h₈ h₄ hk₁ hk₂ hp hq hpq hp₄ hq₄ he

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R1_H2_R1
