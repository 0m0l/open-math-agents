import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
# Cyclotomic multiplier at an odd prime

Reduction modulo each prime ideal and Kronecker's theorem give a root of
unity. We square it before iterating the automorphism, so N may be even.
-/

namespace PrimeMultiplier
open Polynomial NumberField IsCyclotomicExtension
open scoped NumberField
variable {R : Type} [CommRing R] [IsDomain R]
variable {N : ℕ} [NeZero N] {z : R}

omit [IsDomain R] in
private lemma transport {K : Type} [Field K] [CharZero K] (ι : R →+* K)
    (inj : Function.Injective ι) (hz : IsPrimitiveRoot z N)
    (gen : Algebra.adjoin ℤ {z}=⊤) {w : R} (hw : IsPrimitiveRoot w N) :
    ∃ σ : R →+* R, σ z=w := by
  let f := (aeval z : ℤ[X] →ₐ[ℤ] R).toRingHom
  let g := (aeval w : ℤ[X] →ₐ[ℤ] R).toRingHom
  have sur : Function.Surjective f := by
    rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.range_eq_top] at gen
    exact gen
  have le : RingHom.ker f ≤ RingHom.ker g := by
    intro P h
    change aeval z P = 0 at h
    change aeval w P = 0
    have pos := NeZero.pos N
    have e (x : R) : ι (aeval x P)=aeval (ι x) P := by
      clear h
      induction P using Polynomial.induction_on' with
      | add A B hA hB => rw [map_add,map_add,map_add,hA,hB]
      | monomial n r => simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,
          eq_intCast,map_intCast]
    apply inj
    rw [e,map_zero]
    have h' : aeval (ι z) P=0 := by rw [← e,h,map_zero]
    have rz := hz.map_of_injective inj
    have rw' := hw.map_of_injective inj
    apply aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd (rz.isIntegral pos) h')
    rw [← cyclotomic_eq_minpoly rz pos,cyclotomic_eq_minpoly rw' pos]
    exact minpoly.aeval _ _
  let G : {g : ℤ[X] →+* R // RingHom.ker f ≤ RingHom.ker g} := ⟨g,le⟩
  refine ⟨RingHom.liftOfSurjective f sur G,?_⟩
  have h := DFunLike.congr_fun (RingHom.liftOfSurjective_comp f sur G) X
  change RingHom.liftOfSurjective f sur G (aeval z (X : ℤ[X]))=aeval w X at h
  rwa [aeval_X,aeval_X] at h

omit [IsDomain R] in
private lemma preserves (σ : R →+* R) (gen : Algebra.adjoin ℤ {z}=⊤)
    (P : Ideal R) [P.IsPrime] {p : ℕ} (hp : p.Prime) (m : (p:R) ∈ P)
    (e : ℕ) (hz : Ideal.Quotient.mk P (σ z) = (Ideal.Quotient.mk P z)^(p^e)) :
    Ideal.map σ P ≤ P := by
  let f := Ideal.Quotient.mk P
  have c : (p : R ⧸ P) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr m
  have : CharP (R ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr c
  have : Fact p.Prime := ⟨hp⟩
  let g := iterateFrobenius (R ⧸ P) p e
  have h (x : R) : f (σ x) = g (f x) := by
    have mx : x ∈ Algebra.adjoin ℤ {z} := by rw [gen]; trivial
    induction mx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x=z := Set.mem_singleton_iff.mp hx
      exact hz
    | algebraMap r => simp
    | add a b _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | mul a b _ _ ha hb => rw [map_mul,map_mul,map_mul,map_mul,ha,hb]
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change σ x ∈ P
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [h,show f x=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]

omit [IsDomain R] in
private lemma divide [IsDedekindDomain R] (σ : R →+* R) (A : R)
    (h : ∀ P : Ideal R, P.IsPrime → A ∈ P → Ideal.map σ P ≤ P) :
    A ∣ σ A := by
  have go (I : Ideal R) : A ∈ I → Ideal.map σ I ≤ I := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ I hi => rw [Ideal.isUnit_iff.mp hi]; simp
    | h₃ I P _ hp ih =>
      intro e
      rw [Ideal.map_mul]
      have hP : P*I ≤ P := Ideal.mul_le_left
      have hI : P*I ≤ I := Ideal.mul_le_right
      exact Ideal.mul_mono (h P (Ideal.isPrime_of_prime hp) (hP e)) (ih (hI e))
  have hA := go (Ideal.span {A}) (Ideal.subset_span (Set.mem_singleton A))
  rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton] at hA
  exact hA

omit [IsDomain R] in
private lemma in_prime {P : Ideal R} [P.IsPrime] {p : ℕ} (hp : p.Prime)
    (m : (p:R) ∈ P) (k n : ℕ) (hz : z^(k*p^n)=1) :
    (Ideal.Quotient.mk P z)^k=1 := by
  let f := Ideal.Quotient.mk P
  have c : (p : R ⧸ P) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr m
  have : CharP (R ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr c
  have : Fact p.Prime := ⟨hp⟩
  apply sub_eq_zero.mp
  by_contra neq
  apply pow_ne_zero (p^n) neq
  rw [sub_pow_char_pow,← pow_mul,← map_pow,hz,map_one,one_pow,sub_self]

omit [IsDomain R] in
private lemma modpow {x : R} {n a b : ℕ} (h : x^n=1) (eq : a%n=b%n) :
    x^a=x^b := by
  have f (m : ℕ) : x^(m%n)=x^m := by
    calc
      _ = x^(m%n) * (x^n)^(m/n) := by rw [h,one_pow,mul_one]
      _ = x^m := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [← f a,← f b,eq]

omit [IsDomain R] in
private lemma below (P : Ideal R) (pp : P.IsPrime) (n : ℕ) (nz : n≠0) (m : (n:R)∈P) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p:R)∈P := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ne : n≠1 := by
      intro e
      rw [e,Nat.cast_one] at m
      exact pp.ne_top (P.eq_top_iff_one.mpr m)
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd ne
    rw [hk,Nat.cast_mul] at m
    rcases pp.mem_or_mem m with a|a
    · exact ⟨p,hp,⟨k,hk⟩,a⟩
    · have nk : k≠0 := by intro e; rw [e,mul_zero] at hk; contradiction
      have lt : k<n := by rw [hk]; exact lt_mul_of_one_lt_left (by omega) hp.one_lt
      obtain ⟨q,hq,d,b⟩ := ih k lt nk a
      exact ⟨q,hq,dvd_trans d ⟨p,hk.trans (mul_comm _ _)⟩,b⟩

omit [IsDomain R] in
private lemma ratio [IsDedekindDomain R] {r : ℕ}
    (hr : r.Prime) (d : r∣N)
    (ex : ∀ p : ℕ, p.Prime → p∣N → p≠r →
      ∃ k a j : ℕ, N=k*p^a ∧ (1+N/r)%k=p^j%k)
    (hz : IsPrimitiveRoot z N) (gen : Algebra.adjoin ℤ {z}=⊤)
    (σ : R →+* R) (act : σ z=z^(1+N/r))
    (A : R) (av : A ∣ (N:R)^2) : A ∣ σ A := by
  apply divide
  intro P pp m
  have n : (N:R) ∈ P := pp.mem_of_pow_mem 2 (by obtain ⟨k,e⟩ := av; rw [e]; exact P.mul_mem_right k m)
  obtain ⟨p,hp,dv,x⟩ := below P pp N (NeZero.ne N) n
  by_cases e : p=r
  · subst p
    have v := in_prime (z:=z) hr x (N/r) 1 (by rw [pow_one,Nat.div_mul_cancel d,hz.pow_eq_one])
    apply preserves σ gen P hr x 0
    rw [act,map_pow,pow_add,v,mul_one,pow_zero]
  · obtain ⟨k,a,j,eq,hj⟩ := ex p hp dv e
    have v := in_prime (z:=z) hp x k a (by rw [← eq,hz.pow_eq_one])
    apply preserves σ gen P hp x j
    rw [act,map_pow]
    exact modpow v hj

private noncomputable def mask (S : Finset (ZMod N)) (w : R) :=
  ∑ x ∈ S, w^x.val

omit [NeZero N] in
private lemma turn {r : ℕ} (hr : Odd r) (σ : R →+* R)
    (w : R) (hw : w^r=1) (sw : σ w=w) (sz : σ z=z*w)
    (S : Finset (ZMod N)) (nz : mask S z ≠ 0)
    (t : R) (i d : ℕ) (e : σ (mask S z ^ d)=mask S z ^ d*t) (st : σ t=t*w^i) : t^r=1 := by
  have iter (k : ℕ) :
      mask S (z*w^k)^d=mask S z ^ d * t^k * (w^i)^(k.choose 2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a : σ (mask S (z*w^k)^d)=mask S (z*w^(k+1))^d := by
        unfold mask
        rw [map_pow,map_sum]
        simp only [map_pow,map_mul,sz,sw,pow_succ' w k,mul_assoc]
      rw [← a,ih,map_mul,map_mul,e,map_pow,st,map_pow,map_pow,sw,mul_pow,
        Nat.choose_succ_succ,Nat.choose_one_right,pow_add,pow_succ t]
      ring
  have dv : r ∣ r.choose 2 := by
    obtain ⟨k,hk⟩ := hr
    use k
    rw [Nat.choose_two_right,show r-1=2*k by omega,mul_comm 2,← mul_assoc,
      Nat.mul_div_cancel _ (by decide : 0<2)]
  have out := iter r
  obtain ⟨j,hj⟩ := dv
  rw [hw,mul_one,hj,pow_mul,← pow_mul w i r,mul_comm i r,pow_mul w r,hw,one_pow,one_pow,mul_one] at out
  exact mul_left_cancel₀ (pow_ne_zero d nz) (out.symm.trans (mul_one _).symm)


private lemma orbit {r : ℕ} (hr : Odd r)
    (hz : IsPrimitiveRoot z N) (σ : R →+* R)
    (w : R) (hw : w^r=1) (sw : σ w=w) (sz : σ z=z*w)
    (rw' : IsPrimitiveRoot w r)
    (S : Finset (ZMod N)) (nz : mask S z ≠ 0)
    (t : R) (e : σ (mask S z)=mask S z*t) (rt : t^(2*N)=1) : t^r=1 := by
  obtain ⟨i,_,hi⟩ := hz.eq_pow_of_pow_eq_one (show (t^2)^N=1 by rw [← pow_mul,rt])
  have st : σ (t^2)=t^2*w^i := by rw [← hi,map_pow,sz,mul_pow]
  have sq := turn hr σ w hw sw sz S nz (t^2) i 2 (by rw [map_pow,e,mul_pow]) st
  have E : (t^r)^2=1 := by rw [← pow_mul,mul_comm,pow_mul,sq]
  have se : σ (t^r)=t^r := by
    rcases sq_eq_one_iff.mp E with h|h
    · rw [h,map_one]
    · rw [h,map_neg,map_one]
  have : NeZero r := ⟨by obtain ⟨k,hk⟩ := hr; omega⟩
  obtain ⟨j,_,hj⟩ := rw'.eq_pow_of_pow_eq_one sq
  have fixed : σ (t^2)=t^2 := by rw [← hj,map_pow,sw]
  have ft : σ t=t := by
    obtain ⟨k,hk⟩ := hr
    have u : t^r*(t^2)^(k+1)=t := by
      rw [← pow_mul,show 2*(k+1)=r+1 by omega,pow_succ,← mul_assoc,← pow_two,E,one_mul]
    calc
      _ = σ (t^r*(t^2)^(k+1)) := by rw [u]
      _ = _ := by rw [map_mul,se,map_pow,fixed,u]
  exact turn (z:=z) hr σ w hw sw sz S nz t 0 1 (by simpa using e) (by simpa using ft)

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma root : IsPrimitiveRoot (chi N 1 1) N := by
  rw [chi_eq_exp_of_intCast _ _ (1:ℤ) (by simp)]
  simpa using Complex.isPrimitiveRoot_exp N (NeZero.ne N)

private lemma power (y : ZMod N) (n : ℕ) :
    chi N y 1 ^ n = chi N ((n:ZMod N)*y) 1 := by
  rw [← chi_nsmul_left,nsmul_eq_mul]

private lemma sum_eq (S : Finset (ZMod N)) (y : ZMod N) :
    mask S (chi N y 1)=∑ s ∈ S, chi N y s := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← chi_nsmul_right,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

private lemma energy {S T : Finset (ZMod N)} (hd : IsFormallyDual S T)
    (ut : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y)
    (one : nu T 1=1) {v : ℂ} (hv : IsPrimitiveRoot v N) :
    (T.card : ℝ) * ‖mask S v‖^2 = (S.card:ℝ)^2 := by
  have r := root (N:=N)
  obtain ⟨i,_,hi⟩ := r.eq_pow_of_pow_eq_one hv.pow_eq_one
  have cop := (r.pow_iff_coprime (NeZero.pos N) i).mp (hi.symm ▸ hv)
  rw [power,mul_one] at hi
  have h := ut (ZMod.unitOfCoprime i cop) 1
  rw [ZMod.coe_unitOfCoprime,mul_one,one] at h
  rw [← hi,sum_eq,hd.2.2,h,Nat.cast_one,mul_one]

omit [IsDomain R] [NeZero N] in
private lemma mapped {R' : Type} [CommRing R'] (φ : R →+* R')
    (S : Finset (ZMod N)) (v : R) : φ (mask S v)=mask S (φ v) := by
  simp only [mask,map_sum,map_pow]

private lemma back {v : ℂ} (hv : IsPrimitiveRoot v N) (S : Finset (ZMod N)) :
    mask S (v^(N-1))=star (mask S v) := by
  have e : v^(N-1) = star v := by
    have h : v^(N-1)*v=1 := by rw [← pow_succ,Nat.sub_add_cancel (NeZero.pos N),hv.pow_eq_one]
    apply mul_right_cancel₀ (hv.isUnit (NeZero.ne N)).ne_zero
    rw [h,mul_comm (star v),Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      hv.norm'_eq_one (NeZero.ne N),one_pow,Complex.ofReal_one]
  simp only [mask,star_sum,star_pow,e]

omit [IsDomain R] in
private lemma divides {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (sz : S.card*T.card=N)
    (ut : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y)
    (one : nu T 1=1) (hz : IsPrimitiveRoot z N)
    (ι : R →+* ℂ) (inj : Function.Injective ι) :
    mask S z ∣ (N:R)^2 := by
  have h : (mask S z)*(mask S (z^(N-1))*T.card)=(S.card:R)^2 := by
    apply inj
    rw [map_mul,map_mul,mapped,mapped,map_pow,back (hz.map_of_injective inj),map_natCast,
      map_pow,map_natCast,← mul_assoc,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      mul_comm]
    exact_mod_cast energy hd ut one (hz.map_of_injective inj)
  conv => rhs; rw [← sz,Nat.cast_mul,mul_pow,← h]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private lemma torsion {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {N} ℚ K] {v t : 𝓞 K} {m : ℕ}
    (hv : IsPrimitiveRoot v N) (hm : m.Coprime N)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T)
    (ut : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y)
    (one : nu T 1=1) (e : mask S (v^m)=mask S v*t) : t^(2*N)=1 := by
  let f := algebraMap (𝓞 K) K
  have E (φ : K →+* ℂ) : ‖φ (f t)‖=1 := by
    let ψ := φ.comp f
    have inj : Function.Injective ψ := φ.injective.comp RingOfIntegers.coe_injective
    have h := energy hd ut one (hv.map_of_injective inj)
    have h' := energy hd ut one ((hv.pow_of_coprime _ hm).map_of_injective inj)
    rw [← mapped,e,map_mul,norm_mul,mul_pow,mul_comm (‖ψ (mask S v)‖ ^ 2),
      mul_left_comm, mapped,h] at h'
    change ‖ψ t‖=1
    have sp : 0 < (S.card:ℝ) := by exact_mod_cast hd.1.card_pos
    have u := mul_right_cancel₀ (pow_pos sp 2).ne' (h'.trans (one_mul _).symm)
    nlinarith [norm_nonneg (ψ t)]
  have w := Embeddings.pow_eq_one_of_norm_eq_one K ℂ t.isIntegral_coe E
  obtain ⟨n,hn,hn'⟩ := w
  have fin : IsOfFinOrder (f t) := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hn'⟩
  have h := (IsPrimitiveRoot.orderOf (f t)).dvd_of_isCyclotomicExtension N
    fin.orderOf_pos.ne'
  apply RingOfIntegers.coe_injective
  rw [map_pow,map_one]
  exact orderOf_dvd_iff_pow_eq_one.mp h

omit [IsDomain R] in
private lemma recover (hz : IsPrimitiveRoot z N)
    (gen : Algebra.adjoin ℤ {z}=⊤) (ι : R →+* ℂ) (inj : Function.Injective ι)
    {S : Finset (ZMod N)} {h k : ℕ} (e : mask S (z^(1+h))=mask S z*(z^h)^k)
    (u : (ZMod N)ˣ) :
    (∑ s ∈ S, chi N (↑u*(1 + (h:ZMod N))) s) =
      chi N (↑u*(h:ZMod N)) k * ∑ s ∈ S, chi N ↑u s := by
  have hv : IsPrimitiveRoot (chi N u 1) N := by
    have v := (root (N:=N)).pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
    rwa [power,mul_one,ZMod.natCast_zmod_val] at v
  have r := hz.map_of_injective inj
  obtain ⟨i,_,hi⟩ := r.eq_pow_of_pow_eq_one hv.pow_eq_one
  have cop := (r.pow_iff_coprime (NeZero.pos N) i).mp (hi.symm ▸ hv)
  obtain ⟨σ,hs⟩ := transport ι inj hz gen (hz.pow_of_coprime i cop)
  let ψ := ι.comp σ
  have ev : ψ z=chi N u 1 := by
    change ι (σ z)=_
    rw [hs,map_pow,hi]
  have z' := congrArg ψ e
  rw [map_mul,mapped,mapped,map_pow,map_pow,map_pow,ev,power,power,
    Nat.cast_add,Nat.cast_one,mul_comm (1+(h:ZMod N)),mul_comm (h:ZMod N),
    sum_eq,sum_eq,mul_comm (∑ s ∈ S, chi N (↑u) s),← chi_nsmul_right,nsmul_eq_mul,mul_one] at z'
  exact z'

private lemma inField (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {N} ℚ K] (r : ℕ) (hr : r.Prime) (gt : 2<r)
    (rd2 : r^2∣N) (ex : ∀ p : ℕ, p.Prime → p∣N → p≠r →
      ∃ k a j : ℕ, N=k*p^a ∧ (1+N/r)%k=p^j%k)
    (S T : Finset (ZMod N)) (hd : IsFormallyDual S T) (sz : S.card*T.card = N)
    (ut : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y)
    (one : nu T 1=1) :
    (∃ c : ZMod N, ∀ u : (ZMod N)ˣ,
      (∑ s ∈ S, chi N (↑u*(1 + ((N/r:ℕ) : ZMod N))) s) =
      chi N (↑u*((N/r:ℕ) : ZMod N)) c * ∑ s ∈ S, chi N ↑u s) := by
  have : IsCyclotomicExtension {N} ℤ (𝓞 K) := IsCyclotomicExtension.ringOfIntegers
  let z := zeta N ℤ (𝓞 K)
  have hz : IsPrimitiveRoot z N := zeta_spec N ℤ (𝓞 K)
  have gen := adjoin_primitive_root_eq_top (A:=ℤ) hz
  let φ : K →+* ℂ := Classical.choice inferInstance
  let ι := φ.comp (algebraMap (𝓞 K) K)
  have inj : Function.Injective ι := φ.injective.comp RingOfIntegers.coe_injective
  let h := N/r
  have rd : r∣N := dvd_trans (dvd_pow_self _ (by decide : 2≠0)) rd2
  have dr : r ∣ h := (Nat.dvd_div_iff_mul_dvd rd).mpr (by rwa [← pow_two])
  have co : (1+h).Coprime N := by
    have d : (1+h).Coprime h := Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
    exact (congrArg (Nat.Coprime (1+h)) (Nat.div_mul_cancel rd)).mp
      (Nat.coprime_mul_iff_right.mpr ⟨d,d.of_dvd_right dr⟩)
  obtain ⟨σ,act⟩ := transport ι inj hz gen (hz.pow_of_coprime _ co)
  have av := divides hd sz ut one hz ι inj
  obtain ⟨t,et⟩ := ratio hr rd ex hz gen σ act (mask S z) av
  have mt : mask S (z^(1+h))=mask S z*t := by rw [← act,← mapped,et]
  have rt := torsion hz co hd ut one mt
  have nz : mask S z ≠ 0 := by
    intro e
    rw [e,zero_dvd_iff] at av
    exact (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))) av
  have ro := hr.odd_of_ne_two (by omega)
  have pow : IsPrimitiveRoot (z^h) r := hz.pow (NeZero.pos N) (Nat.div_mul_cancel rd).symm
  have sw : σ (z^h)=z^h := by
    rw [map_pow,act,← pow_mul,mul_comm (1+h),pow_mul,pow_add,pow_one]
    obtain ⟨k,hk⟩ := dr
    have u : (z^h)^h=1 := (pow.pow_eq_one_iff_dvd h).mpr ⟨k,hk⟩
    rw [u,mul_one]
  have st := orbit ro hz σ (z^h) pow.pow_eq_one sw
    (by rw [act,pow_add,pow_one]) pow S nz t et rt
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨j,_,hj⟩ := pow.eq_pow_of_pow_eq_one st
  rw [← hj] at mt
  exact ⟨j,recover hz gen ι inj mt⟩

theorem solve : ∀ (N r : ℕ) [NeZero N], r.Prime → 2<r → r^2∣N →
    (∀ p : ℕ, p.Prime → p∣N → p≠r →
      ∃ k a j : ℕ, N=k*p^a ∧ (1+N/r)%k=p^j%k) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card*T.card = N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) → nu T 1=1 →
    (∃ c : ZMod N, ∀ u : (ZMod N)ˣ,
      (∑ s ∈ S, chi N (↑u*(1 + ((N/r:ℕ) : ZMod N))) s) =
      chi N (↑u*((N/r:ℕ) : ZMod N)) c * ∑ s ∈ S, chi N ↑u s) := by
  intro N r _ hr gt rd2 ex S T hd sz ut one
  have : NeZero (N:ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne N)⟩
  have : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  exact inField (CyclotomicField N ℚ) r hr gt rd2 ex S T hd sz ut one

end PrimeMultiplier

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := PrimeMultiplier.solve
