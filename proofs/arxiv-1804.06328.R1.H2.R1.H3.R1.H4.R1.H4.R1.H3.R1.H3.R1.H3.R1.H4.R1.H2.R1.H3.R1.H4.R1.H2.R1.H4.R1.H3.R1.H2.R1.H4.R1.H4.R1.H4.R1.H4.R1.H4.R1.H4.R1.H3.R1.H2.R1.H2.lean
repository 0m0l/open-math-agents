import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
# Total ramification and congruences of residue counts

At conductor p^(k+1), the prime p is totally ramified. Conjugation
and the norm bound force divisibility by p^(d-k) in the ring of
integers. Lift the quotient to an integer polynomial. After reducing
in the cyclic group algebra modulo p^(d-k), the cyclotomic factor
makes the population vector invariant under translation by p^k.
-/

namespace PowerRamification

open Finset NumberField IsCyclotomicExtension Polynomial
open scoped NumberField
variable {R : Type} [CommRing R] [IsDomain R]
variable {p : ℕ} [NeZero p] {z : R}

private lemma splitPower {t : R} (ht : Prime t) (m n : ℕ) {a b : R}
    (h : t^(m+n) ∣ a*b) : t^m ∣ a ∨ t^n ∣ b := by
  have cancel {x y : R} (e : t*x ∣ t*y) : x ∣ y := by
    obtain ⟨k,hk⟩ := e
    rw [mul_assoc] at hk
    exact ⟨k,mul_left_cancel₀ ht.ne_zero hk⟩
  induction m generalizing n a b with
  | zero => simp
  | succ m ih =>
    induction n generalizing a b with
    | zero => simp
    | succ n ih' =>
      rw [← Nat.add_assoc, pow_succ'] at h
      rcases ht.dvd_or_dvd (dvd_trans (dvd_mul_right _ _) h) with ⟨x,hx⟩|⟨y,hy⟩
      · rw [hx,mul_assoc,show m+1+n=m+(n+1) by omega] at h
        rcases ih (n+1) (cancel h) with d|d
        · exact Or.inl (by rw [hx,pow_succ'];exact mul_dvd_mul_left _ d)
        · exact Or.inr d
      · rw [hy,mul_left_comm] at h
        rcases ih' (cancel h) with d|d
        · exact Or.inl d
        · exact Or.inr (by rw [hy,pow_succ'];exact mul_dvd_mul_left _ d)

omit [IsDomain R] in
private lemma transport {K : Type} [Field K] [CharZero K] (ι : R →+* K)
    (inj : Function.Injective ι) (hz : IsPrimitiveRoot z p)
    (gen : Algebra.adjoin ℤ {z}=⊤) {w : R} (hw : IsPrimitiveRoot w p) :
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
    have pos := NeZero.pos p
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


open AddMonoidAlgebra in
private lemma coeffCompare {N p k m : ℕ} [NeZero N] [NeZero p] [NeZero m] [Fact p.Prime]
    (S : Finset (ZMod N)) (U V : ℤ[X])
    (e : (∑ x ∈ S, (X:ℤ[X])^(x.val % p^(k+1))) - (m:ℤ[X])*U =
      cyclotomic (p^(k+1)) ℤ * V)
    (i j : ℕ) (hi : i < p^(k+1)) (hj : j < p^(k+1)) (h : i%p^k=j%p^k) :
    (S.filter fun x => x.val%p^(k+1)=i).card % m =
    (S.filter fun x => x.val%p^(k+1)=j).card % m := by
  let n := p^(k+1)
  let t : (AddMonoidAlgebra (ZMod m) (ZMod n)) := single (1:ZMod n) 1
  let F : (AddMonoidAlgebra (ZMod m) (ZMod n)) := ∑ x ∈ S, t^(x.val % n)
  have tn : t^n=1 := by
    unfold t
    rw [single_pow,one_pow,nsmul_eq_mul,mul_one,ZMod.natCast_self,one_def]
  have tm : (m:(AddMonoidAlgebra (ZMod m) (ZMod n)))=0 := by
    have d := congrArg (algebraMap (ZMod m) (AddMonoidAlgebra (ZMod m) (ZMod n))) (ZMod.natCast_self m)
    simpa only [map_natCast,map_zero] using d
  have eq := congrArg (aeval t) e
  simp only [map_sub,map_sum,map_pow,aeval_X,map_mul,map_natCast,tm,zero_mul,sub_zero] at eq
  have eq' := congrArg (aeval t) (cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p k)
  simp only [map_mul,map_sub,map_pow,aeval_X,map_one] at eq'
  change _ = t^n-1 at eq'
  rw [tn,sub_self] at eq'
  have fix : F*t^(p^k)=F := by
    apply sub_eq_zero.mp
    rw [← mul_sub_one]
    change F=aeval t _ * aeval t V at eq
    rw [eq,mul_right_comm,eq',zero_mul]
  have periodic (a : ℕ) : F*t^a=F*t^(a%p^k) := by
    have recu (b : ℕ) : F*(t^(p^k))^b=F := by
      induction b with
      | zero => simp
      | succ b ih => rw [pow_succ,← mul_assoc,ih,fix]
    calc
      _ = F*t^(a%p^k+p^k*(a/p^k)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,← mul_assoc,mul_right_comm,recu]
  have co (a b : ℕ) (hb : b < n) :
      (F*t^a).coeff ((a:ZMod n)+b) = ((S.filter fun x => x.val%n=b).card:ZMod m) := by
    rw [mul_comm]
    unfold t
    rw [single_pow,one_pow,nsmul_eq_mul,mul_one,coeff_single_mul_add,one_mul]
    unfold F t
    rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
    have same (x : ZMod N) : ((↑(x.val%n):ZMod n) = ↑b) ↔ x.val%n=b := by
      rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_mod,Nat.mod_eq_of_lt hb]
    simp only [single_pow,nsmul_eq_mul,mul_one,one_pow,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,same]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change i < n at hi
  change j < n at hj
  have same := co j i hi
  rw [add_comm,periodic,h.symm,← periodic,co i j hj] at same
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp same.symm

omit [IsDomain R] in
private lemma kill {K : Type} [Field K] [CharZero K] (ι : R →+* K)
    (inj : Function.Injective ι) (hz : IsPrimitiveRoot z p) (P : ℤ[X]) (h : aeval z P = 0) :
    cyclotomic p ℤ ∣ P := by
  have e (x : R) : ι (aeval x P)=aeval (ι x) P := by
    clear h
    induction P using Polynomial.induction_on' with
    | add A B hA hB => rw [map_add,map_add,map_add,hA,hB]
    | monomial n r => simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,
        eq_intCast,map_intCast]
  have rz := hz.map_of_injective inj
  rw [cyclotomic_eq_minpoly rz (NeZero.pos p)]
  exact minpoly.isIntegrallyClosed_dvd (rz.isIntegral (NeZero.pos p)) (by rw [← e,h,map_zero])

private lemma conjugate {N n : ℕ} [NeZero N] [NeZero n] {z : R}
    (hz : IsPrimitiveRoot z n) (div : n ∣ N) (σ : R →+* R) (conj : σ z*z=1)
    (x : ZMod N) : σ (z^((-x).val % n))=z^(x.val % n) := by
  have red (a : ℕ) : z^(a%n)=z^a := by
    calc
      _ = z^(a%n)*(z^n)^(a/n) := by rw [hz.pow_eq_one,one_pow,mul_one]
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [red,red]
  apply mul_right_cancel₀ (pow_ne_zero (-x).val (hz.ne_zero (NeZero.ne n)))
  rw [map_pow,← mul_pow,conj,one_pow,← pow_add]
  apply Eq.symm
  apply (hz.pow_eq_one_iff_dvd _).mpr
  apply div.trans
  rw [← ZMod.natCast_eq_zero_iff]
  simp

set_option maxHeartbeats 600000 in
theorem solve : ∀ (N p d k : ℕ) [NeZero N] [NeZero p], p.Prime → k < d → p^(k+1)∣N →
    ∀ S : Finset (ZMod N),
    (∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (z : R), IsPrimitiveRoot z (p^(k+1)) → (p:R)^(2*(d-k)) ∣ (∑ x ∈ S, z^(x.val % p^(k+1))) * (∑ x ∈ S, z^((-x).val % p^(k+1)))) →
    ∀ i j : ℕ, i < p^(k+1) → j < p^(k+1) → i%p^k=j%p^k →
      (S.filter fun x => x.val%p^(k+1)=i).card % p^(d-k) =
      (S.filter fun x => x.val%p^(k+1)=j).card % p^(d-k) := by
  intro N p d k _ _ hp _ div S norm
  have : Fact p.Prime := ⟨hp⟩
  let n := p^(k+1)
  have : NeZero n := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (n:ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  let K := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  have : IsCyclotomicExtension {n} ℤ (𝓞 K) := IsCyclotomicExtension.ringOfIntegers
  let ζ := zeta n ℚ K
  have hz : IsPrimitiveRoot ζ (p^(k+1)) := zeta_spec n ℚ K
  let z := hz.toInteger
  have root : IsPrimitiveRoot z n := hz.toInteger_isPrimitiveRoot
  have gen := adjoin_primitive_root_eq_top (A:=ℤ) root
  have cop : (n-1).Coprime n := by
    have := NeZero.pos n
    exact (show (n-1).Coprime (n-1+1) by simp) |>.of_dvd_right (by rw [Nat.sub_add_cancel this])
  obtain ⟨σ,act⟩ := transport (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective root gen
    (root.pow_of_coprime _ cop)
  have conj : σ z*z=1 := by rw [act,← pow_succ,Nat.sub_add_cancel (NeZero.pos n),root.pow_eq_one]
  let r := Module.finrank ℚ K
  have ass : Associated ((z-1)^r) (p:𝓞 K) := by
    have h := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow p k hz
    rw [Ideal.map_span,Set.image_singleton,map_natCast,Ideal.span_singleton_pow] at h
    exact Ideal.span_singleton_eq_span_singleton.mp h.symm
  let m := p^(d-k)
  have am : Associated ((z-1)^(r*(d-k))) (m:𝓞 K) := by
    rw [pow_mul,show (m:𝓞 K)=(p:𝓞 K)^(d-k) by simp [m]]
    obtain ⟨u,hu⟩ := ass
    exact ⟨u^(d-k), by rw [Units.val_pow_eq_pow_val,← mul_pow,hu]⟩
  let a := ∑ x ∈ S, z^(x.val % n)
  let b := ∑ x ∈ S, z^((-x).val % n)
  have sq : (m:𝓞 K)*(m:𝓞 K) ∣ a*b := by
    rw [← pow_two,show (m:𝓞 K)=(p:𝓞 K)^(d-k) by simp [m],← pow_mul,mul_comm (d-k)]
    exact norm (𝓞 K) z root
  have both : (z-1)^(r*(d-k)+r*(d-k)) ∣ a*b := by
    rw [pow_add]
    exact (mul_dvd_mul am.dvd am.dvd).trans sq
  have da : (m:𝓞 K) ∣ a := by
    rcases splitPower hz.zeta_sub_one_prime _ _ both with h|h
    · exact am.symm.dvd.trans h
    have eb : σ b=a := by
      unfold b a
      rw [map_sum]
      exact sum_congr rfl fun x _ => conjugate root div σ conj x
    simpa only [map_natCast,eb] using map_dvd σ (am.symm.dvd.trans h)
  obtain ⟨w,hw⟩ := da
  rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.range_eq_top] at gen
  obtain ⟨U,hU⟩ := gen w
  let P := ∑ x ∈ S, (X:ℤ[X])^(x.val % n)
  have van : aeval z (P-(m:ℤ[X])*U)=0 := by
    rw [map_sub,map_mul,map_natCast,hU,← hw]
    simp only [P,map_sum,map_pow,aeval_X,a,sub_self]
  obtain ⟨V,hV⟩ := kill (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective root _ van
  exact coeffCompare (k:=k) (p:=p) (m:=m) S U V hV

end PowerRamification

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := PowerRamification.solve
