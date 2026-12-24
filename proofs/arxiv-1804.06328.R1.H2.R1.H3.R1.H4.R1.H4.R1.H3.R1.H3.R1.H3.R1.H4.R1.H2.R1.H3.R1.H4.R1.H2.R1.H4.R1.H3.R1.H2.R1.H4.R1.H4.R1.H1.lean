import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
# Ramification forces a common residue

The power spectrum is divisible by p squared. Since p is totally ramified
and conjugation exchanges the two factors, each Fourier coefficient is
divisible by p. In the inversion formula, subtract two weights before
reducing modulo the prime above p to retain the extra factor.
-/

namespace ResidueRamification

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
private lemma plus (hz : IsPrimitiveRoot z p) (x y : ZMod p) :
    z^(x+y).val=z^x.val*z^y.val := by
  rw [ZMod.val_add,← pow_add]
  set m := x.val+y.val
  calc
    _ = z^(m%p)*(z^p)^(m/p) := by rw [hz.pow_eq_one,one_pow,mul_one]
    _ = z^m := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

private lemma orth (hz : IsPrimitiveRoot z p) (x : ZMod p) :
    ∑ y : ZMod p, z^(x*y).val = if x=0 then (p:R) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  have ne : z^x.val ≠ 1 := by
    intro e
    have d := (hz.pow_eq_one_iff_dvd _).mp e
    have q := Nat.eq_zero_of_dvd_of_lt d x.val_lt
    exact h (by rw [← ZMod.natCast_zmod_val x,q,Nat.cast_zero])
  have eq := Equiv.sum_comp (Equiv.addRight (1:ZMod p)) (fun y => z^(x*y).val)
  simp only [Equiv.coe_addRight,mul_add,mul_one,plus hz,← sum_mul] at eq
  exact (mul_eq_zero.mp (show (∑ y : ZMod p, z^(x*y).val)*(z^x.val-1)=0 by
    rw [mul_sub,eq,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr ne)

variable {N : ℕ} {S : Finset (ZMod N)} {f : ZMod N → ZMod p}

private noncomputable def A (z : R) (S : Finset (ZMod N)) (f : ZMod N → ZMod p)
    (u : ZMod p) : R := ∑ x ∈ S, z^(f x*u).val

private lemma normValue (hz : IsPrimitiveRoot z p) {D : ℕ}
    (unif : ∀ u : ZMod p, u ≠ 0 → ((S ×ˢ S).filter fun z => f z.1 - f z.2 = u).card = D)
    (u : ZMod p) (hu : u ≠ 0) :
    A z S f u*A z S f (-u) = (S.card:R)^2-(p:R)*D := by
  let d := fun v : ZMod N × ZMod N => f v.1 - f v.2
  have eq : A z S f u*A z S f (-u) = ∑ v ∈ S ×ˢ S, z^(d v*u).val := by
    unfold A
    rw [sum_mul,sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← plus hz]
    simp [d,add_mul,sub_eq_add_neg]
  have zero : ∑ y : ZMod p, z^(y*u).val = 0 := by
    simpa [mul_comm,hu] using orth hz u
  have sub : A z S f u*A z S f (-u)-(S.card:R)^2 =
      ∑ v ∈ S ×ˢ S, (z^(d v*u).val-1) := by
    rw [sum_sub_distrib,eq]
    simp [pow_two]
  rw [← sum_fiberwise _ d] at sub
  have e : ∀ y : ZMod p, (∑ v ∈ S ×ˢ S with d v=y, (z^(d v*u).val-1)) =
      (D:R)*(z^(y*u).val-1) := by
    intro y
    have h : (∑ v ∈ S ×ˢ S with d v=y, (z^(d v*u).val-1)) =
        ∑ _v ∈ S ×ˢ S with d _v=y, (z^(y*u).val-1) :=
      sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2])
    rw [h,sum_const,nsmul_eq_mul]
    by_cases yh : y=0
    · simp [yh]
    · rw [show ((S ×ˢ S).filter fun v => d v=y).card = D from unif y yh]
  simp_rw [e] at sub
  rw [← Finset.mul_sum,sum_sub_distrib,zero,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at sub
  linear_combination sub

private lemma ram (hz : IsPrimitiveRoot z p) (pr : Prime (z-1))
    (ass : Associated ((z-1)^(p-1)) (p:R)) (σ : R →+* R) (conj : σ z*z=1)
    {D : ℕ} (size : p ∣ S.card) (dd : p ∣ D)
    (unif : ∀ u : ZMod p, u ≠ 0 → ((S ×ˢ S).filter fun z => f z.1 - f z.2 = u).card = D)
    (u : ZMod p) : (p:R) ∣ A z S f u := by
  have ds : (p:R) ∣ S.card := Nat.cast_dvd_cast size
  have dD : (p:R) ∣ D := Nat.cast_dvd_cast dd
  by_cases hu : u=0
  · simpa [A,hu] using ds
  have nrm : (p:R)*(p:R) ∣ A z S f u*A z S f (-u) := by
    rw [normValue hz unif u hu,sq]
    exact dvd_sub (mul_dvd_mul ds ds) (mul_dvd_mul dvd_rfl dD)
  have both : (z-1)^(p-1+(p-1)) ∣ A z S f u*A z S f (-u) := by
    rw [pow_add]
    exact dvd_trans (mul_dvd_mul ass.dvd ass.dvd) nrm
  rcases splitPower pr (p-1) (p-1) both with h|h
  · exact ass.symm.dvd.trans h
  have hσ : σ (A z S f (-u))=A z S f u := by
    unfold A
    rw [map_sum]
    refine sum_congr rfl fun x _ => ?_
    have sum : z^(f x*u).val*z^(f x*(-u)).val=1 := by rw [← plus hz];simp
    apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one sum)
    rw [sum,map_pow,← mul_pow,conj,one_pow]
  simpa only [map_natCast,hσ] using map_dvd σ (ass.symm.dvd.trans h)

private lemma inverse (hz : IsPrimitiveRoot z p) (S : Finset (ZMod N)) (f : ZMod N → ZMod p)
    (i : ZMod p) :
    ∑ y : ZMod p, A z S f y*z^((-i)*y).val = (p:R)*((S.filter fun x => f x=i).card:R) := by
  unfold A
  simp_rw [sum_mul,← plus hz,← add_mul]
  rw [sum_comm]
  simp_rw [orth hz,← sub_eq_add_neg,sub_eq_zero]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

private lemma residues [CharZero R] (hp : p.Prime) (hz : IsPrimitiveRoot z p)
    (pr : Prime (z-1)) (dp : z-1 ∣ (p:R)) (all : ∀ u : ZMod p, (p:R) ∣ A z S f u)
    (i j : ZMod p) :
    (S.filter fun x => f x=i).card % p = (S.filter fun x => f x=j).card % p := by
  have diff : (p:R)*(z-1) ∣ (p:R)*((S.filter fun x => f x=i).card-(S.filter fun x => f x=j).card : R) := by
    rw [mul_sub (p:R) (↑((S.filter fun x => f x=i).card) : R),← inverse hz,← inverse hz,← sum_sub_distrib]
    apply dvd_sum
    intro u _
    rw [← mul_sub]
    apply mul_dvd_mul (all u)
    have go (k : ℕ) : z-1 ∣ z^k-1 := ⟨_,(mul_geom_sum z k).symm⟩
    simpa using dvd_sub (go ((-i)*u).val) (go ((-j)*u).val)
  obtain ⟨k,hk⟩ := diff
  rw [mul_assoc] at hk
  have eq := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hk
  let I := Ideal.span {z-1}
  have : I.IsPrime := Ideal.span_singleton_prime pr.ne_zero |>.mpr pr
  let g := Ideal.Quotient.mk I
  have gp : (p:R ⧸ I)=0 := by
    rw [← map_natCast g]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dp)
  have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr gp
  apply (CharP.natCast_eq_natCast (R ⧸ I) p).mp
  rw [← map_natCast g,← map_natCast g,← sub_eq_zero,← map_sub,eq,map_mul,
    show g (z-1)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl),
    zero_mul]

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

theorem solve : ∀ (N p : ℕ) [NeZero N] [NeZero p], p.Prime →
    ∀ (S : Finset (ZMod N)) (f : ZMod N → ZMod p) (D : ℕ),
      p ∣ S.card → p ∣ D →
      (∀ u : ZMod p, u ≠ 0 → ((S ×ˢ S).filter fun z => f z.1 - f z.2 = u).card = D) →
      ∀ i j : ZMod p, (S.filter fun x => f x=i).card % p = (S.filter fun x => f x=j).card % p := by
  intro N p _ _ hp S f D size dd unif
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p:ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have : IsCyclotomicExtension {p} ℤ (𝓞 K) := IsCyclotomicExtension.ringOfIntegers
  let ζ := zeta p ℚ K
  have hz : IsPrimitiveRoot ζ p := zeta_spec p ℚ K
  let z := hz.toInteger
  have root : IsPrimitiveRoot z p := hz.toInteger_isPrimitiveRoot
  have gen := adjoin_primitive_root_eq_top (A:=ℤ) root
  have cop : (p-1).Coprime p := by
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by have := hp.one_lt;omega) (by have := hp.one_lt; omega)
  obtain ⟨σ,act⟩ := transport (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective root gen
    (root.pow_of_coprime _ cop)
  have conj : σ z*z=1 := by rw [act,← pow_succ,Nat.sub_add_cancel hp.pos,root.pow_eq_one]
  have pr : Prime (z-1) := hz.zeta_sub_one_prime'
  have ass := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hz
  exact residues hp root pr hz.toInteger_sub_one_dvd_prime' (ram root pr ass σ conj size dd unif)

end ResidueRamification

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := ResidueRamification.solve
