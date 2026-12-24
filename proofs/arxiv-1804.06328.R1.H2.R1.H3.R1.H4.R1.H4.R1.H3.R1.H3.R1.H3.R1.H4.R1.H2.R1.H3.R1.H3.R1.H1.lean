import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Fourier inversion in characteristic two

Use a primitive Nth root over an extension of the field with two elements
and the two faithful characters provided by the Chinese remainder theorem.
Translation by a highest digit kills every nonunit frequency in its factor
after differencing. The product identity for primitive frequencies therefore
factors the entire matrix of mixed differences into a column times a row.
The two by two minors already vanish over the base field.

Joint work with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace Mixed
open Finset
variable {F : Type} [Field F] [CharP F 2]
variable {P Q N : ℕ} [NeZero P] [NeZero Q] [NeZero N]

private structure Char (P : ℕ) (F : Type) [Field F] where
  f : ZMod P → F
  add : ∀ x y, f (x+y)=f x*f y
  ker : ∀ x, f x=1 ↔ x=0

omit [CharP F 2] [NeZero P] in
private lemma Char.zero (L : Char P F) : L.f 0=1 := (L.ker 0).mpr rfl

omit [CharP F 2] in
private lemma orth (L : Char P F) (x : ZMod P) :
    ∑ t : ZMod P, L.f (t*x) = if x=0 then (P:F) else 0 := by
  by_cases hx : x=0
  · simp [hx,L.zero,ZMod.card]
  rw [if_neg hx]
  have h := Equiv.sum_comp (Equiv.addLeft (1:ZMod P)) (fun t => L.f (t*x))
  simp only [Equiv.coe_addLeft,add_mul,one_mul,L.add,← Finset.mul_sum] at h
  by_contra ne
  exact hx ((L.ker x).mp (mul_right_cancel₀ ne (h.trans (one_mul _).symm)))

private lemma oddCast {k : ℕ} (h : Odd k) : (k:F)=1 := by
  obtain ⟨j,rfl⟩ := h
  have z : (2:F)=0 := by simpa using CharP.cast_eq_zero F 2
  simp [z]

private lemma coeff (L : Char P F) (o : Odd P) (r x : ZMod P) :
    (∑ t, L.f (t*r)*L.f (t*(-x)))=if r=x then (1:F) else 0 := by
  simp_rw [← L.add,← mul_add,← sub_eq_add_neg]
  simp only [orth,oddCast o,sub_eq_zero]

omit [CharP F 2] [NeZero P] [NeZero Q] [NeZero N] in
private noncomputable def mat (e : ZMod P × ZMod Q ≃+ ZMod N) (S : Finset (ZMod N))
    (L : Char P F) (R : Char Q F) (t : ZMod P) (u : ZMod Q) :=
  ∑ s ∈ S, L.f (t * (e.symm s).1) * R.f (u * (e.symm s).2)

omit [NeZero N] in
private lemma invert (e : ZMod P × ZMod Q ≃+ ZMod N) (S : Finset (ZMod N))
    (L : Char P F) (R : Char Q F) (op : Odd P) (oq : Odd Q) (x : ZMod P) (y : ZMod Q) :
    (∑ t, ∑ u, mat e S L R t u * L.f (t*(-x))*R.f (u*(-y))) =
      if e (x,y) ∈ S then (1:F) else 0 := by
  let f := fun (s : ZMod N) t => L.f (t*(e.symm s).1)*L.f (t*(-x))
  let g := fun (s : ZMod N) u => R.f (u*(e.symm s).2)*R.f (u*(-y))
  have a (t u) : mat e S L R t u * L.f (t*(-x))*R.f (u*(-y)) =
      ∑ s ∈ S, f s t*g s u := by
    unfold mat
    rw [Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by unfold f g; ring
  simp_rw [a]
  rw [show (∑ t, ∑ u, ∑ s ∈ S, f s t*g s u) =
    ∑ s ∈ S, (∑ t, f s t)*(∑ u, g s u) from by
      simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=S)]
      simp_rw [Finset.sum_mul,Finset.mul_sum]]
  have pair (s : ZMod N) :
      (∑ t, f s t)*(∑ u, g s u)=if s=e (x,y) then 1 else 0 := by
    unfold f g
    have hs : s=e (x,y) ↔ (e.symm s).1=x ∧ (e.symm s).2=y := by
      rw [← e.symm_apply_eq,Prod.ext_iff]
    simp only [coeff L op,coeff R oq,hs]
    by_cases h : (e.symm s).1=x <;> simp [h]
  simp_rw [pair]
  simp

private noncomputable def delta {M : ℕ} (L : Char M F) (x h t : ZMod M) :=
  L.f (t*(-x))+L.f (t*(-(x+h)))

private lemma vanishes {p a : ℕ} (hp : p.Prime) (L : Char (p^(a+1)) F)
    (x t : ZMod (p^(a+1))) (h : ¬ IsUnit t) (i : ℕ) :
    delta L x (i*(p:ZMod (p^(a+1)))^a) t=0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have dv : p ∣ t.val := by
    by_contra d
    have co := (hp.coprime_iff_not_dvd.mpr d).symm.pow_right (a+1)
    have un := (ZMod.isUnit_iff_coprime t.val _).mpr co
    rw [ZMod.natCast_zmod_val] at un
    exact h un
  have e : t*(p:ZMod (p^(a+1)))^a=0 := by
    have g := (ZMod.natCast_eq_zero_iff (t.val*p^a) (p^(a+1))).mpr (by
      have d := Nat.mul_dvd_mul dv (dvd_refl (p^a))
      rw [← pow_succ'] at d
      exact d)
    simpa using g
  have n : t*((i:ZMod (p^(a+1)))*(p:ZMod (p^(a+1)))^a)=0 := by
    rw [mul_left_comm,e,mul_zero]
  have z : (2:F)=0 := by simpa using CharP.cast_eq_zero F 2
  unfold delta
  rw [mul_neg,mul_neg,mul_add,n,add_zero,← two_mul,z,zero_mul]

private lemma fieldRoot (o : Odd N) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : NeZero (N:K)) (z : K),
      IsPrimitiveRoot z N := by
  have : NeZero (N : ZMod 2) := ⟨by rw [oddCast o]; exact one_ne_zero⟩
  let K := CyclotomicField N (ZMod 2)
  have : IsCyclotomicExtension {N} (ZMod 2) K :=
    CyclotomicField.isCyclotomicExtension N (ZMod 2)
  have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    rw [← map_natCast (algebraMap (ZMod 2) K),CharP.cast_eq_zero (ZMod 2) 2,map_zero])
  have : NeZero (N : K) := ⟨by rw [oddCast o]; exact one_ne_zero⟩
  exact ⟨K,inferInstance,inferInstance,inferInstance,_,IsCyclotomicExtension.zeta_spec N (ZMod 2) K⟩

omit [CharP F 2] in
private noncomputable def base {w : F} (hw : IsPrimitiveRoot w N) : Char N F where
  f x := w^x.val
  add x y := by
    rw [ZMod.val_add]
    have h : w^((x.val+y.val)%N)=w^(x.val+y.val) := by
      conv => rhs; rw [← Nat.mod_add_div (x.val+y.val) N,pow_add,pow_mul,hw.pow_eq_one,one_pow,mul_one]
    rw [h,pow_add]
  ker x := by rw [hw.pow_eq_one_iff_dvd, Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt (ZMod.val_lt x),ZMod.val_eq_zero]

omit [CharP F 2] [NeZero P] [NeZero Q] [NeZero N] in
private noncomputable def left (e : ZMod N ≃+* ZMod P × ZMod Q) (B : Char N F) : Char P F where
  f x := B.f (e.symm (x,0))
  add x y := by rw [show (x+y,(0:ZMod Q))=(x,0)+(y,0) by simp,map_add,B.add]
  ker x := by simp [B.ker]

omit [CharP F 2] [NeZero P] [NeZero Q] [NeZero N] in
private noncomputable def right (e : ZMod N ≃+* ZMod P × ZMod Q) (B : Char N F) : Char Q F where
  f x := B.f (e.symm (0,x))
  add x y := by rw [show ((0:ZMod P),x+y)=(0,x)+(0,y) by simp,map_add,B.add]
  ker x := by simp [B.ker]

omit [CharP F 2] [NeZero P] [NeZero Q] in
private lemma identified {w : F} (hw : IsPrimitiveRoot w N) (e : ZMod N ≃+* ZMod P × ZMod Q)
    (S : Finset (ZMod N)) (k : ℕ) {t : ZMod P} {u : ZMod Q} (h : e (k:ZMod N)=(t,u)) :
    (∑ s ∈ S, (w^k)^s.val) = mat e.symm.toAddEquiv S (left e (base hw)) (right e (base hw)) t u := by
  refine Finset.sum_congr rfl fun s _ => ?_
  change _ = (base hw).f (e.symm (t*(e s).1,0)) * (base hw).f (e.symm (0,u*(e s).2))
  have g : (t*(e s).1,(0:ZMod Q)) + (0,u*(e s).2) = e ((k:ZMod N)*s) := by
    rw [map_mul,h]
    ext <;> simp
  rw [← (base hw).add,← map_add,g,e.symm_apply_apply]
  have eq : (k:ZMod N)*s=((k*s.val:ℕ):ZMod N) := by rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [eq]
  change _ = w^(((k*s.val:ℕ):ZMod N).val)
  rw [ZMod.val_natCast,← pow_mul]
  conv => lhs; rw [← Nat.mod_add_div (k*s.val) N,pow_add,pow_mul,hw.pow_eq_one,one_pow,mul_one]

omit [CharP F 2] [NeZero P] [NeZero Q] in
private lemma lift (e : ZMod N ≃+* ZMod P × ZMod Q) (t : ZMod P) (u : ZMod Q)
    (ht : IsUnit t) (hu : IsUnit u) : ∃ k : ℕ, k.Coprime N ∧ e (k:ZMod N)=(t,u) := by
  let k := (e.symm (t,u)).val
  have g : (k:ZMod N)=e.symm (t,u) := ZMod.natCast_zmod_val _
  refine ⟨k,?_,by rw [g,e.apply_symm_apply]⟩
  rw [← ZMod.isUnit_iff_coprime,g]
  have H : IsUnit (t,u) := by
    obtain ⟨r,rfl⟩ := ht
    obtain ⟨s,rfl⟩ := hu
    exact ⟨⟨(↑r,↑s),(↑r⁻¹,↑s⁻¹),by ext <;> simp,by ext <;> simp⟩,rfl⟩
  exact H.map e.symm

omit [CharP F 2] [NeZero P] [NeZero Q] in
private lemma rank {w : F} (hw : IsPrimitiveRoot w N) (e : ZMod N ≃+* ZMod P × ZMod Q)
    (S : Finset (ZMod N)) (cross : (∑ x ∈ S, w^x.val) ≠ 0 ∧
      ∀ u v : ℕ, u.Coprime N → v.Coprime N → u%Q=1%Q → v%P=1%P →
        (∑ x ∈ S, w^x.val) * (∑ x ∈ S, (w^(u*v))^x.val) =
        (∑ x ∈ S, (w^u)^x.val) * (∑ x ∈ S, (w^v)^x.val)) :
    let M := mat e.symm.toAddEquiv S (left e (base hw)) (right e (base hw))
    M 1 1≠0 ∧ ∀ t u, IsUnit t → IsUnit u → M 1 1*M t u=M t 1*M 1 u := by
  let M := mat e.symm.toAddEquiv S (left e (base hw)) (right e (base hw))
  have first : (∑ x ∈ S, w^x.val)=M 1 1 := by
    simpa only [pow_one] using identified hw e S 1 (t:=1) (u:=1) (by simp; rfl)
  refine ⟨fun h => cross.1 (first.trans h),?_⟩
  intro t u ht hu
  obtain ⟨i,ci,hi⟩ := lift e t 1 ht isUnit_one
  obtain ⟨j,cj,hj⟩ := lift e 1 u isUnit_one hu
  have iv : i%Q=1%Q := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have H := congrArg Prod.snd hi
    simpa using H
  have jv : j%P=1%P := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have H := congrArg Prod.fst hj
    simpa using H
  have ij : e ((↑(i*j)):ZMod N)=(t,u) := by rw [Nat.cast_mul,map_mul,hi,hj]; ext <;> simp
  have H := cross.2 i j ci cj iv jv
  rw [first,identified hw e S i hi,identified hw e S j hj,identified hw e S _ ij] at H
  exact H

omit [NeZero N] in
private lemma factor (e : ZMod P × ZMod Q ≃+ ZMod N) (S : Finset (ZMod N))
    (L : Char P F) (R : Char Q F) (op : Odd P) (oq : Odd Q)
    (det : ∀ t u, IsUnit t → IsUnit u → mat e S L R 1 1*mat e S L R t u =
      mat e S L R t 1*mat e S L R 1 u)
    (ι : ZMod 2 →+* F) (x h : ZMod P) (y k : ZMod Q)
    (sx : ∀ t, ¬ IsUnit t → delta L x h t=0)
    (sy : ∀ u, ¬ IsUnit u → delta R y k u=0) :
    let A := fun i j => if e (i,j) ∈ S then (1:ZMod 2) else 0
    mat e S L R 1 1 * ι (A x y+A (x+h) y+A x (y+k)+A (x+h) (y+k)) =
      (∑ t, mat e S L R t 1 * delta L x h t) * (∑ u, mat e S L R 1 u * delta R y k u) := by
  let A := fun i j => if e (i,j) ∈ S then (1:ZMod 2) else 0
  let M := mat e S L R
  have I (i j) : ι (A i j)=∑ t, ∑ u, M t u * L.f (t*(-i))*R.f (u*(-j)) := by
    unfold M A
    rw [invert e S L R op oq]
    split <;> simp
  have T : ι (A x y+A (x+h) y+A x (y+k)+A (x+h) (y+k)) =
      ∑ t, ∑ u, M t u*delta L x h t*delta R y k u := by
    simp only [map_add,I,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
    unfold delta
    ring
  change M 1 1 * ι (A x y+A (x+h) y+A x (y+k)+A (x+h) (y+k)) = _
  rw [T,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases ht : IsUnit t
  · by_cases hu : IsUnit u
    · have a : M 1 1*M t u=M t 1*M 1 u := det t u ht hu
      change M 1 1 * (M t u*_ * _) = M t 1 * _ * (M 1 u * _)
      rw [← mul_assoc,← mul_assoc,a]
      ring
    · simp [sy u hu]
  · simp [sx t ht]

theorem solve : ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → 7 ≤ p → p < q → 1<a → 1<b →
    N=p^(a+1)*q^(b+1) →
    ∀ (S : Finset (ZMod N)), (∀ (F : Type) [Field F] [CharP F 2] [NeZero (N:F)] (w : F),
      IsPrimitiveRoot w N → (∑ x ∈ S, w^x.val) ≠ 0 ∧
      ∀ u v : ℕ, u.Coprime N → v.Coprime N → u%q^(b+1)=1%q^(b+1) → v%p^(a+1)=1%p^(a+1) →
        (∑ x ∈ S, w^x.val) * (∑ x ∈ S, (w^(u*v))^x.val) =
        (∑ x ∈ S, (w^u)^x.val) * (∑ x ∈ S, (w^v)^x.val)) →
    ∃ e : ZMod (p^(a+1)) × ZMod (q^(b+1)) ≃+ ZMod N,
    let A := fun x y => if e (x,y) ∈ S then (1:ℕ) else 0
    let D := fun x y (i j : ℕ) => (A x y : ZMod 2) + (A (x+(i:ℕ)*(p:ZMod (p^(a+1)))^a) y : ZMod 2) +
      (A x (y+(j:ℕ)*(q:ZMod (q^(b+1)))^b) : ZMod 2) + (A (x+(i:ℕ)*(p:ZMod (p^(a+1)))^a) (y+(j:ℕ)*(q:ZMod (q^(b+1)))^b) : ZMod 2)
    (∀ x y u v i j k l, D x y i j * D u v k l = D x v i l * D u y k j) := by
  intro N p q a b _ hp hq p7 lt _ _ eq S cross
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let P := p^(a+1)
  let Q := q^(b+1)
  have op : Odd P := (hp.odd_of_ne_two (by omega)).pow
  have oq : Odd Q := (hq.odd_of_ne_two (by omega)).pow
  have on : Odd N := by rw [eq]; exact op.mul oq
  obtain ⟨K,f,ch,nz,w,hw⟩ := fieldRoot on
  let ι := ZMod.castHom (dvd_refl 2) K
  have cp : P.Coprime Q := (((Nat.coprime_primes hp hq).mpr lt.ne).pow_left _).pow_right _
  let E := (ZMod.ringEquivCongr eq).trans (ZMod.chineseRemainder cp)
  let e := E.symm.toAddEquiv
  let L := left E (base hw)
  let R := right E (base hw)
  let M := mat e S L R
  obtain ⟨non,det⟩ := rank hw E S (cross K w hw)
  have ne : M 1 1≠0 := non
  let H := fun (i : ℕ) => i*(p:ZMod P)^a
  let J := fun (j : ℕ) => j*(q:ZMod Q)^b
  let A := fun x y => if e (x,y) ∈ S then (1:ℕ) else 0
  let D := fun x y i j => (A x y:ZMod 2)+(A (x+H i) y:ZMod 2)+
    (A x (y+J j):ZMod 2)+(A (x+H i) (y+J j):ZMod 2)
  have d (x y i j) : M 1 1*ι (D x y i j) =
      (∑ t, M t 1*delta L x (H i) t) * (∑ u, M 1 u*delta R y (J j) u) := by
    have r := factor e S L R op oq det ι x (H i) y (J j)
      (fun t h => vanishes hp L x t h i) (fun u h => vanishes hq R y u h j)
    simpa only [M,D,A,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using r
  refine ⟨e,?_⟩
  intro _ _ x y u v i j k l
  change D x y i j*D u v k l=D x v i l*D u y k j
  apply ι.injective
  rw [map_mul,map_mul]
  apply mul_left_cancel₀ (mul_ne_zero ne ne)
  rw [mul_mul_mul_comm (M 1 1) (M 1 1) (ι (D x y i j)),
      mul_mul_mul_comm (M 1 1) (M 1 1) (ι (D x v i l)),
      d,d,d,d]
  ring

end Mixed

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := Mixed.solve
