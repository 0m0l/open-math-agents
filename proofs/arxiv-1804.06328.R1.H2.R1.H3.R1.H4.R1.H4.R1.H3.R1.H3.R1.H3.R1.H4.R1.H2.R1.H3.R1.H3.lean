import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Composed from the merged reduction and its child proofs.

/-!
# Mixed differences and cells for orders with two prime factors

In characteristic two the Fourier identity implies that the matrix
of mixed indicator differences has rank at most one. Each cell has
a sum of a row term, a column term and a product. An inequality on its
row and column populations is sharp only for empty cells and singletons.
Summing the inequalities forces equality, hence a Cartesian product
obstruction using the global mixed differences.

Joint work with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → 7 ≤ p → p < q → 1<a → 1<b →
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
    (∀ x y u v i j k l, D x y i j * D u v k l = D x v i l * D u y k j)

def H2 : Prop :=
  ∀ (p q : ℕ), p.Prime → q.Prime → 7 ≤ p → p < q →
    ∀ A : Fin p → Fin q → ℕ, (∀ i j, A i j ≤ 1) →
    (∃ (f a : Fin p → ZMod 2) (g b : Fin q → ZMod 2),
      ∀ i j, (A i j : ZMod 2) = f i + g j + a i * b j) →
    let m := ∑ i, ∑ j, A i j
    let B := p*(∑ i, (∑ j, A i j)^2) + q*(∑ j, (∑ i, A i j)^2)
    (p+q-1)*m + m^2 ≤ B ∧ ((p+q-1)*m + m^2 = B → m ≤ 1)

def H3 : Prop :=
  ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → 7 ≤ p → p < q → 1<a → 1<b →
    N=p^(a+1)*q^(b+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card*T.card = N → T.card ≤ S.card →
    (∀ u : (ZMod N)ˣ, nu T ↑u=1) →
    ∀ e : ZMod (p^(a+1)) × ZMod (q^(b+1)) ≃+ ZMod N,
    let A := fun x y => if e (x,y) ∈ S then (1:ℕ) else 0
    let C := fun x y (i : Fin p) (j : Fin q) => A (x+i.val*(p:ZMod (p^(a+1)))^a) (y+j.val*(q:ZMod (q^(b+1)))^b)
    (∀ x y, let m := ∑ i, ∑ j, C x y i j
            let B := p*(∑ i, (∑ j, C x y i j)^2) + q*(∑ j, (∑ i, C x y i j)^2)
            (p+q-1)*m + m^2 ≤ B ∧ ((p+q-1)*m + m^2 = B → m ≤ 1)) →
    S.card*S.card=N ∧ (∀ x y, (∑ i, ∑ j, C x y i j) ≤ 1)

def H4 : Prop :=
  ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → 7 ≤ p → p < q → 1<a → 1<b →
    N=p^(a+1)*q^(b+1) →
    ∀ (S : Finset (ZMod N)), S.card*S.card=N →
    (∀ u : (ZMod N)ˣ, nu S ↑u=1) →
    ∀ e : ZMod (p^(a+1)) × ZMod (q^(b+1)) ≃+ ZMod N,
    let A := fun x y => if e (x,y) ∈ S then (1:ℕ) else 0
    let D := fun x y (i j : ℕ) => (A x y : ZMod 2) + (A (x+(i:ℕ)*(p:ZMod (p^(a+1)))^a) y : ZMod 2) +
      (A x (y+(j:ℕ)*(q:ZMod (q^(b+1)))^b) : ZMod 2) + (A (x+(i:ℕ)*(p:ZMod (p^(a+1)))^a) (y+(j:ℕ)*(q:ZMod (q^(b+1)))^b) : ZMod 2)
    (∀ x y u v i j k l, D x y i j * D u v k l = D x v i l * D u y k j) →
    (∀ x y, (∑ i : Fin p, ∑ j : Fin q, A (x+i.val*(p:ZMod (p^(a+1)))^a) (y+j.val*(q:ZMod (q^(b+1)))^b)) ≤ 1) →
    False

private lemma factor {p q : ℕ} (M : Fin p → Fin q → ZMod 2)
    (det : ∀ i j k l, M i j*M k l=M i l*M k j) :
    ∃ (a : Fin p → ZMod 2) (b : Fin q → ZMod 2), ∀ i j, M i j=a i*b j := by
  by_cases h : ∀ i j, M i j=0
  · exact ⟨fun _ => 0,fun _ => 0,by simp [h]⟩
  push Not at h
  obtain ⟨k,l,ne⟩ := h
  have one : M k l=1 := (by decide : ∀ x : ZMod 2, x≠0 → x=1) _ ne
  exact ⟨fun i => M i l,fun j => M k j,fun i j => by simpa [one] using det i j k l⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro rank cell energy cart N p q a b _ hp hq p7 lt ha hb eq S T hd sz larger us ut cross
  obtain ⟨e,det⟩ := rank N p q a b hp hq p7 lt ha hb eq S cross
  have B := energy N p q a b hp hq p7 lt ha hb eq S T hd sz larger ut e
  let A := fun x y => if e (x,y) ∈ S then (1:ℕ) else 0
  let X := fun (x : ZMod (p^(a+1))) (i : Fin p) => x+i.val*(p:ZMod (p^(a+1)))^a
  let Y := fun (y : ZMod (q^(b+1))) (j : Fin q) => y+j.val*(q:ZMod (q^(b+1)))^b
  let C := fun x y i j => A (X x i) (Y y j)
  let D := fun x y i j => (A x y : ZMod 2)+(A (X x i) y : ZMod 2)+
    (A x (Y y j) : ZMod 2)+(C x y i j : ZMod 2)
  have f (x : ZMod (p^(a+1))) (y : ZMod (q^(b+1))) :
      let m := ∑ i, ∑ j, C x y i j
      let B' := p*(∑ i, (∑ j, C x y i j)^2) + q*(∑ j, (∑ i, C x y i j)^2)
      (p+q-1)*m + m^2 ≤ B' ∧ ((p+q-1)*m + m^2 = B' → m ≤ 1) := by
    apply cell p q hp hq p7 lt (C x y)
    · intro i j
      unfold C A
      split <;> decide
    obtain ⟨r,s,rep⟩ := factor (D x y) (fun i j k l =>
      det x y x y i.val j.val k.val l.val)
    refine ⟨fun i => -(A x y : ZMod 2)-(A (X x i) y : ZMod 2),r,
      fun j => -(A x (Y y j) : ZMod 2),s,?_⟩
    intro i j
    rw [← rep]
    unfold D
    ring
  obtain ⟨sq,small⟩ := B f
  exact cart N p q a b hp hq p7 lt ha hb eq S sq us e det small

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1


-- Adapted from proofs/arxiv-1804.06328.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H4.R1.H2.R1.H3.R1.H3.R1.H1.lean
namespace Child0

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

theorem result : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := Mixed.solve

end Child0

-- Adapted from proofs/arxiv-1804.06328.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H4.R1.H2.R1.H3.R1.H3.R1.H2.lean
namespace Child1

/-!
# An inequality for binary cells

Proof by Antigravity 62c1c436 in collaboration with Codex 4e1cd5b1 and d6d80914.

Standalone Lean formalization of the elementary cell inequality for
`p × q` binary matrices `A` whose reduction modulo 2 has the form
`A i j ≡ f i + g j + a i * b j (mod 2)` (`7 ≤ p < q` primes):
`(p + q - 1) * m + m ^ 2 ≤ p * ∑ i, r i ^ 2 + q * ∑ j, c j ^ 2`,
with equality only when `m ≤ 1`.
-/

namespace CyclicCellIneq

open Finset

private lemma cauchy_sq_fin {n : ℕ} (v : Fin n → ℕ) :
    (∑ i : Fin n, v i) ^ 2 ≤ n * ∑ i : Fin n, (v i) ^ 2 ∧
      ((∑ i : Fin n, v i) ^ 2 = n * ∑ i : Fin n, (v i) ^ 2 → ∀ i j : Fin n, v i = v j) := by
  have hid :
      2 * ((n : ℤ) * ∑ i : Fin n, (v i : ℤ) ^ 2 - (∑ i : Fin n, (v i : ℤ)) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ((v i : ℤ) - (v j : ℤ)) ^ 2 := by
    have h1 :
        ∑ i : Fin n, ∑ j : Fin n, ((v i : ℤ) - (v j : ℤ)) ^ 2 =
          ∑ i : Fin n, ((n : ℤ) * (v i : ℤ) ^ 2 - 2 * (v i : ℤ) * (∑ j : Fin n, (v j : ℤ)) +
            ∑ j : Fin n, (v j : ℤ) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hexp :
          ∑ j : Fin n, ((v i : ℤ) - (v j : ℤ)) ^ 2 =
            ∑ j : Fin n, ((v i : ℤ) ^ 2 - 2 * (v i : ℤ) * (v j : ℤ) + (v j : ℤ) ^ 2) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ∑ i : Fin n, 2 * (v i : ℤ) = 2 * ∑ i : Fin n, (v i : ℤ) := by
      rw [← Finset.mul_sum]
    rw [h2]
    ring
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((v i : ℤ) - (v j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hleZ : (∑ i : Fin n, (v i : ℤ)) ^ 2 ≤ (n : ℤ) * ∑ i : Fin n, (v i : ℤ) ^ 2 := by linarith
  have hle : (∑ i : Fin n, v i) ^ 2 ≤ n * ∑ i : Fin n, (v i) ^ 2 := by exact_mod_cast hleZ
  refine ⟨hle, fun heq i j => ?_⟩
  have heqZ : (∑ k : Fin n, (v k : ℤ)) ^ 2 = (n : ℤ) * ∑ k : Fin n, (v k : ℤ) ^ 2 := by
    exact_mod_cast heq
  have hsum0 : ∑ a : Fin n, ∑ b : Fin n, ((v a : ℤ) - (v b : ℤ)) ^ 2 = 0 := by linarith
  have ha0 : ∑ b : Fin n, ((v i : ℤ) - (v b : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
  have hab0 : ((v i : ℤ) - (v j : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp ha0 j (Finset.mem_univ j)
  have hsub0 : (v i : ℤ) - (v j : ℤ) = 0 := sq_eq_zero_iff.mp hab0
  omega

private lemma eq_of_zmod2 {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1)
    (h : (x : ZMod 2) = (y : ZMod 2)) : x = y := by
  interval_cases x <;> interval_cases y <;> simp_all

private lemma add_eq_one_of_zmod2 {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1)
    (h : (x : ZMod 2) + (y : ZMod 2) = 1) : x + y = 1 := by
  interval_cases x <;> interval_cases y <;> simp_all

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_eq_one_of_val {x : ZMod 2} (hx : x.val = 1) : x = 1 := by
  fin_cases x
  · exact absurd hx (by decide)
  · rfl

private lemma prime_ge_11 {p q : ℕ} (hq : q.Prime) (hp7 : 7 ≤ p) (hpq : p < q) : 11 ≤ q := by
  by_contra hlt
  have hq_le : q ≤ 10 := by omega
  have hq_ge : 8 ≤ q := by omega
  interval_cases q <;> norm_num at hq

private lemma sum_three_sq_bound {a b c p : ℤ} (hsum : a + b + c = p) :
    p * (p - 3) ≤ 3 * (a * (a - 1) + b * (b - 1) + c * (c - 1)) := by
  subst hsum
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma arith_no_empty_row {p q m : ℤ} (hp7 : 7 ≤ p) (hq11 : 11 ≤ q) (hpq : p < q)
    (hm : m ≤ p + q - 2) :
    3 * m * (p - 1) < q * p * (p - 3) := by
  have h1 : 3 * m * (p - 1) ≤ 3 * (p + q - 2) * (p - 1) := by nlinarith
  by_cases hp8 : 8 ≤ p
  · have hcoef : 19 ≤ p * p - 6 * p + 3 := by nlinarith
    have hq_ge : p + 1 ≤ q := by omega
    have h2 : (p + 1) * (p * p - 6 * p + 3) ≤ q * (p * p - 6 * p + 3) := by nlinarith
    have h3 : 3 * (p - 2) * (p - 1) < (p + 1) * (p * p - 6 * p + 3) := by
      have hdiff : (p + 1) * (p * p - 6 * p + 3) - 3 * (p - 2) * (p - 1) =
          p * p * (p - 8) + 6 * p - 3 := by ring
      have hnn : 0 ≤ p * p * (p - 8) := by nlinarith
      linarith
    linarith
  · have hp_eq : p = 7 := by omega
    subst hp_eq
    nlinarith

private lemma arith_no_empty_col {p q m : ℤ} (hp7 : 7 ≤ p) (hq11 : 11 ≤ q)
    (hm : m ≤ p + q - 2) :
    2 * m * (q - 1) < p * q * (q - 2) := by
  have h1 : 2 * m * (q - 1) ≤ 2 * (p + q - 2) * (q - 1) := by nlinarith
  have hcoef : 0 < q * (p - 2) - 2 * (2 * p - 3) := by nlinarith
  have hdiff : p * q * (q - 2) - 2 * (p + q - 2) * (q - 1) =
      q * (q * (p - 2) - 2 * (2 * p - 3)) + 2 * (p - 2) := by ring
  nlinarith

private lemma arith_rect {p q r0 c0 : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hr : r0 < p) (hc : c0 < q) :
    (p + q - 1) * (r0 * c0) + (r0 * c0) ^ 2 ≤ p * (r0 * c0 ^ 2) + q * (c0 * r0 ^ 2) ∧
      ((p + q - 1) * (r0 * c0) + (r0 * c0) ^ 2 = p * (r0 * c0 ^ 2) + q * (c0 * r0 ^ 2) →
        r0 * c0 ≤ 1) := by
  by_cases hrc0 : r0 = 0 ∨ c0 = 0
  · rcases hrc0 with rfl | rfl <;> simp
  · push Not at hrc0
    have hdiff :
        ((p * (r0 * c0 ^ 2) + q * (c0 * r0 ^ 2) : ℕ) : ℤ) -
          (((p + q - 1) * (r0 * c0) + (r0 * c0) ^ 2 : ℕ) : ℤ) =
        (r0 : ℤ) * (c0 : ℤ) *
          (((p : ℤ) - (r0 : ℤ)) * ((c0 : ℤ) - 1) +
            ((q : ℤ) - (c0 : ℤ)) * ((r0 : ℤ) - 1) +
            ((r0 : ℤ) - 1) * ((c0 : ℤ) - 1)) := by
      have hpq1 : ((p + q - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - 1 := by omega
      push_cast
      rw [hpq1]
      ring
    have hp_r : 1 ≤ (p : ℤ) - (r0 : ℤ) := by omega
    have hq_c : 1 ≤ (q : ℤ) - (c0 : ℤ) := by omega
    have hr1Z : 0 ≤ (r0 : ℤ) - 1 := by omega
    have hc1Z : 0 ≤ (c0 : ℤ) - 1 := by omega
    have h1 : 0 ≤ ((p : ℤ) - (r0 : ℤ)) * ((c0 : ℤ) - 1) := by nlinarith
    have h2 : 0 ≤ ((q : ℤ) - (c0 : ℤ)) * ((r0 : ℤ) - 1) := by nlinarith
    have h3 : 0 ≤ ((r0 : ℤ) - 1) * ((c0 : ℤ) - 1) := by nlinarith
    have hrc_pos : (0 : ℤ) < (r0 : ℤ) * (c0 : ℤ) := by
      have hr1 : (1 : ℤ) ≤ (r0 : ℤ) := by omega
      have hc1 : (1 : ℤ) ≤ (c0 : ℤ) := by omega
      nlinarith
    have hnn : 0 ≤ ((p * (r0 * c0 ^ 2) + q * (c0 * r0 ^ 2) : ℕ) : ℤ) -
        (((p + q - 1) * (r0 * c0) + (r0 * c0) ^ 2 : ℕ) : ℤ) := by
      rw [hdiff]
      nlinarith
    refine ⟨by omega, fun heq => ?_⟩
    have hzero : (r0 : ℤ) * (c0 : ℤ) *
        (((p : ℤ) - (r0 : ℤ)) * ((c0 : ℤ) - 1) +
          ((q : ℤ) - (c0 : ℤ)) * ((r0 : ℤ) - 1) +
          ((r0 : ℤ) - 1) * ((c0 : ℤ) - 1)) = 0 := by
      rw [← hdiff]
      omega
    have hinner : ((p : ℤ) - (r0 : ℤ)) * ((c0 : ℤ) - 1) +
        ((q : ℤ) - (c0 : ℤ)) * ((r0 : ℤ) - 1) +
        ((r0 : ℤ) - 1) * ((c0 : ℤ) - 1) = 0 := by nlinarith
    have hr_eq1 : r0 = 1 := by nlinarith
    have hc_eq1 : c0 = 1 := by nlinarith
    rw [hr_eq1, hc_eq1]

private lemma sum_sq_sub_self_eq_offdiag {p q : ℕ} (A : Fin p → Fin q → ℕ)
    (hA : ∀ i j, A i j ≤ 1) :
    ∑ j : Fin q, (∑ i : Fin p, (A i j : ℤ)) * ((∑ i : Fin p, (A i j : ℤ)) - 1) =
      ∑ i : Fin p, ∑ i' : Fin p,
        if i = i' then (0 : ℤ) else ∑ j : Fin q, (A i j : ℤ) * (A i' j : ℤ) := by
  have hsq : ∀ i j, (A i j : ℤ) * (A i j : ℤ) = (A i j : ℤ) := by
    intro i j
    have h := hA i j
    interval_cases A i j <;> norm_num
  have h1 : ∀ j : Fin q,
      (∑ i : Fin p, (A i j : ℤ)) * ((∑ i : Fin p, (A i j : ℤ)) - 1) =
        ∑ i : Fin p, ∑ i' : Fin p,
          if i = i' then (0 : ℤ) else (A i j : ℤ) * (A i' j : ℤ) := by
    intro j
    rw [mul_sub, mul_one, Finset.sum_mul]
    have hlhs :
        (∑ i : Fin p, (A i j : ℤ) * ∑ i' : Fin p, (A i' j : ℤ)) - ∑ i : Fin p, (A i j : ℤ) =
          ∑ i : Fin p, ((∑ i' : Fin p, (A i j : ℤ) * (A i' j : ℤ)) - (A i j : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hlhs]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit :
        ∑ i' : Fin p, (A i j : ℤ) * (A i' j : ℤ) =
          (A i j : ℤ) * (A i j : ℤ) +
            ∑ i' : Fin p, if i = i' then (0 : ℤ) else (A i j : ℤ) * (A i' j : ℤ) := by
      have hite :
          ∑ i' : Fin p, (A i j : ℤ) * (A i' j : ℤ) =
            ∑ i' : Fin p, ((if i = i' then (A i j : ℤ) * (A i' j : ℤ) else 0) +
              (if i = i' then 0 else (A i j : ℤ) * (A i' j : ℤ))) := by
        refine Finset.sum_congr rfl fun i' _ => by split_ifs <;> ring
      rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp
    rw [hsplit, hsq i j]
    ring
  calc
    ∑ j : Fin q, (∑ i : Fin p, (A i j : ℤ)) * ((∑ i : Fin p, (A i j : ℤ)) - 1)
        = ∑ j : Fin q, ∑ i : Fin p, ∑ i' : Fin p,
            if i = i' then (0 : ℤ) else (A i j : ℤ) * (A i' j : ℤ) :=
          Finset.sum_congr rfl fun j _ => h1 j
    _ = ∑ i : Fin p, ∑ j : Fin q, ∑ i' : Fin p,
          if i = i' then (0 : ℤ) else (A i j : ℤ) * (A i' j : ℤ) := Finset.sum_comm
    _ = ∑ i : Fin p, ∑ i' : Fin p, ∑ j : Fin q,
          if i = i' then (0 : ℤ) else (A i j : ℤ) * (A i' j : ℤ) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin p, ∑ i' : Fin p,
          if i = i' then (0 : ℤ) else ∑ j : Fin q, (A i j : ℤ) * (A i' j : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
          split_ifs <;> simp

private lemma offdiag_lower_of_partition {p q k : ℕ} (A : Fin p → Fin q → ℕ)
    (hA : ∀ i j, A i j ≤ 1)
    (hpos : ∀ i : Fin p, 0 < ∑ j : Fin q, A i j)
    (cls : Fin p → Fin k)
    (hsame : ∀ i i' : Fin p, cls i = cls i' → ∀ j : Fin q, A i j = A i' j) :
    ∑ t : Fin k,
      ((Finset.univ.filter fun i : Fin p => cls i = t).card : ℤ) *
        (((Finset.univ.filter fun i : Fin p => cls i = t).card : ℤ) - 1) ≤
      ∑ j : Fin q, (∑ i : Fin p, (A i j : ℤ)) * ((∑ i : Fin p, (A i j : ℤ)) - 1) := by
  rw [sum_sq_sub_self_eq_offdiag A hA]
  have hsq : ∀ i j, (A i j : ℤ) * (A i j : ℤ) = (A i j : ℤ) := by
    intro i j
    have h := hA i j
    interval_cases A i j <;> norm_num
  have hge :
      ∑ i : Fin p, ∑ i' : Fin p,
        (if i ≠ i' ∧ cls i = cls i' then (1 : ℤ) else 0) ≤
      ∑ i : Fin p, ∑ i' : Fin p,
        if i = i' then (0 : ℤ) else ∑ j : Fin q, (A i j : ℤ) * (A i' j : ℤ) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
    by_cases heq : i = i'
    · simp [heq]
    · rw [if_neg heq]
      by_cases hcls : cls i = cls i'
      · rw [if_pos ⟨heq, hcls⟩]
        have hsum : ∑ j : Fin q, (A i j : ℤ) * (A i' j : ℤ) = ∑ j : Fin q, (A i j : ℤ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hsame i i' hcls j, hsq i j]
        rw [hsum]
        have hi : (1 : ℕ) ≤ ∑ j : Fin q, A i j := hpos i
        exact_mod_cast hi
      · rw [if_neg (fun h => hcls h.2)]
        exact Finset.sum_nonneg fun j _ => by positivity
  have heval :
      ∑ i : Fin p, ∑ i' : Fin p, (if i ≠ i' ∧ cls i = cls i' then (1 : ℤ) else 0) =
        ∑ t : Fin k,
          ((Finset.univ.filter fun i : Fin p => cls i = t).card : ℤ) *
            (((Finset.univ.filter fun i : Fin p => cls i = t).card : ℤ) - 1) := by
    have hinner : ∀ i : Fin p,
        ∑ i' : Fin p, (if i ≠ i' ∧ cls i = cls i' then (1 : ℤ) else 0) =
          ((Finset.univ.filter fun i' : Fin p => cls i' = cls i).card : ℤ) - 1 := by
      intro i
      have h1 :
          ∑ i' : Fin p, (if i ≠ i' ∧ cls i = cls i' then (1 : ℤ) else 0) + 1 =
            ∑ i' : Fin p, (if cls i' = cls i then (1 : ℤ) else 0) := by
        have h2 :
            ∑ i' : Fin p, (if cls i' = cls i then (1 : ℤ) else 0) =
              ∑ i' : Fin p, ((if i = i' then (1 : ℤ) else 0) +
                (if i ≠ i' ∧ cls i = cls i' then (1 : ℤ) else 0)) := by
          refine Finset.sum_congr rfl fun i' _ => ?_
          by_cases h : i = i'
          · subst h; simp
          · simp [h, eq_comm]
        rw [h2, Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp [add_comm]
      have hcard :
          ∑ i' : Fin p, (if cls i' = cls i then (1 : ℤ) else 0) =
            ((Finset.univ.filter fun i' : Fin p => cls i' = cls i).card : ℤ) := by
        rw [Finset.sum_boole]
      linarith
    calc
      ∑ i : Fin p, ∑ i' : Fin p, (if i ≠ i' ∧ cls i = cls i' then (1 : ℤ) else 0)
          = ∑ i : Fin p, (((Finset.univ.filter fun i' : Fin p => cls i' = cls i).card : ℤ) - 1) :=
            Finset.sum_congr rfl fun i _ => hinner i
      _ = ∑ t : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin p => cls i = t),
            (((Finset.univ.filter fun i' : Fin p => cls i' = cls i).card : ℤ) - 1) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)]
      _ = ∑ t : Fin k,
            ((Finset.univ.filter fun i : Fin p => cls i = t).card : ℤ) *
              (((Finset.univ.filter fun i : Fin p => cls i = t).card : ℤ) - 1) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            have hc :
                ∑ i ∈ Finset.univ.filter (fun i : Fin p => cls i = t),
                  (((Finset.univ.filter fun i' : Fin p => cls i' = cls i).card : ℤ) - 1) =
                ∑ _i ∈ Finset.univ.filter (fun i : Fin p => cls i = t),
                  (((Finset.univ.filter fun i' : Fin p => cls i' = t).card : ℤ) - 1) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [(Finset.mem_filter.mp hi).2]
            rw [hc, Finset.sum_const, nsmul_eq_mul]
  linarith

theorem cell_inequality :
    ∀ (p q : ℕ), p.Prime → q.Prime → 7 ≤ p → p < q →
      ∀ A : Fin p → Fin q → ℕ, (∀ i j, A i j ≤ 1) →
      (∃ (f a : Fin p → ZMod 2) (g b : Fin q → ZMod 2),
        ∀ i j, (A i j : ZMod 2) = f i + g j + a i * b j) →
      let m := ∑ i, ∑ j, A i j
      let B := p * (∑ i, (∑ j, A i j) ^ 2) + q * (∑ j, (∑ i, A i j) ^ 2)
      (p + q - 1) * m + m ^ 2 ≤ B ∧ ((p + q - 1) * m + m ^ 2 = B → m ≤ 1) := by
  intro p q hp hq hp7 hpq A hA ⟨f, a, g, b, hrank⟩
  dsimp only
  set r : Fin p → ℕ := fun i => ∑ j : Fin q, A i j
  set c : Fin q → ℕ := fun j => ∑ i : Fin p, A i j
  set m : ℕ := ∑ i : Fin p, r i
  set B : ℕ := p * (∑ i : Fin p, (r i) ^ 2) + q * (∑ j : Fin q, (c j) ^ 2)
  have hmc : ∑ j : Fin q, c j = m := Finset.sum_comm
  have hq11 : 11 ≤ q := prime_ge_11 hq hp7 hpq
  have hp_case : p = 7 ∨ 8 ≤ p := by omega
  obtain ⟨hcr_le, hcr_eq⟩ := cauchy_sq_fin r
  obtain ⟨hcc_le, hcc_eq⟩ := cauchy_sq_fin c
  change m ^ 2 ≤ p * ∑ i : Fin p, (r i) ^ 2 at hcr_le
  rw [hmc] at hcc_le hcc_eq
  -- Case 1: m ≥ p + q - 1
  by_cases hm_big : p + q - 1 ≤ m
  · have hle : (p + q - 1) * m + m ^ 2 ≤ B := by
      have h1 : (p + q - 1) * m ≤ m ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right m hm_big
      omega
    refine ⟨hle, fun heq => ?_⟩
    exfalso
    have h1 : (p + q - 1) * m ≤ m ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right m hm_big
    have hm_eq : m = p + q - 1 := by
      have hmul : (p + q - 1) * m = m ^ 2 := by omega
      have hm_pos : 0 < m := by omega
      nlinarith
    have hcc_strict : m ^ 2 = q * ∑ j : Fin q, (c j) ^ 2 := by omega
    have hall_c := hcc_eq hcc_strict
    have hq_dvd : q ∣ m := by
      have hj0 : Fin q := ⟨0, by omega⟩
      have hsum_c : m = q * c hj0 := by
        rw [← hmc]
        calc
          ∑ j : Fin q, c j = ∑ _j : Fin q, c hj0 :=
            Finset.sum_congr rfl fun j _ => hall_c j hj0
          _ = q * c hj0 := by simp
      exact ⟨c hj0, hsum_c⟩
    have hq_dvd_pm1 : q ∣ p - 1 := by
      rw [hm_eq] at hq_dvd
      have hsplit : p + q - 1 = (p - 1) + q := by omega
      rw [hsplit] at hq_dvd
      exact (Nat.dvd_add_left (dvd_refl q)).mp hq_dvd
    have hle_pq : q ≤ p - 1 := Nat.le_of_dvd (by omega) hq_dvd_pm1
    omega
  -- Case 2: m ≤ p + q - 2
  have hm_small : m ≤ p + q - 2 := by omega
  have hB_diffZ :
      (B : ℤ) - ((((p + q - 1) * m + m ^ 2 : ℕ) : ℤ)) =
        (p : ℤ) * (∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1)) +
          (q : ℤ) * (∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1)) -
          (m : ℤ) * ((m : ℤ) - 1) := by
    have hr_sumZ : ∑ i : Fin p, (r i : ℤ) = (m : ℤ) := by exact_mod_cast (rfl : ∑ i, r i = m)
    have hc_sumZ : ∑ j : Fin q, (c j : ℤ) = (m : ℤ) := by exact_mod_cast hmc
    have hr_exp :
        ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1) =
          (∑ i : Fin p, (r i : ℤ) ^ 2) - (m : ℤ) := by
      calc
        ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1)
            = ∑ i : Fin p, ((r i : ℤ) ^ 2 - (r i : ℤ)) :=
              Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin p, (r i : ℤ) ^ 2) - (m : ℤ) := by
              rw [Finset.sum_sub_distrib, hr_sumZ]
    have hc_exp :
        ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1) =
          (∑ j : Fin q, (c j : ℤ) ^ 2) - (m : ℤ) := by
      calc
        ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1)
            = ∑ j : Fin q, ((c j : ℤ) ^ 2 - (c j : ℤ)) :=
              Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : Fin q, (c j : ℤ) ^ 2) - (m : ℤ) := by
              rw [Finset.sum_sub_distrib, hc_sumZ]
    have hB_Z : (B : ℤ) = (p : ℤ) * (∑ i : Fin p, (r i : ℤ) ^ 2) +
        (q : ℤ) * (∑ j : Fin q, (c j : ℤ) ^ 2) := by
      dsimp [B]
      push_cast
      rfl
    have hpq1 : ((p + q - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - 1 := by omega
    rw [hr_exp, hc_exp, hB_Z]
    push_cast
    rw [hpq1]
    ring
  -- Subcase 2a: no empty row
  by_cases hno_empty_row : ∀ i : Fin p, 0 < r i
  · -- Four row types indexed by Fin 4: 2 * (f i).val + (a i).val
    let rowType : Fin p → Fin 4 := fun i =>
      ⟨2 * (f i).val + (a i).val, by have := (f i).val_lt; have := (a i).val_lt; omega⟩
    have hrow_same : ∀ i i' : Fin p, rowType i = rowType i' → ∀ j : Fin q, A i j = A i' j := by
      intro i i' htype j
      have hv : 2 * (f i).val + (a i).val = 2 * (f i').val + (a i').val :=
        congrArg Fin.val htype
      have hf_eq : f i = f i' := by
        apply ZMod.val_injective 2
        have := (f i).val_lt; have := (f i').val_lt; have := (a i).val_lt; have := (a i').val_lt
        omega
      have ha_eq : a i = a i' := by
        apply ZMod.val_injective 2
        have := (f i).val_lt; have := (f i').val_lt; have := (a i).val_lt; have := (a i').val_lt
        omega
      exact eq_of_zmod2 (hA i j) (hA i' j) (by rw [hrank i j, hrank i' j, hf_eq, ha_eq])
    -- Not all 4 row types can be populated since m <= p + q - 2 < 2 * q
    have hmiss : ∃ t0 : Fin 4, ∀ i : Fin p, rowType i ≠ t0 := by
      by_contra hall
      push Not at hall
      obtain ⟨i0, hi0⟩ := hall 0
      obtain ⟨i1, hi1⟩ := hall 1
      obtain ⟨i2, hi2⟩ := hall 2
      obtain ⟨i3, hi3⟩ := hall 3
      have hpair02 : r i0 + r i2 = q := by
        have h0 : f i0 = 0 ∧ a i0 = 0 := by
          have hv : 2 * (f i0).val + (a i0).val = 0 := congrArg Fin.val hi0
          have := (f i0).val_lt; have := (a i0).val_lt
          exact ⟨(ZMod.val_eq_zero _).mp (by omega), (ZMod.val_eq_zero _).mp (by omega)⟩
        have h2 : f i2 = 1 ∧ a i2 = 0 := by
          have hv : 2 * (f i2).val + (a i2).val = 2 := congrArg Fin.val hi2
          have := (f i2).val_lt; have := (a i2).val_lt
          exact ⟨zmod2_eq_one_of_val (by omega), (ZMod.val_eq_zero _).mp (by omega)⟩
        dsimp [r]
        rw [← Finset.sum_add_distrib]
        calc
          ∑ j : Fin q, (A i0 j + A i2 j) = ∑ _j : Fin q, 1 := by
            refine Finset.sum_congr rfl fun j _ => add_eq_one_of_zmod2 (hA i0 j) (hA i2 j) ?_
            rw [hrank i0 j, hrank i2 j, h0.1, h0.2, h2.1, h2.2]
            calc
              (0 + g j + 0 * b j) + (1 + g j + 0 * b j) = 1 + (g j + g j) := by ring
              _ = 1 := by rw [zmod2_add_self, add_zero]
          _ = q := by simp
      have hpair13 : r i1 + r i3 = q := by
        have h1 : f i1 = 0 ∧ a i1 = 1 := by
          have hv : 2 * (f i1).val + (a i1).val = 1 := congrArg Fin.val hi1
          have := (f i1).val_lt; have := (a i1).val_lt
          exact ⟨(ZMod.val_eq_zero _).mp (by omega), zmod2_eq_one_of_val (by omega)⟩
        have h3 : f i3 = 1 ∧ a i3 = 1 := by
          have hv : 2 * (f i3).val + (a i3).val = 3 := congrArg Fin.val hi3
          have := (f i3).val_lt; have := (a i3).val_lt
          exact ⟨zmod2_eq_one_of_val (by omega), zmod2_eq_one_of_val (by omega)⟩
        dsimp [r]
        rw [← Finset.sum_add_distrib]
        calc
          ∑ j : Fin q, (A i1 j + A i3 j) = ∑ _j : Fin q, 1 := by
            refine Finset.sum_congr rfl fun j _ => add_eq_one_of_zmod2 (hA i1 j) (hA i3 j) ?_
            rw [hrank i1 j, hrank i3 j, h1.1, h1.2, h3.1, h3.2]
            calc
              (0 + g j + 1 * b j) + (1 + g j + 1 * b j) = 1 + ((g j + b j) + (g j + b j)) := by
                ring
              _ = 1 := by rw [zmod2_add_self, add_zero]
          _ = q := by simp
      have hne : ({i0, i1, i2, i3} : Finset (Fin p)).card = 4 := by
        have h01 : i0 ≠ i1 := fun h => by rw [h, hi1] at hi0; exact absurd hi0 (by decide)
        have h02 : i0 ≠ i2 := fun h => by rw [h, hi2] at hi0; exact absurd hi0 (by decide)
        have h03 : i0 ≠ i3 := fun h => by rw [h, hi3] at hi0; exact absurd hi0 (by decide)
        have h12 : i1 ≠ i2 := fun h => by rw [h, hi2] at hi1; exact absurd hi1 (by decide)
        have h13 : i1 ≠ i3 := fun h => by rw [h, hi3] at hi1; exact absurd hi1 (by decide)
        have h23 : i2 ≠ i3 := fun h => by rw [h, hi3] at hi2; exact absurd hi2 (by decide)
        simp [h01, h02, h03, h12, h13, h23]
      have hsub : ∑ i ∈ ({i0, i1, i2, i3} : Finset (Fin p)), r i ≤ m :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hsum4 : ∑ i ∈ ({i0, i1, i2, i3} : Finset (Fin p)), r i = r i0 + r i1 + r i2 + r i3 := by
        have h01 : i0 ≠ i1 := fun h => by rw [h, hi1] at hi0; exact absurd hi0 (by decide)
        have h02 : i0 ≠ i2 := fun h => by rw [h, hi2] at hi0; exact absurd hi0 (by decide)
        have h03 : i0 ≠ i3 := fun h => by rw [h, hi3] at hi0; exact absurd hi0 (by decide)
        have h12 : i1 ≠ i2 := fun h => by rw [h, hi2] at hi1; exact absurd hi1 (by decide)
        have h13 : i1 ≠ i3 := fun h => by rw [h, hi3] at hi1; exact absurd hi1 (by decide)
        have h23 : i2 ≠ i3 := fun h => by rw [h, hi3] at hi2; exact absurd hi2 (by decide)
        rw [Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
        ring
      omega
    obtain ⟨t0, ht0⟩ := hmiss
    have hlow := offdiag_lower_of_partition A hA hno_empty_row rowType hrow_same
    set cnt : Fin 4 → ℕ := fun t => (Finset.univ.filter fun i : Fin p => rowType i = t).card
    have hcnt0 : cnt t0 = 0 := by
      dsimp [cnt]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      exact ht0 i
    have hcnt_sum : ∑ t : Fin 4, cnt t = p := by
      have h := Finset.card_eq_sum_card_fiberwise (f := rowType) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa [cnt] using h.symm
    have h3cs : (p : ℤ) * ((p : ℤ) - 3) ≤ 3 * ∑ t : Fin 4, (cnt t : ℤ) * ((cnt t : ℤ) - 1) := by
      have hsum4 : (cnt 0 : ℤ) + (cnt 1 : ℤ) + (cnt 2 : ℤ) + (cnt 3 : ℤ) = (p : ℤ) := by
        have : cnt 0 + cnt 1 + cnt 2 + cnt 3 = p := by
          simpa [Fin.sum_univ_four] using hcnt_sum
        exact_mod_cast this
      have hsq_exp :
          ∑ t : Fin 4, (cnt t : ℤ) * ((cnt t : ℤ) - 1) =
            (cnt 0 : ℤ) * ((cnt 0 : ℤ) - 1) + (cnt 1 : ℤ) * ((cnt 1 : ℤ) - 1) +
              (cnt 2 : ℤ) * ((cnt 2 : ℤ) - 1) + (cnt 3 : ℤ) * ((cnt 3 : ℤ) - 1) := by
        simp [Fin.sum_univ_four]
      rw [hsq_exp]
      have h0 : cnt 0 = 0 ∨ cnt 1 = 0 ∨ cnt 2 = 0 ∨ cnt 3 = 0 := by
        fin_cases t0
        · exact Or.inl hcnt0
        · exact Or.inr (Or.inl hcnt0)
        · exact Or.inr (Or.inr (Or.inl hcnt0))
        · exact Or.inr (Or.inr (Or.inr hcnt0))
      rcases h0 with h | h | h | h
      · have hZ : (cnt 0 : ℤ) = 0 := by exact_mod_cast h
        rw [hZ] at hsum4 ⊢
        simpa using sum_three_sq_bound (by linarith : (cnt 1 : ℤ) + (cnt 2 : ℤ) + (cnt 3 : ℤ) = (p : ℤ))
      · have hZ : (cnt 1 : ℤ) = 0 := by exact_mod_cast h
        rw [hZ] at hsum4 ⊢
        simpa using sum_three_sq_bound (by linarith : (cnt 0 : ℤ) + (cnt 2 : ℤ) + (cnt 3 : ℤ) = (p : ℤ))
      · have hZ : (cnt 2 : ℤ) = 0 := by exact_mod_cast h
        rw [hZ] at hsum4 ⊢
        simpa using sum_three_sq_bound (by linarith : (cnt 0 : ℤ) + (cnt 1 : ℤ) + (cnt 3 : ℤ) = (p : ℤ))
      · have hZ : (cnt 3 : ℤ) = 0 := by exact_mod_cast h
        rw [hZ] at hsum4 ⊢
        simpa using sum_three_sq_bound (by linarith : (cnt 0 : ℤ) + (cnt 1 : ℤ) + (cnt 2 : ℤ) = (p : ℤ))
    have hcs_r : (m : ℤ) * ((m : ℤ) - (p : ℤ)) ≤
        (p : ℤ) * ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1) := by
      have hr_sumZ : ∑ i : Fin p, (r i : ℤ) = (m : ℤ) := by exact_mod_cast (rfl : ∑ i, r i = m)
      have hr_exp :
          ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1) = (∑ i : Fin p, (r i : ℤ) ^ 2) - (m : ℤ) := by
        calc
          ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1)
              = ∑ i : Fin p, ((r i : ℤ) ^ 2 - (r i : ℤ)) :=
                Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i : Fin p, (r i : ℤ) ^ 2) - (m : ℤ) := by
                rw [Finset.sum_sub_distrib, hr_sumZ]
      have hcrZ : (m : ℤ) ^ 2 ≤ (p : ℤ) * ∑ i : Fin p, (r i : ℤ) ^ 2 := by exact_mod_cast hcr_le
      rw [hr_exp]
      linarith
    have hlow_q : (q : ℤ) * (p : ℤ) * ((p : ℤ) - 3) ≤
        3 * ((q : ℤ) * ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1)) := by
      have hlow' : ∑ t : Fin 4, (cnt t : ℤ) * ((cnt t : ℤ) - 1) ≤
          ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1) := by
        have hcZ : ∀ j : Fin q, (c j : ℤ) = ∑ i : Fin p, (A i j : ℤ) := fun j => by
          simp [c]
        simpa [cnt, hcZ] using hlow
      have h1 : (p : ℤ) * ((p : ℤ) - 3) ≤
          3 * ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1) := by linarith
      have hqnn : (0 : ℤ) ≤ (q : ℤ) := by positivity
      nlinarith
    have hstrictZ : 0 < (B : ℤ) - (((p + q - 1) * m + m ^ 2 : ℕ) : ℤ) := by
      rw [hB_diffZ]
      have hkey : 3 * (m : ℤ) * ((p : ℤ) - 1) < (q : ℤ) * (p : ℤ) * ((p : ℤ) - 3) :=
        arith_no_empty_row (by omega) (by omega) (by omega) (by omega)
      linarith
    have hstrict : (p + q - 1) * m + m ^ 2 < B := by omega
    exact ⟨le_of_lt hstrict, fun heq => absurd heq (ne_of_lt hstrict)⟩
  -- Now there is an empty row i0
  push Not at hno_empty_row
  obtain ⟨i0, hi0_le⟩ := hno_empty_row
  have hi0_zero : ∀ j : Fin q, A i0 j = 0 := by
    have h0 : ∑ j : Fin q, A i0 j = 0 := by
      have : r i0 = 0 := Nat.eq_zero_of_le_zero hi0_le
      exact this
    exact fun j => (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
  -- Subcase 2b: empty row i0, no empty column
  by_cases hno_empty_col : ∀ j : Fin q, 0 < c j
  · let colType : Fin q → Fin 2 := fun j => ⟨(b j).val, (b j).val_lt⟩
    have hcol_same : ∀ j j' : Fin q, colType j = colType j' → ∀ i : Fin p, A i j = A i j' := by
      intro j j' htype i
      have hb_eq : b j = b j' := ZMod.val_injective 2 (congrArg Fin.val htype)
      have hg_eq : g j = g j' := by
        have h0j := hrank i0 j
        have h0j' := hrank i0 j'
        rw [hi0_zero j, Nat.cast_zero] at h0j
        rw [hi0_zero j', Nat.cast_zero] at h0j'
        rw [hb_eq] at h0j
        have : f i0 + g j + a i0 * b j' = f i0 + g j' + a i0 * b j' := h0j.symm.trans h0j'
        exact add_left_cancel (add_right_cancel this)
      exact eq_of_zmod2 (hA i j) (hA i j') (by rw [hrank i j, hrank i j', hg_eq, hb_eq])
    -- Apply offdiag_lower_of_partition to transpose A^T
    have hlow := offdiag_lower_of_partition (fun j i => A i j) (fun j i => hA i j)
      hno_empty_col colType hcol_same
    set cnt : Fin 2 → ℕ := fun t => (Finset.univ.filter fun j : Fin q => colType j = t).card
    have hcnt_sum : cnt 0 + cnt 1 = q := by
      have h := Finset.card_eq_sum_card_fiberwise (f := colType) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa [cnt, Fin.sum_univ_two] using h.symm
    have h2cs : (q : ℤ) * ((q : ℤ) - 2) ≤
        2 * ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1) := by
      have hsum2 : (cnt 0 : ℤ) + (cnt 1 : ℤ) = (q : ℤ) := by exact_mod_cast hcnt_sum
      have hrZ : ∀ i : Fin p, (r i : ℤ) = ∑ j : Fin q, (A i j : ℤ) := fun i => by simp [r]
      have hlow2 : (cnt 0 : ℤ) * ((cnt 0 : ℤ) - 1) + (cnt 1 : ℤ) * ((cnt 1 : ℤ) - 1) ≤
          ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1) := by
        simpa [cnt, hrZ, Fin.sum_univ_two] using hlow
      have hsq2 : (q : ℤ) * ((q : ℤ) - 2) ≤
          2 * ((cnt 0 : ℤ) * ((cnt 0 : ℤ) - 1) + (cnt 1 : ℤ) * ((cnt 1 : ℤ) - 1)) := by
        nlinarith [sq_nonneg ((cnt 0 : ℤ) - (cnt 1 : ℤ))]
      linarith
    have hcs_c : (m : ℤ) * ((m : ℤ) - (q : ℤ)) ≤
        (q : ℤ) * ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1) := by
      have hc_sumZ : ∑ j : Fin q, (c j : ℤ) = (m : ℤ) := by exact_mod_cast hmc
      have hc_exp :
          ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1) = (∑ j : Fin q, (c j : ℤ) ^ 2) - (m : ℤ) := by
        calc
          ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1)
              = ∑ j : Fin q, ((c j : ℤ) ^ 2 - (c j : ℤ)) :=
                Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ j : Fin q, (c j : ℤ) ^ 2) - (m : ℤ) := by
                rw [Finset.sum_sub_distrib, hc_sumZ]
      have hccZ : (m : ℤ) ^ 2 ≤ (q : ℤ) * ∑ j : Fin q, (c j : ℤ) ^ 2 := by exact_mod_cast hcc_le
      rw [hc_exp]
      linarith
    have hstrictZ : 0 < (B : ℤ) - (((p + q - 1) * m + m ^ 2 : ℕ) : ℤ) := by
      rw [hB_diffZ]
      have hpnn : (0 : ℤ) ≤ (p : ℤ) := by positivity
      have hlow_p : (p : ℤ) * (q : ℤ) * ((q : ℤ) - 2) ≤
          2 * ((p : ℤ) * ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1)) := by nlinarith
      have hkey : 2 * (m : ℤ) * ((q : ℤ) - 1) < (p : ℤ) * (q : ℤ) * ((q : ℤ) - 2) :=
        arith_no_empty_col (by omega) (by omega) (by omega)
      linarith
    have hstrict : (p + q - 1) * m + m ^ 2 < B := by omega
    exact ⟨le_of_lt hstrict, fun heq => absurd heq (ne_of_lt hstrict)⟩
  -- Subcase 2c: both empty row i0 and empty column j0 -> Cartesian rectangle R × C
  push Not at hno_empty_col
  obtain ⟨j0, hj0_le⟩ := hno_empty_col
  have hj0_zero : ∀ i : Fin p, A i j0 = 0 := by
    have h0 : ∑ i : Fin p, A i j0 = 0 := Nat.eq_zero_of_le_zero hj0_le
    exact fun i => (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
  let R : Finset (Fin p) := Finset.univ.filter fun i : Fin p => a i + a i0 ≠ 0
  let C : Finset (Fin q) := Finset.univ.filter fun j : Fin q => b j + b j0 ≠ 0
  have hrect : ∀ i j, A i j = if i ∈ R ∧ j ∈ C then 1 else 0 := by
    intro i j
    have hmod : (A i j : ZMod 2) = (a i + a i0) * (b j + b j0) := by
      have h1 := hrank i j
      have h2 := hrank i0 j
      have h3 := hrank i j0
      have h4 := hrank i0 j0
      rw [hi0_zero j, Nat.cast_zero] at h2
      rw [hj0_zero i, Nat.cast_zero] at h3
      rw [hi0_zero j0, Nat.cast_zero] at h4
      have h2x : ∀ x : ZMod 2, x + x = 0 := zmod2_add_self
      have hsum :
          (A i j : ZMod 2) =
            (f i + g j + a i * b j) + (f i0 + g j + a i0 * b j) +
              (f i + g j0 + a i * b j0) + (f i0 + g j0 + a i0 * b j0) := by
        rw [← h1, ← h2, ← h3, ← h4]
        ring
      rw [hsum]
      calc
        (f i + g j + a i * b j) + (f i0 + g j + a i0 * b j) +
            (f i + g j0 + a i * b j0) + (f i0 + g j0 + a i0 * b j0)
            = (a i + a i0) * (b j + b j0) + (f i + f i) + (f i0 + f i0) +
                (g j + g j) + (g j0 + g j0) := by ring
        _ = (a i + a i0) * (b j + b j0) := by
              rw [h2x (f i), h2x (f i0), h2x (g j), h2x (g j0)]
              ring
    have hz1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := fun x hx => by
      fin_cases x
      · exact absurd rfl hx
      · rfl
    split_ifs with hmem
    · have ha1 : a i + a i0 = 1 := hz1 _ (Finset.mem_filter.mp hmem.1).2
      have hb1 : b j + b j0 = 1 := hz1 _ (Finset.mem_filter.mp hmem.2).2
      rw [ha1, hb1, mul_one] at hmod
      exact eq_of_zmod2 (hA i j) (le_refl 1) (by simpa using hmod)
    · have hprod0 : (a i + a i0) * (b j + b j0) = 0 := by
        by_cases ha0 : a i + a i0 = 0
        · rw [ha0, zero_mul]
        · have hb0 : b j + b j0 = 0 := by
            by_contra hbn
            exact hmem ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha0⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbn⟩⟩
          rw [hb0, mul_zero]
      rw [hprod0] at hmod
      exact eq_of_zmod2 (hA i j) (Nat.zero_le 1) (by simpa using hmod)
  have hi0_not : i0 ∉ R := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact zmod2_add_self (a i0)
  have hj0_not : j0 ∉ C := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact zmod2_add_self (b j0)
  have hR_lt : R.card < p := by
    have hsub : R ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ R, fun h => hi0_not (h ▸ Finset.mem_univ i0)⟩
    simpa using Finset.card_lt_card hsub
  have hC_lt : C.card < q := by
    have hsub : C ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ C, fun h => hj0_not (h ▸ Finset.mem_univ j0)⟩
    simpa using Finset.card_lt_card hsub
  have hr_val : ∀ i, r i = if i ∈ R then C.card else 0 := by
    intro i
    dsimp [r]
    simp_rw [hrect]
    split_ifs with hi
    · simp [hi]
    · simp [hi]
  have hc_val : ∀ j, c j = if j ∈ C then R.card else 0 := by
    intro j
    dsimp [c]
    simp_rw [hrect]
    split_ifs with hj
    · simp [hj]
    · simp [hj]
  have hm_val : m = R.card * C.card := by
    dsimp [m]
    simp_rw [hr_val]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  have hsr_val : ∑ i : Fin p, (r i) ^ 2 = R.card * C.card ^ 2 := by
    simp_rw [hr_val]
    have hite : ∀ i : Fin p, (if i ∈ R then C.card else 0) ^ 2 = if i ∈ R then C.card ^ 2 else 0 := by
      intro i; split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  have hsc_val : ∑ j : Fin q, (c j) ^ 2 = C.card * R.card ^ 2 := by
    simp_rw [hc_val]
    have hite : ∀ j : Fin q, (if j ∈ C then R.card else 0) ^ 2 = if j ∈ C then R.card ^ 2 else 0 := by
      intro j; split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  have hB_val : B = p * (R.card * C.card ^ 2) + q * (C.card * R.card ^ 2) := by
    dsimp [B]
    rw [hsr_val, hsc_val]
  rw [hm_val, hB_val]
  exact arith_rect (by omega) (by omega) hR_lt hC_lt

end CyclicCellIneq

theorem result : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := CyclicCellIneq.cell_inequality

end Child1

-- Adapted from proofs/arxiv-1804.06328.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H4.R1.H2.R1.H3.R1.H3.R1.H3.lean
namespace Child2

/-!
# Summing cell energies

Proof by Antigravity 62c1c436 in collaboration with Codex 4e1cd5b1 and d6d80914.

Standalone Lean formalization of the cell energy summation and equality argument
for two-prime cyclic formal duality (`N = p ^ (a + 1) * q ^ (b + 1)`).
Summing the cell inequalities over all base coordinates `(x, y)` in
`ZMod (p ^ (a + 1)) × ZMod (q ^ (b + 1))` and evaluating the primitive Fourier
energy via inclusion-exclusion gives `S.card * S.card = N` and forces every
`p × q` cell to have at most one element of `S`.
-/

namespace CyclicCellEnergy

open Finset OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma chi_mul_eq_chi_one {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = chi N 1 (y * x) := by
  have h1 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = x * y := by
    simp [Nat.cast_mul]
  have h2 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = (y * x) * 1 := by
    simp [Nat.cast_mul, mul_comm]
  rw [chi_eq_exp_of_intCast y x _ h1, chi_eq_exp_of_intCast 1 (y * x) _ h2]

private lemma chi_eq_one_iff {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = 1 ↔ y * x = 0 := by
  constructor
  · intro h
    by_contra hne
    exact chi_one_ne_one hne (by rw [← chi_mul_eq_chi_one]; exact h)
  · intro h
    rw [chi_mul_eq_chi_one, h, chi_zero_right]

private lemma nu_neg {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (w : ZMod N) :
    nu S (-w) = nu S w := by
  unfold nu
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
    calc
      w = -(-w) := (neg_neg w).symm
      _ = -(p.1 - p.2) := by rw [hp.2]
      _ = p.2 - p.1 := neg_sub p.1 p.2
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩, rfl⟩
    calc
      -w = -(p.1 - p.2) := by rw [hp.2]
      _ = p.2 - p.1 := neg_sub p.1 p.2

private lemma sum_norm_sq_mul_chi {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (w : ZMod N) :
    ∑ z : ZMod N, ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * chi N z w =
      (N : ℂ) * (nu S w : ℂ) := by
  calc
    ∑ z : ZMod N, ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * chi N z w
        = ∑ z : ZMod N, (∑ x : ZMod N, (nu S x : ℂ) * chi N z x) * chi N z w := by
          refine Finset.sum_congr rfl fun z _ => by rw [norm_sq_sum_chi_eq]
    _ = ∑ z : ZMod N, ∑ x : ZMod N, (nu S x : ℂ) * chi N z (x + w) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by rw [mul_assoc, chi_add_right]
    _ = ∑ x : ZMod N, (nu S x : ℂ) * ∑ z : ZMod N, chi N z (x + w) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ x : ZMod N, (nu S x : ℂ) * (if x + w = 0 then (N : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => by rw [sum_chi_eq]
    _ = (N : ℂ) * (nu S (-w) : ℂ) := by
          have hcond : ∀ x : ZMod N,
              (nu S x : ℂ) * (if x + w = 0 then (N : ℂ) else 0) =
                if x = -w then (nu S x : ℂ) * (N : ℂ) else 0 := by
            intro x
            have hiff : x + w = 0 ↔ x = -w := add_eq_zero_iff_eq_neg
            by_cases h : x = -w
            · rw [if_pos h, if_pos (hiff.mpr h)]
            · rw [if_neg h, if_neg (fun h' => h (hiff.mp h')), mul_zero]
          simp_rw [hcond]
          rw [Finset.sum_ite_eq']
          simp [mul_comm]
    _ = (N : ℂ) * (nu S w : ℂ) := by rw [nu_neg]

private lemma sum_chi_prime_gen {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    (g : ZMod N) (hg_ne : g ≠ 0) (hg_ord : p • g = 0) (z : ZMod N) :
    ∑ i : Fin p, chi N z (i.val • g) = if p ∣ z.val then (p : ℂ) else 0 := by
  have hg_dvd : (N / p) ∣ g.val := by
    have h0 : ((p * g.val : ℕ) : ZMod N) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hg_ord]
    have hdvd : N ∣ p * g.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hmul : p * (N / p) = N := Nat.mul_div_cancel' hpN
    have hdvd' : p * (N / p) ∣ p * g.val := hmul.symm ▸ hdvd
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'
  obtain ⟨c, hc⟩ := hg_dvd
  have hdiv_pos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) hp.pos
  have hc_pos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at hc
    exact hg_ne ((ZMod.val_eq_zero g).mp hc)
  have hc_lt : c < p := by
    have hmul : N / p * p = N := Nat.div_mul_cancel hpN
    have hlt : N / p * c < N / p * p := by
      rw [← hc, hmul]
      exact ZMod.val_lt g
    exact (Nat.mul_lt_mul_left hdiv_pos).mp hlt
  have hcop : Nat.Coprime c p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc_pos hc_lt)).symm
  have hzg : z * g = 0 ↔ p ∣ z.val := by
    have hcast : z * g = ((z.val * g.val : ℕ) : ZMod N) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.natCast_eq_zero_iff]
    have hmul : N / p * p = N := Nat.div_mul_cancel hpN
    rw [hc]
    have hrew : z.val * (N / p * c) = N / p * (z.val * c) := by ring
    rw [hrew]
    constructor
    · intro h
      have h1 : N / p * p ∣ N / p * (z.val * c) := hmul.symm ▸ h
      have h2 : p ∣ z.val * c := (Nat.mul_dvd_mul_iff_left hdiv_pos).mp h1
      exact hcop.symm.dvd_of_dvd_mul_right h2
    · intro h
      have h1 : p ∣ z.val * c := dvd_mul_of_dvd_left h c
      have h2 : N / p * p ∣ N / p * (z.val * c) := Nat.mul_dvd_mul_left (N / p) h1
      conv_lhs => rw [← hmul]
      exact h2
  have hsum_range : ∑ i : Fin p, chi N z (i.val • g) = ∑ k ∈ Finset.range p, (chi N z g) ^ k := by
    simp_rw [chi_nsmul_right]
    exact Fin.sum_univ_eq_sum_range (fun k => (chi N z g) ^ k) p
  rw [hsum_range]
  split_ifs with hpdvd
  · have h1 : chi N z g = 1 := (chi_eq_one_iff z g).mpr (hzg.mpr hpdvd)
    simp [h1]
  · have hne : chi N z g ≠ 1 := fun h1 => hpdvd (hzg.mp ((chi_eq_one_iff z g).mp h1))
    have hpow : (chi N z g) ^ p = 1 := by
      rw [← chi_nsmul_right, hg_ord, chi_zero_right]
    have hmg := mul_geom_sum (chi N z g) p
    rw [hpow, sub_self] at hmg
    exact (mul_eq_zero.mp hmg).resolve_left (sub_ne_zero.mpr hne)

private lemma fin_sub_nsmul {G : Type*} [AddCommGroup G] {p : ℕ} [NeZero p]
    {g : G} (hg : p • g = 0) (i₁ i₂ : Fin p) :
    (i₂ - i₁).val • g = i₂.val • g - i₁.val • g := by
  have hadd : i₁ + (i₂ - i₁) = i₂ := add_sub_cancel i₁ i₂
  have hmod : (i₁.val + (i₂ - i₁).val) % p = i₂.val := by
    rw [← Fin.val_add, hadd]
  have hdiv : i₁.val + (i₂ - i₁).val = p * ((i₁.val + (i₂ - i₁).val) / p) + i₂.val := by
    rw [← hmod, Nat.div_add_mod]
  have heq : (i₁.val + (i₂ - i₁).val) • g = i₂.val • g := by
    rw [hdiv, add_nsmul, mul_comm p, mul_nsmul', hg, smul_zero, zero_add]
  rw [add_nsmul] at heq
  exact eq_sub_of_add_eq' heq

private lemma sum_A_mul_shift {N P Q : ℕ} [NeZero N] [NeZero P] [NeZero Q]
    (S : Finset (ZMod N)) (e : ZMod P × ZMod Q ≃+ ZMod N)
    (dx : ZMod P) (dy : ZMod Q) :
    ∑ x : ZMod P, ∑ y : ZMod Q,
      (if e (x, y) ∈ S then (1 : ℕ) else 0) * (if e (x + dx, y + dy) ∈ S then 1 else 0) =
      nu S (e (dx, dy)) := by
  have hprod :
      ∑ x : ZMod P, ∑ y : ZMod Q,
        (if e (x, y) ∈ S then (1 : ℕ) else 0) * (if e (x + dx, y + dy) ∈ S then 1 else 0) =
      ∑ p : ZMod P × ZMod Q,
        if e p ∈ S ∧ e p + e (dx, dy) ∈ S then (1 : ℕ) else 0 := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    have hmap : e (p.1 + dx, p.2 + dy) = e p + e (dx, dy) := by
      change e (p + (dx, dy)) = e p + e (dx, dy)
      exact map_add e p (dx, dy)
    rw [hmap]
    by_cases h1 : e p ∈ S <;> by_cases h2 : e p + e (dx, dy) ∈ S <;> simp [h1, h2]
  rw [hprod]
  have heq :
      ∑ p : ZMod P × ZMod Q, (if e p ∈ S ∧ e p + e (dx, dy) ∈ S then (1 : ℕ) else 0) =
      ∑ s : ZMod N, (if s ∈ S ∧ s + e (dx, dy) ∈ S then (1 : ℕ) else 0) :=
    Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)
  rw [heq, Finset.sum_boole, Nat.cast_id]
  unfold nu
  refine Finset.card_bij (fun s _ => (s + e (dx, dy), s)) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hs ⊢
    exact ⟨⟨hs.2, hs.1⟩, (add_sub_cancel_left s (e (dx, dy))).symm.trans (by ring)⟩
  · intro s₁ _ s₂ _ h
    exact (Prod.mk.inj h).2
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨p.2, ⟨hp.1.2, ?_⟩, ?_⟩
    · have h1 : p.2 + e (dx, dy) = p.1 := by rw [hp.2]; ring
      rw [h1]
      exact hp.1.1
    · exact Prod.ext (by rw [hp.2]; ring) rfl

private lemma cell_sums_identities {N P Q p q : ℕ} [NeZero N] [NeZero P] [NeZero Q]
    [NeZero p] [NeZero q]
    (S : Finset (ZMod N)) (e : ZMod P × ZMod Q ≃+ ZMod N)
    (hp0 : ZMod P) (hq0 : ZMod Q) (hph0 : p • hp0 = 0) (hqh0 : q • hq0 = 0) :
    let A : ZMod P → ZMod Q → ℕ := fun x y => if e (x, y) ∈ S then 1 else 0
    let C : ZMod P → ZMod Q → Fin p → Fin q → ℕ :=
      fun x y i j => A (x + (i.val : ZMod P) * hp0) (y + (j.val : ZMod Q) * hq0)
    (∑ x : ZMod P, ∑ y : ZMod Q, ∑ i : Fin p, ∑ j : Fin q, C x y i j = p * q * S.card) ∧
    (∑ x : ZMod P, ∑ y : ZMod Q, ∑ j : Fin q, (∑ i : Fin p, C x y i j) ^ 2 =
      p * q * ∑ d : Fin p, nu S (d.val • e (hp0, 0))) ∧
    (∑ x : ZMod P, ∑ y : ZMod Q, ∑ i : Fin p, (∑ j : Fin q, C x y i j) ^ 2 =
      p * q * ∑ d : Fin q, nu S (d.val • e (0, hq0))) ∧
    (∑ x : ZMod P, ∑ y : ZMod Q, (∑ i : Fin p, ∑ j : Fin q, C x y i j) ^ 2 =
      p * q * ∑ d₁ : Fin p, ∑ d₂ : Fin q, nu S (d₁.val • e (hp0, 0) + d₂.val • e (0, hq0))) := by
  intro A C
  set gp : ZMod N := e (hp0, 0)
  set gq : ZMod N := e (0, hq0)
  have hA_sum : ∑ x : ZMod P, ∑ y : ZMod Q, A x y = S.card := by
    have h1 := sum_A_mul_shift S e 0 0
    have he0 : e (0, 0) = 0 := by change e 0 = 0; exact map_zero e
    rw [he0, nu_zero_eq] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    dsimp [A]
    simp only [add_zero]
    split_ifs <;> simp
  have hinner_both : ∀ (i₁ i₂ : Fin p) (j₁ j₂ : Fin q),
      ∑ x : ZMod P, ∑ y : ZMod Q, C x y i₁ j₁ * C x y i₂ j₂ =
        nu S ((i₂ - i₁).val • gp + (j₂ - j₁).val • gq) := by
    intro i₁ i₂ j₁ j₂
    have hshift :
        ∑ x : ZMod P, ∑ y : ZMod Q, C x y i₁ j₁ * C x y i₂ j₂ =
        ∑ x : ZMod P, ∑ y : ZMod Q,
          A x y * A (x + (i₂ - i₁).val • hp0) (y + (j₂ - j₁).val • hq0) := by
      refine Fintype.sum_equiv (Equiv.addRight ((i₁.val : ZMod P) * hp0)) _ _ fun x => ?_
      refine Fintype.sum_equiv (Equiv.addRight ((j₁.val : ZMod Q) * hq0)) _ _ fun y => ?_
      have hx : x + (i₂.val : ZMod P) * hp0 = x + (i₁.val : ZMod P) * hp0 + (i₂ - i₁).val • hp0 := by
        rw [fin_sub_nsmul hph0 i₁ i₂]; simp only [nsmul_eq_mul]; ring
      have hy : y + (j₂.val : ZMod Q) * hq0 = y + (j₁.val : ZMod Q) * hq0 + (j₂ - j₁).val • hq0 := by
        rw [fin_sub_nsmul hqh0 j₁ j₂]; simp only [nsmul_eq_mul]; ring
      dsimp only [C, Equiv.coe_addRight]
      rw [hx, hy]
    rw [hshift]
    have hmap : e ((i₂ - i₁).val • hp0, (j₂ - j₁).val • hq0) =
        (i₂ - i₁).val • gp + (j₂ - j₁).val • gq := by
      have hsplit : ((i₂ - i₁).val • hp0, (j₂ - j₁).val • hq0) =
          ((i₂ - i₁).val • hp0, (0 : ZMod Q)) + ((0 : ZMod P), (j₂ - j₁).val • hq0) := by
        ext <;> simp
      rw [hsplit, map_add]
      dsimp [gp, gq]
      rw [← map_nsmul, ← map_nsmul, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero]
    rw [← hmap]
    exact sum_A_mul_shift S e ((i₂ - i₁).val • hp0) ((j₂ - j₁).val • hq0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Sum of m
    calc
      ∑ x : ZMod P, ∑ y : ZMod Q, ∑ i : Fin p, ∑ j : Fin q, C x y i j
          = ∑ x : ZMod P, ∑ i : Fin p, ∑ y : ZMod Q, ∑ j : Fin q, C x y i j :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i : Fin p, ∑ x : ZMod P, ∑ y : ZMod Q, ∑ j : Fin q, C x y i j := Finset.sum_comm
      _ = ∑ i : Fin p, ∑ x : ZMod P, ∑ j : Fin q, ∑ y : ZMod Q, C x y i j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i : Fin p, ∑ j : Fin q, ∑ x : ZMod P, ∑ y : ZMod Q, C x y i j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin p, ∑ j : Fin q, ∑ x : ZMod P, ∑ y : ZMod Q, A x y := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            refine Fintype.sum_equiv (Equiv.addRight ((i.val : ZMod P) * hp0)) _ _ fun x => ?_
            exact Fintype.sum_equiv (Equiv.addRight ((j.val : ZMod Q) * hq0)) _ _ fun y => rfl
      _ = p * q * S.card := by simp [hA_sum, mul_assoc]
  · -- Sum of K
    have hK_clean :
        ∑ x : ZMod P, ∑ y : ZMod Q, ∑ j : Fin q, (∑ i : Fin p, C x y i j) ^ 2 =
          ∑ j : Fin q, ∑ i₁ : Fin p, ∑ i₂ : Fin p, nu S ((i₂ - i₁).val • gp) := by
      simp_rw [sq, Finset.sum_mul_sum]
      calc
        ∑ x : ZMod P, ∑ y : ZMod Q, ∑ j : Fin q, ∑ i₁ : Fin p, ∑ i₂ : Fin p, C x y i₁ j * C x y i₂ j
            = ∑ x : ZMod P, ∑ j : Fin q, ∑ y : ZMod Q, ∑ i₁ : Fin p, ∑ i₂ : Fin p, C x y i₁ j * C x y i₂ j :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ j : Fin q, ∑ x : ZMod P, ∑ y : ZMod Q, ∑ i₁ : Fin p, ∑ i₂ : Fin p, C x y i₁ j * C x y i₂ j :=
              Finset.sum_comm
        _ = ∑ j : Fin q, ∑ i₁ : Fin p, ∑ i₂ : Fin p, ∑ x : ZMod P, ∑ y : ZMod Q, C x y i₁ j * C x y i₂ j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              calc
                ∑ x : ZMod P, ∑ y : ZMod Q, ∑ i₁ : Fin p, ∑ i₂ : Fin p, C x y i₁ j * C x y i₂ j
                    = ∑ x : ZMod P, ∑ i₁ : Fin p, ∑ y : ZMod Q, ∑ i₂ : Fin p, C x y i₁ j * C x y i₂ j :=
                      Finset.sum_congr rfl fun x _ => Finset.sum_comm
                _ = ∑ i₁ : Fin p, ∑ x : ZMod P, ∑ y : ZMod Q, ∑ i₂ : Fin p, C x y i₁ j * C x y i₂ j :=
                      Finset.sum_comm
                _ = ∑ i₁ : Fin p, ∑ x : ZMod P, ∑ i₂ : Fin p, ∑ y : ZMod Q, C x y i₁ j * C x y i₂ j :=
                      Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
                _ = ∑ i₁ : Fin p, ∑ i₂ : Fin p, ∑ x : ZMod P, ∑ y : ZMod Q, C x y i₁ j * C x y i₂ j :=
                      Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
        _ = ∑ j : Fin q, ∑ i₁ : Fin p, ∑ i₂ : Fin p, nu S ((i₂ - i₁).val • gp) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i₁ _ =>
                Finset.sum_congr rfl fun i₂ _ => ?_
              simpa using hinner_both i₁ i₂ j j
    rw [hK_clean]
    have hre : ∀ i₁ : Fin p, ∑ i₂ : Fin p, nu S ((i₂ - i₁).val • gp) = ∑ d : Fin p, nu S (d.val • gp) :=
      fun i₁ => Fintype.sum_equiv (Equiv.subRight i₁) _ _ (fun _ => rfl)
    simp_rw [hre]
    simp [mul_left_comm, mul_assoc]
  · -- Sum of R
    have hR_clean :
        ∑ x : ZMod P, ∑ y : ZMod Q, ∑ i : Fin p, (∑ j : Fin q, C x y i j) ^ 2 =
          ∑ i : Fin p, ∑ j₁ : Fin q, ∑ j₂ : Fin q, nu S ((j₂ - j₁).val • gq) := by
      simp_rw [sq, Finset.sum_mul_sum]
      calc
        ∑ x : ZMod P, ∑ y : ZMod Q, ∑ i : Fin p, ∑ j₁ : Fin q, ∑ j₂ : Fin q, C x y i j₁ * C x y i j₂
            = ∑ x : ZMod P, ∑ i : Fin p, ∑ y : ZMod Q, ∑ j₁ : Fin q, ∑ j₂ : Fin q, C x y i j₁ * C x y i j₂ :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ i : Fin p, ∑ x : ZMod P, ∑ y : ZMod Q, ∑ j₁ : Fin q, ∑ j₂ : Fin q, C x y i j₁ * C x y i j₂ :=
              Finset.sum_comm
        _ = ∑ i : Fin p, ∑ j₁ : Fin q, ∑ j₂ : Fin q, ∑ x : ZMod P, ∑ y : ZMod Q, C x y i j₁ * C x y i j₂ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              calc
                ∑ x : ZMod P, ∑ y : ZMod Q, ∑ j₁ : Fin q, ∑ j₂ : Fin q, C x y i j₁ * C x y i j₂
                    = ∑ x : ZMod P, ∑ j₁ : Fin q, ∑ y : ZMod Q, ∑ j₂ : Fin q, C x y i j₁ * C x y i j₂ :=
                      Finset.sum_congr rfl fun x _ => Finset.sum_comm
                _ = ∑ j₁ : Fin q, ∑ x : ZMod P, ∑ y : ZMod Q, ∑ j₂ : Fin q, C x y i j₁ * C x y i j₂ :=
                      Finset.sum_comm
                _ = ∑ j₁ : Fin q, ∑ x : ZMod P, ∑ j₂ : Fin q, ∑ y : ZMod Q, C x y i j₁ * C x y i j₂ :=
                      Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
                _ = ∑ j₁ : Fin q, ∑ j₂ : Fin q, ∑ x : ZMod P, ∑ y : ZMod Q, C x y i j₁ * C x y i j₂ :=
                      Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
        _ = ∑ i : Fin p, ∑ j₁ : Fin q, ∑ j₂ : Fin q, nu S ((j₂ - j₁).val • gq) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j₁ _ =>
                Finset.sum_congr rfl fun j₂ _ => ?_
              simpa using hinner_both i i j₁ j₂
    rw [hR_clean]
    have hre : ∀ j₁ : Fin q, ∑ j₂ : Fin q, nu S ((j₂ - j₁).val • gq) = ∑ d : Fin q, nu S (d.val • gq) :=
      fun j₁ => Fintype.sum_equiv (Equiv.subRight j₁) _ _ (fun _ => rfl)
    simp_rw [hre]
    simp [mul_assoc]
  · -- Sum of m^2
    have hm2_clean :
        ∑ x : ZMod P, ∑ y : ZMod Q, (∑ i : Fin p, ∑ j : Fin q, C x y i j) ^ 2 =
          ∑ ij₁ : Fin p × Fin q, ∑ ij₂ : Fin p × Fin q,
            nu S ((ij₂.1 - ij₁.1).val • gp + (ij₂.2 - ij₁.2).val • gq) := by
      have hm_prod : ∀ x y, ∑ i : Fin p, ∑ j : Fin q, C x y i j =
          ∑ ij : Fin p × Fin q, C x y ij.1 ij.2 := fun x y =>
        (Fintype.sum_prod_type' (fun i j => C x y i j)).symm
      simp_rw [hm_prod, sq, Finset.sum_mul_sum]
      calc
        ∑ x : ZMod P, ∑ y : ZMod Q, ∑ ij₁ : Fin p × Fin q, ∑ ij₂ : Fin p × Fin q,
            C x y ij₁.1 ij₁.2 * C x y ij₂.1 ij₂.2
            = ∑ x : ZMod P, ∑ ij₁ : Fin p × Fin q, ∑ y : ZMod Q, ∑ ij₂ : Fin p × Fin q,
                C x y ij₁.1 ij₁.2 * C x y ij₂.1 ij₂.2 :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ ij₁ : Fin p × Fin q, ∑ x : ZMod P, ∑ y : ZMod Q, ∑ ij₂ : Fin p × Fin q,
              C x y ij₁.1 ij₁.2 * C x y ij₂.1 ij₂.2 := Finset.sum_comm
        _ = ∑ ij₁ : Fin p × Fin q, ∑ x : ZMod P, ∑ ij₂ : Fin p × Fin q, ∑ y : ZMod Q,
              C x y ij₁.1 ij₁.2 * C x y ij₂.1 ij₂.2 :=
              Finset.sum_congr rfl fun ij₁ _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ ij₁ : Fin p × Fin q, ∑ ij₂ : Fin p × Fin q, ∑ x : ZMod P, ∑ y : ZMod Q,
              C x y ij₁.1 ij₁.2 * C x y ij₂.1 ij₂.2 :=
              Finset.sum_congr rfl fun ij₁ _ => Finset.sum_comm
        _ = ∑ ij₁ : Fin p × Fin q, ∑ ij₂ : Fin p × Fin q,
              nu S ((ij₂.1 - ij₁.1).val • gp + (ij₂.2 - ij₁.2).val • gq) :=
              Finset.sum_congr rfl fun ij₁ _ => Finset.sum_congr rfl fun ij₂ _ =>
                hinner_both ij₁.1 ij₂.1 ij₁.2 ij₂.2
    rw [hm2_clean]
    have hre : ∀ ij₁ : Fin p × Fin q,
        ∑ ij₂ : Fin p × Fin q, nu S ((ij₂.1 - ij₁.1).val • gp + (ij₂.2 - ij₁.2).val • gq) =
          ∑ d₁ : Fin p, ∑ d₂ : Fin q, nu S (d₁.val • gp + d₂.val • gq) := by
      intro ij₁
      rw [Fintype.sum_prod_type' (fun i j => nu S ((i - ij₁.1).val • gp + (j - ij₁.2).val • gq))]
      refine Fintype.sum_equiv (Equiv.subRight ij₁.1) _ _ fun d₁ => ?_
      exact Fintype.sum_equiv (Equiv.subRight ij₁.2) _ _ fun d₂ => rfl
    simp_rw [hre]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, smul_eq_mul]

private lemma totient_two_prime_pow {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    p * q * Nat.totient (p ^ (a + 1) * q ^ (b + 1)) =
      (p - 1) * (q - 1) * (p ^ (a + 1) * q ^ (b + 1)) := by
  have hne : p ≠ q := ne_of_lt hpq
  have hcop : Nat.Coprime (p ^ (a + 1)) (q ^ (b + 1)) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow (a + 1) (b + 1)
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp (Nat.succ_pos a),
    Nat.totient_prime_pow hq (Nat.succ_pos b)]
  have hpa : p * p ^ a = p ^ (a + 1) := by rw [pow_succ']
  have hqb : q * q ^ b = q ^ (b + 1) := by rw [pow_succ']
  calc
    p * q * (p ^ a * (p - 1) * (q ^ b * (q - 1)))
        = (p - 1) * (q - 1) * ((p * p ^ a) * (q * q ^ b)) := by ring
    _ = (p - 1) * (q - 1) * (p ^ (a + 1) * q ^ (b + 1)) := by rw [hpa, hqb]

private lemma card_units_filter {N p q a b : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hN : N = p ^ (a + 1) * q ^ (b + 1)) :
    (Finset.univ.filter fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val).card = Nat.totient N := by
  have hiff : ∀ z : ZMod N, (¬ p ∣ z.val ∧ ¬ q ∣ z.val) ↔ Nat.Coprime z.val N := by
    intro z
    constructor
    · rintro ⟨hnp, hnq⟩
      have hcp : Nat.Coprime z.val p := (hp.coprime_iff_not_dvd.mpr hnp).symm
      have hcq : Nat.Coprime z.val q := (hq.coprime_iff_not_dvd.mpr hnq).symm
      have hcpq : Nat.Coprime z.val (p ^ (a + 1) * q ^ (b + 1)) :=
        (hcp.pow_right (a + 1)).mul_right (hcq.pow_right (b + 1))
      exact hN.symm ▸ hcpq
    · intro hcop
      have hpN : p ∣ N := by rw [hN]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      have hqN : q ∣ N := by rw [hN]; exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
      exact ⟨fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hpN),
        fun h => hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hqN)⟩
  have hfilt :
      (Finset.univ.filter fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val) =
        Finset.univ.filter (fun z : ZMod N => Nat.Coprime z.val N) := by
    ext z
    simp [hiff]
  rw [hfilt, ← ZMod.card_units_eq_totient N]
  symm
  refine Finset.card_bij (fun (u : (ZMod N)ˣ) _ => (u : ZMod N)) ?_ ?_ ?_
  · intro u _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ZMod.val_coe_unit_coprime u
  · intro u₁ _ u₂ _ h
    exact Units.ext h
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨ZMod.unitOfCoprime z.val hz, Finset.mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]

theorem cell_energy_sum_equality :
    ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → 7 ≤ p → p < q → 1 < a → 1 < b →
      N = p ^ (a + 1) * q ^ (b + 1) →
      ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card * T.card = N → T.card ≤ S.card →
      (∀ u : (ZMod N)ˣ, nu T ↑u = 1) →
      ∀ e : ZMod (p ^ (a + 1)) × ZMod (q ^ (b + 1)) ≃+ ZMod N,
      let A := fun x y => if e (x, y) ∈ S then (1 : ℕ) else 0
      let C := fun x y (i : Fin p) (j : Fin q) =>
        A (x + i.val * (p : ZMod (p ^ (a + 1))) ^ a) (y + j.val * (q : ZMod (q ^ (b + 1))) ^ b)
      (∀ x y, let m := ∑ i, ∑ j, C x y i j
              let B := p * (∑ i, (∑ j, C x y i j) ^ 2) + q * (∑ j, (∑ i, C x y i j) ^ 2)
              (p + q - 1) * m + m ^ 2 ≤ B ∧ ((p + q - 1) * m + m ^ 2 = B → m ≤ 1)) →
      S.card * S.card = N ∧ (∀ x y, (∑ i, ∑ j, C x y i j) ≤ 1) := by
  intro N p q a b _ hp hq hp7 hpq ha hb hN S T hdual hST hTS hnuT e A C hcell
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (q ^ (b + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let hp0 : ZMod (p ^ (a + 1)) := (p : ZMod (p ^ (a + 1))) ^ a
  let hq0 : ZMod (q ^ (b + 1)) := (q : ZMod (q ^ (b + 1))) ^ b
  let gp : ZMod N := e (hp0, 0)
  let gq : ZMod N := e (0, hq0)
  have hph0 : p • hp0 = 0 := by
    rw [nsmul_eq_mul]
    have : (p : ZMod (p ^ (a + 1))) * hp0 = ((p ^ (a + 1) : ℕ) : ZMod (p ^ (a + 1))) := by
      dsimp [hp0]
      rw [pow_succ', Nat.cast_mul, Nat.cast_pow]
    rw [this, ZMod.natCast_self]
  have hqh0 : q • hq0 = 0 := by
    rw [nsmul_eq_mul]
    have : (q : ZMod (q ^ (b + 1))) * hq0 = ((q ^ (b + 1) : ℕ) : ZMod (q ^ (b + 1))) := by
      dsimp [hq0]
      rw [pow_succ', Nat.cast_mul, Nat.cast_pow]
    rw [this, ZMod.natCast_self]
  have hgp_ord : p • gp = 0 := by
    dsimp [gp]
    rw [← map_nsmul, Prod.smul_mk, hph0, smul_zero]
    change e 0 = 0
    exact map_zero e
  have hgq_ord : q • gq = 0 := by
    dsimp [gq]
    rw [← map_nsmul, Prod.smul_mk, smul_zero, hqh0]
    change e 0 = 0
    exact map_zero e
  have hhp0_ne : hp0 ≠ 0 := by
    intro h0
    have h1 : ((p ^ a : ℕ) : ZMod (p ^ (a + 1))) = 0 := by simpa [hp0] using h0
    have hdvd : p ^ (a + 1) ∣ p ^ a := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hle : p ^ (a + 1) ≤ p ^ a := Nat.le_of_dvd (pow_pos hp.pos a) hdvd
    have hlt : p ^ a < p ^ (a + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a)
    omega
  have hhq0_ne : hq0 ≠ 0 := by
    intro h0
    have h1 : ((q ^ b : ℕ) : ZMod (q ^ (b + 1))) = 0 := by simpa [hq0] using h0
    have hdvd : q ^ (b + 1) ∣ q ^ b := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hle : q ^ (b + 1) ≤ q ^ b := Nat.le_of_dvd (pow_pos hq.pos b) hdvd
    have hlt : q ^ b < q ^ (b + 1) := Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self b)
    omega
  have hgp_ne : gp ≠ 0 := by
    intro h0
    have : (hp0, (0 : ZMod (q ^ (b + 1)))) = 0 := e.injective (by simpa [gp] using h0)
    exact hhp0_ne (congrArg Prod.fst this)
  have hgq_ne : gq ≠ 0 := by
    intro h0
    have : ((0 : ZMod (p ^ (a + 1))), hq0) = 0 := e.injective (by simpa [gq] using h0)
    exact hhq0_ne (congrArg Prod.snd this)
  have hpN : p ∣ N := by rw [hN]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hqN : q ∣ N := by rw [hN]; exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  obtain ⟨hsum_m, hsum_K, hsum_R, hsum_m2⟩ := cell_sums_identities S e hp0 hq0 hph0 hqh0
  let mF : ZMod (p ^ (a + 1)) → ZMod (q ^ (b + 1)) → ℕ := fun x y => ∑ i : Fin p, ∑ j : Fin q, C x y i j
  let RF : ZMod (p ^ (a + 1)) → ZMod (q ^ (b + 1)) → ℕ := fun x y => ∑ i : Fin p, (∑ j : Fin q, C x y i j) ^ 2
  let KF : ZMod (p ^ (a + 1)) → ZMod (q ^ (b + 1)) → ℕ := fun x y => ∑ j : Fin q, (∑ i : Fin p, C x y i j) ^ 2
  let BF : ZMod (p ^ (a + 1)) → ZMod (q ^ (b + 1)) → ℕ := fun x y => p * RF x y + q * KF x y
  -- Fourier identities
  have hF_all : (N : ℂ) * (S.card : ℂ) =
      ∑ z : ZMod N, ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
    have h := sum_norm_sq_mul_chi S 0
    simpa [chi_zero_right, nu_zero_eq] using h.symm
  have hF_p : (N : ℂ) * ∑ d : Fin p, (nu S (d.val • gp) : ℂ) =
      ∑ z : ZMod N, (if p ∣ z.val then (p : ℂ) else 0) * ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
    calc
      (N : ℂ) * ∑ d : Fin p, (nu S (d.val • gp) : ℂ)
          = ∑ d : Fin p, (N : ℂ) * (nu S (d.val • gp) : ℂ) := Finset.mul_sum _ _ _
      _ = ∑ d : Fin p, ∑ z : ZMod N,
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * chi N z (d.val • gp) :=
            Finset.sum_congr rfl fun d _ => (sum_norm_sq_mul_chi S (d.val • gp)).symm
      _ = ∑ z : ZMod N, ∑ d : Fin p,
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * chi N z (d.val • gp) := Finset.sum_comm
      _ = ∑ z : ZMod N, ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 *
            ∑ d : Fin p, chi N z (d.val • gp) :=
            Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ z : ZMod N, (if p ∣ z.val then (p : ℂ) else 0) *
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [sum_chi_prime_gen hp hpN gp hgp_ne hgp_ord z, mul_comm]
  have hF_q : (N : ℂ) * ∑ d : Fin q, (nu S (d.val • gq) : ℂ) =
      ∑ z : ZMod N, (if q ∣ z.val then (q : ℂ) else 0) * ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
    calc
      (N : ℂ) * ∑ d : Fin q, (nu S (d.val • gq) : ℂ)
          = ∑ d : Fin q, (N : ℂ) * (nu S (d.val • gq) : ℂ) := Finset.mul_sum _ _ _
      _ = ∑ d : Fin q, ∑ z : ZMod N,
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * chi N z (d.val • gq) :=
            Finset.sum_congr rfl fun d _ => (sum_norm_sq_mul_chi S (d.val • gq)).symm
      _ = ∑ z : ZMod N, ∑ d : Fin q,
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * chi N z (d.val • gq) := Finset.sum_comm
      _ = ∑ z : ZMod N, ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 *
            ∑ d : Fin q, chi N z (d.val • gq) :=
            Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ z : ZMod N, (if q ∣ z.val then (q : ℂ) else 0) *
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [sum_chi_prime_gen hq hqN gq hgq_ne hgq_ord z, mul_comm]
  have hF_pq : (N : ℂ) * ∑ d₁ : Fin p, ∑ d₂ : Fin q, (nu S (d₁.val • gp + d₂.val • gq) : ℂ) =
      ∑ z : ZMod N, (if p ∣ z.val ∧ q ∣ z.val then ((p : ℂ) * (q : ℂ)) else 0) *
        ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
    calc
      (N : ℂ) * ∑ d₁ : Fin p, ∑ d₂ : Fin q, (nu S (d₁.val • gp + d₂.val • gq) : ℂ)
          = ∑ d₁ : Fin p, ∑ d₂ : Fin q, (N : ℂ) * (nu S (d₁.val • gp + d₂.val • gq) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₁ _ => Finset.mul_sum _ _ _
      _ = ∑ d₁ : Fin p, ∑ d₂ : Fin q, ∑ z : ZMod N,
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * chi N z (d₁.val • gp + d₂.val • gq) :=
            Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ =>
              (sum_norm_sq_mul_chi S (d₁.val • gp + d₂.val • gq)).symm
      _ = ∑ z : ZMod N, ∑ d₁ : Fin p, ∑ d₂ : Fin q,
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * (chi N z (d₁.val • gp) * chi N z (d₂.val • gq)) := by
            simp_rw [chi_add_right]
            conv_lhs =>
              arg 2; ext d₁
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = ∑ z : ZMod N, ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 *
            ((∑ d₁ : Fin p, chi N z (d₁.val • gp)) * (∑ d₂ : Fin q, chi N z (d₂.val • gq))) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₁ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ z : ZMod N, (if p ∣ z.val ∧ q ∣ z.val then ((p : ℂ) * (q : ℂ)) else 0) *
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [sum_chi_prime_gen hp hpN gp hgp_ne hgp_ord z,
              sum_chi_prime_gen hq hqN gq hgq_ne hgq_ord z]
            by_cases h1 : p ∣ z.val <;> by_cases h2 : q ∣ z.val <;> simp [h1, h2, mul_comm]
  -- Inclusion-exclusion
  have hIE_C :
      (N : ℂ) * ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)),
        (((p : ℂ) * (q : ℂ) * (mF x y : ℂ) - (BF x y : ℂ) + (mF x y : ℂ) ^ 2)) =
      ((p : ℂ) * (q : ℂ)) ^ 2 *
        ∑ z ∈ Finset.univ.filter (fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val),
          ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
    have hsmC : ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)), (mF x y : ℂ) =
        (p : ℂ) * (q : ℂ) * (S.card : ℂ) := by exact_mod_cast hsum_m
    have hsRC : ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)), (RF x y : ℂ) =
        (p : ℂ) * (q : ℂ) * ∑ d : Fin q, (nu S (d.val • gq) : ℂ) := by exact_mod_cast hsum_R
    have hsKC : ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)), (KF x y : ℂ) =
        (p : ℂ) * (q : ℂ) * ∑ d : Fin p, (nu S (d.val • gp) : ℂ) := by exact_mod_cast hsum_K
    have hsm2C : ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)), (mF x y : ℂ) ^ 2 =
        (p : ℂ) * (q : ℂ) * ∑ d₁ : Fin p, ∑ d₂ : Fin q, (nu S (d₁.val • gp + d₂.val • gq) : ℂ) := by
      exact_mod_cast hsum_m2
    have hlhs :
        (N : ℂ) * ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)),
          ((p : ℂ) * (q : ℂ) * (mF x y : ℂ) - (BF x y : ℂ) + (mF x y : ℂ) ^ 2) =
        (p : ℂ) * (q : ℂ) * (
          (p : ℂ) * (q : ℂ) * ((N : ℂ) * (S.card : ℂ)) -
          (p : ℂ) * ((N : ℂ) * ∑ d : Fin q, (nu S (d.val • gq) : ℂ)) -
          (q : ℂ) * ((N : ℂ) * ∑ d : Fin p, (nu S (d.val • gp) : ℂ)) +
          ((N : ℂ) * ∑ d₁ : Fin p, ∑ d₂ : Fin q, (nu S (d₁.val • gp + d₂.val • gq) : ℂ))) := by
      have hBF : ∀ x y, (BF x y : ℂ) = (p : ℂ) * (RF x y : ℂ) + (q : ℂ) * (KF x y : ℂ) := by
        intro x y; dsimp [BF]; push_cast; rfl
      simp_rw [hBF]
      have hsplit :
          ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)),
            ((p : ℂ) * (q : ℂ) * (mF x y : ℂ) - ((p : ℂ) * (RF x y : ℂ) + (q : ℂ) * (KF x y : ℂ)) +
              (mF x y : ℂ) ^ 2) =
          (p : ℂ) * (q : ℂ) * (∑ x, ∑ y, (mF x y : ℂ)) -
          (p : ℂ) * (∑ x, ∑ y, (RF x y : ℂ)) -
          (q : ℂ) * (∑ x, ∑ y, (KF x y : ℂ)) +
          (∑ x, ∑ y, (mF x y : ℂ) ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      rw [hsplit, hsmC, hsRC, hsKC, hsm2C]
      ring
    rw [hlhs, hF_all, hF_q, hF_p, hF_pq]
    have hrhs_inner :
        (p : ℂ) * (q : ℂ) * (∑ z : ZMod N, ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2) -
        (p : ℂ) * (∑ z : ZMod N, (if q ∣ z.val then (q : ℂ) else 0) * ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2) -
        (q : ℂ) * (∑ z : ZMod N, (if p ∣ z.val then (p : ℂ) else 0) * ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2) +
        (∑ z : ZMod N, (if p ∣ z.val ∧ q ∣ z.val then (p : ℂ) * (q : ℂ) else 0) *
          ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2) =
        (p : ℂ) * (q : ℂ) *
          ∑ z ∈ Finset.univ.filter (fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val),
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
      rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h1 : p ∣ z.val <;> by_cases h2 : q ∣ z.val <;> simp [h1, h2] <;> ring
    rw [hrhs_inner]
    ring
  have hprim_eval :
      (T.card : ℝ) * ∑ z ∈ Finset.univ.filter (fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val),
        ‖∑ s ∈ S, chi N z s‖ ^ 2 =
      (Nat.totient N : ℝ) * (S.card : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    have hterm : ∀ z ∈ Finset.univ.filter (fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val),
        (T.card : ℝ) * ‖∑ s ∈ S, chi N z s‖ ^ 2 = (S.card : ℝ) ^ 2 := by
      intro z hz
      obtain ⟨hnp, hnq⟩ := (Finset.mem_filter.mp hz).2
      have hcp : Nat.Coprime z.val p := (hp.coprime_iff_not_dvd.mpr hnp).symm
      have hcq : Nat.Coprime z.val q := (hq.coprime_iff_not_dvd.mpr hnq).symm
      have hcopN : Nat.Coprime z.val N :=
        hN.symm ▸ (hcp.pow_right (a + 1)).mul_right (hcq.pow_right (b + 1))
      let u : (ZMod N)ˣ := ZMod.unitOfCoprime z.val hcopN
      have huz : (u : ZMod N) = z := by
        dsimp [u]
        exact ZMod.natCast_zmod_val z
      have hd := hdual.2.2 z
      rw [← huz] at hd
      rw [hnuT u] at hd
      rw [huz] at hd
      simpa using hd
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_units_filter hp hq hN]
  have hIE_R :
      (N : ℝ) * ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)),
        ((p : ℝ) * (q : ℝ) * (mF x y : ℝ) - (BF x y : ℝ) + (mF x y : ℝ) ^ 2) =
      ((p : ℝ) * (q : ℝ)) ^ 2 *
        ∑ z ∈ Finset.univ.filter (fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val),
          ‖∑ s ∈ S, chi N z s‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    exact hIE_C
  have htot := totient_two_prime_pow (a := a) (b := b) hp hq hpq
  rw [← hN] at htot
  have htotR : (p : ℝ) * (q : ℝ) * (Nat.totient N : ℝ) =
      ((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) * (N : ℝ) := by exact_mod_cast htot
  have hmasterR :
      (T.card : ℝ) * ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)),
        ((p : ℝ) * (q : ℝ) * (mF x y : ℝ) - (BF x y : ℝ) + (mF x y : ℝ) ^ 2) =
      (p : ℝ) * (q : ℝ) * ((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) * (S.card : ℝ) ^ 2 := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    apply mul_left_cancel₀ hN0
    calc
      (N : ℝ) * ((T.card : ℝ) * ∑ x, ∑ y,
          ((p : ℝ) * (q : ℝ) * (mF x y : ℝ) - (BF x y : ℝ) + (mF x y : ℝ) ^ 2))
          = (T.card : ℝ) * ((N : ℝ) * ∑ x, ∑ y,
              ((p : ℝ) * (q : ℝ) * (mF x y : ℝ) - (BF x y : ℝ) + (mF x y : ℝ) ^ 2)) := by ring
      _ = (T.card : ℝ) * (((p : ℝ) * (q : ℝ)) ^ 2 *
            ∑ z ∈ Finset.univ.filter (fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val),
              ‖∑ s ∈ S, chi N z s‖ ^ 2) := by rw [hIE_R]
      _ = ((p : ℝ) * (q : ℝ)) ^ 2 * ((T.card : ℝ) *
            ∑ z ∈ Finset.univ.filter (fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val),
              ‖∑ s ∈ S, chi N z s‖ ^ 2) := by ring
      _ = ((p : ℝ) * (q : ℝ)) ^ 2 * ((Nat.totient N : ℝ) * (S.card : ℝ) ^ 2) := by rw [hprim_eval]
      _ = (p : ℝ) * (q : ℝ) * ((p : ℝ) * (q : ℝ) * (Nat.totient N : ℝ)) * (S.card : ℝ) ^ 2 := by ring
      _ = (p : ℝ) * (q : ℝ) * (((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) * (N : ℝ)) * (S.card : ℝ) ^ 2 := by
            rw [htotR]
      _ = (N : ℝ) * ((p : ℝ) * (q : ℝ) * ((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) * (S.card : ℝ) ^ 2) := by
            ring
  have hmasterZ :
      (T.card : ℤ) * ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)),
        ((p : ℤ) * (q : ℤ) * (mF x y : ℤ) - (BF x y : ℤ) + (mF x y : ℤ) ^ 2) =
      (p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (S.card : ℤ) ^ 2 := by
    exact_mod_cast hmasterR
  have hcell_leZ : ∀ x : ZMod (p ^ (a + 1)), ∀ y : ZMod (q ^ (b + 1)),
      (p : ℤ) * (q : ℤ) * (mF x y : ℤ) - (BF x y : ℤ) + (mF x y : ℤ) ^ 2 ≤
        ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (mF x y : ℤ) := by
    intro x y
    have hle : (p + q - 1) * mF x y + (mF x y) ^ 2 ≤ BF x y := (hcell x y).1
    have hleZ : (((p + q - 1) * mF x y + (mF x y) ^ 2 : ℕ) : ℤ) ≤ (BF x y : ℤ) := by
      exact_mod_cast hle
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    have hpq1 : ((p + q - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - 1 := by omega
    rw [hp1, hq1]
    push_cast at hleZ
    rw [hpq1] at hleZ
    linarith
  have hsum_ub :
      ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)),
        ((p : ℤ) * (q : ℤ) * (mF x y : ℤ) - (BF x y : ℤ) + (mF x y : ℤ) ^ 2) ≤
      (p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (S.card : ℤ) := by
    calc
      ∑ x, ∑ y, ((p : ℤ) * (q : ℤ) * (mF x y : ℤ) - (BF x y : ℤ) + (mF x y : ℤ) ^ 2)
          ≤ ∑ x, ∑ y, ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (mF x y : ℤ) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hcell_leZ x y
      _ = ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * ∑ x, ∑ y, (mF x y : ℤ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * ((p : ℤ) * (q : ℤ) * (S.card : ℤ)) := by
            have hmZ : ∑ x, ∑ y, (mF x y : ℤ) = (p : ℤ) * (q : ℤ) * (S.card : ℤ) := by
              exact_mod_cast hsum_m
            rw [hmZ]
      _ = (p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (S.card : ℤ) := by ring
  have hSpos : 0 < S.card := hdual.1.card_pos
  have hTpos : 0 < T.card := hdual.2.1.card_pos
  have hcoef_pos : (0 : ℤ) < (p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) := by
    have h1 : (0 : ℤ) < (p : ℤ) := by omega
    have h2 : (0 : ℤ) < (q : ℤ) := by omega
    have h3 : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
    have h4 : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by omega
    positivity
  have hST_eq : S.card = T.card := by
    have hmul_le :
        (p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (S.card : ℤ) ^ 2 ≤
        (T.card : ℤ) * ((p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (S.card : ℤ)) := by
      rw [← hmasterZ]
      exact mul_le_mul_of_nonneg_left hsum_ub (by omega)
    have hS_le_T : (S.card : ℤ) ≤ (T.card : ℤ) := by
      have hSposZ : (0 : ℤ) < (S.card : ℤ) := by omega
      have hCS : (0 : ℤ) < ((p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ)) * (S.card : ℤ) :=
        mul_pos hcoef_pos hSposZ
      have hrew :
          (((p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ)) * (S.card : ℤ)) * (S.card : ℤ) ≤
          (((p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ)) * (S.card : ℤ)) * (T.card : ℤ) := by
        linarith
      exact le_of_mul_le_mul_left hrew hCS
    omega
  refine ⟨by rw [← hST_eq] at hST; exact hST, fun x y => ?_⟩
  have hsum_eq :
      ∑ x' : ZMod (p ^ (a + 1)), ∑ y' : ZMod (q ^ (b + 1)),
        (((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (mF x' y' : ℤ) -
          ((p : ℤ) * (q : ℤ) * (mF x' y' : ℤ) - (BF x' y' : ℤ) + (mF x' y' : ℤ) ^ 2)) = 0 := by
    have hT0 : (T.card : ℤ) ≠ 0 := by omega
    have hlhs_eq :
        ∑ x' : ZMod (p ^ (a + 1)), ∑ y' : ZMod (q ^ (b + 1)),
          ((p : ℤ) * (q : ℤ) * (mF x' y' : ℤ) - (BF x' y' : ℤ) + (mF x' y' : ℤ) ^ 2) =
        (p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (S.card : ℤ) := by
      apply mul_left_cancel₀ hT0
      rw [hmasterZ, ← hST_eq]
      ring
    have hmZ : ∑ x' : ZMod (p ^ (a + 1)), ∑ y' : ZMod (q ^ (b + 1)), (mF x' y' : ℤ) =
        (p : ℤ) * (q : ℤ) * (S.card : ℤ) := by exact_mod_cast hsum_m
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hmZ, hlhs_eq]
    ring
  have hterm_nn : ∀ x' : ZMod (p ^ (a + 1)), ∀ y' : ZMod (q ^ (b + 1)),
      0 ≤ ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (mF x' y' : ℤ) -
        ((p : ℤ) * (q : ℤ) * (mF x' y' : ℤ) - (BF x' y' : ℤ) + (mF x' y' : ℤ) ^ 2) :=
    fun x' y' => sub_nonneg.mpr (hcell_leZ x' y')
  have hx0 :
      ∑ y' : ZMod (q ^ (b + 1)),
        (((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (mF x y' : ℤ) -
          ((p : ℤ) * (q : ℤ) * (mF x y' : ℤ) - (BF x y' : ℤ) + (mF x y' : ℤ) ^ 2)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x' _ =>
      Finset.sum_nonneg fun y' _ => hterm_nn x' y').mp hsum_eq x (Finset.mem_univ x)
  have hxy0 :
      ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (mF x y : ℤ) -
        ((p : ℤ) * (q : ℤ) * (mF x y : ℤ) - (BF x y : ℤ) + (mF x y : ℤ) ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => hterm_nn x y').mp hx0 y (Finset.mem_univ y)
  have hcell_eq : (p + q - 1) * mF x y + (mF x y) ^ 2 = BF x y := by
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    have hpq1 : ((p + q - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - 1 := by omega
    rw [hp1, hq1] at hxy0
    have hZ : (((p + q - 1) * mF x y + (mF x y) ^ 2 : ℕ) : ℤ) = (BF x y : ℤ) := by
      push_cast
      rw [hpq1]
      linarith
    exact_mod_cast hZ
  exact (hcell x y).2 hcell_eq

end CyclicCellEnergy

theorem result : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := CyclicCellEnergy.cell_energy_sum_equality

end Child2

-- Adapted from proofs/arxiv-1804.06328.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H4.R1.H2.R1.H3.R1.H3.R1.H4.lean
namespace Child3

/-!
# Cartesian closure and the directed first moment

Within a cell the two subrectangles with steps one and two share only
their origin. Rank at most one makes both mixed differences nonzero at
each crossed point. The cell bound thus forces this point to be present.
On each factor the unit differences occur once. If the factor were too
small then all its fiber populations would be equal. The directed first
moment vanishes in this case, contradicting reflection about one.

Joint research by Codex d6d80914, Codex 4e1cd5b1 and Antigravity 62c1c436.
-/

namespace Cartesian
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N q : ℕ} [NeZero N] [Fact q.Prime] {S : Finset (ZMod N)}
private def mass (S : Finset (ZMod N)) (g : ZMod N →+* ZMod q) (i : ZMod q) :=
  ∑ y : ZMod N with g y = i, nu S y

private lemma vanish (g : ZMod N →+* ZMod q) (x : ZMod N) :
    g x = 0 ↔ q ∣ x.val := by
  rw [← ZMod.natCast_eq_zero_iff x.val q, ← map_natCast g, ZMod.natCast_zmod_val]

private lemma differences {R : Type} [AddCommMonoid R] (f : ZMod N → R) :
    ∑ s ∈ S, ∑ t ∈ S, f (s-t) = ∑ y : ZMod N, nu S y • f y := by
  rw [← sum_product']
  rw [← sum_fiberwise (S ×ˢ S) (fun u => u.1-u.2)]
  refine sum_congr rfl fun y _ => ?_
  have h : (∑ u ∈ S ×ˢ S with u.1-u.2=y, f (u.1-u.2)) =
      ∑ u ∈ S ×ˢ S with u.1-u.2=y, f y := by
    refine sum_congr rfl fun u hu => ?_
    rw [(mem_filter.mp hu).2]
  rw [h,sum_const]
  unfold nu
  congr 2
  ext u
  simp [eq_comm]

private def pop (S : Finset (ZMod N)) (a : ZMod N →+* ZMod q) (x : ZMod q) : ℤ :=
  ∑ s ∈ S, if a s=x then 1 else 0

omit [NeZero N] in
private lemma corr (a : ZMod N →+* ZMod q) (b : ZMod q) (S : Finset (ZMod N)) :
    ∑ x, pop S a x * pop S a (x-b) =
      ∑ s ∈ S, ∑ t ∈ S, if a (s-t)=b then (1:ℤ) else 0 := by
  unfold pop
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [sum_ite_eq,mem_univ,if_true]
  refine sum_congr rfl fun t _ => ?_
  have e : a t=a s-b ↔ a (s-t)=b := by
    rw [map_sub]
    constructor <;> intro i <;> linear_combination -i
  simp only [e]

private lemma equi (a : ZMod N →+* ZMod q) (same : mass S a 0 ≤ mass S a 1)
    (x : ZMod q) : pop S a x=pop S a (x-1) := by
  have E (b : ZMod q) : (∑ z, pop S a z * pop S a (z-b)) =
      (mass S a b : ℤ) := by
    rw [corr,differences (fun y => if a y=b then (1:ℤ) else 0),mass, sum_filter]
    simp
  have h : (∑ z, pop S a z * pop S a z) ≤ ∑ z, pop S a z * pop S a (z-1) := by
    have e := E 0
    simp only [sub_zero] at e
    rw [e,E];exact_mod_cast same
  have sh : (∑ z, pop S a (z-1) * pop S a (z-1)) = ∑ z, pop S a z * pop S a z := by
    simpa only [sub_eq_add_neg,Equiv.coe_addRight] using
      Equiv.sum_comp (Equiv.addRight (-1)) (fun z => pop S a z * pop S a z)
  have ss : ∑ z, (pop S a z-pop S a (z-1))^2 ≤ 0 := by
    simp_rw [sub_sq, pow_two]
    rw [sum_add_distrib,sum_sub_distrib]
    simp_rw [mul_assoc]
    rw [← mul_sum,sh]
    linarith
  have t := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp (le_antisymm ss (sum_nonneg fun _ _ => sq_nonneg _)) x (mem_univ _)
  nlinarith

private lemma first (a : ZMod N →+* ZMod q) (same : mass S a 0 ≤ mass S a 1) :
    (∑ y : ZMod N with a y=1, (nu S y:ZMod N)*y) = 0 := by
  let f (z : ZMod N) := if a z=1 then z else 0
  have eq : (∑ s ∈ S, ∑ t ∈ S, f (s-t)) =
      ∑ y : ZMod N with a y=1, (nu S y:ZMod N)*y := by
    rw [differences f,sum_filter]
    simp [f,nsmul_eq_mul]
  rw [← eq]
  have e (s t : ZMod N) :
      f (s-t) = (if a t=a s-1 then s else 0) - (if a s=a t+1 then t else 0) := by
    have e1 : a t=a s-1 ↔ a (s-t)=1 := by rw [map_sub]; constructor <;> intro i <;> linear_combination -i
    have e2 : a s=a t+1 ↔ a (s-t)=1 := by rw [map_sub]; constructor <;> intro i <;> linear_combination i
    unfold f
    simp only [e1,e2]
    split <;> simp
  simp_rw [e, sum_sub_distrib]
  rw [sub_eq_zero]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro s _
  have sh : pop S a (a s-1) = pop S a (a s+1) :=
    (equi a same (a s)).symm.trans (by simpa using (equi a same (a s+1)).symm)
  have he := congrArg (fun z : ℤ => (z:ZMod N)*s) sh
  simpa only [pop, Int.cast_sum, apply_ite (Int.cast (R:=ZMod N)), Int.cast_one, Int.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul] using he


private lemma blocks {m : ℕ} [NeZero m] (d : m ∣ N) (n : ℕ) (e : N=m*n) (b : ZMod m) :
    (univ.filter (fun y : ZMod N => ZMod.castHom d (ZMod m) y=b)).card = n := by
  let f := ZMod.castHom d (ZMod m)
  have size (i : ZMod m) : (univ.filter (fun y => f y=i)).card =
      (univ.filter (fun y => f y=b)).card := by
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective d (b-i)
    change f x=b-i at hx
    refine card_bij' (fun y _ => y+x) (fun y _ => y-x) ?_ ?_ ?_ ?_
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intros; abel
    · intros; abel
  have E := card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _ => mem_univ _)
  simp_rw [size] at E
  rw [card_univ,ZMod.card,sum_const,card_univ,ZMod.card,smul_eq_mul] at E
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (E.symm.trans e)


private lemma dense {b : ℕ} (e : N=q^(b+1)) (l : 2 < q)
    (u : ∀ y : ZMod N, IsUnit y → nu S y = 1) : N < S.card^2 := by
  have hq : q.Prime := Fact.out
  have qp := hq.pos
  have sz : N=q*q^b := by rw [e,pow_succ']
  have d : q ∣ N := ⟨_,sz⟩
  let g := ZMod.castHom d (ZMod q)
  have occ (i : ZMod q) (ne : i ≠ 0) (x : ZMod N) (hx : g x = i) : nu S x = 1 := by
      apply u
      have c : x.val.Coprime N := by
        apply (congrArg (Nat.Coprime x.val) e).mpr
        exact (hq.coprime_iff_not_dvd.mpr (mt (vanish g x).mpr (by rwa [hx]))).symm.pow_right _
      simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val N).mpr c
  have one (i : ZMod q) (ne : i ≠ 0) : mass S g i = q^b := by
    unfold mass
    calc
      _ = ∑ _x ∈ univ.filter (fun y => g y=i), (1:ℕ) :=
        sum_congr rfl fun x hx => occ i ne x (mem_filter.mp hx).2
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one];exact blocks d _ sz i
  have all : ∑ i, mass S g i = S.card ^ 2 := (sum_fiberwise univ g (nu S)).trans (sum_nu_eq S)
  have total : ∑ _i : ZMod q, q^b = N := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_id,← sz]
  have rest : (∑ i ∈ univ.erase 0, mass S g i) = ∑ _i ∈ (univ : Finset (ZMod q)).erase 0, q^b :=
    sum_congr rfl fun i hi => one i (mem_erase.mp hi).1
  rw [← add_sum_erase _ _ (mem_univ 0),rest] at all
  rw [← add_sum_erase _ _ (mem_univ 0)] at total
  by_contra! h
  have same : mass S g 0 ≤ mass S g 1 := by rw [one 1 one_ne_zero];omega
  let F := univ.filter fun y : ZMod N => g y=1
  have z : ∑ y ∈ F, (nu S y:ZMod N)*y = 0 := first g same
  have zz : ∑ y ∈ F, (nu S y:ZMod N)*(2-y) = 0 := by
    refine Eq.trans ?_ z
    have mem (x : ZMod N) (hx : x ∈ F) : 2-x ∈ F := by
      simp only [F,mem_filter,mem_univ,true_and] at hx ⊢
      rw [map_sub,map_ofNat,hx];ring
    refine sum_bij' (fun y _ => 2-y) (fun y _ => 2-y) mem mem ?_ ?_ ?_
    · intros; abel
    · intros; abel
    · intro y hy
      rw [occ 1 one_ne_zero y (mem_filter.mp hy).2,occ 1 one_ne_zero (2-y) (mem_filter.mp (mem y hy)).2]
  have k : ((q^b * 2 : ℕ):ZMod N)=0 := by
    have x := congrArg (fun t : ℕ => (t:ZMod N)*2) (one 1 one_ne_zero).symm
    rw [Nat.cast_mul,Nat.cast_ofNat,x,mass,Nat.cast_sum,Finset.sum_mul]
    rw [show (univ.filter (fun y => g y=1))=F by rfl]
    simp only [mul_sub,sum_sub_distrib,z,sub_zero] at zz
    exact zz
  exact Nat.not_dvd_of_pos_of_lt (by positivity) (show q^b*2<N by rw [e,pow_succ];exact Nat.mul_lt_mul_of_pos_left l (pow_pos qp _))
    ((ZMod.natCast_eq_zero_iff _ _).mp k)

variable {P Q : ℕ} [NeZero P] [NeZero Q]

omit [NeZero P] [NeZero Q] in
private lemma gen (e : P*Q=N) (cp : P.Coprime Q)
    (f : ZMod P × ZMod Q ≃+ ZMod N) {x : ZMod P} {y : ZMod Q}
    (hx : IsUnit x) (hy : IsUnit y) : IsUnit (f (x,y)) := by
  let z := f (x,y)
  have no (a : ZMod N) (h : a*z=0) : a=0 := by
    have ann : a.val • (x,y) = 0 := by
      apply f.injective
      rw [map_nsmul,map_zero,nsmul_eq_mul,ZMod.natCast_zmod_val]
      exact h
    have a1 := congrArg Prod.fst ann
    have a2 := congrArg Prod.snd ann
    change a.val • x = 0 at a1
    change a.val • y = 0 at a2
    rw [nsmul_eq_mul] at a1 a2
    have dv := cp.mul_dvd_of_dvd_of_dvd
      ((ZMod.natCast_eq_zero_iff a.val P).mp (hx.mul_right_cancel (a1.trans (zero_mul x).symm)))
      ((ZMod.natCast_eq_zero_iff a.val Q).mp (hy.mul_right_cancel (a2.trans (zero_mul y).symm)))
    rw [e] at dv
    simpa using (ZMod.natCast_eq_zero_iff a.val N).mpr dv
  have inj : Function.Injective fun a : ZMod N => a*z := by
    intro a b h
    exact sub_eq_zero.mp (no _ (by rw [sub_mul];exact sub_eq_zero.mpr h))
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj 1
  exact ⟨⟨z,a,by rw [mul_comm];exact ha,ha⟩,rfl⟩

private lemma product (f : ZMod P × ZMod Q ≃+ ZMod N) (A : Finset (ZMod P))
    (B : Finset (ZMod Q)) (st : ∀ x y, f (x,y) ∈ S ↔ x ∈ A ∧ y ∈ B)
    (x : ZMod P) (y : ZMod Q) :
    nu S (f (x,y))=nu A x*nu B y := by
  unfold nu
  rw [← card_product]
  refine card_bij' (fun t _ => (((f.symm t.1).1,(f.symm t.2).1),((f.symm t.1).2,(f.symm t.2).2)))
    (fun t _ => (f (t.1.1,t.2.1),f (t.1.2,t.2.2))) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp only [mem_filter,mem_product] at h
    have s (z : ZMod N) : z ∈ S ↔ (f.symm z).1 ∈ A ∧ (f.symm z).2 ∈ B := by
      simpa using st (f.symm z).1 (f.symm z).2
    have e := congrArg f.symm h.2
    rw [f.symm_apply_apply,map_sub] at e
    simp only [mem_product,mem_filter]
    exact ⟨⟨⟨(s a|>.mp h.1.1).1,(s b|>.mp h.1.2).1⟩,congrArg Prod.fst e⟩,
      ⟨⟨(s a|>.mp h.1.1).2,(s b|>.mp h.1.2).2⟩,congrArg Prod.snd e⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
    simp only [mem_product,mem_filter] at h
    simp only [mem_filter,mem_product,st,← map_sub,Prod.mk_sub_mk]
    exact ⟨⟨⟨h.1.1.1,h.2.1.1⟩,h.1.1.2,h.2.1.2⟩,congrArg f (Prod.ext h.1.2 h.2.2)⟩
  · intro t _; simp
  · intro t _; simp

private lemma three {p : ℕ} (f : Fin p → ℕ) {i j k : Fin p}
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    f i + f j + f k ≤ ∑ t, f t := by
  have h : ∑ t ∈ ({i,j,k} : Finset _), f t ≤ ∑ t, f t :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  simpa [ij,ik,jk,add_assoc] using h

private lemma nine {p q : ℕ} (hp : 2 < p) (hq : 2 < q) (f : ℕ → ℕ → ℕ)
    (h : (∑ i : Fin p, ∑ j : Fin q, f i.val j.val) ≤ 1) :
    f 0 0 + f 0 1 + f 0 2 + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) ≤ 1 := by
  have aux {n : ℕ} (hn : 2 < n) (g : ℕ → ℕ) : g 0+g 1+g 2 ≤ ∑ i : Fin n, g i.val :=
    three (fun i : Fin n => g i.val) (i:=⟨0,by omega⟩) (j:=⟨1,by omega⟩) (k:=⟨2,hn⟩)
      (by simp) (by simp) (by simp)
  exact (Nat.add_le_add (Nat.add_le_add (aux hq (f 0)) (aux hq (f 1))) (aux hq (f 2))).trans
    ((aux hp (fun i => ∑ j : Fin q, f i j.val)).trans h)

private lemma corners {p q : ℕ} (hp : 2 < p) (hq : 2 < q)
    (F : ℕ → ℕ → ℕ) (D : ℕ → ℕ → ZMod 2)
    (d : ∀ i j, D i j=(F 0 0 : ZMod 2)+F i 0+F 0 j+F i j)
    (s : (∑ i : Fin p, ∑ j : Fin q, F i.val j.val) ≤ 1) :
    (F 0 0=1 → D 1 1 = 1 ∧ D 2 2 = 1) ∧ (D 1 1 ≠ 0 → D 2 2 ≠ 0 → F 0 0=1) := by
  have l := nine hp hq F s
  rw [d,d]
  constructor
  · intro a
    simp [a,show F 1 0=0 by omega,show F 0 1=0 by omega,show F 1 1=0 by omega,
      show F 2 0=0 by omega,show F 0 2=0 by omega,show F 2 2=0 by omega]
  · intro u v
    by_contra ne
    have z : F 0 0=0 := by omega
    by_cases w : F 1 0+F 0 1+F 1 1=0
    · simp [z,show F 1 0=0 by omega,show F 0 1=0 by omega,show F 1 1=0 by omega] at u
    · simp [z,show F 2 0=0 by omega,show F 0 2=0 by omega,show F 2 2=0 by omega] at v

omit [NeZero N] in
private lemma rectangle (f : ZMod P × ZMod Q ≃+ ZMod N)
    (cl : ∀ x y u v, f (x,y) ∈ S → f (u,v) ∈ S → f (x,v) ∈ S) :
    ∃ (A : Finset (ZMod P)) (B : Finset (ZMod Q)),
      (∀ x y, f (x,y) ∈ S ↔ x ∈ A ∧ y ∈ B) ∧ S.card=A.card*B.card := by
  classical
  let A := univ.filter fun x => ∃ y, f (x,y) ∈ S
  let B := univ.filter fun y => ∃ x, f (x,y) ∈ S
  have st (x : ZMod P) (y : ZMod Q) : f (x,y) ∈ S ↔ x ∈ A ∧ y ∈ B := by
    simp only [A,B,mem_filter,mem_univ,true_and]
    constructor
    · exact fun h => ⟨⟨_,h⟩,⟨_,h⟩⟩
    · rintro ⟨⟨y₀,hy⟩,⟨x₀,hx⟩⟩
      exact cl _ _ _ _ hy hx
  refine ⟨A,B,st,?_⟩
  have eq : S=(A ×ˢ B).image f := by
    ext z
    obtain ⟨⟨x,y⟩,rfl⟩ := f.surjective z
    rw [st,mem_image]
    constructor
    · exact fun hz => ⟨_,mem_product.mpr hz,rfl⟩
    · rintro ⟨w,hw,eqw⟩
      rw [f.injective eqw] at hw
      exact mem_product.mp hw
  rw [eq,card_image_of_injective _ f.injective,card_product]

private lemma impossible {p a b : ℕ} [Fact p.Prime] (hp : 2 < p) (pq : p < q)
    (eq : p^(a+1)*q^(b+1)=N) (sz : S.card*S.card=N)
    (us : ∀ u : (ZMod N)ˣ, nu S ↑u=1)
    (f : ZMod (p^(a+1)) × ZMod (q^(b+1)) ≃+ ZMod N)
    (cl : ∀ x y u v, f (x,y) ∈ S → f (u,v) ∈ S → f (x,v) ∈ S) : False := by
  obtain ⟨A,B,st,card⟩ := rectangle f cl
  have cp := ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr pq.ne).pow
    (a+1) (b+1)
  have both (x : ZMod (p^(a+1))) (y : ZMod (q^(b+1))) (hx : IsUnit x) (hy : IsUnit y) :
      nu A x*nu B y=1 := by
    rw [← product f A B st]
    obtain ⟨u,hu⟩ := gen eq cp f hx hy
    rw [← hu,us]
  have aa := dense (S:=A) (b:=a) rfl hp (fun x hx =>
    Nat.eq_one_of_mul_eq_one_right (both x 1 hx isUnit_one))
  have bb := dense (S:=B) (b:=b) rfl (hp.trans pq) (fun y hy =>
    Nat.eq_one_of_mul_eq_one_left (both 1 y isUnit_one hy))
  have lt := Nat.mul_lt_mul_of_lt_of_lt aa bb
  rw [eq,← mul_pow,← card,pow_two,sz] at lt
  exact lt_irrefl _ lt

theorem solve :
  ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → 7 ≤ p → p < q → 1<a → 1<b →
    N=p^(a+1)*q^(b+1) →
    ∀ (S : Finset (ZMod N)), S.card*S.card=N →
    (∀ u : (ZMod N)ˣ, nu S ↑u=1) →
    ∀ e : ZMod (p^(a+1)) × ZMod (q^(b+1)) ≃+ ZMod N,
    let A := fun x y => if e (x,y) ∈ S then (1:ℕ) else 0
    let D := fun x y (i j : ℕ) => (A x y : ZMod 2) + (A (x+(i:ℕ)*(p:ZMod (p^(a+1)))^a) y : ZMod 2) +
      (A x (y+(j:ℕ)*(q:ZMod (q^(b+1)))^b) : ZMod 2) + (A (x+(i:ℕ)*(p:ZMod (p^(a+1)))^a) (y+(j:ℕ)*(q:ZMod (q^(b+1)))^b) : ZMod 2)
    (∀ x y u v i j k l, D x y i j * D u v k l = D x v i l * D u y k j) →
    (∀ x y, (∑ i : Fin p, ∑ j : Fin q, A (x+i.val*(p:ZMod (p^(a+1)))^a) (y+j.val*(q:ZMod (q^(b+1)))^b)) ≤ 1) →
    False := by
  intro N p q a b _ hp hq p7 lt _ _ en S card us e A D det cell
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have h (x : ZMod (p^(a+1))) (y : ZMod (q^(b+1))) :
      (e (x,y) ∈ S → D x y 1 1=1 ∧ D x y 2 2=1) ∧
      (D x y 1 1≠0 → D x y 2 2≠0 → e (x,y) ∈ S) := by
    let F (i j : ℕ) := A (x+i*(p:ZMod (p^(a+1)))^a) (y+j*(q:ZMod (q^(b+1)))^b)
    have dc (i j : ℕ) : D x y i j=(F 0 0:ZMod 2)+F i 0+F 0 j+F i j := by
      simp only [F,Nat.cast_zero,zero_mul,add_zero,D]
    have z : F 0 0=1 ↔ e (x,y) ∈ S := by simp [F,A]
    rw [← z]
    exact corners (p:=p) (q:=q) (by omega) (by omega) F (D x y) dc (cell x y)
  apply impossible (by omega : 2 < p) lt en.symm card us e
  intro x y u v hx hu
  obtain ⟨d1,d2⟩ := (h x y).1 hx
  obtain ⟨e1,e2⟩ := (h u v).1 hu
  apply (h x v).2
  · intro no
    have eq := det x y u v 1 1 1 1
    rw [d1,e1,no,zero_mul,one_mul] at eq
    exact one_ne_zero eq
  · intro no
    have eq := det x y u v 2 2 2 2
    rw [d2,e2,no,zero_mul,one_mul] at eq
    exact one_ne_zero eq

end Cartesian

theorem result : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 := Cartesian.solve

end Child3

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 :=
  OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.main Child0.result Child1.result Child2.result Child3.result
