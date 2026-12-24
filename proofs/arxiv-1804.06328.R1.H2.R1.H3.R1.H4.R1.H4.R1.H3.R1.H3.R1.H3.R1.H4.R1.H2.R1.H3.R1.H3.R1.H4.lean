import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
import Mathlib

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

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 := Cartesian.solve
