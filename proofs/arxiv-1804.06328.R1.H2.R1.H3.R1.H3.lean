import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1
import Mathlib

/-!
# A directed first moment obstruction

Let a have order greater than two. Suppose the difference multiplicity
is one whenever ay is nonzero, and the set size squared is N. The
differences therefore project under multiplication by a just as the
uniform measure does, including the zero bin by the total mass.
The counts of set elements in these fibers must be invariant under
translation by a, by summing squared differences of neighboring counts.

Sum all differences y with ay=a. Every set element contributes equally
often at either end of these ordered pairs, giving zero. Yet the same
class A of differences is closed under y mapping to 2-y. Hence twice
its sum is twice its size modulo N, which is nonzero since A and -A
are disjoint, nonempty and both avoid zero.
-/

namespace OddMoment
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {a : ZMod N}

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

private lemma count {R : Type} [AddCommGroup R]
    (sz : S.card^2=N) (u : ∀ y : ZMod N, a*y≠0 → nu S y=1)
    (f : ZMod N → R) (hf : ∀ y, a*y=0 → f y=f 0) :
    ∑ s ∈ S, ∑ t ∈ S, f (s-t) = ∑ y : ZMod N, f y := by
  rw [differences]
  have h : ∑ y : ZMod N, nu S y • (f y-f 0) = ∑ y : ZMod N, (f y-f 0) := by
    refine sum_congr rfl fun y _ => ?_
    by_cases v : a*y=0
    · simp [hf y v]
    · simp [u y v]
  simp only [smul_sub,sum_sub_distrib,← sum_smul,sum_nu_eq,sz,sum_const,
    card_univ,ZMod.card] at h
  exact sub_left_inj.mp h

private def pop (S : Finset (ZMod N)) (a x : ZMod N) : ℤ :=
  ∑ s ∈ S, if a*s=x then 1 else 0

private lemma corr (a b : ZMod N) (S : Finset (ZMod N)) :
    ∑ x, pop S a x * pop S a (x-b) =
      ∑ s ∈ S, ∑ t ∈ S, if a*(s-t)=b then (1:ℤ) else 0 := by
  unfold pop
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [sum_ite_eq,mem_univ,if_true]
  refine sum_congr rfl fun t _ => ?_
  have e : a*t=a*s-b ↔ a*(s-t)=b := by
    rw [mul_sub]
    constructor <;> intro i <;> linear_combination -i
  simp only [e]

private lemma equi (sz : S.card^2=N) (u : ∀ y : ZMod N, a*y≠0 → nu S y=1)
    (x : ZMod N) : pop S a x=pop S a (x-a) := by
  have E (b : ZMod N) : (∑ z, pop S a z * pop S a (z-b)) =
      ∑ y : ZMod N, if a*y=b then (1:ℤ) else 0 := by
    rw [corr]
    apply count sz u (fun y => if a*y=b then (1:ℤ) else 0)
    intro y v
    rw [v,mul_zero]
  have h : (∑ z, pop S a z * pop S a z) = ∑ z, pop S a z * pop S a (z-a) := by
    have e := E 0
    simp only [sub_zero] at e
    rw [e,E]
    have w := Equiv.sum_comp (Equiv.addRight (1:ZMod N))
      (fun y : ZMod N => if a*y=a then (1:ℤ) else 0)
    simpa [mul_add] using w
  have sh : (∑ z, pop S a (z-a) * pop S a (z-a)) = ∑ z, pop S a z * pop S a z := by
    simpa only [sub_eq_add_neg,Equiv.coe_addRight] using
      Equiv.sum_comp (Equiv.addRight (-a)) (fun z => pop S a z * pop S a z)
  have ss : ∑ z, (pop S a z-pop S a (z-a))^2 = 0 := by
    simp_rw [sub_sq, pow_two]
    rw [sum_add_distrib,sum_sub_distrib]
    simp_rw [mul_assoc]
    rw [← mul_sum,sh,h]
    ring
  have t := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ss x (mem_univ _)
  nlinarith

private lemma first (an : a ≠ 0) (sz : S.card^2=N) (u : ∀ y : ZMod N, a*y≠0 → nu S y=1) :
    (∑ y : ZMod N, if a*y=a then y else 0) = 0 := by
  let f (z : ZMod N) := if a*z=a then z else 0
  have ha (z : ZMod N) (e : a*z=0) : f z=f 0 := by
    simp [f,e,Ne.symm an]
  change ∑ y : ZMod N, f y = 0
  rw [← count sz u f ha]
  have e (s t : ZMod N) :
      f (s-t) = (if a*t=a*s-a then s else 0) - (if a*s=a*t+a then t else 0) := by
    have e1 : a*t=a*s-a ↔ a*(s-t)=a := by rw [mul_sub]; constructor <;> intro i <;> linear_combination -i
    have e2 : a*s=a*t+a ↔ a*(s-t)=a := by rw [mul_sub]; constructor <;> intro i <;> linear_combination i
    unfold f
    simp only [e1,e2]
    split <;> simp
  simp_rw [e, sum_sub_distrib]
  rw [sub_eq_zero]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro s _
  have sh : pop S a (a*s-a) = pop S a (a*s+a) :=
    (equi sz u (a*s)).symm.trans (by simpa using (equi sz u (a*s+a)).symm)
  have he := congrArg (fun z : ℤ => (z:ZMod N)*s) sh
  simpa only [pop, Int.cast_sum, apply_ite (Int.cast (R:=ZMod N)), Int.cast_one, Int.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul] using he

private lemma second (ha : a+a≠0) :
    (∑ y : ZMod N, if a*y=a then y else 0) ≠ 0 := by
  have ne : a≠0 := by intro h; apply ha; rw [h,zero_add]
  let A := univ.filter (fun y : ZMod N => a*y=a)
  let B := univ.filter (fun y : ZMod N => a*y= -a)
  have size : B.card=A.card := by
    exact card_bij' (fun y _ => -y) (fun y _ => -y)
      (by intros; simp_all [A,B]) (by intros; simp_all [A,B])
      (by intros; simp) (by intros; simp)
  have sub : A ∪ B ⊆ univ.erase 0 := by
    intro x hx
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    simp [A,B,Ne.symm ne,ne] at hx
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hy
    have t := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    exact ha (eq_neg_iff_add_eq_zero.mp t)
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis,size,card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at bound
  have pos : 0 < A.card := card_pos.mpr ⟨1,by simp [A]⟩
  have eq : ∑ y ∈ A, y = ∑ y ∈ A, (1+1-y) := by
    have e := Equiv.sum_comp (Equiv.subLeft (1+1:ZMod N))
      (fun y : ZMod N => if a*y=a then y else 0)
    unfold A
    rw [sum_filter,sum_filter,← e]
    apply sum_congr rfl
    intro x _
    have h : a*(1+1-x)=a ↔ a*x=a := by
      rw [mul_sub,mul_add,mul_one]
      constructor <;> intro i <;> linear_combination -i
    simp only [Equiv.subLeft_apply,h]
  intro zero
  have v : ∑ y ∈ A, y = 0 := by unfold A; rwa [sum_filter]
  rw [sum_sub_distrib,v,sub_zero,sum_const,nsmul_eq_mul,mul_add,mul_one,← Nat.cast_add] at eq
  have dv := (ZMod.natCast_eq_zero_iff _ _).mp eq.symm
  have npos := NeZero.pos N
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) dv

theorem solve : ∀ (N : ℕ) [NeZero N] (a : ZMod N), a+a≠0 →
    ∀ S : Finset (ZMod N), S.card^2=N →
      (∀ y : ZMod N, a*y≠0 → nu S y=1) → False := by
  intro N _ a h S sz u
  exact second h (first (by intro eq; apply h; simp [eq]) sz u)

end OddMoment

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1.H3 := OddMoment.solve
