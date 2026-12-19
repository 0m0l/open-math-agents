import OMAStatements.S_oeis_a282561

/-!
The scaling identity was observed independently by @AllInStride on
the desk (#1032195). We adapt the parity and cardinality arguments
from our A300139 and A300791 reductions. A nonzero last coordinate
on either axis always provides a second representation by swapping.
-/
namespace OMA.R_oeis_a282561_R2
open OMA.S_oeis_a282561

private lemma residues (x : ℕ) :
    (x % 2 = 0 ∧ (x^2 % 8 = 0 ∨ x^2 % 8 = 4)) ∨
    (x % 2 = 1 ∧ x^2 % 8 = 1) := by
  have h : x^2 % 8 = (x%8)^2 % 8 := Nat.pow_mod x 2 8
  have b := Nat.mod_lt x (by decide : 0 < 8)
  generalize he : x % 8 = a at h b
  interval_cases a <;> norm_num at h <;> omega

private lemma halve {x y z w n : ℕ} (h : x^2+y^2+z^2+w^2 = 4*n)
    (e : n%2 = 0 ∨ x%2 = 0) :
    ∃ a b c d : ℕ, x=2*a ∧ y=2*b ∧ z=2*c ∧ w=2*d ∧ a^2+b^2+c^2+d^2=n := by
  have par : x%2=0 ∧ y%2=0 ∧ z%2=0 ∧ w%2=0 := by
    have := residues x
    have := residues y
    have := residues z
    have := residues w
    omega
  refine ⟨x/2,y/2,z/2,w/2, by omega,by omega,by omega,by omega,?_⟩
  have eq (a : ℕ) (ha : a%2=0) : a^2 = 4*(a/2)^2 := by
    calc
      _ = (2*(a/2))^2 := congrArg (· ^ 2) (by omega)
      _ = _ := by ring
  rw [eq x par.1,eq y par.2.1,eq z par.2.2.1,eq w par.2.2.2] at h
  omega

private lemma square4 (n : ℕ) : IsSquare (4*n) ↔ IsSquare n := by
  constructor
  · rintro ⟨v,hv⟩
    have h : v^2 = 4*n := by rw [sq,hv]
    have := residues v
    obtain ⟨k,hk⟩ : ∃ k, v = 2*k := ⟨v/2,by omega⟩
    rw [hk] at hv
    exact ⟨k,by nlinarith⟩
  · rintro ⟨v,rfl⟩
    exact ⟨2*v,by ring⟩

private lemma int4 (n : ℤ) : IsSquare (4*n) ↔ IsSquare n := by
  constructor
  · rintro ⟨v,hv⟩
    have ev : Even (v*v) := by rw [← hv]; exact ⟨2*n,by ring⟩
    obtain ⟨k,hk⟩ := (Int.even_mul.mp ev).elim id id
    rw [hk] at hv
    exact ⟨k,by nlinarith⟩
  · rintro ⟨v,rfl⟩
    exact ⟨2*v,by ring⟩

private lemma scaled (m i j k l : ℕ) :
    P (16*m) (4*i) (4*j) (4*k) (4*l) ↔ P m i j k l := by
  unfold P
  push_cast
  rw [show (4*i)^2+(4*j)^2+(4*k)^2+(4*l)^2 =
      16*(i^2+j^2+k^2+l^2) by ring,
      show 2*(4*(i:ℤ))-4*j = 4*(2*(i:ℤ)-j) by ring,
      show 4*(4*k)^2+724*(4*k)*(4*l)+(4*l)^2 =
        4*(4*(4*k^2+724*k*l+l^2)) by ring]
  simp only [square4,int4,mul_right_inj' (show (16:ℕ) ≠ 0 by decide)]

theorem exact_scale (m : ℕ) : a (16*m) = a m := by
  let reps := fun n => {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  let scale := fun t : ℕ × ℕ × ℕ × ℕ => (4*t.1,4*t.2.1,4*t.2.2.1,4*t.2.2.2)
  have im : scale '' reps m = reps (16*m) := by
    ext ⟨x,y,z,w⟩
    constructor
    · rintro ⟨⟨i,j,k,l⟩,hp,eq⟩
      simp only [scale, Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      exact (scaled m i j k l).mpr hp
    · intro hp
      change P (16*m) x y z w at hp
      have h := hp.1
      obtain ⟨i,j,k,l,rfl,rfl,rfl,rfl,ha⟩ := halve (n:=4*m)
        (by omega : x^2+y^2+z^2+w^2 = 4*(4*m)) (Or.inl (by omega))
      have t := hp.2.1
      have ej : j%2=0 := by
        obtain ⟨v,hv⟩ := t
        push_cast at hv
        have ev : Even (v*v) := ⟨2*(i:ℤ)-j,by omega⟩
        obtain ⟨b,hb⟩ := (Int.even_mul.mp ev).elim id id
        rw [hb] at hv
        have h4 : (b+b)*(b+b) = 4*(b*b) := by ring
        omega
      obtain ⟨c,b,d,e,rfl,rfl,rfl,rfl,hi⟩ :=
        halve (x:=j) (y:=i) (z:=k) (w:=l) (n:=m) (by omega) (Or.inr ej)
      simp only [← mul_assoc,show 2*2=(4:ℕ) by decide] at hp
      refine ⟨(b,c,d,e),(scaled m b c d e).mp hp,?_⟩
      simp only [scale, Prod.mk.injEq]; omega
  change (reps (16*m)).ncard = (reps m).ncard
  rw [← im]
  apply Set.ncard_image_of_injective
  rintro ⟨b,c,d,e⟩ ⟨i,j,k,l⟩ h
  simp only [scale,Prod.mk.injEq] at *
  omega

lemma finite_reps (m : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P m t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply (Set.finite_Iic (m,m,m,m)).subset
  rintro ⟨x,y,z,w⟩ ⟨h,_⟩
  change x^2+y^2+z^2+w^2=m at h
  change x ≤ m ∧ y ≤ m ∧ z ≤ m ∧ w ≤ m
  have aux (b : ℕ) : b ≤ b^2 := Nat.le_self_pow (by decide) _
  have := aux x
  have := aux y
  have := aux z
  have := aux w
  omega

theorem powers (k m : ℕ) : a (16^k*m) = a m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_assoc,exact_scale,ih]

theorem axes (x y t : ℕ) (ht : 0 < t) (hs : IsSquare (2*(x:ℤ)-y)) :
    1 < a (x^2+y^2+t^2) := by
  apply (Set.one_lt_ncard_iff (finite_reps _)).mpr
  refine ⟨(x,y,t,0),(x,y,0,t),⟨?_,hs,⟨2*t,?_⟩⟩,⟨?_,hs,⟨t,?_⟩⟩,?_⟩
  · simp
  · simp only; ring
  · simp
  · simp only; ring
  · intro h
    simp only [Prod.mk.injEq] at h
    omega

def H1 : Prop := ∀ n ∈ ({0,7,19,67,191,235,265,347,888,2559} : Finset ℕ), a n = 1

def H2 : Prop := ∀ n : ℕ, ¬ 16 ∣ n →
    n ∉ ({0,7,19,67,191,235,265,347,888,2559} : Finset ℕ) →
    (∀ x y t : ℕ, 0 < t → IsSquare (2*(x:ℤ)-y) → n ≠ x^2+y^2+t^2) →
    1 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282561.main := by
  intro small large n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · subst n
      have := small 0 (by simp)
      exact ⟨by omega,fun _ => Or.inl (by simp)⟩
    by_cases hd : 16 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      rw [exact_scale]
      obtain ⟨pos,one⟩ := ih k (by omega)
      refine ⟨pos,fun h => ?_⟩
      rcases one h with mem|⟨j,m,hm,eq⟩
      · simp at mem; omega
      exact Or.inr ⟨j+1,m,hm,by rw [pow_succ',mul_assoc,← eq]⟩
    by_cases mem : n ∈ ({0,7,19,67,191,235,265,347,888,2559} : Finset ℕ)
    · have := small n mem
      rw [Finset.mem_insert] at mem
      exact ⟨by omega,fun _ => Or.inr ⟨0,n,mem.resolve_left zero,by simp⟩⟩
    have big : 1 < a n := by
      by_contra h
      apply h
      apply large n hd mem
      rintro x y t ht hs rfl
      exact h (axes x y t ht hs)
    exact ⟨by omega,fun he => by omega⟩

end OMA.R_oeis_a282561_R2
