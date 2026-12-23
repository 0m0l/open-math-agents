import OMAStatements.S_oeis_a282463

/-!
Two distinct diagonal square coordinates give paired representations
when their doubled fourth powers differ by a difference of squares.
The finite range ends at the largest sporadic exception. Scaling and
the extra witnesses at sixteen times each sporadic base follow the
strategy of @12fn (desk #2680185), with transport as in @math3matica
(desk #570286) and the finite-set argument adapted from our A300791.
-/
namespace OMA.R_oeis_a282463_R2
open OMA.S_oeis_a282463

lemma finite_reps (m : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P m t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply (Set.finite_Iic (m,m,m,m)).subset
  rintro ⟨x,y,z,w⟩ ⟨_,_,_,_,h⟩
  change x^2+y^2+z^2+w^2=m at h
  change x ≤ m ∧ y ≤ m ∧ z ≤ m ∧ w ≤ m
  have aux (b : ℕ) : b ≤ b^2 := Nat.le_self_pow (by decide) _
  have := aux x
  have := aux y
  have := aux z
  have := aux w
  omega

def H1 : Prop := ∀ n : ℕ, n ≤ 3911 → ¬ 16 ∣ n →
    ∃ u v : ℕ × ℕ × ℕ × ℕ, P n u.1 u.2.1 u.2.2.1 u.2.2.2 ∧
      P n v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
      (u ≠ v ∨ n ∈ ({1,3,43,723,1723,3571,3911,7,23,31,71,79,143,303,1591} : Finset ℕ))


def H2 : Prop := ∀ n : ℕ, 3911 < n → ¬ 16 ∣ n →
  (∀ u v r s w : ℕ, u < v → 2*u^4+r^2 = 2*v^4+s^2 → n ≠ 2*u^4+r^2+w^2) →
  1 < a n

theorem diag (u r w : ℕ) :
    P (2*u^4+r^2+w^2) (u^2) (u^2) (min r w) (max r w) := by
  refine ⟨rfl,min_le_max,⟨u,sq u⟩,⟨8*u^2,by ring⟩,?_⟩
  rcases le_total r w with h|h
  · rw [min_eq_left h,max_eq_right h]; ring
  · rw [min_eq_right h,max_eq_left h]; ring

theorem paired (u v r s w : ℕ) (lt : u < v)
    (eq : 2*u^4+r^2 = 2*v^4+s^2) : 1 < a (2*u^4+r^2+w^2) := by
  have h := diag v s w
  rw [← eq] at h
  apply (Set.one_lt_ncard_iff (finite_reps _)).mpr
  refine ⟨(u^2,u^2,min r w,max r w),(v^2,v^2,min s w,max s w),diag u r w,h,?_⟩
  intro e
  simp only [Prod.mk.injEq] at e
  nlinarith [e.1]

theorem family (w : ℕ) : 1 < a (1683+w^2) :=
  paired 1 3 41 39 w (by decide) (by decide)

theorem scale_le (m : ℕ) : a m ≤ a (16*m) := by
  let reps := fun n => {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  let scale := fun t : ℕ × ℕ × ℕ × ℕ => (4*t.1,4*t.2.1,4*t.2.2.1,4*t.2.2.2)
  have inj : Function.Injective scale := by
    rintro ⟨b,c,d,e⟩ ⟨i,j,k,l⟩ h
    simp only [scale,Prod.mk.injEq] at *
    omega
  change (reps m).ncard ≤ (reps (16*m)).ncard
  rw [← Set.ncard_image_of_injective (reps m) inj]
  apply Set.ncard_le_ncard _ (finite_reps _)
  rintro _ ⟨⟨x,y,z,w⟩,hp,rfl⟩
  change P m x y z w at hp
  obtain ⟨_,le,⟨b,hb⟩,⟨c,hc⟩,he⟩ := hp
  change P (16*m) (4*x) (4*y) (4*z) (4*w)
  refine ⟨by omega,by omega,⟨2*b,by rw [hb]; ring⟩,⟨4*c,?_⟩,?_⟩
  · rw [show (4*x)^2+62*(4*x)*(4*y)+(4*y)^2 = 16*(x^2+62*x*y+y^2) by ring,hc]
    ring
  · rw [← he]; ring

private lemma extra (m : ℕ) (hm : m ∈ ({1,3,43,723,1723,3571,3911} : Finset ℕ)) :
    1 < a (16*m) := by
  apply (Set.one_lt_ncard_iff (finite_reps _)).mpr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(0, 0, 0, 4),(0, 4, 0, 0),⟨rfl,by decide,⟨0,rfl⟩,⟨0,rfl⟩,rfl⟩,⟨rfl,by decide,⟨0,rfl⟩,⟨4,rfl⟩,rfl⟩,by decide⟩
  · exact ⟨(0, 4, 4, 4),(4, 0, 4, 4),⟨rfl,by decide,⟨0,rfl⟩,⟨4,rfl⟩,rfl⟩,⟨rfl,by decide,⟨2,rfl⟩,⟨4,rfl⟩,rfl⟩,by decide⟩
  · exact ⟨(0, 12, 12, 20),(0, 20, 12, 12),⟨rfl,by decide,⟨0,rfl⟩,⟨12,rfl⟩,rfl⟩,⟨rfl,by decide,⟨0,rfl⟩,⟨20,rfl⟩,rfl⟩,by decide⟩
  · exact ⟨(0, 4, 76, 76),(0, 20, 52, 92),⟨rfl,by decide,⟨0,rfl⟩,⟨4,rfl⟩,rfl⟩,⟨rfl,by decide,⟨0,rfl⟩,⟨20,rfl⟩,rfl⟩,by decide⟩
  · exact ⟨(0, 12, 100, 132),(0, 36, 44, 156),⟨rfl,by decide,⟨0,rfl⟩,⟨12,rfl⟩,rfl⟩,⟨rfl,by decide,⟨0,rfl⟩,⟨36,rfl⟩,rfl⟩,by decide⟩
  · exact ⟨(0, 12, 36, 236),(0, 12, 124, 204),⟨rfl,by decide,⟨0,rfl⟩,⟨12,rfl⟩,rfl⟩,⟨rfl,by decide,⟨0,rfl⟩,⟨12,rfl⟩,rfl⟩,by decide⟩
  · exact ⟨(36, 12, 40, 244),(36, 168, 116, 140),⟨rfl,by decide,⟨6,rfl⟩,⟨168,rfl⟩,rfl⟩,⟨rfl,by decide,⟨6,rfl⟩,⟨636,rfl⟩,rfl⟩,by decide⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282463.main := by
  intro small large n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · subst n
      refine ⟨(Set.ncard_pos (finite_reps 0)).mpr ⟨(0,0,0,0),rfl,le_rfl,⟨0,rfl⟩,⟨0,rfl⟩,rfl⟩,
        fun _ => Or.inl (by simp)⟩
    by_cases hd : 16 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      obtain ⟨pos,one⟩ := ih k (by omega)
      have le := scale_le k
      refine ⟨by omega,fun h => ?_⟩
      rcases one (by omega) with mem|⟨j,m,hm,eq⟩
      · rw [Finset.mem_insert] at mem
        exact False.elim ((extra k (mem.resolve_left (by omega))).ne h.symm)
      exact Or.inr ⟨j+1,m,hm,by rw [pow_succ',mul_assoc,← eq]⟩
    by_cases b : n ≤ 3911
    · obtain ⟨u,v,hu,hv,alt⟩ := small n b hd
      refine ⟨(Set.ncard_pos (finite_reps n)).mpr ⟨u,hu⟩,fun h => ?_⟩
      rcases alt with ne|mem
      · have lt : 1 < a n := (Set.one_lt_ncard_iff (finite_reps n)).mpr ⟨u,v,hu,hv,ne⟩
        omega
      have split : n ∈ ({0,1,3,43,723,1723,3571,3911} : Finset ℕ) ∨
          n ∈ ({7,23,31,71,79,143,303,1591} : Finset ℕ) := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at mem ⊢
        tauto
      exact split.imp_right fun h => ⟨0,n,h,by simp⟩
    have big : 1 < a n := by
      by_contra h
      apply h
      apply large n (by omega) hd
      rintro u v r s w lt eq rfl
      exact h (paired u v r s w lt eq)
    exact ⟨by omega,fun he => by omega⟩

end OMA.R_oeis_a282463_R2
