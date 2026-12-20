import OMAStatements.S_oeis_a273404

/-!
For Sun's A273404, scaling every coordinate by four preserves the
representation count exactly. Modulo eight all coordinates must be even,
then the square condition forces the first coordinate to be divisible
by four. A second parity argument forces the other three as well.

Only inputs indivisible by sixteen remain. Through the largest listed
exception it suffices to exhibit one or two tuples. Above it the remaining
claim is a uniform lower bound of two on this restricted domain.
-/

namespace OMA.R_oeis_a273404_R2
open OMA.S_oeis_a273404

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

theorem exact_scale (m : ℕ) : a (16*m) = a m := by
  let reps := fun n => {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  let scale := fun t : ℕ × ℕ × ℕ × ℕ => (4*t.1,4*t.2.1,4*t.2.2.1,4*t.2.2.2)
  have im : scale '' reps m = reps (16*m) := by
    ext ⟨x,y,z,w⟩
    constructor
    · rintro ⟨⟨i,j,k,l⟩,⟨le,t,h⟩,eq⟩
      simp only [scale, Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      change i^2+j^2+k^2+l^2 = m at h
      refine ⟨Nat.mul_le_mul_left _ le,?_,?_⟩
      · convert (square4 (i+24*j)).mpr t using 1
        simp only; ring
      · simp only; rw [← h]; ring
    · rintro ⟨le,t,h⟩
      change x^2+y^2+z^2+w^2 = 16*m at h
      change IsSquare (x+24*y) at t
      obtain ⟨i,j,k,l,rfl,rfl,rfl,rfl,ha⟩ := halve (n:=4*m)
        (by omega : x^2+y^2+z^2+w^2 = 4*(4*m)) (Or.inl (by omega))
      have ei : i%2=0 := by
        obtain ⟨v,hv⟩ := t
        rw [← sq] at hv
        have := residues v
        omega
      obtain ⟨b,c,d,e,rfl,rfl,rfl,rfl,hi⟩ := halve ha (Or.inr ei)
      simp only at le
      refine ⟨(b,c,d,e),⟨?_,(square4 (b+24*c)).mp ?_,hi⟩,?_⟩
      · change d ≤ e; omega
      · convert t using 1; ring
      · simp only [scale, Prod.mk.injEq]; omega
  change (reps (16*m)).ncard = (reps m).ncard
  rw [← im]
  apply Set.ncard_image_of_injective
  rintro ⟨b,c,d,e⟩ ⟨i,j,k,l⟩ h
  simp only [scale,Prod.mk.injEq] at *
  omega

lemma finite_reps (m : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P m t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply (Set.finite_Iic (m,m,m,m)).subset
  rintro ⟨x,y,z,w⟩ ⟨_,_,h⟩
  change x^2+y^2+z^2+w^2=m at h
  change x ≤ m ∧ y ≤ m ∧ z ≤ m ∧ w ≤ m
  have aux (b : ℕ) : b ≤ b^2 := Nat.le_self_pow (by decide) _
  have := aux x
  have := aux y
  have := aux z
  have := aux w
  omega

def H1 : Prop := ∀ n : ℕ, n ≤ 632 → ¬ 16 ∣ n →
    ∃ u v : ℕ × ℕ × ℕ × ℕ, P n u.1 u.2.1 u.2.2.1 u.2.2.2 ∧
      P n v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
      (u ≠ v ∨ n ∈ ({8,12,23,24,47,71,168,344,632} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, 632 < n → ¬ 16 ∣ n → 1 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273404.main := by
  intro small large n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨(Set.ncard_pos (finite_reps 0)).mpr ⟨(0,0,0,0),le_rfl,⟨0,rfl⟩,rfl⟩,
        fun _ => Or.inl rfl⟩
    by_cases hd : 16 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      rw [exact_scale]
      obtain ⟨pos,one⟩ := ih k (by omega)
      refine ⟨pos,fun h => Or.inr ?_⟩
      rcases one h with he|⟨j,m,hm,eq⟩
      · omega
      exact ⟨j+1,m,hm,by rw [pow_succ',mul_assoc,← eq]⟩
    by_cases b : n ≤ 632
    · obtain ⟨u,v,hu,hv,alt⟩ := small n b hd
      refine ⟨(Set.ncard_pos (finite_reps n)).mpr ⟨u,hu⟩,fun h => Or.inr ?_⟩
      rcases alt with ne|mem
      · have lt : 1 < a n := (Set.one_lt_ncard_iff (finite_reps n)).mpr ⟨u,v,hu,hv,ne⟩
        omega
      exact ⟨0,n,mem,by simp⟩
    have := large n (by omega) hd
    exact ⟨by omega,fun he => by omega⟩

end OMA.R_oeis_a273404_R2
