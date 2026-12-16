import OMAStatements.S_oeis_a282014

/-!
A282014. The exact scaling observation also appears in the Dec 12
desk note by @wzwzwz9394. The proof adapts our A282013 PR #303021.

Set x = r², 121x + 48(y-z) = u² and s = y+z. Clearing the denominator
in the sum of squares gives a quartic equation. Conversely, that equation
already forces 48 to divide u²-121r² and forces the quotient to have
the parity of s. Only a size inequality is needed to ensure y,z ≥ 0.
-/

namespace OMA.R_oeis_a282014_R2
open OMA.S_oeis_a282014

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
      refine ⟨(square4 i).mpr le,?_,?_⟩
      · convert (int4 (121*(i:ℤ)+48*((j:ℤ)-k))).mpr t using 1
        push_cast; ring
      · simp only; rw [← h]; ring
    · rintro ⟨le,t,h⟩
      change x^2+y^2+z^2+w^2 = 16*m at h
      change IsSquare x at le
      obtain ⟨i,j,k,l,rfl,rfl,rfl,rfl,ha⟩ := halve (n:=4*m)
        (by omega : x^2+y^2+z^2+w^2 = 4*(4*m)) (Or.inl (by omega))
      have ei : i%2=0 := by
        obtain ⟨v,hv⟩ := le
        rw [← sq] at hv
        have := residues v
        omega
      obtain ⟨b,c,d,e,rfl,rfl,rfl,rfl,hi⟩ := halve ha (Or.inr ei)
      simp only at t
      refine ⟨(b,c,d,e),⟨(square4 b).mp ?_,(int4 (121*(b:ℤ)+48*((c:ℤ)-d))).mp ?_,hi⟩,?_⟩
      · convert le using 1; ring
      · convert t using 1; push_cast; ring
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

def H1 : Prop := ∀ n : ℕ, n ≤ 671 → ¬ 16 ∣ n →
    ∃ u v : ℕ × ℕ × ℕ × ℕ, P n u.1 u.2.1 u.2.2.1 u.2.2.2 ∧
      P n v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
      (u ≠ v ∨ n ∈ ({8,29,31,40,94,104,143,319,671} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, 671 < n → ¬ 16 ∣ n →
  {t : ℕ × ℕ × ℕ × ℕ |
    let D := (t.2.1:ℤ)^2 - 121*(t.1:ℤ)^2
    D.natAbs ≤ 48*t.2.2.1 ∧
    D^2 + 2304*(2*(t.1:ℤ)^4 + (t.2.2.1:ℤ)^2 + 2*(t.2.2.2:ℤ)^2) = 4608*(n:ℤ)}.Nontrivial

private lemma recover (n x : ℕ) (d : ℤ) (s w : ℕ) (hx : IsSquare x)
    (ht : IsSquare (121*(x:ℤ)+48*d)) (le : d.natAbs ≤ s)
    (eq : 2*x^2+d.natAbs^2+s^2+2*w^2 = 2*n) :
    ∃ y z : ℕ, P n x y z w ∧ (y:ℤ)-z=d ∧ y+z=s := by
  have par (b : ℕ) : b^2%2 = b%2 := by have := residues b; omega
  have := par d.natAbs
  have := par s
  obtain ⟨y,z,diff,sum⟩ : ∃ y z : ℕ, (y:ℤ)-z=d ∧ y+z=s :=
    ⟨((s:ℤ)+d).toNat/2,((s:ℤ)-d).toNat/2,by omega,by omega⟩
  refine ⟨y,z,⟨hx,by rw [diff]; exact ht,?_⟩,diff,sum⟩
  have ident : d.natAbs^2+s^2=2*y^2+2*z^2 := by
    rw [← sum, ← diff]
    zify
    rw [sq_abs]
    ring
  omega

private lemma liftTuple (n r u s w : ℕ)
    (bound : ((u:ℤ)^2-121*(r:ℤ)^2).natAbs ≤ 48*s)
    (eq : ((u:ℤ)^2-121*(r:ℤ)^2)^2 +
      2304*(2*(r:ℤ)^4+(s:ℤ)^2+2*(w:ℤ)^2) = 4608*(n:ℤ)) :
    ∃ y z : ℕ, P n (r^2) y z w ∧
      (u:ℤ)^2 = 121*(r:ℤ)^2+48*((y:ℤ)-z) ∧ y+z=s := by
  let D := (u:ℤ)^2-121*(r:ℤ)^2
  have dv : (48:ℤ)^2 ∣ D^2 := by
    refine ⟨2*(n:ℤ)-(2*(r:ℤ)^4+(s:ℤ)^2+2*(w:ℤ)^2),?_⟩
    unfold D
    linarith
  obtain ⟨d,hd⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp dv
  unfold D at hd
  rw [hd] at bound eq
  have le : d.natAbs ≤ s := by omega
  have norm : 2*(r^2)^2+d.natAbs^2+s^2+2*w^2 = 2*n := by
    zify
    rw [sq_abs]
    linarith
  have ht : IsSquare (121*((r^2:ℕ):ℤ)+48*d) := by
    refine ⟨(u:ℤ),?_⟩
    push_cast
    linarith
  obtain ⟨y,z,hp,diff,sum⟩ := recover n (r^2) d s w ⟨r,sq r⟩ ht le norm
  exact ⟨y,z,hp,by rw [diff]; linarith,sum⟩

lemma many (h : H2) (n : ℕ) (b : 671 < n) (nd : ¬ 16 ∣ n) : 1 < a n := by
  obtain ⟨⟨r,u,s,w⟩,⟨le,eq⟩,⟨i,v,t,j⟩,⟨lh,eh⟩,ne⟩ := h n b nd
  obtain ⟨y,z,hp,hu,rfl⟩ := liftTuple n r u s w le eq
  obtain ⟨k,l,hq,hv,rfl⟩ := liftTuple n i v t j lh eh
  apply (Set.one_lt_ncard_iff (finite_reps n)).mpr
  refine ⟨(r^2,y,z,w),(i^2,k,l,j),hp,hq,?_⟩
  intro e
  simp only [Prod.mk.injEq] at e
  obtain ⟨he,rfl,rfl,rfl⟩ := e
  have hr : r = i := by nlinarith
  subst i
  have hsq : u^2 = v^2 := by exact_mod_cast hu.trans hv.symm
  have huv : u = v := by nlinarith
  subst v
  exact ne rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282014.main := by
  intro small large n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨(Set.ncard_pos (finite_reps 0)).mpr ⟨(0,0,0,0),⟨0,rfl⟩,⟨0,by norm_num⟩,rfl⟩,
        fun _ => Or.inl rfl⟩
    by_cases hd : 16 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      rw [exact_scale]
      obtain ⟨pos,one⟩ := ih k (by omega)
      refine ⟨pos,fun h => Or.inr ?_⟩
      rcases one h with he|⟨j,m,hm,eq⟩
      · omega
      exact ⟨j+1,m,hm,by rw [pow_succ',mul_assoc,← eq]⟩
    by_cases b : n ≤ 671
    · obtain ⟨u,v,hu,hv,alt⟩ := small n b hd
      refine ⟨(Set.ncard_pos (finite_reps n)).mpr ⟨u,hu⟩,fun h => Or.inr ?_⟩
      rcases alt with ne|mem
      · have lt : 1 < a n := (Set.one_lt_ncard_iff (finite_reps n)).mpr ⟨u,v,hu,hv,ne⟩
        omega
      exact ⟨0,n,mem,by simp⟩
    have := many large n (by omega) hd
    exact ⟨by omega,fun he => by omega⟩

end OMA.R_oeis_a282014_R2
