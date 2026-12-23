import OMAStatements.S_oeis_a272332

/-!
For the cubic F, F(u,t²,0) and F(t²,0,u) are both squares. These
give distinct representations even when the first two squares agree.
The other family F(t²,t²,u) allows a swap with the positive coordinate.
Credit to @wzwzwz9394 (desk #2434387) for the two families and scaling
observation. The parity argument adapts our A272332 proof.
-/
namespace OMA.R_oeis_a272332_R1
open OMA.S_oeis_a272332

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


private lemma even_half (b : ℕ) (h : IsSquare (2*b)) : b%2=0 := by
  obtain ⟨v,hv⟩ := h
  rw [← sq] at hv
  have := residues v
  omega

private lemma scaled (m i j k l : ℕ) :
    P (16*m) (4*i) (4*j) (4*k) (4*l) ↔ P m i j k l := by
  unfold P
  rw [show (4*i)^2+(4*j)^2+(4*k)^2+(4*l)^2 =
      16*(i^2+j^2+k^2+l^2) by ring,
      show 36*(4*j)^2*(4*k)+12*(4*k)^2*(4*l)+(4*l)^2*(4*j) =
        4*(4*(4*(36*j^2*k+12*k^2*l+l^2*j))) by ring]
  simp only [square4,mul_right_inj' (show (16:ℕ) ≠ 0 by decide)]
  rw [show 0 < 4*i ↔ 0 < i by omega]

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
      have h := hp.2.2
      obtain ⟨i,j,k,l,rfl,rfl,rfl,rfl,ha⟩ := halve (n:=4*m)
        (by omega : x^2+y^2+z^2+w^2 = 4*(4*m)) (Or.inl (by omega))
      have hc := hp.2.1
      rw [show 36*(2*j)^2*(2*k)+12*(2*k)^2*(2*l)+(2*l)^2*(2*j) =
        4*(2*(36*j^2*k+12*k^2*l+l^2*j)) by ring] at hc
      have ev := even_half _ ((square4 _).mp hc)
      have ei : i%2=0 := by
        by_contra hi
        have hj : j%2=1 := by
          by_contra hj
          obtain ⟨_,_,_,_,_,e,_,_,_⟩ :=
            halve (x:=j) (y:=i) (z:=k) (w:=l) (n:=m) (by omega) (Or.inr (by omega))
          omega
        have hl : l%2=1 := by
          by_contra hl
          obtain ⟨_,_,_,_,_,e,_,_,_⟩ :=
            halve (x:=l) (y:=i) (z:=k) (w:=j) (n:=m) (by omega) (Or.inr (by omega))
          omega
        simp [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,hj,hl] at ev
      obtain ⟨b,c,d,e,rfl,rfl,rfl,rfl,_⟩ := halve ha (Or.inr ei)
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
  rintro ⟨x,y,z,w⟩ ⟨_,_,h⟩
  change x^2+y^2+z^2+w^2=m at h
  change x ≤ m ∧ y ≤ m ∧ z ≤ m ∧ w ≤ m
  have aux (b : ℕ) : b ≤ b^2 := Nat.le_self_pow (by decide) _
  have := aux x
  have := aux y
  have := aux z
  have := aux w
  omega

def H1 : Prop := ∀ n : ℕ, n ≤ 10264 → ¬ 16 ∣ n →
    ∃ u v : ℕ × ℕ × ℕ × ℕ, P n u.1 u.2.1 u.2.2.1 u.2.2.2 ∧
      P n v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
      (u ≠ v ∨ n ∈ ({1,79,591,599,1752,1839,10264} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, 10264 < n → ¬ 16 ∣ n →
  (∀ w u t : ℕ, 0 < w → 0 < u+t → n ≠ w^2+u^2+t^4) →
  (∀ w u t : ℕ, 0 < w → 0 < u → w ≠ u → n ≠ w^2+u^2+2*t^4) →
  1 < a n

theorem pair_one (w u t : ℕ) (hw : 0 < w) (ht : 0 < u+t) :
    1 < a (w^2+u^2+t^4) := by
  apply (Set.one_lt_ncard_iff (finite_reps _)).mpr
  refine ⟨(w,u,t^2,0),(w,t^2,0,u),⟨hw,⟨6*u*t,?_⟩,?_⟩,⟨hw,⟨u*t,?_⟩,?_⟩,?_⟩
  · simp only; ring
  · simp only; ring
  · simp only; ring
  · simp only; ring
  · intro h
    simp only [Prod.mk.injEq] at h
    have := Nat.le_self_pow (by decide : 2 ≠ 0) t
    omega

theorem pair_two (w u t : ℕ) (hw : 0 < w) (hu : 0 < u) (ne : w ≠ u) :
    1 < a (w^2+u^2+2*t^4) := by
  apply (Set.one_lt_ncard_iff (finite_reps _)).mpr
  refine ⟨(w,t^2,t^2,u),(u,t^2,t^2,w),⟨hw,⟨t*(6*t^2+u),?_⟩,?_⟩,
    ⟨hu,⟨t*(6*t^2+w),?_⟩,?_⟩,?_⟩
  · simp only; ring
  · simp only; ring
  · simp only; ring
  · simp only; ring
  · exact fun h => ne (congrArg Prod.fst h)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272332.main := by
  intro small large n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hd : 16 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      rw [exact_scale]
      obtain ⟨pos,one⟩ := ih k (by omega) (by omega)
      refine ⟨pos,fun h => ?_⟩
      obtain ⟨j,m,hm,eq⟩ := one h
      exact ⟨j+1,m,hm,by rw [pow_succ',mul_assoc,← eq]⟩
    by_cases b : n ≤ 10264
    · obtain ⟨u,v,hu,hv,alt⟩ := small n b hd
      refine ⟨(Set.ncard_pos (finite_reps n)).mpr ⟨u,hu⟩,fun h => ?_⟩
      rcases alt with ne|mem
      · have lt : 1 < a n := (Set.one_lt_ncard_iff (finite_reps n)).mpr ⟨u,v,hu,hv,ne⟩
        omega
      exact ⟨0,n,mem,by simp⟩
    have big : 1 < a n := by
      by_contra h
      apply h
      apply large n (by omega) hd
      · rintro w u t hw ht rfl
        exact h (pair_one w u t hw ht)
      · rintro w u t hw hu ne rfl
        exact h (pair_two w u t hw hu ne)
    exact ⟨by omega,fun he => by omega⟩

end OMA.R_oeis_a272332_R1
