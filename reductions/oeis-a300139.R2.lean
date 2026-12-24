import OMAStatements.S_oeis_a300139

/-!
For A300139, division of all four coordinates by four preserves the
exact count at every input divisible by 16. The first linear form
forces the second coordinate to be divisible by four after parity
forces it to be even. Scaling back propagates the finite uniqueness
certificates along all twenty infinite families. The second conjecture
also needs witnesses only at inputs indivisible by sixteen.
The parity lemmas adapt our A282014 argument in PR #303027.
-/
namespace OMA.R_oeis_a300139_R2
open OMA.S_oeis_a300139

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

lemma count_set (n : ℕ) : a n =
    {t : ℕ × ℕ × ℕ × ℕ | t.1^2+t.2.1^2+t.2.2.1^2+t.2.2.2^2=n ∧
      t.2.2.1 ≤ t.2.2.2 ∧ IsSquare (4*(t.1:ℤ)-3*t.2.1) ∧
      (IsSquare (10*t.1) ∨ IsSquare t.2.1)}.ncard := by
  classical
  unfold a
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨x,y,z,w⟩
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Set.mem_ofPred, IsSquare, sq]
  constructor
  · exact fun h => h.2
  · intro h
    have aux (b : ℕ) : b ≤ b*b := by nlinarith
    have := aux x
    have := aux y
    have := aux z
    have := aux w
    exact ⟨by have := h.1; omega,h⟩

theorem exact_scale (m : ℕ) : a (16*m) = a m := by
  let reps := fun n : ℕ => {t : ℕ × ℕ × ℕ × ℕ |
    t.1^2+t.2.1^2+t.2.2.1^2+t.2.2.2^2=n ∧ t.2.2.1 ≤ t.2.2.2 ∧
    IsSquare (4*(t.1:ℤ)-3*t.2.1) ∧ (IsSquare (10*t.1) ∨ IsSquare t.2.1)}
  let scale := fun t : ℕ × ℕ × ℕ × ℕ => (4*t.1,4*t.2.1,4*t.2.2.1,4*t.2.2.2)
  have im : scale '' reps m = reps (16*m) := by
    ext ⟨x,y,z,w⟩
    constructor
    · rintro ⟨⟨i,j,k,l⟩,⟨h,le,t,s⟩,eq⟩
      simp only [scale, Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      change i^2+j^2+k^2+l^2 = m at h
      refine ⟨?_,Nat.mul_le_mul_left _ le,?_,?_⟩
      · simp only; rw [← h]; ring
      · convert (int4 (4*(i:ℤ)-3*j)).mpr t using 1
        push_cast; ring
      · rcases s with s|s
        · left
          convert (square4 (10*i)).mpr s using 1
          simp only; ring
        · exact Or.inr ((square4 j).mpr s)
    · rintro ⟨h,le,t,s⟩
      change x^2+y^2+z^2+w^2 = 16*m at h
      change IsSquare (4*(x:ℤ)-3*y) at t
      obtain ⟨i,j,k,l,rfl,rfl,rfl,rfl,ha⟩ := halve (n:=4*m)
        (by omega : x^2+y^2+z^2+w^2 = 4*(4*m)) (Or.inl (by omega))
      have ej : j%2=0 := by
        obtain ⟨v,hv⟩ := t
        push_cast at hv
        have ev : Even (v*v) := ⟨4*(i:ℤ)-3*j,by omega⟩
        obtain ⟨b,hb⟩ := (Int.even_mul.mp ev).elim id id
        rw [hb] at hv
        have h4 : (b+b)*(b+b) = 4*(b*b) := by ring
        omega
      obtain ⟨c,b,d,e,rfl,rfl,rfl,rfl,hi⟩ :=
        halve (x:=j) (y:=i) (z:=k) (w:=l) (n:=m) (by omega) (Or.inr ej)
      simp only at le s
      refine ⟨(b,c,d,e),⟨by simp only; omega,?_,?_,?_⟩,?_⟩
      · change d ≤ e; omega
      · apply (int4 _).mp
        convert t using 1; push_cast; ring
      · rcases s with s|s
        · left
          apply (square4 _).mp
          convert s using 1; simp only; ring
        · right
          apply (square4 _).mp
          convert s using 1; simp only; ring
      · simp only [scale, Prod.mk.injEq]; omega
  rw [count_set,count_set]
  change (reps (16*m)).ncard = (reps m).ncard
  rw [← im]
  apply Set.ncard_image_of_injective
  rintro ⟨b,c,d,e⟩ ⟨i,j,k,l⟩ h
  simp only [scale,Prod.mk.injEq] at *
  omega

def H1 : Prop := ∀ n ∈ ({0,7,8,13,22,23,24,31,44,56,71,79,88,109,120,152,184,472,1912,6008,9080} : Finset ℕ), a n = 1

def H2 : Prop := ∀ n : ℕ, ¬ 16 ∣ n →
  n ∉ ({0,7,8,13,22,23,24,31,44,56,71,79,88,109,120,152,184,472,1912,6008,9080} : Finset ℕ) → 1 < a n

def H3 : Prop := ∀ n : ℕ, ¬ 16 ∣ n →
  ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧
    (IsSquare (5*x) ∨ IsSquare y)

theorem powers (k m : ℕ) : a (16^k*m) = a m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_assoc,exact_scale,ih]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a300139.main := by
  intro small large second
  let bases := ({0,7,8,13,22,23,24,31,44,56,71,79,88,109,120,152,184,472,1912,6008,9080} : Finset ℕ)
  have first (n : ℕ) : 0 < a n ∧ (a n = 1 → ∃ k : ℕ, ∃ m ∈ bases, n = 16^k*m) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases mem : n ∈ bases
      · exact ⟨by rw [small n mem]; decide,fun _ => ⟨0,n,mem,by simp⟩⟩
      have nz : n ≠ 0 := by rintro rfl; exact mem (by simp [bases])
      by_cases hd : 16 ∣ n
      · obtain ⟨k,rfl⟩ := hd
        rw [exact_scale]
        obtain ⟨pos,h1⟩ := ih k (by omega)
        refine ⟨pos,fun e => ?_⟩
        obtain ⟨j,m,hm,eq⟩ := h1 e
        exact ⟨j+1,m,hm,by rw [pow_succ',mul_assoc,← eq]⟩
      have := large n hd mem
      exact ⟨by omega,fun e => by omega⟩
  refine ⟨fun n => (first n).1,fun n => ⟨(first n).2,?_⟩,?_⟩
  · rintro ⟨k,m,hm,rfl⟩
    rw [powers,small m hm]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨0,0,0,0,rfl,⟨0,by norm_num⟩,Or.inr ⟨0,rfl⟩⟩
    by_cases hd : 16 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      obtain ⟨x,y,z,w,eq,⟨s,hs⟩,alt⟩ := ih k (by omega)
      refine ⟨4*x,4*y,4*z,4*w,by rw [← eq]; ring,⟨2*s,?_⟩,?_⟩
      · push_cast; linarith
      · rcases alt with a|a
        · left; rw [show 5*(4*x)=4*(5*x) by ring]; exact (square4 _).mpr a
        · exact Or.inr ((square4 _).mpr a)
    exact second n hd

end OMA.R_oeis_a300139_R2
