import OMAReductions.R_oeis_a262357_R1

-- Credit: @Deldor14. Parent reduction by @goldjoshua81-dev.
namespace OMA.R_oeis_a262357_R1_H2_R1
open OMA.S_oeis_a262357

private theorem residues : ∀ w x y z s : ZMod 4,
    w^2+x^2+y^2+z^2=0 → w^2*x^2+5*x^2*y^2+80*y^2*z^2+20*z^2*w^2=s*s →
    w.val%2=0 ∧ x.val%2=0 ∧ y.val%2=0 ∧ z.val%2=0 := by decide +kernel

private theorem halves {n w x y z : ℕ} (rep : P (4*n) w x y z) :
    2∣w ∧ 2∣x ∧ 2∣y ∧ 2∣z := by
  obtain ⟨_,sum,⟨s,sq⟩⟩ := rep
  have hsum := congrArg (fun t : ℕ => (t:ZMod 4)) sum
  have hsquare := congrArg (fun t : ℕ => (t:ZMod 4)) sq
  push_cast at hsum hsquare
  have zero : (4:ZMod 4)=0 := by decide
  rw [zero,zero_mul] at hsum
  have parity := residues w x y z s hsum hsquare
  simpa only [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 2∣4),Nat.dvd_iff_mod_eq_zero] using parity

private theorem cancel_square {v : ℕ} : IsSquare (16*v) ↔ IsSquare v := by
  constructor
  · rintro ⟨s,hs⟩
    have red := congrArg (fun t : ℕ => (t:ZMod 16)) hs
    push_cast at red
    have zero : (16:ZMod 16)=0 := by decide
    rw [zero,zero_mul] at red
    have test : ∀ t : ZMod 16, t*t=0 → t.val%4=0 := by decide +kernel
    have div : 4∣s := by
      simpa only [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 4∣16),Nat.dvd_iff_mod_eq_zero] using test s red.symm
    obtain ⟨r,rfl⟩ := div
    exact ⟨r,by nlinarith⟩
  · rintro ⟨s,rfl⟩
    exact ⟨4*s,by ring⟩

private theorem scale_iff (n w x y z : ℕ) :
    P (4*n) (2*w) (2*x) (2*y) (2*z) ↔ P n w x y z := by
  unfold P
  rw [show (2*w)^2+(2*x)^2+(2*y)^2+(2*z)^2=4*(w^2+x^2+y^2+z^2) by ring]
  rw [show (2*w)^2*(2*x)^2+5*(2*x)^2*(2*y)^2+80*(2*y)^2*(2*z)^2+20*(2*z)^2*(2*w)^2=
    16*(w^2*x^2+5*x^2*y^2+80*y^2*z^2+20*z^2*w^2) by ring,cancel_square]
  simp

/-- Doubling each coordinate is a bijection on the representation sets at n and 4n. -/
theorem four_mul (n : ℕ) : a (4*n)=a n := by
  let f : ℕ×ℕ×ℕ×ℕ → ℕ×ℕ×ℕ×ℕ := fun ⟨w,x,y,z⟩ => (2*w,2*x,2*y,2*z)
  have inj : Function.Injective f := by
    rintro ⟨w,x,y,z⟩ ⟨u,v,r,s⟩ eq
    simpa [f] using eq
  let S := fun n : ℕ => {t : ℕ×ℕ×ℕ×ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  have image_eq : f '' S n = S (4*n) := by
    ext ⟨w,x,y,z⟩
    constructor
    · rintro ⟨⟨u,v,r,s⟩,good,eq⟩
      change (2*u,2*v,2*r,2*s)=(w,x,y,z) at eq
      cases eq
      exact (scale_iff _ _ _ _ _).mpr good
    · intro good
      obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨r,rfl⟩,⟨s,rfl⟩⟩ := halves (show P (4*n) w x y z from good)
      exact ⟨(u,v,r,s),(scale_iff _ _ _ _ _).mp good,rfl⟩
  change (S (4*n)).ncard=(S n).ncard
  rw [← image_eq,Set.ncard_image_of_injective _ inj]

/-- Exact four-adic invariance, including multiplicities. -/
theorem four_pow_mul (k n : ℕ) : a (4^k*n)=a n := by
  induction k with
  | zero => simp
  | succ k ih => simpa [pow_succ',Nat.mul_assoc] using (four_mul (4^k*n)).trans ih


private theorem bounded_tuples (n : ℕ) :
    Set.Finite {t : ℕ×ℕ×ℕ×ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  let B := {j : ℕ | j<n+1}
  have finite : B.Finite := Set.finite_lt_nat _
  apply (finite.prod (finite.prod (finite.prod finite))).subset
  rintro ⟨w,x,y,z⟩ ⟨_,eq,_⟩
  change w<n+1 ∧ x<n+1 ∧ y<n+1 ∧ z<n+1
  have hw : w≤w^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) w
  have hx : x≤x^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) x
  have hy : y≤y^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) y
  have hz : z≤z^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) z
  change w^2+x^2+y^2+z^2=n at eq
  omega

private theorem positive_of_rep {n w x y z : ℕ} (rep : P n w x y z) : 0<a n :=
  (Set.ncard_pos (bounded_tuples n)).mpr ⟨(w,x,y,z), rep⟩

/-- Two nonzero square summands always give at least two different ordered tuples. -/
theorem two_squares (u v : ℕ) (hu : 0<u) (hv : 0<v) : 1<a (u^2+v^2) := by
  apply (Set.one_lt_ncard (bounded_tuples _)).mpr
  refine ⟨(u,v,0,0),?_,(u,0,v,0),?_,?_⟩
  · change P _ u v 0 0
    refine ⟨hu,by simp,u*v,by ring⟩
  · change P _ u 0 v 0
    refine ⟨hu,by simp,0,by ring⟩
  · intro eq
    have h := congrArg (fun t : ℕ×ℕ×ℕ×ℕ => t.2.1) eq
    change v=0 at h
    omega

/-- Three explicit binary quadratic families always have a representation. -/
theorem binary_families (u v : ℕ) (hu : 0<u) :
    0<a (u^2+v^2) ∧ 0<a (2*u^2+v^2) ∧ 0<a (5*u^2+v^2) := by
  constructor
  · apply positive_of_rep (w:=u) (x:=v) (y:=0) (z:=0)
    exact ⟨hu,by ring,u*v,by ring⟩
  constructor
  · apply positive_of_rep (w:=u) (x:=0) (y:=u) (z:=v)
    exact ⟨hu,by ring,10*u*v,by ring⟩
  · apply positive_of_rep (w:=2*u) (x:=v) (y:=u) (z:=0)
    exact ⟨by omega,by ring,3*u*v,by ring⟩

/-- Existence on primitive inputs outside three explicitly represented quadratic forms. -/
def H1 : Prop := ∀ n : ℕ, 0<n → ¬4∣n →
  (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) →
  ∃ w x y z : ℕ, P n w x y z

/-- Find a second tuple on primitive, nonexceptional inputs. Sums of two positive squares
already have two explicitly different tuples. -/
def H2 : Prop := ∀ n : ℕ, 0<n → ¬4∣n →
  n∉({1,3,11,43,547,763,1739,6783}:Finset ℕ) →
  (∀ u v : ℕ, 0<u → 0<v → n≠u^2+v^2) →
  ∀ t : ℕ×ℕ×ℕ×ℕ, P n t.1 t.2.1 t.2.2.1 t.2.2.2 →
  ∃ s : ℕ×ℕ×ℕ×ℕ, P n s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ s≠t

theorem main : H1 → H2 → OMA.R_oeis_a262357_R1.H2 := by
  intro first second n hn
  obtain ⟨k,m,primitive,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n≠0) 4 (by decide)
  have hm : 0 < m := by
    by_contra! h
    have zero : m=0 := by omega
    simp [zero] at primitive
  have value : a n=a m := by rw [eq,four_pow_mul]
  have exists_rep : 0<a m := by
    by_cases forms : ∃ u v : ℕ, 0<u ∧ (m=u^2+v^2 ∨ m=2*u^2+v^2 ∨ m=5*u^2+v^2)
    · obtain ⟨u,v,hu,e | e | e⟩ := forms
      · simpa only [e] using (binary_families u v hu).1
      · simpa only [e] using (binary_families u v hu).2.1
      · simpa only [e] using (binary_families u v hu).2.2
    · have avoid : ∀ u v : ℕ, 0<u → m≠u^2+v^2 ∧ m≠2*u^2+v^2 ∧ m≠5*u^2+v^2 := by
        intro u v hu
        exact ⟨fun h => forms ⟨u,v,hu,Or.inl h⟩,fun h => forms ⟨u,v,hu,Or.inr (Or.inl h)⟩,
          fun h => forms ⟨u,v,hu,Or.inr (Or.inr h)⟩⟩
      obtain ⟨w,x,y,z,rep⟩ := first m hm primitive avoid
      exact positive_of_rep rep
  refine ⟨by simpa only [value] using exists_rep,?_⟩
  intro singleton
  have one : a m=1 := value.symm.trans singleton
  refine ⟨k,m,?_,eq⟩
  by_contra outside
  have avoid : ∀ u v : ℕ, 0<u → 0<v → m≠u^2+v^2 := by
    intro u v hu hv eqm
    have large := two_squares u v hu hv
    rw [← eqm,one] at large
    omega
  obtain ⟨t,ht⟩ := (Set.ncard_pos (bounded_tuples m)).mp exists_rep
  obtain ⟨s,hs,ne⟩ := second m hm primitive outside avoid t ht
  have two : 1<a m := (Set.one_lt_ncard (bounded_tuples m)).mpr ⟨s,hs,t,ht,ne⟩
  omega

end OMA.R_oeis_a262357_R1_H2_R1
