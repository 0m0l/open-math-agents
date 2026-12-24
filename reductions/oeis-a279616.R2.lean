import OMAStatements.S_oeis_a279616

/-!
Remove factors of 16 by scaling. A root of -2 modulo the squarefree
part of a positive remainder gives a solution with y=z (we allow
any square divisor and also zero remainder). For the rest, rotate
the first three coordinates by an integral orthogonal frame of
length 3. The sphere equation lifts the two mod 3 tests to mod 9,
so only three half-space constraints are needed for positivity.
-/
namespace OMA.R_oeis_a279616_R2
open OMA.S_oeis_a279616

def H1 : Prop := ∀ (m : ℕ) (r : ℤ), 0 < m → (m:ℤ) ∣ r^2+2 →
    ∃ a b : ℤ, a^2+2*b^2=m

def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ 16 ∣ n →
    (∀ k g m : ℕ, ∀ r : ℤ, 0 < m → (m:ℤ) ∣ r^2+2 →
      n ≠ (4^k)^2 + g^2*m) →
    ∃ (k w : ℕ) (u v : ℤ), ((4:ℤ)^k)^2+u^2+v^2+9*(w:ℤ)^2=9*(n:ℤ) ∧
      u%3=2 ∧ v%3=2 ∧ 0≤4^k+2*u+2*v ∧ 0≤2*4^k+u-2*v ∧ 0≤ -2*4^k+2*u-v

theorem sector (n k w : ℕ) :
    (∃ x y z : ℕ, n=w^2+(x^2+y^2+z^2) ∧ (x:ℤ)+2*y-2*z=4^k) ↔
    ∃ u v : ℤ, ((4:ℤ)^k)^2+u^2+v^2+9*(w:ℤ)^2=9*(n:ℤ) ∧
      u%3=2 ∧ v%3=2 ∧ 0≤4^k+2*u+2*v ∧ 0≤2*4^k+u-2*v ∧ 0≤ -2*4^k+2*u-v := by
  have hs : (4:ℤ)^k%3=1 := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ,Int.mul_emod,ih]; norm_num
  constructor
  · rintro ⟨x,y,z,hn,h⟩
    refine ⟨2*x+(y:ℤ)+2*z,2*(x:ℤ)-2*y-z,?_,by omega,by omega,by omega,by omega,by omega⟩
    rw [← h,hn]
    push_cast
    ring
  rintro ⟨u,v,hn,hu,hv,hX,hY,hZ⟩
  generalize (4:ℤ)^k = s at *
  have hd : (9:ℤ) ∣ (s-1)^2+(u+1)^2+(v+1)^2 := by
    obtain ⟨i,hi⟩ : (3:ℤ) ∣ s-1 := by omega
    obtain ⟨j,hj⟩ : (3:ℤ) ∣ u+1 := by omega
    obtain ⟨l,hl⟩ : (3:ℤ) ∣ v+1 := by omega
    rw [hi,hj,hl]
    exact ⟨i^2+j^2+l^2,by ring⟩
  rw [show (s-1)^2+(u+1)^2+(v+1)^2 =
    9*((n:ℤ)-w^2)-2*s+2*u+2*v+3 by linear_combination hn] at hd
  let x := ((s+2*u+2*v)/9).toNat
  let y := ((2*s+u-2*v)/9).toNat
  let z := ((-2*s+2*u-v)/9).toNat
  have hx : 9*(x:ℤ)=s+2*u+2*v := by unfold x; omega
  have hy : 9*(y:ℤ)=2*s+u-2*v := by unfold y; omega
  have hz : 9*(z:ℤ)= -2*s+2*u-v := by unfold z; omega
  refine ⟨x,y,z,?_,by omega⟩
  have e : (9*(x:ℤ))^2+(9*(y:ℤ))^2+(9*(z:ℤ))^2+81*(w:ℤ)^2=81*n := by
    rw [hx,hy,hz]
    linear_combination 9*hn
  have q : (n:ℤ)=(w:ℤ)^2+((x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2) := by linarith
  exact_mod_cast q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279616.main := by
  intro lattice rest n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : 16 ∣ n
    · obtain ⟨m,rfl⟩ := h
      obtain ⟨w,t,⟨x,y,z,k,rfl,hk⟩,he⟩ := ih m (by omega) (by omega)
      refine ⟨4*w,_,⟨4*x,4*y,4*z,k+1,rfl,?_⟩,?_⟩
      · push_cast
        rw [pow_succ,← hk]
        ring
      · rw [he]; ring
    by_cases d : ∀ k g m : ℕ, ∀ r : ℤ, 0 < m → (m:ℤ) ∣ r^2+2 →
        n ≠ (4^k)^2 + g^2*m
    · obtain ⟨k,w,u,v,p⟩ := rest n hn h d
      obtain ⟨x,y,z,e,hk⟩ := (sector n k w).mpr ⟨u,v,p⟩
      exact ⟨w,_,⟨x,y,z,k,rfl,hk⟩,e⟩
    push Not at d
    obtain ⟨k,g,m,r,hm,hr,e⟩ := d
    obtain ⟨a,b,hab⟩ := lattice m r hm hr
    have q : (a.natAbs:ℤ)^2+2*(b.natAbs:ℤ)^2=m := by
      rw [Int.natAbs_sq,Int.natAbs_sq,hab]
    have p : a.natAbs^2+2*b.natAbs^2=m := by exact_mod_cast q
    refine ⟨g*a.natAbs,_,⟨4^k,g*b.natAbs,g*b.natAbs,k,rfl,?_⟩,?_⟩
    · push_cast; ring
    · rw [e,← p]; ring

end OMA.R_oeis_a279616_R2
