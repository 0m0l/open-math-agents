import OMAReductions.R_oeis_a177356_R1_H1_R3

-- Reduction oeis-a177356.R1.H1.R3.H2.R1 of step oeis-a177356.R1.H1.R3.H2
-- Credit: @JavaClass17
-- At n = 4*a - 2 the first update wraps at 2*a. Within each half,
-- subtracting a changes the first remainder by 2*a, lost at step two.
namespace OMA.R_oeis_a177356_R1_H1_R3_H2_R1
open OMA.S_oeis_a177356 (rumorSeq)

private theorem shiftRow (n x s t : Nat) :
    rumorSeq 2 n x (s+t) = rumorSeq 2 (n+s) (rumorSeq 2 n x s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change 2*rumorSeq 2 n x (s+t)%(s+t+1+n) =
      2*rumorSeq 2 (n+s) (rumorSeq 2 n x s) t%(t+1+(n+s))
    rw [ih, show s+t+1+n=t+1+(n+s) by omega]

private theorem zeroRow (n t : Nat) : rumorSeq 2 n 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [rumorSeq,ih]

private theorem transfers (n x y d : Nat) (eq : rumorSeq 2 n x d = rumorSeq 2 n y d)
    (hy : ∃ t, rumorSeq 2 n y t = 0) : ∃ t, rumorSeq 2 n x t = 0 := by
  obtain ⟨t,ht⟩ := hy
  exact ⟨d+t, by rw [shiftRow,eq,← shiftRow,Nat.add_comm d t,shiftRow,ht,zeroRow]⟩

theorem pair_merge (n a x : Nat) (hn : 32 ≤ n) (ha : 4*a=n+2)
    (hx : x<n) (band : (a≤x ∧ x<2*a) ∨ 3*a≤x) :
    rumorSeq 2 n x 2 = rumorSeq 2 n (x-a) 2 := by
  have diff : (2*x)%(1+n) = (2*(x-a))%(1+n) + 2*a := by
    rcases band with low | high
    · rw [Nat.mod_eq_of_lt (by omega : 2*x<1+n),
          Nat.mod_eq_of_lt (by omega : 2*(x-a)<1+n)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : 1+n ≤ 2*x),
          Nat.mod_eq_sub_mod (by omega : 1+n ≤ 2*(x-a)),
          Nat.mod_eq_of_lt (by omega : 2*x-(1+n)<1+n),
          Nat.mod_eq_of_lt (by omega : 2*(x-a)-(1+n)<1+n)]
      omega
  change 2*(2*x%(1+n))%(2+n) = 2*(2*(x-a)%(1+n))%(2+n)
  rw [diff,Nat.mul_add,show 2*(2*a)=2+n by omega,Nat.add_mod_right]

private theorem leastNat (P : Nat → Prop) (x : Nat) (p : P x) :
    ∃ r, P r ∧ ∀ y < r, ¬ P y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : ∃ y < x, P y
    · obtain ⟨y,lt,py⟩ := h
      exact ih y lt py
    · exact ⟨x,p,fun y lt py => h ⟨y,lt,py⟩⟩

-- Conditional on all smaller rows terminating, any failure has a least
-- seed. It is odd, lies in one of two bands, and avoids every earlier
-- seed and every even seed for all time.
theorem minimal_bad (n x : Nat) (hn : 32 ≤ n) (hx : x<n)
    (prev : ∀ k<n, ∀ z<k, ∃ t, rumorSeq 2 k z t=0)
    (bad : ¬ ∃ t, rumorSeq 2 n x t=0) (a : Nat) (ha : 4*a=n+2) :
    ∃ r<n, r%2=1 ∧ (r<a ∨ (2*a≤r ∧ r<3*a)) ∧
      (¬ ∃ t, rumorSeq 2 n r t=0) ∧
      (∀ y<r, ∃ t, rumorSeq 2 n y t=0) ∧
      ∀ y<n, (y<r ∨ y%2=0) → ∀ d, rumorSeq 2 n r d ≠ rumorSeq 2 n y d := by
  classical
  obtain ⟨r,⟨hr,fail⟩,least⟩ := leastNat
    (fun z => z<n ∧ ¬ ∃ t, rumorSeq 2 n z t=0) x ⟨hx,bad⟩
  have small : ∀ y<r, ∃ t, rumorSeq 2 n y t=0 := by
    intro y hy
    exact Classical.byContradiction (fun h => least y hy ⟨by omega,h⟩)
  have even : ∀ y<n, y%2=0 → ∃ t, rumorSeq 2 n y t=0 := by
    intro y hy e
    obtain ⟨t,ht⟩ := prev (n-1) (by omega) (y/2) (by omega)
    have first : rumorSeq 2 (n-1) (y/2) 1 = y := by
      change 2*(y/2)%(1+(n-1))=y
      rw [show 1+(n-1)=n by omega,show 2*(y/2)=y by omega,Nat.mod_eq_of_lt hy]
    have q : rumorSeq 2 (n-1) (y/2) (t+1) = 0 := by rw [shiftRow,ht,zeroRow]
    rw [Nat.add_comm t 1,shiftRow,first,show n-1+1=n by omega] at q
    exact ⟨t,q⟩
  have odd : r%2=1 := by
    have e : r%2 ≠ 0 := fun p => fail (even r hr p)
    omega
  have sep : ∀ y<n, (y<r ∨ y%2=0) → ∀ d, rumorSeq 2 n r d ≠ rumorSeq 2 n y d := by
    intro y hy cond d eq
    exact fail (transfers n r y d eq (cond.elim (small y) (even y hy)))
  have band : r<a ∨ (2*a≤r ∧ r<3*a) := by
    apply Classical.byContradiction
    intro h
    exact sep (r-a) (by omega) (Or.inl (by omega)) 2 (pair_merge n a r hn ha hr (by omega))
  exact ⟨r,hr,odd,band,fail,small,sep⟩

-- The two open tasks seek a collision after the first n updates.
-- A hit of zero is allowed because seed zero is even.
def H1 : Prop :=
  ∀ n a r : Nat, 32 ≤ n → n%8=6 → 4*a=n+2 → r<n → r%2=1 → r<a →
    (∀ k<n, ∀ z<k, ∃ t, rumorSeq 2 k z t=0) →
    (∀ y<n, (y<r ∨ y%2=0) → rumorSeq 2 n r n ≠ rumorSeq 2 n y n) →
    ∃ y<n, (y<r ∨ y%2=0) ∧ ∃ d>n, rumorSeq 2 n r d = rumorSeq 2 n y d

def H2 : Prop :=
  ∀ n a r : Nat, 32 ≤ n → n%8=6 → 4*a=n+2 → r<n → r%2=1 → 2*a≤r → r<3*a →
    (∀ k<n, ∀ z<k, ∃ t, rumorSeq 2 k z t=0) →
    (∀ y<n, (y<r ∨ y%2=0) → rumorSeq 2 n r n ≠ rumorSeq 2 n y n) →
    ∃ y<n, (y<r ∨ y%2=0) ∧ ∃ d>n, rumorSeq 2 n r d = rumorSeq 2 n y d

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R3.H2 := by
  intro low high n x hn rem hx _ prev
  apply Classical.byContradiction
  intro bad
  let a := (n+2)/4
  have ha : 4*a=n+2 := by unfold a; omega
  obtain ⟨r,hr,odd,bands,_,_,sep⟩ := minimal_bad n x hn hx prev bad a ha
  have early := fun y hy h => sep y hy h n
  rcases bands with l|⟨l,u⟩
  · obtain ⟨y,hy,c,d,_,eq⟩ := low n a r hn rem ha hr odd l prev early
    exact sep y hy c d eq
  · obtain ⟨y,hy,c,d,_,eq⟩ := high n a r hn rem ha hr odd l u prev early
    exact sep y hy c d eq

end OMA.R_oeis_a177356_R1_H1_R3_H2_R1
