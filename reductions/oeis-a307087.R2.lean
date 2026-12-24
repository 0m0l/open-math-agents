import OMAStatements.S_oeis_a307087

/-!
# Diagonal returns for the abmod recurrence (OEIS A307087)

SPDX-License-Identifier: Apache-2.0
Credit: @green87945, with OpenAI Codex (GPT-6).

The first reduction (OriRune, #117867) evaluates the seeds 1 and 3 modulo 6.
Here two further branches return to smaller diagonals, one in three steps and
one in five. We classify all three-step diagonal returns and find the exact
entry time into the three-cycle for an infinite family. For the remaining
seeds it suffices to find a finite collision, either with a smaller seed's
orbit or between two distinct positions in the same orbit.
-/

namespace OMA.R_oeis_a307087_R2
open OMA.S_oeis_a307087

/-- A remaining even seed either meets an orbit with a smaller seed or repeats a pair. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n % 2 = 0 →
    (step^[3] (n,n)).1 ≠ (step^[3] (n,n)).2 →
    ∃ m i j : ℕ, (m < n ∨ (m = n ∧ i < j)) ∧
      step^[i] (n,n) = step^[j] (m,m)

/-- The analogous finite witness for the remaining odd seeds. -/
def H2 : Prop := ∀ n : ℕ, n % 6 = 5 → n % 156 ≠ 131 →
    ∃ m i j : ℕ, (m < n ∨ (m = n ∧ i < j)) ∧
      step^[i] (n,n) = step^[j] (m,m)

/-- Verify one branch by giving the Euclidean quotient and its strict remainder bound. -/
private theorem transition {a b q r : ℕ}
    (eq : b*a = r+(b+a+1)*q) (lt : r < b+a+1) : step (a,b) = (b,r) := by
  change (_, (b*a)%(b+a+1)) = _
  rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

/-- A residue class of even seeds returns to a strictly smaller diagonal in three steps. -/
theorem even_return (t : ℕ) : step^[3] (20*t+12, 20*t+12) = (6*t+4, 6*t+4) := by
  have h1 : step (20*t+12, 20*t+12) = (20*t+12, 30*t+19) :=
    transition (q := 10*t+5) (by ring) (by omega)
  have h2 : step (20*t+12, 30*t+19) = (30*t+19, 6*t+4) :=
    transition (q := 12*t+7) (by ring) (by omega)
  have h3 : step (30*t+19, 6*t+4) = (6*t+4, 6*t+4) :=
    transition (q := 5*t+3) (by ring) (by omega)
  change step (step (step (20*t+12, 20*t+12))) = _
  rw [h1, h2, h3]

/-- An odd residue class previously left open reaches a smaller diagonal in five steps. -/
theorem odd_return (t : ℕ) : step^[5] (156*t+131, 156*t+131) = (14*t+12, 14*t+12) := by
  have h1 : step (156*t+131, 156*t+131) = (156*t+131, 78*t+66) :=
    transition (q := 78*t+65) (by ring) (by omega)
  have h2 : step (156*t+131, 78*t+66) = (78*t+66, 156*t+132) :=
    transition (q := 52*t+43) (by ring) (by omega)
  have h3 : step (78*t+66, 156*t+132) = (156*t+132, 182*t+155) :=
    transition (q := 52*t+43) (by ring) (by omega)
  have h4 : step (156*t+132, 182*t+155) = (182*t+155, 14*t+12) :=
    transition (q := 84*t+71) (by ring) (by omega)
  have h5 : step (182*t+155, 14*t+12) = (14*t+12, 14*t+12) :=
    transition (q := 13*t+11) (by ring) (by omega)
  change step (step (step (step (step (156*t+131, 156*t+131))))) = _
  rw [h1, h2, h3, h4, h5]

/-- The odd descent at 1 modulo 6, as in the first reduction. -/
theorem odd_half (t : ℕ) : step^[2] (6*t+1, 6*t+1) = (3*t+1, 3*t+1) := by
  have h1 : step (6*t+1, 6*t+1) = (6*t+1, 3*t+1) :=
    transition (q := 3*t) (by ring) (by omega)
  have h2 : step (6*t+1, 3*t+1) = (3*t+1, 3*t+1) :=
    transition (q := 2*t) (by ring) (by omega)
  change step (step (6*t+1, 6*t+1)) = _
  rw [h1, h2]

/-- The class 3 modulo 6 reaches zero. -/
theorem odd_zero (t : ℕ) : step^[3] (6*t+3, 6*t+3) = (0, 0) := by
  have h1 : step (6*t+3, 6*t+3) = (6*t+3, 3*t+2) :=
    transition (q := 3*t+1) (by ring) (by omega)
  have h2 : step (6*t+3, 3*t+2) = (3*t+2, 0) :=
    transition (q := 2*t+1) (by ring) (by omega)
  have h3 : step (3*t+2, 0) = (0, 0) :=
    transition (q := 0) (by ring) (by omega)
  change step (step (step (6*t+3, 6*t+3))) = _
  rw [h1, h2, h3]

/-- The other class congruent to 2 modulo 10 misses the diagonal at time three. -/
theorem even_two (t : ℕ) : step^[3] (20*t+2, 20*t+2) = (6*t+1, 24*t+4) := by
  have h1 : step (20*t+2, 20*t+2) = (20*t+2, 30*t+4) :=
    transition (q := 10*t) (by ring) (by omega)
  have h2 : step (20*t+2, 30*t+4) = (30*t+4, 6*t+1) :=
    transition (q := 12*t+1) (by ring) (by omega)
  have h3 : step (30*t+4, 6*t+1) = (6*t+1, 24*t+4) :=
    transition (q := 5*t) (by ring) (by omega)
  change step (step (step (20*t+2, 20*t+2))) = _
  rw [h1, h2, h3]

/-- No seed congruent to 5 modulo 6 returns to a diagonal at time three. -/
theorem odd_five (t : ℕ) : step^[3] (6*t+5, 6*t+5) = (6*t+6, 7*t+8) := by
  have h1 : step (6*t+5, 6*t+5) = (6*t+5, 3*t+3) :=
    transition (q := 3*t+2) (by ring) (by omega)
  have h2 : step (6*t+5, 3*t+3) = (3*t+3, 6*t+6) :=
    transition (q := 2*t+1) (by ring) (by omega)
  have h3 : step (3*t+3, 6*t+6) = (6*t+6, 7*t+8) :=
    transition (q := 2*t+1) (by ring) (by omega)
  change step (step (step (6*t+5, 6*t+5))) = _
  rw [h1, h2, h3]

private theorem diagonal_fixed (m : ℕ) (hm : 1 < m) :
    (step (m,m)).1 ≠ (step (m,m)).2 := by
  by_cases even : m%2=0
  · let k := m/2-1
    have e : m=2*k+2 := by dsimp [k]; omega
    have s : step (2*k+2,2*k+2) = (2*k+2,3*k+4) :=
      transition (q := k) (by ring) (by omega)
    rw [e,s]; dsimp; omega
  · let k := m/2
    have e : m=2*k+1 := by dsimp [k]; omega
    have s : step (2*k+1,2*k+1) = (2*k+1,k+1) :=
      transition (q := k) (by ring) (by omega)
    rw [e,s]; dsimp; omega


/-- Cancelling the unknown quotient leaves a divisor of C(C+2). -/
private theorem necessary (b c : ℕ) (h : (step (b,c)).1 = (step (b,c)).2) :
    (b+c+1) ∣ c*(c+2) := by
  change c = (c*b)%(c+b+1) at h
  rw [Nat.add_comm c b] at h
  let D := b+c+1
  let q := c*b/D
  have div : c + D*q = c*b := by
    simpa only [D,q,← h] using Nat.mod_add_div (c*b) (b+c+1)
  have eq : D*q + c*(c+2) = D*c := by dsimp [D] at div ⊢; nlinarith
  have big : D ∣ D*q + c*(c+2) := eq ▸ dvd_mul_right _ _
  exact (Nat.dvd_add_iff_right (dvd_mul_right D q)).mpr big

/-- A common divisor of the two expressions on the left divides the fixed integer U*V. -/
private theorem eliminate {D C M A U V : ℕ} (hd : D ∣ C*(C+2))
    (rel : M*C+U = A*D) (sum : U+V = 2*M) : D ∣ U*V := by
  have eq : M^2*(C*(C+2)) + U*V = (M*C+U)*(M*C+V) := by
    calc
      _ = M*C*(M*C) + M*C*(2*M) + U*V := by ring
      _ = M*C*(M*C) + M*C*(U+V) + U*V := by rw [sum]
      _ = _ := by ring
  have big : D ∣ M^2*(C*(C+2)) + U*V := by
    rw [eq,rel]; exact dvd_mul_of_dvd_left (dvd_mul_left D A) _
  exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hd _)).mpr big

/-- Four even residue classes can return in three steps only among the first 26 parameters. -/
private theorem bound_even (j t : ℕ) (hj : j < 4)
    (h : (step^[3] (10*t+2*(j+2),10*t+2*(j+2))).1 =
          (step^[3] (10*t+2*(j+2),10*t+2*(j+2))).2) : t < 26 := by
  let n := 10*t+2*(j+2)
  let b := 15*t+3*(j+2)+1
  let c := (5*j+8)*t+(j+2)^2
  have first : step (n,n) = (n,b) := by
    apply transition (q := 5*t+j+1) <;> dsimp [n,b]
    · ring
    · omega
  have second : step (n,b) = (b,c) := by
    apply transition (q := 6*t+j+2) <;> dsimp [n,b,c]
    · ring
    · interval_cases j <;> norm_num <;> omega
  change (step (step (step (n,n)))).1 = (step (step (step (n,n)))).2 at h
  rw [first,second] at h
  have dvd : b+c+1 ∣ (4*j+4)*(6*j+42) := by
    apply eliminate (C := c) (M := 5*j+23) (A := 5*j+8) (necessary b c h)
    · dsimp [b,c]; ring
    · ring
  have le := Nat.le_of_dvd (show 0 < (4*j+4)*(6*j+42) by positivity) dvd
  dsimp [b,c] at le
  interval_cases j <;> norm_num at le <;> omega


/-- Complete classification of diagonal states at time three, including exceptional seeds. -/
theorem diagonal_at_three (n : ℕ) :
    (step^[3] (n,n)).1 = (step^[3] (n,n)).2 ↔
      n=0 ∨ n=1 ∨ n=4 ∨ n=16 ∨ n=20 ∨ n%6=3 ∨ n%20=12 := by
  by_cases small : n<270
  · have cert : ∀ x : Fin 270, (step^[3] (x.val,x.val)).1 = (step^[3] (x.val,x.val)).2 ↔
        x.val=0 ∨ x.val=1 ∨ x.val=4 ∨ x.val=16 ∨ x.val=20 ∨ x.val%6=3 ∨ x.val%20=12 := by decide +kernel
    exact cert ⟨n,small⟩
  by_cases three : n%6=3
  · have e : n=6*(n/6)+3 := by omega
    have h := odd_zero (n/6)
    rw [← e] at h
    simp [h,three]
  by_cases twelve : n%20=12
  · have e : n=20*(n/20)+12 := by omega
    have h := even_return (n/20)
    rw [← e] at h
    simp [h,twelve]
  have no : (step^[3] (n,n)).1 ≠ (step^[3] (n,n)).2 := by
    by_cases even : n%2=0
    · by_cases two : n%10=2
      · have e : n=20*(n/20)+2 := by omega
        have h := even_two (n/20)
        rw [← e] at h
        rw [h]; dsimp; omega
      · let t := (n-4)/10
        let j := ((n-4)%10)/2
        have e : n=10*t+2*(j+2) := by dsimp [t,j]; omega
        have hj : j<4 := by dsimp [j]; omega
        intro h
        have ht := bound_even j t hj (by simpa only [← e] using h)
        omega
    · by_cases one : n%6=1
      · have e : n=6*(n/6)+1 := by omega
        have h := odd_half (n/6)
        rw [← e] at h
        change (step (step^[2] (n,n))).1 ≠ (step (step^[2] (n,n))).2
        rw [h]
        exact diagonal_fixed _ (by omega)
      · have e : n=6*(n/6)+5 := by omega
        have h := odd_five (n/6)
        rw [← e] at h
        rw [h]; dsimp; omega
  omega


/-- Even though their eventual cycle is the same, these starting states have unbounded preperiod.
For seed 3*2^(k+1)+1 the first cycle state is (7,4) at time 2*k+1. -/
theorem ray_cycle_entry (k : ℕ) :
    step^[2*k+1] (3*2^(k+1)+1,3*2^(k+1)+1) = (7,4) ∧
    ∀ i < 2*k+1, step^[i] (3*2^(k+1)+1,3*2^(k+1)+1) ∉
      ({(4,4),(4,7),(7,4)} : Finset (ℕ × ℕ)) := by
  induction k with
  | zero =>
    constructor
    · decide
    · intro i hi
      have : i=0 := by omega
      subst i; decide
  | succ k ih =>
    let a := 2^(k+1)
    have ha : 2 ≤ a := by
      dsimp [a]; rw [pow_succ]
      have hp : 0 < 2^k := by positivity
      omega
    have e : 3*2^(k+1+1)+1=6*a+1 := by dsimp [a]; ring
    rw [e]
    have two := odd_half a
    have first : step (6*a+1,6*a+1) = (6*a+1,3*a+1) :=
      transition (q := 3*a) (by ring) (by omega)
    constructor
    · rw [show 2*(k+1)+1=(2*k+1)+2 by omega,Function.iterate_add_apply,two]
      exact ih.1
    · intro i hi
      by_cases early : i<2
      · have miss (u v : ℕ) (hu : 7<u) : (u,v) ∉ ({(4,4),(4,7),(7,4)} : Finset (ℕ × ℕ)) := by
          simp [show u≠4 by omega,show u≠7 by omega]
        interval_cases i
        · apply miss; omega
        · change step (6*a+1,6*a+1) ∉ _
          rw [first]; apply miss; omega
      · obtain ⟨s,hs⟩ : ∃ s, i=s+2 := ⟨i-2,by omega⟩
        rw [hs,Function.iterate_add_apply,two]
        exact ih.2 s (by omega)


/-- If two orbits meet, the earlier orbit's eventual period transfers to the later one. -/
private theorem inherit_repeat {u v : ℕ × ℕ} {i j : ℕ} (meet : step^[i] u = step^[j] v)
    (rep : ∃ a b : ℕ, a < b ∧ step^[a] v = step^[b] v) :
    ∃ a b : ℕ, a < b ∧ step^[a] u = step^[b] u := by
  obtain ⟨a,b,lt,eq⟩ := rep
  refine ⟨a+i,b+i,by omega,?_⟩
  simp only [Function.iterate_add_apply,meet]
  have comm (t : ℕ) : step^[t] (step^[j] v) = step^[j] (step^[t] v) := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
  rw [comm a,comm b,eq]

private theorem witness_for_all (h₁ : H1) (h₂ : H2) (n : ℕ) :
    ∃ m i j : ℕ, (m < n ∨ (m = n ∧ i < j)) ∧
      step^[i] (n,n) = step^[j] (m,m) := by
  by_cases small : n ≤ 1
  · interval_cases n <;> exact ⟨_,0,1,Or.inr ⟨rfl,by decide⟩,by decide⟩
  by_cases even : n%2 = 0
  · by_cases covered : n%20 = 12
    · let t := n/20
      have e : n=20*t+12 := by dsimp [t]; omega
      exact ⟨6*t+4,3,0,Or.inl (by omega),by simpa only [e,Function.iterate_zero_apply] using even_return t⟩
    · by_cases hit : (step^[3] (n,n)).1 = (step^[3] (n,n)).2
      · have cases := (diagonal_at_three n).mp hit
        have ex : n=4 ∨ n=16 ∨ n=20 := by omega
        rcases ex with rfl|rfl|rfl
        · exact ⟨4,0,3,Or.inr ⟨rfl,by decide⟩,by decide⟩
        · exact ⟨16,0,13,Or.inr ⟨rfl,by decide⟩,by decide⟩
        · exact ⟨20,11,14,Or.inr ⟨rfl,by decide⟩,by decide⟩
      · exact h₁ n (by omega) even hit
  by_cases one : n%6 = 1
  · let t := n/6
    have e : n=6*t+1 := by dsimp [t]; omega
    exact ⟨3*t+1,2,0,Or.inl (by omega),by simpa only [e,Function.iterate_zero_apply] using odd_half t⟩
  by_cases three : n%6 = 3
  · let t := n/6
    have e : n=6*t+3 := by dsimp [t]; omega
    exact ⟨0,3,0,Or.inl (by omega),by simpa only [e,Function.iterate_zero_apply] using odd_zero t⟩
  by_cases covered : n%156 = 131
  · let t := n/156
    have e : n=156*t+131 := by dsimp [t]; omega
    exact ⟨14*t+12,5,0,Or.inl (by omega),by simpa only [e,Function.iterate_zero_apply] using odd_return t⟩
  · exact h₂ n (by omega) covered

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307087.main := by
  intro h₁ h₂ n
  have rep (k : ℕ) : ∃ a b : ℕ, a < b ∧ step^[a] (k,k) = step^[b] (k,k) := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      obtain ⟨m,i,j,smaller|⟨rfl,lt⟩,meet⟩ := witness_for_all h₁ h₂ k
      · exact inherit_repeat meet (ih m smaller)
      · exact ⟨i,j,lt,meet⟩
  obtain ⟨i,j,lt,eq⟩ := rep n
  refine ⟨i,j-i,by omega,fun x hx => ?_⟩
  have h := congrArg (fun u => (step^[x-i] u).1) eq
  simpa only [f, ← Function.iterate_add_apply, Nat.sub_add_cancel hx,
    show x+(j-i)=(x-i)+j by omega] using h.symm

end OMA.R_oeis_a307087_R2
