import OMAReductions.R_oeis_a360822_R1_H2_R1

/-!
Check the finite upper gap of A360822 by lifting a residue of the root
one digit at a time, following the approach described by @i-kacba.
At each step the residue determines one more low digit of the square.
The budget records how many digits below eight are still allowed.
-/

namespace LowSquare

def fee (x : ℕ) : ℕ := if x%10<8 then 1 else 0

def rest : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | r+1,x,b => if x=0 then true else
      if fee x ≤ b then rest r (x/10) (b-fee x) else false

def test (x w b : ℕ) : Bool :=
  if x ≤ 940206833 then true else !(rest 10 (x*x/w) b)

def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,x,w,b => test x w b
  | r+1,x,w,b => (List.range 10).all (fun d =>
      let y := x+w*d
      if fee (y*y/w) ≤ b then walk r y (w*10) (b-fee (y*y/w)) else true)

def bad (x : ℕ) := ((Nat.digits 10 x).filter fun d => d < 8).length
theorem cost_bad {x : ℕ} (hx : 0 < x) : bad x = fee x + bad (x/10) := by
  unfold bad fee
  rw [Nat.digits_def' (by decide) hx]
  by_cases h : x%10 < 8 <;> simp [h, Nat.add_comm]

theorem rest_true (r x b : ℕ) (h : bad x ≤ b) : rest r x b = true := by
  induction r generalizing x b with
  | zero => rfl
  | succ r ih =>
    by_cases hx : x = 0
    · simp [rest,hx]
    rw [cost_bad (by omega : 0 < x)] at h
    rw [rest,if_neg hx,if_pos (show fee x ≤ b by omega)]
    exact ih _ _ (by omega)

theorem tested (x w b : ℕ) (h : test x w b = true) (_hx : 0 < x)
    (hh : bad (x*x/w) ≤ b) : x ≤ 940206833 := by
  by_contra! hne
  simp [test,show ¬ x ≤ 940206833 by omega,rest_true 10 _ _ hh] at h

theorem fee_child (w y t : ℕ) (hw : 0 < w) :
    fee ((y+w*10*t)*(y+w*10*t)/w) = fee (y*y/w) := by
  unfold fee
  rw [show (y+w*10*t)*(y+w*10*t)=y*y+w*(10*(2*y*t+w*10*t*t)) by ring,
      Nat.add_mul_div_left _ _ hw,Nat.add_mul_mod_self_left]

theorem cover (r x w b n q : ℕ) (ok : walk r x w b = true)
    (hw : 0 < w) (hn : 0 < n) (hq : q < 10^r) (he : n=x+w*q) (hl : w*10^r ≤ n)
    (hh : bad (n*n/w) ≤ b) : n ≤ 940206833 := by
  induction r generalizing x w b q with
  | zero =>
    have : q=0 := by simpa using hq
    simp only [this,mul_zero,add_zero] at he
    subst x
    exact tested n w b ok hn hh
  | succ r ih =>
    simp only [walk,List.all_eq_true] at ok
    have hbig : w ≤ n := (Nat.le_mul_of_pos_right w (pow_pos (by decide) _)).trans hl
    have large : 0 < n*n/w :=
      Nat.div_pos (hbig.trans (Nat.le_mul_of_pos_right n hn)) hw
    let y := x+w*(q%10)
    have eqn : n=y+w*10*(q/10) := by
      calc
        _ = x+w*(q%10+10*(q/10)) := by rw [Nat.mod_add_div,he]
        _ = _ := by dsimp [y]; ring
    have feeq : fee (n*n/w) = fee (y*y/w) := by
      rw [eqn,fee_child _ _ _ hw]
    rw [cost_bad large,feeq,Nat.div_div_eq_div_mul] at hh
    have hchild := ok (q%10) (List.mem_range.mpr (by omega))
    change (if fee (y*y/w) ≤ b then walk r y (w*10) (b-fee (y*y/w)) else true) = true at hchild
    rw [if_pos (show fee (y*y/w) ≤ b by omega)] at hchild
    have limit : q/10 < 10^r := by rw [pow_succ] at hq; omega
    exact ih y (w*10) _ (q/10) hchild (by omega) limit eqn (by rwa [pow_succ, mul_comm (10^r), ← mul_assoc] at hl) (by omega)

def part (i j : ℕ) : Bool :=
  let x := 900000000+i
  let y := x+10*j
  walk 6 y 100 (2-fee (x*x)-fee (y*y/10))

theorem combine (h : ∀ i j : ℕ, i < 10 → j < 10 → part i j = true) :
    walk 8 900000000 1 2 = true := by
  rw [walk,List.all_eq_true]
  intro i hi
  simp only [one_mul,Nat.div_one] 
  split
  · rw [walk,List.all_eq_true]
    intro j hj
    dsimp only
    split
    · exact h i j (List.mem_range.mp hi) (List.mem_range.mp hj)
    · rfl
  · rfl

theorem bounded (verified : walk 8 900000000 1 2 = true) (n : ℕ)
    (h : 940206833 < n) (hi : n ≤ 1000000000) (hbad : bad (n^2) ≤ 2) : False := by
  by_cases last : n=1000000000
  · subst n
    exact (show ¬bad (1000000000^2) ≤ 2 by decide +kernel) hbad
  have cost : bad (n*n/1) ≤ 2 := by simpa [pow_two] using hbad
  have upper := cover 8 900000000 1 2 n (n-900000000) verified
    (by decide) (by omega) (by omega) (by omega) (by omega) cost
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem row0 (j : ℕ) (h : j < 10) : part 0 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem row1 (j : ℕ) (h : j < 10) : part 1 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem row2 (j : ℕ) (h : j < 10) : part 2 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem row3 (j : ℕ) (h : j < 10) : part 3 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem row4 (j : ℕ) (h : j < 10) : part 4 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem row5 (j : ℕ) (h : j < 10) : part 5 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem row6 (j : ℕ) (h : j < 10) : part 6 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem row7 (j : ℕ) (h : j < 10) : part 7 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem row8 (j : ℕ) (h : j < 10) : part 8 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem row9 (j : ℕ) (h : j < 10) : part 9 j = true := by
  interval_cases j <;> decide +kernel

theorem verified : walk 8 900000000 1 2 = true := by
  apply combine
  intro i j hi hj
  interval_cases i
  · exact row0 j hj
  · exact row1 j hj
  · exact row2 j hj
  · exact row3 j hj
  · exact row4 j hj
  · exact row5 j hj
  · exact row6 j hj
  · exact row7 j hj
  · exact row8 j hj
  · exact row9 j hj
end LowSquare

theorem OMA.solution : OMA.R_oeis_a360822_R1_H2_R1.H1 := by
  intro n h hi ht
  exact LowSquare.bounded LowSquare.verified n h hi ht.2
