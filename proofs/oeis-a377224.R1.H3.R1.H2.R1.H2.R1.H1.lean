import OMAReductions.R_oeis_a377224_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a377224.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A377224
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9d727bce2bce264edbd6c89698217bd965a34169/reductions/oeis-a377224.R2.H3.R1.lean

/-!
# The restricted diagonal equation for 270954345 consecutive parameters

Write r = (s²-4)/15 + (u²+3v²-3)/10. We let s run through the
positive integers congruent to 2, 7, 8 and 13 modulo 15. For the
second summand use separate bit masks for twelve admissible pairs
of units digits. All masks are computed from the quadratic expressions.

The rolling union is adapted from @jmillertasirio's Quinary.band.
Here the shift is the difference between successive values of
(s²-4)/15. The bit at offset t is a certificate at r = w(i)+t.
Nineteen overlapping searches check adjacent output intervals,
including their endpoints. The original variable runs from 1400 to
2438590496 in steps of nine. This file addresses only the finite part.
-/

namespace QuadSweep

private def s (i : ℕ) : ℕ :=
  let b := 15*(i/4)
  match i%4 with
  | 0 => b+2
  | 1 => b+7
  | 2 => b+8
  | _ => b+13

private def w (i : ℕ) := (s i*s i-4)/15

private def pairs : List (ℕ × ℕ) :=
  [(0,1),(0,9),(1,2),(1,8),(4,3),(4,7),(5,4),(5,6),(6,3),(6,7),(9,2),(9,8)]

private noncomputable def marks (p : ℕ) : ℕ → ℕ :=
  Nat.rec 1 fun i r => r ||| (1 <<< (10*(i+1)*(i+1)+2*p*(i+1)))

private noncomputable def pairMask (a b x : ℕ) : ℕ → ℕ :=
  let t := marks a x
  Nat.rec t fun j r => r ||| (t <<< (30*(j+1)*(j+1)+6*b*(j+1)))

private noncomputable def combine (x j : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  l.foldr (fun u r => (pairMask u.1 u.2 x j <<< ((u.1*u.1+3*u.2*u.2-3)/10)) ||| r) 0

private def low (n : ℕ) := ((1:ℕ) <<< n)-1

private noncomputable def roll (b A : ℕ) : ℕ → ℕ :=
  Nat.rec A fun l m => A ||| (m >>> (w (b+l+1)-w (b+l)))

private noncomputable def check (b k x j d : ℕ) : ℕ → Bool :=
  let table := combine x j pairs &&& low d
  Nat.rec true fun l ok =>
    let m := low (w (b+l+1)-w (b+l))
    (decide (l < k) || m &&& roll b table l == m) && ok

private theorem s_data (i : ℕ) :
    s i*s i = 15*w i+4 ∧ (s i)^2%5=4 ∧ s i ≤ s (i+1) := by
  have aux (t z : ℕ) (e : t*t=15*z+4) :
      t*t=15*((t*t-4)/15)+4 ∧ t^2%5=4 := by
    rw [pow_two]
    omega
  unfold w
  have h : i%4 < 4 := Nat.mod_lt _ (by decide)
  have hh : i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 := by omega
  let a := i/4
  rcases hh with e|e|e|e
  · have hs : s i=15*a+2 := by simp [s,e,a]
    rw [hs]
    refine ⟨(aux _ (15*a*a+4*a) (by ring)).1,(aux _ (15*a*a+4*a) (by ring)).2,?_⟩
    simp [s,show (i+1)%4=1 by omega,show (i+1)/4=a by omega]
  · have hs : s i=15*a+7 := by simp [s,e,a]
    rw [hs]
    refine ⟨(aux _ (15*a*a+14*a+3) (by ring)).1,(aux _ (15*a*a+14*a+3) (by ring)).2,?_⟩
    simp [s,show (i+1)%4=2 by omega,show (i+1)/4=a by omega]
  · have hs : s i=15*a+8 := by simp [s,e,a]
    rw [hs]
    refine ⟨(aux _ (15*a*a+16*a+4) (by ring)).1,(aux _ (15*a*a+16*a+4) (by ring)).2,?_⟩
    simp [s,show (i+1)%4=3 by omega,show (i+1)/4=a by omega]
  · have hs : s i=15*a+13 := by simp [s,e,a]
    rw [hs]
    refine ⟨(aux _ (15*a*a+26*a+11) (by ring)).1,(aux _ (15*a*a+26*a+11) (by ring)).2,?_⟩
    simp [s,show (i+1)%4=0 by omega,show (i+1)/4=a+1 by omega]
    omega

private theorem mono_w : Monotone w := by
  apply monotone_nat_of_le_succ
  intro i
  have g := (s_data i).2.2
  have h := Nat.mul_le_mul g g
  have a := (s_data i).1
  have b := (s_data (i+1)).1
  omega

private theorem hit_marks {a x n : ℕ} (h : (marks a x).testBit n) :
    ∃ u : ℕ, u^2=10*n+a*a := by
  induction x generalizing n with
  | zero =>
    change Nat.testBit 1 n=true at h
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨a,by rw [h];ring⟩
  | succ x ih =>
    rw [show marks a (x+1)=marks a x ||| (1 <<< (10*(x+1)*(x+1)+2*a*(x+1))) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    have e : n=10*(x+1)*(x+1)+2*a*(x+1) := by omega
    exact ⟨10*(x+1)+a,by rw [e];ring⟩

private theorem hit_pair {a b x j n : ℕ} (h : (pairMask a b x j).testBit n) :
    ∃ u v : ℕ, u^2+3*v^2=10*n+(a*a+3*b*b) := by
  induction j generalizing n with
  | zero =>
    obtain ⟨u,hu⟩ := hit_marks (a:=a) (x:=x) (n:=n) h
    exact ⟨u,b,by rw [hu];ring⟩
  | succ j ih =>
    let r := 30*(j+1)*(j+1)+6*b*(j+1)
    rw [show pairMask a b x (j+1)=pairMask a b x j ||| (marks a x <<< r) from rfl,
      Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨u,hu⟩ := hit_marks h.2
    refine ⟨u,10*(j+1)+b,?_⟩
    have sum : n-r+r=n := Nat.sub_add_cancel h.1
    calc
      _ = 10*(n-r+r)+(a*a+3*b*b) := by rw [hu]; unfold r;ring
      _ = _ := by rw [sum]

private theorem hit_combine {l : List (ℕ × ℕ)} (ok : ∀ p ∈ l,
      p.1*p.1+3*p.2*p.2=10*((p.1*p.1+3*p.2*p.2-3)/10)+3)
    {x j n : ℕ} (h : (combine x j l).testBit n) :
    ∃ u v : ℕ, u^2+3*v^2=10*n+3 := by
  induction l with
  | nil =>
    change Nat.testBit 0 n=true at h
    simp at h
  | cons p l ih =>
    let d := (p.1*p.1+3*p.2*p.2-3)/10
    rw [show combine x j (p::l)=(pairMask p.1 p.2 x j <<< d) ||| combine x j l from rfl,
      Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨u,v,hu⟩ := hit_pair h.2
      have g : p.1*p.1+3*p.2*p.2=10*d+3 := ok _ (by simp)
      rw [g] at hu
      exact ⟨u,v,by omega⟩
    · exact ih (fun q hq => ok q (List.mem_cons_of_mem _ hq)) h

private theorem hit {b x j d i n : ℕ}
    (h : (roll b (combine x j pairs &&& low d) i).testBit n) :
    ∃ a u v : ℕ, a^2%5=4 ∧ 2*a^2+3*u^2+9*v^2=30*(w (b+i)+n)+17 := by
  let A := combine x j pairs &&& low d
  have add (k t : ℕ) (e : A.testBit t) :
      ∃ a u v : ℕ, a^2%5=4 ∧ 2*a^2+3*u^2+9*v^2=30*(w k+t)+17 := by
    rw [show A=combine x j pairs &&& low d from rfl,Nat.testBit_and,Bool.and_eq_true] at e
    obtain ⟨u,v,f⟩ := hit_combine (by decide +kernel) e.1
    obtain ⟨a,g,_⟩ := s_data k
    refine ⟨s k,u,v,g,?_⟩
    rw [pow_two (s k)]
    omega
  induction i generalizing n with
  | zero => exact add _ _ h
  | succ i ih =>
    let width := w (b+i+1)-w (b+i)
    rw [show roll b A (i+1)=A ||| (roll b A i >>> width) from rfl,
      Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact add _ _ h
    rw [Nat.testBit_shiftRight] at h
    have eq : w (b+i)+(n+width)=w (b+(i+1))+n := by
      have := mono_w (show b+i≤b+i+1 by omega)
      unfold width
      rw [← Nat.add_assoc b i 1]
      omega
    have ans := ih h
    simpa only [Nat.add_comm width n,eq] using ans

private theorem band {b k x j d i n : ℕ} (h : check b k x j d i = true)
    (ln : w (b+k) ≤ n) (gn : n < w (b+i)) :
    ∃ a u v : ℕ, a^2%5=4 ∧ 2*a^2+3*u^2+9*v^2=30*n+17 := by
  let A := combine x j pairs &&& low d
  induction i with
  | zero =>
    have := mono_w (show b+0≤b+k by omega)
    omega
  | succ i ih =>
    let width := w (b+i+1)-w (b+i)
    rw [show check b k x j d (i+1)=
        ((decide (i<k) || (low width &&& roll b A i == low width)) && check b k x j d i)
        from rfl,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    by_cases lt : n < w (b+i)
    · exact ih h.2 lt
    have le : ¬ i<k := by
      intro e
      have := mono_w (show b+(i+1)≤b+k by omega)
      omega
    let t := n-w (b+i)
    have tw : t < width := by
      rw [← Nat.add_assoc] at gn
      unfold t width
      omega
    have bit : (low width).testBit t = true := by
      rw [low,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true tw
    have u := congrArg (fun l : ℕ => l.testBit t) (h.1.resolve_left le)
    simp only [Nat.testBit_and,bit,Bool.true_and] at u
    rw [show n=w (b+i)+t by unfold t;omega]
    exact hit u

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section0 {n : ℕ} (a : 147 ≤ n) (b : n < 820404) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=0) (k:=12) (x:=94) (j:=54) (d:=89760) (i:=935)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section1 {n : ℕ} (a : 820404 ≤ n) (b : n < 3227584) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=795) (k:=140) (x:=133) (j:=77) (d:=178080) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section2 {n : ℕ} (a : 3227584 ≤ n) (b : n < 7221764) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=1715) (k:=140) (x:=163) (j:=94) (d:=266400) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section3 {n : ℕ} (a : 7221764 ≤ n) (b : n < 12802944) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=2635) (k:=140) (x:=188) (j:=108) (d:=354720) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section4 {n : ℕ} (a : 12802944 ≤ n) (b : n < 19971124) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=3555) (k:=140) (x:=210) (j:=121) (d:=443040) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section5 {n : ℕ} (a : 19971124 ≤ n) (b : n < 28726304) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=4475) (k:=140) (x:=230) (j:=133) (d:=531360) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section6 {n : ℕ} (a : 28726304 ≤ n) (b : n < 39068484) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=5395) (k:=140) (x:=248) (j:=143) (d:=619680) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section7 {n : ℕ} (a : 39068484 ≤ n) (b : n < 50997664) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=6315) (k:=140) (x:=266) (j:=153) (d:=708000) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section8 {n : ℕ} (a : 50997664 ≤ n) (b : n < 64513844) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=7235) (k:=140) (x:=282) (j:=162) (d:=796320) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section9 {n : ℕ} (a : 64513844 ≤ n) (b : n < 79617024) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=8155) (k:=140) (x:=297) (j:=171) (d:=884640) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section10 {n : ℕ} (a : 79617024 ≤ n) (b : n < 96307204) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=9075) (k:=140) (x:=322) (j:=186) (d:=1042457) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section11 {n : ℕ} (a : 96307204 ≤ n) (b : n < 114584384) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=9995) (k:=140) (x:=325) (j:=188) (d:=1061280) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section12 {n : ℕ} (a : 114584384 ≤ n) (b : n < 134448564) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=10915) (k:=140) (x:=339) (j:=195) (d:=1149600) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section13 {n : ℕ} (a : 134448564 ≤ n) (b : n < 155899744) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=11835) (k:=140) (x:=351) (j:=203) (d:=1237920) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section14 {n : ℕ} (a : 155899744 ≤ n) (b : n < 178937924) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=12755) (k:=140) (x:=364) (j:=210) (d:=1326240) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section15 {n : ℕ} (a : 178937924 ≤ n) (b : n < 203563104) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=13675) (k:=140) (x:=376) (j:=217) (d:=1414560) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section16 {n : ℕ} (a : 203563104 ≤ n) (b : n < 229775284) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=14595) (k:=140) (x:=387) (j:=223) (d:=1502880) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section17 {n : ℕ} (a : 229775284 ≤ n) (b : n < 257574464) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=15515) (k:=140) (x:=398) (j:=230) (d:=1591200) (i:=1060)
    (by decide +kernel) a b

set_option maxRecDepth 54000 in
set_option maxHeartbeats 15000000 in
private theorem section18 {n : ℕ} (a : 257574464 ≤ n) (b : n < 270954500) :
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*n+17 := by
  exact band (b:=16435) (k:=140) (x:=403) (j:=233) (d:=1632000) (i:=565)
    (by decide +kernel) a b

end QuadSweep

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a377224_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro r hr top
  by_cases h0 : r < 820404
  · exact QuadSweep.section0 (by omega) h0
  by_cases h1 : r < 3227584
  · exact QuadSweep.section1 (by omega) h1
  by_cases h2 : r < 7221764
  · exact QuadSweep.section2 (by omega) h2
  by_cases h3 : r < 12802944
  · exact QuadSweep.section3 (by omega) h3
  by_cases h4 : r < 19971124
  · exact QuadSweep.section4 (by omega) h4
  by_cases h5 : r < 28726304
  · exact QuadSweep.section5 (by omega) h5
  by_cases h6 : r < 39068484
  · exact QuadSweep.section6 (by omega) h6
  by_cases h7 : r < 50997664
  · exact QuadSweep.section7 (by omega) h7
  by_cases h8 : r < 64513844
  · exact QuadSweep.section8 (by omega) h8
  by_cases h9 : r < 79617024
  · exact QuadSweep.section9 (by omega) h9
  by_cases h10 : r < 96307204
  · exact QuadSweep.section10 (by omega) h10
  by_cases h11 : r < 114584384
  · exact QuadSweep.section11 (by omega) h11
  by_cases h12 : r < 134448564
  · exact QuadSweep.section12 (by omega) h12
  by_cases h13 : r < 155899744
  · exact QuadSweep.section13 (by omega) h13
  by_cases h14 : r < 178937924
  · exact QuadSweep.section14 (by omega) h14
  by_cases h15 : r < 203563104
  · exact QuadSweep.section15 (by omega) h15
  by_cases h16 : r < 229775284
  · exact QuadSweep.section16 (by omega) h16
  by_cases h17 : r < 257574464
  · exact QuadSweep.section17 (by omega) h17
  exact QuadSweep.section18 (by omega) top
