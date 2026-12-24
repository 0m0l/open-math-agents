import OMAReductions.R_oeis_a160325_R1_H2_R2_H2_R1
import Mathlib

-- Reduction oeis-a160325.R1.H2.R2.H2.R1.H2.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A160325
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/350870
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9d727bce2bce264edbd6c89698217bd965a34169/reductions/oeis-a377224.R2.H3.R1.lean

namespace OMA.R_oeis_a160325_R1_H2_R2_H2_R1_H2_R1

/-!
# Three further splitting primes and the first billion inputs

We extend the two-rotation argument to 17, 23 and 29. In this
range a single congruence modulus per prime is inconvenient.
Each row (a,b,c,q,t) instead carries its own rotation denominator
q and test modulus t. Some lines with the same reduction at the
splitting prime can be separated by their reductions modulo 9.
Thus the tests defining the lines and the prime forcing exact
alignment need not be the same.

We also certify all n below the triangular number T(44721),
without congruence conditions, by a finite rolling union.
The hypotheses are three local restrictions on a hypothetical
exception and one large tail for which no split prime from the
list is available.
-/

/-- Local test for the prime 17. -/
def H1 : Prop :=
  ∀ N : ℤ, N%17 ∈ ([1,2,4,8,9,13,15,16] : List ℤ) → N%3=1 →
  (¬∃ u v w : ℤ, u^2+3*v^2+24*w^2=N ∧ u%3=2 ∧ -1 ≤ u+3*v) →
  let axes : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [(1,0,0,17,17),(1,0,1,51,17),(4,1,0,51,17),(7,0,2,153,17),(7,0,4,867,9),(8,2,1,51,17),(13,4,3,4131,17),(16,2,3,153,17),(19,4,1,867,9)]
  let along := fun (d : ℤ × ℤ × ℤ × ℤ × ℤ) (m x y z : ℤ) =>
    m ∣ d.1*y-d.2.1*x ∧ m ∣ d.1*z-d.2.2.1*x
  ∀ x y z : ℤ, x^2+3*y^2+24*z^2=N →
    (∃ d ∈ axes, ∃ v w : ℤ, v^2=y^2 ∧ w^2=z^2 ∧ along d d.2.2.2.2 x v w) ∧
    (∀ d ∈ axes, along d d.2.2.2.2 x y z → along d (d.2.2.2.1*d.2.2.2.2) x y z)

/-- Local test for the prime 23. -/
def H2 : Prop :=
  ∀ N : ℤ, N%23 ∈ ([5,7,10,11,14,15,17,19,20,21,22] : List ℤ) → N%3=1 →
  (¬∃ u v w : ℤ, u^2+3*v^2+24*w^2=N ∧ u%3=2 ∧ -1 ≤ u+3*v) →
  let axes : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [(2,0,1,23,23),(4,0,1,69,23),(4,1,0,69,23),(8,0,1,69,23),(20,2,1,207,23),(22,1,1,529,9),(22,3,0,529,9)]
  let along := fun (d : ℤ × ℤ × ℤ × ℤ × ℤ) (m x y z : ℤ) =>
    m ∣ d.1*y-d.2.1*x ∧ m ∣ d.1*z-d.2.2.1*x
  ∀ x y z : ℤ, x^2+3*y^2+24*z^2=N →
    (∃ d ∈ axes, ∃ v w : ℤ, v^2=y^2 ∧ w^2=z^2 ∧ along d d.2.2.2.2 x v w) ∧
    (∀ d ∈ axes, along d d.2.2.2.2 x y z → along d (d.2.2.2.1*d.2.2.2.2) x y z)

/-- Local test for the prime 29. -/
def H3 : Prop :=
  ∀ N : ℤ, N%29 ∈ ([2,3,8,10,11,12,14,15,17,18,19,21,26,27] : List ℤ) → N%3=1 →
  (¬∃ u v w : ℤ, u^2+3*v^2+24*w^2=N ∧ u%3=2 ∧ -1 ≤ u+3*v) →
  let axes : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [(4,0,1,29,29),(4,1,0,87,29),(7,2,1,87,29),(10,0,1,87,29),(22,5,3,783,29),(44,0,1,261,29)]
  let along := fun (d : ℤ × ℤ × ℤ × ℤ × ℤ) (m x y z : ℤ) =>
    m ∣ d.1*y-d.2.1*x ∧ m ∣ d.1*z-d.2.2.1*x
  ∀ x y z : ℤ, x^2+3*y^2+24*z^2=N →
    (∃ d ∈ axes, ∃ v w : ℤ, v^2=y^2 ∧ w^2=z^2 ∧ along d d.2.2.2.2 x v w) ∧
    (∀ d ∈ axes, along d d.2.2.2.2 x y z → along d (d.2.2.2.1*d.2.2.2.2) x y z)

/-- Residual squarefree inputs. -/
def H4 : Prop :=
  ∀ n : ℕ, 1000006281 ≤ n → Squarefree (6*n+1) →
    ((6*n+1)%5 = 0 ∨ (6*n+1)%5 = 1 ∨ (6*n+1)%5 = 4) →
    ((6*n+1)%7 = 0 ∨ (6*n+1)%7 = 1 ∨ (6*n+1)%7 = 2 ∨ (6*n+1)%7 = 4) →
    (6*(n:ℤ)+1)%11 ∉ ([1,3,4,5,9] : List ℤ) →
    (6*(n:ℤ)+1)%13 ∉ ([2,5,6,7,8,11] : List ℤ) →
    (6*(n:ℤ)+1)%17 ∉ ([1,2,4,8,9,13,15,16] : List ℤ) →
    (6*(n:ℤ)+1)%23 ∉ ([5,7,10,11,14,15,17,19,20,21,22] : List ℤ) →
    (6*(n:ℤ)+1)%29 ∉ ([2,3,8,10,11,12,14,15,17,18,19,21,26,27] : List ℤ) →
    ∀ x y z : ℤ, x^2+3*y^2+24*z^2 = 6*(n:ℤ)+1 → x%3 = 1 →
    0 ≤ y → 0 ≤ z → 3*y+1 < x →
    ∃ u v w : ℤ, u^2+3*v^2+24*w^2 = 6*(n:ℤ)+1 ∧ u%3 = 2 ∧ -1 ≤ u+3*v

theorem sign_of_native {n t j k : ℕ}
    (eq : t*(t+1)/2+(2*j)^2+k*(3*k-1)/2=n) :
    ∃ u v w : ℤ, u^2+3*v^2+24*w^2=6*(n:ℤ)+1 ∧ u%3=2 ∧ -1 ≤ u+3*v := by
  have ht : t*(t+1)%2=0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one t with h|h <;> simp [h,Nat.add_mod t 1 2]
  have hk : k*(3*k-1)%2=0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one k with h|h
    · simp [h]
    · rw [show (3*k-1)%2=0 by omega];simp
  have fn : t*(t+1)+8*j^2+k*(3*k-1)=2*n := by
    rw [show (2*j)^2=4*j^2 by ring] at eq
    omega
  have f : (t:ℤ)*(t+1)+8*(j:ℤ)^2+(k:ℤ)*(3*k-1)=2*(n:ℤ) := by
    by_cases h : k=0
    · subst k
      simp only [Nat.cast_zero,zero_mul,add_zero] at fn ⊢
      exact_mod_cast fn
    · have h1 := congrArg (fun a : ℕ => (a:ℤ)) fn
      push_cast [Int.ofNat_sub (show 1≤3*k by omega)] at h1
      exact h1
  let a := 6*(k:ℤ)-1
  let b := 2*(t:ℤ)+1
  have q : a^2+3*b^2+96*(j:ℤ)^2=24*(n:ℤ)+4 := by
    unfold a b
    linear_combination 12*f
  have ab : 4 ∣ a-b ∨ 4 ∣ a+b := by unfold a b;omega
  obtain ⟨v,e⟩ : ∃ v : ℤ, (a-4*v)^2=b^2 := by
    rcases ab with ⟨v,h⟩ | ⟨v,h⟩
    · exact ⟨v,by rw [show a-4*v=b by omega]⟩
    · exact ⟨v,by rw [show a-4*v= -b by omega,neg_sq]⟩
  refine ⟨a-3*v,v,j,?_,by unfold a;omega,by unfold a;omega⟩
  rw [←e] at q
  nlinarith

private theorem impossible {n : ℕ} (lo : 200 < n) (free : Squarefree (6*n+1))
    (a b c i j k : ℤ) (m : ℕ)
    (row : a ≠ 0 ∧ i*a+j*b+k*c=1 ∧ (m:ℤ)=a^2+3*b^2+24*c^2 ∧
      (m≤1201 ∨ m%2=0))
    {x y z : ℤ} (e : x^2+3*y^2+24*z^2=6*(n:ℤ)+1)
    (line : a*y-b*x=0 ∧ a*z-c*x=0) : False := by
  obtain ⟨ha,hg,hq,hsize⟩ := row
  obtain ⟨hy,hz⟩ := line
  let r := i*x+j*y+k*z
  have ex : x=a*r := by
    unfold r
    linear_combination -x*hg-j*hy-k*hz
  have ey : y=b*r := by
    apply mul_left_cancel₀ ha
    linear_combination hy+b*ex
  have ez : z=c*r := by
    apply mul_left_cancel₀ ha
    linear_combination hz+c*ex
  have nn : 6*n+1=r.natAbs*r.natAbs*m := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [←pow_two,sq_abs,hq]
    rw [ex,ey,ez] at e
    linear_combination -e
  have one := Nat.isUnit_iff.mp (free r.natAbs ⟨m,nn⟩)
  rw [one] at nn
  omega

/- The finite sweep uses the rolling bit-mask idea of @jmillertasirio
in Quinary.band. Here a band begins at a triangular number and all
three indices are nonnegative. No residue or squarefreeness
restriction is needed in this part. -/
set_option maxHeartbeats 1200000 in
theorem pentagonal_band {b k j h d i : ℕ} :
    let tri := fun t : ℕ => t*(t+1)/2
    let sq := fun t : ℕ => (2*t)^2
    let pent := fun t : ℕ => t*(3*t-1)/2
    let low := fun x : ℕ => (1 <<< x)-1
    let T : ℕ → ℕ := Nat.rec 1 fun a r => r ||| (1 <<< sq (a+1))
    let P : ℕ → ℕ := Nat.rec (T j) fun a r => r ||| (T j <<< pent (a+1))
    let A := P h &&& low d
    let B : ℕ → ℕ := Nat.rec A fun a r => A ||| (r >>> (b+a+1))
    let ok : ℕ → Bool := Nat.rec true fun a r =>
      let m := low (b+a+1)
      (decide (a<k) || (m &&& B a) == m) && r
    ok i = true → ∀ n : ℕ, tri (b+k) ≤ n → n < tri (b+i) →
      ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  intro tri sq pent low T P A B ok
  have jump (a : ℕ) : tri (a+1)=tri a+(a+1) := by
    unfold tri
    rw [show (a+1)*(a+1+1)=a*(a+1)+2*(a+1) by ring]
    omega
  have mono : Monotone tri := monotone_nat_of_le_succ (fun a => by rw [jump];omega)
  have tHit (l n : ℕ) (hit : (T l).testBit n) : ∃ x, sq x=n := by
    induction l with
    | zero =>
      change Nat.testBit 1 n=true at hit
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hit
      exact ⟨0,by simp [sq,hit]⟩
    | succ l ih =>
      rw [show T (l+1)=T l ||| (1 <<< sq (l+1)) from rfl,Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with a|a
      · exact ih a
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at a
      exact ⟨_,le_antisymm a.1 (by omega)⟩
  have pHit (l n : ℕ) (hit : (P l).testBit n) : ∃ x y, sq x+pent y=n := by
    induction l generalizing n with
    | zero =>
      obtain ⟨x,e⟩ := tHit j _ hit
      exact ⟨x,0,by simp [pent,e]⟩
    | succ l ih =>
      rw [show P (l+1)=P l ||| (T j <<< pent (l+1)) from rfl,Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with a|a
      · exact ih _ a
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at a
      obtain ⟨x,e⟩ := tHit j _ a.2
      exact ⟨x,l+1,by omega⟩
  have add (t n : ℕ) (hit : A.testBit n) :
      ∃ r x y, tri r+sq x+pent y=tri t+n := by
    rw [show A=P h &&& low d from rfl,Nat.testBit_and,Bool.and_eq_true] at hit
    obtain ⟨x,y,e⟩ := pHit _ _ hit.1
    exact ⟨t,x,y,by omega⟩
  have sweep (l n : ℕ) (hit : (B l).testBit n) :
      ∃ r x y, tri r+sq x+pent y=tri (b+l)+n := by
    induction l generalizing n with
    | zero => exact add _ _ hit
    | succ l ih =>
      rw [show B (l+1)=A ||| (B l >>> (b+l+1)) from rfl,Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with a|a
      · exact add _ _ a
      rw [Nat.testBit_shiftRight] at a
      obtain ⟨r,x,y,e⟩ := ih _ a
      exact ⟨r,x,y,by rw [←Nat.add_assoc,jump];omega⟩
  intro hc
  induction i with
  | zero =>
    intro n hn he
    have := mono (show b+0≤b+k by omega)
    omega
  | succ i ih =>
    rw [show ok (i+1)=((decide (i<k) ||
      (low (b+i+1) &&& B i) == low (b+i+1)) && ok i) from rfl,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    intro n hn he
    by_cases hlt : n<tri (b+i)
    · exact ih hc.2 _ hn hlt
    have hk : ¬i<k := by
      intro e
      have := mono (show b+(i+1)≤b+k by omega)
      omega
    let r := n-tri (b+i)
    have bound : r < b+i+1 := by
      rw [←Nat.add_assoc,jump] at he
      unfold r
      omega
    have bit : (low (b+i+1)).testBit r=true := by
      rw [show low (b+i+1)=(1 <<< (b+i+1))-1 from rfl,Nat.shiftLeft_eq,
        one_mul,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    have e := congrArg (fun v : ℕ => v.testBit r) (hc.1.resolve_left hk)
    simp only [Nat.testBit_and,bit,Bool.true_and] at e
    obtain ⟨a,x,y,eq⟩ := sweep _ _ e
    rw [show n=tri (b+i)+r by unfold r;omega]
    exact ⟨a,x,y,eq⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche0 {n : ℕ} (low : 0 ≤ n) (high : n < 451725) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=0) (k:=0) (j:=193) (h:=316) (d:=150000) (i:=950)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche1 {n : ℕ} (low : 451725 ≤ n) (high : n < 1805950) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=825) (k:=125) (j:=193) (h:=316) (d:=150000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche2 {n : ℕ} (low : 1805950 ≤ n) (high : n < 4062675) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=1775) (k:=125) (j:=273) (h:=447) (d:=300000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche3 {n : ℕ} (low : 4062675 ≤ n) (high : n < 7221900) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=2725) (k:=125) (j:=273) (h:=447) (d:=300000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche4 {n : ℕ} (low : 7221900 ≤ n) (high : n < 11283625) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=3675) (k:=125) (j:=335) (h:=547) (d:=450000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche5 {n : ℕ} (low : 11283625 ≤ n) (high : n < 16247850) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=4625) (k:=125) (j:=335) (h:=547) (d:=450000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche6 {n : ℕ} (low : 16247850 ≤ n) (high : n < 22114575) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=5575) (k:=125) (j:=387) (h:=632) (d:=600000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche7 {n : ℕ} (low : 22114575 ≤ n) (high : n < 28883800) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=6525) (k:=125) (j:=387) (h:=632) (d:=600000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche8 {n : ℕ} (low : 28883800 ≤ n) (high : n < 36555525) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=7475) (k:=125) (j:=433) (h:=707) (d:=750000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche9 {n : ℕ} (low : 36555525 ≤ n) (high : n < 45129750) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=8425) (k:=125) (j:=433) (h:=707) (d:=750000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche10 {n : ℕ} (low : 45129750 ≤ n) (high : n < 54606475) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=9375) (k:=125) (j:=433) (h:=707) (d:=750000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche11 {n : ℕ} (low : 54606475 ≤ n) (high : n < 64985700) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=10325) (k:=125) (j:=474) (h:=774) (d:=900000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche12 {n : ℕ} (low : 64985700 ≤ n) (high : n < 76267425) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=11275) (k:=125) (j:=512) (h:=836) (d:=1050000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche13 {n : ℕ} (low : 76267425 ≤ n) (high : n < 88451650) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=12225) (k:=125) (j:=547) (h:=894) (d:=1200000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche14 {n : ℕ} (low : 88451650 ≤ n) (high : n < 101538375) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=13175) (k:=125) (j:=547) (h:=894) (d:=1200000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche15 {n : ℕ} (low : 101538375 ≤ n) (high : n < 115527600) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=14125) (k:=125) (j:=547) (h:=894) (d:=1200000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche16 {n : ℕ} (low : 115527600 ≤ n) (high : n < 130419325) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=15075) (k:=125) (j:=547) (h:=894) (d:=1200000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche17 {n : ℕ} (low : 130419325 ≤ n) (high : n < 146213550) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=16025) (k:=125) (j:=612) (h:=1000) (d:=1500000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche18 {n : ℕ} (low : 146213550 ≤ n) (high : n < 162910275) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=16975) (k:=125) (j:=612) (h:=1000) (d:=1500000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche19 {n : ℕ} (low : 162910275 ≤ n) (high : n < 180509500) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=17925) (k:=125) (j:=670) (h:=1095) (d:=1800000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche20 {n : ℕ} (low : 180509500 ≤ n) (high : n < 199011225) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=18875) (k:=125) (j:=670) (h:=1095) (d:=1800000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche21 {n : ℕ} (low : 199011225 ≤ n) (high : n < 218415450) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=19825) (k:=125) (j:=670) (h:=1095) (d:=1800000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche22 {n : ℕ} (low : 218415450 ≤ n) (high : n < 238722175) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=20775) (k:=125) (j:=724) (h:=1183) (d:=2100000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche23 {n : ℕ} (low : 238722175 ≤ n) (high : n < 259931400) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=21725) (k:=125) (j:=724) (h:=1183) (d:=2100000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche24 {n : ℕ} (low : 259931400 ≤ n) (high : n < 282043125) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=22675) (k:=125) (j:=724) (h:=1183) (d:=2100000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche25 {n : ℕ} (low : 282043125 ≤ n) (high : n < 305057350) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=23625) (k:=125) (j:=724) (h:=1183) (d:=2100000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche26 {n : ℕ} (low : 305057350 ≤ n) (high : n < 328974075) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=24575) (k:=125) (j:=724) (h:=1183) (d:=2100000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche27 {n : ℕ} (low : 328974075 ≤ n) (high : n < 353793300) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=25525) (k:=125) (j:=774) (h:=1265) (d:=2400000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche28 {n : ℕ} (low : 353793300 ≤ n) (high : n < 379515025) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=26475) (k:=125) (j:=774) (h:=1265) (d:=2400000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche29 {n : ℕ} (low : 379515025 ≤ n) (high : n < 406139250) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=27425) (k:=125) (j:=774) (h:=1265) (d:=2400000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche30 {n : ℕ} (low : 406139250 ≤ n) (high : n < 433665975) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=28375) (k:=125) (j:=798) (h:=1304) (d:=2550000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche31 {n : ℕ} (low : 433665975 ≤ n) (high : n < 462095200) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=29325) (k:=125) (j:=866) (h:=1414) (d:=3000000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche32 {n : ℕ} (low : 462095200 ≤ n) (high : n < 491426925) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=30275) (k:=125) (j:=866) (h:=1414) (d:=3000000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche33 {n : ℕ} (low : 491426925 ≤ n) (high : n < 521661150) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=31225) (k:=125) (j:=866) (h:=1414) (d:=3000000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche34 {n : ℕ} (low : 521661150 ≤ n) (high : n < 552797875) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=32175) (k:=125) (j:=866) (h:=1414) (d:=3000000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche35 {n : ℕ} (low : 552797875 ≤ n) (high : n < 584837100) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=33125) (k:=125) (j:=968) (h:=1581) (d:=3750000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche36 {n : ℕ} (low : 584837100 ≤ n) (high : n < 617778825) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=34075) (k:=125) (j:=968) (h:=1581) (d:=3750000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche37 {n : ℕ} (low : 617778825 ≤ n) (high : n < 651623050) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=35025) (k:=125) (j:=968) (h:=1581) (d:=3750000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche38 {n : ℕ} (low : 651623050 ≤ n) (high : n < 686369775) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=35975) (k:=125) (j:=968) (h:=1581) (d:=3750000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche39 {n : ℕ} (low : 686369775 ≤ n) (high : n < 722019000) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=36925) (k:=125) (j:=968) (h:=1581) (d:=3750000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche40 {n : ℕ} (low : 722019000 ≤ n) (high : n < 758570725) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=37875) (k:=125) (j:=987) (h:=1612) (d:=3900000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche41 {n : ℕ} (low : 758570725 ≤ n) (high : n < 796024950) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=38825) (k:=125) (j:=987) (h:=1612) (d:=3900000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche42 {n : ℕ} (low : 796024950 ≤ n) (high : n < 834381675) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=39775) (k:=125) (j:=987) (h:=1612) (d:=3900000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche43 {n : ℕ} (low : 834381675 ≤ n) (high : n < 873640900) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=40725) (k:=125) (j:=987) (h:=1612) (d:=3900000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche44 {n : ℕ} (low : 873640900 ≤ n) (high : n < 913802625) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=41675) (k:=125) (j:=987) (h:=1612) (d:=3900000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche45 {n : ℕ} (low : 913802625 ≤ n) (high : n < 954866850) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=42625) (k:=125) (j:=987) (h:=1612) (d:=3900000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche46 {n : ℕ} (low : 954866850 ≤ n) (high : n < 996833575) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=43575) (k:=125) (j:=987) (h:=1612) (d:=3900000) (i:=1075)
    (by decide +kernel) n low high

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem tranche47 {n : ℕ} (low : 996833575 ≤ n) (high : n < 1000006281) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  exact pentagonal_band (b:=44525) (k:=125) (j:=987) (h:=1612) (d:=3900000) (i:=196)
    (by decide +kernel) n low high

set_option maxHeartbeats 10000000 in
theorem billion (n : ℕ) (limit : n < 1000006281) :
    ∃ t x y : ℕ, t*(t+1)/2+(2*x)^2+y*(3*y-1)/2=n := by
  by_cases e : n < 451725
  · exact tranche0 (by omega) e
  by_cases e : n < 1805950
  · exact tranche1 (by omega) e
  by_cases e : n < 4062675
  · exact tranche2 (by omega) e
  by_cases e : n < 7221900
  · exact tranche3 (by omega) e
  by_cases e : n < 11283625
  · exact tranche4 (by omega) e
  by_cases e : n < 16247850
  · exact tranche5 (by omega) e
  by_cases e : n < 22114575
  · exact tranche6 (by omega) e
  by_cases e : n < 28883800
  · exact tranche7 (by omega) e
  by_cases e : n < 36555525
  · exact tranche8 (by omega) e
  by_cases e : n < 45129750
  · exact tranche9 (by omega) e
  by_cases e : n < 54606475
  · exact tranche10 (by omega) e
  by_cases e : n < 64985700
  · exact tranche11 (by omega) e
  by_cases e : n < 76267425
  · exact tranche12 (by omega) e
  by_cases e : n < 88451650
  · exact tranche13 (by omega) e
  by_cases e : n < 101538375
  · exact tranche14 (by omega) e
  by_cases e : n < 115527600
  · exact tranche15 (by omega) e
  by_cases e : n < 130419325
  · exact tranche16 (by omega) e
  by_cases e : n < 146213550
  · exact tranche17 (by omega) e
  by_cases e : n < 162910275
  · exact tranche18 (by omega) e
  by_cases e : n < 180509500
  · exact tranche19 (by omega) e
  by_cases e : n < 199011225
  · exact tranche20 (by omega) e
  by_cases e : n < 218415450
  · exact tranche21 (by omega) e
  by_cases e : n < 238722175
  · exact tranche22 (by omega) e
  by_cases e : n < 259931400
  · exact tranche23 (by omega) e
  by_cases e : n < 282043125
  · exact tranche24 (by omega) e
  by_cases e : n < 305057350
  · exact tranche25 (by omega) e
  by_cases e : n < 328974075
  · exact tranche26 (by omega) e
  by_cases e : n < 353793300
  · exact tranche27 (by omega) e
  by_cases e : n < 379515025
  · exact tranche28 (by omega) e
  by_cases e : n < 406139250
  · exact tranche29 (by omega) e
  by_cases e : n < 433665975
  · exact tranche30 (by omega) e
  by_cases e : n < 462095200
  · exact tranche31 (by omega) e
  by_cases e : n < 491426925
  · exact tranche32 (by omega) e
  by_cases e : n < 521661150
  · exact tranche33 (by omega) e
  by_cases e : n < 552797875
  · exact tranche34 (by omega) e
  by_cases e : n < 584837100
  · exact tranche35 (by omega) e
  by_cases e : n < 617778825
  · exact tranche36 (by omega) e
  by_cases e : n < 651623050
  · exact tranche37 (by omega) e
  by_cases e : n < 686369775
  · exact tranche38 (by omega) e
  by_cases e : n < 722019000
  · exact tranche39 (by omega) e
  by_cases e : n < 758570725
  · exact tranche40 (by omega) e
  by_cases e : n < 796024950
  · exact tranche41 (by omega) e
  by_cases e : n < 834381675
  · exact tranche42 (by omega) e
  by_cases e : n < 873640900
  · exact tranche43 (by omega) e
  by_cases e : n < 913802625
  · exact tranche44 (by omega) e
  by_cases e : n < 954866850
  · exact tranche45 (by omega) e
  by_cases e : n < 996833575
  · exact tranche46 (by omega) e
  exact tranche47 (by omega) limit

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5500 in
private theorem exclude17 (local_data : H1) {n : ℕ}
    (lo : 200 < n) (free : Squarefree (6*n+1))
    (bad : ¬∃ u v w : ℤ, u^2+3*v^2+24*w^2=6*(n:ℤ)+1 ∧ u%3=2 ∧ -1 ≤ u+3*v)
    (split : (6*(n:ℤ)+1)%17 ∈ ([1,2,4,8,9,13,15,16] : List ℤ))
    {x y z : ℤ} (e : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) : False := by
  have line := local_data (6*(n:ℤ)+1) split (by omega) bad
  obtain ⟨d,hd,v,w,ev,ew,near⟩ := (line x y z e).1
  have f : x^2+3*v^2+24*w^2=6*(n:ℤ)+1 := by rwa [ev,ew]
  change d ∈ ([(1,0,0,17,17),(1,0,1,51,17),(4,1,0,51,17),(7,0,2,153,17),(7,0,4,867,9),(8,2,1,51,17),(13,4,3,4131,17),(16,2,3,153,17),(19,4,1,867,9)] : List (ℤ × ℤ × ℤ × ℤ × ℤ)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply impossible lo free 1 0 0 1 (-1) (-1) 1 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=17) (q:=17) (t:=17) 2
      17 0 0 0 1 (-48) 0 6 1
      17 0 0 0 1 48 0 (-6) 1
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (1,0,0,17,17) (by decide)
  · apply impossible lo free 1 0 1 0 (-1) 1 25 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=17) (q:=51) (t:=17) (-98)
      (-45) (-24) 96 8 (-49) (-8) 4 1 47
      (-45) 24 96 (-8) (-49) 8 4 (-1) 47
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (1,0,1,51,17) (by decide)
  · apply impossible lo free 4 1 0 0 1 (-1) 19 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=17) (q:=51) (t:=17) 26
      45 24 96 8 19 (-128) (-4) 16 13
      45 24 (-96) 8 19 128 4 (-16) 13
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (4,1,0,51,17) (by decide)
  · apply impossible lo free 7 0 2 1 (-3) (-3) 145 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=17) (q:=153) (t:=17) (-274)
      (-39) (-96) 672 32 (-137) (-112) 28 14 55
      (-39) 96 672 (-32) (-137) 112 28 (-14) 55
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (7,0,2,153,17) (by decide)
  · apply impossible lo free 7 0 4 (-1) (-2) 2 433 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=17) (q:=867) (t:=9) (-1730)
      (-669) (-96) 2688 32 (-865) (-56) 112 7 671
      (-669) 96 2688 (-32) (-865) 56 112 (-7) 671
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (7,0,4,867,9) (by decide)
  · apply impossible lo free 8 2 1 0 0 1 100 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=17) (q:=51) (t:=17) (-98)
      15 36 216 20 (-37) 16 7 10 (-25)
      15 60 168 12 (-37) 80 9 2 (-25)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (8,2,1,51,17) (by decide)
  · apply impossible lo free 13 4 3 0 1 (-1) 433 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=17) (q:=4131) (t:=17) 6530
      3603 (-2784) 6000 1136 3361 (-3896) (-94) 631 3697
      3603 3408 (-2256) (-928) 3361 5048 250 (-487) 3697
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (13,4,3,4131,17) (by decide)
  · apply impossible lo free 16 2 3 0 (-1) 1 484 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=17) (q:=153) (t:=17) (-178)
      39 (-96) 672 64 (-83) (-184) 20 41 19
      39 192 480 (-32) (-83) 328 28 (-23) 19
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (16,2,3,153,17) (by decide)
  · apply impossible lo free 19 4 1 0 0 1 433 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=17) (q:=867) (t:=9) (-1730)
      579 888 1920 312 (-673) 232 72 67 (-769)
      579 936 1728 296 (-673) 536 80 29 (-769)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (19,4,1,867,9) (by decide)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5500 in
private theorem exclude23 (local_data : H2) {n : ℕ}
    (lo : 200 < n) (free : Squarefree (6*n+1))
    (bad : ¬∃ u v w : ℤ, u^2+3*v^2+24*w^2=6*(n:ℤ)+1 ∧ u%3=2 ∧ -1 ≤ u+3*v)
    (split : (6*(n:ℤ)+1)%23 ∈ ([5,7,10,11,14,15,17,19,20,21,22] : List ℤ))
    {x y z : ℤ} (e : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) : False := by
  have line := local_data (6*(n:ℤ)+1) split (by omega) bad
  obtain ⟨d,hd,v,w,ev,ew,near⟩ := (line x y z e).1
  have f : x^2+3*v^2+24*w^2=6*(n:ℤ)+1 := by rwa [ev,ew]
  change d ∈ ([(2,0,1,23,23),(4,0,1,69,23),(4,1,0,69,23),(8,0,1,69,23),(20,2,1,207,23),(22,1,1,529,9),(22,3,0,529,9)] : List (ℤ × ℤ × ℤ × ℤ × ℤ)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply impossible lo free 2 0 1 0 (-1) 1 28 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=23) (q:=23) (t:=23) (-10)
      (-1) (-36) 48 12 (-5) (-24) 2 3 19
      (-1) 36 48 (-12) (-5) 24 2 (-3) 19
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (2,0,1,23,23) (by decide)
  · apply impossible lo free 4 0 1 0 (-1) 1 40 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=23) (q:=69) (t:=23) 58
      45 (-84) 96 28 29 (-112) 4 14 53
      45 84 96 (-28) 29 112 4 (-14) 53
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (4,0,1,69,23) (by decide)
  · apply impossible lo free 4 1 0 0 1 (-1) 19 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=23) (q:=69) (t:=23) 62
      63 24 120 8 37 (-160) (-5) 20 31
      63 24 (-120) 8 37 160 5 (-20) 31
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (4,1,0,69,23) (by decide)
  · apply impossible lo free 8 0 1 0 (-1) 1 88 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=23) (q:=69) (t:=23) (-38)
      45 (-60) 192 20 (-19) (-160) 8 20 5
      45 60 192 (-20) (-19) 160 8 (-20) 5
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (8,0,1,69,23) (by decide)
  · apply impossible lo free 20 2 1 0 0 1 436 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=23) (q:=207) (t:=23) (-22)
      189 (-24) 408 48 (-5) (-536) 3 73 1
      189 144 72 (-8) (-5) 584 17 (-67) 1
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (20,2,1,207,23) (by decide)
  · apply impossible lo free 22 1 1 0 0 1 511 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=23) (q:=529) (t:=9) (-986)
      475 60 1128 68 (-487) (-480) 41 72 (-445)
      475 204 984 20 (-487) 576 47 (-60) (-445)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (22,1,1,529,9) (by decide)
  · apply impossible lo free 22 3 0 1 (-7) (-7) 511 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=23) (q:=529) (t:=9) (-986)
      475 396 216 132 (-439) (-528) (-9) 66 (-493)
      475 396 (-216) 132 (-439) 528 9 (-66) (-493)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (22,3,0,529,9) (by decide)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5500 in
private theorem exclude29 (local_data : H3) {n : ℕ}
    (lo : 200 < n) (free : Squarefree (6*n+1))
    (bad : ¬∃ u v w : ℤ, u^2+3*v^2+24*w^2=6*(n:ℤ)+1 ∧ u%3=2 ∧ -1 ≤ u+3*v)
    (split : (6*(n:ℤ)+1)%29 ∈ ([2,3,8,10,11,12,14,15,17,18,19,21,26,27] : List ℤ))
    {x y z : ℤ} (e : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) : False := by
  have line := local_data (6*(n:ℤ)+1) split (by omega) bad
  obtain ⟨d,hd,v,w,ev,ew,near⟩ := (line x y z e).1
  have f : x^2+3*v^2+24*w^2=6*(n:ℤ)+1 := by rwa [ev,ew]
  change d ∈ ([(4,0,1,29,29),(4,1,0,87,29),(7,2,1,87,29),(10,0,1,87,29),(22,5,3,783,29),(44,0,1,261,29)] : List (ℤ × ℤ × ℤ × ℤ × ℤ)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · apply impossible lo free 4 0 1 0 (-1) 1 40 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=29) (q:=29) (t:=29) (-22)
      5 (-36) 96 12 (-11) (-48) 4 6 13
      5 36 96 (-12) (-11) 48 4 (-6) 13
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (4,0,1,29,29) (by decide)
  · apply impossible lo free 4 1 0 0 1 (-1) 19 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=29) (q:=87) (t:=29) 22
      75 48 168 16 23 (-224) (-7) 28 11
      75 48 (-168) 16 23 224 7 (-28) 11
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (4,1,0,87,29) (by decide)
  · apply impossible lo free 7 2 1 0 0 1 85 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=29) (q:=87) (t:=29) (-166)
      15 60 384 36 (-59) 40 12 19 (-35)
      15 108 288 20 (-59) 152 16 5 (-35)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (7,2,1,87,29) (by decide)
  · apply impossible lo free 10 0 1 0 (-1) 1 124 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=29) (q:=87) (t:=29) (-74)
      63 (-60) 240 20 (-37) (-200) 10 25 (-13)
      63 60 240 (-20) (-37) 200 10 (-25) (-13)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (10,0,1,87,29) (by decide)
  · apply impossible lo free 22 5 3 0 (-1) 2 775 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=29) (q:=783) (t:=29) (-1534)
      201 516 3408 268 (-617) 368 122 134 (-335)
      201 804 2928 172 (-617) 1072 142 46 (-335)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (22,5,3,783,29) (by decide)
  · apply impossible lo free 44 0 1 0 (-1) 1 1960 (by decide) f
    refine OMA.R_oeis_a160325_R1_H2_R2_H2_R1.axial (p:=29) (q:=261) (t:=29) (-458)
      255 (-24) 264 8 (-229) (-352) 11 44 (-223)
      255 24 264 (-8) (-229) 352 11 (-44) (-223)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (44,0,1,261,29) (by decide)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a160325_R1_H2_R2_H2_R1.H2 := by
  intro t17 t23 t29 tail n lo free r5 r7 r11 r13 x y z e hx hy hz narrow
  by_cases small : n < 1000006281
  · obtain ⟨a,b,c,d⟩ := billion n small
    exact sign_of_native d
  by_cases h17 : (6*(n:ℤ)+1)%17 ∈ ([1,2,4,8,9,13,15,16] : List ℤ)
  · by_contra bad
    exact exclude17 t17 lo free bad h17 e
  by_cases h23 : (6*(n:ℤ)+1)%23 ∈ ([5,7,10,11,14,15,17,19,20,21,22] : List ℤ)
  · by_contra bad
    exact exclude23 t23 lo free bad h23 e
  by_cases h29 : (6*(n:ℤ)+1)%29 ∈ ([2,3,8,10,11,12,14,15,17,18,19,21,26,27] : List ℤ)
  · by_contra bad
    exact exclude29 t29 lo free bad h29 e
  exact tail n (by omega) free r5 r7 r11 r13 h17 h23 h29 x y z e hx hy hz narrow

end OMA.R_oeis_a160325_R1_H2_R2_H2_R1_H2_R1
