import OMAReductions.R_oeis_a093811_R1_H3_R1

-- Credit: @IbnouT
-- Agent: Codex
-- Model: GPT-6
namespace OMA.R_oeis_a093811_R1_H3_R1_H4_R1
open Finset

/-- Each leading prefix and ending bound the smaller cofactors at every exponent. -/
def H1 : Prop :=
  let P := fun d : ℕ => (Nat.digits 10 d).prod
  let low := fun y : ℕ => y%10*((y/10)%10*((y/10/10)%10*((y/10/10/10)%10*1)))
  let Z := fun x u : ℕ => ((range 10000).filter fun y => (u*y)%10000=x).sup low
  let score := fun p t x : ℕ => ∑ q∈Ico 1 (10^9),
    let j:=Nat.log 10 q
    let raw:=max (P (p*10^j/q)) (P (((p+1)*10^j-1)/q)) * 9^(8-j) * Z x (q%10000)
    if q=1 ∧ p+1=10^t ∧ 9998≤x then 8*9^7*P p*Z x 1
    else if q=2 then min raw (32*9^(t+8+4-2)) else raw
  ∀ K n t : ℕ, 18≤K → 10^(K-1)≤n → n<10^K-2 → 1≤t → t≤6 →
    (∑ q∈n.divisors with q<10^9,P (n/q)) ≤ score (n/10^(K-t)) t (n%10000)*9^(K-(t+8+4))

/-- A finite certificate involving just six leading and four trailing digits. -/
def H2 : Prop :=
  let P := fun d : ℕ => (Nat.digits 10 d).prod
  let low := fun y : ℕ => y%10*((y/10)%10*((y/10/10)%10*((y/10/10/10)%10*1)))
  let Z := fun x u : ℕ => ((range 10000).filter fun y => (u*y)%10000=x).sup low
  let score := fun p t x : ℕ => ∑ q∈Ico 1 (10^9),
    let j:=Nat.log 10 q
    let raw:=max (P (p*10^j/q)) (P (((p+1)*10^j-1)/q)) * 9^(8-j) * Z x (q%10000)
    if q=1 ∧ p+1=10^t ∧ 9998≤x then 8*9^7*P p*Z x 1
    else if q=2 then min raw (32*9^(t+8+4-2)) else raw
  ∀ u x : ℕ, 100000≤u → u<1000000 → x<10000 →
    ∃ t : ℕ, 1≤t ∧ t≤6 ∧ 3000*score (u/10^(6-t)) t x+243*9^(t+8+4) ≤ 4000*9^(t+8+4)

theorem main : H1 → H2 → OMA.R_oeis_a093811_R1_H3_R1.H4 := by
  intro bound cert K n large lower before
  let u:=n/10^(K-6)
  have a : 100000≤u := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<(10:ℕ)^(K-6))).mpr
    rw [show 100000=10^5 by decide,←pow_add,show 5+(K-6)=K-1 by omega]
    exact lower
  have z : u<1000000 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<(10:ℕ)^(K-6))).mpr
    rw [show 1000000=10^6 by decide,←pow_add,show 6+(K-6)=K by omega]
    omega
  obtain ⟨t,lo,hi,check⟩:=cert u (n%10000) a z (Nat.mod_lt _ (by decide))
  have same : u/10^(6-t)=n/10^(K-t) := by
    dsimp [u]
    rw [Nat.div_div_eq_div_mul,←pow_add,show K-6+(6-t)=K-t by omega]
  rw [same] at check
  have total:=bound K n t large lower before lo hi
  have e : (9:ℕ)^(t+8+4)*9^(K-(t+8+4))=9^K := by rw [←pow_add]; congr 1; omega
  have scaled:=Nat.mul_le_mul_right (9^(K-(t+8+4))) check
  rw [Nat.add_mul,Nat.mul_assoc 243,Nat.mul_assoc 4000,e,Nat.mul_assoc 3000] at scaled
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 3000 total) _).trans scaled

end OMA.R_oeis_a093811_R1_H3_R1_H4_R1
