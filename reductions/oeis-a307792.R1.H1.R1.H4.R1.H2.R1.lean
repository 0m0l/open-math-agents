import OMAReductions.R_oeis_a307792_R1_H1_R1_H4_R1

/-!
Use the third decimal digit of the triangular number in the even
{2,7}-smooth case. The suffix condition controls the fourth power
of the index modulo 25; 7 contributes no fourth-power factor there.
Credit: @kimihiro64
The previous last-two-digit reduction is due to @KimChi-1226.
Source: https://oeis.org/A307792
-/

namespace OMA.R_oeis_a307792_R1_H1_R1_H4_R1_H2_R1

open OMA.R_oeis_a307792_R1_H1_R1_H4_R1

private abbrev K := ZMod 25

private theorem hundreds_mem {t : ℕ} (ht : 100 ≤ t) :
    (t / 100) % 10 ∈ Nat.digits 10 t := by
  have h := (last_digits_mem (m:=t/10) (by omega)).2
  rw [show t / 10 / 10 = t / 100 by omega] at h
  rw [Nat.digits_def' (by decide : 1 < 10) (by omega)]
  exact List.mem_cons_of_mem _ h

private theorem hundred_reduce (n : ℕ) :
    ((n*(n+1)/2)/100)%10 =
      (((n%2000)*(n%2000+1)/2)/100)%10 := by
  let r := n%2000
  let q := n/2000
  have hn : n = r+2000*q := by dsimp [r,q]; omega
  have he : n*(n+1) = r*(r+1)+2000*(q*(2*r+1)+2000*q^2) := by
    rw [hn]
    ring
  change ((n*(n+1)/2)/100)%10 = ((r*(r+1)/2)/100)%10
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
/-- The exact domain is the 250 multiples of 8 below 2000. -/
private theorem suffix_table (b : Fin 250) :
    let r := 8*b.val
    let h := ((r*(r+1)/2)/100)%10
    r%200 ∈ ([32,72,86,112,152,172,192] : List ℕ) →
    h%3 ≠ 0 → h ≠ 5 →
    (((r:K)^4 = 6 ∨ (r:K)^4 = 11 ∨ (r:K)^4 = 16) ∧
      (2 ∣ b.val → (r:K)^4 = 6 ∨ (r:K)^4 = 16)) := by
  revert b
  decide +kernel

private theorem four_pow (a w : ℕ) :
    (((2^a*7^w : ℕ):K)^4) = (16:K)^(a%5) := by
  have hpow : (16:K)^a = (16:K)^(a%5) := calc
    (16:K)^a = (16:K)^(5*(a/5)+a%5) := congrArg (fun e:ℕ => (16:K)^e) (by omega)
    _ = _ := by rw [pow_add,pow_mul,show (16:K)^5 = 1 by decide,one_pow,one_mul]
  push_cast
  rw [mul_pow,pow_right_comm (2:K) a 4,pow_right_comm (7:K) w 4]
  rw [show (2:K)^4=16 by decide,show (7:K)^4=1 by decide,one_pow,mul_one,hpow]

private theorem residues (j : Fin 5)
    (h : (16:K)^j.val = 6 ∨ (16:K)^j.val = 16) :
    j.val = 1 ∨ j.val = 2 := by
  fin_cases j <;> revert h <;> decide

private theorem exponent (a w : ℕ) (ha : 0 < a) :
    let n := 2^a*7^w
    100 ≤ n →
    n%200 ∈ ([32,72,86,112,152,172,192] : List ℕ) →
    (∀ d ∈ Nat.digits 10 (n*(n+1)/2), d%3 ≠ 0 ∧ d ≠ 5) →
    a%5 = 1 ∨ a%5 = 2 := by
  dsimp only
  intro hn h200 hd
  by_cases hsmall : a < 3
  · omega
  let n := 2^a*7^w
  change 100 ≤ n at hn
  change n%200 ∈ _ at h200
  change (∀ d ∈ Nat.digits 10 (n*(n+1)/2), d%3 ≠ 0 ∧ d ≠ 5) at hd
  have hT : 100 ≤ n*(n+1)/2 := by
    have hh : 200 ≤ n*(n+1) := by nlinarith
    omega
  have hdigit := hd _ (hundreds_mem hT)
  rw [hundred_reduce] at hdigit
  let r := n%2000
  have hr : r < 2000 := Nat.mod_lt _ (by decide)
  have h8n : 8 ∣ n := by
    change 2^3 ∣ 2^a*7^w
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have h8 : 8 ∣ r := by dsimp [r]; omega
  let b : Fin 250 := ⟨r/8, by omega⟩
  have hb : 8*b.val = r := by dsimp [b]; omega
  have h200r : r%200 ∈ ([32,72,86,112,152,172,192] : List ℕ) := by
    have e : r%200 = n%200 := by dsimp [r]; omega
    rwa [e]
  have hrK : (r:K) = (n:K) := by
    apply (ZMod.natCast_eq_natCast_iff' r n 25).2
    dsimp [r]
    omega
  have htab := suffix_table b
  dsimp only at htab
  rw [hb] at htab
  have hp := htab h200r hdigit.1 hdigit.2
  have heq : (r:K)^4 = (16:K)^(a%5) := by rw [hrK]; exact four_pow a w
  by_cases ha3 : a = 3
  · have bad := hp.1
    rw [heq,ha3] at bad
    exact False.elim ((by decide : ¬ ((16:K)^(3%5:ℕ)=6 ∨ (16:K)^(3%5:ℕ)=11 ∨
      (16:K)^(3%5:ℕ)=16)) bad)
  · have h16n : 16 ∣ n := by
      change 2^4 ∣ 2^a*7^w
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    have h16 : 16 ∣ r := by dsimp [r]; omega
    have hb2 : 2 ∣ b.val := by dsimp [b]; omega
    have hgood := hp.2 hb2
    rw [heq] at hgood
    exact residues ⟨a%5, Nat.mod_lt _ (by decide)⟩ hgood

/-- The first surviving exponent class in the even smooth case. -/
def H1 : Prop :=
  ∀ u w : ℕ, let n := 2 ^ (u + 1) * 7 ^ w
    100 ≤ n → n % 200 ∈ ([32, 72, 86, 112, 152, 172, 192] : List ℕ) →
    (∀ d ∈ Nat.digits 10 (n * (n + 1) / 2), d % 3 ≠ 0 ∧ d ≠ 5) →
    (u + 1) % 5 = 1 → (Nat.digits 10 (n * (n + 1) / 2)).prod = n → False

/-- The second surviving exponent class in the even smooth case. -/
def H2 : Prop :=
  ∀ u w : ℕ, let n := 2 ^ (u + 1) * 7 ^ w
    100 ≤ n → n % 200 ∈ ([32, 72, 86, 112, 152, 172, 192] : List ℕ) →
    (∀ d ∈ Nat.digits 10 (n * (n + 1) / 2), d % 3 ≠ 0 ∧ d ≠ 5) →
    (u + 1) % 5 = 2 → (Nat.digits 10 (n * (n + 1) / 2)).prod = n → False

theorem main : H1 → H2 → OMA.R_oeis_a307792_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 u w
  dsimp only
  intro hn hm hd hp
  rcases exponent (u+1) w (by omega) hn hm hd with h | h
  · exact h1 u w hn hm hd h hp
  · exact h2 u w hn hm hd h hp

end OMA.R_oeis_a307792_R1_H1_R1_H4_R1_H2_R1

