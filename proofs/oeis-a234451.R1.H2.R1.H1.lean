import OMAReductions.R_oeis_a234451_R1_H2_R1
import Mathlib

/-!
Proves the finite band 212 through 2000 by explicit positive witnesses.
Credits @AaronChapman for the band reduction and @prathameshnium for its parent.
FactorDB supplied untrusted factorization inputs for the Pratt certificates;
all factor products and modular powers are checked by the Lean kernel,
and Mathlib lucas_primality proves the corresponding prime numbers.
Euler product evaluation and a packed witness table certify each case.
The infinite conjecture and the other finite bands remain open.
-/

namespace TotientPrimeBand

def powMod (a n p : ℕ) : ℕ :=
  if h : n=0 then 1%p else
    let r := powMod a (n/2) p
    if n%2=0 then (r*r)%p else (r*r*a)%p
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem powMod_eq (a n p : ℕ) : powMod a n p = a^n%p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [powMod]
    split_ifs with hn he
    · simp [hn]
    · have hlt : n/2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rw [ih _ hlt]
      have hsum : n/2+n/2=n := by omega
      calc
        _ = a^(n/2+n/2)%p := by simp [pow_add,Nat.mul_mod]
        _ = _ := by rw [hsum]
    · have hlt : n/2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rw [ih _ hlt]
      have hmod : n%2 < 2 := Nat.mod_lt _ (by decide)
      have hsum : n/2+n/2+1=n := by omega
      calc
        _ = a^(n/2+n/2+1)%p := by simp [pow_add,Nat.mul_mod]
        _ = _ := by rw [hsum]

def factorProduct (F : List (ℕ × ℕ)) : ℕ := (F.map (fun x => x.1^x.2)).prod

theorem prime_factor_mem (F : List (ℕ × ℕ)) (hf : ∀ x ∈ F, x.1.Prime)
    (q : ℕ) (hq : q.Prime) (hd : q ∣ factorProduct F) : ∃ x ∈ F, q=x.1 := by
  induction F with
  | nil => simp [factorProduct] at hd; exact (hq.ne_one hd).elim
  | cons x F ih =>
    change q ∣ x.1^x.2*factorProduct F at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hdiv := hq.dvd_of_dvd_pow hd
      have he : q=x.1 := (Nat.dvd_prime (hf x (by simp))).mp hdiv |>.resolve_left hq.ne_one
      exact ⟨x,by simp,he⟩
    · obtain ⟨y,hy,he⟩ := ih (fun y hy => hf y (by simp [hy])) hd
      exact ⟨y,by simp [hy],he⟩

def cert (p a : ℕ) (F : List (ℕ × ℕ)) : Bool :=
  decide (1<p ∧ factorProduct F=p-1 ∧ powMod a (p-1) p=1) &&
    F.all (fun x => decide (powMod a ((p-1)/x.1) p ≠ 1))

theorem certified_prime (p a : ℕ) (F : List (ℕ × ℕ))
    (hf : ∀ x ∈ F, x.1.Prime) (hcert : cert p a F=true) : p.Prime := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hcert
  obtain ⟨⟨hp,hprod,hpow⟩,hne⟩ := hcert
  apply lucas_primality p (a:ZMod p)
  · have h := congrArg (fun z : ℕ => (z:ZMod p)) hpow
    simpa only [powMod_eq,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_one] using h
  · intro q hq hqp
    obtain ⟨x,hx,rfl⟩ := prime_factor_mem F hf q hq (hprod.symm ▸ hqp)
    intro he
    have h := congrArg ZMod.val he
    rw [← Nat.cast_pow,ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp] at h
    exact hne x hx ((powMod_eq _ _ _).trans h)


/- Pratt certificates: factor products and modular powers are kernel checked. -/

private theorem prime_0 : Nat.Prime 2 := by norm_num

private theorem prime_1 : Nat.Prime 3 := by norm_num

private theorem prime_2 : Nat.Prime 5 := by norm_num

private theorem prime_3 : Nat.Prime 7 := by norm_num

private theorem prime_4 : Nat.Prime 11 := by norm_num

private theorem prime_5 : Nat.Prime 13 := by norm_num

private theorem prime_6 : Nat.Prime 17 := by norm_num

private theorem prime_7 : Nat.Prime 19 := by norm_num

private theorem prime_8 : Nat.Prime 23 := by norm_num

private theorem prime_9 : Nat.Prime 29 := by norm_num

private theorem prime_10 : Nat.Prime 31 := by norm_num

private theorem prime_11 : Nat.Prime 37 := by norm_num

private theorem prime_12 : Nat.Prime 41 := by norm_num

private theorem prime_13 : Nat.Prime 43 := by norm_num

private theorem prime_14 : Nat.Prime 53 := by norm_num

private theorem prime_15 : Nat.Prime 59 := by norm_num

private theorem prime_16 : Nat.Prime 73 := by norm_num

private theorem prime_17 : Nat.Prime 79 := by norm_num

private theorem prime_18 : Nat.Prime 83 := by norm_num

private theorem prime_19 : Nat.Prime 89 := by norm_num

private theorem prime_20 : Nat.Prime 97 := by norm_num

private theorem prime_21 : Nat.Prime 103 := by norm_num

private theorem prime_22 : Nat.Prime 109 := by norm_num

private theorem prime_23 : Nat.Prime 113 := by norm_num

private theorem prime_24 : Nat.Prime 131 := by norm_num

private theorem prime_25 : Nat.Prime 163 := by norm_num

private theorem prime_26 : Nat.Prime 167 := by norm_num

private theorem prime_27 : Nat.Prime 179 := by norm_num

private theorem prime_28 : Nat.Prime 223 := by norm_num

private theorem prime_29 : Nat.Prime 227 := by norm_num

private theorem prime_30 : Nat.Prime 241 := by norm_num

private theorem prime_31 : Nat.Prime 251 := by norm_num

private theorem prime_32 : Nat.Prime 257 := by norm_num

private theorem prime_33 : Nat.Prime 271 := by norm_num

private theorem prime_34 : Nat.Prime 277 := by norm_num

private theorem prime_35 : Nat.Prime 281 := by norm_num

private theorem prime_36 : Nat.Prime 307 := by norm_num

private theorem prime_37 : Nat.Prime 331 := by norm_num

private theorem prime_38 : Nat.Prime 353 := by norm_num

private theorem prime_39 : Nat.Prime 389 := by norm_num

private theorem prime_40 : Nat.Prime 397 := by norm_num

private theorem prime_41 : Nat.Prime 431 := by norm_num

private theorem prime_42 : Nat.Prime 457 := by norm_num

private theorem prime_43 : Nat.Prime 461 := by norm_num

private theorem prime_44 : Nat.Prime 499 := by norm_num

private theorem prime_45 : Nat.Prime 647 := by norm_num

private theorem prime_46 : Nat.Prime 683 := by norm_num

private theorem prime_47 : Nat.Prime 857 := by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_48 : cert 1109 2 [(2,2),(277,1)]=true := by decide +kernel

private theorem prime_48 : Nat.Prime 1109 := by
  apply certified_prime 1109 2 [(2,2),(277,1)] ?_ cert_48
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_49 : cert 1163 5 [(2,1),(7,1),(83,1)]=true := by decide +kernel

private theorem prime_49 : Nat.Prime 1163 := by
  apply certified_prime 1163 5 [(2,1),(7,1),(83,1)] ?_ cert_49
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_3
  · exact prime_18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_50 : cert 1987 2 [(2,1),(3,1),(331,1)]=true := by decide +kernel

private theorem prime_50 : Nat.Prime 1987 := by
  apply certified_prime 1987 2 [(2,1),(3,1),(331,1)] ?_ cert_50
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_51 : cert 2053 2 [(2,2),(3,3),(19,1)]=true := by decide +kernel

private theorem prime_51 : Nat.Prime 2053 := by
  apply certified_prime 2053 2 [(2,2),(3,3),(19,1)] ?_ cert_51
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_52 : cert 2113 5 [(2,6),(3,1),(11,1)]=true := by decide +kernel

private theorem prime_52 : Nat.Prime 2113 := by
  apply certified_prime 2113 5 [(2,6),(3,1),(11,1)] ?_ cert_52
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_53 : cert 2179 7 [(2,1),(3,2),(11,2)]=true := by decide +kernel

private theorem prime_53 : Nat.Prime 2179 := by
  apply certified_prime 2179 7 [(2,1),(3,2),(11,2)] ?_ cert_53
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_54 : cert 2393 3 [(2,3),(13,1),(23,1)]=true := by decide +kernel

private theorem prime_54 : Nat.Prime 2393 := by
  apply certified_prime 2393 3 [(2,3),(13,1),(23,1)] ?_ cert_54
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_5
  · exact prime_8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_55 : cert 2411 6 [(2,1),(5,1),(241,1)]=true := by decide +kernel

private theorem prime_55 : Nat.Prime 2411 := by
  apply certified_prime 2411 6 [(2,1),(5,1),(241,1)] ?_ cert_55
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_56 : cert 2657 3 [(2,5),(83,1)]=true := by decide +kernel

private theorem prime_56 : Nat.Prime 2657 := by
  apply certified_prime 2657 3 [(2,5),(83,1)] ?_ cert_56
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_57 : cert 2711 7 [(2,1),(5,1),(271,1)]=true := by decide +kernel

private theorem prime_57 : Nat.Prime 2711 := by
  apply certified_prime 2711 7 [(2,1),(5,1),(271,1)] ?_ cert_57
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_58 : cert 2767 3 [(2,1),(3,1),(461,1)]=true := by decide +kernel

private theorem prime_58 : Nat.Prime 2767 := by
  apply certified_prime 2767 3 [(2,1),(3,1),(461,1)] ?_ cert_58
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_43

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_59 : cert 3221 10 [(2,2),(5,1),(7,1),(23,1)]=true := by decide +kernel

private theorem prime_59 : Nat.Prime 3221 := by
  apply certified_prime 3221 10 [(2,2),(5,1),(7,1),(23,1)] ?_ cert_59
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_3
  · exact prime_8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_60 : cert 3449 3 [(2,3),(431,1)]=true := by decide +kernel

private theorem prime_60 : Nat.Prime 3449 := by
  apply certified_prime 3449 3 [(2,3),(431,1)] ?_ cert_60
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_41

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_61 : cert 4099 2 [(2,1),(3,1),(683,1)]=true := by decide +kernel

private theorem prime_61 : Nat.Prime 4099 := by
  apply certified_prime 4099 2 [(2,1),(3,1),(683,1)] ?_ cert_61
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_62 : cert 5011 2 [(2,1),(3,1),(5,1),(167,1)]=true := by decide +kernel

private theorem prime_62 : Nat.Prime 5011 := by
  apply certified_prime 5011 2 [(2,1),(3,1),(5,1),(167,1)] ?_ cert_62
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_63 : cert 6899 2 [(2,1),(3449,1)]=true := by decide +kernel

private theorem prime_63 : Nat.Prime 6899 := by
  apply certified_prime 6899 2 [(2,1),(3449,1)] ?_ cert_63
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_64 : cert 10601 3 [(2,3),(5,2),(53,1)]=true := by decide +kernel

private theorem prime_64 : Nat.Prime 10601 := by
  apply certified_prime 10601 3 [(2,3),(5,2),(53,1)] ?_ cert_64
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_65 : cert 11621 2 [(2,2),(5,1),(7,1),(83,1)]=true := by decide +kernel

private theorem prime_65 : Nat.Prime 11621 := by
  apply certified_prime 11621 2 [(2,2),(5,1),(7,1),(83,1)] ?_ cert_65
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_3
  · exact prime_18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_66 : cert 13799 7 [(2,1),(6899,1)]=true := by decide +kernel

private theorem prime_66 : Nat.Prime 13799 := by
  apply certified_prime 13799 7 [(2,1),(6899,1)] ?_ cert_66
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_63

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_67 : cert 14149 6 [(2,2),(3,3),(131,1)]=true := by decide +kernel

private theorem prime_67 : Nat.Prime 14149 := by
  apply certified_prime 14149 6 [(2,2),(3,3),(131,1)] ?_ cert_67
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_68 : cert 15121 11 [(2,4),(3,3),(5,1),(7,1)]=true := by decide +kernel

private theorem prime_68 : Nat.Prime 15121 := by
  apply certified_prime 15121 11 [(2,4),(3,3),(5,1),(7,1)] ?_ cert_68
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_69 : cert 19867 2 [(2,1),(3,1),(7,1),(11,1),(43,1)]=true := by decide +kernel

private theorem prime_69 : Nat.Prime 19867 := by
  apply certified_prime 19867 2 [(2,1),(3,1),(7,1),(11,1),(43,1)] ?_ cert_69
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_3
  · exact prime_4
  · exact prime_13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_70 : cert 27017 5 [(2,3),(11,1),(307,1)]=true := by decide +kernel

private theorem prime_70 : Nat.Prime 27017 := by
  apply certified_prime 27017 5 [(2,3),(11,1),(307,1)] ?_ cert_70
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_4
  · exact prime_36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_71 : cert 32771 2 [(2,1),(5,1),(29,1),(113,1)]=true := by decide +kernel

private theorem prime_71 : Nat.Prime 32771 := by
  apply certified_prime 32771 2 [(2,1),(5,1),(29,1),(113,1)] ?_ cert_71
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_9
  · exact prime_23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_72 : cert 43691 6 [(2,1),(5,1),(17,1),(257,1)]=true := by decide +kernel

private theorem prime_72 : Nat.Prime 43691 := by
  apply certified_prime 43691 6 [(2,1),(5,1),(17,1),(257,1)] ?_ cert_72
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_6
  · exact prime_32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_73 : cert 48221 2 [(2,2),(5,1),(2411,1)]=true := by decide +kernel

private theorem prime_73 : Nat.Prime 48221 := by
  apply certified_prime 48221 2 [(2,2),(5,1),(2411,1)] ?_ cert_73
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_55

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_74 : cert 54217 5 [(2,3),(3,3),(251,1)]=true := by decide +kernel

private theorem prime_74 : Nat.Prime 54217 := by
  apply certified_prime 54217 5 [(2,3),(3,3),(251,1)] ?_ cert_74
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_75 : cert 65539 2 [(2,1),(3,2),(11,1),(331,1)]=true := by decide +kernel

private theorem prime_75 : Nat.Prime 65539 := by
  apply certified_prime 65539 2 [(2,1),(3,2),(11,1),(331,1)] ?_ cert_75
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_4
  · exact prime_37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_76 : cert 77141 3 [(2,2),(5,1),(7,1),(19,1),(29,1)]=true := by decide +kernel

private theorem prime_76 : Nat.Prime 77141 := by
  apply certified_prime 77141 3 [(2,2),(5,1),(7,1),(19,1),(29,1)] ?_ cert_76
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_77 : cert 87211 13 [(2,1),(3,3),(5,1),(17,1),(19,1)]=true := by decide +kernel

private theorem prime_77 : Nat.Prime 87211 := by
  apply certified_prime 87211 13 [(2,1),(3,3),(5,1),(17,1),(19,1)] ?_ cert_77
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_6
  · exact prime_7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_78 : cert 90199 3 [(2,1),(3,2),(5011,1)]=true := by decide +kernel

private theorem prime_78 : Nat.Prime 90199 := by
  apply certified_prime 90199 3 [(2,1),(3,2),(5011,1)] ?_ cert_78
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_62

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_79 : cert 115079 17 [(2,1),(163,1),(353,1)]=true := by decide +kernel

private theorem prime_79 : Nat.Prime 115079 := by
  apply certified_prime 115079 17 [(2,1),(163,1),(353,1)] ?_ cert_79
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_25
  · exact prime_38

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_80 : cert 155377 5 [(2,4),(3,2),(13,1),(83,1)]=true := by decide +kernel

private theorem prime_80 : Nat.Prime 155377 := by
  apply certified_prime 155377 5 [(2,4),(3,2),(13,1),(83,1)] ?_ cert_80
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_5
  · exact prime_18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_81 : cert 159403 5 [(2,1),(3,1),(31,1),(857,1)]=true := by decide +kernel

private theorem prime_81 : Nat.Prime 159403 := by
  apply certified_prime 159403 5 [(2,1),(3,1),(31,1),(857,1)] ?_ cert_81
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_10
  · exact prime_47

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_82 : cert 178831 6 [(2,1),(3,2),(5,1),(1987,1)]=true := by decide +kernel

private theorem prime_82 : Nat.Prime 178831 := by
  apply certified_prime 178831 6 [(2,1),(3,2),(5,1),(1987,1)] ?_ cert_82
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_83 : cert 246241 11 [(2,5),(3,4),(5,1),(19,1)]=true := by decide +kernel

private theorem prime_83 : Nat.Prime 246241 := by
  apply certified_prime 246241 11 [(2,5),(3,4),(5,1),(19,1)] ?_ cert_83
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_84 : cert 262147 2 [(2,1),(3,1),(43691,1)]=true := by decide +kernel

private theorem prime_84 : Nat.Prime 262147 := by
  apply certified_prime 262147 2 [(2,1),(3,1),(43691,1)] ?_ cert_84
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_72

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_85 : cert 277427 2 [(2,1),(23,1),(37,1),(163,1)]=true := by decide +kernel

private theorem prime_85 : Nat.Prime 277427 := by
  apply certified_prime 277427 2 [(2,1),(23,1),(37,1),(163,1)] ?_ cert_85
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_8
  · exact prime_11
  · exact prime_25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_86 : cert 279073 10 [(2,5),(3,3),(17,1),(19,1)]=true := by decide +kernel

private theorem prime_86 : Nat.Prime 279073 := by
  apply certified_prime 279073 10 [(2,5),(3,3),(17,1),(19,1)] ?_ cert_86
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_6
  · exact prime_7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_87 : cert 297371 6 [(2,1),(5,1),(131,1),(227,1)]=true := by decide +kernel

private theorem prime_87 : Nat.Prime 297371 := by
  apply certified_prime 297371 6 [(2,1),(5,1),(131,1),(227,1)] ?_ cert_87
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_24
  · exact prime_29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_88 : cert 312709 7 [(2,2),(3,1),(11,1),(23,1),(103,1)]=true := by decide +kernel

private theorem prime_88 : Nat.Prime 312709 := by
  apply certified_prime 312709 7 [(2,2),(3,1),(11,1),(23,1),(103,1)] ?_ cert_88
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_4
  · exact prime_8
  · exact prime_21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_89 : cert 380629 2 [(2,2),(3,2),(97,1),(109,1)]=true := by decide +kernel

private theorem prime_89 : Nat.Prime 380629 := by
  apply certified_prime 380629 2 [(2,2),(3,2),(97,1),(109,1)] ?_ cert_89
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_20
  · exact prime_22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_90 : cert 441569 3 [(2,5),(13799,1)]=true := by decide +kernel

private theorem prime_90 : Nat.Prime 441569 := by
  apply certified_prime 441569 3 [(2,5),(13799,1)] ?_ cert_90
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_66

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_91 : cert 486307 3 [(2,1),(3,2),(27017,1)]=true := by decide +kernel

private theorem prime_91 : Nat.Prime 486307 := by
  apply certified_prime 486307 3 [(2,1),(3,2),(27017,1)] ?_ cert_91
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_70

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_92 : cert 623531 2 [(2,1),(5,1),(23,1),(2711,1)]=true := by decide +kernel

private theorem prime_92 : Nat.Prime 623531 := by
  apply certified_prime 623531 2 [(2,1),(5,1),(23,1),(2711,1)] ?_ cert_92
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_8
  · exact prime_57

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_93 : cert 1247063 5 [(2,1),(623531,1)]=true := by decide +kernel

private theorem prime_93 : Nat.Prime 1247063 := by
  apply certified_prime 1247063 5 [(2,1),(623531,1)] ?_ cert_93
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_92

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_94 : cert 1602827 2 [(2,1),(53,1),(15121,1)]=true := by decide +kernel

private theorem prime_94 : Nat.Prime 1602827 := by
  apply certified_prime 1602827 2 [(2,1),(53,1),(15121,1)] ?_ cert_94
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_14
  · exact prime_68

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_95 : cert 1664563 3 [(2,1),(3,1),(277427,1)]=true := by decide +kernel

private theorem prime_95 : Nat.Prime 1664563 := by
  apply certified_prime 1664563 3 [(2,1),(3,1),(277427,1)] ?_ cert_95
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_85

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_96 : cert 2163653 2 [(2,2),(41,1),(79,1),(167,1)]=true := by decide +kernel

private theorem prime_96 : Nat.Prime 2163653 := by
  apply certified_prime 2163653 2 [(2,2),(41,1),(79,1),(167,1)] ?_ cert_96
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_12
  · exact prime_17
  · exact prime_26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_97 : cert 3033169 7 [(2,4),(3,1),(29,1),(2179,1)]=true := by decide +kernel

private theorem prime_97 : Nat.Prime 3033169 := by
  apply certified_prime 3033169 7 [(2,4),(3,1),(29,1),(2179,1)] ?_ cert_97
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_9
  · exact prime_53

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_98 : cert 4327489 7 [(2,6),(3,2),(11,1),(683,1)]=true := by decide +kernel

private theorem prime_98 : Nat.Prime 4327489 := by
  apply certified_prime 4327489 7 [(2,6),(3,2),(11,1),(683,1)] ?_ cert_98
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_4
  · exact prime_46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_99 : cert 8597989 2 [(2,2),(3,4),(7,1),(17,1),(223,1)]=true := by decide +kernel

private theorem prime_99 : Nat.Prime 8597989 := by
  apply certified_prime 8597989 2 [(2,2),(3,4),(7,1),(17,1),(223,1)] ?_ cert_99
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_3
  · exact prime_6
  · exact prime_28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_100 : cert 26417693 2 [(2,2),(7,1),(89,1),(10601,1)]=true := by decide +kernel

private theorem prime_100 : Nat.Prime 26417693 := by
  apply certified_prime 26417693 2 [(2,2),(7,1),(89,1),(10601,1)] ?_ cert_100
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_3
  · exact prime_19
  · exact prime_64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_101 : cert 268435459 2 [(2,1),(3,4),(19,1),(87211,1)]=true := by decide +kernel

private theorem prime_101 : Nat.Prime 268435459 := by
  apply certified_prime 268435459 2 [(2,1),(3,4),(19,1),(87211,1)] ?_ cert_101
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_7
  · exact prime_77

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_102 : cert 317012317 5 [(2,2),(3,1),(26417693,1)]=true := by decide +kernel

private theorem prime_102 : Nat.Prime 317012317 := by
  apply certified_prime 317012317 5 [(2,2),(3,1),(26417693,1)] ?_ cert_102
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_100

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_103 : cert 378764059 11 [(2,1),(3,1),(353,1),(178831,1)]=true := by decide +kernel

private theorem prime_103 : Nat.Prime 378764059 := by
  apply certified_prime 378764059 11 [(2,1),(3,1),(353,1),(178831,1)] ?_ cert_103
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_38
  · exact prime_82

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_104 : cert 1073741827 2 [(2,1),(3,1),(59,1),(3033169,1)]=true := by decide +kernel

private theorem prime_104 : Nat.Prime 1073741827 := by
  apply certified_prime 1073741827 2 [(2,1),(3,1),(59,1),(3033169,1)] ?_ cert_104
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_15
  · exact prime_97

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_105 : cert 1164598319 11 [(2,1),(13,1),(281,1),(159403,1)]=true := by decide +kernel

private theorem prime_105 : Nat.Prime 1164598319 := by
  apply certified_prime 1164598319 11 [(2,1),(13,1),(281,1),(159403,1)] ?_ cert_105
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_5
  · exact prime_35
  · exact prime_81

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_106 : cert 13455809771 6 [(2,1),(5,1),(13,1),(83,1),(1247063,1)]=true := by decide +kernel

private theorem prime_106 : Nat.Prime 13455809771 := by
  apply certified_prime 13455809771 6 [(2,1),(5,1),(13,1),(83,1),(1247063,1)] ?_ cert_106
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_5
  · exact prime_18
  · exact prime_93

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_107 : cert 586709129399 7 [(2,1),(7,2),(2767,1),(2163653,1)]=true := by decide +kernel

private theorem prime_107 : Nat.Prime 586709129399 := by
  apply certified_prime 586709129399 7 [(2,1),(7,2),(2767,1),(2163653,1)] ?_ cert_107
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_3
  · exact prime_58
  · exact prime_96

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_108 : cert 1074456464321 13 [(2,6),(5,1),(179,1),(389,1),(48221,1)]=true := by decide +kernel

private theorem prime_108 : Nat.Prime 1074456464321 := by
  apply certified_prime 1074456464321 13 [(2,6),(5,1),(179,1),(389,1),(48221,1)] ?_ cert_108
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_27
  · exact prime_39
  · exact prime_73

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_109 : cert 1174847646803 2 [(2,1),(17,1),(109,1),(317012317,1)]=true := by decide +kernel

private theorem prime_109 : Nat.Prime 1174847646803 := by
  apply certified_prime 1174847646803 2 [(2,1),(17,1),(109,1),(317012317,1)] ?_ cert_109
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_6
  · exact prime_22
  · exact prime_102

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_110 : cert 2873676471761 3 [(2,4),(5,1),(73,1),(307,1),(1602827,1)]=true := by decide +kernel

private theorem prime_110 : Nat.Prime 2873676471761 := by
  apply certified_prime 2873676471761 3 [(2,4),(5,1),(73,1),(307,1),(1602827,1)] ?_ cert_110
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_16
  · exact prime_36
  · exact prime_94

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_111 : cert 4196523667099 2 [(2,1),(3,1),(7,1),(11621,1),(8597989,1)]=true := by decide +kernel

private theorem prime_111 : Nat.Prime 4196523667099 := by
  apply certified_prime 4196523667099 2 [(2,1),(3,1),(7,1),(11621,1),(8597989,1)] ?_ cert_111
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_3
  · exact prime_65
  · exact prime_99

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_112 : cert 123212705920819 2 [(2,1),(3,1),(54217,1),(378764059,1)]=true := by decide +kernel

private theorem prime_112 : Nat.Prime 123212705920819 := by
  apply certified_prime 123212705920819 2 [(2,1),(3,1),(54217,1),(378764059,1)] ?_ cert_112
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_74
  · exact prime_103

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_113 : cert 1369379108017267 22 [(2,1),(3,1),(389,1),(586709129399,1)]=true := by decide +kernel

private theorem prime_113 : Nat.Prime 1369379108017267 := by
  apply certified_prime 1369379108017267 22 [(2,1),(3,1),(389,1),(586709129399,1)] ?_ cert_113
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_39
  · exact prime_107

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_114 : cert 2217828706574743 6 [(2,1),(3,2),(123212705920819,1)]=true := by decide +kernel

private theorem prime_114 : Nat.Prime 2217828706574743 := by
  apply certified_prime 2217828706574743 6 [(2,1),(3,2),(123212705920819,1)] ?_ cert_114
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_112

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_115 : cert 2742094407638203 3 [(2,1),(3,1),(389,1),(1174847646803,1)]=true := by decide +kernel

private theorem prime_115 : Nat.Prime 2742094407638203 := by
  apply certified_prime 2742094407638203 3 [(2,1),(3,1),(389,1),(1174847646803,1)] ?_ cert_115
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_39
  · exact prime_109

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_116 : cert 36028797018963971 2 [(2,1),(5,1),(13,1),(37,1),(109,1),(246241,1),(279073,1)]=true := by decide +kernel

private theorem prime_116 : Nat.Prime 36028797018963971 := by
  apply certified_prime 36028797018963971 2 [(2,1),(5,1),(13,1),(37,1),(109,1),(246241,1),(279073,1)] ?_ cert_116
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_22
  · exact prime_83
  · exact prime_86

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_117 : cert 2394738056271424697 3 [(2,3),(7,1),(23,1),(647,1),(2873676471761,1)]=true := by decide +kernel

private theorem prime_117 : Nat.Prime 2394738056271424697 := by
  apply certified_prime 2394738056271424697 3 [(2,3),(7,1),(23,1),(647,1),(2873676471761,1)] ?_ cert_117
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_3
  · exact prime_8
  · exact prime_45
  · exact prime_110

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_118 : cert 3454631579714210387 5 [(2,1),(227,1),(457,1),(2393,1),(77141,1),(90199,1)]=true := by decide +kernel

private theorem prime_118 : Nat.Prime 3454631579714210387 := by
  apply certified_prime 3454631579714210387 5 [(2,1),(227,1),(457,1),(2393,1),(77141,1),(90199,1)] ?_ cert_118
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_29
  · exact prime_42
  · exact prime_54
  · exact prime_76
  · exact prime_78

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_119 : cert 85993956971263322921 3 [(2,3),(5,1),(1109,1),(1664563,1),(1164598319,1)]=true := by decide +kernel

private theorem prime_119 : Nat.Prime 85993956971263322921 := by
  apply certified_prime 85993956971263322921 3 [(2,3),(5,1),(1109,1),(1664563,1),(1164598319,1)] ?_ cert_119
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_48
  · exact prime_95
  · exact prime_105

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_120 : cert 147573952589676412931 2 [(2,1),(5,1),(13,1),(397,1),(2113,1),(312709,1),(4327489,1)]=true := by decide +kernel

private theorem prime_120 : Nat.Prime 147573952589676412931 := by
  apply certified_prime 147573952589676412931 2 [(2,1),(5,1),(13,1),(397,1),(2113,1),(312709,1),(4327489,1)] ?_ cert_120
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_5
  · exact prime_40
  · exact prime_52
  · exact prime_88
  · exact prime_98

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_121 : cert 19342813113834066795298819 2 [(2,1),(3,1),(499,1),(1163,1),(2657,1),(155377,1),(13455809771,1)]=true := by decide +kernel

private theorem prime_121 : Nat.Prime 19342813113834066795298819 := by
  apply certified_prime 19342813113834066795298819 2 [(2,1),(3,1),(499,1),(1163,1),(2657,1),(155377,1),(13455809771,1)] ?_ cert_121
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_44
  · exact prime_49
  · exact prime_56
  · exact prime_80
  · exact prime_106

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_122 : cert 36731771956182287320471535173 2 [(2,2),(3,1),(23,1),(14149,1),(115079,1),(380629,1),(441569,1),(486307,1)]=true := by decide +kernel

private theorem prime_122 : Nat.Prime 36731771956182287320471535173 := by
  apply certified_prime 36731771956182287320471535173 2 [(2,2),(3,1),(23,1),(14149,1),(115079,1),(380629,1),(441569,1),(486307,1)] ?_ cert_122
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_8
  · exact prime_67
  · exact prime_79
  · exact prime_89
  · exact prime_90
  · exact prime_91

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_123 : cert 1887648956206005770950101697123 2 [(2,1),(3,1),(2053,1),(3221,1),(19867,1),(2394738056271424697,1)]=true := by decide +kernel

private theorem prime_123 : Nat.Prime 1887648956206005770950101697123 := by
  apply certified_prime 1887648956206005770950101697123 2 [(2,1),(3,1),(2053,1),(3221,1),(19867,1),(2394738056271424697,1)] ?_ cert_123
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_51
  · exact prime_59
  · exact prime_69
  · exact prime_117

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_124 : cert 69982170658265444713117545258712031103399659 6 [(2,1),(227,1),(4196523667099,1),(36731771956182287320471535173,1)]=true := by decide +kernel

private theorem prime_124 : Nat.Prime 69982170658265444713117545258712031103399659 := by
  apply certified_prime 69982170658265444713117545258712031103399659 6 [(2,1),(227,1),(4196523667099,1),(36731771956182287320471535173,1)] ?_ cert_124
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_29
  · exact prime_111
  · exact prime_122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_125 : cert 431359146674410236714672241392314090778194310760649159697657763987459 2 [(2,1),(3,1),(297371,1),(3454631579714210387,1),(69982170658265444713117545258712031103399659,1)]=true := by decide +kernel

private theorem prime_125 : Nat.Prime 431359146674410236714672241392314090778194310760649159697657763987459 := by
  apply certified_prime 431359146674410236714672241392314090778194310760649159697657763987459 2 [(2,1),(3,1),(297371,1),(3454631579714210387,1),(69982170658265444713117545258712031103399659,1)] ?_ cert_125
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_87
  · exact prime_118
  · exact prime_124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_126 : cert 104172271624747746548384503060864377451510556358244794631358260793846207851 3 [(2,1),(3,3),(5,2),(19,1),(29,1),(389,1),(2217828706574743,1),(85993956971263322921,1),(1887648956206005770950101697123,1)]=true := by decide +kernel

private theorem prime_126 : Nat.Prime 104172271624747746548384503060864377451510556358244794631358260793846207851 := by
  apply certified_prime 104172271624747746548384503060864377451510556358244794631358260793846207851 3 [(2,1),(3,3),(5,2),(19,1),(29,1),(389,1),(2217828706574743,1),(85993956971263322921,1),(1887648956206005770950101697123,1)] ?_ cert_126
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_7
  · exact prime_9
  · exact prime_39
  · exact prime_114
  · exact prime_119
  · exact prime_123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_127 : cert 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636227 2 [(2,1),(3,1),(1074456464321,1),(1369379108017267,1),(2742094407638203,1),(104172271624747746548384503060864377451510556358244794631358260793846207851,1)]=true := by decide +kernel

private theorem prime_127 : Nat.Prime 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636227 := by
  apply certified_prime 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636227 2 [(2,1),(3,1),(1074456464321,1),(1369379108017267,1),(2742094407638203,1),(104172271624747746548384503060864377451510556358244794631358260793846207851,1)] ?_ cert_127
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_108
  · exact prime_113
  · exact prime_115
  · exact prime_126

def exponents : List ℕ := [12,15,16,18,28,30,55,67,84,228,390]

private theorem prime_exponent (e : ℕ) (h : e ∈ exponents) : (2^e+3).Prime := by
  simp only [exponents,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_61
  · exact prime_71
  · exact prime_75
  · exact prime_84
  · exact prime_101
  · exact prime_104
  · exact prime_116
  · exact prime_120
  · exact prime_121
  · exact prime_125
  · exact prime_127

def fastPhi (n : ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p-1)

theorem fastPhi_eq (n : ℕ) : fastPhi n = Nat.totient n :=
  (Nat.totient_eq_div_primeFactors_mul n).symm


def table : ℕ := 1170323145159819399251303142807410714325619924239110753118536893162897413489392024094614518591771134392723151781803927144260697091756869231608289404143826787947223799411907774109473026855055379660406113723262036467025949250252995431383889563912140087816330069343108886642231445955704635501347828142930056893410633579634987678278276486088069638500669249877390793796402601594081343572468874902015019517434339676812612733008517116222050660261923690346253331856214476860190129772806558518957540337273012367600757736038512228882179156926371502286951076698207989734298745691366497203374048549962964050345705802104867959189051039541247937923495736344982950126565774660950504648854405060539499930120422411423033269504543426533984342873980509971644074173273731544488282481122950436125808804669620775634208038887424252594019542958680757348522561507839494513766807452477248895407653575692809520678466602658555500093847035740203114205298620082518183343469736256879464039894163923551062664211581094969793926352617570050387761408560093977038306568805099338320640396507152327681132089500122115135406656837134764234338221516525242801768994297059408998966715658233927891978037897734343329821668810576376467038175538683038307500480144825272917874224149423033439233298812487515915324142161135257227863684787614195820554874533408783557287535943943255291475028512279258752627946542464929269432249207557092020817676862933846580231657848540281362134808272189752677814504014083086442893882979507266220130155333434521792416412222073460291560475322023023320919202385407050357191505779779352569952206151360489722857672429567888280299688661611856306150182079790066878856816220805409558932414342291998446836631522591720044393880367295316661467336046407136474196135485664775418877830481725172425097351390418105231642521233663056959597054067907049463603724004298309114167748460696654095986446230746911703507669206386159517904244800569487244253793968393109763887618162009791884493516198036132247833033082346770777696026253171513504158256985416382391207740797233184822936570434706957436100330502109761081748943987039878721646113055188765837751326753459537525831985077715095105789678996128175849516624107194887663083056694692601778341533093723775923225985604052213944771222831253426986891103074051760348449969177511891601194218019269417142715812504587212699295059020840531604376079474376322511065434449258405181117489941746498339489639724978275705872714229873776274406963540365319964937936888151881670760376613505682102597658001889140679840082113695600504257691881071903105392383173173987549565533918636375826671604035389716306999316670317953712444755605135344237006523169414231120101920965700323432878978234996733609198602926958272586702906300838382756271719946033524660579806897510525893322851677919019338575549935728910166939128048278383419112085576411200340922369619686075678405508457678648032436100999535894608642714378985841019003870443315884296702152875391432636301249111044253473845074287657390242169633730035496447127865053105776076334698847244597686819258108750221778587227500299522610586610124561963921356211316037789105829955599781361155281266976315732105223182668708105287681609543495531636428019501242798740316283291858189221202113405910622278681146757535500413587882757904313908040129927622263976426032403950382432685782181697971272036191523659905186391139390174155773572949356509414752333009452998105878632006406490530592085702279639278224518856870646473415663308604901247330966301796516249112111668978795099158372658232741464400637466213145284619677762181051037526913594124214055341573578797026131766734797289205496632736000313384570468120415273917773756947242651780917308904160641794445528449297882654334813623128035964225708583629718617346911205960077801532377072519491071894819273295999518204233243594972496703961591386479610354730802482018400712232428535303372122432766491555861859856971569777014136241403995110940976153160162634477664818110318081519021171312289106558898545865072497998624749841276060818661371443322568456024688000737322927115139963931046785081338161951620503983864294462936399199989934685716586254633243069598213097938919225321195236132856104945900304687618872642983905119995599569158559955050094123406091347627666849230112513580217655630084331136453806404771993582029051244424397495345767860314459104257719836846029335317335188242838416469630652636549065163601027143781150641572192417518922338085479725636504175746175646807575108280969627535202379459293453662797189675342128744560211897858735050715368493843865712139274977806167918736691541668165852519579938174700968627872112917006873472653575250546653653918368150032613532539195007493117325364815518747173014496114046784765866947610813895177242077629546131554554735453884294006910682453428370562537423804839443828523029068645624094551037091842493178108590282720961332221595639194189949886206242203403868134780804605464941163426619379688780510770508239152296743548362582018255109999810631865182962327784648854803678946881580655002082704531578927616650981029361501102032087617090143198921656329524115672425472672394941692200678590278889901495725072726853818512862116286687865052514933667743148532021838360635816480343760711425655264630893486874266547511102837388526814450455957482641819967116223100796934897745043770949469721742551077760176296275847458578808830929133109067500112640991819516525144716689359995468309405665379354542060921280697141585469788767001913166499047568221300422211548887060618785456044638201998164712244623380966471668809559704958581002561475857300686435375820071631995638987265078183392769623482719093996748620332351372046989024758816964484561565849369519443638755727757200441823173070974382797509028510619427474278136046248665587186461179089695985255405974712559144137655028018991428063183291606926884064203488172968234289688463004516218309561556426039652638801005973831140049441559351230324324375185791929431247877457703034303992952367458191732496668842743279878739110991694798074568758449391186024007007529575964768121803832737347677557784067339401463140369872201841775243943828017960025873320422153750532551854800366721400242404032784819278431023944763283671283086503735113953028083174131673839357269458869813276844617150634550036324022687080846392265466038336310539781268075189617470592134327534540031086874453725395245076229968498048006027460557222647641321566075061305557753303689196306735704313532294544148244052421407807093711643382433017775626789615813318124534966614954628277637167755477419109062893908687309448023388381282963918659445818580612457480486187957605600921659776588590508376054448354640917967557684087181522906386070755651924873771179570811392806262245797539075057246082313123675183909497226881997633329408777543141728715079045761131790032264553048329933462627531493165136136078561418708524722317220870845635032996124091165589110257183667101951005490780366462948271131727440040766006389479411769227123712112798840431709386260107153765086920617786604832654478747506780185828312536055599625286137105822191463676056029591963382497748166262982443074127129620598607622459518708423111551560148834534072914351117297519822124252003741967777587982084867241391130387011036810849363423317322555601872272836042488632491307926771330177151024887470586053911514931228753071941443581704197280255523134754602977441694340058397812024294722131536223742527762010352287256487384611710349892078516252120615968538982477535525140346180027427882895398920841134004256831981330575380994250123331264428527601807841932503747777290931118541837345248176126312820209791006911934924633843922051749933391157296439203885814146534483219527264370821855462839035692743029837111590537213628975909385027984240581625483744382392380644035692934733571587828730509437833130533166377765286853797032559831755470436609925209001631149398852229717770336915627014812602225333241401682542643616193953863804348381745649163713312714575918497610297702390554996445842513851224273215148087388998387973928909888285895449873191703174824162233698004185073885171648874968592285638296983927766416197368509694367850849077658880236762683540948436676185062007435659027316424267174816958702041563437609168775865496723502158104125415113680102739030096355452028954090968661697106429706116499335356578894540917465334558982671363397149097735622008401195000611682344529625485120352514156659974360276681548051998618770630933971361935649920969351544090184496694673962182499351513850836140868427651013981358909693016485116161143860407692192693976235413308244389808341350125706206751616774544987477047638390256147062772303564109071296187817617791451902717743639170537647599078831869581164177099527548432095107251799498870840282407556753673433014261111397761940947149785415653394240255905120151945399799618190913102601665314992036466948516806549123808837486425039976770494633933149318601650920330004457018598935314435897068005155441385027326003810089809010081203145019384683067418383821547369996067686365399729814549164756736111440274428504364629603418480539581928648583367172353450772283451554595034967513108459665935302581030166185154882945471880749789703386638588385920354691793661775358768874075150337555372448457234349879511309492925542425372961449790127808066988035949510837001780477531507157474529822335702612116155464780885081388153311872273139675555819868893968150926763245531913758636817459168550571243824410515357493765170135795631537933186315540935881609930490976636585785496646427209799752876539681873843254851441545891749597259210102678431231711154929509367612641948668091897828841757562609459871141085239273888507645959766978199778950730915828040377855283453705964153674821853280823276728431113118409360834309521806445580205159425029488392067359166820617307610483352118882940129051362363838633520265742264011394829547550097585441986549863639853048015070925690157499853532334755312563988855060328216878495480582388375857608840735847087312862512854792893841579881156564821152597092394322917935391759449287407566620474130706240484875809158294913745813169861022471819342786683702216543008898013573194155152508351251085905280561624646060777205076795628880068680398151063346000296452929646634591565443605229461439459817252529849277310294848637796786970165408652075131982530336728537773647470119219056088866646873568138401506251532286541985605682941830937063484992990210602136202450004007253213831223052360502662385160043385739252143233158732186255991723425625508515237006811178596235314478643290993076275547780533756971983387175916271159831766293385062331798780505805308314226155360779103138061682726010540713920527414716211596670515233560928923625206474406213285570244000035133201481148557082320935659461976676661641135534450403795431120472763407273668299999650744909079464122994898101954477507874095783631065189872324103300193484826

def wk (n : ℕ) : ℕ := (table >>> (20*(n-212))) &&& 2047
def we (n : ℕ) : ℕ := (table >>> (20*(n-212)+11)) &&& 511

def valid (n : ℕ) : Bool :=
  decide (0 < wk n ∧ wk n < n ∧
    3*fastPhi (wk n)+fastPhi (n-wk n)=6*we n ∧ we n ∈ exponents)

theorem valid_sound (n : ℕ) (h : valid n = true) :
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2^e+3).Prime := by
  have hh : 0 < wk n ∧ wk n < n ∧
      3*fastPhi (wk n)+fastPhi (n-wk n)=6*we n ∧ we n ∈ exponents :=
    of_decide_eq_true h
  refine ⟨wk n,n-wk n,we n,hh.1,Nat.sub_pos_of_lt hh.2.1,?_,?_,prime_exponent _ hh.2.2.2⟩
  · omega
  · simpa only [fastPhi_eq] using hh.2.2.1

def block (lo len : ℕ) : Bool := (List.range len).all (fun i => valid (lo+i))

theorem block_sound (lo len n : ℕ) (h : block lo len = true)
    (hl : lo ≤ n) (hu : n < lo+len) : valid n = true := by
  have hh : ∀ i ∈ List.range len, valid (lo+i)=true := List.all_eq_true.mp h
  have he : lo+(n-lo)=n := by omega
  simpa only [he] using hh (n-lo) (List.mem_range.mpr (by omega))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_212 : block 212 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_312 : block 312 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_412 : block 412 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_512 : block 512 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_612 : block 612 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_712 : block 712 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_812 : block 812 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_912 : block 912 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_1012 : block 1012 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_1112 : block 1112 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_1212 : block 1212 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_1312 : block 1312 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_1412 : block 1412 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_1512 : block 1512 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_1612 : block 1612 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_1712 : block 1712 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_1812 : block 1812 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_1912 : block 1912 89=true := by decide +kernel

private theorem valid_all (n : ℕ) (hl : 212 ≤ n) (hu : n ≤ 2000) : valid n=true := by
  by_cases h212 : n < 312
  · exact block_sound 212 100 n block_212 (by omega) h212
  by_cases h312 : n < 412
  · exact block_sound 312 100 n block_312 (by omega) h312
  by_cases h412 : n < 512
  · exact block_sound 412 100 n block_412 (by omega) h412
  by_cases h512 : n < 612
  · exact block_sound 512 100 n block_512 (by omega) h512
  by_cases h612 : n < 712
  · exact block_sound 612 100 n block_612 (by omega) h612
  by_cases h712 : n < 812
  · exact block_sound 712 100 n block_712 (by omega) h712
  by_cases h812 : n < 912
  · exact block_sound 812 100 n block_812 (by omega) h812
  by_cases h912 : n < 1012
  · exact block_sound 912 100 n block_912 (by omega) h912
  by_cases h1012 : n < 1112
  · exact block_sound 1012 100 n block_1012 (by omega) h1012
  by_cases h1112 : n < 1212
  · exact block_sound 1112 100 n block_1112 (by omega) h1112
  by_cases h1212 : n < 1312
  · exact block_sound 1212 100 n block_1212 (by omega) h1212
  by_cases h1312 : n < 1412
  · exact block_sound 1312 100 n block_1312 (by omega) h1312
  by_cases h1412 : n < 1512
  · exact block_sound 1412 100 n block_1412 (by omega) h1412
  by_cases h1512 : n < 1612
  · exact block_sound 1512 100 n block_1512 (by omega) h1512
  by_cases h1612 : n < 1712
  · exact block_sound 1612 100 n block_1612 (by omega) h1612
  by_cases h1712 : n < 1812
  · exact block_sound 1712 100 n block_1712 (by omega) h1712
  by_cases h1812 : n < 1912
  · exact block_sound 1812 100 n block_1812 (by omega) h1812
  exact block_sound 1912 89 n block_1912 (by omega) (by omega)

end TotientPrimeBand

theorem OMA.solution : OMA.R_oeis_a234451_R1_H2_R1.H1 := by
  intro n h9 h211 hn
  exact TotientPrimeBand.valid_sound n (TotientPrimeBand.valid_all n (by omega) hn)
