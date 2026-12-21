import OMAReductions.R_oeis_a234451_R1_H2_R1
import Mathlib

/-!
Proves the finite band 2001 through 5000 by explicit positive witnesses.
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

private theorem prime_14 : Nat.Prime 47 := by norm_num

private theorem prime_15 : Nat.Prime 53 := by norm_num

private theorem prime_16 : Nat.Prime 59 := by norm_num

private theorem prime_17 : Nat.Prime 61 := by norm_num

private theorem prime_18 : Nat.Prime 73 := by norm_num

private theorem prime_19 : Nat.Prime 79 := by norm_num

private theorem prime_20 : Nat.Prime 83 := by norm_num

private theorem prime_21 : Nat.Prime 89 := by norm_num

private theorem prime_22 : Nat.Prime 97 := by norm_num

private theorem prime_23 : Nat.Prime 103 := by norm_num

private theorem prime_24 : Nat.Prime 109 := by norm_num

private theorem prime_25 : Nat.Prime 113 := by norm_num

private theorem prime_26 : Nat.Prime 127 := by norm_num

private theorem prime_27 : Nat.Prime 131 := by norm_num

private theorem prime_28 : Nat.Prime 139 := by norm_num

private theorem prime_29 : Nat.Prime 151 := by norm_num

private theorem prime_30 : Nat.Prime 163 := by norm_num

private theorem prime_31 : Nat.Prime 167 := by norm_num

private theorem prime_32 : Nat.Prime 173 := by norm_num

private theorem prime_33 : Nat.Prime 179 := by norm_num

private theorem prime_34 : Nat.Prime 181 := by norm_num

private theorem prime_35 : Nat.Prime 193 := by norm_num

private theorem prime_36 : Nat.Prime 223 := by norm_num

private theorem prime_37 : Nat.Prime 227 := by norm_num

private theorem prime_38 : Nat.Prime 241 := by norm_num

private theorem prime_39 : Nat.Prime 251 := by norm_num

private theorem prime_40 : Nat.Prime 271 := by norm_num

private theorem prime_41 : Nat.Prime 277 := by norm_num

private theorem prime_42 : Nat.Prime 281 := by norm_num

private theorem prime_43 : Nat.Prime 293 := by norm_num

private theorem prime_44 : Nat.Prime 307 := by norm_num

private theorem prime_45 : Nat.Prime 331 := by norm_num

private theorem prime_46 : Nat.Prime 353 := by norm_num

private theorem prime_47 : Nat.Prime 367 := by norm_num

private theorem prime_48 : Nat.Prime 389 := by norm_num

private theorem prime_49 : Nat.Prime 431 := by norm_num

private theorem prime_50 : Nat.Prime 449 := by norm_num

private theorem prime_51 : Nat.Prime 457 := by norm_num

private theorem prime_52 : Nat.Prime 461 := by norm_num

private theorem prime_53 : Nat.Prime 499 := by norm_num

private theorem prime_54 : Nat.Prime 509 := by norm_num

private theorem prime_55 : Nat.Prime 523 := by norm_num

private theorem prime_56 : Nat.Prime 587 := by norm_num

private theorem prime_57 : Nat.Prime 647 := by norm_num

private theorem prime_58 : Nat.Prime 673 := by norm_num

private theorem prime_59 : Nat.Prime 769 := by norm_num

private theorem prime_60 : Nat.Prime 857 := by norm_num

private theorem prime_61 : Nat.Prime 863 := by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_62 : cert 1019 2 [(2,1),(509,1)]=true := by decide +kernel

private theorem prime_62 : Nat.Prime 1019 := by
  apply certified_prime 1019 2 [(2,1),(509,1)] ?_ cert_62
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_54

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_63 : cert 1039 3 [(2,1),(3,1),(173,1)]=true := by decide +kernel

private theorem prime_63 : Nat.Prime 1039 := by
  apply certified_prime 1039 3 [(2,1),(3,1),(173,1)] ?_ cert_63
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_64 : cert 1109 2 [(2,2),(277,1)]=true := by decide +kernel

private theorem prime_64 : Nat.Prime 1109 := by
  apply certified_prime 1109 2 [(2,2),(277,1)] ?_ cert_64
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_41

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_65 : cert 1163 5 [(2,1),(7,1),(83,1)]=true := by decide +kernel

private theorem prime_65 : Nat.Prime 1163 := by
  apply certified_prime 1163 5 [(2,1),(7,1),(83,1)] ?_ cert_65
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_3
  · exact prime_20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_66 : cert 1373 2 [(2,2),(7,3)]=true := by decide +kernel

private theorem prime_66 : Nat.Prime 1373 := by
  apply certified_prime 1373 2 [(2,2),(7,3)] ?_ cert_66
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_67 : cert 1481 3 [(2,3),(5,1),(37,1)]=true := by decide +kernel

private theorem prime_67 : Nat.Prime 1481 := by
  apply certified_prime 1481 3 [(2,3),(5,1),(37,1)] ?_ cert_67
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_68 : cert 1973 2 [(2,2),(17,1),(29,1)]=true := by decide +kernel

private theorem prime_68 : Nat.Prime 1973 := by
  apply certified_prime 1973 2 [(2,2),(17,1),(29,1)] ?_ cert_68
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_6
  · exact prime_9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_69 : cert 1987 2 [(2,1),(3,1),(331,1)]=true := by decide +kernel

private theorem prime_69 : Nat.Prime 1987 := by
  apply certified_prime 1987 2 [(2,1),(3,1),(331,1)] ?_ cert_69
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_70 : cert 2039 7 [(2,1),(1019,1)]=true := by decide +kernel

private theorem prime_70 : Nat.Prime 2039 := by
  apply certified_prime 2039 7 [(2,1),(1019,1)] ?_ cert_70
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_62

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_71 : cert 2053 2 [(2,2),(3,3),(19,1)]=true := by decide +kernel

private theorem prime_71 : Nat.Prime 2053 := by
  apply certified_prime 2053 2 [(2,2),(3,3),(19,1)] ?_ cert_71
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_72 : cert 2129 3 [(2,4),(7,1),(19,1)]=true := by decide +kernel

private theorem prime_72 : Nat.Prime 2129 := by
  apply certified_prime 2129 3 [(2,4),(7,1),(19,1)] ?_ cert_72
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_73 : cert 2143 3 [(2,1),(3,2),(7,1),(17,1)]=true := by decide +kernel

private theorem prime_73 : Nat.Prime 2143 := by
  apply certified_prime 2143 3 [(2,1),(3,2),(7,1),(17,1)] ?_ cert_73
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_3
  · exact prime_6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_74 : cert 2179 7 [(2,1),(3,2),(11,2)]=true := by decide +kernel

private theorem prime_74 : Nat.Prime 2179 := by
  apply certified_prime 2179 7 [(2,1),(3,2),(11,2)] ?_ cert_74
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_75 : cert 2393 3 [(2,3),(13,1),(23,1)]=true := by decide +kernel

private theorem prime_75 : Nat.Prime 2393 := by
  apply certified_prime 2393 3 [(2,3),(13,1),(23,1)] ?_ cert_75
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_5
  · exact prime_8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_76 : cert 2411 6 [(2,1),(5,1),(241,1)]=true := by decide +kernel

private theorem prime_76 : Nat.Prime 2411 := by
  apply certified_prime 2411 6 [(2,1),(5,1),(241,1)] ?_ cert_76
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_38

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_77 : cert 2657 3 [(2,5),(83,1)]=true := by decide +kernel

private theorem prime_77 : Nat.Prime 2657 := by
  apply certified_prime 2657 3 [(2,5),(83,1)] ?_ cert_77
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_78 : cert 2707 2 [(2,1),(3,1),(11,1),(41,1)]=true := by decide +kernel

private theorem prime_78 : Nat.Prime 2707 := by
  apply certified_prime 2707 2 [(2,1),(3,1),(11,1),(41,1)] ?_ cert_78
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_4
  · exact prime_12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_79 : cert 2711 7 [(2,1),(5,1),(271,1)]=true := by decide +kernel

private theorem prime_79 : Nat.Prime 2711 := by
  apply certified_prime 2711 7 [(2,1),(5,1),(271,1)] ?_ cert_79
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_40

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_80 : cert 2767 3 [(2,1),(3,1),(461,1)]=true := by decide +kernel

private theorem prime_80 : Nat.Prime 2767 := by
  apply certified_prime 2767 3 [(2,1),(3,1),(461,1)] ?_ cert_80
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_52

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_81 : cert 2897 3 [(2,4),(181,1)]=true := by decide +kernel

private theorem prime_81 : Nat.Prime 2897 := by
  apply certified_prime 2897 3 [(2,4),(181,1)] ?_ cert_81
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_82 : cert 2963 2 [(2,1),(1481,1)]=true := by decide +kernel

private theorem prime_82 : Nat.Prime 2963 := by
  apply certified_prime 2963 2 [(2,1),(1481,1)] ?_ cert_82
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_83 : cert 3221 10 [(2,2),(5,1),(7,1),(23,1)]=true := by decide +kernel

private theorem prime_83 : Nat.Prime 3221 := by
  apply certified_prime 3221 10 [(2,2),(5,1),(7,1),(23,1)] ?_ cert_83
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_3
  · exact prime_8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_84 : cert 3449 3 [(2,3),(431,1)]=true := by decide +kernel

private theorem prime_84 : Nat.Prime 3449 := by
  apply certified_prime 3449 3 [(2,3),(431,1)] ?_ cert_84
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_49

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_85 : cert 3823 3 [(2,1),(3,1),(7,2),(13,1)]=true := by decide +kernel

private theorem prime_85 : Nat.Prime 3823 := by
  apply certified_prime 3823 3 [(2,1),(3,1),(7,2),(13,1)] ?_ cert_85
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_86 : cert 3947 2 [(2,1),(1973,1)]=true := by decide +kernel

private theorem prime_86 : Nat.Prime 3947 := by
  apply certified_prime 3947 2 [(2,1),(1973,1)] ?_ cert_86
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_68

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_87 : cert 4481 3 [(2,7),(5,1),(7,1)]=true := by decide +kernel

private theorem prime_87 : Nat.Prime 4481 := by
  apply certified_prime 4481 3 [(2,7),(5,1),(7,1)] ?_ cert_87
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_88 : cert 5011 2 [(2,1),(3,1),(5,1),(167,1)]=true := by decide +kernel

private theorem prime_88 : Nat.Prime 5011 := by
  apply certified_prime 5011 2 [(2,1),(3,1),(5,1),(167,1)] ?_ cert_88
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_89 : cert 6151 3 [(2,1),(3,1),(5,2),(41,1)]=true := by decide +kernel

private theorem prime_89 : Nat.Prime 6151 := by
  apply certified_prime 6151 3 [(2,1),(3,1),(5,2),(41,1)] ?_ cert_89
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_90 : cert 6899 2 [(2,1),(3449,1)]=true := by decide +kernel

private theorem prime_90 : Nat.Prime 6899 := by
  apply certified_prime 6899 2 [(2,1),(3449,1)] ?_ cert_90
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_84

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_91 : cert 7691 2 [(2,1),(5,1),(769,1)]=true := by decide +kernel

private theorem prime_91 : Nat.Prime 7691 := by
  apply certified_prime 7691 2 [(2,1),(5,1),(769,1)] ?_ cert_91
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_59

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_92 : cert 8963 2 [(2,1),(4481,1)]=true := by decide +kernel

private theorem prime_92 : Nat.Prime 8963 := by
  apply certified_prime 8963 2 [(2,1),(4481,1)] ?_ cert_92
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_87

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_93 : cert 10601 3 [(2,3),(5,2),(53,1)]=true := by decide +kernel

private theorem prime_93 : Nat.Prime 10601 := by
  apply certified_prime 10601 3 [(2,3),(5,2),(53,1)] ?_ cert_93
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_94 : cert 11317 2 [(2,2),(3,1),(23,1),(41,1)]=true := by decide +kernel

private theorem prime_94 : Nat.Prime 11317 := by
  apply certified_prime 11317 2 [(2,2),(3,1),(23,1),(41,1)] ?_ cert_94
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_8
  · exact prime_12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_95 : cert 11621 2 [(2,2),(5,1),(7,1),(83,1)]=true := by decide +kernel

private theorem prime_95 : Nat.Prime 11621 := by
  apply certified_prime 11621 2 [(2,2),(5,1),(7,1),(83,1)] ?_ cert_95
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_3
  · exact prime_20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_96 : cert 13183 3 [(2,1),(3,1),(13,3)]=true := by decide +kernel

private theorem prime_96 : Nat.Prime 13183 := by
  apply certified_prime 13183 3 [(2,1),(3,1),(13,3)] ?_ cert_96
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_97 : cert 13799 7 [(2,1),(6899,1)]=true := by decide +kernel

private theorem prime_97 : Nat.Prime 13799 := by
  apply certified_prime 13799 7 [(2,1),(6899,1)] ?_ cert_97
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_90

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_98 : cert 14149 6 [(2,2),(3,3),(131,1)]=true := by decide +kernel

private theorem prime_98 : Nat.Prime 14149 := by
  apply certified_prime 14149 6 [(2,2),(3,3),(131,1)] ?_ cert_98
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_99 : cert 14561 6 [(2,5),(5,1),(7,1),(13,1)]=true := by decide +kernel

private theorem prime_99 : Nat.Prime 14561 := by
  apply certified_prime 14561 6 [(2,5),(5,1),(7,1),(13,1)] ?_ cert_99
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_100 : cert 14669 2 [(2,2),(19,1),(193,1)]=true := by decide +kernel

private theorem prime_100 : Nat.Prime 14669 := by
  apply certified_prime 14669 2 [(2,2),(19,1),(193,1)] ?_ cert_100
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_7
  · exact prime_35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_101 : cert 15121 11 [(2,4),(3,3),(5,1),(7,1)]=true := by decide +kernel

private theorem prime_101 : Nat.Prime 15121 := by
  apply certified_prime 15121 11 [(2,4),(3,3),(5,1),(7,1)] ?_ cert_101
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_102 : cert 15263 5 [(2,1),(13,1),(587,1)]=true := by decide +kernel

private theorem prime_102 : Nat.Prime 15263 := by
  apply certified_prime 15263 5 [(2,1),(13,1),(587,1)] ?_ cert_102
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_5
  · exact prime_56

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_103 : cert 15383 5 [(2,1),(7691,1)]=true := by decide +kernel

private theorem prime_103 : Nat.Prime 15383 := by
  apply certified_prime 15383 5 [(2,1),(7691,1)] ?_ cert_103
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_91

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_104 : cert 19867 2 [(2,1),(3,1),(7,1),(11,1),(43,1)]=true := by decide +kernel

private theorem prime_104 : Nat.Prime 19867 := by
  apply certified_prime 19867 2 [(2,1),(3,1),(7,1),(11,1),(43,1)] ?_ cert_104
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
private def cert_105 : cert 27017 5 [(2,3),(11,1),(307,1)]=true := by decide +kernel

private theorem prime_105 : Nat.Prime 27017 := by
  apply certified_prime 27017 5 [(2,3),(11,1),(307,1)] ?_ cert_105
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_4
  · exact prime_44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_106 : cert 45179 6 [(2,1),(7,2),(461,1)]=true := by decide +kernel

private theorem prime_106 : Nat.Prime 45179 := by
  apply certified_prime 45179 6 [(2,1),(7,2),(461,1)] ?_ cert_106
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_3
  · exact prime_52

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_107 : cert 48221 2 [(2,2),(5,1),(2411,1)]=true := by decide +kernel

private theorem prime_107 : Nat.Prime 48221 := by
  apply certified_prime 48221 2 [(2,2),(5,1),(2411,1)] ?_ cert_107
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_76

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_108 : cert 52147 2 [(2,1),(3,2),(2897,1)]=true := by decide +kernel

private theorem prime_108 : Nat.Prime 52147 := by
  apply certified_prime 52147 2 [(2,1),(3,2),(2897,1)] ?_ cert_108
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_81

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_109 : cert 52733 2 [(2,2),(13183,1)]=true := by decide +kernel

private theorem prime_109 : Nat.Prime 52733 := by
  apply certified_prime 52733 2 [(2,2),(13183,1)] ?_ cert_109
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_96

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_110 : cert 54217 5 [(2,3),(3,3),(251,1)]=true := by decide +kernel

private theorem prime_110 : Nat.Prime 54217 := by
  apply certified_prime 54217 5 [(2,3),(3,3),(251,1)] ?_ cert_110
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_111 : cert 61511 7 [(2,1),(5,1),(6151,1)]=true := by decide +kernel

private theorem prime_111 : Nat.Prime 61511 := by
  apply certified_prime 61511 7 [(2,1),(5,1),(6151,1)] ?_ cert_111
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_89

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_112 : cert 62501 2 [(2,2),(5,6)]=true := by decide +kernel

private theorem prime_112 : Nat.Prime 62501 := by
  apply certified_prime 62501 2 [(2,2),(5,6)] ?_ cert_112
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_113 : cert 77141 3 [(2,2),(5,1),(7,1),(19,1),(29,1)]=true := by decide +kernel

private theorem prime_113 : Nat.Prime 77141 := by
  apply certified_prime 77141 3 [(2,2),(5,1),(7,1),(19,1),(29,1)] ?_ cert_113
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
private def cert_114 : cert 87211 13 [(2,1),(3,3),(5,1),(17,1),(19,1)]=true := by decide +kernel

private theorem prime_114 : Nat.Prime 87211 := by
  apply certified_prime 87211 13 [(2,1),(3,3),(5,1),(17,1),(19,1)] ?_ cert_114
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
private def cert_115 : cert 90199 3 [(2,1),(3,2),(5011,1)]=true := by decide +kernel

private theorem prime_115 : Nat.Prime 90199 := by
  apply certified_prime 90199 3 [(2,1),(3,2),(5011,1)] ?_ cert_115
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_88

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_116 : cert 90359 11 [(2,1),(45179,1)]=true := by decide +kernel

private theorem prime_116 : Nat.Prime 90359 := by
  apply certified_prime 90359 11 [(2,1),(45179,1)] ?_ cert_116
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_106

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_117 : cert 115079 17 [(2,1),(163,1),(353,1)]=true := by decide +kernel

private theorem prime_117 : Nat.Prime 115079 := by
  apply certified_prime 115079 17 [(2,1),(163,1),(353,1)] ?_ cert_117
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_30
  · exact prime_46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_118 : cert 124447 6 [(2,1),(3,1),(7,1),(2963,1)]=true := by decide +kernel

private theorem prime_118 : Nat.Prime 124447 := by
  apply certified_prime 124447 6 [(2,1),(3,1),(7,1),(2963,1)] ?_ cert_118
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_3
  · exact prime_82

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_119 : cert 125003 2 [(2,1),(62501,1)]=true := by decide +kernel

private theorem prime_119 : Nat.Prime 125003 := by
  apply certified_prime 125003 2 [(2,1),(62501,1)] ?_ cert_119
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_112

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_120 : cert 155377 5 [(2,4),(3,2),(13,1),(83,1)]=true := by decide +kernel

private theorem prime_120 : Nat.Prime 155377 := by
  apply certified_prime 155377 5 [(2,4),(3,2),(13,1),(83,1)] ?_ cert_120
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_5
  · exact prime_20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_121 : cert 159403 5 [(2,1),(3,1),(31,1),(857,1)]=true := by decide +kernel

private theorem prime_121 : Nat.Prime 159403 := by
  apply certified_prime 159403 5 [(2,1),(3,1),(31,1),(857,1)] ?_ cert_121
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_10
  · exact prime_60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_122 : cert 178831 6 [(2,1),(3,2),(5,1),(1987,1)]=true := by decide +kernel

private theorem prime_122 : Nat.Prime 178831 := by
  apply certified_prime 178831 6 [(2,1),(3,2),(5,1),(1987,1)] ?_ cert_122
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_69

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_123 : cert 199457 3 [(2,5),(23,1),(271,1)]=true := by decide +kernel

private theorem prime_123 : Nat.Prime 199457 := by
  apply certified_prime 199457 3 [(2,5),(23,1),(271,1)] ?_ cert_123
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_8
  · exact prime_40

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_124 : cert 205951 6 [(2,1),(3,1),(5,2),(1373,1)]=true := by decide +kernel

private theorem prime_124 : Nat.Prime 205951 := by
  apply certified_prime 205951 6 [(2,1),(3,1),(5,2),(1373,1)] ?_ cert_124
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_66

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_125 : cert 268771 2 [(2,1),(3,1),(5,1),(17,2),(31,1)]=true := by decide +kernel

private theorem prime_125 : Nat.Prime 268771 := by
  apply certified_prime 268771 2 [(2,1),(3,1),(5,1),(17,2),(31,1)] ?_ cert_125
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_6
  · exact prime_10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_126 : cert 277427 2 [(2,1),(23,1),(37,1),(163,1)]=true := by decide +kernel

private theorem prime_126 : Nat.Prime 277427 := by
  apply certified_prime 277427 2 [(2,1),(23,1),(37,1),(163,1)] ?_ cert_126
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_8
  · exact prime_11
  · exact prime_30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_127 : cert 297371 6 [(2,1),(5,1),(131,1),(227,1)]=true := by decide +kernel

private theorem prime_127 : Nat.Prime 297371 := by
  apply certified_prime 297371 6 [(2,1),(5,1),(131,1),(227,1)] ?_ cert_127
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_27
  · exact prime_37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_128 : cert 380629 2 [(2,2),(3,2),(97,1),(109,1)]=true := by decide +kernel

private theorem prime_128 : Nat.Prime 380629 := by
  apply certified_prime 380629 2 [(2,2),(3,2),(97,1),(109,1)] ?_ cert_128
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_22
  · exact prime_24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_129 : cert 441569 3 [(2,5),(13799,1)]=true := by decide +kernel

private theorem prime_129 : Nat.Prime 441569 := by
  apply certified_prime 441569 3 [(2,5),(13799,1)] ?_ cert_129
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_97

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_130 : cert 486307 3 [(2,1),(3,2),(27017,1)]=true := by decide +kernel

private theorem prime_130 : Nat.Prime 486307 := by
  apply certified_prime 486307 3 [(2,1),(3,2),(27017,1)] ?_ cert_130
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_105

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_131 : cert 623531 2 [(2,1),(5,1),(23,1),(2711,1)]=true := by decide +kernel

private theorem prime_131 : Nat.Prime 623531 := by
  apply certified_prime 623531 2 [(2,1),(5,1),(23,1),(2711,1)] ?_ cert_131
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_8
  · exact prime_79

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_132 : cert 663097 10 [(2,3),(3,1),(7,1),(3947,1)]=true := by decide +kernel

private theorem prime_132 : Nat.Prime 663097 := by
  apply certified_prime 663097 10 [(2,3),(3,1),(7,1),(3947,1)] ?_ cert_132
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_3
  · exact prime_86

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_133 : cert 750019 3 [(2,1),(3,1),(125003,1)]=true := by decide +kernel

private theorem prime_133 : Nat.Prime 750019 := by
  apply certified_prime 750019 3 [(2,1),(3,1),(125003,1)] ?_ cert_133
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_119

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_134 : cert 1247063 5 [(2,1),(623531,1)]=true := by decide +kernel

private theorem prime_134 : Nat.Prime 1247063 := by
  apply certified_prime 1247063 5 [(2,1),(623531,1)] ?_ cert_134
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_131

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_135 : cert 1602827 2 [(2,1),(53,1),(15121,1)]=true := by decide +kernel

private theorem prime_135 : Nat.Prime 1602827 := by
  apply certified_prime 1602827 2 [(2,1),(53,1),(15121,1)] ?_ cert_135
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_15
  · exact prime_101

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_136 : cert 1664563 3 [(2,1),(3,1),(277427,1)]=true := by decide +kernel

private theorem prime_136 : Nat.Prime 1664563 := by
  apply certified_prime 1664563 3 [(2,1),(3,1),(277427,1)] ?_ cert_136
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_126

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_137 : cert 2059511 11 [(2,1),(5,1),(205951,1)]=true := by decide +kernel

private theorem prime_137 : Nat.Prime 2059511 := by
  apply certified_prime 2059511 11 [(2,1),(5,1),(205951,1)] ?_ cert_137
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_138 : cert 2163653 2 [(2,2),(41,1),(79,1),(167,1)]=true := by decide +kernel

private theorem prime_138 : Nat.Prime 2163653 := by
  apply certified_prime 2163653 2 [(2,2),(41,1),(79,1),(167,1)] ?_ cert_138
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_12
  · exact prime_19
  · exact prime_31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_139 : cert 2484289 7 [(2,6),(3,2),(19,1),(227,1)]=true := by decide +kernel

private theorem prime_139 : Nat.Prime 2484289 := by
  apply certified_prime 2484289 7 [(2,6),(3,2),(19,1),(227,1)] ?_ cert_139
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_7
  · exact prime_37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_140 : cert 3033169 7 [(2,4),(3,1),(29,1),(2179,1)]=true := by decide +kernel

private theorem prime_140 : Nat.Prime 3033169 := by
  apply certified_prime 3033169 7 [(2,4),(3,1),(29,1),(2179,1)] ?_ cert_140
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_9
  · exact prime_74

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_141 : cert 4837879 3 [(2,1),(3,2),(268771,1)]=true := by decide +kernel

private theorem prime_141 : Nat.Prime 4837879 := by
  apply certified_prime 4837879 3 [(2,1),(3,2),(268771,1)] ?_ cert_141
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_142 : cert 6923089 7 [(2,4),(3,2),(131,1),(367,1)]=true := by decide +kernel

private theorem prime_142 : Nat.Prime 6923089 := by
  apply certified_prime 6923089 7 [(2,4),(3,2),(131,1),(367,1)] ?_ cert_142
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_27
  · exact prime_47

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_143 : cert 8597989 2 [(2,2),(3,4),(7,1),(17,1),(223,1)]=true := by decide +kernel

private theorem prime_143 : Nat.Prime 8597989 := by
  apply certified_prime 8597989 2 [(2,2),(3,4),(7,1),(17,1),(223,1)] ?_ cert_143
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_3
  · exact prime_6
  · exact prime_36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_144 : cert 13034603 5 [(2,1),(7,1),(61,1),(15263,1)]=true := by decide +kernel

private theorem prime_144 : Nat.Prime 13034603 := by
  apply certified_prime 13034603 5 [(2,1),(7,1),(61,1),(15263,1)] ?_ cert_144
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_3
  · exact prime_17
  · exact prime_102

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_145 : cert 13191383 5 [(2,1),(53,1),(124447,1)]=true := by decide +kernel

private theorem prime_145 : Nat.Prime 13191383 := by
  apply certified_prime 13191383 5 [(2,1),(53,1),(124447,1)] ?_ cert_145
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_15
  · exact prime_118

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_146 : cert 26417693 2 [(2,2),(7,1),(89,1),(10601,1)]=true := by decide +kernel

private theorem prime_146 : Nat.Prime 26417693 := by
  apply certified_prime 26417693 2 [(2,2),(7,1),(89,1),(10601,1)] ?_ cert_146
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_3
  · exact prime_21
  · exact prime_93

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_147 : cert 43501103 5 [(2,1),(29,1),(750019,1)]=true := by decide +kernel

private theorem prime_147 : Nat.Prime 43501103 := by
  apply certified_prime 43501103 5 [(2,1),(29,1),(750019,1)] ?_ cert_147
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_9
  · exact prime_133

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_148 : cert 144877933 2 [(2,2),(3,2),(449,1),(8963,1)]=true := by decide +kernel

private theorem prime_148 : Nat.Prime 144877933 := by
  apply certified_prime 144877933 2 [(2,2),(3,2),(449,1),(8963,1)] ?_ cert_148
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_50
  · exact prime_92

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_149 : cert 232218193 17 [(2,4),(3,1),(4837879,1)]=true := by decide +kernel

private theorem prime_149 : Nat.Prime 232218193 := by
  apply certified_prime 232218193 17 [(2,4),(3,1),(4837879,1)] ?_ cert_149
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_141

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_150 : cert 317012317 5 [(2,2),(3,1),(26417693,1)]=true := by decide +kernel

private theorem prime_150 : Nat.Prime 317012317 := by
  apply certified_prime 317012317 5 [(2,2),(3,1),(26417693,1)] ?_ cert_150
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_146

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_151 : cert 378764059 11 [(2,1),(3,1),(353,1),(178831,1)]=true := by decide +kernel

private theorem prime_151 : Nat.Prime 378764059 := by
  apply certified_prime 378764059 11 [(2,1),(3,1),(353,1),(178831,1)] ?_ cert_151
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_46
  · exact prime_122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_152 : cert 894739007 5 [(2,1),(7,1),(1039,1),(61511,1)]=true := by decide +kernel

private theorem prime_152 : Nat.Prime 894739007 := by
  apply certified_prime 894739007 5 [(2,1),(7,1),(1039,1),(61511,1)] ?_ cert_152
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_3
  · exact prime_63
  · exact prime_111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_153 : cert 1164598319 11 [(2,1),(13,1),(281,1),(159403,1)]=true := by decide +kernel

private theorem prime_153 : Nat.Prime 1164598319 := by
  apply certified_prime 1164598319 11 [(2,1),(13,1),(281,1),(159403,1)] ?_ cert_153
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_5
  · exact prime_42
  · exact prime_121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_154 : cert 1251321889 14 [(2,5),(3,1),(13034603,1)]=true := by decide +kernel

private theorem prime_154 : Nat.Prime 1251321889 := by
  apply certified_prime 1251321889 14 [(2,5),(3,1),(13034603,1)] ?_ cert_154
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_144

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_155 : cert 1363396283 2 [(2,1),(331,1),(2059511,1)]=true := by decide +kernel

private theorem prime_155 : Nat.Prime 1363396283 := by
  apply certified_prime 1363396283 2 [(2,1),(331,1),(2059511,1)] ?_ cert_155
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_45
  · exact prime_137

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_156 : cert 3715491089 3 [(2,4),(232218193,1)]=true := by decide +kernel

private theorem prime_156 : Nat.Prime 3715491089 := by
  apply certified_prime 3715491089 3 [(2,4),(232218193,1)] ?_ cert_156
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact prime_0
  · exact prime_149

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_157 : cert 6929826139 10 [(2,1),(3,2),(29,1),(863,1),(15383,1)]=true := by decide +kernel

private theorem prime_157 : Nat.Prime 6929826139 := by
  apply certified_prime 6929826139 10 [(2,1),(3,2),(29,1),(863,1),(15383,1)] ?_ cert_157
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_9
  · exact prime_61
  · exact prime_103

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_158 : cert 11389322981 2 [(2,2),(5,1),(7,1),(37,1),(151,1),(14561,1)]=true := by decide +kernel

private theorem prime_158 : Nat.Prime 11389322981 := by
  apply certified_prime 11389322981 2 [(2,2),(5,1),(7,1),(37,1),(151,1),(14561,1)] ?_ cert_158
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_29
  · exact prime_99

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_159 : cert 12745935523 3 [(2,1),(3,3),(29,1),(2129,1),(3823,1)]=true := by decide +kernel

private theorem prime_159 : Nat.Prime 12745935523 := by
  apply certified_prime 12745935523 3 [(2,1),(3,3),(29,1),(2129,1),(3823,1)] ?_ cert_159
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_9
  · exact prime_72
  · exact prime_85

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_160 : cert 13455809771 6 [(2,1),(5,1),(13,1),(83,1),(1247063,1)]=true := by decide +kernel

private theorem prime_160 : Nat.Prime 13455809771 := by
  apply certified_prime 13455809771 6 [(2,1),(5,1),(13,1),(83,1),(1247063,1)] ?_ cert_160
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_5
  · exact prime_20
  · exact prime_134

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_161 : cert 586709129399 7 [(2,1),(7,2),(2767,1),(2163653,1)]=true := by decide +kernel

private theorem prime_161 : Nat.Prime 586709129399 := by
  apply certified_prime 586709129399 7 [(2,1),(7,2),(2767,1),(2163653,1)] ?_ cert_161
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_3
  · exact prime_80
  · exact prime_138

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_162 : cert 1074456464321 13 [(2,6),(5,1),(179,1),(389,1),(48221,1)]=true := by decide +kernel

private theorem prime_162 : Nat.Prime 1074456464321 := by
  apply certified_prime 1074456464321 13 [(2,6),(5,1),(179,1),(389,1),(48221,1)] ?_ cert_162
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_33
  · exact prime_48
  · exact prime_107

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_163 : cert 1174847646803 2 [(2,1),(17,1),(109,1),(317012317,1)]=true := by decide +kernel

private theorem prime_163 : Nat.Prime 1174847646803 := by
  apply certified_prime 1174847646803 2 [(2,1),(17,1),(109,1),(317012317,1)] ?_ cert_163
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_6
  · exact prime_24
  · exact prime_150

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_164 : cert 1396623274121 3 [(2,3),(5,1),(241,1),(144877933,1)]=true := by decide +kernel

private theorem prime_164 : Nat.Prime 1396623274121 := by
  apply certified_prime 1396623274121 3 [(2,3),(5,1),(241,1),(144877933,1)] ?_ cert_164
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_38
  · exact prime_148

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_165 : cert 2873676471761 3 [(2,4),(5,1),(73,1),(307,1),(1602827,1)]=true := by decide +kernel

private theorem prime_165 : Nat.Prime 2873676471761 := by
  apply certified_prime 2873676471761 3 [(2,4),(5,1),(73,1),(307,1),(1602827,1)] ?_ cert_165
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_18
  · exact prime_44
  · exact prime_135

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_166 : cert 4196523667099 2 [(2,1),(3,1),(7,1),(11621,1),(8597989,1)]=true := by decide +kernel

private theorem prime_166 : Nat.Prime 4196523667099 := by
  apply certified_prime 4196523667099 2 [(2,1),(3,1),(7,1),(11621,1),(8597989,1)] ?_ cert_166
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_3
  · exact prime_95
  · exact prime_143

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_167 : cert 31716048505721 3 [(2,3),(5,1),(271,1),(14669,1),(199457,1)]=true := by decide +kernel

private theorem prime_167 : Nat.Prime 31716048505721 := by
  apply certified_prime 31716048505721 3 [(2,3),(5,1),(271,1),(14669,1),(199457,1)] ?_ cert_167
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_40
  · exact prime_100
  · exact prime_123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_168 : cert 123212705920819 2 [(2,1),(3,1),(54217,1),(378764059,1)]=true := by decide +kernel

private theorem prime_168 : Nat.Prime 123212705920819 := by
  apply certified_prime 123212705920819 2 [(2,1),(3,1),(54217,1),(378764059,1)] ?_ cert_168
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_110
  · exact prime_151

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_169 : cert 1369379108017267 22 [(2,1),(3,1),(389,1),(586709129399,1)]=true := by decide +kernel

private theorem prime_169 : Nat.Prime 1369379108017267 := by
  apply certified_prime 1369379108017267 22 [(2,1),(3,1),(389,1),(586709129399,1)] ?_ cert_169
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_48
  · exact prime_161

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_170 : cert 2217828706574743 6 [(2,1),(3,2),(123212705920819,1)]=true := by decide +kernel

private theorem prime_170 : Nat.Prime 2217828706574743 := by
  apply certified_prime 2217828706574743 6 [(2,1),(3,2),(123212705920819,1)] ?_ cert_170
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_168

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_171 : cert 2742094407638203 3 [(2,1),(3,1),(389,1),(1174847646803,1)]=true := by decide +kernel

private theorem prime_171 : Nat.Prime 2742094407638203 := by
  apply certified_prime 2742094407638203 3 [(2,1),(3,1),(389,1),(1174847646803,1)] ?_ cert_171
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_48
  · exact prime_163

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_172 : cert 96076791871613611 13 [(2,1),(3,1),(5,1),(29,1),(43,1),(59,1),(113,1),(127,1),(3033169,1)]=true := by decide +kernel

private theorem prime_172 : Nat.Prime 96076791871613611 := by
  apply certified_prime 96076791871613611 13 [(2,1),(3,1),(5,1),(29,1),(43,1),(59,1),(113,1),(127,1),(3033169,1)] ?_ cert_172
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_9
  · exact prime_13
  · exact prime_16
  · exact prime_25
  · exact prime_26
  · exact prime_140

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_173 : cert 2394738056271424697 3 [(2,3),(7,1),(23,1),(647,1),(2873676471761,1)]=true := by decide +kernel

private theorem prime_173 : Nat.Prime 2394738056271424697 := by
  apply certified_prime 2394738056271424697 3 [(2,3),(7,1),(23,1),(647,1),(2873676471761,1)] ?_ cert_173
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_3
  · exact prime_8
  · exact prime_57
  · exact prime_165

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_174 : cert 3453412901832690553 10 [(2,3),(3,2),(7,1),(29,1),(103,1),(52733,1),(43501103,1)]=true := by decide +kernel

private theorem prime_174 : Nat.Prime 3453412901832690553 := by
  apply certified_prime 3453412901832690553 10 [(2,3),(3,2),(7,1),(29,1),(103,1),(52733,1),(43501103,1)] ?_ cert_174
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_3
  · exact prime_9
  · exact prime_23
  · exact prime_109
  · exact prime_147

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_175 : cert 3454631579714210387 5 [(2,1),(227,1),(457,1),(2393,1),(77141,1),(90199,1)]=true := by decide +kernel

private theorem prime_175 : Nat.Prime 3454631579714210387 := by
  apply certified_prime 3454631579714210387 5 [(2,1),(227,1),(457,1),(2393,1),(77141,1),(90199,1)] ?_ cert_175
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_37
  · exact prime_51
  · exact prime_75
  · exact prime_113
  · exact prime_115

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_176 : cert 9298550656100294243 2 [(2,1),(1251321889,1),(3715491089,1)]=true := by decide +kernel

private theorem prime_176 : Nat.Prime 9298550656100294243 := by
  apply certified_prime 9298550656100294243 2 [(2,1),(1251321889,1),(3715491089,1)] ?_ cert_176
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact prime_0
  · exact prime_154
  · exact prime_156

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_177 : cert 19630869465715458191 13 [(2,1),(5,1),(47,1),(2707,1),(11317,1),(1363396283,1)]=true := by decide +kernel

private theorem prime_177 : Nat.Prime 19630869465715458191 := by
  apply certified_prime 19630869465715458191 13 [(2,1),(5,1),(47,1),(2707,1),(11317,1),(1363396283,1)] ?_ cert_177
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_14
  · exact prime_78
  · exact prime_94
  · exact prime_155

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_178 : cert 33563856450515702761 11 [(2,3),(3,2),(5,1),(19,1),(29,1),(281,1),(673,1),(894739007,1)]=true := by decide +kernel

private theorem prime_178 : Nat.Prime 33563856450515702761 := by
  apply certified_prime 33563856450515702761 11 [(2,3),(3,2),(5,1),(19,1),(29,1),(281,1),(673,1),(894739007,1)] ?_ cert_178
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_7
  · exact prime_9
  · exact prime_42
  · exact prime_58
  · exact prime_152

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_179 : cert 85993956971263322921 3 [(2,3),(5,1),(1109,1),(1664563,1),(1164598319,1)]=true := by decide +kernel

private theorem prime_179 : Nat.Prime 85993956971263322921 := by
  apply certified_prime 85993956971263322921 3 [(2,3),(5,1),(1109,1),(1664563,1),(1164598319,1)] ?_ cert_179
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_64
  · exact prime_136
  · exact prime_153

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_180 : cert 19342813113834066795298819 2 [(2,1),(3,1),(499,1),(1163,1),(2657,1),(155377,1),(13455809771,1)]=true := by decide +kernel

private theorem prime_180 : Nat.Prime 19342813113834066795298819 := by
  apply certified_prime 19342813113834066795298819 2 [(2,1),(3,1),(499,1),(1163,1),(2657,1),(155377,1),(13455809771,1)] ?_ cert_180
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_53
  · exact prime_65
  · exact prime_77
  · exact prime_120
  · exact prime_160

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_181 : cert 38334890459707300578029411 2 [(2,1),(5,1),(241,1),(11389322981,1),(1396623274121,1)]=true := by decide +kernel

private theorem prime_181 : Nat.Prime 38334890459707300578029411 := by
  apply certified_prime 38334890459707300578029411 2 [(2,1),(5,1),(241,1),(11389322981,1),(1396623274121,1)] ?_ cert_181
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_2
  · exact prime_38
  · exact prime_158
  · exact prime_164

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_182 : cert 36731771956182287320471535173 2 [(2,2),(3,1),(23,1),(14149,1),(115079,1),(380629,1),(441569,1),(486307,1)]=true := by decide +kernel

private theorem prime_182 : Nat.Prime 36731771956182287320471535173 := by
  apply certified_prime 36731771956182287320471535173 2 [(2,2),(3,1),(23,1),(14149,1),(115079,1),(380629,1),(441569,1),(486307,1)] ?_ cert_182
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_8
  · exact prime_98
  · exact prime_117
  · exact prime_128
  · exact prime_129
  · exact prime_130

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_183 : cert 1887648956206005770950101697123 2 [(2,1),(3,1),(2053,1),(3221,1),(19867,1),(2394738056271424697,1)]=true := by decide +kernel

private theorem prime_183 : Nat.Prime 1887648956206005770950101697123 := by
  apply certified_prime 1887648956206005770950101697123 2 [(2,1),(3,1),(2053,1),(3221,1),(19867,1),(2394738056271424697,1)] ?_ cert_183
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_71
  · exact prime_83
  · exact prime_104
  · exact prime_173

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_184 : cert 4765574867890684735636926678881432124028499 2 [(2,1),(52147,1),(90359,1),(13191383,1),(38334890459707300578029411,1)]=true := by decide +kernel

private theorem prime_184 : Nat.Prime 4765574867890684735636926678881432124028499 := by
  apply certified_prime 4765574867890684735636926678881432124028499 2 [(2,1),(52147,1),(90359,1),(13191383,1),(38334890459707300578029411,1)] ?_ cert_184
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_108
  · exact prime_116
  · exact prime_145
  · exact prime_181

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_185 : cert 69982170658265444713117545258712031103399659 6 [(2,1),(227,1),(4196523667099,1),(36731771956182287320471535173,1)]=true := by decide +kernel

private theorem prime_185 : Nat.Prime 69982170658265444713117545258712031103399659 := by
  apply certified_prime 69982170658265444713117545258712031103399659 6 [(2,1),(227,1),(4196523667099,1),(36731771956182287320471535173,1)] ?_ cert_185
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_37
  · exact prime_166
  · exact prime_182

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_186 : cert 194614606364733053559750134140563751878025070579 6 [(2,1),(7,1),(11,1),(6923089,1),(9298550656100294243,1),(19630869465715458191,1)]=true := by decide +kernel

private theorem prime_186 : Nat.Prime 194614606364733053559750134140563751878025070579 := by
  apply certified_prime 194614606364733053559750134140563751878025070579 6 [(2,1),(7,1),(11,1),(6923089,1),(9298550656100294243,1),(19630869465715458191,1)] ?_ cert_186
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_3
  · exact prime_4
  · exact prime_142
  · exact prime_176
  · exact prime_177

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_187 : cert 44367700674110561467213850972770293767462491307345678065875601 22 [(2,4),(3,3),(5,2),(29,1),(293,1),(2484289,1),(194614606364733053559750134140563751878025070579,1)]=true := by decide +kernel

private theorem prime_187 : Nat.Prime 44367700674110561467213850972770293767462491307345678065875601 := by
  apply certified_prime 44367700674110561467213850972770293767462491307345678065875601 22 [(2,4),(3,3),(5,2),(29,1),(293,1),(2484289,1),(194614606364733053559750134140563751878025070579,1)] ?_ cert_187
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_9
  · exact prime_43
  · exact prime_139
  · exact prime_186

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_188 : cert 431359146674410236714672241392314090778194310760649159697657763987459 2 [(2,1),(3,1),(297371,1),(3454631579714210387,1),(69982170658265444713117545258712031103399659,1)]=true := by decide +kernel

private theorem prime_188 : Nat.Prime 431359146674410236714672241392314090778194310760649159697657763987459 := by
  apply certified_prime 431359146674410236714672241392314090778194310760649159697657763987459 2 [(2,1),(3,1),(297371,1),(3454631579714210387,1),(69982170658265444713117545258712031103399659,1)] ?_ cert_188
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_127
  · exact prime_175
  · exact prime_185

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_189 : cert 2522512421313900716825536885489682816398657256409435781861122280937381761 19 [(2,7),(3,2),(5,1),(2039,1),(2143,1),(663097,1),(31716048505721,1),(4765574867890684735636926678881432124028499,1)]=true := by decide +kernel

private theorem prime_189 : Nat.Prime 2522512421313900716825536885489682816398657256409435781861122280937381761 := by
  apply certified_prime 2522512421313900716825536885489682816398657256409435781861122280937381761 19 [(2,7),(3,2),(5,1),(2039,1),(2143,1),(663097,1),(31716048505721,1),(4765574867890684735636926678881432124028499,1)] ?_ cert_189
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_70
  · exact prime_73
  · exact prime_132
  · exact prime_167
  · exact prime_184

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_190 : cert 104172271624747746548384503060864377451510556358244794631358260793846207851 3 [(2,1),(3,3),(5,2),(19,1),(29,1),(389,1),(2217828706574743,1),(85993956971263322921,1),(1887648956206005770950101697123,1)]=true := by decide +kernel

private theorem prime_190 : Nat.Prime 104172271624747746548384503060864377451510556358244794631358260793846207851 := by
  apply certified_prime 104172271624747746548384503060864377451510556358244794631358260793846207851 3 [(2,1),(3,3),(5,2),(19,1),(29,1),(389,1),(2217828706574743,1),(85993956971263322921,1),(1887648956206005770950101697123,1)] ?_ cert_190
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_2
  · exact prime_7
  · exact prime_9
  · exact prime_48
  · exact prime_170
  · exact prime_179
  · exact prime_183

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_191 : cert 92795427326706862163193643806041725736672663017751811620361610403349054728021467 5 [(2,1),(3,3),(13,2),(29,1),(139,1),(2522512421313900716825536885489682816398657256409435781861122280937381761,1)]=true := by decide +kernel

private theorem prime_191 : Nat.Prime 92795427326706862163193643806041725736672663017751811620361610403349054728021467 := by
  apply certified_prime 92795427326706862163193643806041725736672663017751811620361610403349054728021467 5 [(2,1),(3,3),(13,2),(29,1),(139,1),(2522512421313900716825536885489682816398657256409435781861122280937381761,1)] ?_ cert_191
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_5
  · exact prime_9
  · exact prime_28
  · exact prime_189

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_192 : cert 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636227 2 [(2,1),(3,1),(1074456464321,1),(1369379108017267,1),(2742094407638203,1),(104172271624747746548384503060864377451510556358244794631358260793846207851,1)]=true := by decide +kernel

private theorem prime_192 : Nat.Prime 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636227 := by
  apply certified_prime 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636227 2 [(2,1),(3,1),(1074456464321,1),(1369379108017267,1),(2742094407638203,1),(104172271624747746548384503060864377451510556358244794631358260793846207851,1)] ?_ cert_192
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_162
  · exact prime_169
  · exact prime_171
  · exact prime_190

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert_193 : cert 101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819 2 [(2,1),(3,4),(19,1),(59,1),(523,1),(87211,1),(3033169,1),(6929826139,1),(12745935523,1),(96076791871613611,1),(3453412901832690553,1),(33563856450515702761,1),(44367700674110561467213850972770293767462491307345678065875601,1),(92795427326706862163193643806041725736672663017751811620361610403349054728021467,1)]=true := by decide +kernel

private theorem prime_193 : Nat.Prime 101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819 := by
  apply certified_prime 101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819 2 [(2,1),(3,4),(19,1),(59,1),(523,1),(87211,1),(3033169,1),(6929826139,1),(12745935523,1),(96076791871613611,1),(3453412901832690553,1),(33563856450515702761,1),(44367700674110561467213850972770293767462491307345678065875601,1),(92795427326706862163193643806041725736672663017751811620361610403349054728021467,1)] ?_ cert_193
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_0
  · exact prime_1
  · exact prime_7
  · exact prime_16
  · exact prime_55
  · exact prime_114
  · exact prime_140
  · exact prime_157
  · exact prime_159
  · exact prime_172
  · exact prime_174
  · exact prime_178
  · exact prime_187
  · exact prime_191

def exponents : List ℕ := [84,228,390,784]

set_option maxRecDepth 100000 in
private theorem prime_exponent (e : ℕ) (h : e ∈ exponents) : (2^e+3).Prime := by
  simp only [exponents,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact prime_180
  · exact prime_188
  · exact prime_192
  · exact prime_193

def fastPhi (n : ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p-1)

theorem fastPhi_eq (n : ℕ) : fastPhi n = Nat.totient n :=
  (Nat.totient_eq_div_primeFactors_mul n).symm


def table : ℕ := 44716768414495282852509047964577384294543892071353486308371728105474585842581900447536798298272864774096911837825725595947567337134949826059607803736420242384720595437008266802743103856393532267548297868030757077019479210760021012446036470588236534002663300310893264813812248992158858963922456584399811011788983811590222895124252271237594402080634717295249353668162652866554708128713396955133704705509023253709228103854655899122334709007159490575801881348114470899705470378896804548304546913863929161369499208906643614094116144463293191877684670819026555777591715291995955241319489594910179534394565663959813221560743641074003686043802836304173310691447287207757641293806506982290773831538356634727081583337521221057368562517672558763467140596058901610879915178101073102030183517169322803064804636619140085067324565701175298689955436458685420817393067322264118499744430213108000653916099143595126684294621452875103677561946765668835163566840351638754793226299040395172218858913321056119211994808478080198128452645158742333875478547281376595388611085718111286055310429723113901294808291421382858948474955252905899680325329233924911627915689343805367016842930070965120799588836254783938139023268686870194572865725086588629283048841372400878608449338137303283930056601469810503154077937049995437476414881083016777768194747423213192149139281299892196268949553220443782451782684954373687761109912919839028659046201641565448757747802597973065856028155593774757962116295548070560438232467578438937435540790974251007537830875993426427307091818760702566308597537908066470930800984385537233118453154866488018464304515346783823932767948985794209892834782014401974383950452144052598586541782750017551853498775196485612921548961889719851007664025681356272893986077412309065227773899453473686654053121834816643962443129679468760486110169310227710330303515374099519237734737871571309345207485987044715511078921622222643814605802298836363143981303248300589218754515437284292330513706280395176050686734618270303128744362739924830138620246775089753699215403575913754269011251940535477440105124120731588566195698554917224995735961102976132072720509394975849105488266504154032438234436509315668210956847555439103512745158731936010406605210237800677105857596295660571157322294861572402628373884632008759713016729481748489142762469069883608948769935382604538703698133609283208595698529393935084637194736707344622640474800248312479376305721867741894050006017192398095203860924976247474577091538862665184541855835621775636048760975092641634291326837639139681403563780909089345428361994198213358837321165648649197557123872641011278367346373244948945284514018740911880420428966034132746399598863217268353694564981105007236850558000164220980757315667795225291717201040857939697922556582272836179596395681086344639537021051755554498546108156132606538574619501363285063459582437653984414059501236795823629377605939690463966493916392560931135398285237642138848707080278937694422400633912706466520937724003758605265450570126318342541365339246407957925870224658237421710983864742956239017413624454836894009211068579730448370642762750237856750304279944027460930091801516157962138918472270615274478562018793968278390785295801070867798153426353432171491427998868701772330826961035366956734950279997701771014070875691080642616063667987419954189349375338518443724350356349230165432429113743061250374604423612006796450879268998376234291348230880285273668342058763072990183631096546695528870620375107600523954861264964838229848327613943412192699485895141814917576897678375342992487129318621171829792633407682463591466150237054390223223459272509197052897261264044998209184859349039088770801351349857366100133626074911871291499281791555810238769485520939902316707792300800340454706871249494377094445844104193132246792852061036797726834054994543878057755399942423744580358281168259421061370761143402769171870775464020610471771359387606100659787580644170602865339719458970981922050571901322838819041723412173494226198545363325520672043815552411178545984152809790730753051633500072021771288608486618824546444981423767248474395363977008696163564803598523802242105392194759716867959449211063090411141586961922679620021217635574819521760638218606268677186085362244940771209108205673544216389462806515753164767544535436457560119980841644777386236618946280630341444410442368346749573963997421453094507021327042662913852182257744049575009823894571072129042100908478437865201787686438115919637813083951042093541654971124693641218900347764798391617432445157291328682054996975826687727757703750750598303516451788506495947239055474892670270464245762295435595069480680727799325547649153742090984814512387814229342806185178728209709659363440494892231755580579451590338975461990971181224561760573431698249843509815806605446991552643334759391005432401834450156639802428337815158864841381609694883821831392272470869808344597771642546642373254373366180798262193492365115156119553649558411784864662062206248652827822677864441110117725155660304112612121915326748954583758479932461920154253259109175192649818739897329374349879864503656421753403826546456254358151428270578781168746408892003283408006413497585484497280778905867862545452324243031888326594593564780609812790540569981793334710275830666523165493807586921510676386976128411608648147502607039330977427764079825836320808094022204882860707105397160395182819595380271145310431921043391658355256152845745337403731643142635635334947411777240519807935530279115683093256602061708251743719866037923044722891388492282588588764366130430284333947953657131676638568641998621421514356572533200003041798574362506748697767012997675711694595694024705500022277525072058132530072184762092979111007503436836200900490994584163527346832652299660327948146044357653378890050818299369420760628617422681652008950713713255383309009545385119270995488915836711323732974779462797452130121389089410266986465466934173645447301795843695579142963672601679293890280028970937631106121365114406401164288413870141567765066600218142325881265329432931964600130205457956907196682770950529794449966628339091472514816393374071343386288115082099333422527265447483827229743592114843335110999535284854172600905439868044337614670559397123092420284322986041458034203474780256231764544258119399834291707684379519858371352571573451629749244000373977108527501107286396598014129696339127775375065144099366425527750859164790604238429899506543991290630294708692709273325515919840444081830345475826831253536459383346857303662241139220890051400624683099787584852095490171176527494281567340227194339358414300424461315991188795113460356027955632820442662500990875068460913373893847364057866918674499175124761833445442378825737626326674726330906098103414956691418093758061310425571208148346425727597002549978461003589635216398202920469251539576898957323873246917069826980149603597934227367384320908287771834162967278006168142714000464376644456911693086854321348443327187922168330703152874449128453916966980585294564063770478803221278242817653059114798659772727559296421766598965797602045795136835579025961389742296118233739199650269156816900644187883569720911230537059566560285490106017431842821707060935468440045760149830303978789633935777631114648882513630131213291411482134568404057530569388277705528625412580462431852234599034621946106056071883756758505249947250177216493013732338961708317795825572214275287204317348642792330202266175933515692094704973460201198084300923808414621848426571178647019023419664853858229518697856787941056264578115377662751805705338488174012242832256244457281316655403745620687410887659890494046962441806931007597599973500678048631706055692776377964658305880782581557509026470730007741622892092231441196348990385808362180344856213448073910726365348513219489532346849902443596099015583134467645143372478069610585397780604969908686994573291961360362890739604198298077320661302203680476113892072165175701581566001781273460433217449444276478353406186528810953703983763874179598768885484008622230254579938548844151946846308030431483851656175822191305015774210232851626614995706997775863887441068775836604621788110337200146689981987608083522502776968216104323522053469149544154354102286246579168336426911100270773345009989068396256836025736045442064521989609801787385881770206056060770059297880639189950063979255508649026259456841308112226588011780678201706334373467067561035572428631656550495341279363469104579019469812621991615801549421046450048806437535888082635349457694418109898220335681146969655591920070417088611404860794095595519571069255720451997376635853670311402462327657154474551258078551073022989086816882611052151737873699402051564066819108344328337355227776134610016189112235039835828264162073487468650469131781661593673627193494736651390174965487864162968914766413357751163380958190356558243528152126025987976803675423285989078811972329407921501515938675159676826623231776121097253944694642623259155353134062102819971687761450585083658997586788000327280292982723866126451366202550688728474921162799695508776535315504385179808951294369481430002715835928784634427754879639877451135582850737075563938574490691048294869026507848789093413647761500689309742926549000389012852884557711659751762605373790699380070147040537055778068244130005527633975889698960121280504057741011408201211429468160364572012642924648724368419496903127998431944736760894915792218035473982978772163185923104522123929700877653629581510942398623452174166201156195235514019716030661519358504026276415892607507792859647260838813091800835939307231724038111277767010673704197399018023535518024981335953983169295122885455153885746389408287006554133446845964890258350745924394305546390819571282771606011149520643632931414021611808402561194268728243077528006904527294350899241848398912065912646854211811044534096942001168578872006077552583226677123271625802164317729735651705781756797464901168134746942282423538417180105032184560025130513701685892471119322054829594118136870244895707784715010074017984252862729600101285263988950105294042664210780289252407728345208205419302338364275448662641462144456585933499820692968561149567947877574778105148080109884785526934935289985769385414132363457681325849304080767137042931734542050378617149423951333612279222222068846324850672543841739892447872333638962888660784879911273754750385166055392798948363695256551074922739228046217922705219809731149842878570284022188115961398830675518210340373897014097490597853122869791157453385255656101763443499245626842012478266932618988123160393198196748659801625802797139527002262642876413389933095505710512598526607400298694152563450544365387820215438089241059166425927633327717902086434317158291747717950802365093829902514118808510512013762223430558333330376604775209396835361234199624396390622920698208998230168548022012887118614229970331840453915064033540676690019865498216395543055316078073916077682748135458582039798390851865344011793371028492981251303602244901125585832700163592279331584114702313160540038365880645869540980630926887154089626764366336672635817737970108783983629680125272799689548648909884680732711941272895788855620085300335485772953519045135565125614294582401748190349860068373116151276390621822481869434347827611286932129028023097460426128668877244299976253695124811154581427335344801123317519159452017996382507329614290689715060186915296265539429060869340895882894576217689040361711585783778594758061715513921024216307355663661878535766511415720488815617295191431582120664461842952733682239614107633803961365036124507972568286569583543689192193924231803371954725866126964125105538332645558731184060799786578890349260576190375019166857754785909083529394630303413290699325886722899651831295113752586155665383672068932953316738395043575760292809235695100997148796370825964850765922157819666178012687615722889727279787657995382181008604807089695560069893373043291255164503704617253870653561591775988378192595971762972639149837229327629886248335651703764256023683809763243578069876643791956927678342029274749232509743234371392600764955664447703492650160228554741523289195717279117220020417541740925051728387188764303436023611996606503370343552000854913174289296935276705947906082472847391444286642712528027622052194825577345530287889638976879057138531142064098079175886800849888822563511536223797685449937494156134235828991026883672651257099947818833198708776593235161128478273650223226333536206050178623733792952183119534369351603489421205844911544295667528804572584657925801829317293664067097464527149071780581215483302302125133480765059883248835607225062167087711908465945222040904801188386928939888807573918127703462639196242512013741146754670065573898468722251274373201760580430415318875439127485592923912489279356700965271884698603972292347678588646547421538747419678952214574816069220096667441871392076248343114195580923292736565706483545629222860146255129611274059616178364872856061995225952303189077369542666849271504811426319061474327054851122095970049984835813210485576054758169239963836446583454094626296490561798452828508380383841420950956912207239139912519219896271213543487621521397107539230052343364557165921385869851212488905302789212852869785883360122364245484562611100248889208853461522988515956029195105231735961387830757865947006947752793466528821555023500423459254022492019424356448855208560264230797272591596400502620309853195733167537976716093016221878565185855101347338956740385479750677697245045661180948175512418769170119094217388444452795176330815137373943987322994523809901169228798495680585909393793828964367361188342258042220396040470817693944267547829641689834466494114733034480116007867743958549338191127621272562075291420539286927335589060105959603319531280127299458866492691827345427120498024957408184946945190949607120876637409811505799478601811904040933208304257078080581151805051882951395933463852742410393752613783923893904760887300225741477606309851128128113994335304695472855597482403626846211280016241047313170796662855659584235837523300243048182181947405129635086822793743227631938086735121660623081862256775235759623422251061272962342001816195628021382379301794213236194805354587624989129374421244976557474000213593940944091889242089051300816673041283895260476978790080633199254792587317252791916542350537378925712509511176873849950190065463621251795254163972887939185498497332396619760955961896867182848384058535531978788134231498868615082863454185491339182655979378386750078554747874565708260058174744568122813415713458769307998457940576917765640441267340747806603276215319643576345883589941779275752168669205021712304604310845114884454986172961462153764551605470811273736520763567035443138494728848772148642333560355865714081360380214981215579635183330066375378604548356097366439823851359269382775017475449552485764448848017500979758393810838387689354473351511706464453651334980281184438007468238262700913393632042368764002570282661135798113959190171925768259617320956803816540140361561492925028725922054016935372421942546808335630751722000574318490320138651613550584918261785164516824099292450329130174267551639823841109880455548140075848006050130879626816216153239328097690316758668074365086252051068426478852605389093224368216356567443428986759710257141145923211098036479880348321041306696909079756234666445436195206852181156948068724154289128663167322447587692591366605064380076199575306594851160979243080750678100240841848686525920513646816677180056975763045730276898273493882768830322113000314715756681000240513130696930660844725389996801871128805447871278572901310695516401108128344667070718566630970776038991579895121679704354948945316126228077378510537274724294948623570686399778597873392288600177444168773731612451588751266361470001607427493773446145913992962821992852511657824953340323799587213535300544552867572321471304871795038841146002161636716531562426339557221151390883548018116409542978476688904770342587068129579755003672594588547518323534932271095122096148437489407776467223577534059481189207762378758880767544693840559332394766866684445909724521874154424245081651802894756652470734044438805424957404063802120358004008937621095903763437605474059002828543521279451315953909771674324099110410507949586504154100213850389126476095649336509725954384326029357002298030459629283225558103115581887536653406671898200772798466169837732848583127094515143154598974970619038587592815548838153642163469759816057286769403391727592864071227619665114891334638638604928519640651682205175560250553469405484594903824131545264120592904785650034986069939333701825521034684944254539487398370279543518297291977607111317425986770856495743008975852176324081094942946924277063157665934863478711340679338350878391879359763758881317541575191968792622520152440835430753992821260290767815314262730873954012028441564199582150149366116680150080538943979843617050923130125695108562022593902526581407504783740199127621047509292282822052780518433327261920263345029623708621688487908233954237958851804961850100134275168020081176801046731229337795061629267042715765337603796401569304037430489265483851917810683793253647687152740904506545682270418952844565418924414119081967184480117763472559888964521960613296329267280182993646383434598487234451255339632370540425111008458155751309940333873125585701043758228539639487264433175659583914205992872510608191814524710802060087325210308962946768805179241823055955643706626679314255067839356493688453222867551516000211094400928550070580868430560279500801954512815437406160717629988690562380459278655911715014068681574714791359972892736180599016717081427019253016058172360823145305568143648943192525302091233956553700140564666470689438043178829492039613012920782541383806544270694136742471786459164801156645004737375113950071999367342107928030695414754885359388161511916500659611272282723521406331369983560008913082586135503143422117492474361382806397973305215221661039853717136379733512133484978669892891357538050660096724706244334670911284796806072826142678459360905020398385523070091639020143893412163121481023656710006010522610521577130608429015539837952456433211317659813775659647803653506304955840207595000555673967715087106830056618653630688183402236407113790089753521734600934026689529180274811067201338930931610030956984008088538459999649503111939668193166133992172071823695135283938844495766719518327078343007483319739512240843588381179708262564465137010754958281426062724083099968072941045940305162196180329795549196367563914136558921764523317430302830066970359729245900622930272883069919746699148236777314304361148111240667382118066951143142592725434384974862624275096550161009668509422105510259400478748122095774816781824438293241000126272703993400545571284639961015057956156135277305368834267156388145331167280384620125450650823729832369623345484664100423496075397350559236439651599928686833934577920308793699924372328427193211960917586205627006770461135667929485683610386062417511715268077297301208601915532839686105789084524011216055154934959890483130392203903726000695593107368592304564288027367940870959455178816644045921858864558528617951888662382526028772089280350768391996016825983711674015880215655846145019105717881816608773197113769231025334739018061117912154706272581848211006729358200985535773982073556274092486082981580573368332092617263881654740860219557020804765896844989718247109563219494619405121672649789875034325033662285240801083610617089786529693527424794054002391559525344521492839072981853778327090742861895293255874694074743818687379969666663891213788708338226788896573933085065316228602517040037597162694985907087166907157785373634365375124330203014611819491496771185038971054592504116848056541328146939263552566847119742185526427193513484791464466917672796262567419540017895324906972654231981702241878342164462393602556253141589340991245045266114384550472660918630885243447688299232225108991654943022491582177876528714320318959410150932219464124268917880036355172561416582576393228755260387237834382360498878071713096589123311033159401388905546065584202454381105626379299542517311351096581188034873307541830023397312002988474345076931897732514944823297842807182843924423906927928038148157767014437976626652819444808235507354734511512103194353383196525121809641239443732887171128136950263631824350013576692097627771752275391147017689416513677637549530520472248256162302489026392530161763219570476486556309544295274506033394806880588071028242004514226322194882875719955544724565291562247434914767541247321673608480552265588627977904364315980326920646990609386299080181347783853092512952368328528114643889604771345855952209564553405596317814020757159750206133194916354646318812484361768063946122368150232232887146820257481749403428836815316830525231141475860126853392185957518705198660871311053800017435094985816580876369761877378093903125851589284145249987267760900477836863657428685881230254177920216856434635324207693932

def wk (n : ℕ) : ℕ := (table >>> (23*(n-2001))) &&& 8191
def we (n : ℕ) : ℕ := (table >>> (23*(n-2001)+13)) &&& 1023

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
private def block_2001 : block 2001 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_2101 : block 2101 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_2201 : block 2201 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_2301 : block 2301 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_2401 : block 2401 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_2501 : block 2501 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_2601 : block 2601 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_2701 : block 2701 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_2801 : block 2801 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_2901 : block 2901 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_3001 : block 3001 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_3101 : block 3101 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_3201 : block 3201 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_3301 : block 3301 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_3401 : block 3401 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_3501 : block 3501 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_3601 : block 3601 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_3701 : block 3701 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_3801 : block 3801 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_3901 : block 3901 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_4001 : block 4001 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_4101 : block 4101 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_4201 : block 4201 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_4301 : block 4301 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_4401 : block 4401 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_4501 : block 4501 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_4601 : block 4601 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_4701 : block 4701 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_4801 : block 4801 100=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def block_4901 : block 4901 100=true := by decide +kernel

private theorem valid_all (n : ℕ) (hl : 2001 ≤ n) (hu : n ≤ 5000) : valid n=true := by
  by_cases h2001 : n < 2101
  · exact block_sound 2001 100 n block_2001 (by omega) h2001
  by_cases h2101 : n < 2201
  · exact block_sound 2101 100 n block_2101 (by omega) h2101
  by_cases h2201 : n < 2301
  · exact block_sound 2201 100 n block_2201 (by omega) h2201
  by_cases h2301 : n < 2401
  · exact block_sound 2301 100 n block_2301 (by omega) h2301
  by_cases h2401 : n < 2501
  · exact block_sound 2401 100 n block_2401 (by omega) h2401
  by_cases h2501 : n < 2601
  · exact block_sound 2501 100 n block_2501 (by omega) h2501
  by_cases h2601 : n < 2701
  · exact block_sound 2601 100 n block_2601 (by omega) h2601
  by_cases h2701 : n < 2801
  · exact block_sound 2701 100 n block_2701 (by omega) h2701
  by_cases h2801 : n < 2901
  · exact block_sound 2801 100 n block_2801 (by omega) h2801
  by_cases h2901 : n < 3001
  · exact block_sound 2901 100 n block_2901 (by omega) h2901
  by_cases h3001 : n < 3101
  · exact block_sound 3001 100 n block_3001 (by omega) h3001
  by_cases h3101 : n < 3201
  · exact block_sound 3101 100 n block_3101 (by omega) h3101
  by_cases h3201 : n < 3301
  · exact block_sound 3201 100 n block_3201 (by omega) h3201
  by_cases h3301 : n < 3401
  · exact block_sound 3301 100 n block_3301 (by omega) h3301
  by_cases h3401 : n < 3501
  · exact block_sound 3401 100 n block_3401 (by omega) h3401
  by_cases h3501 : n < 3601
  · exact block_sound 3501 100 n block_3501 (by omega) h3501
  by_cases h3601 : n < 3701
  · exact block_sound 3601 100 n block_3601 (by omega) h3601
  by_cases h3701 : n < 3801
  · exact block_sound 3701 100 n block_3701 (by omega) h3701
  by_cases h3801 : n < 3901
  · exact block_sound 3801 100 n block_3801 (by omega) h3801
  by_cases h3901 : n < 4001
  · exact block_sound 3901 100 n block_3901 (by omega) h3901
  by_cases h4001 : n < 4101
  · exact block_sound 4001 100 n block_4001 (by omega) h4001
  by_cases h4101 : n < 4201
  · exact block_sound 4101 100 n block_4101 (by omega) h4101
  by_cases h4201 : n < 4301
  · exact block_sound 4201 100 n block_4201 (by omega) h4201
  by_cases h4301 : n < 4401
  · exact block_sound 4301 100 n block_4301 (by omega) h4301
  by_cases h4401 : n < 4501
  · exact block_sound 4401 100 n block_4401 (by omega) h4401
  by_cases h4501 : n < 4601
  · exact block_sound 4501 100 n block_4501 (by omega) h4501
  by_cases h4601 : n < 4701
  · exact block_sound 4601 100 n block_4601 (by omega) h4601
  by_cases h4701 : n < 4801
  · exact block_sound 4701 100 n block_4701 (by omega) h4701
  by_cases h4801 : n < 4901
  · exact block_sound 4801 100 n block_4801 (by omega) h4801
  exact block_sound 4901 100 n block_4901 (by omega) (by omega)

end TotientPrimeBand

theorem OMA.solution : OMA.R_oeis_a234451_R1_H2_R1.H2 := by
  intro n hn hu
  exact TotientPrimeBand.valid_sound n (TotientPrimeBand.valid_all n (by omega) hu)
