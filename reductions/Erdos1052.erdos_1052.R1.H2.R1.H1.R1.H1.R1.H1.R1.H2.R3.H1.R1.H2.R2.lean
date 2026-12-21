import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1
import Mathlib
/-! Repeated-source forks exclude binary indices 277 and 281 when 3 is the sole
repeated odd prime. H1 is proved below as verified_exclusion. H2 is the remaining
uniform bound with both indices excluded. The surviving family 277^k is removed.
The factor table https://furano.uijin.com/math/pdf/20250718.pdf supplied candidates.
All Lucas certificates and source edges are independently verified here.
The modular-power helpers reproduce my accepted PR68107. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H2_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem hK3 (e : ℕ) : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) := fun c hc h =>
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem setup {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) ∧
    (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ n.factorization 3) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 3 ^ n.factorization 3 *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), p := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [← Nat.factorization_def n Nat.prime_two]
  exact ⟨hP, by simp, E⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma lucas_certificate {p a : ℕ} (factors : List (ℕ × ℕ))
    (hf : (factors.map (fun f => f.1 ^ f.2)).prod = p-1)
    (hprime : ∀ f ∈ factors, Nat.Prime f.1)
    (hfull : (a : ZMod p) ^ (p-1) = 1)
    (hpart : ∀ f ∈ factors, (a : ZMod p) ^ ((p-1)/f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) hfull
  intro q hq hqd
  rw [← hf] at hqd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
  obtain ⟨f,hf',rfl⟩ := List.mem_map.mp hx
  have heq := (Nat.prime_dvd_prime_iff_eq hq (hprime f hf')).mp (hq.dvd_of_dvd_pow hqx)
  rw [heq]
  exact hpart f hf'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem zmod_pow_foldl {m a : ℕ} : ∀ (bits : List Bool) (acc e : ℕ),
    (a : ZMod m) ^ e = (acc : ZMod m) →
    (a : ZMod m) ^ (bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) e) =
      ((bits.foldl (fun x b => if b then (x * x % m) * a % m else x * x % m) acc : ℕ) : ZMod m)
  | [], _, _, h => h
  | false :: bs, acc, e, h => by
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    refine zmod_pow_foldl bs (acc * acc % m) (2 * e) ?_
    rw [show 2 * e = e + e by omega, pow_add, h, ZMod.natCast_mod, Nat.cast_mul]
  | true :: bs, acc, e, h => by
    simp only [List.foldl_cons, ↓reduceIte]
    refine zmod_pow_foldl bs ((acc * acc % m) * a % m) (2 * e + 1) ?_
    rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := fun h' =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem zmod_pow_val_bits {p a e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 = r) :
    (a : ZMod p) ^ e = ((r : ℕ) : ZMod p) := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he, hr] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem zmod_pow_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 = 1) :
    (a : ZMod p) ^ e = 1 := by
  simpa using zmod_pow_val_bits (p := p) (a := a) (e := e) (r := 1) bits he hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem zmod_pow_ne_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 % p ≠ 1 % p) :
    (a : ZMod p) ^ e ≠ 1 := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he] at h
  rw [h]
  exact zmod_ne_one hr
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma prime_Q : Nat.Prime 25792643401363 := by
  apply lucas_certificate (a:=3) [(2,1), (3,2), (67,1), (277,1), (4703,1), (16417,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · change (3 : ZMod 25792643401363)^25792643401362=1
    exact zmod_pow_one_bits (p:=25792643401363) (a:=3) (e:=25792643401362)
      [true, false, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, false, false, true, false, true, false, true, true, false, false, true, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true, false] (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · change (3 : ZMod 25792643401363)^12896321700681≠1
      exact zmod_pow_ne_one_bits (p:=25792643401363) (a:=3) (e:=12896321700681)
        [true, false, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, false, false, true, false, true, false, true, true, false, false, true, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true] (by decide) (by decide)
    · change (3 : ZMod 25792643401363)^8597547800454≠1
      exact zmod_pow_ne_one_bits (p:=25792643401363) (a:=3) (e:=8597547800454)
        [true, true, true, true, true, false, true, false, false, false, true, true, true, false, false, false, true, false, true, true, true, false, false, true, false, false, false, false, true, false, true, false, true, true, true, true, false, false, false, false, true, true, false] (by decide) (by decide)
    · change (3 : ZMod 25792643401363)^384964826886≠1
      exact zmod_pow_ne_one_bits (p:=25792643401363) (a:=3) (e:=384964826886)
        [true, false, true, true, false, false, true, true, false, true, false, false, false, false, true, true, false, true, true, false, false, false, true, false, false, false, true, false, true, true, true, false, false, false, false, false, true, true, false] (by decide) (by decide)
    · change (3 : ZMod 25792643401363)^93114236106≠1
      exact zmod_pow_ne_one_bits (p:=25792643401363) (a:=3) (e:=93114236106)
        [true, false, true, false, true, true, false, true, false, true, true, true, false, false, false, false, false, true, false, true, false, false, true, true, true, true, true, false, false, true, true, false, false, true, false, true, false] (by decide) (by decide)
    · change (3 : ZMod 25792643401363)^5484295854≠1
      exact zmod_pow_ne_one_bits (p:=25792643401363) (a:=3) (e:=5484295854)
        [true, false, true, false, false, false, true, true, false, true, true, true, false, false, false, true, true, true, false, true, true, false, true, true, false, true, false, true, false, true, true, true, false] (by decide) (by decide)
    · change (3 : ZMod 25792643401363)^1571093586≠1
      exact zmod_pow_ne_one_bits (p:=25792643401363) (a:=3) (e:=1571093586)
        [true, false, true, true, true, false, true, true, false, true, false, false, true, false, false, true, true, true, true, true, true, false, false, false, true, false, true, false, false, true, false] (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma phase_277 {a : ℕ} (ha : a%2=1) (hd : 277∣a) : a%554=277 := by omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma mod4_one_odd {a : ℕ} (ha : a%4=1) : a%2=1 := by omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma shifted_phase {a c b : ℕ} (h : a%(2*c)=c) : b^c+1∣b^a+1 := by
  have he : a=c*(2*(a/(2*c))+1) := by
    calc
      a = a%(2*c)+(2*c)*(a/(2*c)) := (Nat.mod_add_div ..).symm
      _ = _ := by rw [h]; ring
  have ho : Odd (2*(a/(2*c))+1) := ⟨a/(2*c),by ring⟩
  rw [he]
  simpa only [pow_mul,one_pow] using ho.nat_add_dvd_pow_add_pow (b^c) 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_277 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (odd : padicValNat 2 n%2=1) : ¬277∣padicValNat 2 n := by
  intro div
  obtain ⟨hP,h3P,E⟩ := setup hn kernel
  obtain ⟨closed,seed,unique,_⟩ := facts hP (hK3 (n.factorization 3)) E
  have sd : 25792643401363∣2^padicValNat 2 n+1 :=
    (by decide : 25792643401363∣2^277+1).trans (shifted_phase (phase_277 odd div))
  have root := seed 25792643401363 prime_Q (by decide) (by decide) sd
  have p131 := closed 131 (by norm_num) (by decide) (by decide)
    25792643401363 root (by decide)
  have p622 := closed 62228321 (by norm_num) (by decide) (by decide)
    25792643401363 root (by decide)
  have p2633 := closed 2633 (by norm_num) (by decide) (by decide)
    62228321 p622 (by decide)
  have p439 := closed 439 (by norm_num) (by decide) (by decide)
    2633 p2633 (by decide)
  have equal := unique 11 (by norm_num) (by decide) (by decide)
    131 p131 439 p439 (by decide) (by decide)
  norm_num at equal


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma prime_Q281 : Nat.Prime 5203536083 := by
  apply lucas_certificate (a:=5) [(2,1), (281,1), (9258961,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl <;> norm_num
  · change (5 : ZMod 5203536083)^5203536082=1
    exact zmod_pow_one_bits (p:=5203536083) (a:=5) (e:=5203536082)
      [true, false, false, true, true, false, true, true, false, false, false, true, false, false, true, true, true, true, false, true, false, true, false, false, false, true, true, false, true, false, false, true, false] (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · change (5 : ZMod 5203536083)^2601768041≠1
      exact zmod_pow_ne_one_bits (p:=5203536083) (a:=5) (e:=2601768041)
        [true, false, false, true, true, false, true, true, false, false, false, true, false, false, true, true, true, true, false, true, false, true, false, false, false, true, true, false, true, false, false, true] (by decide) (by decide)
    · change (5 : ZMod 5203536083)^18517922≠1
      exact zmod_pow_ne_one_bits (p:=5203536083) (a:=5) (e:=18517922)
        [true, false, false, false, true, true, false, true, false, true, false, false, false, true, true, true, true, true, false, true, false, false, false, true, false] (by decide) (by decide)
    · change (5 : ZMod 5203536083)^562≠1
      exact zmod_pow_ne_one_bits (p:=5203536083) (a:=5) (e:=562)
        [true, false, false, false, true, true, false, false, true, false] (by decide) (by decide)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma prime_R281 : Nat.Prime 144542669 := by
  apply lucas_certificate (a:=2) [(2,2), (383,1), (94349,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl <;> norm_num
  · change (2 : ZMod 144542669)^144542668=1
    exact zmod_pow_one_bits (p:=144542669) (a:=2) (e:=144542668)
      [true, false, false, false, true, false, false, true, true, true, false, true, true, false, false, false, true, false, true, true, true, true, false, false, true, true, false, false] (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · change (2 : ZMod 144542669)^72271334≠1
      exact zmod_pow_ne_one_bits (p:=144542669) (a:=2) (e:=72271334)
        [true, false, false, false, true, false, false, true, true, true, false, true, true, false, false, false, true, false, true, true, true, true, false, false, true, true, false] (by decide) (by decide)
    · change (2 : ZMod 144542669)^377396≠1
      exact zmod_pow_ne_one_bits (p:=144542669) (a:=2) (e:=377396)
        [true, false, true, true, true, false, false, false, false, true, false, false, false, true, true, false, true, false, false] (by decide) (by decide)
    · change (2 : ZMod 144542669)^1532≠1
      exact zmod_pow_ne_one_bits (p:=144542669) (a:=2) (e:=1532)
        [true, false, true, true, true, true, true, true, true, false, false] (by decide) (by decide)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma phase_281 {a : ℕ} (ha : a%2=1) (hd : 281∣a) : a%562=281 := by omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_281 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (odd : padicValNat 2 n%2=1) : ¬281∣padicValNat 2 n := by
  intro div
  obtain ⟨hP,h3P,E⟩ := setup hn kernel
  obtain ⟨closed,seed,unique,_⟩ := facts hP (hK3 (n.factorization 3)) E
  have sd : 5203536083∣2^padicValNat 2 n+1 :=
    (by decide : 5203536083∣2^281+1).trans (shifted_phase (phase_281 odd div))
  have root := seed 5203536083 prime_Q281 (by decide) (by decide) sd
  have pR := closed 144542669 prime_R281 (by decide) (by decide)
    5203536083 root (by decide)
  have p29 := closed 29 (by norm_num) (by decide) (by decide)
    144542669 pR (by decide)
  have equal := unique 5 (by norm_num) (by decide) (by decide)
    144542669 pR 29 p29 (by decide) (by decide)
  norm_num at equal

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    padicValNat 2 n%2=1 → ¬277∣padicValNat 2 n ∧ ¬281∣padicValNat 2 n

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) → (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n % 4 = 1 → ¬277∣padicValNat 2 n → ¬281∣padicValNat 2 n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1.H2 := by
  rintro cut ⟨A,bound⟩
  refine ⟨A,?_⟩
  intro n hn kernel seven hi sieve ferm odd no1291 nohigh r4
  have cuts := cut n hn kernel (mod4_one_odd r4)
  exact bound n hn kernel seven hi sieve ferm odd no1291 nohigh r4 cuts.1 cuts.2

theorem verified_exclusion : H1 := by
  intro n hn kernel odd
  exact ⟨exclude_277 hn kernel odd, exclude_281 hn kernel odd⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H2_R2
