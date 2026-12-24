import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-!
The base-5 component with exactly one other repeated odd prime. The general
Wieferich lemma removes every copy of q from e by Frobenius modulo q. The
smaller layer still divides the full shift, and its odd part is 1 modulo 3.
Two distinct inert primes in that part are impossible, forcing a square at q.
The order modulo q squared now divides q-1.

The finite portion checks every witness by exact division, greatest common
divisor computations, or disjoint prime paths with recursive Lucas certificates.
Only 5 is fixed as a repeated prime. The proof uses neither a restriction on
the binary exponent modulo 6 nor a size cutoff on n.
-/
namespace FiveLayerPratt

def primeList : List ℕ → Prop
  | [] => True
  | q::xs => q.Prime ∧ primeList xs

theorem prime_mem {q : ℕ} (qp : q.Prime) (L : List ℕ) (pr : primeList L) (dd : q∣L.prod) : q∈L := by
  induction L with
  | nil => exact False.elim (qp.not_dvd_one (by simpa using dd))
  | cons r rs ih =>
    rcases qp.dvd_mul.mp (by simpa using dd : q∣r*rs.prod) with hit|hit
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp pr.1).mp hit))
    · exact List.mem_cons.mpr (Or.inr (ih pr.2 hit))

def fast {M : Type*} [CommMonoid M] : ℕ → ℕ → M → M → M
  | 0,_,_,acc => acc
  | t+1,k,a,acc => if k=0 then acc else fast t (k/2) (a*a) (if k%2=1 then acc*a else acc)

theorem fast_eq {M : Type*} [CommMonoid M] (t k : ℕ) (a acc : M) (hk : k<2^t) :
    fast t k a acc=acc*a^k := by
  induction t generalizing k a acc with
  | zero =>
    have kz : k=0 := by simpa using hk
    simp [kz,fast]
  | succ t ih =>
    by_cases kz : k=0
    · simp [kz,fast]
    have half : k/2<2^t := by rw [pow_succ] at hk; omega
    have split : a^k=(a*a)^(k/2)*a^(k%2) := by
      calc a^k = a^(2*(k/2)+k%2) := by congr 1; omega
           _ = _ := by rw [pow_add,pow_mul,pow_two]
    rw [fast,if_neg kz,ih _ _ _ half,split]
    by_cases b : k%2=1
    · simp [b,mul_assoc,mul_left_comm,mul_comm]
    · have zero : k%2=0 := by omega
      simp [zero]

theorem lucas {n : ℕ} (a : ZMod n) (L : List ℕ) (fact : L.prod=n-1) (pr : primeList L)
    (bound : n-1<2^400) (full : fast 400 (n-1) a 1=1)
    (partialPowers : L.all (fun q => decide (fast 400 ((n-1)/q) a 1≠1))=true) : n.Prime := by
  apply lucas_primality n a (by simpa only [fast_eq _ _ _ _ bound,one_mul] using full)
  intro q qp dd
  have found := of_decide_eq_true (List.all_eq_true.mp partialPowers q (prime_mem qp L pr (fact ▸ dd)))
  simpa only [fast_eq _ _ _ _ ((Nat.div_le_self _ _).trans_lt bound),one_mul] using found

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2141 : Nat.Prime 2141 := by
  apply lucas (2:ZMod 2141) [2,2,5,107] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2593 : Nat.Prime 2593 := by
  apply lucas (7:ZMod 2593) [2,2,2,2,2,3,3,3,3] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2677 : Nat.Prime 2677 := by
  apply lucas (2:ZMod 2677) [2,2,3,223] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_5519 : Nat.Prime 5519 := by
  apply lucas (13:ZMod 5519) [2,31,89] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_10709 : Nat.Prime 10709 := by
  apply lucas (2:ZMod 10709) [2,2,2677] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),prime_2677,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_21419 : Nat.Prime 21419 := by
  apply lucas (2:ZMod 21419) [2,10709] (by decide +kernel)
  · exact ⟨(by norm_num),prime_10709,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_30403 : Nat.Prime 30403 := by
  apply lucas (5:ZMod 30403) [2,3,3,3,563] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_30649 : Nat.Prime 30649 := by
  apply lucas (7:ZMod 30649) [2,2,2,3,1277] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_42839 : Nat.Prime 42839 := by
  apply lucas (11:ZMod 42839) [2,21419] (by decide +kernel)
  · exact ⟨(by norm_num),prime_21419,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_668867 : Nat.Prime 668867 := by
  apply lucas (2:ZMod 668867) [2,11,30403] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),prime_30403,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_786433 : Nat.Prime 786433 := by
  apply lucas (10:ZMod 786433) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_4369579 : Nat.Prime 4369579 := by
  apply lucas (2:ZMod 4369579) [2,3,17,42839] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),prime_42839,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_8375593 : Nat.Prime 8375593 := by
  apply lucas (10:ZMod 8375593) [2,2,2,3,163,2141] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_2141,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_29423041 : Nat.Prime 29423041 := by
  apply lucas (11:ZMod 29423041) [2,2,2,2,2,2,3,5,30649] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_30649,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_39714817 : Nat.Prime 39714817 := by
  apply lucas (11:ZMod 39714817) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,101] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_78652423 : Nat.Prime 78652423 := by
  apply lucas (3:ZMod 78652423) [2,3,3,4369579] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),prime_4369579,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_502535581 : Nat.Prime 502535581 := by
  apply lucas (2:ZMod 502535581) [2,2,3,5,8375593] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_8375593,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_4643094529 : Nat.Prime 4643094529 := by
  apply lucas (11:ZMod 4643094529) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,41] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_302701111787 : Nat.Prime 302701111787 := by
  apply lucas (2:ZMod 302701111787) [2,41,5519,668867] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),prime_5519,prime_668867,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_3666499598977 : Nat.Prime 3666499598977 := by
  apply lucas (7:ZMod 3666499598977) [2,2,2,2,2,2,2,3,19,502535581] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_502535581,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_354004455607901970620743681 : Nat.Prime 354004455607901970620743681 := by
  apply lucas (26:ZMod 354004455607901970620743681) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,7,271,277,283,302701111787] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_302701111787,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

end FiveLayerPratt


namespace FiveComponent
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

structure Context (n : ℕ) (S : Finset ℕ) : Prop where
  perf : Erdos1052.IsUnitaryPerfect n
  squares : ∀ q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n
  simple : ∀ q∈n.primeFactors,q≠2 → n.factorization q=1 → q%3≠2
  five : 5∈S
  count : S.card=2

variable {n : ℕ} {S : Finset ℕ} (h : Context n S)
include h

theorem bad_mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hq3 : q%3=2) (hd : q ∣ n) : q ∈ S := by
  have hf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd,h.perf.2.ne'⟩
  have hp := fact_pos hf
  have hmult : 2 ≤ n.factorization q := by
    by_contra hlt
    exact h.simple q hf hq2 (by omega) hq3
  exact (h.squares q).mpr ⟨hq,hq2,(hq.pow_dvd_iff_le_factorization h.perf.2.ne').mpr hmult⟩

theorem unique_other {r q : ℕ} (hr : r ∈ S) (hr5 : r ≠ 5)
    (hq : q ∈ S) (hq5 : q ≠ 5) : r = q := by
  have he := Finset.card_erase_add_one h.five
  have hc := h.count
  exact Finset.card_le_one.mp (show (S.erase 5).card ≤ 1 by omega) r
    (Finset.mem_erase.mpr ⟨hr5,hr⟩) q (Finset.mem_erase.mpr ⟨hq5,hq⟩)


theorem hit_stop {p : ℕ} (hp : p.Prime) (hbig : 5 < p) (hres : p%3=2)
    (hd : p ∣ n) : ∃ z ∈ [p], z ∈ S ∧ z ≠ 5 :=
  ⟨p,by simp,bad_mem h hp (by omega) hres hd,by omega⟩

theorem hit_next {p q : ℕ} {l : List ℕ}
    (hp : p.Prime) (pbig : 5<p) (hq : q.Prime) (qbig : 5<q) (link : q ∣ p+1)
    (tail : q ∣ n → ∃ z ∈ l, z ∈ S ∧ z≠5) (hd : p ∣ n) :
    ∃ z ∈ p::l, z ∈ S ∧ z≠5 := by
  by_cases hm : p ∈ S
  · exact ⟨p,by simp,hm,by omega⟩
  · have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,h.perf.2.ne'⟩
    have hpos := fact_pos hpf
    have hs : n.factorization p=1 := by
      by_contra he
      exact hm ((h.squares p).mpr ⟨hp,by omega,(hp.pow_dvd_iff_le_factorization h.perf.2.ne').mpr (by omega)⟩)
    have hqn := Erdos1052H2R3.factor_dvd_n (d:=1) h.perf hp hd hq (by omega)
      (by simp [hs]) (by simpa [add_comm] using link)
    obtain ⟨z,hz,hmz⟩ := tail hqn
    exact ⟨z,List.mem_cons_of_mem _ hz,hmz⟩


lemma layer_dvd {m t : ℕ} (ex : n.factorization 5%(2*m)=m)
    (tc : Nat.Coprime t 2) (td : t∣1+5^m) : t∣n := by
  have five := (h.squares 5).mp h.five
  have mem := Nat.mem_primeFactors.mpr ⟨five.1,(dvd_pow_self 5 (by decide : 2≠0)).trans five.2.2,h.perf.2.ne'⟩
  exact tc.dvd_of_dvd_mul_left (dvd_two_mul_of_src h.perf mem (td.trans (one_add_pow_dvd_of_odd_mul ex)))

lemma block_inert {m u v : ℕ} (ex : n.factorization 5%(2*m)=m)
    (ut : u∣1+5^m) (vt : v∣1+5^m) (um : u%3=2) (vm : v%3=2)
    (u2 : ¬2∣u) (v2 : ¬2∣v) (u5 : ¬5∣u) (v5 : ¬5∣v) (cop : Nat.Coprime u v) : False := by
  have hit {b : ℕ} (bd : b∣1+5^m) (bm : b%3=2) (b2 : ¬2∣b) (b5 : ¬5∣b) :
      ∃ q,q.Prime ∧ q∣b ∧ q∈S ∧ q≠5 := by
    obtain ⟨q,qp,qb,qm⟩ := exists_prime_mod3 b bm
    have q2 : q≠2 := fun eq => b2 (eq ▸ qb)
    have q5 : q≠5 := fun eq => b5 (eq ▸ qb)
    exact ⟨q,qp,qb,bad_mem h qp q2 qm (layer_dvd h ex (cop2 qp q2) (qb.trans bd)),q5⟩
  obtain ⟨p,pp,pd,ps,p5⟩ := hit ut um u2 u5
  obtain ⟨q,_,qd,qs,q5⟩ := hit vt vm v2 v5
  have eq := unique_other h ps p5 qs q5
  exact pp.not_dvd_one (cop ▸ Nat.dvd_gcd pd (eq ▸ qd))

lemma separated {m p q : ℕ} {l g : List ℕ} (ex : n.factorization 5%(2*m)=m)
    (pp : p.Prime) (p2 : p≠2) (qp : q.Prime) (q2 : q≠2)
    (pd : p∣1+5^m) (qd : q∣1+5^m)
    (lh : p∣n → ∃ z∈l,z∈S ∧ z≠5) (rh : q∣n → ∃ z∈g,z∈S ∧ z≠5)
    (disjoint : ∀ z∈l,z∉g) : False := by
  obtain ⟨z,zl,zs,z5⟩ := lh (layer_dvd h ex (cop2 pp p2) pd)
  obtain ⟨t,tg,ts,t5⟩ := rh (layer_dvd h ex (cop2 qp q2) qd)
  exact disjoint z zl ((unique_other h zs z5 ts t5).symm ▸ tg)

set_option maxHeartbeats 3000000 in
lemma exclude_3 (ex : n.factorization 5%16=8) : False := by
  exact block_inert h (m:=8) (u:=17) (v:=((1+5^8)/(2*17))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma exclude_4 (ex : n.factorization 5%32=16) : False := by
  exact separated h (m:=16) ex FiveLayerPratt.prime_2593 (by decide) FiveLayerPratt.prime_29423041 (by decide)
    (by decide +kernel) (by decide +kernel) (hit_next h FiveLayerPratt.prime_2593 (by decide) (by norm_num : Nat.Prime 1297) (by decide) (by decide +kernel) (hit_next h (by norm_num : Nat.Prime 1297) (by decide) (by norm_num : Nat.Prime 59) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 59) (by decide) (by decide))))
    (hit_next h FiveLayerPratt.prime_29423041 (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 11) (by decide) (by decide))) (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma exclude_5 (ex : n.factorization 5%64=32) : False := by
  exact block_inert h (m:=32) (u:=641) (v:=((1+5^32)/(2*641))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma exclude_6 (ex : n.factorization 5%128=64) : False := by
  exact separated h (m:=64) ex (by norm_num : Nat.Prime 769) (by decide) FiveLayerPratt.prime_3666499598977 (by decide)
    (by decide +kernel) (by decide +kernel) (hit_next h (by norm_num : Nat.Prime 769) (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 11) (by decide) (by decide)))
    (hit_next h FiveLayerPratt.prime_3666499598977 (by decide) (by norm_num : Nat.Prime 113) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 113) (by decide) (by decide))) (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma exclude_7 (ex : n.factorization 5%256=128) : False := by
  exact block_inert h (m:=128) (u:=257) (v:=((1+5^128)/(2*257))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma exclude_8 (ex : n.factorization 5%512=256) : False := by
  exact block_inert h (m:=256) (u:=4563566430220614493697) (v:=((1+5^256)/(2*4563566430220614493697))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma exclude_9 (ex : n.factorization 5%1024=512) : False := by
  exact block_inert h (m:=512) (u:=19457) (v:=((1+5^512)/(2*19457))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma exclude_10 (ex : n.factorization 5%2048=1024) : False := by
  exact block_inert h (m:=1024) (u:=222098200322834700098885633) (v:=((1+5^1024)/(2*222098200322834700098885633))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma exclude_11 (ex : n.factorization 5%4096=2048) : False := by
  exact block_inert h (m:=2048) (u:=1503233) (v:=((1+5^2048)/(2*1503233))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma exclude_12 (ex : n.factorization 5%8192=4096) : False := by
  exact block_inert h (m:=4096) (u:=125960554963956072449) (v:=((1+5^4096)/(2*125960554963956072449))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma exclude_13 (ex : n.factorization 5%16384=8192) : False := by
  exact block_inert h (m:=8192) (u:=163841) (v:=((1+5^8192)/(2*163841))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma exclude_14 (ex : n.factorization 5%32768=16384) : False := by
  exact block_inert h (m:=16384) (u:=1367005311397627489855671697409) (v:=((1+5^16384)/(2*1367005311397627489855671697409))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma exclude_15 (ex : n.factorization 5%65536=32768) : False := by
  exact block_inert h (m:=32768) (u:=65537) (v:=((1+5^32768)/(2*65537))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma exclude_16 (ex : n.factorization 5%131072=65536) : False := by
  exact separated h (m:=65536) ex FiveLayerPratt.prime_39714817 (by decide) FiveLayerPratt.prime_354004455607901970620743681 (by decide)
    (by decide +kernel) (by decide +kernel) (hit_next h FiveLayerPratt.prime_39714817 (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 11) (by decide) (by decide)))
    (hit_next h FiveLayerPratt.prime_354004455607901970620743681 (by decide) FiveLayerPratt.prime_78652423 (by decide) (by decide +kernel) (hit_next h FiveLayerPratt.prime_78652423 (by decide) (by norm_num : Nat.Prime 53) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 53) (by decide) (by decide)))) (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma exclude_17 (ex : n.factorization 5%262144=131072) : False := by
  exact separated h (m:=131072) ex FiveLayerPratt.prime_786433 (by decide) FiveLayerPratt.prime_4643094529 (by decide)
    (by decide +kernel) (by decide +kernel) (hit_next h FiveLayerPratt.prime_786433 (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 11) (by decide) (by decide)))
    (hit_next h FiveLayerPratt.prime_4643094529 (by decide) (by norm_num : Nat.Prime 701) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 701) (by decide) (by decide))) (by decide +kernel)

omit h in
theorem rise {e d : ℕ} (pos : 0<d) (prev : d∣e) (ban : e%(2*d)≠d) : 2*d∣e := by
  obtain ⟨t,rfl⟩ := prev
  have even : 2∣t := by
    by_contra no
    have form : t=2*(t/2)+1 := by omega
    apply ban
    calc (d*t)%(2*d) = (d+(2*d)*(t/2))%(2*d) := by
           congr 1
           calc d*t = d*(2*(t/2)+1) := congrArg (d*·) form
                _ = _ := by ring
         _ = d := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  simpa only [Nat.mul_comm 2 d] using Nat.mul_dvd_mul_left d even

/-- No exact two-adic valuation between 3 and 17 can occur at the exponent of 5. -/
theorem five_exponent_gap (even : n.factorization 5%2=0) :
    n.factorization 5%4=2 ∨ n.factorization 5%8=4 ∨ 262144∣n.factorization 5 := by
  by_cases low : n.factorization 5%4=2
  · exact Or.inl low
  right
  by_cases four : n.factorization 5%8=4
  · exact Or.inl four
  right
  have h3 : 8∣n.factorization 5 := by omega
  have h4 : 16∣n.factorization 5 := rise (by decide : 0<8) h3 (exclude_3 h)
  have h5 : 32∣n.factorization 5 := rise (by decide : 0<16) h4 (exclude_4 h)
  have h6 : 64∣n.factorization 5 := rise (by decide : 0<32) h5 (exclude_5 h)
  have h7 : 128∣n.factorization 5 := rise (by decide : 0<64) h6 (exclude_6 h)
  have h8 : 256∣n.factorization 5 := rise (by decide : 0<128) h7 (exclude_7 h)
  have h9 : 512∣n.factorization 5 := rise (by decide : 0<256) h8 (exclude_8 h)
  have h10 : 1024∣n.factorization 5 := rise (by decide : 0<512) h9 (exclude_9 h)
  have h11 : 2048∣n.factorization 5 := rise (by decide : 0<1024) h10 (exclude_10 h)
  have h12 : 4096∣n.factorization 5 := rise (by decide : 0<2048) h11 (exclude_11 h)
  have h13 : 8192∣n.factorization 5 := rise (by decide : 0<4096) h12 (exclude_12 h)
  have h14 : 16384∣n.factorization 5 := rise (by decide : 0<8192) h13 (exclude_13 h)
  have h15 : 32768∣n.factorization 5 := rise (by decide : 0<16384) h14 (exclude_14 h)
  have h16 : 65536∣n.factorization 5 := rise (by decide : 0<32768) h15 (exclude_15 h)
  have h17 : 131072∣n.factorization 5 := rise (by decide : 0<65536) h16 (exclude_16 h)
  have h18 : 262144∣n.factorization 5 := rise (by decide : 0<131072) h17 (exclude_17 h)
  exact h18

end FiveComponent


namespace OddComponentPratt
open FiveLayerPratt (lucas)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_3203 : Nat.Prime 3203 := by
  apply lucas (2:ZMod 3203) [2,1601] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 1601),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_3643 : Nat.Prime 3643 := by
  apply lucas (2:ZMod 3643) [2,3,607] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 607),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_5231 : Nat.Prime 5231 := by
  apply lucas (7:ZMod 5231) [2,5,523] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 523),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_5953 : Nat.Prime 5953 := by
  apply lucas (7:ZMod 5953) [2,2,2,2,2,2,3,31] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 31),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_8287 : Nat.Prime 8287 := by
  apply lucas (3:ZMod 8287) [2,3,1381] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 1381),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_9769 : Nat.Prime 9769 := by
  apply lucas (13:ZMod 9769) [2,2,2,3,11,37] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 11),(by norm_num : Nat.Prime 37),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_10781 : Nat.Prime 10781 := by
  apply lucas (10:ZMod 10781) [2,2,5,7,7,11] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 7),(by norm_num : Nat.Prime 7),(by norm_num : Nat.Prime 11),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_12211 : Nat.Prime 12211 := by
  apply lucas (2:ZMod 12211) [2,3,5,11,37] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 11),(by norm_num : Nat.Prime 37),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_12409 : Nat.Prime 12409 := by
  apply lucas (7:ZMod 12409) [2,2,2,3,11,47] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 11),(by norm_num : Nat.Prime 47),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_15907 : Nat.Prime 15907 := by
  apply lucas (2:ZMod 15907) [2,3,11,241] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 11),(by norm_num : Nat.Prime 241),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_17183 : Nat.Prime 17183 := by
  apply lucas (5:ZMod 17183) [2,11,11,71] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 11),(by norm_num : Nat.Prime 11),(by norm_num : Nat.Prime 71),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_24593 : Nat.Prime 24593 := by
  apply lucas (3:ZMod 24593) [2,2,2,2,29,53] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 29),(by norm_num : Nat.Prime 53),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_32029 : Nat.Prime 32029 := by
  apply lucas (2:ZMod 32029) [2,2,3,17,157] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 17),(by norm_num : Nat.Prime 157),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_33149 : Nat.Prime 33149 := by
  apply lucas (2:ZMod 33149) [2,2,8287] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),OddComponentPratt.prime_8287,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_40849 : Nat.Prime 40849 := by
  apply lucas (11:ZMod 40849) [2,2,2,2,3,23,37] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 23),(by norm_num : Nat.Prime 37),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_95443 : Nat.Prime 95443 := by
  apply lucas (3:ZMod 95443) [2,3,15907] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),OddComponentPratt.prime_15907,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_390001 : Nat.Prime 390001 := by
  apply lucas (7:ZMod 390001) [2,2,2,2,3,5,5,5,5,13] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 13),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_572659 : Nat.Prime 572659 := by
  apply lucas (2:ZMod 572659) [2,3,95443] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),OddComponentPratt.prime_95443,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_1416977 : Nat.Prime 1416977 := by
  apply lucas (3:ZMod 1416977) [2,2,2,2,11,83,97] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 11),(by norm_num : Nat.Prime 83),(by norm_num : Nat.Prime 97),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_6597973 : Nat.Prime 6597973 := by
  apply lucas (2:ZMod 6597973) [2,2,3,3,17,10781] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 17),OddComponentPratt.prime_10781,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_11335817 : Nat.Prime 11335817 := by
  apply lucas (3:ZMod 11335817) [2,2,2,1416977] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),OddComponentPratt.prime_1416977,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_234750601 : Nat.Prime 234750601 := by
  apply lucas (13:ZMod 234750601) [2,2,2,3,3,5,5,7,31,601] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 7),(by norm_num : Nat.Prime 31),(by norm_num : Nat.Prime 601),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_632133361 : Nat.Prime 632133361 := by
  apply lucas (13:ZMod 632133361) [2,2,2,2,3,3,5,241,3643] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 241),OddComponentPratt.prime_3643,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_1503418321 : Nat.Prime 1503418321 := by
  apply lucas (21:ZMod 1503418321) [2,2,2,2,3,3,3,3,5,19,12211] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 19),OddComponentPratt.prime_12211,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_4885168129 : Nat.Prime 4885168129 := by
  apply lucas (23:ZMod 4885168129) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,19,5231] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 19),OddComponentPratt.prime_5231,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_6281197643003 : Nat.Prime 6281197643003 := by
  apply lucas (2:ZMod 6281197643003) [2,223,24593,572659] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 223),OddComponentPratt.prime_24593,OddComponentPratt.prime_572659,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_329573417220613 : Nat.Prime 329573417220613 := by
  apply lucas (6:ZMod 329573417220613) [2,2,3,3,47,17183,11335817] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 47),OddComponentPratt.prime_17183,OddComponentPratt.prime_11335817,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2864226125209369 : Nat.Prime 2864226125209369 := by
  apply lucas (11:ZMod 2864226125209369) [2,2,2,3,19,6281197643003] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 19),OddComponentPratt.prime_6281197643003,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_29754714843945001 : Nat.Prime 29754714843945001 := by
  apply lucas (29:ZMod 29754714843945001) [2,2,2,3,3,5,5,5,5,7,13,31,601,390001] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 7),(by norm_num : Nat.Prime 13),(by norm_num : Nat.Prime 31),(by norm_num : Nat.Prime 601),OddComponentPratt.prime_390001,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_59509429687890001 : Nat.Prime 59509429687890001 := by
  apply lucas (22:ZMod 59509429687890001) [2,2,2,2,3,3,5,5,5,5,7,13,31,601,390001] (by decide +kernel)
  · exact ⟨(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 2),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 3),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 5),(by norm_num : Nat.Prime 7),(by norm_num : Nat.Prime 13),(by norm_num : Nat.Prime 31),(by norm_num : Nat.Prime 601),OddComponentPratt.prime_390001,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

end OddComponentPratt

namespace FiveComponent
variable {n : ℕ} {S : Finset ℕ} (h : Context n S)
include h

lemma chain_6 (ex : n.factorization 5%12=6) : ∃ z∈[601,43,11],z∈S ∧ z≠5 := by
  exact (hit_next h (by norm_num : Nat.Prime 601) (by decide) (by norm_num : Nat.Prime 43) (by decide) (by decide +kernel) (hit_next h (by norm_num : Nat.Prime 43) (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 11) (by decide) (by decide)))) (layer_dvd h (m:=6) ex (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.cop2 (by norm_num : Nat.Prime 601) (by decide)) (by decide +kernel))

lemma odd_10 (ex : n.factorization 5%20=10) : False := by
  exact block_inert h (m:=10) (u:=41) (v:=((1+5^10)/(2*41))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma chain_12 (ex : n.factorization 5%24=12) : ∃ z∈[390001,109,11],z∈S ∧ z≠5 := by
  exact (hit_next h OddComponentPratt.prime_390001 (by decide) (by norm_num : Nat.Prime 109) (by decide) (by decide +kernel) (hit_next h (by norm_num : Nat.Prime 109) (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 11) (by decide) (by decide)))) (layer_dvd h (m:=12) ex (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.cop2 OddComponentPratt.prime_390001 (by decide)) (by decide +kernel))

lemma chain_14 (ex : n.factorization 5%28=14) : ∃ z∈[234750601,5953,229,23],z∈S ∧ z≠5 := by
  exact (hit_next h OddComponentPratt.prime_234750601 (by decide) OddComponentPratt.prime_5953 (by decide) (by decide +kernel) (hit_next h OddComponentPratt.prime_5953 (by decide) (by norm_num : Nat.Prime 229) (by decide) (by decide +kernel) (hit_next h (by norm_num : Nat.Prime 229) (by decide) (by norm_num : Nat.Prime 23) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 23) (by decide) (by decide))))) (layer_dvd h (m:=14) ex (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.cop2 OddComponentPratt.prime_234750601 (by decide)) (by decide +kernel))

lemma odd_18 (ex : n.factorization 5%36=18) : False := by
  exact separated h (m:=18) ex (by norm_num : Nat.Prime 601) (by decide) OddComponentPratt.prime_6597973 (by decide)
    (by decide +kernel) (by decide +kernel) (hit_next h (by norm_num : Nat.Prime 601) (by decide) (by norm_num : Nat.Prime 43) (by decide) (by decide +kernel) (hit_next h (by norm_num : Nat.Prime 43) (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 11) (by decide) (by decide))))
    (hit_next h OddComponentPratt.prime_6597973 (by decide) OddComponentPratt.prime_32029 (by decide) (by decide +kernel) (hit_next h OddComponentPratt.prime_32029 (by decide) OddComponentPratt.prime_3203 (by decide) (by decide +kernel) (hit_stop h OddComponentPratt.prime_3203 (by decide) (by decide)))) (by decide +kernel)

lemma odd_20 (ex : n.factorization 5%40=20) : False := by
  exact separated h (m:=20) ex (by norm_num : Nat.Prime 241) (by decide) OddComponentPratt.prime_632133361 (by decide)
    (by decide +kernel) (by decide +kernel) (hit_next h (by norm_num : Nat.Prime 241) (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 11) (by decide) (by decide)))
    (hit_next h OddComponentPratt.prime_632133361 (by decide) (by norm_num : Nat.Prime 47) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 47) (by decide) (by decide))) (by decide +kernel)

lemma odd_22 (ex : n.factorization 5%44=22) : False := by
  exact block_inert h (m:=22) (u:=89) (v:=((1+5^22)/(2*89))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_26 (ex : n.factorization 5%52=26) : False := by
  exact block_inert h (m:=26) (u:=53) (v:=((1+5^26)/(2*53))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma chain_28 (ex : n.factorization 5%56=28) : ∃ z∈[59509429687890001,29754714843945001,83],z∈S ∧ z≠5 := by
  exact (hit_next h OddComponentPratt.prime_59509429687890001 (by decide) OddComponentPratt.prime_29754714843945001 (by decide) (by decide +kernel) (hit_next h OddComponentPratt.prime_29754714843945001 (by decide) (by norm_num : Nat.Prime 83) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 83) (by decide) (by decide)))) (layer_dvd h (m:=28) ex (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.cop2 OddComponentPratt.prime_59509429687890001 (by decide)) (by decide +kernel))

lemma odd_34 (ex : n.factorization 5%68=34) : False := by
  exact block_inert h (m:=34) (u:=1973) (v:=((1+5^34)/(2*1973))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_36 (ex : n.factorization 5%72=36) : False := by
  exact separated h (m:=36) ex OddComponentPratt.prime_390001 (by decide) OddComponentPratt.prime_1503418321 (by decide)
    (by decide +kernel) (by decide +kernel) (hit_next h OddComponentPratt.prime_390001 (by decide) (by norm_num : Nat.Prime 109) (by decide) (by decide +kernel) (hit_next h (by norm_num : Nat.Prime 109) (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 11) (by decide) (by decide))))
    (hit_next h OddComponentPratt.prime_1503418321 (by decide) (by norm_num : Nat.Prime 23) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 23) (by decide) (by decide))) (by decide +kernel)

lemma odd_38 (ex : n.factorization 5%76=38) : False := by
  exact separated h (m:=38) ex OddComponentPratt.prime_4885168129 (by decide) OddComponentPratt.prime_2864226125209369 (by decide)
    (by decide +kernel) (by decide +kernel) (hit_next h OddComponentPratt.prime_4885168129 (by decide) OddComponentPratt.prime_33149 (by decide) (by decide +kernel) (hit_stop h OddComponentPratt.prime_33149 (by decide) (by decide)))
    (hit_next h OddComponentPratt.prime_2864226125209369 (by decide) (by norm_num : Nat.Prime 43) (by decide) (by decide +kernel) (hit_next h (by norm_num : Nat.Prime 43) (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 11) (by decide) (by decide)))) (by decide +kernel)

lemma odd_50 (ex : n.factorization 5%100=50) : False := by
  exact block_inert h (m:=50) (u:=41) (v:=((1+5^50)/(2*41))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_52 (ex : n.factorization 5%104=52) : False := by
  exact block_inert h (m:=52) (u:=537181587281) (v:=((1+5^52)/(2*537181587281))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_68 (ex : n.factorization 5%136=68) : False := by
  exact block_inert h (m:=68) (u:=137) (v:=((1+5^68)/(2*137))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_74 (ex : n.factorization 5%148=74) : False := by
  exact separated h (m:=74) ex OddComponentPratt.prime_9769 (by decide) OddComponentPratt.prime_40849 (by decide)
    (by decide +kernel) (by decide +kernel) (hit_next h OddComponentPratt.prime_9769 (by decide) (by norm_num : Nat.Prime 977) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 977) (by decide) (by decide)))
    (hit_next h OddComponentPratt.prime_40849 (by decide) (by norm_num : Nat.Prime 43) (by decide) (by decide +kernel) (hit_next h (by norm_num : Nat.Prime 43) (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 11) (by decide) (by decide)))) (by decide +kernel)

lemma odd_76 (ex : n.factorization 5%152=76) : False := by
  exact block_inert h (m:=76) (u:=21363981507860375753) (v:=((1+5^76)/(2*21363981507860375753))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_82 (ex : n.factorization 5%164=82) : False := by
  exact block_inert h (m:=82) (u:=6355001) (v:=((1+5^82)/(2*6355001))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_86 (ex : n.factorization 5%172=86) : False := by
  exact block_inert h (m:=86) (u:=173) (v:=((1+5^86)/(2*173))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_92 (ex : n.factorization 5%184=92) : False := by
  exact block_inert h (m:=92) (u:=150220315444217) (v:=((1+5^92)/(2*150220315444217))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_94 (ex : n.factorization 5%188=94) : False := by
  exact separated h (m:=94) ex OddComponentPratt.prime_12409 (by decide) OddComponentPratt.prime_329573417220613 (by decide)
    (by decide +kernel) (by decide +kernel) (hit_next h OddComponentPratt.prime_12409 (by decide) (by norm_num : Nat.Prime 17) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 17) (by decide) (by decide)))
    (hit_next h OddComponentPratt.prime_329573417220613 (by decide) (by norm_num : Nat.Prime 43) (by decide) (by decide +kernel) (hit_next h (by norm_num : Nat.Prime 43) (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (hit_stop h (by norm_num : Nat.Prime 11) (by decide) (by decide)))) (by decide +kernel)

lemma odd_98 (ex : n.factorization 5%196=98) : False := by
  exact block_inert h (m:=98) (u:=197) (v:=((1+5^98)/(2*197))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_100 (ex : n.factorization 5%200=100) : False := by
  exact block_inert h (m:=100) (u:=4001) (v:=((1+5^100)/(2*4001))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_106 (ex : n.factorization 5%212=106) : False := by
  exact block_inert h (m:=106) (u:=8871726015923707071209) (v:=((1+5^106)/(2*8871726015923707071209))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_116 (ex : n.factorization 5%232=116) : False := by
  exact block_inert h (m:=116) (u:=233) (v:=((1+5^116)/(2*233))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_122 (ex : n.factorization 5%244=122) : False := by
  exact block_inert h (m:=122) (u:=61001) (v:=((1+5^122)/(2*61001))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_134 (ex : n.factorization 5%268=134) : False := by
  exact block_inert h (m:=134) (u:=20369) (v:=((1+5^134)/(2*20369))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_142 (ex : n.factorization 5%284=142) : False := by
  exact block_inert h (m:=142) (u:=8367932201) (v:=((1+5^142)/(2*8367932201))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_146 (ex : n.factorization 5%292=146) : False := by
  exact block_inert h (m:=146) (u:=293) (v:=((1+5^146)/(2*293))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_148 (ex : n.factorization 5%296=148) : False := by
  exact block_inert h (m:=148) (u:=3257) (v:=((1+5^148)/(2*3257))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_158 (ex : n.factorization 5%316=158) : False := by
  exact block_inert h (m:=158) (u:=317) (v:=((1+5^158)/(2*317))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_164 (ex : n.factorization 5%328=164) : False := by
  exact block_inert h (m:=164) (u:=46964872205858855033) (v:=((1+5^164)/(2*46964872205858855033))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_166 (ex : n.factorization 5%332=166) : False := by
  exact block_inert h (m:=166) (u:=4649) (v:=((1+5^166)/(2*4649))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_172 (ex : n.factorization 5%344=172) : False := by
  exact block_inert h (m:=172) (u:=18233) (v:=((1+5^172)/(2*18233))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_178 (ex : n.factorization 5%356=178) : False := by
  exact block_inert h (m:=178) (u:=20365288294844141313970353677) (v:=((1+5^178)/(2*20365288294844141313970353677))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_188 (ex : n.factorization 5%376=188) : False := by
  exact block_inert h (m:=188) (u:=90617) (v:=((1+5^188)/(2*90617))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_194 (ex : n.factorization 5%388=194) : False := by
  exact block_inert h (m:=194) (u:=25997) (v:=((1+5^194)/(2*25997))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_196 (ex : n.factorization 5%392=196) : False := by
  exact block_inert h (m:=196) (u:=38811185416697) (v:=((1+5^196)/(2*38811185416697))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_202 (ex : n.factorization 5%404=202) : False := by
  exact block_inert h (m:=202) (u:=809) (v:=((1+5^202)/(2*809))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_212 (ex : n.factorization 5%424=212) : False := by
  exact block_inert h (m:=212) (u:=24452081) (v:=((1+5^212)/(2*24452081))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_214 (ex : n.factorization 5%428=214) : False := by
  exact block_inert h (m:=214) (u:=25253) (v:=((1+5^214)/(2*25253))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_218 (ex : n.factorization 5%436=218) : False := by
  exact block_inert h (m:=218) (u:=938804357) (v:=((1+5^218)/(2*938804357))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_226 (ex : n.factorization 5%452=226) : False := by
  exact block_inert h (m:=226) (u:=11913287466894338293503913814067039110653443245880449) (v:=((1+5^226)/(2*11913287466894338293503913814067039110653443245880449))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_236 (ex : n.factorization 5%472=236) : False := by
  exact block_inert h (m:=236) (u:=1889) (v:=((1+5^236)/(2*1889))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_242 (ex : n.factorization 5%484=242) : False := by
  exact block_inert h (m:=242) (u:=89) (v:=((1+5^242)/(2*89))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_254 (ex : n.factorization 5%508=254) : False := by
  exact block_inert h (m:=254) (u:=18797) (v:=((1+5^254)/(2*18797))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_262 (ex : n.factorization 5%524=262) : False := by
  exact block_inert h (m:=262) (u:=1049) (v:=((1+5^262)/(2*1049))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_278 (ex : n.factorization 5%556=278) : False := by
  exact block_inert h (m:=278) (u:=557) (v:=((1+5^278)/(2*557))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_284 (ex : n.factorization 5%568=284) : False := by
  exact block_inert h (m:=284) (u:=79054223989942445013826694675156397992474744610986129) (v:=((1+5^284)/(2*79054223989942445013826694675156397992474744610986129))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_292 (ex : n.factorization 5%584=292) : False := by
  exact block_inert h (m:=292) (u:=38907833) (v:=((1+5^292)/(2*38907833))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_298 (ex : n.factorization 5%596=298) : False := by
  exact block_inert h (m:=298) (u:=52509417634810887468425272956814828347615306977561) (v:=((1+5^298)/(2*52509417634810887468425272956814828347615306977561))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_302 (ex : n.factorization 5%604=302) : False := by
  exact block_inert h (m:=302) (u:=7853) (v:=((1+5^302)/(2*7853))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_314 (ex : n.factorization 5%628=314) : False := by
  exact block_inert h (m:=314) (u:=2728963224457842822106715175371794633135479952758694827622631951336401498830595178459933) (v:=((1+5^314)/(2*2728963224457842822106715175371794633135479952758694827622631951336401498830595178459933))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_316 (ex : n.factorization 5%632=316) : False := by
  exact block_inert h (m:=316) (u:=1195838801) (v:=((1+5^316)/(2*1195838801))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_326 (ex : n.factorization 5%652=326) : False := by
  exact block_inert h (m:=326) (u:=653) (v:=((1+5^326)/(2*653))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_334 (ex : n.factorization 5%668=334) : False := by
  exact block_inert h (m:=334) (u:=8100833605910528579098552256792313716093) (v:=((1+5^334)/(2*8100833605910528579098552256792313716093))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_346 (ex : n.factorization 5%692=346) : False := by
  exact block_inert h (m:=346) (u:=3379037) (v:=((1+5^346)/(2*3379037))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_356 (ex : n.factorization 5%712=356) : False := by
  exact block_inert h (m:=356) (u:=840552573146809635459322735649) (v:=((1+5^356)/(2*840552573146809635459322735649))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_358 (ex : n.factorization 5%716=358) : False := by
  exact block_inert h (m:=358) (u:=12227975198457533) (v:=((1+5^358)/(2*12227975198457533))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_362 (ex : n.factorization 5%724=362) : False := by
  exact block_inert h (m:=362) (u:=2533277) (v:=((1+5^362)/(2*2533277))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_382 (ex : n.factorization 5%764=382) : False := by
  exact block_inert h (m:=382) (u:=1053557) (v:=((1+5^382)/(2*1053557))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_386 (ex : n.factorization 5%772=386) : False := by
  exact block_inert h (m:=386) (u:=773) (v:=((1+5^386)/(2*773))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_388 (ex : n.factorization 5%776=388) : False := by
  exact block_inert h (m:=388) (u:=8761354357601) (v:=((1+5^388)/(2*8761354357601))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_394 (ex : n.factorization 5%788=394) : False := by
  exact block_inert h (m:=394) (u:=168565108839546843599332960034300611817889542621431425201409954169) (v:=((1+5^394)/(2*168565108839546843599332960034300611817889542621431425201409954169))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_398 (ex : n.factorization 5%796=398) : False := by
  exact block_inert h (m:=398) (u:=797) (v:=((1+5^398)/(2*797))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_404 (ex : n.factorization 5%808=404) : False := by
  exact block_inert h (m:=404) (u:=579264071033) (v:=((1+5^404)/(2*579264071033))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_412 (ex : n.factorization 5%824=412) : False := by
  exact block_inert h (m:=412) (u:=143724625337) (v:=((1+5^412)/(2*143724625337))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_428 (ex : n.factorization 5%856=428) : False := by
  exact block_inert h (m:=428) (u:=857) (v:=((1+5^428)/(2*857))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_436 (ex : n.factorization 5%872=436) : False := by
  exact block_inert h (m:=436) (u:=464777) (v:=((1+5^436)/(2*464777))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_452 (ex : n.factorization 5%904=452) : False := by
  exact block_inert h (m:=452) (u:=15144597588698899509861911598885490269381956258098349523065767676425622309077158667995506200103502953) (v:=((1+5^452)/(2*15144597588698899509861911598885490269381956258098349523065767676425622309077158667995506200103502953))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_484 (ex : n.factorization 5%968=484) : False := by
  exact block_inert h (m:=484) (u:=34155242389634609) (v:=((1+5^484)/(2*34155242389634609))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_508 (ex : n.factorization 5%1016=508) : False := by
  exact block_inert h (m:=508) (u:=716754837761) (v:=((1+5^508)/(2*716754837761))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_548 (ex : n.factorization 5%1096=548) : False := by
  exact block_inert h (m:=548) (u:=1097) (v:=((1+5^548)/(2*1097))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_596 (ex : n.factorization 5%1192=596) : False := by
  exact block_inert h (m:=596) (u:=1193) (v:=((1+5^596)/(2*1193))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_628 (ex : n.factorization 5%1256=628) : False := by
  exact block_inert h (m:=628) (u:=89860935737) (v:=((1+5^628)/(2*89860935737))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_652 (ex : n.factorization 5%1304=652) : False := by
  exact block_inert h (m:=652) (u:=35569303193) (v:=((1+5^652)/(2*35569303193))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_668 (ex : n.factorization 5%1336=668) : False := by
  exact block_inert h (m:=668) (u:=174991200361488593440562537) (v:=((1+5^668)/(2*174991200361488593440562537))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_692 (ex : n.factorization 5%1384=692) : False := by
  exact block_inert h (m:=692) (u:=13841) (v:=((1+5^692)/(2*13841))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_716 (ex : n.factorization 5%1432=716) : False := by
  exact block_inert h (m:=716) (u:=1433) (v:=((1+5^716)/(2*1433))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_724 (ex : n.factorization 5%1448=724) : False := by
  exact block_inert h (m:=724) (u:=333041) (v:=((1+5^724)/(2*333041))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_772 (ex : n.factorization 5%1544=772) : False := by
  exact block_inert h (m:=772) (u:=3089) (v:=((1+5^772)/(2*3089))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_788 (ex : n.factorization 5%1576=788) : False := by
  exact block_inert h (m:=788) (u:=426352512761489) (v:=((1+5^788)/(2*426352512761489))) ex
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

omit h in
theorem odd_quotient_layer {e b d : ℕ} (bd : b∣e) (pos : 0<b*d)
    (odd : (e/b)%2=1) (member : d∣e/b) : e%(2*(b*d))=b*d := by
  obtain ⟨v,hv⟩ := member
  have od : v%2=1 := by
    rw [hv,Nat.mul_mod] at odd
    by_contra contra
    have : v%2=0 := by omega
    simp [this] at odd
  have eq : e=(b*d)+(2*(b*d))*(v/2) := calc
    e = b*(e/b) := (Nat.mul_div_cancel' bd).symm
    _ = b*(d*v) := by rw [hv]
    _ = (b*d)+(2*(b*d))*(v/2) := by
      conv_lhs => rw [show v=2*(v/2)+1 by omega]
      ring
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem sieve_2 (ex : n.factorization 5%4=2) :
    ∀d∈[5,9,11,13,17,19,37,41,43,47,49,53,61,67,71,73,79,83,89,97,101,107,109,113,127,131,139,149,151,157,163,167,173,179,181,191,193,197,199],¬d∣n.factorization 5/2 := by
  intro d mem dv
  have pos : 0<d := Nat.pos_of_ne_zero (fun eq => (by decide : 0∉([5,9,11,13,17,19,37,41,43,47,49,53,61,67,71,73,79,83,89,97,101,107,109,113,127,131,139,149,151,157,163,167,173,179,181,191,193,197,199] : List ℕ)) (eq ▸ mem))
  have step := odd_quotient_layer (b:=2) (show 2∣n.factorization 5 by omega) (show 0<2*d by omega) (by omega) dv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact odd_10 h step
  · exact odd_18 h step
  · exact odd_22 h step
  · exact odd_26 h step
  · exact odd_34 h step
  · exact odd_38 h step
  · exact odd_74 h step
  · exact odd_82 h step
  · exact odd_86 h step
  · exact odd_94 h step
  · exact odd_98 h step
  · exact odd_106 h step
  · exact odd_122 h step
  · exact odd_134 h step
  · exact odd_142 h step
  · exact odd_146 h step
  · exact odd_158 h step
  · exact odd_166 h step
  · exact odd_178 h step
  · exact odd_194 h step
  · exact odd_202 h step
  · exact odd_214 h step
  · exact odd_218 h step
  · exact odd_226 h step
  · exact odd_254 h step
  · exact odd_262 h step
  · exact odd_278 h step
  · exact odd_298 h step
  · exact odd_302 h step
  · exact odd_314 h step
  · exact odd_326 h step
  · exact odd_334 h step
  · exact odd_346 h step
  · exact odd_358 h step
  · exact odd_362 h step
  · exact odd_382 h step
  · exact odd_386 h step
  · exact odd_394 h step
  · exact odd_398 h step

theorem sieve_4 (ex : n.factorization 5%8=4) :
    ∀d∈[5,9,13,17,19,23,29,37,41,43,47,49,53,59,71,73,79,89,97,101,103,107,109,113,121,127,137,149,157,163,167,173,179,181,193,197],¬d∣n.factorization 5/4 := by
  intro d mem dv
  have pos : 0<d := Nat.pos_of_ne_zero (fun eq => (by decide : 0∉([5,9,13,17,19,23,29,37,41,43,47,49,53,59,71,73,79,89,97,101,103,107,109,113,121,127,137,149,157,163,167,173,179,181,193,197] : List ℕ)) (eq ▸ mem))
  have step := odd_quotient_layer (b:=4) (show 4∣n.factorization 5 by omega) (show 0<4*d by omega) (by omega) dv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact odd_20 h step
  · exact odd_36 h step
  · exact odd_52 h step
  · exact odd_68 h step
  · exact odd_76 h step
  · exact odd_92 h step
  · exact odd_116 h step
  · exact odd_148 h step
  · exact odd_164 h step
  · exact odd_172 h step
  · exact odd_188 h step
  · exact odd_196 h step
  · exact odd_212 h step
  · exact odd_236 h step
  · exact odd_284 h step
  · exact odd_292 h step
  · exact odd_316 h step
  · exact odd_356 h step
  · exact odd_388 h step
  · exact odd_404 h step
  · exact odd_412 h step
  · exact odd_428 h step
  · exact odd_436 h step
  · exact odd_452 h step
  · exact odd_484 h step
  · exact odd_508 h step
  · exact odd_548 h step
  · exact odd_596 h step
  · exact odd_628 h step
  · exact odd_652 h step
  · exact odd_668 h step
  · exact odd_692 h step
  · exact odd_716 h step
  · exact odd_724 h step
  · exact odd_772 h step
  · exact odd_788 h step

omit h in
theorem shift_order {r e q k : ℕ} (qp : q.Prime) (q2 : q≠2) (dv : 2^k∣e)
    (hit : q∣1+r^e) : 2^(k+1)∣q-1 := by
  letI : Fact q.Prime := ⟨qp⟩
  obtain ⟨u,rfl⟩ := dv
  let x := (r:ZMod q)^u
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at zero
  have power : x^(2^k) = -1 := by
    dsimp only [x]; rw [←pow_mul,mul_comm u]; linear_combination zero
  have minus : (-1:ZMod q)≠1 := by
    intro contra
    have two : (2:ZMod q)=0 := by linear_combination -contra
    have d : q∣2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using two)
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
  have ord : orderOf x=2^(k+1) := orderOf_eq_prime_pow (p:=2) (n:=k)
    (by rw [power]; exact minus) (by rw [pow_succ,pow_mul,power]; ring)
  have nz : x≠0 := by
    intro eq; rw [eq,zero_pow (by positivity : 2^k≠0)] at power
    exact one_ne_zero (neg_eq_zero.mp power.symm)
  rw [←ord]
  exact ZMod.orderOf_dvd_card_sub_one nz

theorem high_size (big : 262144∣n.factorization 5) : 10^183230≤n := by
  have five := (h.squares 5).mp h.five
  have ep := (five.1.pow_dvd_iff_le_factorization h.perf.2.ne').mp five.2.2
  have power := (five.1.pow_dvd_iff_le_factorization h.perf.2.ne').mpr (Nat.le_of_dvd (by omega : 0<n.factorization 5) big)
  exact (by decide +kernel : 10^183230≤5^262144).trans (Nat.le_of_dvd h.perf.2 power)

omit h in
theorem high_source (big : 262144∣n.factorization 5) {q : ℕ} (qp : q.Prime) (q2 : q≠2)
    (dv : q∣1+5^n.factorization 5) : q%524288=1 := by
  have step := shift_order (k:=18) (r:=5) qp q2 big dv
  change 524288∣q-1 at step
  have := qp.two_le
  omega

end FiveComponent

namespace FiveComponent
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2)

variable {n : ℕ} {S : Finset ℕ} (h : Context n S)
include h

theorem square_odd_layer {d q : ℕ} (dp : 0<d) (de : 2∣d)
    (ex : n.factorization 5%(2*d)=d) (qp : q.Prime) (q2 : q≠2)
    (qm : q%3=2) (hit : q∣5^d+1) : q^2∣5^d+1 := by
  let u := (5^d+1)/2
  have pow12 : 5^d%12=1 := by
    obtain ⟨k,eq⟩ := de
    rw [eq,pow_mul,Nat.pow_mod]
    norm_num
  have form : 5^d+1=2*u := by dsimp [u]; omega
  have ur : u%3=1 := by dsimp [u]; omega
  have uodd : ¬2∣u := by dsimp [u]; omega
  have u5 : ¬5∣u := by
    intro du
    have both : 5∣5^d+1 := form ▸ du.trans (dvd_mul_left _ 2)
    exact (by decide : ¬5∣1) ((Nat.dvd_add_right (dvd_pow_self 5 dp.ne')).mp both)
  have qu : q∣u := (cop2 qp q2).dvd_of_dvd_mul_left (form ▸ hit)
  obtain ⟨t,qt⟩ := qu
  have tm : t%3=2 := by
    have prod : (q%3*(t%3))%3=1 := by rw [←Nat.mul_mod,←qt,ur]
    rw [qm] at prod
    omega
  obtain ⟨r,rp,rt,rm⟩ := exists_prime_mod3 t tm
  have ru : r∣u := qt ▸ rt.trans (dvd_mul_left _ q)
  have mem {p : ℕ} (pp : p.Prime) (pm : p%3=2) (pu : p∣u) : p∈S ∧ p≠5 := by
    have p2 : p≠2 := fun eq => uodd (eq ▸ pu)
    have layer : p∣1+5^d := by rw [add_comm,form]; exact pu.trans (dvd_mul_left _ 2)
    exact ⟨bad_mem h pp p2 pm (layer_dvd h ex (cop2 pp p2) layer),fun eq => u5 (eq ▸ pu)⟩
  obtain ⟨qs,q5⟩ := mem qp qm ⟨t,qt⟩
  obtain ⟨rs,r5⟩ := mem rp rm ru
  have eq := unique_other h rs r5 qs q5
  subst r
  rw [form,qt,pow_two]
  exact (Nat.mul_dvd_mul_left q rt).trans (dvd_mul_left _ 2)

theorem base_five_wieferich {q : ℕ} (even : 2∣n.factorization 5)
    (qp : q.Prime) (q2 : q≠2) (qm : q%3=2) (hit : q∣1+5^n.factorization 5) :
    5^(q-1) ≡ 1 [MOD q^2] := by
  let e := n.factorization 5
  let j := e.factorization q
  let d := e/q^j
  have five := (h.squares 5).mp h.five
  have ep := (five.1.pow_dvd_iff_le_factorization h.perf.2.ne').mp five.2.2
  have en : e≠0 := by dsimp [e]; omega
  have form : q^j*d=e := Nat.ordProj_mul_ordCompl_eq_self e q
  have dp : 0<d := Nat.pos_of_ne_zero (fun eq => en (by simpa [eq] using form.symm))
  have nd : ¬q∣d := Nat.not_dvd_ordCompl qp en
  have odd := (qp.odd_of_ne_two q2).pow (n:=j)
  have de : 2∣d := (Nat.prime_two.dvd_mul.mp (form ▸ even)).resolve_left
    (fun ds => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr ds))
  have ex : e%(2*d)=d := by
    obtain ⟨k,hk⟩ := odd
    have F : e=d+(2*d)*k := by rw [←form,hk]; ring
    rw [F,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  letI : Fact q.Prime := ⟨qp⟩
  have small : q∣5^d+1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    change ((1+5^e : ℕ) : ZMod q)=0 at zero
    push_cast at zero
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [←form,mul_comm,pow_mul,ZMod.pow_card_pow] at zero
    linear_combination zero
  have sq := square_odd_layer h dp de ex qp q2 qm small
  have q5 : q≠5 := by
    rintro rfl
    exact (by decide : ¬5∣1) ((Nat.dvd_add_right (dvd_pow_self 5 dp.ne')).mp small)
  let b := (5:ZMod (q^2))
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr sq
  push_cast at he
  have hb : b^d = -1 := eq_neg_of_add_eq_zero_left he
  have ho : orderOf b ∣ 2*d := orderOf_dvd_of_pow_eq_one (by rw [mul_comm,pow_mul,hb]; norm_num)
  have hcp : Nat.Coprime q (2*d) := qp.coprime_iff_not_dvd.mpr fun dv =>
    (qp.dvd_mul.mp dv).elim (fun hp => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp hp)) nd
  have hc := (hcp.coprime_dvd_right ho).symm
  have cp : Nat.Coprime 5 q := (qp.coprime_iff_not_dvd.mpr fun dv =>
    q5 ((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 5)).mp dv)).symm
  have ht : b^(Nat.totient (q^2)) = 1 := by
    simpa [b] using (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.pow_totient (cp.pow_right 2))
  rw [Nat.totient_prime_pow_succ qp 1,pow_one] at ht
  have dd := hc.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one ht)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa [b] using (orderOf_dvd_iff_pow_eq_one.mp dd)

end FiveComponent

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1_H1_R1.H1 := by
  intro n S
  dsimp only
  intro hn hs sim five count even
  have h : FiveComponent.Context n S := ⟨hn,hs,sim,five,count⟩
  refine ⟨fun _ qp q2 qm hit => FiveComponent.base_five_wieferich h (by omega) qp q2 qm hit,?_⟩
  rcases FiveComponent.five_exponent_gap h even with two|four|high
  · refine Or.inl ⟨two,FiveComponent.sieve_2 h two,?_,?_⟩
    · intro dv
      exact FiveComponent.chain_6 h (FiveComponent.odd_quotient_layer (b:=2) (d:=3) (by omega) (by decide) (by omega) dv)
    · intro dv
      exact FiveComponent.chain_14 h (FiveComponent.odd_quotient_layer (b:=2) (d:=7) (by omega) (by decide) (by omega) dv)
  · refine Or.inr (Or.inl ⟨four,FiveComponent.sieve_4 h four,?_,?_⟩)
    · intro dv
      exact FiveComponent.chain_12 h (FiveComponent.odd_quotient_layer (b:=4) (d:=3) (by omega) (by decide) (by omega) dv)
    · intro dv
      exact FiveComponent.chain_28 h (FiveComponent.odd_quotient_layer (b:=4) (d:=7) (by omega) (by decide) (by omega) dv)
  · exact Or.inr (Or.inr ⟨high,FiveComponent.high_size h high,fun _ qp q2 dv => FiveComponent.high_source high qp q2 dv⟩)
