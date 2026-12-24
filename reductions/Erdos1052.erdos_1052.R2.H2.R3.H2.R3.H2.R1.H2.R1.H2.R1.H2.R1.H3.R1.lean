import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic

/-!
Write the incoming branch as 1+s = 2^v t g(0), where t is odd and exceeds one.
Cancel every prime on the descending segment, including its first and last
vertices, from the balance. The odd cofactor t then divides the fixed core
times the product of the exterior support, with the supplier s removed.
Consequently either t is a divisor of the fixed core, or an exterior prime
divides t to exponent exactly one. The two remaining estimates count
reversals only at entrances satisfying this contracted balance.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Nat Finset
open scoped BigOperators Classical

/-- Entrances whose entire odd cofactor is one of the divisors of the fixed core. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors, (1+p^b.factorization p)
    5≤a → 4≤S.card → S ⊆ Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S, (1+p))=(2*b)*(∏ p∈S, p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i≤L, g i∈S) →
    (∀ i<L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
    (∏ p∈c.primeFactors, (1+p^c.factorization p)) < g 0 →
    (∀ s∈S, 1+s≠128*g 0 ∧ 1+s≠2048*g 0) →
    ∀ s∈S, ∀ v t : ℕ, Odd t → 1<t → 1+s=2^v*t*g 0 →
    let U := S \ insert s ((range (L+1)).image g)
    u*(2^v*t)*(∏ i∈range L,M i)*(1+g L)*(∏ p∈U,(1+p)) =
      2*b*s*(∏ p∈U,p) →
    t∣c → ((range L).filter (fun i => i+4<L ∧ M i≠M (i+1) ∧ M (i+1)=M (i+2) ∧
      M (i+2)≠M (i+3) ∧ M (i+3)≠M (i+4))).card ≤ K

/-- Entrances with an exterior support prime occurring exactly once in the odd cofactor. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors, (1+p^b.factorization p)
    5≤a → 4≤S.card → S ⊆ Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S, (1+p))=(2*b)*(∏ p∈S, p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i≤L, g i∈S) →
    (∀ i<L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
    (∏ p∈c.primeFactors, (1+p^c.factorization p)) < g 0 →
    (∀ s∈S, 1+s≠128*g 0 ∧ 1+s≠2048*g 0) →
    ∀ s∈S, ∀ v t : ℕ, Odd t → 1<t → 1+s=2^v*t*g 0 →
    let U := S \ insert s ((range (L+1)).image g)
    u*(2^v*t)*(∏ i∈range L,M i)*(1+g L)*(∏ p∈U,(1+p)) =
      2*b*s*(∏ p∈U,p) →
    t∣c*(∏ p∈U,p) → ¬t∣c → (∃ q∈U, q∣t ∧ ¬q^2∣t) →
    ((range L).filter (fun i => i+4<L ∧ M i≠M (i+1) ∧ M (i+1)=M (i+2) ∧
      M (i+2)≠M (i+3) ∧ M (i+3)≠M (i+4))).card ≤ K

theorem chain_product (g M : ℕ → ℕ) (n : ℕ) (step : ∀ i<n, 1+g i=M i*g (i+1)) :
    g 0*(∏ i∈range n,(1+g i)) = (∏ i∈range n,M i)*(∏ i∈range (n+1),g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      g 0*(∏ i∈range (n+1),(1+g i)) = (g 0*(∏ i∈range n,(1+g i)))*(1+g n) := by
        rw [prod_range_succ]; ring
      _ = _ := by
        rw [ih (fun i hi => step _ (by omega)),step n (by omega),
          prod_range_succ (f:=M) (n:=n), prod_range_succ (f:=g) (n:=n+1)]
        ring

theorem contract_segment {u b s F L : ℕ} {S : Finset ℕ} (g M : ℕ → ℕ)
    (member : ∀ i≤L, g i∈S) (positive : ∀ i≤L, 0<g i)
    (step : ∀ i<L, 1+g i=M i*g (i+1)) (down : ∀ i<L, g (i+1)<g i)
    (supplier : s∈S) (above : g 0<s) (entry : 1+s=F*g 0)
    (balance : u*(∏ p∈S,(1+p))=2*b*(∏ p∈S,p)) :
    let U := S \ insert s ((range (L+1)).image g)
    u*F*(∏ i∈range L,M i)*(1+g L)*(∏ p∈U,(1+p)) = 2*b*s*(∏ p∈U,p) := by
  classical
  have distance (i n : ℕ) (room : i+n≤L) : g (i+n)+n≤g i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have before := ih (by omega)
      have after := down (i+n) (by omega)
      rw [show i+(n+1)=i+n+1 by omega]
      omega
  have falls (i j : ℕ) (lt : i<j) (room : j≤L) : g j<g i := by
    have val := distance i (j-i) (by omega)
    rw [show i+(j-i)=j by omega] at val
    omega
  have inj : Set.InjOn g (range (L+1) : Set ℕ) := by
    intro i hi j hj same
    have one := mem_range.mp hi
    have two := mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · have := falls _ _ h (by omega); omega
    · exact h
    · have := falls _ _ h (by omega); omega
  let T := (range (L+1)).image g
  let U := S \ insert s T
  have external : s∉T := by
    intro hit
    obtain ⟨i,hi,eq⟩ := mem_image.mp hit
    have small := mem_range.mp hi
    have v := distance 0 i (by omega)
    simp only [zero_add] at v
    omega
  have sub : insert s T ⊆ S := by
    apply insert_subset supplier
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact member _ (by have := mem_range.mp hi; omega)
  have split (z : ℕ → ℕ) : (∏ p∈S,z p) = (∏ p∈U,z p)*z s*(∏ i∈range (L+1),z (g i)) := by
    rw [←prod_sdiff (f:=z) sub,prod_insert external]
    change (∏ p∈U,z p)*(z s*(∏ p∈(range (L+1)).image g,z p))=_
    rw [prod_image inj]
    ring
  have tel := chain_product g M L step
  have nonzero : 0 < ∏ i∈range (L+1),g i := prod_pos fun i hi =>
    positive i (by have := mem_range.mp hi; omega)
  change u*F*(∏ i∈range L,M i)*(1+g L)*(∏ p∈U,(1+p)) = 2*b*s*(∏ p∈U,p)
  apply Nat.eq_of_mul_eq_mul_right nonzero
  rw [split (fun p => 1+p),split (fun p => p)] at balance
  rw [entry,prod_range_succ (f:=fun i => 1+g i) (n:=L)] at balance
  linear_combination balance - u*(∏ p∈U,(1+p))*F*(1+g L)*tel

theorem cofactor_divides {s t a c h : ℕ} (prime : s.Prime) (odd : t.Coprime 2)
    (supply : t∣1+s) (residual : t∣2*(2^a*c)*s*h) : t∣c*h := by
  have cop : t.Coprime s := (prime.coprime_iff_not_dvd.mpr (fun ht =>
    prime.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl s)).mpr (ht.trans supply)))).symm
  have remove := (odd.pow_right (a+1)).mul_right cop
  apply remove.dvd_of_dvd_mul_left
  convert residual using 1
  rw [pow_succ]
  ring

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro core outer c odd heavy
  obtain ⟨A,first⟩ := core c odd heavy
  obtain ⟨B,second⟩ := outer c odd heavy
  refine ⟨max A B,?_⟩
  intro a S b u ha hs inside prime balance L g M member chain large maximal origin
  obtain ⟨s,smem,r,rp,rtwo,_,_,mult⟩ := origin
  have primeNode (i : ℕ) (hi : i≤L) := (prime _ (member i hi)).1
  have above : g 0<s := by
    have mp := Nat.le_of_dvd (by omega : 0<1+s) mult
    have twice := Nat.mul_le_mul_left (g 0) rp.two_le
    have := (primeNode 0 (by omega)).two_le
    omega
  obtain ⟨k,hk⟩ := mult
  let z := r*k
  let v := z.factorization 2
  let t := ordCompl[2] z
  have zpos : z≠0 := by
    intro zero
    have eq : 1+s=g 0*z := by rw [hk]; dsimp [z]; ring
    rw [zero,mul_zero] at eq
    omega
  have expansion : 2^v*t=z := Nat.ordProj_mul_ordCompl_eq_self z 2
  have rpart : r∣t := by
    have divides : r∣2^v*t := expansion ▸ dvd_mul_right r k
    rcases rp.dvd_mul.mp divides with bad|ok
    · exact False.elim (rtwo ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow bad)))
    · exact ok
  have tPositive : 0<t := by
    apply Nat.pos_of_ne_zero
    intro eq
    rw [eq,mul_zero] at expansion
    exact zpos expansion.symm
  have nontriv := rp.two_le.trans (Nat.le_of_dvd tPositive rpart)
  have copTwo : t.Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two zpos).symm
  have oddT : Odd t := (Nat.not_even_iff_odd.mp (fun he => Nat.not_dvd_ordCompl Nat.prime_two zpos (even_iff_two_dvd.mp he)))
  have supply : 1+s=2^v*t*g 0 := by rw [expansion]; dsimp only [z]; rw [hk]; ring
  let U := S \ insert s ((range (L+1)).image g)
  have down (i : ℕ) (hi : i<L) : g (i+1)<g i := by
    have eq := (chain i hi).2.1
    have pos := (primeNode (i+1) (by omega)).two_le
    rcases (chain i hi).2.2 with h|h <;> rw [h] at eq <;> omega
  have residual := contract_segment g M member (fun i hi => (primeNode i hi).pos)
    (fun i hi => (chain i hi).2.1) down smem above supply balance
  have dividesLeft : t∣u*(2^v*t)*(∏ i∈range L,M i)*(1+g L)*(∏ p∈U,(1+p)) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_mul_left t (2^v)) u) _) _) _
  have budget : t∣c*(∏ p∈U,p) := cofactor_divides (prime s smem).1 copTwo
    (supply ▸ dvd_mul_of_dvd_left (dvd_mul_left t (2^v)) _) (residual ▸ dividesLeft)
  by_cases fixed : t∣c
  · exact (first a S ha hs inside prime balance L g M member chain large maximal s smem v t oddT
      (by omega) supply residual fixed).trans (le_max_left ..)
  · have chooseExterior : ∃ q∈U, q∣t := by
      by_contra! miss
      have cop : t.Coprime (∏ p∈U,p) := Nat.Coprime.prod_right (fun q hq =>
        (((prime q (mem_sdiff.mp hq).1).1.coprime_iff_not_dvd.mpr (miss q hq)).symm))
      exact fixed (cop.dvd_of_dvd_mul_right budget)
    obtain ⟨q,hq,qt⟩ := chooseExterior
    have clean (j : ℕ) (hj : j∈U) : j.Prime ∧ j≠2 ∧ ¬j∣c := by
      have props := prime j (mem_sdiff.mp hj).1
      refine ⟨props.1,?_,fun dv => props.2 (dvd_mul_of_dvd_right dv _)⟩
      rintro rfl
      exact props.2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a≠0)) c)
    have square := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.support_square_not_dvd (b:=0) clean hq
    simp only [pow_zero,one_mul] at square
    exact (second a S ha hs inside prime balance L g M member chain large maximal s smem v t oddT
      (by omega) supply residual budget fixed ⟨q,hq,qt,fun dv => square (dv.trans budget)⟩).trans
      (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
