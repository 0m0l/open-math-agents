import OMAReductions.R_oeis_a282349_R1_H2_R1
import Mathlib

/-!
Pollock's conjecture, via three symmetric pairs (compare Brady,
arXiv:1509.04316). H1 represents the family by Legendre's theorem.
H2 concerns the complement for all centers, including non-dyadic ones.

The quantitative payoff is uniform: for N ≥ 896, more than N/90
different integers up to N are seven-term sums. At center 4q, q a
power of two, vary the seventh index below 8q and take five good
classes modulo eight for the three-square parameter. The odd
divided difference of 3 times the octahedral polynomial prevents
collisions. This gives effective coverage even at small scales.
-/
namespace OMA.R_oeis_a282349_R1_H2_R1_H2_R1
open OMA.S_oeis_a282349

def H1 : Prop :=
  ∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
    ∃ k : Fin 7 → ℕ, 6*octahedral a + octahedral t + 4*a*r = ∑ i, octahedral (k i)

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n →
    (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      n ≠ 6*octahedral a + octahedral t + 4*a*r) →
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i)

theorem scale (t : ℕ) : 3 * octahedral t = t * (2*t^2+1) := by
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  generalize (t : ZMod 3) = x
  fin_cases x <;> decide

private theorem ordered {a t u r s k : ℕ} (h : 4*a = 2^k)
    (hu : u < 4*a) (le : t ≤ u)
    (e : octahedral t + 4*a*r = octahedral u + 4*a*s) : t = u := by
  let c := 2*(u^2+u*t+t^2)+1
  have hc : Odd c := ⟨_,rfl⟩
  have d : 2^k ∣ (u-t)*c := by
    rw [← h, Nat.sub_mul]
    have eq : u*c + 4*a*(3*s) = t*c + 4*a*(3*r) := by
      unfold c
      nlinarith only [scale u, scale t, e]
    rw [show u*c-t*c = 4*a*(3*r)-4*a*(3*s) by omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have dvd : 2^k ∣ u-t := (hc.coprime_two_left.pow_left k).dvd_of_dvd_mul_right d
  by_contra ne
  have := Nat.le_of_dvd (by omega : 0 < u-t) dvd
  omega

private theorem block (family : H1) (q k N : ℕ) (hq : q = 2^k)
    (bound : 896*q^3 ≤ N) :
    ∃ S : Finset ℕ, 80*q^3 = S.card ∧
      ∀ n ∈ S, n ≤ N ∧ ∃ x : Fin 7 → ℕ, n = ∑ i, octahedral (x i) := by
  let A := Fin (8*q) × Fin (2*q^2) × Fin 5
  let R (p : A) : ℕ := 8*p.2.1.val + (if p.2.2.val < 3 then p.2.2.val+1 else p.2.2.val+2)
  let F (p : A) := 6*octahedral (4*q) + octahedral p.1.val + 4*(4*q)*R p
  have hq' : 0 < q := by rw [hq]; positivity
  have inj : Function.Injective F := by
    intro p b h
    have e : octahedral p.1.val + 4*(4*q)*R p = octahedral b.1.val + 4*(4*q)*R b := by
      unfold F at h
      omega
    have hk : 4*(4*q) = 2^(k+4) := by rw [hq,pow_add]; ring
    have ht : p.1.val = b.1.val := by
      rcases le_total p.1.val b.1.val with l | l
      · exact ordered hk (by omega) l e
      · exact (ordered hk (by omega) l e.symm).symm
    rw [ht] at e
    have hr : R p = R b := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 4*(4*q))
      (Nat.add_left_cancel e)
    unfold R at hr
    refine Prod.ext (Fin.ext ht) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
      split_ifs at hr <;> omega
  refine ⟨Finset.univ.image F, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ]
    simp only [A,Fintype.card_prod,Fintype.card_fin]
    ring
  intro n hn
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hn
  have hr : R p ≤ (4*q)^2 := by
    rw [mul_pow]
    unfold R
    split <;> omega
  refine ⟨?_, family _ _ _ hr (by unfold R; split <;> omega) (by unfold R; split <;> omega)⟩
  apply le_trans _ bound
  have ht : p.1.val ≤ 8*q := p.1.isLt.le
  have ht' := Nat.pow_le_pow_left ht 3
  have hq3 : q ≤ q^3 := Nat.le_self_pow (by decide : 3 ≠ 0) q
  unfold F
  nlinarith only [scale (4*q),scale p.1.val,ht,ht',hq3,Nat.mul_le_mul_left q hr]

theorem coverage (family : H1) (N : ℕ) (hN : 896 ≤ N) :
    ∃ S : Finset ℕ, N < 90*S.card ∧
      ∀ n ∈ S, n ≤ N ∧ ∃ x : Fin 7 → ℕ, n = ∑ i, octahedral (x i) := by
  let k := Nat.log 8 (N/896)
  have lo : 8^k ≤ N/896 := Nat.pow_log_le_self _ (by omega)
  have hi : N/896 < 8^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have eq : 8^k = (2^k)^3 := by rw [← pow_mul, mul_comm, pow_mul]; rfl
  rw [pow_succ,eq] at hi
  rw [eq] at lo
  obtain ⟨S,hS,h⟩ := block family (2^k) k N rfl (by omega)
  exact ⟨S,by omega,h⟩

theorem main : H1 → H2 → OMA.R_oeis_a282349_R1_H2_R1.H2 := by
  intro family rest n hn
  by_cases h : ∃ a t r : ℕ, r ≤ a^2 ∧ r % 4 ≠ 0 ∧ r % 8 ≠ 7 ∧
      n = 6*octahedral a + octahedral t + 4*a*r
  · obtain ⟨a,t,r,hr,h4,h8,rfl⟩ := h
    exact family a t r hr h4 h8
  · exact rest n hn fun a t r hr h4 h8 e => h ⟨a,t,r,hr,h4,h8,e⟩

end OMA.R_oeis_a282349_R1_H2_R1_H2_R1
