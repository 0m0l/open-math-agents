import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R1_H1_R1

-- The maximum odd support prime cannot be supplied by any successor factor.
def H1 : Prop :=
  ∀ (S : Finset ℕ) (p u : ℕ), p ∈ S → (∀ q ∈ S, q.Prime ∧ 3 ≤ q ∧ q ≤ p) →
    p ∣ u * (∏ q ∈ S, (1+q)) → p ∣ u

-- Strip the largest support prime using a divisor of the known core product.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      4 ∣ a ∧ 5 ≤ a ∧ ∃ p ∈ u.divisors, p.Prime ∧ ¬p ∣ b ∧
        ∃ T : Finset ℕ, 3 ≤ T.card ∧ (∀ q ∈ T, q.Prime ∧ ¬q ∣ b ∧ 3 ≤ q ∧ q < p) ∧
          (u/p)*(1+p)*(∏ q ∈ T, (1+q)) = (2*b)*(∏ q ∈ T, q)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R1.H1 := by
  intro hmax hfinite c hc hfac
  apply (hfinite c hc hfac).subset
  intro a ha
  let b := 2^a*c
  let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
  obtain ⟨h4,h5,S,hcard,hbounds,hpr,heq⟩ := ha
  change u * (∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S,q) at heq
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  let p := S.max' hn
  have hp : p ∈ S := S.max'_mem hn
  have hle (q) (hq : q ∈ S) : q ≤ p := S.le_max' q hq
  have hd : p ∣ u := by
    apply hmax S p u hp (fun q hq => ⟨(hpr q hq).1,(Finset.mem_Icc.mp (hbounds hq)).1,hle q hq⟩)
    rw [heq, ← Finset.mul_prod_erase S (fun q : ℕ => q) hp]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hu : 0 < u := Finset.prod_pos fun _ _ => by omega
  refine ⟨h4,h5,p,Nat.mem_divisors.mpr ⟨hd,hu.ne'⟩,(hpr p hp).1,(hpr p hp).2,
    S.erase p,?_,?_,?_⟩
  · rw [Finset.card_erase_of_mem hp]
    omega
  · intro q hq
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hq
    exact ⟨(hpr q hm).1,(hpr q hm).2,(Finset.mem_Icc.mp (hbounds hm)).1,lt_of_le_of_ne (hle q hm) hne⟩
  · rw [← Finset.mul_prod_erase S (fun q : ℕ => 1+q) hp,
        ← Finset.mul_prod_erase S (fun q : ℕ => q) hp] at heq
    apply Nat.eq_of_mul_eq_mul_left (hpr p hp).1.pos
    change p * (u/p*(1+p)*_) = p * ((2*b)*_)
    calc
      _ = (u/p*p)*((1+p)*(∏ q ∈ S.erase p,(1+q))) := by ring
      _ = _ := by rw [Nat.div_mul_cancel hd, heq]; ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R1_H1_R1
