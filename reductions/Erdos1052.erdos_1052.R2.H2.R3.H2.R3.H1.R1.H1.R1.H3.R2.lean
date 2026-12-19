import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1

/-!
The even-valuation long shifts and the binary seed share the fixed core's
modulo-three factor budget. For odd exponents this also bounds the total
multiplicity of prime factors that are not one modulo three. Thus odd
exponents with bounded residue-one part and bounded other prime bases
contribute a bounded number of heads regardless of shift parity.

Related work includes @Pixelstorm44's exponent layers for the core 3^11,
@stubbi's seed-residue bounds, and the joint seed/core weights in the
sibling reduction R2.H2.R3.H1.R3.H1.R2.H3.R2. The short shapes are present
in the parent reduction and in the earlier R1 split.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H3_R2
open Finset

private lemma list_bound (B : ℕ) (L : List ℕ)
    (h : ∀ p ∈ L, p % 3 ≠ 1 → p ≤ B) :
    L.prod ≤ (L.filter (fun p => p%3 == 1)).prod *
      B^(L.filter (fun p => p%3 != 1)).length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    by_cases hp : p%3 = 1
    · simpa [hp, Nat.mul_assoc] using Nat.mul_le_mul_left p ht
    · simpa [hp,pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
        Nat.mul_le_mul (h p List.mem_cons_self hp) ht

/-- Each even head, each charged factor of the seed and each charged factor
of the fixed components use a unit of the same supply. -/
def H1 : Prop :=
  ∀ {a c : ℕ} {S : Finset ℕ}, 0 < a → Odd c →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c) →
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) * (∏ p ∈ S, (1+p)) =
      2*(2^a*c)*(∏ p ∈ S, p) →
    let w (n : ℕ) := (n.primeFactorsList.filter (fun p => p%3 != 1)).length
    let v := ordCompl[2] (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
    (if Odd a then w a else 0) + 1 ≤ w (2^a+1) ∧
    w (2^a+1) + w v +
      (S.filter (fun p => p % 3 = 1 ∧ (∃ x ∈ S, ordCompl[2] (1+x) = p) ∧
        ∃ q ∈ S, ordCompl[2] (1+q) ∈ S ∧ 32 ∣ 1+q ∧ q % 3 = 1 ∧
          (1+p = 2*q ∨ 1+p = 8*q) ∧ Even ((1+q).factorization 2))).card ≤ w c + (if 3 ∈ S then 1 else 0)

/-- Only odd long shifts remain. For odd exponents, either the product of
residue-one factors or some other prime base exceeds the chosen cutoff. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B K : ℕ, 0 < B ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let w (n : ℕ) := (n.primeFactorsList.filter (fun p => p%3 != 1)).length
      let v := ordCompl[2] (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
      ¬(Odd a ∧ (a.primeFactorsList.filter (fun p => p%3 == 1)).prod ≤ B ∧
        ∀ p ∈ a.primeFactorsList, p % 3 ≠ 1 → p ≤ B) → (if Odd a then w a else 0) + 1 ≤ w (2^a+1) →
      w (2^a+1) + w v ≤ w c + (if 3 ∈ S then 1 else 0) →
      (S.filter (fun p => p % 3 = 1 ∧ (∃ x ∈ S, ordCompl[2] (1+x) = p) ∧
        ∃ q ∈ S, ordCompl[2] (1+q) ∈ S ∧ 32 ∣ 1+q ∧ q % 3 = 1 ∧
          (1+p = 2*q ∨ 1+p = 8*q) ∧ Odd ((1+q).factorization 2))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1.H3 := by
  intro budget residual c hc hpower
  obtain ⟨B,K,hB,hard⟩ := residual c hc hpower
  let weight (n : ℕ) := (n.primeFactorsList.filter (fun p => p%3 != 1)).length
  let coreWeight (c : ℕ) := weight (ordCompl[2] (∏ p ∈ c.primeFactors, (1+p^c.factorization p)))
  let exponentCost (a : ℕ) := if Odd a then weight a else 0
  let smallOdd (B a : ℕ) := (Odd a ∧ (a.primeFactorsList.filter (fun p => p%3 == 1)).prod ≤ B ∧
        ∀ p ∈ a.primeFactorsList, p % 3 ≠ 1 → p ≤ B)
  let A := B * B^(weight c)
  let U (j : ℕ) := ∏ p ∈ (2^j*c).primeFactors, (1+p^(2^j*c).factorization p)
  let M := (Finset.range (A+1)).sup U
  refine ⟨max M (weight c+K), ?_⟩
  intro a S b u ha hcard hI hp bal
  obtain ⟨seed,cost⟩ := budget (by omega : 0 < a) hc hp bal
  change exponentCost a + 1 ≤ weight (2^a+1) at seed
  let E := S.filter (fun p => p % 3 = 1 ∧ (∃ x ∈ S, ordCompl[2] (1+x) = p) ∧
        ∃ q ∈ S, ordCompl[2] (1+q) ∈ S ∧ 32 ∣ 1+q ∧ q % 3 = 1 ∧
          (1+p = 2*q ∨ 1+p = 8*q) ∧ Even ((1+q).factorization 2))
  change weight (2^a+1) + coreWeight c + E.card ≤ weight c + (if 3 ∈ S then 1 else 0) at cost
  have seedCore := (Nat.le_add_right (weight (2^a+1) + coreWeight c) E.card).trans cost
  by_cases small : smallOdd B a
  · obtain ⟨odd,good,bases⟩ := small
    have cap : weight a ≤ weight c := by
      simp only [exponentCost, if_pos odd] at seed
      split_ifs at cost <;> omega
    have bound := list_bound B a.primeFactorsList bases
    rw [Nat.prod_primeFactorsList odd.pos.ne'] at bound
    have amax : a ≤ A := bound.trans (Nat.mul_le_mul good (Nat.pow_le_pow_right hB cap))
    have umax : u ≤ M := Finset.le_sup (f:=U) (Finset.mem_range.mpr (by omega : a < A+1))
    have count := Finset.card_le_card hI
    rw [Nat.card_Icc] at count
    exact Finset.card_filter_le .. |>.trans ((show S.card ≤ M by omega).trans (le_max_left ..))
  · let O := S.filter (fun p => p % 3 = 1 ∧ (∃ x ∈ S, ordCompl[2] (1+x) = p) ∧
        ∃ q ∈ S, ordCompl[2] (1+q) ∈ S ∧ 32 ∣ 1+q ∧ q % 3 = 1 ∧
          (1+p = 2*q ∨ 1+p = 8*q) ∧ Odd ((1+q).factorization 2))
    have ce : E.card ≤ weight c := by
      split_ifs at cost <;> omega
    have co : O.card ≤ K := hard a S ha hcard hI hp bal small seed seedCore
    apply le_trans _ (le_max_right M (weight c+K))
    apply le_trans _ (Nat.add_le_add ce co)
    apply le_trans _ (Finset.card_union_le E O)
    apply Finset.card_le_card
    intro p hs
    obtain ⟨ps,p3,x,q,qs,rs,q32,q3,shape⟩ := Finset.mem_filter.mp hs
    rcases Nat.even_or_odd ((1+q).factorization 2) with even | odd
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨ps,p3,x,q,qs,rs,q32,q3,shape,even⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨ps,p3,x,q,qs,rs,q32,q3,shape,odd⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H3_R2

