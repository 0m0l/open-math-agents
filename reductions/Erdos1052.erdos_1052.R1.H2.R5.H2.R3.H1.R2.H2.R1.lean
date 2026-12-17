import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2

/-! Separate the linear factors from higher prime powers. For the latter, a fixed
exponent class gives a fixed polynomial congruence modulo the receiving prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, ∃ C : ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    q ∈ n.primeFactors → q ≠ 2 → 2 ≤ n.factorization q →
      (n.primeFactors.filter (fun r => n.factorization r = 1 ∧ q ∣ 1 + r)).card ≤ C

def H2 : Prop :=
  ∀ q j : ℕ, ∃ C : ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    q ∈ n.primeFactors → q ≠ 2 → 2 ≤ n.factorization q →
      (n.primeFactors.filter (fun r => 2 ≤ n.factorization r ∧
        n.factorization r % (q - 1) = j ∧ q ∣ 1 + r ^ j)).card ≤ C

private lemma reduce_power {q r e : ℕ} (hq : q.Prime) (hr : r.Coprime q) :
    r ^ e ≡ r ^ (e % (q - 1)) [MOD q] := by
  have h := (Nat.ModEq.pow_card_sub_one_eq_one hq hr).pow (e / (q - 1))
  calc
    r ^ e = r ^ (e % (q - 1)) * (r ^ (q - 1)) ^ (e / (q - 1)) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ r ^ (e % (q - 1)) * 1 ^ (e / (q - 1)) [MOD q] := Nat.ModEq.mul_left _ h
    _ = _ := by simp

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2.H2 := by
  classical
  intro hLinear hHigher q
  obtain ⟨A, hA⟩ := hLinear q
  choose B hb using hHigher q
  let J := Finset.range (q - 1)
  refine ⟨A + ∑ j ∈ J, B j, ?_⟩
  intro n p c hn hs hp hp2 hmin he hc hq hq2 hv
  let L := n.primeFactors.filter (fun r => n.factorization r = 1 ∧ q ∣ 1 + r)
  let T := fun j : ℕ => n.primeFactors.filter (fun r => 2 ≤ n.factorization r ∧
    n.factorization r % (q - 1) = j ∧ q ∣ 1 + r ^ j)
  have prime := Nat.prime_of_mem_primeFactors hq
  have modulus : 0 < q - 1 := by have := prime.two_le; omega
  have cover : n.primeFactors.filter (fun r => q ∣ 1 + r ^ n.factorization r) ⊆
      L ∪ J.biUnion T := by
    intro r hr
    obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hr
    have enz : n.factorization r ≠ 0 := Finsupp.mem_support_iff.mp hr
    apply Finset.mem_union.mpr
    by_cases e : n.factorization r = 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨hr, e, by simpa [e] using hd⟩)
    · have ne : r ≠ q := by
        rintro rfl
        have hpow : r ∣ r ^ n.factorization r := dvd_pow_self _ enz
        have hone : r ∣ 1 := (Nat.dvd_add_iff_left hpow).mpr hd
        exact prime.not_dvd_one hone
      have cop := (Nat.prime_of_mem_primeFactors hr).coprime_iff_not_dvd.mpr
        (fun h => ne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) prime).mp h))
      have eqv := (reduce_power prime cop (e := n.factorization r)).add_left 1
      exact Or.inr (Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (Nat.mod_lt _ modulus),
        Finset.mem_filter.mpr ⟨hr, by omega, rfl, (eqv.dvd_iff (dvd_refl q)).mp hd⟩⟩)
  calc
    _ ≤ (L ∪ J.biUnion T).card := Finset.card_le_card cover
    _ ≤ L.card + (J.biUnion T).card := Finset.card_union_le _ _
    _ ≤ A + ∑ j ∈ J, B j := Nat.add_le_add
      (hA n p c hn hs hp hp2 hmin he hc hq hq2 hv)
      ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun j _ =>
        hb j n p c hn hs hp hp2 hmin he hc hq hq2 hv))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2_H2_R1
