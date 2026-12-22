import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2

/-!
# The exterior rows in the first deficient prefix of a composite interval

The initial deficient family may omit most of the interval. The first step
chooses the earliest right endpoint among *all* deficient subfamilies and
extracts a minimal one ending there. Every collection of exterior rows in
that prefix has at least its own cardinality of neighbours outside the core.
Consequently no exterior row is supported entirely on the core primes.

The second step retains the original run length and initial value, but
asks about only these prefix obstructions. Their new arithmetic bounds are
reconstructed from the merged Grimm Hall and prime-power results.
-/

namespace OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R5

/-- A deficient family forces a prefix with a minimal obstruction and
a full exterior Hall condition. -/
def H1 : Prop :=
  ∀ (k : ℕ) (F : Fin k → Finset ℕ) (T : Finset (Fin k)),
    (T.biUnion F).card < T.card →
    ∃ (b : Fin k) (J : Finset (Fin k)), b ∈ J ∧ (∀ i ∈ J, i ≤ b) ∧
      (J.biUnion F).card + 1 = J.card ∧
      (∀ W ⊂ J, W.card ≤ (W.biUnion F).card) ∧
      (∀ p ∈ J.biUnion F, ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ p ∈ F i ∧ p ∈ F j) ∧
      ∀ E : Finset (Fin k), (∀ i ∈ E, i ≤ b ∧ i ∉ J) →
        E.card ≤ (E.biUnion F \ J.biUnion F).card

/-- The first obstructing prefix, with all its exterior rows accounted for. -/
def H2 : Prop :=
  ∀ n k : ℕ, 10000 < n → 30 ≤ k → n ≤ (Finset.Ico 1 k).lcm id →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ T : Finset (Fin k), (∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k) →
      n ≤ (k - 1) ^ (T.card - 1) →
      (T.biUnion fun i => (n + i).primeFactors).card + 1 = T.card →
      (∀ U ⊂ T, U.card ≤ (U.biUnion fun i => (n + i).primeFactors).card) →
      (∀ p ∈ T.biUnion (fun i => (n + i).primeFactors),
        ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
          p ∈ (n + i).primeFactors ∧ p ∈ (n + j).primeFactors) →
      3 ≤ T.card →
      (∃ m : ↥T, ∃ f : ↥((n + (m.val : ℕ)).primeFactors) → ↥T,
        Function.Injective f ∧ (∀ p, f p ≠ m) ∧
          ∀ p : ↥((n + (m.val : ℕ)).primeFactors),
            p.val ^ (n + (m.val : ℕ)).factorization p.val ∣
              Nat.dist (m.val : ℕ) ((f p).val : ℕ)) →
      ∀ b : Fin k, b ∈ T → (∀ i ∈ T, i ≤ b) →
      (∀ E : Finset (Fin k), (∀ i ∈ E, i ≤ b ∧ i ∉ T) →
        E.card ≤ ((E.biUnion fun i => (n + i).primeFactors) \
          (T.biUnion fun i => (n + i).primeFactors)).card) →
      (∀ i : Fin k, i ≤ b →
        ((n + i).primeFactors ⊆ T.biUnion (fun j => (n + j).primeFactors) ↔ i ∈ T)) →
      T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

open OMA.R_Grimm_grimm_conjecture_R1_H2_R1

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2.H2 := by
  intro extract restricted n k hn hk hlcm hcomp T _ _ hdef _ _ _ _
  let F (i : Fin k) := (n + i.val).primeFactors
  have hbad : (T.biUnion F).card < T.card := by
    change (T.biUnion F).card + 1 = T.card at hdef
    omega
  obtain ⟨b, J, hb, hle, hsize, hproper, hrec, hext⟩ := extract k F T hbad
  have hz (i : Fin k) : n + i.val ≠ 0 := by omega
  have hsmooth (i : Fin k) (hi : i ∈ J) (p : ℕ) (hp : p.Prime)
      (hd : p ∣ n + i.val) : p < k := by
    have hpin : p ∈ J.biUnion F :=
      Finset.mem_biUnion.mpr ⟨i, hi, Nat.mem_primeFactors.mpr ⟨hp, hd, hz i⟩⟩
    obtain ⟨u, _, v, _, huv, hpu, hpv⟩ := hrec p hpin
    exact lt_of_dvd_of_dvd (n := n) huv (Nat.dvd_of_mem_primeFactors hpu)
      (Nat.dvd_of_mem_primeFactors hpv)
  have hbadJ : (J.biUnion F).card < J.card := by omega
  obtain ⟨m, hm, hsm⟩ := exists_member_small_powers hz J hbadJ
  have hsub : F m ⊆ J.biUnion F := Finset.subset_biUnion_of_mem F hm
  have hpow : n ≤ (k - 1) ^ (J.card - 1) := by
    have hf := Finset.card_le_card hsub
    exact (Nat.le_add_right n m.val).trans ((le_pow_of_small_powers (hz m) hsm).trans
      (Nat.pow_le_pow_right (by omega) (show (F m).card ≤ J.card - 1 by omega)))
  have hcard := OMA.GrimmHallCore.three_le_card_of_small_power_bound (by omega : 2 ≤ n)
    (fun i : Fin k => (hcomp i).2) hpow
  have hoff := OMA.GrimmCouncil.exists_distinct_offset_witnesses (n := n) J hsize hproper
  have hclosed (i : Fin k) (hi : i ≤ b) : F i ⊆ J.biUnion F ↔ i ∈ J := by
    refine ⟨fun h => ?_, fun h => Finset.subset_biUnion_of_mem F h⟩
    by_contra hnot
    have hcardE := hext {i} (by simpa using And.intro hi hnot)
    simp only [Finset.card_singleton, Finset.singleton_biUnion,
      Finset.sdiff_eq_empty_iff_subset.mpr h, Finset.card_empty] at hcardE
    omega
  exact (hbadJ.not_ge (restricted n k hn hk hlcm hcomp J hsmooth hpow
    hsize hproper hrec hcard hoff b hb hle hext hclosed)).elim

end OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R5
