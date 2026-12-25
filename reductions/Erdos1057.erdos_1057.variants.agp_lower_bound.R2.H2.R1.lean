import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R2

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R2_H2_R1

/-- Prime supply and short product-one threshold. The binomial surplus pays for
all possible discarded sets of fewer than r primes. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    ∃ (P : Finset ℕ) (L r t : ℕ),
      (∀ p ∈ P, Nat.Prime p ∧ p - 1 ∣ L) ∧
      r < t ∧
      (∀ S : Finset ℕ, S ⊆ P → S.card ≤ t → (∏ p ∈ S, p) ≤ m) ∧
      (∀ S : Finset ℕ, S ⊆ P → r ≤ S.card →
        ∃ T : Finset ℕ, T ⊆ S ∧ T.Nonempty ∧ (∏ p ∈ T, p) ≡ 1 [MOD L]) ∧
      (m + 1)^2 * (P.powerset.filter (fun D => D.card < r)).card^7 <
        (P.card.choose t)^7

/-- Greedy extraction. Repeatedly remove a nonempty product-one block and
take the union of the removed blocks. -/
def H2 : Prop :=
  ∀ (L r : ℕ) (S : Finset ℕ),
    (∀ A : Finset ℕ, A ⊆ S → r ≤ A.card →
      ∃ B : Finset ℕ, B ⊆ A ∧ B.Nonempty ∧ (∏ p ∈ B, p) ≡ 1 [MOD L]) →
    ∃ T : Finset ℕ, T ⊆ S ∧ (S \ T).card < r ∧ (∏ p ∈ T, p) ≡ 1 [MOD L]

/-- Sufficiency in Korselt's criterion for products of distinct primes. -/
def H3 : Prop :=
  ∀ (T : Finset ℕ) (L : ℕ), 2 ≤ T.card →
    (∀ p ∈ T, Nat.Prime p ∧ p - 1 ∣ L) →
    (∏ p ∈ T, p) ≡ 1 [MOD L] → IsCarmichael (∏ p ∈ T, p)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R2.H2 := by
  classical
  rintro ⟨N, hN⟩ extract korselt
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨P, L, r, t, hp, hrt, hsize, hblock, hcount⟩ := hN m hm
  let D := P.powerset.filter (fun A => A.card < r)
  let C := {n : ℕ | IsCarmichael n ∧ n ≤ m}
  have hc : C.Finite := (Set.finite_Iic m).subset fun _ h => h.2
  have hex : ∀ S : Finset ℕ, S ⊆ P →
      ∃ T : Finset ℕ, T ⊆ S ∧ (S \ T).card < r ∧ (∏ p ∈ T, p) ≡ 1 [MOD L] :=
    fun S hs => extract L r S fun A ha => hblock A (ha.trans hs)
  choose! T ht using hex
  -- The product recovers the retained primes by unique factorization.
  let f := fun S : Finset ℕ => ((∏ p ∈ T S, p), S \ T S)
  have recover : ∀ S : Finset ℕ, S ⊆ P → (f S).2 ∪ (f S).1.primeFactors = S := by
    intro S hs
    have h := (ht S hs).1
    dsimp [f]
    rw [Nat.primeFactors_prod (fun p hmem => (hp p (hs (h hmem))).1)]
    exact Finset.sdiff_union_of_subset h
  have bound : P.card.choose t ≤ C.ncard * D.card := by
    rw [← Finset.card_powersetCard, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset D,
      ← Set.ncard_prod]
    apply Set.ncard_le_ncard_of_injOn f _ _ (hc.prod D.finite_toSet)
    · intro S hS
      obtain ⟨hs, he⟩ := Finset.mem_powersetCard.mp hS
      obtain ⟨hsub, hd, hmod⟩ := ht S hs
      have hle := Finset.card_le_card hsub
      have htwo : 2 ≤ (T S).card := by
        rw [Finset.card_sdiff_of_subset hsub] at hd
        omega
      exact ⟨⟨korselt (T S) L htwo (fun p h => hp p (hs (hsub h))) hmod,
        hsize _ (hsub.trans hs) (hle.trans he.le)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hs), hd⟩⟩
    · intro S hS U hU eq
      have a := recover S (Finset.mem_powersetCard.mp hS).1
      rw [eq, recover U (Finset.mem_powersetCard.mp hU).1] at a
      exact a.symm
  by_contra! h
  apply (not_le_of_gt hcount)
  calc
    _ ≤ (C.ncard * D.card)^7 := Nat.pow_le_pow_left bound _
    _ = C.ncard^7 * D.card^7 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ h

end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R2_H2_R1
