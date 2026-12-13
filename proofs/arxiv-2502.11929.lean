import OMAStatements.S_arxiv_2502_11929

open OMA.S_arxiv_2502_11929

/-!
Proof (Lemma 4.1 and Theorem 4.2 of the paper). For primes q < p, both 3 mod 8, 2 is not a square mod p,
so the orbit of q under x ↦ x² − 1 never enters {−1, 0, 1} mod p (Function.Iterate.rec, step by grind);
hence p ∉ P(q) while p ∈ P(p), and P is injective on the infinitely many primes 3 mod 8 (Dirichlet).
-/
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_11929.main := by
  have key : ∀ p q, p.Prime ∧ p % 8 = 3 → q.Prime ∧ q % 8 = 3 → primeSet p = primeSet q → p ≤ q := by
    rintro p q ⟨hp, hp8⟩ ⟨-, hq8⟩ h
    by_contra! hqp
    obtain ⟨-, k, hk⟩ : p ∈ primeSet q := h ▸ ⟨hp, 0, dvd_rfl⟩
    have := Fact.mk hp
    have h2 : ∀ y : ZMod p, y^2 ≠ 2 := fun y h => (ZMod.exists_sq_eq_two_iff (by omega)).not.2 (by omega) ⟨y, h ▸ sq y⟩
    refine (Function.Iterate.rec (fun m : ℕ => (m : ZMod p) ≠ 0 ∧ (m : ZMod p) ≠ 1 ∧ (m : ZMod p) ≠ -1) ?_ (fun m h => ?_) k).1 ((ZMod.natCast_eq_zero_iff _ _).2 hk)
    · simp [← (ZMod.val_injective p).eq_iff, ZMod.val_natCast_of_lt hqp, ZMod.val_neg_of_ne_zero, ZMod.val_one]
      omega
    · rcases m with _ | m <;> push_cast [Nat.cast_sub (Nat.one_le_pow' _ _)] at h ⊢ <;> grind
  exact Set.infinite_of_injOn_mapsTo (fun p hp q hq h => (key p q hp hq h).antisymm (key q p hq hp h.symm)) (fun p hp => ⟨p, hp.1.two_le, rfl⟩) (Nat.infinite_setOfPred_prime_and_modEq (q := 8) (a := 3) (by decide) rfl)
