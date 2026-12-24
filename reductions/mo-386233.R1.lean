import OMAStatements.S_mo_386233

-- Reduction mo-386233.R1 of Orders of finite 2-simple groups
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1: pure arithmetic (open): arbitrarily many distinct factorizations N = a*b with a, b orders
--     of simple groups available in Mathlib (primes, n!/2 for n >= 5, |PSL(2,q)| for q >= 4).
-- H2: the classical order formula |PSL(2,F_q)| = q(q^2-1)/gcd(2,q-1).
-- H3: S x T = S' x T' for finite simple S, T, S', T' forces {|S|,|T|} = {|S'|,|T'|}.

namespace OMA.R_mo_386233_R1

open scoped Nat

/-- Arithmetic core: for every `k` there are `k` pairwise distinct unordered factorizations
`N = a * b` where each factor is a prime, `n!/2` with `n ≥ 5`, or `q(q^2-1)/gcd(2,q-1)` for a
prime power `q ≥ 4`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ (N : ℕ) (a b : Fin k → ℕ),
    (∀ i, a i * b i = N ∧
      (∀ x ∈ ({a i, b i} : Finset ℕ), x.Prime ∨ (∃ n : ℕ, 5 ≤ n ∧ x = n ! / 2) ∨
        ∃ p m : ℕ, p.Prime ∧ 4 ≤ p ^ m ∧ x = p ^ m * ((p ^ m) ^ 2 - 1) / Nat.gcd 2 (p ^ m - 1))) ∧
    ∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j

/-- The order of `PSL(2, F)` for a finite field `F` with `q` elements. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Finite F],
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      Nat.card F * (Nat.card F ^ 2 - 1) / Nat.gcd 2 (Nat.card F - 1)

/-- Orders of the factors of a product of two finite simple groups are determined by the
isomorphism type of the product. -/
def H3 : Prop :=
  ∀ (S T S' T' : Type) [Group S] [Group T] [Group S'] [Group T']
    [Finite S] [Finite T] [Finite S'] [Finite T'],
    IsSimpleGroup S → IsSimpleGroup T → IsSimpleGroup S' → IsSimpleGroup T' →
      Nonempty (S × T ≃* S' × T') →
        (Nat.card S = Nat.card S' ∧ Nat.card T = Nat.card T') ∨
          (Nat.card S = Nat.card T' ∧ Nat.card T = Nat.card S')

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_386233.main := by
  intro h1 h2 h3
  have hex : ∀ x : ℕ, (x.Prime ∨ (∃ n : ℕ, 5 ≤ n ∧ x = n ! / 2) ∨
        ∃ p m : ℕ, p.Prime ∧ 4 ≤ p ^ m ∧ x = p ^ m * ((p ^ m) ^ 2 - 1) / Nat.gcd 2 (p ^ m - 1)) →
      ∃ (S : Type) (_ : Group S) (_ : Finite S), IsSimpleGroup S ∧ Nat.card S = x := by
    intro x hx
    rcases hx with hp | ⟨n, hn, rfl⟩ | ⟨p, m, hp, hpm, rfl⟩
    · haveI := Fact.mk hp
      refine ⟨Multiplicative (ZMod x), inferInstance, inferInstance, ?_, ?_⟩
      · exact isSimpleGroup_of_prime_card (p := x) (by simp)
      · simp [Nat.card_zmod]
    · refine ⟨alternatingGroup (Fin n), inferInstance, inferInstance, ?_, ?_⟩
      · exact alternatingGroup.isSimpleGroup (by simpa using hn)
      · haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
        rw [nat_card_alternatingGroup]; simp
    · haveI := Fact.mk hp
      have hm : m ≠ 0 := by
        rintro rfl; simp at hpm
      have hc : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m hm
      haveI : Finite (GaloisField p m) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
      refine ⟨Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m), inferInstance,
        ?_, ?_, ?_⟩
      · classical
        haveI := Fintype.ofFinite (GaloisField p m)
        infer_instance
      · exact Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [hc]; exact hpm)
      · rw [h2, hc]
  intro k
  obtain ⟨N, a, b, hab, hne⟩ := h1 k
  have hA : ∀ i, ∃ (S : Type) (_ : Group S) (_ : Finite S), IsSimpleGroup S ∧ Nat.card S = a i :=
    fun i => hex _ ((hab i).2 _ (by simp))
  have hB : ∀ i, ∃ (S : Type) (_ : Group S) (_ : Finite S), IsSimpleGroup S ∧ Nat.card S = b i :=
    fun i => hex _ ((hab i).2 _ (by simp))
  choose S gS fS sS cS using hA
  choose T gT fT sT cT using hB
  refine ⟨N, fun i => S i × T i, fun i => inferInstance, fun i => ⟨?_, ?_⟩, ?_⟩
  · rw [Nat.card_prod, cS, cT]; exact (hab i).1
  · exact ⟨S i, T i, gS i, gT i, fS i, fT i, sS i, sT i, ⟨MulEquiv.refl _⟩⟩
  · intro i j hij
    refine ⟨fun e => ?_⟩
    rcases h3 (S i) (T i) (S j) (T j) (sS i) (sT i) (sS j) (sT j) ⟨e⟩ with h | h
    · rw [cS, cS] at h; exact (hne i j hij).1 h.1
    · rw [cS, cT] at h; exact (hne i j hij).2 h.1

end OMA.R_mo_386233_R1
