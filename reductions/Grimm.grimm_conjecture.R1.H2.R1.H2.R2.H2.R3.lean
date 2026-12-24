import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2

/-!
# Excluding a dense family of large prime divisors in a Grimm obstruction

The first hypothesis is a finite width bound for a set of rows of uniform
large-prime degree. Its separate proof counts short ordered progression
triples, then bounds fixed-ratio triples by weighted residue collisions.
The second hypothesis retains the existing Hall data and asks only about
families that pass the width bound for every choice of selected rows and
prime set. The extra width bound is independent of the starting value.
-/

namespace OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R3

/-- A finite bound for the diameter of uniformly high-degree rows. -/
def H1 : Prop :=
  ∀ (G P : Finset ℕ) (n k L D : ℕ),
    0 < n → (∀ x ∈ G, n ≤ x ∧ x ≤ n + k) →
    (∀ p ∈ P, p.Prime ∧ L ≤ p ∧ p ≤ k) → k < L * L →
    0 < D → D ≤ G.card → P.card ≤ 4 * G.card →
    (∀ x ∈ G, D ≤ (P.filter fun p => p ∣ x).card) →
    G.card * D ^ 5 ≤ 4000000000 * k ^ 2

/-- The remaining minimal Hall obstruction must pass the degree bound on
every subset of its rows. -/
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
      (∀ G : Finset ℕ, G ⊆ T.image (fun i : Fin k => n + i.val) →
        ∀ (P : Finset ℕ) (L D : ℕ),
          (∀ p ∈ P, p.Prime ∧ L ≤ p ∧ p ≤ k) → k < L * L →
          0 < D → D ≤ G.card → P.card ≤ 4 * G.card →
          (∀ x ∈ G, D ≤ (P.filter fun p => p ∣ x).card) →
          G.card * D ^ 5 ≤ 4000000000 * k ^ 2) →
      T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2.H2 := by
  intro bound remaining n k hn hk hL hcomp T hsmooth hpow hdef hproper hrepeat hr hmatch
  apply remaining n k hn hk hL hcomp T hsmooth hpow hdef hproper hrepeat hr hmatch
  intro G hG P L D hP hkL hD hDN hPcard hdegree
  apply bound G P n k L D (by omega) _ hP hkL hD hDN hPcard hdegree
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hG hx)
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left i.isLt.le _⟩

end OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R3
