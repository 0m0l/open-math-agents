import OMAReductions.R_oeis_a334353_R1

/-!
Partition a set of primes with sparse complement into finite blocks.
Within each block, products with multiplicities can be replaced by
subset products modulo rational powers. The index assertion only
needs to give a relation with unrestricted nonnegative multiplicities.
-/

namespace OMA.R_oeis_a334353_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ F : ℕ → Finset ℕ,
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
    (∀ i : ℕ, ∀ f : ℕ → ℕ, ∃ S : Finset ℕ, S ⊆ F i ∧ ∃ u v : ℕ, 0 < v ∧
      (∏ p ∈ F i, (p+1)^(f p)) * u^k = (∏ p ∈ S, (p+1)) * v^k) →
    ∀ (J : Finset ℕ) (f : ℕ → ℕ) (a t : ℕ),
      a * (∏ i ∈ J, ∏ p ∈ F i, (p+1)^(f p)) = t^k →
      ∃ S : Finset ℕ, S ⊆ J.biUnion F ∧ ∃ b : ℕ, a * (∏ p ∈ S, (p+1)) = b^k

def H2 : Prop :=
  ∀ k B : ℕ, 0 < k → ∃ F : ℕ → Finset ℕ,
    (∀ i, ∀ p ∈ F i, p.Prime ∧ B < p) ∧
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
    (∀ i : ℕ, ∀ f : ℕ → ℕ, ∃ S : Finset ℕ, S ⊆ F i ∧ ∃ u v : ℕ, 0 < v ∧
      (∏ p ∈ F i, (p+1)^(f p)) * u^k = (∏ p ∈ S, (p+1)) * v^k) ∧
    (∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((@Finset.filter ℕ (fun p => p.Prime ∧ ∀ i, p ∉ F i) (fun _ => Classical.propDecidable _) (Finset.range X)).card)^2 *
        (Nat.log 2 X)^3 ≤ X^2)

def H3 : Prop :=
  ∀ k r B : ℕ, 0 < k → 0 < r → ∀ F : ℕ → Finset ℕ,
    (∀ i, ∀ p ∈ F i, p.Prime ∧ B < p) →
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
    (∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((@Finset.filter ℕ (fun p => p.Prime ∧ ∀ i, p ∉ F i) (fun _ => Classical.propDecidable _) (Finset.range X)).card)^2 *
        (Nat.log 2 X)^3 ≤ X^2) →
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 4 ∧ ∃ (J : Finset ℕ) (f : ℕ → ℕ) (t : ℕ),
      r^d * (∏ i ∈ J, ∏ p ∈ F i, (p+1)^(f p)) = t^k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a334353_R1.H2 := by
  intro merge blocks index k r hk hr B
  obtain ⟨F,primes,sep,rep,few⟩ := blocks k B hk
  obtain ⟨d,hd,le,J,f,t,eq⟩ := index k r B hk hr F primes sep few
  obtain ⟨S,sub,b,he⟩ := merge k hk F sep rep J f (r^d) t eq
  refine ⟨d,hd,le,S,?_,b,he⟩
  intro p hp
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (sub hp)
  exact primes i p hi

end OMA.R_oeis_a334353_R1_H2_R1
