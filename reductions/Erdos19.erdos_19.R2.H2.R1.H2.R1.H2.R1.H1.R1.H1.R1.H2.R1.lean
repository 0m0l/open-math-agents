import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction `R1` of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2`

Separates the bounded-rank non-uniform residual into the medium-edge regime and
the near-projective regime.  The first branch is the specialized Faber--Harris
medium-edge theorem: for every fixed minimum rank `r`, all sufficiently wide
instances (with `n` large compared with `r^2`) are `n`-edge-colorable.  The
other two branches retain the hard near-projective core, split according to
whether a block is significantly larger than the minimum rank.
-/

section

open Finset

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-- Specialized Faber--Harris medium-edge closure.  For fixed minimum rank
`r`, if `n` is sufficiently large compared with `r^2`, every linear hypergraph
whose edge sizes lie in `[r,2r)` is `n`-edge-colorable.  This is the exact
interface needed here from the medium-sized-edge list-coloring theorem. -/
def H1 : Prop := ∃ M : ℕ, 0 < M ∧ ∀ r : ℕ, 3 ≤ r →
  ∀ (n : ℕ) (K : Finset (Finset (Fin n))), M*r*r ≤ n →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ A ∈ K, r ≤ A.card) →
    (∀ A ∈ K, A.card < 2*r) →
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Near-projective residual in which every block is close to the minimum
rank.  The extra parameter `M` is the medium-edge threshold supplied by `H1`. -/
def H2 : Prop := ∀ (M n r : ℕ) (K : Finset (Finset (Fin n))),
  n < M*r*r → (∀ A ∈ K, 2*A.card < 3*r) →
  let B := K.filter (fun A => r < A.card); let S := K.filter (fun A => A.card = r); 3 ≤ r → 2*r*r-r ≤ n → n ≤ r*((n-r)/(r-1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) → (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) → (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) → (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) → (∃ A ∈ K, r < A.card) → 2*n + 1 ≤ K.card → (∀ A ∈ K, A.card < 2*r) → (∀ b d₀ : ℕ, 1 ≤ d₀ → d₀ ≤ (n - 1)/(r - 1) → b*(d₀ - 1) + ((n - 1)/(r - 1) - d₀) + (K.filter fun A => b < A.card).card < n → (d₀/b + 2)*(d₀ + 1) ≤ ∑ A ∈ K.filter (fun A => A.card ≤ b), A.card) → (∀ T : ℕ, T ≤ n → (n - T)*((∑ v : Fin n, (K.filter fun A => v ∈ A).card*((K.filter fun A => v ∈ A).card - 1)) + T*K.card) < K.card*(∑ v : Fin n, (K.filter fun A => v ∈ A).card*((K.filter fun A => v ∈ A).card - 1))) → (∀ T m_cap D : ℕ, 1 ≤ D → (n - 1)/(r - 1) ≤ D → m_cap*r*r - r + 1 ≤ D → 2*(r - 1)*(B.card + T) + (r - 1)*(2*r*r - 1) < (r - 2)*n → S.card ≤ m_cap*D → 2*(n - B.card - T)*D^T < S.card*(D - 1)^T) → (∀ b m_cap D T : ℕ, (∀ A ∈ K, A.card ≤ b) → 1 ≤ b → 1 ≤ D → (n - 1)/(r - 1) ≤ D → m_cap*b*b - b + 1 ≤ D → T ≤ n → K.card ≤ m_cap*D → (n - T)*D^T < K.card*(D - 1)^T) → (∀ T : ℕ, 2*(r - 1)*(B.card + T) + (r - 1)*(2*r*r - 1) < (r - 2)*n → 2*(n - B.card - T)*((∑ v : Fin n, (S.filter fun A => v ∈ A).card*((S.filter fun A => v ∈ A).card - 1)) + T*S.card) < S.card*(∑ v : Fin n, (S.filter fun A => v ∈ A).card*((S.filter fun A => v ∈ A).card - 1))) → (∀ b : ℕ, 3 ≤ b → (K.filter fun A => b < A.card).card ≤ n + 2*(b + 1)*b → (b - 2)*n^2 < b*(b - 1)*∑ E ∈ K, E.card) → (r = 4 ∧ n = 28 → 58 ≤ K.card) → (∀ b : ℕ, (∀ A ∈ K, A.card ≤ b) → ((r = 4 ∧ b = 5) ∨ (r = 5 ∧ b = 6) ∨ (r = 6 ∧ b = 7) ∨ (r = 7 ∧ b = 9)) → 2*n + 2 ≤ K.card) → ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Near-projective residual containing a block significantly larger than the
minimum rank. -/
def H3 : Prop := ∀ (M n r : ℕ) (K : Finset (Finset (Fin n))),
  n < M*r*r → (∃ A ∈ K, 3*r ≤ 2*A.card) →
  let B := K.filter (fun A => r < A.card); let S := K.filter (fun A => A.card = r); 3 ≤ r → 2*r*r-r ≤ n → n ≤ r*((n-r)/(r-1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) → (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) → (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) → (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) → (∃ A ∈ K, r < A.card) → 2*n + 1 ≤ K.card → (∀ A ∈ K, A.card < 2*r) → (∀ b d₀ : ℕ, 1 ≤ d₀ → d₀ ≤ (n - 1)/(r - 1) → b*(d₀ - 1) + ((n - 1)/(r - 1) - d₀) + (K.filter fun A => b < A.card).card < n → (d₀/b + 2)*(d₀ + 1) ≤ ∑ A ∈ K.filter (fun A => A.card ≤ b), A.card) → (∀ T : ℕ, T ≤ n → (n - T)*((∑ v : Fin n, (K.filter fun A => v ∈ A).card*((K.filter fun A => v ∈ A).card - 1)) + T*K.card) < K.card*(∑ v : Fin n, (K.filter fun A => v ∈ A).card*((K.filter fun A => v ∈ A).card - 1))) → (∀ T m_cap D : ℕ, 1 ≤ D → (n - 1)/(r - 1) ≤ D → m_cap*r*r - r + 1 ≤ D → 2*(r - 1)*(B.card + T) + (r - 1)*(2*r*r - 1) < (r - 2)*n → S.card ≤ m_cap*D → 2*(n - B.card - T)*D^T < S.card*(D - 1)^T) → (∀ b m_cap D T : ℕ, (∀ A ∈ K, A.card ≤ b) → 1 ≤ b → 1 ≤ D → (n - 1)/(r - 1) ≤ D → m_cap*b*b - b + 1 ≤ D → T ≤ n → K.card ≤ m_cap*D → (n - T)*D^T < K.card*(D - 1)^T) → (∀ T : ℕ, 2*(r - 1)*(B.card + T) + (r - 1)*(2*r*r - 1) < (r - 2)*n → 2*(n - B.card - T)*((∑ v : Fin n, (S.filter fun A => v ∈ A).card*((S.filter fun A => v ∈ A).card - 1)) + T*S.card) < S.card*(∑ v : Fin n, (S.filter fun A => v ∈ A).card*((S.filter fun A => v ∈ A).card - 1))) → (∀ b : ℕ, 3 ≤ b → (K.filter fun A => b < A.card).card ≤ n + 2*(b + 1)*b → (b - 2)*n^2 < b*(b - 1)*∑ E ∈ K, E.card) → (r = 4 ∧ n = 28 → 58 ≤ K.card) → (∀ b : ℕ, (∀ A ∈ K, A.card ≤ b) → ((r = 4 ∧ b = 5) ∨ (r = 5 ∧ b = 6) ∨ (r = 6 ∧ b = 7) ∨ (r = 7 ∧ b = 9)) → 2*n + 2 ≤ K.card) → ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hm hclose hlarge n r K hB hS hr
  obtain ⟨M, _hMpos, hM⟩ := hm
  by_cases hmed : M*r*r ≤ n
  · intro hn_ge hpack witness hsize hlin hcrit hthree hnonunif hKbig hmaxrank
      hsmalldeg hspectralT hgating hbounded hspectralS hbiginc hr4n28 hsmallfinite
    exact hM r hr n K hmed hlin hsize hmaxrank
  · have hnmed : n < M*r*r := by omega
    by_cases hbig : ∃ A ∈ K, 3*r ≤ 2*A.card
    · exact hlarge M n r K hnmed hbig hr
    · have hsmall : ∀ A ∈ K, 2*A.card < 3*r := by
        intro A hA
        by_contra hnot
        exact hbig ⟨A, hA, by omega⟩
      exact hclose M n r K hnmed hsmall hr

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

end
