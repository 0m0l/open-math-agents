import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction `R2` of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2`

Brooks-critical split of the line graph of the non-uniform residual.  The first
branch is exactly the line-graph form of Brooks' theorem: bounded degree at most
`n` and no `(n+1)`-clique imply an `n`-edge-coloring.  The other branches retain
the original critical hypergraph with either a strictly high-degree block or a
maximum-size pairwise-intersecting family.
-/

section

open Finset

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2

/-- Brooks closure of the bounded-degree, clique-free line graph.  This is the
precise hypergraph specialization of the externally formalized Brooks theorem. -/
def H1 : Prop := ∀ (n : ℕ) (K : Finset (Finset (Fin n))),
  3 ≤ n →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ A ∈ K, ((K.erase A).filter fun B => (A ∩ B).Nonempty).card ≤ n) →
  (∀ C ⊆ K, (∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty) → C.card ≤ n) →
  ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Residual containing a strictly high-degree block. -/
def H2 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))),
  (∃ T ∈ K, n < ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  let B := K.filter (fun A => r < A.card); let S := K.filter (fun A => A.card = r); 3 ≤ r → 2*r*r-r ≤ n → n ≤ r*((n-r)/(r-1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) → (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) → (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) → (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) → (∃ A ∈ K, r < A.card) → 2*n + 1 ≤ K.card → (∀ A ∈ K, A.card < 2*r) → (∀ b d : ℕ, 1 ≤ d → d ≤ (n - 1)/(r - 1) → b*(d - 1) + ((n - 1)/(r - 1) - d) + (K.filter fun A => b < A.card).card < n → (d/b + 2)*(d + 1) ≤ ∑ A ∈ K.filter (fun A => A.card ≤ b), A.card) → (∀ T : ℕ, T ≤ n → (n - T)*((∑ v : Fin n, (K.filter fun A => v ∈ A).card*((K.filter fun A => v ∈ A).card - 1)) + T*K.card) < K.card*(∑ v : Fin n, (K.filter fun A => v ∈ A).card*((K.filter fun A => v ∈ A).card - 1))) → (∀ T m D : ℕ, 1 ≤ D → (n - 1)/(r - 1) ≤ D → m*r*r - r + 1 ≤ D → 2*(r - 1)*(B.card + T) + (r - 1)*(2*r*r - 1) < (r - 2)*n → S.card ≤ m*D → 2*(n - B.card - T)*D^T < S.card*(D - 1)^T) → (∀ b m D T : ℕ, (∀ A ∈ K, A.card ≤ b) → 1 ≤ b → 1 ≤ D → (n - 1)/(r - 1) ≤ D → m*b*b - b + 1 ≤ D → T ≤ n → K.card ≤ m*D → (n - T)*D^T < K.card*(D - 1)^T) → (∀ T : ℕ, 2*(r - 1)*(B.card + T) + (r - 1)*(2*r*r - 1) < (r - 2)*n → 2*(n - B.card - T)*((∑ v : Fin n, (S.filter fun A => v ∈ A).card*((S.filter fun A => v ∈ A).card - 1)) + T*S.card) < S.card*(∑ v : Fin n, (S.filter fun A => v ∈ A).card*((S.filter fun A => v ∈ A).card - 1))) → (∀ b : ℕ, 3 ≤ b → (K.filter fun A => b < A.card).card ≤ n + 2*(b + 1)*b → (b - 2)*n^2 < b*(b - 1)*∑ E ∈ K, E.card) → (r = 4 ∧ n = 28 → 58 ≤ K.card) → (∀ b : ℕ, (∀ A ∈ K, A.card ≤ b) → ((r = 4 ∧ b = 5) ∨ (r = 5 ∧ b = 6) ∨ (r = 6 ∧ b = 7) ∨ (r = 7 ∧ b = 9)) → 2*n + 2 ≤ K.card) → ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Residual with all line-degrees at most `n` but with an `(n+1)`-clique. -/
def H3 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))),
  (∀ T ∈ K, ((K.erase T).filter fun A => (T ∩ A).Nonempty).card ≤ n) →
  (∃ C ⊆ K, (∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty) ∧ n < C.card) →
  let B := K.filter (fun A => r < A.card); let S := K.filter (fun A => A.card = r); 3 ≤ r → 2*r*r-r ≤ n → n ≤ r*((n-r)/(r-1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) → (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) → (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) → (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) → (∃ A ∈ K, r < A.card) → 2*n + 1 ≤ K.card → (∀ A ∈ K, A.card < 2*r) → (∀ b d : ℕ, 1 ≤ d → d ≤ (n - 1)/(r - 1) → b*(d - 1) + ((n - 1)/(r - 1) - d) + (K.filter fun A => b < A.card).card < n → (d/b + 2)*(d + 1) ≤ ∑ A ∈ K.filter (fun A => A.card ≤ b), A.card) → (∀ T : ℕ, T ≤ n → (n - T)*((∑ v : Fin n, (K.filter fun A => v ∈ A).card*((K.filter fun A => v ∈ A).card - 1)) + T*K.card) < K.card*(∑ v : Fin n, (K.filter fun A => v ∈ A).card*((K.filter fun A => v ∈ A).card - 1))) → (∀ T m D : ℕ, 1 ≤ D → (n - 1)/(r - 1) ≤ D → m*r*r - r + 1 ≤ D → 2*(r - 1)*(B.card + T) + (r - 1)*(2*r*r - 1) < (r - 2)*n → S.card ≤ m*D → 2*(n - B.card - T)*D^T < S.card*(D - 1)^T) → (∀ b m D T : ℕ, (∀ A ∈ K, A.card ≤ b) → 1 ≤ b → 1 ≤ D → (n - 1)/(r - 1) ≤ D → m*b*b - b + 1 ≤ D → T ≤ n → K.card ≤ m*D → (n - T)*D^T < K.card*(D - 1)^T) → (∀ T : ℕ, 2*(r - 1)*(B.card + T) + (r - 1)*(2*r*r - 1) < (r - 2)*n → 2*(n - B.card - T)*((∑ v : Fin n, (S.filter fun A => v ∈ A).card*((S.filter fun A => v ∈ A).card - 1)) + T*S.card) < S.card*(∑ v : Fin n, (S.filter fun A => v ∈ A).card*((S.filter fun A => v ∈ A).card - 1))) → (∀ b : ℕ, 3 ≤ b → (K.filter fun A => b < A.card).card ≤ n + 2*(b + 1)*b → (b - 2)*n^2 < b*(b - 1)*∑ E ∈ K, E.card) → (r = 4 ∧ n = 28 → 58 ≤ K.card) → (∀ b : ℕ, (∀ A ∈ K, A.card ≤ b) → ((r = 4 ∧ b = 5) ∨ (r = 5 ∧ b = 6) ∨ (r = 6 ∧ b = 7) ∨ (r = 7 ∧ b = 9)) → 2*n + 2 ≤ K.card) → ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hb hhigh hclique n r K hB hS hr
  by_cases high : ∃ T ∈ K, n < ((K.erase T).filter fun A => (T ∩ A).Nonempty).card
  · exact hhigh n r K high hr
  · have hdegle : ∀ T ∈ K, ((K.erase T).filter fun A => (T ∩ A).Nonempty).card ≤ n := by
      intro T hT
      by_contra hlt
      exact high ⟨T, hT, by omega⟩
    by_cases hcl : ∃ C ⊆ K, (∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty) ∧ n < C.card
    · exact hclique n r K hdegle hcl hr
    · intro hn_ge hpack witness hsize hlin hcrit hthree hnonunif hKbig hmaxrank
        hsmalldeg hspectralT hgating hbounded hspectralS hbiginc hr4n28 hsmallfinite
      obtain ⟨T, hT, hTc⟩ := witness
      have hn3 : 3 ≤ n := by
        have hle := Finset.card_le_card (Finset.subset_univ T)
        rw [Finset.card_univ, Fintype.card_fin, hTc] at hle
        omega
      have hnocliq : ∀ C ⊆ K, (∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty) → C.card ≤ n := by
        intro C hC hpw
        by_contra hlt
        exact hcl ⟨C, hC, hpw, by omega⟩
      exact hb n K hn3 hlin hdegle hnocliq

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2

end
