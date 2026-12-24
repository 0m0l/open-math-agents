-- Credit: @dynamicwebpaige

import OMAStatements.S_arxiv_1802_04935

namespace OMA.R_arxiv_1802_04935_R1

open OMA.S_arxiv_1802_04935

def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (V n)), IsCompact K → StrictConvex ℝ K →
    (0 : V n) ∈ interior K →
    ContDiffOn ℝ 2 (fun y => gauge K y ^ 2) {0}ᶜ →
    (∃ Φ : V n ≃ₗ[ℝ] V n,
      (∀ u v : V n,
        ∑ i, ((Φ u).1 i * (Φ v).2 i - (Φ u).2 i * (Φ v).1 i) =
        ∑ i, (u.1 i * v.2 i - u.2 i * v.1 i)) ∧
      ∀ i : Fin n, ∀ x : V n,
        x ∈ Φ '' K ↔
          (fun j => if j = i then x.1 j else -x.1 j,
           fun j => if j = i then x.2 j else -x.2 j) ∈ Φ '' K) →
    ∃ C : Fin n → Set (V n), Function.Injective C ∧ ∀ i, IsClosedChar K (C i)

def H2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (V n)), IsCompact K → StrictConvex ℝ K →
    (0 : V n) ∈ interior K →
    ContDiffOn ℝ 2 (fun y => gauge K y ^ 2) {0}ᶜ →
    ¬ (∃ Φ : V n ≃ₗ[ℝ] V n,
      (∀ u v : V n,
        ∑ i, ((Φ u).1 i * (Φ v).2 i - (Φ u).2 i * (Φ v).1 i) =
        ∑ i, (u.1 i * v.2 i - u.2 i * v.1 i)) ∧
      ∀ i : Fin n, ∀ x : V n,
        x ∈ Φ '' K ↔
          (fun j => if j = i then x.1 j else -x.1 j,
           fun j => if j = i then x.2 j else -x.2 j) ∈ Φ '' K) →
    ∃ C : Fin n → Set (V n), Function.Injective C ∧ ∀ i, IsClosedChar K (C i)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1802_04935.main := by
  intro h1 h2 n hn K hcomp hconv h0 hsmooth
  by_cases hsym :
    ∃ Φ : V n ≃ₗ[ℝ] V n,
      (∀ u v : V n,
        ∑ i, ((Φ u).1 i * (Φ v).2 i - (Φ u).2 i * (Φ v).1 i) =
        ∑ i, (u.1 i * v.2 i - u.2 i * v.1 i)) ∧
      ∀ i : Fin n, ∀ x : V n,
        x ∈ Φ '' K ↔
          (fun j => if j = i then x.1 j else -x.1 j,
           fun j => if j = i then x.2 j else -x.2 j) ∈ Φ '' K
  · exact h1 n hn K hcomp hconv h0 hsmooth hsym
  · exact h2 n hn K hcomp hconv h0 hsmooth hsym

end OMA.R_arxiv_1802_04935_R1
