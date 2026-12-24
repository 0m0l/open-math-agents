import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1.R1.H4.R1` (`n = 13`, `n_4 = 0`, `Δ_3 = 6`, Balanced `k = 6`)

Splits `H4` (`¬ C2 ∧ ¬ C3`, `|T| = 6 ∨ (|T| = 7 ∧ 6 ≤ |P|)`) cleanly into three
independent mathematical steps (zero extra definitions):
- `H1`: Existence of a `6`-color balanced coloring (`m = 6`, `Hall-6`) when `|T| = 6`;
- `H2`: Existence of a `6`-color balanced coloring (`m = 5`, `1` paired class) when `|T| = 7 ∧ 6 ≤ |P|`;
- `H3`: Balanced `k = 6` matching-absorption closer contradicting `hMcore` from either coloring.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1

open Finset
open scoped Classical

/-- H1: Existence of a `6`-color `Hall-6` balanced coloring when `|T| = 6` and `¬ C2 ∧ ¬ C3`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ b ∈ L, b.card ≤ 3) →
  ∀ (v0 : Fin 13), (L3.filter fun b => v0 ∈ b).card = 6 →
  let Star := L3.filter fun b => v0 ∈ b
  let T := L3.filter fun b => v0 ∉ b
  T.card = 6 →
  (∀ s ∈ Star, ∃ t ∈ T, Disjoint t s) →
  (∀ S3 ⊆ Star, (T.filter fun t => Star.filter (fun s => (t ∩ s).Nonempty) = S3).card ≤ 3) →
  ∀ (star : Fin 6 → Finset (Fin 13)), Function.Injective star → (∀ c, star c ∈ Star) →
  ∃ (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)) (cols : Fin 6 → Fin 6) (tcol : Fin 6 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A, A.1 ⊆ S (c3 A)) ∧
    Function.Injective cols ∧ Function.Injective tcol ∧
    (∀ i, tcol i ∈ T) ∧ (∀ i, S (cols i) = star (cols i) ∪ tcol i)

/-- H2: Existence of a `6`-color `m = 5` balanced coloring when `|T| = 7`, `6 ≤ |P|`, and `¬ C2 ∧ ¬ C3`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ b ∈ L, b.card ≤ 3) →
  ∀ (v0 : Fin 13), (L3.filter fun b => v0 ∈ b).card = 6 →
  let Star := L3.filter fun b => v0 ∈ b
  let T := L3.filter fun b => v0 ∉ b
  T.card = 7 →
  6 ≤ (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card →
  (∀ s ∈ Star, ∃ t ∈ T, Disjoint t s) →
  (∀ S3 ⊆ Star, (T.filter fun t => Star.filter (fun s => (t ∩ s).Nonempty) = S3).card ≤ 3) →
  ∀ (star : Fin 6 → Finset (Fin 13)), Function.Injective star → (∀ c, star c ∈ Star) →
  ∃ (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)) (cols : Fin 5 → Fin 6) (tcol : Fin 5 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A, A.1 ⊆ S (c3 A)) ∧
    Function.Injective cols ∧ Function.Injective tcol ∧
    (∀ i, tcol i ∈ T) ∧ (∀ i, S (cols i) = star (cols i) ∪ tcol i)

/-- H3: Balanced `k = 6` closer contradicting `hMcore` from an `m = 6` (`|T| = 6`) or `m = 5` (`|T| = 7, 6 ≤ |P|`) coloring. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  ∀ (v0 : Fin 13), (L3.filter fun b => v0 ∈ b).card = 6 →
  let Star := L3.filter fun b => v0 ∈ b
  let T := L3.filter fun b => v0 ∉ b
  ∀ (star : Fin 6 → Finset (Fin 13)), Function.Injective star → (∀ c, star c ∈ Star) →
  ∀ (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∀ A, A.1 ⊆ S (c3 A)) →
    ((T.card = 6 ∧ ∃ (cols : Fin 6 → Fin 6) (tcol : Fin 6 → Finset (Fin 13)),
      Function.Injective cols ∧ Function.Injective tcol ∧ (∀ i, tcol i ∈ T) ∧ (∀ i, S (cols i) = star (cols i) ∪ tcol i)) ∨
     (T.card = 7 ∧ 6 ≤ (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card ∧
      ∃ (cols : Fin 5 → Fin 6) (tcol : Fin 5 → Finset (Fin 13)),
      Function.Injective cols ∧ Function.Injective tcol ∧ (∀ i, tcol i ∈ T) ∧ (∀ i, S (cols i) = star (cols i) ∪ tcol i))) →
  False

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hb3 hMcore v0 hv0 Star T hT67 hnoC2 hnoC3
  have hStar6 : Star.card = 6 := hv0
  let eqv : Fin 6 ≃ ↑Star := (Fintype.equivFinOfCardEq ((Fintype.card_coe Star).trans hStar6)).symm
  let star : Fin 6 → Finset (Fin 13) := fun c => (eqv c).1
  have hstar_inj : Function.Injective star := fun c1 c2 h => eqv.injective (Subtype.ext h)
  have hstar_mem : ∀ c, star c ∈ Star := fun c => (eqv c).2
  rcases hT67 with hT6 | ⟨hT7, hP_ge6⟩
  · obtain ⟨c3, S, cols, tcol, hc3, hS_cov, hci, hti, htT, hSeq⟩ :=
      h1 L hlin hb3 v0 hv0 hT6 hnoC2 hnoC3 star hstar_inj hstar_mem
    exact h3 L hsize hlin hcov hb3 hMcore v0 hv0 star hstar_inj hstar_mem c3 S hc3 hS_cov
      (Or.inl ⟨hT6, cols, tcol, hci, hti, htT, hSeq⟩)
  · obtain ⟨c3, S, cols, tcol, hc3, hS_cov, hci, hti, htT, hSeq⟩ :=
      h2 L hlin hb3 v0 hv0 hT7 hP_ge6 hnoC2 hnoC3 star hstar_inj hstar_mem
    exact h3 L hsize hlin hcov hb3 hMcore v0 hv0 star hstar_inj hstar_mem c3 S hc3 hS_cov
      (Or.inr ⟨hT7, hP_ge6, cols, tcol, hci, hti, htT, hSeq⟩)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
