import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1
import Mathlib

/-!
# Packing nine-point configurations in a single multiplicative interval

The first points of three disjoint short progressions may themselves form a progression
with gap `d` and first point `a`. If `4*d ≤ a`, all nine points belong to `[a,2*a)`.
Packing these configurations leaves a set of starters without a progression at that local scale.

The weighted deletion estimate extends `pack` from @bennybuoy’s parent reduction (#70000).
-/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1_H2_R2

open scoped BigOperators

/-- Bound the mass of starter sets containing no three terms with relative gap at most one quarter. -/
def H1 : Prop :=
  let tri (p : ℕ × ℕ) : Finset ℕ := {p.1, p.1+p.2, p.1+2*p.2}
  let admissible (P : Finset (ℕ × ℕ)) : Prop :=
    (∀ p ∈ P, 8*p.2 < p.1 ∧ 0 < p.2) ∧ (P : Set (ℕ × ℕ)).PairwiseDisjoint tri ∧
    ((P.biUnion tri : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4
  ∃ C : ℝ, ∀ P : Finset (ℕ × ℕ), admissible P →
  ∀ S ⊆ P.image Prod.fst, (¬ ∃ a d : ℕ, 0<d ∧ 4*d≤a ∧ tri (a,d) ⊆ S) →
  ∑ x ∈ S, (x : ℝ)⁻¹ ≤ C

/-- Bound nine-point packings whose points are contained in a multiplicative interval of ratio two. -/
def H2 : Prop :=
  let tri (p : ℕ × ℕ) : Finset ℕ := {p.1, p.1+p.2, p.1+2*p.2}
  let admissible (P : Finset (ℕ × ℕ)) : Prop :=
    (∀ p ∈ P, 8*p.2 < p.1 ∧ 0 < p.2) ∧ (P : Set (ℕ × ℕ)).PairwiseDisjoint tri ∧
    ((P.biUnion tri : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4
  ∃ D : ℝ, ∀ P : Finset (ℕ × ℕ), admissible P →
  ∀ Q : Finset (ℕ × ℕ), (Q : Set (ℕ × ℕ)).PairwiseDisjoint tri →
  (∀ q ∈ Q, 0<q.2 ∧ 4*q.2≤q.1 ∧ tri q ⊆ P.image Prod.fst) →
  (∀ q ∈ Q, ∀ u ∈ P, u.1 ∈ tri q → ∀ x ∈ tri u, q.1 ≤ x ∧ x < 2*q.1) →
  ∑ q ∈ Q, (q.1 : ℝ)⁻¹ ≤ D

lemma extract (tri : ℕ × ℕ → Finset ℕ)
    (htri : ∀ p, tri p = {p.1, p.1+p.2, p.1+2*p.2}) (C : ℝ) (A : Finset ℕ) (hpos : ∀ x ∈ A, 0<x)
    (hC : ∀ S ⊆ A, (¬ ∃ a d : ℕ, 0<d ∧ 4*d≤a ∧ tri (a,d) ⊆ S) → ∑ x ∈ S, (x:ℝ)⁻¹ ≤ C)
    (S : Finset ℕ) (hsubS : S ⊆ A) :
    ∃ P : Finset (ℕ × ℕ), (∀ p ∈ P, 0 < p.2 ∧ 4 * p.2 ≤ p.1) ∧
      (P : Set (ℕ × ℕ)).PairwiseDisjoint tri ∧ (∀ p ∈ P, tri p ⊆ S) ∧
      ∑ x ∈ S, (x : ℝ)⁻¹ ≤ C + 3 * ∑ p ∈ P, (p.1 : ℝ)⁻¹ := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hf : ∃ a d : ℕ, 0 < d ∧ 4*d ≤ a ∧ tri (a,d) ⊆ S
    swap
    · exact ⟨∅, by simp, by simp, by simp, by simpa using hC S hsubS hf⟩
    obtain ⟨a,d,hd,hwide,hs⟩ := hf
    have hall (i : ℕ) (hi : i < 3) : a+i*d ∈ S := by
      apply hs
      interval_cases i <;> simp [htri]
    have ha : a ∈ S := by simpa using hall 0 (by decide)
    have hb : a + d ∈ S := by simpa using hall 1 (by decide)
    have hc : a + 2 * d ∈ S := hall 2 (by decide)
    let t := tri (a, d)
    have hat : a ∈ t := by simp [t, htri]
    have ht : t ⊆ S := by
      intro x hx
      simp only [t, htri, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    obtain ⟨P, hp, hdis, hsub, hsum⟩ :=
      ih (S \ t) (Finset.sdiff_ssubset ht ⟨a, hat⟩) (fun x hx ↦ hsubS (Finset.mem_sdiff.mp hx).1)
    have hnew : (a, d) ∉ P := fun h ↦
      (Finset.mem_sdiff.mp (hsub _ h hat)).2 hat
    refine ⟨insert (a, d) P, ?_, ?_, ?_, ?_⟩
    · simpa only [Finset.forall_mem_insert] using And.intro ⟨hd, hwide⟩ hp
    · rw [Finset.coe_insert]
      apply hdis.insert
      intro p hp' _
      exact Finset.disjoint_left.mpr fun x hx hx' ↦ (Finset.mem_sdiff.mp (hsub p hp' hx')).2 hx
    · rw [Finset.forall_mem_insert]
      exact ⟨ht, fun p hp' ↦ (hsub p hp').trans Finset.sdiff_subset⟩
    · have haR : 0 < (a : ℝ) := by exact_mod_cast hpos a (hsubS ha)
      have hmass : ∑ x ∈ t, (x : ℝ)⁻¹ ≤ 3 * (a : ℝ)⁻¹ := by
        have h1 : a ∉ ({a + d, a + 2 * d} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have h2 : a + d ∉ ({a + 2 * d} : Finset ℕ) := by
          simp only [Finset.mem_singleton]; omega
        dsimp only [t]
        rw [htri]
        change (∑ x ∈ ({a, a + d, a + 2 * d} : Finset ℕ), (x : ℝ)⁻¹) ≤ _
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
        have hbR : (a : ℝ) ≤ ((a + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right a d
        have hcR : (a : ℝ) ≤ ((a + 2 * d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right a (2 * d)
        linarith only [inv_anti₀ haR hbR, inv_anti₀ haR hcR]
      rw [Finset.sum_insert hnew]
      have he := Finset.sum_sdiff ht (f := fun x : ℕ ↦ (x : ℝ)⁻¹)
      linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1.H2 := by
  classical
  rintro ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨C+3*D, ?_⟩
  intro P hlen hdis hfree
  let tri (p : ℕ × ℕ) : Finset ℕ := {p.1, p.1+p.2, p.1+2*p.2}
  let admissible (P : Finset (ℕ × ℕ)) : Prop :=
    (∀ p ∈ P, 8*p.2 < p.1 ∧ 0 < p.2) ∧ (P : Set (ℕ × ℕ)).PairwiseDisjoint tri ∧
    ((P.biUnion tri : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4
  have hadm : admissible P := ⟨hlen,hdis,hfree⟩
  let A := P.image Prod.fst
  have hpos : ∀ x ∈ A, 0 < x := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.zero_lt_of_lt (hlen u hu).1
  obtain ⟨Q,hq,hqd,hqs,hm⟩ := extract tri (fun _ ↦ rfl) C A hpos (hC P hadm) A (Finset.Subset.refl A)
  have hmass := hD P hadm Q hqd (fun q h ↦ ⟨(hq q h).1,(hq q h).2,hqs q h⟩) (by
    intro q h u hu hs x hx
    have hlenU := (hlen u hu).1
    have hw := (hq q h).2
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hs hx
    rcases hs with h | h | h <;> rcases hx with hx | hx | hx <;> omega)
  have hinj : Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) := by
    intro u hu v hv h
    by_contra hne
    have hdv := Finset.disjoint_left.mp (hdis hu hv hne)
    exact hdv (show u.1 ∈ tri u by simp [tri]) (show u.1 ∈ tri v by rw [h]; simp [tri])
  have he : (∑ x ∈ A, (x : ℝ)⁻¹) = ∑ u ∈ P, (u.1 : ℝ)⁻¹ :=
    Finset.sum_image (fun _ hu _ hv h ↦ hinj hu hv h)
  rw [he] at hm
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1_H2_R2
