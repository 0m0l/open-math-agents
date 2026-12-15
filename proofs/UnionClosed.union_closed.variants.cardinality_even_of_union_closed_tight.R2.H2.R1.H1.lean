import OMAReductions.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2_H2_R1

/-!
Equality in the incidence-pattern count.

The omitted unions are the separating-family construction from the parent
reduction. Compare also Jens Maßberg, The Union-Closed Sets Conjecture for
Small Families, https://arxiv.org/abs/1508.05718, proof of Theorem 2.1.

A maximal incidence pattern is exhausted by the full union and the omitted
unions of the other patterns. Every nonempty member contains an element
with maximal pattern. Consequently all nonempty members avoiding a fixed
half-frequency element coincide. This contradicts the three distinct
patterns forced by a missing intersection.
-/

namespace U28

/- Adapted from union_member and pattern_count in
OMAReductions.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2_H2_R1,
using the separating-family construction of Victor Falgas-Ravry,
Minimal Weight in Union-Closed Families, Lemmas 1–2.
https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p95 -/
private theorem union_member (A : Finset (Finset ℕ)) (hEmpty : ∅ ∈ A)
    (hClosed : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) (B : Finset (Finset ℕ)) (hB : B ⊆ A) :
    B.biUnion id ∈ A := by
  classical
  induction B using Finset.induction_on with
  | empty => simpa using hEmpty
  | @insert X B _ ih =>
    rw [Finset.biUnion_insert]
    exact hClosed X (hB (Finset.mem_insert_self _ _)) _
      (ih (fun _ hY => hB (Finset.mem_insert_of_mem hY)))

theorem cover (A : Finset (Finset ℕ)) (hEmpty : ∅ ∈ A)
    (hClosed : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) (i : ℕ)
    (hi : i ∈ A.biUnion id)
    (hMax : ∀ j, (A.filter (fun X => i ∈ X)) ⊆ (A.filter (fun X => j ∈ X)) →
      (A.filter (fun X => i ∈ X)) = (A.filter (fun X => j ∈ X)))
    (hCap : (A.filter (fun X => i ∈ X)).card ≤
      ((A.biUnion id).image (fun j => A.filter (fun X => j ∈ X))).card)
    (X : Finset ℕ) (hX : X ∈ A) (hx : i ∈ X) :
    X = A.biUnion id ∨ ∃ j : ℕ, X = (A \ (A.filter (fun Y => j ∈ Y))).biUnion id := by
  classical
  let U := A.biUnion id
  let pattern (j : ℕ) := A.filter (fun X => j ∈ X)
  let patterns := U.image pattern
  let omitted (P : Finset (Finset ℕ)) := (A \ P).biUnion id
  have hU : U ∈ A := union_member A hEmpty hClosed A (fun _ h => h)
  have hiU : i ∈ U := hi
  have hPi : pattern i ∈ patterns := Finset.mem_image_of_mem _ hiU
  have hPatternPos : 0 < patterns.card := Finset.card_pos.mpr ⟨_, hPi⟩
  have hOmit {P : Finset (Finset ℕ)} {j : ℕ} :
      j ∈ omitted P ↔ ∃ X ∈ pattern j, X ∉ P := by
    constructor
    · intro hj
      obtain ⟨X, hX, hjX⟩ := Finset.mem_biUnion.mp hj
      have h := Finset.mem_sdiff.mp hX
      exact ⟨X, Finset.mem_filter.mpr ⟨h.1, hjX⟩, h.2⟩
    · rintro ⟨X, hX, hn⟩
      have h := Finset.mem_filter.mp hX
      exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_sdiff.mpr ⟨h.1, hn⟩, h.2⟩
  have hAvoid (j : ℕ) : j ∉ omitted (pattern j) := by
    intro hj
    obtain ⟨X, hX, hn⟩ := hOmit.mp hj
    exact hn hX
  have hSubset {P Q : Finset (Finset ℕ)} (hP : P ∈ patterns) (hEq : omitted P = omitted Q) :
      P ⊆ Q := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hP
    intro X hX
    by_contra hXQ
    have hj : j ∈ omitted Q := hOmit.mpr ⟨X, hX, hXQ⟩
    exact hAvoid j (hEq.symm ▸ hj)
  let otherPatterns := patterns.erase (pattern i)
  let setsWithI := otherPatterns.image omitted
  have hInj : Set.InjOn omitted (otherPatterns : Set (Finset (Finset ℕ))) := by
    intro P hP Q hQ he
    have hmP : P ∈ patterns := (Finset.mem_erase.mp (show P ∈ otherPatterns from hP)).2
    have hmQ : Q ∈ patterns := (Finset.mem_erase.mp (show Q ∈ otherPatterns from hQ)).2
    exact Finset.Subset.antisymm (hSubset hmP he) (hSubset hmQ he.symm)
  have hCount : setsWithI.card = patterns.card - 1 := by
    change (otherPatterns.image omitted).card = patterns.card - 1
    rw [Finset.card_image_of_injOn hInj]
    exact Finset.card_erase_of_mem hPi
  have hUFresh : U ∉ setsWithI := by
    intro h
    obtain ⟨P, hP, hEq⟩ := Finset.mem_image.mp h
    obtain ⟨j, hj, hjP⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hP).2
    exact hAvoid j (by rw [hjP, hEq]; exact hj)
  have hInsert : insert U setsWithI ⊆ pattern i := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX
    · exact Finset.mem_filter.mpr ⟨hU, hiU⟩
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hX
      have hne : P ≠ pattern i := (Finset.mem_erase.mp hP).1
      have hNot : ¬ pattern i ⊆ P := by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hP).2
        exact fun hs => hne (hMax j hs).symm
      have hExists : ∃ S ∈ pattern i, S ∉ P := by
        by_contra hNone
        apply hNot
        intro S hS
        by_contra hs
        exact hNone ⟨S, hS, hs⟩
      exact Finset.mem_filter.mpr
        ⟨union_member A hEmpty hClosed _ (fun S hS => (Finset.mem_sdiff.mp hS).1), hOmit.mpr hExists⟩
  have he : insert U setsWithI = pattern i := by
    apply Finset.eq_of_subset_of_card_le hInsert
    rw [Finset.card_insert_of_notMem hUFresh, hCount]
    change (pattern i).card ≤ patterns.card at hCap
    omega
  have hm : X ∈ insert U setsWithI := he.symm ▸ (show X ∈ pattern i from Finset.mem_filter.mpr ⟨hX, hx⟩)
  rcases Finset.mem_insert.mp hm with hu | ho
  · exact Or.inl hu
  obtain ⟨P, hP, heq⟩ := Finset.mem_image.mp ho
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hP).2
  exact Or.inr ⟨j, heq.symm⟩

end U28

namespace U28

theorem maximal (A : Finset (Finset ℕ)) (X : Finset ℕ) (hX : X ∈ A) (hne : X ≠ ∅) :
    ∃ i ∈ X, ∀ j : ℕ, A.filter (fun Y => i ∈ Y) ⊆ A.filter (fun Y => j ∈ Y) →
      A.filter (fun Y => i ∈ Y) = A.filter (fun Y => j ∈ Y) := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image X
    (fun t => (A.filter (fun Y => t ∈ Y)).card) (Finset.nonempty_iff_ne_empty.mpr hne)
  refine ⟨i, hi, ?_⟩
  intro j h
  have hj : j ∈ X := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hX, hi⟩))).2
  exact Finset.eq_of_subset_of_card_le h (hmax j hj)

end U28

namespace U28

theorem three (A : Finset (Finset ℕ)) (he : ∅ ∈ A)
    (hm : ∃ X ∈ A, ∃ Y ∈ A, X ∩ Y ∉ A) :
    3 ≤ ((A.biUnion id).image (fun j => A.filter (fun X => j ∈ X))).card := by
  obtain ⟨X, hX, Y, hY, hbad⟩ := hm
  have hxy : ¬ X ⊆ Y := fun h => hbad ((Finset.inter_eq_left.mpr h).symm ▸ hX)
  have hyx : ¬ Y ⊆ X := fun h => hbad ((Finset.inter_eq_right.mpr h).symm ▸ hY)
  obtain ⟨i, hix, hiy⟩ := Finset.not_subset.mp hxy
  obtain ⟨j, hjy, hjx⟩ := Finset.not_subset.mp hyx
  obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show X ∩ Y ≠ ∅ from fun h => hbad (h.symm ▸ he))
  obtain ⟨hkx, hky⟩ := Finset.mem_inter.mp hk
  let P (a : ℕ) := A.filter (fun T => a ∈ T)
  have hi : X ∈ P i := Finset.mem_filter.mpr ⟨hX, hix⟩
  have hni : Y ∉ P i := fun h => hiy (Finset.mem_filter.mp h).2
  have hnj : X ∉ P j := fun h => hjx (Finset.mem_filter.mp h).2
  have hkX : X ∈ P k := Finset.mem_filter.mpr ⟨hX, hkx⟩
  have hkY : Y ∈ P k := Finset.mem_filter.mpr ⟨hY, hky⟩
  have hij : P i ≠ P j := fun h => hnj (h ▸ hi)
  have hik : P i ≠ P k := fun h => hni (h.symm ▸ hkY)
  have hjk : P j ≠ P k := fun h => hnj (h.symm ▸ hkX)
  have hsub : ({P i, P j, P k} : Finset _) ⊆ (A.biUnion id).image P := by
    intro Q hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact Finset.mem_image_of_mem P (Finset.mem_biUnion.mpr ⟨X, hX, hix⟩)
    · exact Finset.mem_image_of_mem P (Finset.mem_biUnion.mpr ⟨Y, hY, hjy⟩)
    · exact Finset.mem_image_of_mem P (Finset.mem_biUnion.mpr ⟨X, hX, hkx⟩)
  have hcard : ({P i, P j, P k} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
      Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub

end U28

open U28

theorem OMA.solution :
    OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2_H2_R1.H1 := by
  classical
  intro A he hc hh hm heq
  obtain ⟨i, hi⟩ := hh
  by_contra h
  let P (j : ℕ) := A.filter (fun Y => j ∈ Y)
  let m := ((A.biUnion id).image P).card
  change A.card = 2 * m at heq
  change 2 * (P i).card = A.card at hi
  have hm3 : 3 ≤ m := three A he hm
  have hcap (j : ℕ) : (P j).card ≤ m := by
    have t : ¬ A.card < 2 * (P j).card := fun ht => h ⟨j, ht⟩
    omega
  have hiU : i ∈ A.biUnion id := by
    obtain ⟨Y, hy⟩ := Finset.card_pos.mp (show 0 < (P i).card by omega)
    exact Finset.mem_biUnion.mpr ⟨Y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  let M := (A \ P i).biUnion id
  have sub : A \ P i ⊆ ({∅, M} : Finset (Finset ℕ)) := by
    intro X hX
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hX
    have hn' : i ∉ X := fun hx => hn (Finset.mem_filter.mpr ⟨ha, hx⟩)
    by_cases hz : X = ∅
    · exact Finset.mem_insert.mpr (.inl hz)
    obtain ⟨k, hk, hmax⟩ := maximal A X ha hz
    have hkU : k ∈ A.biUnion id := Finset.mem_biUnion.mpr ⟨X, ha, hk⟩
    rcases cover A he hc k hkU hmax (hcap k) X ha hk with hu | ⟨j, hj⟩
    · exact (hn' (hu.symm ▸ hiU)).elim
    have hs : P i ⊆ P j := by
      intro Y hY
      obtain ⟨hy, hyi⟩ := Finset.mem_filter.mp hY
      by_contra hnot
      apply hn'
      rw [hj]
      exact Finset.mem_biUnion.mpr ⟨Y, Finset.mem_sdiff.mpr ⟨hy, hnot⟩, hyi⟩
    have hp : P i = P j := Finset.eq_of_subset_of_card_le hs (by have := hcap j; omega)
    apply Finset.mem_insert.mpr
    right
    apply Finset.mem_singleton.mpr
    change X = (A \ P j).biUnion id at hj
    rw [hj, ← hp]
  have hle := Finset.card_le_card sub
  have htwo : ({∅, M} : Finset (Finset ℕ)).card ≤ 2 := by
    simpa using Finset.card_insert_le (∅ : Finset ℕ) ({M} : Finset (Finset ℕ))
  rw [Finset.card_sdiff_of_subset (show P i ⊆ A from Finset.filter_subset _ _)] at hle
  omega
