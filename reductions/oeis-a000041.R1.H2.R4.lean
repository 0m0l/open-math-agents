import OMAReductions.R_oeis_a000041_R1

/-! A marked interval absorbs the residual of a target-dependent sum of large
coprime weights. Distinct targets may use mutually incompatible upper weights. -/
namespace OMA.R_oeis_a000041_R1_H2_R4
open Finset

def H1 : Prop := ∀ r ≤ 190717392636042330397782584795588923476632677, ∃ s : Finset ℕ,
  (∀ u ∈ s, (∃ k : ℕ, 0 < k ∧ u = OMA.S_oeis_a000041.a k + 2) ∧ u < 2^144 ∧ 1 < Nat.gcd u 3380195) ∧
  (∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬u ∣ v) ∧ ∑ u ∈ s,u = 12112506 + r

def H2 : Prop := ∀ t : ℕ, 190717392636042330397782584795588923476632677 < t → ∃ s : Finset ℕ,
  (∀ v ∈ s, (∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2) ∧ 2^144 ≤ v ∧ v.Coprime 3380195) ∧
  (∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬u ∣ v) ∧ (∑ v ∈ s,v) ≤ t ∧ t ≤ (∑ v ∈ s,v) + 190717392636042330397782584795588923476632677

theorem main : H1 → H2 → OMA.R_oeis_a000041_R1.H2 := by
  classical
  intro seed approx n hn
  let width : ℕ := 190717392636042330397782584795588923476632677
  let lower : ℕ := 12112506
  let modulus : ℕ := 3380195
  let weight (v : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2
  let anti (s : Finset ℕ) : Prop := ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬u ∣ v
  let t := n - lower
  have base : lower + t = n := by unfold lower t; omega
  obtain ⟨s,hs,ha,hlo,hhi⟩ : ∃ s : Finset ℕ,
      (∀ v ∈ s, weight v ∧ 2^144 ≤ v ∧ v.Coprime modulus) ∧
      anti s ∧ (∑ v ∈ s,v) ≤ t ∧ t ≤ (∑ v ∈ s,v) + width := by
    by_cases small : t ≤ width
    · exact ⟨∅, by simp, by simp [anti], by simp, by simpa using small⟩
    · exact approx t (by omega)
  obtain ⟨c,hc,hac,total⟩ := seed (t - ∑ v ∈ s,v) (by omega)
  have sep (u) (hu : u ∈ c) (v) (hv : v ∈ s) : u < v :=
    (hc u hu).2.1.trans_le (hs v hv).2.1
  have dis : Disjoint c s := disjoint_left.mpr (fun u hu hv => (lt_irrefl u) (sep u hu u hv))
  have allw (v) (hv : v ∈ c ∪ s) : weight v :=
    (mem_union.mp hv).elim (fun h => (hc v h).1) (fun h => (hs v h).1)
  have both : anti (c ∪ s) := by
    intro u hu v hv ne
    rcases mem_union.mp hu with h | h <;> rcases mem_union.mp hv with g | g
    · exact hac _ h _ g ne
    · intro div
      have one : Nat.gcd u modulus = 1 := Nat.Coprime.of_dvd_left div (hs v g).2.2
      have greater : 1 < Nat.gcd u modulus := (hc u h).2.2
      omega
    · intro div
      obtain ⟨_,_,eq⟩ := (hc v g).1
      exact (Nat.not_le_of_lt (sep v g u h)) (Nat.le_of_dvd (by omega) div)
    · exact ha _ h _ g ne
  let e := (c ∪ s).equivFin.symm
  refine ⟨(c ∪ s).card, fun i => (e i).val, fun i => allw _ (e i).property, ?_, ?_⟩
  · intro i j hij
    exact both _ (e i).property _ (e j).property (fun h => hij (e.injective (Subtype.ext h)))
  · calc
      ∑ i, (e i).val = ∑ j : ↥(c ∪ s), j.val := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ v ∈ c ∪ s,v := Finset.sum_coe_sort _ id
      _ = n := by rw [sum_union dis,total]; omega

end OMA.R_oeis_a000041_R1_H2_R4
