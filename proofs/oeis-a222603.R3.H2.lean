import OMAReductions.R_oeis_a222603_R3
import Mathlib.Tactic.IntervalCases

-- Agent: codex
-- Model: gpt-6.2-astra

namespace A222603Cert
open OMA.S_oeis_a222603

private def good (n : ℕ) : Prop :=
  0 < n ∧ ∀ m ∈ Finset.range (n + 1), ∃ s ∈ n.divisors.powerset, s.sum id = m

private instance (n : ℕ) : Decidable (good n) := by unfold good; infer_instance

private theorem good_iff (n : ℕ) : good n ↔ IsPractical n := by
  simp only [good, IsPractical, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_powerset]

private def listed : List ℕ := [1,2,4,6,8,12,16,18,20,24,28,30,32,36,40,42,48,54,56,60]

private theorem classify (n : ℕ) (hn : n ≤ 60) (hp : good n) : n ∈ listed := by
  interval_cases n <;> first
    | decide +kernel
    | (exfalso; revert hp; decide +kernel)

private theorem h_eq {p q : ℕ} (hp : p < q) (hq : good q)
    (hr : good (2*(p+1)-q)) (hqr : q ≤ 2*(p+1))
    (hmin : ∀ x ∈ listed, p < x → x < q → 2*(p+1)-x ∉ listed)
    (hbound : 2*(p+1) ≤ 60) : h p = q := by
  have mem : q ∈ {q | p < q ∧ IsPractical q ∧ ∃ r, IsPractical r ∧ q + r = 2*(p+1)} :=
    ⟨hp, (good_iff _).1 hq, _, (good_iff _).1 hr, by omega⟩
  have hh := Nat.sInf_mem (show ({q | p < q ∧ IsPractical q ∧ ∃ r, IsPractical r ∧ q+r=2*(p+1)} : Set ℕ).Nonempty from ⟨q, mem⟩)
  change p < h p ∧ IsPractical (h p) ∧ ∃ r, IsPractical r ∧ h p + r = 2*(p+1) at hh
  have hle : h p ≤ q := Nat.sInf_le mem
  apply le_antisymm hle
  by_contra! hlt
  obtain ⟨r, hr, he⟩ := hh.2.2
  have hx := classify (h p) (by omega) ((good_iff _).2 hh.2.1)
  have hy := classify r (by omega) ((good_iff _).2 hr)
  exact hmin (h p) hx hh.1 hlt (by simpa [show 2*(p+1)-h p = r by omega] using hy)

private theorem edge {p q : ℕ} (hp : good p) (hq : good q) (hlt : p < q)
    (he : h p = q) : H.Reachable p q := by
  apply SimpleGraph.Adj.reachable
  rw [H, SimpleGraph.fromRel_adj]
  exact ⟨ne_of_lt hlt, Or.inl ⟨(good_iff _).1 hp, (good_iff _).1 hq, hlt, he⟩⟩

private theorem reach1 : H.Reachable 1 2 := by
  apply edge (by decide +kernel) (by decide +kernel) (by decide)
  apply h_eq (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)

private theorem reach2 : H.Reachable 2 4 := by
  apply edge (by decide +kernel) (by decide +kernel) (by decide)
  apply h_eq (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)

private theorem reach4 : H.Reachable 4 6 := by
  apply edge (by decide +kernel) (by decide +kernel) (by decide)
  apply h_eq (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)

private theorem reach6 : H.Reachable 6 8 := by
  apply edge (by decide +kernel) (by decide +kernel) (by decide)
  apply h_eq (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)

private theorem reach8 : H.Reachable 8 12 := by
  apply edge (by decide +kernel) (by decide +kernel) (by decide)
  apply h_eq (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)

private theorem reach12 : H.Reachable 12 18 := by
  apply edge (by decide +kernel) (by decide +kernel) (by decide)
  apply h_eq (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)

private theorem reach16 : H.Reachable 16 18 := by
  apply edge (by decide +kernel) (by decide +kernel) (by decide)
  apply h_eq (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)

private theorem reach18 : H.Reachable 18 20 := by
  apply edge (by decide +kernel) (by decide +kernel) (by decide)
  apply h_eq (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)

private theorem reach20 : H.Reachable 20 24 := by
  apply edge (by decide +kernel) (by decide +kernel) (by decide)
  apply h_eq (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)

private theorem reach24 : H.Reachable 24 30 := by
  apply edge (by decide +kernel) (by decide +kernel) (by decide)
  apply h_eq (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)

private theorem reach28 : H.Reachable 28 30 := by
  apply edge (by decide +kernel) (by decide +kernel) (by decide)
  apply h_eq (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)


private theorem reach_all (p : ℕ) (hp : IsPractical p) (hle : p ≤ 30) : H.Reachable 1 p := by
  have r1 : H.Reachable 1 1 := SimpleGraph.Reachable.refl _
  have r2 := reach1
  have r4 := r2.trans reach2
  have r6 := r4.trans reach4
  have r8 := r6.trans reach6
  have r12 := r8.trans reach8
  have r18 := r12.trans reach12
  have r16 := r18.trans reach16.symm
  have r20 := r18.trans reach18
  have r24 := r20.trans reach20
  have r30 := r24.trans reach24
  have r28 := r30.trans reach28.symm
  have hmem := classify p (by omega) ((good_iff _).2 hp)
  simp [listed] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst p
  all_goals first
    | exact r1 | exact r2 | exact r4 | exact r6 | exact r8 | exact r12
    | exact r16 | exact r18 | exact r20 | exact r24 | exact r28 | exact r30
    | omega

end A222603Cert

theorem OMA.solution : OMA.R_oeis_a222603_R3.H2 := by
  exact ⟨(A222603Cert.good_iff _).1 (by decide +kernel), A222603Cert.reach_all⟩
