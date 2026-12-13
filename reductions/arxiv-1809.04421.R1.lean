import OMAStatements.S_arxiv_1809_04421
import Mathlib

/-!
# Branching root splits for prime fertility

Compute fertility by splits of the postorder word of a decreasing binary
tree. If only one split contributes a prime count, one of the two proper
subwords inherits that count. Combining this descent with a bound on the
size of a shortest witness leaves a finite test at branching roots.
-/

namespace OMA.R_arxiv_1809_04421_R1

open OMA.S_arxiv_1809_04421

private def count (fuel : ℕ) (w : List ℕ) : ℕ :=
  match fuel, w.reverse with
  | _, [] => 1
  | 0, _ :: _ => 0
  | n + 1, m :: tail =>
    let v := tail.reverse
    if v.all (fun x ↦ decide (x < m)) then
      ∑ i ∈ Finset.range (v.length + 1), count n (v.take i) * count n (v.drop i)
    else 0

private def splitWeight (fuel : ℕ) (v : List ℕ) (i : ℕ) : ℕ :=
  count fuel (v.take i) * count fuel (v.drop i)

private def branching (fuel : ℕ) (v : List ℕ) : Prop :=
  ∃ i ∈ Finset.range (v.length + 1), ∃ j ∈ Finset.range (v.length + 1),
    i ≠ j ∧ 0 < splitWeight fuel v i ∧ 0 < splitWeight fuel v j

private theorem count_snoc (fuel : ℕ) (v : List ℕ) (m : ℕ) :
    count (fuel + 1) (v ++ [m]) = if v.all (fun x ↦ decide (x < m)) then
      ∑ i ∈ Finset.range (v.length + 1), splitWeight fuel v i else 0 := by
  have hr : (v ++ [m]).reverse = m :: v.reverse := by simp
  unfold count
  simp only [hr, List.reverse_reverse, splitWeight]

private theorem find_branching {p : ℕ} (hp : p.Prime) {B : ℕ}
    (hexclude : ∀ fuel < B, ∀ (v : List ℕ) (m : ℕ),
      v.length ≤ fuel → (∀ x ∈ v ++ [m], x < B) → (v ++ [m]).Nodup →
      (∀ x ∈ v, x < m) → branching fuel v →
      (∑ i ∈ Finset.range (v.length + 1), splitWeight fuel v i) ≠ p) :
    ∀ fuel ≤ B, ∀ w : List ℕ,
      w.length ≤ fuel → (∀ x ∈ w, x < B) → w.Nodup → count fuel w ≠ p := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ w hlen _ _ heq
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hw] at heq
    exact hp.ne_one heq.symm
  | succ fuel ih =>
    intro hfuel w hlen hb hn heq
    cases w using List.reverseRecOn with
    | nil => exact hp.ne_one heq.symm
    | append_singleton v m =>
      have hv : v.length ≤ fuel := by simpa using hlen
      rw [count_snoc] at heq
      split at heq
      next hmax =>
        have hm : ∀ x ∈ v, x < m := by simpa using hmax
        by_cases hbranch : branching fuel v
        · exact hexclude fuel (by omega) v m hv hb hn hm hbranch heq
        have hsome : ∃ i ∈ Finset.range (v.length + 1), 0 < splitWeight fuel v i := by
          by_contra! h
          have hz := Finset.sum_eq_zero (fun i hi ↦ Nat.eq_zero_of_le_zero (h i hi))
          exact hp.ne_zero (heq.symm.trans hz)
        obtain ⟨i, hi, hpos⟩ := hsome
        have hsingle :
            (∑ j ∈ Finset.range (v.length + 1), splitWeight fuel v j) =
              splitWeight fuel v i := by
          apply Finset.sum_eq_single_of_mem i hi
          intro j hj hji
          by_contra hz
          exact hbranch ⟨i, hi, j, hj, hji.symm, hpos, Nat.pos_of_ne_zero hz⟩
        have hmul : count fuel (v.take i) * count fuel (v.drop i) = p :=
          hsingle.symm.trans heq
        have hnd : v.Nodup := (List.nodup_append.mp hn).1
        have hvb (x : ℕ) (hx : x ∈ v) : x < B := hb x (List.mem_append_left _ hx)
        rcases hp.eq_one_or_self_of_dvd _ ⟨_, hmul.symm⟩ with hl | hl
        · have hr : count fuel (v.drop i) = p := by simpa [hl] using hmul
          exact ih (by omega) (v.drop i) ((by simpa only [List.length_drop] using Nat.sub_le v.length i :
                (v.drop i).length ≤ v.length).trans hv)
            (fun x hx ↦ hvb x (List.mem_of_mem_drop hx)) (hnd.sublist (List.drop_sublist ..)) hr
        · exact ih (by omega) (v.take i) ((List.length_take_le' ..).trans hv)
            (fun x hx ↦ hvb x (List.mem_of_mem_take hx)) (hnd.sublist (List.take_sublist ..)) hl
      next _ => exact hp.ne_zero heq.symm

/-- The decreasing-tree recurrence computes the number of stack preimages. -/
def H1 : Prop :=
  ∀ c : ℕ → List ℕ → ℕ, (∀ fuel, c fuel [] = 1) →
    (∀ fuel v m, c (fuel + 1) (v ++ [m]) = if v.all (fun x ↦ decide (x < m)) then
      ∑ i ∈ Finset.range (v.length + 1), c fuel (v.take i) * c fuel (v.drop i) else 0) →
    ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), fertility π = c n (word π)

/-- Defant's bound for a shortest witness of a positive fertility number. -/
def H2 : Prop :=
  ∀ f : ℕ, 0 < f → IsFertilityNumber f →
    ∃ n ≤ f + 1, ∃ π : Equiv.Perm (Fin n), fertility π = f

/-- Exclude infinitely many primes by checking the bounded branching-root sums. -/
def H3 : Prop :=
  {p : ℕ | p.Prime ∧ p % 4 = 3 ∧
    ∀ fuel < p + 1, ∀ (v : List ℕ) (m : ℕ),
      v.length ≤ fuel → (∀ x ∈ v ++ [m], x < p + 1) → (v ++ [m]).Nodup →
      (∀ x ∈ v, x < m) → branching fuel v →
      (∑ i ∈ Finset.range (v.length + 1), splitWeight fuel v i) ≠ p}.Infinite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1809_04421.main := by
  intro recurrence bounded excluded
  apply excluded.mono
  intro p hp hpFert
  obtain ⟨hprime, _, hexclude⟩ := hp
  obtain ⟨n, hn, π, hπ⟩ := bounded p hprime.pos hpFert
  have hletters : ∀ x ∈ word π, x < p + 1 := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (π i).isLt.trans_le hn
  have hnd : (word π).Nodup := by
    rw [word, List.nodup_ofFn]
    exact Fin.val_injective.comp π.injective
  have hcount := recurrence count (fun fuel ↦ by cases fuel <;> rfl)
    (fun fuel v m ↦ by simpa only [splitWeight] using count_snoc fuel v m) n π
  exact find_branching hprime hexclude n hn (word π) (by simp [word]) hletters hnd
    (hcount.symm.trans hπ)

end OMA.R_arxiv_1809_04421_R1
