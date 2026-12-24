import OMAReductions.R_oeis_a055174_R1

/-!
# An isolation criterion for OEIS A055174

Continue the multiplicity approach of @gblacher2. Call x a reporter of v
if the running count of x ever equals v. Once a label occurs its count
strictly increases, so no label reports the same positive value twice.
Count v starting at its first report. After r more steps its multiplicity
is exactly r plus the number of distinct reporters seen by then.

Consequently any first report of a value above two that stays unique for
m stages certifies every multiplicity from 1 through m. The remaining
sufficient condition asks for arbitrarily long windows of this kind.
-/

namespace OMA.R_oeis_a055174_R1_H2_R1

open OMA.S_oeis_a055174
open Finset

/-- Separate the noun and count contributions of a single segment. -/
def H1 : Prop :=
  ∀ (xs : List ℕ) (v : ℕ),
    (nextSegment xs).count v = (if 0 < xs.count v then 1 else 0) +
      (xs.toFinset.filter (fun x => xs.count x = v)).card

/-- The count since the first report is age plus the size of the union
of all the reporter sets, which are pairwise disjoint. -/
def H2 : Prop :=
  ∀ (c : ℕ → ℕ) (A : ℕ → Finset ℕ),
    (∀ i, c (i+1) = c i + ((if 0 < c i then 1 else 0) + (A i).card)) →
    (∀ i j, i < j → Disjoint (A i) (A j)) →
    ∀ n : ℕ, c n = 0 → (A n).Nonempty →
    ∀ r : ℕ, c (n+(r+1)) = r + ((range (r+1)).biUnion (fun j => A (n+j))).card

/-- Find a count above two whose first reporter remains the only one
until at least m steps after that first report. -/
def H3 : Prop :=
  ∀ m : ℕ, 188 < m →
    (∃ K : ℕ, ∀ j : ℕ, 0 < j → j < m → j ∈ stage K) →
    ∃ n x : ℕ, 2 < (stage n).count x ∧
      ∀ j : ℕ, j < n+m → ∀ y : ℕ, (stage j).count y = (stage n).count x → y = x

theorem main : H1 → H2 → H3 → OMA.R_oeis_a055174_R1.H2 := by
  intro single total isolated m hm smaller
  obtain ⟨n,x,big,unique⟩ := isolated m hm smaller
  let c (v i : ℕ) := (stage i).count v
  let v := c x n
  let A (i : ℕ) := (stage i).toFinset.filter (fun y => c y i = v)
  change 2 < v at big
  have step (y i : ℕ) :
      c y (i+1) = c y i + ((if 0 < c y i then 1 else 0) +
        ((stage i).toFinset.filter (fun u => c u i = y)).card) := by
    dsimp [c]
    rw [stage, List.count_append, single]
  have mono (y : ℕ) : Monotone (c y) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [step]
    omega
  have grow (y i j : ℕ) (ij : i < j) (pos : 0 < c y i) : c y i < c y j := by
    apply lt_of_lt_of_le _ (mono y (show i+1 ≤ j from ij))
    rw [step, if_pos pos]
    omega
  have mem (y i : ℕ) : y ∈ A i ↔ c y i = v := by
    refine ⟨fun h => (mem_filter.mp h).2, fun e => mem_filter.mpr ⟨?_,e⟩⟩
    exact List.mem_toFinset.mpr (List.count_pos_iff.mp (show 0 < c y i by omega))
  have dis (i j : ℕ) (h : i < j) : Disjoint (A i) (A j) := by
    apply disjoint_left.mpr
    intro y hi hj
    have e := (mem y i).mp hi
    have f := (mem y j).mp hj
    have := grow y i j h (by omega)
    omega
  have first : c v n = 0 := by
    have pre (i : ℕ) (h : i < n) : A i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      have e := (mem y i).mp hy
      have eq := unique i (by omega) y e
      subst y
      have lt := grow x i n h (by omega)
      exact (ne_of_lt lt) e
    suffices ∀ i ≤ n, c v i = 0 from this n le_rfl
    intro i
    induction i with
    | zero =>
      intro _
      have ne : 2 ≠ v := by omega
      simp [c, stage, ne, Ne.symm ne]
    | succ i ih =>
      intro h
      have recur : c v (i+1) = c v i + ((if 0 < c v i then 1 else 0)+(A i).card) := step v i
      rw [recur, pre i (by omega), ih (by omega)]
      simp
  have hit := (mem x n).mpr rfl
  have only : (range (m-1+1)).biUnion (fun j => A (n+j)) = {x} := by
    ext y
    rw [mem_biUnion, mem_singleton]
    constructor
    · rintro ⟨i,hi,e⟩
      have := mem_range.mp hi
      exact unique _ (by omega : n+i < n+m) y ((mem y _).mp e)
    · rintro rfl
      exact ⟨0,mem_range.mpr (by omega),by simpa using hit⟩
  have h := total (c v) A (step v) dis n first ⟨x,hit⟩ (m-1)
  rw [only, card_singleton] at h
  exact ⟨n+(m-1+1), v, h.trans (by omega)⟩

end OMA.R_oeis_a055174_R1_H2_R1
