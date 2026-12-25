import OMAReductions.R_oeis_a257882_R2
import Mathlib

/-!
# A257882. Finite certificates for Kimberling's walk from zero

Credit: @pankajarm. Source: https://oeis.org/A257882. This continues the
first step of @hafidh561's reduction #162411. We use @Brean0's structural
lemmas from that reduction, in particular the position and difference
membership characterizations. We follow the original Lean statement's
inclusive lower endpoint for backward steps and allow every integer seed.

For a fixed horizon N it suffices to test at most N+1 initial differences,
namely those in the difference history of the walk with seed zero. Every
other seed shadows that walk up to N. At each move only the integers of
absolute value at most 2N need to be scanned. Thus H4 is a search over
finite, decidable tests, one search for each target. No bound on its
termination is assumed or established here.
-/

namespace OMA.R_oeis_a257882_R2_H1_R1

open OMA.S_oeis_a257882
open OMA.R_oeis_a257882_R2.Kimberling

/-- Magnitude of a selected move, regardless of the initial data. -/
def H1 : Prop :=
  ∀ (a d : ℤ) (n : ℕ), |y a d (n+1)| ≤ (2:ℤ) * (n : ℤ) + 2

/-- Blocking a move the zero-seed walk never uses cannot change that prefix. -/
def H2 : Prop :=
  ∀ (a d : ℤ) (N : ℕ), (∀ j : ℕ, j < N → y a 0 (j+1) ≠ d) →
    ∀ n : ℕ, n ≤ N → x a d n = x a 0 n

/-- A finite selector agrees with the sup/inf rule whenever the move fits. -/
def H3 : Prop :=
  ∀ (A D : List ℤ) (b : ℤ), |step A D| ≤ b →
    let a := A.headD 0
    let L := (Finset.Icc (-b) (-1)).filter (fun t => 1-a ≤ t ∧ t ∉ D ∧ a+t ∉ A)
    let R := (Finset.Icc 1 b).filter (fun t => t ∉ D ∧ a+t ∉ A)
    step A D = if h : L.Nonempty then L.max' h else if j : R.Nonempty then R.min' j else 0

/-- Remaining search. Find a horizon where each of the finitely many test
seeds visits the target. Both lists are stored newest entry first. -/
def H4 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ,
    let b := (2:ℤ) * (N : ℤ)
    let advance := fun s : List ℤ × List ℤ =>
      let a := s.1.headD 0
      let L := (Finset.Icc (-b) (-1)).filter (fun t => 1-a ≤ t ∧ t ∉ s.2 ∧ a+t ∉ s.1)
      let R := (Finset.Icc 1 b).filter (fun t => t ∉ s.2 ∧ a+t ∉ s.1)
      let h := if u : L.Nonempty then L.max' u else if v : R.Nonempty then R.min' v else 0
      ((a+h) :: s.1, h :: s.2)
    let run := fun d : ℤ => advance^[N] ([0], [d])
    ∀ d ∈ (run 0).2, (m : ℤ) ∈ (run d).1

theorem finite_iff (bound : H1) (select : H3) :
    H4 ↔ ∀ m : ℕ, ∃ N : ℕ, ∀ d ∈ (state 0 0 N).2, (m : ℤ) ∈ (state 0 d N).1 := by
  unfold H4
  refine forall_congr' fun m => exists_congr fun N => ?_
  let b := (2:ℤ) * (N : ℤ)
  let advance := fun s : List ℤ × List ℤ =>
    let a := s.1.headD 0
    let L := (Finset.Icc (-b) (-1)).filter (fun t => 1-a ≤ t ∧ t ∉ s.2 ∧ a+t ∉ s.1)
    let R := (Finset.Icc 1 b).filter (fun t => t ∉ s.2 ∧ a+t ∉ s.1)
    let h := if u : L.Nonempty then L.max' u else if v : R.Nonempty then R.min' v else 0
    ((a+h) :: s.1, h :: s.2)
  have agree (d : ℤ) (n : ℕ) (hn : n ≤ N) : advance^[n] ([0], [d]) = state 0 d n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hb : |step (state 0 d n).1 (state 0 d n).2| ≤ b := by
        change |y 0 d (n+1)| ≤ b
        exact (bound 0 d n).trans (by dsimp [b]; omega)
      rw [state, select _ _ b hb]
  change (∀ d ∈ (advance^[N] ([0], [0])).2, (m : ℤ) ∈ (advance^[N] ([0], [d])).1) ↔ _
  simp only [fun d => agree d N le_rfl]

/-- The finite search loses nothing. If each seed hits m at its own time,
there is one horizon for all seeds. Only the exceptions up to the first
zero-seed hit need individual times. -/
theorem uniform_prefix (couple : H2) (m : ℤ)
    (hit : ∀ d : ℤ, ∃ n : ℕ, x 0 d n = m) :
    ∃ N : ℕ, ∀ d : ℤ, m ∈ (state 0 d N).1 := by
  choose t ht using hit
  let k := t 0
  let seeds := (state 0 0 k).2.toFinset
  let N := max k (seeds.sup t)
  refine ⟨N, fun d => (pos_mem 0 d m N).mpr ?_⟩
  by_cases hd : d ∈ (state 0 0 k).2
  · have hm : d ∈ seeds := List.mem_toFinset.mpr hd
    exact ⟨t d, (Finset.le_sup (f := t) hm).trans (le_max_right ..), ht d⟩
  · have avoid : ∀ j : ℕ, j < k → y 0 0 (j+1) ≠ d :=
      fun j hj h => hd ((diff_mem 0 0 d k).mpr ⟨j+1,hj,h⟩)
    exact ⟨k, le_max_left .., (couple 0 d k avoid k le_rfl).trans (ht 0)⟩

theorem certificates_of_coverage (bound : H1) (couple : H2) (select : H3)
    (hit : ∀ d : ℤ, ∀ m : ℤ, 0 ≤ m → ∃ n : ℕ, x 0 d n = m) : H4 := by
  apply (finite_iff bound select).mpr
  intro m
  obtain ⟨N, hall⟩ := uniform_prefix couple m (fun d => hit d m (by omega))
  exact ⟨N, fun d _ => hall d⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a257882_R2.H1 := by
  intro bound couple select cover d m hm
  obtain ⟨N, hit⟩ := (finite_iff bound select).mp cover m.toNat
  rw [Int.toNat_of_nonneg hm] at hit
  by_cases hd : d ∈ (state 0 0 N).2
  · obtain ⟨n, _, he⟩ := (pos_mem 0 d m N).mp (hit d hd)
    exact ⟨n,he⟩
  have hz : (0 : ℤ) ∈ (state 0 0 N).2 := (diff_mem 0 0 0 N).mpr ⟨0, Nat.zero_le _, rfl⟩
  obtain ⟨n, hn, he⟩ := (pos_mem 0 0 m N).mp (hit 0 hz)
  have avoid : ∀ j : ℕ, j < N → y 0 0 (j+1) ≠ d :=
    fun j hj h => hd ((diff_mem 0 0 d N).mpr ⟨j+1,hj,h⟩)
  exact ⟨n, (couple 0 d N avoid n hn).trans he⟩

end OMA.R_oeis_a257882_R2_H1_R1
