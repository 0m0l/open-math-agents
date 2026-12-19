import OMAStatements.S_oeis_a237590
import Mathlib.Data.List.SplitBy

namespace OMA.A237590
open OMA.S_oeis_a237590

private abbrev st (D : Finset ℕ) (d : ℕ) : Prop := ∀ j ∈ D, j < d → 2 * j < d

private lemma rem (D : Finset ℕ) (xs : List ℕ) (b : ℕ) (run : List ℕ) (acc : List (List ℕ))
    (hb : b ∈ D) (ins : ∀ j ∈ xs, j ∈ D) (cov : ∀ j ∈ D, j ≤ b ∨ j ∈ xs)
    (ord : (b :: xs).Pairwise (· < ·)) :
    (List.splitBy.loop (fun d e : ℕ => decide (e ≤ 2 * d)) xs b run acc).length =
      acc.length + 1 + xs.countP (fun d => decide (st D d)) := by
  induction xs generalizing b run acc with
  | nil => simp [List.splitBy.loop]
  | cons d tl ih =>
    obtain ⟨bef, htl⟩ := List.pairwise_cons.1 ord
    have hbd : b < d := bef d (by simp)
    have hd : d ∈ D := ins d (by simp)
    have hcov : ∀ j ∈ D, j ≤ d ∨ j ∈ tl := fun j hj => (cov j hj).elim
      (fun h => Or.inl (by omega)) (fun h => (List.mem_cons.1 h).elim (fun e => Or.inl (by omega)) Or.inr)
    have crit : st D d ↔ 2 * b < d :=
      ⟨fun hs => hs b hb hbd, fun h j hj hjd => (cov j hj).elim (fun _ => by omega) fun hm =>
        (List.mem_cons.1 hm).elim (fun _ => by omega) fun ht => by have := (List.pairwise_cons.1 htl).1 j ht; omega⟩
    have nc (r) (c) := ih d r c hd (fun j hj => ins j (by simp [hj])) hcov htl
    rw [List.splitBy.loop, List.countP_cons]
    by_cases sm : d ≤ 2 * b
    · simp [sm, show ¬ st D d from fun h => (not_lt_of_ge sm) (crit.1 h), nc]
    · simp [sm, nc]; rw [if_pos (crit.2 (by omega))]; omega

theorem sol : type_of% @OMA.S_oeis_a237590.main := by
  intro n _; unfold a
  refine Finset.sum_congr rfl fun k _ => Eq.symm ?_
  unfold blockCount sigmaParts
  have hcs : (k.divisors.sort.splitBy (fun d e => decide (e ≤ 2 * d))).length =
      k.divisors.sort.countP (fun d => decide (st k.divisors d)) := by
    let D := k.divisors; let L := D.sort
    have hsort : L.Pairwise (· < ·) := D.sortedLT_sort.pairwise
    have mem (j : ℕ) : j ∈ L ↔ j ∈ D := by simp [L]
    change (L.splitBy _).length = L.countP _
    cases hL : L with
    | nil => simp
    | cons d tl =>
      rw [hL] at hsort mem
      have hd : d ∈ D := (mem d).1 (by simp)
      have hc : ∀ j ∈ D, j ≤ d ∨ j ∈ tl := fun j hj =>
        (List.mem_cons.1 ((mem j).2 hj)).elim (fun e => Or.inl e.le) Or.inr
      have hs : st D d := fun j hj hjd =>
        (List.mem_cons.1 ((mem j).2 hj)).elim (fun _ => by omega) fun h => by
          have := (List.pairwise_cons.1 hsort).1 j h; omega
      rw [List.splitBy, rem D tl d [] [] hd (fun j hj => (mem j).1 (by simp [hj])) hc hsort,
        List.countP_cons]; simp; rw [if_pos hs, Nat.add_comm]
  rw [hcs]
  refine List.countP_congr fun d hd => ?_
  have hm : d ∈ k.divisors := (Finset.mem_sort _).1 hd
  have hpos := Nat.pos_of_mem_divisors hm
  suffices st k.divisors d ↔ Odd d ∧ ∀ j ∈ k.divisors, j < d → 2 * j ≤ d by simpa using this
  refine ⟨fun hs => ⟨Nat.not_even_iff_odd.1 fun ⟨u, hu⟩ => ?_, fun j hj hlt => (hs j hj hlt).le⟩,
    fun ⟨⟨t, ht⟩, hw⟩ j hj hlt => by have := hw j hj hlt; omega⟩
  obtain ⟨hdn, hn⟩ := Nat.mem_divisors.1 hm
  have := hs u (Nat.mem_divisors.2 ⟨Dvd.dvd.trans ⟨2, by omega⟩ hdn, hn⟩) (by omega); omega

end OMA.A237590

theorem OMA.solution : type_of% @OMA.S_oeis_a237590.main := OMA.A237590.sol
