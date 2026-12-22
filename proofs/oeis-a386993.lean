import OMAStatements.S_oeis_a386993
import Mathlib.Data.List.SplitBy

open OMA.S_oeis_a386993

theorem OMA.solution : type_of% @OMA.S_oeis_a386993.main := fun k => by
  let starts (D : Finset ℕ) (d : ℕ) : Prop := ∀ j ∈ D, j < d → 2 * j < d
  have rem (D : Finset ℕ) (xs : List ℕ) (b : ℕ) (run : List ℕ) (acc : List (List ℕ)) (hb : b ∈ D)
      (hi : ∀ j ∈ xs, j ∈ D) (hc : ∀ j ∈ D, j ≤ b ∨ j ∈ xs) (ho : (b :: xs).Pairwise (· < ·)) :
      (List.splitBy.loop (fun d e : ℕ => decide (e ≤ 2 * d)) xs b run acc).length =
        acc.length + 1 + xs.countP (fun d => decide (starts D d)) := by
    induction xs generalizing b run acc with
    | nil => simp [List.splitBy.loop]
    | cons d tail ih =>
      obtain ⟨bef, htail⟩ := List.pairwise_cons.mp ho
      have hd : d ∈ D := hi d (by simp)
      have hcov : ∀ j ∈ D, j ≤ d ∨ j ∈ tail := fun j hj =>
        (hc j hj).elim (fun h => Or.inl (by have := bef d (by simp); omega))
          (fun h => (List.mem_cons.mp h).elim (fun e => Or.inl (by omega)) Or.inr)
      have crit : starts D d ↔ 2 * b < d :=
        ⟨fun hs => hs b hb (bef d (by simp)), fun h j hj hjd =>
          (hc j hj).elim (fun _ => by omega) fun hm => (List.mem_cons.mp hm).elim (fun _ => by omega)
            fun ht => by have := (List.pairwise_cons.mp htail).1 j ht; omega⟩
      have nx r c := ih d r c hd (fun j hj => hi j (by simp [hj])) hcov htail
      rw [List.splitBy.loop, List.countP_cons]
      by_cases sm : d ≤ 2 * b
      · have hs : ¬ starts D d := fun h => (not_lt_of_ge sm) (crit.mp h)
        simp [sm, hs, nx]
      · have hs : starts D d := crit.mpr (by omega)
        simp [sm, nx]; rw [if_pos hs]; omega
  have cs (D : Finset ℕ) :
      (D.sort.splitBy (fun d e => decide (e ≤ 2 * d))).length = D.sort.countP (fun d => decide (starts D d)) := by
    let L := D.sort
    have hs : L.Pairwise (· < ·) := D.sortedLT_sort.pairwise
    have mm (j : ℕ) : j ∈ L ↔ j ∈ D := by simp [L]
    change (L.splitBy _).length = L.countP _
    cases hL : L with
    | nil => simp
    | cons d tail =>
      rw [hL] at hs mm
      have hc : ∀ j ∈ D, j ≤ d ∨ j ∈ tail := fun j hj => (List.mem_cons.mp ((mm j).mpr hj)).elim (fun _ => Or.inl (by omega)) Or.inr
      have hst : starts D d := fun j hj hjd => (List.mem_cons.mp ((mm j).mpr hj)).elim (fun _ => by omega)
        fun h => by have := (List.pairwise_cons.mp hs).1 j h; omega
      rw [List.splitBy, rem D tail d [] [] ((mm d).mp (by simp)) (fun j hj => (mm j).mp (by simp [hj])) hc hs,
        List.countP_cons]; simp; rw [if_pos hst, Nat.add_comm]
  dsimp [blockCount, sigmaParts]
  rw [cs]
  refine List.countP_congr fun d hd => ?_
  have hm : d ∈ (Nat.nth Squarefree k).divisors := (Finset.mem_sort _).mp hd
  have hiff : starts (Nat.nth Squarefree k).divisors d ↔ Odd d ∧ ∀ j ∈ (Nat.nth Squarefree k).divisors, j < d → 2 * j ≤ d :=
    ⟨fun hs => ⟨Nat.not_even_iff_odd.mp fun ⟨u, hu⟩ => by
        obtain ⟨hdn, hkn⟩ := Nat.mem_divisors.mp hm
        have := hs u (Nat.mem_divisors.mpr ⟨dvd_trans ⟨2, by omega⟩ hdn, hkn⟩) (by have := Nat.pos_of_mem_divisors hm; omega)
        omega, fun j hj hlt => (hs j hj hlt).le⟩,
      fun ⟨⟨t, ht⟩, hw⟩ j hj hlt => by have := hw j hj hlt; omega⟩
  simpa only [decide_eq_true_eq] using hiff
