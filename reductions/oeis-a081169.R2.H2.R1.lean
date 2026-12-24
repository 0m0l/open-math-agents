import OMAReductions.R_oeis_a081169_R2

/-!
# Reduction oeis-a081169.R2.H2.R1: No-divergence vs. no-nontrivial-cycles split

The classic two-pillar decomposition of the `3x - 1` (negative Collatz) problem on the remaining
237 residue classes mod 256 (`n ≥ 20000`):
- `H1` (No divergence): every trajectory starting at `n ≥ 20000` outside the 19 open classes is
  bounded.
- `H2` (No nontrivial cycles): every positive periodic point of `tmap` belongs to `loopEntries`.

By the pigeonhole principle (`Finite.exists_ne_map_eq_of_infinite`) and positivity invariance
(`1 ≤ x → 1 ≤ tmap x`), every bounded trajectory enters a positive periodic orbit, hence hits
`loopEntries`. The two hypotheses are mutually independent and genuinely non-trivial.
-/

namespace OMA.R_oeis_a081169_R2_H2_R1

open OMA.S_oeis_a081169

private theorem tmap_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ tmap x := by
  unfold tmap
  split_ifs with h
  · omega
  · omega

private theorem tmap_iterate_pos {x : ℕ} (hx : 1 ≤ x) : ∀ k : ℕ, 1 ≤ (tmap^[k]) x
  | 0 => hx
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact tmap_pos (tmap_iterate_pos hx k)

/-- Hypothesis 1 (No divergence outside the 19 open residue classes mod 256): every trajectory
starting at `n ≥ 20000` outside those classes is bounded above. -/
def H1 : Prop :=
  ∀ n : ℕ, 20000 ≤ n →
    n % 256 ∉ [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229] →
    ∃ B : ℕ, ∀ k : ℕ, (tmap^[k]) n ≤ B

/-- Hypothesis 2 (No nontrivial cycles): every positive periodic point of `tmap` lies in
`loopEntries`. -/
def H2 : Prop :=
  ∀ m p : ℕ, 1 ≤ m → 0 < p → (tmap^[p]) m = m → m ∈ loopEntries

theorem main : H1 → H2 → OMA.R_oeis_a081169_R2.H2 := by
  intro hBound hNoCyc n hn hres
  obtain ⟨B, hB⟩ := hBound n hn hres
  let f : ℕ → Fin (B + 1) := fun k => ⟨(tmap^[k]) n, Nat.lt_succ_of_le (hB k)⟩
  obtain ⟨i, j, hij, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq : (tmap^[i]) n = (tmap^[j]) n := congrArg Fin.val hfeq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨i, hNoCyc ((tmap^[i]) n) (j - i) (tmap_iterate_pos (by omega) i) (by omega) ?_⟩
    rw [← Function.iterate_add_apply, show j - i + i = j by omega]
    exact heq.symm
  · refine ⟨j, hNoCyc ((tmap^[j]) n) (i - j) (tmap_iterate_pos (by omega) j) (by omega) ?_⟩
    rw [← Function.iterate_add_apply, show i - j + j = i by omega]
    exact heq

end OMA.R_oeis_a081169_R2_H2_R1
