import OMAReductions.R_oeis_a269361_R1_H1_R2

-- Reduction oeis-a269361.R1.H1.R2.H2.R1 of step oeis-a269361.R1.H1.R2.H2
-- Credit: @MBimrose

/-!
# Split of `oeis-a269361.R1.H1.R2.H2` into a finite (kernel-checkable) step and the open core

The target `OMA.R_oeis_a269361_R1_H1_R2.H2` is the complement of the corner `(20000, 24573]`
inside `OMA.R_oeis_a269361_R1.H1`:

  `∀ y ≡ 1 (mod 4), 4096 < y, y ∉ (20000, 24573], (no z < y with y*z fibbinary) →
     ∃ z < y, oddPart z ≡ 1 (mod 4), z ~ y`  (`u ~ v ↔ 0 < v ∧ IsFibbinary (u*v)`).

* `H1` below is the finite half `4096 < y ≤ 20000`.  The hypothesis (no smaller fibbinary
  multiple) leaves in that range exactly the single value `y = 11049`, and the two-step chain
  `865 → 12201 → 11049` answers it; this is a kernel witness table plus two `decide` products,
  so `H1` is a bona fide weaker, closable step.
* `H2` below is `root_two` above the corner: every `y ≡ 1 (mod 4)`, `y > 24573`, is a quotient
  `u*n/m` of fibbinary numbers, with `n = y*w` and `m = u*w` fibbinary.  Given positive `u, w`
  with `u`, `u*w`, and `y*w` fibbinary (so `w` itself need not be fibbinary), the chain
  `1 → u → w → y` has `oddPart 1 = 1 ≡ 1 (mod 4)`, which is the conclusion with `z = 1` — no
  local-minimum hypothesis is used (see `chain_of_root`).

`main` assembles the target from the two halves.  Method and helper lemmas adapted from
`proofs/oeis-a269361.R1.H1.lean` (same repository main), where the same split
(`isolated_range`, `chain_11049`, `chain_of_root`, `root_two_suffices`) was developed for the
parent step.
-/

namespace OMA.R_oeis_a269361_R1_H1_R2_H2_R1
open OMA.S_oeis_a269361

/-- **The finite half** `4096 < y ≤ 20000`: the only `y % 4 = 1` there with no smaller fibbinary
multiple is `11049`, and `865 → 12201 → 11049` is a chain into it. -/
def H1 : Prop :=
  ∀ y : ℕ, 4096 < y → y ≤ 20000 → y % 4 = 1 →
    (∀ z : ℕ, 0 < z → z < y → ¬ IsFibbinary (y * z)) →
    ∃ z : ℕ, 0 < z ∧ z < y ∧ oddPart z % 4 = 1 ∧
      Relation.ReflTransGen (fun u v : ℕ => 0 < v ∧ IsFibbinary (u * v)) z y

/-- **The open core** `root_two` above the corner: every `y ≡ 1 (mod 4)` with `y > 24573` is a
quotient `u*n/m` of fibbinary numbers, with `n = y*w` and `m = u*w` fibbinary, i.e. there are
positive `u, w` with `u`, `u*w`, and `y*w` fibbinary (so `w` itself need not be fibbinary).
(Computed evidence for the parent step: holds for every `y ≡ 1 (mod 4)` in
`(4096, 2·10^6]`; the parametric family `y = 3(2^k - 1)`, `k ≡ 1 (mod 6)`, has the closed-form
witness `u = 9`, `w = (2^(k+5) + 17)/9`.) -/
def H2 : Prop :=
  ∀ y : ℕ, 24573 < y → y % 4 = 1 →
    ∃ u w : ℕ, 0 < u ∧ IsFibbinary u ∧ 0 < w ∧ IsFibbinary (u * w) ∧ IsFibbinary (y * w)

theorem oddPart_of_odd {n : ℕ} (hn : Odd n) : oddPart n = n := by
  simpa using FibGraph.oddPartSplit 0 hn

theorem oddPart_one : oddPart 1 = 1 := oddPart_of_odd (by decide)

/-- **Three-step chain from the root `1`.**  If `0 < u` is fibbinary and `w` is a common
multiple quotient for `u` and `y`, then `1 → u → w → y` is a chain of the relation, and
`oddPart 1 = 1 ≡ 1 (mod 4)` while `1 < y`. -/
theorem chain_of_root {y u w : ℕ} (hu : 0 < u) (huf : IsFibbinary u) (hw : 0 < w)
    (hy : 1 < y) (h1 : IsFibbinary (u * w)) (h2 : IsFibbinary (y * w)) :
    ∃ z : ℕ, 0 < z ∧ z < y ∧ oddPart z % 4 = 1 ∧
      Relation.ReflTransGen (fun u v : ℕ => 0 < v ∧ IsFibbinary (u * v)) z y := by
  refine ⟨1, by decide, hy, ?_, ?_⟩
  · rw [oddPart_one]
  · refine Relation.ReflTransGen.head ⟨hu, by simpa using huf⟩
      (Relation.ReflTransGen.head ⟨hw, h1⟩ (Relation.ReflTransGen.single ⟨by omega, ?_⟩))
    rw [Nat.mul_comm]
    exact h2

theorem main : H1 → H2 → OMA.R_oeis_a269361_R1_H1_R2.H2 := by
  intro h1 h2 y hy hy4 hnot hno
  by_cases hsmall : y ≤ 20000
  · exact h1 y hy hsmall hy4 hno
  · have hlarge : 20000 < y := Nat.lt_of_not_le hsmall
    have hy' : 24573 < y := by
      by_contra hc
      exact hnot ⟨hlarge, by omega⟩
    obtain ⟨u, w, hu, huf, hw, h1', h2'⟩ := h2 y hy' hy4
    exact chain_of_root hu huf hw (by omega) h1' h2'

end OMA.R_oeis_a269361_R1_H1_R2_H2_R1
