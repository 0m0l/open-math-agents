import OMAReductions.R_oeis_a402276_R1
import Mathlib

-- Step oeis-a402276.R1.H2: the consecutive primes starting at p 0 never fall behind the chain p.

lemma oma402276_next {n q : ℕ} (hq : q.Prime) (h : Nat.nth Nat.Prime n < q) :
    Nat.nth Nat.Prime (n + 1) ≤ q := by
  have hinf := Nat.infinite_setOf_prime
  have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have : n + 1 ≤ Nat.count Nat.Prime q := by
    by_contra hlt
    push_neg at hlt
    have : Nat.nth Nat.Prime (Nat.count Nat.Prime q) ≤ Nat.nth Nat.Prime n :=
      (Nat.nth_le_nth hinf).mpr (by omega)
    omega
  calc Nat.nth Nat.Prime (n + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
        (Nat.nth_le_nth hinf).mpr this
    _ = q := hc

theorem OMA.solution : OMA.R_oeis_a402276_R1.H2 := by
  intro k d p hp hgap
  have hinf := Nat.infinite_setOf_prime
  refine ⟨Nat.count Nat.Prime (p 0), Nat.nth_count (hp 0 (Nat.zero_le _)), ?_⟩
  set i := Nat.count Nat.Prime (p 0) with hi
  have h0 : Nat.nth Nat.Prime i = p 0 := Nat.nth_count (hp 0 (Nat.zero_le _))
  have below : ∀ j ≤ k, Nat.nth Nat.Prime (i + j) ≤ p j := by
    intro j
    induction j with
    | zero => intro _; simp [h0]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := (hgap j (by omega)).1
      have := oma402276_next (n := i + j) (hp (j + 1) hj) (by omega)
      simpa [Nat.add_assoc] using this
  intro j hj
  set q := Nat.nth Nat.Prime (i + j) with hqdef
  have hqk : q < p k := by
    have : q < Nat.nth Nat.Prime (i + k) := Nat.nth_strictMono hinf (by omega)
    exact lt_of_lt_of_le this (below k le_rfl)
  have hex : ∃ l, q < p l := ⟨k, hqk⟩
  classical
  set l := Nat.find hex with hl
  have hlq : q < p l := Nat.find_spec hex
  have hlk : l ≤ k := Nat.find_min' hex hqk
  have hl0 : l ≠ 0 := by
    intro h
    have : p 0 ≤ q := by
      rw [← h0, hqdef]; exact (Nat.nth_le_nth hinf).mpr (by omega)
    rw [h] at hlq
    omega
  have hprev : ¬ q < p (l - 1) := Nat.find_min hex (by omega)
  have hg := (hgap (l - 1) (by omega)).2
  have hl1 : l - 1 + 1 = l := by omega
  rw [hl1] at hg
  have := oma402276_next (n := i + j) (hp l hlk) hlq
  omega
