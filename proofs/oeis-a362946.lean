import OMAStatements.S_oeis_a362946

/-!
Robert C. Lyons, OEIS A362946. Statement #19087, first proof #24648 and
note #112657, subsequent shortening in signed receipt #10744.
At length k ≥ 7, the interval from k² to 3k² is filled in the permitted
parity. Appending a linear term or a square gives overlapping intervals.
Lengths floor(sqrt n) and floor(sqrt n)−2 supply the two parities.
All positive integers outside the eight listed gaps have representations
with exponents at most four. To check the reverse inclusion, every gap
is below 32. Eight summands already cost at least 1+⋯+8 = 36; an
exponent above four at any base other than one costs at least 32.
At base one use exponent one. Thus the finite gap check is exhaustive.
-/

open Finset OMA.S_oeis_a362946

private def hit : ℕ → ℕ → Bool
  | 0, n => n == 0
  | k+1, n => (List.range 4).any fun i =>
      decide ((k+1)^(i+1) ≤ n) && hit k (n-(k+1)^(i+1))

private lemma step (k n : ℕ) : hit (k+1) n ↔
    ∃ i < 4, (k+1)^(i+1) ≤ n ∧ hit k (n-(k+1)^(i+1)) := by simp [hit]

private lemma realize {k n : ℕ} (h : hit k n) :
    ∃ e : ℕ → Fin 4, n = ∑ i ∈ Icc 1 k, i ^ ((e i).val+1) := by
  induction k generalizing n with
  | zero => exact ⟨fun _ => 0, by simpa [hit] using h⟩
  | succ k ih =>
    obtain ⟨i, hi, hle, h⟩ := (step k n).mp h
    obtain ⟨e, hs⟩ := ih h
    refine ⟨Function.update e (k+1) ⟨i,hi⟩, ?_⟩
    rw [sum_Icc_succ_top (by omega : 1 ≤ k+1), Function.update_self]
    rw [← Nat.sub_add_cancel hle, hs]
    congr 1
    exact sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (by have := (mem_Icc.mp hj).2; omega : j ≠ k+1)]

private lemma band {k n : ℕ} (hk : 7 ≤ k) (lo : k^2 ≤ n) (hi : n ≤ 3*k^2)
    (hp : n%2 = ((k+1)/2)%2) : hit k n := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
    have cert : ∀ i : Fin 148, 49 ≤ i.val → i.val%2=0 → hit 7 i.val := by decide
    exact cert ⟨n, by omega⟩ lo hp
  | succ k hk ih =>
    apply (step k n).mpr
    by_cases h : n ≤ 3*k^2 + (k+1)
    · refine ⟨0, by decide, ?_⟩
      simp only [zero_add, pow_one]
      have hl : k^2 + (k+1) ≤ n := by nlinarith
      exact ⟨by omega, ih (by omega) (by omega) (by omega)⟩
    · refine ⟨1, by decide, lo, ih (n := n-(k+1)^2) ?_ ?_ ?_⟩
      · have : k^2 + (k+1)^2 ≤ n := by nlinarith [Nat.mul_le_mul_left k hk]
        omega
      · have : n ≤ 3*k^2 + (k+1)^2 := by nlinarith [Nat.mul_le_mul_left k hk]
        omega
      · have par : (k+1)^2%2 = (k+1)%2 := by
          rw [Nat.pow_mod]
          rcases Nat.mod_two_eq_zero_or_one (k+1) with h|h <;> simp [h]
        omega

private def gaps : Finset ℕ := {2,4,7,11,13,19,25,31}

private theorem gap_check : ∀ n ∈ gaps, ∀ k : Fin 8, hit k.val n = false := by decide

private theorem cover {n : ℕ} (hn : 0 < n) (hg : n ∉ gaps) : ∃ k, 0 < k ∧ hit k n := by
  by_cases hs : n < 81
  · have cert : ∀ i : Fin 81, 0 < i.val → i.val ∉ gaps → ∃ k : Fin 9, 0 < k.val ∧ hit k.val i.val := by decide
    obtain ⟨k,h⟩ := cert ⟨n,hs⟩ hn hg
    exact ⟨k,h⟩
  have h9 := Nat.le_sqrt'.mpr (show 9^2 ≤ n by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n.sqrt by omega)
  have h7 : 7 ≤ k := by omega
  have hl := Nat.sqrt_le' n
  have hu := Nat.lt_succ_sqrt' n
  rw [hk] at hl hu
  have bound : n ≤ 3*k^2 := by nlinarith [Nat.mul_le_mul_left k h7]
  by_cases hp : n%2 = ((k+1)/2)%2
  · exact ⟨k, by omega, band h7 (by nlinarith) bound hp⟩
  · exact ⟨k+2, by omega, band (by omega) hl (by nlinarith) (by omega)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a362946.main :=
  gaps.finite_toSet.subset fun n hn => by
    by_contra hg
    obtain ⟨k,hk,h⟩ := cover hn.1 hg
    obtain ⟨e,he⟩ := realize h
    exact hn.2 ⟨k,hk,fun i => (e i).val+1,fun i => Nat.succ_pos _,he⟩
