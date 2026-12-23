import OMAReductions.R_oeis_a208494_R1

/-!
Six closed interval certificates for the bounded separating-prime hypothesis.
Credit: @kimihiro64. Builds on @zianyan233's merged reduction.
Each row proves distinct modular factorial residues at its upper endpoint.
The size bound is checked at the lower endpoint and transported monotonically.
-/

namespace OMA.R_oeis_a208494_R1_H1_R1

open OMA.R_oeis_a208494_R1

private def residue (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | k + 1 => ((k + 1) * residue p k) % p

private theorem residue_eq (p k : ℕ) : residue p k = k.factorial % p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [residue, Nat.factorial_succ, ih]
    conv_lhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private def residues (p n : ℕ) : List ℕ := (List.range n).map (fun i => residue p (i + 1))

private def ordered (p n : ℕ) : List ℕ :=
  (residues p n).insertionSort (· ≤ ·)

private theorem ordered_works (p k : ℕ) (h : (ordered p k).IsChain (· < ·)) :
    Set.InjOn (fun i : ℕ => i.factorial % p) (Set.Icc 1 k) := by
  have hpw := List.isChain_iff_pairwise.mp h
  have hnd : (ordered p k).Nodup := hpw.imp (fun hlt => Nat.ne_of_lt hlt)
  have per := List.perm_insertionSort (· ≤ ·) (residues p k)
  have hn : (residues p k).Nodup := per.nodup_iff.mp hnd
  have hi := (List.nodup_map_iff_inj_on (f := fun i => residue p (i + 1)) List.nodup_range).mp hn
  intro x hx y hy he
  obtain ⟨hx1,hx2⟩ := hx
  obtain ⟨hy1,hy2⟩ := hy
  have hex : x - 1 + 1 = x := by omega
  have hey : y - 1 + 1 = y := by omega
  have hm := hi (x-1) (List.mem_range.mpr (by omega)) (y-1)
    (List.mem_range.mpr (by omega)) (by rw [hex, hey, residue_eq, residue_eq]; exact he)
  omega

private def Good (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ n + 3 ≤ p ∧ 2 * p ≤ n ^ 2 ∧
    ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
      ¬ ((i + 1).ascFactorial (j - i) ≡ 1 [MOD p])

private theorem worksBetween {lo hi p : ℕ}
    (pr : p.Prime) (size : 2 * p ≤ lo ^ 2) (room : hi + 3 ≤ p)
    (orderedHi : (ordered p hi).IsChain (· < ·))
    (n : ℕ) (hlo : lo ≤ n) (hhi : n ≤ hi) : Good n := by
  refine ⟨p,pr,by omega,size.trans (Nat.pow_le_pow_left hlo 2),?_⟩
  exact (prime_separates_iff pr (by omega)).mp
    (Set.InjOn.mono (Set.Icc_subset_Icc_right hhi) (ordered_works p hi orderedHi))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem block0 (n : ℕ) (l : 13 ≤ n) (u : n ≤ 18) : Good n :=
  worksBetween (p := 83) (hi := 18) (lo := 13)
    (by norm_num) (by decide) (by decide) (by unfold ordered residues; decide +kernel) n l u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem block1 (n : ℕ) (l : 19 ≤ n) (u : n ≤ 28) : Good n :=
  worksBetween (p := 179) (hi := 28) (lo := 19)
    (by norm_num) (by decide) (by decide) (by unfold ordered residues; decide +kernel) n l u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem block2 (n : ℕ) (l : 29 ≤ n) (u : n ≤ 47) : Good n :=
  worksBetween (p := 383) (hi := 47) (lo := 29)
    (by norm_num) (by decide) (by decide) (by unfold ordered residues; decide +kernel) n l u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem block3 (n : ℕ) (l : 48 ≤ n) (u : n ≤ 110) : Good n :=
  worksBetween (p := 1013) (hi := 110) (lo := 48)
    (by norm_num) (by decide) (by decide) (by unfold ordered residues; decide +kernel) n l u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem block4 (n : ℕ) (l : 111 ≤ n) (u : n ≤ 258) : Good n :=
  worksBetween (p := 5693) (hi := 258) (lo := 111)
    (by norm_num) (by decide) (by decide) (by unfold ordered residues; decide +kernel) n l u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem block5 (n : ℕ) (l : 259 ≤ n) (u : n ≤ 512) : Good n :=
  worksBetween (p := 25447) (hi := 512) (lo := 259)
    (by norm_num) (by decide) (by decide) (by unfold ordered residues; decide +kernel) n l u

/-- The bounded separating-prime condition in the next finite block. -/
def H1 : Prop := ∀ n : ℕ, 512 < n → n ≤ 1024 → Good n

/-- The remaining unbounded separating-prime condition. -/
def H2 : Prop := ∀ n : ℕ, 1024 < n → Good n

theorem main : H1 → H2 → OMA.R_oeis_a208494_R1.H1 := by
  intro next tail n hn
  by_cases h0 : n ≤ 18
  · exact block0 n (by omega) h0
  by_cases h1 : n ≤ 28
  · exact block1 n (by omega) h1
  by_cases h2 : n ≤ 47
  · exact block2 n (by omega) h2
  by_cases h3 : n ≤ 110
  · exact block3 n (by omega) h3
  by_cases h4 : n ≤ 258
  · exact block4 n (by omega) h4
  by_cases h5 : n ≤ 512
  · exact block5 n (by omega) h5
  by_cases h6 : n ≤ 1024
  · exact next n (by omega) h6
  · exact tail n (by omega)

end OMA.R_oeis_a208494_R1_H1_R1

