import OMAReductions.R_mo_258197_R2

/- Credit: @bigdegenenergy -/

namespace OMA.Mo258197

private def entry (n i : ℕ) : ℕ := n ^ 2 - n + 1 + 2 * i

-- A composite below (n + 1)^2 has a prime factor at most n, which divides n!.
private def test (n m : ℕ) : Bool := Nat.gcd m (Nat.factorial n) == 1

private theorem test_sound {n m : ℕ} (hm : 2 ≤ m) (hM : m < (n + 1) ^ 2)
    (h : test n m = true) : m.Prime := by
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hp
  have hle : m.minFac ≤ n := by
    by_contra! hgt
    have hh : (n + 1) ^ 2 ≤ m.minFac ^ 2 := by
      gcongr
      omega
    omega
  have hprime := Nat.minFac_prime (by omega : m ≠ 1)
  have hd := Nat.dvd_factorial hprime.pos hle
  have hg : Nat.Coprime m (Nat.factorial n) := beq_iff_eq.mp h
  exact hprime.ne_one (Nat.eq_one_of_dvd_coprimes hg (Nat.minFac_dvd m) hd)

-- For the finite range it suffices to search the first 58 entries of each row.
private def candidates (n : ℕ) : List ℕ :=
  (List.range (min n 58)).filter (fun i => test n (entry n i))

private theorem entry_bounds {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) :
    2 ≤ entry n i ∧ entry n i < (n + 1) ^ 2 := by
  have hpow : 2 * n ≤ n ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right n hn
  have heq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  unfold entry
  rw [heq]
  constructor <;> omega

private theorem sound {n : ℕ} (hn : 2 ≤ n) (h : ((candidates n).take 2).length = 2) :
    ∃ i j : ℕ, i < j ∧ j < n ∧ (entry n i).Prime ∧ (entry n j).Prime := by
  match he : candidates n with
  | i :: j :: _ =>
    have hm (k : ℕ) (hk : k ∈ candidates n) : k < n ∧ (entry n k).Prime := by
      have hk' := List.mem_filter.mp hk
      have hkn := (List.mem_range.mp hk'.1).trans_le (min_le_left ..)
      have hb := entry_bounds hn hkn
      exact ⟨hkn, test_sound hb.1 hb.2 hk'.2⟩
    have hlt : List.Pairwise (· < ·) (candidates n) := List.pairwise_lt_range.filter _
    rw [he] at hlt
    have hi := hm i (by simp [he])
    have hj := hm j (by simp [he])
    exact ⟨i, j, (List.pairwise_cons.mp hlt).1 j (by simp), hj.1, hi.2, hj.2⟩
  | [] => simp [he] at h
  | [_] => simp [he] at h

private def rowCheck (n : ℕ) : Bool := ((candidates n).take 2).length == 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked : (List.range 999).all (fun k => rowCheck (k + 2)) = true := by
  decide +kernel

end OMA.Mo258197

open OMA.Mo258197 in
theorem OMA.solution : OMA.R_mo_258197_R2.H1 := by
  intro n hn hN
  apply sound hn
  have hm : n - 2 ∈ List.range 999 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp checked (n - 2) hm
  rw [show n - 2 + 2 = n by omega] at h
  exact beq_iff_eq.mp h
