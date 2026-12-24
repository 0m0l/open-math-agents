import OMAReductions.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Based on the checkpoint sweep by @StarrySky123123 and the proof in PR #354077.
-- Keep zero in the list so the invariant covers every trajectory at every block.
open OMA.S_oeis_a177356

private def step (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | d+1, n, x => step b d (n+1) (b*x%(n+1))

private def sweep : List ℕ → ℕ → List ℕ → Bool
  | [], _, l => l.all (· == 0)
  | d::ds, n, l => sweep ds (n+d) (l.map (step 2 d n)).eraseDups

private theorem shift (b n x d k : ℕ) :
    rumorSeq b n x (d+k) = rumorSeq b (n+d) (rumorSeq b n x d) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,rumorSeq,ih,rumorSeq]
    rw [show d+k+1+n = k+1+(n+d) by omega]

private theorem step_eq (b d n x : ℕ) : step b d n x = rumorSeq b n x d := by
  induction d generalizing n x with
  | zero => rfl
  | succ d ih =>
    rw [step,ih,show d+1=1+d by omega,shift]
    simp only [rumorSeq,Nat.add_comm 1 n]

private theorem follow {ds : List ℕ} {n x : ℕ} {l : List ℕ}
    (h : sweep ds n l = true) (hx : x ∈ l) : rumorSeq 2 n x ds.sum = 0 := by
  induction ds generalizing n x l with
  | nil => exact eq_of_beq (List.all_eq_true.mp h x hx)
  | cons d ds ih =>
    rw [List.sum_cons, shift]
    rw [sweep] at h
    exact ih h (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x, hx, step_eq _ _ _ _⟩))

private def blocks : List ℕ := [32, 32] ++ List.replicate 143 64

set_option maxRecDepth 65000 in
set_option maxHeartbeats 20000000 in
private theorem checked :
    sweep blocks 3072 ((List.range 1536).map (2 * ·)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n s _ hn _ _
  have mem : rumorSeq 2 n s (3072 - n) ∈ (List.range 1536).map (2 * ·) := by
    obtain ⟨i, e⟩ := Nat.exists_eq_succ_of_ne_zero (show 3072 - n ≠ 0 by omega)
    rw [e, rumorSeq, show i + 1 + n = 2 * 1536 by omega, Nat.mul_mod_mul_left]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 1536)), rfl⟩
  refine ⟨3072 - n + blocks.sum, ?_⟩
  rw [shift, show n + (3072 - n) = 3072 by omega]
  exact follow checked mem
