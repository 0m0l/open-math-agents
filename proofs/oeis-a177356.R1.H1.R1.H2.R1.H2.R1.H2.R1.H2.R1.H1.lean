import OMAReductions.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Based on @StarrySky123123's checkpoint sweep in
-- proofs/oeis-a177356.R1.H2.R2.H1.R4.H1.lean.
-- For base two, wait until the modulus is 3694. Every orbit now
-- belongs to one of the 1847 even residue classes, for any seed.
-- The first 32 transitions leave only 238 distinct nonzero states.
open OMA.S_oeis_a177356

namespace RumorEven

private def step (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | d+1, n, x => step b d (n+1) (b*x%(n+1))

private def jump (b n d : ℕ) (l : List ℕ) :=
  ((l.map (step b d n)).filter (· != 0)).eraseDups

private def sweep (b : ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], _, l => l.isEmpty
  | d::ds, n, l => if l.isEmpty then true else sweep b ds (n+d) (jump b n d l)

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

private theorem zero (b k n : ℕ) : rumorSeq b n 0 k=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rumorSeq,ih,Nat.mul_zero,Nat.zero_mod]

private theorem follow {b n x : ℕ} {l ds : List ℕ}
    (hc : sweep b ds n l=true) (hx : x ∈ l) : rumorSeq b n x ds.sum=0 := by
  induction ds generalizing n x l with
  | nil =>
    simp [sweep] at hc
    simp [hc] at hx
  | cons d ds ih =>
    rw [sweep,if_neg (by simp;intro e;rw [e] at hx;contradiction)] at hc
    rw [List.sum_cons,shift]
    by_cases gone : rumorSeq b n x d=0
    · rw [gone,zero]
    apply ih hc
    rw [jump,List.mem_eraseDups,List.mem_filter,List.mem_map]
    exact ⟨⟨x,hx,step_eq _ _ _ _⟩,by simpa using gone⟩

private def blocks : List ℕ := [32, 32] ++ List.replicate 407 64

set_option maxRecDepth 65000 in
set_option maxHeartbeats 20000000 in
private theorem checked :
    sweep 2 blocks 3694 ((List.range 1847).map (2 * ·)) = true := by
  decide +kernel

theorem extinction (n s : ℕ) (hn : n < 3694) :
    ∃ k : ℕ, rumorSeq 2 n s k = 0 := by
  have mem : rumorSeq 2 n s (3694 - n) ∈ (List.range 1847).map (2 * ·) := by
    obtain ⟨i, e⟩ := Nat.exists_eq_succ_of_ne_zero (show 3694 - n ≠ 0 by omega)
    rw [e, rumorSeq, show i + 1 + n = 2 * 1847 by omega, Nat.mul_mod_mul_left]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 1847)), rfl⟩
  refine ⟨3694 - n + blocks.sum, ?_⟩
  rw [shift, show n + (3694 - n) = 3694 by omega]
  exact follow checked mem

end RumorEven

theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n z _ hn _ _
  exact RumorEven.extinction n z (by omega)
