import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R4

-- Step oeis-a177356.R1.H2.R2.H1.R4.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A177356
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/572e11ebc6349f1d0ab3fb223f0230b1ab861326/reductions/oeis-a177356.R1.H2.R2.lean

/-!
# Uniform extinction through offset 1024

Following the earlier anchor argument, wait for the first multiple
of b strictly beyond the entire offset interval. Every orbit is then
at a multiple of b. Sweep all those states at once, deleting zeros
and coalescing equal states after each block. Five short initial
blocks shrink the lists. The remaining blocks have length 64.

The theorem at_checkpoint treats arbitrary starting values and gives
one explicit time. No table of stopping times or intermediate lists
is needed. The step in the parent asks only for offsets 257 to 384.
-/

open OMA.S_oeis_a177356

namespace RumorBatch

private def step (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | d+1, n, x => step b d (n+1) (b*x%(n+1))

private def jump (b n d : ℕ) (l : List ℕ) :=
  ((l.map (step b d n)).filter (· != 0)).eraseDups

private def sweep (b : ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], _, l => l.isEmpty
  | d::ds, n, l => if l.isEmpty then true else sweep b ds (n+d) (jump b n d l)

private def check (b : ℕ) :=
  sweep b ([4,4,8,16,32] ++ List.replicate 720 64)
    (b*(1024/b+1)) ((List.range (1024/b+1)).map (b*·))


set_option maxRecDepth 65000 in
set_option maxHeartbeats 20000000 in
private theorem checked (b : ℕ) (lo : 3 ≤ b) (hi : b ≤ 256) : check b = true := by
  interval_cases b <;> decide +kernel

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

set_option maxRecDepth 8000 in
theorem at_checkpoint (b n s : ℕ) (lo : 3 ≤ b) (hi : b ≤ 256) (hn : n ≤ 1024)
    :
    rumorSeq b n s (b*(1024/b+1)-n+46144)=0 := by
  let q := b*(1024/b+1)
  have rem := Nat.mod_lt 1024 (by omega : 0 < b)
  have large : 1024 < q := by
    unfold q
    rw [Nat.mul_add,mul_one]
    have := Nat.div_add_mod 1024 b
    omega
  have mem : rumorSeq b n s (q-n) ∈ (List.range (1024/b+1)).map (b*·) := by
    obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (show q-n ≠ 0 by omega)
    rw [e,rumorSeq,show i+1+n=q by omega]
    unfold q
    rw [Nat.mul_mod_mul_left]
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _)),rfl⟩
  have go := follow (ds:=[4,4,8,16,32] ++ List.replicate 720 64) (n:=q) (checked b lo hi) mem
  have e : ([4,4,8,16,32] ++ List.replicate 720 64 : List ℕ).sum=46144 := by decide +kernel
  rw [shift,show n+(b*(1024/b+1)-n)=q by change n+(q-n)=q;omega]
  exact (congrArg (rumorSeq b q (rumorSeq b n s (q-n))) e.symm).trans go

end RumorBatch

theorem OMA.solution : OMA.R_oeis_a177356_R1_H2_R2_H1_R4.H1 := by
  intro b n s lo hi _ hn _ _
  exact ⟨_,RumorBatch.at_checkpoint b n s lo hi (by omega)⟩
