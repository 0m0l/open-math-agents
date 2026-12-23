import OMAReductions.R_oeis_a309129_R2

-- Step oeis-a309129.R2.H4
-- Credit: @meat-daemon-404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a309129.R2.lean
-- The period doubling argument adapts @Zac0dev's sieve for A084562.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a084562.R1.H2.lean
namespace OMA.ExcludeWindow

-- A single period lists negative nonzero squares. Doubling produces a
-- repeated mask. Shifting by lo mod p aligns bit zero with the block start.
private def stripe (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => stripe p j |||
      (if (j+1)^2 % p = 0 then 0 else 2^(p - (j+1)^2 % p))

private def tile (p : ℕ) : ℕ → ℕ
  | 0 => stripe p (p/2)
  | i+1 => let t := tile p i; t ||| (t <<< (p * 2^i))

private def primes : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

private def sieve (lo len : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps =>
    if p*p ≤ lo ∧ 2 < p ∧ p.minFac = p then
      (tile p ((len / p + 1).log2 + 1) >>> (lo % p)) ||| sieve lo len ps
    else sieve lo len ps

private def full (lo len : ℕ) : Bool :=
  sieve lo len primes % (1 <<< len) == (1 <<< len) - 1

private def block (i : ℕ) := full (13000 + 999870*i) 999870

-- A mark at residue r certifies that r is nonzero and -r is a square modulo p.
private def Mark (p r : ℕ) : Prop := r ≠ 0 ∧ ∃ x : ℕ, r + x^2 % p = p

private theorem stripe_sound {p n i : ℕ} (hp : 0 < p)
    (h : (stripe p n).testBit i) : Mark p (i % p) := by
  induction n with
  | zero => simp [stripe] at h
  | succ j ih =>
    simp only [stripe, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    split at h
    · simp at h
    · simp [Nat.testBit_two_pow] at h
      subst i
      have := Nat.mod_lt ((j+1)^2) hp
      rw [Nat.mod_eq_of_lt (by omega : p - (j+1)^2 % p < p)]
      exact ⟨by omega,j+1,by omega⟩

private theorem tile_sound {p n i : ℕ} (hp : 0 < p)
    (h : (tile p n).testBit i) : Mark p (i % p) := by
  induction n generalizing i with
  | zero => exact stripe_sound hp h
  | succ j ih =>
    simp only [tile, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle,h⟩
    · exact ih h
    have e := ih h
    rw [← Nat.add_mul_mod_self_left (i-p*2^j) p (2^j), Nat.sub_add_cancel hle] at e
    exact e

private theorem sieve_sound {lo len i : ℕ} {ps : List ℕ}
    (h : (sieve lo len ps).testBit i) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p*p ≤ lo ∧ Mark p ((lo+i) % p) := by
  induction ps with
  | nil => simp [sieve] at h
  | cons p ps ih =>
    rw [sieve] at h
    split at h
    · rename_i ht
      obtain ⟨hle,hp,hfac⟩ := ht
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
      rcases h with h | h
      · have e := tile_sound (show 0 < p by omega) h
        rw [Nat.mod_add_mod] at e
        exact ⟨p,Nat.prime_def_minFac.mpr ⟨hp.le,hfac⟩,hp.ne',hle,e⟩
      · exact ih h
    · exact ih h

private theorem exclude {lo len k : ℕ} (cert : full lo len = true)
    (hl : lo ≤ k) (hu : k < lo+len) : ¬ OMA.S_oeis_a309129.IsTerm k := by
  unfold full at cert
  have hm := beq_iff_eq.mp cert
  change sieve lo len primes % (1 <<< len) = (1 <<< len) - 1 at hm
  rw [Nat.shiftLeft_eq, one_mul] at hm
  have hb : (sieve lo len primes % 2^len).testBit (k-lo) := by
    rw [hm, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hb
  obtain ⟨p,hp,h2,hs,h⟩ := sieve_sound hb.2
  rw [Nat.add_sub_of_le hl] at h
  obtain ⟨hn,x,hx⟩ := h
  intro ht
  apply ht.2 p hp h2 (hs.trans hl) (fun d => hn (Nat.mod_eq_zero_of_dvd d))
  push_cast
  have hz := congrArg (fun t : ℕ => (t : ZMod p)) hx
  simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_self] at hz
  refine ⟨(x : ZMod p), ?_⟩
  rw [← sq]
  linear_combination -hz

-- The two initial windows admit fewer primes because p² must be at most k.
-- Splitting the rest into 100 blocks bounds the size of each bit operation.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem covers :
    full 1849 1151 = true ∧ full 3000 10000 = true ∧
    (List.range 100).all block = true := by decide +kernel

end OMA.ExcludeWindow

open OMA.ExcludeWindow in
theorem OMA.solution : OMA.R_oeis_a309129_R2.H4 := by
  intro k hlo hhi
  by_cases h : k < 3000
  · exact exclude covers.1 (by omega) (by omega)
  by_cases h' : k < 13000
  · exact exclude covers.2.1 (by omega) (by omega)
  let i := (k - 13000) / 999870
  have hi : i < 100 := by dsimp [i]; omega
  have ok := List.all_eq_true.mp covers.2.2 i (List.mem_range.mpr hi)
  unfold block at ok
  exact exclude ok (by dsimp [i]; omega) (by dsimp [i]; omega)
