import OMAReductions.R_oeis_a317058_R1_H2_R1
import Mathlib

theorem sum_range_p (p k : ℕ) [Fact p.Prime] (hk : 0 < k) :
    (∑ i ∈ Finset.range p, ((i : ℕ) : ZMod p) ^ k) = if (p - 1) ∣ k then -1 else 0 := by
  have h1 : (∑ i ∈ Finset.range p, ((i : ℕ) : ZMod p) ^ k) = ∑ x : ZMod p, x ^ k := by
    refine Finset.sum_bij (fun i _ => ((i : ℕ) : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb h
      rw [Finset.mem_range] at ha hb
      have := (ZMod.natCast_eq_natCast_iff' a b p).1 h
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    · intro x _
      exact ⟨x.val, Finset.mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intros; rfl
  rw [h1]
  have h2 : ∑ x : ZMod p, x ^ k = ∑ u : (ZMod p)ˣ, ((u : ZMod p)) ^ k := by
    symm
    refine Finset.sum_bij_ne_zero (fun u _ _ => (u : ZMod p)) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ _ b _ _ h; exact Units.ext h
    · intro x _ hx
      have : x ≠ 0 := by rintro rfl; simp [hk.ne'] at hx
      exact ⟨Units.mk0 x this, Finset.mem_univ _, by simpa using hx, rfl⟩
    · intros; rfl
  rw [h2]
  have := FiniteField.sum_pow_units (ZMod p) k
  rw [ZMod.card] at this
  simpa using this

theorem OMA.solution : OMA.R_oeis_a317058_R1_H2_R1.H1 := by
  intro m k p hk hp hpm
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, rfl⟩ := hpm
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have key : ∀ q : ℕ, (∑ i ∈ Finset.range (p * q), ((i : ℕ) : ZMod p) ^ k) =
      q * ∑ i ∈ Finset.range p, ((i : ℕ) : ZMod p) ^ k := by
    intro q
    induction q with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih]
      have : ∀ x : ℕ, (((p * n + x : ℕ)) : ZMod p) = (x : ZMod p) := by
        intro x; push_cast; simp
      simp only [this]
      push_cast; ring
  have := key q
  push_cast at this
  rw [Nat.mul_div_cancel_left _ hp.pos]
  rw [this, sum_range_p p k hk]
  split_ifs with h
  · push_cast [Nat.cast_sub hp.one_le]; simp
  · simp
