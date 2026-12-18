import OMAStatements.S_mo_223702
import Mathlib
-- Credit: @pankajarm

theorem OMA.mo223702_part1 {R : Type*} [CommRing R] (p s : ℕ → R)
    (hrec : ∀ k : ℕ, 1 ≤ k →
      s k + (∑ j ∈ Finset.Ico 1 k, (-1 : R) ^ j * p j * s (k - j)) +
        (-1 : R) ^ k * (k : R) * p k = 0)
    (hp : ∀ k : ℕ, 1 ≤ k → p k = 0) (k : ℕ) (hk : 1 ≤ k) : s k = 0 := by
  have h := hrec k hk
  have hsum : (∑ j ∈ Finset.Ico 1 k, (-1 : R) ^ j * p j * s (k - j)) = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [hp j (Finset.mem_Ico.1 hj).1]
    ring
  rw [hsum, hp k hk] at h
  simpa using h

theorem OMA.mo223702_part2 {A : Type*} [AddCommGroup A] {R : Type*} [CommRing R]
    (ph : OMA.S_mo_223702.RatOf A → (ℕ → R))
    (hinj : Function.Injective ph) (h0 : ph (OMA.S_mo_223702.toRat (0 : A)) = 0)
    (a : A) (p : ℕ → R) (ha0 : ph (OMA.S_mo_223702.toRat a) 0 = 0)
    (hrec : ∀ k : ℕ, 1 ≤ k →
      ph (OMA.S_mo_223702.toRat a) k +
        (∑ j ∈ Finset.Ico 1 k, (-1 : R) ^ j * p j * ph (OMA.S_mo_223702.toRat a) (k - j)) +
        (-1 : R) ^ k * (k : R) * p k = 0)
    (hp : ∀ k : ℕ, 1 ≤ k → p k = 0) : ∃ N : ℕ, 0 < N ∧ N • a = 0 := by
  have hz : ph (OMA.S_mo_223702.toRat a) = ph (OMA.S_mo_223702.toRat (0 : A)) := by
    rw [h0]
    funext k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact ha0
    · exact OMA.mo223702_part1 p _ hrec hp k hk
  have heq := hinj hz
  obtain ⟨r, hr⟩ := Quotient.exact heq
  refine ⟨r.1 * (1 : ℕ+).1, Nat.mul_pos r.2 Nat.one_pos, ?_⟩
  rw [hr]
  exact smul_zero _

theorem OMA.solution : type_of% @OMA.S_mo_223702.main :=
  ⟨fun p s hrec hp k hk => OMA.mo223702_part1 p s hrec hp k hk,
    fun ph hinj h0 a p ha0 hrec hp => OMA.mo223702_part2 ph hinj h0 a p ha0 hrec hp⟩
