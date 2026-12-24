import OMAStatements.S_mo_257906
import Mathlib
namespace OMA_H_S
open OMA.S_mo_257906

variable {L : Type}

lemma key {N : ℕ} {b : L → ℕ → ℕ} {r : ℕ → ℕ} {t : L → ℕ → ℕ} (h : IntegralData N b r t) (l : L) :
    ∀ i, jump b r l i = (t l i : ℤ) := by
  intro i
  induction i with
  | zero => simp [jump, (h.2 l).1]
  | succ i ih =>
    have := (h.2 l).2.2 i
    simp only [jump, ih]
    omega

lemma vanish {N : ℕ} {b : L → ℕ → ℕ} {r : ℕ → ℕ} {t : L → ℕ → ℕ} (h : IntegralData N b r t)
    (hb : ∀ l i, N < i → b l i = 0) (l : L) : ∀ i, N < i → r i = 0 ∧ t l i = 0 := by
  intro i hi
  have h1 := (h.2 l).2.2 i
  rw [hb l i hi] at h1
  omega

end OMA_H_S

open OMA.S_mo_257906 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_257906.main := by
  intro L N b r hb
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨t, ht, -⟩
      constructor
      · refine ht.1.subset ?_
        rintro l ⟨i, hi⟩
        by_contra hc
        simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
        have := (ht.2 l).2.2 i
        rw [hc i, hc (i+1)] at this
        omega
      · intro l
        refine ⟨?_, fun i => ?_⟩
        · rw [key ht, (ht.2 l).2.1]; rfl
        · rw [key ht]; positivity
    · rintro ⟨hf, hj⟩
      have hr : ∀ l : L, ∀ i, N < i → r i = 0 → True := fun _ _ _ _ => trivial
      let t : L → ℕ → ℕ := fun l i => (jump b r l i).toNat
      have ht0 : ∀ l i, (t l i : ℤ) = jump b r l i := fun l i => Int.toNat_of_nonneg ((hj l).2 i)
      have hrec : ∀ l i, (b l i : ℤ) = r i + t l i + t l (i+1) := by
        intro l i
        rw [ht0, ht0]
        simp only [jump]
        omega
      have hN : ∀ l, t l (N+1) = 0 := fun l => by simp [t, (hj l).1]
      have hz : ∀ l : L, ∀ i, N < i → r i = 0 ∧ t l i = 0 := by
        intro l
        have : ∀ k, t l (N+1+k) = 0 ∧ r (N+1+k) = 0 := by
          intro k
          induction k with
          | zero =>
            have h1 := hrec l (N+1)
            rw [hb l (N+1) (by omega), hN l] at h1
            exact ⟨hN l, by simp; omega⟩
          | succ k ih =>
            have h1 := hrec l (N+1+k)
            rw [hb l (N+1+k) (by omega), ih.1, ih.2] at h1
            have h2 : t l (N+1+(k+1)) = 0 := by
              rw [show N+1+(k+1) = N+1+k+1 by omega]; omega
            have h3 := hrec l (N+1+(k+1))
            rw [hb l (N+1+(k+1)) (by omega), h2] at h3
            exact ⟨h2, by omega⟩
        intro i hi
        obtain ⟨k, rfl⟩ : ∃ k, i = N+1+k := ⟨i - (N+1), by omega⟩
        exact ⟨(this k).2, (this k).1⟩
      have htd : IntegralData N b r t := by
        refine ⟨?_, fun l => ⟨by simp [t, jump], hN l, fun i => by exact_mod_cast hrec l i⟩⟩
        refine hf.subset ?_
        rintro l ⟨i, hi⟩
        by_contra hc
        simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
        have : ∀ i, t l i = 0 := by
          intro i
          induction i with
          | zero => simp [t, jump]
          | succ i ih =>
            have := hrec l i
            rw [hc i, ih] at this
            omega
        exact hi (this i)
      refine ⟨t, htd, fun s hs => ?_⟩
      funext l i
      have := key hs l i
      rw [← ht0] at this
      exact_mod_cast this.symm
  · intro t ht l i hi
    exact vanish ht hb l i hi
  · intro t ht hr hbs
    have sym : ∀ l i, i ≤ N+1 → t l i = t l (N+1-i) := by
      intro l i
      induction i with
      | zero => intro _; rw [(ht.2 l).1, Nat.sub_zero, (ht.2 l).2.1]
      | succ i ih =>
        intro hi
        have hi' : i ≤ N := by omega
        have h1 := (ht.2 l).2.2 i
        have h2 := (ht.2 l).2.2 (N-i)
        rw [← hbs l i hi', ← hr i hi', show N-i+1 = N+1-i by omega, ← ih (by omega)] at h2
        rw [show N+1-(i+1) = N-i by omega]
        omega
    refine ⟨sym, fun l m hm => ?_⟩
    have h1 := (ht.2 l).2.2 m
    have h2 := sym l m (by omega)
    rw [show N+1-m = m+1 by omega] at h2
    omega
