import OMAStatements.S_mo_450651
import Mathlib

open OMA.S_mo_450651

theorem OMA.solution : type_of% @OMA.S_mo_450651.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      exact mul_left_cancel₀ Polynomial.X_ne_zero hab
    · intro c
      exact ⟨Polynomial.C c, by simp⟩
    · intro p
      constructor
      · rintro ⟨q, rfl⟩; simp
      · intro h0
        change Polynomial.eval 0 p = 0 at h0
        have hdvd : Polynomial.X ∣ p := by
          rw [show (Polynomial.X : Polynomial K) = Polynomial.X - Polynomial.C 0 by simp,
            Polynomial.dvd_iff_isRoot]
          exact h0
        obtain ⟨q, hq⟩ := hdvd
        exact ⟨q, hq.symm⟩
  · intro K _
    have hmul : ∀ x : DualNum K, mulEps K x = TrivSqZeroExt.inr x.fst := fun x => by
      change (TrivSqZeroExt.inr (R := K) (1 : K) : DualNum K) * x = TrivSqZeroExt.inr x.fst
      apply TrivSqZeroExt.ext
      · simp
      · simp [TrivSqZeroExt.snd_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply LinearMap.ext; intro x
      exact (congrArg (mulEps K) (hmul x)).trans (by rw [hmul]; simp)
    · ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨y, rfl⟩
        rw [hmul y, hmul (TrivSqZeroExt.inr y.fst)]; simp
      · intro hx
        rw [hmul x] at hx
        have hx1 : x.fst = 0 := congrArg TrivSqZeroExt.snd hx
        refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
        rw [hmul]; exact TrivSqZeroExt.ext hx1.symm rfl
    · intro h0
      have := congrArg (fun f : DualNum K →ₗ[DualNum K] DualNum K => (f (TrivSqZeroExt.inl 1)).snd) h0
      rw [hmul] at this
      exact one_ne_zero this
    · intro c; exact ⟨TrivSqZeroExt.inl c, rfl⟩
    · intro x
      constructor
      · rintro ⟨y, rfl⟩; rw [hmul]; rfl
      · intro hx1
        refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
        rw [hmul]; exact TrivSqZeroExt.ext (Eq.symm hx1) rfl
    · intro x; rw [hmul]; rfl
  · intro d e f hserre
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun i : Fin (d + 1) => (⟨d - i.val, by omega⟩ : Fin (d + 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by
        have hv : d - a.val = d - b.val := congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨d - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by change d - (d - j.val) = j.val; omega)⟩)
      (fun i _ => ?_)
    rw [hserre i, ← mul_assoc, ← pow_add]
    have hpar : (-1 : ℤ) ^ i.val = (-1 : ℤ) ^ (d + (d - i.val)) := by
      rw [show d + (d - i.val) = 2 * (d - i.val) + i.val by omega, pow_add, pow_mul]
      norm_num
    rw [hpar]
