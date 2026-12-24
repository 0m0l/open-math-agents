import OMAStatements.S_mo_116540
import Mathlib

namespace OMA_H_S

open Finset

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def sol (T : M →ₗ[R] M) (f : ℕ → M) (d n : ℕ) : M :=
  ∑ k ∈ range d, (T ^ k) (f (n+1+k))

lemma sol_rec (T : M →ₗ[R] M) (f : ℕ → M) (d : ℕ) (hd : ∀ n, d ≤ n → f n = 0) (n : ℕ) :
    f (n+1) = sol T f d n - T (sol T f d (n+1)) := by
  have h1 : sol T f d n = ∑ k ∈ range (d+1), (T ^ k) (f (n+1+k)) := by
    rw [sum_range_succ, hd (n+1+d) (by omega), map_zero, add_zero]; rfl
  have h2 : T (sol T f d (n+1)) = ∑ k ∈ range d, (T ^ (k+1)) (f (n+1+(k+1))) := by
    unfold sol
    rw [map_sum]
    refine sum_congr rfl (fun k _ => ?_)
    rw [pow_succ', Module.End.mul_apply]
    congr 3
    omega
  rw [h1, h2, sum_range_succ']
  simp


end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_116540.main := by
  intro R M _ _ _ T f hf
  constructor
  · obtain ⟨d, hd⟩ := hf
    have hs := OMA_H_S.sol_rec T f d hd
    have hfin : ∀ n, d ≤ n → OMA_H_S.sol T f d n = 0 := by
      intro n hn
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [hd _ (by omega), map_zero]
    refine ⟨(f 0 + T (OMA_H_S.sol T f d 0), OMA_H_S.sol T f d), ⟨⟨d, hfin⟩, by simp, hs⟩, ?_⟩
    rintro ⟨c, g⟩ ⟨⟨e, he⟩, h0, h⟩
    simp only at he h0 h
    have key : g = OMA_H_S.sol T f d := by
      have step : ∀ n, g n - OMA_H_S.sol T f d n = T (g (n+1) - OMA_H_S.sol T f d (n+1)) := by
        intro n
        have a := h n
        rw [hs n] at a
        rw [map_sub]
        rw [sub_eq_sub_iff_sub_eq_sub] at a
        rw [← neg_sub, a, neg_sub]
      have zero : ∀ k n, max d e ≤ n + k → g n - OMA_H_S.sol T f d n = 0 := by
        intro k
        induction k with
        | zero =>
          intro n hn
          rw [he n (by omega), hfin n (by omega), sub_zero]
        | succ k ih =>
          intro n hn
          rw [step n, ih (n+1) (by omega), map_zero]
      funext n
      exact sub_eq_zero.mp (zero (max d e) n (by omega))
    subst key
    rw [Prod.mk.injEq]
    exact ⟨by rw [h0]; simp, rfl⟩
  · intro N _ _ S u hu p hp
    obtain ⟨⟨e, he⟩, h0, h⟩ := hp
    refine ⟨⟨e, fun n hn => by simp [he n hn]⟩, ?_, fun n => ?_⟩
    · simp [h0, hu]
    · simp [h n, hu]
