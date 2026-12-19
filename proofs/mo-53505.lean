import OMAStatements.S_mo_53505
import Mathlib

open OMA.S_mo_53505

namespace M53505

theorem per_iter (f : ℕ → ZMod 2) (m : ℕ) (hf : ∀ n, f (n + m) = f n) :
    ∀ k n, f (n + k * m) = f n := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih => intro n; rw [Nat.succ_mul, ← Nat.add_assoc, hf, ih]

theorem part1 : ∀ f ∈ periodic, f ∈ finSupp → f = 0 := by
  rintro f ⟨m, hm, hf⟩ ⟨N, hN⟩
  funext n
  rw [← per_iter f m hf N n]
  exact hN _ (by nlinarith)

noncomputable def hsq (n : ℕ) : ZMod 2 := by
  classical
  exact if ∃ t, t * t = n then 1 else 0

theorem hsq_not_eventually_periodic (N m : ℕ) (hm : 1 ≤ m)
    (h : ∀ n, N ≤ n → hsq (n + m) = hsq n) : False := by
  classical
  set s := N + m with hs
  have h1 : hsq (s * s) = 1 := by
    unfold hsq; rw [if_pos ⟨s, rfl⟩]
  have h2 := h (s * s) (by nlinarith)
  rw [h1] at h2
  unfold hsq at h2
  split_ifs at h2 with hc
  · exact Nat.not_exists_sq (m := s) (by omega) (by nlinarith) hc
  · exact absurd h2 (by decide)

theorem per_add {f g : ℕ → ZMod 2} (hf : f ∈ periodic) (hg : g ∈ periodic) : f + g ∈ periodic := by
  obtain ⟨m1, hm1, h1⟩ := hf
  obtain ⟨m2, hm2, h2⟩ := hg
  refine ⟨m1 * m2, Nat.one_le_iff_ne_zero.mpr (by positivity), fun n => ?_⟩
  simp only [Pi.add_apply]
  rw [show m1 * m2 = m2 * m1 from Nat.mul_comm _ _, per_iter f m1 h1 m2 n,
    Nat.mul_comm, per_iter g m2 h2 m1 n]

theorem per_zero : (0 : ℕ → ZMod 2) ∈ periodic := ⟨1, le_rfl, fun _ => rfl⟩

theorem two_eq (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

def K : AddSubgroup (ℕ → ZMod 2) where
  carrier := {f | ∃ p ∈ periodic, f = p ∨ f = p + hsq}
  zero_mem' := ⟨0, per_zero, Or.inl rfl⟩
  add_mem' := by
    rintro f g ⟨p, hp, hf⟩ ⟨q, hq, hg⟩
    rcases hf with hf | hf <;> rcases hg with hg | hg <;> subst f g
    · exact ⟨p + q, per_add hp hq, Or.inl rfl⟩
    · exact ⟨p + q, per_add hp hq, Or.inr (by abel)⟩
    · exact ⟨p + q, per_add hp hq, Or.inr (by abel)⟩
    · refine ⟨p + q, per_add hp hq, Or.inl ?_⟩
      funext n; simp only [Pi.add_apply]
      linear_combination two_eq (hsq n)
  neg_mem' := by
    rintro f ⟨p, hp, hf⟩
    rcases hf with hf | hf <;> subst f
    · refine ⟨p, hp, Or.inl ?_⟩; funext n; simp only [Pi.neg_apply]
      linear_combination -(two_eq (p n))
    · refine ⟨p, hp, Or.inr ?_⟩; funext n; simp only [Pi.neg_apply, Pi.add_apply]
      linear_combination -(two_eq (p n)) - two_eq (hsq n)

end M53505

open M53505

theorem OMA.solution : type_of% @OMA.S_mo_53505.main := by
  refine ⟨part1, K, fun f hf => ⟨f, hf, Or.inl rfl⟩, ⟨hsq, ⟨0, per_zero, Or.inr (by simp)⟩, ?_⟩, ?_⟩
  · rintro ⟨m, hm, h⟩
    exact hsq_not_eventually_periodic 0 m hm (fun n _ => h n)
  · rintro f ⟨p, hp, hf⟩ hfs
    rcases hf with hf | hf <;> subst f
    · exact part1 p hp hfs
    · exfalso
      obtain ⟨m, hm, hpm⟩ := hp
      obtain ⟨N, hN⟩ := hfs
      apply hsq_not_eventually_periodic N m hm
      intro n hn
      have e1 := hN n hn
      have e2 := hN (n + m) (by omega)
      simp only [Pi.add_apply] at e1 e2
      rw [hpm] at e2
      linear_combination e2 - e1
