import OMAReductions.R_wpc_morton_silverman_R1_H2_R1

namespace OMA.R_wpc_morton_silverman_R1_H2_R1_H2_R1

open OMA.S_wpc_morton_silverman
open Polynomial

private lemma act_none_of_poly {K : Type} [Field K] {p q : K[X]} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : max p.natDegree q.natDegree = d) (hq : q.natDegree = 0) :
    act p q none = none := by
  have hlt : q.natDegree < p.natDegree := by omega
  simp [act, hlt]

private lemma iterate_none_of_poly {K : Type} [Field K] {p q : K[X]} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : max p.natDegree q.natDegree = d) (hq : q.natDegree = 0) :
    ∀ m : ℕ, (act p q)^[m] none = none := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    exact act_none_of_poly hd hdeg hq

private lemma periodic_iterate_mono {α : Type} (f : α → α) {x : α} {k m M : ℕ}
    (hmM : m ≤ M) (hper : f^[k] (f^[m] x) = f^[m] x) :
    f^[k] (f^[M] x) = f^[M] x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmM
  have h1 : f^[m + r] x = f^[r] (f^[m] x) := by
    rw [Nat.add_comm, Function.iterate_add_apply]
  rw [h1]
  have hcomm : f^[k] (f^[r] (f^[m] x)) = f^[r] (f^[k] (f^[m] x)) := by
    rw [← Function.iterate_add_apply, Nat.add_comm k r, Function.iterate_add_apply]
  rw [hcomm, hper]

/-- Uniform preperiodic tail length for polynomial maps (`q.natDegree = 0`) at affine points. -/
def H1 : Prop :=
  ∀ d D : ℕ, 2 ≤ d → 2 ≤ D → ∃ L : ℕ,
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = D →
      ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree = d → q.natDegree = 0 →
        ∀ a : K, IsPreperiodic (act p q) (some a) →
          ∃ k : ℕ, 0 < k ∧ (act p q)^[k] ((act p q)^[L] (some a)) = (act p q)^[L] (some a)

/-- Uniform preperiodic tail length for genuinely rational maps with poles (`1 ≤ q.natDegree`). -/
def H2 : Prop :=
  ∀ d D : ℕ, 2 ≤ d → 2 ≤ D → ∃ L : ℕ,
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = D →
      ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree = d → 1 ≤ q.natDegree →
        ∀ x : Option K, IsPreperiodic (act p q) x →
          ∃ k : ℕ, 0 < k ∧ (act p q)^[k] ((act p q)^[L] x) = (act p q)^[L] x

theorem main : H1 → H2 → OMA.R_wpc_morton_silverman_R1_H2_R1.H2 := by
  intro hPoly hRat d D hd hD
  obtain ⟨L₁, hL₁⟩ := hPoly d D hd hD
  obtain ⟨L₂, hL₂⟩ := hRat d D hd hD
  refine ⟨max L₁ L₂, ?_⟩
  intro K _ _ hKD p q hcp hdeg x hx
  by_cases hq : q.natDegree = 0
  · cases x with
    | none =>
      refine ⟨1, one_pos, ?_⟩
      rw [iterate_none_of_poly hd hdeg hq (max L₁ L₂), Function.iterate_one]
      exact act_none_of_poly hd hdeg hq
    | some a =>
      obtain ⟨k, hk, hper⟩ := hL₁ K hKD p q hcp hdeg hq a hx
      exact ⟨k, hk, periodic_iterate_mono (act p q) (Nat.le_max_left L₁ L₂) hper⟩
  · have hq1 : 1 ≤ q.natDegree := by omega
    obtain ⟨k, hk, hper⟩ := hL₂ K hKD p q hcp hdeg hq1 x hx
    exact ⟨k, hk, periodic_iterate_mono (act p q) (Nat.le_max_right L₁ L₂) hper⟩

end OMA.R_wpc_morton_silverman_R1_H2_R1_H2_R1
