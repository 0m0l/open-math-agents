import OMAStatements.S_mo_240260
import Mathlib

-- Builds on @ivillar’s main proof, @caa1982’s #25540 and @idontlikefruit’s #191304.
-- David E Speyer suggested the sign coloring on MathOverflow.
-- Coloring directly by integer units uses the standard finite-color cardinality API.

open OMA.S_mo_240260

lemma mo240260_sign {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : ∃ a b : Fin n, b.val = a.val + 1 ∧ τ = Equiv.swap a b * σ) :
    Equiv.Perm.sign σ ≠ Equiv.Perm.sign τ := by
  obtain ⟨a, b, hab, rfl⟩ := h
  have hne : a ≠ b := by intro h; rw [h] at hab; omega
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]; simp

theorem OMA.solution : type_of% @OMA.S_mo_240260.main := by
  intro n hn
  apply le_antisymm
  · let C : (permutahedronGraph n).Coloring ℤˣ := SimpleGraph.Coloring.mk Equiv.Perm.sign
      fun h => h.2.elim mo240260_sign fun e => (mo240260_sign e).symm
    simpa using C.colorable.chromaticNumber_le
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    let τ : Equiv.Perm (Fin n) := Equiv.swap a b * 1
    have h : ∃ i j : Fin n, j.val = i.val + 1 ∧ τ = Equiv.swap i j * 1 := ⟨a,b,rfl,rfl⟩
    have hadj : (permutahedronGraph n).Adj 1 τ :=
      ⟨fun e => mo240260_sign h (congrArg Equiv.Perm.sign e), Or.inl h⟩
    exact SimpleGraph.two_le_chromaticNumber_of_adj hadj
