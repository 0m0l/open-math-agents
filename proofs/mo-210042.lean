import OMAStatements.S_mo_210042
import Mathlib

open Polynomial Set

private lemma fiber {F : Type*} [Field F] (a : F) :
    Function.Surjective (fun f : F[X] => (C a * X - 1) * f) ↔ a = 0 := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h 1
    by_contra hn
    have hh := congrArg (Polynomial.eval a⁻¹) hf
    simp [eval_mul, eval_sub, hn] at hh
  · rintro rfl g
    exact ⟨-g, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_210042.main := by
  intro k _
  dsimp only
  have heq : {p : PrimeSpectrum k[X] | Function.Surjective (fun f : p.asIdeal.ResidueField[X] => (C (algebraMap k[X] p.asIdeal.ResidueField X) * X - 1) * f)} = {p | X ∈ p.asIdeal} := by
    ext p
    exact (fiber _).trans Ideal.algebraMap_residueField_eq_zero
  rw [heq]
  let p : PrimeSpectrum k[X] := ⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).2 prime_X⟩
  have hp : X ∈ p.asIdeal := Ideal.subset_span (Set.mem_singleton _)
  refine ⟨rfl, ⟨p, hp⟩, ?_⟩
  intro ho
  let q : PrimeSpectrum k[X] := ⟨⊥, Ideal.bot_prime⟩
  have hs : q ⤳ p := (PrimeSpectrum.le_iff_specializes q p).1 ((PrimeSpectrum.asIdeal_le_asIdeal q p).1 bot_le)
  have hq := hs.mem_open ho hp
  exact X_ne_zero (show (X : k[X]) ∈ (⊥ : Ideal k[X]) from hq)
