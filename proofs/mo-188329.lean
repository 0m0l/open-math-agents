import OMAStatements.S_mo_188329
import Mathlib

namespace OMA.MO188329

open Polynomial

theorem not_noeth (k : Type) [Field k] (f g : k[X][X] →ₐ[k] k[X]) (hf : ∀ p, f p = p.coeff 0)
    (hg : ∀ p, g p = C ((p.coeff 0).coeff 0)) : ¬ IsNoetherianRing (AlgHom.equalizer f g) := by
  intro hNoeth
  have hφ : ∀ r : AlgHom.equalizer f g,
      (f.comp (AlgHom.equalizer f g).val) r = (r : k[X][X]).coeff 0 := fun r => hf _
  obtain ⟨S, hS⟩ := (isNoetherianRing_iff_ideal_fg _).mp hNoeth
    (RingHom.ker (f.comp (AlgHom.equalizer f g).val))
  have key : ∀ x : AlgHom.equalizer f g,
      x ∈ Submodule.span (AlgHom.equalizer f g) (S : Set (AlgHom.equalizer f g)) →
      (x : k[X][X]).coeff 0 = 0 ∧
      (x : k[X][X]).coeff 1 ∈ Submodule.span k
        ((fun r : AlgHom.equalizer f g => (r : k[X][X]).coeff 1) ''
          (S : Set (AlgHom.equalizer f g))) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      refine ⟨?_, Submodule.subset_span ⟨x, h, rfl⟩⟩
      have hxI : x ∈ RingHom.ker (f.comp (AlgHom.equalizer f g).val) := by
        rw [← hS]
        exact Submodule.subset_span h
      have h0 := RingHom.mem_ker.mp hxI
      rw [hφ] at h0
      exact h0
    | zero => exact ⟨by simp, by simp⟩
    | add x y hx hy ihx ihy =>
      refine ⟨?_, ?_⟩
      · rw [Subalgebra.coe_add, coeff_add, ihx.1, ihy.1, add_zero]
      · rw [Subalgebra.coe_add, coeff_add]
        exact Submodule.add_mem _ ihx.2 ihy.2
    | smul a x hx ih =>
      have ha : (a : k[X][X]).coeff 0 = C (((a : k[X][X]).coeff 0).coeff 0) := by
        have h1 := a.2
        rw [AlgHom.mem_equalizer, hf, hg] at h1
        exact h1
      refine ⟨?_, ?_⟩
      · rw [smul_eq_mul, Subalgebra.coe_mul, mul_coeff_zero, ih.1, mul_zero]
      · rw [smul_eq_mul, Subalgebra.coe_mul, mul_coeff_one, ih.1, mul_zero, add_zero, ha,
          ← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ ih.2
  have hmono : ∀ m : ℕ, (X : k[X]) ^ m ∈ Submodule.span k
      ((fun r : AlgHom.equalizer f g => (r : k[X][X]).coeff 1) ''
        (S : Set (AlgHom.equalizer f g))) := by
    intro m
    have hmem : ((X : k[X][X]) * C ((X : k[X]) ^ m)) ∈ AlgHom.equalizer f g := by
      rw [AlgHom.mem_equalizer, hf, hg, coeff_X_mul_zero, coeff_zero, map_zero]
    have hI : (⟨(X : k[X][X]) * C ((X : k[X]) ^ m), hmem⟩ : AlgHom.equalizer f g) ∈
        RingHom.ker (f.comp (AlgHom.equalizer f g).val) := by
      rw [RingHom.mem_ker, hφ]
      exact coeff_X_mul_zero _
    rw [← hS] at hI
    have h1 : ((X : k[X][X]) * C ((X : k[X]) ^ m)).coeff 1 = (X : k[X]) ^ m := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul, coeff_C_zero]
    rw [← h1]
    exact (key _ hI).2
  have hV : Submodule.span k
      ((fun r : AlgHom.equalizer f g => (r : k[X][X]).coeff 1) ''
        (S : Set (AlgHom.equalizer f g))) ≤
      degreeLT k (S.sup (fun r : AlgHom.equalizer f g => ((r : k[X][X]).coeff 1).natDegree) + 1) := by
    refine Submodule.span_le.mpr ?_
    rintro q ⟨r, hr, rfl⟩
    rw [SetLike.mem_coe, mem_degreeLT]
    have hle : ((r : k[X][X]).coeff 1).natDegree ≤
        S.sup (fun r : AlgHom.equalizer f g => ((r : k[X][X]).coeff 1).natDegree) :=
      Finset.le_sup (f := fun r : AlgHom.equalizer f g => ((r : k[X][X]).coeff 1).natDegree)
        (Finset.mem_coe.mp hr)
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hle)
  have hX := hV (hmono (S.sup (fun r : AlgHom.equalizer f g => ((r : k[X][X]).coeff 1).natDegree) + 1))
  rw [mem_degreeLT, degree_X_pow] at hX
  exact lt_irrefl _ hX

end OMA.MO188329

theorem OMA.solution : type_of% @OMA.S_mo_188329.main := by
  intro k _
  obtain ⟨f, hf⟩ : ∃ f : Polynomial (Polynomial k) →ₐ[k] Polynomial k, ∀ p, f p = p.coeff 0 :=
    ⟨(Polynomial.aeval (R := Polynomial k) (0 : Polynomial k)).restrictScalars k,
      fun p => (Polynomial.coeff_zero_eq_aeval_zero p).symm⟩
  obtain ⟨g, hg⟩ : ∃ g : Polynomial (Polynomial k) →ₐ[k] Polynomial k,
      ∀ p, g p = Polynomial.C ((p.coeff 0).coeff 0) :=
    ⟨(Algebra.ofId k (Polynomial k)).comp ((Polynomial.aeval (0 : k)).comp f), fun p => by
      show algebraMap k (Polynomial k) (Polynomial.aeval (0 : k) (f p)) = _
      rw [← Polynomial.coeff_zero_eq_aeval_zero, hf, ← Polynomial.C_eq_algebraMap]⟩
  have hN := OMA.MO188329.not_noeth k f g hf hg
  refine ⟨f, g, hN, fun hFG => hN ?_⟩
  haveI := (Subalgebra.fg_iff_finiteType _).mp hFG
  exact Algebra.FiniteType.isNoetherianRing k (AlgHom.equalizer f g)
