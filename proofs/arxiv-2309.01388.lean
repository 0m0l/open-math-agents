import OMAStatements.S_arxiv_2309_01388
/- References:
Jarod Alper, Jack Hall, David Benjamin Lim, Coherently complete algebraic stacks in positive characteristic, Lemma 7.13 (2023), https://arxiv.org/abs/2309.01388
-/
import Mathlib

open LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01388.main := by
  intro k A _ _ _ m g l r generates x x₀ orbit weights hasLimit limitValue fixed
  classical
  let N := (Finset.univ : Finset (Fin m)).sup (fun i => (-(r i)).toNat) + 1
  refine ⟨N, ?_⟩
  intro n hn
  let L : Polynomial k →ₐ[k] LaurentPolynomial k := Polynomial.toLaurentAlg
  have hL : Function.Injective L := Polynomial.toLaurent_injective
  have lifts (i : Fin m) : ∃ p : Polynomial k,
      L p = orbit n (g i) ∧ Polynomial.aeval (0 : k) p = x₀ (g i) := by
    rw [weights, limitValue]
    by_cases hx : x (g i) = 0
    · exact ⟨0, by simp [hx], by simp [hx]⟩
    by_cases hl : l i = 0
    · have hr := fixed i (by simpa [limitValue, hl] using hx)
      exact ⟨Polynomial.C (x (g i)), by simp [L, hl, hr], by simp [hl]⟩
    have hpos : 1 ≤ l i := by have := hasLimit i hx; omega
    have hb : (-(r i)).toNat ≤ (Finset.univ : Finset (Fin m)).sup
        (fun j => (-(r j)).toNat) := Finset.le_sup (f := fun j => (-(r j)).toNat) (Finset.mem_univ i)
    have hnr : -(r i) < (n : ℤ) := by dsimp [N] at hn; omega
    have hm := mul_le_mul_of_nonneg_left hpos (Int.natCast_nonneg n)
    let e := (n : ℤ) * l i + r i
    have he : 0 < e := by dsimp [e]; simp only [mul_one] at hm; omega
    have he' : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he.le
    have hne : e.toNat ≠ 0 := by omega
    refine ⟨Polynomial.C (x (g i)) * Polynomial.X ^ e.toNat, ?_, by simp [hl, hne]⟩
    change Polynomial.toLaurent _ = _
    rw [map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
    congr 1
    change T 1 ^ e.toNat = T e
    rw [← he']
    simp
  let S := L.range.comap (orbit n)
  have hS : Algebra.adjoin k (Set.range g) ≤ S := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, _⟩ := lifts i
    exact ⟨p, hp⟩
  rw [generates] at hS
  let E := AlgEquiv.ofInjective L hL
  let f := E.symm.toAlgHom.comp ((orbit n).codRestrict L.range
    (fun a => hS (show a ∈ (⊤ : Subalgebra k A) from trivial)))
  have hf (a : A) : L (f a) = orbit n a :=
    congrArg Subtype.val (E.apply_symm_apply _)
  refine ⟨f, AlgHom.ext hf, AlgHom.ext_of_adjoin_eq_top generates ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨p, hp, hp₀⟩ := lifts i
  change Polynomial.aeval (0 : k) (f (g i)) = _
  rw [hL ((hf _).trans hp.symm), hp₀]
