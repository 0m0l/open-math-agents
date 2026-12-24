import OMAStatements.S_mo_400701
import Mathlib

open Module Set

theorem OMA.solution : type_of% @OMA.S_mo_400701.main := by
  classical
  intro p _ F _ _ _ d hd
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  let a : F := g
  have hpower {x : F} (hx : x ≠ 0) : ∃ n : ℕ, a ^ n = x := by
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 (hg (Units.mk0 x hx))
    exact ⟨n, by simpa [a] using congrArg (fun u : Fˣ => (u : F)) hn⟩

  have hadjoin : Algebra.adjoin (ZMod p) ({a} : Set F) = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x = 0
    · subst x
      exact ZeroMemClass.zero_mem _
    obtain ⟨n, rfl⟩ := hpower hx
    exact pow_mem (Algebra.subset_adjoin (mem_singleton a)) n

  let pb := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite (ZMod p) a) hadjoin
  let b := pb.basis.reindex (finCongr pb.finrank.symm)
  have hb (i : Fin (finrank (ZMod p) F)) : b i = a ^ (i : ℕ) := by
    have hgen : pb.gen = a := PowerBasis.ofAdjoinEqTop_gen _ _
    simp only [b, Basis.reindex_apply, PowerBasis.basis_eq_pow, finCongr_symm,
      finCongr_apply_coe, hgen]

  let allPowers := Submodule.span (ZMod p) (range fun x : F => x ^ d)
  let basisPowers (c : Basis (Fin (finrank (ZMod p) F)) (ZMod p) F) :=
    Submodule.span (ZMod p) (range fun i => c i ^ d)
  have hle (c : Basis (Fin (finrank (ZMod p) F)) (ZMod p) F) :
      basisPowers c ≤ allPowers := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨c i, rfl⟩

  -- The minimal polynomial reduces every power of a^d to the initial powers.
  have hdegree : (minpoly (ZMod p) (a ^ d)).natDegree ≤ finrank (ZMod p) F :=
    minpoly.natDegree_le (a ^ d)
  have hsmall :
      Submodule.span (ZMod p)
        (range fun j : Fin (minpoly (ZMod p) (a ^ d)).natDegree => (a ^ d) ^ (j : ℕ)) ≤
          basisPowers b := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    let i := Fin.castLE hdegree j
    apply Submodule.subset_span
    refine ⟨i, ?_⟩
    change b i ^ d = (a ^ d) ^ (j : ℕ)
    rw [hb i]
    exact pow_right_comm a (j : ℕ) d

  have heq : basisPowers b = allPowers := by
    refine le_antisymm (hle b) (Submodule.span_le.2 ?_)
    rintro _ ⟨x, rfl⟩
    change x ^ d ∈ basisPowers b
    by_cases hx : x = 0
    · rw [hx, zero_pow hd.ne']
      exact Submodule.zero_mem _
    obtain ⟨n, hn⟩ := hpower hx
    apply hsmall
    refine (IsIntegral.of_finite (ZMod p) (a ^ d)).mem_span_pow ⟨Polynomial.X ^ n, ?_⟩
    rw [map_pow, Polynomial.aeval_X]
    exact (congrArg (fun y : F => y ^ d) hn.symm).trans (pow_right_comm a n d)

  change IsGreatest (range fun c => finrank (ZMod p) (basisPowers c))
    (finrank (ZMod p) allPowers)
  refine ⟨⟨b, congrArg (fun V : Submodule (ZMod p) F => finrank (ZMod p) V) heq⟩, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact Submodule.finrank_mono (hle c)
