import OMAStatements.S_mo_355828
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NthRewrite
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Star.Unitary
import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.CWComplex.Classical.Subcomplex

-- === Brouwer.lean ===
/-
Adapted from harfe/fixed-point-theorems-lean4 for Lean 4.33.1.
https://github.com/harfe/fixed-point-theorems-lean4

Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/


/-!
# Brouwer fixed-point theorem

Kuhn's cubical Sperner lemma gives fixed points for continuous self-maps
of a cube. Homeomorphisms then extend the result to nonempty compact convex
sets in finite-dimensional real normed spaces.
-/

namespace MO355828Proof.Brouwer

/-! ## Kuhn triangulation -/

section KuhnTriangulation

/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

/-- The vertices of the cube: functions from coordinates to grid positions.

This is `abbrev` (i.e. reducible) rather than `def` on purpose.  `G` is used purely as a
type synonym, and instance search only unfolds reducible definitions: with a plain `def`,
even the type of an application `v i` for `v : SC.G` cannot be computed during instance
resolution, so `DecidableEq SC.G` and `DecidablePred fun i => v1 i ≠ v2 i` both fail and
silently fall back to `Classical.propDecidable`. -/
abbrev G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

/-! ### Decidability

The predicates above are `def`s, so instance search does not unfold them, and every one of
them quantifies only over finite types.  Rather than let `Classical.propDecidable` supply
the instances (which is what an unscoped `open Classical` used to do, silently), the genuine
decision procedures are given here; this is what keeps `Finset.card {J | is_face SC I J}`
and friends computable. -/

instance decidableRangeSubset {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (I : α → γ) (J : β → γ) : Decidable (Set.range I ⊆ Set.range J) :=
  decidable_of_iff (∀ a, ∃ b, J b = I a) (by simp [Set.range_subset_iff, Set.mem_range])

instance decidableSimplex (m : ℕ) (I : Fin (m+1) → SC.G) : Decidable (simplex SC m I) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance decidableCompleteSimplex (m : ℕ) (I : Fin (m+1) → SC.G) :
    Decidable (complete_simplex SC m I) :=
  have : Decidable (Set.range (fun (i : Fin (m+1)) ↦ SC.RL (I i)) = {j : ℕ | j ≤ m}) :=
    decidable_of_iff ((∀ i, SC.RL (I i) ≤ m) ∧ ∀ c ≤ m, ∃ i, SC.RL (I i) = c) (by
      simp only [Set.ext_iff, Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun h c ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ h.1 i, fun hc ↦ h.2 c hc⟩,
        fun h ↦ ⟨fun i ↦ (h _).1 ⟨i, rfl⟩, fun c hc ↦ (h c).2 hc⟩⟩)
  inferInstanceAs (Decidable (_ ∧ _))

instance decidableIsFace (I : Fin (n1+1) → SC.G) (J : Fin (SC.n+1) → SC.G) :
    Decidable (@is_face SC n1 I J) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ Set.range I ⊆ Set.range J))

instance decidableIsBoundaryFace (I : Fin (n1+1) → SC.G) :
    Decidable (@is_boundary_face SC n1 I) :=
  inferInstanceAs (Decidable (∃ J, @is_face SC n1 I J ∧ ∀ J', @is_face SC n1 I J' → J' = J))

instance decidableCompleteBoundaryFace (I : Fin (n1+1) → SC.G) :
    Decidable (@complete_boundary_face SC n1 I) :=
  inferInstanceAs (Decidable (_ ∧ _))

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction a
  {
    intro k h1
    omega
  }
  {
    rename_i a ha
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply Classical.axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := Classical.axiomOfChoice h1
  use J
  apply And.intro
  {
    funext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  funext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      rcases h13 with h13 | h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    rcases h3 with h3 | h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  rcases h1 with h1 | h1
  assumption
  rcases h1 with h1 | h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  rcases h1 with h1 | h1
  left
  rcases h1 with h2 | h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  rcases h1 with h2 | h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}

end KuhnTriangulation

/-! ## Cubical Sperner’s lemma -/

section CubicalSperner

section completeness

lemma complete_simplex_iff {SC} m I (hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, (c ≤ m) → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c] [DecidablePred d]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c1] [DecidablePred c2] [DecidablePred d1]
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  -- the predicates are given explicitly so that the decidability instances of
  -- `handshake_1` can be resolved before unification determines them
  apply handshake_1 (is_face SC) (complete_boundary_face SC) (complete_simplex SC n1)
    (simplex SC n1) (complete_simplex SC SC.n) (simplex SC SC.n)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC (hn1 := hn1) v1]
  rw [← child_map_applied SC (hn1 := hn1) v2]
  rw [h1]
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

/-- The cube of one lower dimension obtained by fixing the last coordinate.

Reducible on purpose: `(child_cube SC).n` is definitionally `n1`, but instance search and
unification only unfold reducible definitions, so without this the index `n1` and the
projection `(child_cube SC).n` behave as two different naturals and every statement about
the child cube needs a type ascription to stay well typed. -/
abbrev child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    funext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction k
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    rename_i k hind
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              show j.1 < k
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      funext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := Classical.axiomOfChoice h6
          use I
          funext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}

end CubicalSperner

/-! ## Fixed points in a cube -/

section UnitCube

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

-- genuinely noncomputable: the comparisons are on real numbers (`Real.decidableEq`)
noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

-- genuinely noncomputable: division of real numbers
noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

-- genuinely noncomputable: depends on `rl_point`
noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := Classical.axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := Classical.axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}

/-- The cubical fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem fixed_point_unit_cube_isFixedPt (f : C(@unit_cube n, @unit_cube n)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using fixed_point_unit_cube f

end UnitCube

/-! ## Homeomorphisms of compact convex sets -/

/-
some helper lemmas involving homeomorphisms.
-/


lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}


theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}


lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}

/-! ## Brouwer’s fixed-point theorem -/

/-- Every continuous self-map of a nonempty compact convex set has a fixed point. -/
theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}

/-- Brouwer's fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem brouwer_fixed_point_isFixedPt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : C(s, s)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using brouwer_fixed_point s hcvx hcmpct hne f

/-- The fixed-point set of a continuous self-map on a Brouwer domain is nonempty. -/
theorem brouwer_fixedPoints_nonempty {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : C(s, s)) :
    (Function.fixedPoints f).Nonempty := by
  exact brouwer_fixed_point_isFixedPt s hcvx hcmpct hne f

/-! ## The sphere is not a retract of the ball -/

open Metric

/-- The boundary inclusion of the unit sphere into the closed unit ball. -/
def unitSphereInclusion {V : Type*} [NormedAddCommGroup V] :
    C(sphere (0 : V) 1, closedBall (0 : V) 1) :=
  ⟨Set.inclusion sphere_subset_closedBall, continuous_subtype_val.subtype_mk _⟩

/-- A continuous retraction of the closed unit ball onto the sphere would give a
fixed point of its composite with the antipodal map, which is impossible. -/
theorem no_retraction_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ¬ ∃ r : C(closedBall (0 : V) 1, sphere (0 : V) 1),
      Function.LeftInverse r unitSphereInclusion := by
  rintro ⟨r, hr⟩
  let f : C(closedBall (0 : V) 1, closedBall (0 : V) 1) :=
    ⟨fun x => ⟨-(r x : V), mem_closedBall_zero_iff.mpr
      (by rw [norm_neg, norm_eq_of_mem_sphere (r x)])⟩,
      ((continuous_subtype_val.comp r.continuous).neg).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point _ (convex_closedBall 0 1)
    (isCompact_closedBall 0 1) ⟨0, mem_closedBall_self zero_le_one⟩ f
  have hfix : -(r x : V) = (x : V) := congrArg Subtype.val hx
  have hnorm : ‖(x : V)‖ = 1 := by
    rw [← hfix, norm_neg, norm_eq_of_mem_sphere (r x)]
  let y : sphere (0 : V) 1 := ⟨x, mem_sphere_zero_iff_norm.mpr hnorm⟩
  have hry : r x = y := hr y
  have hneg : -(x : V) = (x : V) := by simpa only [hry] using hfix
  have hzero : (2 : ℝ) • (x : V) = 0 := by
    calc
      (2 : ℝ) • (x : V) = (x : V) + x := two_smul ℝ _
      _ = -(x : V) + x := congrArg (· + (x : V)) hneg.symm
      _ = 0 := neg_add_cancel _
  have hnormzero := congrArg norm hzero
  norm_num [norm_smul, hnorm] at hnormzero

open scoped unitInterval

private def radialProjection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    C(I × sphere (0 : V) 1, closedBall (0 : V) 1) :=
  ⟨fun p => ⟨(p.1 : ℝ) • (p.2 : V), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg p.1),
        norm_eq_of_mem_sphere p.2, mul_one]
      exact unitInterval.le_one p.1)⟩,
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

private theorem norm_radialProjection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (t : I) (x : sphere (0 : V) 1) : ‖(radialProjection (t, x) : V)‖ = (t : ℝ) := by
  change ‖(t : ℝ) • (x : V)‖ = (t : ℝ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg t),
    norm_eq_of_mem_sphere x, mul_one]

/-- The identity on the unit sphere of a finite-dimensional real normed space
is not nullhomotopic. A nullhomotopy would descend to a retraction of the ball. -/
theorem unit_sphere_id_not_nullhomotopic {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ¬ (ContinuousMap.id (sphere (0 : V) 1)).Nullhomotopic := by
  rintro ⟨basepoint, ⟨homotopy⟩⟩
  let reverse := homotopy.symm
  let q : C(I × sphere (0 : V) 1, closedBall (0 : V) 1) := radialProjection
  have surjective : Function.Surjective q := by
    intro z
    by_cases hz : (z : V) = 0
    · exact ⟨(0, basepoint), Subtype.ext (by
        change (0 : ℝ) • (basepoint : V) = (z : V)
        rw [zero_smul, hz])⟩
    · let t : I := ⟨‖(z : V)‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.property⟩
      have hn : ‖(z : V)‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      let x : sphere (0 : V) 1 := ⟨‖(z : V)‖⁻¹ • (z : V), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hn])⟩
      exact ⟨(t, x), Subtype.ext (by
        change ‖(z : V)‖ • (‖(z : V)‖⁻¹ • (z : V)) = (z : V)
        rw [smul_smul, mul_inv_cancel₀ hn, one_smul])⟩
  have quotient := Topology.IsQuotientMap.of_surjective_continuous surjective q.continuous
  have factors : Function.FactorsThrough reverse.toContinuousMap q := by
    rintro ⟨t, x⟩ ⟨u, y⟩ h
    have htu : t = u := Subtype.ext (by
      rw [← norm_radialProjection t x, ← norm_radialProjection u y]
      exact congrArg (fun p : closedBall (0 : V) 1 => ‖(p : V)‖) h)
    subst u
    by_cases ht : (t : ℝ) = 0
    · have ht' : t = 0 := Subtype.ext ht
      subst t
      change reverse (0, x) = reverse (0, y)
      rw [reverse.apply_zero, reverse.apply_zero]
      rfl
    · have hxy : (t : ℝ) • (x : V) = (t : ℝ) • (y : V) :=
        congrArg Subtype.val h
      have hs : x = y := Subtype.ext (by
        have hh := congrArg ((t : ℝ)⁻¹ • ·) hxy
        simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using hh)
      subst y
      rfl
  refine no_retraction_unit_ball ⟨quotient.lift reverse.toContinuousMap factors, ?_⟩
  intro x
  have hx : q (1, x) = unitSphereInclusion x := Subtype.ext (by
    change (1 : ℝ) • (x : V) = (x : V)
    exact one_smul ℝ _)
  rw [← hx]
  have h := congrArg (fun g : C(I × sphere (0 : V) 1, sphere (0 : V) 1) => g (1, x))
    (quotient.lift_comp reverse.toContinuousMap factors)
  exact h.trans (reverse.apply_one x)

end MO355828Proof.Brouwer
-- === SphereLoop.lean ===
namespace MO355828Proof.SphereLoop

open scoped unitInterval Topology
open Metric

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev S2 := sphere (0 : E3) 1

private noncomputable def mkE3 (x y z : ℝ) : E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

noncomputable def s0 : S2 := ⟨mkE3 0 0 1, by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  simp [mkE3, Fin.sum_univ_three]⟩

private lemma sphere_coords_sq (p : S2) :
    (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 2) ^ 2 = 1 := by
  have hn : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have h2 : ‖p.1‖ ^ 2 = ∑ i : Fin 3, ‖p.1 i‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq p.1
  rw [hn, one_pow, Fin.sum_univ_three] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2.symm

private lemma sphere_z_bounds (p : S2) : -1 ≤ p.1 2 ∧ p.1 2 ≤ 1 := by
  have h := sphere_coords_sq p
  have hx : 0 ≤ (p.1 0) ^ 2 := sq_nonneg _
  have hy : 0 ≤ (p.1 1) ^ 2 := sq_nonneg _
  have hz2 : (p.1 2) ^ 2 ≤ 1 := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma continuous_e3_mk {α : Type*} [TopologicalSpace α]
    (f0 f1 f2 : α → ℝ) (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) :
    Continuous (fun a : α => mkE3 (f0 a) (f1 a) (f2 a)) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private noncomputable def scaleNeg (t z : ℝ) : ℝ :=
  Real.sqrt (((1 + t) * ((1 - t) - (1 + t) * z)) / max (1 - z) 1)

private noncomputable def scalePos (t z : ℝ) : ℝ :=
  Real.sqrt (((1 - t) * ((1 + t) + (1 - t) * z)) / max (1 + z) 1)

private lemma continuous_scaleNeg : Continuous (fun p : ℝ × ℝ => scaleNeg p.1 p.2) := by
  unfold scaleNeg
  refine Continuous.sqrt (Continuous.div ?_ ?_ ?_)
  · fun_prop
  · fun_prop
  · intro p; exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))

private lemma continuous_scalePos : Continuous (fun p : ℝ × ℝ => scalePos p.1 p.2) := by
  unfold scalePos
  refine Continuous.sqrt (Continuous.div ?_ ?_ ?_)
  · fun_prop
  · fun_prop
  · intro p; exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))

private lemma scaleNeg_sq {t z : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hzhi : z ≤ 0) :
    (1 - z ^ 2) * (scaleNeg t z) ^ 2 = 1 - ((1 + t) * z + t) ^ 2 := by
  have hmax : max (1 - z) 1 = 1 - z := max_eq_left (by linarith)
  have hden : 0 < 1 - z := by linarith
  have hnum : 0 ≤ (1 + t) * ((1 - t) - (1 + t) * z) :=
    mul_nonneg (by linarith) (by nlinarith)
  rw [scaleNeg, hmax, Real.sq_sqrt (div_nonneg hnum hden.le)]
  have hne : 1 - z ≠ 0 := hden.ne'
  field_simp [hne]
  ring

private lemma scalePos_sq {t z : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hzlo : 0 ≤ z) :
    (1 - z ^ 2) * (scalePos t z) ^ 2 = 1 - ((1 - t) * z + t) ^ 2 := by
  have hmax : max (1 + z) 1 = 1 + z := max_eq_left (by linarith)
  have hden : 0 < 1 + z := by linarith
  have hnum : 0 ≤ (1 - t) * ((1 + t) + (1 - t) * z) :=
    mul_nonneg (by linarith) (by nlinarith)
  rw [scalePos, hmax, Real.sq_sqrt (div_nonneg hnum hden.le)]
  have hne : 1 + z ≠ 0 := hden.ne'
  field_simp [hne]
  ring

private noncomputable def deformVec (t : I) (p : S2) : E3 :=
  let z := p.1 2
  if z ≤ 0 then
    let c := scaleNeg t.1 z
    mkE3 (c * p.1 0) (c * p.1 1) ((1 + t.1) * z + t.1)
  else
    let c := scalePos t.1 z
    mkE3 (c * p.1 0) (c * p.1 1) ((1 - t.1) * z + t.1)

private lemma deformVec_mem (t : I) (p : S2) : deformVec t p ∈ S2 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hsq : (p.1 0) ^ 2 + (p.1 1) ^ 2 = 1 - (p.1 2) ^ 2 := by
    linarith [sphere_coords_sq p]
  have ht0 := unitInterval.nonneg t
  have ht1 := unitInterval.le_one t
  dsimp only [deformVec]
  split_ifs with hle
  · have hs := scaleNeg_sq ht0 ht1 hle
    have hid : ‖(scaleNeg t.1 (p.1 2) * p.1 0 : ℝ)‖ ^ 2 + ‖(scaleNeg t.1 (p.1 2) * p.1 1 : ℝ)‖ ^ 2 +
        ‖((1 + t.1) * p.1 2 + t.1 : ℝ)‖ ^ 2 = 1 := by
      simp only [Real.norm_eq_abs, sq_abs]
      calc (scaleNeg t.1 (p.1 2) * p.1 0) ^ 2 + (scaleNeg t.1 (p.1 2) * p.1 1) ^ 2 +
              ((1 + t.1) * p.1 2 + t.1) ^ 2
          = ((p.1 0) ^ 2 + (p.1 1) ^ 2) * (scaleNeg t.1 (p.1 2)) ^ 2 + ((1 + t.1) * p.1 2 + t.1) ^ 2 := by ring
        _ = (1 - (p.1 2) ^ 2) * (scaleNeg t.1 (p.1 2)) ^ 2 + ((1 + t.1) * p.1 2 + t.1) ^ 2 := by rw [hsq]
        _ = 1 := by linarith
    simpa [mkE3] using hid
  · have hge : 0 ≤ p.1 2 := le_of_not_ge hle
    have hs := scalePos_sq ht0 ht1 hge
    have hid : ‖(scalePos t.1 (p.1 2) * p.1 0 : ℝ)‖ ^ 2 + ‖(scalePos t.1 (p.1 2) * p.1 1 : ℝ)‖ ^ 2 +
        ‖((1 - t.1) * p.1 2 + t.1 : ℝ)‖ ^ 2 = 1 := by
      simp only [Real.norm_eq_abs, sq_abs]
      calc (scalePos t.1 (p.1 2) * p.1 0) ^ 2 + (scalePos t.1 (p.1 2) * p.1 1) ^ 2 +
              ((1 - t.1) * p.1 2 + t.1) ^ 2
          = ((p.1 0) ^ 2 + (p.1 1) ^ 2) * (scalePos t.1 (p.1 2)) ^ 2 + ((1 - t.1) * p.1 2 + t.1) ^ 2 := by ring
        _ = (1 - (p.1 2) ^ 2) * (scalePos t.1 (p.1 2)) ^ 2 + ((1 - t.1) * p.1 2 + t.1) ^ 2 := by rw [hsq]
        _ = 1 := by linarith
    simpa [mkE3] using hid

private lemma continuous_deformVec : Continuous (fun q : I × S2 => deformVec q.1 q.2) := by
  have hz : Continuous (fun q : I × S2 => q.2.1 2) :=
    ((continuous_apply 2).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp
      (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous (fun q : I × S2 => q.1.1) := continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun q : I × S2 => q.2.1 0) :=
    ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp
      (continuous_subtype_val.comp continuous_snd)
  have hy : Continuous (fun q : I × S2 => q.2.1 1) :=
    ((continuous_apply 1).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp
      (continuous_subtype_val.comp continuous_snd)
  have hcN : Continuous (fun q : I × S2 => scaleNeg q.1.1 (q.2.1 2)) :=
    continuous_scaleNeg.comp (ht.prodMk hz)
  have hcP : Continuous (fun q : I × S2 => scalePos q.1.1 (q.2.1 2)) :=
    continuous_scalePos.comp (ht.prodMk hz)
  have hfN : Continuous (fun q : I × S2 =>
      mkE3 (scaleNeg q.1.1 (q.2.1 2) * q.2.1 0) (scaleNeg q.1.1 (q.2.1 2) * q.2.1 1) ((1 + q.1.1) * q.2.1 2 + q.1.1)) :=
    continuous_e3_mk _ _ _ (hcN.mul hx) (hcN.mul hy) (((continuous_const.add ht).mul hz).add ht)
  have hfP : Continuous (fun q : I × S2 =>
      mkE3 (scalePos q.1.1 (q.2.1 2) * q.2.1 0) (scalePos q.1.1 (q.2.1 2) * q.2.1 1) ((1 - q.1.1) * q.2.1 2 + q.1.1)) :=
    continuous_e3_mk _ _ _ (hcP.mul hx) (hcP.mul hy) (((continuous_const.sub ht).mul hz).add ht)
  refine Continuous.if_le hfN hfP hz continuous_const ?_
  intro q hq
  dsimp only at hq ⊢
  rw [hq]
  simp only [scaleNeg, scalePos, sub_zero, add_zero, mul_zero, zero_add]
  have hmax : max (1 : ℝ) 1 = 1 := max_self 1
  rw [hmax, div_one, div_one, mul_comm (1 + q.1.1) (1 - q.1.1)]

noncomputable def sphereDeform : C(I × S2, S2) :=
  ⟨fun q => ⟨deformVec q.1 q.2, deformVec_mem q.1 q.2⟩, continuous_deformVec.subtype_mk _⟩

lemma sphereDeform_zero (p : S2) : sphereDeform (0, p) = p := by
  apply Subtype.ext
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  ext i
  change (deformVec 0 p) i = p.1 i
  dsimp only [deformVec]
  have h1 := sphere_z_bounds p
  split_ifs with hle
  · have hm : max (1 - p.1 2) 1 = 1 - p.1 2 := max_eq_left (by linarith)
    have hsc : scaleNeg 0 (p.1 2) = 1 := by
      rw [scaleNeg, hm]
      have hne : 1 - p.1 2 ≠ 0 := by linarith
      rw [show ((1 + (0 : ℝ)) * ((1 - 0) - (1 + 0) * p.1 2)) / (1 - p.1 2) = 1 by field_simp [hne]; ring]
      exact Real.sqrt_one
    fin_cases i <;> simp [mkE3, hsc]
  · have hge : 0 ≤ p.1 2 := le_of_not_ge hle
    have hm : max (1 + p.1 2) 1 = 1 + p.1 2 := max_eq_left (by linarith)
    have hsc : scalePos 0 (p.1 2) = 1 := by
      rw [scalePos, hm]
      have hne : 1 + p.1 2 ≠ 0 := by linarith
      rw [show ((1 - (0 : ℝ)) * ((1 + 0) + (1 - 0) * p.1 2)) / (1 + p.1 2) = 1 by field_simp [hne]; ring]
      exact Real.sqrt_one
    fin_cases i <;> simp [mkE3, hsc]

lemma sphereDeform_one_of_nonneg (p : S2) (hp : 0 ≤ p.1 2) : sphereDeform (1, p) = s0 := by
  apply Subtype.ext
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  ext i
  change (deformVec 1 p) i = s0.1 i
  dsimp only [deformVec]
  split_ifs with hle
  · have hz0 : p.1 2 = 0 := le_antisymm hle hp
    have hsc : scaleNeg 1 0 = 0 := by norm_num [scaleNeg]
    fin_cases i <;> simp [mkE3, hz0, hsc, s0]
  · have hsc : scalePos 1 (p.1 2) = 0 := by norm_num [scalePos]
    fin_cases i <;> simp [mkE3, hsc, s0]

private noncomputable def sqNorm2 (w0 w1 : ℝ) : ℝ := w0 ^ 2 + w1 ^ 2
private noncomputable def rMax2 (w0 w1 : ℝ) : ℝ := max |w0| |w1|

private noncomputable def lowerScale (w0 w1 : ℝ) : ℝ :=
  if sqNorm2 w0 w1 = 0 then 0 else rMax2 w0 w1 / Real.sqrt (sqNorm2 w0 w1)

private lemma abs_lowerScale_mul_le (w0 w1 : ℝ) :
    |lowerScale w0 w1 * w0| ≤ rMax2 w0 w1 ∧ |lowerScale w0 w1 * w1| ≤ rMax2 w0 w1 := by
  unfold lowerScale
  split_ifs with hz
  · have h0 : w0 = 0 ∧ w1 = 0 := by
      have hs0 : w0 ^ 2 + w1 ^ 2 = 0 := hz
      constructor <;> nlinarith
    simp [h0, rMax2]
  · have hpos : 0 < sqNorm2 w0 w1 := lt_of_le_of_ne (by unfold sqNorm2; positivity) (Ne.symm hz)
    have hsq : 0 < Real.sqrt (sqNorm2 w0 w1) := Real.sqrt_pos.mpr hpos
    have hw0 : |w0| ≤ Real.sqrt (sqNorm2 w0 w1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold sqNorm2; linarith [sq_nonneg w1])
    have hw1 : |w1| ≤ Real.sqrt (sqNorm2 w0 w1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold sqNorm2; linarith [sq_nonneg w0])
    have hr0 : 0 ≤ rMax2 w0 w1 := le_max_of_le_left (abs_nonneg w0)
    constructor
    · rw [abs_mul, abs_of_nonneg (div_nonneg hr0 hsq.le)]
      calc (rMax2 w0 w1 / Real.sqrt (sqNorm2 w0 w1)) * |w0|
          = rMax2 w0 w1 * (|w0| / Real.sqrt (sqNorm2 w0 w1)) := by ring
        _ ≤ rMax2 w0 w1 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hsq).mpr hw0) hr0
        _ = rMax2 w0 w1 := mul_one _
    · rw [abs_mul, abs_of_nonneg (div_nonneg hr0 hsq.le)]
      calc (rMax2 w0 w1 / Real.sqrt (sqNorm2 w0 w1)) * |w1|
          = rMax2 w0 w1 * (|w1| / Real.sqrt (sqNorm2 w0 w1)) := by ring
        _ ≤ rMax2 w0 w1 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hsq).mpr hw1) hr0
        _ = rMax2 w0 w1 := mul_one _

private lemma continuous_lowerScale_mul (pick : ℝ × ℝ → ℝ) (hpick : Continuous pick)
    (hbd : ∀ p : ℝ × ℝ, |lowerScale p.1 p.2 * pick p| ≤ rMax2 p.1 p.2) :
    Continuous (fun p : ℝ × ℝ => lowerScale p.1 p.2 * pick p) := by
  rw [continuous_iff_continuousAt]
  intro ⟨a, b⟩
  by_cases h0 : sqNorm2 a b = 0
  · have ha : a = 0 := by nlinarith [show a ^ 2 + b ^ 2 = 0 from h0]
    have hb : b = 0 := by nlinarith [show a ^ 2 + b ^ 2 = 0 from h0]
    subst ha hb
    rw [ContinuousAt, lowerScale]
    simp only [sqNorm2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      ↓reduceIte, zero_mul]
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨ε, hε, fun {p} hp => ?_⟩
    rw [Real.dist_eq, sub_zero]
    calc |lowerScale p.1 p.2 * pick p| ≤ rMax2 p.1 p.2 := hbd p
      _ = max |p.1| |p.2| := rfl
      _ ≤ dist p (0, 0) := by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      _ < ε := hp
  · have hpos : 0 < sqNorm2 a b := lt_of_le_of_ne (by unfold sqNorm2; positivity) (Ne.symm h0)
    have hcont_n : Continuous (fun p : ℝ × ℝ => sqNorm2 p.1 p.2) := by unfold sqNorm2; fun_prop
    have hopen : IsOpen {p : ℝ × ℝ | 0 < sqNorm2 p.1 p.2} := isOpen_lt continuous_const hcont_n
    have hnhds : {p : ℝ × ℝ | 0 < sqNorm2 p.1 p.2} ∈ 𝓝 (a, b) := hopen.mem_nhds hpos
    have hcongr : (fun p : ℝ × ℝ => (rMax2 p.1 p.2 / Real.sqrt (sqNorm2 p.1 p.2)) * pick p) =ᶠ[𝓝 (a, b)]
        (fun p : ℝ × ℝ => lowerScale p.1 p.2 * pick p) := by
      filter_upwards [hnhds] with p hp
      simp [lowerScale, hp.ne']
    refine ContinuousAt.congr ?_ hcongr
    refine (((Continuous.max (continuous_fst.abs) (continuous_snd.abs)).continuousAt.div
      ((hcont_n.continuousAt.sqrt)) (Real.sqrt_pos.mpr hpos).ne').mul hpick.continuousAt)

private noncomputable def lowerHemiVec (t : Fin 2 → I) : E3 :=
  let w0 : ℝ := 2 * (t 0).1 - 1
  let w1 : ℝ := 2 * (t 1).1 - 1
  let s := lowerScale w0 w1
  mkE3 (s * w0) (s * w1) (-Real.sqrt (1 - (rMax2 w0 w1) ^ 2))

private lemma lowerHemiVec_mem (t : Fin 2 → I) : lowerHemiVec t ∈ S2 := by
  let w0 : ℝ := 2 * (t 0).1 - 1
  let w1 : ℝ := 2 * (t 1).1 - 1
  have hw0 : |w0| ≤ 1 := abs_le.mpr ⟨by linarith [unitInterval.nonneg (t 0)], by linarith [unitInterval.le_one (t 0)]⟩
  have hw1 : |w1| ≤ 1 := abs_le.mpr ⟨by linarith [unitInterval.nonneg (t 1)], by linarith [unitInterval.le_one (t 1)]⟩
  have hr0 : 0 ≤ rMax2 w0 w1 := le_max_of_le_left (abs_nonneg w0)
  have hr1 : rMax2 w0 w1 ≤ 1 := max_le hw0 hw1
  have h1r : 0 ≤ 1 - (rMax2 w0 w1) ^ 2 := by nlinarith
  have hxy : (lowerScale w0 w1 * w0) ^ 2 + (lowerScale w0 w1 * w1) ^ 2 = (rMax2 w0 w1) ^ 2 := by
    unfold lowerScale
    split_ifs with hz
    · have h0 : w0 = 0 ∧ w1 = 0 := by
        have hs0 : w0 ^ 2 + w1 ^ 2 = 0 := hz
        constructor <;> nlinarith
      simp [h0, rMax2]
    · have hpos : 0 < sqNorm2 w0 w1 := lt_of_le_of_ne (by unfold sqNorm2; positivity) (Ne.symm hz)
      have hsq : (Real.sqrt (sqNorm2 w0 w1)) ^ 2 = sqNorm2 w0 w1 := Real.sq_sqrt hpos.le
      calc ((rMax2 w0 w1 / Real.sqrt (sqNorm2 w0 w1)) * w0) ^ 2 +
              ((rMax2 w0 w1 / Real.sqrt (sqNorm2 w0 w1)) * w1) ^ 2
          = (rMax2 w0 w1) ^ 2 * (sqNorm2 w0 w1 / (Real.sqrt (sqNorm2 w0 w1)) ^ 2) := by
              unfold sqNorm2; ring
        _ = (rMax2 w0 w1) ^ 2 := by rw [hsq, div_self hpos.ne', mul_one]
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hid : ‖(lowerHemiVec t) 0‖ ^ 2 + ‖(lowerHemiVec t) 1‖ ^ 2 + ‖(lowerHemiVec t) 2‖ ^ 2 = 1 := by
    simp only [lowerHemiVec, Real.norm_eq_abs, sq_abs]
    change (lowerScale w0 w1 * w0) ^ 2 + (lowerScale w0 w1 * w1) ^ 2 +
        (-Real.sqrt (1 - (rMax2 w0 w1) ^ 2)) ^ 2 = 1
    rw [neg_sq, Real.sq_sqrt h1r, hxy]
    ring
  simpa [mkE3] using hid

private lemma continuous_lowerHemiVec : Continuous lowerHemiVec := by
  let wMap : (Fin 2 → I) → ℝ × ℝ := fun t => (2 * (t 0).1 - 1, 2 * (t 1).1 - 1)
  have hwMap : Continuous wMap :=
    ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0))).sub continuous_const).prodMk
      ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply 1))).sub continuous_const)
  have hc0 := (continuous_lowerScale_mul Prod.fst continuous_fst (fun p => (abs_lowerScale_mul_le p.1 p.2).1)).comp hwMap
  have hc1 := (continuous_lowerScale_mul Prod.snd continuous_snd (fun p => (abs_lowerScale_mul_le p.1 p.2).2)).comp hwMap
  have hc2 : Continuous (fun t : Fin 2 → I => -Real.sqrt (1 - (rMax2 (wMap t).1 (wMap t).2) ^ 2)) :=
    ((continuous_const.sub ((Continuous.max (continuous_fst.abs) (continuous_snd.abs)).comp hwMap |>.pow 2)).sqrt).neg
  exact continuous_e3_mk _ _ _ hc0 hc1 hc2

noncomputable def lowerHemi : C(Fin 2 → I, S2) :=
  ⟨fun t => ⟨lowerHemiVec t, lowerHemiVec_mem t⟩, continuous_lowerHemiVec.subtype_mk _⟩

lemma lowerHemi_boundary (t : Fin 2 → I) (ht : t ∈ Cube.boundary (Fin 2)) :
    (lowerHemi t).1 2 = 0 := by
  let w0 : ℝ := 2 * (t 0).1 - 1
  let w1 : ℝ := 2 * (t 1).1 - 1
  have hr : rMax2 w0 w1 = 1 := by
    have hw0 : |w0| ≤ 1 := abs_le.mpr ⟨by linarith [unitInterval.nonneg (t 0)], by linarith [unitInterval.le_one (t 0)]⟩
    have hw1 : |w1| ≤ 1 := abs_le.mpr ⟨by linarith [unitInterval.nonneg (t 1)], by linarith [unitInterval.le_one (t 1)]⟩
    rcases ht with ⟨i, hi⟩
    fin_cases i
    · rcases hi with hi | hi <;> change t 0 = _ at hi
      · have h0 : w0 = -1 := by simp [w0, hi]
        exact le_antisymm (max_le hw0 hw1) (le_max_of_le_left (by simp [h0]))
      · have h0 : w0 = 1 := by simp [w0, hi]; norm_num
        exact le_antisymm (max_le hw0 hw1) (le_max_of_le_left (by simp [h0]))
    · rcases hi with hi | hi <;> change t 1 = _ at hi
      · have h1 : w1 = -1 := by simp [w1, hi]
        exact le_antisymm (max_le hw0 hw1) (le_max_of_le_right (by simp [h1]))
      · have h1 : w1 = 1 := by simp [w1, hi]; norm_num
        exact le_antisymm (max_le hw0 hw1) (le_max_of_le_right (by simp [h1]))
  change -Real.sqrt (1 - (rMax2 w0 w1) ^ 2) = 0
  rw [hr]
  norm_num

noncomputable def q0 : GenLoop (Fin 2) S2 s0 :=
  ⟨⟨fun t => sphereDeform (1, lowerHemi t),
    sphereDeform.continuous.comp (continuous_const.prodMk lowerHemi.continuous)⟩,
   fun t ht => sphereDeform_one_of_nonneg (lowerHemi t) (by rw [lowerHemi_boundary t ht])⟩

private noncomputable def invScale (x y : ℝ) : ℝ :=
  if max |x| |y| = 0 then 0 else Real.sqrt (x ^ 2 + y ^ 2) / max |x| |y|

private lemma abs_invScale_mul_le (x y : ℝ) :
    |invScale x y * x| ≤ Real.sqrt (x ^ 2 + y ^ 2) ∧ |invScale x y * y| ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  unfold invScale
  split_ifs with hm
  · have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (hm ▸ le_max_left |x| |y|) (abs_nonneg x))
    have hy0 : y = 0 := by
      have ha : |y| = 0 := le_antisymm (hm ▸ le_max_right |x| |y|) (abs_nonneg y)
      exact abs_eq_zero.mp ha
    simp [hx0, hy0]
  · have hmpos : 0 < max |x| |y| := lt_of_le_of_ne (le_max_of_le_left (abs_nonneg x)) (Ne.symm hm)
    have hr0 : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_nonneg _
    constructor
    · rw [abs_mul, abs_of_nonneg (div_nonneg hr0 hmpos.le)]
      calc (Real.sqrt (x ^ 2 + y ^ 2) / max |x| |y|) * |x|
          = Real.sqrt (x ^ 2 + y ^ 2) * (|x| / max |x| |y|) := by ring
        _ ≤ Real.sqrt (x ^ 2 + y ^ 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hmpos).mpr (le_max_left _ _)) hr0
        _ = Real.sqrt (x ^ 2 + y ^ 2) := mul_one _
    · rw [abs_mul, abs_of_nonneg (div_nonneg hr0 hmpos.le)]
      calc (Real.sqrt (x ^ 2 + y ^ 2) / max |x| |y|) * |y|
          = Real.sqrt (x ^ 2 + y ^ 2) * (|y| / max |x| |y|) := by ring
        _ ≤ Real.sqrt (x ^ 2 + y ^ 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hmpos).mpr (le_max_right _ _)) hr0
        _ = Real.sqrt (x ^ 2 + y ^ 2) := mul_one _

private lemma continuous_invScale_mul (pick : ℝ × ℝ → ℝ) (hpick : Continuous pick)
    (hbd : ∀ p : ℝ × ℝ, |invScale p.1 p.2 * pick p| ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) :
    Continuous (fun p : ℝ × ℝ => invScale p.1 p.2 * pick p) := by
  rw [continuous_iff_continuousAt]
  intro ⟨a, b⟩
  by_cases hm : max |a| |b| = 0
  · have ha : a = 0 := abs_eq_zero.mp (le_antisymm (hm ▸ le_max_left _ _) (abs_nonneg _))
    have hb : b = 0 := abs_eq_zero.mp (le_antisymm (hm ▸ le_max_right _ _) (abs_nonneg _))
    subst ha hb
    rw [ContinuousAt, invScale]
    simp only [abs_zero, max_self, ↓reduceIte, zero_mul]
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun {p} hp => ?_⟩
    rw [Real.dist_eq, sub_zero]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hp
    have hp1 : |p.1| < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hp
    have hp2 : |p.2| < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hp
    have hsq : p.1 ^ 2 + p.2 ^ 2 < (ε / 2) ^ 2 + (ε / 2) ^ 2 := by
      have h1 : p.1 ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_nonneg p.1, le_abs_self p.1, neg_le_abs p.1]
      have h2 : p.2 ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_nonneg p.2, le_abs_self p.2, neg_le_abs p.2]
      linarith
    have hsqrt : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < ε := by
      rw [Real.sqrt_lt' hε]
      nlinarith
    exact lt_of_le_of_lt (hbd p) hsqrt
  · have hmpos : 0 < max |a| |b| := lt_of_le_of_ne (le_max_of_le_left (abs_nonneg a)) (Ne.symm hm)
    have hcont_m : Continuous (fun p : ℝ × ℝ => max |p.1| |p.2|) := Continuous.max continuous_fst.abs continuous_snd.abs
    have hopen : IsOpen {p : ℝ × ℝ | 0 < max |p.1| |p.2|} := isOpen_lt continuous_const hcont_m
    have hnhds : {p : ℝ × ℝ | 0 < max |p.1| |p.2|} ∈ 𝓝 (a, b) := hopen.mem_nhds hmpos
    have hcongr : (fun p : ℝ × ℝ => (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / max |p.1| |p.2|) * pick p) =ᶠ[𝓝 (a, b)]
        (fun p : ℝ × ℝ => invScale p.1 p.2 * pick p) := by
      filter_upwards [hnhds] with p hp
      simp [invScale, hp.ne']
    refine ContinuousAt.congr ?_ hcongr
    have hcont_r : Continuous (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by fun_prop
    exact (hcont_r.continuousAt.div hcont_m.continuousAt hmpos.ne').mul hpick.continuousAt

private lemma invScale_bounds (p : S2) :
    |(invScale (p.1 0) (p.1 1)) * p.1 0| ≤ 1 ∧ |(invScale (p.1 0) (p.1 1)) * p.1 1| ≤ 1 := by
  have hbd := abs_invScale_mul_le (p.1 0) (p.1 1)
  have hsq : (p.1 0) ^ 2 + (p.1 1) ^ 2 ≤ 1 := by linarith [sphere_coords_sq p, sq_nonneg (p.1 2)]
  have hr : Real.sqrt ((p.1 0) ^ 2 + (p.1 1) ^ 2) ≤ 1 := Real.sqrt_le_one.mpr hsq
  exact ⟨le_trans hbd.1 hr, le_trans hbd.2 hr⟩

private noncomputable def invLowerHemi (p : S2) : Fin 2 → I := fun i =>
  if h0 : i = 0 then
    ⟨(invScale (p.1 0) (p.1 1) * p.1 0 + 1) / 2,
      by have := (abs_le.mp (invScale_bounds p).1); linarith,
      by have := (abs_le.mp (invScale_bounds p).1); linarith⟩
  else
    ⟨(invScale (p.1 0) (p.1 1) * p.1 1 + 1) / 2,
      by have := (abs_le.mp (invScale_bounds p).2); linarith,
      by have := (abs_le.mp (invScale_bounds p).2); linarith⟩

private lemma continuous_invLowerHemi : Continuous invLowerHemi := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · simp only [invLowerHemi]
    refine Continuous.subtype_mk ?_ _
    have hx : Continuous (fun p : S2 => (p.1 0, p.1 1)) :=
      (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp continuous_subtype_val).prodMk
        (((continuous_apply 1).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp continuous_subtype_val)
    have hmul := (continuous_invScale_mul Prod.fst continuous_fst (fun p => (abs_invScale_mul_le p.1 p.2).1)).comp hx
    exact (hmul.add continuous_const).div_const 2
  · simp only [invLowerHemi]
    refine Continuous.subtype_mk ?_ _
    have hx : Continuous (fun p : S2 => (p.1 0, p.1 1)) :=
      (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp continuous_subtype_val).prodMk
        (((continuous_apply 1).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp continuous_subtype_val)
    have hmul := (continuous_invScale_mul Prod.snd continuous_snd (fun p => (abs_invScale_mul_le p.1 p.2).2)).comp hx
    exact (hmul.add continuous_const).div_const 2

private lemma lowerHemi_invLowerHemi (p : S2) (hp : p.1 2 ≤ 0) :
    lowerHemi (invLowerHemi p) = p := by
  apply Subtype.ext
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  ext i
  change (lowerHemiVec (invLowerHemi p)) i = p.1 i
  let x := p.1 0
  let y := p.1 1
  let w0 : ℝ := invScale x y * x
  let w1 : ℝ := invScale x y * y
  have hw0 : 2 * (invLowerHemi p 0).1 - 1 = w0 := by
    simp [invLowerHemi, w0, x, y]; ring
  have hw1 : 2 * (invLowerHemi p 1).1 - 1 = w1 := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp [invLowerHemi, hne, w1, x, y]; ring
  have hr2 : (p.1 0) ^ 2 + (p.1 1) ^ 2 = 1 - (p.1 2) ^ 2 := by linarith [sphere_coords_sq p]
  by_cases hm : max |x| |y| = 0
  · have hx0 : p.1 0 = 0 := abs_eq_zero.mp (le_antisymm (hm ▸ le_max_left _ _) (abs_nonneg _))
    have hy0 : p.1 1 = 0 := abs_eq_zero.mp (le_antisymm (hm ▸ le_max_right _ _) (abs_nonneg _))
    have hz2 : (p.1 2) ^ 2 = 1 := by
      have hsq := sphere_coords_sq p
      rw [hx0, hy0] at hsq
      linarith
    have hzneg : p.1 2 = -1 := by nlinarith
    have hw00 : w0 = 0 := by simp [w0, x, hx0]
    have hw10 : w1 = 0 := by simp [w1, y, hy0]
    fin_cases i
    · simp [lowerHemiVec, mkE3, hw0, hw1, hw00, hw10, sqNorm2, lowerScale, hx0]
    · simp [lowerHemiVec, mkE3, hw0, hw1, hw00, hw10, sqNorm2, lowerScale, hy0]
    · simp [lowerHemiVec, mkE3, hw0, hw1, hw00, hw10, rMax2, hzneg]
  · have hmpos : 0 < max |x| |y| := lt_of_le_of_ne (le_max_of_le_left (abs_nonneg x)) (Ne.symm hm)
    have hn2 : 0 < x ^ 2 + y ^ 2 := by
      rcases le_total |x| |y| with h | h
      · have hy0 : y ≠ 0 := abs_pos.mp ((max_eq_right h).symm ▸ hmpos)
        nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy0]
      · have hx0 : x ≠ 0 := abs_pos.mp ((max_eq_left h).symm ▸ hmpos)
        nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg y]
    have hr_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hn2
    have hrmax : rMax2 w0 w1 = Real.sqrt (x ^ 2 + y ^ 2) := by
      unfold rMax2 w0 w1 invScale
      rw [if_neg hm]
      have hd : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) / max |x| |y| := div_nonneg hr_pos.le hmpos.le
      rw [abs_mul, abs_mul, abs_of_nonneg hd, ← mul_max_of_nonneg _ _ hd,
        div_mul_cancel₀ _ hmpos.ne']
    have hsqn : sqNorm2 w0 w1 = (Real.sqrt (x ^ 2 + y ^ 2) / max |x| |y|) ^ 2 * (x ^ 2 + y ^ 2) := by
      unfold sqNorm2 w0 w1 invScale
      rw [if_neg hm]; ring
    have hsqn_pos : 0 < sqNorm2 w0 w1 := by
      rw [hsqn]
      exact mul_pos (sq_pos_of_ne_zero (div_ne_zero hr_pos.ne' hmpos.ne')) hn2
    have hsqrt_sqn : Real.sqrt (sqNorm2 w0 w1) = (Real.sqrt (x ^ 2 + y ^ 2) / max |x| |y|) * Real.sqrt (x ^ 2 + y ^ 2) := by
      rw [hsqn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hr_pos.le hmpos.le)]
    have hsc : lowerScale w0 w1 = max |x| |y| / Real.sqrt (x ^ 2 + y ^ 2) := by
      unfold lowerScale
      rw [if_neg hsqn_pos.ne', hrmax, hsqrt_sqn]
      field_simp [hr_pos.ne', hmpos.ne']
    have hprod : lowerScale w0 w1 * (invScale x y) = 1 := by
      rw [hsc, invScale, if_neg hm]
      field_simp [hr_pos.ne', hmpos.ne']
    fin_cases i
    · change lowerScale (2 * (invLowerHemi p 0).1 - 1) (2 * (invLowerHemi p 1).1 - 1) *
        (2 * (invLowerHemi p 0).1 - 1) = p.1 0
      rw [hw0, hw1, show lowerScale w0 w1 * w0 = (lowerScale w0 w1 * invScale x y) * x by simp [w0]; ring, hprod, one_mul]
    · change lowerScale (2 * (invLowerHemi p 0).1 - 1) (2 * (invLowerHemi p 1).1 - 1) *
        (2 * (invLowerHemi p 1).1 - 1) = p.1 1
      rw [hw0, hw1, show lowerScale w0 w1 * w1 = (lowerScale w0 w1 * invScale x y) * y by simp [w1]; ring, hprod, one_mul]
    · change -Real.sqrt (1 - (rMax2 (2 * (invLowerHemi p 0).1 - 1) (2 * (invLowerHemi p 1).1 - 1)) ^ 2) = p.1 2
      rw [hw0, hw1, hrmax, Real.sq_sqrt hn2.le]
      have h1 : 1 - (x ^ 2 + y ^ 2) = (p.1 2) ^ 2 := by simp [x, y]; linarith [sphere_coords_sq p]
      rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonpos hp, neg_neg]

private lemma invLowerHemi_mem_boundary (p : S2) (hp : p.1 2 = 0) :
    invLowerHemi p ∈ Cube.boundary (Fin 2) := by
  let x := p.1 0
  let y := p.1 1
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have := sphere_coords_sq p; simp [x, y, hp] at this ⊢; exact this
  have hmpos : 0 < max |x| |y| := by
    by_contra h
    have hle : max |x| |y| ≤ 0 := le_of_not_gt h
    have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) hle) (abs_nonneg _))
    have hy0 : y = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) hle) (abs_nonneg _))
    rw [hx0, hy0] at hxy
    norm_num at hxy
  have hr1 : Real.sqrt (x ^ 2 + y ^ 2) = 1 := by rw [hxy, Real.sqrt_one]
  rcases le_total |x| |y| with h | h
  · have hm : max |x| |y| = |y| := max_eq_right h
    have hy0 : y ≠ 0 := abs_pos.mp (hm ▸ hmpos)
    refine ⟨1, ?_⟩
    have hs : invScale x y = 1 / |y| := by rw [invScale, if_neg hmpos.ne', hr1, hm]
    rcases le_or_gt 0 y with hypos | hyneg
    · right; ext
      change ((invScale (p.1 0) (p.1 1) * p.1 1 + 1) / 2 : ℝ) = 1
      have : invScale (p.1 0) (p.1 1) * p.1 1 = 1 := by
        change invScale x y * y = 1; rw [hs, abs_of_nonneg hypos]; field_simp [hy0]
      linarith
    · left; ext
      change ((invScale (p.1 0) (p.1 1) * p.1 1 + 1) / 2 : ℝ) = 0
      have : invScale (p.1 0) (p.1 1) * p.1 1 = -1 := by
        change invScale x y * y = -1; rw [hs, abs_of_neg hyneg]; field_simp [hy0]
      linarith
  · have hm : max |x| |y| = |x| := max_eq_left h
    have hx0 : x ≠ 0 := abs_pos.mp (hm ▸ hmpos)
    refine ⟨0, ?_⟩
    have hs : invScale x y = 1 / |x| := by rw [invScale, if_neg hmpos.ne', hr1, hm]
    rcases le_or_gt 0 x with hxpos | hxneg
    · right; ext
      change ((invScale (p.1 0) (p.1 1) * p.1 0 + 1) / 2 : ℝ) = 1
      have : invScale (p.1 0) (p.1 1) * p.1 0 = 1 := by
        change invScale x y * x = 1; rw [hs, abs_of_nonneg hxpos]; field_simp [hx0]
      linarith
    · left; ext
      change ((invScale (p.1 0) (p.1 1) * p.1 0 + 1) / 2 : ℝ) = 0
      have : invScale (p.1 0) (p.1 1) * p.1 0 = -1 := by
        change invScale x y * x = -1; rw [hs, abs_of_neg hxneg]; field_simp [hx0]
      linarith

/-- The canonical sphere map `q0 : Ω^ (Fin 2) S2 s0` is nontrivial in `π₂(S², s₀)`. -/
theorem q0_not_nullhomotopic :
    (Quotient.mk (GenLoop.Homotopic.setoid (Fin 2) s0) q0 : HomotopyGroup (Fin 2) S2 s0) ≠
      (1 : HomotopyGroup (Fin 2) S2 s0) := by
  intro h1
  rw [HomotopyGroup.one_def] at h1
  obtain ⟨H⟩ := Quotient.exact h1
  let d : C(I × S2, S2) :=
    ⟨fun q => if q.2.1 2 ≤ 0 then H (q.1, invLowerHemi q.2) else s0, by
      refine Continuous.if_le
        (H.continuous.comp (continuous_fst.prodMk (continuous_invLowerHemi.comp continuous_snd)))
        continuous_const
        (((continuous_apply 2).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp
          (continuous_subtype_val.comp continuous_snd))
        continuous_const
        (fun q hq => by
          dsimp only at hq ⊢
          exact (H.prop' q.1 (invLowerHemi q.2) (invLowerHemi_mem_boundary q.2 hq)).trans
            (q0.2 _ (invLowerHemi_mem_boundary q.2 hq)))⟩
  let H1 : ContinuousMap.Homotopy ⟨fun p => sphereDeform (1, p),
      sphereDeform.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (ContinuousMap.const S2 s0) :=
    { toContinuousMap := d
      map_zero_left := fun p => by
        dsimp [d]
        split_ifs with hp
        · rw [H.apply_zero]
          change sphereDeform (1, lowerHemi (invLowerHemi p)) = sphereDeform (1, p)
          rw [lowerHemi_invLowerHemi p hp]
        · exact (sphereDeform_one_of_nonneg p (le_of_not_ge hp)).symm
      map_one_left := fun p => by
        dsimp [d]
        split_ifs with hp
        · exact H.apply_one (invLowerHemi p)
        · rfl }
  let H0 : ContinuousMap.Homotopy (ContinuousMap.id S2)
      ⟨fun p => sphereDeform (1, p), sphereDeform.continuous.comp (continuous_const.prodMk continuous_id)⟩ :=
    { toContinuousMap := sphereDeform
      map_zero_left := sphereDeform_zero
      map_one_left := fun _ => rfl }
  exact MO355828Proof.Brouwer.unit_sphere_id_not_nullhomotopic ⟨s0, ⟨H0.trans H1⟩⟩

end MO355828Proof.SphereLoop
-- === BinaryIcosahedral.lean ===
/-!
# The binary icosahedral group

The entries of `gZ` are twice the coordinates of the 120 unit quaternions.
Lean checks the two generator transitions, the words reaching every index, and the
inverse table in ℤ[φ]. The real realization supplies the twelve neighbor inequalities
for the 120-cell construction.
-/

namespace MO355828Proof.BI

abbrev Quat := Quaternion ℝ
open scoped BigOperators


abbrev ZPhi := ℤ × ℤ
def zadd (x y : ZPhi) : ZPhi := (x.1 + y.1, x.2 + y.2)
def zsub (x y : ZPhi) : ZPhi := (x.1 - y.1, x.2 - y.2)
def zneg (x : ZPhi) : ZPhi := (-x.1, -x.2)
def zmul (x y : ZPhi) : ZPhi := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
def zsmul (n : ℤ) (x : ZPhi) : ZPhi := (n * x.1, n * x.2)

def zpos (x : ZPhi) : Bool :=
  let s := 2 * x.1 + x.2
  let b := x.2
  if 0 ≤ s ∧ 0 ≤ b then decide (0 < s ∨ 0 < b)
  else if 0 < s ∧ b < 0 then decide (5 * b ^ 2 < s ^ 2)
  else if s < 0 ∧ 0 < b then decide (s ^ 2 < 5 * b ^ 2)
  else false

noncomputable def phiVal : ℝ := (1 + Real.sqrt 5) / 2

lemma phiVal_sq : phiVal ^ 2 = phiVal + 1 := by
  unfold phiVal
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

lemma phiVal_pos : 0 < phiVal := by
  unfold phiVal
  have : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

noncomputable def ztoReal (x : ZPhi) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * phiVal

lemma ztoReal_add (x y : ZPhi) : ztoReal (zadd x y) = ztoReal x + ztoReal y := by
  simp [ztoReal, zadd]; ring
lemma ztoReal_sub (x y : ZPhi) : ztoReal (zsub x y) = ztoReal x - ztoReal y := by
  simp [ztoReal, zsub]; ring
lemma ztoReal_neg (x : ZPhi) : ztoReal (zneg x) = -ztoReal x := by
  simp [ztoReal, zneg]; ring
lemma ztoReal_smul (n : ℤ) (x : ZPhi) : ztoReal (zsmul n x) = (n : ℝ) * ztoReal x := by
  simp [ztoReal, zsmul]; ring
lemma ztoReal_mul (x y : ZPhi) : ztoReal (zmul x y) = ztoReal x * ztoReal y := by
  simp only [ztoReal, zmul, Int.cast_add, Int.cast_mul]
  have hp : phiVal * phiVal = phiVal + 1 := by simpa [sq] using phiVal_sq
  calc ((x.1 : ℝ) * y.1 + x.2 * y.2) + ((x.1 : ℝ) * y.2 + x.2 * y.1 + x.2 * y.2) * phiVal
      = (x.1 : ℝ) * y.1 + ((x.1 : ℝ) * y.2 + x.2 * y.1) * phiVal + (x.2 : ℝ) * y.2 * (phiVal + 1) := by ring
    _ = (x.1 : ℝ) * y.1 + ((x.1 : ℝ) * y.2 + x.2 * y.1) * phiVal + (x.2 : ℝ) * y.2 * (phiVal * phiVal) := by rw [← hp]
    _ = ((x.1 : ℝ) + x.2 * phiVal) * ((y.1 : ℝ) + y.2 * phiVal) := by ring

lemma ztoReal_pos_of_zpos (x : ZPhi) (hx : zpos x = true) : 0 < ztoReal x := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have htwo : 2 * ztoReal x = (2 * (x.1 : ℝ) + (x.2 : ℝ)) + (x.2 : ℝ) * Real.sqrt 5 := by
    simp [ztoReal, phiVal]; ring
  suffices h : 0 < (2 * (x.1 : ℝ) + (x.2 : ℝ)) + (x.2 : ℝ) * Real.sqrt 5 by linarith
  unfold zpos at hx; dsimp only at hx
  split_ifs at hx with h1 h2 h3
  · simp only [decide_eq_true_eq] at hx
    have hs0 : (0 : ℝ) ≤ 2 * x.1 + x.2 := by exact_mod_cast h1.1
    have hb0 : (0 : ℝ) ≤ x.2 := by exact_mod_cast h1.2
    rcases hx with hspos | hbpos
    · have : (0 : ℝ) < 2 * x.1 + x.2 := by exact_mod_cast hspos
      nlinarith
    · have : (0 : ℝ) < x.2 := by exact_mod_cast hbpos
      nlinarith
  · simp only [decide_eq_true_eq] at hx
    have hspos : (0 : ℝ) < 2 * x.1 + x.2 := by exact_mod_cast h2.1
    have hlt : (5 : ℝ) * ((x.2 : ℝ) ^ 2) < ((2 * (x.1 : ℝ) + (x.2 : ℝ)) ^ 2) := by exact_mod_cast hx
    have hdiff : ((x.2 : ℝ) * Real.sqrt 5) ^ 2 < (2 * (x.1 : ℝ) + (x.2 : ℝ)) ^ 2 := by
      calc ((x.2 : ℝ) * Real.sqrt 5) ^ 2 = (x.2 : ℝ) ^ 2 * ((Real.sqrt 5) ^ 2) := by ring
        _ = 5 * (x.2 : ℝ) ^ 2 := by rw [h5]; ring
        _ < (2 * (x.1 : ℝ) + x.2) ^ 2 := hlt
    have habs := abs_lt_of_sq_lt_sq hdiff hspos.le
    linarith only [(abs_lt.mp habs).1]
  · simp only [decide_eq_true_eq] at hx
    have hbpos : (0 : ℝ) < x.2 := by exact_mod_cast h3.2
    have hlt : ((2 * (x.1 : ℝ) + (x.2 : ℝ)) ^ 2) < (5 : ℝ) * ((x.2 : ℝ) ^ 2) := by exact_mod_cast hx
    have hdiff : (2 * (x.1 : ℝ) + (x.2 : ℝ)) ^ 2 < ((x.2 : ℝ) * Real.sqrt 5) ^ 2 := by
      calc (2 * (x.1 : ℝ) + (x.2 : ℝ)) ^ 2 < 5 * (x.2 : ℝ) ^ 2 := hlt
        _ = (x.2 : ℝ) ^ 2 * ((Real.sqrt 5) ^ 2) := by rw [h5]; ring
        _ = ((x.2 : ℝ) * Real.sqrt 5) ^ 2 := by ring
    have habs := abs_lt_of_sq_lt_sq hdiff (mul_nonneg hbpos.le hs5.le)
    linarith only [(abs_lt.mp habs).1]

abbrev QZPhi := ZPhi × ZPhi × ZPhi × ZPhi
def qconjZ (p : QZPhi) : QZPhi := (p.1, zneg p.2.1, zneg p.2.2.1, zneg p.2.2.2)
def qnorm4Z (p : QZPhi) : ZPhi :=
  zadd (zadd (zmul p.1 p.1) (zmul p.2.1 p.2.1)) (zadd (zmul p.2.2.1 p.2.2.1) (zmul p.2.2.2 p.2.2.2))
def qdot4Z (p q : QZPhi) : ZPhi :=
  zadd (zadd (zmul p.1 q.1) (zmul p.2.1 q.2.1)) (zadd (zmul p.2.2.1 q.2.2.1) (zmul p.2.2.2 q.2.2.2))

def qmulRaw (p q : QZPhi) : QZPhi :=
  ( zsub (zsub (zsub (zmul p.1 q.1) (zmul p.2.1 q.2.1)) (zmul p.2.2.1 q.2.2.1)) (zmul p.2.2.2 q.2.2.2),
    zsub (zadd (zadd (zmul p.1 q.2.1) (zmul p.2.1 q.1)) (zmul p.2.2.1 q.2.2.2)) (zmul p.2.2.2 q.2.2.1),
    zadd (zadd (zsub (zmul p.1 q.2.2.1) (zmul p.2.1 q.2.2.2)) (zmul p.2.2.1 q.1)) (zmul p.2.2.2 q.2.1),
    zadd (zsub (zadd (zmul p.1 q.2.2.2) (zmul p.2.1 q.2.2.1)) (zmul p.2.2.1 q.2.1)) (zmul p.2.2.2 q.1) )

def qsmul2 (r : QZPhi) : QZPhi := (zsmul 2 r.1, zsmul 2 r.2.1, zsmul 2 r.2.2.1, zsmul 2 r.2.2.2)

def gZ (i : Fin 120) : QZPhi :=
  match i.1 / 12 with
  | 0 => match i.1 % 12 with
    | 0 => ((2, 0), (0, 0), (0, 0), (0, 0))
    | 1 => ((-1, 0), (-1, 0), (-1, 0), (-1, 0))
    | 2 => ((-1, 0), (-1, 0), (-1, 0), (1, 0))
    | 3 => ((-1, 0), (-1, 0), (1, 0), (-1, 0))
    | 4 => ((-1, 0), (-1, 0), (1, 0), (1, 0))
    | 5 => ((-1, 0), (-1, 1), (0, 0), (0, -1))
    | 6 => ((-1, 0), (-1, 1), (0, 0), (0, 1))
    | 7 => ((-1, 0), (0, -1), (-1, 1), (0, 0))
    | 8 => ((-1, 0), (0, -1), (1, -1), (0, 0))
    | 9 => ((-1, 0), (0, 0), (0, -1), (-1, 1))
    | 10 => ((-1, 0), (0, 0), (0, -1), (1, -1))
    | _ => ((-1, 0), (0, 0), (0, 1), (-1, 1))
  | 1 => match i.1 % 12 with
    | 0 => ((-1, 0), (0, 0), (0, 1), (1, -1))
    | 1 => ((-1, 0), (0, 1), (-1, 1), (0, 0))
    | 2 => ((-1, 0), (0, 1), (1, -1), (0, 0))
    | 3 => ((-1, 0), (1, -1), (0, 0), (0, -1))
    | 4 => ((-1, 0), (1, -1), (0, 0), (0, 1))
    | 5 => ((-1, 0), (1, 0), (-1, 0), (-1, 0))
    | 6 => ((-1, 0), (1, 0), (-1, 0), (1, 0))
    | 7 => ((-1, 0), (1, 0), (1, 0), (-1, 0))
    | 8 => ((-1, 0), (1, 0), (1, 0), (1, 0))
    | 9 => ((-1, 1), (-1, 0), (0, -1), (0, 0))
    | 10 => ((-1, 1), (-1, 0), (0, 1), (0, 0))
    | _ => ((-1, 1), (0, -1), (0, 0), (-1, 0))
  | 2 => match i.1 % 12 with
    | 0 => ((-1, 1), (0, -1), (0, 0), (1, 0))
    | 1 => ((-1, 1), (0, 0), (-1, 0), (0, -1))
    | 2 => ((-1, 1), (0, 0), (-1, 0), (0, 1))
    | 3 => ((-1, 1), (0, 0), (1, 0), (0, -1))
    | 4 => ((-1, 1), (0, 0), (1, 0), (0, 1))
    | 5 => ((-1, 1), (0, 1), (0, 0), (-1, 0))
    | 6 => ((-1, 1), (0, 1), (0, 0), (1, 0))
    | 7 => ((-1, 1), (1, 0), (0, -1), (0, 0))
    | 8 => ((-1, 1), (1, 0), (0, 1), (0, 0))
    | 9 => ((0, -1), (-1, 0), (0, 0), (-1, 1))
    | 10 => ((0, -1), (-1, 0), (0, 0), (1, -1))
    | _ => ((0, -1), (-1, 1), (-1, 0), (0, 0))
  | 3 => match i.1 % 12 with
    | 0 => ((0, -1), (-1, 1), (1, 0), (0, 0))
    | 1 => ((0, -1), (0, 0), (-1, 1), (-1, 0))
    | 2 => ((0, -1), (0, 0), (-1, 1), (1, 0))
    | 3 => ((0, -1), (0, 0), (1, -1), (-1, 0))
    | 4 => ((0, -1), (0, 0), (1, -1), (1, 0))
    | 5 => ((0, -1), (1, -1), (-1, 0), (0, 0))
    | 6 => ((0, -1), (1, -1), (1, 0), (0, 0))
    | 7 => ((0, -1), (1, 0), (0, 0), (-1, 1))
    | 8 => ((0, -1), (1, 0), (0, 0), (1, -1))
    | 9 => ((0, 0), (-2, 0), (0, 0), (0, 0))
    | 10 => ((0, 0), (-1, 0), (-1, 1), (0, -1))
    | _ => ((0, 0), (-1, 0), (-1, 1), (0, 1))
  | 4 => match i.1 % 12 with
    | 0 => ((0, 0), (-1, 0), (1, -1), (0, -1))
    | 1 => ((0, 0), (-1, 0), (1, -1), (0, 1))
    | 2 => ((0, 0), (-1, 1), (0, -1), (-1, 0))
    | 3 => ((0, 0), (-1, 1), (0, -1), (1, 0))
    | 4 => ((0, 0), (-1, 1), (0, 1), (-1, 0))
    | 5 => ((0, 0), (-1, 1), (0, 1), (1, 0))
    | 6 => ((0, 0), (0, -1), (-1, 0), (-1, 1))
    | 7 => ((0, 0), (0, -1), (-1, 0), (1, -1))
    | 8 => ((0, 0), (0, -1), (1, 0), (-1, 1))
    | 9 => ((0, 0), (0, -1), (1, 0), (1, -1))
    | 10 => ((0, 0), (0, 0), (-2, 0), (0, 0))
    | _ => ((0, 0), (0, 0), (0, 0), (-2, 0))
  | 5 => match i.1 % 12 with
    | 0 => ((0, 0), (0, 0), (0, 0), (2, 0))
    | 1 => ((0, 0), (0, 0), (2, 0), (0, 0))
    | 2 => ((0, 0), (0, 1), (-1, 0), (-1, 1))
    | 3 => ((0, 0), (0, 1), (-1, 0), (1, -1))
    | 4 => ((0, 0), (0, 1), (1, 0), (-1, 1))
    | 5 => ((0, 0), (0, 1), (1, 0), (1, -1))
    | 6 => ((0, 0), (1, -1), (0, -1), (-1, 0))
    | 7 => ((0, 0), (1, -1), (0, -1), (1, 0))
    | 8 => ((0, 0), (1, -1), (0, 1), (-1, 0))
    | 9 => ((0, 0), (1, -1), (0, 1), (1, 0))
    | 10 => ((0, 0), (1, 0), (-1, 1), (0, -1))
    | _ => ((0, 0), (1, 0), (-1, 1), (0, 1))
  | 6 => match i.1 % 12 with
    | 0 => ((0, 0), (1, 0), (1, -1), (0, -1))
    | 1 => ((0, 0), (1, 0), (1, -1), (0, 1))
    | 2 => ((0, 0), (2, 0), (0, 0), (0, 0))
    | 3 => ((0, 1), (-1, 0), (0, 0), (-1, 1))
    | 4 => ((0, 1), (-1, 0), (0, 0), (1, -1))
    | 5 => ((0, 1), (-1, 1), (-1, 0), (0, 0))
    | 6 => ((0, 1), (-1, 1), (1, 0), (0, 0))
    | 7 => ((0, 1), (0, 0), (-1, 1), (-1, 0))
    | 8 => ((0, 1), (0, 0), (-1, 1), (1, 0))
    | 9 => ((0, 1), (0, 0), (1, -1), (-1, 0))
    | 10 => ((0, 1), (0, 0), (1, -1), (1, 0))
    | _ => ((0, 1), (1, -1), (-1, 0), (0, 0))
  | 7 => match i.1 % 12 with
    | 0 => ((0, 1), (1, -1), (1, 0), (0, 0))
    | 1 => ((0, 1), (1, 0), (0, 0), (-1, 1))
    | 2 => ((0, 1), (1, 0), (0, 0), (1, -1))
    | 3 => ((1, -1), (-1, 0), (0, -1), (0, 0))
    | 4 => ((1, -1), (-1, 0), (0, 1), (0, 0))
    | 5 => ((1, -1), (0, -1), (0, 0), (-1, 0))
    | 6 => ((1, -1), (0, -1), (0, 0), (1, 0))
    | 7 => ((1, -1), (0, 0), (-1, 0), (0, -1))
    | 8 => ((1, -1), (0, 0), (-1, 0), (0, 1))
    | 9 => ((1, -1), (0, 0), (1, 0), (0, -1))
    | 10 => ((1, -1), (0, 0), (1, 0), (0, 1))
    | _ => ((1, -1), (0, 1), (0, 0), (-1, 0))
  | 8 => match i.1 % 12 with
    | 0 => ((1, -1), (0, 1), (0, 0), (1, 0))
    | 1 => ((1, -1), (1, 0), (0, -1), (0, 0))
    | 2 => ((1, -1), (1, 0), (0, 1), (0, 0))
    | 3 => ((1, 0), (-1, 0), (-1, 0), (-1, 0))
    | 4 => ((1, 0), (-1, 0), (-1, 0), (1, 0))
    | 5 => ((1, 0), (-1, 0), (1, 0), (-1, 0))
    | 6 => ((1, 0), (-1, 0), (1, 0), (1, 0))
    | 7 => ((1, 0), (-1, 1), (0, 0), (0, -1))
    | 8 => ((1, 0), (-1, 1), (0, 0), (0, 1))
    | 9 => ((1, 0), (0, -1), (-1, 1), (0, 0))
    | 10 => ((1, 0), (0, -1), (1, -1), (0, 0))
    | _ => ((1, 0), (0, 0), (0, -1), (-1, 1))
  | _ => match i.1 % 12 with
    | 0 => ((1, 0), (0, 0), (0, -1), (1, -1))
    | 1 => ((1, 0), (0, 0), (0, 1), (-1, 1))
    | 2 => ((1, 0), (0, 0), (0, 1), (1, -1))
    | 3 => ((1, 0), (0, 1), (-1, 1), (0, 0))
    | 4 => ((1, 0), (0, 1), (1, -1), (0, 0))
    | 5 => ((1, 0), (1, -1), (0, 0), (0, -1))
    | 6 => ((1, 0), (1, -1), (0, 0), (0, 1))
    | 7 => ((1, 0), (1, 0), (-1, 0), (-1, 0))
    | 8 => ((1, 0), (1, 0), (-1, 0), (1, 0))
    | 9 => ((1, 0), (1, 0), (1, 0), (-1, 0))
    | 10 => ((1, 0), (1, 0), (1, 0), (1, 0))
    | _ => ((-2, 0), (0, 0), (0, 0), (0, 0))
def mulS (i : Fin 120) : Fin 120 :=
  match i.1 / 12 with
  | 0 => match i.1 % 12 with
    | 0 => 118
    | 1 => 99
    | 2 => 45
    | 3 => 59
    | 4 => 3
    | 5 => 50
    | 6 => 33
    | 7 => 46
    | 8 => 23
    | 9 => 54
    | 10 => 21
    | _ => 37
  | 1 => match i.1 % 12 with
    | 0 => 5
    | 1 => 35
    | 2 => 9
    | 3 => 25
    | 4 => 7
    | 5 => 58
    | 6 => 2
    | 7 => 17
    | 8 => 119
    | 9 => 75
    | 10 => 52
    | _ => 79
  | 2 => match i.1 % 12 with
    | 0 => 22
    | 1 => 77
    | 2 => 47
    | 3 => 29
    | 4 => 11
    | 5 => 62
    | 6 => 6
    | 7 => 26
    | 8 => 13
    | 9 => 89
    | 10 => 48
    | _ => 87
  | 3 => match i.1 % 12 with
    | 0 => 39
    | 1 => 91
    | 2 => 34
    | 3 => 66
    | 4 => 8
    | 5 => 55
    | 6 => 15
    | 7 => 41
    | 8 => 10
    | 9 => 101
    | 10 => 103
    | _ => 88
  | 4 => match i.1 % 12 with
    | 0 => 81
    | 1 => 56
    | 2 => 107
    | 3 => 49
    | 4 => 95
    | 5 => 36
    | 6 => 105
    | 7 => 76
    | 8 => 68
    | 9 => 27
    | 10 => 100
    | _ => 115
  | 5 => match i.1 % 12 with
    | 0 => 4
    | 1 => 19
    | 2 => 92
    | 3 => 51
    | 4 => 43
    | 5 => 14
    | 6 => 83
    | 7 => 24
    | 8 => 70
    | 9 => 12
    | 10 => 63
    | _ => 38
  | 6 => match i.1 % 12 with
    | 0 => 31
    | 1 => 16
    | 2 => 18
    | 3 => 109
    | 4 => 78
    | 5 => 104
    | 6 => 64
    | 7 => 111
    | 8 => 53
    | 9 => 85
    | 10 => 28
    | _ => 80
  | 7 => match i.1 % 12 with
    | 0 => 32
    | 1 => 71
    | 2 => 30
    | 3 => 106
    | 4 => 93
    | 5 => 113
    | 6 => 57
    | 7 => 108
    | 8 => 90
    | 9 => 72
    | 10 => 42
    | _ => 97
  | 8 => match i.1 % 12 with
    | 0 => 40
    | 1 => 67
    | 2 => 44
    | 3 => 0
    | 4 => 102
    | 5 => 117
    | 6 => 61
    | 7 => 112
    | 8 => 94
    | 9 => 110
    | 10 => 84
    | _ => 114
  | _ => match i.1 % 12 with
    | 0 => 82
    | 1 => 98
    | 2 => 65
    | 3 => 96
    | 4 => 73
    | 5 => 86
    | 6 => 69
    | 7 => 116
    | 8 => 60
    | 9 => 74
    | 10 => 20
    | _ => 1
def mulT (i : Fin 120) : Fin 120 :=
  match i.1 / 12 with
  | 0 => match i.1 % 12 with
    | 0 => 78
    | 1 => 66
    | 2 => 54
    | 3 => 15
    | 4 => 7
    | 5 => 17
    | 6 => 16
    | 7 => 89
    | 8 => 55
    | 9 => 67
    | 10 => 58
    | _ => 42
  | 1 => match i.1 % 12 with
    | 0 => 37
    | 1 => 43
    | 2 => 18
    | 3 => 91
    | 4 => 90
    | 5 => 97
    | 6 => 92
    | 7 => 44
    | 8 => 38
    | 9 => 83
    | 10 => 68
    | _ => 113
  | 2 => match i.1 % 12 with
    | 0 => 105
    | 1 => 115
    | 2 => 114
    | 3 => 70
    | 4 => 69
    | 5 => 74
    | 6 => 71
    | 7 => 116
    | 8 => 98
    | 9 => 8
    | 10 => 1
    | _ => 9
  | 3 => match i.1 % 12 with
    | 0 => 119
    | 1 => 39
    | 2 => 33
    | 3 => 10
    | 4 => 2
    | 5 => 87
    | 6 => 34
    | 7 => 40
    | 8 => 35
    | 9 => 23
    | 10 => 59
    | _ => 56
  | 4 => match i.1 % 12 with
    | 0 => 25
    | 1 => 24
    | 2 => 31
    | 3 => 26
    | 4 => 19
    | 5 => 11
    | 6 => 106
    | 7 => 99
    | 8 => 57
    | 9 => 46
    | 10 => 107
    | _ => 72
  | 5 => match i.1 % 12 with
    | 0 => 47
    | 1 => 12
    | 2 => 73
    | 3 => 62
    | 4 => 20
    | 5 => 13
    | 6 => 108
    | 7 => 100
    | 8 => 93
    | 9 => 88
    | 10 => 95
    | _ => 94
  | 6 => match i.1 % 12 with
    | 0 => 63
    | 1 => 60
    | 2 => 96
    | 3 => 84
    | 4 => 79
    | 5 => 85
    | 6 => 32
    | 7 => 117
    | 8 => 109
    | 9 => 86
    | 10 => 80
    | _ => 0
  | 7 => match i.1 % 12 with
    | 0 => 110
    | 1 => 118
    | 2 => 111
    | 3 => 21
    | 4 => 3
    | 5 => 48
    | 6 => 45
    | 7 => 50
    | 8 => 49
    | 9 => 5
    | 10 => 4
    | _ => 14
  | 8 => match i.1 % 12 with
    | 0 => 6
    | 1 => 51
    | 2 => 36
    | 3 => 81
    | 4 => 75
    | 5 => 27
    | 6 => 22
    | 7 => 29
    | 8 => 28
    | 9 => 101
    | 10 => 76
    | _ => 82
  | _ => match i.1 % 12 with
    | 0 => 77
    | 1 => 61
    | 2 => 52
    | 3 => 64
    | 4 => 30
    | 5 => 103
    | 6 => 102
    | 7 => 112
    | 8 => 104
    | 9 => 65
    | 10 => 53
    | _ => 41
def invFin (i : Fin 120) : Fin 120 :=
  match i.1 / 12 with
  | 0 => match i.1 % 12 with
    | 0 => 0
    | 1 => 20
    | 2 => 19
    | 3 => 18
    | 4 => 17
    | 5 => 16
    | 6 => 15
    | 7 => 14
    | 8 => 13
    | 9 => 12
    | 10 => 11
    | _ => 10
  | 1 => match i.1 % 12 with
    | 0 => 9
    | 1 => 8
    | 2 => 7
    | 3 => 6
    | 4 => 5
    | 5 => 4
    | 6 => 3
    | 7 => 2
    | 8 => 1
    | 9 => 32
    | 10 => 31
    | _ => 30
  | 2 => match i.1 % 12 with
    | 0 => 29
    | 1 => 28
    | 2 => 27
    | 3 => 26
    | 4 => 25
    | 5 => 24
    | 6 => 23
    | 7 => 22
    | 8 => 21
    | 9 => 44
    | 10 => 43
    | _ => 42
  | 3 => match i.1 % 12 with
    | 0 => 41
    | 1 => 40
    | 2 => 39
    | 3 => 38
    | 4 => 37
    | 5 => 36
    | 6 => 35
    | 7 => 34
    | 8 => 33
    | 9 => 74
    | 10 => 73
    | _ => 72
  | 4 => match i.1 % 12 with
    | 0 => 71
    | 1 => 70
    | 2 => 69
    | 3 => 68
    | 4 => 67
    | 5 => 66
    | 6 => 65
    | 7 => 64
    | 8 => 63
    | 9 => 62
    | 10 => 61
    | _ => 60
  | 5 => match i.1 % 12 with
    | 0 => 59
    | 1 => 58
    | 2 => 57
    | 3 => 56
    | 4 => 55
    | 5 => 54
    | 6 => 53
    | 7 => 52
    | 8 => 51
    | 9 => 50
    | 10 => 49
    | _ => 48
  | 6 => match i.1 % 12 with
    | 0 => 47
    | 1 => 46
    | 2 => 45
    | 3 => 86
    | 4 => 85
    | 5 => 84
    | 6 => 83
    | 7 => 82
    | 8 => 81
    | 9 => 80
    | 10 => 79
    | _ => 78
  | 7 => match i.1 % 12 with
    | 0 => 77
    | 1 => 76
    | 2 => 75
    | 3 => 98
    | 4 => 97
    | 5 => 96
    | 6 => 95
    | 7 => 94
    | 8 => 93
    | 9 => 92
    | 10 => 91
    | _ => 90
  | 8 => match i.1 % 12 with
    | 0 => 89
    | 1 => 88
    | 2 => 87
    | 3 => 118
    | 4 => 117
    | 5 => 116
    | 6 => 115
    | 7 => 114
    | 8 => 113
    | 9 => 112
    | 10 => 111
    | _ => 110
  | _ => match i.1 % 12 with
    | 0 => 109
    | 1 => 108
    | 2 => 107
    | 3 => 106
    | 4 => 105
    | 5 => 104
    | 6 => 103
    | 7 => 102
    | 8 => 101
    | 9 => 100
    | 10 => 99
    | _ => 119
def genWord (i : Fin 120) : List Bool :=
  match i.1 / 12 with
  | 0 => match i.1 % 12 with
    | 0 => []
    | 1 => [false, false, false, false]
    | 2 => [true, false, false, true, true]
    | 3 => [false, false, false, false, false, true, false, false, true, true, false]
    | 4 => [false, false, false, false, false, true, false, false, true, true]
    | 5 => [false, false, false, false, true, false, false, true, true, true, false]
    | 6 => [false, false, false, false, false, true, true, false, false]
    | 7 => [false, false, false, false, false, true, false, false, true, true, true]
    | 8 => [false, false, true, true, true]
    | 9 => [true, true, false, false, true]
    | 10 => [false, true, false, false, true]
    | _ => [false, true, true]
  | 1 => match i.1 % 12 with
    | 0 => [false, false, false, false, true, false, false, true, true, true]
    | 1 => [true, true, false]
    | 2 => [false, false, false, true, false, false, true, true, true, false]
    | 3 => [false, true, true, true, false]
    | 4 => [false, false, false, false, false, true, true, false, false, true]
    | 5 => [false, false, false, false, true, false, false, true, true, false, false]
    | 6 => [false, false, false, true, false, false, true, true, false, false]
    | 7 => [false, false, false, false, true, false, false, true, true, false]
    | 8 => [false, false]
    | 9 => [false, false, false, true, true, true]
    | 10 => [true, true, false, false, true, true, false, false]
    | _ => [false, false, true, true, true, false]
  | 2 => match i.1 % 12 with
    | 0 => [true, true, false, false, true, true, false]
    | 1 => [false, false, true, false, false, true]
    | 2 => [false, true, true, false, false, true, true, false]
    | 3 => [true, false, false, true, true, false, false, true]
    | 4 => [false, false, false, false, true, true, false, false]
    | 5 => [false, false, true, true, false, false, true, true]
    | 6 => [false, false, false, false, false, true, true, false]
    | 7 => [false, true, true, false, false, true, true]
    | 8 => [true, true]
    | 9 => [false, false, true, true]
    | 10 => [false, false, true, false]
    | _ => [true, true, false, false]
  | 3 => match i.1 % 12 with
    | 0 => [false, true, false]
    | 1 => [false, true, true, false]
    | 2 => [false, false, true]
    | 3 => [false, true, false, false]
    | 4 => [true, false, false, true]
    | 5 => [false, false, false, true]
    | 6 => [false, true, true, true]
    | 7 => [true, false, false]
    | 8 => [true, true, true, false]
    | 9 => [true, false, false, true, true, false]
    | 10 => [false, false, false, false, false, true, false, false, true, true, true, false]
    | _ => [false, true, true, false, false, true, true, false, false]
  | 4 => match i.1 % 12 with
    | 0 => [false, false, true, false, false]
    | 1 => [false, false, true, true, false, false, true, true, false, false, true]
    | 2 => [false, true, true, false, false, true]
    | 3 => [true, false, false, true, true, false, false, true, true, false, false]
    | 4 => [false, false, false, true, true, false, false, true, true]
    | 5 => [false, true]
    | 6 => [true, false, false, true, true, true]
    | 7 => [false, false, false, true, false]
    | 8 => [false, true, true, false, false, true, true, false, false, true]
    | 9 => [false, true, true, false, false, true, true, false, false, true, true]
    | 10 => [false, true, false, false, true, true]
    | _ => [false, false, false, false, false, true, false, false, true, true, false, false]
  | 5 => match i.1 % 12 with
    | 0 => [false, false, true, false, false, true, true, false, false]
    | 1 => [false, false, false, false, true, false, false, true, true]
    | 2 => [false, false, true, true, false, false, true, true, false]
    | 3 => [true, false, false, true, true, false, false, true, true, false]
    | 4 => [true, false]
    | 5 => [false, false, false, true, false, false, true, true, true]
    | 6 => [false, false, false, false, true]
    | 7 => [true, true, false, false, true, true]
    | 8 => [true, true, false, false, true, true, false, false, true]
    | 9 => [false, false, false, false, true, true, false, false, true]
    | 10 => [true, false, false, true, true, false, false, true, true]
    | _ => [false, false, false, false, false, true, false, false]
  | 6 => match i.1 % 12 with
    | 0 => [true, true, false, false, true, true, false, false, true, true, false]
    | 1 => [false, false, true, false, false, true, true, true, false]
    | 2 => [false, false, false, true, false, false, true, true, false]
    | 3 => [false, false, false, true, true, true, false]
    | 4 => [false, false, false, true, false, false]
    | 5 => [false, false, false, false, true, true, true]
    | 6 => [true]
    | 7 => [false, false, false, true, false, false, true]
    | 8 => [false, false, false, false, true, false, false]
    | 9 => [false, false, false, false, false, true]
    | 10 => [false, false, false, false, true, true, false]
    | _ => [false, false, false, false, true, false]
  | 7 => match i.1 % 12 with
    | 0 => [false, false, false, true, true, false, false]
    | 1 => [false, false, false, false, false, true, false]
    | 2 => [false, false, false, false, false, true, true]
    | 3 => [false, false, false, true, true]
    | 4 => [false, false, false, false, true, true, false, false, true, true]
    | 5 => [false, false, true, true, false]
    | 6 => [false, false, false, false, false, true, true, false, false, true, true]
    | 7 => [false, true, true, false, false]
    | 8 => [false, false, true, true, false, false, true, true, false, false]
    | 9 => [true, true, false, false, true, true, false, false, true, true]
    | 10 => [false, false, false, false, false, true, false, false, true]
    | _ => [false, false, false, true, true, false, false, true, true, false]
  | 8 => match i.1 % 12 with
    | 0 => [false, false, false, false, false, true, true, true, false]
    | 1 => [false, false, false, true, true, false, false, true, true, false, false]
    | 2 => [true, true, true]
    | 3 => [false, false, false, false, false]
    | 4 => [false, true, false, false, true, true, false]
    | 5 => [true, false, false, true, true, false, false]
    | 6 => [false, true, false, false, true, true, false, false]
    | 7 => [false, false, true, true, false, false, true]
    | 8 => [false, false, false, false, true, true, true, false]
    | 9 => [true, false, false, true, true, true, false]
    | 10 => [false, false, false, true, true, false]
    | _ => [false, true, false, false, true, true, true]
  | _ => match i.1 % 12 with
    | 0 => [false, false, false, false, true, true]
    | 1 => [false, false, false, false, true, false, false, true]
    | 2 => [false, false, false, true, true, false, false, true]
    | 3 => [false, false, false, false, false, true, true, true]
    | 4 => [false, false, true, false, false, true, true, true]
    | 5 => [false, false, true, true, false, false]
    | 6 => [false, true, false, false, true, true, true, false]
    | 7 => [false, false, true, false, false, true, true]
    | 8 => [false, false, true, false, false, true, true, false]
    | 9 => [false, false, false, true, false, false, true, true]
    | 10 => [false]
    | _ => [false, false, false]

def sIdx : Fin 120 := 118
def tIdx : Fin 120 := 78

def evalWord (a : Fin 120) (w : List Bool) : Fin 120 :=
  w.foldl (fun acc b => if b then mulT acc else mulS acc) a
def mulFin (a b : Fin 120) : Fin 120 := evalWord a (genWord b)

lemma gZ_one : gZ 0 = ((2, 0), (0, 0), (0, 0), (0, 0)) := by decide +kernel
lemma gZ_sIdx : gZ sIdx = ((1, 0), (1, 0), (1, 0), (1, 0)) := by decide +kernel
lemma gZ_tIdx : gZ tIdx = ((0, 1), (-1, 1), (1, 0), (0, 0)) := by decide +kernel
lemma gZ_norm : ∀ a : Fin 120, qnorm4Z (gZ a) = (4, 0) := by decide +kernel
lemma gZ_inv : ∀ a : Fin 120, qconjZ (gZ a) = gZ (invFin a) := by decide +kernel
lemma gZ_mulS : ∀ a : Fin 120, qmulRaw (gZ a) (gZ sIdx) = qsmul2 (gZ (mulS a)) := by decide +kernel
lemma gZ_mulT : ∀ a : Fin 120, qmulRaw (gZ a) (gZ tIdx) = qsmul2 (gZ (mulT a)) := by decide +kernel
lemma gZ_word : ∀ b : Fin 120, mulFin 0 b = b := by decide +kernel
lemma gZ_ne_zero_re_le : ∀ a : Fin 120, a ≠ 0 → a.1 ∉ [75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] → zpos (zsub (1, 0) (gZ a).1) = true ∨ (gZ a).1 = (1, 0) := by decide +kernel

theorem three_halves_lt_phiVal : 3 / 2 < phiVal := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg (5 : ℝ)
  unfold phiVal
  nlinarith

theorem phiVal_lt_two : phiVal < 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg (5 : ℝ)
  unfold phiVal
  nlinarith

theorem irrational_phiVal : Irrational phiVal := by
  have h : Irrational (Real.sqrt 5) := by
    exact_mod_cast (show Nat.Prime 5 by decide).irrational_sqrt
  have h' := (h.ratCast_add 1).div_ratCast (q := 2) (by norm_num)
  simpa [phiVal] using h'

theorem ztoReal_injective : Function.Injective ztoReal := by
  intro x y h
  have him : x.2 = y.2 := by
    by_contra hne
    have hn : x.2 - y.2 ≠ 0 := sub_ne_zero.mpr hne
    apply (irrational_iff_ne_rational _).mp irrational_phiVal (y.1 - x.1) (x.2 - y.2) hn
    push_cast
    apply (eq_div_iff (by exact_mod_cast hn)).mpr
    unfold ztoReal at h
    linarith only [h, show phiVal * ((x.2 : ℝ) - y.2) =
      (x.2 : ℝ) * phiVal - (y.2 : ℝ) * phiVal by ring]
  apply Prod.ext _ him
  unfold ztoReal at h
  exact_mod_cast (show (x.1 : ℝ) = y.1 by simpa only [him, add_left_inj] using h)

/-- Interpret the four coordinates, whose integer pairs encode twice their value. -/
noncomputable def qtoReal (p : QZPhi) : Quat :=
  ⟨ztoReal p.1 / 2, ztoReal p.2.1 / 2, ztoReal p.2.2.1 / 2, ztoReal p.2.2.2 / 2⟩

theorem qtoReal_injective : Function.Injective qtoReal := by
  intro p q h
  have coord {x y : ZPhi} (hxy : ztoReal x / 2 = ztoReal y / 2) : x = y :=
    ztoReal_injective (by linarith only [hxy])
  exact Prod.ext (coord (congrArg (fun q : Quat => q.re) h)) <|
    Prod.ext (coord (congrArg (fun q : Quat => q.imI) h)) <|
    Prod.ext (coord (congrArg (fun q : Quat => q.imJ) h)) (coord (congrArg (fun q : Quat => q.imK) h))

theorem qtoReal_conj (p : QZPhi) : qtoReal (qconjZ p) = star (qtoReal p) := by
  apply Quaternion.ext
  · rw [Quaternion.re_star]
    rfl
  · rw [Quaternion.imI_star]
    change ztoReal (zneg p.2.1) / 2 = -(ztoReal p.2.1 / 2)
    rw [ztoReal_neg, neg_div]
  · rw [Quaternion.imJ_star]
    change ztoReal (zneg p.2.2.1) / 2 = -(ztoReal p.2.2.1 / 2)
    rw [ztoReal_neg, neg_div]
  · rw [Quaternion.imK_star]
    change ztoReal (zneg p.2.2.2) / 2 = -(ztoReal p.2.2.2 / 2)
    rw [ztoReal_neg, neg_div]

private theorem qtoReal_mul_of_raw {p q r : QZPhi}
    (h : qmulRaw p q = qsmul2 r) : qtoReal p * qtoReal q = qtoReal r := by
  have hw := congrArg (fun a : QZPhi => ztoReal a.1) h
  have hx := congrArg (fun a : QZPhi => ztoReal a.2.1) h
  have hy := congrArg (fun a : QZPhi => ztoReal a.2.2.1) h
  have hz := congrArg (fun a : QZPhi => ztoReal a.2.2.2) h
  simp only [qmulRaw, qsmul2, ztoReal_smul, Int.cast_ofNat, ztoReal_add, ztoReal_sub,
    ztoReal_mul] at hw hx hy hz
  apply Quaternion.ext
  · rw [Quaternion.re_mul]
    dsimp only [qtoReal]
    nlinarith only [hw]
  · rw [Quaternion.imI_mul]
    dsimp only [qtoReal]
    nlinarith only [hx]
  · rw [Quaternion.imJ_mul]
    dsimp only [qtoReal]
    nlinarith only [hy]
  · rw [Quaternion.imK_mul]
    dsimp only [qtoReal]
    nlinarith only [hz]

private theorem normSq_qtoReal (p : QZPhi) :
    Quaternion.normSq (qtoReal p) = ztoReal (qnorm4Z p) / 4 := by
  rw [Quaternion.normSq_def']
  simp only [qtoReal, qnorm4Z, ztoReal_add, ztoReal_mul]
  ring

/-- The real quaternion at the given index. -/
noncomputable def g (a : Fin 120) : Quat := qtoReal (gZ a)

private theorem gZ_nodup : ((List.finRange 120).map gZ).Nodup := by decide +kernel

theorem gZ_injective : Function.Injective gZ := by
  intro a b hab
  exact List.inj_on_of_nodup_map gZ_nodup (List.mem_finRange a) (List.mem_finRange b) hab

theorem g_injective : Function.Injective g := fun _ _ h => gZ_injective (qtoReal_injective h)

@[simp] theorem g_one : g 0 = 1 := by
  apply Quaternion.ext
  · rw [Quaternion.re_one]
    norm_num [g, gZ_one, qtoReal, ztoReal]
  · rw [Quaternion.imI_one]
    norm_num [g, gZ_one, qtoReal, ztoReal]
  · rw [Quaternion.imJ_one]
    norm_num [g, gZ_one, qtoReal, ztoReal]
  · rw [Quaternion.imK_one]
    norm_num [g, gZ_one, qtoReal, ztoReal]

private noncomputable def wordProd (w : List Bool) : Quat :=
  (w.map fun b => if b then g tIdx else g sIdx).prod

private theorem g_evalWord (a : Fin 120) (w : List Bool) :
    g (evalWord a w) = g a * wordProd w := by
  induction w generalizing a with
  | nil => simp [evalWord, wordProd]
  | cons b w ih =>
    cases b
    · change g (evalWord (mulS a) w) = g a * (g sIdx * wordProd w)
      rw [ih, ← mul_assoc]
      exact congrArg (· * wordProd w) (qtoReal_mul_of_raw (gZ_mulS a)).symm
    · change g (evalWord (mulT a) w) = g a * (g tIdx * wordProd w)
      rw [ih, ← mul_assoc]
      exact congrArg (· * wordProd w) (qtoReal_mul_of_raw (gZ_mulT a)).symm

private theorem g_eq_wordProd (a : Fin 120) : g a = wordProd (genWord a) := by
  have h := g_evalWord 0 (genWord a)
  change g (mulFin 0 a) = g 0 * wordProd (genWord a) at h
  simpa only [gZ_word, g_one, one_mul] using h

theorem g_mul (a b : Fin 120) : g a * g b = g (mulFin a b) := by
  rw [mulFin, g_evalWord, ← g_eq_wordProd]

theorem g_star (a : Fin 120) : star (g a) = g (invFin a) := by
  rw [g, ← qtoReal_conj, gZ_inv]
  rfl

@[simp] theorem g_normSq (a : Fin 120) : Quaternion.normSq (g a) = 1 := by
  rw [g, normSq_qtoReal, gZ_norm]
  norm_num [ztoReal]

/-- The finite set of the 120 real unit quaternions. -/
noncomputable def G : Finset Quat := Finset.univ.map ⟨g, g_injective⟩

theorem mem_G_iff {q : Quat} : q ∈ G ↔ ∃ a, g a = q := by
  simp [G]

@[simp] theorem card_G : G.card = 120 := by simp [G]

@[simp] theorem g_mem_G (a : Fin 120) : g a ∈ G := mem_G_iff.mpr ⟨a, rfl⟩

theorem one_mem_G : (1 : Quat) ∈ G := by simpa only [g_one] using g_mem_G 0

theorem mul_mem_G {p q : Quat} (hp : p ∈ G) (hq : q ∈ G) : p * q ∈ G := by
  obtain ⟨a, rfl⟩ := mem_G_iff.mp hp
  obtain ⟨b, rfl⟩ := mem_G_iff.mp hq
  rw [g_mul]
  exact g_mem_G _

theorem star_mem_G {q : Quat} (hq : q ∈ G) : star q ∈ G := by
  obtain ⟨a, rfl⟩ := mem_G_iff.mp hq
  rw [g_star]
  exact g_mem_G _

theorem normSq_eq_one_of_mem_G {q : Quat} (hq : q ∈ G) : Quaternion.normSq q = 1 := by
  obtain ⟨a, rfl⟩ := mem_G_iff.mp hq
  exact g_normSq a

/-- The binary icosahedral group as a subgroup of unit quaternions. -/
noncomputable def binaryIcosahedral : Subgroup (unitary Quat) where
  carrier := {q | (q : Quat) ∈ G}
  one_mem' := one_mem_G
  mul_mem' := fun ha hb => mul_mem_G ha hb
  inv_mem' := fun ha => star_mem_G ha

/-- Index the elements of the bundled subgroup in the same order as `gZ`. -/
noncomputable def indexEquiv : Fin 120 ≃ binaryIcosahedral := by
  let toGroup (a : Fin 120) : binaryIcosahedral :=
    ⟨⟨g a, Unitary.mem_iff.mpr ⟨
      by simpa only [g_normSq, Quaternion.coe_one] using Quaternion.star_mul_self (g a),
      by simpa only [g_normSq, Quaternion.coe_one] using Quaternion.self_mul_star (g a)⟩⟩,
      g_mem_G a⟩
  refine Equiv.ofBijective toGroup ⟨?_, ?_⟩
  · intro a b h
    exact g_injective (congrArg (fun q : binaryIcosahedral => (q.1 : Quat)) h)
  · intro q
    obtain ⟨a, ha⟩ := mem_G_iff.mp q.2
    exact ⟨a, Subtype.ext (Subtype.ext ha)⟩

noncomputable instance : Fintype binaryIcosahedral := Fintype.ofEquiv (Fin 120) indexEquiv

@[simp] theorem card_binaryIcosahedral : Fintype.card binaryIcosahedral = 120 :=
  (Fintype.card_congr indexEquiv).symm.trans (Fintype.card_fin 120)

/-- The two indexed generators generate the entire enumeration. -/
theorem mem_G_iff_generated {q : Quat} :
    q ∈ G ↔ q ∈ Submonoid.closure ({g sIdx, g tIdx} : Set Quat) := by
  constructor
  · intro hq
    obtain ⟨a, rfl⟩ := mem_G_iff.mp hq
    have hword (w : List Bool) : wordProd w ∈ Submonoid.closure ({g sIdx, g tIdx} : Set Quat) := by
      induction w with
      | nil => exact one_mem _
      | cons b w ih =>
        cases b
        · exact mul_mem (Submonoid.subset_closure (Set.mem_insert _ _)) ih
        · exact mul_mem (Submonoid.subset_closure (by simp)) ih
    rw [g_eq_wordProd a]
    exact hword (genWord a)
  · let M : Submonoid Quat :=
      { carrier := ↑G, one_mem' := one_mem_G, mul_mem' := mul_mem_G }
    refine fun hq => (Submonoid.closure_le (S := M)).mpr ?_ hq
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> exact g_mem_G _

theorem left_mul_preserves_distSq {q : Quat} (hq : q ∈ G) (x y : Quat) :
    Quaternion.normSq (q * x - q * y) = Quaternion.normSq (x - y) := by
  rw [← mul_sub, map_mul, normSq_eq_one_of_mem_G hq, one_mul]

theorem eq_one_of_left_mul_eq {q x : Quat} (hx : x ≠ 0) (h : q * x = x) : q = 1 := by
  apply mul_right_cancel₀ hx
  simpa only [one_mul] using h

/-- The indices of the twelve elements with real part `φ/2`. -/
def neighborIndices : Finset (Fin 120) := Finset.univ.filter (fun a => (gZ a).1 = (0, 1))

/-- The twelve neighbors of the identity as real quaternions. -/
noncomputable def N12 : Finset Quat := neighborIndices.map ⟨g, g_injective⟩

@[simp] theorem card_N12 : N12.card = 12 := by
  rw [N12, Finset.card_map]
  decide +kernel

private theorem neighborIndices_check : ∀ a : Fin 120,
    a ∈ neighborIndices ↔ a.val ∈ [75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] := by
  decide +kernel

theorem mem_N12_iff {q : Quat} : q ∈ N12 ↔ q ∈ G ∧ q.re = phiVal / 2 := by
  have hRe (a : Fin 120) : (g a).re = phiVal / 2 ↔ (gZ a).1 = (0, 1) := by
    change ztoReal (gZ a).1 / 2 = phiVal / 2 ↔ _
    have hphi : ztoReal (0, 1) = phiVal := by norm_num [ztoReal]
    rw [← hphi, div_left_inj' (by norm_num : (2 : ℝ) ≠ 0), ztoReal_injective.eq_iff]
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp h
    change g a = q at he
    rw [← he]
    exact ⟨g_mem_G a, (hRe a).mpr (Finset.mem_filter.mp ha).2⟩
  · rintro ⟨hq, hReQ⟩
    obtain ⟨a, rfl⟩ := mem_G_iff.mp hq
    exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hRe a).mp hReQ⟩, rfl⟩

theorem star_mem_N12 {q : Quat} (hq : q ∈ N12) : star q ∈ N12 := by
  obtain ⟨hg, hr⟩ := mem_N12_iff.mp hq
  exact mem_N12_iff.mpr ⟨star_mem_G hg, by simpa only [Quaternion.re_star] using hr⟩

theorem re_le_half_of_not_mem_N12 {q : Quat} (hq : q ∈ G) (h1 : q ≠ 1) (hn : q ∉ N12) :
    q.re ≤ 1 / 2 := by
  obtain ⟨a, rfl⟩ := mem_G_iff.mp hq
  have h0 : a ≠ 0 := fun ha => h1 (ha ▸ g_one)
  have ha : a ∉ neighborIndices := fun ha => hn (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
  rcases gZ_ne_zero_re_le a h0 (fun h => ha ((neighborIndices_check a).mpr h)) with h | h
  · have hp := ztoReal_pos_of_zpos _ h
    rw [ztoReal_sub] at hp
    norm_num [ztoReal] at hp
    change ztoReal (gZ a).1 / 2 ≤ 1 / 2
    unfold ztoReal
    linarith only [hp]
  · change ztoReal (gZ a).1 / 2 ≤ 1 / 2
    rw [h]
    norm_num [ztoReal]

/-- The imaginary coordinates, in the order `i, j, k`. -/
def imCoord (q : Quat) : Fin 3 → ℝ := ![q.imI, q.imJ, q.imK]

private def imCoordZ (p : QZPhi) : Fin 3 → ZPhi := ![p.2.1, p.2.2.1, p.2.2.2]

private theorem neighbor_moment_Z (i j : Fin 3) :
    ∑ a ∈ neighborIndices, zmul (imCoordZ (gZ a) i) (imCoordZ (gZ a) j) =
      if i = j then ((12, -4) : ZPhi) else 0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private noncomputable def ztoRealAdd : ZPhi →+ ℝ where
  toFun := ztoReal
  map_zero' := by norm_num [ztoReal]
  map_add' x y := ztoReal_add x y

/-- The imaginary second moment of the twelve neighbors is `(3 - φ) I₃`. -/
theorem neighbor_moment (i j : Fin 3) :
    ∑ q ∈ N12, imCoord q i * imCoord q j = if i = j then 3 - phiVal else 0 := by
  have hcoord (a : Fin 120) (k : Fin 3) :
      imCoord (g a) k = ztoReal (imCoordZ (gZ a) k) / 2 := by
    fin_cases k <;> rfl
  have hsum := congrArg ztoRealAdd (neighbor_moment_Z i j)
  rw [map_sum] at hsum
  change ∑ a ∈ neighborIndices, ztoReal (zmul (imCoordZ (gZ a) i) (imCoordZ (gZ a) j)) =
    ztoReal (if i = j then (12, -4) else 0) at hsum
  simp only [N12, Finset.sum_map, Function.Embedding.coeFn_mk, hcoord]
  calc
    _ = (∑ a ∈ neighborIndices, ztoReal (zmul (imCoordZ (gZ a) i) (imCoordZ (gZ a) j))) / 4 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by rw [ztoReal_mul]; ring
    _ = _ := by
      rw [hsum]
      split_ifs
      · norm_num [ztoReal]
        ring
      · norm_num [ztoReal]

/-- Dot product with the imaginary part of a real quaternion. -/
noncomputable def imDot (u : Fin 3 → ℝ) (q : Quat) : ℝ :=
  ∑ i, u i * imCoord q i

theorem imDot_star (u : Fin 3 → ℝ) (q : Quat) : imDot u (star q) = -imDot u q := by
  have h (i : Fin 3) : imCoord (star q) i = -imCoord q i := by
    fin_cases i <;> rfl
  simp [imDot, h, Finset.sum_neg_distrib]

theorem sum_imDot_sq (u : Fin 3 → ℝ) :
    ∑ q ∈ N12, imDot u q ^ 2 = (3 - phiVal) * ∑ i, u i ^ 2 := by
  calc
    _ = ∑ q ∈ N12, ∑ i, ∑ j, (u i * u j) * (imCoord q i * imCoord q j) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [imDot, pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, (u i * u j) * (∑ q ∈ N12, imCoord q i * imCoord q j) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      simp only [neighbor_moment, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

theorem norm_bound_of_neighbor_inequalities (u : Fin 3 → ℝ)
    (hu : ∀ q ∈ N12, imDot u q ≤ 1 / 2) : (3 - phiVal) * ∑ i, u i ^ 2 ≤ 3 := by
  rw [← sum_imDot_sq]
  calc
    _ ≤ ∑ _q ∈ N12, (1 / 2 : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun q hq => ?_
      have h := hu (star q) (star_mem_N12 hq)
      rw [imDot_star] at h
      exact sq_le_sq' (by linarith only [h]) (hu q hq)
    _ = _ := by norm_num [Finset.sum_const, card_N12]

/-- The neighbor inequalities imply strictness of every nonneighbor inequality on
the supporting hyperplane at the identity. -/
theorem nonneighbor_strict (u : Fin 3 → ℝ) (hu : ∀ q ∈ N12, imDot u q ≤ 1 / 2)
    {q : Quat} (hq : q ∈ G) (h1 : q ≠ 1) (hn : q ∉ N12) :
    phiVal ^ 2 * q.re + imDot u q < phiVal ^ 2 := by
  have hr := re_le_half_of_not_mem_N12 hq h1 hn
  have hp : 0 < 3 - phiVal := by linarith [phiVal_lt_two]
  have hd : 0 < 1 - q.re := by linarith
  have him : ∑ i : Fin 3, imCoord q i ^ 2 = 1 - q.re ^ 2 := by
    have h := normSq_eq_one_of_mem_G hq
    rw [Quaternion.normSq_def'] at h
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, imCoord, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero]
    linarith only [h]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (imCoord q)
  change imDot u q ^ 2 ≤ (∑ i, u i ^ 2) * (∑ i, imCoord q i ^ 2) at hcs
  have him_nonneg : 0 ≤ 1 - q.re ^ 2 := by
    rw [← him]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [him] at hcs
  have hphi : (3 - phiVal) * phiVal ^ 4 = 3 + 4 * phiVal := by
    rw [show phiVal ^ 4 = (phiVal ^ 2) ^ 2 by ring, phiVal_sq]
    calc
      _ = (3 - phiVal) * (3 * phiVal + 2) := by
        congr 1
        nlinarith only [phiVal_sq]
      _ = _ := by nlinarith only [phiVal_sq]
  have hs : (3 - phiVal) * imDot u q ^ 2 <
      (3 - phiVal) * (phiVal ^ 2 * (1 - q.re)) ^ 2 := by
    calc
      _ ≤ ((3 - phiVal) * ∑ i, u i ^ 2) * (1 - q.re ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hcs hp.le
      _ ≤ 3 * (1 - q.re ^ 2) :=
        mul_le_mul_of_nonneg_right (norm_bound_of_neighbor_inequalities u hu) him_nonneg
      _ ≤ 9 * (1 - q.re) ^ 2 := by
        nlinarith only [mul_nonneg hd.le (show 0 ≤ 1 - 2 * q.re by linarith)]
      _ < (3 - phiVal) * (phiVal ^ 2 * (1 - q.re)) ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← pow_mul, hphi]
        exact mul_lt_mul_of_pos_right (by linarith [three_halves_lt_phiVal]) (pow_pos hd 2)
  have hsq := lt_of_mul_lt_mul_left hs hp.le
  have hpos := mul_nonneg (sq_nonneg phiVal) hd.le
  have hlt := (abs_lt_of_sq_lt_sq' hsq hpos).2
  linarith only [hlt, show phiVal ^ 2 * (1 - q.re) = phiVal ^ 2 - phiVal ^ 2 * q.re by ring]

end MO355828Proof.BI
-- === DodecahedronData.lean ===
/-!
# Exact dodecahedral fundamental domain D1 and Poincare 2-skeleton combinatorics
-/

namespace MO355828Proof.DD

open scoped BigOperators
open MO355828Proof.BI

/-- Standard 4D Euclidean inner product on quaternions. -/
def qInner (x y : Quat) : ℝ :=
  x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK

theorem qInner_comm (x y : Quat) : qInner x y = qInner y x := by
  simp only [qInner]; ring

theorem qInner_add_left (x y z : Quat) : qInner (x + y) z = qInner x z + qInner y z := by
  simp only [qInner, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]; ring

theorem qInner_sub_left (x y z : Quat) : qInner (x - y) z = qInner x z - qInner y z := by
  simp only [qInner, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]; ring

theorem qInner_smul_left (c : ℝ) (x y : Quat) : qInner (c • x) y = c * qInner x y := by
  simp only [qInner, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]; ring

theorem qInner_add_right (x y z : Quat) : qInner x (y + z) = qInner x y + qInner x z := by
  rw [qInner_comm, qInner_add_left, qInner_comm y x, qInner_comm z x]

theorem qInner_smul_right (c : ℝ) (x y : Quat) : qInner x (c • y) = c * qInner x y := by
  rw [qInner_comm, qInner_smul_left, qInner_comm]

theorem qInner_neg_left (x y : Quat) : qInner (-x) y = -qInner x y := by
  simp only [qInner, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg]; ring

theorem qInner_zero_left (y : Quat) : qInner 0 y = 0 := by
  simp only [qInner, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero]; ring

theorem qInner_self (x : Quat) : qInner x x = Quaternion.normSq x := by
  rw [Quaternion.normSq_def']; simp only [qInner]; ring

theorem qInner_one (x : Quat) : qInner x 1 = x.re := by
  simp only [qInner, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]; ring

theorem qInner_mul_left {q : Quat} (hq : q ∈ G) (x y : Quat) :
    qInner (q * x) (q * y) = qInner x y := by
  have hpol (u v : Quat) : qInner u v = (Quaternion.normSq (u + v) - Quaternion.normSq u - Quaternion.normSq v) / 2 := by
    rw [← qInner_self, ← qInner_self, ← qInner_self, qInner_add_left, qInner_add_right, qInner_add_right, qInner_comm v u]
    ring
  rw [hpol, hpol, ← mul_add, map_mul, map_mul, map_mul, normSq_eq_one_of_mem_G hq, one_mul, one_mul, one_mul]

theorem qInner_conj_left {q : Quat} (hq : q ∈ G) (x y : Quat) :
    qInner (star q * x) y = qInner x (q * y) := by
  have h := qInner_mul_left hq (star q * x) y
  rw [← mul_assoc] at h
  have hqs : q * star q = 1 := by
    simpa [normSq_eq_one_of_mem_G hq] using Quaternion.self_mul_star q
  simpa only [hqs, one_mul] using h.symm

def qaddZ (p q : QZPhi) : QZPhi :=
  (zadd p.1 q.1, zadd p.2.1 q.2.1, zadd p.2.2.1 q.2.2.1, zadd p.2.2.2 q.2.2.2)

def qsubZ (p q : QZPhi) : QZPhi :=
  (zsub p.1 q.1, zsub p.2.1 q.2.1, zsub p.2.2.1 q.2.2.1, zsub p.2.2.2 q.2.2.2)

def qnegZ (p : QZPhi) : QZPhi :=
  (zneg p.1, zneg p.2.1, zneg p.2.2.1, zneg p.2.2.2)

def qsmulZ (n : ℤ) (p : QZPhi) : QZPhi :=
  (zsmul n p.1, zsmul n p.2.1, zsmul n p.2.2.1, zsmul n p.2.2.2)

def qscaleZ (c : ZPhi) (p : QZPhi) : QZPhi :=
  (zmul c p.1, zmul c p.2.1, zmul c p.2.2.1, zmul c p.2.2.2)

def qComp (p : QZPhi) (a : Fin 4) : ZPhi :=
  match a with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2

def quatComp (q : Quat) (a : Fin 4) : ℝ :=
  match a with | 0 => q.re | 1 => q.imI | 2 => q.imJ | 3 => q.imK

noncomputable def qRaw (p : QZPhi) : Quat :=
  ⟨ztoReal p.1, ztoReal p.2.1, ztoReal p.2.2.1, ztoReal p.2.2.2⟩

theorem qRaw_add (p q : QZPhi) : qRaw (qaddZ p q) = qRaw p + qRaw q := by
  apply Quaternion.ext
  · rw [Quaternion.re_add]; exact ztoReal_add _ _
  · rw [Quaternion.imI_add]; exact ztoReal_add _ _
  · rw [Quaternion.imJ_add]; exact ztoReal_add _ _
  · rw [Quaternion.imK_add]; exact ztoReal_add _ _

theorem qRaw_sub (p q : QZPhi) : qRaw (qsubZ p q) = qRaw p - qRaw q := by
  apply Quaternion.ext
  · rw [Quaternion.re_sub]; exact ztoReal_sub _ _
  · rw [Quaternion.imI_sub]; exact ztoReal_sub _ _
  · rw [Quaternion.imJ_sub]; exact ztoReal_sub _ _
  · rw [Quaternion.imK_sub]; exact ztoReal_sub _ _

theorem qRaw_neg (p : QZPhi) : qRaw (qnegZ p) = -qRaw p := by
  apply Quaternion.ext
  · rw [Quaternion.re_neg]; exact ztoReal_neg _
  · rw [Quaternion.imI_neg]; exact ztoReal_neg _
  · rw [Quaternion.imJ_neg]; exact ztoReal_neg _
  · rw [Quaternion.imK_neg]; exact ztoReal_neg _

theorem qRaw_smul (n : ℤ) (p : QZPhi) : qRaw (qsmulZ n p) = (n : ℝ) • qRaw p := by
  apply Quaternion.ext
  · rw [Quaternion.re_smul, smul_eq_mul]; exact ztoReal_smul _ _
  · rw [Quaternion.imI_smul, smul_eq_mul]; exact ztoReal_smul _ _
  · rw [Quaternion.imJ_smul, smul_eq_mul]; exact ztoReal_smul _ _
  · rw [Quaternion.imK_smul, smul_eq_mul]; exact ztoReal_smul _ _

theorem qRaw_scale (c : ZPhi) (p : QZPhi) : qRaw (qscaleZ c p) = ztoReal c • qRaw p := by
  apply Quaternion.ext
  · rw [Quaternion.re_smul, smul_eq_mul]; exact ztoReal_mul _ _
  · rw [Quaternion.imI_smul, smul_eq_mul]; exact ztoReal_mul _ _
  · rw [Quaternion.imJ_smul, smul_eq_mul]; exact ztoReal_mul _ _
  · rw [Quaternion.imK_smul, smul_eq_mul]; exact ztoReal_mul _ _

theorem qRaw_gZ (a : Fin 120) : qRaw (gZ a) = (2 : ℝ) • g a := by
  apply Quaternion.ext
  · rw [Quaternion.re_smul, smul_eq_mul]; change ztoReal (gZ a).1 = 2 * (ztoReal (gZ a).1 / 2); ring
  · rw [Quaternion.imI_smul, smul_eq_mul]; change ztoReal (gZ a).2.1 = 2 * (ztoReal (gZ a).2.1 / 2); ring
  · rw [Quaternion.imJ_smul, smul_eq_mul]; change ztoReal (gZ a).2.2.1 = 2 * (ztoReal (gZ a).2.2.1 / 2); ring
  · rw [Quaternion.imK_smul, smul_eq_mul]; change ztoReal (gZ a).2.2.2 = 2 * (ztoReal (gZ a).2.2.2 / 2); ring

theorem qInner_qRaw_g (p : QZPhi) (a : Fin 120) :
    qInner (qRaw p) (g a) = ztoReal (qdot4Z p (gZ a)) / 2 := by
  simp only [qInner, qRaw, g, qtoReal, qdot4Z, ztoReal_add, ztoReal_mul]
  ring

theorem phiVal_sq_eq_half_ztoReal : phiVal ^ 2 = ztoReal (2, 2) / 2 := by
  simp only [ztoReal, Int.cast_ofNat]
  linarith [phiVal_sq]

theorem qInner_qRaw_eq_phiSq {p : QZPhi} {a : Fin 120} (h : qdot4Z p (gZ a) = (2, 2)) :
    qInner (qRaw p) (g a) = phiVal ^ 2 := by
  rw [qInner_qRaw_g, h, ← phiVal_sq_eq_half_ztoReal]

theorem qInner_qRaw_lt_phiSq {p : QZPhi} {a : Fin 120}
    (h : zpos (zsub (2, 2) (qdot4Z p (gZ a))) = true) :
    qInner (qRaw p) (g a) < phiVal ^ 2 := by
  have hp := ztoReal_pos_of_zpos _ h
  rw [ztoReal_sub] at hp
  rw [qInner_qRaw_g, phiVal_sq_eq_half_ztoReal]
  linarith

theorem g_mul_qRaw {a : Fin 120} {x y : QZPhi} (h : qmulRaw (gZ a) x = qsmul2 y) :
    g a * qRaw x = qRaw y := by
  have hw := congrArg (fun r : QZPhi => ztoReal r.1) h
  have hx := congrArg (fun r : QZPhi => ztoReal r.2.1) h
  have hy := congrArg (fun r : QZPhi => ztoReal r.2.2.1) h
  have hz := congrArg (fun r : QZPhi => ztoReal r.2.2.2) h
  simp only [qmulRaw, qsmul2, ztoReal_smul, Int.cast_ofNat, ztoReal_add, ztoReal_sub, ztoReal_mul] at hw hx hy hz
  apply Quaternion.ext
  · rw [Quaternion.re_mul]; dsimp only [g, qtoReal, qRaw]; nlinarith only [hw]
  · rw [Quaternion.imI_mul]; dsimp only [g, qtoReal, qRaw]; nlinarith only [hx]
  · rw [Quaternion.imJ_mul]; dsimp only [g, qtoReal, qRaw]; nlinarith only [hy]
  · rw [Quaternion.imK_mul]; dsimp only [g, qtoReal, qRaw]; nlinarith only [hz]

def vZ (i : Fin 20) : QZPhi :=
  match i.1 with
  | 0 => ((1, 1), (-2, 1), (0, 0), (-1, 0))
  | 1 => ((1, 1), (-2, 1), (0, 0), (1, 0))
  | 2 => ((1, 1), (-1, 0), (-2, 1), (0, 0))
  | 3 => ((1, 1), (-1, 0), (2, -1), (0, 0))
  | 4 => ((1, 1), (-1, 1), (-1, 1), (-1, 1))
  | 5 => ((1, 1), (-1, 1), (-1, 1), (1, -1))
  | 6 => ((1, 1), (-1, 1), (1, -1), (-1, 1))
  | 7 => ((1, 1), (-1, 1), (1, -1), (1, -1))
  | 8 => ((1, 1), (0, 0), (-1, 0), (-2, 1))
  | 9 => ((1, 1), (0, 0), (-1, 0), (2, -1))
  | 10 => ((1, 1), (0, 0), (1, 0), (-2, 1))
  | 11 => ((1, 1), (0, 0), (1, 0), (2, -1))
  | 12 => ((1, 1), (1, -1), (-1, 1), (-1, 1))
  | 13 => ((1, 1), (1, -1), (-1, 1), (1, -1))
  | 14 => ((1, 1), (1, -1), (1, -1), (-1, 1))
  | 15 => ((1, 1), (1, -1), (1, -1), (1, -1))
  | 16 => ((1, 1), (1, 0), (-2, 1), (0, 0))
  | 17 => ((1, 1), (1, 0), (2, -1), (0, 0))
  | 18 => ((1, 1), (2, -1), (0, 0), (-1, 0))
  | _ => ((1, 1), (2, -1), (0, 0), (1, 0))

noncomputable def vQ (i : Fin 20) : Quat := qRaw (vZ i)

def vTightList (i : Fin 20) : List (Fin 120) :=
  match i.1 with
  | 0 => [0, 76, 79, 81]
  | 1 => [0, 75, 80, 82]
  | 2 => [0, 75, 76, 83]
  | 3 => [0, 75, 76, 84]
  | 4 => [0, 78, 80, 85]
  | 5 => [0, 78, 79, 86]
  | 6 => [0, 77, 82, 85]
  | 7 => [0, 77, 81, 86]
  | 8 => [0, 77, 81, 83]
  | 9 => [0, 77, 82, 83]
  | 10 => [0, 78, 79, 84]
  | 11 => [0, 78, 80, 84]
  | 12 => [0, 75, 80, 84]
  | 13 => [0, 76, 79, 84]
  | 14 => [0, 75, 82, 83]
  | 15 => [0, 76, 81, 83]
  | 16 => [0, 77, 85, 86]
  | 17 => [0, 78, 85, 86]
  | 18 => [0, 79, 81, 86]
  | _ => [0, 80, 82, 85]

def vTight (i : Fin 20) : Finset (Fin 120) := (vTightList i).toFinset

lemma vTight_nodup (i : Fin 20) : (vTightList i).Nodup := by decide +kernel +revert
lemma vTight_len (i : Fin 20) : (vTightList i).length = 4 := by decide +kernel +revert

theorem card_vTight (i : Fin 20) : (vTight i).card = 4 := by
  rw [vTight, List.toFinset_card_of_nodup (vTight_nodup i), vTight_len]

private def vDotCheck (i : Fin 20) (a : Fin 120) : Bool :=
  if a ∈ vTightList i then qdot4Z (vZ i) (gZ a) == (2, 2)
  else zpos (zsub (2, 2) (qdot4Z (vZ i) (gZ a)))

private lemma vDotCheck_ok : ∀ i : Fin 20, ∀ a : Fin 120, vDotCheck i a = true := by
  decide +kernel

theorem vQ_tight_mem {i : Fin 20} {a : Fin 120} (ha : a ∈ vTight i) :
    qInner (vQ i) (g a) = phiVal ^ 2 := by
  have hmem : a ∈ vTightList i := List.mem_toFinset.mp ha
  have hc := vDotCheck_ok i a
  simp only [vDotCheck, hmem, ↓reduceIte, beq_iff_eq] at hc
  exact qInner_qRaw_eq_phiSq hc

theorem vQ_nontight_lt {i : Fin 20} {a : Fin 120} (ha : a ∉ vTight i) :
    qInner (vQ i) (g a) < phiVal ^ 2 := by
  have hmem : a ∉ vTightList i := fun h => ha (List.mem_toFinset.mpr h)
  have hc := vDotCheck_ok i a
  simp only [vDotCheck, hmem, ↓reduceIte] at hc
  exact qInner_qRaw_lt_phiSq hc

theorem vQ_le_phiSq (i : Fin 20) (a : Fin 120) : qInner (vQ i) (g a) ≤ phiVal ^ 2 := by
  by_cases ha : a ∈ vTight i
  · exact (vQ_tight_mem ha).le
  · exact (vQ_nontight_lt ha).le

theorem vQ_tight_iff (i : Fin 20) (a : Fin 120) :
    qInner (vQ i) (g a) = phiVal ^ 2 ↔ a ∈ vTight i := by
  constructor
  · intro heq
    by_contra ha
    exact (vQ_nontight_lt ha).ne heq
  · exact vQ_tight_mem

def vOrb (i : Fin 20) : Fin 5 :=
  match i.1 with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 3
  | 6 => 2
  | 7 => 4
  | 8 => 3
  | 9 => 0
  | 10 => 1
  | 11 => 2
  | 12 => 0
  | 13 => 4
  | 14 => 4
  | 15 => 1
  | 16 => 1
  | 17 => 0
  | 18 => 2
  | _ => 3

def vRep (u : Fin 5) : Fin 20 :=
  match u.1 with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | _ => 4

def vAlign (i : Fin 20) : Fin 120 :=
  match i.1 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 75
  | 6 => 76
  | 7 => 80
  | 8 => 84
  | 9 => 79
  | 10 => 82
  | 11 => 83
  | 12 => 81
  | 13 => 85
  | 14 => 78
  | 15 => 80
  | 16 => 75
  | 17 => 76
  | 18 => 75
  | _ => 76

lemma vOrb_vRep (u : Fin 5) : vOrb (vRep u) = u := by decide +kernel +revert

private lemma vAlign_raw (i : Fin 20) :
    qmulRaw (gZ (vAlign i)) (vZ i) = qsmul2 (vZ (vRep (vOrb i))) := by decide +kernel +revert

theorem vAlign_spec (i : Fin 20) :
    g (vAlign i) * vQ i = vQ (vRep (vOrb i)) :=
  g_mul_qRaw (vAlign_raw i)

private def vTightOrbitOk (u1 u2 : Fin 5) (a : Fin 120) : Bool :=
  if (vTightList (vRep u1)).all (fun b => mulFin a b ∈ vTightList (vRep u2))
  then (u1 == u2) && (a == 0)
  else true

private lemma vTightOrbitOk_all : ∀ u1 u2 : Fin 5, ∀ a : Fin 120, vTightOrbitOk u1 u2 a = true := by
  decide +kernel

theorem vRep_tight_orbit_unique (u1 u2 : Fin 5) (a : Fin 120)
    (h : ∀ b ∈ vTight (vRep u1), mulFin a b ∈ vTight (vRep u2)) :
    u1 = u2 ∧ a = 0 := by
  have hc := vTightOrbitOk_all u1 u2 a
  have hall : (vTightList (vRep u1)).all (fun b => mulFin a b ∈ vTightList (vRep u2)) = true := by
    rw [List.all_eq_true]
    intro b hb
    simpa only [decide_eq_true_eq] using List.mem_toFinset.mp (h b (List.mem_toFinset.mpr hb))
  simp only [vTightOrbitOk, hall, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc

theorem vRep_orbit_unique (u1 u2 : Fin 5) (a : Fin 120)
    (h : g a * vQ (vRep u1) = vQ (vRep u2)) : u1 = u2 ∧ a = 0 := by
  refine vRep_tight_orbit_unique u1 u2 a (fun b hb => ?_)
  rw [← vQ_tight_iff, ← g_mul, ← h, qInner_mul_left (g_mem_G a)]
  exact vQ_tight_mem hb

def eRep (e : Fin 10) : Fin 20 × Fin 20 :=
  match e.1 with
  | 0 => (0, 15)
  | 1 => (0, 18)
  | 2 => (12, 3)
  | 3 => (0, 13)
  | 4 => (15, 2)
  | 5 => (1, 19)
  | 6 => (1, 14)
  | 7 => (2, 3)
  | 8 => (2, 14)
  | _ => (3, 13)

def eEnd (e : Fin 10) : Fin 5 × Fin 5 :=
  match e.1 with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | _ => (3, 4)

def eTight (e : Fin 10) : Finset (Fin 120) := vTight (eRep e).1 ∩ vTight (eRep e).2

lemma eEnd_lt (e : Fin 10) : (eEnd e).1 < (eEnd e).2 := by decide +kernel +revert
lemma eEnd_orb (e : Fin 10) : vOrb (eRep e).1 = (eEnd e).1 ∧ vOrb (eRep e).2 = (eEnd e).2 := by
  decide +kernel +revert

private def eTightList (e : Fin 10) : List (Fin 120) :=
  (vTightList (eRep e).1).filter (fun b => b ∈ vTightList (eRep e).2)

lemma eTight_nodup (e : Fin 10) : (eTightList e).Nodup :=
  (vTight_nodup (eRep e).1).filter _

lemma eTight_len (e : Fin 10) : (eTightList e).length = 3 := by decide +kernel +revert

lemma eTight_eq_toFinset (e : Fin 10) : eTight e = (eTightList e).toFinset := by
  ext b
  simp [eTight, eTightList, vTight, List.mem_toFinset]

theorem card_eTight (e : Fin 10) : (eTight e).card = 3 := by
  rw [eTight_eq_toFinset, List.toFinset_card_of_nodup (eTight_nodup e), eTight_len]

theorem eRep_ne (e : Fin 10) : vQ (eRep e).1 ≠ vQ (eRep e).2 := by
  intro h
  have h1 : (vTight (eRep e).1).card = 4 := card_vTight _
  have h2 : vTight (eRep e).1 = vTight (eRep e).2 := by
    ext b; rw [← vQ_tight_iff, ← vQ_tight_iff, h]
  have h3 : (eTight e).card = 3 := card_eTight e
  rw [eTight, ← h2, Finset.inter_self, h1] at h3
  omega

private def eTightOrbitOk (e1 e2 : Fin 10) (a : Fin 120) : Bool :=
  if (eTightList e1).all (fun b => mulFin a b ∈ eTightList e2)
  then (e1 == e2) && (a == 0)
  else true

private lemma eTightOrbitOk_all : ∀ e1 e2 : Fin 10, ∀ a : Fin 120, eTightOrbitOk e1 e2 a = true := by
  decide +kernel

theorem eTight_orbit_unique (e1 e2 : Fin 10) (a : Fin 120)
    (h : ∀ b ∈ eTight e1, mulFin a b ∈ eTight e2) : e1 = e2 ∧ a = 0 := by
  have hc := eTightOrbitOk_all e1 e2 a
  have hall : (eTightList e1).all (fun b => mulFin a b ∈ eTightList e2) = true := by
    rw [List.all_eq_true]
    intro b hb
    have hb' : b ∈ eTight e1 := by rw [eTight_eq_toFinset]; exact List.mem_toFinset.mpr hb
    have hm : mulFin a b ∈ eTight e2 := h b hb'
    rw [eTight_eq_toFinset] at hm
    simpa only [decide_eq_true_eq] using List.mem_toFinset.mp hm
  simp only [eTightOrbitOk, hall, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc

theorem vRep_orbit_disjoint_eTight (u : Fin 5) (e : Fin 10) (a : Fin 120) :
    ¬ (∀ b ∈ vTight (vRep u), mulFin a b ∈ eTight e) := by
  intro h
  have hcard : (vTight (vRep u)).card ≤ (eTight e).card := by
    refine Finset.card_le_card_of_injOn (mulFin a) (fun b hb => h b hb) ?_
    intro x _ y _ hxy
    have hx := congrArg g hxy
    rw [← g_mul, ← g_mul] at hx
    exact g_injective (mul_left_cancel₀ (fun h0 => by
      have hn := g_normSq a; rw [h0, map_zero] at hn; norm_num at hn) hx)
  rw [card_vTight, card_eTight] at hcard
  omega

def repF (f : Fin 6) : Fin 120 :=
  match f.1 with
  | 0 => 75
  | 1 => 76
  | 2 => 77
  | 3 => 78
  | 4 => 79
  | _ => 80

lemma repF_mem_neighborIndices (f : Fin 6) : repF f ∈ neighborIndices := by decide +kernel +revert
lemma repF_injective : Function.Injective repF := by decide +kernel
lemma repF_ne_zero (f : Fin 6) : repF f ≠ 0 := by decide +kernel +revert
lemma repF_ne_inv (f1 f2 : Fin 6) : repF f1 ≠ invFin (repF f2) := by decide +kernel +revert

theorem neighborIndices_to_repF :
    ∀ a ∈ neighborIndices, ∃ f : Fin 6, a = repF f ∨ a = invFin (repF f) := by decide +kernel

private def fTightOrbitOk (f1 f2 : Fin 6) (a : Fin 120) : Bool :=
  if (a == 0 || a == repF f2) && ((mulFin a (repF f1) == 0) || (mulFin a (repF f1) == repF f2))
  then (f1 == f2) && (a == 0)
  else true

private lemma fTightOrbitOk_all : ∀ f1 f2 : Fin 6, ∀ a : Fin 120, fTightOrbitOk f1 f2 a = true := by
  decide +kernel

theorem fTight_orbit_unique (f1 f2 : Fin 6) (a : Fin 120)
    (ha : a = 0 ∨ a = repF f2)
    (hm : mulFin a (repF f1) = 0 ∨ mulFin a (repF f1) = repF f2) :
    f1 = f2 ∧ a = 0 := by
  have hc := fTightOrbitOk_all f1 f2 a
  have ha' : (a == 0 || a == repF f2) = true := by
    rcases ha with rfl | rfl <;> simp
  have hm' : (mulFin a (repF f1) == 0 || mulFin a (repF f1) == repF f2) = true := by
    rcases hm with h0 | h0 <;> simp [h0]
  simp only [fTightOrbitOk, ha', hm', Bool.and_self, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc

def pentV (f : Fin 6) (k : Fin 5) : Fin 20 :=
  match f.1 with
  | 0 => match k.1 with
    | 0 => 1
    | 1 => 12
    | 2 => 3
    | 3 => 2
    | _ => 14
  | 1 => match k.1 with
    | 0 => 0
    | 1 => 13
    | 2 => 3
    | 3 => 2
    | _ => 15
  | 2 => match k.1 with
    | 0 => 6
    | 1 => 9
    | 2 => 8
    | 3 => 7
    | _ => 16
  | 3 => match k.1 with
    | 0 => 4
    | 1 => 11
    | 2 => 10
    | 3 => 5
    | _ => 17
  | 4 => match k.1 with
    | 0 => 0
    | 1 => 13
    | 2 => 10
    | 3 => 5
    | _ => 18
  | _ => match k.1 with
    | 0 => 1
    | 1 => 12
    | 2 => 11
    | 3 => 4
    | _ => 19

def pentEdge (f : Fin 6) (k : Fin 5) : Fin 10 :=
  match f.1 with
  | 0 => match k.1 with
    | 0 => 0
    | 1 => 2
    | 2 => 7
    | 3 => 8
    | _ => 6
  | 1 => match k.1 with
    | 0 => 3
    | 1 => 9
    | 2 => 7
    | 3 => 4
    | _ => 0
  | 2 => match k.1 with
    | 0 => 1
    | 1 => 2
    | 2 => 9
    | 3 => 6
    | _ => 4
  | 3 => match k.1 with
    | 0 => 8
    | 1 => 4
    | 2 => 5
    | 3 => 2
    | _ => 3
  | 4 => match k.1 with
    | 0 => 3
    | 1 => 6
    | 2 => 5
    | 3 => 7
    | _ => 1
  | _ => match k.1 with
    | 0 => 0
    | 1 => 1
    | 2 => 8
    | 3 => 9
    | _ => 5

def pentSgn (f : Fin 6) (k : Fin 5) : Bool :=
  match f.1 with
  | 0 => match k.1 with
    | 0 => false
    | 1 => true
    | 2 => false
    | 3 => true
    | _ => false
  | 1 => match k.1 with
    | 0 => true
    | 1 => false
    | 2 => false
    | 3 => false
    | _ => false
  | 2 => match k.1 with
    | 0 => false
    | 1 => true
    | 2 => true
    | 3 => false
    | _ => true
  | 3 => match k.1 with
    | 0 => false
    | 1 => false
    | 2 => true
    | 3 => false
    | _ => true
  | 4 => match k.1 with
    | 0 => true
    | 1 => false
    | 2 => true
    | 3 => false
    | _ => false
  | _ => match k.1 with
    | 0 => false
    | 1 => true
    | 2 => true
    | 3 => false
    | _ => false

def pentEdgeG (f : Fin 6) (k : Fin 5) : Fin 120 :=
  match f.1 with
  | 0 => match k.1 with
    | 0 => 80
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | _ => 0
  | 1 => match k.1 with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | _ => 0
  | 2 => match k.1 with
    | 0 => 82
    | 1 => 77
    | 2 => 77
    | 3 => 86
    | _ => 85
  | 3 => match k.1 with
    | 0 => 78
    | 1 => 78
    | 2 => 79
    | 3 => 86
    | _ => 85
  | 4 => match k.1 with
    | 0 => 0
    | 1 => 79
    | 2 => 79
    | 3 => 86
    | _ => 0
  | _ => match k.1 with
    | 0 => 80
    | 1 => 80
    | 2 => 78
    | 3 => 85
    | _ => 0

def pentAdj (f : Fin 6) (k : Fin 5) : Fin 120 :=
  match f.1 with
  | 0 => match k.1 with
    | 0 => 80
    | 1 => 84
    | 2 => 76
    | 3 => 83
    | _ => 82
  | 1 => match k.1 with
    | 0 => 79
    | 1 => 84
    | 2 => 75
    | 3 => 83
    | _ => 81
  | 2 => match k.1 with
    | 0 => 82
    | 1 => 83
    | 2 => 81
    | 3 => 86
    | _ => 85
  | 3 => match k.1 with
    | 0 => 80
    | 1 => 84
    | 2 => 79
    | 3 => 86
    | _ => 85
  | 4 => match k.1 with
    | 0 => 76
    | 1 => 84
    | 2 => 78
    | 3 => 86
    | _ => 81
  | _ => match k.1 with
    | 0 => 75
    | 1 => 84
    | 2 => 78
    | 3 => 85
    | _ => 82

lemma pentV_tight_base (f : Fin 6) (k : Fin 5) :
    0 ∈ vTight (pentV f k) ∧ repF f ∈ vTight (pentV f k) := by
  have hc : ∀ f : Fin 6, ∀ k : Fin 5,
      (0 ∈ vTightList (pentV f k)) ∧ (repF f ∈ vTightList (pentV f k)) := by decide +kernel
  exact ⟨List.mem_toFinset.mpr (hc f k).1, List.mem_toFinset.mpr (hc f k).2⟩

lemma pentAdj_props (f : Fin 6) (k : Fin 5) :
    pentAdj f k ≠ 0 ∧ pentAdj f k ≠ repF f ∧
    pentAdj f k ∈ vTight (pentV f k) ∧ pentAdj f k ∈ vTight (pentV f (k + 1)) := by
  have hc : ∀ f : Fin 6, ∀ k : Fin 5,
      pentAdj f k ≠ 0 ∧ pentAdj f k ≠ repF f ∧
      pentAdj f k ∈ vTightList (pentV f k) ∧ pentAdj f k ∈ vTightList (pentV f (k + 1)) := by decide +kernel
  refine ⟨(hc f k).1, (hc f k).2.1, List.mem_toFinset.mpr (hc f k).2.2.1, List.mem_toFinset.mpr (hc f k).2.2.2⟩

private def pentEdgeAlignOk (f : Fin 6) (k : Fin 5) : Bool :=
  if pentSgn f k then
    (qmulRaw (gZ (pentEdgeG f k)) (vZ (eRep (pentEdge f k)).1) == qsmul2 (vZ (pentV f k))) &&
    (qmulRaw (gZ (pentEdgeG f k)) (vZ (eRep (pentEdge f k)).2) == qsmul2 (vZ (pentV f (k + 1))))
  else
    (qmulRaw (gZ (pentEdgeG f k)) (vZ (eRep (pentEdge f k)).2) == qsmul2 (vZ (pentV f k))) &&
    (qmulRaw (gZ (pentEdgeG f k)) (vZ (eRep (pentEdge f k)).1) == qsmul2 (vZ (pentV f (k + 1))))

private lemma pentEdgeAlignOk_all : ∀ f : Fin 6, ∀ k : Fin 5, pentEdgeAlignOk f k = true := by
  decide +kernel

theorem pentEdge_align_pos {f : Fin 6} {k : Fin 5} (hs : pentSgn f k = true) :
    g (pentEdgeG f k) * vQ (eRep (pentEdge f k)).1 = vQ (pentV f k) ∧
    g (pentEdgeG f k) * vQ (eRep (pentEdge f k)).2 = vQ (pentV f (k + 1)) := by
  have h := pentEdgeAlignOk_all f k
  simp only [pentEdgeAlignOk, hs, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨g_mul_qRaw h.1, g_mul_qRaw h.2⟩

theorem pentEdge_align_neg {f : Fin 6} {k : Fin 5} (hs : pentSgn f k = false) :
    g (pentEdgeG f k) * vQ (eRep (pentEdge f k)).2 = vQ (pentV f k) ∧
    g (pentEdgeG f k) * vQ (eRep (pentEdge f k)).1 = vQ (pentV f (k + 1)) := by
  have h := pentEdgeAlignOk_all f k
  simp only [pentEdgeAlignOk, hs, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨g_mul_qRaw h.1, g_mul_qRaw h.2⟩

def center5Z (f : Fin 6) : QZPhi :=
  match f.1 with
  | 0 => ((5, 5), (-2, -1), (0, 0), (-1, 2))
  | 1 => ((5, 5), (-2, -1), (0, 0), (1, -2))
  | 2 => ((5, 5), (-1, 2), (-2, -1), (0, 0))
  | 3 => ((5, 5), (-1, 2), (2, 1), (0, 0))
  | 4 => ((5, 5), (0, 0), (-1, 2), (-2, -1))
  | _ => ((5, 5), (0, 0), (-1, 2), (2, 1))

lemma center5Z_eq_sum (f : Fin 6) :
    center5Z f = qaddZ (qaddZ (qaddZ (vZ (pentV f 0)) (vZ (pentV f 1))) (qaddZ (vZ (pentV f 2)) (vZ (pentV f 3)))) (vZ (pentV f 4)) := by
  decide +kernel +revert

noncomputable def centerQ (f : Fin 6) : Quat :=
  (1 / 5 : ℝ) • ∑ k : Fin 5, vQ (pentV f k)

lemma centerQ_eq_qRaw (f : Fin 6) : (5 : ℝ) • centerQ f = qRaw (center5Z f) := by
  rw [center5Z_eq_sum]
  simp only [qRaw_add, centerQ, Fin.sum_univ_five, vQ, smul_smul]
  norm_num
  abel

private def centerDotCheck (f : Fin 6) (a : Fin 120) : Bool :=
  if a == 0 || a == repF f then qdot4Z (center5Z f) (gZ a) == (10, 10)
  else zpos (zsub (10, 10) (qdot4Z (center5Z f) (gZ a)))

private lemma centerDotCheck_all : ∀ f : Fin 6, ∀ a : Fin 120, centerDotCheck f a = true := by
  decide +kernel

theorem centerQ_tight_mem {f : Fin 6} {a : Fin 120} (ha : a = 0 ∨ a = repF f) :
    qInner (centerQ f) (g a) = phiVal ^ 2 := by
  have hc := centerDotCheck_all f a
  have ha' : (a == 0 || a == repF f) = true := by
    rcases ha with rfl | rfl <;> simp
  simp only [centerDotCheck, ha', ↓reduceIte, beq_iff_eq] at hc
  have h5 : (5 : ℝ) * qInner (centerQ f) (g a) = qInner (qRaw (center5Z f)) (g a) := by
    rw [← centerQ_eq_qRaw, qInner_smul_left]
  rw [qInner_qRaw_g, hc] at h5
  have hz10 : ztoReal (10, 10) = 5 * ztoReal (2, 2) := by simp [ztoReal]; ring
  rw [hz10] at h5
  rw [phiVal_sq_eq_half_ztoReal]
  linarith

theorem centerQ_nontight_lt {f : Fin 6} {a : Fin 120} (ha : a ≠ 0 ∧ a ≠ repF f) :
    qInner (centerQ f) (g a) < phiVal ^ 2 := by
  have hc := centerDotCheck_all f a
  have ha' : (a == 0 || a == repF f) = false := by
    simp [ha.1, ha.2]
  simp only [centerDotCheck, ha', Bool.false_eq_true, ↓reduceIte] at hc
  have hp := ztoReal_pos_of_zpos _ hc
  rw [ztoReal_sub] at hp
  have h5 : (5 : ℝ) * qInner (centerQ f) (g a) = qInner (qRaw (center5Z f)) (g a) := by
    rw [← centerQ_eq_qRaw, qInner_smul_left]
  rw [qInner_qRaw_g] at h5
  have hz10 : ztoReal (10, 10) = 5 * ztoReal (2, 2) := by simp [ztoReal]; ring
  rw [phiVal_sq_eq_half_ztoReal]
  linarith

theorem centerQ_le_phiSq (f : Fin 6) (a : Fin 120) : qInner (centerQ f) (g a) ≤ phiVal ^ 2 := by
  by_cases ha : a = 0 ∨ a = repF f
  · exact (centerQ_tight_mem ha).le
  · push Not at ha
    exact (centerQ_nontight_lt ha).le

theorem centerQ_tight_iff (f : Fin 6) (a : Fin 120) :
    qInner (centerQ f) (g a) = phiVal ^ 2 ↔ a = 0 ∨ a = repF f := by
  constructor
  · intro heq
    by_contra ha
    push Not at ha
    exact (centerQ_nontight_lt ha).ne heq
  · exact centerQ_tight_mem

theorem centerQ_lt_adj (f : Fin 6) (k : Fin 5) :
    qInner (centerQ f) (g (pentAdj f k)) < phiVal ^ 2 :=
  centerQ_nontight_lt ⟨(pentAdj_props f k).1, (pentAdj_props f k).2.1⟩

def dualVecZ (f : Fin 6) (k : Fin 5) : QZPhi :=
  match f.1 with
  | 0 => match k.1 with
    | 0 => ((0, 0), (0, 0), (0, 10), (0, 0))
    | 1 => ((0, 0), (0, -5), (5, 0), (-5, -5))
    | 2 => ((0, 0), (-5, 0), (-5, -5), (0, -5))
    | 3 => ((0, 0), (5, 0), (-5, -5), (0, 5))
    | _ => ((0, 0), (0, 5), (5, 0), (5, 5))
  | 1 => match k.1 with
    | 0 => ((0, 0), (0, 0), (0, 10), (0, 0))
    | 1 => ((0, 0), (0, -5), (5, 0), (5, 5))
    | 2 => ((0, 0), (-5, 0), (-5, -5), (0, 5))
    | 3 => ((0, 0), (5, 0), (-5, -5), (0, -5))
    | _ => ((0, 0), (0, 5), (5, 0), (-5, -5))
  | 2 => match k.1 with
    | 0 => ((0, 0), (-5, -5), (0, -5), (5, 0))
    | 1 => ((0, 0), (0, -5), (-5, 0), (-5, -5))
    | 2 => ((0, 0), (0, 5), (5, 0), (-5, -5))
    | 3 => ((0, 0), (5, 5), (0, 5), (5, 0))
    | _ => ((0, 0), (0, 0), (0, 0), (0, 10))
  | 3 => match k.1 with
    | 0 => ((0, 0), (-5, -5), (0, 5), (5, 0))
    | 1 => ((0, 0), (0, -5), (5, 0), (-5, -5))
    | 2 => ((0, 0), (0, 5), (-5, 0), (-5, -5))
    | 3 => ((0, 0), (5, 5), (0, -5), (5, 0))
    | _ => ((0, 0), (0, 0), (0, 0), (0, 10))
  | 4 => match k.1 with
    | 0 => ((0, 0), (-5, -5), (0, 5), (5, 0))
    | 1 => ((0, 0), (5, 0), (5, 5), (0, 5))
    | 2 => ((0, 0), (0, 10), (0, 0), (0, 0))
    | 3 => ((0, 0), (5, 0), (-5, -5), (0, -5))
    | _ => ((0, 0), (-5, -5), (0, -5), (-5, 0))
  | _ => match k.1 with
    | 0 => ((0, 0), (-5, -5), (0, 5), (-5, 0))
    | 1 => ((0, 0), (5, 0), (5, 5), (0, -5))
    | 2 => ((0, 0), (0, 10), (0, 0), (0, 0))
    | 3 => ((0, 0), (5, 0), (-5, -5), (0, 5))
    | _ => ((0, 0), (-5, -5), (0, -5), (5, 0))

noncomputable def dualVec (f : Fin 6) (k : Fin 5) : Quat := qRaw (dualVecZ f k)

private def w0Z (f : Fin 6) : QZPhi :=
  qaddZ (qscaleZ (4, 2) (gZ 0)) (qscaleZ (-1, -3) (gZ (repF f)))

private def w1Z (f : Fin 6) : QZPhi :=
  qaddZ (qscaleZ (-1, -3) (gZ 0)) (qscaleZ (4, 2) (gZ (repF f)))

private def u2Z (f : Fin 6) (k : Fin 5) : QZPhi :=
  qsubZ (qsmulZ 5 (vZ (pentV f k))) (center5Z f)

private def u3Z (f : Fin 6) (k : Fin 5) : QZPhi :=
  qsubZ (qsmulZ 5 (vZ (pentV f (k + 1)))) (center5Z f)

private lemma dualVecZ_sum_zero (f : Fin 6) :
    qaddZ (qaddZ (qaddZ (dualVecZ f 0) (dualVecZ f 1)) (qaddZ (dualVecZ f 2) (dualVecZ f 3))) (dualVecZ f 4) =
      ((0, 0), (0, 0), (0, 0), (0, 0)) := by decide +kernel +revert

private lemma sum_dualVec (f : Fin 6) : ∑ k : Fin 5, dualVec f k = 0 := by
  have hz := dualVecZ_sum_zero f
  have hraw : qRaw ((0, 0), (0, 0), (0, 0), (0, 0)) = 0 := by
    apply Quaternion.ext
    · rw [Quaternion.re_zero]; simp [qRaw, ztoReal]
    · rw [Quaternion.imI_zero]; simp [qRaw, ztoReal]
    · rw [Quaternion.imJ_zero]; simp [qRaw, ztoReal]
    · rw [Quaternion.imK_zero]; simp [qRaw, ztoReal]
  have hsum : qRaw (qaddZ (qaddZ (qaddZ (dualVecZ f 0) (dualVecZ f 1)) (qaddZ (dualVecZ f 2) (dualVecZ f 3))) (dualVecZ f 4)) =
      ∑ k : Fin 5, dualVec f k := by
    simp only [qRaw_add, Fin.sum_univ_five, dualVec]; abel
  rw [← hsum, hz, hraw]

private def outerEntryOk (f : Fin 6) (k : Fin 5) (a b : Fin 4) : Bool :=
  let s01 := zadd (zmul (qComp (gZ 0) a) (qComp (w0Z f) b))
                  (zmul (qComp (gZ (repF f)) a) (qComp (w1Z f) b))
  let lhs := zadd (zadd (zsmul 5 s01)
                        (zmul (qComp (u2Z f k) a) (zneg (qComp (dualVecZ f (k + 1)) b))))
                  (zmul (qComp (u3Z f k) a) (qComp (dualVecZ f k) b))
  lhs == (if a == b then (50, 0) else (0, 0))

private lemma outerEntryOk_all : ∀ f : Fin 6, ∀ k : Fin 5, ∀ a b : Fin 4, outerEntryOk f k a b = true := by
  decide +kernel

private lemma exists_nonneg_next_nonpos {r : Fin 5 → ℝ} (hsum : ∑ k : Fin 5, r k = 0) :
    ∃ k : Fin 5, 0 ≤ r k ∧ r (k + 1) ≤ 0 := by
  by_contra h
  push Not at h
  by_cases hneg : ∃ j : Fin 5, 0 ≤ r j
  · obtain ⟨j, hj⟩ := hneg
    have h1 : 0 < r (j + 1) := h j hj
    have h2 : 0 < r (j + 1 + 1) := h (j + 1) h1.le
    have h3 : 0 < r (j + 1 + 1 + 1) := h (j + 1 + 1) h2.le
    have h4 : 0 < r (j + 1 + 1 + 1 + 1) := h (j + 1 + 1 + 1) h3.le
    have hs : ∑ k : Fin 5, r k = r j + r (j + 1) + r (j + 1 + 1) + r (j + 1 + 1 + 1) + r (j + 1 + 1 + 1 + 1) := by
      fin_cases j <;> simp [Fin.sum_univ_five] <;> ring
    linarith
  · push Not at hneg
    have hlt : ∑ k : Fin 5, r k < 0 := by
      simp only [Fin.sum_univ_five]
      linarith [hneg 0, hneg 1, hneg 2, hneg 3, hneg 4]
    linarith

private lemma inner_qRaw_quatComp_sum (v q : Quat) :
    ∑ b : Fin 4, quatComp v b * quatComp q b = qInner v q := by
  simp only [Fin.sum_univ_four, quatComp, qInner]

private lemma sector_span_W {f : Fin 6} {k : Fin 5} {v : Quat}
    (hv1 : qInner v 1 = 0) (hvF : qInner v (g (repF f)) = 0) :
    v = (-qInner v (dualVec f (k + 1)) / 10) • (vQ (pentV f k) - centerQ f) +
        (qInner v (dualVec f k) / 10) • (vQ (pentV f (k + 1)) - centerQ f) := by
  have hw0 : qInner v (qRaw (w0Z f)) = 0 := by
    have hq : qRaw (w0Z f) = (ztoReal (4, 2) * 2) • (1 : Quat) + (ztoReal (-1, -3) * 2) • g (repF f) := by
      simp only [w0Z, qRaw_add, qRaw_scale, qRaw_gZ, g_one, smul_smul]
    rw [hq, qInner_add_right, qInner_smul_right, qInner_smul_right, hv1, hvF, mul_zero, mul_zero, add_zero]
  have hw1 : qInner v (qRaw (w1Z f)) = 0 := by
    have hq : qRaw (w1Z f) = (ztoReal (-1, -3) * 2) • (1 : Quat) + (ztoReal (4, 2) * 2) • g (repF f) := by
      simp only [w1Z, qRaw_add, qRaw_scale, qRaw_gZ, g_one, smul_smul]
    rw [hq, qInner_add_right, qInner_smul_right, qInner_smul_right, hv1, hvF, mul_zero, mul_zero, add_zero]
  have hcomp (a : Fin 4) : 50 * quatComp v a =
      qInner v (dualVec f (k + 1)) * (-quatComp (qRaw (u2Z f k)) a) +
      qInner v (dualVec f k) * quatComp (qRaw (u3Z f k)) a := by
    have hrow (b : Fin 4) :
        5 * (ztoReal (qComp (gZ 0) a) * ztoReal (qComp (w0Z f) b) +
             ztoReal (qComp (gZ (repF f)) a) * ztoReal (qComp (w1Z f) b)) +
        ztoReal (qComp (u2Z f k) a) * (-ztoReal (qComp (dualVecZ f (k + 1)) b)) +
        ztoReal (qComp (u3Z f k) a) * ztoReal (qComp (dualVecZ f k) b) =
          if a = b then 50 else 0 := by
      have hc := outerEntryOk_all f k a b
      simp only [outerEntryOk, beq_iff_eq] at hc
      have hr := congrArg ztoReal hc
      rw [ztoReal_add, ztoReal_add, ztoReal_smul, ztoReal_add, ztoReal_mul, ztoReal_mul,
          ztoReal_mul, ztoReal_neg, ztoReal_mul] at hr
      have h50 : ztoReal (50, 0) = 50 := by simp [ztoReal]
      have h0 : ztoReal (0, 0) = 0 := by simp [ztoReal]
      split_ifs with hab
      · rw [if_pos hab, h50] at hr; simpa using hr
      · rw [if_neg hab, h0] at hr; simpa using hr
    have hsum : ∑ b : Fin 4, quatComp v b * (if a = b then (50 : ℝ) else 0) =
        50 * quatComp v a := by
      fin_cases a <;> simp [mul_comm]
    have hsum2 : ∑ b : Fin 4, quatComp v b * (
        5 * (quatComp (qRaw (gZ 0)) a * quatComp (qRaw (w0Z f)) b +
             quatComp (qRaw (gZ (repF f))) a * quatComp (qRaw (w1Z f)) b) +
        quatComp (qRaw (u2Z f k)) a * (-quatComp (dualVec f (k + 1)) b) +
        quatComp (qRaw (u3Z f k)) a * quatComp (dualVec f k) b) = 50 * quatComp v a := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hrb := hrow b
      have hqComp (p : QZPhi) (c : Fin 4) : ztoReal (qComp p c) = quatComp (qRaw p) c := by
        fin_cases c <;> rfl
      simp only [dualVec, hqComp] at hrb ⊢
      rw [hrb]
    have hsplit : (∑ b : Fin 4, quatComp v b * (
        5 * (quatComp (qRaw (gZ 0)) a * quatComp (qRaw (w0Z f)) b +
             quatComp (qRaw (gZ (repF f))) a * quatComp (qRaw (w1Z f)) b) +
        quatComp (qRaw (u2Z f k)) a * (-quatComp (dualVec f (k + 1)) b) +
        quatComp (qRaw (u3Z f k)) a * quatComp (dualVec f k) b)) =
        5 * quatComp (qRaw (gZ 0)) a * (∑ b : Fin 4, quatComp v b * quatComp (qRaw (w0Z f)) b) +
        5 * quatComp (qRaw (gZ (repF f))) a * (∑ b : Fin 4, quatComp v b * quatComp (qRaw (w1Z f)) b) -
        quatComp (qRaw (u2Z f k)) a * (∑ b : Fin 4, quatComp v b * quatComp (dualVec f (k + 1)) b) +
        quatComp (qRaw (u3Z f k)) a * (∑ b : Fin 4, quatComp v b * quatComp (dualVec f k) b) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [hsplit, inner_qRaw_quatComp_sum, inner_qRaw_quatComp_sum, inner_qRaw_quatComp_sum,
        inner_qRaw_quatComp_sum, hw0, hw1] at hsum2
    linarith
  have hu2 : qRaw (u2Z f k) = (5 : ℝ) • (vQ (pentV f k) - centerQ f) := by
    simp only [u2Z, qRaw_sub, qRaw_smul, ← centerQ_eq_qRaw, vQ, Int.cast_ofNat, smul_sub]
  have hu3 : qRaw (u3Z f k) = (5 : ℝ) • (vQ (pentV f (k + 1)) - centerQ f) := by
    simp only [u3Z, qRaw_sub, qRaw_smul, ← centerQ_eq_qRaw, vQ, Int.cast_ofNat, smul_sub]
  apply Quaternion.ext
  · have h0 := hcomp 0; rw [hu2, hu3] at h0; dsimp [quatComp] at h0 ⊢; linarith
  · have h1 := hcomp 1; rw [hu2, hu3] at h1; dsimp [quatComp] at h1 ⊢; linarith
  · have h2 := hcomp 2; rw [hu2, hu3] at h2; dsimp [quatComp] at h2 ⊢; linarith
  · have h3 := hcomp 3; rw [hu2, hu3] at h3; dsimp [quatComp] at h3 ⊢; linarith

theorem pentagon_sector_decomp (f : Fin 6) (x : Quat)
    (hx1 : qInner x 1 = phiVal ^ 2)
    (hxF : qInner x (g (repF f)) = phiVal ^ 2)
    (hxle : ∀ a : Fin 120, qInner x (g a) ≤ phiVal ^ 2) :
    ∃ k : Fin 5, ∃ b1 b2 : ℝ, 0 ≤ b1 ∧ 0 ≤ b2 ∧ b1 + b2 ≤ 1 ∧
      x = (1 - b1 - b2) • centerQ f + b1 • vQ (pentV f k) + b2 • vQ (pentV f (k + 1)) := by
  let v := x - centerQ f
  have hv1 : qInner v 1 = 0 := by
    rw [qInner_sub_left, hx1, ← g_one, centerQ_tight_mem (Or.inl rfl), sub_self]
  have hvF : qInner v (g (repF f)) = 0 := by
    rw [qInner_sub_left, hxF, centerQ_tight_mem (Or.inr rfl), sub_self]
  have hsum : ∑ k : Fin 5, qInner v (dualVec f k) = 0 := by
    have hs := congrArg (qInner v) (sum_dualVec f)
    rw [qInner_comm v 0, qInner_zero_left] at hs
    simpa only [Fin.sum_univ_five, qInner_add_right] using hs
  obtain ⟨k, hk1, hk2⟩ := exists_nonneg_next_nonpos hsum
  refine ⟨k, -qInner v (dualVec f (k + 1)) / 10, qInner v (dualVec f k) / 10,
    by linarith, by linarith, ?_, ?_⟩
  · have hv := sector_span_W hv1 hvF (k := k)
    let h := g (pentAdj f k)
    let b1 : ℝ := -qInner v (dualVec f (k + 1)) / 10
    let b2 : ℝ := qInner v (dualVec f k) / 10
    have hle : qInner x h ≤ phiVal ^ 2 := hxle (pentAdj f k)
    have hp1 : qInner (vQ (pentV f k)) h = phiVal ^ 2 := vQ_tight_mem (pentAdj_props f k).2.2.1
    have hp2 : qInner (vQ (pentV f (k + 1))) h = phiVal ^ 2 := vQ_tight_mem (pentAdj_props f k).2.2.2
    have hc : qInner (centerQ f) h < phiVal ^ 2 := centerQ_lt_adj f k
    have hv' : v = b1 • (vQ (pentV f k) - centerQ f) + b2 • (vQ (pentV f (k + 1)) - centerQ f) := hv
    have hdot := congrArg (fun u : Quat => qInner u h) hv'
    rw [qInner_add_left, qInner_smul_left, qInner_smul_left,
        qInner_sub_left (vQ (pentV f k)) (centerQ f) h,
        qInner_sub_left (vQ (pentV f (k + 1))) (centerQ f) h, hp1, hp2] at hdot
    have hlhs : qInner v h = qInner x h - qInner (centerQ f) h := qInner_sub_left x (centerQ f) h
    rw [hlhs] at hdot
    change b1 + b2 ≤ 1
    nlinarith
  · have hv := sector_span_W hv1 hvF (k := k)
    change x - centerQ f = _ at hv
    calc x = centerQ f + (x - centerQ f) := by abel
      _ = centerQ f + ((-qInner v (dualVec f (k + 1)) / 10) • (vQ (pentV f k) - centerQ f) +
            (qInner v (dualVec f k) / 10) • (vQ (pentV f (k + 1)) - centerQ f)) := by rw [hv]
      _ = (1 - (-qInner v (dualVec f (k + 1)) / 10) - (qInner v (dualVec f k) / 10)) • centerQ f +
            (-qInner v (dualVec f (k + 1)) / 10) • vQ (pentV f k) +
            (qInner v (dualVec f k) / 10) • vQ (pentV f (k + 1)) := by module

def d2 (e : Fin 10) (f : Fin 6) : ℤ :=
  match e.1 with
  | 0 => match f.1 with
    | 0 => -1
    | 1 => -1
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | _ => -1
  | 1 => match f.1 with
    | 0 => 0
    | 1 => 0
    | 2 => -1
    | 3 => 0
    | 4 => -1
    | _ => 1
  | 2 => match f.1 with
    | 0 => 1
    | 1 => 0
    | 2 => 1
    | 3 => -1
    | 4 => 0
    | _ => 0
  | 3 => match f.1 with
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 1
    | 4 => 1
    | _ => 0
  | 4 => match f.1 with
    | 0 => 0
    | 1 => -1
    | 2 => 1
    | 3 => -1
    | 4 => 0
    | _ => 0
  | 5 => match f.1 with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 1
    | 4 => 1
    | _ => -1
  | 6 => match f.1 with
    | 0 => -1
    | 1 => 0
    | 2 => -1
    | 3 => 0
    | 4 => -1
    | _ => 0
  | 7 => match f.1 with
    | 0 => -1
    | 1 => -1
    | 2 => 0
    | 3 => 0
    | 4 => -1
    | _ => 0
  | 8 => match f.1 with
    | 0 => 1
    | 1 => 0
    | 2 => 0
    | 3 => -1
    | 4 => 0
    | _ => 1
  | _ => match f.1 with
    | 0 => 0
    | 1 => -1
    | 2 => 1
    | 3 => 0
    | 4 => 0
    | _ => -1

def Cpos (e : Fin 10) (f : Fin 6) : ℤ :=
  match e.1 with
  | 0 => match f.1 with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | _ => 0
  | 1 => match f.1 with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | _ => 0
  | 2 => match f.1 with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | _ => 0
  | 3 => match f.1 with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | _ => 0
  | 4 => match f.1 with
    | 0 => -1
    | 1 => 0
    | 2 => 0
    | 3 => -1
    | 4 => 1
    | _ => 0
  | 5 => match f.1 with
    | 0 => 0
    | 1 => -1
    | 2 => -1
    | 3 => 0
    | 4 => 1
    | _ => 0
  | 6 => match f.1 with
    | 0 => 0
    | 1 => 0
    | 2 => -1
    | 3 => -1
    | 4 => 0
    | _ => -1
  | 7 => match f.1 with
    | 0 => 0
    | 1 => -1
    | 2 => 0
    | 3 => 1
    | 4 => 0
    | _ => 1
  | 8 => match f.1 with
    | 0 => 1
    | 1 => -1
    | 2 => -1
    | 3 => 0
    | 4 => 0
    | _ => 0
  | _ => match f.1 with
    | 0 => 1
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => -1
    | _ => -1

theorem d2_eq_sum (e : Fin 10) (f : Fin 6) :
    d2 e f = ∑ k : Fin 5, if pentEdge f k = e then (if pentSgn f k then (1 : ℤ) else -1) else 0 := by
  decide +kernel +revert

theorem d2_mul_Cpos (f1 f2 : Fin 6) :
    ∑ e : Fin 10, d2 e f1 * Cpos e f2 = if f1 = f2 then 1 else 0 := by
  decide +kernel +revert

end MO355828Proof.DD
-- === PoincareComplex.lean ===
/-!
# Poincare dodecahedral 2-skeleton A and nontriviality of pi_2(A)

We model the 2-skeleton `ATilde` of the 120-cell in `EuclideanSpace ℝ (Fin 4)`, take its quotient
`A` by the free left action of `binaryIcosahedral`, prove `A` is compact and Hausdorff, prove
`pA : ATilde → A` is a covering map, construct the retraction `ψ : ATilde → S2` and section
`φTilde : S2 → ATilde`, and deduce `Nontrivial (HomotopyGroup (Fin 2) A a0)`.
-/

namespace MO355828Proof.PC

open scoped unitInterval Topology BigOperators
open Metric
open MO355828Proof.Brouwer
open MO355828Proof.SphereLoop
open MO355828Proof.BI
open MO355828Proof.DD

abbrev E4 := EuclideanSpace ℝ (Fin 4)

noncomputable def quatToE4 (q : Quat) : E4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![q.re, q.imI, q.imJ, q.imK]

def e4ToQuat (x : E4) : Quat :=
  ⟨x 0, x 1, x 2, x 3⟩

@[simp] theorem e4ToQuat_quatToE4 (q : Quat) : e4ToQuat (quatToE4 q) = q := by
  apply Quaternion.ext <;> rfl

@[simp] theorem quatToE4_e4ToQuat (x : E4) : quatToE4 (e4ToQuat x) = x := by
  apply (EuclideanSpace.equiv (Fin 4) ℝ).injective
  ext i
  fin_cases i <;> rfl

theorem quatToE4_injective : Function.Injective quatToE4 := by
  intro x y h
  simpa using congrArg e4ToQuat h

theorem e4ToQuat_injective : Function.Injective e4ToQuat := by
  intro x y h
  simpa using congrArg quatToE4 h

lemma continuous_quatToE4_mk {α : Type*} [TopologicalSpace α]
    (f0 f1 f2 f3 : α → ℝ) (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) (h3 : Continuous f3) :
    Continuous (fun a : α => quatToE4 ⟨f0 a, f1 a, f2 a, f3 a⟩) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma continuous_e4_coord (k : Fin 4) : Continuous (fun x : E4 => x k) :=
  (continuous_apply k).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous

lemma continuous_qInner_e4 (q : Quat) : Continuous (fun x : E4 => qInner (e4ToQuat x) q) := by
  have hre : (fun x : E4 => qInner (e4ToQuat x) q) = fun x =>
      ((x 0 * q.re + x 1 * q.imI) + x 2 * q.imJ) + x 3 * q.imK := by
    ext x; unfold qInner e4ToQuat; ring
  rw [hre]
  exact (((((continuous_e4_coord 0).mul continuous_const).add
    ((continuous_e4_coord 1).mul continuous_const)).add
    ((continuous_e4_coord 2).mul continuous_const)).add
    ((continuous_e4_coord 3).mul continuous_const))

lemma normSq_sub_eq_dist_sq (p q : Quat) :
    Quaternion.normSq (p - q) = dist (quatToE4 p) (quatToE4 q) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Quaternion.normSq_def',
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, quatToE4]
  rfl

lemma dist_quatToE4_mul_left {q : Quat} (hq : q ∈ G) (x y : E4) :
    dist (quatToE4 (q * e4ToQuat x)) (quatToE4 (q * e4ToQuat y)) = dist x y := by
  have hsq : dist (quatToE4 (q * e4ToQuat x)) (quatToE4 (q * e4ToQuat y)) ^ 2 = dist x y ^ 2 := by
    rw [← normSq_sub_eq_dist_sq, ← mul_sub, map_mul, normSq_eq_one_of_mem_G hq, one_mul,
        normSq_sub_eq_dist_sq, quatToE4_e4ToQuat, quatToE4_e4ToQuat]
  nlinarith [dist_nonneg (x := quatToE4 (q * e4ToQuat x)) (y := quatToE4 (q * e4ToQuat y)),
             dist_nonneg (x := x) (y := y)]

lemma continuous_qMul_e4 (q : Quat) : Continuous (fun x : E4 => quatToE4 (q * e4ToQuat x)) := by
  have h0 : Continuous (fun x : E4 => (q * e4ToQuat x).re) := by
    have heq : (fun x : E4 => (q * e4ToQuat x).re) = fun x =>
        q.re * x 0 - q.imI * x 1 - q.imJ * x 2 - q.imK * x 3 := by
      ext x; rw [Quaternion.re_mul]; rfl
    rw [heq]
    exact ((((continuous_const.mul (continuous_e4_coord 0)).sub
      (continuous_const.mul (continuous_e4_coord 1))).sub
      (continuous_const.mul (continuous_e4_coord 2))).sub
      (continuous_const.mul (continuous_e4_coord 3)))
  have h1 : Continuous (fun x : E4 => (q * e4ToQuat x).imI) := by
    have heq : (fun x : E4 => (q * e4ToQuat x).imI) = fun x =>
        q.re * x 1 + q.imI * x 0 + q.imJ * x 3 - q.imK * x 2 := by
      ext x; rw [Quaternion.imI_mul]; rfl
    rw [heq]
    exact ((((continuous_const.mul (continuous_e4_coord 1)).add
      (continuous_const.mul (continuous_e4_coord 0))).add
      (continuous_const.mul (continuous_e4_coord 3))).sub
      (continuous_const.mul (continuous_e4_coord 2)))
  have h2 : Continuous (fun x : E4 => (q * e4ToQuat x).imJ) := by
    have heq : (fun x : E4 => (q * e4ToQuat x).imJ) = fun x =>
        q.re * x 2 - q.imI * x 3 + q.imJ * x 0 + q.imK * x 1 := by
      ext x; rw [Quaternion.imJ_mul]; rfl
    rw [heq]
    exact ((((continuous_const.mul (continuous_e4_coord 2)).sub
      (continuous_const.mul (continuous_e4_coord 3))).add
      (continuous_const.mul (continuous_e4_coord 0))).add
      (continuous_const.mul (continuous_e4_coord 1)))
  have h3 : Continuous (fun x : E4 => (q * e4ToQuat x).imK) := by
    have heq : (fun x : E4 => (q * e4ToQuat x).imK) = fun x =>
        q.re * x 3 + q.imI * x 2 - q.imJ * x 1 + q.imK * x 0 := by
      ext x; rw [Quaternion.imK_mul]; rfl
    rw [heq]
    exact ((((continuous_const.mul (continuous_e4_coord 3)).add
      (continuous_const.mul (continuous_e4_coord 2))).sub
      (continuous_const.mul (continuous_e4_coord 1))).add
      (continuous_const.mul (continuous_e4_coord 0)))
  exact continuous_quatToE4_mk _ _ _ _ h0 h1 h2 h3

lemma g_neg_one : g 119 = (-1 : Quat) := by
  apply Quaternion.ext
  · rw [Quaternion.re_neg, Quaternion.re_one]
    change ztoReal (gZ 119).1 / 2 = -1
    have hg : (gZ 119).1 = (-2, 0) := by decide
    rw [hg]; norm_num [ztoReal]
  · rw [Quaternion.imI_neg, Quaternion.imI_one, neg_zero]
    change ztoReal (gZ 119).2.1 / 2 = 0
    have hg : (gZ 119).2.1 = (0, 0) := by decide
    rw [hg]; norm_num [ztoReal]
  · rw [Quaternion.imJ_neg, Quaternion.imJ_one, neg_zero]
    change ztoReal (gZ 119).2.2.1 / 2 = 0
    have hg : (gZ 119).2.2.1 = (0, 0) := by decide
    rw [hg]; norm_num [ztoReal]
  · rw [Quaternion.imK_neg, Quaternion.imK_one, neg_zero]
    change ztoReal (gZ 119).2.2.2 / 2 = 0
    have hg : (gZ 119).2.2.2 = (0, 0) := by decide
    rw [hg]; norm_num [ztoReal]

lemma g_axis_mem :
    (⟨0, 1, 0, 0⟩ : Quat) ∈ G ∧ (⟨0, -1, 0, 0⟩ : Quat) ∈ G ∧
    (⟨0, 0, 1, 0⟩ : Quat) ∈ G ∧ (⟨0, 0, -1, 0⟩ : Quat) ∈ G ∧
    (⟨0, 0, 0, 1⟩ : Quat) ∈ G ∧ (⟨0, 0, 0, -1⟩ : Quat) ∈ G := by
  have h74 : g 74 = ⟨0, 1, 0, 0⟩ := by
    have hz : gZ 74 = ((0, 0), (2, 0), (0, 0), (0, 0)) := by decide
    apply Quaternion.ext <;> simp [g, qtoReal, hz, ztoReal]
  have h45 : g 45 = ⟨0, -1, 0, 0⟩ := by
    have hz : gZ 45 = ((0, 0), (-2, 0), (0, 0), (0, 0)) := by decide
    apply Quaternion.ext <;> simp [g, qtoReal, hz, ztoReal]
  have h61 : g 61 = ⟨0, 0, 1, 0⟩ := by
    have hz : gZ 61 = ((0, 0), (0, 0), (2, 0), (0, 0)) := by decide
    apply Quaternion.ext <;> simp [g, qtoReal, hz, ztoReal]
  have h58 : g 58 = ⟨0, 0, -1, 0⟩ := by
    have hz : gZ 58 = ((0, 0), (0, 0), (-2, 0), (0, 0)) := by decide
    apply Quaternion.ext <;> simp [g, qtoReal, hz, ztoReal]
  have h60 : g 60 = ⟨0, 0, 0, 1⟩ := by
    have hz : gZ 60 = ((0, 0), (0, 0), (0, 0), (2, 0)) := by decide
    apply Quaternion.ext <;> simp [g, qtoReal, hz, ztoReal]
  have h59 : g 59 = ⟨0, 0, 0, -1⟩ := by
    have hz : gZ 59 = ((0, 0), (0, 0), (0, 0), (-2, 0)) := by decide
    apply Quaternion.ext <;> simp [g, qtoReal, hz, ztoReal]
  exact ⟨h74 ▸ g_mem_G 74, h45 ▸ g_mem_G 45, h61 ▸ g_mem_G 61,
         h58 ▸ g_mem_G 58, h60 ▸ g_mem_G 60, h59 ▸ g_mem_G 59⟩

def ATilde : Set E4 :=
  {x | (∀ a : Fin 120, qInner (e4ToQuat x) (g a) ≤ phiVal ^ 2) ∧
       ∃ a b : Fin 120, a ≠ b ∧ qInner (e4ToQuat x) (g a) = phiVal ^ 2 ∧ qInner (e4ToQuat x) (g b) = phiVal ^ 2}

theorem ATilde_ne_zero (x : ATilde) : x.1 ≠ 0 := by
  intro hx
  obtain ⟨_, a, _, _, ha, _⟩ := x.2
  have hz : e4ToQuat x.1 = 0 := by
    rw [hx]; apply Quaternion.ext <;> rfl
  rw [hz, qInner_zero_left] at ha
  nlinarith [phiVal_pos]

lemma smul_ATilde_mem {q : Quat} (hq : q ∈ G) {x : E4} (hx : x ∈ ATilde) :
    quatToE4 (q * e4ToQuat x) ∈ ATilde := by
  obtain ⟨c, rfl⟩ := mem_G_iff.mp hq
  obtain ⟨hle, a, b, hab, ha, hb⟩ := hx
  refine ⟨fun d => ?_, mulFin c a, mulFin c b, ?_, ?_, ?_⟩
  · have hq1 : qInner (g c * e4ToQuat x) (g d) = qInner (e4ToQuat x) (g (mulFin (invFin c) d)) := by
      rw [← g_mul, ← g_star, qInner_comm (g c * e4ToQuat x), ← qInner_conj_left (g_mem_G c), qInner_comm]
    simpa [hq1] using hle (mulFin (invFin c) d)
  · intro heq
    have hg := congrArg g heq
    rw [← g_mul, ← g_mul] at hg
    have h0 : g c ≠ 0 := fun h => by
      have hn := g_normSq c; rw [h, map_zero] at hn; norm_num at hn
    exact hab (g_injective (mul_left_cancel₀ h0 hg))
  · rw [e4ToQuat_quatToE4, ← g_mul, qInner_mul_left (g_mem_G c), ha]
  · rw [e4ToQuat_quatToE4, ← g_mul, qInner_mul_left (g_mem_G c), hb]

noncomputable instance : SMul binaryIcosahedral ATilde where
  smul q x := ⟨quatToE4 ((q.1 : Quat) * e4ToQuat x.1), smul_ATilde_mem q.2 x.2⟩

noncomputable instance : MulAction binaryIcosahedral ATilde where
  one_smul x := Subtype.ext (by
    change quatToE4 ((1 : Quat) * e4ToQuat x.1) = x.1
    rw [one_mul, quatToE4_e4ToQuat])
  mul_smul p q x := Subtype.ext (by
    change quatToE4 (((p.1 : Quat) * (q.1 : Quat)) * e4ToQuat x.1) =
      quatToE4 ((p.1 : Quat) * e4ToQuat (quatToE4 ((q.1 : Quat) * e4ToQuat x.1)))
    rw [e4ToQuat_quatToE4, mul_assoc])

instance : ContinuousConstSMul binaryIcosahedral ATilde where
  continuous_const_smul q :=
    ((continuous_qMul_e4 (q.1 : Quat)).comp continuous_subtype_val).subtype_mk _

theorem isClosed_ATilde : IsClosed ATilde := by
  have hc1 : IsClosed {x : E4 | ∀ a : Fin 120, qInner (e4ToQuat x) (g a) ≤ phiVal ^ 2} := by
    rw [show {x : E4 | ∀ a : Fin 120, qInner (e4ToQuat x) (g a) ≤ phiVal ^ 2} =
        ⋂ a : Fin 120, {x : E4 | qInner (e4ToQuat x) (g a) ≤ phiVal ^ 2} by ext; simp]
    exact isClosed_iInter fun a => isClosed_le (continuous_qInner_e4 (g a)) continuous_const
  have hc2 : IsClosed {x : E4 | ∃ a b : Fin 120, a ≠ b ∧ qInner (e4ToQuat x) (g a) = phiVal ^ 2 ∧
      qInner (e4ToQuat x) (g b) = phiVal ^ 2} := by
    rw [show {x : E4 | ∃ a b : Fin 120, a ≠ b ∧ qInner (e4ToQuat x) (g a) = phiVal ^ 2 ∧
          qInner (e4ToQuat x) (g b) = phiVal ^ 2} =
        ⋃ p : {p : Fin 120 × Fin 120 // p.1 ≠ p.2},
          ({x : E4 | qInner (e4ToQuat x) (g p.1.1) = phiVal ^ 2} ∩
           {x : E4 | qInner (e4ToQuat x) (g p.1.2) = phiVal ^ 2}) by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Subtype.exists]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩; exact ⟨(a, b), hab, ha, hb⟩
      · rintro ⟨⟨a, b⟩, hab, ha, hb⟩; exact ⟨a, b, hab, ha, hb⟩]
    refine isClosed_iUnion_of_finite fun p => IsClosed.inter ?_ ?_
    · exact isClosed_eq (continuous_qInner_e4 (g p.1.1)) continuous_const
    · exact isClosed_eq (continuous_qInner_e4 (g p.1.2)) continuous_const
  exact hc1.inter hc2

lemma ATilde_coord_bound {x : E4} (hx : ∀ a : Fin 120, qInner (e4ToQuat x) (g a) ≤ phiVal ^ 2)
    (k : Fin 4) : |x k| ≤ phiVal ^ 2 := by
  have h0 := hx 0
  have h119 := hx 119
  rw [g_one, qInner_one] at h0
  rw [g_neg_one] at h119
  have hn1 : qInner (e4ToQuat x) (-1) = - (x 0) := by
    simp only [qInner, e4ToQuat, Quaternion.re_neg, Quaternion.re_one,
      Quaternion.imI_neg, Quaternion.imI_one, Quaternion.imJ_neg, Quaternion.imJ_one,
      Quaternion.imK_neg, Quaternion.imK_one, neg_zero, mul_zero, add_zero]
    ring
  rw [hn1] at h119
  obtain ⟨hi, hni, hj, hnj, hk, hnk⟩ := g_axis_mem
  obtain ⟨ai, hai⟩ := mem_G_iff.mp hi
  obtain ⟨ani, hani⟩ := mem_G_iff.mp hni
  obtain ⟨aj, haj⟩ := mem_G_iff.mp hj
  obtain ⟨anj, hanj⟩ := mem_G_iff.mp hnj
  obtain ⟨ak, hak⟩ := mem_G_iff.mp hk
  obtain ⟨ank, hank⟩ := mem_G_iff.mp hnk
  fin_cases k
  · change |x 0| ≤ phiVal ^ 2; exact abs_le.mpr ⟨by linarith, h0⟩
  · change |x 1| ≤ phiVal ^ 2
    have h1 := hx ai; have h2 := hx ani
    rw [hai] at h1; rw [hani] at h2
    have hm1 : qInner (e4ToQuat x) ⟨0, 1, 0, 0⟩ = x 1 := by simp [qInner, e4ToQuat]
    have hm2 : qInner (e4ToQuat x) ⟨0, -1, 0, 0⟩ = -(x 1) := by simp [qInner, e4ToQuat]
    rw [hm1] at h1; rw [hm2] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  · change |x 2| ≤ phiVal ^ 2
    have h1 := hx aj; have h2 := hx anj
    rw [haj] at h1; rw [hanj] at h2
    have hm1 : qInner (e4ToQuat x) ⟨0, 0, 1, 0⟩ = x 2 := by simp [qInner, e4ToQuat]
    have hm2 : qInner (e4ToQuat x) ⟨0, 0, -1, 0⟩ = -(x 2) := by simp [qInner, e4ToQuat]
    rw [hm1] at h1; rw [hm2] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  · change |x 3| ≤ phiVal ^ 2
    have h1 := hx ak; have h2 := hx ank
    rw [hak] at h1; rw [hank] at h2
    have hm1 : qInner (e4ToQuat x) ⟨0, 0, 0, 1⟩ = x 3 := by simp [qInner, e4ToQuat]
    have hm2 : qInner (e4ToQuat x) ⟨0, 0, 0, -1⟩ = -(x 3) := by simp [qInner, e4ToQuat]
    rw [hm1] at h1; rw [hm2] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩

instance : CompactSpace ATilde := by
  rw [← isCompact_iff_compactSpace]
  refine Metric.isCompact_of_isClosed_isBounded isClosed_ATilde ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : E4)]
  refine ⟨2 * phiVal ^ 2, fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 = ∑ k : Fin 4, |x k| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs]
  have hbd : ∑ k : Fin 4, |x k| ^ 2 ≤ (2 * phiVal ^ 2) ^ 2 := by
    calc ∑ k : Fin 4, |x k| ^ 2
        ≤ ∑ _k : Fin 4, (phiVal ^ 2) ^ 2 := Finset.sum_le_sum fun k _ =>
          sq_le_sq' (by linarith [ATilde_coord_bound hx.1 k, abs_nonneg (x k)]) (ATilde_coord_bound hx.1 k)
      _ = 4 * (phiVal ^ 2) ^ 2 := by simp [Finset.sum_const]
      _ = (2 * phiVal ^ 2) ^ 2 := by ring
  nlinarith [norm_nonneg x, sq_nonneg phiVal]

abbrev A := MulAction.orbitRel.Quotient binaryIcosahedral ATilde

noncomputable def pA : ATilde → A :=
  Quotient.mk (MulAction.orbitRel binaryIcosahedral ATilde)

instance : CompactSpace A := Quotient.compactSpace

noncomputable def D_A_tilde (x y : E4) : ℝ :=
  ∏ a : Fin 120, dist x (quatToE4 (g a * e4ToQuat y))

lemma D_A_tilde_nonneg (x y : E4) : 0 ≤ D_A_tilde x y :=
  Finset.prod_nonneg fun _ _ => dist_nonneg

lemma continuous_D_A_tilde_left (y : E4) : Continuous (fun x : E4 => D_A_tilde x y) := by
  unfold D_A_tilde
  refine continuous_finsetProd Finset.univ fun a _ => ?_
  exact continuous_id.dist continuous_const

lemma D_A_tilde_mul_left {q : Quat} (hq : q ∈ G) (x y : E4) :
    D_A_tilde (quatToE4 (q * e4ToQuat x)) y = D_A_tilde x y := by
  obtain ⟨c, rfl⟩ := mem_G_iff.mp hq
  unfold D_A_tilde
  refine Finset.prod_bij (fun a _ => mulFin (invFin c) a) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ _ a₂ _ ha
    have hg := congrArg g ha
    rw [← g_mul, ← g_mul] at hg
    have hnz : g (invFin c) ≠ 0 := fun h => by
      have hn := g_normSq (invFin c); rw [h, map_zero] at hn; norm_num at hn
    exact g_injective (mul_left_cancel₀ hnz hg)
  · intro b _
    refine ⟨mulFin c b, Finset.mem_univ _, ?_⟩
    apply g_injective
    have hsq : star (g c) * g c = 1 := by
      simpa [g_normSq c] using Quaternion.star_mul_self (g c)
    rw [← g_mul, ← g_mul, ← mul_assoc, ← g_star, hsq, one_mul]
  · intro a _
    have hs := dist_quatToE4_mul_left (g_mem_G c) x (quatToE4 (g (mulFin (invFin c) a) * e4ToQuat y))
    have hgc : g c * (g (mulFin (invFin c) a) * e4ToQuat y) = g a * e4ToQuat y := by
      have hqs : g c * star (g c) = 1 := by
        simpa [g_normSq c] using Quaternion.self_mul_star (g c)
      rw [← mul_assoc, ← g_mul, ← g_star, ← mul_assoc, hqs, one_mul]
    rw [e4ToQuat_quatToE4, hgc] at hs
    exact hs

lemma D_A_tilde_mul_right {q : Quat} (hq : q ∈ G) (x y : E4) :
    D_A_tilde x (quatToE4 (q * e4ToQuat y)) = D_A_tilde x y := by
  obtain ⟨c, rfl⟩ := mem_G_iff.mp hq
  unfold D_A_tilde
  refine Finset.prod_bij (fun a _ => mulFin a c) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ _ a₂ _ ha
    have hg := congrArg g ha
    rw [← g_mul, ← g_mul] at hg
    have hnz : g c ≠ 0 := fun h => by
      have hn := g_normSq c; rw [h, map_zero] at hn; norm_num at hn
    exact g_injective (mul_right_cancel₀ hnz hg)
  · intro b _
    refine ⟨mulFin b (invFin c), Finset.mem_univ _, ?_⟩
    apply g_injective
    have hqs : g (invFin c) * g c = 1 := by
      rw [← g_star]
      simpa [g_normSq c] using Quaternion.star_mul_self (g c)
    rw [← g_mul, ← g_mul, mul_assoc, hqs, mul_one]
  · intro a _
    rw [e4ToQuat_quatToE4, ← mul_assoc, ← g_mul]

noncomputable def D_A : A → A → ℝ :=
  Quotient.lift₂ (fun x y : ATilde => D_A_tilde x.1 y.1) (by
    intro x₁ y₁ x₂ y₂ hx hy
    change x₁ ∈ MulAction.orbit binaryIcosahedral x₂ at hx
    change y₁ ∈ MulAction.orbit binaryIcosahedral y₂ at hy
    obtain ⟨qx, rfl⟩ := hx
    obtain ⟨qy, rfl⟩ := hy
    change D_A_tilde (quatToE4 ((qx.1 : Quat) * e4ToQuat x₂.1))
        (quatToE4 ((qy.1 : Quat) * e4ToQuat y₂.1)) = D_A_tilde x₂.1 y₂.1
    rw [D_A_tilde_mul_left qx.2, D_A_tilde_mul_right qy.2])

lemma D_A_nonneg (x y : A) : 0 ≤ D_A x y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact D_A_tilde_nonneg _ _

lemma continuous_D_A_left (y : A) : Continuous (fun x : A => D_A x y) := by
  induction y using Quotient.inductionOn with
  | h y0 =>
    change Continuous (Quotient.lift (fun x : ATilde => D_A_tilde x.1 y0.1) _)
    exact (continuous_D_A_tilde_left y0.1).comp continuous_subtype_val |>.quotient_lift _

lemma D_A_self (x : A) : D_A x x = 0 := by
  induction x using Quotient.inductionOn with
  | h x0 =>
    change D_A_tilde x0.1 x0.1 = 0
    unfold D_A_tilde
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 120)) ?_
    rw [g_one, one_mul, quatToE4_e4ToQuat, dist_self]

lemma D_A_eq_zero_iff {x y : A} : D_A x y = 0 ↔ x = y := by
  constructor
  · induction x using Quotient.inductionOn with
    | h x0 =>
      induction y using Quotient.inductionOn with
      | h y0 =>
        intro h0
        change D_A_tilde x0.1 y0.1 = 0 at h0
        unfold D_A_tilde at h0
        rw [Finset.prod_eq_zero_iff] at h0
        obtain ⟨a, _, ha⟩ := h0
        rw [dist_eq_zero] at ha
        exact Quotient.sound ⟨indexEquiv a, Subtype.ext (by
          change quatToE4 ((indexEquiv a).1 * e4ToQuat y0.1) = x0.1
          exact ha.symm)⟩
  · rintro rfl; exact D_A_self x

instance : T2Space A := by
  refine ⟨fun x y hne => ?_⟩
  have hpos : 0 < D_A x y :=
    lt_of_le_of_ne (D_A_nonneg x y) (Ne.symm (mt D_A_eq_zero_iff.mp hne))
  refine ⟨(fun z : A => D_A z y) ⁻¹' Set.Ioi (D_A x y / 2),
          (fun z : A => D_A z y) ⁻¹' Set.Iio (D_A x y / 2),
          isOpen_Ioi.preimage (continuous_D_A_left y),
          isOpen_Iio.preimage (continuous_D_A_left y),
          by simp only [Set.mem_preimage, Set.mem_Ioi]; linarith,
          by simp only [Set.mem_preimage, Set.mem_Iio, D_A_self]; linarith,
          Set.disjoint_iff.mpr fun z ⟨hz1, hz2⟩ => ?_⟩
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio] at hz1 hz2
  linarith

theorem isQuotientCoveringMap_pA : IsQuotientCoveringMap pA binaryIcosahedral where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint e := by
    let r : Fin 120 → ℝ := fun a =>
      if a = 0 then 1 else dist (quatToE4 (g a * e4ToQuat e.1)) e.1 / 3
    have hr_pos (a : Fin 120) : 0 < r a := by
      by_cases ha : a = 0
      · simp [r, ha]
      · simp only [r, ha, ↓reduceIte]
        refine div_pos (dist_pos.mpr fun h => ha ?_) (by norm_num)
        have hq : g a * e4ToQuat e.1 = e4ToQuat e.1 := by
          simpa only [e4ToQuat_quatToE4] using congrArg e4ToQuat h
        have hne : e4ToQuat e.1 ≠ 0 := fun hz =>
          ATilde_ne_zero e (e4ToQuat_injective (hz.trans (by apply Quaternion.ext <;> rfl)))
        exact g_injective (eq_one_of_left_mul_eq hne hq |>.trans g_one.symm)
    let U : Set ATilde := ⋂ a : Fin 120, {y : ATilde | dist y.1 e.1 < r a}
    refine ⟨U, ?_, fun q hq => ?_⟩
    · refine IsOpen.mem_nhds (isOpen_iInter_of_finite fun a => ?_) ?_
      · exact (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const)
      · exact Set.mem_iInter.mpr fun a => by simpa [dist_self] using hr_pos a
    · obtain ⟨_, ⟨y, hyU, rfl⟩, hqyU⟩ := hq
      obtain ⟨a, ha⟩ := mem_G_iff.mp q.2
      by_cases ha0 : a = 0
      · apply Subtype.ext; apply Subtype.ext
        change (q.1 : Quat) = 1
        rw [← ha, ha0, g_one]
      · exfalso
        have hya : dist y.1 e.1 < dist (quatToE4 (g a * e4ToQuat e.1)) e.1 / 3 := by
          have hmem : dist y.1 e.1 < r a := Set.mem_iInter.mp hyU a
          simpa only [r, ha0, ↓reduceIte] using hmem
        have hqya : dist (q • y).1 e.1 < dist (quatToE4 (g a * e4ToQuat e.1)) e.1 / 3 := by
          have hmem : dist (q • y).1 e.1 < r a := Set.mem_iInter.mp hqyU a
          simpa only [r, ha0, ↓reduceIte] using hmem
        have htri : dist (quatToE4 (g a * e4ToQuat e.1)) e.1 ≤
            dist (quatToE4 (g a * e4ToQuat e.1)) (q • y).1 + dist (q • y).1 e.1 := dist_triangle _ _ _
        have hqeq : (q • y).1 = quatToE4 (g a * e4ToQuat y.1) := by
          change quatToE4 ((q.1 : Quat) * e4ToQuat y.1) = _
          rw [ha]
        have hisom : dist (quatToE4 (g a * e4ToQuat e.1)) (q • y).1 = dist y.1 e.1 := by
          rw [hqeq, dist_comm, dist_quatToE4_mul_left (g_mem_G a)]
        have hpos : 0 < dist (quatToE4 (g a * e4ToQuat e.1)) e.1 := by
          have := hr_pos a; simp only [r, ha0, ↓reduceIte] at this; linarith
        linarith

theorem isCoveringMap_pA : IsCoveringMap pA :=
  isQuotientCoveringMap_pA.isCoveringMap

private lemma ATilde_im_pos (x : ATilde) :
    0 < (x.1 1) ^ 2 + (x.1 2) ^ 2 + (x.1 3) ^ 2 := by
  by_contra hle
  have hn : 0 ≤ (x.1 1) ^ 2 + (x.1 2) ^ 2 + (x.1 3) ^ 2 := by positivity
  have hz : (x.1 1) ^ 2 + (x.1 2) ^ 2 + (x.1 3) ^ 2 = 0 := by linarith
  have hx1 : x.1 1 = 0 := by nlinarith
  have hx2 : x.1 2 = 0 := by nlinarith
  have hx3 : x.1 3 = 0 := by nlinarith
  obtain ⟨hle120, a, b, hab, ha, hb⟩ := x.2
  have hre (c : Fin 120) : qInner (e4ToQuat x.1) (g c) = x.1 0 * (g c).re := by
    simp [qInner, e4ToQuat, hx1, hx2, hx3]
  rw [hre] at ha hb
  have hbd : |x.1 0| ≤ phiVal ^ 2 := ATilde_coord_bound hle120 0
  have hgc_bd (c : Fin 120) : |(g c).re| ≤ 1 := by
    have hns := g_normSq c
    rw [Quaternion.normSq_def'] at hns
    have : (g c).re ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (g c).imI, sq_nonneg (g c).imJ, sq_nonneg (g c).imK]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hx0_ne : x.1 0 ≠ 0 := fun h0 => by rw [h0, zero_mul] at ha; nlinarith [phiVal_pos]
  have hx0_pos : 0 < |x.1 0| := abs_pos.mpr hx0_ne
  have heq_abs : |x.1 0| * |(g a).re| = phiVal ^ 2 := by
    rw [← abs_mul, ha, abs_of_pos (sq_pos_of_pos phiVal_pos)]
  have hga_abs : |(g a).re| = 1 := by
    refine le_antisymm (hgc_bd a) ?_
    by_contra hlt
    push Not at hlt
    have h1 : |x.1 0| * |(g a).re| < |x.1 0| * 1 := mul_lt_mul_of_pos_left hlt hx0_pos
    linarith
  have hgb_abs : |(g b).re| = 1 := by
    have h2 : |x.1 0| * |(g b).re| = phiVal ^ 2 := by
      rw [← abs_mul, hb, abs_of_pos (sq_pos_of_pos phiVal_pos)]
    refine le_antisymm (hgc_bd b) ?_
    by_contra hlt
    push Not at hlt
    have h1 : |x.1 0| * |(g b).re| < |x.1 0| * 1 := mul_lt_mul_of_pos_left hlt hx0_pos
    linarith
  have hre_eq : (g a).re = (g b).re := mul_left_cancel₀ hx0_ne (ha.trans hb.symm)
  have him_zero (c : Fin 120) (hc : |(g c).re| = 1) :
      (g c).imI = 0 ∧ (g c).imJ = 0 ∧ (g c).imK = 0 := by
    have hns := g_normSq c
    rw [Quaternion.normSq_def'] at hns
    have hr2 : (g c).re ^ 2 = 1 := by rw [← sq_abs, hc, one_pow]
    have hsum0 : (g c).imI ^ 2 + (g c).imJ ^ 2 + (g c).imK ^ 2 = 0 := by linarith
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨ha1, ha2, ha3⟩ := him_zero a hga_abs
  obtain ⟨hb1, hb2, hb3⟩ := him_zero b hgb_abs
  apply hab
  apply g_injective
  apply Quaternion.ext
  · exact hre_eq
  · exact ha1.trans hb1.symm
  · exact ha2.trans hb2.symm
  · exact ha3.trans hb3.symm

noncomputable def psiATilde : C(ATilde, S2) :=
  ⟨fun x =>
    let r := Real.sqrt ((x.1 1) ^ 2 + (x.1 2) ^ 2 + (x.1 3) ^ 2)
    ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![x.1 1 / r, x.1 2 / r, x.1 3 / r], by
      have hr : 0 < r := Real.sqrt_pos.mpr (ATilde_im_pos x)
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have hid : ‖x.1 1 / r‖ ^ 2 + ‖x.1 2 / r‖ ^ 2 + ‖x.1 3 / r‖ ^ 2 = 1 := by
        simp only [Real.norm_eq_abs, sq_abs]
        have hr2 : r ^ 2 = (x.1 1) ^ 2 + (x.1 2) ^ 2 + (x.1 3) ^ 2 :=
          Real.sq_sqrt (ATilde_im_pos x).le
        field_simp [hr.ne']
        linarith [hr2]
      simpa using congrArg Real.sqrt hid⟩, by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have hc1 : Continuous (fun x : ATilde => x.1 1) := (continuous_e4_coord 1).comp continuous_subtype_val
    have hc2 : Continuous (fun x : ATilde => x.1 2) := (continuous_e4_coord 2).comp continuous_subtype_val
    have hc3 : Continuous (fun x : ATilde => x.1 3) := (continuous_e4_coord 3).comp continuous_subtype_val
    have hr : Continuous (fun x : ATilde => Real.sqrt ((x.1 1) ^ 2 + (x.1 2) ^ 2 + (x.1 3) ^ 2)) :=
      ((hc1.pow 2).add (hc2.pow 2) |>.add (hc3.pow 2)).sqrt
    have hnz (x : ATilde) : Real.sqrt ((x.1 1) ^ 2 + (x.1 2) ^ 2 + (x.1 3) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (ATilde_im_pos x)).ne'
    fin_cases i
    · exact hc1.div hr hnz
    · exact hc2.div hr hnz
    · exact hc3.div hr hnz⟩

private lemma N12_nonempty : N12.Nonempty := by
  refine ⟨g 75, Finset.mem_map.mpr ⟨75, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, rfl⟩⟩

private noncomputable def maxImDot (u : S2) : ℝ :=
  N12.sup' N12_nonempty (fun q => imDot (fun i => u.1 i) q)

private lemma continuous_maxImDot : Continuous maxImDot := by
  classical
  have hcomp (q : Quat) : Continuous (fun u : S2 => imDot (fun i => u.1 i) q) := by
    unfold imDot
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (((continuous_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp
      continuous_subtype_val).mul continuous_const
  suffices h : ∀ (S : Finset Quat) (hS : S.Nonempty),
      Continuous (fun u : S2 => S.sup' hS (fun q => imDot (fun i => u.1 i) q)) by
    exact h N12 N12_nonempty
  intro S hS
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a S ha ih =>
    by_cases hSne : S.Nonempty
    · have heq : (fun u : S2 => (insert a S).sup' hS (fun q => imDot (fun i => u.1 i) q)) =
          fun u => max (imDot (fun i => u.1 i) a) (S.sup' hSne (fun q => imDot (fun i => u.1 i) q)) := by
        ext u; exact Finset.sup'_insert hSne _
      rw [heq]
      exact (hcomp a).max (ih hSne)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      have heq : (fun u : S2 => (insert a (∅ : Finset Quat)).sup' hS (fun q => imDot (fun i => u.1 i) q)) =
          fun u => imDot (fun i => u.1 i) a := by
        ext u
        change ({a} : Finset Quat).sup' hS (fun q => imDot (fun i => u.1 i) q) = _
        simp
      rw [heq]
      exact hcomp a

private lemma maxImDot_pos (u : S2) : 0 < maxImDot u := by
  have hs : ∑ q ∈ N12, imDot (fun i => u.1 i) q ^ 2 = 3 - phiVal := by
    rw [sum_imDot_sq]
    have hnorm : ∑ i : Fin 3, (u.1 i) ^ 2 = 1 := by
      have hn : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have h2 := EuclideanSpace.norm_sq_eq u.1
      rw [hn, one_pow] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2.symm
    rw [hnorm, mul_one]
  have hp : 0 < 3 - phiVal := by linarith [phiVal_lt_two]
  have hpos : ∃ q ∈ N12, 0 < imDot (fun i => u.1 i) q := by
    by_contra hle
    push Not at hle
    have hall0 : ∀ q ∈ N12, imDot (fun i => u.1 i) q = 0 := by
      intro q hq
      have h1 : imDot (fun i => u.1 i) q ≤ 0 := hle q hq
      have h2 : imDot (fun i => u.1 i) (star q) ≤ 0 := hle (star q) (star_mem_N12 hq)
      rw [imDot_star] at h2
      linarith
    have hs0 : ∑ q ∈ N12, imDot (fun i => u.1 i) q ^ 2 = 0 :=
      Finset.sum_eq_zero fun q hq => by simp [hall0 q hq]
    linarith
  obtain ⟨q, hq, hqp⟩ := hpos
  exact lt_of_lt_of_le hqp (Finset.le_sup' (f := fun q => imDot (fun i => u.1 i) q) hq)

private lemma phiSq_half_eq : phiVal ^ 2 * (phiVal / 2) + 1 / 2 = phiVal ^ 2 := by
  have h2 := phiVal_sq
  have h3 : phiVal ^ 3 = 2 * phiVal + 1 := by
    calc phiVal ^ 3 = phiVal * phiVal ^ 2 := by ring
      _ = phiVal * (phiVal + 1) := by rw [h2]
      _ = phiVal ^ 2 + phiVal := by ring
      _ = 2 * phiVal + 1 := by rw [h2]; ring
  linarith

private lemma phiTilde_vec_mem (u : S2) :
    quatToE4 ⟨phiVal ^ 2,
      (1 / (2 * maxImDot u)) * u.1 0,
      (1 / (2 * maxImDot u)) * u.1 1,
      (1 / (2 * maxImDot u)) * u.1 2⟩ ∈ ATilde := by
  let s : ℝ := 1 / (2 * maxImDot u)
  let v : Fin 3 → ℝ := fun i => s * u.1 i
  let x : Quat := ⟨phiVal ^ 2, v 0, v 1, v 2⟩
  have hx_eq (q : Quat) : qInner x q = phiVal ^ 2 * q.re + imDot v q := by
    unfold qInner imDot imCoord
    rw [Fin.sum_univ_three]
    dsimp [x]
    ring
  have hv_le : ∀ q ∈ N12, imDot v q ≤ 1 / 2 := by
    intro q hq
    have hlin : imDot v q = s * imDot (fun i => u.1 i) q := by
      simp only [imDot, v, mul_assoc, ← Finset.mul_sum]
    rw [hlin]
    have hm : 0 < maxImDot u := maxImDot_pos u
    have hle : imDot (fun i => u.1 i) q ≤ maxImDot u :=
      Finset.le_sup' (f := fun q => imDot (fun i => u.1 i) q) hq
    have hs_pos : 0 ≤ s := by positivity
    calc s * imDot (fun i => u.1 i) q ≤ s * maxImDot u := mul_le_mul_of_nonneg_left hle hs_pos
      _ = 1 / 2 := by dsimp [s]; field_simp [hm.ne']
  have hle_all : ∀ a : Fin 120, qInner (e4ToQuat (quatToE4 x)) (g a) ≤ phiVal ^ 2 := by
    intro a
    rw [e4ToQuat_quatToE4, hx_eq]
    by_cases ha0 : g a = 1
    · rw [ha0]
      have h0im : imDot v (1 : Quat) = 0 := by
        unfold imDot imCoord
        rw [Fin.sum_univ_three]
        simp [Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
      rw [Quaternion.re_one, h0im]
      linarith
    · by_cases haN : g a ∈ N12
      · rw [(mem_N12_iff.mp haN).2]
        linarith [hv_le (g a) haN, phiSq_half_eq]
      · exact (nonneighbor_strict v hv_le (g_mem_G a) ha0 haN).le
  obtain ⟨qmax, hqmax, hqmax_eq⟩ := Finset.exists_mem_eq_sup' N12_nonempty (fun q => imDot (fun i => u.1 i) q)
  obtain ⟨amax, hamax⟩ := mem_G_iff.mp (mem_N12_iff.mp hqmax).1
  refine ⟨hle_all, 0, amax, ?_, ?_, ?_⟩
  · intro h0
    have hre1 : (g amax).re = phiVal / 2 := by rw [hamax]; exact (mem_N12_iff.mp hqmax).2
    rw [← h0, g_one, Quaternion.re_one] at hre1
    linarith [phiVal_lt_two]
  · change qInner (e4ToQuat (quatToE4 x)) (g 0) = phiVal ^ 2
    rw [e4ToQuat_quatToE4, g_one, qInner_one]
  · change qInner (e4ToQuat (quatToE4 x)) (g amax) = phiVal ^ 2
    rw [e4ToQuat_quatToE4, hx_eq, hamax, (mem_N12_iff.mp hqmax).2]
    have hlin : imDot v qmax = s * imDot (fun i => u.1 i) qmax := by
      simp only [imDot, v, mul_assoc, ← Finset.mul_sum]
    rw [hlin, ← hqmax_eq]
    change phiVal ^ 2 * (phiVal / 2) + s * maxImDot u = phiVal ^ 2
    have hm : 0 < maxImDot u := maxImDot_pos u
    have hmul : s * maxImDot u = 1 / 2 := by dsimp [s]; field_simp [hm.ne']
    rw [hmul, phiSq_half_eq]

noncomputable def phiTilde : C(S2, ATilde) :=
  ⟨fun u => ⟨quatToE4 ⟨phiVal ^ 2,
      (1 / (2 * maxImDot u)) * u.1 0,
      (1 / (2 * maxImDot u)) * u.1 1,
      (1 / (2 * maxImDot u)) * u.1 2⟩, phiTilde_vec_mem u⟩, by
    refine Continuous.subtype_mk ?_ _
    have hs : Continuous (fun u : S2 => 1 / (2 * maxImDot u)) :=
      continuous_const.div (continuous_const.mul continuous_maxImDot)
        fun u => by linarith [maxImDot_pos u]
    have hc0 : Continuous (fun u : S2 => u.1 0) :=
      ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp continuous_subtype_val
    have hc1 : Continuous (fun u : S2 => u.1 1) :=
      ((continuous_apply 1).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp continuous_subtype_val
    have hc2 : Continuous (fun u : S2 => u.1 2) :=
      ((continuous_apply 2).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp continuous_subtype_val
    exact continuous_quatToE4_mk _ _ _ _ continuous_const (hs.mul hc0) (hs.mul hc1) (hs.mul hc2)⟩

theorem psi_phiTilde (u : S2) : psiATilde (phiTilde u) = u := by
  apply Subtype.ext
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  ext i
  let s : ℝ := 1 / (2 * maxImDot u)
  have hs_pos : 0 < s := by dsimp [s]; positivity [maxImDot_pos u]
  have hn : (u.1 0) ^ 2 + (u.1 1) ^ 2 + (u.1 2) ^ 2 = 1 := by
    have hnorm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have h2 := EuclideanSpace.norm_sq_eq u.1
    rw [hnorm, one_pow, Fin.sum_univ_three] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2.symm
  have hr : Real.sqrt ((s * u.1 0) ^ 2 + (s * u.1 1) ^ 2 + (s * u.1 2) ^ 2) = s := by
    rw [show (s * u.1 0) ^ 2 + (s * u.1 1) ^ 2 + (s * u.1 2) ^ 2 =
        s ^ 2 * ((u.1 0) ^ 2 + (u.1 1) ^ 2 + (u.1 2) ^ 2) by ring,
      hn, mul_one, Real.sqrt_sq hs_pos.le]
  have h1 : (phiTilde u).1 1 = s * u.1 0 := rfl
  have h2 : (phiTilde u).1 2 = s * u.1 1 := rfl
  have h3 : (phiTilde u).1 3 = s * u.1 2 := rfl
  fin_cases i
  · change (phiTilde u).1 1 / Real.sqrt (((phiTilde u).1 1) ^ 2 + ((phiTilde u).1 2) ^ 2 + ((phiTilde u).1 3) ^ 2) = u.1 0
    rw [h1, h2, h3, hr]; field_simp [hs_pos.ne']
  · change (phiTilde u).1 2 / Real.sqrt (((phiTilde u).1 1) ^ 2 + ((phiTilde u).1 2) ^ 2 + ((phiTilde u).1 3) ^ 2) = u.1 1
    rw [h1, h2, h3, hr]; field_simp [hs_pos.ne']
  · change (phiTilde u).1 3 / Real.sqrt (((phiTilde u).1 1) ^ 2 + ((phiTilde u).1 2) ^ 2 + ((phiTilde u).1 3) ^ 2) = u.1 2
    rw [h1, h2, h3, hr]; field_simp [hs_pos.ne']

noncomputable def a0 : A := pA (phiTilde s0)

noncomputable def pACont : C(ATilde, A) := ⟨pA, continuous_quotient_mk'⟩

noncomputable def loopA : GenLoop (Fin 2) A a0 :=
  ⟨(pACont.comp phiTilde).comp q0.1, fun t ht => by
    change pA (phiTilde (q0.1 t)) = a0
    rw [q0.2 t ht]
    rfl⟩

private def Box3Set : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1

private lemma convex_Box3Set : Convex ℝ Box3Set :=
  convex_pi fun _ _ => convex_Icc 0 1

private instance : LocallyPathConnectedSpace Box3Set :=
  convex_Box3Set.locallyPathConnectedSpace

private def box3Zero : Box3Set := ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩

private instance : ContractibleSpace Box3Set := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨box3Zero, ⟨{
    toFun := fun p => ⟨(1 - p.1.1) • p.2.1, fun i _ => by
      have ht0 := unitInterval.nonneg p.1
      have ht1 := unitInterval.le_one p.1
      have h0 := (p.2.2 i (Set.mem_univ i)).1
      have h1 := (p.2.2 i (Set.mem_univ i)).2
      change (1 - p.1.1) * p.2.1 i ∈ Set.Icc (0 : ℝ) 1
      exact ⟨mul_nonneg (by linarith) h0, by nlinarith⟩⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)
    map_zero_left := fun x => Subtype.ext (by simp)
    map_one_left := fun x => Subtype.ext (by simp [box3Zero])
  }⟩⟩

private def box3Homeo : (I × (Fin 2 → I)) ≃ₜ Box3Set where
  toFun p := ⟨![p.1.1, (p.2 0).1, (p.2 1).1], fun i _ => by
    fin_cases i
    · exact p.1.2
    · exact (p.2 0).2
    · exact (p.2 1).2⟩
  invFun f := (⟨f.1 0, f.2 0 (Set.mem_univ _)⟩,
    fun i => if i = 0 then ⟨f.1 1, f.2 1 (Set.mem_univ _)⟩ else ⟨f.1 2, f.2 2 (Set.mem_univ _)⟩)
  left_inv p := by
    ext i
    · rfl
    · fin_cases i <;> rfl
  right_inv f := by
    apply Subtype.ext; ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)
    · exact continuous_subtype_val.comp ((continuous_apply 1).comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ (continuous_pi fun i => ?_)
    · exact ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
    · fin_cases i
      · exact ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _
      · exact ((continuous_apply 2).comp continuous_subtype_val).subtype_mk _

theorem loopA_ne_one :
    (Quotient.mk (GenLoop.Homotopic.setoid (Fin 2) a0) loopA : HomotopyGroup (Fin 2) A a0) ≠
      (1 : HomotopyGroup (Fin 2) A a0) := by
  intro h1
  rw [HomotopyGroup.one_def] at h1
  obtain ⟨H⟩ := Quotient.exact h1
  let b0 : Fin 2 → I := fun _ => 0
  have hb0 : b0 ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  let x0 : Box3Set := box3Homeo (0, b0)
  let box3SymmC : C(Box3Set, I × (Fin 2 → I)) := ⟨box3Homeo.symm, box3Homeo.symm.continuous⟩
  let box3C : C(I × (Fin 2 → I), Box3Set) := ⟨box3Homeo, box3Homeo.continuous⟩
  have hH0 : pA (phiTilde s0) = (H.toContinuousMap.comp box3SymmC) x0 := by
    change a0 = H (box3Homeo.symm (box3Homeo (0, b0)))
    rw [Homeomorph.symm_apply_apply, H.apply_zero, loopA]
    change a0 = pA (phiTilde (q0.1 b0))
    rw [q0.2 b0 hb0]
    rfl
  obtain ⟨F0, ⟨hF0_pt, hF0_comp⟩, _⟩ :=
    isCoveringMap_pA.existsUnique_continuousMap_lifts
      (H.toContinuousMap.comp box3SymmC) x0 (phiTilde s0) hH0
  let F : C(I × (Fin 2 → I), ATilde) := F0.comp box3C
  have hF_lifts (t : I) (u : Fin 2 → I) : pA (F (t, u)) = H (t, u) := by
    have hc := congrFun hF0_comp (box3Homeo (t, u))
    simpa [F, box3C, box3SymmC, box3Homeo.left_inv] using hc
  have hF_0b : F (0, b0) = phiTilde s0 := hF0_pt
  have hF_zero : ∀ u : Fin 2 → I, F (0, u) = phiTilde (q0 u) := by
    let g1 : C(Fin 2 → I, ATilde) := ⟨fun u => F (0, u), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let g2 : C(Fin 2 → I, ATilde) := phiTilde.comp q0.1
    have hcomp : pA ∘ (g1 : (Fin 2 → I) → ATilde) = pA ∘ (g2 : (Fin 2 → I) → ATilde) := by
      ext u
      change pA (F (0, u)) = pA (phiTilde (q0.1 u))
      rw [hF_lifts, H.apply_zero]
      rfl
    have heq_b0 : g1 b0 = g2 b0 := by
      change F (0, b0) = phiTilde (q0.1 b0)
      rw [hF_0b, q0.2 b0 hb0]
    exact congrFun (isCoveringMap_pA.eq_of_comp_eq g1.continuous g2.continuous hcomp b0 heq_b0)
  have hF_bd (t : I) (u : Fin 2 → I) (hu : u ∈ Cube.boundary (Fin 2)) : F (t, u) = phiTilde s0 := by
    let γ : C(I, ATilde) := ⟨fun s => F (s, u), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let c : C(I, ATilde) := ContinuousMap.const I (phiTilde s0)
    have hcomp : pA ∘ (γ : I → ATilde) = pA ∘ (c : I → ATilde) := by
      ext s
      change pA (F (s, u)) = a0
      rw [hF_lifts]
      exact (H.prop' s u hu).trans (loopA.2 u hu)
    have heq0 : γ 0 = c 0 := by
      change F (0, u) = phiTilde s0
      rw [hF_zero u]
      change phiTilde (q0.1 u) = phiTilde s0
      rw [q0.2 u hu]
    exact congrFun (isCoveringMap_pA.eq_of_comp_eq γ.continuous c.continuous hcomp 0 heq0) t
  have hF_one (u : Fin 2 → I) : F (1, u) = phiTilde s0 := by
    let g1 : C(Fin 2 → I, ATilde) := ⟨fun v => F (1, v), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let g2 : C(Fin 2 → I, ATilde) := ContinuousMap.const _ (phiTilde s0)
    have hcomp : pA ∘ (g1 : (Fin 2 → I) → ATilde) = pA ∘ (g2 : (Fin 2 → I) → ATilde) := by
      ext v
      change pA (F (1, v)) = a0
      rw [hF_lifts, H.apply_one]
      rfl
    have heq_b0 : g1 b0 = g2 b0 := hF_bd 1 b0 hb0
    exact congrFun (isCoveringMap_pA.eq_of_comp_eq g1.continuous g2.continuous hcomp b0 heq_b0) u
  have hq0_triv : GenLoop.Homotopic q0 GenLoop.const := by
    refine ⟨{
      toFun := fun p => psiATilde (F p)
      continuous_toFun := psiATilde.continuous.comp F.continuous
      map_zero_left := fun u => by dsimp; rw [hF_zero u, psi_phiTilde]
      map_one_left := fun u => by dsimp; rw [hF_one u, psi_phiTilde]
      prop' := fun t u hu => by dsimp; rw [hF_bd t u hu, psi_phiTilde]; exact (q0.2 u hu).symm
    }⟩
  exact q0_not_nullhomotopic (Quotient.sound hq0_triv)

theorem nontrivial_pi2_A : Nontrivial (HomotopyGroup (Fin 2) A a0) :=
  ⟨⟨Quotient.mk (GenLoop.Homotopic.setoid (Fin 2) a0) loopA, 1, loopA_ne_one⟩⟩

end MO355828Proof.PC
-- === CWStructure.lean ===
/-!
# Finite 2-dimensional CW complex structure on X = A U_{A^1} C(A^1)

We define the 5-triangle square parameterization `Phi f` of each pentagon `P_f`, the closed
1-skeleton `A1`, the quotient cone space `X` (and prove `T2Space X`), build the finite CW
structure (`6` 0-cells, `15` 1-cells, `16` 2-cells) via `CWComplex.mkFinite`, exhibit `A_sub`
as a `CWComplex.Subcomplex` homeomorphic to `A`, and transfer `loopA_ne_one`.
-/

namespace MO355828Proof.CW

open Topology
open scoped unitInterval BigOperators
open Metric
open MO355828Proof.Brouwer
open MO355828Proof.SphereLoop
open MO355828Proof.BI
open MO355828Proof.DD
open MO355828Proof.PC

/-- Continuity from a finite closed cover on which `f` agrees with continuous maps `g k`. -/
theorem continuous_of_closedCover {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {n : ℕ} (C : Fin n → Set α) (hC : ∀ k, IsClosed (C k)) (huniv : (⋃ k, C k) = Set.univ)
    (g : Fin n → α → β) (hg : ∀ k, Continuous (g k))
    (f : α → β) (hfg : ∀ k x, x ∈ C k → f x = g k x) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have heq : f ⁻¹' s = ⋃ k : Fin n, C k ∩ (g k ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hfx
      have hx : x ∈ ⋃ k : Fin n, C k := by rw [huniv]; trivial
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      refine ⟨k, hk, ?_⟩
      rwa [← hfg k x hk]
    · rintro ⟨k, hk, hgk⟩
      rwa [hfg k x hk]
  rw [heq]
  exact isClosed_iUnion_of_finite fun k => (hC k).inter (hs.preimage (hg k))

/-! ## Pentagon square maps `Phi f : (Fin 2 → ℝ) → Quat` -/

lemma fin5_cases (P : Fin 5 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (k : Fin 5) : P k := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

def triPick {α : Type*} (k : Fin 5) (a0 a1 a2 a3 a4 : α) : α :=
  match k with
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨_ + 4, _⟩ => a4

noncomputable def qVert (k : Fin 5) : Fin 2 → ℝ :=
  triPick k ![-1, -1] ![1, -1] ![1, 1] ![0, 1] ![-1, 1]

def triCone (k : Fin 5) : Set (Fin 2 → ℝ) :=
  triPick k
    {p | p 1 ≤ p 0 ∧ p 1 ≤ -p 0}
    {p | -p 0 ≤ p 1 ∧ p 1 ≤ p 0}
    {p | 0 ≤ p 0 ∧ p 0 ≤ p 1}
    {p | p 0 ≤ 0 ∧ -p 0 ≤ p 1}
    {p | p 0 ≤ p 1 ∧ p 1 ≤ -p 0}

noncomputable def triCoord1 (k : Fin 5) (p : Fin 2 → ℝ) : ℝ :=
  triPick k ((-p 1 - p 0) / 2) ((p 0 - p 1) / 2) (p 0) (p 0 + p 1) ((-p 0 + p 1) / 2)

noncomputable def triCoord2 (k : Fin 5) (p : Fin 2 → ℝ) : ℝ :=
  triPick k ((p 0 - p 1) / 2) ((p 0 + p 1) / 2) (p 1 - p 0) (-p 0) ((-p 0 - p 1) / 2)

noncomputable def triLin (f : Fin 6) (k : Fin 5) (p : Fin 2 → ℝ) : Quat :=
  let b1 := triCoord1 k p
  let b2 := triCoord2 k p
  (1 - b1 - b2) • centerQ f + b1 • vQ (pentV f k) + b2 • vQ (pentV f (k + 1))

noncomputable def triLinE4 (f : Fin 6) (k : Fin 5) (p : Fin 2 → ℝ) : E4 :=
  let b1 := triCoord1 k p
  let b2 := triCoord2 k p
  (1 - b1 - b2) • quatToE4 (centerQ f) + b1 • quatToE4 (vQ (pentV f k)) + b2 • quatToE4 (vQ (pentV f (k + 1)))

lemma quatToE4_add (p q : Quat) : quatToE4 (p + q) = quatToE4 p + quatToE4 q := by
  apply (EuclideanSpace.equiv (Fin 4) ℝ).injective
  ext i
  fin_cases i
  · exact Quaternion.re_add p q
  · exact Quaternion.imI_add p q
  · exact Quaternion.imJ_add p q
  · exact Quaternion.imK_add p q

lemma quatToE4_smul (c : ℝ) (p : Quat) : quatToE4 (c • p) = c • quatToE4 p := by
  apply (EuclideanSpace.equiv (Fin 4) ℝ).injective
  ext i
  fin_cases i <;> rfl

lemma quatToE4_triLin (f : Fin 6) (k : Fin 5) (p : Fin 2 → ℝ) :
    quatToE4 (triLin f k p) = triLinE4 f k p := by
  simp only [triLin, triLinE4, quatToE4_add, quatToE4_smul]

noncomputable def Phi (f : Fin 6) (p : Fin 2 → ℝ) : Quat :=
  if p 1 ≤ -|p 0| then triLin f 0 p
  else if |p 1| ≤ p 0 then triLin f 1 p
  else if 0 ≤ p 0 then triLin f 2 p
  else if -p 0 ≤ p 1 then triLin f 3 p
  else triLin f 4 p

noncomputable def PhiE4 (f : Fin 6) (p : Fin 2 → ℝ) : E4 :=
  quatToE4 (Phi f p)

lemma triCone_isClosed (k : Fin 5) : IsClosed (triCone k) := by
  have c0 : Continuous (fun p : Fin 2 → ℝ => p 0) := continuous_apply 0
  have c1 : Continuous (fun p : Fin 2 → ℝ => p 1) := continuous_apply 1
  induction k using fin5_cases <;> dsimp only [triCone, triPick]
  · exact (isClosed_le c1 c0).inter (isClosed_le c1 c0.neg)
  · exact (isClosed_le c0.neg c1).inter (isClosed_le c1 c0)
  · exact (isClosed_le continuous_const c0).inter (isClosed_le c0 c1)
  · exact (isClosed_le c0 continuous_const).inter (isClosed_le c0.neg c1)
  · exact (isClosed_le c0 c1).inter (isClosed_le c1 c0.neg)

lemma triCone_univ : (⋃ k : Fin 5, triCone k) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases le_total (p 0) 0 with hx | hx
  · rcases le_total (p 1) (p 0) with hy | hy
    · exact ⟨0, hy, by linarith⟩
    · rcases le_total (p 1) (-p 0) with hny | hny
      · exact ⟨4, hy, hny⟩
      · exact ⟨3, hx, hny⟩
  · rcases le_total (p 1) (-p 0) with hny | hny
    · exact ⟨0, by linarith, hny⟩
    · rcases le_total (p 1) (p 0) with hy | hy
      · exact ⟨1, hny, hy⟩
      · exact ⟨2, hx, hy⟩

lemma continuous_triCoord1 (k : Fin 5) : Continuous (triCoord1 k) := by
  induction k using fin5_cases
  · exact ((continuous_apply 1).neg.sub (continuous_apply 0)).div_const 2
  · exact ((continuous_apply 0).sub (continuous_apply 1)).div_const 2
  · exact continuous_apply 0
  · exact (continuous_apply 0).add (continuous_apply 1)
  · exact ((continuous_apply 0).neg.add (continuous_apply 1)).div_const 2

lemma continuous_triCoord2 (k : Fin 5) : Continuous (triCoord2 k) := by
  induction k using fin5_cases
  · exact ((continuous_apply 0).sub (continuous_apply 1)).div_const 2
  · exact ((continuous_apply 0).add (continuous_apply 1)).div_const 2
  · exact (continuous_apply 1).sub (continuous_apply 0)
  · exact (continuous_apply 0).neg
  · exact ((continuous_apply 0).neg.sub (continuous_apply 1)).div_const 2

lemma continuous_triLinE4 (f : Fin 6) (k : Fin 5) : Continuous (triLinE4 f k) := by
  unfold triLinE4
  have hc1 := continuous_triCoord1 k
  have hc2 := continuous_triCoord2 k
  exact (((continuous_const.sub hc1).sub hc2).smul continuous_const).add
    (hc1.smul continuous_const) |>.add (hc2.smul continuous_const)

lemma Phi_eq_triLin_of_mem {f : Fin 6} {k : Fin 5} {p : Fin 2 → ℝ} (hp : p ∈ triCone k) :
    Phi f p = triLin f k p := by
  have hzero (k1 k2 : Fin 5) (h0 : p 0 = 0) (h1 : p 1 = 0) :
      triLin f k1 p = triLin f k2 p := by
    have z1 (m : Fin 5) : triCoord1 m p = 0 := by
      induction m using fin5_cases <;> simp [triCoord1, triPick, h0, h1]
    have z2 (m : Fin 5) : triCoord2 m p = 0 := by
      induction m using fin5_cases <;> simp [triCoord2, triPick, h0, h1]
    simp only [triLin, z1, z2]; module
  unfold Phi
  induction k using fin5_cases <;> dsimp only [triCone, triPick] at hp
  · have hle : p 1 ≤ -|p 0| := by
      rcases abs_cases (p 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [hp.1, hp.2]
    rw [if_pos hle]
  · have hle : |p 1| ≤ p 0 := abs_le.mpr ⟨hp.1, hp.2⟩
    split_ifs with h0
    · have hy0 : p 1 = -p 0 := by
        rcases abs_cases (p 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h0 <;> linarith [hp.1, hp.2, h0]
      simp only [triLin, triCoord1, triCoord2, triPick, hy0, show (0 : Fin 5) + 1 = 1 from rfl]; module
    · rfl
  · have h0_le : 0 ≤ p 0 := hp.1
    split_ifs with h0 h1
    · have hp0 : p 0 = 0 ∧ p 1 = 0 := by
        rcases abs_cases (p 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h0 <;>
          constructor <;> linarith [hp.1, hp.2, h0]
      exact hzero 0 2 hp0.1 hp0.2
    · have hxy : p 0 = p 1 := by
        rcases abs_cases (p 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h1 <;> linarith [hp.1, hp.2, h1]
      simp only [triLin, triCoord1, triCoord2, triPick, hxy, show (1 : Fin 5) + 1 = 2 from rfl]; module
    · rfl
  · have hxle : p 0 ≤ 0 := hp.1
    have hnle : -p 0 ≤ p 1 := hp.2
    split_ifs with h0 h1 h2
    · have hp0 : p 0 = 0 ∧ p 1 = 0 := by
        rcases abs_cases (p 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h0 <;>
          constructor <;> linarith [hxle, hnle, h0]
      exact hzero 0 3 hp0.1 hp0.2
    · have hp0 : p 0 = 0 ∧ p 1 = 0 := by
        rcases abs_cases (p 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h1 <;>
          constructor <;> linarith [hxle, hnle, h1]
      exact hzero 1 3 hp0.1 hp0.2
    · have hx0 : p 0 = 0 := le_antisymm hxle h2
      simp only [triLin, triCoord1, triCoord2, triPick, hx0, show (2 : Fin 5) + 1 = 3 from rfl]; module
    · rfl
  · split_ifs with h0 h1 h2 h3
    · have hy : p 1 = p 0 := by
        rcases abs_cases (p 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h0 <;> linarith [hp.1, hp.2, h0]
      simp only [triLin, triCoord1, triCoord2, triPick, hy, show (4 : Fin 5) + 1 = 0 from rfl]; module
    · have hp0 : p 0 = 0 ∧ p 1 = 0 := by
        rcases abs_cases (p 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h1 <;>
          constructor <;> linarith [hp.1, hp.2, h1]
      exact hzero 1 4 hp0.1 hp0.2
    · have hp0 : p 0 = 0 ∧ p 1 = 0 := by
        constructor <;> linarith [hp.1, hp.2, h2]
      exact hzero 2 4 hp0.1 hp0.2
    · have hy : p 1 = -p 0 := by linarith [hp.1, hp.2, h3]
      simp only [triLin, triCoord1, triCoord2, triPick, hy, show (3 : Fin 5) + 1 = 4 from rfl]; module
    · rfl

lemma continuous_PhiE4 (f : Fin 6) : Continuous (PhiE4 f) := by
  refine continuous_of_closedCover triCone triCone_isClosed triCone_univ (triLinE4 f)
    (continuous_triLinE4 f) (PhiE4 f) fun k p hp => ?_
  rw [PhiE4, Phi_eq_triLin_of_mem hp, quatToE4_triLin]

lemma triCone_bary_props {k : Fin 5} {p : Fin 2 → ℝ} (hp : p ∈ triCone k) :
    0 ≤ triCoord1 k p ∧ 0 ≤ triCoord2 k p ∧
    triCoord1 k p + triCoord2 k p = max |p 0| |p 1| ∧
    p = triCoord1 k p • qVert k + triCoord2 k p • qVert (k + 1) := by
  induction k using fin5_cases <;> dsimp only [triCone, triPick] at hp
  · refine ⟨by dsimp [triCoord1, triPick]; linarith [hp.1, hp.2], by dsimp [triCoord2, triPick]; linarith [hp.1, hp.2], ?_, ?_⟩
    · have hyneg : p 1 ≤ 0 := by linarith [hp.1, hp.2]
      have hmax : max |p 0| |p 1| = -p 1 := by
        rw [abs_of_nonpos hyneg]
        exact max_eq_right (abs_le.mpr ⟨by linarith [hp.1, hp.2], by linarith [hp.1, hp.2]⟩)
      rw [hmax]; simp [triCoord1, triCoord2, triPick]; ring
    · ext i; fin_cases i <;> simp [triCoord1, triCoord2, qVert, triPick] <;> ring
  · refine ⟨by dsimp [triCoord1, triPick]; linarith [hp.1, hp.2], by dsimp [triCoord2, triPick]; linarith [hp.1, hp.2], ?_, ?_⟩
    · have hxpos : 0 ≤ p 0 := by linarith [hp.1, hp.2]
      have hmax : max |p 0| |p 1| = p 0 := by
        rw [abs_of_nonneg hxpos]
        exact max_eq_left (abs_le.mpr ⟨hp.1, hp.2⟩)
      rw [hmax]; simp [triCoord1, triCoord2, triPick]; ring
    · ext i; fin_cases i <;> simp [triCoord1, triCoord2, qVert, triPick] <;> ring
  · refine ⟨by dsimp [triCoord1, triPick]; exact hp.1, by dsimp [triCoord2, triPick]; linarith [hp.2], ?_, ?_⟩
    · have hypos : 0 ≤ p 1 := by linarith [hp.1, hp.2]
      have hmax : max |p 0| |p 1| = p 1 := by
        rw [abs_of_nonneg hypos]
        exact max_eq_right (abs_le.mpr ⟨by linarith [hp.1, hp.2], hp.2⟩)
      rw [hmax]; simp [triCoord1, triCoord2, triPick]
    · ext i; fin_cases i <;> simp [triCoord1, triCoord2, qVert, triPick]
  · refine ⟨by dsimp [triCoord1, triPick]; linarith [hp.1, hp.2], by dsimp [triCoord2, triPick]; linarith [hp.1], ?_, ?_⟩
    · have hypos : 0 ≤ p 1 := by linarith [hp.1, hp.2]
      have hmax : max |p 0| |p 1| = p 1 := by
        rw [abs_of_nonneg hypos]
        exact max_eq_right (abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩)
      rw [hmax]; simp [triCoord1, triCoord2, triPick]
    · ext i; fin_cases i <;> simp [triCoord1, triCoord2, qVert, triPick]
  · refine ⟨by dsimp [triCoord1, triPick]; linarith [hp.1, hp.2], by dsimp [triCoord2, triPick]; linarith [hp.1, hp.2], ?_, ?_⟩
    · have hxneg : p 0 ≤ 0 := by linarith [hp.1, hp.2]
      have hmax : max |p 0| |p 1| = -p 0 := by
        rw [abs_of_nonpos hxneg]
        exact max_eq_left (abs_le.mpr ⟨by linarith [hp.1, hp.2], hp.2⟩)
      rw [hmax]; simp [triCoord1, triCoord2, triPick]; ring
    · ext i; fin_cases i <;> simp [triCoord1, triCoord2, qVert, triPick] <;> ring

lemma dist_zero_fin2_eq (p : Fin 2 → ℝ) : dist p 0 = max |p 0| |p 1| := by
  refine le_antisymm ?_ ?_
  · refine (dist_pi_le_iff (le_max_of_le_left (abs_nonneg _))).mpr fun i => ?_
    fin_cases i <;> simp
  · refine max_le ?_ ?_
    · simpa [Real.dist_eq] using dist_le_pi_dist p 0 0
    · simpa [Real.dist_eq] using dist_le_pi_dist p 0 1

lemma dist_zero_fin1_eq (t : Fin 1 → ℝ) : dist t 0 = |t 0| := by
  refine le_antisymm ?_ ?_
  · refine (dist_pi_le_iff (abs_nonneg _)).mpr fun i => ?_
    fin_cases i; simp
  · simpa [Real.dist_eq] using dist_le_pi_dist t 0 0

lemma qVert_mem_triCone (k : Fin 5) :
    qVert k ∈ triCone k ∧ qVert (k + 1) ∈ triCone k := by
  induction k using fin5_cases <;> simp [qVert, triCone, triPick]

lemma Phi_on_closedBall_props (f : Fin 6) {p : Fin 2 → ℝ} (hp : p ∈ closedBall (0 : Fin 2 → ℝ) 1) :
    (∀ a : Fin 120, qInner (Phi f p) (g a) ≤ phiVal ^ 2) ∧
    qInner (Phi f p) 1 = phiVal ^ 2 ∧
    qInner (Phi f p) (g (repF f)) = phiVal ^ 2 := by
  have hx : p ∈ ⋃ k : Fin 5, triCone k := by rw [triCone_univ]; trivial
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hb1, hb2, hsum, _⟩ := triCone_bary_props hk
  have hmax : max |p 0| |p 1| ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_fin2_eq] at hp
    exact hp
  have hb0 : 0 ≤ 1 - triCoord1 k p - triCoord2 k p := by linarith
  rw [Phi_eq_triLin_of_mem hk]
  dsimp only [triLin]
  have hc_le (a : Fin 120) := centerQ_le_phiSq f a
  have hv1_le (a : Fin 120) := vQ_le_phiSq (pentV f k) a
  have hv2_le (a : Fin 120) := vQ_le_phiSq (pentV f (k + 1)) a
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [qInner_add_left, qInner_smul_left]
    nlinarith [hc_le a, hv1_le a, hv2_le a]
  · rw [← g_one]
    simp only [qInner_add_left, qInner_smul_left,
      centerQ_tight_mem (Or.inl rfl), vQ_tight_mem (pentV_tight_base f k).1,
      vQ_tight_mem (pentV_tight_base f (k + 1)).1]
    ring
  · simp only [qInner_add_left, qInner_smul_left,
      centerQ_tight_mem (Or.inr rfl), vQ_tight_mem (pentV_tight_base f k).2,
      vQ_tight_mem (pentV_tight_base f (k + 1)).2]
    ring

theorem PhiE4_mem_ATilde (f : Fin 6) {p : Fin 2 → ℝ} (hp : p ∈ closedBall (0 : Fin 2 → ℝ) 1) :
    PhiE4 f p ∈ ATilde := by
  obtain ⟨hle, h1, hF⟩ := Phi_on_closedBall_props f hp
  refine ⟨fun a => by simpa [PhiE4] using hle a, 0, repF f, (repF_ne_zero f).symm, ?_, ?_⟩
  · simpa [PhiE4, g_one] using h1
  · simpa [PhiE4] using hF

theorem Phi_ball_tight_iff (f : Fin 6) {p : Fin 2 → ℝ} (hp : p ∈ ball (0 : Fin 2 → ℝ) 1) (a : Fin 120) :
    qInner (Phi f p) (g a) = phiVal ^ 2 ↔ a = 0 ∨ a = repF f := by
  have hx : p ∈ ⋃ k : Fin 5, triCone k := by rw [triCone_univ]; trivial
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hb1, hb2, hsum, _⟩ := triCone_bary_props hk
  have hmax : max |p 0| |p 1| < 1 := by
    rw [Metric.mem_ball, dist_zero_fin2_eq] at hp
    exact hp
  have hb0 : 0 < 1 - triCoord1 k p - triCoord2 k p := by linarith
  rw [Phi_eq_triLin_of_mem hk]
  dsimp only [triLin]
  constructor
  · intro heq
    rw [qInner_add_left, qInner_add_left, qInner_smul_left, qInner_smul_left, qInner_smul_left] at heq
    have hc_eq : qInner (centerQ f) (g a) = phiVal ^ 2 := by
      have h1 := centerQ_le_phiSq f a
      have h2 := vQ_le_phiSq (pentV f k) a
      have h3 := vQ_le_phiSq (pentV f (k + 1)) a
      nlinarith
    exact (centerQ_tight_iff f a).mp hc_eq
  · intro ha
    rw [qInner_add_left, qInner_add_left, qInner_smul_left, qInner_smul_left, qInner_smul_left,
        centerQ_tight_mem ha]
    rcases ha with rfl | rfl
    · rw [vQ_tight_mem (pentV_tight_base f k).1, vQ_tight_mem (pentV_tight_base f (k + 1)).1]; ring
    · rw [vQ_tight_mem (pentV_tight_base f k).2, vQ_tight_mem (pentV_tight_base f (k + 1)).2]; ring

/-! ### 5x5 ray dot signs and injectivity of `Phi f` -/

private def rayDot5 (f : Fin 6) (m j : Fin 5) : ZPhi :=
  qdot4Z (qsubZ (qsmulZ 5 (vZ (pentV f m))) (center5Z f)) (dualVecZ f j)

private def raySignOk (f : Fin 6) (k : Fin 5) : Bool :=
  (rayDot5 f k k == (0, 0)) &&
  (rayDot5 f (k + 1) k == (50, 0)) &&
  (rayDot5 f k (k + 1) == (-50, 0)) &&
  (rayDot5 f (k + 1) (k + 1) == (0, 0)) &&
  (zpos (zneg (rayDot5 f k (k + 2)))) &&
  (zpos (zneg (rayDot5 f (k + 1) (k + 2)))) &&
  (zpos (rayDot5 f k (k + 4))) &&
  (zpos (rayDot5 f (k + 1) (k + 4)))

private lemma raySignOk_all : ∀ f : Fin 6, ∀ k : Fin 5, raySignOk f k = true := by
  decide +kernel

private lemma qInner_qRaw_qRaw' (p q : QZPhi) :
    qInner (qRaw p) (qRaw q) = ztoReal (qdot4Z p q) := by
  simp only [qInner, qRaw, qdot4Z, ztoReal_add, ztoReal_mul]
  ring

private lemma qInner_rayDot (f : Fin 6) (m j : Fin 5) :
    5 * qInner (vQ (pentV f m) - centerQ f) (dualVec f j) = ztoReal (rayDot5 f m j) := by
  have h5 : (5 : ℝ) • (vQ (pentV f m) - centerQ f) =
      qRaw (qsubZ (qsmulZ 5 (vZ (pentV f m))) (center5Z f)) := by
    rw [qRaw_sub, qRaw_smul, ← centerQ_eq_qRaw]
    simp only [vQ, Int.cast_ofNat, smul_sub]
  rw [← qInner_smul_left, h5]
  dsimp only [dualVec]
  rw [qInner_qRaw_qRaw']
  rfl

private lemma rayDot_eq_zero {f : Fin 6} {m j : Fin 5} (h : rayDot5 f m j = (0, 0)) :
    qInner (vQ (pentV f m) - centerQ f) (dualVec f j) = 0 := by
  have h5 := qInner_rayDot f m j
  rw [h] at h5
  have hz : ztoReal (0, 0) = 0 := by simp [ztoReal]
  linarith

private lemma rayDot_eq_50 {f : Fin 6} {m j : Fin 5} (h : rayDot5 f m j = (50, 0)) :
    qInner (vQ (pentV f m) - centerQ f) (dualVec f j) = 10 := by
  have h5 := qInner_rayDot f m j
  rw [h] at h5
  have hz : ztoReal (50, 0) = 50 := by simp [ztoReal]
  linarith

private lemma rayDot_eq_neg50 {f : Fin 6} {m j : Fin 5} (h : rayDot5 f m j = (-50, 0)) :
    qInner (vQ (pentV f m) - centerQ f) (dualVec f j) = -10 := by
  have h5 := qInner_rayDot f m j
  rw [h] at h5
  have hz : ztoReal (-50, 0) = -50 := by simp [ztoReal]
  linarith

private lemma rayDot_pos {f : Fin 6} {m j : Fin 5} (h : zpos (rayDot5 f m j) = true) :
    0 < qInner (vQ (pentV f m) - centerQ f) (dualVec f j) := by
  have h5 := qInner_rayDot f m j
  have hp := ztoReal_pos_of_zpos _ h
  linarith

private lemma rayDot_neg {f : Fin 6} {m j : Fin 5} (h : zpos (zneg (rayDot5 f m j)) = true) :
    qInner (vQ (pentV f m) - centerQ f) (dualVec f j) < 0 := by
  have h5 := qInner_rayDot f m j
  have hp := ztoReal_pos_of_zpos _ h
  rw [ztoReal_neg] at hp
  linarith

private lemma triLin_sub_center (f : Fin 6) (k : Fin 5) (p : Fin 2 → ℝ) :
    triLin f k p - centerQ f =
      triCoord1 k p • (vQ (pentV f k) - centerQ f) +
      triCoord2 k p • (vQ (pentV f (k + 1)) - centerQ f) := by
  dsimp only [triLin]
  module

private lemma triLin_dual_vals (f : Fin 6) (k : Fin 5) (p : Fin 2 → ℝ) :
    qInner (triLin f k p - centerQ f) (dualVec f k) = 10 * triCoord2 k p ∧
    qInner (triLin f k p - centerQ f) (dualVec f (k + 1)) = -10 * triCoord1 k p := by
  have hc := raySignOk_all f k
  simp only [raySignOk, Bool.and_eq_true, beq_iff_eq] at hc
  have ekk := rayDot_eq_zero hc.1.1.1.1.1.1.1
  have ek1k := rayDot_eq_50 hc.1.1.1.1.1.1.2
  have ekk1 := rayDot_eq_neg50 hc.1.1.1.1.1.2
  have ek1k1 := rayDot_eq_zero hc.1.1.1.1.2
  rw [triLin_sub_center]
  constructor
  · rw [qInner_add_left, qInner_smul_left, qInner_smul_left, ekk, ek1k]; ring
  · rw [qInner_add_left, qInner_smul_left, qInner_smul_left, ekk1, ek1k1]; ring

private lemma triLin_sector_signs {f : Fin 6} {k : Fin 5} {p : Fin 2 → ℝ}
    (hk : p ∈ triCone k) :
    0 ≤ qInner (triLin f k p - centerQ f) (dualVec f k) ∧
    qInner (triLin f k p - centerQ f) (dualVec f (k + 1)) ≤ 0 ∧
    (0 < triCoord1 k p + triCoord2 k p →
      qInner (triLin f k p - centerQ f) (dualVec f (k + 2)) < 0 ∧
      0 < qInner (triLin f k p - centerQ f) (dualVec f (k + 4))) := by
  obtain ⟨hb1, hb2, _, _⟩ := triCone_bary_props hk
  obtain ⟨hv1, hv2⟩ := triLin_dual_vals f k p
  have hc := raySignOk_all f k
  simp only [raySignOk, Bool.and_eq_true, beq_iff_eq] at hc
  have hk2 := rayDot_neg hc.1.1.1.2
  have hk12 := rayDot_neg hc.1.1.2
  have hk4 := rayDot_pos hc.1.2
  have hk14 := rayDot_pos hc.2
  refine ⟨by rw [hv1]; linarith, by rw [hv2]; linarith, fun hpos => ⟨?_, ?_⟩⟩
  · rw [triLin_sub_center, qInner_add_left, qInner_smul_left, qInner_smul_left]
    rcases eq_or_lt_of_le hb1 with h1 | h1
    · rw [← h1, zero_mul, zero_add]
      exact mul_neg_of_pos_of_neg (by linarith) hk12
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h1 hk2)
        (mul_nonpos_of_nonneg_of_nonpos hb2 hk12.le)
  · rw [triLin_sub_center, qInner_add_left, qInner_smul_left, qInner_smul_left]
    rcases eq_or_lt_of_le hb1 with h1 | h1
    · rw [← h1, zero_mul, zero_add]
      exact mul_pos (by linarith) hk14
    · exact add_pos_of_pos_of_nonneg (mul_pos h1 hk4) (mul_nonneg hb2 hk14.le)

theorem Phi_injective (f : Fin 6) : Function.Injective (Phi f) := by
  intro p1 p2 heq
  have hx1 : p1 ∈ ⋃ k : Fin 5, triCone k := by rw [triCone_univ]; trivial
  have hx2 : p2 ∈ ⋃ k : Fin 5, triCone k := by rw [triCone_univ]; trivial
  obtain ⟨k1, hk1⟩ := Set.mem_iUnion.mp hx1
  obtain ⟨k2, hk2⟩ := Set.mem_iUnion.mp hx2
  rw [Phi_eq_triLin_of_mem hk1, Phi_eq_triLin_of_mem hk2] at heq
  have hdv : triLin f k1 p1 - centerQ f = triLin f k2 p2 - centerQ f := by rw [heq]
  obtain ⟨b1_nn, b2_nn, _, hp1_eq⟩ := triCone_bary_props hk1
  obtain ⟨c1_nn, c2_nn, _, hp2_eq⟩ := triCone_bary_props hk2
  obtain ⟨hv1, hv2⟩ := triLin_dual_vals f k1 p1
  obtain ⟨hw1, hw2⟩ := triLin_dual_vals f k2 p2
  by_cases hp1z : triCoord1 k1 p1 + triCoord2 k1 p1 = 0
  · have hb10 : triCoord1 k1 p1 = 0 := by linarith
    have hb20 : triCoord2 k1 p1 = 0 := by linarith
    have htri0 : triLin f k1 p1 = centerQ f := by simp only [triLin, hb10, hb20]; module
    have hc_z : triLin f k2 p2 - centerQ f = 0 := by rw [← hdv, htri0, sub_self]
    have hc10 : triCoord1 k2 p2 = 0 := by
      have h := hw2; rw [hc_z, qInner_zero_left] at h; linarith
    have hc20 : triCoord2 k2 p2 = 0 := by
      have h := hw1; rw [hc_z, qInner_zero_left] at h; linarith
    rw [hp1_eq, hp2_eq, hb10, hb20, hc10, hc20]; module
  · have hp1_pos : 0 < triCoord1 k1 p1 + triCoord2 k1 p1 := lt_of_le_of_ne (by linarith) (Ne.symm hp1z)
    obtain ⟨hs1_ge, hs1_le, hstrict1⟩ := triLin_sector_signs (f := f) hk1
    obtain ⟨h1_k2, h1_k4⟩ := hstrict1 hp1_pos
    obtain ⟨hs2_ge, hs2_le, _⟩ := triLin_sector_signs (f := f) hk2
    rw [← hdv] at hs2_ge hs2_le
    have hdiff : ∃ d : Fin 5, k2 = k1 + d := ⟨k2 - k1, by abel⟩
    obtain ⟨d, rfl⟩ := hdiff
    induction d using fin5_cases
    · simp only [add_zero] at *
      rw [hdv] at hv1 hv2
      have hb1c : triCoord1 k1 p1 = triCoord1 k1 p2 := by linarith
      have hb2c : triCoord2 k1 p1 = triCoord2 k1 p2 := by linarith
      rw [hp1_eq, hp2_eq, hb1c, hb2c]
    · have hk_eq0 : qInner (triLin f k1 p1 - centerQ f) (dualVec f (k1 + 1)) = 0 := by linarith
      have hb10 : triCoord1 k1 p1 = 0 := by linarith [hv2]
      have hc20 : triCoord2 (k1 + 1) p2 = 0 := by
        have h := hw1; rw [← hdv] at h; linarith
      have heq_dots : qInner (triLin f k1 p1 - centerQ f) (dualVec f (k1 + 1 + 1)) =
          -10 * triCoord1 (k1 + 1) p2 := by
        rw [hdv]; exact hw2
      have hk12_eq : k1 + 1 + 1 = k1 + 2 := by fin_cases k1 <;> decide
      have hc_eq : rayDot5 f (k1 + 1) (k1 + 2) = (-50, 0) := by
        have hc' := raySignOk_all f (k1 + 1)
        simp only [raySignOk, Bool.and_eq_true, beq_iff_eq] at hc'
        rw [hk12_eq] at hc'
        exact hc'.1.1.1.1.1.2
      have h_b2_neg10 := rayDot_eq_neg50 hc_eq
      have hlhs : qInner (triLin f k1 p1 - centerQ f) (dualVec f (k1 + 2)) = -10 * triCoord2 k1 p1 := by
        rw [triLin_sub_center, hb10, qInner_add_left, qInner_smul_left, qInner_smul_left,
          zero_mul, zero_add, h_b2_neg10]
        ring
      rw [hk12_eq] at heq_dots
      have hbc : triCoord2 k1 p1 = triCoord1 (k1 + 1) p2 := by linarith
      rw [hp1_eq, hp2_eq, hb10, hc20, hbc]
      simp [zero_smul, add_zero, zero_add]
    · exfalso; linarith
    · exfalso
      have hk34 : k1 + 3 + 1 = k1 + 4 := by fin_cases k1 <;> decide
      rw [hk34] at hs2_le; linarith
    · have hk41 : k1 + 4 + 1 = k1 := by fin_cases k1 <;> decide
      have hk_eq0 : qInner (triLin f k1 p1 - centerQ f) (dualVec f k1) = 0 := by
        rw [hk41] at hs2_le; linarith
      have hb20 : triCoord2 k1 p1 = 0 := by linarith [hv1]
      have hc10 : triCoord1 (k1 + 4) p2 = 0 := by
        have h := hw2; rw [hk41] at h; rw [← hdv] at h; linarith
      have hc' := raySignOk_all f (k1 + 4)
      simp only [raySignOk, Bool.and_eq_true, beq_iff_eq] at hc'
      have h_50 := rayDot_eq_50 (by simpa [hk41] using hc'.1.1.1.1.1.1.2)
      have hlhs : qInner (triLin f k1 p1 - centerQ f) (dualVec f (k1 + 4)) = 10 * triCoord1 k1 p1 := by
        rw [triLin_sub_center, hb20, qInner_add_left, qInner_smul_left, qInner_smul_left,
          zero_mul, add_zero, h_50]
        ring
      have heq_dots : qInner (triLin f k1 p1 - centerQ f) (dualVec f (k1 + 4)) = 10 * triCoord2 (k1 + 4) p2 := by
        rw [hdv]; exact hw1
      have hbc : triCoord1 k1 p1 = triCoord2 (k1 + 4) p2 := by linarith
      rw [hp1_eq, hp2_eq, hb20, hc10, hbc, hk41]
      simp [zero_smul, add_zero, zero_add]

private lemma triCoord_recover (k : Fin 5) (b1 b2 : ℝ) :
    triCoord1 k (b1 • qVert k + b2 • qVert (k + 1)) = b1 ∧
    triCoord2 k (b1 • qVert k + b2 • qVert (k + 1)) = b2 := by
  induction k using fin5_cases <;> constructor <;> simp [triCoord1, triCoord2, qVert, triPick] <;> ring

theorem Phi_surjOn_pentagon (f : Fin 6) (x : Quat)
    (hx1 : qInner x 1 = phiVal ^ 2)
    (hxF : qInner x (g (repF f)) = phiVal ^ 2)
    (hxle : ∀ a : Fin 120, qInner x (g a) ≤ phiVal ^ 2) :
    ∃ p ∈ closedBall (0 : Fin 2 → ℝ) 1, Phi f p = x := by
  obtain ⟨k, b1, b2, hb1, hb2, hsum, rfl⟩ := pentagon_sector_decomp f x hx1 hxF hxle
  let p : Fin 2 → ℝ := b1 • qVert k + b2 • qVert (k + 1)
  have hmem_cone : p ∈ triCone k := by
    induction k using fin5_cases <;> dsimp only [triCone, qVert, triPick, p] at * <;> constructor <;>
      dsimp [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
  obtain ⟨_, _, hsum_tri, _⟩ := triCone_bary_props hmem_cone
  obtain ⟨hb1_eq, hb2_eq⟩ := triCoord_recover k b1 b2
  have hp_ball : p ∈ closedBall (0 : Fin 2 → ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_fin2_eq, ← hsum_tri]
    change triCoord1 k (b1 • qVert k + b2 • qVert (k + 1)) + triCoord2 k (b1 • qVert k + b2 • qVert (k + 1)) ≤ 1
    rw [hb1_eq, hb2_eq]
    exact hsum
  refine ⟨p, hp_ball, ?_⟩
  rw [Phi_eq_triLin_of_mem hmem_cone]
  change triLin f k (b1 • qVert k + b2 • qVert (k + 1)) = _
  simp [triLin, hb1_eq, hb2_eq]

/-! ## Canonical vertices, edges, and closed 1-skeleton `A1` -/

noncomputable def vertATilde (u : Fin 5) : ATilde :=
  ⟨quatToE4 (vQ (vRep u)),
    fun a => by rw [e4ToQuat_quatToE4]; exact vQ_le_phiSq (vRep u) a,
    by
      have hcard : 1 < (vTight (vRep u)).card := by rw [card_vTight]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
      exact ⟨a, b, hab, by rw [e4ToQuat_quatToE4]; exact vQ_tight_mem ha,
        by rw [e4ToQuat_quatToE4]; exact vQ_tight_mem hb⟩⟩

noncomputable def vertA (u : Fin 5) : A := pA (vertATilde u)

noncomputable def clampR (x : ℝ) : ℝ := min 1 (max (-1) x)

lemma continuous_clampR : Continuous clampR :=
  continuous_const.min (continuous_const.max continuous_id)

lemma clampR_bounds (x : ℝ) : -1 ≤ clampR x ∧ clampR x ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

lemma clampR_eq_self {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : clampR x = x := by
  simp [clampR, max_eq_right h1, min_eq_right h2]

noncomputable def edgeMapQuat (e : Fin 10) (t : ℝ) : Quat :=
  let s := (clampR t + 1) / 2
  (1 - s) • vQ (eRep e).1 + s • vQ (eRep e).2

lemma edgeMapQuat_mem_ATilde (e : Fin 10) (t : ℝ) : quatToE4 (edgeMapQuat e t) ∈ ATilde := by
  have hb := clampR_bounds t
  set s := (clampR t + 1) / 2
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hle : ∀ a : Fin 120, qInner (e4ToQuat (quatToE4 (edgeMapQuat e t))) (g a) ≤ phiVal ^ 2 := by
    intro a
    rw [e4ToQuat_quatToE4]
    change qInner ((1 - s) • vQ (eRep e).1 + s • vQ (eRep e).2) (g a) ≤ phiVal ^ 2
    rw [qInner_add_left, qInner_smul_left, qInner_smul_left]
    nlinarith [vQ_le_phiSq (eRep e).1 a, vQ_le_phiSq (eRep e).2 a]
  have hcard : 1 < (eTight e).card := by rw [card_eTight]; omega
  obtain ⟨a, ha, b, hb', hab⟩ := Finset.one_lt_card.mp hcard
  have ha1 := Finset.mem_inter.mp ha
  have hb1 := Finset.mem_inter.mp hb'
  refine ⟨hle, a, b, hab, ?_, ?_⟩
  · rw [e4ToQuat_quatToE4]
    change qInner ((1 - s) • vQ (eRep e).1 + s • vQ (eRep e).2) (g a) = phiVal ^ 2
    rw [qInner_add_left, qInner_smul_left, qInner_smul_left, vQ_tight_mem ha1.1, vQ_tight_mem ha1.2]; ring
  · rw [e4ToQuat_quatToE4]
    change qInner ((1 - s) • vQ (eRep e).1 + s • vQ (eRep e).2) (g b) = phiVal ^ 2
    rw [qInner_add_left, qInner_smul_left, qInner_smul_left, vQ_tight_mem hb1.1, vQ_tight_mem hb1.2]; ring

noncomputable def edgeATilde (e : Fin 10) (t : Fin 1 → ℝ) : ATilde :=
  ⟨quatToE4 (edgeMapQuat e (t 0)), edgeMapQuat_mem_ATilde e (t 0)⟩

lemma continuous_edgeATilde (e : Fin 10) : Continuous (edgeATilde e) := by
  refine Continuous.subtype_mk ?_ _
  have hs : Continuous (fun t : Fin 1 → ℝ => (clampR (t 0) + 1) / 2) :=
    ((continuous_clampR.comp (continuous_apply 0)).add continuous_const).div_const 2
  have heq : (fun t : Fin 1 → ℝ => quatToE4 (edgeMapQuat e (t 0))) =
      fun t => (1 - (clampR (t 0) + 1) / 2) • quatToE4 (vQ (eRep e).1) +
        ((clampR (t 0) + 1) / 2) • quatToE4 (vQ (eRep e).2) := by
    ext t i; simp only [edgeMapQuat, quatToE4_add, quatToE4_smul]
  rw [heq]
  exact ((continuous_const.sub hs).smul continuous_const).add (hs.smul continuous_const)

noncomputable def edgeA (e : Fin 10) : C(Fin 1 → ℝ, A) :=
  pACont.comp ⟨edgeATilde e, continuous_edgeATilde e⟩

lemma edgeMapQuat_ball_tight_iff (e : Fin 10) {t : Fin 1 → ℝ} (ht : t ∈ ball (0 : Fin 1 → ℝ) 1)
    (a : Fin 120) : qInner (edgeMapQuat e (t 0)) (g a) = phiVal ^ 2 ↔ a ∈ eTight e := by
  have ht1 : |t 0| < 1 := by rw [Metric.mem_ball, dist_zero_fin1_eq] at ht; exact ht
  have hb := abs_lt.mp ht1
  have hc : clampR (t 0) = t 0 := clampR_eq_self hb.1.le hb.2.le
  set s := (clampR (t 0) + 1) / 2
  have hs0 : 0 < s := by dsimp [s]; rw [hc]; linarith
  have hs1 : s < 1 := by dsimp [s]; rw [hc]; linarith
  dsimp only [edgeMapQuat]
  rw [qInner_add_left, qInner_smul_left, qInner_smul_left]
  constructor
  · intro heq
    have h1 : qInner (vQ (eRep e).1) (g a) = phiVal ^ 2 := by
      nlinarith [vQ_le_phiSq (eRep e).1 a, vQ_le_phiSq (eRep e).2 a]
    have h2 : qInner (vQ (eRep e).2) (g a) = phiVal ^ 2 := by
      nlinarith [vQ_le_phiSq (eRep e).1 a, vQ_le_phiSq (eRep e).2 a]
    exact Finset.mem_inter.mpr ⟨(vQ_tight_iff _ _).mp h1, (vQ_tight_iff _ _).mp h2⟩
  · intro ha
    have ha' := Finset.mem_inter.mp ha
    rw [vQ_tight_mem ha'.1, vQ_tight_mem ha'.2]; ring

lemma edgeATilde_neg_one (e : Fin 10) {t : Fin 1 → ℝ} (ht : t 0 = -1) :
    pA (edgeATilde e t) = vertA (eEnd e).1 := by
  have heq : edgeMapQuat e (t 0) = vQ (eRep e).1 := by
    simp only [edgeMapQuat, ht, clampR_eq_self (by norm_num : (-1 : ℝ) ≤ -1) (by norm_num : (-1 : ℝ) ≤ 1)]
    module
  have hs : g (vAlign (eRep e).1) * vQ (eRep e).1 = vQ (vRep (eEnd e).1) := by
    rw [← (eEnd_orb e).1]; exact vAlign_spec _
  symm
  exact Quotient.sound ⟨indexEquiv (vAlign (eRep e).1), Subtype.ext (by
    change quatToE4 (g (vAlign (eRep e).1) * e4ToQuat (edgeATilde e t).1) = (vertATilde (eEnd e).1).1
    dsimp only [edgeATilde, vertATilde]
    rw [e4ToQuat_quatToE4, heq, hs])⟩

lemma edgeATilde_pos_one (e : Fin 10) {t : Fin 1 → ℝ} (ht : t 0 = 1) :
    pA (edgeATilde e t) = vertA (eEnd e).2 := by
  have heq : edgeMapQuat e (t 0) = vQ (eRep e).2 := by
    simp only [edgeMapQuat, ht, clampR_eq_self (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)]
    module
  have hs : g (vAlign (eRep e).2) * vQ (eRep e).2 = vQ (vRep (eEnd e).2) := by
    rw [← (eEnd_orb e).2]; exact vAlign_spec _
  symm
  exact Quotient.sound ⟨indexEquiv (vAlign (eRep e).2), Subtype.ext (by
    change quatToE4 (g (vAlign (eRep e).2) * e4ToQuat (edgeATilde e t).1) = (vertATilde (eEnd e).2).1
    dsimp only [edgeATilde, vertATilde]
    rw [e4ToQuat_quatToE4, heq, hs])⟩

theorem edgeA_injOn_closedBall (e : Fin 10) : Set.InjOn (edgeA e) (closedBall (0 : Fin 1 → ℝ) 1) := by
  intro t1 ht1 t2 ht2 heq
  change pA (edgeATilde e t1) = pA (edgeATilde e t2) at heq
  have hb1 : |t1 0| ≤ 1 := by rw [Metric.mem_closedBall, dist_zero_fin1_eq] at ht1; exact ht1
  have hb2 : |t2 0| ≤ 1 := by rw [Metric.mem_closedBall, dist_zero_fin1_eq] at ht2; exact ht2
  have hc1 := abs_le.mp hb1
  have hc2 := abs_le.mp hb2
  by_cases h1m : t1 0 = -1 ∨ t1 0 = 1
  · rcases h1m with h1 | h1
    · rw [edgeATilde_neg_one e h1] at heq
      by_cases h2m : t2 0 = -1
      · have ht0 : t1 0 = t2 0 := h1.trans h2m.symm
        ext i; fin_cases i; exact ht0
      · exfalso
        by_cases h2p : t2 0 = 1
        · rw [edgeATilde_pos_one e h2p] at heq
          obtain ⟨q, hq⟩ := Quotient.exact heq
          obtain ⟨a, ha⟩ := mem_G_iff.mp q.2
          have hmul : g a * vQ (vRep (eEnd e).2) = vQ (vRep (eEnd e).1) := by
            have hq' : e4ToQuat (quatToE4 ((q.1 : Quat) * e4ToQuat (vertATilde (eEnd e).2).1)) =
                e4ToQuat (vertATilde (eEnd e).1).1 := congrArg (fun z : ATilde => e4ToQuat z.1) hq
            simpa [vertATilde, ha] using hq'
          have hu := (vRep_orbit_unique _ _ _ hmul).1
          exact (eEnd_lt e).ne hu.symm
        · have h2b : t2 ∈ ball (0 : Fin 1 → ℝ) 1 := by
            rw [Metric.mem_ball, dist_zero_fin1_eq]
            exact abs_lt.mpr ⟨lt_of_le_of_ne hc2.1 (Ne.symm h2m), lt_of_le_of_ne hc2.2 h2p⟩
          obtain ⟨q, hq⟩ := Quotient.exact heq.symm
          obtain ⟨a, ha⟩ := mem_G_iff.mp q.2
          have hmul : g a * vQ (vRep (eEnd e).1) = edgeMapQuat e (t2 0) := by
            have hq' : e4ToQuat (quatToE4 ((q.1 : Quat) * e4ToQuat (vertATilde (eEnd e).1).1)) =
                e4ToQuat (edgeATilde e t2).1 := congrArg (fun z : ATilde => e4ToQuat z.1) hq
            simpa [vertATilde, edgeATilde, ha] using hq'
          refine vRep_orbit_disjoint_eTight (eEnd e).1 e a (fun b hb => ?_)
          rw [← edgeMapQuat_ball_tight_iff e h2b, ← hmul, ← g_mul, qInner_mul_left (g_mem_G a)]
          exact vQ_tight_mem hb
    · rw [edgeATilde_pos_one e h1] at heq
      by_cases h2p : t2 0 = 1
      · have ht0 : t1 0 = t2 0 := h1.trans h2p.symm
        ext i; fin_cases i; exact ht0
      · exfalso
        by_cases h2m : t2 0 = -1
        · rw [edgeATilde_neg_one e h2m] at heq
          obtain ⟨q, hq⟩ := Quotient.exact heq
          obtain ⟨a, ha⟩ := mem_G_iff.mp q.2
          have hmul : g a * vQ (vRep (eEnd e).1) = vQ (vRep (eEnd e).2) := by
            have hq' : e4ToQuat (quatToE4 ((q.1 : Quat) * e4ToQuat (vertATilde (eEnd e).1).1)) =
                e4ToQuat (vertATilde (eEnd e).2).1 := congrArg (fun z : ATilde => e4ToQuat z.1) hq
            simpa [vertATilde, ha] using hq'
          exact (eEnd_lt e).ne (vRep_orbit_unique _ _ _ hmul).1
        · have h2b : t2 ∈ ball (0 : Fin 1 → ℝ) 1 := by
            rw [Metric.mem_ball, dist_zero_fin1_eq]
            exact abs_lt.mpr ⟨lt_of_le_of_ne hc2.1 (Ne.symm h2m), lt_of_le_of_ne hc2.2 h2p⟩
          obtain ⟨q, hq⟩ := Quotient.exact heq.symm
          obtain ⟨a, ha⟩ := mem_G_iff.mp q.2
          have hmul : g a * vQ (vRep (eEnd e).2) = edgeMapQuat e (t2 0) := by
            have hq' : e4ToQuat (quatToE4 ((q.1 : Quat) * e4ToQuat (vertATilde (eEnd e).2).1)) =
                e4ToQuat (edgeATilde e t2).1 := congrArg (fun z : ATilde => e4ToQuat z.1) hq
            simpa [vertATilde, edgeATilde, ha] using hq'
          refine vRep_orbit_disjoint_eTight (eEnd e).2 e a (fun b hb => ?_)
          rw [← edgeMapQuat_ball_tight_iff e h2b, ← hmul, ← g_mul, qInner_mul_left (g_mem_G a)]
          exact vQ_tight_mem hb
  · push Not at h1m
    have h1b : t1 ∈ ball (0 : Fin 1 → ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_fin1_eq]
      exact abs_lt.mpr ⟨lt_of_le_of_ne hc1.1 (Ne.symm h1m.1), lt_of_le_of_ne hc1.2 h1m.2⟩
    by_cases h2m : t2 0 = -1 ∨ t2 0 = 1
    · exfalso
      rcases h2m with h2 | h2
      · rw [edgeATilde_neg_one e h2] at heq
        obtain ⟨q, hq⟩ := Quotient.exact heq
        obtain ⟨a, ha⟩ := mem_G_iff.mp q.2
        have hmul : g a * vQ (vRep (eEnd e).1) = edgeMapQuat e (t1 0) := by
          have hq' : e4ToQuat (quatToE4 ((q.1 : Quat) * e4ToQuat (vertATilde (eEnd e).1).1)) =
              e4ToQuat (edgeATilde e t1).1 := congrArg (fun z : ATilde => e4ToQuat z.1) hq
          simpa [vertATilde, edgeATilde, ha] using hq'
        refine vRep_orbit_disjoint_eTight (eEnd e).1 e a (fun b hb => ?_)
        rw [← edgeMapQuat_ball_tight_iff e h1b, ← hmul, ← g_mul, qInner_mul_left (g_mem_G a)]
        exact vQ_tight_mem hb
      · rw [edgeATilde_pos_one e h2] at heq
        obtain ⟨q, hq⟩ := Quotient.exact heq
        obtain ⟨a, ha⟩ := mem_G_iff.mp q.2
        have hmul : g a * vQ (vRep (eEnd e).2) = edgeMapQuat e (t1 0) := by
          have hq' : e4ToQuat (quatToE4 ((q.1 : Quat) * e4ToQuat (vertATilde (eEnd e).2).1)) =
              e4ToQuat (edgeATilde e t1).1 := congrArg (fun z : ATilde => e4ToQuat z.1) hq
          simpa [vertATilde, edgeATilde, ha] using hq'
        refine vRep_orbit_disjoint_eTight (eEnd e).2 e a (fun b hb => ?_)
        rw [← edgeMapQuat_ball_tight_iff e h1b, ← hmul, ← g_mul, qInner_mul_left (g_mem_G a)]
        exact vQ_tight_mem hb
    · push Not at h2m
      have h2b : t2 ∈ ball (0 : Fin 1 → ℝ) 1 := by
        rw [Metric.mem_ball, dist_zero_fin1_eq]
        exact abs_lt.mpr ⟨lt_of_le_of_ne hc2.1 (Ne.symm h2m.1), lt_of_le_of_ne hc2.2 h2m.2⟩
      obtain ⟨q, hq⟩ := Quotient.exact heq
      obtain ⟨a, ha⟩ := mem_G_iff.mp q.2
      have hmul : g a * edgeMapQuat e (t2 0) = edgeMapQuat e (t1 0) := by
        have hq' : e4ToQuat (quatToE4 ((q.1 : Quat) * e4ToQuat (edgeATilde e t2).1)) =
            e4ToQuat (edgeATilde e t1).1 := congrArg (fun z : ATilde => e4ToQuat z.1) hq
        simpa [edgeATilde, ha] using hq'
      have ha0 : a = 0 := (eTight_orbit_unique e e a (fun b hb => by
        rw [← edgeMapQuat_ball_tight_iff e h1b, ← hmul, ← g_mul, qInner_mul_left (g_mem_G a)]
        exact (edgeMapQuat_ball_tight_iff e h2b b).mpr hb)).2
      rw [ha0, g_one, one_mul] at hmul
      have hs : (clampR (t2 0) + 1) / 2 = (clampR (t1 0) + 1) / 2 := by
        have hsub : (((clampR (t2 0) + 1) / 2 - (clampR (t1 0) + 1) / 2 : ℝ)) • (vQ (eRep e).2 - vQ (eRep e).1) = 0 := by
          dsimp [edgeMapQuat] at hmul
          calc _ = ((1 - (clampR (t2 0) + 1) / 2) • vQ (eRep e).1 + ((clampR (t2 0) + 1) / 2) • vQ (eRep e).2) -
              ((1 - (clampR (t1 0) + 1) / 2) • vQ (eRep e).1 + ((clampR (t1 0) + 1) / 2) • vQ (eRep e).2) := by module
            _ = 0 := sub_eq_zero.mpr hmul
        by_contra hne
        have hc : (clampR (t2 0) + 1) / 2 - (clampR (t1 0) + 1) / 2 ≠ 0 := sub_ne_zero.mpr hne
        have hv0 : vQ (eRep e).2 - vQ (eRep e).1 = 0 := by
          rw [← one_smul ℝ (vQ (eRep e).2 - vQ (eRep e).1), ← inv_mul_cancel₀ hc, mul_smul, hsub, smul_zero]
        exact eRep_ne e (sub_eq_zero.mp hv0).symm
      rw [clampR_eq_self hc1.1 hc1.2, clampR_eq_self hc2.1 hc2.2] at hs
      have ht0 : t1 0 = t2 0 := by linarith
      ext i; fin_cases i; exact ht0

def A1 : Set A := ⋃ e : Fin 10, edgeA e '' closedBall (0 : Fin 1 → ℝ) 1

theorem isClosed_A1 : IsClosed A1 := by
  refine isClosed_iUnion_of_finite fun e => ?_
  exact (IsCompact.image (isCompact_closedBall 0 1) (edgeA e).continuous).isClosed

lemma vertA_mem_A1 (u : Fin 5) : vertA u ∈ A1 := by
  fin_cases u
  · refine Set.mem_iUnion.mpr ⟨0, ![-1], by rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; intro i; norm_num, ?_⟩
    exact edgeATilde_neg_one 0 rfl
  · refine Set.mem_iUnion.mpr ⟨0, ![1], by rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; intro i; norm_num, ?_⟩
    exact edgeATilde_pos_one 0 rfl
  · refine Set.mem_iUnion.mpr ⟨1, ![1], by rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; intro i; norm_num, ?_⟩
    exact edgeATilde_pos_one 1 rfl
  · refine Set.mem_iUnion.mpr ⟨2, ![1], by rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; intro i; norm_num, ?_⟩
    exact edgeATilde_pos_one 2 rfl
  · refine Set.mem_iUnion.mpr ⟨3, ![1], by rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; intro i; norm_num, ?_⟩
    exact edgeATilde_pos_one 3 rfl

/-! ## Quotient Cone Space `X = A ∪_{A1} C(A1)` and `T2Space X` -/

abbrev XPre := Sum A (A1 × I)

def coneRel (x y : XPre) : Prop :=
  match x, y with
  | Sum.inl a, Sum.inl b => a = b
  | Sum.inl a, Sum.inr (b, s) => s.1 = 0 ∧ a = b.1
  | Sum.inr (b, s), Sum.inl a => s.1 = 0 ∧ a = b.1
  | Sum.inr (b1, s1), Sum.inr (b2, s2) => (s1.1 = 1 ∧ s2.1 = 1) ∨ (s1 = s2 ∧ b1 = b2)

lemma coneRel_equiv : Equivalence coneRel where
  refl x := by
    rcases x with a | ⟨b, s⟩
    · rfl
    · exact Or.inr ⟨rfl, rfl⟩
  symm := by
    intro x y h
    rcases x with ax | ⟨bx, sx⟩ <;> rcases y with ay | ⟨by_, sy⟩ <;> simp only [coneRel] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h1.symm, h2.symm⟩
  trans := by
    intro x y z hxy hyz
    rcases x with ax | ⟨bx, sx⟩ <;> rcases y with ay | ⟨by_, sy⟩ <;>
      rcases z with az | ⟨bz, sz⟩
    · exact hxy.trans hyz
    · exact ⟨hyz.1, hxy.trans hyz.2⟩
    · exact hxy.2.trans hyz.2.symm
    · rcases hyz with ⟨hs1, _⟩ | ⟨hs, hb⟩
      · change sy.1 = 0 ∧ ax = by_.1 at hxy; linarith
      · exact ⟨by rw [← hs, hxy.1], by rw [hxy.2, ← hb]⟩
    · exact ⟨hxy.1, hyz.symm.trans hxy.2⟩
    · exact Or.inr ⟨Subtype.ext (hxy.1.trans hyz.1.symm), Subtype.ext (hxy.2.symm.trans hyz.2)⟩
    · rcases hxy with ⟨_, h1⟩ | ⟨hs, hb⟩
      · change sy.1 = 0 ∧ az = by_.1 at hyz; linarith
      · exact ⟨by rw [hs, hyz.1], hyz.2.trans (congrArg Subtype.val hb).symm⟩
    · rcases hxy with ⟨hx1, hy1⟩ | ⟨hs1, hb1⟩ <;> rcases hyz with ⟨hy2, hz2⟩ | ⟨hs2, hb2⟩
      · exact Or.inl ⟨hx1, hz2⟩
      · exact Or.inl ⟨hx1, by rw [← hs2, hy1]⟩
      · exact Or.inl ⟨by rw [hs1, hy2], hz2⟩
      · exact Or.inr ⟨hs1.trans hs2, hb1.trans hb2⟩

def coneSetoid : Setoid XPre := ⟨coneRel, coneRel_equiv⟩

def X : Type := Quotient coneSetoid

instance : TopologicalSpace X := inferInstanceAs (TopologicalSpace (Quotient coneSetoid))

def coneMk : XPre → X := Quotient.mk coneSetoid

noncomputable def inlX : C(A, X) :=
  ⟨fun a => coneMk (Sum.inl a), continuous_quotient_mk'.comp continuous_inl⟩

noncomputable def coneX : C(A1 × I, X) :=
  ⟨fun p => coneMk (Sum.inr p), continuous_quotient_mk'.comp continuous_inr⟩

noncomputable def apex : X := coneX (⟨vertA 0, vertA_mem_A1 0⟩, 1)

lemma coneX_zero (b : A1) : coneX (b, 0) = inlX b.1 :=
  Quotient.sound ⟨rfl, rfl⟩

lemma coneX_one (b1 b2 : A1) : coneX (b1, 1) = coneX (b2, 1) :=
  Quotient.sound (Or.inl ⟨rfl, rfl⟩)

noncomputable def heightX : C(X, I) :=
  ⟨Quotient.lift (fun p : XPre => match p with | Sum.inl _ => (0 : I) | Sum.inr (_, s) => s) (by
    intro x y h
    rcases x with ax | ⟨bx, sx⟩ <;> rcases y with ay | ⟨by_, sy⟩
    · rfl
    · exact Subtype.ext h.1.symm
    · exact Subtype.ext h.1
    · rcases h with ⟨h1, h2⟩ | ⟨hs, _⟩
      · exact Subtype.ext (h1.trans h2.symm)
      · exact hs),
    Continuous.quotient_lift (continuous_sum_dom.mpr ⟨continuous_const, continuous_snd⟩) _⟩

noncomputable def D_X_fun (y : A) : C(X, ℝ) :=
  ⟨Quotient.lift (fun p : XPre => match p with
      | Sum.inl a => D_A a y
      | Sum.inr (b, s) => (1 - s.1) * D_A b.1 y) (by
    intro x z h
    rcases x with ax | ⟨bx, sx⟩ <;> rcases z with az | ⟨bz, sz⟩ <;> dsimp only
    · rw [h]
    · rw [h.1, h.2]; ring
    · rw [h.1, h.2]; ring
    · rcases h with ⟨h1, h2⟩ | ⟨hs, hb⟩
      · rw [h1, h2]; ring
      · rw [hs, hb]),
    Continuous.quotient_lift (continuous_sum_dom.mpr ⟨continuous_D_A_left y,
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        ((continuous_D_A_left y).comp (continuous_subtype_val.comp continuous_fst)))⟩) _⟩

instance : T2Space X := by
  refine ⟨fun x₁ x₂ hne => ?_⟩
  by_cases hh : heightX x₁ ≠ heightX x₂
  · rcases lt_or_gt_of_ne hh with hlt | hgt
    · let m : ℝ := ((heightX x₁).1 + (heightX x₂).1) / 2
      have h1 : (heightX x₁).1 < m := by dsimp [m]; linarith [show (heightX x₁).1 < (heightX x₂).1 from hlt]
      have h2 : m < (heightX x₂).1 := by dsimp [m]; linarith [show (heightX x₁).1 < (heightX x₂).1 from hlt]
      refine ⟨(fun x => (heightX x).1) ⁻¹' Set.Iio m, (fun x => (heightX x).1) ⁻¹' Set.Ioi m,
        isOpen_Iio.preimage (continuous_subtype_val.comp heightX.continuous),
        isOpen_Ioi.preimage (continuous_subtype_val.comp heightX.continuous),
        h1, h2, Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ => ?_⟩
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi] at hx1 hx2; linarith
    · let m : ℝ := ((heightX x₁).1 + (heightX x₂).1) / 2
      have h1 : m < (heightX x₁).1 := by dsimp [m]; linarith [show (heightX x₂).1 < (heightX x₁).1 from hgt]
      have h2 : (heightX x₂).1 < m := by dsimp [m]; linarith [show (heightX x₂).1 < (heightX x₁).1 from hgt]
      refine ⟨(fun x => (heightX x).1) ⁻¹' Set.Ioi m, (fun x => (heightX x).1) ⁻¹' Set.Iio m,
        isOpen_Ioi.preimage (continuous_subtype_val.comp heightX.continuous),
        isOpen_Iio.preimage (continuous_subtype_val.comp heightX.continuous),
        h1, h2, Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ => ?_⟩
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi] at hx1 hx2; linarith
  · have hheq : heightX x₁ = heightX x₂ := by
      by_contra h; exact hh h
    obtain ⟨p₁, rfl⟩ := Quotient.exists_rep x₁
    obtain ⟨p₂, rfl⟩ := Quotient.exists_rep x₂
    change coneMk p₁ ≠ coneMk p₂ at hne
    change heightX (coneMk p₁) = heightX (coneMk p₂) at hheq
    let baseA : XPre → A := fun p => match p with | Sum.inl a => a | Sum.inr (b, _) => b.1
    have hlt1 : (heightX (coneMk p₂)).1 < 1 := by
      by_contra hge
      have h12 : (heightX (coneMk p₂)).1 = 1 := le_antisymm (unitInterval.le_one _) (not_lt.mp hge)
      have h11 : (heightX (coneMk p₁)).1 = 1 := by rw [hheq]; exact h12
      rcases p₁ with a₁ | ⟨b₁, s₁⟩ <;> rcases p₂ with a₂ | ⟨b₂, s₂⟩
      · change (0 : ℝ) = 1 at h11; norm_num at h11
      · change (0 : ℝ) = 1 at h11; norm_num at h11
      · change (0 : ℝ) = 1 at h12; norm_num at h12
      · exact hne (Quotient.sound (Or.inl ⟨h11, h12⟩))
    have hdiffA : baseA p₁ ≠ baseA p₂ := by
      intro heq
      rcases p₁ with a₁ | ⟨b₁, s₁⟩ <;> rcases p₂ with a₂ | ⟨b₂, s₂⟩
      · exact hne (Quotient.sound heq)
      · have h0 : s₂.1 = 0 := by change (0 : I) = s₂ at hheq; exact congrArg Subtype.val hheq.symm
        exact hne (Quotient.sound ⟨h0, heq⟩)
      · have h0 : s₁.1 = 0 := by change s₁ = (0 : I) at hheq; exact congrArg Subtype.val hheq
        exact hne (Quotient.sound ⟨h0, heq.symm⟩)
      · exact hne (Quotient.sound (Or.inr ⟨hheq, Subtype.ext heq⟩))
    have hposD : 0 < D_X_fun (baseA p₂) (coneMk p₁) := by
      have hD : 0 < D_A (baseA p₁) (baseA p₂) :=
        lt_of_le_of_ne (D_A_nonneg _ _) (Ne.symm (mt D_A_eq_zero_iff.mp hdiffA))
      have hs1 : 0 < 1 - (heightX (coneMk p₂)).1 := by linarith
      rcases p₁ with a₁ | ⟨b₁, s₁⟩
      · change 0 < D_A a₁ (baseA p₂); exact hD
      · change 0 < (1 - s₁.1) * D_A b₁.1 (baseA p₂)
        have hbs : s₁ = heightX (coneMk p₂) := hheq
        rw [hbs]; exact mul_pos hs1 hD
    have hzD : D_X_fun (baseA p₂) (coneMk p₂) = 0 := by
      rcases p₂ with a₂ | ⟨b₂, s₂⟩
      · change D_A a₂ a₂ = 0; exact D_A_self a₂
      · change (1 - s₂.1) * D_A b₂.1 b₂.1 = 0; rw [D_A_self, mul_zero]
    let m : ℝ := D_X_fun (baseA p₂) (coneMk p₁) / 2
    refine ⟨D_X_fun (baseA p₂) ⁻¹' Set.Ioi m, D_X_fun (baseA p₂) ⁻¹' Set.Iio m,
      isOpen_Ioi.preimage (D_X_fun (baseA p₂)).continuous,
      isOpen_Iio.preimage (D_X_fun (baseA p₂)).continuous,
      show m < D_X_fun (baseA p₂) (coneMk p₁) by dsimp [m]; linarith,
      show D_X_fun (baseA p₂) (coneMk p₂) < m by rw [hzD]; dsimp [m]; linarith,
      Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ => ?_⟩
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio] at hx1 hx2; linarith

/-! ## Continuous `projA` on `{x : X | heightX x < 1}` -/

def U_lt1 : Set X := {x : X | (heightX x).1 < 1}

lemma isOpen_U_lt1 : IsOpen U_lt1 :=
  isOpen_lt (continuous_subtype_val.comp heightX.continuous) continuous_const

noncomputable def projA_raw (p : XPre) : A :=
  match p with
  | Sum.inl a => a
  | Sum.inr (b, _) => b.1

lemma continuous_projA_raw : Continuous projA_raw :=
  continuous_sum_dom.mpr ⟨continuous_id, continuous_subtype_val.comp continuous_fst⟩

lemma projA_raw_eq_of_coneRel {x y : XPre} (hx : coneMk x ∈ U_lt1) (hrel : coneRel x y) :
    projA_raw x = projA_raw y := by
  rcases x with ax | ⟨bx, sx⟩ <;> rcases y with ay | ⟨by_, sy⟩ <;> dsimp only [coneRel] at hrel
  · exact hrel
  · exact hrel.2
  · exact hrel.2.symm
  · rcases hrel with ⟨hx1, _⟩ | ⟨_, hb⟩
    · have hlt : sx.1 < 1 := hx
      linarith
    · exact congrArg Subtype.val hb

noncomputable def projA_fun (x : U_lt1) : A :=
  projA_raw (Quotient.out x.1)

lemma continuous_projA_fun : Continuous projA_fun := by
  have hq : Topology.IsQuotientMap (U_lt1.restrictPreimage coneMk) :=
    isQuotientMap_quotient_mk'.restrictPreimage_isOpen isOpen_U_lt1
  rw [hq.continuous_iff]
  have hcomp : projA_fun ∘ U_lt1.restrictPreimage coneMk = projA_raw ∘ Subtype.val := by
    ext ⟨p, hp⟩
    refine projA_raw_eq_of_coneRel ?_ (Quotient.exact (Quotient.out_eq (coneMk p)))
    change coneMk (Quotient.out (coneMk p)) ∈ U_lt1
    rw [show coneMk (Quotient.out (coneMk p)) = coneMk p from Quotient.out_eq (coneMk p)]
    exact hp
  rw [hcomp]
  exact continuous_projA_raw.comp continuous_subtype_val

noncomputable def projA : C(U_lt1, A) := ⟨projA_fun, continuous_projA_fun⟩

lemma projA_coneMk {p : XPre} (hp : coneMk p ∈ U_lt1) : projA ⟨coneMk p, hp⟩ = projA_raw p := by
  refine projA_raw_eq_of_coneRel ?_ (Quotient.exact (Quotient.out_eq (coneMk p)))
  change coneMk (Quotient.out (coneMk p)) ∈ U_lt1
  rw [show coneMk (Quotient.out (coneMk p)) = coneMk p from Quotient.out_eq (coneMk p)]
  exact hp

lemma projA_inl (a : A) : projA ⟨inlX a, by change (0 : ℝ) < 1; norm_num⟩ = a :=
  projA_coneMk (p := Sum.inl a) _

lemma projA_coneX {b : A1} {s : I} (hs : s.1 < 1) :
    projA ⟨coneX (b, s), hs⟩ = b.1 :=
  projA_coneMk (p := Sum.inr (b, s)) hs

/-! ## Pentagon maps `pentA`, orbit disjointness, injectivity, and covering of `A` -/

noncomputable def clampP (p : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => clampR (p i)

lemma continuous_clampP : Continuous clampP :=
  continuous_pi fun i => continuous_clampR.comp (continuous_apply i)

lemma clampP_mem_closedBall (p : Fin 2 → ℝ) : clampP p ∈ closedBall (0 : Fin 2 → ℝ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_fin2_eq]
  exact max_le (abs_le.mpr (clampR_bounds (p 0))) (abs_le.mpr (clampR_bounds (p 1)))

lemma clampP_eq_self {p : Fin 2 → ℝ} (hp : p ∈ closedBall (0 : Fin 2 → ℝ) 1) : clampP p = p := by
  rw [Metric.mem_closedBall, dist_zero_fin2_eq] at hp
  have h0 := abs_le.mp (le_trans (le_max_left _ _) hp)
  have h1 := abs_le.mp (le_trans (le_max_right _ _) hp)
  ext i; fin_cases i
  · exact clampR_eq_self h0.1 h0.2
  · exact clampR_eq_self h1.1 h1.2

noncomputable def PhiATilde (f : Fin 6) (p : Fin 2 → ℝ) (hp : p ∈ closedBall (0 : Fin 2 → ℝ) 1) : ATilde :=
  ⟨PhiE4 f p, PhiE4_mem_ATilde f hp⟩

noncomputable def PhiATildeClamp (f : Fin 6) (p : Fin 2 → ℝ) : ATilde :=
  PhiATilde f (clampP p) (clampP_mem_closedBall p)

lemma continuous_PhiATildeClamp (f : Fin 6) : Continuous (PhiATildeClamp f) :=
  Continuous.subtype_mk ((continuous_PhiE4 f).comp continuous_clampP) _

noncomputable def pentA (f : Fin 6) : C(Fin 2 → ℝ, A) :=
  pACont.comp ⟨PhiATildeClamp f, continuous_PhiATildeClamp f⟩

lemma pentA_apply_mem (f : Fin 6) {p : Fin 2 → ℝ} (hp : p ∈ closedBall (0 : Fin 2 → ℝ) 1) :
    pentA f p = pA (PhiATilde f p hp) := by
  change pA (PhiATildeClamp f p) = pA (PhiATilde f p hp)
  congr 1; exact Subtype.ext (by simp [PhiATildeClamp, PhiATilde, clampP_eq_self hp])

noncomputable def segPt (k : Fin 5) (s : ℝ) : Fin 2 → ℝ :=
  (1 - s) • qVert k + s • qVert (k + 1)

lemma continuous_segPt (k : Fin 5) : Continuous (segPt k) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)

lemma segPt_mem_triCone {k : Fin 5} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : segPt k s ∈ triCone k := by
  induction k using fin5_cases <;> dsimp only [triCone, qVert, triPick, segPt] <;>
    constructor <;> dsimp [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith

lemma segPt_mem_closedBall {k : Fin 5} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    segPt k s ∈ closedBall (0 : Fin 2 → ℝ) 1 := by
  obtain ⟨_, _, hsum, _⟩ := triCone_bary_props (segPt_mem_triCone hs0 hs1)
  obtain ⟨h1, h2⟩ := triCoord_recover k (1 - s) s
  rw [Metric.mem_closedBall, dist_zero_fin2_eq, ← hsum]
  rw [show segPt k s = (1 - s) • qVert k + s • qVert (k + 1) from rfl, h1, h2]
  linarith

lemma segPt_mem_sphere {k : Fin 5} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    segPt k s ∈ sphere (0 : Fin 2 → ℝ) 1 := by
  obtain ⟨_, _, hsum, _⟩ := triCone_bary_props (segPt_mem_triCone hs0 hs1)
  obtain ⟨h1, h2⟩ := triCoord_recover k (1 - s) s
  rw [Metric.mem_sphere, dist_zero_fin2_eq, ← hsum]
  rw [show segPt k s = (1 - s) • qVert k + s • qVert (k + 1) from rfl, h1, h2]
  linarith

lemma sphere_mem_exists_segPt {p : Fin 2 → ℝ} (hp : p ∈ sphere (0 : Fin 2 → ℝ) 1) :
    ∃ (k : Fin 5) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ p = segPt k s := by
  have hx : p ∈ ⋃ k : Fin 5, triCone k := by rw [triCone_univ]; trivial
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hb1, hb2, hsum, hp_eq⟩ := triCone_bary_props hk
  have hd : dist p 0 = 1 := Metric.mem_sphere.mp hp
  rw [dist_zero_fin2_eq, ← hsum] at hd
  refine ⟨k, triCoord2 k p, hb2, by linarith, ?_⟩
  dsimp [segPt]
  rw [← show triCoord1 k p = 1 - triCoord2 k p by linarith]
  exact hp_eq

lemma pentA_qVert (f : Fin 6) (k : Fin 5) : pentA f (qVert k) = vertA (vOrb (pentV f k)) := by
  have hmem : qVert k ∈ closedBall (0 : Fin 2 → ℝ) 1 := by
    have h := segPt_mem_closedBall (k := k) (s := 0) le_rfl zero_le_one
    simpa [segPt] using h
  rw [pentA_apply_mem f hmem]
  have hphi : Phi f (qVert k) = vQ (pentV f k) := by
    rw [Phi_eq_triLin_of_mem (qVert_mem_triCone k).1]
    have hc := triCoord_recover k 1 0
    simp only [one_smul, zero_smul, add_zero] at hc
    simp only [triLin, hc.1, hc.2]; module
  have hs := vAlign_spec (pentV f k)
  symm
  exact Quotient.sound ⟨indexEquiv (vAlign (pentV f k)), Subtype.ext (by
    change quatToE4 (g (vAlign (pentV f k)) * e4ToQuat (PhiE4 f (qVert k))) = (vertATilde (vOrb (pentV f k))).1
    dsimp only [PhiE4, vertATilde]
    rw [e4ToQuat_quatToE4, hphi, hs])⟩

lemma pentA_edge_eq (f : Fin 6) (k : Fin 5) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    pentA f (segPt k s) =
      if pentSgn f k then edgeA (pentEdge f k) ![2 * s - 1]
      else edgeA (pentEdge f k) ![1 - 2 * s] := by
  have hmem := segPt_mem_closedBall (k := k) hs0 hs1
  rw [pentA_apply_mem f hmem]
  have hphi : Phi f (segPt k s) = (1 - s) • vQ (pentV f k) + s • vQ (pentV f (k + 1)) := by
    rw [Phi_eq_triLin_of_mem (segPt_mem_triCone hs0 hs1)]
    obtain ⟨h1, h2⟩ := triCoord_recover k (1 - s) s
    change triLin f k ((1 - s) • qVert k + s • qVert (k + 1)) = _
    simp only [triLin, h1, h2]
    module
  by_cases hsgn : pentSgn f k = true
  · rw [if_pos hsgn]
    obtain ⟨ha1, ha2⟩ := pentEdge_align_pos hsgn
    have heq : edgeMapQuat (pentEdge f k) (2 * s - 1) =
        (1 - s) • vQ (eRep (pentEdge f k)).1 + s • vQ (eRep (pentEdge f k)).2 := by
      have hc : clampR (2 * s - 1) = 2 * s - 1 := clampR_eq_self (by linarith) (by linarith)
      simp only [edgeMapQuat, hc]
      have hs' : (2 * s - 1 + 1) / 2 = s := by ring
      rw [hs']
    have hmul : g (pentEdgeG f k) * edgeMapQuat (pentEdge f k) (2 * s - 1) = Phi f (segPt k s) := by
      have hms (c : ℝ) (p q : Quat) : p * (c • q) = c • (p * q) := by
        apply Quaternion.ext <;>
          simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
            Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul] <;>
          ring
      rw [heq, hphi, mul_add, hms, hms, ha1, ha2]
    exact Quotient.sound ⟨indexEquiv (pentEdgeG f k), Subtype.ext (by
      change quatToE4 (g (pentEdgeG f k) * e4ToQuat (edgeATilde (pentEdge f k) ![2 * s - 1]).1) =
        (PhiATilde f (segPt k s) hmem).1
      dsimp only [edgeATilde, PhiATilde, PhiE4]
      rw [e4ToQuat_quatToE4]
      simpa using congrArg quatToE4 hmul)⟩
  · have hf : pentSgn f k = false := Bool.eq_false_iff.mpr hsgn
    rw [if_neg hsgn]
    obtain ⟨ha1, ha2⟩ := pentEdge_align_neg hf
    have heq : edgeMapQuat (pentEdge f k) (1 - 2 * s) =
        s • vQ (eRep (pentEdge f k)).1 + (1 - s) • vQ (eRep (pentEdge f k)).2 := by
      have hc : clampR (1 - 2 * s) = 1 - 2 * s := clampR_eq_self (by linarith) (by linarith)
      simp only [edgeMapQuat, hc]
      have hs' : (1 - 2 * s + 1) / 2 = 1 - s := by ring
      rw [hs', show 1 - (1 - s) = s by ring]
    have hmul : g (pentEdgeG f k) * edgeMapQuat (pentEdge f k) (1 - 2 * s) = Phi f (segPt k s) := by
      have hms (c : ℝ) (p q : Quat) : p * (c • q) = c • (p * q) := by
        apply Quaternion.ext <;>
          simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
            Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul] <;>
          ring
      rw [heq, hphi, mul_add, hms, hms, ha2, ha1, add_comm]
    exact Quotient.sound ⟨indexEquiv (pentEdgeG f k), Subtype.ext (by
      change quatToE4 (g (pentEdgeG f k) * e4ToQuat (edgeATilde (pentEdge f k) ![1 - 2 * s]).1) =
        (PhiATilde f (segPt k s) hmem).1
      dsimp only [edgeATilde, PhiATilde, PhiE4]
      rw [e4ToQuat_quatToE4]
      simpa using congrArg quatToE4 hmul)⟩

lemma pentA_sphere_mem_A1 {f : Fin 6} {p : Fin 2 → ℝ} (hp : p ∈ sphere (0 : Fin 2 → ℝ) 1) :
    pentA f p ∈ A1 := by
  obtain ⟨k, s, hs0, hs1, rfl⟩ := sphere_mem_exists_segPt hp
  rw [pentA_edge_eq f k hs0 hs1]
  split_ifs
  · refine Set.mem_iUnion.mpr ⟨pentEdge f k, ![2 * s - 1], ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine Set.mem_iUnion.mpr ⟨pentEdge f k, ![1 - 2 * s], ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma vertA_injective : Function.Injective vertA := by
  intro u1 u2 heq
  obtain ⟨q, hq⟩ := Quotient.exact heq
  obtain ⟨a, ha⟩ := mem_G_iff.mp q.2
  have hmul : g a * vQ (vRep u2) = vQ (vRep u1) := by
    have hq' : e4ToQuat (quatToE4 ((q.1 : Quat) * e4ToQuat (vertATilde u2).1)) =
        e4ToQuat (vertATilde u1).1 := congrArg (fun z : ATilde => e4ToQuat z.1) hq
    simpa [vertATilde, ha] using hq'
  exact (vRep_orbit_unique u2 u1 a hmul).1.symm

lemma pentV_vOrb_injective (f : Fin 6) : Function.Injective (fun k : Fin 5 => vOrb (pentV f k)) := by
  have hc : ∀ f : Fin 6, ∀ k1 k2 : Fin 5, vOrb (pentV f k1) = vOrb (pentV f k2) → k1 = k2 := by
    decide +kernel
  exact fun _ _ h => hc f _ _ h

lemma pentEdge_injective (f : Fin 6) : Function.Injective (pentEdge f) := by
  have hc : ∀ f : Fin 6, ∀ k1 k2 : Fin 5, pentEdge f k1 = pentEdge f k2 → k1 = k2 := by
    decide +kernel
  exact fun _ _ h => hc f _ _ h

lemma mulFin_injective_left (a : Fin 120) : Function.Injective (mulFin a) := by
  intro b1 b2 h
  have hg := congrArg g h
  rw [← g_mul, ← g_mul] at hg
  have hnz : g a ≠ 0 := fun h0 => by
    have hn := g_normSq a; rw [h0, map_zero] at hn; norm_num at hn
  exact g_injective (mul_left_cancel₀ hnz hg)

lemma edgeA_ball_ne_vertA (e : Fin 10) {t : Fin 1 → ℝ} (ht : t ∈ ball (0 : Fin 1 → ℝ) 1) (u : Fin 5) :
    edgeA e t ≠ vertA u := by
  intro heq
  change pA (edgeATilde e t) = vertA u at heq
  obtain ⟨q, hq⟩ := Quotient.exact heq
  obtain ⟨a, ha⟩ := mem_G_iff.mp q.2
  have hmul : g a * vQ (vRep u) = edgeMapQuat e (t 0) := by
    have hq' : e4ToQuat (quatToE4 ((q.1 : Quat) * e4ToQuat (vertATilde u).1)) =
        e4ToQuat (edgeATilde e t).1 := congrArg (fun z : ATilde => e4ToQuat z.1) hq
    simpa [vertATilde, edgeATilde, ha] using hq'
  refine vRep_orbit_disjoint_eTight u e a (fun b hb => ?_)
  rw [← edgeMapQuat_ball_tight_iff e ht, ← hmul, ← g_mul, qInner_mul_left (g_mem_G a)]
  exact vQ_tight_mem hb

lemma edgeA_ball_disjoint {e1 e2 : Fin 10} (hne : e1 ≠ e2) {t1 t2 : Fin 1 → ℝ}
    (ht1 : t1 ∈ ball (0 : Fin 1 → ℝ) 1) (ht2 : t2 ∈ ball (0 : Fin 1 → ℝ) 1) :
    edgeA e1 t1 ≠ edgeA e2 t2 := by
  intro heq
  change pA (edgeATilde e1 t1) = pA (edgeATilde e2 t2) at heq
  obtain ⟨q, hq⟩ := Quotient.exact heq
  obtain ⟨a, ha⟩ := mem_G_iff.mp q.2
  have hmul : g a * edgeMapQuat e2 (t2 0) = edgeMapQuat e1 (t1 0) := by
    have hq' : e4ToQuat (quatToE4 ((q.1 : Quat) * e4ToQuat (edgeATilde e2 t2).1)) =
        e4ToQuat (edgeATilde e1 t1).1 := congrArg (fun z : ATilde => e4ToQuat z.1) hq
    simpa [edgeATilde, ha] using hq'
  have heq' := eTight_orbit_unique e2 e1 a (fun b hb => by
    rw [← edgeMapQuat_ball_tight_iff e1 ht1, ← hmul, ← g_mul, qInner_mul_left (g_mem_G a)]
    exact (edgeMapQuat_ball_tight_iff e2 ht2 b).mpr hb)
  exact hne heq'.1.symm

lemma edgeMapQuat_tight_of_eTight (e : Fin 10) (t : ℝ) {b : Fin 120} (hb : b ∈ eTight e) :
    qInner (edgeMapQuat e t) (g b) = phiVal ^ 2 := by
  have hb' := Finset.mem_inter.mp hb
  dsimp [edgeMapQuat]
  rw [qInner_add_left, qInner_smul_left, qInner_smul_left, vQ_tight_mem hb'.1, vQ_tight_mem hb'.2]
  ring

lemma pentA_ball_ne_A1 {f : Fin 6} {p : Fin 2 → ℝ} (hp : p ∈ ball (0 : Fin 2 → ℝ) 1)
    {a : A} (ha : a ∈ A1) : pentA f p ≠ a := by
  intro heq
  obtain ⟨e, t, _, rfl⟩ := Set.mem_iUnion.mp ha
  rw [pentA_apply_mem f (Metric.ball_subset_closedBall hp)] at heq
  change pA (PhiATilde f p _) = pA (edgeATilde e t) at heq
  obtain ⟨q, hq⟩ := Quotient.exact heq
  obtain ⟨c, hc⟩ := mem_G_iff.mp q.2
  have hmul : g c * edgeMapQuat e (t 0) = Phi f p := by
    have hq' : e4ToQuat (quatToE4 ((q.1 : Quat) * e4ToQuat (edgeATilde e t).1)) =
        e4ToQuat (PhiATilde f p _).1 := congrArg (fun z : ATilde => e4ToQuat z.1) hq
    simpa [edgeATilde, PhiATilde, PhiE4, hc] using hq'
  have hsub : ∀ b ∈ eTight e, mulFin c b ∈ ({0, repF f} : Finset (Fin 120)) := by
    intro b hb
    have hq1 : qInner (Phi f p) (g (mulFin c b)) = phiVal ^ 2 := by
      rw [← hmul, ← g_mul, qInner_mul_left (g_mem_G c)]
      exact edgeMapQuat_tight_of_eTight e (t 0) hb
    rcases (Phi_ball_tight_iff f hp (mulFin c b)).mp hq1 with h0 | hF
    · simp [h0]
    · simp [hF]
  have hcard : (eTight e).card ≤ ({0, repF f} : Finset (Fin 120)).card :=
    Finset.card_le_card_of_injOn (mulFin c) (fun b hb => hsub b hb)
      (fun x _ y _ h => mulFin_injective_left c h)
  have h3 := card_eTight e
  have h2 : ({0, repF f} : Finset (Fin 120)).card ≤ 2 := Finset.card_le_two
  omega

lemma pentA_ball_injOn (f1 f2 : Fin 6) {p1 p2 : Fin 2 → ℝ}
    (hp1 : p1 ∈ ball (0 : Fin 2 → ℝ) 1) (hp2 : p2 ∈ closedBall (0 : Fin 2 → ℝ) 1)
    (heq : pentA f1 p1 = pentA f2 p2) : f1 = f2 ∧ p1 = p2 := by
  have hp2_ball : p2 ∈ ball (0 : Fin 2 → ℝ) 1 := by
    rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hp2) with hlt | hsp
    · exact hlt
    · exfalso; exact pentA_ball_ne_A1 hp1 (pentA_sphere_mem_A1 (Metric.mem_sphere.mpr hsp)) heq
  rw [pentA_apply_mem f1 (Metric.ball_subset_closedBall hp1),
      pentA_apply_mem f2 (Metric.ball_subset_closedBall hp2_ball)] at heq
  obtain ⟨q, hq⟩ := Quotient.exact heq
  obtain ⟨a, ha⟩ := mem_G_iff.mp q.2
  have hmul : g a * Phi f2 p2 = Phi f1 p1 := by
    have hq' : e4ToQuat (quatToE4 ((q.1 : Quat) * e4ToQuat (PhiATilde f2 p2 _).1)) =
        e4ToQuat (PhiATilde f1 p1 _).1 := congrArg (fun z : ATilde => e4ToQuat z.1) hq
    simpa [PhiATilde, PhiE4, ha] using hq'
  have hmz : mulFin a 0 = a := g_injective (by rw [← g_mul, g_one, mul_one])
  have ha_mem : a = 0 ∨ a = repF f1 := by
    rw [← Phi_ball_tight_iff f1 hp1 a, ← hmz, ← g_mul, ← hmul, qInner_mul_left (g_mem_G a)]
    exact (Phi_ball_tight_iff f2 hp2_ball 0).mpr (Or.inl rfl)
  have hm_mem : mulFin a (repF f2) = 0 ∨ mulFin a (repF f2) = repF f1 := by
    rw [← Phi_ball_tight_iff f1 hp1 (mulFin a (repF f2)), ← g_mul, ← hmul,
      qInner_mul_left (g_mem_G a)]
    exact (Phi_ball_tight_iff f2 hp2_ball (repF f2)).mpr (Or.inr rfl)
  obtain ⟨hf_eq, ha0⟩ := fTight_orbit_unique f2 f1 a ha_mem hm_mem
  subst hf_eq
  rw [ha0, g_one, one_mul] at hmul
  exact ⟨rfl, (Phi_injective f2 hmul).symm⟩

theorem pentA_injOn_closedBall (f : Fin 6) : Set.InjOn (pentA f) (closedBall (0 : Fin 2 → ℝ) 1) := by
  intro p1 hp1 p2 hp2 heq
  rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hp1) with h1b | h1s
  · exact (pentA_ball_injOn f f h1b hp2 heq).2
  · rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hp2) with h2b | h2s
    · exact (pentA_ball_injOn f f h2b hp1 heq.symm).2.symm
    · obtain ⟨k1, s1, hs10, hs11, rfl⟩ := sphere_mem_exists_segPt (Metric.mem_sphere.mpr h1s)
      obtain ⟨k2, s2, hs20, hs21, rfl⟩ := sphere_mem_exists_segPt (Metric.mem_sphere.mpr h2s)
      by_cases hk : k1 = k2
      · subst hk
        rw [pentA_edge_eq f k1 hs10 hs11, pentA_edge_eq f k1 hs20 hs21] at heq
        by_cases hsgn : pentSgn f k1 = true
        · simp only [if_pos hsgn] at heq
          have ht1 : ![2 * s1 - 1] ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
            rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have ht2 : ![2 * s2 - 1] ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
            rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hts := congrFun (edgeA_injOn_closedBall (pentEdge f k1) ht1 ht2 heq) 0
          simp only [Matrix.cons_val_zero] at hts
          rw [show s1 = s2 by linarith]
        · simp only [if_neg hsgn] at heq
          have ht1 : ![1 - 2 * s1] ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
            rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have ht2 : ![1 - 2 * s2] ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
            rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hts := congrFun (edgeA_injOn_closedBall (pentEdge f k1) ht1 ht2 heq) 0
          simp only [Matrix.cons_val_zero] at hts
          rw [show s1 = s2 by linarith]
      · have hene : pentEdge f k1 ≠ pentEdge f k2 := fun h => hk (pentEdge_injective f h)
        have hbd1 : s1 = 0 ∨ s1 = 1 := by
          by_contra hs1'
          push Not at hs1'
          have hlt0 : 0 < s1 := lt_of_le_of_ne hs10 (Ne.symm hs1'.1)
          have hlt1 : s1 < 1 := lt_of_le_of_ne hs11 hs1'.2
          rw [pentA_edge_eq f k1 hs10 hs11, pentA_edge_eq f k2 hs20 hs21] at heq
          split_ifs at heq with g1 g2
          · have hb1 : ![2 * s1 - 1] ∈ ball (0 : Fin 1 → ℝ) 1 := by
              rw [Metric.mem_ball, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            by_cases hm2 : s2 = 0 ∨ s2 = 1
            · rcases hm2 with rfl | rfl
              · rw [show edgeA (pentEdge f k2) ![2 * 0 - 1] = vertA (eEnd (pentEdge f k2)).1 from
                    edgeATilde_neg_one (pentEdge f k2) (by simp)] at heq
                exact edgeA_ball_ne_vertA (pentEdge f k1) hb1 _ heq
              · rw [show edgeA (pentEdge f k2) ![2 * 1 - 1] = vertA (eEnd (pentEdge f k2)).2 from
                    edgeATilde_pos_one (pentEdge f k2) (by norm_num)] at heq
                exact edgeA_ball_ne_vertA (pentEdge f k1) hb1 _ heq
            · push Not at hm2
              have hb2 : ![2 * s2 - 1] ∈ ball (0 : Fin 1 → ℝ) 1 := by
                rw [Metric.mem_ball, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
                exact abs_lt.mpr ⟨by linarith [lt_of_le_of_ne hs20 (Ne.symm hm2.1)],
                  by linarith [lt_of_le_of_ne hs21 hm2.2]⟩
              exact edgeA_ball_disjoint hene hb1 hb2 heq
          · have hb1 : ![2 * s1 - 1] ∈ ball (0 : Fin 1 → ℝ) 1 := by
              rw [Metric.mem_ball, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            by_cases hm2 : s2 = 0 ∨ s2 = 1
            · rcases hm2 with rfl | rfl
              · rw [show edgeA (pentEdge f k2) ![1 - 2 * 0] = vertA (eEnd (pentEdge f k2)).2 from
                    edgeATilde_pos_one (pentEdge f k2) (by norm_num)] at heq
                exact edgeA_ball_ne_vertA (pentEdge f k1) hb1 _ heq
              · rw [show edgeA (pentEdge f k2) ![1 - 2 * 1] = vertA (eEnd (pentEdge f k2)).1 from
                    edgeATilde_neg_one (pentEdge f k2) (by norm_num)] at heq
                exact edgeA_ball_ne_vertA (pentEdge f k1) hb1 _ heq
            · push Not at hm2
              have hb2 : ![1 - 2 * s2] ∈ ball (0 : Fin 1 → ℝ) 1 := by
                rw [Metric.mem_ball, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
                exact abs_lt.mpr ⟨by linarith [lt_of_le_of_ne hs21 hm2.2],
                  by linarith [lt_of_le_of_ne hs20 (Ne.symm hm2.1)]⟩
              exact edgeA_ball_disjoint hene hb1 hb2 heq
          · have hb1 : ![1 - 2 * s1] ∈ ball (0 : Fin 1 → ℝ) 1 := by
              rw [Metric.mem_ball, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            by_cases hm2 : s2 = 0 ∨ s2 = 1
            · rcases hm2 with rfl | rfl
              · rw [show edgeA (pentEdge f k2) ![2 * 0 - 1] = vertA (eEnd (pentEdge f k2)).1 from
                    edgeATilde_neg_one (pentEdge f k2) (by simp)] at heq
                exact edgeA_ball_ne_vertA (pentEdge f k1) hb1 _ heq
              · rw [show edgeA (pentEdge f k2) ![2 * 1 - 1] = vertA (eEnd (pentEdge f k2)).2 from
                    edgeATilde_pos_one (pentEdge f k2) (by norm_num)] at heq
                exact edgeA_ball_ne_vertA (pentEdge f k1) hb1 _ heq
            · push Not at hm2
              have hb2 : ![2 * s2 - 1] ∈ ball (0 : Fin 1 → ℝ) 1 := by
                rw [Metric.mem_ball, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
                exact abs_lt.mpr ⟨by linarith [lt_of_le_of_ne hs20 (Ne.symm hm2.1)],
                  by linarith [lt_of_le_of_ne hs21 hm2.2]⟩
              exact edgeA_ball_disjoint hene hb1 hb2 heq
          · have hb1 : ![1 - 2 * s1] ∈ ball (0 : Fin 1 → ℝ) 1 := by
              rw [Metric.mem_ball, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            by_cases hm2 : s2 = 0 ∨ s2 = 1
            · rcases hm2 with rfl | rfl
              · rw [show edgeA (pentEdge f k2) ![1 - 2 * 0] = vertA (eEnd (pentEdge f k2)).2 from
                    edgeATilde_pos_one (pentEdge f k2) (by norm_num)] at heq
                exact edgeA_ball_ne_vertA (pentEdge f k1) hb1 _ heq
              · rw [show edgeA (pentEdge f k2) ![1 - 2 * 1] = vertA (eEnd (pentEdge f k2)).1 from
                    edgeATilde_neg_one (pentEdge f k2) (by norm_num)] at heq
                exact edgeA_ball_ne_vertA (pentEdge f k1) hb1 _ heq
            · push Not at hm2
              have hb2 : ![1 - 2 * s2] ∈ ball (0 : Fin 1 → ℝ) 1 := by
                rw [Metric.mem_ball, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
                exact abs_lt.mpr ⟨by linarith [lt_of_le_of_ne hs21 hm2.2],
                  by linarith [lt_of_le_of_ne hs20 (Ne.symm hm2.1)]⟩
              exact edgeA_ball_disjoint hene hb1 hb2 heq
        have hbd2 : s2 = 0 ∨ s2 = 1 := by
          by_contra hs2'
          push Not at hs2'
          have hlt0 : 0 < s2 := lt_of_le_of_ne hs20 (Ne.symm hs2'.1)
          have hlt1 : s2 < 1 := lt_of_le_of_ne hs21 hs2'.2
          rw [pentA_edge_eq f k1 hs10 hs11, pentA_edge_eq f k2 hs20 hs21] at heq
          split_ifs at heq with g1 g2
          · have hb2 : ![2 * s2 - 1] ∈ ball (0 : Fin 1 → ℝ) 1 := by
              rw [Metric.mem_ball, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            rcases hbd1 with rfl | rfl
            · rw [show edgeA (pentEdge f k1) ![2 * 0 - 1] = vertA (eEnd (pentEdge f k1)).1 from
                  edgeATilde_neg_one (pentEdge f k1) (by simp)] at heq
              exact edgeA_ball_ne_vertA (pentEdge f k2) hb2 _ heq.symm
            · rw [show edgeA (pentEdge f k1) ![2 * 1 - 1] = vertA (eEnd (pentEdge f k1)).2 from
                  edgeATilde_pos_one (pentEdge f k1) (by norm_num)] at heq
              exact edgeA_ball_ne_vertA (pentEdge f k2) hb2 _ heq.symm
          · have hb2 : ![1 - 2 * s2] ∈ ball (0 : Fin 1 → ℝ) 1 := by
              rw [Metric.mem_ball, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            rcases hbd1 with rfl | rfl
            · rw [show edgeA (pentEdge f k1) ![2 * 0 - 1] = vertA (eEnd (pentEdge f k1)).1 from
                  edgeATilde_neg_one (pentEdge f k1) (by simp)] at heq
              exact edgeA_ball_ne_vertA (pentEdge f k2) hb2 _ heq.symm
            · rw [show edgeA (pentEdge f k1) ![2 * 1 - 1] = vertA (eEnd (pentEdge f k1)).2 from
                  edgeATilde_pos_one (pentEdge f k1) (by norm_num)] at heq
              exact edgeA_ball_ne_vertA (pentEdge f k2) hb2 _ heq.symm
          · have hb2 : ![2 * s2 - 1] ∈ ball (0 : Fin 1 → ℝ) 1 := by
              rw [Metric.mem_ball, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            rcases hbd1 with rfl | rfl
            · rw [show edgeA (pentEdge f k1) ![1 - 2 * 0] = vertA (eEnd (pentEdge f k1)).2 from
                  edgeATilde_pos_one (pentEdge f k1) (by norm_num)] at heq
              exact edgeA_ball_ne_vertA (pentEdge f k2) hb2 _ heq.symm
            · rw [show edgeA (pentEdge f k1) ![1 - 2 * 1] = vertA (eEnd (pentEdge f k1)).1 from
                  edgeATilde_neg_one (pentEdge f k1) (by norm_num)] at heq
              exact edgeA_ball_ne_vertA (pentEdge f k2) hb2 _ heq.symm
          · have hb2 : ![1 - 2 * s2] ∈ ball (0 : Fin 1 → ℝ) 1 := by
              rw [Metric.mem_ball, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            rcases hbd1 with rfl | rfl
            · rw [show edgeA (pentEdge f k1) ![1 - 2 * 0] = vertA (eEnd (pentEdge f k1)).2 from
                  edgeATilde_pos_one (pentEdge f k1) (by norm_num)] at heq
              exact edgeA_ball_ne_vertA (pentEdge f k2) hb2 _ heq.symm
            · rw [show edgeA (pentEdge f k1) ![1 - 2 * 1] = vertA (eEnd (pentEdge f k1)).1 from
                  edgeATilde_neg_one (pentEdge f k1) (by norm_num)] at heq
              exact edgeA_ball_ne_vertA (pentEdge f k2) hb2 _ heq.symm
        rcases hbd1 with rfl | rfl <;> rcases hbd2 with rfl | rfl
        · simp only [segPt, sub_zero, one_smul, zero_smul, add_zero] at heq ⊢
          rw [pentA_qVert, pentA_qVert] at heq
          have hm := pentV_vOrb_injective f (vertA_injective heq)
          rw [hm]
        · simp only [segPt, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at heq ⊢
          rw [pentA_qVert, pentA_qVert] at heq
          have hm := pentV_vOrb_injective f (vertA_injective heq)
          rw [hm]
        · simp only [segPt, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero] at heq ⊢
          rw [pentA_qVert, pentA_qVert] at heq
          have hm := pentV_vOrb_injective f (vertA_injective heq)
          rw [hm]
        · simp only [segPt, sub_self, zero_smul, one_smul, zero_add] at heq ⊢
          rw [pentA_qVert, pentA_qVert] at heq
          have hm := pentV_vOrb_injective f (vertA_injective heq)
          rw [hm]

theorem A_covered_by_pentA (a : A) :
    ∃ (f : Fin 6) (p : Fin 2 → ℝ), p ∈ closedBall (0 : Fin 2 → ℝ) 1 ∧ pentA f p = a := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨hle, a1, a2, hne, ha1, ha2⟩ := x.2
  have hstar_mul (c : Fin 120) : g (invFin c) * g c = 1 := by
    rw [← g_star]
    simpa [g_normSq c] using Quaternion.star_mul_self (g c)
  have hmul_star (c : Fin 120) : g c * g (invFin c) = 1 := by
    rw [← g_star]
    simpa [g_normSq c] using Quaternion.self_mul_star (g c)
  have qInner_inv_left (c : Fin 120) (x0 y : Quat) :
      qInner (g (invFin c) * x0) y = qInner x0 (g c * y) := by
    conv_lhs => rw [show y = g (invFin c) * (g c * y) by rw [← mul_assoc, hstar_mul c, one_mul]]
    exact qInner_mul_left (g_mem_G (invFin c)) x0 (g c * y)
  let x' : Quat := g (invFin a1) * e4ToQuat x.1
  let b : Fin 120 := mulFin (invFin a1) a2
  have hre : x'.re = phiVal ^ 2 := by
    rw [← qInner_one]
    dsimp [x']
    rw [qInner_inv_left a1 (e4ToQuat x.1) 1, mul_one]
    exact ha1
  have hle' (c : Fin 120) : qInner x' (g c) ≤ phiVal ^ 2 := by
    dsimp [x']
    rw [qInner_inv_left a1 (e4ToQuat x.1) (g c), g_mul]
    exact hle (mulFin a1 c)
  have hb_eq : qInner x' (g b) = phiVal ^ 2 := by
    dsimp [x', b]
    rw [qInner_inv_left a1 (e4ToQuat x.1) (g (mulFin (invFin a1) a2))]
    rw [← g_mul, ← mul_assoc, hmul_star a1, one_mul]
    exact ha2
  have hb_ne : b ≠ 0 := by
    intro h0
    apply hne
    have hg : g b = 1 := by rw [h0, g_one]
    dsimp [b] at hg
    rw [← g_mul] at hg
    have hmul := congrArg (fun z => g a1 * z) hg
    simp only [mul_one, ← mul_assoc, hmul_star a1, one_mul] at hmul
    exact g_injective hmul.symm
  let u : Fin 3 → ℝ := ![x'.imI, x'.imJ, x'.imK]
  have himDot (q : Quat) : qInner x' q = x'.re * q.re + imDot u q := by
    rw [qInner, imDot, Fin.sum_univ_three]
    change x'.re * q.re + x'.imI * q.imI + x'.imJ * q.imJ + x'.imK * q.imK =
      x'.re * q.re + (x'.imI * q.imI + x'.imJ * q.imJ + x'.imK * q.imK)
    ring
  have hu : ∀ q ∈ N12, imDot u q ≤ 1 / 2 := by
    intro q hq
    obtain ⟨hqG, hqre⟩ := mem_N12_iff.mp hq
    obtain ⟨c, rfl⟩ := mem_G_iff.mp hqG
    have hqc := hle' c
    rw [himDot, hre, hqre] at hqc
    nlinarith [phiVal_sq]
  have hgb_mem : g b ∈ N12 := by
    by_contra hnot
    have hlt := nonneighbor_strict u hu (g_mem_G b) (fun h => hb_ne (g_injective (by simpa [g_one] using h))) hnot
    rw [himDot, hre] at hb_eq
    linarith [hb_eq, hlt]
  have hb_ind : b ∈ neighborIndices := by
    obtain ⟨c, hc, hgc⟩ := Finset.mem_map.mp hgb_mem
    rwa [g_injective hgc] at hc
  obtain ⟨f, hf | hf⟩ := neighborIndices_to_repF b hb_ind
  · have hb_F : qInner x' (g (repF f)) = phiVal ^ 2 := by rwa [← hf]
    obtain ⟨p, hp, hPhi⟩ := Phi_surjOn_pentagon f x' (by simpa [qInner_one] using hre) hb_F hle'
    refine ⟨f, p, hp, ?_⟩
    rw [pentA_apply_mem f hp]
    exact Quotient.sound ⟨indexEquiv (invFin a1), Subtype.ext (by
      change quatToE4 (g (invFin a1) * e4ToQuat x.1) = (PhiATilde f p hp).1
      dsimp only [PhiATilde, PhiE4]
      rw [hPhi])⟩
  · let y' : Quat := g (repF f) * x'
    have hy_one : qInner y' 1 = phiVal ^ 2 := by
      dsimp [y']
      have h1 : (1 : Quat) = g (repF f) * g (invFin (repF f)) := (hmul_star (repF f)).symm
      rw [h1, qInner_mul_left (g_mem_G (repF f)), ← hf]
      exact hb_eq
    have hy_F : qInner y' (g (repF f)) = phiVal ^ 2 := by
      dsimp [y']
      have hrf : g (repF f) = g (repF f) * (1 : Quat) := (mul_one _).symm
      conv_lhs => arg 2; rw [hrf]
      rw [qInner_mul_left (g_mem_G (repF f)), qInner_one]
      exact hre
    have hy_le (c : Fin 120) : qInner y' (g c) ≤ phiVal ^ 2 := by
      dsimp [y']
      have hc : g c = g (repF f) * (g (invFin (repF f)) * g c) := by
        rw [← mul_assoc, hmul_star (repF f), one_mul]
      conv_lhs => rw [hc]
      rw [qInner_mul_left (g_mem_G (repF f)), g_mul]
      exact hle' (mulFin (invFin (repF f)) c)
    obtain ⟨p, hp, hPhi⟩ := Phi_surjOn_pentagon f y' hy_one hy_F hy_le
    refine ⟨f, p, hp, ?_⟩
    rw [pentA_apply_mem f hp]
    let d : Fin 120 := mulFin (repF f) (invFin a1)
    have hd : g d * e4ToQuat x.1 = y' := by
      dsimp [d, y', x']; rw [← g_mul, mul_assoc]
    exact Quotient.sound ⟨indexEquiv d, Subtype.ext (by
      change quatToE4 (g d * e4ToQuat x.1) = (PhiATilde f p hp).1
      dsimp only [PhiATilde, PhiE4]
      rw [hd, hPhi])⟩

/-! ## Homeomorphisms and `CWComplex.mkFinite` on `X` -/

noncomputable def edgeHomeo (e : Fin 10) :
    closedBall (0 : Fin 1 → ℝ) 1 ≃ₜ (edgeA e '' closedBall (0 : Fin 1 → ℝ) 1) :=
  let eqv : closedBall (0 : Fin 1 → ℝ) 1 ≃ (edgeA e '' closedBall (0 : Fin 1 → ℝ) 1) :=
    Equiv.Set.imageOfInjOn (edgeA e) (closedBall (0 : Fin 1 → ℝ) 1) (edgeA_injOn_closedBall e)
  haveI : CompactSpace (closedBall (0 : Fin 1 → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  Continuous.homeoOfEquivCompactToT2 (f := eqv)
    ((edgeA e).continuous.comp continuous_subtype_val |>.subtype_mk _)

noncomputable def pentHomeo (f : Fin 6) :
    closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ (pentA f '' closedBall (0 : Fin 2 → ℝ) 1) :=
  let eqv : closedBall (0 : Fin 2 → ℝ) 1 ≃ (pentA f '' closedBall (0 : Fin 2 → ℝ) 1) :=
    Equiv.Set.imageOfInjOn (pentA f) (closedBall (0 : Fin 2 → ℝ) 1) (pentA_injOn_closedBall f)
  haveI : CompactSpace (closedBall (0 : Fin 2 → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  Continuous.homeoOfEquivCompactToT2 (f := eqv)
    ((pentA f).continuous.comp continuous_subtype_val |>.subtype_mk _)

open Classical in
noncomputable def partialEquivOfInjOnClosedBall {n : ℕ} (f : C(Fin n → ℝ, X))
    (hinj : Set.InjOn f (closedBall (0 : Fin n → ℝ) 1)) : PartialEquiv (Fin n → ℝ) X :=
  let eqv : closedBall (0 : Fin n → ℝ) 1 ≃ (f '' closedBall (0 : Fin n → ℝ) 1) :=
    Equiv.Set.imageOfInjOn f (closedBall (0 : Fin n → ℝ) 1) hinj
  have : CompactSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let h : closedBall (0 : Fin n → ℝ) 1 ≃ₜ (f '' closedBall (0 : Fin n → ℝ) 1) :=
    Continuous.homeoOfEquivCompactToT2 (f := eqv)
      (f.continuous.comp continuous_subtype_val |>.subtype_mk _)
  { toFun := f
    invFun := fun x => if hx : x ∈ f '' closedBall (0 : Fin n → ℝ) 1 then (h.symm ⟨x, hx⟩).1 else 0
    source := ball (0 : Fin n → ℝ) 1
    target := f '' ball (0 : Fin n → ℝ) 1
    map_source' := fun _ ht => Set.mem_image_of_mem f ht
    map_target' := by
      rintro x ⟨t, ht, rfl⟩
      have hcb : f t ∈ f '' closedBall (0 : Fin n → ℝ) 1 :=
        ⟨t, Metric.ball_subset_closedBall ht, rfl⟩
      rw [dif_pos hcb]
      have hinv : (h.symm ⟨f t, hcb⟩).1 = t :=
        congrArg Subtype.val (h.left_inv ⟨t, Metric.ball_subset_closedBall ht⟩)
      rw [hinv]
      exact ht
    left_inv' := by
      intro t ht
      have hcb : f t ∈ f '' closedBall (0 : Fin n → ℝ) 1 :=
        ⟨t, Metric.ball_subset_closedBall ht, rfl⟩
      rw [dif_pos hcb]
      exact congrArg Subtype.val (h.left_inv ⟨t, Metric.ball_subset_closedBall ht⟩)
    right_inv' := by
      rintro x ⟨t, ht, rfl⟩
      have hcb : f t ∈ f '' closedBall (0 : Fin n → ℝ) 1 :=
        ⟨t, Metric.ball_subset_closedBall ht, rfl⟩
      rw [dif_pos hcb]
      exact congrArg Subtype.val (h.right_inv ⟨f t, hcb⟩) }

open Classical in
lemma partialEquivOfInjOnClosedBall_continuousOn_symm {n : ℕ} (f : C(Fin n → ℝ, X))
    (hinj : Set.InjOn f (closedBall (0 : Fin n → ℝ) 1)) :
    ContinuousOn (partialEquivOfInjOnClosedBall f hinj).symm (partialEquivOfInjOnClosedBall f hinj).target := by
  rw [continuousOn_iff_continuous_domRestrict]
  let eqv : closedBall (0 : Fin n → ℝ) 1 ≃ (f '' closedBall (0 : Fin n → ℝ) 1) :=
    Equiv.Set.imageOfInjOn f (closedBall (0 : Fin n → ℝ) 1) hinj
  have : CompactSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let h : closedBall (0 : Fin n → ℝ) 1 ≃ₜ (f '' closedBall (0 : Fin n → ℝ) 1) :=
    Continuous.homeoOfEquivCompactToT2 (f := eqv)
      (f.continuous.comp continuous_subtype_val |>.subtype_mk _)
  have hsub : (partialEquivOfInjOnClosedBall f hinj).target.domRestrict
      (partialEquivOfInjOnClosedBall f hinj).symm =
      fun x => (h.symm ⟨x.1, Set.image_mono Metric.ball_subset_closedBall x.2⟩).1 := by
    ext x i
    change (if hx : x.1 ∈ f '' closedBall (0 : Fin n → ℝ) 1 then (h.symm ⟨x.1, hx⟩).1 else 0) i = _
    rw [dif_pos (Set.image_mono Metric.ball_subset_closedBall x.2)]
  rw [hsub]
  exact continuous_subtype_val.comp (h.symm.continuous.comp (continuous_subtype_val.subtype_mk _))

lemma inlX_injective : Function.Injective inlX := by
  intro a1 a2 h
  exact Quotient.exact h

lemma coneX_injective_lt1 {b1 b2 : A1} {s1 s2 : I} (hs1 : s1.1 < 1)
    (heq : coneX (b1, s1) = coneX (b2, s2)) : s1 = s2 ∧ b1 = b2 := by
  have hrel := Quotient.exact heq
  rcases hrel with ⟨h1, _⟩ | ⟨hs, hb⟩
  · exfalso; exact hs1.ne h1
  · exact ⟨hs, hb⟩

noncomputable def coneEdgeMap (u : Fin 5) : C(Fin 1 → ℝ, X) :=
  ⟨fun t => coneX (⟨vertA u, vertA_mem_A1 u⟩,
      ⟨(clampR (t 0) + 1) / 2, by have := clampR_bounds (t 0); constructor <;> linarith⟩),
    coneX.continuous.comp (continuous_const.prodMk (Continuous.subtype_mk
      (((continuous_clampR.comp (continuous_apply 0)).add continuous_const).div_const 2) _))⟩

lemma coneEdgeMap_injOn (u : Fin 5) : Set.InjOn (coneEdgeMap u) (closedBall (0 : Fin 1 → ℝ) 1) := by
  intro t1 ht1 t2 ht2 heq
  have hh := congrArg (fun x => (heightX x).1) heq
  change (clampR (t1 0) + 1) / 2 = (clampR (t2 0) + 1) / 2 at hh
  rw [Metric.mem_closedBall, dist_zero_fin1_eq] at ht1 ht2
  have hc1 := abs_le.mp ht1
  have hc2 := abs_le.mp ht2
  rw [clampR_eq_self hc1.1 hc1.2, clampR_eq_self hc2.1 hc2.2] at hh
  have ht0 : t1 0 = t2 0 := by linarith
  ext i; fin_cases i; exact ht0

private noncomputable def coneCellA1 (e : Fin 10) (p : Fin 2 → ℝ) : A1 :=
  ⟨edgeA e ![clampR (p 0)],
    Set.mem_iUnion.mpr ⟨e, ![clampR (p 0)], by
      rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
      exact abs_le.mpr (clampR_bounds (p 0)), rfl⟩⟩

private lemma continuous_coneCellA1 (e : Fin 10) : Continuous (coneCellA1 e) := by
  refine Continuous.subtype_mk ?_ _
  have heq : (fun p : Fin 2 → ℝ => (![clampR (p 0)] : Fin 1 → ℝ)) = fun p _ => clampR (p 0) := by
    ext p i; fin_cases i; rfl
  exact (edgeA e).continuous.comp (by rw [heq]; exact continuous_pi fun _ => continuous_clampR.comp (continuous_apply 0))

private noncomputable def coneCellS (p : Fin 2 → ℝ) : I :=
  ⟨(clampR (p 1) + 1) / 2, by have := clampR_bounds (p 1); constructor <;> linarith⟩

private lemma continuous_coneCellS : Continuous coneCellS :=
  Continuous.subtype_mk
    (((continuous_clampR.comp (continuous_apply 1)).add continuous_const).div_const 2) _

noncomputable def coneCellMap (e : Fin 10) : C(Fin 2 → ℝ, X) :=
  ⟨fun p => coneX (coneCellA1 e p, coneCellS p),
    coneX.continuous.comp ((continuous_coneCellA1 e).prodMk continuous_coneCellS)⟩

lemma coneCellMap_ball_mem {e : Fin 10} {x : X} (hx : x ∈ coneCellMap e '' ball (0 : Fin 2 → ℝ) 1) :
    x ∈ U_lt1 ∧ projA ⟨x, by
      rcases hx with ⟨p, hp, rfl⟩
      rw [Metric.mem_ball, dist_zero_fin2_eq] at hp
      have h1 := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hp)
      change (clampR (p 1) + 1) / 2 < 1
      rw [clampR_eq_self h1.1.le h1.2.le]; linarith⟩ ∈ edgeA e '' closedBall (0 : Fin 1 → ℝ) 1 := by
  rcases hx with ⟨p, hp, rfl⟩
  rw [Metric.mem_ball, dist_zero_fin2_eq] at hp
  have h1 := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hp)
  have hs : (coneCellS p).1 < 1 := by
    change (clampR (p 1) + 1) / 2 < 1
    rw [clampR_eq_self h1.1.le h1.2.le]; linarith
  refine ⟨hs, ![clampR (p 0)], ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
    exact abs_le.mpr (clampR_bounds (p 0))
  · exact (projA_coneX (b := coneCellA1 e p) (s := coneCellS p) hs).symm

open Classical in
noncomputable def coneCellPartialEquiv (e : Fin 10) : PartialEquiv (Fin 2 → ℝ) X where
  toFun := coneCellMap e
  invFun := fun x =>
    if hx : x ∈ coneCellMap e '' ball (0 : Fin 2 → ℝ) 1 then
      ![((edgeHomeo e).symm ⟨projA ⟨x, (coneCellMap_ball_mem hx).1⟩, (coneCellMap_ball_mem hx).2⟩).1 0,
        2 * (heightX x).1 - 1]
    else 0
  source := ball (0 : Fin 2 → ℝ) 1
  target := coneCellMap e '' ball (0 : Fin 2 → ℝ) 1
  map_source' := fun _ hp => Set.mem_image_of_mem (coneCellMap e) hp
  map_target' := by
    rintro x ⟨p, hp, rfl⟩
    have hx : coneCellMap e p ∈ coneCellMap e '' ball (0 : Fin 2 → ℝ) 1 := ⟨p, hp, rfl⟩
    change (if hx : coneCellMap e p ∈ coneCellMap e '' ball (0 : Fin 2 → ℝ) 1 then _ else 0) ∈ _
    rw [dif_pos hx]
    rw [Metric.mem_ball, dist_zero_fin2_eq] at hp ⊢
    have h0 := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hp)
    have h1 := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hp)
    have hc0 : clampR (p 0) = p 0 := clampR_eq_self h0.1.le h0.2.le
    have hc1 : clampR (p 1) = p 1 := clampR_eq_self h1.1.le h1.2.le
    have hproj : projA ⟨coneCellMap e p, (coneCellMap_ball_mem hx).1⟩ = edgeA e ![p 0] := by
      have hs := (coneCellMap_ball_mem hx).1
      change projA ⟨coneX (coneCellA1 e p, coneCellS p), hs⟩ = edgeA e ![p 0]
      rw [projA_coneX (b := coneCellA1 e p) (s := coneCellS p) hs]; simp [coneCellA1, hc0]
    have htcb : ![p 0] ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
      exact abs_le.mpr ⟨h0.1.le, h0.2.le⟩
    have heinv : ((edgeHomeo e).symm ⟨projA ⟨coneCellMap e p, (coneCellMap_ball_mem hx).1⟩,
        (coneCellMap_ball_mem hx).2⟩).1 = ![p 0] := by
      have heq : (⟨projA ⟨coneCellMap e p, (coneCellMap_ball_mem hx).1⟩, (coneCellMap_ball_mem hx).2⟩ :
          edgeA e '' closedBall 0 1) = edgeHomeo e ⟨![p 0], htcb⟩ := Subtype.ext hproj
      exact congrArg Subtype.val ((congrArg (edgeHomeo e).symm heq).trans ((edgeHomeo e).left_inv ⟨![p 0], htcb⟩))
    have hht : (heightX (coneCellMap e p)).1 = (p 1 + 1) / 2 := by
      change (clampR (p 1) + 1) / 2 = (p 1 + 1) / 2; rw [hc1]
    rw [heinv, hht]
    simp only [Matrix.cons_val_zero, show 2 * ((p 1 + 1) / 2) - 1 = p 1 by ring]
    exact max_lt (abs_lt.mpr h0) (abs_lt.mpr h1)
  left_inv' := by
    intro p hp
    have hx : coneCellMap e p ∈ coneCellMap e '' ball (0 : Fin 2 → ℝ) 1 := ⟨p, hp, rfl⟩
    change (if hx : coneCellMap e p ∈ coneCellMap e '' ball (0 : Fin 2 → ℝ) 1 then _ else 0) = p
    rw [dif_pos hx]
    rw [Metric.mem_ball, dist_zero_fin2_eq] at hp
    have h0 := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hp)
    have h1 := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hp)
    have hc0 : clampR (p 0) = p 0 := clampR_eq_self h0.1.le h0.2.le
    have hc1 : clampR (p 1) = p 1 := clampR_eq_self h1.1.le h1.2.le
    have hproj : projA ⟨coneCellMap e p, (coneCellMap_ball_mem hx).1⟩ = edgeA e ![p 0] := by
      have hs := (coneCellMap_ball_mem hx).1
      change projA ⟨coneX (coneCellA1 e p, coneCellS p), hs⟩ = edgeA e ![p 0]
      rw [projA_coneX (b := coneCellA1 e p) (s := coneCellS p) hs]; simp [coneCellA1, hc0]
    have htcb : ![p 0] ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
      exact abs_le.mpr ⟨h0.1.le, h0.2.le⟩
    have heinv : ((edgeHomeo e).symm ⟨projA ⟨coneCellMap e p, (coneCellMap_ball_mem hx).1⟩,
        (coneCellMap_ball_mem hx).2⟩).1 = ![p 0] := by
      have heq : (⟨projA ⟨coneCellMap e p, (coneCellMap_ball_mem hx).1⟩, (coneCellMap_ball_mem hx).2⟩ :
          edgeA e '' closedBall 0 1) = edgeHomeo e ⟨![p 0], htcb⟩ := Subtype.ext hproj
      exact congrArg Subtype.val ((congrArg (edgeHomeo e).symm heq).trans ((edgeHomeo e).left_inv ⟨![p 0], htcb⟩))
    have hht : (heightX (coneCellMap e p)).1 = (p 1 + 1) / 2 := by
      change (clampR (p 1) + 1) / 2 = (p 1 + 1) / 2; rw [hc1]
    rw [heinv, hht]
    ext i; fin_cases i
    · simp
    · simp; ring
  right_inv' := by
    rintro x ⟨p, hp, rfl⟩
    have hx : coneCellMap e p ∈ coneCellMap e '' ball (0 : Fin 2 → ℝ) 1 := ⟨p, hp, rfl⟩
    change coneCellMap e (if hx : coneCellMap e p ∈ coneCellMap e '' ball (0 : Fin 2 → ℝ) 1 then _ else 0) = _
    rw [dif_pos hx]
    rw [Metric.mem_ball, dist_zero_fin2_eq] at hp
    have h0 := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hp)
    have h1 := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hp)
    have hc0 : clampR (p 0) = p 0 := clampR_eq_self h0.1.le h0.2.le
    have hc1 : clampR (p 1) = p 1 := clampR_eq_self h1.1.le h1.2.le
    have hproj : projA ⟨coneCellMap e p, (coneCellMap_ball_mem hx).1⟩ = edgeA e ![p 0] := by
      have hs := (coneCellMap_ball_mem hx).1
      change projA ⟨coneX (coneCellA1 e p, coneCellS p), hs⟩ = edgeA e ![p 0]
      rw [projA_coneX (b := coneCellA1 e p) (s := coneCellS p) hs]; simp [coneCellA1, hc0]
    have htcb : ![p 0] ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
      exact abs_le.mpr ⟨h0.1.le, h0.2.le⟩
    have heinv : ((edgeHomeo e).symm ⟨projA ⟨coneCellMap e p, (coneCellMap_ball_mem hx).1⟩,
        (coneCellMap_ball_mem hx).2⟩).1 = ![p 0] := by
      have heq : (⟨projA ⟨coneCellMap e p, (coneCellMap_ball_mem hx).1⟩, (coneCellMap_ball_mem hx).2⟩ :
          edgeA e '' closedBall 0 1) = edgeHomeo e ⟨![p 0], htcb⟩ := Subtype.ext hproj
      exact congrArg Subtype.val ((congrArg (edgeHomeo e).symm heq).trans ((edgeHomeo e).left_inv ⟨![p 0], htcb⟩))
    have hht : (heightX (coneCellMap e p)).1 = (p 1 + 1) / 2 := by
      change (clampR (p 1) + 1) / 2 = (p 1 + 1) / 2; rw [hc1]
    rw [heinv, hht]
    change coneCellMap e ![p 0, 2 * ((p 1 + 1) / 2) - 1] = coneCellMap e p
    rw [show 2 * ((p 1 + 1) / 2) - 1 = p 1 by ring]
    exact congrArg (coneCellMap e) (by ext i; fin_cases i <;> rfl)

open Classical in
lemma coneCellPartialEquiv_continuousOn_symm (e : Fin 10) :
    ContinuousOn (coneCellPartialEquiv e).symm (coneCellPartialEquiv e).target := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hpU : ∀ x : (coneCellPartialEquiv e).target, x.1 ∈ U_lt1 := fun x => (coneCellMap_ball_mem x.2).1
  have hpE : ∀ x : (coneCellPartialEquiv e).target,
      projA ⟨x.1, hpU x⟩ ∈ edgeA e '' closedBall (0 : Fin 1 → ℝ) 1 := fun x => (coneCellMap_ball_mem x.2).2
  have hsub : (coneCellPartialEquiv e).target.domRestrict (coneCellPartialEquiv e).symm =
      fun x => ![((edgeHomeo e).symm ⟨projA ⟨x.1, hpU x⟩, hpE x⟩).1 0, 2 * (heightX x.1).1 - 1] := by
    ext x i
    dsimp [Set.domRestrict, coneCellPartialEquiv]
    have hx : x.1 ∈ coneCellMap e '' ball (0 : Fin 2 → ℝ) 1 := x.2
    rw [dif_pos hx]
  rw [hsub]
  refine continuous_pi fun i => ?_
  fin_cases i
  · dsimp
    exact (continuous_apply 0).comp (continuous_subtype_val.comp ((edgeHomeo e).symm.continuous.comp
      ((projA.continuous.comp (continuous_subtype_val.subtype_mk hpU)).subtype_mk hpE)))
  · dsimp
    exact (continuous_const.mul (continuous_subtype_val.comp (heightX.continuous.comp continuous_subtype_val))).sub
      continuous_const

def xCell (n : ℕ) : Type :=
  match n with
  | 0 => Fin 6
  | 1 => Fin 15
  | 2 => Fin 16
  | _ + 3 => PEmpty

noncomputable def xMap (n : ℕ) (i : xCell n) : PartialEquiv (Fin n → ℝ) X :=
  match n with
  | 0 =>
    let p0 : X := if h : i.1 < 5 then inlX (vertA ⟨i.1, h⟩) else apex
    { toFun := fun _ => p0
      invFun := fun _ => 0
      source := ball (0 : Fin 0 → ℝ) 1
      target := (fun _ => p0) '' ball (0 : Fin 0 → ℝ) 1
      map_source' := fun t ht => ⟨t, ht, rfl⟩
      map_target' := fun _ _ => by rw [Metric.mem_ball, dist_self]; exact zero_lt_one
      left_inv' := fun t _ => Subsingleton.elim 0 t
      right_inv' := fun x ⟨_, _, hx⟩ => hx }
  | 1 =>
    if h : i.1 < 10 then
      partialEquivOfInjOnClosedBall (inlX.comp (edgeA ⟨i.1, h⟩))
        (fun _ ht1 _ ht2 heq => edgeA_injOn_closedBall ⟨i.1, h⟩ ht1 ht2 (inlX_injective heq))
    else
      partialEquivOfInjOnClosedBall (coneEdgeMap ⟨i.1 - 10, by omega⟩) (coneEdgeMap_injOn _)
  | 2 =>
    if h : i.1 < 6 then
      partialEquivOfInjOnClosedBall (inlX.comp (pentA ⟨i.1, h⟩))
        (fun _ ht1 _ ht2 heq => pentA_injOn_closedBall ⟨i.1, h⟩ ht1 ht2 (inlX_injective heq))
    else
      coneCellPartialEquiv ⟨i.1 - 6, by omega⟩
  | _ + 3 => PEmpty.elim i

lemma xMap_eventually_isEmpty : ∀ᶠ n in Filter.atTop, IsEmpty (xCell n) :=
  Filter.eventually_atTop.mpr ⟨3, fun n hn => by
    match n with
    | n + 3 => exact inferInstanceAs (IsEmpty PEmpty)
    | 0 | 1 | 2 => omega⟩

lemma xMap_finite_cell (n : ℕ) : Finite (xCell n) := by
  match n with
  | 0 => exact inferInstanceAs (Finite (Fin 6))
  | 1 => exact inferInstanceAs (Finite (Fin 15))
  | 2 => exact inferInstanceAs (Finite (Fin 16))
  | _ + 3 => exact inferInstanceAs (Finite PEmpty)

lemma xMap_source (n : ℕ) (i : xCell n) : (xMap n i).source = ball 0 1 := by
  match n with
  | 0 => rfl
  | 1 => dsimp [xMap]; split_ifs <;> rfl
  | 2 => dsimp [xMap]; split_ifs <;> rfl
  | _ + 3 => exact PEmpty.elim i

lemma xMap_continuousOn (n : ℕ) (i : xCell n) : ContinuousOn (xMap n i) (closedBall 0 1) := by
  match n with
  | 0 => exact continuousOn_const
  | 1 =>
    dsimp [xMap]; split_ifs
    · exact (inlX.continuous.comp (edgeA _).continuous).continuousOn
    · exact (coneEdgeMap _).continuous.continuousOn
  | 2 =>
    dsimp [xMap]; split_ifs
    · exact (inlX.continuous.comp (pentA _).continuous).continuousOn
    · exact (coneCellMap _).continuous.continuousOn
  | _ + 3 => exact PEmpty.elim i

lemma xMap_continuousOn_symm (n : ℕ) (i : xCell n) : ContinuousOn (xMap n i).symm (xMap n i).target := by
  match n with
  | 0 => exact continuousOn_const
  | 1 =>
    dsimp [xMap]; split_ifs
    · exact partialEquivOfInjOnClosedBall_continuousOn_symm _ _
    · exact partialEquivOfInjOnClosedBall_continuousOn_symm _ _
  | 2 =>
    dsimp [xMap]; split_ifs
    · exact partialEquivOfInjOnClosedBall_continuousOn_symm _ _
    · exact coneCellPartialEquiv_continuousOn_symm _
  | _ + 3 => exact PEmpty.elim i

private lemma cone_mem_not_zero_lt_one_zero {x : X} (hx : x ∈ Set.range inlX) (h0 : 0 < (heightX x).1) : False := by
  rcases hx with ⟨a, rfl⟩
  change (0 : ℝ) < 0 at h0
  linarith

private lemma mem_coneEdge_open_props {u : Fin 5} {x : X}
    (hx : x ∈ coneEdgeMap u '' ball (0 : Fin 1 → ℝ) 1) :
    0 < (heightX x).1 ∧ (heightX x).1 < 1 ∧
      ∀ hs : x ∈ U_lt1, projA ⟨x, hs⟩ = vertA u := by
  rcases hx with ⟨t, ht, rfl⟩
  rw [Metric.mem_ball, dist_zero_fin1_eq] at ht
  have h1 := abs_lt.mp ht
  have hc : clampR (t 0) = t 0 := clampR_eq_self h1.1.le h1.2.le
  have hh0 : 0 < (heightX (coneEdgeMap u t)).1 := by
    change 0 < (clampR (t 0) + 1) / 2; rw [hc]; linarith
  have hh1 : (heightX (coneEdgeMap u t)).1 < 1 := by
    change (clampR (t 0) + 1) / 2 < 1; rw [hc]; linarith
  refine ⟨hh0, hh1, fun hs => ?_⟩
  exact projA_coneX (b := ⟨vertA u, vertA_mem_A1 u⟩) hs

private lemma mem_coneCell_open_props {e : Fin 10} {x : X}
    (hx : x ∈ coneCellMap e '' ball (0 : Fin 2 → ℝ) 1) :
    0 < (heightX x).1 ∧ (heightX x).1 < 1 ∧
      ∀ hs : x ∈ U_lt1, ∃ t ∈ ball (0 : Fin 1 → ℝ) 1, projA ⟨x, hs⟩ = edgeA e t := by
  rcases hx with ⟨p, hp, rfl⟩
  rw [Metric.mem_ball, dist_zero_fin2_eq] at hp
  have h0 := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hp)
  have h1 := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hp)
  have hc0 : clampR (p 0) = p 0 := clampR_eq_self h0.1.le h0.2.le
  have hc1 : clampR (p 1) = p 1 := clampR_eq_self h1.1.le h1.2.le
  have hh0 : 0 < (heightX (coneCellMap e p)).1 := by
    change 0 < (clampR (p 1) + 1) / 2; rw [hc1]; linarith
  have hh1 : (heightX (coneCellMap e p)).1 < 1 := by
    change (clampR (p 1) + 1) / 2 < 1; rw [hc1]; linarith
  refine ⟨hh0, hh1, fun hs => ⟨![p 0], ?_, ?_⟩⟩
  · rw [Metric.mem_ball, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]; exact abs_lt.mpr h0
  · change projA ⟨coneX (coneCellA1 e p, coneCellS p), hs⟩ = edgeA e ![p 0]
    rw [projA_coneX (b := coneCellA1 e p) (s := coneCellS p) hs]; simp [coneCellA1, hc0]

lemma xMap_pairwiseDisjoint' :
    (Set.univ : Set (Σ n, xCell n)).PairwiseDisjoint (fun ni => xMap ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨n1, i1⟩ _ ⟨n2, i2⟩ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  match n1, n2 with
  | n1 + 3, _ => exact PEmpty.elim i1
  | _, n2 + 3 => exact PEmpty.elim i2
  | 0, 0 =>
    dsimp [xMap] at hx1 hx2
    by_cases h1 : i1.1 < 5 <;> by_cases h2 : i2.1 < 5
    · rw [dif_pos h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩
      dsimp only at h
      have hu := vertA_injective (inlX_injective h.symm)
      have hval := congrArg Fin.val hu
      dsimp at hval
      dsimp [xCell] at i1 i2
      exact hne (congrArg (Sigma.mk 0) (Fin.ext hval))
    · rw [dif_pos h1] at hx1; rw [dif_neg h2] at hx2
      rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩
      dsimp only at h
      have h0 : (heightX apex).1 = 1 := rfl
      rw [h] at h0
      have hz : (heightX (inlX (vertA ⟨i1.1, h1⟩))).1 = 0 := rfl
      linarith
    · rw [dif_neg h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩
      dsimp only at h
      have h0 : (heightX apex).1 = 1 := rfl
      rw [← h] at h0
      have hz : (heightX (inlX (vertA ⟨i2.1, h2⟩))).1 = 0 := rfl
      linarith
    · apply hne; congr 1; exact Fin.ext (by dsimp [xCell] at i1 i2; omega)
  | 0, 1 =>
    dsimp [xMap] at hx1 hx2
    by_cases h1 : i1.1 < 5 <;> by_cases h2 : i2.1 < 10
    · rw [dif_pos h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨t, ht, heq⟩
      exact edgeA_ball_ne_vertA _ ht _ (inlX_injective heq)
    · rw [dif_pos h1] at hx1; rw [dif_neg h2] at hx2
      rcases hx1 with ⟨_, _, rfl⟩
      exact cone_mem_not_zero_lt_one_zero (Set.mem_range_self _) (mem_coneEdge_open_props hx2).1
    · rw [dif_neg h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨t, _, heq⟩
      dsimp [partialEquivOfInjOnClosedBall] at heq
      have h1' : (heightX apex).1 = 1 := rfl
      rw [← heq] at h1'
      have hz : (heightX (inlX (edgeA ⟨i2.1, h2⟩ t))).1 = 0 := rfl
      linarith
    · rw [dif_neg h1] at hx1; rw [dif_neg h2] at hx2
      rcases hx1 with ⟨_, _, rfl⟩
      have h1' : (heightX apex).1 = 1 := rfl
      linarith [(mem_coneEdge_open_props hx2).2.1]
  | 1, 0 =>
    dsimp [xMap] at hx1 hx2
    by_cases h1 : i1.1 < 10 <;> by_cases h2 : i2.1 < 5
    · rw [dif_pos h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx2 with ⟨_, _, rfl⟩; rcases hx1 with ⟨t, ht, heq⟩
      exact edgeA_ball_ne_vertA _ ht _ (inlX_injective heq)
    · rw [dif_pos h1] at hx1; rw [dif_neg h2] at hx2
      rcases hx2 with ⟨_, _, rfl⟩; rcases hx1 with ⟨t, _, heq⟩
      dsimp [partialEquivOfInjOnClosedBall] at heq
      have h1' : (heightX apex).1 = 1 := rfl
      rw [← heq] at h1'
      have hz : (heightX (inlX (edgeA ⟨i1.1, h1⟩ t))).1 = 0 := rfl
      linarith
    · rw [dif_neg h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx2 with ⟨_, _, rfl⟩
      exact cone_mem_not_zero_lt_one_zero (Set.mem_range_self _) (mem_coneEdge_open_props hx1).1
    · rw [dif_neg h1] at hx1; rw [dif_neg h2] at hx2
      rcases hx2 with ⟨_, _, rfl⟩
      have h1' : (heightX apex).1 = 1 := rfl
      linarith [(mem_coneEdge_open_props hx1).2.1]
  | 0, 2 =>
    dsimp [xMap] at hx1 hx2
    by_cases h1 : i1.1 < 5 <;> by_cases h2 : i2.1 < 6
    · rw [dif_pos h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨p, hp, heq⟩
      exact pentA_ball_ne_A1 hp (vertA_mem_A1 _) (inlX_injective heq)
    · rw [dif_pos h1] at hx1; rw [dif_neg h2] at hx2
      rcases hx1 with ⟨_, _, rfl⟩
      exact cone_mem_not_zero_lt_one_zero (Set.mem_range_self _) (mem_coneCell_open_props hx2).1
    · rw [dif_neg h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨p, _, heq⟩
      dsimp [partialEquivOfInjOnClosedBall] at heq
      have h1' : (heightX apex).1 = 1 := rfl
      rw [← heq] at h1'
      have hz : (heightX (inlX (pentA ⟨i2.1, h2⟩ p))).1 = 0 := rfl
      linarith
    · rw [dif_neg h1] at hx1; rw [dif_neg h2] at hx2
      rcases hx1 with ⟨_, _, rfl⟩
      have h1' : (heightX apex).1 = 1 := rfl
      linarith [(mem_coneCell_open_props hx2).2.1]
  | 2, 0 =>
    dsimp [xMap] at hx1 hx2
    by_cases h1 : i1.1 < 6 <;> by_cases h2 : i2.1 < 5
    · rw [dif_pos h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx2 with ⟨_, _, rfl⟩; rcases hx1 with ⟨p, hp, heq⟩
      exact pentA_ball_ne_A1 hp (vertA_mem_A1 _) (inlX_injective heq)
    · rw [dif_pos h1] at hx1; rw [dif_neg h2] at hx2
      rcases hx2 with ⟨_, _, rfl⟩; rcases hx1 with ⟨p, _, heq⟩
      dsimp [partialEquivOfInjOnClosedBall] at heq
      have h1' : (heightX apex).1 = 1 := rfl
      rw [← heq] at h1'
      have hz : (heightX (inlX (pentA ⟨i1.1, h1⟩ p))).1 = 0 := rfl
      linarith
    · rw [dif_neg h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx2 with ⟨_, _, rfl⟩
      exact cone_mem_not_zero_lt_one_zero (Set.mem_range_self _) (mem_coneCell_open_props hx1).1
    · rw [dif_neg h1] at hx1; rw [dif_neg h2] at hx2
      rcases hx2 with ⟨_, _, rfl⟩
      have h1' : (heightX apex).1 = 1 := rfl
      linarith [(mem_coneCell_open_props hx1).2.1]
  | 1, 1 =>
    dsimp [xMap] at hx1 hx2
    by_cases h1 : i1.1 < 10 <;> by_cases h2 : i2.1 < 10
    · rw [dif_pos h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx1 with ⟨t1, ht1, rfl⟩; rcases hx2 with ⟨t2, ht2, heq⟩
      dsimp [partialEquivOfInjOnClosedBall] at heq
      have hene : (⟨i1.1, h1⟩ : Fin 10) ≠ ⟨i2.1, h2⟩ := fun h => by
        have hval := congrArg Fin.val h
        dsimp at hval
        dsimp [xCell] at i1 i2
        exact hne (congrArg (Sigma.mk 1) (Fin.ext hval))
      exact edgeA_ball_disjoint hene ht1 ht2 (inlX_injective heq.symm)
    · rw [dif_pos h1] at hx1; rw [dif_neg h2] at hx2
      rcases hx1 with ⟨t1, _, rfl⟩
      exact cone_mem_not_zero_lt_one_zero (Set.mem_range_self _) (mem_coneEdge_open_props hx2).1
    · rw [dif_neg h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx2 with ⟨t2, _, rfl⟩
      exact cone_mem_not_zero_lt_one_zero (Set.mem_range_self _) (mem_coneEdge_open_props hx1).1
    · rw [dif_neg h1] at hx1; rw [dif_neg h2] at hx2
      obtain ⟨_, hh1, hp1⟩ := mem_coneEdge_open_props hx1
      obtain ⟨_, _, hp2⟩ := mem_coneEdge_open_props hx2
      have hv := (hp1 hh1).symm.trans (hp2 hh1)
      have hu := vertA_injective hv
      have hval := congrArg Fin.val hu
      dsimp at hval
      dsimp [xCell] at i1 i2
      exact hne (congrArg (Sigma.mk 1) (Fin.ext (by omega)))
  | 1, 2 =>
    dsimp [xMap] at hx1 hx2
    by_cases h1 : i1.1 < 10 <;> by_cases h2 : i2.1 < 6
    · rw [dif_pos h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx1 with ⟨t1, ht1, rfl⟩; rcases hx2 with ⟨p2, hp2, heq⟩
      dsimp [partialEquivOfInjOnClosedBall] at heq
      exact pentA_ball_ne_A1 hp2 (Set.mem_iUnion.mpr ⟨_, t1, Metric.ball_subset_closedBall ht1, rfl⟩)
        (inlX_injective heq)
    · rw [dif_pos h1] at hx1; rw [dif_neg h2] at hx2
      rcases hx1 with ⟨t1, _, rfl⟩
      exact cone_mem_not_zero_lt_one_zero (Set.mem_range_self _) (mem_coneCell_open_props hx2).1
    · rw [dif_neg h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx2 with ⟨p2, _, rfl⟩
      exact cone_mem_not_zero_lt_one_zero (Set.mem_range_self _) (mem_coneEdge_open_props hx1).1
    · rw [dif_neg h1] at hx1; rw [dif_neg h2] at hx2
      obtain ⟨_, hh1, hp1⟩ := mem_coneEdge_open_props hx1
      obtain ⟨_, _, h2all⟩ := mem_coneCell_open_props hx2
      obtain ⟨t2, ht2, hp2⟩ := h2all hh1
      exact edgeA_ball_ne_vertA _ ht2 _ (hp2.symm.trans (hp1 hh1))
  | 2, 1 =>
    dsimp [xMap] at hx1 hx2
    by_cases h1 : i1.1 < 6 <;> by_cases h2 : i2.1 < 10
    · rw [dif_pos h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx1 with ⟨p1, hp1, rfl⟩; rcases hx2 with ⟨t2, ht2, heq⟩
      exact pentA_ball_ne_A1 hp1 (Set.mem_iUnion.mpr ⟨_, t2, Metric.ball_subset_closedBall ht2, rfl⟩)
        (inlX_injective heq.symm)
    · rw [dif_pos h1] at hx1; rw [dif_neg h2] at hx2
      rcases hx1 with ⟨p1, _, rfl⟩
      exact cone_mem_not_zero_lt_one_zero (Set.mem_range_self _) (mem_coneEdge_open_props hx2).1
    · rw [dif_neg h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx2 with ⟨t2, _, rfl⟩
      exact cone_mem_not_zero_lt_one_zero (Set.mem_range_self _) (mem_coneCell_open_props hx1).1
    · rw [dif_neg h1] at hx1; rw [dif_neg h2] at hx2
      obtain ⟨_, hh1, h1all⟩ := mem_coneCell_open_props hx1
      obtain ⟨t1, ht1, hp1⟩ := h1all hh1
      obtain ⟨_, _, hp2⟩ := mem_coneEdge_open_props hx2
      exact edgeA_ball_ne_vertA _ ht1 _ (hp1.symm.trans (hp2 hh1))
  | 2, 2 =>
    dsimp [xMap] at hx1 hx2
    by_cases h1 : i1.1 < 6 <;> by_cases h2 : i2.1 < 6
    · rw [dif_pos h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx1 with ⟨p1, hp1, rfl⟩; rcases hx2 with ⟨p2, hp2, heq⟩
      have hf := (pentA_ball_injOn ⟨i1.1, h1⟩ ⟨i2.1, h2⟩ hp1 (Metric.ball_subset_closedBall hp2)
        (inlX_injective heq.symm)).1
      have hval := congrArg Fin.val hf
      dsimp at hval
      dsimp [xCell] at i1 i2
      exact hne (congrArg (Sigma.mk 2) (Fin.ext hval))
    · rw [dif_pos h1] at hx1; rw [dif_neg h2] at hx2
      rcases hx1 with ⟨p1, _, rfl⟩
      exact cone_mem_not_zero_lt_one_zero (Set.mem_range_self _) (mem_coneCell_open_props hx2).1
    · rw [dif_neg h1] at hx1; rw [dif_pos h2] at hx2
      rcases hx2 with ⟨p2, _, rfl⟩
      exact cone_mem_not_zero_lt_one_zero (Set.mem_range_self _) (mem_coneCell_open_props hx1).1
    · rw [dif_neg h1] at hx1; rw [dif_neg h2] at hx2
      obtain ⟨_, hh1, h1all⟩ := mem_coneCell_open_props hx1
      obtain ⟨t1, ht1, hp1⟩ := h1all hh1
      obtain ⟨_, _, h2all⟩ := mem_coneCell_open_props hx2
      obtain ⟨t2, ht2, hp2⟩ := h2all hh1
      have hene : (⟨i1.1 - 6, by omega⟩ : Fin 10) ≠ ⟨i2.1 - 6, by omega⟩ := fun h => by
        have hval := congrArg Fin.val h
        dsimp at hval
        dsimp [xCell] at i1 i2
        exact hne (congrArg (Sigma.mk 2) (Fin.ext (by omega)))
      exact edgeA_ball_disjoint hene ht1 ht2 (hp1.symm.trans hp2)

lemma xMap_mapsTo (n : ℕ) (i : xCell n) :
    Set.MapsTo (xMap n i) (sphere 0 1) (⋃ (m < n) (j : xCell m), xMap m j '' closedBall 0 1) := by
  intro p hp
  match n with
  | n + 3 => exact PEmpty.elim i
  | 0 =>
    exfalso
    have hd : dist p 0 = 1 := Metric.mem_sphere.mp hp
    rw [Subsingleton.elim p 0, dist_self] at hd
    norm_num at hd
  | 1 =>
    dsimp [xMap]
    rw [Metric.mem_sphere, dist_zero_fin1_eq] at hp
    have hpm : p 0 = -1 ∨ p 0 = 1 := by
      rcases le_total (p 0) 0 with h | h
      · left; linarith [abs_of_nonpos h]
      · right; linarith [abs_of_nonneg h]
    by_cases h1 : i.1 < 10
    · rw [dif_pos h1]
      rcases hpm with h | h
      · refine Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, ?_⟩
        refine Set.mem_iUnion.mpr ⟨⟨(eEnd ⟨i.1, h1⟩).1.1, by omega⟩, 0,
          by rw [Metric.mem_closedBall, dist_self]; exact zero_le_one, ?_⟩
        change (if h : ((⟨(eEnd ⟨i.1, h1⟩).1.1, by omega⟩ : Fin 6).1 < 5) then inlX (vertA _) else apex) = _
        rw [dif_pos (eEnd ⟨i.1, h1⟩).1.isLt]
        exact congrArg inlX (edgeATilde_neg_one ⟨i.1, h1⟩ h).symm
      · refine Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, ?_⟩
        refine Set.mem_iUnion.mpr ⟨⟨(eEnd ⟨i.1, h1⟩).2.1, by omega⟩, 0,
          by rw [Metric.mem_closedBall, dist_self]; exact zero_le_one, ?_⟩
        change (if h : ((⟨(eEnd ⟨i.1, h1⟩).2.1, by omega⟩ : Fin 6).1 < 5) then inlX (vertA _) else apex) = _
        rw [dif_pos (eEnd ⟨i.1, h1⟩).2.isLt]
        exact congrArg inlX (edgeATilde_pos_one ⟨i.1, h1⟩ h).symm
    · rw [dif_neg h1]
      rcases hpm with h | h
      · refine Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, ?_⟩
        refine Set.mem_iUnion.mpr ⟨⟨i.1 - 10, by omega⟩, 0,
          by rw [Metric.mem_closedBall, dist_self]; exact zero_le_one, ?_⟩
        change (if h : ((⟨i.1 - 10, by omega⟩ : Fin 6).1 < 5) then inlX (vertA _) else apex) = _
        rw [dif_pos (show (⟨i.1 - 10, by omega⟩ : Fin 6).1 < 5 by dsimp; omega)]
        have hc : (clampR (p 0) + 1) / 2 = 0 := by
          rw [clampR_eq_self (by linarith) (by linarith), h]; ring
        symm
        trans coneX (⟨vertA ⟨i.1 - 10, by omega⟩, vertA_mem_A1 _⟩, 0)
        · exact congrArg coneX (Prod.ext rfl (Subtype.ext hc))
        · exact coneX_zero _
      · refine Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, ?_⟩
        refine Set.mem_iUnion.mpr ⟨(⟨5, by omega⟩ : Fin 6), 0,
          by rw [Metric.mem_closedBall, dist_self]; exact zero_le_one, ?_⟩
        change (if h : ((⟨5, by omega⟩ : Fin 6).1 < 5) then inlX (vertA ⟨5, h⟩) else apex) = _
        rw [dif_neg (show ¬((⟨5, by omega⟩ : Fin 6).1 < 5) by dsimp; omega)]
        have hc : (clampR (p 0) + 1) / 2 = 1 := by
          rw [clampR_eq_self (by linarith) (by linarith), h]; ring
        symm
        trans coneX (⟨vertA ⟨i.1 - 10, by omega⟩, vertA_mem_A1 _⟩, 1)
        · exact congrArg coneX (Prod.ext rfl (Subtype.ext hc))
        · exact (coneX_one _ _).symm
  | 2 =>
    dsimp [xMap]
    by_cases h2 : i.1 < 6
    · rw [dif_pos h2]
      obtain ⟨k, s, hs0, hs1, rfl⟩ := sphere_mem_exists_segPt hp
      let f : Fin 6 := ⟨i.1, h2⟩
      refine Set.mem_iUnion₂.mpr ⟨1, by omega, Set.mem_iUnion.mpr ⟨(⟨(pentEdge f k).1, by omega⟩ : xCell 1), ?_⟩⟩
      change inlX (pentA f (segPt k s)) ∈ (xMap 1 (⟨(pentEdge f k).1, by omega⟩ : xCell 1)) '' closedBall 0 1
      rw [pentA_edge_eq f k hs0 hs1]
      by_cases hsgn : pentSgn f k = true
      · rw [if_pos hsgn]
        refine ⟨![2 * s - 1], by rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]; exact abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
        dsimp [xMap]; rw [dif_pos (pentEdge f k).isLt]; rfl
      · rw [if_neg hsgn]
        refine ⟨![1 - 2 * s], by rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]; exact abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
        dsimp [xMap]; rw [dif_pos (pentEdge f k).isLt]; rfl
    · rw [dif_neg h2]
      let e : Fin 10 := ⟨i.1 - 6, by omega⟩
      have hd : dist p 0 = 1 := Metric.mem_sphere.mp hp
      rw [dist_zero_fin2_eq] at hd
      have hb0 := abs_le.mp (le_trans (le_max_left _ _) hd.le)
      have hb1 := abs_le.mp (le_trans (le_max_right _ _) hd.le)
      have hbd : p 1 = -1 ∨ p 1 = 1 ∨ p 0 = -1 ∨ p 0 = 1 := by
        rcases max_cases |p 0| |p 1| with ⟨hm, _⟩ | ⟨hm, _⟩
        · have ha : |p 0| = 1 := by linarith
          rcases abs_eq zero_le_one |>.mp ha with h | h
          · right; right; right; exact h
          · right; right; left; exact h
        · have ha : |p 1| = 1 := by linarith
          rcases abs_eq zero_le_one |>.mp ha with h | h
          · right; left; exact h
          · left; exact h
      rcases hbd with hp1 | hp1 | hp0 | hp0
      · refine Set.mem_iUnion₂.mpr ⟨1, by omega, Set.mem_iUnion.mpr ⟨(⟨e.1, by omega⟩ : xCell 1), ![p 0], ?_, ?_⟩⟩
        · rw [Metric.mem_closedBall, dist_zero_fin1_eq]; exact abs_le.mpr hb0
        · dsimp [xMap]; rw [dif_pos e.isLt]
          have hc0 : clampR (p 0) = p 0 := clampR_eq_self hb0.1 hb0.2
          have hc1 : (clampR (p 1) + 1) / 2 = 0 := by rw [clampR_eq_self hb1.1 hb1.2, hp1]; ring
          change inlX (edgeA e ![p 0]) = coneX (⟨edgeA e ![clampR (p 0)], _⟩, coneCellS p)
          rw [show coneCellS p = 0 from Subtype.ext hc1, coneX_zero]
          simp [hc0]
      · refine Set.mem_iUnion₂.mpr ⟨0, by omega, Set.mem_iUnion.mpr ⟨(⟨5, by omega⟩ : Fin 6), 0,
          by rw [Metric.mem_closedBall, dist_self]; exact zero_le_one, ?_⟩⟩
        change (if h : ((⟨5, by omega⟩ : Fin 6).1 < 5) then inlX (vertA ⟨5, h⟩) else apex) = _
        rw [dif_neg (show ¬((⟨5, by omega⟩ : Fin 6).1 < 5) by dsimp; omega)]
        have hc1 : (clampR (p 1) + 1) / 2 = 1 := by rw [clampR_eq_self hb1.1 hb1.2, hp1]; ring
        change apex = coneX (coneCellA1 e p, coneCellS p)
        rw [show coneCellS p = 1 from Subtype.ext hc1]
        exact (coneX_one _ _).symm
      · refine Set.mem_iUnion₂.mpr ⟨1, by omega, Set.mem_iUnion.mpr ⟨(⟨10 + (eEnd e).1.1, by omega⟩ : xCell 1), ![p 1], ?_, ?_⟩⟩
        · rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
          exact abs_le.mpr hb1
        · dsimp [xMap]
          rw [dif_neg (show ¬((⟨10 + (eEnd e).1.1, by omega⟩ : Fin 15).1 < 10) by dsimp; omega)]
          have hc0 : clampR (p 0) = -1 := by rw [clampR_eq_self hb0.1 hb0.2, hp0]
          change coneEdgeMap ⟨10 + (eEnd e).1.1 - 10, _⟩ ![p 1] = coneCellMap e p
          rw [show (⟨10 + (eEnd e).1.1 - 10, by omega⟩ : Fin 5) = (eEnd e).1 from Fin.ext (by dsimp; omega)]
          change coneX _ = coneX _
          refine congrArg coneX (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
          · change vertA (eEnd e).1 = edgeA e ![clampR (p 0)]
            rw [hc0]; exact (edgeATilde_neg_one e rfl).symm
          · change (clampR (![p 1] 0) + 1) / 2 = (clampR (p 1) + 1) / 2; rfl
      · refine Set.mem_iUnion₂.mpr ⟨1, by omega, Set.mem_iUnion.mpr ⟨(⟨10 + (eEnd e).2.1, by omega⟩ : xCell 1), ![p 1], ?_, ?_⟩⟩
        · rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
          exact abs_le.mpr hb1
        · dsimp [xMap]
          rw [dif_neg (show ¬((⟨10 + (eEnd e).2.1, by omega⟩ : Fin 15).1 < 10) by dsimp; omega)]
          have hc0 : clampR (p 0) = 1 := by rw [clampR_eq_self hb0.1 hb0.2, hp0]
          change coneEdgeMap ⟨10 + (eEnd e).2.1 - 10, _⟩ ![p 1] = coneCellMap e p
          rw [show (⟨10 + (eEnd e).2.1 - 10, by omega⟩ : Fin 5) = (eEnd e).2 from Fin.ext (by dsimp; omega)]
          change coneX _ = coneX _
          refine congrArg coneX (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
          · change vertA (eEnd e).2 = edgeA e ![clampR (p 0)]
            rw [hc0]; exact (edgeATilde_pos_one e rfl).symm
          · change (clampR (![p 1] 0) + 1) / 2 = (clampR (p 1) + 1) / 2; rfl

lemma xMap_union' : (⋃ (n : ℕ) (j : xCell n), xMap n j '' closedBall 0 1) = (Set.univ : Set X) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  rcases p with a | ⟨⟨a, ha⟩, s⟩
  · obtain ⟨f, q, hq, rfl⟩ := A_covered_by_pentA a
    refine ⟨2, ⟨f.1, by omega⟩, q, hq, ?_⟩
    dsimp [xMap]; rw [dif_pos f.isLt]; rfl
  · obtain ⟨e, t, ht, rfl⟩ := Set.mem_iUnion.mp ha
    rw [Metric.mem_closedBall, dist_zero_fin1_eq] at ht
    have htb := abs_le.mp ht
    refine ⟨2, ⟨6 + e.1, by omega⟩, ![t 0, 2 * s.1 - 1], ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_fin2_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact max_le (abs_le.mpr htb) (abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
    · dsimp [xMap]
      rw [dif_neg (show ¬((⟨6 + e.1, by omega⟩ : Fin 16).1 < 6) by dsimp; omega)]
      have hc0 : clampR ((![t 0, 2 * s.1 - 1] : Fin 2 → ℝ) 0) = t 0 := clampR_eq_self htb.1 htb.2
      have hc1 : (clampR ((![t 0, 2 * s.1 - 1] : Fin 2 → ℝ) 1) + 1) / 2 = s.1 := by
        rw [Matrix.cons_val_one, Matrix.cons_val_zero, clampR_eq_self (by linarith [s.2.1]) (by linarith [s.2.2])]; ring
      have heeq : (⟨6 + e.1 - 6, by omega⟩ : Fin 10) = e := Fin.ext (by dsimp; omega)
      change coneX (coneCellA1 _ _, coneCellS _) = coneX (⟨edgeA e t, _⟩, s)
      refine congrArg coneX (Prod.ext (Subtype.ext ?_) (Subtype.ext hc1))
      change edgeA ⟨6 + e.1 - 6, _⟩ ![clampR _] = edgeA e t
      rw [heeq, hc0]
      congr 1; ext i; fin_cases i; rfl

noncomputable instance xCW : Topology.CWComplex (Set.univ : Set X) :=
  Topology.CWComplex.mkFinite (Set.univ : Set X) xCell xMap
    xMap_eventually_isEmpty xMap_finite_cell xMap_source
    xMap_continuousOn xMap_continuousOn_symm
    xMap_pairwiseDisjoint' xMap_mapsTo xMap_union'

lemma xCWFinite : Topology.CWComplex.Finite (Set.univ : Set X) :=
  Topology.CWComplex.finite_mkFinite (Set.univ : Set X) xCell xMap
    xMap_eventually_isEmpty xMap_finite_cell xMap_source
    xMap_continuousOn xMap_continuousOn_symm
    xMap_pairwiseDisjoint' xMap_mapsTo xMap_union'

/-! ## Subcomplex `A_sub ≃ₜ A` and nontrivial `π₂(A_sub)` -/

def xSubI (n : ℕ) : Set (Topology.CWComplex.cell (Set.univ : Set X) n) :=
  match n with
  | 0 => {i : Fin 6 | i.1 < 5}
  | 1 => {i : Fin 15 | i.1 < 10}
  | 2 => {i : Fin 16 | i.1 < 6}
  | _ + 3 => ∅

noncomputable def A_sub : Topology.CWComplex.Subcomplex (Set.univ : Set X) :=
  Topology.CWComplex.Subcomplex.mk' (Set.univ : Set X) (Set.range inlX) xSubI
    (by
      intro n ⟨i, hi⟩
      match n with
      | 0 =>
        let i0 : Fin 6 := i
        change i0.1 < 5 at hi
        rintro x ⟨t, _, rfl⟩
        change (if h : i0.1 < 5 then inlX (vertA ⟨i0.1, h⟩) else apex) ∈ Set.range inlX
        rw [dif_pos hi]; exact Set.mem_range_self _
      | 1 =>
        let i1 : Fin 15 := i
        change i1.1 < 10 at hi
        rintro x ⟨t, _, rfl⟩
        change (xMap 1 i1) t ∈ Set.range inlX
        dsimp [xMap]; rw [dif_pos hi]; exact Set.mem_range_self _
      | 2 =>
        let i2 : Fin 16 := i
        change i2.1 < 6 at hi
        rintro x ⟨p, _, rfl⟩
        change (xMap 2 i2) p ∈ Set.range inlX
        dsimp [xMap]; rw [dif_pos hi]; exact Set.mem_range_self _
      | _ + 3 => exact hi.elim)
    (by
      ext x
      simp only [Set.mem_iUnion, Set.mem_range]
      constructor
      · rintro ⟨n, ⟨i, hi⟩, hx⟩
        have hsub : Topology.CWComplex.openCell (C := (Set.univ : Set X)) n i ⊆ Set.range inlX := by
          intro y hy
          rcases hy with ⟨t, ht, rfl⟩
          match n with
          | 0 =>
            let i0 : Fin 6 := i
            change i0.1 < 5 at hi
            change (if h : i0.1 < 5 then inlX (vertA ⟨i0.1, h⟩) else apex) ∈ Set.range inlX
            rw [dif_pos hi]; exact Set.mem_range_self _
          | 1 =>
            let i1 : Fin 15 := i
            change i1.1 < 10 at hi
            change (xMap 1 i1) t ∈ Set.range inlX
            dsimp [xMap]; rw [dif_pos hi]; exact Set.mem_range_self _
          | 2 =>
            let i2 : Fin 16 := i
            change i2.1 < 6 at hi
            change (xMap 2 i2) t ∈ Set.range inlX
            dsimp [xMap]; rw [dif_pos hi]; exact Set.mem_range_self _
          | _ + 3 => exact hi.elim
        exact hsub hx
      · rintro ⟨a, rfl⟩
        have hmem : inlX a ∈ ⋃ n, ⋃ j,
            Topology.CWComplex.openCell (C := (Set.univ : Set X)) n j := by
          rw [Topology.CWComplex.iUnion_openCell_eq_complex]
          exact Set.mem_univ _
        obtain ⟨n, j, hj⟩ := Set.mem_iUnion₂.mp hmem
        have hjI : j ∈ xSubI n := by
          match n with
          | 0 =>
            let j0 : Fin 6 := j
            by_contra hnot
            change ¬(j0.1 < 5) at hnot
            rcases hj with ⟨_, _, heq⟩
            change (if h : j0.1 < 5 then inlX (vertA ⟨j0.1, h⟩) else apex) = inlX a at heq
            rw [dif_neg hnot] at heq
            have h1 : (heightX apex).1 = 1 := rfl
            rw [heq] at h1
            have h0 : (heightX (inlX a)).1 = 0 := rfl
            linarith
          | 1 =>
            let j1 : Fin 15 := j
            by_contra hnot
            change ¬(j1.1 < 10) at hnot
            change inlX a ∈ (xMap 1 j1) '' ball 0 1 at hj
            dsimp [xMap] at hj
            rw [dif_neg hnot] at hj
            exact cone_mem_not_zero_lt_one_zero (Set.mem_range_self _) (mem_coneEdge_open_props hj).1
          | 2 =>
            let j2 : Fin 16 := j
            by_contra hnot
            change ¬(j2.1 < 6) at hnot
            change inlX a ∈ (xMap 2 j2) '' ball 0 1 at hj
            dsimp [xMap] at hj
            rw [dif_neg hnot] at hj
            exact cone_mem_not_zero_lt_one_zero (Set.mem_range_self _) (mem_coneCell_open_props hj).1
          | _ + 3 => exact PEmpty.elim j
        exact ⟨n, ⟨j, hjI⟩, hj⟩)

noncomputable def A_homeo_sub : A ≃ₜ (A_sub : Set X) :=
  let eqv : A ≃ (A_sub : Set X) :=
    Equiv.ofBijective (fun a => (⟨inlX a, Set.mem_range_self a⟩ : (A_sub : Set X)))
      ⟨fun (_ _ : A) h => inlX_injective (congrArg Subtype.val h : inlX _ = inlX _),
       fun ⟨x, a, ha⟩ => ⟨a, Subtype.ext (show inlX a = x from ha)⟩⟩
  Continuous.homeoOfEquivCompactToT2 (f := eqv) (inlX.continuous.subtype_mk _)

lemma A_homeo_sub_val (a : A) : (A_homeo_sub a : X) = inlX a := rfl

lemma nontrivial_pi2_A_sub : Nontrivial (HomotopyGroup (Fin 2) (A_sub : Set X) (A_homeo_sub a0)) := by
  let hts : TopologicalSpace (A_sub : Set X) := inferInstance
  let loopSub : GenLoop (Fin 2) (A_sub : Set X) (A_homeo_sub a0) :=
    ⟨(⟨A_homeo_sub, A_homeo_sub.continuous⟩ : C(A, (A_sub : Set X))).comp loopA.1,
      fun u hu => by dsimp; exact congrArg A_homeo_sub (loopA.2 u hu)⟩
  refine ⟨⟨Quotient.mk (GenLoop.Homotopic.setoid (Fin 2) (A_homeo_sub a0)) loopSub, 1, ?_⟩⟩
  intro h1
  rw [HomotopyGroup.one_def] at h1
  obtain ⟨H⟩ := Quotient.exact h1
  have htriv : GenLoop.Homotopic loopA GenLoop.const := by
    refine ⟨{
      toFun := fun p => A_homeo_sub.symm (H p)
      continuous_toFun := A_homeo_sub.symm.continuous.comp H.continuous
      map_zero_left := fun u => by dsimp; rw [H.apply_zero]; exact A_homeo_sub.left_inv _
      map_one_left := fun u => by dsimp; rw [H.apply_one]; exact A_homeo_sub.left_inv _
      prop' := fun t u hu => by
        dsimp
        have hp : H (t, u) = loopSub.1 u := H.prop' t u hu
        have hc : loopSub.1 u = A_homeo_sub a0 := loopSub.2 u hu
        rw [hp, hc]
        exact (A_homeo_sub.left_inv a0).trans (loopA.2 u hu).symm
    }⟩
  exact loopA_ne_one (Quotient.sound htriv)

end MO355828Proof.CW
-- === Nullhomotopy.lean ===
/-!
# Nullhomotopy of A -> X for MO 355828

Part 1: Wedge Y, quotient q : C(X, Y), section s : C(Y, X), slide homotopy H_slide.
Part 2: Rotation and swap symmetries in pi_2(Y, baseY) without trigonometry.
Part 3: Edge maps alpha, wall maps beta, K_A1 : C(I x A1, Y), and dyadic G_f_dyadic.
Part 4: Piecewise-linear psi, box-to-radial homotopy, zero-singularity prism K, and conclusion.
-/

namespace MO355828Proof.NH

open Topology
open scoped unitInterval BigOperators
open Metric
open MO355828Proof.DD
open MO355828Proof.PC
open MO355828Proof.CW

/-! ## Helpers: closed cover with subtypes, `clampI`, `toUnitSquare`, `fromUnitSquare` -/

theorem continuous_of_closedCover_subtype {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {n : ℕ} (C : Fin n → Set α) (hC : ∀ k, IsClosed (C k)) (huniv : (⋃ k, C k) = Set.univ)
    (g : ∀ k, C k → β) (hg : ∀ k, Continuous (g k))
    (f : α → β) (hfg : ∀ k (x : C k), f x.1 = g k x) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have heq : f ⁻¹' s = ⋃ k : Fin n, Subtype.val '' (g k ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Subtype.exists]
    constructor
    · intro hfx
      have hx : x ∈ ⋃ k : Fin n, C k := by rw [huniv]; trivial
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      refine ⟨k, x, hk, ?_, rfl⟩
      simpa only [Set.mem_preimage, ← hfg k ⟨x, hk⟩] using hfx
    · rintro ⟨k, y, hy, hgy, rfl⟩
      simpa only [Set.mem_preimage, hfg k ⟨y, hy⟩] using hgy
  rw [heq]
  exact isClosed_iUnion_of_finite fun k => (hC k).isClosedMap_subtype_val _ (hs.preimage (hg k))

noncomputable def clampI (x : ℝ) : I :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma continuous_clampI : Continuous clampI :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampI_eq_self (x : I) : clampI x.1 = x := by
  ext; dsimp [clampI]; rw [min_eq_right x.2.2, max_eq_right x.2.1]

lemma clampI_of_nonpos {x : ℝ} (hx : x ≤ 0) : clampI x = 0 := by
  ext; dsimp [clampI]; rw [min_eq_right (hx.trans zero_le_one), max_eq_left hx]

lemma clampI_of_one_le {x : ℝ} (hx : 1 ≤ x) : clampI x = 1 := by
  ext; dsimp [clampI]; rw [min_eq_left hx, max_eq_right zero_le_one]

lemma clampI_eq_self_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (clampI x).1 = x := by
  dsimp [clampI]; rw [min_eq_right h1, max_eq_right h0]

lemma sigma_clampI (x : ℝ) : σ (clampI x) = clampI (1 - x) := by
  ext
  change 1 - max 0 (min 1 x) = max 0 (min 1 (1 - x))
  rcases le_total x 0 with hx0 | hx0
  · rw [min_eq_right (hx0.trans zero_le_one), max_eq_left hx0, min_eq_left (by linarith), max_eq_right zero_le_one]; ring
  · rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_right hx1, max_eq_right hx0, min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_left hx1, max_eq_right zero_le_one, min_eq_right (by linarith), max_eq_left (by linarith)]; ring

noncomputable def toUnitSquare (p : Fin 2 → ℝ) : Fin 2 → I := fun i => clampI ((p i + 1) / 2)

lemma continuous_toUnitSquare : Continuous toUnitSquare :=
  continuous_pi fun i => continuous_clampI.comp (((continuous_apply i).add continuous_const).div_const 2)

noncomputable def fromUnitSquare (u : Fin 2 → I) : Fin 2 → ℝ := fun i => 2 * (u i : ℝ) - 1

lemma continuous_fromUnitSquare : Continuous fromUnitSquare :=
  continuous_pi fun i => (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const

lemma fromUnitSquare_toUnitSquare {p : Fin 2 → ℝ} (hp : p ∈ closedBall (0 : Fin 2 → ℝ) 1) :
    fromUnitSquare (toUnitSquare p) = p := by
  rw [Metric.mem_closedBall, dist_zero_fin2_eq] at hp
  have h0 := abs_le.mp (le_trans (le_max_left _ _) hp)
  have h1 := abs_le.mp (le_trans (le_max_right _ _) hp)
  ext i; fin_cases i <;> dsimp [fromUnitSquare, toUnitSquare]
  · rw [clampI_eq_self_of_mem (by linarith) (by linarith)]; ring
  · rw [clampI_eq_self_of_mem (by linarith) (by linarith)]; ring

lemma toUnitSquare_fromUnitSquare (u : Fin 2 → I) : toUnitSquare (fromUnitSquare u) = u := by
  ext i; dsimp [toUnitSquare, fromUnitSquare]
  rw [show (2 * (u i : ℝ) - 1 + 1) / 2 = (u i : ℝ) by ring]
  exact congrArg Subtype.val (clampI_eq_self (u i))

lemma fromUnitSquare_mem_closedBall (u : Fin 2 → I) : fromUnitSquare u ∈ closedBall (0 : Fin 2 → ℝ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_fin2_eq]
  dsimp [fromUnitSquare]
  refine max_le
    (abs_le.mpr ⟨by linarith [(u 0).2.1], by linarith [(u 0).2.2]⟩)
    (abs_le.mpr ⟨by linarith [(u 1).2.1], by linarith [(u 1).2.2]⟩)

lemma toUnitSquare_mem_boundary_iff {p : Fin 2 → ℝ} :
    toUnitSquare p ∈ Cube.boundary (Fin 2) ↔ 1 ≤ dist p 0 := by
  rw [dist_zero_fin2_eq]
  simp only [Cube.boundary, Set.mem_ofPred_eq, toUnitSquare]
  constructor
  · rintro ⟨i, hi | hi⟩
    · have hle : (p i + 1) / 2 ≤ 0 := by
        have hv : (clampI ((p i + 1) / 2)).1 = 0 := congrArg Subtype.val hi
        dsimp [clampI] at hv
        rcases le_total ((p i + 1) / 2) 1 with h | h
        · rw [min_eq_right h] at hv; exact max_eq_left_iff.mp hv
        · rw [min_eq_left h, max_eq_right zero_le_one] at hv; norm_num at hv
      have ha : 1 ≤ |p i| := by rw [abs_of_nonpos (by linarith)]; linarith
      fin_cases i
      · exact le_trans ha (le_max_left _ _)
      · exact le_trans ha (le_max_right _ _)
    · have hge : 1 ≤ (p i + 1) / 2 := by
        have hv : (clampI ((p i + 1) / 2)).1 = 1 := congrArg Subtype.val hi
        dsimp [clampI] at hv
        rcases le_total 1 ((p i + 1) / 2) with h | h
        · exact h
        · rw [min_eq_right h] at hv
          rcases le_total 0 ((p i + 1) / 2) with h0 | h0
          · rw [max_eq_right h0] at hv; linarith
          · rw [max_eq_left h0] at hv; norm_num at hv
      have ha : 1 ≤ |p i| := by rw [abs_of_nonneg (by linarith)]; linarith
      fin_cases i
      · exact le_trans ha (le_max_left _ _)
      · exact le_trans ha (le_max_right _ _)
  · intro hge
    rcases max_cases |p 0| |p 1| with ⟨hm, _⟩ | ⟨hm, _⟩
    · refine ⟨0, ?_⟩
      have ha : 1 ≤ |p 0| := by linarith
      rcases le_total 0 (p 0) with h | h
      · right; rw [abs_of_nonneg h] at ha; exact clampI_of_one_le (by linarith)
      · left; rw [abs_of_nonpos h] at ha; exact clampI_of_nonpos (by linarith)
    · refine ⟨1, ?_⟩
      have ha : 1 ≤ |p 1| := by linarith
      rcases le_total 0 (p 1) with h | h
      · right; rw [abs_of_nonneg h] at ha; exact clampI_of_one_le (by linarith)
      · left; rw [abs_of_nonpos h] at ha; exact clampI_of_nonpos (by linarith)

lemma fromUnitSquare_mem_sphere_iff {u : Fin 2 → I} :
    fromUnitSquare u ∈ sphere (0 : Fin 2 → ℝ) 1 ↔ u ∈ Cube.boundary (Fin 2) := by
  rw [Metric.mem_sphere]
  constructor
  · intro hd
    have hge : 1 ≤ dist (fromUnitSquare u) 0 := by linarith
    rwa [← toUnitSquare_mem_boundary_iff, toUnitSquare_fromUnitSquare] at hge
  · intro hu
    rw [← toUnitSquare_fromUnitSquare u, toUnitSquare_mem_boundary_iff] at hu
    exact le_antisymm (Metric.mem_closedBall.mp (fromUnitSquare_mem_closedBall u)) hu

lemma clampP_mem_sphere_of_one_le {p : Fin 2 → ℝ} (hp : 1 ≤ dist p 0) :
    clampP p ∈ sphere (0 : Fin 2 → ℝ) 1 := by
  rw [Metric.mem_sphere, ← fromUnitSquare_toUnitSquare (clampP_mem_closedBall p), ← Metric.mem_sphere,
    fromUnitSquare_mem_sphere_iff]
  have hcl : toUnitSquare (clampP p) = toUnitSquare p := by
    ext i
    dsimp [toUnitSquare, clampP, clampR]
    rcases le_total (p i) (-1) with h1 | h1
    · rw [max_eq_left h1, min_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
        clampI_of_nonpos (by linarith), clampI_of_nonpos (by linarith)]
    · rcases le_total (p i) 1 with h2 | h2
      · rw [max_eq_right h1, min_eq_right h2]
      · rw [max_eq_right h1, min_eq_left h2,
          clampI_of_one_le (by linarith), clampI_of_one_le (by linarith)]
  rw [hcl]
  exact toUnitSquare_mem_boundary_iff.mpr hp

noncomputable def dirUnit (c : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  clampP ((max (dist p 0) c)⁻¹ • p)

lemma continuous_dirUnit {c : ℝ} (hc : 0 < c) : Continuous (dirUnit c) :=
  continuous_clampP.comp ((((continuous_id.dist continuous_const).max continuous_const).inv₀
    (fun _ => ne_of_gt (lt_of_lt_of_le hc (le_max_right _ _)))).smul continuous_id)

lemma dirUnit_mem_sphere {c : ℝ} (hc : 0 < c) {p : Fin 2 → ℝ} (hp : c ≤ dist p 0) :
    dirUnit c p ∈ sphere (0 : Fin 2 → ℝ) 1 := by
  refine clampP_mem_sphere_of_one_le ?_
  have hpos : 0 < dist p 0 := lt_of_lt_of_le hc hp
  rw [max_eq_left hp, dist_zero_fin2_eq]
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  rw [← mul_max_of_nonneg _ _ (inv_pos.mpr hpos).le, ← dist_zero_fin2_eq, inv_mul_cancel₀ hpos.ne']

lemma dirUnit_eq_inv_smul {c : ℝ} (hc : 0 < c) {p : Fin 2 → ℝ} (hp : c ≤ dist p 0) :
    dirUnit c p = (dist p 0)⁻¹ • p := by
  have hpos : 0 < dist p 0 := lt_of_lt_of_le hc hp
  dsimp [dirUnit]
  rw [max_eq_left hp, clampP_eq_self]
  rw [Metric.mem_closedBall, dist_zero_fin2_eq]
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  rw [← mul_max_of_nonneg _ _ (inv_pos.mpr hpos).le, ← dist_zero_fin2_eq, inv_mul_cancel₀ hpos.ne']

/-! ## Part 1: Wedge `Y`, `q : C(X, Y)`, `s : C(Y, X)`, slide `H_slide` -/

def wedgeRel (x y : Fin 6 × (Fin 2 → I)) : Prop :=
  x = y ∨ (x.2 ∈ Cube.boundary (Fin 2) ∧ y.2 ∈ Cube.boundary (Fin 2))

lemma wedgeRel_equiv : Equivalence wedgeRel where
  refl x := Or.inl rfl
  symm := by
    rintro x y (rfl | ⟨hx, hy⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hy, hx⟩
  trans := by
    rintro x y z (rfl | ⟨hx, _⟩) (rfl | ⟨_, hz⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨‹_›, hz⟩
    · exact Or.inr ⟨hx, ‹_›⟩
    · exact Or.inr ⟨hx, hz⟩

def wedgeSetoid : Setoid (Fin 6 × (Fin 2 → I)) := ⟨wedgeRel, wedgeRel_equiv⟩

def Y : Type := Quotient wedgeSetoid

instance : TopologicalSpace Y := inferInstanceAs (TopologicalSpace (Quotient wedgeSetoid))

noncomputable def qY : C(Fin 6 × (Fin 2 → I), Y) :=
  ⟨Quotient.mk wedgeSetoid, continuous_quotient_mk'⟩

noncomputable def baseY : Y := qY (0, fun _ => 0)

lemma qY_boundary {f : Fin 6} {u : Fin 2 → I} (hu : u ∈ Cube.boundary (Fin 2)) :
    qY (f, u) = baseY :=
  Quotient.sound (Or.inr ⟨hu, ⟨0, Or.inl rfl⟩⟩)

noncomputable def ι (f : Fin 6) : GenLoop (Fin 2) Y baseY :=
  ⟨⟨fun u => qY (f, u), qY.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun _ hu => qY_boundary hu⟩

open Classical in
noncomputable def qA_fun (a : A) : Y :=
  if h : ∃ f : Fin 6, a ∈ pentA f '' closedBall (0 : Fin 2 → ℝ) 1 then
    let f := Classical.choose h
    qY (f, toUnitSquare ((pentHomeo f).symm ⟨a, Classical.choose_spec h⟩).1)
  else baseY

open Classical in
lemma qA_pentA {f : Fin 6} {p : Fin 2 → ℝ} (hp : p ∈ closedBall (0 : Fin 2 → ℝ) 1) :
    qA_fun (pentA f p) = ι f (toUnitSquare p) := by
  have hex : ∃ f' : Fin 6, pentA f p ∈ pentA f' '' closedBall (0 : Fin 2 → ℝ) 1 := ⟨f, p, hp, rfl⟩
  dsimp [qA_fun]; rw [dif_pos hex]
  have haux : ∀ (f' : Fin 6) (hf' : pentA f p ∈ pentA f' '' closedBall (0 : Fin 2 → ℝ) 1),
      qY (f', toUnitSquare ((pentHomeo f').symm ⟨pentA f p, hf'⟩).1) = ι f (toUnitSquare p) := by
    intro f' hf'
    let p' := ((pentHomeo f').symm ⟨pentA f p, hf'⟩).1
    have hp' : p' ∈ closedBall (0 : Fin 2 → ℝ) 1 :=
      ((pentHomeo f').symm ⟨pentA f p, hf'⟩).2
    have heq : pentA f' p' = pentA f p :=
      congrArg Subtype.val ((pentHomeo f').right_inv ⟨pentA f p, hf'⟩)
    by_cases hp_sp : p ∈ sphere (0 : Fin 2 → ℝ) 1
    · have hA1 : pentA f p ∈ A1 := pentA_sphere_mem_A1 hp_sp
      have hp'_sp : p' ∈ sphere (0 : Fin 2 → ℝ) 1 := by
        rw [Metric.mem_sphere]
        rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hp') with hlt | he
        · exfalso; exact pentA_ball_ne_A1 hlt hA1 heq
        · exact he
      exact (qY_boundary (toUnitSquare_mem_boundary_iff.mpr (Metric.mem_sphere.mp hp'_sp).ge)).trans
        (qY_boundary (toUnitSquare_mem_boundary_iff.mpr (Metric.mem_sphere.mp hp_sp).ge)).symm
    · have hp_ball : p ∈ ball (0 : Fin 2 → ℝ) 1 := by
        rw [Metric.mem_ball]; rw [Metric.mem_sphere] at hp_sp
        exact lt_of_le_of_ne (Metric.mem_closedBall.mp hp) hp_sp
      obtain ⟨hf_eq, hp_eq⟩ := pentA_ball_injOn f f' hp_ball hp' heq.symm
      subst hf_eq
      change qY (f, toUnitSquare p') = qY (f, toUnitSquare p)
      rw [hp_eq]
  exact haux (Classical.choose hex) (Classical.choose_spec hex)

lemma continuous_qA_fun : Continuous qA_fun := by
  refine continuous_of_closedCover_subtype
    (fun f : Fin 6 => pentA f '' closedBall (0 : Fin 2 → ℝ) 1)
    (fun f => (IsCompact.image (isCompact_closedBall 0 1) (pentA f).continuous).isClosed)
    (by
      ext a; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨f, p, hp, rfl⟩ := A_covered_by_pentA a
      exact ⟨f, p, hp, rfl⟩)
    (fun f x => ι f (toUnitSquare ((pentHomeo f).symm x).1))
    (fun f => (ι f).1.continuous.comp (continuous_toUnitSquare.comp
      (continuous_subtype_val.comp (pentHomeo f).symm.continuous)))
    qA_fun ?_
  intro f ⟨a, ha⟩
  let qpt := (pentHomeo f).symm ⟨a, ha⟩
  have hr : pentA f qpt.1 = a := congrArg Subtype.val ((pentHomeo f).right_inv ⟨a, ha⟩)
  have hsub : (⟨a, ha⟩ : pentA f '' closedBall (0 : Fin 2 → ℝ) 1) = ⟨pentA f qpt.1, ⟨qpt.1, qpt.2, rfl⟩⟩ :=
    Subtype.ext hr.symm
  rw [hsub]
  dsimp only
  rw [qA_pentA qpt.2]
  refine congrArg (fun z : closedBall (0 : Fin 2 → ℝ) 1 => ι f (toUnitSquare z.1)) (Subtype.ext ?_)
  symm
  have hr2 : pentA f ((pentHomeo f).symm ⟨pentA f qpt.1, ⟨qpt.1, qpt.2, rfl⟩⟩).1 = pentA f qpt.1 :=
    congrArg Subtype.val ((pentHomeo f).right_inv ⟨pentA f qpt.1, ⟨qpt.1, qpt.2, rfl⟩⟩)
  exact pentA_injOn_closedBall f ((pentHomeo f).symm ⟨pentA f qpt.1, ⟨qpt.1, qpt.2, rfl⟩⟩).2 qpt.2 hr2

noncomputable def qA : C(A, Y) := ⟨qA_fun, continuous_qA_fun⟩

lemma qA_mem_A1 {a : A} (ha : a ∈ A1) : qA a = baseY := by
  obtain ⟨f, p, hp, rfl⟩ := A_covered_by_pentA a
  have hp_sp : p ∈ sphere (0 : Fin 2 → ℝ) 1 := by
    rw [Metric.mem_sphere]
    rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hp) with hlt | he
    · exfalso; exact pentA_ball_ne_A1 hlt ha rfl
    · exact he
  exact (qA_pentA hp).trans ((ι f).2 _ (toUnitSquare_mem_boundary_iff.mpr (Metric.mem_sphere.mp hp_sp).ge))

noncomputable def q : C(X, Y) :=
  ⟨Quotient.lift (Sum.elim qA (fun _ => baseY)) (by
    intro x y h
    rcases x with ax | ⟨bx, sx⟩ <;> rcases y with ay | ⟨by_, sy⟩
    · exact congrArg qA h
    · change qA ax = baseY; rw [h.2]; exact qA_mem_A1 by_.2
    · change baseY = qA ay; rw [h.2]; exact (qA_mem_A1 bx.2).symm
    · rfl),
    Continuous.quotient_lift (continuous_sum_dom.mpr ⟨by simpa using qA.continuous, continuous_const⟩) _⟩

lemma q_inlX (a : A) : q (inlX a) = qA a := rfl
lemma q_coneX (b : A1) (s : I) : q (coneX (b, s)) = baseY := rfl

private noncomputable def s_pent_left (f : Fin 6) (u : Fin 2 → I) : X :=
  inlX (pentA f ((2 : ℝ) • fromUnitSquare u))

private noncomputable def s_pent_right (f : Fin 6) (u : Fin 2 → I) : X :=
  let qpt := fromUnitSquare u
  let r := dist qpt 0
  if h : 1 / 2 ≤ r then
    coneX (⟨pentA f (dirUnit (1 / 2) qpt), pentA_sphere_mem_A1 (dirUnit_mem_sphere (by norm_num) h)⟩,
      clampI (2 * r - 1))
  else apex

private lemma continuous_s_pent_right_sub (f : Fin 6) :
    Continuous (fun u : {z : Fin 2 → I // 1 / 2 ≤ dist (fromUnitSquare z) 0} =>
      coneX (⟨pentA f (dirUnit (1 / 2) (fromUnitSquare u.1)),
        pentA_sphere_mem_A1 (dirUnit_mem_sphere (by norm_num) u.2)⟩,
        clampI (2 * dist (fromUnitSquare u.1) 0 - 1))) := by
  refine coneX.continuous.comp (Continuous.prodMk ?_ ?_)
  · refine Continuous.subtype_mk ((pentA f).continuous.comp ((continuous_dirUnit (by norm_num)).comp
      (continuous_fromUnitSquare.comp continuous_subtype_val))) _
  · exact continuous_clampI.comp ((continuous_const.mul
      ((continuous_fromUnitSquare.comp continuous_subtype_val).dist continuous_const)).sub continuous_const)

private noncomputable def s_pent_fun (f : Fin 6) (u : Fin 2 → I) : X :=
  if dist (fromUnitSquare u) 0 ≤ 1 / 2 then s_pent_left f u else s_pent_right f u

private lemma continuous_s_pent_fun (f : Fin 6) : Continuous (s_pent_fun f) := by
  let C : Fin 2 → Set (Fin 2 → I) := fun k =>
    match k with
    | ⟨0, _⟩ => {u | dist (fromUnitSquare u) 0 ≤ 1 / 2}
    | ⟨1, _⟩ => {u | 1 / 2 ≤ dist (fromUnitSquare u) 0}
  refine continuous_of_closedCover_subtype C ?_ ?_
    (fun k => match k with
      | ⟨0, _⟩ => fun u => s_pent_left f u.1
      | ⟨1, _⟩ => fun u => coneX (⟨pentA f (dirUnit (1 / 2) (fromUnitSquare u.1)),
          pentA_sphere_mem_A1 (dirUnit_mem_sphere (by norm_num) u.2)⟩,
          clampI (2 * dist (fromUnitSquare u.1) 0 - 1))) ?_ (s_pent_fun f) ?_
  · intro k; fin_cases k
    · exact isClosed_le (continuous_fromUnitSquare.dist continuous_const) continuous_const
    · exact isClosed_le continuous_const (continuous_fromUnitSquare.dist continuous_const)
  · ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_total (dist (fromUnitSquare u) 0) (1 / 2) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · intro k; fin_cases k
    · exact (inlX.continuous.comp ((pentA f).continuous.comp
        ((continuous_const (y := (2 : ℝ))).smul continuous_fromUnitSquare))).comp continuous_subtype_val
    · exact continuous_s_pent_right_sub f
  · intro k ⟨u, hu⟩; fin_cases k
    · change s_pent_fun f u = s_pent_left f u
      have hu' : dist (fromUnitSquare u) 0 ≤ 1 / 2 := hu
      dsimp [s_pent_fun]; rw [if_pos hu']
    · change s_pent_fun f u = _
      have hu' : 1 / 2 ≤ dist (fromUnitSquare u) 0 := hu
      dsimp [s_pent_fun]
      by_cases hle : dist (fromUnitSquare u) 0 ≤ 1 / 2
      · rw [if_pos hle]
        have heq : dist (fromUnitSquare u) 0 = 1 / 2 := le_antisymm hle hu'
        have hcl : clampI (2 * dist (fromUnitSquare u) 0 - 1) = 0 := clampI_of_nonpos (by linarith)
        have hdir : dirUnit (1 / 2) (fromUnitSquare u) = (2 : ℝ) • fromUnitSquare u := by
          rw [dirUnit_eq_inv_smul (by norm_num) hu', heq]; norm_num
        rw [hcl, coneX_zero]
        dsimp [s_pent_left]
        exact congrArg inlX (congrArg (pentA f) hdir.symm)
      · rw [if_neg hle]; dsimp [s_pent_right]; rw [dif_pos hu']

noncomputable def s_pent (f : Fin 6) : C(Fin 2 → I, X) :=
  ⟨s_pent_fun f, continuous_s_pent_fun f⟩

lemma s_pent_apply_le {f : Fin 6} {u : Fin 2 → I} (hu : dist (fromUnitSquare u) 0 ≤ 1 / 2) :
    s_pent f u = inlX (pentA f ((2 : ℝ) • fromUnitSquare u)) := by
  change s_pent_fun f u = _; dsimp [s_pent_fun]; rw [if_pos hu]; rfl

lemma s_pent_apply_ge {f : Fin 6} {u : Fin 2 → I} (hu : 1 / 2 ≤ dist (fromUnitSquare u) 0) :
    s_pent f u = coneX (⟨pentA f ((dist (fromUnitSquare u) 0)⁻¹ • fromUnitSquare u),
      pentA_sphere_mem_A1 (by rw [← dirUnit_eq_inv_smul (by norm_num) hu]; exact dirUnit_mem_sphere (by norm_num) hu)⟩,
      clampI (2 * dist (fromUnitSquare u) 0 - 1)) := by
  by_cases hle : dist (fromUnitSquare u) 0 ≤ 1 / 2
  · have heq : dist (fromUnitSquare u) 0 = 1 / 2 := le_antisymm hle hu
    rw [s_pent_apply_le hle, show clampI (2 * dist (fromUnitSquare u) 0 - 1) = 0 from clampI_of_nonpos (by linarith),
      coneX_zero]
    have hpt : (2 : ℝ) • fromUnitSquare u = (dist (fromUnitSquare u) 0)⁻¹ • fromUnitSquare u := by
      rw [heq]; norm_num
    exact congrArg inlX (congrArg (pentA f) hpt)
  · change s_pent_fun f u = _
    dsimp [s_pent_fun, s_pent_right]
    rw [if_neg hle, dif_pos hu]
    refine congrArg coneX (Prod.ext (Subtype.ext ?_) rfl)
    exact congrArg (pentA f) (dirUnit_eq_inv_smul (by norm_num) hu)

lemma s_pent_boundary {f : Fin 6} {u : Fin 2 → I} (hu : u ∈ Cube.boundary (Fin 2)) :
    s_pent f u = apex := by
  have hd : dist (fromUnitSquare u) 0 = 1 := Metric.mem_sphere.mp (fromUnitSquare_mem_sphere_iff.mpr hu)
  rw [s_pent_apply_ge (by linarith), show clampI (2 * dist (fromUnitSquare u) 0 - 1) = 1 from clampI_of_one_le (by linarith)]
  exact coneX_one _ _

noncomputable def s_raw_fun (z : Fin 6 × (Fin 2 → I)) : X := s_pent z.1 z.2

lemma continuous_s_raw_fun : Continuous s_raw_fun := by
  refine continuous_of_closedCover_subtype (fun f : Fin 6 => {z : Fin 6 × (Fin 2 → I) | z.1 = f})
    (fun f => isClosed_singleton.preimage continuous_fst)
    (by ext z; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact ⟨z.1, rfl⟩)
    (fun f z => s_pent f z.1.2)
    (fun f => (s_pent f).continuous.comp (continuous_snd.comp continuous_subtype_val))
    s_raw_fun ?_
  intro f ⟨⟨f', u⟩, hf⟩; change f' = f at hf; subst hf; rfl

noncomputable def s : C(Y, X) :=
  ⟨Quotient.lift s_raw_fun (by
    rintro ⟨f1, u1⟩ ⟨f2, u2⟩ (heq | ⟨hu1, hu2⟩)
    · rw [heq]
    · exact (s_pent_boundary hu1).trans (s_pent_boundary hu2).symm),
    Continuous.quotient_lift continuous_s_raw_fun _⟩

lemma s_qY (f : Fin 6) (u : Fin 2 → I) : s (qY (f, u)) = s_pent f u := rfl

private noncomputable def slide_right (f : Fin 6) (x : {z : I × closedBall (0 : Fin 2 → ℝ) 1 //
    1 ≤ (1 + (z.1 : ℝ)) * dist z.2.1 0}) : X :=
  have h12 : 1 / 2 ≤ dist x.1.2.1 0 := by
    have ht : (1 + (x.1.1 : ℝ)) ≤ 2 := by linarith [x.1.1.2.2]
    have h0 : 0 ≤ dist x.1.2.1 0 := dist_nonneg
    nlinarith [x.2]
  coneX (⟨pentA f (dirUnit (1 / 2) x.1.2.1), pentA_sphere_mem_A1 (dirUnit_mem_sphere (by norm_num) h12)⟩,
    clampI ((1 + (x.1.1 : ℝ)) * dist x.1.2.1 0 - 1))

private lemma continuous_slide_right (f : Fin 6) : Continuous (slide_right f) := by
  refine coneX.continuous.comp (Continuous.prodMk ?_ ?_)
  · refine Continuous.subtype_mk ((pentA f).continuous.comp ((continuous_dirUnit (by norm_num)).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))) _
  · exact continuous_clampI.comp (((continuous_const.add (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))).mul
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).dist continuous_const)).sub continuous_const)

private noncomputable def slide_pent_fun (f : Fin 6) (z : I × closedBall (0 : Fin 2 → ℝ) 1) : X :=
  if h : 1 ≤ (1 + (z.1 : ℝ)) * dist z.2.1 0 then slide_right f ⟨z, h⟩
  else inlX (pentA f ((1 + (z.1 : ℝ)) • z.2.1))

private lemma continuous_slide_pent_fun (f : Fin 6) : Continuous (slide_pent_fun f) := by
  let D := I × closedBall (0 : Fin 2 → ℝ) 1
  let prodR : D → ℝ := fun z => (1 + (z.1 : ℝ)) * dist z.2.1 0
  have hprod : Continuous prodR :=
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).dist continuous_const)
  let C : Fin 2 → Set D := fun k =>
    match k with
    | ⟨0, _⟩ => {z | prodR z ≤ 1}
    | ⟨1, _⟩ => {z | 1 ≤ prodR z}
  refine continuous_of_closedCover_subtype C ?_ ?_
    (fun k => match k with
      | ⟨0, _⟩ => fun z => inlX (pentA f ((1 + (z.1.1 : ℝ)) • z.1.2.1))
      | ⟨1, _⟩ => fun z => slide_right f ⟨z.1, z.2⟩) ?_ (slide_pent_fun f) ?_
  · intro k; fin_cases k
    · exact isClosed_le hprod continuous_const
    · exact isClosed_le continuous_const hprod
  · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_total (prodR z) 1 with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · intro k; fin_cases k
    · exact inlX.continuous.comp ((pentA f).continuous.comp
        (((continuous_const.add (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))
    · exact continuous_slide_right f
  · intro k ⟨z, hz⟩; fin_cases k
    · change slide_pent_fun f z = _
      dsimp [slide_pent_fun]
      by_cases h1 : 1 ≤ prodR z
      · rw [dif_pos h1]
        have heq : prodR z = 1 := le_antisymm hz h1
        have hht : clampI ((1 + (z.1 : ℝ)) * dist z.2.1 0 - 1) = 0 := clampI_of_nonpos (by linarith [heq])
        have h12 : 1 / 2 ≤ dist z.2.1 0 := by
          have ht : (1 + (z.1 : ℝ)) ≤ 2 := by linarith [z.1.2.2]
          have h0 : 0 ≤ dist z.2.1 0 := dist_nonneg
          nlinarith [heq]
        have hinv : (dist z.2.1 0)⁻¹ = 1 + (z.1 : ℝ) := by
          apply inv_eq_of_mul_eq_one_right
          rw [mul_comm]; exact heq
        dsimp [slide_right]; rw [hht, coneX_zero]
        exact congrArg inlX (congrArg (pentA f) (by rw [dirUnit_eq_inv_smul (by norm_num) h12, hinv]))
      · rw [dif_neg h1]
    · change slide_pent_fun f z = _
      dsimp [slide_pent_fun]
      have hz' : 1 ≤ (1 + (z.1 : ℝ)) * dist z.2.1 0 := hz
      rw [dif_pos hz']

private noncomputable def slide_pent (f : Fin 6) : C(I × closedBall (0 : Fin 2 → ℝ) 1, X) :=
  ⟨slide_pent_fun f, continuous_slide_pent_fun f⟩

private lemma slide_pent_zero (f : Fin 6) (p : closedBall (0 : Fin 2 → ℝ) 1) :
    slide_pent f (0, p) = inlX (pentA f p.1) := by
  change slide_pent_fun f (0, p) = _
  dsimp [slide_pent_fun]
  have hp : (1 + (0 : ℝ)) * dist p.1 0 ≤ 1 := by
    simpa using Metric.mem_closedBall.mp p.2
  by_cases h1 : 1 ≤ (1 + (0 : ℝ)) * dist p.1 0
  · rw [dif_pos h1]
    have hd : dist p.1 0 = 1 := by linarith
    dsimp [slide_right]
    rw [show clampI ((1 + (0 : ℝ)) * dist p.1 0 - 1) = 0 from clampI_of_nonpos (by linarith), coneX_zero]
    exact congrArg inlX (congrArg (pentA f) (by rw [dirUnit_eq_inv_smul (by norm_num) (by linarith), hd, inv_one, one_smul]))
  · rw [dif_neg h1]; simp

private lemma slide_pent_one (f : Fin 6) (p : closedBall (0 : Fin 2 → ℝ) 1) :
    slide_pent f (1, p) = s_pent f (toUnitSquare p.1) := by
  have hf : fromUnitSquare (toUnitSquare p.1) = p.1 := fromUnitSquare_toUnitSquare p.2
  change slide_pent_fun f (1, p) = _
  dsimp [slide_pent_fun]
  rcases le_total (dist p.1 0) (1 / 2) with h12 | h12
  · rw [s_pent_apply_le (by rw [hf]; exact h12), hf]
    rcases lt_or_eq_of_le h12 with hlt | heq
    · have hnot : ¬(1 ≤ (1 + (1 : ℝ)) * dist p.1 0) := by linarith
      rw [dif_neg hnot, show (1 + (1 : ℝ)) = 2 by ring]
    · have h1 : 1 ≤ (1 + (1 : ℝ)) * dist p.1 0 := by linarith
      rw [dif_pos h1]; dsimp [slide_right]
      rw [show clampI ((1 + (1 : ℝ)) * dist p.1 0 - 1) = 0 from clampI_of_nonpos (by linarith), coneX_zero]
      exact congrArg inlX (congrArg (pentA f) (by rw [dirUnit_eq_inv_smul (by norm_num) (by linarith), heq]; norm_num))
  · have hge : 1 / 2 ≤ dist (fromUnitSquare (toUnitSquare p.1)) 0 := by rwa [hf]
    have h1 : 1 ≤ (1 + (1 : ℝ)) * dist p.1 0 := by linarith
    rw [dif_pos h1, s_pent_apply_ge hge]
    dsimp [slide_right]
    refine congrArg coneX (Prod.ext (Subtype.ext ?_) ?_)
    · dsimp only; rw [dirUnit_eq_inv_smul (by norm_num) h12, hf]
    · ext; dsimp only; rw [hf]; simp only [clampI]; ring_nf

private lemma slide_pent_sphere (f : Fin 6) (t : I) {p : Fin 2 → ℝ} (hp : p ∈ sphere (0 : Fin 2 → ℝ) 1) :
    slide_pent f (t, ⟨p, Metric.sphere_subset_closedBall hp⟩) = coneX (⟨pentA f p, pentA_sphere_mem_A1 hp⟩, t) := by
  have hd : dist p 0 = 1 := Metric.mem_sphere.mp hp
  have h1 : 1 ≤ (1 + (t : ℝ)) * dist p 0 := by rw [hd, mul_one]; linarith [t.2.1]
  change slide_pent_fun f _ = _
  dsimp [slide_pent_fun, slide_right]
  rw [dif_pos h1]
  refine congrArg coneX (Prod.ext (Subtype.ext ?_) ?_)
  · exact congrArg (pentA f) (by rw [dirUnit_eq_inv_smul (by norm_num) (by linarith), hd, inv_one, one_smul])
  · ext; rw [hd, mul_one, show 1 + (t : ℝ) - 1 = t.1 by ring, clampI_eq_self_of_mem t.2.1 t.2.2]

open Classical in
private noncomputable def H_slide_fun (z : I × A) : X :=
  if h : ∃ f : Fin 6, z.2 ∈ pentA f '' closedBall (0 : Fin 2 → ℝ) 1 then
    let f := Classical.choose h
    slide_pent f (z.1, (pentHomeo f).symm ⟨z.2, Classical.choose_spec h⟩)
  else apex

open Classical in
private lemma H_slide_fun_pent {f : Fin 6} (t : I) {p : Fin 2 → ℝ} (hp : p ∈ closedBall (0 : Fin 2 → ℝ) 1) :
    H_slide_fun (t, pentA f p) = slide_pent f (t, ⟨p, hp⟩) := by
  have hex : ∃ f' : Fin 6, pentA f p ∈ pentA f' '' closedBall (0 : Fin 2 → ℝ) 1 := ⟨f, p, hp, rfl⟩
  dsimp [H_slide_fun]; rw [dif_pos hex]
  have haux : ∀ (f' : Fin 6) (hf' : pentA f p ∈ pentA f' '' closedBall (0 : Fin 2 → ℝ) 1),
      slide_pent f' (t, (pentHomeo f').symm ⟨pentA f p, hf'⟩) = slide_pent f (t, ⟨p, hp⟩) := by
    intro f' hf'
    let p' := (pentHomeo f').symm ⟨pentA f p, hf'⟩
    have heq : pentA f' p'.1 = pentA f p :=
      congrArg Subtype.val ((pentHomeo f').right_inv ⟨pentA f p, hf'⟩)
    by_cases hp_sp : p ∈ sphere (0 : Fin 2 → ℝ) 1
    · have hA1 : pentA f p ∈ A1 := pentA_sphere_mem_A1 hp_sp
      have hp'_sp : p'.1 ∈ sphere (0 : Fin 2 → ℝ) 1 := by
        rw [Metric.mem_sphere]
        rcases lt_or_eq_of_le (Metric.mem_closedBall.mp p'.2) with hlt | he
        · exfalso; exact pentA_ball_ne_A1 hlt hA1 heq
        · exact he
      change slide_pent f' (t, ⟨p'.1, Metric.sphere_subset_closedBall hp'_sp⟩) = _
      rw [slide_pent_sphere f' t hp'_sp, slide_pent_sphere f t hp_sp]
      refine congrArg coneX (Prod.ext (Subtype.ext heq) rfl)
    · have hp_ball : p ∈ ball (0 : Fin 2 → ℝ) 1 := by
        rw [Metric.mem_ball]; rw [Metric.mem_sphere] at hp_sp
        exact lt_of_le_of_ne (Metric.mem_closedBall.mp hp) hp_sp
      obtain ⟨hf_eq, hp_eq⟩ := pentA_ball_injOn f f' hp_ball p'.2 heq.symm
      subst hf_eq
      have hp_sub : p' = ⟨p, hp⟩ := Subtype.ext hp_eq.symm
      change slide_pent f (t, p') = _
      rw [hp_sub]
  exact haux (Classical.choose hex) (Classical.choose_spec hex)

private lemma continuous_H_slide_fun : Continuous H_slide_fun := by
  refine continuous_of_closedCover_subtype
    (fun f : Fin 6 => (Set.univ : Set I) ×ˢ (pentA f '' closedBall (0 : Fin 2 → ℝ) 1))
    (fun f => isClosed_univ.prod (IsCompact.image (isCompact_closedBall 0 1) (pentA f).continuous).isClosed)
    (by
      ext ⟨t, a⟩; simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, true_and, iff_true]
      obtain ⟨f, p, hp, rfl⟩ := A_covered_by_pentA a
      exact ⟨f, p, hp, rfl⟩)
    (fun f z => slide_pent f (z.1.1, (pentHomeo f).symm ⟨z.1.2, z.2.2⟩))
    (fun f => (slide_pent f).continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((pentHomeo f).symm.continuous.comp (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))))
    H_slide_fun ?_
  intro f ⟨⟨t, a⟩, ha⟩
  let qpt := (pentHomeo f).symm ⟨a, ha.2⟩
  have hr : pentA f qpt.1 = a := congrArg Subtype.val ((pentHomeo f).right_inv ⟨a, ha.2⟩)
  have hsub : (⟨(t, a), ha⟩ : ((Set.univ : Set I) ×ˢ (pentA f '' closedBall (0 : Fin 2 → ℝ) 1))) =
      ⟨(t, pentA f qpt.1), ⟨trivial, qpt.1, qpt.2, rfl⟩⟩ := Subtype.ext (Prod.ext rfl hr.symm)
  rw [hsub]
  dsimp only
  rw [H_slide_fun_pent t qpt.2]
  refine congrArg (fun x : closedBall (0 : Fin 2 → ℝ) 1 => slide_pent f (t, x)) (Subtype.ext ?_)
  symm
  exact pentA_injOn_closedBall f ((pentHomeo f).symm ⟨pentA f qpt.1, ⟨qpt.1, qpt.2, rfl⟩⟩).2 qpt.2
    (congrArg Subtype.val ((pentHomeo f).right_inv ⟨pentA f qpt.1, ⟨qpt.1, qpt.2, rfl⟩⟩))

theorem inlX_homotopic_sq : inlX.Homotopic (s.comp (q.comp inlX)) := by
  refine ⟨⟨⟨H_slide_fun, continuous_H_slide_fun⟩, ?_, ?_⟩⟩
  · intro a
    obtain ⟨f, p, hp, rfl⟩ := A_covered_by_pentA a
    dsimp; rw [H_slide_fun_pent 0 hp, slide_pent_zero]
  · intro a
    obtain ⟨f, p, hp, rfl⟩ := A_covered_by_pentA a
    dsimp; rw [H_slide_fun_pent 1 hp, slide_pent_one]
    change s_pent f (toUnitSquare p) = s (qA_fun (pentA f p))
    rw [qA_pentA hp]; rfl

/-! ## Part 2: Symmetries in `HomotopyGroup (Fin 2) Y baseY` (no trigonometry) -/

noncomputable def mkPi (g : GenLoop (Fin 2) Y baseY) : HomotopyGroup (Fin 2) Y baseY :=
  Quotient.mk (GenLoop.Homotopic.setoid (Fin 2) baseY) g

lemma mkPi_const : mkPi GenLoop.const = 1 := HomotopyGroup.one_def.symm

lemma mkPi_transAt (i : Fin 2) (f g : GenLoop (Fin 2) Y baseY) :
    mkPi (GenLoop.transAt i f g) = mkPi g * mkPi f := (HomotopyGroup.mul_spec).symm

lemma mkPi_symmAt (i : Fin 2) (f : GenLoop (Fin 2) Y baseY) :
    mkPi (GenLoop.symmAt i f) = (mkPi f)⁻¹ := (HomotopyGroup.inv_spec).symm

noncomputable def rot90 (g : GenLoop (Fin 2) Y baseY) : GenLoop (Fin 2) Y baseY :=
  ⟨⟨fun u => g ![σ (u 1), u 0], g.1.continuous.comp (continuous_pi fun i => by
    fin_cases i
    · exact unitInterval.continuous_symm.comp (continuous_apply 1)
    · exact continuous_apply 0)⟩,
  by
    rintro u ⟨i, hi | hi⟩ <;> refine g.2 _ ?_
    · fin_cases i
      · exact ⟨1, Or.inl hi⟩
      · refine ⟨0, Or.inr (Subtype.ext ?_)⟩; change 1 - (u 1 : ℝ) = 1; rw [show u 1 = 0 from hi]; norm_num
    · fin_cases i
      · exact ⟨1, Or.inr hi⟩
      · refine ⟨0, Or.inl (Subtype.ext ?_)⟩; change 1 - (u 1 : ℝ) = 0; rw [show u 1 = 1 from hi]; norm_num⟩

noncomputable def swap (g : GenLoop (Fin 2) Y baseY) : GenLoop (Fin 2) Y baseY :=
  ⟨⟨fun u => g ![u 1, u 0], g.1.continuous.comp (continuous_pi fun i => by
    fin_cases i
    · exact continuous_apply 1
    · exact continuous_apply 0)⟩,
  by
    rintro u ⟨i, hi | hi⟩ <;> refine g.2 _ ?_
    · fin_cases i
      · exact ⟨1, Or.inl hi⟩
      · exact ⟨0, Or.inl hi⟩
    · fin_cases i
      · exact ⟨1, Or.inr hi⟩
      · exact ⟨0, Or.inr hi⟩⟩

lemma swap_eq_symmAt_rot90 (g : GenLoop (Fin 2) Y baseY) :
    swap g = GenLoop.symmAt 1 (rot90 g) := by
  ext u
  dsimp [swap]
  rw [GenLoop.symmAt, GenLoop.coe_copy]
  dsimp [rot90]
  exact congrArg (g : (Fin 2 → I) → Y) (by funext i; fin_cases i <;> simp)

noncomputable def rot180 (g : GenLoop (Fin 2) Y baseY) : GenLoop (Fin 2) Y baseY :=
  GenLoop.symmAt 0 (GenLoop.symmAt 1 g)

private noncomputable def expandLoop (g : GenLoop (Fin 2) Y baseY) : GenLoop (Fin 2) Y baseY :=
  ⟨⟨fun u => g (toUnitSquare (clampP ((2 : ℝ) • fromUnitSquare u))),
    g.1.continuous.comp (continuous_toUnitSquare.comp (continuous_clampP.comp
      ((continuous_const (y := (2 : ℝ))).smul continuous_fromUnitSquare)))⟩,
  by
    intro u hu
    refine g.2 _ (toUnitSquare_mem_boundary_iff.mpr ?_)
    have hsp := fromUnitSquare_mem_sphere_iff.mpr hu
    rw [Metric.mem_sphere, dist_zero_fin2_eq] at hsp
    have h2 : 1 ≤ dist ((2 : ℝ) • fromUnitSquare u) 0 := by
      rw [dist_zero_fin2_eq]
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rcases le_max_iff.mp hsp.ge with h0 | h1
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
    exact (Metric.mem_sphere.mp (clampP_mem_sphere_of_one_le h2)).ge⟩

private lemma expandLoop_homotopic (g : GenLoop (Fin 2) Y baseY) :
    GenLoop.Homotopic g (expandLoop g) := by
  refine ⟨{
    toFun := fun (t, u) => g (toUnitSquare (clampP ((1 + (t : ℝ)) • fromUnitSquare u)))
    continuous_toFun := g.1.continuous.comp (continuous_toUnitSquare.comp (continuous_clampP.comp
      ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_fromUnitSquare.comp continuous_snd))))
    map_zero_left := fun u => by
      dsimp
      rw [show (1 + (0 : ℝ)) • fromUnitSquare u = fromUnitSquare u by simp,
        clampP_eq_self (fromUnitSquare_mem_closedBall u), toUnitSquare_fromUnitSquare]
    map_one_left := fun u => by
      dsimp [expandLoop]
      rw [show (1 + (1 : ℝ)) = (2 : ℝ) by norm_num]
    prop' := fun t u hu => by
      dsimp
      have hsp := fromUnitSquare_mem_sphere_iff.mpr hu
      rw [Metric.mem_sphere, dist_zero_fin2_eq] at hsp
      have ht1 : 1 ≤ 1 + (t : ℝ) := by linarith [t.2.1]
      have htpos : 0 < 1 + (t : ℝ) := by linarith
      have hge : 1 ≤ dist ((1 + (t : ℝ)) • fromUnitSquare u) 0 := by
        rw [dist_zero_fin2_eq]
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos htpos]
        rcases le_max_iff.mp hsp.ge with h0 | h1
        · exact le_max_of_le_left (by nlinarith)
        · exact le_max_of_le_right (by nlinarith)
      exact (g.2 _ (toUnitSquare_mem_boundary_iff.mpr (Metric.mem_sphere.mp (clampP_mem_sphere_of_one_le hge)).ge)).trans
        (g.2 u hu).symm
  }⟩

private lemma max_abs_rotM {t : I} {p : Fin 2 → ℝ} (hp : max |p 0| |p 1| = 1) :
    1 ≤ max |2 * ((1 - (t : ℝ)) * p 0 - (t : ℝ) * p 1)| |2 * ((t : ℝ) * p 0 + (1 - (t : ℝ)) * p 1)| := by
  set c := 1 - (t : ℝ)
  set s := (t : ℝ)
  set m0 := c * p 0 - s * p 1
  set m1 := s * p 0 + c * p 1
  set M := max |m0| |m1|
  have hc0 : 0 ≤ c := by dsimp [c]; linarith [t.2.2]
  have hs0 : 0 ≤ s := t.2.1
  have hcs : c + s = 1 := by dsimp [c, s]; ring
  have hsq : 1 ≤ 2 * (c ^ 2 + s ^ 2) := by
    have : 2 * (c ^ 2 + s ^ 2) = (c + s) ^ 2 + (c - s) ^ 2 := by ring
    rw [this, hcs]; nlinarith [sq_nonneg (c - s)]
  have hm0 : (c ^ 2 + s ^ 2) * |p 0| ≤ M := by
    have heq : (c ^ 2 + s ^ 2) * p 0 = c * m0 + s * m1 := by dsimp [m0, m1]; ring
    have hcpos : 0 ≤ c ^ 2 + s ^ 2 := by positivity
    calc (c ^ 2 + s ^ 2) * |p 0| = |(c ^ 2 + s ^ 2) * p 0| := by rw [abs_mul, abs_of_nonneg hcpos]
      _ = |c * m0 + s * m1| := by rw [heq]
      _ ≤ |c * m0| + |s * m1| := abs_add_le _ _
      _ = c * |m0| + s * |m1| := by rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hs0]
      _ ≤ c * M + s * M := by gcongr; exact le_max_left _ _; exact le_max_right _ _
      _ = M := by rw [← add_mul, hcs, one_mul]
  have hm1 : (c ^ 2 + s ^ 2) * |p 1| ≤ M := by
    have heq : (c ^ 2 + s ^ 2) * p 1 = -s * m0 + c * m1 := by dsimp [m0, m1]; ring
    have hcpos : 0 ≤ c ^ 2 + s ^ 2 := by positivity
    calc (c ^ 2 + s ^ 2) * |p 1| = |(c ^ 2 + s ^ 2) * p 1| := by rw [abs_mul, abs_of_nonneg hcpos]
      _ = |(-s) * m0 + c * m1| := by rw [heq]
      _ ≤ |(-s) * m0| + |c * m1| := abs_add_le _ _
      _ = s * |m0| + c * |m1| := by rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hs0, abs_of_nonneg hc0]
      _ ≤ s * M + c * M := by gcongr; exact le_max_left _ _; exact le_max_right _ _
      _ = M := by rw [← add_mul, add_comm s c, hcs, one_mul]
  have hM : c ^ 2 + s ^ 2 ≤ M := by
    rcases max_cases |p 0| |p 1| with ⟨_, _⟩ | ⟨_, _⟩
    · simpa [show |p 0| = 1 by linarith] using hm0
    · simpa [show |p 1| = 1 by linarith] using hm1
  have hhalf : 1 / 2 ≤ max |m0| |m1| := by change 1 / 2 ≤ M; linarith
  rcases le_max_iff.mp hhalf with h | h
  · exact le_max_of_le_left (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  · exact le_max_of_le_right (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)

private lemma clampR_neg (x : ℝ) : clampR (-x) = -clampR x := by
  dsimp [clampR]
  rcases le_total x (-1) with h1 | h1
  · rw [max_eq_right (by linarith : (-1 : ℝ) ≤ -x), min_eq_left (by linarith : (1 : ℝ) ≤ -x),
      max_eq_left h1, min_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]; ring
  · rcases le_total x 1 with h2 | h2
    · rw [max_eq_right (by linarith : (-1 : ℝ) ≤ -x), min_eq_right (by linarith : -x ≤ 1),
        max_eq_right h1, min_eq_right h2]
    · rw [max_eq_left (by linarith : -x ≤ -1), min_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
        max_eq_right h1, min_eq_left h2]

private lemma toUnitSquare_neg_swap (p : Fin 2 → ℝ) :
    toUnitSquare ![-(p 1), p 0] = ![σ (toUnitSquare p 1), toUnitSquare p 0] := by
  funext i; fin_cases i
  · dsimp [toUnitSquare]
    rw [show (-p 1 + 1) / 2 = 1 - (p 1 + 1) / 2 by ring, ← sigma_clampI]
  · rfl

private lemma clampP_neg_swap (p : Fin 2 → ℝ) :
    clampP ![-(p 1), p 0] = ![-(clampP p 1), clampP p 0] := by
  funext i; fin_cases i
  · dsimp [clampP]; exact clampR_neg (p 1)
  · rfl

lemma mkPi_rot90 (g : GenLoop (Fin 2) Y baseY) : mkPi (rot90 g) = mkPi g := by
  have h1 : GenLoop.Homotopic g (expandLoop g) := expandLoop_homotopic g
  have h2 : GenLoop.Homotopic (rot90 g) (expandLoop (rot90 g)) := expandLoop_homotopic (rot90 g)
  let M : I × (Fin 2 → I) → Fin 2 → ℝ := fun (t, u) =>
    ![(1 - (t : ℝ)) * fromUnitSquare u 0 - (t : ℝ) * fromUnitSquare u 1,
      (t : ℝ) * fromUnitSquare u 0 + (1 - (t : ℝ)) * fromUnitSquare u 1]
  have hf0 : Continuous (fun z : I × (Fin 2 → I) => fromUnitSquare z.2 0) :=
    (continuous_const.mul (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd))).sub continuous_const
  have hf1 : Continuous (fun z : I × (Fin 2 → I) => fromUnitSquare z.2 1) :=
    (continuous_const.mul (continuous_subtype_val.comp ((continuous_apply 1).comp continuous_snd))).sub continuous_const
  have ht : Continuous (fun z : I × (Fin 2 → I) => (z.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hMcont : Continuous M := continuous_pi fun i => by
    fin_cases i
    · exact ((continuous_const.sub ht).mul hf0).sub (ht.mul hf1)
    · exact (ht.mul hf0).add ((continuous_const.sub ht).mul hf1)
  have hmid : GenLoop.Homotopic (expandLoop g) (expandLoop (rot90 g)) := by
    refine ⟨{
      toFun := fun z => g (toUnitSquare (clampP ((2 : ℝ) • M z)))
      continuous_toFun := g.1.continuous.comp (continuous_toUnitSquare.comp (continuous_clampP.comp
        ((continuous_const (y := (2 : ℝ))).smul hMcont)))
      map_zero_left := fun u => by
        dsimp [expandLoop, M]
        congr 3; funext i; fin_cases i <;> simp
      map_one_left := fun u => by
        dsimp [expandLoop, rot90, M]
        have hM1 : (2 : ℝ) • ![(1 - (1 : ℝ)) * fromUnitSquare u 0 - (1 : ℝ) * fromUnitSquare u 1,
            (1 : ℝ) * fromUnitSquare u 0 + (1 - (1 : ℝ)) * fromUnitSquare u 1] =
            ![-((2 : ℝ) • fromUnitSquare u) 1, ((2 : ℝ) • fromUnitSquare u) 0] := by
          funext i; fin_cases i <;> simp
        rw [hM1, clampP_neg_swap ((2 : ℝ) • fromUnitSquare u), toUnitSquare_neg_swap]
        rfl
      prop' := fun t u hu => by
        dsimp
        have hsp := fromUnitSquare_mem_sphere_iff.mpr hu
        rw [Metric.mem_sphere, dist_zero_fin2_eq] at hsp
        have hge : 1 ≤ dist ((2 : ℝ) • M (t, u)) 0 := by
          rw [dist_zero_fin2_eq]
          simpa [M] using max_abs_rotM (t := t) hsp
        exact (g.2 _ (toUnitSquare_mem_boundary_iff.mpr (Metric.mem_sphere.mp (clampP_mem_sphere_of_one_le hge)).ge)).trans
          ((expandLoop g).2 u hu).symm
    }⟩
  exact Quotient.sound (h2.trans (h1.trans hmid).symm)

lemma mkPi_swap (g : GenLoop (Fin 2) Y baseY) : mkPi (swap g) = (mkPi g)⁻¹ := by
  rw [swap_eq_symmAt_rot90, mkPi_symmAt, mkPi_rot90]

lemma mkPi_rot180 (g : GenLoop (Fin 2) Y baseY) : mkPi (rot180 g) = mkPi g := by
  dsimp [rot180]; rw [mkPi_symmAt, mkPi_symmAt, inv_inv]

/-! ## Part 3: Edge loops `α e`, wall loops `β f k`, `K_A1`, and dyadic `G_f_dyadic f` -/

noncomputable def zpowLoop (g : GenLoop (Fin 2) Y baseY) (n : ℤ) : GenLoop (Fin 2) Y baseY :=
  if n = 1 then g else if n = -1 then GenLoop.symmAt 0 g else GenLoop.const

lemma Cpos_cases (e : Fin 10) (l : Fin 6) : Cpos e l = 0 ∨ Cpos e l = 1 ∨ Cpos e l = -1 := by
  fin_cases e <;> fin_cases l <;> simp [Cpos]

lemma mkPi_zpowLoop_Cpos (g : GenLoop (Fin 2) Y baseY) (e : Fin 10) (l : Fin 6) :
    mkPi (zpowLoop g (Cpos e l)) = mkPi g ^ (Cpos e l) := by
  rcases Cpos_cases e l with h | h | h
  · dsimp [zpowLoop]; rw [h, if_neg (by decide), if_neg (by decide), mkPi_const, zpow_zero]
  · dsimp [zpowLoop]; rw [h, if_pos rfl, zpow_one]
  · dsimp [zpowLoop]; rw [h, if_neg (by decide), if_pos rfl, mkPi_symmAt, zpow_neg_one]

noncomputable def α (e : Fin 10) : GenLoop (Fin 2) Y baseY :=
  GenLoop.transAt 0 (zpowLoop (ι 0) (Cpos e 0))
    (GenLoop.transAt 0 (zpowLoop (ι 1) (Cpos e 1))
      (GenLoop.transAt 0 (zpowLoop (ι 2) (Cpos e 2))
        (GenLoop.transAt 0 (zpowLoop (ι 3) (Cpos e 3))
          (GenLoop.transAt 0 (zpowLoop (ι 4) (Cpos e 4))
            (zpowLoop (ι 5) (Cpos e 5))))))

lemma mkPi_α (e : Fin 10) : mkPi (α e) = ∏ l : Fin 6, mkPi (ι l) ^ (Cpos e l) := by
  dsimp [α]
  repeat rw [mkPi_transAt]
  repeat rw [mkPi_zpowLoop_Cpos]
  rw [Fin.prod_univ_six]
  ac_rfl

noncomputable def β (f : Fin 6) (k : Fin 5) : GenLoop (Fin 2) Y baseY :=
  if pentSgn f k then α (pentEdge f k) else GenLoop.symmAt 0 (α (pentEdge f k))

lemma mkPi_β (f : Fin 6) (k : Fin 5) :
    mkPi (β f k) = mkPi (α (pentEdge f k)) ^ (if pentSgn f k then (1 : ℤ) else -1) := by
  by_cases h : pentSgn f k = true
  · dsimp [β]; rw [if_pos h, if_pos h, zpow_one]
  · dsimp [β]; rw [if_neg h, if_neg h, mkPi_symmAt, zpow_neg_one]

open Classical in
noncomputable def K_A1_fun (z : I × A1) : Y :=
  if h : ∃ e : Fin 10, z.2.1 ∈ edgeA e '' closedBall (0 : Fin 1 → ℝ) 1 then
    let e := Classical.choose h
    α e ![clampI ((((edgeHomeo e).symm ⟨z.2.1, Classical.choose_spec h⟩).1 0 + 1) / 2), z.1]
  else baseY

open Classical in
lemma K_A1_edge {e : Fin 10} (t : I) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    K_A1_fun (t, ⟨edgeA e ![r], Set.mem_iUnion.mpr ⟨e, ![r],
      by rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp [abs_le.mpr hr], rfl⟩⟩) =
      α e ![clampI ((r + 1) / 2), t] := by
  have hmem : ![r] ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp [abs_le.mpr hr]
  have hex : ∃ e' : Fin 10, edgeA e ![r] ∈ edgeA e' '' closedBall (0 : Fin 1 → ℝ) 1 := ⟨e, ![r], hmem, rfl⟩
  dsimp [K_A1_fun]; rw [dif_pos hex]
  have haux : ∀ (e' : Fin 10) (he' : edgeA e ![r] ∈ edgeA e' '' closedBall (0 : Fin 1 → ℝ) 1),
      α e' ![clampI ((((edgeHomeo e').symm ⟨edgeA e ![r], he'⟩).1 0 + 1) / 2), t] =
        α e ![clampI ((r + 1) / 2), t] := by
    intro e' he'
    let p' := (edgeHomeo e').symm ⟨edgeA e ![r], he'⟩
    have heq : edgeA e' p'.1 = edgeA e ![r] :=
      congrArg Subtype.val ((edgeHomeo e').right_inv ⟨edgeA e ![r], he'⟩)
    by_cases he : e' = e
    · subst he
      have hp : p'.1 = ![r] := edgeA_injOn_closedBall e' p'.2 hmem heq
      rw [hp]; simp only [Matrix.cons_val_zero]
    · have hsp1 : r = -1 ∨ r = 1 := by
        by_contra hnot
        push Not at hnot
        have hrball : ![r] ∈ ball (0 : Fin 1 → ℝ) 1 := by
          rw [Metric.mem_ball, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
          exact abs_lt.mpr ⟨lt_of_le_of_ne hr.1 (Ne.symm hnot.1), lt_of_le_of_ne hr.2 hnot.2⟩
        rcases lt_or_eq_of_le (Metric.mem_closedBall.mp p'.2) with hp'ball | hp'sp
        · exact edgeA_ball_disjoint he hp'ball hrball heq
        · rw [dist_zero_fin1_eq] at hp'sp
          rcases abs_eq zero_le_one |>.mp hp'sp with hp1 | hp1
          · have hv : edgeA e' p'.1 = vertA (eEnd e').2 := edgeATilde_pos_one e' hp1
            exact edgeA_ball_ne_vertA e hrball (eEnd e').2 (heq.symm.trans hv)
          · have hv : edgeA e' p'.1 = vertA (eEnd e').1 := edgeATilde_neg_one e' hp1
            exact edgeA_ball_ne_vertA e hrball (eEnd e').1 (heq.symm.trans hv)
      have hp'sp : p'.1 0 = -1 ∨ p'.1 0 = 1 := by
        by_contra hnot
        push Not at hnot
        have hcb := Metric.mem_closedBall.mp p'.2
        rw [dist_zero_fin1_eq] at hcb
        have hp'ball : p'.1 ∈ ball (0 : Fin 1 → ℝ) 1 := by
          rw [Metric.mem_ball, dist_zero_fin1_eq]
          exact abs_lt.mpr ⟨lt_of_le_of_ne (abs_le.mp hcb).1 (Ne.symm hnot.1),
            lt_of_le_of_ne (abs_le.mp hcb).2 hnot.2⟩
        rcases hsp1 with h1 | h1
        · have hv : edgeA e ![r] = vertA (eEnd e).1 := edgeATilde_neg_one e (by simpa using h1)
          exact edgeA_ball_ne_vertA e' hp'ball (eEnd e).1 (heq.trans hv)
        · have hv : edgeA e ![r] = vertA (eEnd e).2 := edgeATilde_pos_one e (by simpa using h1)
          exact edgeA_ball_ne_vertA e' hp'ball (eEnd e).2 (heq.trans hv)
      have hb1 : ![clampI ((r + 1) / 2), t] ∈ Cube.boundary (Fin 2) := by
        refine ⟨0, ?_⟩
        rcases hsp1 with h1 | h1
        · left; simp [h1, clampI_of_nonpos]
        · right; simp [h1, clampI_of_one_le]
      have hb2 : ![clampI ((p'.1 0 + 1) / 2), t] ∈ Cube.boundary (Fin 2) := by
        refine ⟨0, ?_⟩
        rcases hp'sp with h1 | h1
        · left; simp [h1, clampI_of_nonpos]
        · right; simp [h1, clampI_of_one_le]
      exact ((α e').2 _ hb2).trans ((α e).2 _ hb1).symm
  exact haux (Classical.choose hex) (Classical.choose_spec hex)

lemma continuous_K_A1_fun : Continuous K_A1_fun := by
  refine continuous_of_closedCover_subtype
    (fun e : Fin 10 => (Set.univ : Set I) ×ˢ {a : A1 | a.1 ∈ edgeA e '' closedBall (0 : Fin 1 → ℝ) 1})
    (fun e => isClosed_univ.prod ((IsCompact.image (isCompact_closedBall 0 1) (edgeA e).continuous).isClosed.preimage
      continuous_subtype_val))
    (by
      ext ⟨t, ⟨a, ha⟩⟩
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, Set.mem_ofPred_eq, true_and, iff_true]
      exact Set.mem_iUnion.mp ha)
    (fun e z => α e ![clampI ((((edgeHomeo e).symm ⟨z.1.2.1, z.2.2⟩).1 0 + 1) / 2), z.1.1])
    (fun e => (α e).1.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_clampI.comp ((((continuous_apply 0).comp (continuous_subtype_val.comp
          ((edgeHomeo e).symm.continuous.comp (Continuous.subtype_mk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) _)))).add
          continuous_const).div_const 2)
      · exact continuous_fst.comp continuous_subtype_val))
    K_A1_fun ?_
  intro e ⟨⟨t, ⟨a, ha⟩⟩, hz⟩
  let rpt := (edgeHomeo e).symm ⟨a, hz.2⟩
  have hre : edgeA e rpt.1 = a := congrArg Subtype.val ((edgeHomeo e).right_inv ⟨a, hz.2⟩)
  have hrpt : rpt.1 = ![rpt.1 0] := by ext i; fin_cases i; rfl
  have hbd := Metric.mem_closedBall.mp rpt.2
  rw [dist_zero_fin1_eq] at hbd
  have hrpt' : ![rpt.1 0] = rpt.1 := by ext i; fin_cases i; rfl
  have hm0 : ![rpt.1 0] ∈ closedBall (0 : Fin 1 → ℝ) 1 := by rw [hrpt']; exact rpt.2
  have hm : edgeA e ![rpt.1 0] ∈ edgeA e '' closedBall (0 : Fin 1 → ℝ) 1 := ⟨![rpt.1 0], hm0, rfl⟩
  have h1 : K_A1_fun (t, ⟨a, ha⟩) =
      K_A1_fun (t, ⟨edgeA e ![rpt.1 0], Set.mem_iUnion.mpr ⟨e, ![rpt.1 0], hm0, rfl⟩⟩) := by
    congr 2; exact Subtype.ext (hre.symm.trans (congrArg (edgeA e) hrpt'.symm))
  rw [h1, K_A1_edge t (abs_le.mp hbd)]

noncomputable def K_A1 : C(I × A1, Y) := ⟨K_A1_fun, continuous_K_A1_fun⟩

lemma K_A1_zero (a : A1) : K_A1 (0, a) = baseY := by
  obtain ⟨e, t, ht, ha⟩ := Set.mem_iUnion.mp a.2
  have hbd := Metric.mem_closedBall.mp ht
  rw [dist_zero_fin1_eq] at hbd
  have ht' : ![t 0] = t := by ext i; fin_cases i; rfl
  have hm : ![t 0] ∈ closedBall (0 : Fin 1 → ℝ) 1 := by rw [ht']; exact ht
  have ha_eq : a = ⟨edgeA e ![t 0], Set.mem_iUnion.mpr ⟨e, ![t 0], hm, rfl⟩⟩ :=
    Subtype.ext (ha.symm.trans (congrArg (edgeA e) ht'.symm))
  rw [ha_eq]; change K_A1_fun _ = _; rw [K_A1_edge 0 (abs_le.mp hbd)]
  exact (α e).2 _ ⟨1, Or.inl rfl⟩

lemma K_A1_one (a : A1) : K_A1 (1, a) = baseY := by
  obtain ⟨e, t, ht, ha⟩ := Set.mem_iUnion.mp a.2
  have hbd := Metric.mem_closedBall.mp ht
  rw [dist_zero_fin1_eq] at hbd
  have ht' : ![t 0] = t := by ext i; fin_cases i; rfl
  have hm : ![t 0] ∈ closedBall (0 : Fin 1 → ℝ) 1 := by rw [ht']; exact ht
  have ha_eq : a = ⟨edgeA e ![t 0], Set.mem_iUnion.mpr ⟨e, ![t 0], hm, rfl⟩⟩ :=
    Subtype.ext (ha.symm.trans (congrArg (edgeA e) ht'.symm))
  rw [ha_eq]; change K_A1_fun _ = _; rw [K_A1_edge 1 (abs_le.mp hbd)]
  exact (α e).2 _ ⟨1, Or.inr rfl⟩

lemma K_A1_pentA_segPt (f : Fin 6) (k : Fin 5) (s t : I) :
    K_A1 (t, ⟨pentA f (segPt k s.1), pentA_sphere_mem_A1 (segPt_mem_sphere s.2.1 s.2.2)⟩) =
      β f k ![s, t] := by
  have hpe := pentA_edge_eq f k s.2.1 s.2.2
  change K_A1_fun (t, ⟨pentA f (segPt k s.1), pentA_sphere_mem_A1 (segPt_mem_sphere s.2.1 s.2.2)⟩) = _
  by_cases hsgn : pentSgn f k = true
  · rw [if_pos hsgn] at hpe
    have hm : ![2 * s.1 - 1] ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
      exact abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    have ha_eq : (⟨pentA f (segPt k s.1), pentA_sphere_mem_A1 (segPt_mem_sphere s.2.1 s.2.2)⟩ : A1) =
        ⟨edgeA (pentEdge f k) ![2 * s.1 - 1], Set.mem_iUnion.mpr ⟨pentEdge f k, ![2 * s.1 - 1], hm, rfl⟩⟩ :=
      Subtype.ext hpe
    rw [ha_eq, K_A1_edge t ⟨by linarith [s.2.1], by linarith [s.2.2]⟩]
    dsimp [β]; rw [if_pos hsgn]
    congr 1; funext i; fin_cases i
    · apply Subtype.ext; dsimp
      rw [show (2 * s.1 - 1 + 1) / 2 = s.1 by ring, clampI_eq_self_of_mem s.2.1 s.2.2]
    · rfl
  · rw [if_neg hsgn] at hpe
    have hm : ![1 - 2 * s.1] ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_fin1_eq]; simp only [Matrix.cons_val_zero]
      exact abs_le.mpr ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
    have ha_eq : (⟨pentA f (segPt k s.1), pentA_sphere_mem_A1 (segPt_mem_sphere s.2.1 s.2.2)⟩ : A1) =
        ⟨edgeA (pentEdge f k) ![1 - 2 * s.1], Set.mem_iUnion.mpr ⟨pentEdge f k, ![1 - 2 * s.1], hm, rfl⟩⟩ :=
      Subtype.ext hpe
    rw [ha_eq, K_A1_edge t ⟨by linarith [s.2.2], by linarith [s.2.1]⟩]
    dsimp [β]; rw [if_neg hsgn]
    rw [GenLoop.symmAt, GenLoop.coe_copy]
    congr 1; funext i; fin_cases i
    · apply Subtype.ext; dsimp
      rw [show (1 - 2 * s.1 + 1) / 2 = 1 - s.1 by ring, clampI_eq_self_of_mem (by linarith [s.2.2]) (by linarith [s.2.1])]
    · rfl

private lemma prod_zpow_int {G ι : Type*} [CommGroup G] (s : Finset ι) (f : ι → G) (n : ℤ) :
    (∏ i ∈ s, f i) ^ n = ∏ i ∈ s, f i ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, mul_zpow, ih, Finset.prod_insert ha]

private lemma zpow_sum_int {G ι : Type*} [CommGroup G] (s : Finset ι) (x : G) (f : ι → ℤ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, zpow_add, ih, Finset.prod_insert ha]

noncomputable def G_f_dyadic (f : Fin 6) : GenLoop (Fin 2) Y baseY :=
  let row_bot := GenLoop.transAt 0 (GenLoop.transAt 0 GenLoop.const (GenLoop.symmAt 1 (β f 0))) GenLoop.const
  let row_mid := GenLoop.transAt 0 (GenLoop.transAt 0 (rot180 (swap (β f 4))) (ι f)) (swap (β f 1))
  let row_top := GenLoop.transAt 0 (GenLoop.transAt 0 GenLoop.const
    (GenLoop.transAt 0 (GenLoop.symmAt 0 (β f 3)) (GenLoop.symmAt 0 (β f 2)))) GenLoop.const
  GenLoop.transAt 1 (GenLoop.transAt 1 row_bot row_mid) row_top

theorem G_f_dyadic_class (f : Fin 6) : mkPi (G_f_dyadic f) = 1 := by
  have hG : mkPi (G_f_dyadic f) =
      mkPi (ι f) * (∏ k : Fin 5, mkPi (β f k))⁻¹ := by
    dsimp [G_f_dyadic]
    repeat rw [mkPi_transAt]
    repeat rw [mkPi_const]
    rw [mkPi_rot180]
    repeat rw [mkPi_swap]
    repeat rw [mkPi_symmAt]
    rw [Fin.prod_univ_five]
    simp only [mul_inv_rev]
    ac_rfl
  have hprod : (∏ k : Fin 5, mkPi (β f k)) = mkPi (ι f) := by
    have h1 : ∏ k : Fin 5, mkPi (β f k) =
        ∏ k : Fin 5, ∏ e : Fin 10, mkPi (α e) ^
          (if pentEdge f k = e then (if pentSgn f k then (1 : ℤ) else -1) else 0) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [mkPi_β, Finset.prod_eq_single (pentEdge f k)]
      · rw [if_pos rfl]
      · intro e _ hne; rw [if_neg hne.symm, zpow_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [h1, Finset.prod_comm]
    have h2 : (∏ e : Fin 10, ∏ k : Fin 5, mkPi (α e) ^
        (if pentEdge f k = e then (if pentSgn f k then (1 : ℤ) else -1) else 0)) =
        ∏ e : Fin 10, mkPi (α e) ^ d2 e f := by
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [← zpow_sum_int, ← d2_eq_sum]
    rw [h2]
    have h3 : (∏ e : Fin 10, mkPi (α e) ^ d2 e f) =
        ∏ e : Fin 10, ∏ l : Fin 6, mkPi (ι l) ^ (d2 e f * Cpos e l) := by
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [mkPi_α, prod_zpow_int]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← zpow_mul, mul_comm (Cpos e l)]
    rw [h3, Finset.prod_comm]
    have h4 : (∏ l : Fin 6, ∏ e : Fin 10, mkPi (ι l) ^ (d2 e f * Cpos e l)) =
        ∏ l : Fin 6, mkPi (ι l) ^ (if f = l then (1 : ℤ) else 0) := by
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← zpow_sum_int, d2_mul_Cpos]
    rw [h4, Finset.prod_eq_single f]
    · rw [if_pos rfl, zpow_one]
    · intro l _ hne; rw [if_neg hne.symm, zpow_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hG, hprod, mul_inv_cancel]


/-! ## Part 4: Piecewise-linear `ψ`, `H_box2rad`, zero-singularity prism `K`, and nullhomotopy -/

lemma projIcc_eq_clampI (x : ℝ) : Set.projIcc (0 : ℝ) 1 zero_le_one x = clampI x := by
  apply Subtype.ext
  rw [Set.coe_projIcc]
  rfl

noncomputable def ψ (u : ℝ) : ℝ :=
  if u ≤ 1 / 4 then 4 * u - 2 else if u ≤ 1 / 2 then 8 * u - 3 else 2 * u

lemma continuous_ψ : Continuous ψ := by
  let C : Fin 3 → Set ℝ := fun k => match k with
    | ⟨0, _⟩ => Set.Iic (1 / 4)
    | ⟨1, _⟩ => Set.Icc (1 / 4) (1 / 2)
    | ⟨_ + 2, _⟩ => Set.Ici (1 / 2)
  refine continuous_of_closedCover C ?_ ?_ (fun k => match k with
      | ⟨0, _⟩ => fun u => 4 * u - 2
      | ⟨1, _⟩ => fun u => 8 * u - 3
      | ⟨_ + 2, _⟩ => fun u => 2 * u) ?_ ψ ?_
  · intro k; fin_cases k
    · exact isClosed_Iic
    · exact isClosed_Icc
    · exact isClosed_Ici
  · ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_total u (1 / 4) with h1 | h1
    · exact ⟨0, h1⟩
    · rcases le_total u (1 / 2) with h2 | h2
      · exact ⟨1, h1, h2⟩
      · exact ⟨2, h2⟩
  · intro k; fin_cases k
    · exact (continuous_const.mul continuous_id).sub continuous_const
    · exact (continuous_const.mul continuous_id).sub continuous_const
    · exact continuous_const.mul continuous_id
  · intro k u hu; fin_cases k
    · have hu' : u ≤ 1 / 4 := hu
      change ψ u = 4 * u - 2; dsimp [ψ]; rw [if_pos hu']
    · have hu' : 1 / 4 ≤ u ∧ u ≤ 1 / 2 := hu
      change ψ u = 8 * u - 3; dsimp [ψ]
      by_cases h1 : u ≤ 1 / 4
      · rw [if_pos h1]; have : u = 1 / 4 := le_antisymm h1 hu'.1; linarith
      · rw [if_neg h1, if_pos hu'.2]
    · have hu' : 1 / 2 ≤ u := hu
      change ψ u = 2 * u; dsimp [ψ]
      have h1 : ¬(u ≤ 1 / 4) := by linarith
      rw [if_neg h1]
      by_cases h2 : u ≤ 1 / 2
      · rw [if_pos h2]; have : u = 1 / 2 := le_antisymm h2 hu'; linarith
      · rw [if_neg h2]

noncomputable def ψInv (x : ℝ) : I :=
  clampI (if x ≤ -1 then (x + 2) / 4 else if x ≤ 1 then (x + 3) / 8 else x / 2)

lemma continuous_ψInv : Continuous ψInv := by
  refine continuous_clampI.comp ?_
  let f : ℝ → ℝ := fun x => if x ≤ -1 then (x + 2) / 4 else if x ≤ 1 then (x + 3) / 8 else x / 2
  let C : Fin 3 → Set ℝ := fun k => match k with
    | ⟨0, _⟩ => Set.Iic (-1)
    | ⟨1, _⟩ => Set.Icc (-1) 1
    | ⟨_ + 2, _⟩ => Set.Ici 1
  refine continuous_of_closedCover C ?_ ?_ (fun k => match k with
      | ⟨0, _⟩ => fun x => (x + 2) / 4
      | ⟨1, _⟩ => fun x => (x + 3) / 8
      | ⟨_ + 2, _⟩ => fun x => x / 2) ?_ f ?_
  · intro k; fin_cases k
    · exact isClosed_Iic
    · exact isClosed_Icc
    · exact isClosed_Ici
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_total x (-1) with h1 | h1
    · exact ⟨0, h1⟩
    · rcases le_total x 1 with h2 | h2
      · exact ⟨1, h1, h2⟩
      · exact ⟨2, h2⟩
  · intro k; fin_cases k
    · exact (continuous_id.add continuous_const).div_const 4
    · exact (continuous_id.add continuous_const).div_const 8
    · exact continuous_id.div_const 2
  · intro k x hu; fin_cases k
    · have hu' : x ≤ -1 := hu
      change f x = (x + 2) / 4; dsimp [f]; rw [if_pos hu']
    · have hu' : -1 ≤ x ∧ x ≤ 1 := hu
      change f x = (x + 3) / 8; dsimp [f]
      by_cases h1 : x ≤ -1
      · rw [if_pos h1]; have : x = -1 := le_antisymm h1 hu'.1; linarith
      · rw [if_neg h1, if_pos hu'.2]
    · have hu' : 1 ≤ x := hu
      change f x = x / 2; dsimp [f]
      have h1 : ¬(x ≤ -1) := by linarith
      rw [if_neg h1]
      by_cases h2 : x ≤ 1
      · rw [if_pos h2]; have : x = 1 := le_antisymm h2 hu'; linarith
      · rw [if_neg h2]

lemma ψInv_ψ (u : I) : ψInv (ψ u.1) = u := by
  apply Subtype.ext
  rcases le_total u.1 (1 / 4) with h1 | h1
  · have hψ : ψ u.1 = 4 * u.1 - 2 := by dsimp [ψ]; rw [if_pos h1]
    rw [hψ]; dsimp [ψInv]
    rw [if_pos (by linarith), show (4 * u.1 - 2 + 2) / 4 = u.1 by ring,
      clampI_eq_self_of_mem u.2.1 u.2.2]
  · rcases lt_or_eq_of_le h1 with h1lt | h1eq
    · rcases le_total u.1 (1 / 2) with h2 | h2
      · have hψ : ψ u.1 = 8 * u.1 - 3 := by dsimp [ψ]; rw [if_neg (by linarith), if_pos h2]
        rw [hψ]; dsimp [ψInv]
        rw [if_neg (by linarith), if_pos (by linarith),
          show (8 * u.1 - 3 + 3) / 8 = u.1 by ring, clampI_eq_self_of_mem u.2.1 u.2.2]
      · have hψ : ψ u.1 = 2 * u.1 := by
          rcases lt_or_eq_of_le h2 with h2lt | h2eq
          · dsimp [ψ]; rw [if_neg (by linarith), if_neg (by linarith)]
          · dsimp [ψ]; rw [← h2eq, if_neg (by norm_num), if_pos (by norm_num)]; ring
        rw [hψ]; dsimp [ψInv]
        rcases lt_or_eq_of_le h2 with h2lt | h2eq
        · rw [if_neg (by linarith), if_neg (by linarith),
            show (2 * u.1) / 2 = u.1 by ring, clampI_eq_self_of_mem u.2.1 u.2.2]
        · rw [← h2eq]; norm_num [clampI]
    · have hψ : ψ u.1 = -1 := by dsimp [ψ]; rw [← h1eq, if_pos (by norm_num)]; ring
      rw [hψ]; dsimp [ψInv]; norm_num [clampI]; exact h1eq

lemma ψ_ψInv {x : ℝ} (hx1 : -2 ≤ x) (hx2 : x ≤ 2) : ψ (ψInv x).1 = x := by
  dsimp [ψInv, ψ]
  rcases le_total x (-1) with h1 | h1
  · simp only [if_pos h1, clampI_eq_self_of_mem (by linarith : 0 ≤ (x + 2) / 4) (by linarith : (x + 2) / 4 ≤ 1)]
    rw [if_pos (by linarith)]; ring
  · rcases lt_or_eq_of_le h1 with h1lt | h1eq
    · simp only [if_neg (by linarith : ¬(x ≤ -1))]
      rcases le_total x 1 with h2 | h2
      · simp only [if_pos h2, clampI_eq_self_of_mem (by linarith : 0 ≤ (x + 3) / 8) (by linarith : (x + 3) / 8 ≤ 1)]
        rw [if_neg (by linarith), if_pos (by linarith)]; ring
      · rcases lt_or_eq_of_le h2 with h2lt | h2eq
        · simp only [if_neg (by linarith : ¬(x ≤ 1)),
            clampI_eq_self_of_mem (by linarith : 0 ≤ x / 2) (by linarith : x / 2 ≤ 1)]
          rw [if_neg (by linarith), if_neg (by linarith)]; ring
        · rw [← h2eq]; norm_num [clampI]
    · rw [← h1eq]; norm_num [clampI]

lemma ψInv_of_le_neg_two {x : ℝ} (hx : x ≤ -2) : ψInv x = 0 := by
  dsimp [ψInv]; rw [if_pos (by linarith)]; exact clampI_of_nonpos (by linarith)

lemma ψInv_of_two_le {x : ℝ} (hx : 2 ≤ x) : ψInv x = 1 := by
  dsimp [ψInv]; rw [if_neg (by linarith), if_neg (by linarith)]; exact clampI_of_one_le (by linarith)

lemma ψInv_eq_zero_iff {x : ℝ} : ψInv x = 0 ↔ x ≤ -2 := by
  constructor
  · intro h
    have hv : (ψInv x).1 = 0 := congrArg Subtype.val h
    dsimp [ψInv, clampI] at hv
    by_contra hnot; push Not at hnot
    by_cases h1 : x ≤ -1
    · rw [if_pos h1, min_eq_right (by linarith), max_eq_right (by linarith)] at hv; linarith
    · rw [if_neg h1] at hv
      by_cases h2 : x ≤ 1
      · rw [if_pos h2, min_eq_right (by linarith), max_eq_right (by linarith)] at hv; linarith
      · rw [if_neg h2] at hv
        rcases le_total (x / 2) 1 with h3 | h3
        · rw [min_eq_right h3, max_eq_right (by linarith)] at hv; linarith
        · rw [min_eq_left h3, max_eq_right zero_le_one] at hv; norm_num at hv
  · exact ψInv_of_le_neg_two

lemma ψInv_eq_one_iff {x : ℝ} : ψInv x = 1 ↔ 2 ≤ x := by
  constructor
  · intro h
    have hv : (ψInv x).1 = 1 := congrArg Subtype.val h
    dsimp [ψInv, clampI] at hv
    by_contra hnot; push Not at hnot
    by_cases h1 : x ≤ -1
    · rw [if_pos h1, min_eq_right (by linarith)] at hv
      rcases le_total 0 ((x + 2) / 4) with h0 | h0
      · rw [max_eq_right h0] at hv; linarith
      · rw [max_eq_left h0] at hv; norm_num at hv
    · rw [if_neg h1] at hv
      by_cases h2 : x ≤ 1
      · rw [if_pos h2, min_eq_right (by linarith), max_eq_right (by linarith)] at hv; linarith
      · rw [if_neg h2, min_eq_right (by linarith), max_eq_right (by linarith)] at hv; linarith
  · exact ψInv_of_two_le

lemma psiInvVec_mem_boundary_iff {p : Fin 2 → ℝ} :
    (fun i => ψInv (p i)) ∈ Cube.boundary (Fin 2) ↔ 2 ≤ dist p 0 := by
  rw [dist_zero_fin2_eq]
  simp only [Cube.boundary, Set.mem_ofPred_eq, ψInv_eq_zero_iff, ψInv_eq_one_iff]
  constructor
  · rintro ⟨i, hi | hi⟩
    · have ha : 2 ≤ |p i| := by rw [abs_of_nonpos (by linarith)]; linarith
      fin_cases i
      · exact le_trans ha (le_max_left _ _)
      · exact le_trans ha (le_max_right _ _)
    · have ha : 2 ≤ |p i| := by rw [abs_of_nonneg (by linarith)]; linarith
      fin_cases i
      · exact le_trans ha (le_max_left _ _)
      · exact le_trans ha (le_max_right _ _)
  · intro h2
    rcases max_cases |p 0| |p 1| with ⟨_, _⟩ | ⟨_, _⟩
    · refine ⟨0, ?_⟩
      have ha : 2 ≤ |p 0| := by linarith
      rcases le_total 0 (p 0) with h | h
      · right; rw [abs_of_nonneg h] at ha; exact ha
      · left; rw [abs_of_nonpos h] at ha; linarith
    · refine ⟨1, ?_⟩
      have ha : 2 ≤ |p 1| := by linarith
      rcases le_total 0 (p 1) with h | h
      · right; rw [abs_of_nonneg h] at ha; exact ha
      · left; rw [abs_of_nonpos h] at ha; linarith

lemma ψ_mem_closedBall (u : Fin 2 → I) : ![ψ (u 0).1, ψ (u 1).1] ∈ closedBall (0 : Fin 2 → ℝ) 2 := by
  rw [Metric.mem_closedBall, dist_zero_fin2_eq]
  have hbound : ∀ (v : I), |ψ v.1| ≤ 2 := fun v => by
    dsimp [ψ]
    by_cases h1 : v.1 ≤ 1 / 4
    · rw [if_pos h1]; exact abs_le.mpr ⟨by linarith [v.2.1], by linarith⟩
    · by_cases h2 : v.1 ≤ 1 / 2
      · rw [if_neg h1, if_pos h2]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [if_neg h1, if_neg h2]; exact abs_le.mpr ⟨by linarith, by linarith [v.2.2]⟩
  exact max_le (hbound (u 0)) (hbound (u 1))

private lemma transAt0_apply (a b : GenLoop (Fin 2) Y baseY) (x y : I) :
    (GenLoop.transAt 0 a b) ![x, y] =
      if x.1 ≤ 1 / 2 then a ![clampI (2 * x.1), y] else b ![clampI (2 * x.1 - 1), y] := by
  rw [GenLoop.transAt, GenLoop.coe_copy]
  by_cases hx : x.1 ≤ 1 / 2
  · have hx' : ((![x, y] : Fin 2 → I) 0 : ℝ) ≤ 1 / 2 := hx
    rw [if_pos hx', if_pos hx]
    exact congrArg (a : (Fin 2 → I) → Y) (by funext i; fin_cases i <;> simp [projIcc_eq_clampI])
  · have hx' : ¬(((![x, y] : Fin 2 → I) 0 : ℝ) ≤ 1 / 2) := hx
    rw [if_neg hx', if_neg hx]
    exact congrArg (b : (Fin 2 → I) → Y) (by funext i; fin_cases i <;> simp [projIcc_eq_clampI])

private lemma transAt1_apply (a b : GenLoop (Fin 2) Y baseY) (x y : I) :
    (GenLoop.transAt 1 a b) ![x, y] =
      if y.1 ≤ 1 / 2 then a ![x, clampI (2 * y.1)] else b ![x, clampI (2 * y.1 - 1)] := by
  rw [GenLoop.transAt, GenLoop.coe_copy]
  by_cases hy : y.1 ≤ 1 / 2
  · have hy' : ((![x, y] : Fin 2 → I) 1 : ℝ) ≤ 1 / 2 := hy
    rw [if_pos hy', if_pos hy]
    exact congrArg (a : (Fin 2 → I) → Y) (by funext i; fin_cases i <;> simp [projIcc_eq_clampI])
  · have hy' : ¬(((![x, y] : Fin 2 → I) 1 : ℝ) ≤ 1 / 2) := hy
    rw [if_neg hy', if_neg hy]
    exact congrArg (b : (Fin 2 → I) → Y) (by funext i; fin_cases i <;> simp [projIcc_eq_clampI])

private lemma symmAt0_apply (a : GenLoop (Fin 2) Y baseY) (x y : I) :
    (GenLoop.symmAt 0 a) ![x, y] = a ![σ x, y] := by
  rw [GenLoop.symmAt, GenLoop.coe_copy]; congr 1; funext i; fin_cases i <;> simp

private lemma symmAt1_apply (a : GenLoop (Fin 2) Y baseY) (x y : I) :
    (GenLoop.symmAt 1 a) ![x, y] = a ![x, σ y] := by
  rw [GenLoop.symmAt, GenLoop.coe_copy]; congr 1; funext i; fin_cases i <;> simp

private lemma swap_apply (a : GenLoop (Fin 2) Y baseY) (x y : I) :
    (swap a) ![x, y] = a ![y, x] := rfl

private lemma rot180_apply (a : GenLoop (Fin 2) Y baseY) (x y : I) :
    (rot180 a) ![x, y] = a ![σ x, σ y] := by
  dsimp [rot180]; rw [symmAt0_apply, symmAt1_apply]

lemma K_A1_pentA_qVert (f : Fin 6) (k : Fin 5) (t : I) :
    K_A1 (t, ⟨pentA f (qVert k), pentA_sphere_mem_A1 (by
      simpa [segPt] using segPt_mem_sphere (k := k) (s := 0) le_rfl zero_le_one)⟩) = baseY := by
  have hq : segPt k (0 : I).1 = qVert k := by simp [segPt]
  have h1 : (⟨pentA f (qVert k), pentA_sphere_mem_A1 (by
      simpa [segPt] using segPt_mem_sphere (k := k) (s := 0) le_rfl zero_le_one)⟩ : A1) =
      ⟨pentA f (segPt k (0 : I).1), pentA_sphere_mem_A1 (segPt_mem_sphere (0 : I).2.1 (0 : I).2.2)⟩ :=
    Subtype.ext (congrArg (pentA f) hq.symm)
  rw [h1, K_A1_pentA_segPt]
  exact (β f k).2 _ ⟨0, Or.inl rfl⟩

private lemma transAt0_boundary (a b : GenLoop (Fin 2) Y baseY) {x y : I}
    (h : x.1 = 0 ∨ x.1 = 1 / 2 ∨ x.1 = 1 ∨ y = 0 ∨ y = 1) :
    (GenLoop.transAt 0 a b) ![x, y] = baseY := by
  rw [transAt0_apply]
  rcases h with hx | hx | hx | hy | hy
  · rw [if_pos (by linarith [hx]), hx, mul_zero, show clampI 0 = 0 from clampI_of_nonpos le_rfl]
    exact a.2 _ ⟨0, Or.inl rfl⟩
  · rw [if_pos (by linarith [hx]), hx, show (2 : ℝ) * (1 / 2) = 1 by ring,
      show clampI 1 = 1 from clampI_of_one_le le_rfl]
    exact a.2 _ ⟨0, Or.inr rfl⟩
  · rw [if_neg (by linarith [hx]), hx, show (2 : ℝ) * 1 - 1 = 1 by ring,
      show clampI 1 = 1 from clampI_of_one_le le_rfl]
    exact b.2 _ ⟨0, Or.inr rfl⟩
  · split_ifs
    · exact a.2 _ ⟨1, Or.inl hy⟩
    · exact b.2 _ ⟨1, Or.inl hy⟩
  · split_ifs
    · exact a.2 _ ⟨1, Or.inr hy⟩
    · exact b.2 _ ⟨1, Or.inr hy⟩

private lemma transAt1_boundary (a b : GenLoop (Fin 2) Y baseY) {x y : I}
    (h : y.1 = 0 ∨ y.1 = 1 / 2 ∨ y.1 = 1 ∨ x = 0 ∨ x = 1) :
    (GenLoop.transAt 1 a b) ![x, y] = baseY := by
  rw [transAt1_apply]
  rcases h with hy | hy | hy | hx | hx
  · rw [if_pos (by linarith [hy]), hy, mul_zero, show clampI 0 = 0 from clampI_of_nonpos le_rfl]
    exact a.2 _ ⟨1, Or.inl rfl⟩
  · rw [if_pos (by linarith [hy]), hy, show (2 : ℝ) * (1 / 2) = 1 by ring,
      show clampI 1 = 1 from clampI_of_one_le le_rfl]
    exact a.2 _ ⟨1, Or.inr rfl⟩
  · rw [if_neg (by linarith [hy]), hy, show (2 : ℝ) * 1 - 1 = 1 by ring,
      show clampI 1 = 1 from clampI_of_one_le le_rfl]
    exact b.2 _ ⟨1, Or.inr rfl⟩
  · split_ifs
    · exact a.2 _ ⟨0, Or.inl hx⟩
    · exact b.2 _ ⟨0, Or.inl hx⟩
  · split_ifs
    · exact a.2 _ ⟨0, Or.inr hx⟩
    · exact b.2 _ ⟨0, Or.inr hx⟩

private lemma G_f_dyadic_grid_eq_baseY (f : Fin 6) {u0 u1 : I}
    (h : u0.1 = 0 ∨ u0.1 = 1 / 4 ∨ u0.1 = 1 / 2 ∨ u0.1 = 1 ∨
      u1.1 = 0 ∨ u1.1 = 1 / 4 ∨ u1.1 = 1 / 2 ∨ u1.1 = 1) :
    G_f_dyadic f ![u0, u1] = baseY := by
  have hrow0 : ∀ (a b c : GenLoop (Fin 2) Y baseY) (x y : I),
      x.1 = 0 ∨ x.1 = 1 / 4 ∨ x.1 = 1 / 2 ∨ x.1 = 1 ∨ y = 0 ∨ y = 1 →
      (GenLoop.transAt 0 (GenLoop.transAt 0 a b) c) ![x, y] = baseY := by
    intro a b c x y hxy
    rcases hxy with hx0 | hx14 | hx12 | hx1 | hy0 | hy1
    · exact transAt0_boundary _ _ (Or.inl hx0)
    · rw [transAt0_apply, if_pos (by linarith)]
      refine transAt0_boundary _ _ (Or.inr (Or.inl ?_))
      rw [clampI_eq_self_of_mem (by linarith) (by linarith), hx14]; ring
    · exact transAt0_boundary _ _ (Or.inr (Or.inl hx12))
    · exact transAt0_boundary _ _ (Or.inr (Or.inr (Or.inl hx1)))
    · exact transAt0_boundary _ _ (Or.inr (Or.inr (Or.inr (Or.inl hy0))))
    · exact transAt0_boundary _ _ (Or.inr (Or.inr (Or.inr (Or.inr hy1))))
  dsimp [G_f_dyadic]
  rcases h with hx0 | hx14 | hx12 | hx1 | hy0 | hy14 | hy12 | hy1
  · exact transAt1_boundary _ _ (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext hx0)))))
  · rw [transAt1_apply]; split_ifs
    · rw [transAt1_apply]; split_ifs <;> exact hrow0 _ _ _ _ _ (Or.inr (Or.inl hx14))
    · exact hrow0 _ _ _ _ _ (Or.inr (Or.inl hx14))
  · rw [transAt1_apply]; split_ifs
    · rw [transAt1_apply]; split_ifs <;> exact hrow0 _ _ _ _ _ (Or.inr (Or.inr (Or.inl hx12)))
    · exact hrow0 _ _ _ _ _ (Or.inr (Or.inr (Or.inl hx12)))
  · exact transAt1_boundary _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext hx1)))))
  · exact transAt1_boundary _ _ (Or.inl hy0)
  · rw [transAt1_apply, if_pos (by linarith)]
    refine transAt1_boundary _ _ (Or.inr (Or.inl ?_))
    rw [clampI_eq_self_of_mem (by linarith) (by linarith), hy14]; ring
  · exact transAt1_boundary _ _ (Or.inr (Or.inl hy12))
  · exact transAt1_boundary _ _ (Or.inr (Or.inr (Or.inl hy1)))

private lemma grid_rhs_inner_eq_baseY (f : Fin 6) {u0 u1 : I}
    (h : u0.1 = 0 ∨ u0.1 = 1 / 4 ∨ u0.1 = 1 / 2 ∨ u0.1 = 1 ∨
      u1.1 = 0 ∨ u1.1 = 1 / 4 ∨ u1.1 = 1 / 2 ∨ u1.1 = 1) :
    ι f (toUnitSquare ![ψ u0.1, ψ u1.1]) = baseY := by
  refine (ι f).2 _ (toUnitSquare_mem_boundary_iff.mpr ?_)
  rw [dist_zero_fin2_eq]
  rcases h with h0 | h0 | h0 | h0 | h1 | h1 | h1 | h1
  · have : ψ u0.1 = -2 := by dsimp [ψ]; rw [h0, if_pos (by norm_num)]; norm_num
    simp only [Matrix.cons_val_zero, this]; exact le_max_of_le_left (by norm_num)
  · have : ψ u0.1 = -1 := by dsimp [ψ]; rw [h0, if_pos (by norm_num)]; norm_num
    simp only [Matrix.cons_val_zero, this]; exact le_max_of_le_left (by norm_num)
  · have : ψ u0.1 = 1 := by dsimp [ψ]; rw [h0, if_neg (by norm_num), if_pos (by norm_num)]; norm_num
    simp only [Matrix.cons_val_zero, this]; exact le_max_of_le_left (by norm_num)
  · have : ψ u0.1 = 2 := by dsimp [ψ]; rw [h0, if_neg (by norm_num), if_neg (by norm_num)]; norm_num
    simp only [Matrix.cons_val_zero, this]; exact le_max_of_le_left (by norm_num)
  · have : ψ u1.1 = -2 := by dsimp [ψ]; rw [h1, if_pos (by norm_num)]; norm_num
    simp only [Matrix.cons_val_one, this]; exact le_max_of_le_right (by norm_num)
  · have : ψ u1.1 = -1 := by dsimp [ψ]; rw [h1, if_pos (by norm_num)]; norm_num
    simp only [Matrix.cons_val_one, this]; exact le_max_of_le_right (by norm_num)
  · have : ψ u1.1 = 1 := by dsimp [ψ]; rw [h1, if_neg (by norm_num), if_pos (by norm_num)]; norm_num
    simp only [Matrix.cons_val_one, this]; exact le_max_of_le_right (by norm_num)
  · have : ψ u1.1 = 2 := by dsimp [ψ]; rw [h1, if_neg (by norm_num), if_neg (by norm_num)]; norm_num
    simp only [Matrix.cons_val_one, this]; exact le_max_of_le_right (by norm_num)

lemma G_f_dyadic_inner {f : Fin 6} {u : Fin 2 → I} (hp : dist ![ψ (u 0).1, ψ (u 1).1] 0 ≤ 1) :
    G_f_dyadic f u = ι f (toUnitSquare ![ψ (u 0).1, ψ (u 1).1]) := by
  have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
  rw [dist_zero_fin2_eq] at hp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp
  have h0b := abs_le.mp (le_trans (le_max_left _ _) hp)
  have h1b := abs_le.mp (le_trans (le_max_right _ _) hp)
  have hbd : ∀ v : I, -1 ≤ ψ v.1 ∧ ψ v.1 ≤ 1 → 1 / 4 ≤ v.1 ∧ v.1 ≤ 1 / 2 := fun v hv => by
    dsimp [ψ] at hv
    constructor
    · by_contra hlt; push Not at hlt
      rw [if_pos hlt.le] at hv; linarith
    · by_contra hgt; push Not at hgt
      have hnot : ¬(v.1 ≤ 1 / 4) := by linarith
      rw [if_neg hnot, if_neg hgt.not_ge] at hv; linarith
  obtain ⟨h0a, h0c⟩ := hbd (u 0) h0b
  obtain ⟨h1a, h1c⟩ := hbd (u 1) h1b
  rw [hu]
  by_cases hg : (u 0).1 = 1 / 4 ∨ (u 0).1 = 1 / 2 ∨ (u 1).1 = 1 / 4 ∨ (u 1).1 = 1 / 2
  · have hg' : (u 0).1 = 0 ∨ (u 0).1 = 1 / 4 ∨ (u 0).1 = 1 / 2 ∨ (u 0).1 = 1 ∨
        (u 1).1 = 0 ∨ (u 1).1 = 1 / 4 ∨ (u 1).1 = 1 / 2 ∨ (u 1).1 = 1 := by
      rcases hg with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    exact (G_f_dyadic_grid_eq_baseY f hg').trans (grid_rhs_inner_eq_baseY f hg').symm
  · push Not at hg
    have h0gt : 1 / 4 < (u 0).1 := lt_of_le_of_ne h0a (Ne.symm hg.1)
    have h0lt : (u 0).1 < 1 / 2 := lt_of_le_of_ne h0c hg.2.1
    have h1gt : 1 / 4 < (u 1).1 := lt_of_le_of_ne h1a (Ne.symm hg.2.2.1)
    have h1lt : (u 1).1 < 1 / 2 := lt_of_le_of_ne h1c hg.2.2.2
    dsimp [G_f_dyadic]
    rw [transAt1_apply, if_pos h1lt.le, transAt1_apply,
      if_neg (by rw [clampI_eq_self_of_mem (by linarith [(u 1).2.1]) (by linarith)]; linarith)]
    rw [transAt0_apply, if_pos h0lt.le, transAt0_apply,
      if_neg (by rw [clampI_eq_self_of_mem (by linarith [(u 0).2.1]) (by linarith)]; linarith)]
    have h0c1 : (clampI (2 * (u 0).1)).1 = 2 * (u 0).1 :=
      clampI_eq_self_of_mem (by linarith [(u 0).2.1]) (by linarith)
    have h1c1 : (clampI (2 * (u 1).1)).1 = 2 * (u 1).1 :=
      clampI_eq_self_of_mem (by linarith [(u 1).2.1]) (by linarith)
    congr 1; funext i; fin_cases i
    · apply Subtype.ext
      dsimp [toUnitSquare, ψ]
      rw [if_neg h0gt.not_ge, if_pos h0lt.le, h0c1,
        clampI_eq_self_of_mem (by linarith) (by linarith),
        clampI_eq_self_of_mem (by linarith) (by linarith)]
      ring
    · apply Subtype.ext
      dsimp [toUnitSquare, ψ]
      rw [if_neg h1gt.not_ge, if_pos h1lt.le, h1c1,
        clampI_eq_self_of_mem (by linarith) (by linarith),
        clampI_eq_self_of_mem (by linarith) (by linarith)]
      ring

private lemma K_A1_clampP_corner (f : Fin 6) {p : Fin 2 → ℝ}
    (hp0 : p 0 ≤ -1 ∨ 1 ≤ p 0) (hp1 : p 1 ≤ -1 ∨ 1 ≤ p 1)
    (hp_sp : clampP p ∈ sphere (0 : Fin 2 → ℝ) 1) (t : I) :
    K_A1 (t, ⟨pentA f (clampP p), pentA_sphere_mem_A1 hp_sp⟩) = baseY := by
  have hc0 : clampP p 0 = -1 ∨ clampP p 0 = 1 := by
    rcases hp0 with h | h
    · left; dsimp [clampP, clampR]; rw [max_eq_left h, min_eq_right (by norm_num)]
    · right; dsimp [clampP, clampR]; rw [max_eq_right (by linarith), min_eq_left h]
  have hc1 : clampP p 1 = -1 ∨ clampP p 1 = 1 := by
    rcases hp1 with h | h
    · left; dsimp [clampP, clampR]; rw [max_eq_left h, min_eq_right (by norm_num)]
    · right; dsimp [clampP, clampR]; rw [max_eq_right (by linarith), min_eq_left h]
  have hqv : ∃ k : Fin 5, clampP p = qVert k := by
    rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1
    · refine ⟨0, ?_⟩; funext i; fin_cases i <;> simp [qVert, triPick, h0, h1]
    · refine ⟨4, ?_⟩; funext i; fin_cases i <;> simp [qVert, triPick, h0, h1]
    · refine ⟨1, ?_⟩; funext i; fin_cases i <;> simp [qVert, triPick, h0, h1]
    · refine ⟨2, ?_⟩; funext i; fin_cases i <;> simp [qVert, triPick, h0, h1]
  obtain ⟨k, hk⟩ := hqv
  have heq : (⟨pentA f (clampP p), pentA_sphere_mem_A1 hp_sp⟩ : A1) =
      ⟨pentA f (qVert k), pentA_sphere_mem_A1 (by
        simpa [segPt] using segPt_mem_sphere (k := k) (s := 0) le_rfl zero_le_one)⟩ :=
    Subtype.ext (congrArg (pentA f) hk)
  rw [heq]; exact K_A1_pentA_qVert f k t

lemma G_f_dyadic_collar {f : Fin 6} {u : Fin 2 → I} (hp : 1 ≤ dist ![ψ (u 0).1, ψ (u 1).1] 0) :
    G_f_dyadic f u = K_A1 (clampI (dist ![ψ (u 0).1, ψ (u 1).1] 0 - 1),
      ⟨pentA f (clampP ![ψ (u 0).1, ψ (u 1).1]), pentA_sphere_mem_A1 (clampP_mem_sphere_of_one_le hp)⟩) := by
  have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
  conv_lhs => rw [hu]
  set p := ![ψ (u 0).1, ψ (u 1).1]
  have hp_sp : clampP p ∈ sphere (0 : Fin 2 → ℝ) 1 := clampP_mem_sphere_of_one_le hp
  by_cases hg : (u 0).1 = 0 ∨ (u 0).1 = 1 / 4 ∨ (u 0).1 = 1 / 2 ∨ (u 0).1 = 1 ∨
      (u 1).1 = 0 ∨ (u 1).1 = 1 / 4 ∨ (u 1).1 = 1 / 2 ∨ (u 1).1 = 1
  · rw [G_f_dyadic_grid_eq_baseY f hg]
    symm
    rcases hg with h0 | h0 | h0 | h0 | h1 | h1 | h1 | h1
    · have hp0 : p 0 = -2 := by dsimp [p, ψ]; rw [h0, if_pos (by norm_num)]; norm_num
      have hd : 2 ≤ dist p 0 := by rw [dist_zero_fin2_eq]; exact le_max_of_le_left (by simp [hp0])
      rw [clampI_of_one_le (by linarith)]; exact K_A1_one _
    · have hp0 : p 0 = -1 := by dsimp [p, ψ]; rw [h0, if_pos (by norm_num)]; norm_num
      rcases le_total (|p 1|) 1 with h1le | h1gt
      · have hd : dist p 0 = 1 := by rw [dist_zero_fin2_eq, hp0, abs_neg, abs_one]; exact max_eq_left h1le
        rw [hd, sub_self, clampI_of_nonpos le_rfl]; exact K_A1_zero _
      · have hp1 : p 1 ≤ -1 ∨ 1 ≤ p 1 := by
          rcases le_total (p 1) 0 with h | h
          · left; linarith [abs_of_nonpos h]
          · right; linarith [abs_of_nonneg h]
        exact K_A1_clampP_corner f (Or.inl hp0.le) hp1 hp_sp _
    · have hp0 : p 0 = 1 := by dsimp [p, ψ]; rw [h0, if_neg (by norm_num), if_pos (by norm_num)]; norm_num
      rcases le_total (|p 1|) 1 with h1le | h1gt
      · have hd : dist p 0 = 1 := by rw [dist_zero_fin2_eq, hp0, abs_one]; exact max_eq_left h1le
        rw [hd, sub_self, clampI_of_nonpos le_rfl]; exact K_A1_zero _
      · have hp1 : p 1 ≤ -1 ∨ 1 ≤ p 1 := by
          rcases le_total (p 1) 0 with h | h
          · left; linarith [abs_of_nonpos h]
          · right; linarith [abs_of_nonneg h]
        exact K_A1_clampP_corner f (Or.inr hp0.ge) hp1 hp_sp _
    · have hp0 : p 0 = 2 := by dsimp [p, ψ]; rw [h0, if_neg (by norm_num), if_neg (by norm_num)]; norm_num
      have hd : 2 ≤ dist p 0 := by rw [dist_zero_fin2_eq]; exact le_max_of_le_left (by simp [hp0])
      rw [clampI_of_one_le (by linarith)]; exact K_A1_one _
    · have hp1 : p 1 = -2 := by dsimp [p, ψ]; rw [h1, if_pos (by norm_num)]; norm_num
      have hd : 2 ≤ dist p 0 := by rw [dist_zero_fin2_eq]; exact le_max_of_le_right (by simp [hp1])
      rw [clampI_of_one_le (by linarith)]; exact K_A1_one _
    · have hp1 : p 1 = -1 := by dsimp [p, ψ]; rw [h1, if_pos (by norm_num)]; norm_num
      rcases le_total (|p 0|) 1 with h0le | h0gt
      · have hd : dist p 0 = 1 := by rw [dist_zero_fin2_eq, hp1, abs_neg, abs_one]; exact max_eq_right h0le
        rw [hd, sub_self, clampI_of_nonpos le_rfl]; exact K_A1_zero _
      · have hp0 : p 0 ≤ -1 ∨ 1 ≤ p 0 := by
          rcases le_total (p 0) 0 with h | h
          · left; linarith [abs_of_nonpos h]
          · right; linarith [abs_of_nonneg h]
        exact K_A1_clampP_corner f hp0 (Or.inl hp1.le) hp_sp _
    · have hp1 : p 1 = 1 := by dsimp [p, ψ]; rw [h1, if_neg (by norm_num), if_pos (by norm_num)]; norm_num
      rcases le_total (|p 0|) 1 with h0le | h0gt
      · have hd : dist p 0 = 1 := by rw [dist_zero_fin2_eq, hp1, abs_one]; exact max_eq_right h0le
        rw [hd, sub_self, clampI_of_nonpos le_rfl]; exact K_A1_zero _
      · have hp0 : p 0 ≤ -1 ∨ 1 ≤ p 0 := by
          rcases le_total (p 0) 0 with h | h
          · left; linarith [abs_of_nonpos h]
          · right; linarith [abs_of_nonneg h]
        exact K_A1_clampP_corner f hp0 (Or.inr hp1.ge) hp_sp _
    · have hp1 : p 1 = 2 := by dsimp [p, ψ]; rw [h1, if_neg (by norm_num), if_neg (by norm_num)]; norm_num
      have hd : 2 ≤ dist p 0 := by rw [dist_zero_fin2_eq]; exact le_max_of_le_right (by simp [hp1])
      rw [clampI_of_one_le (by linarith)]; exact K_A1_one _
  · push Not at hg
    rcases lt_trichotomy (u 0).1 (1 / 4) with h0a | h0a | h0a
    · rcases lt_trichotomy (u 1).1 (1 / 4) with h1a | h1a | h1a
      · -- Bottom-left corner
        have hp0 : p 0 ≤ -1 := by dsimp [p, ψ]; rw [if_pos h0a.le]; linarith
        have hp1 : p 1 ≤ -1 := by dsimp [p, ψ]; rw [if_pos h1a.le]; linarith
        rw [K_A1_clampP_corner f (Or.inl hp0) (Or.inl hp1) hp_sp]
        dsimp [G_f_dyadic]; rw [transAt1_apply, if_pos (by linarith), transAt1_apply,
          if_pos (by rw [clampI_eq_self_of_mem (by linarith [(u 1).2.1]) (by linarith)]; linarith),
          transAt0_apply, if_pos (by linarith), transAt0_apply,
          if_pos (by rw [clampI_eq_self_of_mem (by linarith [(u 0).2.1]) (by linarith)]; linarith)]
        rfl
      · exact False.elim (hg.2.2.2.2.2.1 h1a)
      · rcases lt_trichotomy (u 1).1 (1 / 2) with h1b | h1b | h1b
        · -- Left wall: u0 < 1/4, 1/4 < u1 < 1/2
          have hp0 : p 0 = 4 * (u 0).1 - 2 := by dsimp [p, ψ]; rw [if_pos h0a.le]
          have hp1 : p 1 = 8 * (u 1).1 - 3 := by dsimp [p, ψ]; rw [if_neg h1a.not_ge, if_pos h1b.le]
          have hd : dist p 0 = 2 - 4 * (u 0).1 := by
            have h1le : |8 * (u 1).1 - 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            have h0abs : |4 * (u 0).1 - 2| = 2 - 4 * (u 0).1 := by rw [abs_of_nonpos (by linarith)]; ring
            rw [dist_zero_fin2_eq, hp0, hp1, h0abs, max_eq_left (le_trans h1le (by linarith))]
          have hcl : clampI (dist p 0 - 1) = σ (clampI (4 * (u 0).1)) := by
            rw [hd, sigma_clampI]; congr 1; ring
          let sI : I := ⟨1 - (4 * (u 1).1 - 1), by linarith, by linarith⟩
          have hcp : clampP p = segPt 4 sI.1 := by
            funext i; fin_cases i
            · dsimp [clampP, clampR, segPt, qVert, triPick, p, ψ]; rw [if_pos h0a.le, max_eq_left (by linarith), min_eq_right (by norm_num)]
              dsimp [sI]; ring
            · dsimp [clampP, clampR, segPt, qVert, triPick, p, ψ]; rw [if_neg h1a.not_ge, if_pos h1b.le,
                max_eq_right (by linarith), min_eq_right (by linarith)]
              dsimp [sI]; ring
          have hsub : (⟨pentA f (clampP p), pentA_sphere_mem_A1 hp_sp⟩ : A1) =
              ⟨pentA f (segPt 4 sI.1), pentA_sphere_mem_A1 (segPt_mem_sphere sI.2.1 sI.2.2)⟩ :=
            Subtype.ext (congrArg (pentA f) hcp)
          rw [hcl, hsub, K_A1_pentA_segPt]
          dsimp [G_f_dyadic]
          have hu1c : (clampI (2 * (u 1).1)).1 = 2 * (u 1).1 :=
            clampI_eq_self_of_mem (by linarith [(u 1).2.1]) (by linarith)
          have hu0c : (clampI (2 * (u 0).1)).1 = 2 * (u 0).1 :=
            clampI_eq_self_of_mem (by linarith [(u 0).2.1]) (by linarith)
          rw [transAt1_apply, if_pos h1b.le, transAt1_apply, if_neg (by rw [hu1c]; linarith),
            transAt0_apply, if_pos (by linarith), transAt0_apply, if_pos (by rw [hu0c]; linarith)]
          rw [rot180_apply, swap_apply]
          congr 1; funext i; fin_cases i
          · apply Subtype.ext
            dsimp [sI]
            rw [hu1c]
            rw [clampI_eq_self_of_mem (x := 2 * (2 * (u 1).1) - 1) (by linarith) (by linarith)]; ring
          · apply Subtype.ext
            rw [hu0c]
            dsimp
            congr 2; ring
        · exact False.elim (hg.2.2.2.2.2.2.1 h1b)
        · -- Top-left corner
          have hp0 : p 0 ≤ -1 := by dsimp [p, ψ]; rw [if_pos h0a.le]; linarith
          have hp1 : 1 ≤ p 1 := by dsimp [p, ψ]; rw [if_neg (by linarith), if_neg h1b.not_ge]; linarith
          rw [K_A1_clampP_corner f (Or.inl hp0) (Or.inr hp1) hp_sp]
          dsimp [G_f_dyadic]; rw [transAt1_apply, if_neg h1b.not_ge, transAt0_apply, if_pos (by linarith),
            transAt0_apply, if_pos (by rw [clampI_eq_self_of_mem (by linarith [(u 0).2.1]) (by linarith)]; linarith)]
          rfl
    · exact False.elim (hg.2.1 h0a)
    · rcases lt_trichotomy (u 0).1 (1 / 2) with h0b | h0b | h0b
      · rcases lt_trichotomy (u 1).1 (1 / 4) with h1a | h1a | h1a
        · -- Bottom wall: 1/4 < u0 < 1/2, u1 < 1/4
          have hp0 : p 0 = 8 * (u 0).1 - 3 := by dsimp [p, ψ]; rw [if_neg h0a.not_ge, if_pos h0b.le]
          have hp1 : p 1 = 4 * (u 1).1 - 2 := by dsimp [p, ψ]; rw [if_pos h1a.le]
          have hd : dist p 0 = 2 - 4 * (u 1).1 := by
            have h0le : |8 * (u 0).1 - 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            have h1abs : |4 * (u 1).1 - 2| = 2 - 4 * (u 1).1 := by rw [abs_of_nonpos (by linarith)]; ring
            rw [dist_zero_fin2_eq, hp0, hp1, h1abs, max_eq_right (le_trans h0le (by linarith))]
          have hcl : clampI (dist p 0 - 1) = σ (clampI (4 * (u 1).1)) := by
            rw [hd, sigma_clampI]; congr 1; ring
          let sI : I := ⟨4 * (u 0).1 - 1, by linarith, by linarith⟩
          have hcp : clampP p = segPt 0 sI.1 := by
            funext i; fin_cases i
            · dsimp [clampP, clampR, segPt, qVert, triPick, p, ψ]; rw [if_neg h0a.not_ge, if_pos h0b.le,
                max_eq_right (by linarith), min_eq_right (by linarith)]
              dsimp [sI]; ring
            · dsimp [clampP, clampR, segPt, qVert, triPick, p, ψ]; rw [if_pos h1a.le,
                max_eq_left (by linarith), min_eq_right (by norm_num)]
              dsimp [sI]; ring
          have hsub : (⟨pentA f (clampP p), pentA_sphere_mem_A1 hp_sp⟩ : A1) =
              ⟨pentA f (segPt 0 sI.1), pentA_sphere_mem_A1 (segPt_mem_sphere sI.2.1 sI.2.2)⟩ :=
            Subtype.ext (congrArg (pentA f) hcp)
          rw [hcl, hsub, K_A1_pentA_segPt]
          dsimp [G_f_dyadic]
          have hu1c : (clampI (2 * (u 1).1)).1 = 2 * (u 1).1 :=
            clampI_eq_self_of_mem (by linarith [(u 1).2.1]) (by linarith)
          have hu0c : (clampI (2 * (u 0).1)).1 = 2 * (u 0).1 :=
            clampI_eq_self_of_mem (by linarith [(u 0).2.1]) (by linarith)
          rw [transAt1_apply, if_pos (by linarith), transAt1_apply, if_pos (by rw [hu1c]; linarith),
            transAt0_apply, if_pos h0b.le, transAt0_apply, if_neg (by rw [hu0c]; linarith), symmAt1_apply]
          congr 1; funext i; fin_cases i
          · apply Subtype.ext
            dsimp [sI]
            rw [hu0c, clampI_eq_self_of_mem (x := 2 * (2 * (u 0).1) - 1) (by linarith) (by linarith)]
            ring
          · apply Subtype.ext
            rw [hu1c]
            dsimp
            congr 2; ring
        · exact False.elim (hg.2.2.2.2.2.1 h1a)
        · rcases lt_trichotomy (u 1).1 (1 / 2) with h1b | h1b | h1b
          · exfalso
            rw [dist_zero_fin2_eq] at hp
            have hp0 : |p 0| < 1 := by dsimp [p, ψ]; rw [if_neg h0a.not_ge, if_pos h0b.le, abs_lt]; constructor <;> linarith
            have hp1 : |p 1| < 1 := by dsimp [p, ψ]; rw [if_neg h1a.not_ge, if_pos h1b.le, abs_lt]; constructor <;> linarith
            linarith [max_lt hp0 hp1]
          · exact False.elim (hg.2.2.2.2.2.2.1 h1b)
          · -- Top wall: 1/4 < u0 < 1/2, 1/2 < u1
            have hp0 : p 0 = 8 * (u 0).1 - 3 := by dsimp [p, ψ]; rw [if_neg h0a.not_ge, if_pos h0b.le]
            have hp1 : p 1 = 2 * (u 1).1 := by dsimp [p, ψ]; rw [if_neg (by linarith), if_neg h1b.not_ge]
            have hd : dist p 0 = 2 * (u 1).1 := by
              have h0le : |8 * (u 0).1 - 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
              have h1abs : |2 * (u 1).1| = 2 * (u 1).1 := abs_of_nonneg (by linarith)
              rw [dist_zero_fin2_eq, hp0, hp1, h1abs, max_eq_right (le_trans h0le (by linarith))]
            have hcl : clampI (dist p 0 - 1) = clampI (2 * (u 1).1 - 1) := by rw [hd]
            have hu0c : (clampI (2 * (u 0).1)).1 = 2 * (u 0).1 :=
              clampI_eq_self_of_mem (by linarith [(u 0).2.1]) (by linarith)
            have h4u0 : (clampI (2 * (2 * (u 0).1) - 1)).1 = 4 * (u 0).1 - 1 := by
              rw [clampI_eq_self_of_mem (x := 2 * (2 * (u 0).1) - 1) (by linarith) (by linarith)]; ring
            rcases lt_trichotomy (u 0).1 (3 / 8) with h38 | h38 | h38
            · -- Top-left: 1/4 < u0 < 3/8
              let sI : I := ⟨3 - 8 * (u 0).1, by linarith, by linarith⟩
              have hcp : clampP p = segPt 3 sI.1 := by
                funext i; fin_cases i
                · dsimp [clampP, clampR, segPt, qVert, triPick, p, ψ]; rw [if_neg h0a.not_ge, if_pos h0b.le,
                    max_eq_right (by linarith), min_eq_right (by linarith)]
                  dsimp [sI]; ring
                · dsimp [clampP, clampR, segPt, qVert, triPick, p, ψ]; rw [if_neg (by linarith), if_neg h1b.not_ge,
                    max_eq_right (by linarith), min_eq_left (by linarith)]
                  dsimp [sI]; ring
              have hsub : (⟨pentA f (clampP p), pentA_sphere_mem_A1 hp_sp⟩ : A1) =
                  ⟨pentA f (segPt 3 sI.1), pentA_sphere_mem_A1 (segPt_mem_sphere sI.2.1 sI.2.2)⟩ :=
                Subtype.ext (congrArg (pentA f) hcp)
              rw [hcl, hsub, K_A1_pentA_segPt]
              dsimp [G_f_dyadic]
              rw [transAt1_apply, if_neg h1b.not_ge, transAt0_apply, if_pos h0b.le, transAt0_apply,
                if_neg (by rw [hu0c]; linarith), transAt0_apply, hu0c,
                if_pos (by rw [h4u0]; linarith), symmAt0_apply]
              congr 1; funext i; fin_cases i
              · apply Subtype.ext
                rw [h4u0]
                dsimp [sI]
                rw [clampI_eq_self_of_mem (by linarith) (by linarith)]; ring
              · rfl
            · -- Exact top midpoint u0 = 3/8: clampP p = qVert 3
              have hcp : clampP p = qVert 3 := by
                funext i; fin_cases i
                · dsimp [clampP, clampR, qVert, triPick, p, ψ]; rw [if_neg h0a.not_ge, if_pos h0b.le, h38]; norm_num
                · dsimp [clampP, clampR, qVert, triPick, p, ψ]; rw [if_neg (by linarith), if_neg h1b.not_ge,
                    max_eq_right (by linarith), min_eq_left (by linarith)]
              have heq : (⟨pentA f (clampP p), pentA_sphere_mem_A1 hp_sp⟩ : A1) =
                  ⟨pentA f (qVert 3), pentA_sphere_mem_A1 (by
                    simpa [segPt] using segPt_mem_sphere (k := 3) (s := 0) le_rfl zero_le_one)⟩ :=
                Subtype.ext (congrArg (pentA f) hcp)
              rw [heq, K_A1_pentA_qVert]
              dsimp [G_f_dyadic]
              rw [transAt1_apply, if_neg h1b.not_ge, transAt0_apply, if_pos h0b.le, transAt0_apply,
                if_neg (by rw [hu0c]; linarith)]
              refine transAt0_boundary _ _ (Or.inr (Or.inl ?_))
              rw [hu0c, h4u0, h38]; ring
            · -- Top-right: 3/8 < u0 < 1/2
              let sI : I := ⟨4 - 8 * (u 0).1, by linarith, by linarith⟩
              have hcp : clampP p = segPt 2 sI.1 := by
                funext i; fin_cases i
                · dsimp [clampP, clampR, segPt, qVert, triPick, p, ψ]; rw [if_neg h0a.not_ge, if_pos h0b.le,
                    max_eq_right (by linarith), min_eq_right (by linarith)]
                  dsimp [sI]; ring
                · dsimp [clampP, clampR, segPt, qVert, triPick, p, ψ]; rw [if_neg (by linarith), if_neg h1b.not_ge,
                    max_eq_right (by linarith), min_eq_left (by linarith)]
                  dsimp [sI]; ring
              have hsub : (⟨pentA f (clampP p), pentA_sphere_mem_A1 hp_sp⟩ : A1) =
                  ⟨pentA f (segPt 2 sI.1), pentA_sphere_mem_A1 (segPt_mem_sphere sI.2.1 sI.2.2)⟩ :=
                Subtype.ext (congrArg (pentA f) hcp)
              rw [hcl, hsub, K_A1_pentA_segPt]
              dsimp [G_f_dyadic]
              rw [transAt1_apply, if_neg h1b.not_ge, transAt0_apply, if_pos h0b.le, transAt0_apply,
                if_neg (by rw [hu0c]; linarith), transAt0_apply, hu0c,
                if_neg (by rw [h4u0]; linarith), symmAt0_apply]
              congr 1; funext i; fin_cases i
              · apply Subtype.ext
                rw [h4u0]
                dsimp [sI]
                rw [clampI_eq_self_of_mem (by linarith) (by linarith)]; ring
              · rfl
      · exact False.elim (hg.2.2.1 h0b)
      · rcases lt_trichotomy (u 1).1 (1 / 4) with h1a | h1a | h1a
        · -- Bottom-right corner
          have hp0 : 1 ≤ p 0 := by dsimp [p, ψ]; rw [if_neg (by linarith), if_neg h0b.not_ge]; linarith
          have hp1 : p 1 ≤ -1 := by dsimp [p, ψ]; rw [if_pos h1a.le]; linarith
          rw [K_A1_clampP_corner f (Or.inr hp0) (Or.inl hp1) hp_sp]
          dsimp [G_f_dyadic]; rw [transAt1_apply, if_pos (by linarith), transAt1_apply,
            if_pos (by rw [clampI_eq_self_of_mem (by linarith [(u 1).2.1]) (by linarith)]; linarith),
            transAt0_apply, if_neg h0b.not_ge]; rfl
        · exact False.elim (hg.2.2.2.2.2.1 h1a)
        · rcases lt_trichotomy (u 1).1 (1 / 2) with h1b | h1b | h1b
          · -- Right wall: 1/2 < u0, 1/4 < u1 < 1/2
            have hp0 : p 0 = 2 * (u 0).1 := by dsimp [p, ψ]; rw [if_neg (by linarith), if_neg h0b.not_ge]
            have hp1 : p 1 = 8 * (u 1).1 - 3 := by dsimp [p, ψ]; rw [if_neg h1a.not_ge, if_pos h1b.le]
            have hd : dist p 0 = 2 * (u 0).1 := by
              have h1le : |8 * (u 1).1 - 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
              have h0abs : |2 * (u 0).1| = 2 * (u 0).1 := abs_of_nonneg (by linarith)
              rw [dist_zero_fin2_eq, hp0, hp1, h0abs, max_eq_left (le_trans h1le (by linarith))]
            have hcl : clampI (dist p 0 - 1) = clampI (2 * (u 0).1 - 1) := by rw [hd]
            let sI : I := ⟨4 * (u 1).1 - 1, by linarith, by linarith⟩
            have hcp : clampP p = segPt 1 sI.1 := by
              funext i; fin_cases i
              · dsimp [clampP, clampR, segPt, qVert, triPick, p, ψ]; rw [if_neg (by linarith), if_neg h0b.not_ge,
                  max_eq_right (by linarith), min_eq_left (by linarith)]
                dsimp [sI]; ring
              · dsimp [clampP, clampR, segPt, qVert, triPick, p, ψ]; rw [if_neg h1a.not_ge, if_pos h1b.le,
                  max_eq_right (by linarith), min_eq_right (by linarith)]
                dsimp [sI]; ring
            have hsub : (⟨pentA f (clampP p), pentA_sphere_mem_A1 hp_sp⟩ : A1) =
                ⟨pentA f (segPt 1 sI.1), pentA_sphere_mem_A1 (segPt_mem_sphere sI.2.1 sI.2.2)⟩ :=
              Subtype.ext (congrArg (pentA f) hcp)
            rw [hcl, hsub, K_A1_pentA_segPt]
            dsimp [G_f_dyadic]
            have hu1c : (clampI (2 * (u 1).1)).1 = 2 * (u 1).1 :=
              clampI_eq_self_of_mem (by linarith [(u 1).2.1]) (by linarith)
            rw [transAt1_apply, if_pos h1b.le, transAt1_apply, if_neg (by rw [hu1c]; linarith),
              transAt0_apply, if_neg h0b.not_ge, swap_apply]
            congr 1; funext i; fin_cases i
            · apply Subtype.ext
              rw [hu1c]
              dsimp [sI]
              rw [clampI_eq_self_of_mem (by linarith) (by linarith)]; ring
            · rfl
          · exact False.elim (hg.2.2.2.2.2.2.1 h1b)
          · -- Top-right corner
            have hp0 : 1 ≤ p 0 := by dsimp [p, ψ]; rw [if_neg (by linarith), if_neg h0b.not_ge]; linarith
            have hp1 : 1 ≤ p 1 := by dsimp [p, ψ]; rw [if_neg (by linarith), if_neg h1b.not_ge]; linarith
            rw [K_A1_clampP_corner f (Or.inr hp0) (Or.inr hp1) hp_sp]
            dsimp [G_f_dyadic]; rw [transAt1_apply, if_neg h1b.not_ge, transAt0_apply, if_neg h0b.not_ge]; rfl

/-! ## Box-to-radial homotopy `H_box2rad` and zero-singularity prism `K` -/

noncomputable def boxRadPt (lam : I) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (1 - (lam : ℝ)) • clampP p + (lam : ℝ) • dirUnit 1 p

lemma continuous_boxRadPt : Continuous (fun z : I × (Fin 2 → ℝ) => boxRadPt z.1 z.2) :=
  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_clampP.comp continuous_snd)).add
    ((continuous_subtype_val.comp continuous_fst).smul ((continuous_dirUnit zero_lt_one).comp continuous_snd)))

lemma boxRadPt_mem_sphere (lam : I) {p : Fin 2 → ℝ} (hp : 1 ≤ dist p 0) :
    boxRadPt lam p ∈ sphere (0 : Fin 2 → ℝ) 1 := by
  have hcl : clampP p ∈ closedBall (0 : Fin 2 → ℝ) 1 := clampP_mem_closedBall p
  have hdir : dirUnit 1 p = (dist p 0)⁻¹ • p := dirUnit_eq_inv_smul zero_lt_one hp
  have hdir_sp : dirUnit 1 p ∈ sphere (0 : Fin 2 → ℝ) 1 := dirUnit_mem_sphere zero_lt_one hp
  have hcl_bd : ∀ i : Fin 2, |clampP p i| ≤ 1 := fun i => by
    have := Metric.mem_closedBall.mp hcl; rw [dist_zero_fin2_eq] at this
    fin_cases i
    · exact le_trans (le_max_left _ _) this
    · exact le_trans (le_max_right _ _) this
  have hdir_bd : ∀ i : Fin 2, |dirUnit 1 p i| ≤ 1 := fun i => by
    have := (Metric.mem_sphere.mp hdir_sp).le; rw [dist_zero_fin2_eq] at this
    fin_cases i
    · exact le_trans (le_max_left _ _) this
    · exact le_trans (le_max_right _ _) this
  have hle1_coord : ∀ i : Fin 2, |boxRadPt lam p i| ≤ 1 := fun i => by
    dsimp [boxRadPt]
    calc |(1 - (lam : ℝ)) * clampP p i + (lam : ℝ) * dirUnit 1 p i|
        ≤ |(1 - (lam : ℝ)) * clampP p i| + |(lam : ℝ) * dirUnit 1 p i| := abs_add_le _ _
      _ = (1 - (lam : ℝ)) * |clampP p i| + (lam : ℝ) * |dirUnit 1 p i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [lam.2.2]), abs_of_nonneg lam.2.1]
      _ ≤ (1 - (lam : ℝ)) * 1 + (lam : ℝ) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hcl_bd i) (by linarith [lam.2.2]))
          (mul_le_mul_of_nonneg_left (hdir_bd i) lam.2.1)
      _ = 1 := by ring
  have hle1 : dist (boxRadPt lam p) 0 ≤ 1 := by
    rw [dist_zero_fin2_eq]
    exact max_le (hle1_coord 0) (hle1_coord 1)
  rw [dist_zero_fin2_eq] at hp
  have hge1 : 1 ≤ dist (boxRadPt lam p) 0 := by
    rw [dist_zero_fin2_eq]
    have hcoord : ∀ i : Fin 2, dist p 0 ≤ |p i| →
        1 ≤ |boxRadPt lam p i| := fun i hi => by
      have hpi_abs : 1 ≤ |p i| := le_trans (by rwa [dist_zero_fin2_eq]) hi
      have hdr_pos : 0 < dist p 0 := lt_of_lt_of_le zero_lt_one (by rw [dist_zero_fin2_eq]; exact hp)
      have heq_d : |p i| = dist p 0 := by
        rw [dist_zero_fin2_eq] at hi ⊢
        fin_cases i
        · exact le_antisymm (le_max_left _ _) hi
        · exact le_antisymm (le_max_right _ _) hi
      rcases le_total 0 (p i) with hpos | hneg
      · have hpv : p i = dist p 0 := by rw [← abs_of_nonneg hpos, heq_d]
        have hc1 : clampP p i = 1 := by dsimp [clampP, clampR]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
        have hd1 : dirUnit 1 p i = 1 := by rw [hdir, Pi.smul_apply, smul_eq_mul, hpv, inv_mul_cancel₀ hdr_pos.ne']
        have hb1 : boxRadPt lam p i = 1 := by dsimp [boxRadPt]; rw [hc1, hd1]; ring
        rw [hb1, abs_one]
      · have hpv : p i = -(dist p 0) := by linarith [abs_of_nonpos hneg, heq_d]
        have hc1 : clampP p i = -1 := by dsimp [clampP, clampR]; rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
        have hd1 : dirUnit 1 p i = -1 := by
          rw [hdir, Pi.smul_apply, smul_eq_mul, hpv, mul_neg, inv_mul_cancel₀ hdr_pos.ne']
        have hb1 : boxRadPt lam p i = -1 := by dsimp [boxRadPt]; rw [hc1, hd1]; ring
        rw [hb1, abs_neg, abs_one]
    rcases max_cases |p 0| |p 1| with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact le_max_of_le_left (hcoord 0 (by rw [dist_zero_fin2_eq]; exact hm.le))
    · exact le_max_of_le_right (hcoord 1 (by rw [dist_zero_fin2_eq]; exact hm.le))
  exact Metric.mem_sphere.mpr (le_antisymm hle1 hge1)

private noncomputable def H_box2rad_fun (f : Fin 6) (z : I × (Fin 2 → I)) : Y :=
  let p := ![ψ (z.2 0).1, ψ (z.2 1).1]
  if h : 1 ≤ dist p 0 then
    K_A1 (clampI (dist p 0 - 1), ⟨pentA f (boxRadPt z.1 p), pentA_sphere_mem_A1 (boxRadPt_mem_sphere z.1 h)⟩)
  else ι f (toUnitSquare p)

private lemma continuous_H_box2rad_fun (f : Fin 6) : Continuous (H_box2rad_fun f) := by
  let D := I × (Fin 2 → I)
  let pOf : D → Fin 2 → ℝ := fun z => ![ψ (z.2 0).1, ψ (z.2 1).1]
  have hpOf : Continuous pOf := continuous_pi fun i => by
    fin_cases i
    · exact continuous_ψ.comp (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd))
    · exact continuous_ψ.comp (continuous_subtype_val.comp ((continuous_apply 1).comp continuous_snd))
  let C : Fin 2 → Set D := fun k => match k with
    | ⟨0, _⟩ => {z | dist (pOf z) 0 ≤ 1}
    | ⟨1, _⟩ => {z | 1 ≤ dist (pOf z) 0}
  refine continuous_of_closedCover_subtype C ?_ ?_
    (fun k => match k with
      | ⟨0, _⟩ => fun z => ι f (toUnitSquare (pOf z.1))
      | ⟨1, _⟩ => fun z => K_A1 (clampI (dist (pOf z.1) 0 - 1),
          ⟨pentA f (boxRadPt z.1.1 (pOf z.1)), pentA_sphere_mem_A1 (boxRadPt_mem_sphere z.1.1 z.2)⟩))
    ?_ (H_box2rad_fun f) ?_
  · intro k; fin_cases k
    · exact isClosed_le (hpOf.dist continuous_const) continuous_const
    · exact isClosed_le continuous_const (hpOf.dist continuous_const)
  · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_total (dist (pOf z) 0) 1 with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · intro k; fin_cases k
    · exact (ι f).1.continuous.comp (continuous_toUnitSquare.comp (hpOf.comp continuous_subtype_val))
    · refine K_A1.continuous.comp (Continuous.prodMk ?_ ?_)
      · exact continuous_clampI.comp (((hpOf.comp continuous_subtype_val).dist continuous_const).sub continuous_const)
      · exact Continuous.subtype_mk ((pentA f).continuous.comp (continuous_boxRadPt.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk (hpOf.comp continuous_subtype_val)))) _
  · intro k ⟨z, hz⟩; fin_cases k
    · change H_box2rad_fun f z = _
      have hz' : dist (pOf z) 0 ≤ 1 := hz
      dsimp [H_box2rad_fun]
      by_cases h1 : 1 ≤ dist (pOf z) 0
      · rw [dif_pos h1]
        have heq : dist (pOf z) 0 = 1 := le_antisymm hz' h1
        rw [show clampI (dist (pOf z) 0 - 1) = 0 from clampI_of_nonpos (by linarith), K_A1_zero]
        exact ((ι f).2 _ (toUnitSquare_mem_boundary_iff.mpr h1)).symm
      · rw [dif_neg h1]
    · change H_box2rad_fun f z = _
      have hz' : 1 ≤ dist (pOf z) 0 := hz
      dsimp [H_box2rad_fun]; rw [dif_pos hz']

private lemma boundary_dist_ge_two {u : Fin 2 → I} (hu : u ∈ Cube.boundary (Fin 2)) :
    2 ≤ dist ![ψ (u 0).1, ψ (u 1).1] 0 := by
  rw [← psiInvVec_mem_boundary_iff]
  convert hu using 1
  funext i; fin_cases i <;> exact ψInv_ψ (u _)

noncomputable def G_f_rad (f : Fin 6) : GenLoop (Fin 2) Y baseY :=
  ⟨⟨fun u => H_box2rad_fun f (1, u), (continuous_H_box2rad_fun f).comp (continuous_const.prodMk continuous_id)⟩,
    fun u hu => by
      change H_box2rad_fun f (1, u) = baseY
      dsimp [H_box2rad_fun]
      have hd := boundary_dist_ge_two hu
      rw [dif_pos (by linarith), clampI_of_one_le (by linarith)]
      exact K_A1_one _⟩

lemma G_f_dyadic_homotopic_rad (f : Fin 6) : GenLoop.Homotopic (G_f_dyadic f) (G_f_rad f) := by
  refine ⟨{
    toFun := H_box2rad_fun f
    continuous_toFun := continuous_H_box2rad_fun f
    map_zero_left := fun u => by
      dsimp [H_box2rad_fun]
      by_cases h1 : 1 ≤ dist ![ψ (u 0).1, ψ (u 1).1] 0
      · rw [dif_pos h1, G_f_dyadic_collar h1]
        congr 2; ext1; dsimp [boxRadPt]; simp
      · rw [dif_neg h1, G_f_dyadic_inner (le_of_not_ge h1)]
    map_one_left := fun u => rfl
    prop' := fun lam u hu => by
      change H_box2rad_fun f (lam, u) = (G_f_dyadic f) u
      dsimp [H_box2rad_fun]
      have hd := boundary_dist_ge_two hu
      rw [dif_pos (by linarith), clampI_of_one_le (by linarith)]
      exact (K_A1_one _).trans ((G_f_dyadic f).2 u hu).symm
  }⟩

theorem G_f_rad_class (f : Fin 6) : mkPi (G_f_rad f) = 1 :=
  (Quotient.sound (G_f_dyadic_homotopic_rad f)).symm.trans (G_f_dyadic_class f)

private noncomputable def H_f (f : Fin 6) :
    ContinuousMap.HomotopyRel (G_f_rad f).1 (GenLoop.const : GenLoop (Fin 2) Y baseY).1 (Cube.boundary (Fin 2)) :=
  Classical.choice (Quotient.exact ((G_f_rad_class f).trans mkPi_const.symm))

private noncomputable def M_f (f : Fin 6) (s : I) (p : Fin 2 → ℝ) : Y :=
  H_f f (s, fun i => ψInv (p i))

private lemma continuous_M_f (f : Fin 6) : Continuous (fun z : I × (Fin 2 → ℝ) => M_f f z.1 z.2) :=
  (H_f f).continuous.comp (continuous_fst.prodMk (continuous_pi fun i => continuous_ψInv.comp
    ((continuous_apply i).comp continuous_snd)))

private lemma M_f_zero_inner (f : Fin 6) {p : Fin 2 → ℝ} (hp : dist p 0 ≤ 1) :
    M_f f 0 p = ι f (toUnitSquare p) := by
  dsimp [M_f]
  rw [(H_f f).apply_zero]
  dsimp [G_f_rad]
  dsimp [H_box2rad_fun]
  have hbd := Metric.mem_closedBall.mp hp
  rw [dist_zero_fin2_eq] at hbd
  have h0 := abs_le.mp (le_trans (le_max_left _ _) hbd)
  have h1 := abs_le.mp (le_trans (le_max_right _ _) hbd)
  have hψ : ![ψ (ψInv (p 0)).1, ψ (ψInv (p 1)).1] = p := by
    funext i; fin_cases i
    · exact ψ_ψInv (by linarith : -2 ≤ p 0) (by linarith : p 0 ≤ 2)
    · exact ψ_ψInv (by linarith : -2 ≤ p 1) (by linarith : p 1 ≤ 2)
  by_cases hge : 1 ≤ dist p 0
  · have hge' : 1 ≤ dist ![ψ (ψInv (p 0)).1, ψ (ψInv (p 1)).1] 0 := by rwa [hψ]
    rw [dif_pos hge']
    have hcl : clampI (dist ![ψ (ψInv (p 0)).1, ψ (ψInv (p 1)).1] 0 - 1) = 0 := by
      rw [hψ]; exact clampI_of_nonpos (by linarith)
    rw [hcl, K_A1_zero]
    exact ((ι f).2 _ (toUnitSquare_mem_boundary_iff.mpr hge)).symm
  · have hnot' : ¬(1 ≤ dist ![ψ (ψInv (p 0)).1, ψ (ψInv (p 1)).1] 0) := by rwa [hψ]
    rw [dif_neg hnot', hψ]

private lemma M_f_zero_collar (f : Fin 6) {p : Fin 2 → ℝ} (h1 : 1 ≤ dist p 0) (h2 : dist p 0 ≤ 2) :
    M_f f 0 p = K_A1 (clampI (dist p 0 - 1), ⟨pentA f ((dist p 0)⁻¹ • p),
      pentA_sphere_mem_A1 (by rw [← dirUnit_eq_inv_smul zero_lt_one h1]; exact dirUnit_mem_sphere zero_lt_one h1)⟩) := by
  dsimp [M_f]
  rw [(H_f f).apply_zero]
  dsimp [G_f_rad]
  dsimp [H_box2rad_fun]
  rw [dist_zero_fin2_eq] at h2
  have h0 := abs_le.mp (le_trans (le_max_left _ _) h2)
  have h1b := abs_le.mp (le_trans (le_max_right _ _) h2)
  have hψ : ![ψ (ψInv (p 0)).1, ψ (ψInv (p 1)).1] = p := by
    funext i; fin_cases i
    · exact ψ_ψInv h0.1 h0.2
    · exact ψ_ψInv h1b.1 h1b.2
  have h1' : 1 ≤ dist ![ψ (ψInv (p 0)).1, ψ (ψInv (p 1)).1] 0 := by rwa [hψ]
  rw [dif_pos h1']
  refine congrArg K_A1 (Prod.ext (by ext; simp [hψ]) (Subtype.ext (congrArg (pentA f) ?_)))
  rw [hψ]; dsimp [boxRadPt]; simp [dirUnit_eq_inv_smul zero_lt_one h1]

private lemma M_f_one (f : Fin 6) (p : Fin 2 → ℝ) : M_f f 1 p = baseY := by
  dsimp [M_f]; rw [(H_f f).apply_one]; rfl

private lemma M_f_ge_two (f : Fin 6) (s : I) {p : Fin 2 → ℝ} (hp : 2 ≤ dist p 0) :
    M_f f s p = baseY := by
  dsimp [M_f]
  rw [(H_f f).eq_fst s (psiInvVec_mem_boundary_iff.mpr hp)]
  exact (G_f_rad f).2 _ (psiInvVec_mem_boundary_iff.mpr hp)

private noncomputable def K_pent (f : Fin 6) : C(I × closedBall (0 : Fin 2 → ℝ) 1, Y) :=
  ⟨fun z => M_f f (clampI (2 * (z.1 : ℝ) * (1 - dist z.2.1 0)))
    ((1 + (z.1 : ℝ) * (5 - 4 * dist z.2.1 0)) • z.2.1),
    (continuous_M_f f).comp (Continuous.prodMk
      (continuous_clampI.comp (((continuous_const (y := (2 : ℝ))).mul (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_const (y := (1 : ℝ))).sub ((continuous_subtype_val.comp continuous_snd).dist continuous_const))))
      (((continuous_const (y := (1 : ℝ))).add ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_const (y := (5 : ℝ))).sub ((continuous_const (y := (4 : ℝ))).mul
          ((continuous_subtype_val.comp continuous_snd).dist continuous_const))))).smul
        (continuous_subtype_val.comp continuous_snd)))⟩

private lemma K_pent_zero (f : Fin 6) (p : closedBall (0 : Fin 2 → ℝ) 1) :
    K_pent f (0, p) = qA (pentA f p.1) := by
  dsimp [K_pent]
  rw [show clampI (2 * (0 : ℝ) * (1 - dist p.1 0)) = 0 from clampI_of_nonpos (by norm_num),
    show (1 + (0 : ℝ) * (5 - 4 * dist p.1 0)) • p.1 = p.1 by simp,
    M_f_zero_inner f (Metric.mem_closedBall.mp p.2)]
  exact (qA_pentA p.2).symm

private lemma K_pent_one (f : Fin 6) (p : closedBall (0 : Fin 2 → ℝ) 1) :
    K_pent f (1, p) = baseY := by
  dsimp [K_pent]
  rcases le_total (dist p.1 0) (1 / 2) with h12 | h12
  · have hcl : clampI (2 * (1 : ℝ) * (1 - dist p.1 0)) = 1 :=
      clampI_of_one_le (show 1 ≤ 2 * (1 : ℝ) * (1 - dist p.1 0) by linarith)
    rw [hcl, M_f_one]
  · have hp_le := Metric.mem_closedBall.mp p.2
    have hcoeff : 0 ≤ 1 + (1 : ℝ) * (5 - 4 * dist p.1 0) :=
      show 0 ≤ 1 + (1 : ℝ) * (5 - 4 * dist p.1 0) by linarith
    have hge2 : 2 ≤ dist ((1 + (1 : ℝ) * (5 - 4 * dist p.1 0)) • p.1) 0 := by
      rw [dist_zero_fin2_eq]
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hcoeff]
      rw [← mul_max_of_nonneg _ _ hcoeff, ← dist_zero_fin2_eq]
      change 2 ≤ (1 + 1 * (5 - 4 * dist p.1 0)) * dist p.1 0
      nlinarith [show (0 : ℝ) ≤ (1 - dist p.1 0) * (2 * dist p.1 0 - 1) by nlinarith]
    exact M_f_ge_two f _ hge2

private lemma K_pent_sphere (f : Fin 6) (t : I) {p : Fin 2 → ℝ} (hp : p ∈ sphere (0 : Fin 2 → ℝ) 1) :
    K_pent f (t, ⟨p, Metric.sphere_subset_closedBall hp⟩) =
      K_A1 (t, ⟨pentA f p, pentA_sphere_mem_A1 hp⟩) := by
  have hd : dist p 0 = 1 := Metric.mem_sphere.mp hp
  dsimp [K_pent]
  rw [hd, show clampI (2 * (t : ℝ) * (1 - 1)) = 0 from clampI_of_nonpos (by simp)]
  have h1t : (1 + (t : ℝ) * (5 - 4 * 1)) = 1 + (t : ℝ) := by ring
  rw [h1t]
  have htpos : 0 < 1 + (t : ℝ) := by linarith [t.2.1]
  have hdist : dist ((1 + (t : ℝ)) • p) 0 = 1 + (t : ℝ) := by
    rw [dist_zero_fin2_eq]; simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos htpos]
    rw [← mul_max_of_nonneg _ _ htpos.le, ← dist_zero_fin2_eq, hd, mul_one]
  refine (M_f_zero_collar f (by linarith [t.2.1]) (by linarith [t.2.2])).trans ?_
  refine congrArg K_A1 (Prod.ext (Subtype.ext ?_) (Subtype.ext (congrArg (pentA f) ?_)))
  · dsimp; rw [hdist, show 1 + (t : ℝ) - 1 = t.1 by ring, clampI_eq_self_of_mem t.2.1 t.2.2]
  · rw [hdist, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]

open Classical in
private noncomputable def K_fun (z : I × A) : Y :=
  if h : ∃ f : Fin 6, z.2 ∈ pentA f '' closedBall (0 : Fin 2 → ℝ) 1 then
    let f := Classical.choose h
    K_pent f (z.1, (pentHomeo f).symm ⟨z.2, Classical.choose_spec h⟩)
  else baseY

open Classical in
private lemma K_fun_pent {f : Fin 6} (t : I) {p : Fin 2 → ℝ} (hp : p ∈ closedBall (0 : Fin 2 → ℝ) 1) :
    K_fun (t, pentA f p) = K_pent f (t, ⟨p, hp⟩) := by
  have hex : ∃ f' : Fin 6, pentA f p ∈ pentA f' '' closedBall (0 : Fin 2 → ℝ) 1 := ⟨f, p, hp, rfl⟩
  dsimp [K_fun]; rw [dif_pos hex]
  have haux : ∀ (f' : Fin 6) (hf' : pentA f p ∈ pentA f' '' closedBall (0 : Fin 2 → ℝ) 1),
      K_pent f' (t, (pentHomeo f').symm ⟨pentA f p, hf'⟩) = K_pent f (t, ⟨p, hp⟩) := by
    intro f' hf'
    let p' := (pentHomeo f').symm ⟨pentA f p, hf'⟩
    have heq : pentA f' p'.1 = pentA f p :=
      congrArg Subtype.val ((pentHomeo f').right_inv ⟨pentA f p, hf'⟩)
    by_cases hp_sp : p ∈ sphere (0 : Fin 2 → ℝ) 1
    · have hA1 : pentA f p ∈ A1 := pentA_sphere_mem_A1 hp_sp
      have hp'_sp : p'.1 ∈ sphere (0 : Fin 2 → ℝ) 1 := by
        rw [Metric.mem_sphere]
        rcases lt_or_eq_of_le (Metric.mem_closedBall.mp p'.2) with hlt | he
        · exfalso; exact pentA_ball_ne_A1 hlt hA1 heq
        · exact he
      change K_pent f' (t, ⟨p'.1, Metric.sphere_subset_closedBall hp'_sp⟩) = _
      rw [K_pent_sphere f' t hp'_sp, K_pent_sphere f t hp_sp]
      exact congrArg K_A1 (Prod.ext rfl (Subtype.ext heq))
    · have hp_ball : p ∈ ball (0 : Fin 2 → ℝ) 1 := by
        rw [Metric.mem_ball]; rw [Metric.mem_sphere] at hp_sp
        exact lt_of_le_of_ne (Metric.mem_closedBall.mp hp) hp_sp
      obtain ⟨hf_eq, hp_eq⟩ := pentA_ball_injOn f f' hp_ball p'.2 heq.symm
      subst hf_eq
      have hp_sub : p' = ⟨p, hp⟩ := Subtype.ext hp_eq.symm
      change K_pent f (t, p') = _
      rw [hp_sub]
  exact haux (Classical.choose hex) (Classical.choose_spec hex)

private lemma continuous_K_fun : Continuous K_fun := by
  refine continuous_of_closedCover_subtype
    (fun f : Fin 6 => (Set.univ : Set I) ×ˢ (pentA f '' closedBall (0 : Fin 2 → ℝ) 1))
    (fun f => isClosed_univ.prod (IsCompact.image (isCompact_closedBall 0 1) (pentA f).continuous).isClosed)
    (by
      ext ⟨t, a⟩; simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, true_and, iff_true]
      obtain ⟨f, p, hp, rfl⟩ := A_covered_by_pentA a
      exact ⟨f, p, hp, rfl⟩)
    (fun f z => K_pent f (z.1.1, (pentHomeo f).symm ⟨z.1.2, z.2.2⟩))
    (fun f => (K_pent f).continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((pentHomeo f).symm.continuous.comp (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))))
    K_fun ?_
  intro f ⟨⟨t, a⟩, ha⟩
  let qpt := (pentHomeo f).symm ⟨a, ha.2⟩
  have hr : pentA f qpt.1 = a := congrArg Subtype.val ((pentHomeo f).right_inv ⟨a, ha.2⟩)
  have hsub : (⟨(t, a), ha⟩ : ((Set.univ : Set I) ×ˢ (pentA f '' closedBall (0 : Fin 2 → ℝ) 1))) =
      ⟨(t, pentA f qpt.1), ⟨trivial, qpt.1, qpt.2, rfl⟩⟩ := Subtype.ext (Prod.ext rfl hr.symm)
  rw [hsub]
  dsimp only
  rw [K_fun_pent t qpt.2]
  refine congrArg (fun x : closedBall (0 : Fin 2 → ℝ) 1 => K_pent f (t, x)) (Subtype.ext ?_)
  symm
  exact pentA_injOn_closedBall f ((pentHomeo f).symm ⟨pentA f qpt.1, ⟨qpt.1, qpt.2, rfl⟩⟩).2 qpt.2
    (congrArg Subtype.val ((pentHomeo f).right_inv ⟨pentA f qpt.1, ⟨qpt.1, qpt.2, rfl⟩⟩))

theorem q_comp_inlX_nullhomotopic : (q.comp inlX).Nullhomotopic := by
  refine ⟨baseY, ⟨⟨⟨K_fun, continuous_K_fun⟩, ?_, ?_⟩⟩⟩
  · intro a
    obtain ⟨f, p, hp, rfl⟩ := A_covered_by_pentA a
    dsimp; rw [K_fun_pent 0 hp, K_pent_zero]; rfl
  · intro a
    obtain ⟨f, p, hp, rfl⟩ := A_covered_by_pentA a
    dsimp; rw [K_fun_pent 1 hp, K_pent_one]

theorem inlX_nullhomotopic : inlX.Nullhomotopic := by
  have hsq : (s.comp (q.comp inlX)).Nullhomotopic := q_comp_inlX_nullhomotopic.comp_right s
  obtain ⟨y, hy⟩ := hsq
  exact ⟨y, inlX_homotopic_sq.trans hy⟩

theorem subVal_nullhomotopic :
    ContinuousMap.Nullhomotopic (⟨Subtype.val, continuous_subtype_val⟩ : C((A_sub : Set X), X)) := by
  have heq : (⟨Subtype.val, continuous_subtype_val⟩ : C((A_sub : Set X), X)) =
      inlX.comp ⟨A_homeo_sub.symm, A_homeo_sub.symm.continuous⟩ := by
    ext x
    dsimp
    change x.1 = inlX (A_homeo_sub.symm x)
    rw [← A_homeo_sub_val, A_homeo_sub.apply_symm_apply]
  rw [heq]
  exact inlX_nullhomotopic.comp_left ⟨A_homeo_sub.symm, A_homeo_sub.symm.continuous⟩

end MO355828Proof.NH

theorem OMA.solution : type_of% @OMA.S_mo_355828.main :=
  ⟨MO355828Proof.CW.X, inferInstance, inferInstance, MO355828Proof.CW.xCW,
    MO355828Proof.CW.xCWFinite,
    fun n hn => by
      rcases n with _ | _ | _ | k
      · omega
      · omega
      · omega
      · exact (inferInstance : IsEmpty PEmpty),
    MO355828Proof.CW.A_sub, MO355828Proof.CW.A_homeo_sub MO355828Proof.PC.a0,
    MO355828Proof.CW.nontrivial_pi2_A_sub, MO355828Proof.NH.subVal_nullhomotopic⟩
