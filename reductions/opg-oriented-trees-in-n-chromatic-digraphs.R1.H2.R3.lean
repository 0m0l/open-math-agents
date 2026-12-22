import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1

-- Reduction opg-oriented-trees-in-n-chromatic-digraphs.R1.H2.R3 of step opg-oriented-trees-in-n-chromatic-digraphs.R1.H2
-- Credit: @rafajero

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R3

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open SimpleGraph
open scoped Classical

/- The two centres are joined by 0 → 1. Their four leaf classes are
out of 0, out of 1, into 1 and into 0, of sizes r,s,b,a.
This includes arbitrary mixtures at either centre. Compare @Air-crypto
PR #175414 for same-direction leaves. H1 has a local Lean proof.
H2 excludes every host/tree pair repairable by moving both centres and
their leaves while keeping an embedding of the remaining vertices. -/

def H1 : Prop :=
  ∀ (r s b a : ℕ), 0 < r+a → 0 < s+b → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*(r+s+b+a)+(if r=0 ∧ b=0 then 1 else 2) : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∃ g : (Fin 2 ⊕ ((Fin r ⊕ Fin s) ⊕ (Fin b ⊕ Fin a))) → V, Function.Injective g ∧
      ∀ i j, (match i, j with
        | .inl u, .inl v => u = 0 ∧ v = 1
        | .inl u, .inr (.inl (.inl _)) => u = 0
        | .inl u, .inr (.inl (.inr _)) => u = 1
        | .inr (.inr (.inl _)), .inl v => v = 1
        | .inr (.inr (.inr _)), .inl v => v = 0
        | _, _ => False) → D.Adj (g i) (g j)

def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (¬ ∃ σ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (σ b).val = (σ a).val + 1) →
      (¬ ∃ (r s b a : ℕ) (U : Set (Fin k)) (e : ↥U ≃ (Fin 2 ⊕ ((Fin r ⊕ Fin s) ⊕ (Fin b ⊕ Fin a))))
          (f : Fin k → V) (W : Set V),
        0 < r+a ∧ 0 < s+b ∧
        (∀ i j : ↥U, T.Adj i.val j.val → (match e i, e j with
        | .inl u, .inl v => u = 0 ∧ v = 1
        | .inl u, .inr (.inl (.inl _)) => u = 0
        | .inl u, .inr (.inl (.inr _)) => u = 1
        | .inr (.inr (.inl _)), .inl v => v = 1
        | .inr (.inr (.inr _)), .inl v => v = 0
        | _, _ => False)) ∧
        Set.InjOn f Uᶜ ∧
        (∀ i ∉ U, ∀ j ∉ U, T.Adj i j → D.Adj (f i) (f j)) ∧
        (∀ j ∉ U, f j ∉ W) ∧
        (∀ i ∈ U, ∀ j ∉ U, ∀ y ∈ W,
          (T.Adj i j → D.Adj y (f j)) ∧ (T.Adj j i → D.Adj (f j) y)) ∧
        ((2*(r+s+b+a)+(if r=0 ∧ b=0 then 1 else 2) : ℕ) : ℕ∞) ≤
          (fromRel (fun i j : ↥W => D.Adj i.val j.val)).chromaticNumber) →
      ContainsSubdigraph D T

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1.H2 := by
  classical
  intro stars residual k hk V inst D chi T ht np
  by_contra bad
  apply bad
  refine residual k hk V D chi T ht np ?_
  rintro ⟨r,s,b,a,U,e,f,W,hx,hy,shape,fi,fe,fresh,cross,sc⟩
  let B : Digraph ↥W := ⟨fun i j => D.Adj i.val j.val⟩
  obtain ⟨v,vinj,ve⟩ := stars r s b a hx hy ↥W B sc
  let g (i) := if h : i ∈ U then (v (e ⟨i,h⟩)).val else f i
  have gi (i) (hi : i ∈ U) : g i = (v (e ⟨i,hi⟩)).val := dif_pos hi
  have go (i) (hi : i ∉ U) : g i = f i := dif_neg hi
  have mem (i) (hi : i ∈ U) : g i ∈ W := by rw [gi i hi]; exact (v _).property
  have diff (i j) (hi : i ∈ U) (hj : j ∉ U) : g i ≠ g j :=
    fun h => fresh j hj ((h.trans (go j hj)) ▸ mem i hi)
  apply bad
  refine ⟨g,?_,?_⟩
  · intro i j eq
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
    · rw [gi i hi,gi j hj] at eq
      exact congrArg Subtype.val (e.injective (vinj (Subtype.ext eq)))
    · exact (diff i j hi hj eq).elim
    · exact (diff j i hj hi eq.symm).elim
    · rw [go i hi,go j hj] at eq
      exact fi hi hj eq
  · intro i j a
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
    · rw [gi i hi,gi j hj]
      exact ve _ _ (shape ⟨i,hi⟩ ⟨j,hj⟩ a)
    · rw [go j hj]
      exact (cross i hi j hj _ (mem i hi)).1 a
    · rw [go i hi]
      exact (cross j hj i hi _ (mem j hj)).2 a
    · rw [go i hi,go j hj]
      exact fe i hi j hj a


end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R3
