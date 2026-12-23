import OMAStatements.S_mo_419265
import Mathlib

universe u

open Coalgebra in
open scoped TensorProduct BigOperators in
theorem OMA.W252.counit_adj {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (g a : H) :
    counit (R := k) (OMA.S_mo_419265.adj (k := k) g a) = counit (R := k) g * counit (R := k) a := by
  unfold OMA.S_mo_419265.adj
  simp only [map_sum, Bialgebra.counit_mul, HopfAlgebra.counit_antipode]
  have h := congr(counit (R := k) $(sum_counit_smul (Repr.arbitrary k g)))
  simp only [map_sum, map_smul, smul_eq_mul] at h
  rw [← h, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

open Coalgebra in
open scoped TensorProduct BigOperators in
theorem OMA.W252.aux419 : ∀ {k : Type*} {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    (A : Subalgebra k H),
    (∀ a : A, ∃ t : H ⊗[k] A, TensorProduct.map (LinearMap.id (R := k) (M := H)) A.val.toLinearMap t = comul (a : H)) →
    ∀ stable : ∀ (h : H) (a : A), OMA.S_mo_419265.adj (k := k) h (a : H) ∈ A,
    (∀ (V : Type u) [AddCommGroup V] [Module k V]
       (p : A →ₐ[k] Module.End k V) (q : H →ₐ[k] Module.End k V),
       (∀ (h : H) (a : A) (v : V), q h (p a v) =
         ∑ i ∈ (Repr.arbitrary k h).index,
           p ⟨_, stable ((Repr.arbitrary k h).left i) a⟩ (q ((Repr.arbitrary k h).right i) v)) →
       ∀ a : A, p a = q (a : H)) ↔ A = ⊥ := by
  intro k H _ _ _ A _ stable
  constructor
  · intro h
    rw [eq_bot_iff]
    intro x hx
    let p : A →ₐ[k] Module.End k H :=
      (Algebra.ofId k _).comp ((Bialgebra.counitAlgHom k H).comp A.val)
    let q : H →ₐ[k] Module.End k H := Algebra.lmul k H
    have hp : ∀ (a : A) (v : H), p a v = counit (R := k) (a : H) • v := by
      intro a v
      simp [p, Algebra.algebraMap_eq_smul_one]
    have hq : ∀ (g v : H), q g v = g * v := fun g v => rfl
    have key := h H p q (by
      intro g a v
      rw [hq, hp]
      simp only [hp, hq, OMA.W252.counit_adj]
      have hs := sum_counit_smul (Repr.arbitrary k g)
      calc g * (counit (R := k) (a : H) • v)
          = counit (R := k) (a : H) • ((∑ i ∈ (Repr.arbitrary k g).index,
              counit (R := k) ((Repr.arbitrary k g).left i) • (Repr.arbitrary k g).right i) * v) := by
            rw [hs, mul_smul_comm]
        _ = _ := by
            rw [Finset.sum_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [smul_mul_assoc, smul_smul, mul_comm]) ⟨x, hx⟩
    have h1 := congr($key 1)
    rw [hp, hq] at h1
    simp only [mul_one] at h1
    rw [Algebra.mem_bot]
    exact ⟨counit (R := k) x, by rw [Algebra.algebraMap_eq_smul_one]; exact h1⟩
  · intro hA V _ _ p q _ a
    have ha : (a : H) ∈ (⊥ : Subalgebra k H) := hA ▸ a.2
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 ha
    have : a = algebraMap k A c := Subtype.ext hc.symm
    rw [this, AlgHom.commutes]
    change _ = q (algebraMap k H c)
    rw [AlgHom.commutes]

theorem OMA.solution : type_of% @OMA.S_mo_419265.main := OMA.W252.aux419
