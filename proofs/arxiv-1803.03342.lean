import OMAStatements.S_arxiv_1803_03342
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_1803_03342
open scoped TensorProduct

theorem ev_tmul {K 𝔤 A : Type} {n : ℕ} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤]
    [AddCommGroup A] [Module K A] (b : Module.Basis (Fin n) K 𝔤) (X : 𝔤)
    (P : MvPolynomial (Fin n) K) (a : A) :
    evalAt b X (P ⊗ₜ[K] a) = MvPolynomial.eval (fun j => b.repr X j) P • a := rfl

theorem dC_tmul {K 𝔤 A : Type} {n : ℕ} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤]
    [AddCommGroup A] [Module K A] (b : Module.Basis (Fin n) K 𝔤) (d : A →ₗ[K] A)
    (i : 𝔤 →ₗ[K] A →ₗ[K] A) (P : MvPolynomial (Fin n) K) (a : A) :
    dCartan b d i (P ⊗ₜ[K] a) = P ⊗ₜ[K] d a - ∑ j, (MvPolynomial.X j * P) ⊗ₜ[K] i (b j) a := by
  simp [dCartan, LinearMap.sum_apply]

theorem lie_tmul {K 𝔤 A : Type} {n : ℕ} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤]
    [AddCommGroup A] [Module K A] (b : Module.Basis (Fin n) K 𝔤) (ℒ : 𝔤 →ₗ[K] A →ₗ[K] A)
    (Y : 𝔤) (P : MvPolynomial (Fin n) K) (a : A) :
    lieCartan b ℒ Y (P ⊗ₜ[K] a) = liePoly b Y P ⊗ₜ[K] a + P ⊗ₜ[K] ℒ Y a := by
  simp [lieCartan]

theorem lin {K 𝔤 A : Type} {n : ℕ} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤]
    [AddCommGroup A] [Module K A] (b : Module.Basis (Fin n) K 𝔤)
    (i : 𝔤 →ₗ[K] A →ₗ[K] A) (X : 𝔤) (a : A) :
    ∑ j, b.repr X j • i (b j) a = i X a := by
  conv_rhs => rw [← b.sum_repr X]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

theorem kill {K 𝔤 : Type} {n : ℕ} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
    (b : Module.Basis (Fin n) K 𝔤) (P : MvPolynomial (Fin n) K) :
    ∑ j, MvPolynomial.X j * liePoly b (b j) P = 0 := by
  have h : (∑ j, (MvPolynomial.X j : MvPolynomial (Fin n) K) • liePoly b (b j)) = 0 := by
    apply MvPolynomial.derivation_ext
    intro m
    have e : ∀ D : Fin n → Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K),
        (∑ j, D j) (MvPolynomial.X m) = ∑ j, D j (MvPolynomial.X m) := by
      intro D
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
      rfl
    rw [e]
    simp only [Derivation.smul_apply, liePoly, MvPolynomial.mkDerivation_X, smul_eq_mul,
      mul_neg, Finset.sum_neg_distrib, Derivation.zero_apply, neg_eq_zero, Finset.mul_sum]
    set S := ∑ x : Fin n, ∑ k : Fin n,
      (MvPolynomial.X x : MvPolynomial (Fin n) K) * (b.repr ⁅b x, b k⁆ m • MvPolynomial.X k) with hS
    have : S = -S := by
      conv_lhs => rw [hS, Finset.sum_comm]
      rw [hS, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← lie_skew (b k) (b x)]
      simp only [map_neg, Finsupp.neg_apply, neg_smul, mul_neg, MvPolynomial.smul_eq_C_mul]
      ring
    have h2 : (2 : K) • S = 0 := by
      rw [two_smul]; nth_rewrite 2 [this]; exact add_neg_cancel S
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have := congrArg (fun D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) => D P) h
  have e : ∀ D : Fin n → Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K),
      (∑ j, D j) P = ∑ j, D j P := by
    intro D
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  simp only [e, Derivation.smul_apply, smul_eq_mul, Derivation.zero_apply] at this
  exact this

abbrev W := TrivSqZeroExt ℝ (ℝ × ℝ)

end OMA_H_S

open OMA.S_arxiv_1803_03342 OMA_H_S
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03342.main := by
  refine ⟨?_, ?_⟩
  · intro K _ _ n 𝔤 _ _ b A _ _ grade d i ℒ hd hi hLL hLi hC gd gi gL dder ider Lder g1 gmul
    have ev : ∀ (α : MvPolynomial (Fin n) K ⊗[K] A) (X : 𝔤),
        evalAt b X (dCartan b d i α) = d (evalAt b X α) - i X (evalAt b X α) := by
      intro α X
      induction α using TensorProduct.induction_on with
      | zero => simp
      | tmul P a =>
        rw [dC_tmul, map_sub, map_sum]
        simp only [ev_tmul, map_mul, MvPolynomial.eval_X, map_smul]
        congr 1
        rw [← lin b i X a, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm, mul_smul]
      | add x y hx hy =>
        simp only [map_add, hx, hy]; abel
    have anti : ∀ X Y : 𝔤, ∀ a, i X (i Y a) + i Y (i X a) = 0 := by
      intro X Y a
      have := hi (X + Y) a
      rw [add_comm]
      simpa [map_add, LinearMap.add_apply, hi] using this
    have sq : ∀ α : MvPolynomial (Fin n) K ⊗[K] A,
        dCartan b d i (dCartan b d i α) =
          -∑ j : Fin n, (MvPolynomial.X j * 1 : MvPolynomial (Fin n) K) • (0 : MvPolynomial (Fin n) K ⊗[K] A)
          - ∑ j : Fin n, TensorProduct.map (LinearMap.mulLeft K (MvPolynomial.X j)) (ℒ (b j)) α := by
      intro α
      simp only [smul_zero, Finset.sum_const_zero, neg_zero, zero_sub]
      induction α using TensorProduct.induction_on with
      | zero => simp
      | tmul P a =>
        have z : ∑ j : Fin n, ∑ k : Fin n,
            (MvPolynomial.X k * (MvPolynomial.X j * P)) ⊗ₜ[K] i (b k) (i (b j) a) = 0 := by
          set S := ∑ j : Fin n, ∑ k : Fin n,
            (MvPolynomial.X k * (MvPolynomial.X j * P)) ⊗ₜ[K] i (b k) (i (b j) a) with hS
          have : S = -S := by
            conv_lhs => rw [hS, Finset.sum_comm]
            rw [hS, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [eq_neg_of_add_eq_zero_left (anti (b x) (b k) a), TensorProduct.tmul_neg,
              mul_left_comm]
          have h2 : (2 : K) • S = 0 := by
            rw [two_smul]; nth_rewrite 2 [this]; exact add_neg_cancel S
          exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
        have e : ∀ j, dCartan b d i ((MvPolynomial.X j * P) ⊗ₜ[K] i (b j) a)
            = (MvPolynomial.X j * P) ⊗ₜ[K] d (i (b j) a)
              - ∑ k, (MvPolynomial.X k * (MvPolynomial.X j * P)) ⊗ₜ[K] i (b k) (i (b j) a) :=
          fun j => dC_tmul _ _ _ _ _
        rw [dC_tmul, map_sub, map_sum, dC_tmul]
        simp only [e, Finset.sum_sub_distrib, z, sub_zero, hd, TensorProduct.tmul_zero, zero_sub,
          TensorProduct.map_tmul, LinearMap.mulLeft_apply, hC, TensorProduct.tmul_add,
          Finset.sum_add_distrib]
        abel
      | add x y hx hy =>
        simp only [map_add, hx, hy, Finset.sum_add_distrib]; abel
    simp only [smul_zero, Finset.sum_const_zero, neg_zero, zero_sub] at sq
    have sq2 : ∀ α : MvPolynomial (Fin n) K ⊗[K] A,
        dCartan b d i (dCartan b d i α) =
          -∑ j : Fin n,
            (LinearMap.rTensor A (LinearMap.mulLeft K (MvPolynomial.X j)))
              (lieCartan b ℒ (b j) α) := by
      intro α
      rw [sq]
      congr 1
      induction α using TensorProduct.induction_on with
      | zero => simp
      | tmul P a =>
        simp only [lie_tmul, map_add, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
          TensorProduct.map_tmul, Finset.sum_add_distrib, ← TensorProduct.sum_tmul, kill,
          TensorProduct.zero_tmul, zero_add]
      | add x y hx hy =>
        simp only [map_add, Finset.sum_add_distrib, hx, hy]
    have dL : ∀ (X : 𝔤) (a : A), d (ℒ X a) = ℒ X (d a) := by
      intro X a
      rw [hC, hC, map_add, hd, hd, map_zero, zero_add, add_zero]
    have com : ∀ (Y : 𝔤) (α : MvPolynomial (Fin n) K ⊗[K] A),
        lieCartan b ℒ Y (dCartan b d i α) = dCartan b d i (lieCartan b ℒ Y α) := by
      intro Y α
      induction α using TensorProduct.induction_on with
      | zero => simp
      | tmul P a =>
        have key : ∑ j, (MvPolynomial.X j * P) ⊗ₜ[K] i ⁅Y, b j⁆ a
            + ∑ j, (P * liePoly b Y (MvPolynomial.X j)) ⊗ₜ[K] i (b j) a = 0 := by
          have e1 : ∀ j, (MvPolynomial.X j * P) ⊗ₜ[K] i ⁅Y, b j⁆ a
              = ∑ k, b.repr ⁅Y, b j⁆ k • ((MvPolynomial.X j * P) ⊗ₜ[K] i (b k) a) := by
            intro j
            rw [← lin b i ⁅Y, b j⁆ a, TensorProduct.tmul_sum]
            simp only [TensorProduct.tmul_smul]
          have e2 : ∀ j, (P * liePoly b Y (MvPolynomial.X j)) ⊗ₜ[K] i (b j) a
              = -∑ k, b.repr ⁅Y, b k⁆ j • ((MvPolynomial.X k * P) ⊗ₜ[K] i (b j) a) := by
            intro j
            simp only [liePoly, MvPolynomial.mkDerivation_X, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
              TensorProduct.neg_tmul, TensorProduct.sum_tmul, mul_smul_comm, smul_mul_assoc,
              TensorProduct.smul_tmul', mul_comm P]
          simp only [e1, e2, Finset.sum_neg_distrib]
          rw [add_neg_eq_zero, Finset.sum_comm]
        have e3 : ∀ j, lieCartan b ℒ Y ((MvPolynomial.X j * P) ⊗ₜ[K] i (b j) a)
            = ((MvPolynomial.X j * liePoly b Y P) ⊗ₜ[K] i (b j) a
              + (MvPolynomial.X j * P) ⊗ₜ[K] i (b j) (ℒ Y a))
              + ((MvPolynomial.X j * P) ⊗ₜ[K] i ⁅Y, b j⁆ a
              + (P * liePoly b Y (MvPolynomial.X j)) ⊗ₜ[K] i (b j) a) := by
          intro j
          rw [lie_tmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, TensorProduct.add_tmul,
            show ℒ Y (i (b j) a) = i (b j) (ℒ Y a) + i ⁅Y, b j⁆ a by
              rw [← hLi]; abel, TensorProduct.tmul_add]
          abel
        rw [dC_tmul, map_sub, map_sum, lie_tmul, lie_tmul, map_add, dC_tmul, dC_tmul, dL]
        simp only [e3]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib (f := fun j => (MvPolynomial.X j * P) ⊗ₜ[K] i ⁅Y, b j⁆ a),
          key, add_zero, Finset.sum_add_distrib]
        abel
      | add x y hx hy => simp only [map_add, hx, hy]
    have bas : ∀ a : A, isBasic d i a ↔ isHor i a ∧ isInv ℒ a := by
      intro a
      constructor
      · intro h
        exact ⟨fun X => (h X).1, fun X => by rw [hC, (h X).1, (h X).2, map_zero, add_zero]⟩
      · rintro ⟨h1, h2⟩ X
        refine ⟨h1 X, ?_⟩
        have := h2 X
        rwa [hC, h1 X, map_zero, zero_add] at this
    refine ⟨ev, ?_, sq2, dL, com, ?_, bas, ?_, ?_, ?_⟩
    · intro α X
      rw [sq, map_neg]
      congr 1
      induction α using TensorProduct.induction_on with
      | zero => simp
      | tmul P a =>
        rw [map_sum, ev_tmul, map_smul, ← lin b ℒ X a, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.map_tmul, ev_tmul, LinearMap.mulLeft_apply, map_mul,
          MvPolynomial.eval_X, mul_comm, mul_smul]
      | add x y hx hy =>
        simp only [map_add, Finset.sum_add_distrib, hx, hy]
    · intro α hα
      refine ⟨fun Y => by rw [com, hα Y, map_zero], ?_⟩
      rw [sq2]
      simp [fun j => hα (b j)]
    · intro a h X
      exact ⟨(h X).2, by rw [hd, map_zero]⟩
    · intro top
      have i1 : ∀ X, i X 1 = 0 := by
        intro X
        have := ider X 0 1 g1 1
        simpa using this
      have L1 : ∀ X, ℒ X 1 = 0 := by
        intro X
        have := Lder X 1 1
        simpa using this
      have hm : ∀ a c, isHor i a → isHor i c → isHor i (a * c) := by
        intro a c ha hc X
        have : ∀ x ∈ iSup grade, i X (x * c) = i X x * c := by
          intro x hx
          induction hx using Submodule.iSup_induction' with
          | mem k y hy => rw [ider X k y hy, hc X, mul_zero, smul_zero, add_zero]
          | zero => simp
          | add y z _ _ hy hz => rw [add_mul, map_add, hy, hz, map_add, add_mul]
        rw [this a (top a), ha X, zero_mul]
      have im : ∀ a c, isInv ℒ a → isInv ℒ c → isInv ℒ (a * c) := by
        intro a c ha hc X
        rw [Lder, ha X, hc X, zero_mul, mul_zero, add_zero]
      let H : Subalgebra K A :=
        { carrier := {a | isHor i a}
          mul_mem' := fun ha hc => hm _ _ ha hc
          add_mem' := fun ha hc X => by rw [map_add, ha X, hc X, add_zero]
          algebraMap_mem' := fun r X => by
            rw [Algebra.algebraMap_eq_smul_one, map_smul, i1, smul_zero] }
      let I : Subalgebra K A :=
        { carrier := {a | isInv ℒ a}
          mul_mem' := fun ha hc => im _ _ ha hc
          add_mem' := fun ha hc X => by rw [map_add, ha X, hc X, add_zero]
          algebraMap_mem' := fun r X => by
            rw [Algebra.algebraMap_eq_smul_one, map_smul, L1, smul_zero] }
      refine ⟨⟨H, fun a => Iff.rfl⟩, ⟨I, fun a => Iff.rfl⟩, ⟨H ⊓ I, fun a => ?_⟩⟩
      rw [bas]
      exact Iff.rfl
    · intro a h
      have h' := (bas a).1 h
      refine ⟨fun Y => ?_, ?_⟩
      · rw [lie_tmul, h'.2 Y, Derivation.map_one_eq_zero, TensorProduct.zero_tmul,
          TensorProduct.tmul_zero, add_zero]
      · rw [dC_tmul]
        simp [h'.1 _]
  · letI : LieRing ℝ := LieRing.ofAssociativeRing
    letI : LieAlgebra ℝ ℝ := LieAlgebra.ofAssociativeAlgebra
    let N : (ℝ × ℝ) →ₗ[ℝ] OMA_H_S.W := TrivSqZeroExt.inrHom ℝ (ℝ × ℝ)
    let s : OMA_H_S.W →ₗ[ℝ] (ℝ × ℝ) := TrivSqZeroExt.sndHom ℝ (ℝ × ℝ)
    let p1 := LinearMap.fst ℝ ℝ ℝ
    let p2 := LinearMap.snd ℝ ℝ ℝ
    let d : OMA_H_S.W →ₗ[ℝ] OMA_H_S.W := N ∘ₗ (LinearMap.inr ℝ ℝ ℝ) ∘ₗ p1 ∘ₗ s
    let i0 : OMA_H_S.W →ₗ[ℝ] OMA_H_S.W := N ∘ₗ (LinearMap.inl ℝ ℝ ℝ) ∘ₗ p2 ∘ₗ s
    let L0 : OMA_H_S.W →ₗ[ℝ] OMA_H_S.W := N ∘ₗ s
    let i : ℝ →ₗ[ℝ] OMA_H_S.W →ₗ[ℝ] OMA_H_S.W := LinearMap.toSpanSingleton ℝ _ i0
    let L : ℝ →ₗ[ℝ] OMA_H_S.W →ₗ[ℝ] OMA_H_S.W := LinearMap.toSpanSingleton ℝ _ L0
    let G : ℤ → Submodule ℝ OMA_H_S.W := fun k =>
      { carrier := {a | (k ≠ 0 → a.fst = 0 ∧ a.snd.1 = 0) ∧ (k ≠ 1 → a.snd.2 = 0)}
        add_mem' := fun {a c} ha hc => by
          simp only [Set.mem_setOf_eq] at *
          exact ⟨fun h => by simp [(ha.1 h).1, (ha.1 h).2, (hc.1 h).1, (hc.1 h).2],
          fun h => by simp [ha.2 h, hc.2 h]⟩
        zero_mem' := by simp [Set.mem_setOf_eq]
        smul_mem' := fun r a ha => by
          simp only [Set.mem_setOf_eq] at *
          exact ⟨fun h => by simp [(ha.1 h).1, (ha.1 h).2], fun h => by simp [ha.2 h]⟩ }
    have df : ∀ a : OMA_H_S.W, (d a).fst = 0 ∧ (d a).snd = (0, a.snd.1) := fun a => ⟨rfl, rfl⟩
    have iF : ∀ (t : ℝ) (a : OMA_H_S.W), (i t a).fst = 0 ∧ (i t a).snd = (t * a.snd.2, 0) := fun t a => by
      refine ⟨?_, ?_⟩
      · change t • (0:ℝ) = 0; simp
      · change t • ((a.snd.2, 0) : ℝ × ℝ) = _; simp
    have LF : ∀ (t : ℝ) (a : OMA_H_S.W), (L t a).fst = 0 ∧ (L t a).snd = t • a.snd := fun t a => by
      refine ⟨?_, rfl⟩
      change t • (0:ℝ) = 0; simp
    have br : ∀ X Y : ℝ, ⁅X, Y⁆ = 0 := fun X Y => by
      rw [Ring.lie_def, mul_comm, sub_self]
    let b : Module.Basis (Fin 1) ℝ ℝ := Module.Basis.singleton (Fin 1) ℝ
    let x : OMA_H_S.W := TrivSqZeroExt.inr (1, 0)
    let e : OMA_H_S.W := TrivSqZeroExt.inr (0, 1)
    have xs : x.snd = (1, 0) := rfl
    have es : e.snd = (0, 1) := rfl
    refine ⟨ℝ, inferInstance, inferInstance, b, OMA_H_S.W, inferInstance, inferInstance, G, d, i, L,
      inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      apply TrivSqZeroExt.ext <;> simp [df]
    · intro X a
      apply TrivSqZeroExt.ext <;> simp [iF, Prod.ext_iff]
    · intro X Y a
      rw [br, map_zero, LinearMap.zero_apply]
      apply TrivSqZeroExt.ext
      · simp [LF]
      · simp [LF, smul_smul, mul_comm]
    · intro X Y a
      rw [br, map_zero, LinearMap.zero_apply]
      apply TrivSqZeroExt.ext
      · simp [LF, iF]
      · simp [LF, iF, Prod.ext_iff]; ring
    · intro X a
      apply TrivSqZeroExt.ext
      · simp [LF, iF, df]
      · simp [LF, iF, df, Prod.ext_iff]
    · intro k a ha
      refine ⟨fun h => ⟨(df a).1, by simp [df]⟩, fun h => ?_⟩
      have : k ≠ 0 := by omega
      simp [df, (ha.1 this).2]
    · intro X k a ha
      refine ⟨fun h => ?_, fun _ => by simp [iF]⟩
      have : k ≠ 1 := by omega
      simp [iF, ha.2 this]
    · intro X k a ha
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp [LF, (ha.1 h).2]
      · simp [LF, ha.2 h]
    · intro k a ha c
      by_cases h0 : k = 0
      · subst h0
        have h2 := ha.2 (by decide)
        apply TrivSqZeroExt.ext
        · simp [df]
        · simp [df, h2, Prod.ext_iff]
          ring
      · obtain ⟨f0, f1⟩ := ha.1 h0
        by_cases h1 : k = 1
        · subst h1
          apply TrivSqZeroExt.ext
          · simp [df]
          · simp [df, f0, f1, Prod.ext_iff]
        · have h2 := ha.2 h1
          have : a = 0 := by
            apply TrivSqZeroExt.ext
            · simpa using f0
            · simp [Prod.ext_iff, f1, h2]
          simp [this]
    · intro X k a ha c
      by_cases h0 : k = 0
      · subst h0
        have h2 := ha.2 (by decide)
        apply TrivSqZeroExt.ext
        · simp [iF]
        · simp [iF, h2, Prod.ext_iff]
          ring
      · obtain ⟨f0, f1⟩ := ha.1 h0
        by_cases h1 : k = 1
        · subst h1
          apply TrivSqZeroExt.ext
          · simp [iF]
          · simp [iF, f0, f1, Prod.ext_iff]
            ring
        · have h2 := ha.2 h1
          have : a = 0 := by
            apply TrivSqZeroExt.ext
            · simpa using f0
            · simp [Prod.ext_iff, f1, h2]
          simp [this]
    · intro X a c
      apply TrivSqZeroExt.ext
      · simp [LF]
      · simp [LF, Prod.ext_iff]
        constructor <;> ring
    · exact ⟨fun h => absurd rfl h, fun _ => by simp⟩
    · intro k l a ha c hc
      refine ⟨fun h => ?_, fun h => ?_⟩
      · by_cases hk : k = 0
        · have hl : l ≠ 0 := by omega
          simp [(hc.1 hl).1, (hc.1 hl).2]
        · simp [(ha.1 hk).1, (ha.1 hk).2]
      · by_cases hk : k = 0
        · have hl : l ≠ 1 := by omega
          have a2 := ha.2 (by omega : k ≠ 1)
          simp [a2, hc.2 hl]
          try exact Or.inr a2
        · by_cases hl : l = 0
          · have a2 := ha.2 (by omega : k ≠ 1)
            simp [(ha.1 hk).1, a2, hc.2 (by omega : l ≠ 1)]
          · simp [(ha.1 hk).1, (hc.1 hl).1]
    · intro a
      have h0 : TrivSqZeroExt.inl a.fst + a.snd.1 • x ∈ G 0 :=
        ⟨fun h => (h rfl).elim, fun _ => by simp [xs]⟩
      have h1 : a.snd.2 • e ∈ G 1 := ⟨fun _ => by simp [es, e], fun h => (h rfl).elim⟩
      have : a = (TrivSqZeroExt.inl a.fst + a.snd.1 • x) + a.snd.2 • e := by
        apply TrivSqZeroExt.ext
        · simp [x, e]
        · simp [xs, es, Prod.ext_iff]
      rw [this]
      exact add_mem (le_iSup G 0 h0) (le_iSup G 1 h1)
    · intro h
      have := congrArg (fun f : OMA_H_S.W →ₗ[ℝ] OMA_H_S.W => (f x).snd.2) h
      simp [df, xs] at this
    · intro h
      have := congrArg (fun f : ℝ →ₗ[ℝ] OMA_H_S.W →ₗ[ℝ] OMA_H_S.W => (f 1 e).snd.1) h
      simp [iF, es] at this
    · intro h
      have := congrArg (fun f : ℝ →ₗ[ℝ] OMA_H_S.W →ₗ[ℝ] OMA_H_S.W => (f 1 x).snd.1) h
      simp [LF, xs] at this
    · have d1 : d 1 = 0 := by
        apply TrivSqZeroExt.ext <;> simp [df]
      have i1 : ∀ t, i t 1 = 0 := fun t => by
        apply TrivSqZeroExt.ext <;> simp [iF, Prod.ext_iff]
      refine ⟨1, fun X => ⟨i1 X, by rw [d1, map_zero]⟩, one_ne_zero, ?_, ?_⟩
      · rw [dC_tmul]
        simp [d1, i1]
      · rintro ⟨β, _, hβ⟩
        have := congrArg (evalAt b 0) hβ
        have ev : ∀ (α : MvPolynomial (Fin 1) ℝ ⊗[ℝ] OMA_H_S.W), (evalAt b 0 (dCartan b d i α)).fst = 0 := by
          intro α
          induction α using TensorProduct.induction_on with
          | zero => simp
          | tmul P a =>
            rw [dC_tmul, map_sub, map_sum]
            simp only [ev_tmul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_smul,
              df, iF, smul_zero, Finset.sum_const_zero, sub_zero]
          | add y z hy hz => simp only [map_add, TrivSqZeroExt.fst_add, hy, hz, add_zero]
        have h2 := congrArg TrivSqZeroExt.fst this
        rw [ev, ev_tmul] at h2
        simp at h2
    · refine ⟨(1 : MvPolynomial (Fin 1) ℝ) ⊗ₜ[ℝ] x, fun h => ?_⟩
      have h2 := congrArg (fun z => (evalAt b 1 z).snd.1) h
      have dx : d x = e := by
        apply TrivSqZeroExt.ext <;> simp [df, xs, es, e]
      have de : d e = 0 := by
        apply TrivSqZeroExt.ext <;> simp [df, es]
      have ix : ∀ t, i t x = 0 := fun t => by
        apply TrivSqZeroExt.ext <;> simp [iF, xs, Prod.ext_iff]
      have ie : i (b 0) e = x := by
        apply TrivSqZeroExt.ext
        · simp [iF, x]
        · simp [iF, es, xs, b]
      have dd : dCartan b d i (dCartan b d i ((1 : MvPolynomial (Fin 1) ℝ) ⊗ₜ[ℝ] x))
          = -((MvPolynomial.X 0 * 1 : MvPolynomial (Fin 1) ℝ) ⊗ₜ[ℝ] x) := by
        rw [dC_tmul]
        simp only [dx, ix, TensorProduct.tmul_zero, Finset.sum_const_zero, sub_zero]
        rw [dC_tmul]
        simp [de, ie]
      simp only [dd, map_neg, ev_tmul, map_zero] at h2
      simp [xs, b] at h2
