import OMAStatements.S_mo_306537
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.InfiniteSum.Defs

namespace OMA.P_mo_306537

open OMA.S_mo_306537 MvPolynomial Set

section General

variable {k : Type*} [Field k]

/-! ### Section 1: Projective space, Zariski topology, regular functions, and Segre maps -/

def mkProj {n : ℕ} (v : Fin n → k) (hv : v ≠ 0) : ProjSpace k n :=
  Quotient.mk (projSetoid k n) ⟨v, hv⟩

lemma mkProj_eq_iff {n : ℕ} {v w : Fin n → k} (hv : v ≠ 0) (hw : w ≠ 0) :
    mkProj v hv = mkProj w hw ↔ ∃ c : k, c ≠ 0 ∧ w = c • v :=
  Quotient.eq

lemma exists_rep {n : ℕ} (x : ProjSpace k n) : ∃ v : NonzeroVec k n, mkProj v.1 v.2 = x :=
  Quotient.exists_rep x

lemma eval_smul_of_isHomogeneous {n e : ℕ} {P : MvPolynomial (Fin n) k}
    (hP : P.IsHomogeneous e) (c : k) (v : Fin n → k) :
    eval (c • v) P = c ^ e * eval v P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : (∑ i ∈ s.support, s i) = e := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (mem_support_iff.mp hs)
  simp only [eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring


lemma eval_aeval_eq {m n : ℕ} (v : Fin m → k) (Φ : Fin n → MvPolynomial (Fin m) k)
    (R : MvPolynomial (Fin n) k) :
    eval v (aeval Φ R) = eval (fun j => eval v (Φ j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add R₁ R₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X R₁ j h₁ => simp only [map_mul, h₁, aeval_X, eval_X]

lemma projVanishes_mkProj_iff {n e : ℕ} {P : MvPolynomial (Fin n) k}
    (hP : P.IsHomogeneous e) {v : Fin n → k} (hv : v ≠ 0) :
    ProjVanishes P (mkProj v hv) ↔ eval v P = 0 := by
  constructor
  · intro h; exact h ⟨v, hv⟩ rfl
  · intro h0 w hw
    rcases (mkProj_eq_iff w.2 hv).mp hw with ⟨c, hc, hvw⟩
    rw [hvw, eval_smul_of_isHomogeneous hP, mul_eq_zero] at h0
    exact h0.resolve_left (pow_ne_zero e hc)

lemma evalHomogRatio_mkProj_iff {n e : ℕ} {P Q : MvPolynomial (Fin n) k}
    (hP : P.IsHomogeneous e) (hQ : Q.IsHomogeneous e)
    {v : Fin n → k} (hv : v ≠ 0) {val : k} :
    EvalHomogRatio P Q (mkProj v hv) val ↔ eval v Q ≠ 0 ∧ eval v P / eval v Q = val := by
  constructor
  · intro h; exact h ⟨v, hv⟩ rfl
  · rintro ⟨hq, hval⟩ w hw
    rcases (mkProj_eq_iff hv w.2).mp hw.symm with ⟨c, hc, hwv⟩
    have hce : c ^ e ≠ 0 := pow_ne_zero e hc
    rw [hwv, eval_smul_of_isHomogeneous hP, eval_smul_of_isHomogeneous hQ]
    exact ⟨mul_ne_zero hce hq, by rw [mul_div_mul_left _ _ hce, hval]⟩

lemma isProjClosed_empty (n : ℕ) : IsProjClosed (∅ : Set (ProjSpace k n)) := by
  refine ⟨{(1 : MvPolynomial (Fin n) k)}, ?_, ?_⟩
  · intro P hP; rw [mem_singleton_iff.mp hP]; exact ⟨0, isHomogeneous_one (Fin n) k⟩
  · ext x; simp only [mem_empty_iff_false, false_iff, projZeroLocus, mem_ofPred_eq,
      mem_singleton_iff, forall_eq]
    rcases exists_rep x with ⟨v, rfl⟩
    intro h; exact (one_ne_zero (α := k)) (by simpa using h v rfl)

lemma isProjClosed_univ (n : ℕ) : IsProjClosed (univ : Set (ProjSpace k n)) :=
  ⟨∅, fun _ h => False.elim h, by ext x; simp [projZeroLocus]⟩

lemma isProjClosed_single {n e : ℕ} {P : MvPolynomial (Fin n) k} (hP : P.IsHomogeneous e) :
    IsProjClosed {x : ProjSpace k n | ProjVanishes P x} :=
  ⟨{P}, fun _ h => ⟨e, mem_singleton_iff.mp h ▸ hP⟩, by ext x; simp [projZeroLocus]⟩

lemma isProjClosed_sInter {n : ℕ} (ℱ : Set (Set (ProjSpace k n)))
    (hℱ : ∀ F ∈ ℱ, IsProjClosed F) : IsProjClosed (⋂₀ ℱ) := by
  refine ⟨{P | (∃ e, P.IsHomogeneous e) ∧ ∃ F ∈ ℱ, ∀ x ∈ F, ProjVanishes P x},
    fun P hP => hP.1, ?_⟩
  ext x; simp only [mem_sInter, projZeroLocus, mem_ofPred_eq]
  constructor
  · intro hx P ⟨_, F, hF, hPF⟩; exact hPF x (hx F hF)
  · intro hx F hF
    rcases hℱ F hF with ⟨S, hS, rfl⟩
    intro P hP
    exact hx P ⟨hS P hP, projZeroLocus S, hF, fun y hy => hy P hP⟩

lemma isProjClosed_iInter {n : ℕ} {ι : Sort*} (F : ι → Set (ProjSpace k n))
    (hF : ∀ i, IsProjClosed (F i)) : IsProjClosed (⋂ i, F i) := by
  rw [← sInter_range]; exact isProjClosed_sInter _ (by rintro _ ⟨i, rfl⟩; exact hF i)

lemma isProjClosed_inter {n : ℕ} {F₁ F₂ : Set (ProjSpace k n)}
    (h₁ : IsProjClosed F₁) (h₂ : IsProjClosed F₂) : IsProjClosed (F₁ ∩ F₂) := by
  rw [inter_eq_iInter]; exact isProjClosed_iInter _ fun b => by cases b <;> assumption

lemma isProjClosed_union {n : ℕ} {F₁ F₂ : Set (ProjSpace k n)}
    (h₁ : IsProjClosed F₁) (h₂ : IsProjClosed F₂) : IsProjClosed (F₁ ∪ F₂) := by
  rcases h₁ with ⟨S₁, hS₁, rfl⟩
  rcases h₂ with ⟨S₂, hS₂, rfl⟩
  refine ⟨{R | ∃ P₁ ∈ S₁, ∃ P₂ ∈ S₂, R = P₁ * P₂}, ?_, ?_⟩
  · rintro _ ⟨P₁, hP₁, P₂, hP₂, rfl⟩
    rcases hS₁ P₁ hP₁ with ⟨e₁, he₁⟩
    rcases hS₂ P₂ hP₂ with ⟨e₂, he₂⟩
    exact ⟨e₁ + e₂, he₁.mul he₂⟩
  · ext x; rcases exists_rep x with ⟨v, rfl⟩
    simp only [mem_union, projZeroLocus, mem_ofPred_eq]
    constructor
    · rintro (h | h) _ ⟨P₁, hP₁, P₂, hP₂, rfl⟩
      · rcases hS₁ P₁ hP₁ with ⟨e₁, he₁⟩
        rcases hS₂ P₂ hP₂ with ⟨e₂, he₂⟩
        rw [projVanishes_mkProj_iff (he₁.mul he₂), map_mul, h P₁ hP₁ v rfl, zero_mul]
      · rcases hS₁ P₁ hP₁ with ⟨e₁, he₁⟩
        rcases hS₂ P₂ hP₂ with ⟨e₂, he₂⟩
        rw [projVanishes_mkProj_iff (he₁.mul he₂), map_mul, h P₂ hP₂ v rfl, mul_zero]
    · intro h
      by_contra hnot; push Not at hnot
      rcases hnot with ⟨⟨P₁, hP₁, h1⟩, ⟨P₂, hP₂, h2⟩⟩
      rcases hS₁ P₁ hP₁ with ⟨e₁, he₁⟩
      rcases hS₂ P₂ hP₂ with ⟨e₂, he₂⟩
      rw [projVanishes_mkProj_iff he₁] at h1
      rw [projVanishes_mkProj_iff he₂] at h2
      have h12 := h (P₁ * P₂) ⟨P₁, hP₁, P₂, hP₂, rfl⟩ v rfl
      rw [map_mul] at h12
      exact mul_ne_zero h1 h2 h12

lemma isProjClosed_biUnion_finset {n : ℕ} {α : Type*} (s : Finset α)
    (F : α → Set (ProjSpace k n)) (hF : ∀ a ∈ s, IsProjClosed (F a)) :
    IsProjClosed (⋃ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isProjClosed_empty (k := k) n
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact isProjClosed_union (hF a (Finset.mem_insert_self a s))
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

lemma isProjClosed_singleton {n : ℕ} (p : ProjSpace k n) :
    IsProjClosed ({p} : Set (ProjSpace k n)) := by
  rcases exists_rep p with ⟨v, rfl⟩
  have hne : ∃ i₀ : Fin n, v.1 i₀ ≠ 0 := Function.ne_iff.mp v.2
  rcases hne with ⟨i₀, hi₀⟩
  refine ⟨{P | ∃ i j : Fin n, P = C (v.1 j) * X i - C (v.1 i) * X j}, ?_, ?_⟩
  · rintro _ ⟨i, j, rfl⟩
    exact ⟨1, by
      have h1 : (C (v.1 j) * X i : MvPolynomial (Fin n) k).IsHomogeneous 1 := by
        simpa using (isHomogeneous_C (Fin n) (v.1 j)).mul (MvPolynomial.isHomogeneous_X k i)
      have h2 : (C (v.1 i) * X j : MvPolynomial (Fin n) k).IsHomogeneous 1 := by
        simpa using (isHomogeneous_C (Fin n) (v.1 i)).mul (MvPolynomial.isHomogeneous_X k j)
      exact h1.sub h2⟩
  · ext q; rcases exists_rep q with ⟨w, rfl⟩
    simp only [mem_singleton_iff, projZeroLocus, mem_ofPred_eq]
    constructor
    · rintro hq _ ⟨i, j, rfl⟩ u hu
      rcases (mkProj_eq_iff v.2 u.2).mp (hq.symm.trans hu.symm) with ⟨c, _, hcu⟩
      rw [hcu]; simp; ring
    · intro h
      have hrel : ∀ i : Fin n, v.1 i₀ * w.1 i = v.1 i * w.1 i₀ := fun i => by
        have := h _ ⟨i, i₀, rfl⟩ w rfl
        simp only [map_sub, map_mul, eval_C, eval_X] at this
        exact sub_eq_zero.mp this
      have hw0 : w.1 i₀ ≠ 0 := by
        intro h0; apply w.2; ext i
        have := hrel i; rw [h0, mul_zero] at this
        exact (mul_eq_zero.mp this).resolve_left hi₀
      refine (mkProj_eq_iff w.2 v.2).mpr ⟨v.1 i₀ * (w.1 i₀)⁻¹,
        mul_ne_zero hi₀ (inv_ne_zero hw0), ?_⟩
      ext i; simp only [Pi.smul_apply, smul_eq_mul]
      calc v.1 i = v.1 i * w.1 i₀ * (w.1 i₀)⁻¹ := by rw [mul_inv_cancel_right₀ hw0]
        _ = v.1 i₀ * w.1 i * (w.1 i₀)⁻¹ := by rw [hrel i]
        _ = v.1 i₀ * (w.1 i₀)⁻¹ * w.1 i := by ring

lemma isProjClosed_projClosure {n : ℕ} (A : Set (ProjSpace k n)) :
    IsProjClosed (projClosure A) :=
  isProjClosed_sInter _ fun _ h => h.1

lemma subset_projClosure {n : ℕ} (A : Set (ProjSpace k n)) : A ⊆ projClosure A :=
  fun _ hx _ hF => hF.2 hx

lemma projClosure_minimal {n : ℕ} {A F : Set (ProjSpace k n)}
    (hAF : A ⊆ F) (hF : IsProjClosed F) : projClosure A ⊆ F :=
  fun _ hx => hx F ⟨hF, hAF⟩

lemma projClosure_eq_of_closed {n : ℕ} {F : Set (ProjSpace k n)} (hF : IsProjClosed F) :
    projClosure F = F :=
  Subset.antisymm (projClosure_minimal Subset.rfl hF) (subset_projClosure F)

lemma projClosure_mono {n : ℕ} {A B : Set (ProjSpace k n)} (h : A ⊆ B) :
    projClosure A ⊆ projClosure B :=
  projClosure_minimal (h.trans (subset_projClosure B)) (isProjClosed_projClosure B)

lemma mem_projClosure_iff {n : ℕ} {A : Set (ProjSpace k n)} {x : ProjSpace k n} :
    x ∈ projClosure A ↔ ∀ (e : ℕ) (P : MvPolynomial (Fin n) k),
      P.IsHomogeneous e → (∀ y ∈ A, ProjVanishes P y) → ProjVanishes P x := by
  constructor
  · intro hx e P hP hA
    exact hx {z | ProjVanishes P z} ⟨isProjClosed_single hP, hA⟩
  · rintro h _ ⟨⟨S, hS, rfl⟩, hAF⟩ P hP
    rcases hS P hP with ⟨e, he⟩
    exact h e P he fun y hy => hAF hy P hP

lemma isProjIrreducible_projClosure {n : ℕ} {A : Set (ProjSpace k n)}
    (hA : IsProjIrreducible A) : IsProjIrreducible (projClosure A) := by
  refine ⟨hA.1.mono (subset_projClosure A), fun F₁ F₂ h₁ h₂ hsub => ?_⟩
  rcases hA.2 F₁ F₂ h₁ h₂ ((subset_projClosure A).trans hsub) with h | h
  · exact Or.inl (projClosure_minimal h h₁)
  · exact Or.inr (projClosure_minimal h h₂)

lemma isRelOpen_self {n : ℕ} (X : Set (ProjSpace k n)) : IsRelOpen X X :=
  ⟨Subset.rfl, ∅, isProjClosed_empty n, by simp⟩

lemma isRelOpen_empty {n : ℕ} (X : Set (ProjSpace k n)) : IsRelOpen X ∅ :=
  ⟨empty_subset X, univ, isProjClosed_univ n, by simp⟩

lemma isRelOpen_diff {n : ℕ} (X : Set (ProjSpace k n)) {F : Set (ProjSpace k n)}
    (hF : IsProjClosed F) : IsRelOpen X (X \ F) :=
  ⟨sdiff_subset, F, hF, rfl⟩

lemma isRelOpen_nonvanish {n e : ℕ} (X : Set (ProjSpace k n))
    {Q : MvPolynomial (Fin n) k} (hQ : Q.IsHomogeneous e) :
    IsRelOpen X {x ∈ X | ¬ ProjVanishes Q x} :=
  ⟨fun _ h => h.1, {x | ProjVanishes Q x}, isProjClosed_single hQ, rfl⟩

lemma isRelOpen_inter {n : ℕ} {X U₁ U₂ : Set (ProjSpace k n)}
    (h₁ : IsRelOpen X U₁) (h₂ : IsRelOpen X U₂) : IsRelOpen X (U₁ ∩ U₂) := by
  rcases h₁ with ⟨_, F₁, hF₁, rfl⟩
  rcases h₂ with ⟨_, F₂, hF₂, rfl⟩
  exact ⟨fun _ h => h.1.1, F₁ ∪ F₂, isProjClosed_union hF₁ hF₂,
    by ext x; simp only [mem_inter_iff, mem_sdiff, mem_union]; tauto⟩

lemma isRelOpen_iUnion {n : ℕ} {ι : Sort*} {X : Set (ProjSpace k n)}
    {U : ι → Set (ProjSpace k n)} (hU : ∀ i, IsRelOpen X (U i)) :
    IsRelOpen X (⋃ i, U i) := by
  choose F hFc hFeq using fun i => (hU i).2
  refine ⟨iUnion_subset fun i => (hU i).1, ⋂ i, F i, isProjClosed_iInter F hFc, ?_⟩
  ext x; simp only [mem_iUnion, mem_sdiff, mem_iInter]
  constructor
  · rintro ⟨i, hx⟩; rw [hFeq i] at hx; exact ⟨hx.1, fun h => hx.2 (h i)⟩
  · rintro ⟨hx, hnot⟩
    push Not at hnot; rcases hnot with ⟨i, hi⟩
    exact ⟨i, by rw [hFeq i]; exact ⟨hx, hi⟩⟩

lemma isRelOpen_trans {n : ℕ} {X U W : Set (ProjSpace k n)}
    (hU : IsRelOpen X U) (hW : IsRelOpen U W) : IsRelOpen X W := by
  rcases hU with ⟨_, F₁, hF₁, rfl⟩
  rcases hW with ⟨_, F₂, hF₂, rfl⟩
  exact ⟨fun _ h => h.1.1, F₁ ∪ F₂, isProjClosed_union hF₁ hF₂,
    by ext x; simp only [mem_sdiff, mem_union]; tauto⟩

lemma isRelOpen_restrict {n : ℕ} {X Y U : Set (ProjSpace k n)}
    (hYX : Y ⊆ X) (hU : IsRelOpen X U) : IsRelOpen Y (Y ∩ U) := by
  rcases hU with ⟨_, F, hF, rfl⟩
  exact ⟨inter_subset_left, F, hF, by
    ext x; simp only [mem_inter_iff, mem_sdiff]
    exact ⟨fun ⟨hy, _, hnf⟩ => ⟨hy, hnf⟩, fun ⟨hy, hnf⟩ => ⟨hy, hYX hy, hnf⟩⟩⟩

lemma relOpen_inter_nonempty {n : ℕ} {X U₁ U₂ : Set (ProjSpace k n)}
    (hX : IsProjIrreducible X) (h₁ : IsRelOpen X U₁) (h₂ : IsRelOpen X U₂)
    (hne₁ : U₁.Nonempty) (hne₂ : U₂.Nonempty) : (U₁ ∩ U₂).Nonempty := by
  rcases h₁ with ⟨_, F₁, hF₁, rfl⟩
  rcases h₂ with ⟨_, F₂, hF₂, rfl⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : X ⊆ F₁ ∪ F₂ := fun x hx => by
    by_cases h1 : x ∈ F₁
    · exact Or.inl h1
    · by_cases h2 : x ∈ F₂
      · exact Or.inr h2
      · exact False.elim (Set.notMem_empty x (hemp ▸ ⟨⟨hx, h1⟩, ⟨hx, h2⟩⟩))
  rcases hX.2 F₁ F₂ hF₁ hF₂ hsub with h | h
  · rcases hne₁ with ⟨x, hx, hnf⟩; exact hnf (h hx)
  · rcases hne₂ with ⟨x, hx, hnf⟩; exact hnf (h hx)

lemma isProjIrreducible_relOpen {n : ℕ} {X U : Set (ProjSpace k n)}
    (hX : IsProjIrreducible X) (hU : IsRelOpen X U) (hne : U.Nonempty) :
    IsProjIrreducible U := by
  rcases hU with ⟨_, F, hF, rfl⟩
  refine ⟨hne, fun F₁ F₂ h₁ h₂ hsub => ?_⟩
  have hXsub : X ⊆ (F ∪ F₁) ∪ F₂ := fun x hx => by
    by_cases hxF : x ∈ F
    · exact Or.inl (Or.inl hxF)
    · rcases hsub ⟨hx, hxF⟩ with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  rcases hX.2 (F ∪ F₁) F₂ (isProjClosed_union hF h₁) h₂ hXsub with h | h
  · exact Or.inl fun x ⟨hx, hnf⟩ => (h hx).resolve_left hnf
  · exact Or.inr fun x ⟨hx, _⟩ => h hx

lemma projClosure_relOpen_eq {n : ℕ} {X U : Set (ProjSpace k n)}
    (hXc : IsProjClosed X) (hXi : IsProjIrreducible X)
    (hU : IsRelOpen X U) (hne : U.Nonempty) : projClosure U = X := by
  refine Subset.antisymm (projClosure_minimal hU.1 hXc) ?_
  rcases hU with ⟨_, F, hF, rfl⟩
  have hsub : X ⊆ F ∪ projClosure (X \ F) := fun x hx => by
    by_cases hxF : x ∈ F
    · exact Or.inl hxF
    · exact Or.inr (subset_projClosure _ ⟨hx, hxF⟩)
  rcases hXi.2 F (projClosure (X \ F)) hF (isProjClosed_projClosure _) hsub with h | h
  · rcases hne with ⟨x, hx, hnf⟩; exact False.elim (hnf (h hx))
  · exact h

lemma isRegularOn_mono {n : ℕ} {X U U' : Set (ProjSpace k n)} {f : ProjSpace k n → k}
    (hf : IsRegularOn X U f) (hU' : IsRelOpen X U') (hsub : U' ⊆ U) :
    IsRegularOn X U' f := fun x hx => by
  rcases hf x (hsub hx) with ⟨W, e, P, Q, hW, hxW, hWU, hP, hQ, hev⟩
  exact ⟨W ∩ U', e, P, Q, isRelOpen_inter hW hU', ⟨hxW, hx⟩, inter_subset_right,
    hP, hQ, fun z hz => hev z hz.1⟩

lemma isRegularOn_congr {n : ℕ} {X U : Set (ProjSpace k n)} {f g : ProjSpace k n → k}
    (hf : IsRegularOn X U f) (hfg : ∀ z ∈ U, f z = g z) : IsRegularOn X U g :=
  fun x hx => by
    rcases hf x hx with ⟨W, e, P, Q, hW, hxW, hWU, hP, hQ, hev⟩
    exact ⟨W, e, P, Q, hW, hxW, hWU, hP, hQ, fun z hz => hfg z (hWU hz) ▸ hev z hz⟩

lemma isRegularOn_of_local {n : ℕ} {X U : Set (ProjSpace k n)} {f : ProjSpace k n → k}
    (hloc : ∀ x ∈ U, ∃ W, IsRelOpen X W ∧ x ∈ W ∧ W ⊆ U ∧ IsRegularOn X W f) :
    IsRegularOn X U f := fun x hx => by
  rcases hloc x hx with ⟨W, _, hxW, hWU, hfW⟩
  rcases hfW x hxW with ⟨W', e, P, Q, hW', hxW', hW'W, hP, hQ, hev⟩
  exact ⟨W', e, P, Q, hW', hxW', hW'W.trans hWU, hP, hQ, hev⟩

lemma isRegularOn_const {n : ℕ} (X U : Set (ProjSpace k n)) (hU : IsRelOpen X U) (c : k) :
    IsRegularOn X U (fun _ => c) := fun x hx =>
  ⟨U, 0, C c, 1, hU, hx, Subset.rfl, isHomogeneous_C _ c, isHomogeneous_one _ k,
    fun _ _ _ _ => ⟨by simp, by simp⟩⟩

lemma isRegularOn_ratio {n e : ℕ} {X U : Set (ProjSpace k n)} (hU : IsRelOpen X U)
    {P Q : MvPolynomial (Fin n) k} (hP : P.IsHomogeneous e) (hQ : Q.IsHomogeneous e)
    {f : ProjSpace k n → k} (hev : ∀ z ∈ U, EvalHomogRatio P Q z (f z)) :
    IsRegularOn X U f := fun _ hx =>
  ⟨U, e, P, Q, hU, hx, Subset.rfl, hP, hQ, hev⟩

lemma isRegularOn_add {n : ℕ} {X U : Set (ProjSpace k n)} {f g : ProjSpace k n → k}
    (hf : IsRegularOn X U f) (hg : IsRegularOn X U g) :
    IsRegularOn X U (fun z => f z + g z) := fun x hx => by
  rcases hf x hx with ⟨W₁, e₁, P₁, Q₁, hW₁, hx₁, hsub₁, hP₁, hQ₁, hev₁⟩
  rcases hg x hx with ⟨W₂, e₂, P₂, Q₂, hW₂, hx₂, _, hP₂, hQ₂, hev₂⟩
  refine ⟨W₁ ∩ W₂, e₁ + e₂, P₁ * Q₂ + Q₁ * P₂, Q₁ * Q₂, isRelOpen_inter hW₁ hW₂,
    ⟨hx₁, hx₂⟩, inter_subset_left.trans hsub₁,
    (hP₁.mul hQ₂).add (hQ₁.mul hP₂), hQ₁.mul hQ₂, fun z hz v hv => ?_⟩
  rcases hev₁ z hz.1 v hv with ⟨hq₁, hv₁⟩
  rcases hev₂ z hz.2 v hv with ⟨hq₂, hv₂⟩
  refine ⟨by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
  simp only [map_add, map_mul]
  rw [← hv₁, ← hv₂]; field_simp

lemma isRegularOn_neg {n : ℕ} {X U : Set (ProjSpace k n)} {f : ProjSpace k n → k}
    (hf : IsRegularOn X U f) : IsRegularOn X U (fun z => -f z) := fun x hx => by
  rcases hf x hx with ⟨W, e, P, Q, hW, hxW, hsub, hP, hQ, hev⟩
  refine ⟨W, e, -P, Q, hW, hxW, hsub, hP.neg, hQ, fun z hz v hv => ?_⟩
  rcases hev z hz v hv with ⟨hq, hval⟩
  exact ⟨hq, by rw [map_neg, neg_div, hval]⟩

lemma isRegularOn_sub {n : ℕ} {X U : Set (ProjSpace k n)} {f g : ProjSpace k n → k}
    (hf : IsRegularOn X U f) (hg : IsRegularOn X U g) :
    IsRegularOn X U (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using isRegularOn_add hf (isRegularOn_neg hg)

lemma isRegularOn_mul {n : ℕ} {X U : Set (ProjSpace k n)} {f g : ProjSpace k n → k}
    (hf : IsRegularOn X U f) (hg : IsRegularOn X U g) :
    IsRegularOn X U (fun z => f z * g z) := fun x hx => by
  rcases hf x hx with ⟨W₁, e₁, P₁, Q₁, hW₁, hx₁, hsub₁, hP₁, hQ₁, hev₁⟩
  rcases hg x hx with ⟨W₂, e₂, P₂, Q₂, hW₂, hx₂, _, hP₂, hQ₂, hev₂⟩
  refine ⟨W₁ ∩ W₂, e₁ + e₂, P₁ * P₂, Q₁ * Q₂, isRelOpen_inter hW₁ hW₂,
    ⟨hx₁, hx₂⟩, inter_subset_left.trans hsub₁, hP₁.mul hP₂, hQ₁.mul hQ₂,
    fun z hz v hv => ?_⟩
  rcases hev₁ z hz.1 v hv with ⟨hq₁, hv₁⟩
  rcases hev₂ z hz.2 v hv with ⟨hq₂, hv₂⟩
  refine ⟨by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
  simp only [map_mul]; rw [← hv₁, ← hv₂]; field_simp

lemma isRegularOn_finset_sum {n : ℕ} {α : Type*} (s : Finset α)
    {X U : Set (ProjSpace k n)} (hU : IsRelOpen X U) (f : α → ProjSpace k n → k)
    (hf : ∀ a ∈ s, IsRegularOn X U (f a)) :
    IsRegularOn X U (fun z => ∑ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRegularOn_const X U hU 0
  | @insert a s ha ih =>
    have hsum : (fun z => ∑ b ∈ insert a s, f b z) =
        fun z => f a z + ∑ b ∈ s, f b z := funext fun z => Finset.sum_insert ha
    rw [hsum]
    exact isRegularOn_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma isRelOpen_regular_ne_zero {n : ℕ} {X U : Set (ProjSpace k n)} {f : ProjSpace k n → k}
    (hf : IsRegularOn X U f) : IsRelOpen X {z ∈ U | f z ≠ 0} := by
  have hloc : ∀ x : {z ∈ U | f z ≠ 0}, ∃ W, IsRelOpen X W ∧ x.1 ∈ W ∧
      W ⊆ {z ∈ U | f z ≠ 0} := fun x => by
    rcases x with ⟨x, hxU, hfx⟩
    rcases hf x hxU with ⟨W, e, P, Q, hW, hxW, hWU, hP, _, hev⟩
    refine ⟨W ∩ {z ∈ X | ¬ ProjVanishes P z},
      isRelOpen_inter hW (isRelOpen_nonvanish X hP), ⟨hxW, hW.1 hxW, ?_⟩, ?_⟩
    · intro hvan; rcases exists_rep x with ⟨v, rfl⟩
      rcases hev _ hxW v rfl with ⟨_, hval⟩
      rw [hvan v rfl, zero_div] at hval; exact hfx hval.symm
    · rintro z ⟨hzW, _, hnp⟩
      refine ⟨hWU hzW, fun hfz => hnp ?_⟩
      rcases exists_rep z with ⟨v, rfl⟩
      rcases hev _ hzW v rfl with ⟨hq, hval⟩
      rw [hfz, div_eq_zero_iff] at hval
      exact (projVanishes_mkProj_iff hP v.2).mpr (hval.resolve_right hq)
  choose W hWopen hxW hWsub using hloc
  have heq : {z ∈ U | f z ≠ 0} = ⋃ x : {z ∈ U | f z ≠ 0}, W x :=
    Subset.antisymm (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hxW ⟨z, hz⟩⟩)
      (iUnion_subset hWsub)
  rw [heq]; exact isRelOpen_iUnion hWopen

lemma isRegularOn_inv {n : ℕ} {X U : Set (ProjSpace k n)} {f : ProjSpace k n → k}
    (hf : IsRegularOn X U f) (hne : ∀ z ∈ U, f z ≠ 0) :
    IsRegularOn X U (fun z => (f z)⁻¹) := fun x hx => by
  rcases hf x hx with ⟨W, e, P, Q, hW, hxW, hsub, hP, hQ, hev⟩
  refine ⟨W, e, Q, P, hW, hxW, hsub, hQ, hP, fun z hz v hv => ?_⟩
  rcases hev z hz v hv with ⟨hq, hval⟩
  have hp : eval v.1 P ≠ 0 := fun h0 => hne z (hsub hz) (by rw [← hval, h0, zero_div])
  exact ⟨hp, by dsimp only; rw [← hval, inv_div]⟩

lemma isRegularOn_div {n : ℕ} {X U : Set (ProjSpace k n)} {f g : ProjSpace k n → k}
    (hf : IsRegularOn X U f) (hg : IsRegularOn X U g) (hne : ∀ z ∈ U, g z ≠ 0) :
    IsRegularOn X U (fun z => f z / g z) := by
  simpa only [div_eq_mul_inv] using isRegularOn_mul hf (isRegularOn_inv hg hne)

/-- Identity principle for regular functions on an irreducible subset `X`. -/
lemma eq_zero_of_mul_eq_zero {n : ℕ} {X U : Set (ProjSpace k n)} {t f : ProjSpace k n → k}
    (hX : IsProjIrreducible X) (ht : IsRegularOn X U t) (hf : IsRegularOn X U f)
    (ht_ne : ∃ z ∈ U, t z ≠ 0) (hmul : ∀ z ∈ U, t z * f z = 0) :
    ∀ z ∈ U, f z = 0 := by
  intro z hz; by_contra hfz
  rcases relOpen_inter_nonempty hX (isRelOpen_regular_ne_zero ht)
    (isRelOpen_regular_ne_zero hf) ht_ne ⟨z, hz, hfz⟩ with ⟨w, ⟨hwU, htw⟩, _, hfw⟩
  exact mul_ne_zero htw hfw (hmul w hwU)

lemma eq_on_of_mul_eq {n : ℕ} {X U : Set (ProjSpace k n)} {t f g : ProjSpace k n → k}
    (hX : IsProjIrreducible X) (ht : IsRegularOn X U t)
    (hf : IsRegularOn X U f) (hg : IsRegularOn X U g)
    (ht_ne : ∃ z ∈ U, t z ≠ 0) (hmul : ∀ z ∈ U, t z * f z = t z * g z) :
    ∀ z ∈ U, f z = g z := fun z hz =>
  sub_eq_zero.mp <| eq_zero_of_mul_eq_zero hX ht (isRegularOn_sub hf hg) ht_ne
    (fun w hw => by rw [mul_sub, hmul w hw, sub_self]) z hz

lemma eq_on_of_relOpen {n : ℕ} {X U W : Set (ProjSpace k n)} {f g : ProjSpace k n → k}
    (hX : IsProjIrreducible X) (hf : IsRegularOn X U f) (hg : IsRegularOn X U g)
    (hW : IsRelOpen X W) (_hWU : W ⊆ U) (hne : W.Nonempty) (heq : ∀ z ∈ W, f z = g z) :
    ∀ z ∈ U, f z = g z := by
  intro z hz; by_contra hne_z
  rcases relOpen_inter_nonempty hX hW (isRelOpen_regular_ne_zero (isRegularOn_sub hf hg))
    hne ⟨z, hz, sub_ne_zero.mpr hne_z⟩ with ⟨w, hwW, _, hdiff⟩
  exact hdiff (sub_eq_zero.mpr (heq w hwW))

/-- Local homogeneous-polynomial criterion for `IsRegularMap`. -/
lemma isRegularMap_of_local_homog {m n : ℕ}
    {X : Set (ProjSpace k m)} {Y : Set (ProjSpace k n)}
    {φ : ProjSpace k m → ProjSpace k n}
    (hmap : MapsTo φ X Y)
    (hloc : ∀ x ∈ X, ∃ (W : Set (ProjSpace k m)) (e : ℕ)
        (Φ : Fin n → MvPolynomial (Fin m) k),
      IsRelOpen X W ∧ x ∈ W ∧ (∀ j, (Φ j).IsHomogeneous e) ∧
      ∀ (v : NonzeroVec k m), mkProj v.1 v.2 ∈ W →
        ∃ hne : (fun j => eval v.1 (Φ j)) ≠ 0,
          φ (mkProj v.1 v.2) = mkProj (fun j => eval v.1 (Φ j)) hne) :
    IsRegularMap X Y φ := by
  have hcomp_hom : ∀ {d e : ℕ} {R : MvPolynomial (Fin n) k}
      {Φ : Fin n → MvPolynomial (Fin m) k},
      R.IsHomogeneous d → (∀ j, (Φ j).IsHomogeneous e) →
      (aeval Φ R).IsHomogeneous (e * d) := by
    intro d e R Φ hR hΦ
    classical
    conv => arg 1; arg 2; rw [R.as_sum]
    rw [map_sum]
    refine IsHomogeneous.sum _ _ _ fun s hs => ?_
    rw [aeval_monomial, algebraMap_eq]
    have hdeg : s.sum (fun _ a => a) = d :=
      by simpa [Finsupp.weight_apply, Finsupp.sum] using hR (mem_support_iff.mp hs)
    have hprod : (s.prod fun j a => Φ j ^ a).IsHomogeneous (s.sum fun _ a => e * a) := by
      have : ∀ (t : Finset (Fin n)),
          (∏ j ∈ t, Φ j ^ s j).IsHomogeneous (∑ j ∈ t, e * s j) := fun t => by
        induction t using Finset.induction_on with
        | empty => simpa using isHomogeneous_one (Fin m) k
        | @insert j t hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj]
          exact ((hΦ j).pow (s j)).mul ih
      simpa [Finsupp.prod, Finsupp.sum] using this s.support
    have hsum_eq : (s.sum fun _ a => e * a) = e * d := by
      rw [← hdeg, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    rw [hsum_eq] at hprod
    simpa using (isHomogeneous_C (Fin m) (coeff s R)).mul hprod
  refine ⟨hmap, ?_, ?_⟩
  · rintro _ ⟨_, _, ⟨S, hS, rfl⟩, rfl⟩
    have hpt : ∀ x : ↥(X ∩ φ ⁻¹' (Y \ projZeroLocus S)),
        ∃ U, IsRelOpen X U ∧ x.1 ∈ U ∧ U ⊆ X ∩ φ ⁻¹' (Y \ projZeroLocus S) := by
      rintro ⟨x, hxX, _, hnf⟩
      rcases hloc x hxX with ⟨W, e, Φ, hW, hxW, hΦ, hφW⟩
      simp only [projZeroLocus, mem_ofPred_eq, not_forall] at hnf
      rcases hnf with ⟨P, hPS, hnp⟩
      rcases hS P hPS with ⟨d, hd⟩
      have hcomp : (aeval Φ P).IsHomogeneous (e * d) := hcomp_hom hd hΦ
      refine ⟨W ∩ {z ∈ X | ¬ ProjVanishes (aeval Φ P) z},
        isRelOpen_inter hW (isRelOpen_nonvanish X hcomp), ⟨hxW, hxX, ?_⟩, ?_⟩
      · intro hvan; apply hnp
        rcases exists_rep x with ⟨v, rfl⟩
        rcases hφW v hxW with ⟨hne, hφv⟩
        rw [hφv, projVanishes_mkProj_iff hd hne]
        rw [← eval_aeval_eq]; exact hvan v rfl
      · rintro z ⟨hzW, hzX, hnz⟩
        refine ⟨hzX, hmap hzX, fun hzS => hnz ?_⟩
        rcases exists_rep z with ⟨v, rfl⟩
        rcases hφW v hzW with ⟨hne, hφv⟩
        have h0 := hzS P hPS ⟨_, hne⟩ hφv.symm
        rw [projVanishes_mkProj_iff hcomp v.2]
        rw [eval_aeval_eq]; exact h0
    choose U hUo hxU hUsub using hpt
    have heq : X ∩ φ ⁻¹' (Y \ projZeroLocus S) = ⋃ x, U x :=
      Subset.antisymm (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hxU ⟨z, hz⟩⟩)
        (iUnion_subset hUsub)
    rw [heq]; exact isRelOpen_iUnion hUo
  · intro V g hV hg x ⟨hxX, hxV⟩
    rcases hloc x hxX with ⟨W, e, Φ, hW, hxW, hΦ, hφW⟩
    rcases hg (φ x) hxV with ⟨V', d, P, Q, hV', hφxV', hV'V, hP, hQ, hev⟩
    have hpre : IsRelOpen X (W ∩ (X ∩ φ ⁻¹' V')) := by
      rcases hV' with ⟨_, _, ⟨S, hS, rfl⟩, rfl⟩
      exact isRelOpen_inter hW (by
        have hpt : ∀ y : ↥(X ∩ φ ⁻¹' (Y \ projZeroLocus S)),
            ∃ U, IsRelOpen X U ∧ y.1 ∈ U ∧ U ⊆ X ∩ φ ⁻¹' (Y \ projZeroLocus S) := by
          rintro ⟨y, hyX, _, hnf⟩
          rcases hloc y hyX with ⟨Wy, ey, Φy, hWy, hyWy, hΦy, hφWy⟩
          simp only [projZeroLocus, mem_ofPred_eq, not_forall] at hnf
          rcases hnf with ⟨R, hRS, hnr⟩
          rcases hS R hRS with ⟨dr, hdr⟩
          have hcR := hcomp_hom hdr hΦy
          refine ⟨Wy ∩ {z ∈ X | ¬ ProjVanishes (aeval Φy R) z},
            isRelOpen_inter hWy (isRelOpen_nonvanish X hcR), ⟨hyWy, hyX, fun hv => hnr ?_⟩,
            fun z ⟨hzW, hzX, hnz⟩ => ⟨hzX, hmap hzX, fun hzS => hnz ?_⟩⟩
          · rcases exists_rep y with ⟨v, rfl⟩
            rcases hφWy v hyWy with ⟨hne, hφv⟩
            rw [hφv, projVanishes_mkProj_iff hdr hne, ← eval_aeval_eq]; exact hv v rfl
          · rcases exists_rep z with ⟨v, rfl⟩
            rcases hφWy v hzW with ⟨hne, hφv⟩
            rw [projVanishes_mkProj_iff hcR v.2]
            rw [eval_aeval_eq]; exact hzS R hRS ⟨_, hne⟩ hφv.symm
        choose U hUo hyU hUsub using hpt
        have heq : X ∩ φ ⁻¹' (Y \ projZeroLocus S) = ⋃ y, U y :=
          Subset.antisymm (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hyU ⟨z, hz⟩⟩)
            (iUnion_subset hUsub)
        rw [heq]; exact isRelOpen_iUnion hUo)
    refine ⟨W ∩ (X ∩ φ ⁻¹' V'), e * d, aeval Φ P, aeval Φ Q, hpre,
      ⟨hxW, hxX, hφxV'⟩, fun z hz => ⟨hz.2.1, hV'V hz.2.2⟩,
      hcomp_hom hP hΦ, hcomp_hom hQ hΦ, fun z hz v hv => ?_⟩
    subst hv
    rcases hφW v hz.1 with ⟨hne, hφv⟩
    rcases hev _ hz.2.2 ⟨_, hne⟩ hφv.symm with ⟨hq, hval⟩
    have heval_comp : ∀ R : MvPolynomial (Fin n) k,
        eval v.1 (aeval Φ R) = eval (fun j => eval v.1 (Φ j)) R := fun R => by
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add R₁ R₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X R₁ j h₁ => simp [map_mul, h₁]
    rw [heval_comp P, heval_comp Q]
    exact ⟨hq, hval⟩

lemma isRegularMap_of_local {m n : ℕ}
    {X : Set (ProjSpace k m)} {Y : Set (ProjSpace k n)}
    {φ : ProjSpace k m → ProjSpace k n}
    (hloc : ∀ x ∈ X, ∃ W, IsRelOpen X W ∧ x ∈ W ∧ IsRegularMap W Y φ) :
    IsRegularMap X Y φ := by
  have hmap : MapsTo φ X Y := fun x hx => by
    rcases hloc x hx with ⟨W, _, hxW, hφW⟩; exact hφW.1 hxW
  refine ⟨hmap, fun V hV => ?_, fun V g hV hg => ?_⟩
  · choose W hWo hxW hφW using fun x : X => hloc x.1 x.2
    have heq : X ∩ φ ⁻¹' V = ⋃ x : X, (W x ∩ φ ⁻¹' V) := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_iUnion]
      exact ⟨fun ⟨hzX, hzV⟩ => ⟨⟨z, hzX⟩, hxW ⟨z, hzX⟩, hzV⟩,
        fun ⟨x, hzW, hzV⟩ => ⟨(hWo x).1 hzW, hzV⟩⟩
    rw [heq]
    exact isRelOpen_iUnion fun x => isRelOpen_trans (hWo x) ((hφW x).2.1 V hV)
  · refine isRegularOn_of_local fun x ⟨hxX, hxV⟩ => ?_
    rcases hloc x hxX with ⟨W, hWo, hxW, hφW⟩
    refine ⟨W ∩ φ ⁻¹' V, isRelOpen_trans hWo (hφW.2.1 V hV), ⟨hxW, hxV⟩,
      fun z hz => ⟨hWo.1 hz.1, hz.2⟩, ?_⟩
    intro z hz
    rcases hφW.2.2 V g hV hg z hz with ⟨U, e, P, Q, hU, hzU, hUsub, hP, hQ, hev⟩
    exact ⟨U, e, P, Q, isRelOpen_trans hWo hU, hzU, hUsub, hP, hQ, hev⟩

lemma isRegularMap_mono {m n : ℕ}
    {X X' : Set (ProjSpace k m)} {Y Y' : Set (ProjSpace k n)}
    {φ : ProjSpace k m → ProjSpace k n}
    (hφ : IsRegularMap X Y φ) (hX' : X' ⊆ X)
    (hmap : MapsTo φ X' Y') (hYY' : Y' ⊆ Y) : IsRegularMap X' Y' φ := by
  refine ⟨hmap, fun V hV => ?_, fun V g hV hg x ⟨hxX', hxV⟩ => ?_⟩
  · rcases hV with ⟨_, F, hF, rfl⟩
    rcases hφ.2.1 (Y \ F) (isRelOpen_diff Y hF) with ⟨_, G, hG, hGeq⟩
    refine ⟨inter_subset_left, G, hG, ?_⟩
    ext z; simp only [mem_inter_iff, mem_preimage, mem_sdiff]
    constructor
    · rintro ⟨hzX', _, hnf⟩
      have : z ∈ X ∩ φ ⁻¹' (Y \ F) := ⟨hX' hzX', hYY' (hmap hzX'), hnf⟩
      rw [hGeq] at this; exact ⟨hzX', this.2⟩
    · rintro ⟨hzX', hng⟩
      have : z ∈ X ∩ φ ⁻¹' (Y \ F) := by rw [hGeq]; exact ⟨hX' hzX', hng⟩
      exact ⟨hzX', hmap hzX', this.2.2⟩
  · rcases hg (φ x) hxV with ⟨W, e, P, Q, ⟨_, F, hF, rfl⟩, hφW, hWV, hP, hQ, hev⟩
    have hopen : IsRelOpen X (X ∩ φ ⁻¹' (Y \ F)) := hφ.2.1 (Y \ F) (isRelOpen_diff Y hF)
    have hq_open : IsRelOpen X (X ∩ φ ⁻¹' ((Y \ F) ∩ {y ∈ Y | ¬ ProjVanishes Q y})) :=
      hφ.2.1 _ (isRelOpen_inter (isRelOpen_diff Y hF) (isRelOpen_nonvanish Y hQ))
    have hreg_rat : IsRegularOn Y ((Y \ F) ∩ {y ∈ Y | ¬ ProjVanishes Q y})
        (fun y => Classical.choose (exists_rep y) |> fun v => eval v.1 P / eval v.1 Q) :=
      isRegularOn_ratio (isRelOpen_inter (isRelOpen_diff Y hF) (isRelOpen_nonvanish Y hQ))
        hP hQ fun y hy => by
          have hv : mkProj (Classical.choose (exists_rep y)).1
              (Classical.choose (exists_rep y)).2 = y := Classical.choose_spec (exists_rep y)
          intro w hw
          rcases ((evalHomogRatio_mkProj_iff hP hQ (Classical.choose (exists_rep y)).2).mpr
            ⟨fun h0 => hy.2.2 (hv ▸ (projVanishes_mkProj_iff hQ _).mpr h0), rfl⟩) w (hw.trans hv.symm)
            with ⟨h1, h2⟩
          exact ⟨h1, h2⟩
    have hφx_in : φ x ∈ (Y \ F) ∩ {y ∈ Y | ¬ ProjVanishes Q y} := by
      refine ⟨⟨hYY' hφW.1, hφW.2⟩, hYY' hφW.1, fun hvan => ?_⟩
      rcases exists_rep (φ x) with ⟨v, hv⟩
      exact (hev (φ x) hφW v hv).1 (hvan v hv)
    rcases hφ.2.2 _ _ (isRelOpen_inter (isRelOpen_diff Y hF) (isRelOpen_nonvanish Y hQ))
      hreg_rat x ⟨hX' hxX', hφx_in⟩ with ⟨U, e', P', Q', hU, hxU, hUsub, hP', hQ', hev'⟩
    let _ := hopen; let _ := hq_open
    refine ⟨X' ∩ U, e', P', Q', isRelOpen_restrict hX' hU, ⟨hxX', hxU⟩,
      fun z ⟨hzX', hzU⟩ => ⟨hzX', hWV ⟨hmap hzX', (hUsub hzU).2.1.2⟩⟩,
      hP', hQ', fun z ⟨hzX', hzU⟩ => ?_⟩
    have hgz : (Classical.choose (exists_rep (φ z)) |> fun v =>
        eval v.1 P / eval v.1 Q) = g (φ z) :=
      (hev (φ z) ⟨hmap hzX', (hUsub hzU).2.1.2⟩ _ (Classical.choose_spec (exists_rep (φ z)))).2
    simpa [Function.comp_apply, hgz] using hev' z hzU

lemma isProjIrreducible_image {m n : ℕ}
    {X : Set (ProjSpace k m)} {Y : Set (ProjSpace k n)}
    {φ : ProjSpace k m → ProjSpace k n}
    (hX : IsProjIrreducible X) (hφ : IsRegularMap X Y φ) :
    IsProjIrreducible (φ '' X) := by
  refine ⟨hX.1.image φ, fun F₁ F₂ h₁ h₂ hsub => ?_⟩
  rcases hφ.2.1 (Y \ F₁) (isRelOpen_diff Y h₁) with ⟨_, G₁, hG₁, hG₁eq⟩
  rcases hφ.2.1 (Y \ F₂) (isRelOpen_diff Y h₂) with ⟨_, G₂, hG₂, hG₂eq⟩
  have hXsub : X ⊆ G₁ ∪ G₂ := fun x hx => by
    rcases hsub ⟨x, hx, rfl⟩ with h | h
    · refine Or.inl (by
        by_contra hng
        have : x ∈ X ∩ φ ⁻¹' (Y \ F₁) := by rw [hG₁eq]; exact ⟨hx, hng⟩
        exact this.2.2 h)
    · refine Or.inr (by
        by_contra hng
        have : x ∈ X ∩ φ ⁻¹' (Y \ F₂) := by rw [hG₂eq]; exact ⟨hx, hng⟩
        exact this.2.2 h)
  rcases hX.2 G₁ G₂ hG₁ hG₂ hXsub with h | h
  · refine Or.inl ?_; rintro _ ⟨x, hx, rfl⟩
    by_contra hnf
    have : x ∈ X ∩ φ ⁻¹' (Y \ F₁) := ⟨hx, hφ.1 hx, hnf⟩
    rw [hG₁eq] at this; exact this.2 (h hx)
  · refine Or.inr ?_; rintro _ ⟨x, hx, rfl⟩
    by_contra hnf
    have : x ∈ X ∩ φ ⁻¹' (Y \ F₂) := ⟨hx, hφ.1 hx, hnf⟩
    rw [hG₂eq] at this; exact this.2 (h hx)

/-- Separatedness of projective space: two regular maps on an irreducible `T` agreeing on a
nonempty relatively open `W ⊆ T` agree on all of `T`. -/
lemma regularMap_eq_of_relOpen {m n : ℕ}
    {T W : Set (ProjSpace k m)} {Y : Set (ProjSpace k n)}
    {g₁ g₂ : ProjSpace k m → ProjSpace k n}
    (hT : IsProjIrreducible T) (hg₁ : IsRegularMap T Y g₁) (hg₂ : IsRegularMap T Y g₂)
    (hW : IsRelOpen T W) (hne : W.Nonempty) (heq : ∀ z ∈ W, g₁ z = g₂ z) :
    ∀ z ∈ T, g₁ z = g₂ z := by
  intro z hz
  by_contra hdiff
  rcases exists_rep (g₁ z) with ⟨v₁, hv₁⟩
  rcases exists_rep (g₂ z) with ⟨v₂, hv₂⟩
  rcases Function.ne_iff.mp v₁.2 with ⟨i₀, hi₀⟩
  have hnot_eq : ∃ j : Fin n, v₁.1 j / v₁.1 i₀ ≠ v₂.1 j / v₂.1 i₀ := by
    by_cases h20 : v₂.1 i₀ = 0
    · exact ⟨i₀, by rw [h20, div_zero, div_self hi₀]; exact one_ne_zero⟩
    · by_contra hall; push Not at hall
      apply hdiff; rw [← hv₁, ← hv₂, mkProj_eq_iff v₁.2 v₂.2]
      refine ⟨v₂.1 i₀ / v₁.1 i₀, div_ne_zero h20 hi₀, ?_⟩
      ext j; simp only [Pi.smul_apply, smul_eq_mul]
      have hj := (div_eq_div_iff hi₀ h20).mp (hall j)
      calc v₂.1 j = v₂.1 j * v₁.1 i₀ / v₁.1 i₀ := by rw [mul_div_cancel_right₀ _ hi₀]
        _ = v₁.1 j * v₂.1 i₀ / v₁.1 i₀ := by rw [← hj]
        _ = v₂.1 i₀ / v₁.1 i₀ * v₁.1 j := by ring
  by_cases h20 : v₂.1 i₀ = 0
  · have hU₁ : IsRelOpen T (T ∩ g₁ ⁻¹' {y ∈ Y | ¬ ProjVanishes (MvPolynomial.X i₀) y}) :=
      hg₁.2.1 _ (isRelOpen_nonvanish Y (MvPolynomial.isHomogeneous_X k i₀))
    have hz₁ : z ∈ T ∩ g₁ ⁻¹' {y ∈ Y | ¬ ProjVanishes (MvPolynomial.X i₀) y} :=
      ⟨hz, hg₁.1 hz, fun h => hi₀ (by simpa [← hv₁] using h v₁ hv₁)⟩
    rcases relOpen_inter_nonempty hT hW hU₁ hne ⟨z, hz₁⟩ with ⟨w, hwW, hw₁⟩
    have hU₂ : IsRelOpen T (T ∩ g₂ ⁻¹' {y ∈ Y | ¬ ProjVanishes (MvPolynomial.X i₀) y}) :=
      hg₂.2.1 _ (isRelOpen_nonvanish Y (MvPolynomial.isHomogeneous_X k i₀))
    -- z ∉ U₂ while w ∈ U₂; pick j with v₂ j ≠ 0 and use ratio X i₀ / X j on U₂'
    rcases Function.ne_iff.mp v₂.2 with ⟨j, hj⟩
    let Vj : Set (ProjSpace k n) := {y ∈ Y | ¬ ProjVanishes (MvPolynomial.X j) y}
    have hVj : IsRelOpen Y Vj := isRelOpen_nonvanish Y (MvPolynomial.isHomogeneous_X k j)
    let rfn : ProjSpace k n → k := fun y =>
      let v := Classical.choose (exists_rep y); v.1 i₀ / v.1 j
    have hrfn : IsRegularOn Y Vj rfn :=
      isRegularOn_ratio hVj (MvPolynomial.isHomogeneous_X k i₀) (MvPolynomial.isHomogeneous_X k j) fun y hy w hw => by
        have hv : mkProj (Classical.choose (exists_rep y)).1
            (Classical.choose (exists_rep y)).2 = y := Classical.choose_spec (exists_rep y)
        have h0ne : (Classical.choose (exists_rep y)).1 j ≠ 0 := fun h0 =>
          hy.2 (by rw [← hv]; exact (projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k j) _).mpr (by simpa using h0))
        rcases (mkProj_eq_iff (Classical.choose (exists_rep y)).2 w.2).mp (hv.trans hw.symm) with
          ⟨c, hc, hcw⟩
        exact ⟨by simpa [hcw] using mul_ne_zero hc h0ne,
          by simp [rfn, hcw, mul_div_mul_left _ _ hc]⟩
    have hrfn_val : ∀ (u : NonzeroVec k n), mkProj u.1 u.2 ∈ Vj →
        rfn (mkProj u.1 u.2) = u.1 i₀ / u.1 j := fun u _ => by
      set v := Classical.choose (exists_rep (mkProj u.1 u.2))
      have hv : mkProj v.1 v.2 = mkProj u.1 u.2 := Classical.choose_spec (exists_rep _)
      rcases (mkProj_eq_iff u.2 v.2).mp hv.symm with ⟨c, hc, hvu⟩
      show v.1 i₀ / v.1 j = u.1 i₀ / u.1 j
      rw [hvu]; simp [mul_div_mul_left _ _ hc]
    let _ := hU₂
    let U₂j := T ∩ g₂ ⁻¹' Vj
    have hU₂j : IsRelOpen T U₂j := hg₂.2.1 Vj hVj
    have hz₂j : z ∈ U₂j := ⟨hz, hg₂.1 hz, fun h => hj (by simpa using h v₂ hv₂)⟩
    have hreg2 : IsRegularOn T (U₂j ∩ (T ∩ g₁ ⁻¹' {y ∈ Y | ¬ ProjVanishes (MvPolynomial.X i₀) y}))
        (rfn ∘ g₂) :=
      isRegularOn_mono (hg₂.2.2 Vj rfn hVj hrfn) (isRelOpen_inter hU₂j hU₁) inter_subset_left
    -- On W ∩ U₂j ∩ U₁, g₁ = g₂ so rfn (g₂ q) ≠ 0, while at z, rfn (g₂ z) = 0.
    -- Even simpler: compare X j / X i₀ on g₁ and rfn on g₂: (X j / X i₀)(g₁ q) * rfn(g₂ q) = 1.
    let Vi : Set (ProjSpace k n) := {y ∈ Y | ¬ ProjVanishes (MvPolynomial.X i₀) y}
    have hVi : IsRelOpen Y Vi := isRelOpen_nonvanish Y (MvPolynomial.isHomogeneous_X k i₀)
    let sfn : ProjSpace k n → k := fun y =>
      let v := Classical.choose (exists_rep y); v.1 j / v.1 i₀
    have hsfn : IsRegularOn Y Vi sfn :=
      isRegularOn_ratio hVi (MvPolynomial.isHomogeneous_X k j) (MvPolynomial.isHomogeneous_X k i₀) fun y hy w hw => by
        have hv : mkProj (Classical.choose (exists_rep y)).1
            (Classical.choose (exists_rep y)).2 = y := Classical.choose_spec (exists_rep y)
        have h0ne : (Classical.choose (exists_rep y)).1 i₀ ≠ 0 := fun h0 =>
          hy.2 (by rw [← hv]; exact (projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k i₀) _).mpr (by simpa using h0))
        exact ((evalHomogRatio_mkProj_iff (MvPolynomial.isHomogeneous_X k j)
          (MvPolynomial.isHomogeneous_X k i₀) _).mpr ⟨by rw [eval_X]; exact h0ne, by rw [eval_X, eval_X]⟩) w (show mkProj w.1 w.2 = _ from hw.trans hv.symm)
    have hreg1 : IsRegularOn T (U₂j ∩ (T ∩ g₁ ⁻¹' Vi)) (sfn ∘ g₁) :=
      isRegularOn_mono (hg₁.2.2 Vi sfn hVi hsfn) (isRelOpen_inter hU₂j hU₁) inter_subset_right
    have hprod := isRegularOn_mul hreg1 hreg2
    have hne_inter := relOpen_inter_nonempty hT hW (isRelOpen_inter hU₂j hU₁)
      hne ⟨z, hz₂j, hz₁⟩
    have hone : ∀ q ∈ U₂j ∩ (T ∩ g₁ ⁻¹' Vi), sfn (g₁ q) * rfn (g₂ q) = 1 :=
      eq_on_of_relOpen hT hprod (isRegularOn_const T _ (isRelOpen_inter hU₂j hU₁) 1)
        (isRelOpen_inter hW (isRelOpen_inter hU₂j hU₁)) inter_subset_right hne_inter
        (fun q ⟨hqW, hq₂, hq₁⟩ => by
          have hq₁' : g₂ q ∈ Vi := heq q hqW ▸ hq₁.2
          rw [heq q hqW]
          set v := Classical.choose (exists_rep (g₂ q))
          have hv : mkProj v.1 v.2 = g₂ q := Classical.choose_spec (exists_rep _)
          have hvi : v.1 i₀ ≠ 0 := fun h0 =>
            hq₁'.2 (hv ▸ (projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k i₀) v.2).mpr (by simpa using h0))
          have hvj : v.1 j ≠ 0 := fun h0 =>
            hq₂.2.2 (hv ▸ (projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k j) v.2).mpr (by simpa using h0))
          show (v.1 j / v.1 i₀) * (v.1 i₀ / v.1 j) = 1
          field_simp)
    have hzz := hone z ⟨hz₂j, hz₁⟩
    have hrz : rfn (g₂ z) = 0 := by
      rw [← hv₂, hrfn_val v₂ (hv₂.symm ▸ hz₂j.2), h20, zero_div]
    rw [hrz, mul_zero] at hzz; exact zero_ne_one hzz
  · rcases hnot_eq with ⟨j, hj⟩
    let Vi : Set (ProjSpace k n) := {y ∈ Y | ¬ ProjVanishes (MvPolynomial.X i₀) y}
    have hVi : IsRelOpen Y Vi := isRelOpen_nonvanish Y (MvPolynomial.isHomogeneous_X k i₀)
    let sfn : ProjSpace k n → k := fun y =>
      let v := Classical.choose (exists_rep y); v.1 j / v.1 i₀
    have hsfn : IsRegularOn Y Vi sfn :=
      isRegularOn_ratio hVi (MvPolynomial.isHomogeneous_X k j) (MvPolynomial.isHomogeneous_X k i₀) fun y hy w hw => by
        have hv : mkProj (Classical.choose (exists_rep y)).1
            (Classical.choose (exists_rep y)).2 = y := Classical.choose_spec (exists_rep y)
        have h0ne : (Classical.choose (exists_rep y)).1 i₀ ≠ 0 := fun h0 =>
          hy.2 (by rw [← hv]; exact (projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k i₀) _).mpr (by simpa using h0))
        exact ((evalHomogRatio_mkProj_iff (MvPolynomial.isHomogeneous_X k j)
          (MvPolynomial.isHomogeneous_X k i₀) _).mpr ⟨by rw [eval_X]; exact h0ne, by rw [eval_X, eval_X]⟩) w (show mkProj w.1 w.2 = _ from hw.trans hv.symm)
    have hsfn_val : ∀ (u : NonzeroVec k n), mkProj u.1 u.2 ∈ Vi →
        sfn (mkProj u.1 u.2) = u.1 j / u.1 i₀ := fun u _ => by
      set v := Classical.choose (exists_rep (mkProj u.1 u.2))
      have hv : mkProj v.1 v.2 = mkProj u.1 u.2 := Classical.choose_spec (exists_rep _)
      rcases (mkProj_eq_iff u.2 v.2).mp hv.symm with ⟨c, hc, hvu⟩
      show v.1 j / v.1 i₀ = u.1 j / u.1 i₀
      rw [hvu]; simp [mul_div_mul_left _ _ hc]
    let U := (T ∩ g₁ ⁻¹' Vi) ∩ (T ∩ g₂ ⁻¹' Vi)
    have hU : IsRelOpen T U := isRelOpen_inter (hg₁.2.1 Vi hVi) (hg₂.2.1 Vi hVi)
    have hzU : z ∈ U :=
      ⟨⟨hz, hg₁.1 hz, fun h => hi₀ (by simpa using h v₁ hv₁)⟩,
       ⟨hz, hg₂.1 hz, fun h => h20 (by simpa using h v₂ hv₂)⟩⟩
    have heqU := eq_on_of_relOpen hT
      (isRegularOn_mono (hg₁.2.2 Vi sfn hVi hsfn) hU inter_subset_left)
      (isRegularOn_mono (hg₂.2.2 Vi sfn hVi hsfn) hU inter_subset_right)
      (isRelOpen_inter hW hU) inter_subset_right
      (relOpen_inter_nonempty hT hW hU hne ⟨z, hzU⟩)
      (fun q ⟨hqW, _⟩ => by simp [Function.comp_apply, heq q hqW]) z hzU
    simp only [Function.comp_apply, ← hv₁, ← hv₂,
      hsfn_val v₁ (hv₁.symm ▸ hzU.1.2), hsfn_val v₂ (hv₂.symm ▸ hzU.2.2)] at heqU
    exact hj heqU

/-! ### Segre embedding `ℙ^{a-1} × ℙ^{b-1} ↪ ℙ^{a*b - 1}` -/

def segreVec {a b : ℕ} (v : Fin a → k) (w : Fin b → k) : Fin (a * b) → k :=
  fun idx => v (finProdFinEquiv.symm idx).1 * w (finProdFinEquiv.symm idx).2

@[local simp] lemma segreVec_apply {a b : ℕ} (v : Fin a → k) (w : Fin b → k)
    (i : Fin a) (j : Fin b) :
    segreVec v w (finProdFinEquiv (i, j)) = v i * w j := by
  simp [segreVec]

lemma segreVec_ne_zero {a b : ℕ} {v : Fin a → k} {w : Fin b → k} (hv : v ≠ 0) (hw : w ≠ 0) :
    segreVec v w ≠ 0 := by
  rcases Function.ne_iff.mp hv with ⟨i, hi⟩
  rcases Function.ne_iff.mp hw with ⟨j, hj⟩
  intro h
  exact mul_ne_zero hi hj (by simpa using congrFun h (finProdFinEquiv (i, j)))

def segre {a b : ℕ} (x : ProjSpace k a) (y : ProjSpace k b) : ProjSpace k (a * b) :=
  Quotient.liftOn₂ x y (fun v w => mkProj (segreVec v.1 w.1) (segreVec_ne_zero v.2 w.2))
    fun v₁ w₁ v₂ w₂ ⟨c₁, hc₁, hv⟩ ⟨c₂, hc₂, hw⟩ => by
      refine (mkProj_eq_iff _ _).mpr ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
      ext idx; simp [segreVec, hv, hw]; ring

lemma segre_injective {a b : ℕ} {x₁ x₂ : ProjSpace k a} {y₁ y₂ : ProjSpace k b}
    (h : segre x₁ y₁ = segre x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  rcases exists_rep x₁ with ⟨v₁, rfl⟩
  rcases exists_rep x₂ with ⟨v₂, rfl⟩
  rcases exists_rep y₁ with ⟨w₁, rfl⟩
  rcases exists_rep y₂ with ⟨w₂, rfl⟩
  rcases (mkProj_eq_iff _ _).mp h with ⟨c, hc, hvec⟩
  rcases Function.ne_iff.mp w₁.2 with ⟨j₀, hj₀⟩
  rcases Function.ne_iff.mp v₁.2 with ⟨i₀, hi₀⟩
  have hrel : ∀ i j, v₂.1 i * w₂.1 j = c * (v₁.1 i * w₁.1 j) := fun i j => by
    simpa using congrFun hvec (finProdFinEquiv (i, j))
  have hw20 : w₂.1 j₀ ≠ 0 := fun h0 =>
    mul_ne_zero hc (mul_ne_zero hi₀ hj₀) (by rw [← hrel i₀ j₀, h0, mul_zero])
  have hv20 : v₂.1 i₀ ≠ 0 := fun h0 =>
    mul_ne_zero hc (mul_ne_zero hi₀ hj₀) (by rw [← hrel i₀ j₀, h0, zero_mul])
  refine ⟨(mkProj_eq_iff v₁.2 v₂.2).mpr ⟨c * w₁.1 j₀ / w₂.1 j₀,
      div_ne_zero (mul_ne_zero hc hj₀) hw20, ?_⟩,
    (mkProj_eq_iff w₁.2 w₂.2).mpr ⟨c * v₁.1 i₀ / v₂.1 i₀,
      div_ne_zero (mul_ne_zero hc hi₀) hv20, ?_⟩⟩
  · ext i; simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hw20, hrel i j₀]; ring
  · ext j; simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hv20]
    linear_combination hrel i₀ j

noncomputable def segreFst {a b : ℕ} [NeZero a] (z : ProjSpace k (a * b)) : ProjSpace k a :=
  let u := Classical.choose (exists_rep z)
  @dite _ (∃ j : Fin b, (fun i : Fin a => u.1 (finProdFinEquiv (i, j))) ≠ 0)
    (Classical.propDecidable _)
    (fun h => mkProj (fun i => u.1 (finProdFinEquiv (i, Classical.choose h)))
      (Classical.choose_spec h))
    (fun _ => mkProj (fun i : Fin a => if i = 0 then (1 : k) else 0)
      (fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 0)))

@[local simp] lemma segreFst_segre {a b : ℕ} [NeZero a] (x : ProjSpace k a) (y : ProjSpace k b) :
    segreFst (segre x y) = x := by
  rcases exists_rep x with ⟨v, rfl⟩
  rcases exists_rep y with ⟨w, rfl⟩
  unfold segreFst
  set u := Classical.choose (exists_rep (segre (mkProj v.1 v.2) (mkProj w.1 w.2)))
  have hu : mkProj u.1 u.2 = mkProj (segreVec v.1 w.1) (segreVec_ne_zero v.2 w.2) :=
    Classical.choose_spec (exists_rep _)
  rcases (mkProj_eq_iff _ u.2).mp hu.symm with ⟨c, hc, hueq⟩
  have hex : ∃ j : Fin b, (fun i : Fin a => u.1 (finProdFinEquiv (i, j))) ≠ 0 := by
    rcases Function.ne_iff.mp w.2 with ⟨j, hj⟩
    rcases Function.ne_iff.mp v.2 with ⟨i, hi⟩
    exact ⟨j, fun h0 => mul_ne_zero hc (mul_ne_zero hi hj)
      (by simpa [hueq] using congrFun h0 i)⟩
  rw [dif_pos hex]
  set j := Classical.choose hex
  have hjne := Classical.choose_spec hex
  have huij : ∀ i, u.1 (finProdFinEquiv (i, j)) = c * (v.1 i * w.1 j) := fun i => by
    simpa using congrFun hueq (finProdFinEquiv (i, j))
  have hwj : w.1 j ≠ 0 := fun h0 => hjne (funext fun i => by rw [huij i, h0, mul_zero, mul_zero]; rfl)
  refine (mkProj_eq_iff hjne v.2).mpr ⟨(c * w.1 j)⁻¹, inv_ne_zero (mul_ne_zero hc hwj), ?_⟩
  ext i; dsimp only [Pi.smul_apply, smul_eq_mul]; rw [huij i]
  have hcw : c * w.1 j ≠ 0 := mul_ne_zero hc hwj
  calc v.1 i = v.1 i * (c * w.1 j) * (c * w.1 j)⁻¹ := by rw [mul_inv_cancel_right₀ hcw]
    _ = (c * w.1 j)⁻¹ * (c * (v.1 i * w.1 j)) := by ring

lemma isProjClosed_segrePreimage {a b : ℕ} {X : Set (ProjSpace k a)}
    (hX : IsProjClosed X) : IsProjClosed {z : ProjSpace k (a * b) | ∃ x ∈ X, ∃ y, z = segre x y} := by
  rcases hX with ⟨S, hS, rfl⟩
  let S_rk : Set (MvPolynomial (Fin (a * b)) k) :=
    {R | ∃ i₁ i₂ : Fin a, ∃ j₁ j₂ : Fin b,
      R = MvPolynomial.X (finProdFinEquiv (i₁, j₁)) * MvPolynomial.X (finProdFinEquiv (i₂, j₂)) -
          MvPolynomial.X (finProdFinEquiv (i₁, j₂)) * MvPolynomial.X (finProdFinEquiv (i₂, j₁))}
  let S_X : Set (MvPolynomial (Fin (a * b)) k) :=
    {R | ∃ P ∈ S, ∃ j : Fin b, R = rename (fun i : Fin a => finProdFinEquiv (i, j)) P}
  refine ⟨S_rk ∪ S_X, ?_, ?_⟩
  · rintro R (⟨i₁, i₂, j₁, j₂, rfl⟩ | ⟨P, hP, j, rfl⟩)
    · exact ⟨1 + 1, ((MvPolynomial.isHomogeneous_X k _).mul (MvPolynomial.isHomogeneous_X k _)).sub
        ((MvPolynomial.isHomogeneous_X k _).mul (MvPolynomial.isHomogeneous_X k _))⟩
    · rcases hS P hP with ⟨e, he⟩
      refine ⟨e, ?_⟩
      classical
      rw [P.as_sum, map_sum]
      refine IsHomogeneous.sum _ _ _ fun s hs => ?_
      rw [rename_monomial]
      refine isHomogeneous_monomial _ ?_
      have hinj : Function.Injective (fun i : Fin a => finProdFinEquiv (i, j)) := fun i₁ i₂ h =>
        congrArg Prod.fst (finProdFinEquiv.injective h)
      have h1 := he (mem_support_iff.mp hs)
      simp only [Finsupp.weight_apply] at h1 ⊢
      change (Finsupp.mapDomain _ s).sum (fun _ e => e) = _
      rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      simpa using h1
  · ext z; rcases exists_rep z with ⟨u, rfl⟩
    simp only [mem_ofPred_eq, projZeroLocus]
    constructor
    · rintro ⟨x, hx, y, heq⟩
      rcases exists_rep x with ⟨v, rfl⟩
      rcases exists_rep y with ⟨w, rfl⟩
      rcases (mkProj_eq_iff _ u.2).mp heq.symm with ⟨c, hc, hueq⟩
      rintro R (⟨i₁, i₂, j₁, j₂, rfl⟩ | ⟨P, hP, j, rfl⟩)
      · refine (projVanishes_mkProj_iff (((MvPolynomial.isHomogeneous_X k _).mul (MvPolynomial.isHomogeneous_X k _)).sub
          ((MvPolynomial.isHomogeneous_X k _).mul (MvPolynomial.isHomogeneous_X k _))) u.2).mpr ?_
        simp [hueq]; ring
      · rcases hS P hP with ⟨e, he⟩
        intro u' hu'
        rcases (mkProj_eq_iff u.2 u'.2).mp hu'.symm with ⟨c', _, hu'eq⟩
        have hcol' : (u'.1 ∘ fun i => finProdFinEquiv (i, j)) = (c' * c * w.1 j) • v.1 := by
          ext i; simp [hu'eq, hueq]; ring
        rw [eval_rename, hcol', eval_smul_of_isHomogeneous he, hx P hP v rfl, mul_zero]
    · intro hz
      rcases Function.ne_iff.mp u.2 with ⟨idx₀, hidx₀⟩
      set i₀ := (finProdFinEquiv.symm idx₀).1
      set j₀ := (finProdFinEquiv.symm idx₀).2
      have hu0 : u.1 (finProdFinEquiv (i₀, j₀)) ≠ 0 := by
        rwa [show finProdFinEquiv (i₀, j₀) = idx₀ from finProdFinEquiv.apply_symm_apply idx₀]
      let v : Fin a → k := fun i => u.1 (finProdFinEquiv (i, j₀))
      let w : Fin b → k := fun j => u.1 (finProdFinEquiv (i₀, j))
      have hv : v ≠ 0 := fun h => hu0 (congrFun h i₀)
      have hw : w ≠ 0 := fun h => hu0 (congrFun h j₀)
      refine ⟨mkProj v hv, ?_, mkProj w hw, ?_⟩
      · intro P hP
        rcases hS P hP with ⟨e, he⟩
        rw [projVanishes_mkProj_iff he hv]
        have := hz _ (Or.inr ⟨P, hP, j₀, rfl⟩) u rfl
        rwa [eval_rename] at this
      · refine ((mkProj_eq_iff _ u.2).mpr ⟨(u.1 (finProdFinEquiv (i₀, j₀)))⁻¹,
          inv_ne_zero hu0, ?_⟩).symm
        ext idx
        set i := (finProdFinEquiv.symm idx).1
        set j := (finProdFinEquiv.symm idx).2
        have hidx : idx = finProdFinEquiv (i, j) := (finProdFinEquiv.apply_symm_apply idx).symm
        rw [hidx]; simp only [Pi.smul_apply, segreVec_apply, smul_eq_mul, v, w]
        have hrk := hz _ (Or.inl ⟨i, i₀, j, j₀, rfl⟩) u rfl
        simp only [map_sub, map_mul, eval_X] at hrk
        have hrk' := sub_eq_zero.mp hrk
        calc u.1 (finProdFinEquiv (i, j))
            = u.1 (finProdFinEquiv (i, j)) * u.1 (finProdFinEquiv (i₀, j₀)) *
                (u.1 (finProdFinEquiv (i₀, j₀)))⁻¹ := by rw [mul_inv_cancel_right₀ hu0]
          _ = (u.1 (finProdFinEquiv (i₀, j₀)))⁻¹ *
                (u.1 (finProdFinEquiv (i, j₀)) * u.1 (finProdFinEquiv (i₀, j))) := by
                rw [hrk']; ring

lemma isRegularMap_segreFst {a b : ℕ} [NeZero a]
    {X : Set (ProjSpace k a)} {X' : Set (ProjSpace k (a * b))}
    (hsub : ∀ z ∈ X', ∃ x ∈ X, ∃ y : ProjSpace k b, z = segre x y) :
    IsRegularMap X' X segreFst := by
  have hmap : MapsTo segreFst X' X := fun z hz => by
    rcases hsub z hz with ⟨x, hx, y, rfl⟩; rwa [segreFst_segre]
  refine isRegularMap_of_local_homog hmap fun z hz => ?_
  rcases hsub z hz with ⟨x, _, y, rfl⟩
  rcases exists_rep x with ⟨v, rfl⟩
  rcases exists_rep y with ⟨w, rfl⟩
  rcases Function.ne_iff.mp v.2 with ⟨i₀, hi₀⟩
  rcases Function.ne_iff.mp w.2 with ⟨j₀, hj₀⟩
  let idx₀ := finProdFinEquiv (i₀, j₀)
  refine ⟨{q ∈ X' | ¬ ProjVanishes (MvPolynomial.X idx₀) q}, 1,
    fun i => MvPolynomial.X (finProdFinEquiv (i, j₀)),
    isRelOpen_nonvanish X' (MvPolynomial.isHomogeneous_X k idx₀),
    ⟨hz, fun h => mul_ne_zero hi₀ hj₀ (by simpa [idx₀] using h ⟨_, segreVec_ne_zero v.2 w.2⟩ rfl)⟩,
    fun _ => MvPolynomial.isHomogeneous_X k _, fun u ⟨huX', hnu⟩ => ?_⟩
  have hu0 : u.1 idx₀ ≠ 0 := fun h0 =>
    hnu ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k idx₀) u.2).mpr (by simpa using h0))
  have hne : (fun i => eval u.1 (MvPolynomial.X (finProdFinEquiv (i, j₀)))) ≠ 0 :=
    fun h0 => hu0 (by simpa [idx₀] using congrFun h0 i₀)
  refine ⟨hne, ?_⟩
  rcases hsub _ huX' with ⟨x', _, y', hseq⟩
  rcases exists_rep x' with ⟨v', rfl⟩
  rcases exists_rep y' with ⟨w', rfl⟩
  rw [hseq, segreFst_segre]
  rcases (mkProj_eq_iff u.2 _).mp hseq with ⟨c, hc, hsu⟩
  have hw'j : w'.1 j₀ ≠ 0 := fun h0 =>
    mul_ne_zero hc hu0 (by simpa [idx₀, h0] using (congrFun hsu idx₀).symm)
  exact (mkProj_eq_iff v'.2 hne).mpr ⟨w'.1 j₀ * c⁻¹,
    mul_ne_zero hw'j (inv_ne_zero hc), by
      ext i; dsimp only [Pi.smul_apply]; rw [eval_X, smul_eq_mul]
      have hi : v'.1 i * w'.1 j₀ = c * u.1 (finProdFinEquiv (i, j₀)) := by
        simpa using congrFun hsu (finProdFinEquiv (i, j₀))
      calc u.1 (finProdFinEquiv (i, j₀))
          = c * u.1 (finProdFinEquiv (i, j₀)) * c⁻¹ := by rw [mul_comm c, mul_inv_cancel_right₀ hc]
        _ = v'.1 i * w'.1 j₀ * c⁻¹ := by rw [← hi]
        _ = w'.1 j₀ * c⁻¹ * v'.1 i := by ring⟩


/-- Pairing a regular map `g : W → X` with a tuple of regular functions `u : Fin b → W → k` (not
all zero at any point of `W`) yields a regular map `z ↦ segre (g z) [u z]`. -/
lemma isRegularMap_segre_pair {m a b : ℕ}
    {W : Set (ProjSpace k m)} {X : Set (ProjSpace k a)} {X' : Set (ProjSpace k (a * b))}
    {g : ProjSpace k m → ProjSpace k a} {u : Fin b → ProjSpace k m → k}
    {φ : ProjSpace k m → ProjSpace k (a * b)}
    (hg : IsRegularMap W X g) (hu : ∀ c : Fin b, IsRegularOn W W (u c))
    (hφ : ∀ z ∈ W, ∃ hne : (fun c => u c z) ≠ 0, φ z = segre (g z) (mkProj _ hne))
    (hmap : MapsTo φ W X') :
    IsRegularMap W X' φ := by
  classical
  refine isRegularMap_of_local_homog hmap fun z₀ hz₀ => ?_
  rcases exists_rep (g z₀) with ⟨v₀, hv₀⟩
  rcases Function.ne_iff.mp v₀.2 with ⟨i₀, hi₀⟩
  let Vi : Set (ProjSpace k a) := {x ∈ X | ¬ ProjVanishes (MvPolynomial.X i₀) x}
  have hVi : IsRelOpen X Vi := isRelOpen_nonvanish X (MvPolynomial.isHomogeneous_X k i₀)
  let rcoord : Fin a → ProjSpace k a → k := fun i x =>
    let v := Classical.choose (exists_rep x); v.1 i / v.1 i₀
  have hrc : ∀ i : Fin a, IsRegularOn W (W ∩ g ⁻¹' Vi) (rcoord i ∘ g) := fun i =>
    hg.2.2 Vi (rcoord i) hVi <| isRegularOn_ratio hVi (MvPolynomial.isHomogeneous_X k i)
      (MvPolynomial.isHomogeneous_X k i₀) fun x hx w hw => by
        have hv : mkProj (Classical.choose (exists_rep x)).1
            (Classical.choose (exists_rep x)).2 = x := Classical.choose_spec (exists_rep x)
        have h0ne : (Classical.choose (exists_rep x)).1 i₀ ≠ 0 := fun h0 =>
          hx.2 (by rw [← hv]; exact (projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k i₀) _).mpr (by simpa using h0))
        exact ((evalHomogRatio_mkProj_iff (MvPolynomial.isHomogeneous_X k i)
          (MvPolynomial.isHomogeneous_X k i₀) _).mpr ⟨by rw [eval_X]; exact h0ne, by rw [eval_X, eval_X]⟩) w (show mkProj w.1 w.2 = _ from hw.trans hv.symm)
  have hz₀_in : z₀ ∈ W ∩ g ⁻¹' Vi :=
    ⟨hz₀, hg.1 hz₀, fun h => hi₀ (by simpa using h v₀ hv₀)⟩
  choose Wa ea Pa Qa hWa hzWa _ hPa hQa heva using fun i => hrc i z₀ hz₀_in
  choose Wb eb Pb Qb hWb hzWb _ hPb hQb hevb using fun c => hu c z₀ hz₀
  let W₀ : Set (ProjSpace k m) :=
    (W ∩ g ⁻¹' Vi) ∩ (⋂ i ∈ (Finset.univ : Finset (Fin a)), Wa i) ∩
      (⋂ c ∈ (Finset.univ : Finset (Fin b)), Wb c)
  have hW₀ : IsRelOpen W W₀ := by
    have hfin : ∀ {r : ℕ} (F : Fin r → Set (ProjSpace k m)), (∀ c, IsRelOpen W (F c)) →
        ∀ s : Finset (Fin r), IsRelOpen W (W ∩ ⋂ c ∈ s, F c) := fun F hF s => by
      induction s using Finset.induction_on with
      | empty =>
        have h0 : W ∩ (⋂ c ∈ (∅ : Finset _), F c) = W := by simp
        rw [h0]; exact isRelOpen_self W
      | @insert c s _ ih =>
        have h1 : W ∩ (⋂ d ∈ insert c s, F d) = F c ∩ (W ∩ ⋂ d ∈ s, F d) := by
          rw [Finset.set_biInter_insert]; ext z; simp only [mem_inter_iff]; tauto
        rw [h1]; exact isRelOpen_inter (hF c) ih
    have heqW₀ : W₀ = (W ∩ g ⁻¹' Vi) ∩ (W ∩ ⋂ i ∈ (Finset.univ : Finset (Fin a)), Wa i) ∩
        (W ∩ ⋂ c ∈ (Finset.univ : Finset (Fin b)), Wb c) := by
      ext z; simp only [W₀, mem_inter_iff]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ =>
        ⟨⟨h1, h1.1, h2⟩, h1.1, h3⟩, fun ⟨⟨h1, _, h2⟩, _, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heqW₀]
    exact isRelOpen_inter (isRelOpen_inter (hg.2.1 Vi hVi) (hfin Wa hWa _)) (hfin Wb hWb _)
  have hz₀W₀ : z₀ ∈ W₀ :=
    ⟨⟨hz₀_in, by simpa using hzWa⟩, by simpa using hzWb⟩
  let Φa : Fin a → MvPolynomial (Fin m) k :=
    fun i => Pa i * ∏ i' ∈ Finset.univ.erase i, Qa i'
  let Φb : Fin b → MvPolynomial (Fin m) k :=
    fun c => Pb c * ∏ c' ∈ Finset.univ.erase c, Qb c'
  have hprod_hom : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ)
      (R : ι → MvPolynomial (Fin m) k), (∀ t ∈ s, (R t).IsHomogeneous (d t)) →
      (∏ t ∈ s, R t).IsHomogeneous (∑ t ∈ s, d t) := fun s d R hR => by
    induction s using Finset.induction_on with
    | empty => simpa using isHomogeneous_one (Fin m) k
    | @insert t s ht ih =>
      rw [Finset.prod_insert ht, Finset.sum_insert ht]
      exact (hR t (Finset.mem_insert_self t s)).mul
        (ih fun t' ht' => hR t' (Finset.mem_insert_of_mem ht'))
  have hΦa : ∀ i, (Φa i).IsHomogeneous (∑ i' : Fin a, ea i') := fun i => by
    rw [← Finset.add_sum_erase Finset.univ ea (Finset.mem_univ i)]
    exact (hPa i).mul (hprod_hom (Finset.univ.erase i) ea Qa fun i' _ => hQa i')
  have hΦb : ∀ c, (Φb c).IsHomogeneous (∑ c' : Fin b, eb c') := fun c => by
    rw [← Finset.add_sum_erase Finset.univ eb (Finset.mem_univ c)]
    exact (hPb c).mul (hprod_hom (Finset.univ.erase c) eb Qb fun c' _ => hQb c')
  refine ⟨W₀, (∑ i', ea i') + (∑ c', eb c'),
    fun idx => Φa (finProdFinEquiv.symm idx).1 * Φb (finProdFinEquiv.symm idx).2,
    hW₀, hz₀W₀, fun idx => (hΦa _).mul (hΦb _), fun w hwW₀ => ?_⟩
  set z := mkProj w.1 w.2
  have hqa_ne : ∀ i, eval w.1 (Qa i) ≠ 0 := fun i =>
    (heva i z ((by simpa using hwW₀.1.2 : ∀ i, z ∈ Wa i) i) w rfl).1
  have hqb_ne : ∀ c, eval w.1 (Qb c) ≠ 0 := fun c =>
    (hevb c z ((by simpa using hwW₀.2 : ∀ c, z ∈ Wb c) c) w rfl).1
  let Da : k := ∏ i : Fin a, eval w.1 (Qa i)
  let Db : k := ∏ c : Fin b, eval w.1 (Qb c)
  have hDa : Da ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hqa_ne i
  have hDb : Db ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => hqb_ne c
  have hevΦa : ∀ i, eval w.1 (Φa i) = Da * rcoord i (g z) := fun i => by
    have hval := (heva i z ((by simpa using hwW₀.1.2 : ∀ i, z ∈ Wa i) i) w rfl).2
    have hpi : eval w.1 (Pa i) = rcoord i (g z) * eval w.1 (Qa i) :=
      (div_eq_iff (hqa_ne i)).mp hval
    simp only [Φa, map_mul, map_prod, hpi, Da]
    rw [← Finset.mul_prod_erase Finset.univ (fun i' => eval w.1 (Qa i')) (Finset.mem_univ i)]
    ring
  have hevΦb : ∀ c, eval w.1 (Φb c) = Db * u c z := fun c => by
    have hval := (hevb c z ((by simpa using hwW₀.2 : ∀ c, z ∈ Wb c) c) w rfl).2
    have hpc : eval w.1 (Pb c) = u c z * eval w.1 (Qb c) :=
      (div_eq_iff (hqb_ne c)).mp hval
    simp only [Φb, map_mul, map_prod, hpc, Db]
    rw [← Finset.mul_prod_erase Finset.univ (fun c' => eval w.1 (Qb c')) (Finset.mem_univ c)]
    ring
  rcases hφ z hwW₀.1.1.1 with ⟨hune, hφz⟩
  set vg := Classical.choose (exists_rep (g z))
  have hvg : mkProj vg.1 vg.2 = g z := Classical.choose_spec (exists_rep (g z))
  have hvg0 : vg.1 i₀ ≠ 0 := fun h0 =>
    hwW₀.1.1.2.2 (by rw [← hvg]; exact (projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k i₀) vg.2).mpr (by simpa using h0))
  have hvec : (fun idx => eval w.1 (Φa (finProdFinEquiv.symm idx).1 *
      Φb (finProdFinEquiv.symm idx).2)) =
      (Da * Db * (vg.1 i₀)⁻¹) • segreVec vg.1 (fun c => u c z) := by
    ext idx
    simp only [map_mul, hevΦa, hevΦb, Pi.smul_apply, segreVec, smul_eq_mul, rcoord, div_eq_mul_inv]
    ring
  have hcoef : Da * Db * (vg.1 i₀)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hDa hDb) (inv_ne_zero hvg0)
  have hne : (fun idx => eval w.1 (Φa (finProdFinEquiv.symm idx).1 *
      Φb (finProdFinEquiv.symm idx).2)) ≠ 0 := by
    rw [hvec]; exact smul_ne_zero hcoef (segreVec_ne_zero vg.2 hune)
  refine ⟨hne, ?_⟩
  rw [hφz, ← hvg]
  exact (mkProj_eq_iff (segreVec_ne_zero vg.2 hune) hne).mpr ⟨_, hcoef, hvec⟩

/-! ### Section 2: Rational-graph charts, Jacobian smoothness, and polynomial remainders -/

structure RatChart {n : ℕ} (X : Set (ProjSpace k (n + 1))) (d : ℕ) where
  U : Set (ProjSpace k (n + 1))
  hU : IsRelOpen X U
  i₀ : Fin (n + 1)
  free : Fin d → Fin (n + 1)
  free_inj : Function.Injective free
  free_ne : ∀ l : Fin d, free l ≠ i₀
  den : MvPolynomial (Fin d) k
  den_ne : den ≠ 0
  num : Fin (n + 1) → MvPolynomial (Fin d) k
  qden : Fin (n + 1) → MvPolynomial (Fin d) k
  num_i₀ : num i₀ = 1
  qden_i₀ : qden i₀ = 1
  num_free : ∀ l : Fin d, num (free l) = MvPolynomial.X l
  qden_free : ∀ l : Fin d, qden (free l) = 1
  qden_ne : ∀ (j : Fin (n + 1)) (u : Fin d → k), eval u den ≠ 0 → eval u (qden j) ≠ 0
  bwd : ∀ (u : Fin d → k), eval u den ≠ 0 →
    mkProj (fun j => eval u (num j) / eval u (qden j))
      (fun h0 => (one_ne_zero (α := k)) (by simpa [num_i₀, qden_i₀] using congrFun h0 i₀)) ∈ U
  fwd : ∀ z ∈ U, ∃ (u : Fin d → k), eval u den ≠ 0 ∧
    z = mkProj (fun j => eval u (num j) / eval u (qden j))
      (fun h0 => (one_ne_zero (α := k)) (by simpa [num_i₀, qden_i₀] using congrFun h0 i₀))

noncomputable def RatChart.ptVec {n d : ℕ} {S : Set (ProjSpace k (n + 1))}
    (ch : RatChart S d) (u : Fin d → k) : Fin (n + 1) → k :=
  fun j => eval u (ch.num j) / eval u (ch.qden j)

lemma RatChart.ptVec_ne {n d : ℕ} {S : Set (ProjSpace k (n + 1))}
    (ch : RatChart S d) (u : Fin d → k) : ch.ptVec u ≠ 0 :=
  fun h0 => (one_ne_zero (α := k)) (by simpa [RatChart.ptVec, ch.num_i₀, ch.qden_i₀] using congrFun h0 ch.i₀)

noncomputable def RatChart.pt {n d : ℕ} {S : Set (ProjSpace k (n + 1))}
    (ch : RatChart S d) (u : Fin d → k) : ProjSpace k (n + 1) :=
  mkProj (ch.ptVec u) (ch.ptVec_ne u)

lemma RatChart.bwd_pt {n d : ℕ} {S : Set (ProjSpace k (n + 1))}
    (ch : RatChart S d) (u : Fin d → k) (h : eval u ch.den ≠ 0) : ch.pt u ∈ ch.U :=
  ch.bwd u h

lemma RatChart.fwd_pt {n d : ℕ} {S : Set (ProjSpace k (n + 1))}
    (ch : RatChart S d) (z : ProjSpace k (n + 1)) (hz : z ∈ ch.U) :
    ∃ u : Fin d → k, eval u ch.den ≠ 0 ∧ z = ch.pt u :=
  ch.fwd z hz

lemma RatChart.pt_injective {n d : ℕ} {S : Set (ProjSpace k (n + 1))}
    (ch : RatChart S d) {u₁ u₂ : Fin d → k} (h : ch.pt u₁ = ch.pt u₂) : u₁ = u₂ := by
  rcases (mkProj_eq_iff _ _).mp h with ⟨c, _, hvec⟩
  have hc1 : c = 1 := by
    have := congrFun hvec ch.i₀
    simpa [RatChart.ptVec, ch.num_i₀, ch.qden_i₀] using this.symm
  ext l
  have hl := congrFun hvec (ch.free l)
  simpa [RatChart.ptVec, ch.num_free, ch.qden_free, hc1] using hl.symm

lemma isAffineOpen_inter {r : ℕ} {W₁ W₂ : Set (Fin r → k)}
    (h₁ : IsAffineOpen W₁) (h₂ : IsAffineOpen W₂) : IsAffineOpen (W₁ ∩ W₂) := by
  rcases h₁ with ⟨S₁, rfl⟩
  rcases h₂ with ⟨S₂, rfl⟩
  refine ⟨{R | ∃ P₁ ∈ S₁, ∃ P₂ ∈ S₂, R = P₁ * P₂}, ?_⟩
  ext u; simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨P₁, hP₁, h1⟩, ⟨P₂, hP₂, h2⟩⟩
    exact ⟨P₁ * P₂, ⟨P₁, hP₁, P₂, hP₂, rfl⟩, by rw [map_mul]; exact mul_ne_zero h1 h2⟩
  · rintro ⟨_, ⟨P₁, hP₁, P₂, hP₂, rfl⟩, h12⟩
    rw [map_mul] at h12
    exact ⟨⟨P₁, hP₁, left_ne_zero_of_mul h12⟩, ⟨P₂, hP₂, right_ne_zero_of_mul h12⟩⟩

/-- Any closed irreducible `X ⊆ ℙ^n(k)` covered by `d`-dimensional rational-graph charts is a
smooth projective variety of dimension `d`. -/
lemma isSmoothProjVariety_of_ratCharts {n d : ℕ} {X : Set (ProjSpace k (n + 1))}
    (hXc : IsProjClosed X) (hXi : IsProjIrreducible X) (hd : d ≤ n)
    (hcov : ∀ x ∈ X, ∃ ch : RatChart X d, x ∈ ch.U) :
    IsSmoothProjVariety X d := by
  classical
  refine ⟨hXc, hXi, hd, fun x hx => ?_⟩
  rcases hcov x hx with ⟨ch, hxU⟩
  rcases ch.fwd x hxU with ⟨u₀, hden₀, rfl⟩
  let f' : Fin d → Fin n := fun l =>
    (Fin.exists_succAbove_eq (ch.free_ne l)).choose
  have hf'_eq : ∀ l, ch.i₀.succAbove (f' l) = ch.free l := fun l =>
    (Fin.exists_succAbove_eq (ch.free_ne l)).choose_spec
  have hf'_inj : Function.Injective f' := fun l₁ l₂ h =>
    ch.free_inj (by rw [← hf'_eq l₁, ← hf'_eq l₂, h])
  let w₀ : Fin n → k := fun r => ch.ptVec u₀ (ch.i₀.succAbove r)
  have hchart_eq : ∀ w : Fin n → k, (∀ r, w r = ch.ptVec (w ∘ f') (ch.i₀.succAbove r)) →
      chartPt ch.i₀ w = ch.pt (w ∘ f') := fun w hw => by
    refine congrArg (Quotient.mk (projSetoid k (n + 1))) (Subtype.ext ?_)
    ext j; refine Fin.succAboveCases ch.i₀ (by simp [chartVec, RatChart.ptVec, ch.num_i₀, ch.qden_i₀])
      (fun r => by simp [chartVec, hw r]) j
  have hw₀f' : w₀ ∘ f' = u₀ := by
    ext l; simp [w₀, hf'_eq, RatChart.ptVec, ch.num_free, ch.qden_free]
  have hpt₀ : chartPt ch.i₀ w₀ = ch.pt u₀ := by
    rw [hchart_eq w₀ (fun r => by rw [hw₀f']), hw₀f']
  rcases ch.hU with ⟨_, F, ⟨SF, hSF, rfl⟩, hUeq⟩
  let pullChart : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
    aeval (ch.i₀.insertNth 1 MvPolynomial.X)
  let W₁ : Set (Fin n → k) := {w | eval w (rename f' ch.den) ≠ 0}
  let W₂ : Set (Fin n → k) := {w | ∃ P ∈ SF, eval w (pullChart P) ≠ 0}
  have hW : IsAffineOpen (W₁ ∩ W₂) :=
    isAffineOpen_inter ⟨{rename f' ch.den}, by ext w; simp [W₁]⟩
      ⟨pullChart '' SF, by ext w; simp [W₂]⟩
  have hw₀W : w₀ ∈ W₁ ∩ W₂ := by
    refine ⟨by simpa [W₁, eval_rename, hw₀f'] using hden₀, ?_⟩
    have hmem : chartPt ch.i₀ w₀ ∈ X \ projZeroLocus SF := by rw [← hUeq, hpt₀]; exact hxU
    have hnf := hmem.2
    simp only [projZeroLocus, mem_ofPred_eq, not_forall] at hnf
    rcases hnf with ⟨P, hPSF, hnp⟩
    refine ⟨P, hPSF, fun h0 => hnp ?_⟩
    rcases hSF P hPSF with ⟨e, he⟩
    exact (projVanishes_mkProj_iff he (chartVec ch.i₀ w₀).2).mpr
      (by rw [← h0]; dsimp only [chartVec, pullChart]; rw [eval_aeval_eq]
          refine congrArg (fun f => eval f P) (funext fun j => ?_)
          rcases eq_or_ne j ch.i₀ with rfl | hne
          · simp
          · rcases Fin.exists_succAbove_eq hne with ⟨r, rfl⟩
            simp)
  let complSet : Finset (Fin n) := Finset.univ \ Finset.univ.image f'
  have hcard : complSet.card = n - d := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injective _ hf'_inj,
      Finset.card_fin, Finset.card_fin]
  let dep : Fin (n - d) ≃ {r : Fin n // r ∈ complSet} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let g : Fin (n - d) → MvPolynomial (Fin n) k := fun α =>
    let r := (dep α).1
    let j := ch.i₀.succAbove r
    rename f' (ch.qden j) * MvPolynomial.X r - rename f' (ch.num j)
  refine ⟨ch.i₀, w₀, W₁ ∩ W₂, n - d, g, hpt₀, hW, hw₀W, Nat.sub_add_cancel hd, ?_, ?_⟩
  · ext w; simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hw₁, P, hPSF, hw₂⟩, hwX⟩
      refine ⟨⟨hw₁, P, hPSF, hw₂⟩, fun α => ?_⟩
      have hwU : chartPt ch.i₀ w ∈ ch.U := by
        rw [hUeq]; refine ⟨hwX, fun hS => hw₂ ?_⟩
        have h0 := hS P hPSF (chartVec ch.i₀ w) rfl
        rw [← h0]; dsimp only [chartVec, pullChart]; rw [eval_aeval_eq]
        refine congrArg (fun f => eval f P) (funext fun j => ?_)
        exact (Fin.succAboveCases ch.i₀ (by simp) (fun r => by simp) j)
      rcases ch.fwd _ hwU with ⟨u, hdenu, heq⟩
      rcases (mkProj_eq_iff (chartVec ch.i₀ w).2 (ch.ptVec_ne u)).mp heq with ⟨c, _, hvec⟩
      have hc1 : c = 1 := by
        have h0 := congrFun hvec ch.i₀
        simp only [chartVec, Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul, mul_one,
          RatChart.ptVec, ch.num_i₀, ch.qden_i₀, map_one, div_one] at h0
        exact h0.symm
      have huf : u = w ∘ f' := by
        ext l; have h0 := congrFun hvec (ch.free l)
        simp only [RatChart.ptVec, ch.num_free, ch.qden_free, eval_X, map_one, div_one,
          Pi.smul_apply, hc1, one_smul] at h0
        rw [h0, ← hf'_eq l]; simp [chartVec]
      subst huf
      have hr := congrFun hvec (ch.i₀.succAbove (dep α).1)
      simp only [RatChart.ptVec, Pi.smul_apply, hc1, one_smul, chartVec,
        Fin.insertNth_apply_succAbove] at hr
      have hqne : eval (w ∘ f') (ch.qden (ch.i₀.succAbove (dep α).1)) ≠ 0 := ch.qden_ne _ _ hdenu
      simp only [g, map_sub, map_mul, eval_rename, eval_X]
      rw [← hr, mul_div_cancel₀ _ hqne, sub_self]
    · rintro ⟨⟨hw₁, hw₂⟩, hgall⟩
      refine ⟨⟨hw₁, hw₂⟩, ?_⟩
      have hdenw : eval (w ∘ f') ch.den ≠ 0 := by simpa [W₁, eval_rename] using hw₁
      have hptw : chartPt ch.i₀ w = ch.pt (w ∘ f') := by
        refine hchart_eq w fun r => ?_
        by_cases hrf : r ∈ complSet
        · let α := dep.symm ⟨r, hrf⟩
          have hα : (dep α).1 = r := congrArg Subtype.val (dep.apply_symm_apply ⟨r, hrf⟩)
          have h0 := hgall α
          simp only [g, hα, map_sub, map_mul, eval_rename, eval_X] at h0
          have hqne := ch.qden_ne (ch.i₀.succAbove r) (w ∘ f') hdenw
          have h0' := sub_eq_zero.mp h0
          exact (eq_div_iff hqne).mpr (by rw [mul_comm]; exact h0')
        · simp only [complSet, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
            Finset.mem_image] at hrf
          rcases hrf with ⟨l, _, rfl⟩
          simp [hf'_eq, RatChart.ptVec, ch.num_free, ch.qden_free]
      rw [hptw]; exact ch.hU.1 (ch.bwd (w ∘ f') hdenw)
  · rw [Fintype.linearIndependent_iff]
    intro c hc α₀
    have hval := congrFun hc (dep α₀).1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    have hpderiv_ren : ∀ (r : Fin n), r ∈ complSet → ∀ (P : MvPolynomial (Fin d) k),
        pderiv r (rename f' P) = 0 := fun r hr P => by
      have hnotin : ∀ l : Fin d, f' l ≠ r := fun l hl => by
        have hmem : r ∈ Finset.univ.image f' := Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hl⟩
        exact (Finset.mem_sdiff.mp hr).2 hmem
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add P Q ihP ihQ => simp [map_add, ihP, ihQ]
      | mul_X P l ihP =>
        rw [map_mul, rename_X, Derivation.leibniz, ihP, pderiv_X]
        simp [(hnotin l).symm]
    have hr₀ : (dep α₀).1 ∈ complSet := (dep α₀).2
    have hterm : ∀ α : Fin (n - d),
        eval w₀ (pderiv (dep α₀).1 (g α)) =
          if α = α₀ then eval u₀ (ch.qden (ch.i₀.succAbove (dep α₀).1)) else 0 := fun α => by
      simp only [g, map_sub, Derivation.leibniz, hpderiv_ren _ hr₀, pderiv_X]
      by_cases hα : α = α₀
      · subst hα; simp [eval_rename, hw₀f']
      · have hne : (dep α).1 ≠ (dep α₀).1 := fun h => hα (dep.injective (Subtype.ext h))
        simp [hα, hne]
    simp only [hterm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
    exact (mul_eq_zero.mp hval).resolve_right (ch.qden_ne _ u₀ hden₀)

/-- Pulling back a regular function on `U' ⊆ X` along a rational-graph chart `C : RatChart X d`. -/
lemma RatChart.pullback_regular {n d : ℕ} {S U' : Set (ProjSpace k (n + 1))}
    (ch : RatChart S d) {f : ProjSpace k (n + 1) → k} (hf : IsRegularOn S U' f)
    {u₀ : Fin d → k} (hden₀ : eval u₀ ch.den ≠ 0) (hu₀ : ch.pt u₀ ∈ U') :
    ∃ (W : Set (ProjSpace k (n + 1))) (A B : MvPolynomial (Fin d) k),
      IsRelOpen S W ∧ ch.pt u₀ ∈ W ∧ W ⊆ ch.U ∩ U' ∧ eval u₀ B ≠ 0 ∧
      ∀ u : Fin d → k, eval u ch.den ≠ 0 → ch.pt u ∈ W →
        eval u B ≠ 0 ∧ f (ch.pt u) = eval u A / eval u B := by
  classical
  rcases hf (ch.pt u₀) hu₀ with ⟨W, e, P, Q, hW, hxW, hWU', hP, hQ, hev⟩
  let Φ : Fin (n + 1) → MvPolynomial (Fin d) k :=
    fun j => ch.num j * ∏ j' ∈ Finset.univ.erase j, ch.qden j'
  let A : MvPolynomial (Fin d) k := aeval Φ P
  let B : MvPolynomial (Fin d) k := aeval Φ Q
  have hΦ_eq : ∀ u : Fin d → k, eval u ch.den ≠ 0 →
      (fun j => eval u (Φ j)) = (∏ j', eval u (ch.qden j')) • ch.ptVec u := fun u hdu => by
    ext j; simp only [Φ, map_mul, map_prod, Pi.smul_apply, smul_eq_mul, RatChart.ptVec]
    have hqj := ch.qden_ne j u hdu
    rw [← Finset.mul_prod_erase Finset.univ (fun j' => eval u (ch.qden j')) (Finset.mem_univ j)]
    field_simp
  have hB_eval : ∀ u : Fin d → k, eval u ch.den ≠ 0 → ch.pt u ∈ W →
      eval u B ≠ 0 ∧ f (ch.pt u) = eval u A / eval u B := fun u hdu huW => by
    have hD : (∏ j', eval u (ch.qden j')) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j' _ => ch.qden_ne j' u hdu
    have hDe : (∏ j', eval u (ch.qden j')) ^ e ≠ 0 := pow_ne_zero e hD
    rcases hev (ch.pt u) huW ⟨ch.ptVec u, ch.ptVec_ne u⟩ rfl with ⟨hq, hval⟩
    have heA : eval u A = (∏ j', eval u (ch.qden j')) ^ e * eval (ch.ptVec u) P := by
      rw [eval_aeval_eq u Φ P,
        hΦ_eq u hdu, eval_smul_of_isHomogeneous hP]
    have heB : eval u B = (∏ j', eval u (ch.qden j')) ^ e * eval (ch.ptVec u) Q := by
      rw [eval_aeval_eq u Φ Q,
        hΦ_eq u hdu, eval_smul_of_isHomogeneous hQ]
    exact ⟨by rw [heB]; exact mul_ne_zero hDe hq,
      by rw [heA, heB, mul_div_mul_left _ _ hDe, hval]⟩
  exact ⟨ch.U ∩ W, A, B, isRelOpen_inter ch.hU hW, ⟨ch.bwd u₀ hden₀, hxW⟩,
    fun z ⟨hzC, hzW⟩ => ⟨hzC, hWU' hzW⟩,
    (hB_eval u₀ hden₀ hxW).1, fun u hdu huW => hB_eval u hdu huW.2⟩

lemma mvpoly_eq_zero_of_open [Infinite k] {d : ℕ} {P D : MvPolynomial (Fin d) k}
    (hD : D ≠ 0) (h : ∀ u : Fin d → k, eval u D ≠ 0 → eval u P = 0) : P = 0 := by
  have hPD : P * D = 0 := MvPolynomial.funext fun u => by
    simp only [map_mul, map_zero]
    by_cases hdu : eval u D = 0
    · rw [hdu, mul_zero]
    · rw [h u hdu, zero_mul]
  exact (mul_eq_zero.mp hPD).resolve_right hD

lemma exists_eval_ne_zero [Infinite k] {d : ℕ} {D : MvPolynomial (Fin d) k} (hD : D ≠ 0) :
    ∃ u : Fin d → k, eval u D ≠ 0 := by
  by_contra hall; push Not at hall
  exact hD (MvPolynomial.funext fun u => by simp [hall u])

lemma taylor3_origin (A : MvPolynomial (Fin 3) k) (h0 : eval 0 A = 0) :
    ∃ A₀ A₁ A₂ : MvPolynomial (Fin 3) k,
      A = X 0 * A₀ + X 1 * A₁ + X 2 * A₂ := by
  classical
  have hsupp : ∀ s ∈ A.support, s ≠ 0 →
      ∃ b₀ b₁ b₂ : MvPolynomial (Fin 3) k,
        monomial s (coeff s A) = X 0 * b₀ + X 1 * b₁ + X 2 * b₂ := fun s _ hs => by
    have hex : s 0 ≠ 0 ∨ s 1 ≠ 0 ∨ s 2 ≠ 0 := by
      by_contra h; push Not at h
      exact hs (Finsupp.ext fun l => by fin_cases l <;> simp [h])
    rcases hex with h | h | h
    · refine ⟨monomial (s - Finsupp.single 0 1) (coeff s A), 0, 0, ?_⟩
      simp only [mul_zero, add_zero, X, monomial_mul, one_mul]
      rw [add_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]
    · refine ⟨0, monomial (s - Finsupp.single 1 1) (coeff s A), 0, ?_⟩
      simp only [mul_zero, zero_add, add_zero, X, monomial_mul, one_mul]
      rw [add_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]
    · refine ⟨0, 0, monomial (s - Finsupp.single 2 1) (coeff s A), ?_⟩
      simp only [mul_zero, zero_add, X, monomial_mul, one_mul]
      rw [add_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]
  have hc0 : coeff 0 A = 0 := by simpa only [← constantCoeff_eq, eval_zero] using h0
  have hnot0 : (0 : Fin 3 →₀ ℕ) ∉ A.support := by simp [hc0]
  choose b₀ b₁ b₂ hb using fun s : A.support => hsupp s.1 s.2 (fun h => hnot0 (h ▸ s.2))
  refine ⟨∑ s : A.support, b₀ s, ∑ s : A.support, b₁ s, ∑ s : A.support, b₂ s, ?_⟩
  conv_lhs => rw [A.as_sum, ← Finset.sum_attach A.support]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => hb s

lemma taylor3_line [Infinite k] (A : MvPolynomial (Fin 3) k)
    {D : MvPolynomial (Fin 1) k} (hD : D ≠ 0)
    (hvan : ∀ t : k, eval ![t] D ≠ 0 → eval ![0, 0, t] A = 0) :
    ∃ A₀ A₁ : MvPolynomial (Fin 3) k, A = X 0 * A₀ + X 1 * A₁ := by
  classical
  let proj : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 1) k :=
    aeval ![0, 0, X 0]
  have hproj0 : proj A = 0 := mvpoly_eq_zero_of_open hD fun u hdu => by
    have hu : u = ![u 0] := funext fun i => by fin_cases i; rfl
    rw [hu] at hdu ⊢
    have : eval ![u 0] (proj A) = eval ![0, 0, u 0] A := by
      dsimp only [proj]; rw [eval_aeval_eq]
      exact congrArg (fun f => eval f A) (funext fun l => by fin_cases l <;> simp)
    rw [this]; exact hvan (u 0) hdu
  let rem : MvPolynomial (Fin 3) k := aeval ![X 2] (proj A)
  have hrem0 : rem = 0 := by simp [rem, hproj0]
  have hdiff : A = A - rem := by rw [hrem0, sub_zero]
  rw [hdiff]
  have hmon : ∀ (s : Fin 3 →₀ ℕ) (a : k),
      ∃ b₀ b₁ : MvPolynomial (Fin 3) k,
        monomial s a - aeval ![X (2 : Fin 3)] (proj (monomial s a)) = X 0 * b₀ + X 1 * b₁ := by
    intro s a
    by_cases h0 : s 0 ≠ 0
    · have hp : proj (monomial s a) = 0 := by
        change eval₂ C ![0, 0, X (0 : Fin 1)] (monomial s a) = 0
        rw [eval₂_monomial]
        have hfz : (s.prod fun l e => (![0, 0, X (0 : Fin 1)] : Fin 3 → MvPolynomial (Fin 1) k) l ^ e) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h0) (by simp [zero_pow h0])
        simp [hfz]
      refine ⟨monomial (s - Finsupp.single 0 1) a, 0, ?_⟩
      rw [hp, map_zero, sub_zero, mul_zero, add_zero, X, monomial_mul, one_mul, add_comm,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h0))]
    · by_cases h1 : s 1 ≠ 0
      · have hp : proj (monomial s a) = 0 := by
          change eval₂ C ![0, 0, X (0 : Fin 1)] (monomial s a) = 0
          rw [eval₂_monomial]
          have hfz : (s.prod fun l e => (![0, 0, X (0 : Fin 1)] : Fin 3 → MvPolynomial (Fin 1) k) l ^ e) = 0 :=
            Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h1) (by simp [zero_pow h1])
          simp [hfz]
        refine ⟨0, monomial (s - Finsupp.single 1 1) a, ?_⟩
        rw [hp, map_zero, sub_zero, mul_zero, zero_add, X, monomial_mul, one_mul, add_comm,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h1))]
      · push Not at h0 h1
        have hs : s = Finsupp.single 2 (s 2) :=
          Finsupp.ext fun l => by fin_cases l <;> simp [h0, h1]
        refine ⟨0, 0, ?_⟩
        have hp : proj (monomial (Finsupp.single 2 (s 2)) a) = C a * X 0 ^ (s 2) := by
          change eval₂ C ![0, 0, X (0 : Fin 1)] (monomial (Finsupp.single 2 (s 2)) a) = _
          rw [eval₂_monomial, Finsupp.prod_single_index (by simp)]; simp
        rw [mul_zero, mul_zero, add_zero, hs, hp, map_mul, map_pow,
          aeval_C, aeval_X, Matrix.cons_val_zero, algebraMap_eq]
        have hm : monomial (Finsupp.single (2 : Fin 3) (s 2)) a = C a * X 2 ^ s 2 := by
          rw [monomial_eq, Finsupp.prod_single_index (by simp)]
        rw [hm, sub_self]
  choose b₀ b₁ hb using fun s : A.support => hmon s.1 (coeff s.1 A)
  refine ⟨∑ s : A.support, b₀ s, ∑ s : A.support, b₁ s, ?_⟩
  have hAeq : A = ∑ s ∈ A.support, monomial s (coeff s A) := A.as_sum
  have hrem_eq : rem = ∑ s ∈ A.support, aeval ![X 2] (proj (monomial s (coeff s A))) := by
    dsimp only [rem]
    have h1 : proj A = ∑ s ∈ A.support, proj (monomial s (coeff s A)) := by
      conv_lhs => rw [hAeq]
      exact map_sum proj _ _
    rw [h1, map_sum]
  have hsum : A - rem = ∑ s : A.support,
      (monomial s.1 (coeff s.1 A) - aeval ![X 2] (proj (monomial s.1 (coeff s.1 A)))) := by
    rw [Finset.sum_sub_distrib]
    change _ = (∑ s ∈ A.support.attach, monomial s.1 (coeff s.1 A)) -
      (∑ s ∈ A.support.attach, aeval ![X 2] (proj (monomial s.1 (coeff s.1 A))))
    rw [Finset.sum_attach A.support (fun s => monomial s (coeff s A)),
      Finset.sum_attach A.support (fun s => aeval ![X 2] (proj (monomial s (coeff s A)))),
      ← hrem_eq]
    exact congrArg (· - rem) hAeq
  rw [hsum]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => hb s

/-! ### Section 3: General Segre-graph blow-up universal property -/

lemma isBlowup_segreGraph {n r : ℕ}
    {X Z : Set (ProjSpace k (n + 1))}
    {X' : Set (ProjSpace k ((n + 1) * (r + 1)))}
    (hXi : IsProjIrreducible X) (hZc : IsProjClosed Z) (hZX : Z ⊂ X)
    (hX'c : IsProjClosed X') (hX'i : IsProjIrreducible X')
    (hsub : ∀ z ∈ X', ∃ x ∈ X, ∃ y : ProjSpace k (r + 1), z = segre x y)
    (hcov : ∀ x₀ ∈ X, ∃ (U₀ : Set (ProjSpace k (n + 1)))
        (h : Fin (r + 1) → ProjSpace k (n + 1) → k),
      IsRelOpen X U₀ ∧ x₀ ∈ U₀ ∧
      (∀ c, MemIdealSheaf X Z U₀ (h c)) ∧
      (∀ x ∈ U₀, x ∈ Z ↔ ∀ c, h c x = 0) ∧
      (∀ z ∈ X', segreFst z ∈ U₀ → ∃ y : NonzeroVec k (r + 1),
        z = segre (segreFst z) (mkProj y.1 y.2) ∧
        ∀ a b, y.1 a * h b (segreFst z) = y.1 b * h a (segreFst z)) ∧
      (∀ x ∈ U₀ \ Z, ∀ y : NonzeroVec k (r + 1),
        (∀ a b, y.1 a * h b x = y.1 b * h a x) → segre x (mkProj y.1 y.2) ∈ X') ∧
      (∀ x ∈ U₀ ∩ Z, ∀ (U' : Set (ProjSpace k (n + 1))) (f : ProjSpace k (n + 1) → k),
        IsRelOpen X U' → x ∈ U' → MemIdealSheaf X Z U' f →
        ∃ (W : Set (ProjSpace k (n + 1)))
          (a : Fin (r + 1) → ProjSpace k (n + 1) → k),
          IsRelOpen X W ∧ x ∈ W ∧ W ⊆ U₀ ∩ U' ∧
          (∀ c, IsRegularOn X W (a c)) ∧
          ∀ q ∈ W, f q = ∑ c : Fin (r + 1), a c q * h c q)) :
    IsRegularMap X' X segreFst ∧
    PullbackIdealInvertible X' X Z segreFst ∧
    ∀ (m : ℕ) (T : Set (ProjSpace k (m + 1)))
      (g : ProjSpace k (m + 1) → ProjSpace k (n + 1)),
      IsQuasiProjVariety T → IsRegularMap T X g → PullbackIdealInvertible T X Z g →
      ∃ g' : ProjSpace k (m + 1) → ProjSpace k ((n + 1) * (r + 1)),
        IsRegularMap T X' g' ∧ (∀ z ∈ T, segreFst (g' z) = g z) ∧
        ∀ g'' : ProjSpace k (m + 1) → ProjSpace k ((n + 1) * (r + 1)),
          IsRegularMap T X' g'' → (∀ z ∈ T, segreFst (g'' z) = g z) →
          ∀ z ∈ T, g'' z = g' z := by
  have _ := hXi
  have hπ : IsRegularMap X' X segreFst := isRegularMap_segreFst hsub
  have hXZ_ne : (X \ Z).Nonempty := by
    rcases Set.exists_of_ssubset hZX with ⟨x, hxX, hxZ⟩; exact ⟨x, hxX, hxZ⟩
  have hgen_any : ∀ {U₀ : Set (ProjSpace k (n + 1))}
      {h : Fin (r + 1) → ProjSpace k (n + 1) → k},
      IsRelOpen X U₀ → (∀ c : Fin (r + 1), MemIdealSheaf X Z U₀ (h c)) →
      (∀ x ∈ U₀, x ∈ Z ↔ ∀ c, h c x = 0) →
      (∀ x ∈ U₀ ∩ Z, ∀ (U' : Set (ProjSpace k (n + 1))) (f : ProjSpace k (n + 1) → k),
        IsRelOpen X U' → x ∈ U' → MemIdealSheaf X Z U' f →
        ∃ (W : Set (ProjSpace k (n + 1))) (a : Fin (r + 1) → ProjSpace k (n + 1) → k),
          IsRelOpen X W ∧ x ∈ W ∧ W ⊆ U₀ ∩ U' ∧
          (∀ c, IsRegularOn X W (a c)) ∧ ∀ q ∈ W, f q = ∑ c, a c q * h c q) →
      ∀ x ∈ U₀, ∀ (U' : Set (ProjSpace k (n + 1))) (f : ProjSpace k (n + 1) → k),
        IsRelOpen X U' → x ∈ U' → MemIdealSheaf X Z U' f →
        ∃ (W : Set (ProjSpace k (n + 1))) (a : Fin (r + 1) → ProjSpace k (n + 1) → k),
          IsRelOpen X W ∧ x ∈ W ∧ W ⊆ U₀ ∩ U' ∧
          (∀ c, IsRegularOn X W (a c)) ∧ ∀ q ∈ W, f q = ∑ c, a c q * h c q := by
    intro U₀ h hU₀ hh hZiff hgen x hxU₀ U' f hU' hxU' hf
    by_cases hxZ : x ∈ Z
    · exact hgen x ⟨hxU₀, hxZ⟩ U' f hU' hxU' hf
    · have hex : ∃ c₀, h c₀ x ≠ 0 := by by_contra hall; push Not at hall; exact hxZ ((hZiff x hxU₀).mpr hall)
      rcases hex with ⟨c₀, hc₀⟩
      let W := U' ∩ {q ∈ U₀ | h c₀ q ≠ 0}
      have hW : IsRelOpen X W := isRelOpen_inter hU' (isRelOpen_regular_ne_zero (hh c₀).1)
      refine ⟨W, fun c q => if c = c₀ then f q / h c₀ q else 0, hW,
        ⟨hxU', hxU₀, hc₀⟩, fun q hq => ⟨hq.2.1, hq.1⟩, fun c => ?_, fun q hq => ?_⟩
      · by_cases hc : c = c₀
        · subst hc; simp only [↓reduceIte]
          exact isRegularOn_div (isRegularOn_mono hf.1 hW inter_subset_left)
            (isRegularOn_mono (hh c).1 hW fun _ h => h.2.1) fun _ h => h.2.2
        · simp only [hc, ↓reduceIte]; exact isRegularOn_const X W hW 0
      · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact (div_mul_cancel₀ _ hq.2.2).symm
  -- Part 1: PullbackIdealInvertible X' X Z segreFst
  have hinv : PullbackIdealInvertible X' X Z segreFst := by
    classical
    intro z₀ hz₀
    rcases hcov (segreFst z₀) (hπ.1 hz₀) with
      ⟨U₀, h, hU₀, hxz₀, hh, hZiff, hfib, hgraph, hgen⟩
    rcases hfib z₀ hz₀ hxz₀ with ⟨y₀, hz₀_eq, _⟩
    rcases Function.ne_iff.mp y₀.2 with ⟨c₀, hc₀⟩
    let Vc : Set (ProjSpace k ((n + 1) * (r + 1))) :=
      {z ∈ X' ∩ segreFst ⁻¹' U₀ | ∃ (x : ProjSpace k (n + 1)) (y : NonzeroVec k (r + 1)),
        z = segre x (mkProj y.1 y.2) ∧ y.1 c₀ ≠ 0}
    have hVc : IsRelOpen X' Vc := by
      have : Vc = (X' ∩ segreFst ⁻¹' U₀) ∩
          ⋃ i : Fin (n + 1), {z ∈ X' | ¬ ProjVanishes (MvPolynomial.X (finProdFinEquiv (i, c₀))) z} := by
        ext z; simp only [Vc, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
        constructor
        · rintro ⟨hz, x, y, rfl, hyc⟩
          rcases exists_rep x with ⟨v, rfl⟩
          rcases Function.ne_iff.mp v.2 with ⟨i, hi⟩
          exact ⟨hz, i, hz.1, fun hv => mul_ne_zero hi hyc
            (by simpa using hv ⟨_, segreVec_ne_zero v.2 y.2⟩ rfl)⟩
        · rintro ⟨hz, i, _, hnv⟩
          rcases hfib z hz.1 hz.2 with ⟨y, hzeq, _⟩
          refine ⟨hz, segreFst z, y, hzeq, fun hy0 => hnv ?_⟩
          rcases exists_rep (segreFst z) with ⟨v, hv⟩
          rw [hzeq, ← hv]
          exact (projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k _) _).mpr (by simp [hy0])
      rw [this]
      exact isRelOpen_inter (hπ.2.1 U₀ hU₀)
        (isRelOpen_iUnion fun i => isRelOpen_nonvanish X' (MvPolynomial.isHomogeneous_X k _))
    have hz₀Vc : z₀ ∈ Vc := ⟨⟨hz₀, hxz₀⟩, segreFst z₀, y₀, hz₀_eq, hc₀⟩
    -- Coordinate ratios `y c / y c₀` are regular on `Vc`
    let yrat : Fin (r + 1) → ProjSpace k ((n + 1) * (r + 1)) → k := fun c z =>
      if h : z ∈ X' ∧ segreFst z ∈ U₀ then
        let y := Classical.choose (hfib z h.1 h.2); y.1 c / y.1 c₀
      else 0
    have hyrat_val : ∀ z ∈ Vc, ∀ (x : ProjSpace k (n + 1)) (y : NonzeroVec k (r + 1)),
        z = segre x (mkProj y.1 y.2) → ∀ c, yrat c z = y.1 c / y.1 c₀ := by
      intro z hz x y hzeq c
      have hcond : z ∈ X' ∧ segreFst z ∈ U₀ := hz.1
      simp only [yrat, dif_pos hcond]
      set y' := Classical.choose (hfib z hcond.1 hcond.2)
      have hy' := (Classical.choose_spec (hfib z hcond.1 hcond.2)).1
      have heqy : mkProj y'.1 y'.2 = mkProj y.1 y.2 := (segre_injective (hy'.symm.trans hzeq)).2
      rcases (mkProj_eq_iff y.2 y'.2).mp heqy.symm with ⟨s, hs, hys⟩
      rw [hys]; simp [mul_div_mul_left _ _ hs]
    have hyrat_reg : ∀ c, IsRegularOn X' Vc (yrat c) := fun c z hz => by
      rcases hz with ⟨hzU, x, y, hzeq, hyc⟩
      rcases exists_rep x with ⟨v, hv⟩
      rcases Function.ne_iff.mp v.2 with ⟨i₀, hi₀⟩
      let idx_c := finProdFinEquiv (i₀, c)
      let idx_0 := finProdFinEquiv (i₀, c₀)
      let W' := Vc ∩ {q ∈ X' | ¬ ProjVanishes (MvPolynomial.X idx_0) q}
      refine ⟨W', 1, MvPolynomial.X idx_c, MvPolynomial.X idx_0,
        isRelOpen_inter hVc (isRelOpen_nonvanish X' (MvPolynomial.isHomogeneous_X k idx_0)),
        ⟨⟨hzU, x, y, hzeq, hyc⟩, hzU.1, fun h0 => mul_ne_zero hi₀ hyc
          (by rw [hzeq, ← hv] at h0; simpa [idx_0] using h0 ⟨_, segreVec_ne_zero v.2 y.2⟩ rfl)⟩,
        inter_subset_left, MvPolynomial.isHomogeneous_X k _, MvPolynomial.isHomogeneous_X k _, fun q hq => ?_⟩
      rcases hq.1 with ⟨hqU, xq, yq, hqeq, _⟩
      rcases exists_rep xq with ⟨vq, hvq⟩
      rw [hyrat_val q hq.1 xq yq hqeq c, hqeq, ← hvq]
      change EvalHomogRatio _ _ (mkProj _ (segreVec_ne_zero vq.2 yq.2)) _
      rw [evalHomogRatio_mkProj_iff (MvPolynomial.isHomogeneous_X k _) (MvPolynomial.isHomogeneous_X k _) _]
      have hne0 : vq.1 i₀ * yq.1 c₀ ≠ 0 := fun h0 =>
        hq.2.2 (hqeq ▸ hvq ▸ (projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k idx_0) _).mpr
          (by simpa [idx_0] using h0))
      exact ⟨by simpa [idx_0] using hne0,
        by simp [idx_c, idx_0, mul_div_mul_left _ _ (left_ne_zero_of_mul hne0)]⟩
    let t : ProjSpace k ((n + 1) * (r + 1)) → k := fun z => h c₀ (segreFst z)
    have ht_reg : IsRegularOn X' Vc t :=
      isRegularOn_mono (hπ.2.2 U₀ (h c₀) hU₀ (hh c₀).1) hVc fun _ hz => hz.1
    have ht_rel : ∀ c, ∀ z ∈ Vc, h c (segreFst z) = t z * yrat c z := fun c z hz => by
      rcases hfib z hz.1.1 hz.1.2 with ⟨y, hzeq, hrel⟩
      rcases hz with ⟨hzU, x', y', hzeq', hy'c⟩
      have hyc : y.1 c₀ ≠ 0 := by
        rcases (mkProj_eq_iff y'.2 y.2).mp (segre_injective (hzeq'.symm.trans hzeq)).2 with
          ⟨s, hs, hys⟩
        rw [hys]; exact mul_ne_zero hs hy'c
      rw [hyrat_val z ⟨hzU, x', y', hzeq', hy'c⟩ _ y hzeq c]
      dsimp only [t]; symm; rw [mul_div_assoc', div_eq_iff hyc]; linear_combination hrel c c₀
    have ht_ne : ∃ z ∈ Vc, t z ≠ 0 := by
      have hU₀Z : (U₀ ∩ (X \ Z)).Nonempty :=
        relOpen_inter_nonempty hXi hU₀ (isRelOpen_diff X hZc) ⟨_, hxz₀⟩ hXZ_ne
      rcases hU₀Z with ⟨x₁, hx₁U₀, _, hx₁Z⟩
      have hhne : (fun c => h c x₁) ≠ 0 := fun h0 =>
        hx₁Z ((hZiff x₁ hx₁U₀).mpr fun c => congrFun h0 c)
      let z₁ := segre x₁ (mkProj _ hhne)
      have hz₁X' : z₁ ∈ X' := hgraph x₁ ⟨hx₁U₀, hx₁Z⟩ ⟨_, hhne⟩ (fun _ _ => mul_comm _ _)
      have hVne : (Vc ∩ (X' ∩ segreFst ⁻¹' (U₀ \ Z))).Nonempty :=
        relOpen_inter_nonempty hX'i hVc
          (hπ.2.1 (U₀ \ Z) (isRelOpen_inter hU₀ (isRelOpen_diff X hZc) |> fun h => by
            convert h using 1; ext q; simp only [mem_sdiff, mem_inter_iff];
            exact ⟨fun ⟨hq, hnz⟩ => ⟨hq, hU₀.1 hq, hnz⟩, fun ⟨hq, _, hnz⟩ => ⟨hq, hnz⟩⟩))
          ⟨z₀, hz₀Vc⟩ ⟨z₁, hz₁X', by simpa [z₁] using And.intro hx₁U₀ hx₁Z⟩
      rcases hVne with ⟨z₂, hz₂Vc, _, hz₂U₀, hz₂Z⟩
      refine ⟨z₂, hz₂Vc, fun ht0 => hz₂Z ((hZiff _ hz₂U₀).mpr fun c => ?_)⟩
      rw [ht_rel c z₂ hz₂Vc, ht0, zero_mul]
    refine ⟨Vc, U₀, t, hVc, hz₀Vc, hU₀, fun _ hz => hz.1.2, ht_reg, ht_ne, ?_, ?_⟩
    · intro U' f hU' hU'U₀ hf
      classical
      let ufn : ProjSpace k ((n + 1) * (r + 1)) → k := fun z =>
        if hne : t z ≠ 0 then f (segreFst z) / t z
        else if hz : z ∈ Vc ∧ segreFst z ∈ U' then
          let sp := hgen_any hU₀ hh hZiff hgen (segreFst z) (hU'U₀ hz.2) U' f hU' hz.2 hf
          let a := Classical.choose (Classical.choose_spec sp)
          ∑ c, a c (segreFst z) * yrat c z
        else 0
      have hloc_u : ∀ z ∈ Vc ∩ segreFst ⁻¹' U',
          ∃ W', IsRelOpen X' W' ∧ z ∈ W' ∧ W' ⊆ Vc ∩ segreFst ⁻¹' U' ∧
            ∃ uloc, IsRegularOn X' W' uloc ∧ ∀ q ∈ W', f (segreFst q) = t q * uloc q := by
        intro z ⟨hzVc, hzU'⟩
        rcases hgen_any hU₀ hh hZiff hgen (segreFst z) (hU'U₀ hzU') U' f hU' hzU' hf with
          ⟨W, a, hW, hxzW, hWsub, ha, hfeq⟩
        let W' := Vc ∩ (X' ∩ segreFst ⁻¹' W)
        have hW' : IsRelOpen X' W' := isRelOpen_inter hVc (hπ.2.1 W hW)
        refine ⟨W', hW', ⟨hzVc, hVc.1 hzVc, hxzW⟩,
          fun q hq => ⟨hq.1, (hWsub hq.2.2).2⟩,
          fun q => ∑ c, a c (segreFst q) * yrat c q,
          isRegularOn_finset_sum Finset.univ hW' _ fun c _ =>
            isRegularOn_mul (isRegularOn_mono (hπ.2.2 W (a c) hW (ha c)) hW' inter_subset_right)
              (isRegularOn_mono (hyrat_reg c) hW' inter_subset_left),
          fun q hq => ?_⟩
        rw [hfeq (segreFst q) hq.2.2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [ht_rel c q hq.1]; ring
      have heq_ufn : ∀ z ∈ Vc ∩ segreFst ⁻¹' U', ∀ W' uloc,
          IsRelOpen X' W' → z ∈ W' → W' ⊆ Vc ∩ segreFst ⁻¹' U' →
          IsRegularOn X' W' uloc → (∀ q ∈ W', f (segreFst q) = t q * uloc q) →
          uloc z = ufn z := by
        intro z hz W' uloc hW' hzW' hW'sub huloc hmul
        by_cases htz : t z ≠ 0
        · simp only [ufn, dif_pos htz]; rw [eq_div_iff htz, mul_comm]; exact (hmul z hzW').symm
        · have hufn : ufn z =
              (let sp := hgen_any hU₀ hh hZiff hgen (segreFst z) (hU'U₀ hz.2) U' f hU' hz.2 hf;
               let a := Classical.choose (Classical.choose_spec sp);
               ∑ c : Fin (r + 1), a c (segreFst z) * yrat c z) := by
            simp only [ufn, dif_neg htz]; exact dif_pos hz
          rw [hufn]
          set sp := hgen_any hU₀ hh hZiff hgen (segreFst z) (hU'U₀ hz.2) U' f hU' hz.2 hf
          set W₂ := Classical.choose sp
          set a := Classical.choose (Classical.choose_spec sp)
          rcases Classical.choose_spec (Classical.choose_spec sp) with ⟨hW₂, hxzW₂, _, ha, hfeq⟩
          let W'' := W' ∩ (X' ∩ segreFst ⁻¹' W₂)
          have hW'' : IsRelOpen X' W'' := isRelOpen_inter hW' (hπ.2.1 W₂ hW₂)
          have hzW'' : z ∈ W'' := ⟨hzW', hVc.1 hz.1, hxzW₂⟩
          have ht_ne'' : ∃ q ∈ W'', t q ≠ 0 := by
            rcases relOpen_inter_nonempty hX'i hW'' (isRelOpen_regular_ne_zero ht_reg)
              ⟨z, hzW''⟩ ht_ne with ⟨q, hqW'', _, htq⟩
            exact ⟨q, hqW'', htq⟩
          exact eq_on_of_mul_eq hX'i
            (isRegularOn_mono ht_reg hW'' fun q hq => (hW'sub hq.1).1)
            (isRegularOn_mono huloc hW'' inter_subset_left)
            (isRegularOn_finset_sum Finset.univ hW'' _ fun c _ =>
              isRegularOn_mul
                (isRegularOn_mono (hπ.2.2 W₂ (a c) hW₂ (ha c)) hW'' inter_subset_right)
                (isRegularOn_mono (hyrat_reg c) hW'' fun q hq => (hW'sub hq.1).1))
            ht_ne''
            (fun q hq => by
              rw [← hmul q hq.1, hfeq (segreFst q) hq.2.2, Finset.mul_sum]
              exact Finset.sum_congr rfl fun c _ => by
                dsimp only [Function.comp_apply, a]; rw [ht_rel c q (hW'sub hq.1).1]; ring)
            z hzW''
      refine ⟨ufn, isRegularOn_of_local fun z hz => ?_, fun z hz => ?_⟩
      · rcases hloc_u z hz with ⟨W', hW', hzW', hW'sub, uloc, huloc, hmul⟩
        exact ⟨W', hW', hzW', hW'sub,
          isRegularOn_congr huloc fun q hq => heq_ufn q (hW'sub hq) W' uloc hW' hq hW'sub huloc hmul⟩
      · rcases hloc_u z hz with ⟨W', hW', hzW', hW'sub, uloc, huloc, hmul⟩
        rw [← heq_ufn z hz W' uloc hW' hzW' hW'sub huloc hmul, hmul z hzW']
    · intro w hw
      refine ⟨U₀, h c₀, fun _ => 1, hU₀, Subset.rfl, hw.1.2, hh c₀,
        isRegularOn_const X' (Vc ∩ segreFst ⁻¹' U₀)
          (by convert hVc using 1; ext q; exact ⟨fun h => h.1, fun h => ⟨h, h.1.2⟩⟩) 1,
        fun z _ => (mul_one (t z)).symm, one_ne_zero⟩
  -- Part 2: Universal property
  refine ⟨hπ, hinv, fun m T g hT hg hginv => ?_⟩
  classical
  have hloc_lift : ∀ z₀ ∈ T, ∃ (W : Set (ProjSpace k (m + 1)))
      (φ : ProjSpace k (m + 1) → ProjSpace k ((n + 1) * (r + 1))),
      IsRelOpen T W ∧ z₀ ∈ W ∧ IsRegularMap W X' φ ∧ (∀ z ∈ W, segreFst (φ z) = g z) := by
    intro z₀ hz₀
    rcases hginv z₀ hz₀ with ⟨Wt, U, t, hWt, hz₀Wt, hU, hmapU, ht, ht_ne, hdiv, hgenT⟩
    rcases hcov (g z₀) (hg.1 hz₀) with ⟨U₀, h, hU₀, hgz₀, hh, hZiff, _, hgraph, hgen⟩
    let U₁ := U ∩ U₀
    have hU₁ : IsRelOpen X U₁ := isRelOpen_inter hU hU₀
    choose u hu_reg hu_eq using fun c : Fin (r + 1) =>
      hdiv U₁ (h c) hU₁ inter_subset_left
        ⟨isRegularOn_mono (hh c).1 hU₁ inter_subset_right,
         fun x hx => (hh c).2 x ⟨hx.1.2, hx.2⟩⟩
    let W₁ := Wt ∩ g ⁻¹' U₁
    have hW₁ : IsRelOpen T W₁ :=
      isRelOpen_inter hWt (hg.2.1 U₁ hU₁) |> fun h => by
        convert h using 1; ext q; simp only [W₁, mem_inter_iff, mem_preimage]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hWt.1 h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    have hz₀W₁ : z₀ ∈ W₁ := ⟨hz₀Wt, hmapU hz₀Wt, hgz₀⟩
    -- Show some `u c z₀ ≠ 0` using `hgenT z₀ hz₀Wt` and `hgen_any`
    rcases hgenT z₀ hz₀Wt with ⟨U', f, v, hU', hU'U, hgz₀U', hf, hv_reg, hv_eq, hvz₀⟩
    rcases hgen_any hU₀ hh hZiff hgen (g z₀) hgz₀ U' f hU' hgz₀U' hf with
      ⟨W_x, a, hW_x, hgz₀Wx, hWx_sub, ha, hfeq⟩
    let W₂ := W₁ ∩ (T ∩ g ⁻¹' W_x)
    have hW₂ : IsRelOpen T W₂ := isRelOpen_inter hW₁ (hg.2.1 W_x hW_x)
    have hz₀W₂ : z₀ ∈ W₂ := ⟨hz₀W₁, hz₀, hgz₀Wx⟩
    have ht_ne₂ : ∃ q ∈ W₂, t q ≠ 0 := by
      rcases relOpen_inter_nonempty hT.2 hW₂ (isRelOpen_regular_ne_zero ht)
        ⟨z₀, hz₀W₂⟩ ht_ne with ⟨q, hqW₂, _, htq⟩
      exact ⟨q, hqW₂, htq⟩
    have hv_sum : ∀ q ∈ W₂, v q = ∑ c, a c (g q) * u c q :=
      eq_on_of_mul_eq hT.2
        (isRegularOn_mono ht hW₂ fun q hq => hq.1.1)
        (isRegularOn_mono hv_reg hW₂ fun q hq => ⟨hq.1.1, (hWx_sub hq.2.2).2⟩)
        (isRegularOn_finset_sum Finset.univ hW₂ _ fun c _ =>
          isRegularOn_mul (isRegularOn_mono (hg.2.2 W_x (a c) hW_x (ha c)) hW₂ inter_subset_right)
            (isRegularOn_mono (hu_reg c) hW₂ inter_subset_left))
        ht_ne₂
        (fun q hq => by
          rw [← hv_eq q ⟨hq.1.1, (hWx_sub hq.2.2).2⟩, hfeq (g q) hq.2.2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hu_eq c q hq.1]; ring)
    have hex_c : ∃ c₀ : Fin (r + 1), u c₀ z₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have := hv_sum z₀ hz₀W₂
      simp only [hall, mul_zero, Finset.sum_const_zero] at this
      exact hvz₀ this
    rcases hex_c with ⟨c₀, huc₀⟩
    let W₃ := {q ∈ W₁ | u c₀ q ≠ 0}
    have hW₃ : IsRelOpen T W₃ := isRelOpen_regular_ne_zero (hu_reg c₀)
    have hz₀W₃ : z₀ ∈ W₃ := ⟨hz₀W₁, huc₀⟩
    have hune : ∀ q ∈ W₃, (fun c => u c q) ≠ 0 := fun q hq h0 => hq.2 (congrFun h0 c₀)
    let φ : ProjSpace k (m + 1) → ProjSpace k ((n + 1) * (r + 1)) := fun q =>
      if hq : q ∈ W₃ then segre (g q) (mkProj (fun c => u c q) (hune q hq))
      else Classical.choose hX'i.1
    have hφ_in_open : ∀ q ∈ W₃, t q ≠ 0 → φ q ∈ X' := fun q hq htq => by
      simp only [φ, dif_pos hq]
      have hnotZ : g q ∉ Z := fun hZ =>
        mul_ne_zero htq hq.2 (by rw [← hu_eq c₀ q hq.1, (hh c₀).2 (g q) ⟨hq.1.2.2, hZ⟩])
      refine hgraph (g q) ⟨hq.1.2.2, hnotZ⟩ ⟨_, hune q hq⟩ fun a b => ?_
      rw [hu_eq a q hq.1, hu_eq b q hq.1]; ring
    have hφ_univ : IsRegularMap W₃ univ φ :=
      isRegularMap_segre_pair
        (isRegularMap_mono hg hW₃.1 (fun q hq => hg.1 (hW₃.1 hq)) Subset.rfl)
        (fun c => by
          have hc := isRegularOn_mono (hu_reg c) hW₃ fun q hq => hq.1
          exact fun q hq => by
            rcases hc q hq with ⟨V, e, P, Q, hV, hqV, hVW₃, hP, hQ, hev⟩
            exact ⟨V, e, P, Q, isRelOpen_restrict hW₃.1 hV |> fun hr => by
              rwa [inter_eq_self_of_subset_right hVW₃] at hr, hqV, hVW₃, hP, hQ, hev⟩)
        (fun q hq => ⟨hune q hq, dif_pos hq⟩)
        (fun _ _ => mem_univ _)
    -- Note X' ∩ {t ≠ 0} is dense in W₃, so by continuity of φ, φ '' W₃ ⊆ projClosure X'
    have hmapX' : MapsTo φ W₃ X' := fun q hq => by
      by_contra hnq
      have hbad : IsRelOpen T (W₃ ∩ φ ⁻¹' (univ \ X')) :=
        isRelOpen_trans hW₃ (hφ_univ.2.1 (univ \ X') (isRelOpen_diff univ hX'c))
      have htW₃ : IsRelOpen T {z ∈ W₃ | t z ≠ 0} :=
        isRelOpen_regular_ne_zero (isRegularOn_mono ht hW₃ fun z hz => hz.1.1)
      have htW₃_ne : {z ∈ W₃ | t z ≠ 0}.Nonempty := by
        rcases relOpen_inter_nonempty hT.2 hW₃ (isRelOpen_regular_ne_zero ht)
          ⟨z₀, hz₀W₃⟩ ht_ne with ⟨w, hwW₃, _, htw⟩
        exact ⟨w, hwW₃, htw⟩
      rcases relOpen_inter_nonempty hT.2 hbad htW₃ ⟨q, hq, mem_univ _, hnq⟩ htW₃_ne with
        ⟨w, ⟨_, _, hnwX'⟩, hwW₃, htw⟩
      exact hnwX' (hφ_in_open w hwW₃ htw)
    refine ⟨W₃, φ, hW₃, hz₀W₃,
      isRegularMap_mono hφ_univ Subset.rfl hmapX' (subset_univ X'),
      fun q hq => by simp [φ, dif_pos hq]⟩
  -- Uniqueness on overlaps (any two lifts agree on the nonempty open `T \ g⁻¹(Z)`)
  have huniq_open : ∀ {W : Set (ProjSpace k (m + 1))}
      {φ₁ φ₂ : ProjSpace k (m + 1) → ProjSpace k ((n + 1) * (r + 1))},
      IsRelOpen T W → W.Nonempty → IsRegularMap W X' φ₁ → IsRegularMap W X' φ₂ →
      (∀ z ∈ W, segreFst (φ₁ z) = g z) → (∀ z ∈ W, segreFst (φ₂ z) = g z) →
      ∀ z ∈ W, φ₁ z = φ₂ z := by
    intro W φ₁ φ₂ hW hWne hφ₁ hφ₂ h1 h2
    -- `T ∩ g⁻¹(X \ Z)` is nonempty (from `hginv` at any point of `W`).
    rcases hWne with ⟨z₀, hz₀W⟩
    rcases hginv z₀ (hW.1 hz₀W) with ⟨Wt, U, t, hWt, hz₀Wt, _, _, ht, ht_ne, _, hgenT⟩
    rcases hgenT z₀ hz₀Wt with ⟨U', f, u, hU', _, _, hf, hu, hueq, huz₀⟩
    have hnotZ_ne : (T ∩ g ⁻¹' (X \ Z)).Nonempty := by
      have h1o := isRelOpen_regular_ne_zero ht
      have h2o := isRelOpen_regular_ne_zero hu
      rcases relOpen_inter_nonempty hT.2 h1o h2o ht_ne ⟨z₀, ⟨hz₀Wt, by assumption⟩, huz₀⟩ with
        ⟨q, ⟨hqWt, htq⟩, ⟨_, hqU'⟩, huq⟩
      exact ⟨q, hWt.1 hqWt, hg.1 (hWt.1 hqWt), fun hZ =>
        mul_ne_zero htq huq (by rw [← hueq q ⟨hqWt, hqU'⟩, hf.2 (g q) ⟨hqU', hZ⟩])⟩
    have hWZ : IsRelOpen T (W ∩ (T ∩ g ⁻¹' (X \ Z))) :=
      isRelOpen_inter hW (hg.2.1 (X \ Z) (isRelOpen_diff X hZc))
    have hWZ_ne := relOpen_inter_nonempty hT.2 hW (hg.2.1 (X \ Z) (isRelOpen_diff X hZc))
      ⟨z₀, hz₀W⟩ hnotZ_ne
    refine regularMap_eq_of_relOpen (isProjIrreducible_relOpen hT.2 hW ⟨z₀, hz₀W⟩) hφ₁ hφ₂
      (isRelOpen_restrict hW.1 hWZ |> fun hr => by
        convert hr using 1; ext q; simp only [mem_inter_iff]; tauto)
      hWZ_ne fun q ⟨hqW, _, _, hnqZ⟩ => ?_
    rcases hcov (g q) (hg.1 (hW.1 hqW)) with ⟨U₀, h, _, hgqU₀, _, hZiff, hfib, _, _⟩
    have hex : ∃ c₀, h c₀ (g q) ≠ 0 := by
      by_contra hall; push Not at hall; exact hnqZ ((hZiff (g q) hgqU₀).mpr hall)
    rcases hex with ⟨c₀, hc₀⟩
    rcases hfib (φ₁ q) (hφ₁.1 hqW) (by rwa [h1 q hqW]) with ⟨y₁, hy₁eq, hrel₁⟩
    rcases hfib (φ₂ q) (hφ₂.1 hqW) (by rwa [h2 q hqW]) with ⟨y₂, hy₂eq, hrel₂⟩
    rw [hy₁eq, hy₂eq, h1 q hqW, h2 q hqW]
    have hy10 : y₁.1 c₀ ≠ 0 := fun h0 => by
      apply y₁.2; ext a; have := hrel₁ a c₀; rw [h0, zero_mul, h1 q hqW] at this
      exact (mul_eq_zero.mp this).resolve_right hc₀
    have hy20 : y₂.1 c₀ ≠ 0 := fun h0 => by
      apply y₂.2; ext a; have := hrel₂ a c₀; rw [h0, zero_mul, h2 q hqW] at this
      exact (mul_eq_zero.mp this).resolve_right hc₀
    congr 1
    refine (mkProj_eq_iff y₁.2 y₂.2).mpr ⟨y₂.1 c₀ / y₁.1 c₀, div_ne_zero hy20 hy10, ?_⟩
    ext a; simp only [Pi.smul_apply, smul_eq_mul]
    have ha1 := hrel₁ a c₀; rw [h1 q hqW] at ha1
    have ha2 := hrel₂ a c₀; rw [h2 q hqW] at ha2
    have hya1 : y₁.1 a = y₁.1 c₀ * h a (g q) / h c₀ (g q) := (eq_div_iff hc₀).mpr ha1
    have hya2 : y₂.1 a = y₂.1 c₀ * h a (g q) / h c₀ (g q) := (eq_div_iff hc₀).mpr ha2
    rw [hya1, hya2]; field_simp
  choose Wloc φloc hWloc hzWloc hφloc hπloc using fun z : T => hloc_lift z.1 z.2
  let g' : ProjSpace k (m + 1) → ProjSpace k ((n + 1) * (r + 1)) := fun z =>
    if hz : z ∈ T then φloc ⟨z, hz⟩ z else Classical.choose hX'i.1
  have hg'_eq : ∀ (x : T), ∀ z ∈ Wloc x, g' z = φloc x z := fun x z hz => by
    have hzT : z ∈ T := (hWloc x).1 hz
    simp only [g', dif_pos hzT]
    let y : T := ⟨z, hzT⟩
    have hWi : IsRelOpen T (Wloc y ∩ Wloc x) := isRelOpen_inter (hWloc y) (hWloc x)
    exact huniq_open hWi ⟨z, hzWloc y, hz⟩
      (isRegularMap_mono (hφloc y) inter_subset_left
        (fun q hq => (hφloc y).1 hq.1) Subset.rfl)
      (isRegularMap_mono (hφloc x) inter_subset_right
        (fun q hq => (hφloc x).1 hq.2) Subset.rfl)
      (fun q hq => hπloc y q hq.1) (fun q hq => hπloc x q hq.2) z ⟨hzWloc y, hz⟩
  have hg'_reg : IsRegularMap T X' g' :=
    isRegularMap_of_local fun z hz => by
      let x : T := ⟨z, hz⟩
      refine ⟨Wloc x, hWloc x, hzWloc x, ?_⟩
      rcases hφloc x with ⟨hm, hc, hr⟩
      exact ⟨fun q hq => (hg'_eq x q hq).symm ▸ hm hq,
        fun V hV => by
          convert hc V hV using 1; ext q; simp only [mem_inter_iff, mem_preimage]
          exact ⟨fun ⟨hq, hv⟩ => ⟨hq, hg'_eq x q hq ▸ hv⟩,
            fun ⟨hq, hv⟩ => ⟨hq, (hg'_eq x q hq).symm ▸ hv⟩⟩,
        fun V f hV hf => by
          have hset : Wloc x ∩ g' ⁻¹' V = Wloc x ∩ φloc x ⁻¹' V := by
            ext q; simp only [mem_inter_iff, mem_preimage]
            exact ⟨fun ⟨hq, hv⟩ => ⟨hq, hg'_eq x q hq ▸ hv⟩,
              fun ⟨hq, hv⟩ => ⟨hq, (hg'_eq x q hq).symm ▸ hv⟩⟩
          rw [hset]; exact isRegularOn_congr (hr V f hV hf)
            fun q hq => by simp [Function.comp_apply, hg'_eq x q hq.1]⟩
  exact ⟨g', hg'_reg,
    fun z hz => by rw [hg'_eq ⟨z, hz⟩ z (hzWloc ⟨z, hz⟩), hπloc ⟨z, hz⟩ z (hzWloc ⟨z, hz⟩)],
    fun g'' hg'' hπ'' => huniq_open (isRelOpen_self T) hT.2.1 hg'' hg'_reg hπ''
      (fun z hz => by rw [hg'_eq ⟨z, hz⟩ z (hzWloc ⟨z, hz⟩), hπloc ⟨z, hz⟩ z (hzWloc ⟨z, hz⟩)])⟩

end General


section Divisors

variable {k : Type*} [Field k] [CharZero k]

/-! ### Section 4: Base polynomials `F, G`, points `p_m`, and shared-cocycle Cartier divisors -/

lemma infinite_of_charZero (k : Type*) [Field k] [CharZero k] : Infinite k :=
  Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective

def cVal (m : ℕ) : k := (m : k) + 1

lemma cVal_ne_zero (m : ℕ) : cVal (k := k) m ≠ 0 := by
  unfold cVal; exact_mod_cast Nat.succ_ne_zero m

lemma cVal_injective : Function.Injective (cVal (k := k)) := fun m₁ m₂ h => by
  unfold cVal at h
  have : (m₁ : k) = (m₂ : k) := add_right_cancel h
  exact Nat.cast_injective this

def basePtVec (m : ℕ) : Fin 4 → k := ![0, 0, 1, cVal m]

lemma basePtVec_ne (m : ℕ) : basePtVec (k := k) m ≠ 0 :=
  fun h => (one_ne_zero (α := k)) (by simpa [basePtVec] using congrFun h 2)

def basePt (m : ℕ) : ProjSpace k 4 := mkProj (basePtVec m) (basePtVec_ne m)

lemma basePt_injective : Function.Injective (basePt (k := k)) := fun m₁ m₂ h => by
  rcases (mkProj_eq_iff (basePtVec_ne m₁) (basePtVec_ne m₂)).mp h with ⟨c, _, hvec⟩
  have hc1 : c = 1 := by simpa [basePtVec] using (congrFun hvec 2).symm
  have h3 := congrFun hvec 3
  simp only [basePtVec, Matrix.cons_val, Pi.smul_apply, hc1, one_smul] at h3
  exact cVal_injective h3.symm

noncomputable def polyF : MvPolynomial (Fin 4) k :=
  MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3

noncomputable def polyG : MvPolynomial (Fin 4) k :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3

lemma isHomogeneous_polyF {F : Type*} [Field F] : (polyF (k := F)).IsHomogeneous 2 :=
  ((MvPolynomial.isHomogeneous_X F 0).mul (MvPolynomial.isHomogeneous_X F 2)).add
    ((MvPolynomial.isHomogeneous_X F 1).mul (MvPolynomial.isHomogeneous_X F 3))

lemma isHomogeneous_polyG {F : Type*} [Field F] : (polyG (k := F)).IsHomogeneous 2 := by
  have h0 : (MvPolynomial.X (0 : Fin 4) ^ 2 : MvPolynomial (Fin 4) F).IsHomogeneous 2 := by
    simpa [sq] using (MvPolynomial.isHomogeneous_X F (0 : Fin 4)).mul (MvPolynomial.isHomogeneous_X F 0)
  exact (h0.add ((MvPolynomial.isHomogeneous_X F 0).mul (MvPolynomial.isHomogeneous_X F 2))).add
    ((MvPolynomial.isHomogeneous_X F 1).mul (MvPolynomial.isHomogeneous_X F 3))

def Ugen (m : ℕ) : Set (ProjSpace k 4) :=
  {x : ProjSpace k 4 | ¬ ProjVanishes (MvPolynomial.X 2) x} \
    (⋃ l ∈ Finset.range m, ({basePt l} : Set (ProjSpace k 4)))

lemma mem_Ugen {m : ℕ} {x : ProjSpace k 4} :
    x ∈ Ugen m ↔ ¬ ProjVanishes (MvPolynomial.X 2) x ∧ ∀ l < m, x ≠ basePt l := by
  simp [Ugen]

lemma Ugen_anti {m m' : ℕ} (hm : m ≤ m') : Ugen (k := k) m' ⊆ Ugen m := fun _ hx =>
  mem_Ugen.mpr ⟨(mem_Ugen.mp hx).1, fun l hl => (mem_Ugen.mp hx).2 l (lt_of_lt_of_le hl hm)⟩

lemma isRelOpen_Ugen (m : ℕ) : IsRelOpen (univ : Set (ProjSpace k 4)) (Ugen m) := by
  have h1 : IsRelOpen (univ : Set (ProjSpace k 4))
      {x ∈ (univ : Set (ProjSpace k 4)) | ¬ ProjVanishes (MvPolynomial.X 2) x} :=
    isRelOpen_nonvanish univ (MvPolynomial.isHomogeneous_X k 2)
  have h2 : IsRelOpen (univ : Set (ProjSpace k 4))
      (univ \ ⋃ l ∈ Finset.range m, ({basePt l} : Set (ProjSpace k 4))) :=
    isRelOpen_diff univ (isProjClosed_biUnion_finset (Finset.range m) _
      fun l _ => isProjClosed_singleton (basePt l))
  convert isRelOpen_inter h1 h2 using 1
  ext x; simp [Ugen]

lemma Ugen_nonempty (m : ℕ) : (Ugen (k := k) m).Nonempty := by
  have hv : (![0, 0, (1 : k), 0] : Fin 4 → k) ≠ 0 :=
    fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 2)
  refine ⟨mkProj ![0, 0, 1, 0] hv, ?_, ?_⟩
  · simp only [mem_ofPred_eq]
    rw [projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k 2) hv]
    simp
  · simp only [mem_iUnion, mem_singleton_iff, not_exists]
    intro l _ heq
    rcases (mkProj_eq_iff hv (basePtVec_ne l)).mp heq with ⟨c, _, hvec⟩
    have h3 := congrFun hvec 3
    simp only [basePtVec, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, mul_zero] at h3
    exact cVal_ne_zero l h3

noncomputable def fAff (x : ProjSpace k 4) : k :=
  let v := Classical.choose (exists_rep x)
  eval v.1 polyF / (v.1 2) ^ 2

noncomputable def gAff (x : ProjSpace k 4) : k :=
  let v := Classical.choose (exists_rep x)
  eval v.1 polyG / (v.1 2) ^ 2

lemma fAff_mkProj {F : Type*} [Field F] {v : Fin 4 → F} (hv : v ≠ 0) :
    fAff (mkProj v hv) = eval v polyF / (v 2) ^ 2 := by
  unfold fAff
  set w := Classical.choose (exists_rep (mkProj v hv))
  have hw : mkProj w.1 w.2 = mkProj v hv := Classical.choose_spec (exists_rep _)
  rcases (mkProj_eq_iff hv w.2).mp hw.symm with ⟨c, hc, hwv⟩
  show eval w.1 polyF / (w.1 2) ^ 2 = _
  rw [hwv, eval_smul_of_isHomogeneous isHomogeneous_polyF]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

lemma gAff_mkProj {F : Type*} [Field F] {v : Fin 4 → F} (hv : v ≠ 0) :
    gAff (mkProj v hv) = eval v polyG / (v 2) ^ 2 := by
  unfold gAff
  set w := Classical.choose (exists_rep (mkProj v hv))
  have hw : mkProj w.1 w.2 = mkProj v hv := Classical.choose_spec (exists_rep _)
  rcases (mkProj_eq_iff hv w.2).mp hw.symm with ⟨c, hc, hwv⟩
  show eval w.1 polyG / (w.1 2) ^ 2 = _
  rw [hwv, eval_smul_of_isHomogeneous isHomogeneous_polyG]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- A 3-dimensional rational-graph chart carrying local defining equations `v, w` for `V, W` with
common exceptional factor `er` relative to `fAff ∘ base` and `gAff ∘ base` on `Ugen m`. -/
structure DivChart {n : ℕ} (X V W : Set (ProjSpace k (n + 1)))
    (base : ProjSpace k (n + 1) → ProjSpace k 4) (m : ℕ) where
  ch : RatChart X 3
  v : ProjSpace k (n + 1) → k
  w : ProjSpace k (n + 1) → k
  er : ProjSpace k (n + 1) → k
  reg_v : IsRegularOn X ch.U v
  reg_w : IsRegularOn X ch.U w
  v_zero : ∀ z ∈ ch.U, z ∈ V ↔ v z = 0
  w_zero : ∀ z ∈ ch.U, z ∈ W ↔ w z = 0
  reg_er : IsRegularOn X (ch.U ∩ base ⁻¹' Ugen m) er
  er_ne : ∀ z ∈ ch.U ∩ base ⁻¹' Ugen m, er z ≠ 0
  fac_eq : ∀ z ∈ ch.U ∩ base ⁻¹' Ugen m,
    fAff (base z) = er z * v z ∧ gAff (base z) = er z * w z

/-- Nonvanishing regular transition function from `D₂` to `D₁` matching their exceptional factors. -/
def TransCompat {n : ℕ} (X : Set (ProjSpace k (n + 1)))
    (base : ProjSpace k (n + 1) → ProjSpace k 4) (m : ℕ)
    {V W : Set (ProjSpace k (n + 1))}
    (D₁ D₂ : DivChart X V W base m) : Prop :=
  ∃ t : ProjSpace k (n + 1) → k,
    IsRegularOn X (D₁.ch.U ∩ D₂.ch.U) t ∧
    (∀ z ∈ D₁.ch.U ∩ D₂.ch.U, t z ≠ 0) ∧
    (∀ z ∈ (D₁.ch.U ∩ D₂.ch.U) ∩ base ⁻¹' Ugen m, D₂.er z = D₁.er z * t z)

lemma transCompat_refl {n : ℕ} {X V W : Set (ProjSpace k (n + 1))}
    {base : ProjSpace k (n + 1) → ProjSpace k 4} {m : ℕ}
    (D : DivChart X V W base m) : TransCompat X base m D D :=
  ⟨fun _ => 1, isRegularOn_const X _ (isRelOpen_inter D.ch.hU D.ch.hU) 1,
    fun _ _ => one_ne_zero, fun z _ => (mul_one (D.er z)).symm⟩

lemma transCompat_symm {n : ℕ} {X V W : Set (ProjSpace k (n + 1))}
    {base : ProjSpace k (n + 1) → ProjSpace k 4} {m : ℕ}
    {D₁ D₂ : DivChart X V W base m} (h : TransCompat X base m D₁ D₂) :
    TransCompat X base m D₂ D₁ := by
  rcases h with ⟨t, ht, hne, heq⟩
  refine ⟨fun z => (t z)⁻¹,
    isRegularOn_inv (by rwa [inter_comm] at ht) (fun z hz => hne z hz.symm),
    fun z hz => inv_ne_zero (hne z hz.symm), fun z ⟨hz, hzg⟩ => ?_⟩
  rw [heq z ⟨hz.symm, hzg⟩, mul_inv_cancel_right₀ (hne z hz.symm)]

lemma transCompat_eq_vw {n : ℕ} {X V W : Set (ProjSpace k (n + 1))}
    {base : ProjSpace k (n + 1) → ProjSpace k 4} {m : ℕ}
    (hXi : IsProjIrreducible X) (hbase : IsRegularMap X univ base)
    (hgen_ne : (X ∩ base ⁻¹' Ugen m).Nonempty)
    {D₁ D₂ : DivChart X V W base m} {t : ProjSpace k (n + 1) → k}
    (ht : IsRegularOn X (D₁.ch.U ∩ D₂.ch.U) t)
    (heq : ∀ z ∈ (D₁.ch.U ∩ D₂.ch.U) ∩ base ⁻¹' Ugen m, D₂.er z = D₁.er z * t z) :
    (∀ z ∈ D₁.ch.U ∩ D₂.ch.U, D₁.v z = t z * D₂.v z) ∧
    (∀ z ∈ D₁.ch.U ∩ D₂.ch.U, D₁.w z = t z * D₂.w z) := by
  let U₁₂ := D₁.ch.U ∩ D₂.ch.U
  have hU₁₂ : IsRelOpen X U₁₂ := isRelOpen_inter D₁.ch.hU D₂.ch.hU
  by_cases hemp : U₁₂.Nonempty
  · have hopen_g : IsRelOpen X (X ∩ base ⁻¹' Ugen m) := hbase.2.1 (Ugen m) (isRelOpen_Ugen (k := k) m)
    have hW : IsRelOpen X (U₁₂ ∩ (X ∩ base ⁻¹' Ugen m)) := isRelOpen_inter hU₁₂ hopen_g
    have hWne := relOpen_inter_nonempty hXi hU₁₂ hopen_g hemp hgen_ne
    refine ⟨eq_on_of_relOpen hXi (isRegularOn_mono D₁.reg_v hU₁₂ inter_subset_left)
        (isRegularOn_mul ht (isRegularOn_mono D₂.reg_w hU₁₂ inter_subset_right |> fun _ =>
          isRegularOn_mono D₂.reg_v hU₁₂ inter_subset_right))
        hW inter_subset_left hWne fun z ⟨⟨hz₁, hz₂⟩, _, hzg⟩ => ?_,
      eq_on_of_relOpen hXi (isRegularOn_mono D₁.reg_w hU₁₂ inter_subset_left)
        (isRegularOn_mul ht (isRegularOn_mono D₂.reg_w hU₁₂ inter_subset_right))
        hW inter_subset_left hWne fun z ⟨⟨hz₁, hz₂⟩, _, hzg⟩ => ?_⟩
    · have h1 := (D₁.fac_eq z ⟨hz₁, hzg⟩).1
      have h2 := (D₂.fac_eq z ⟨hz₂, hzg⟩).1
      rw [heq z ⟨⟨hz₁, hz₂⟩, hzg⟩, mul_assoc] at h2
      exact mul_left_cancel₀ (D₁.er_ne z ⟨hz₁, hzg⟩) (h1.symm.trans h2)
    · have h1 := (D₁.fac_eq z ⟨hz₁, hzg⟩).2
      have h2 := (D₂.fac_eq z ⟨hz₂, hzg⟩).2
      rw [heq z ⟨⟨hz₁, hz₂⟩, hzg⟩, mul_assoc] at h2
      exact mul_left_cancel₀ (D₁.er_ne z ⟨hz₁, hzg⟩) (h1.symm.trans h2)
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact ⟨fun z hz => False.elim (Set.notMem_empty z (hemp ▸ hz)),
      fun z hz => False.elim (Set.notMem_empty z (hemp ▸ hz))⟩

lemma dvd_of_vanish_graph (φ : MvPolynomial (Fin 2) k)
    {A D : MvPolynomial (Fin 3) k}
    (hD : aeval (![MvPolynomial.X 0, MvPolynomial.X 1, -φ] : Fin 3 → MvPolynomial (Fin 2) k) D ≠ 0)
    (hvan : ∀ u : Fin 3 → k, eval u D ≠ 0 → u 2 + eval ![u 0, u 1] φ = 0 → eval u A = 0) :
    (MvPolynomial.X 2 + rename (![0, 1] : Fin 2 → Fin 3) φ) ∣ A := by
  let q : MvPolynomial (Fin 3) k := MvPolynomial.X 2 + rename (![0, 1] : Fin 2 → Fin 3) φ
  let sub2 : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
    aeval ![MvPolynomial.X 0, MvPolynomial.X 1, -φ]
  have hsubA : sub2 A = 0 := @mvpoly_eq_zero_of_open k _ (infinite_of_charZero k) _ _ _ hD fun w hdw => by
    let u : Fin 3 → k := ![w 0, w 1, -eval w φ]
    have hwu : ![u 0, u 1] = w := by ext l; fin_cases l <;> rfl
    have hev : ∀ R : MvPolynomial (Fin 3) k, eval w (sub2 R) = eval u R := fun R => by
      dsimp only [sub2]; rw [eval_aeval_eq]
      exact congrArg (fun f => eval f R) (funext fun l => by fin_cases l <;> simp [u])
    rw [hev A]; apply hvan u (by rwa [← hev D])
    rw [hwu]; simp [u]
  have hdecomp : ∀ R : MvPolynomial (Fin 3) k,
      q ∣ (R - rename (![0, 1] : Fin 2 → Fin 3) (sub2 R)) := fun R => by
    induction R using MvPolynomial.induction_on with
    | C a => simp [sub2]
    | add R₁ R₂ h₁ h₂ =>
      have : R₁ + R₂ - rename ![0, 1] (sub2 (R₁ + R₂)) =
          (R₁ - rename ![0, 1] (sub2 R₁)) + (R₂ - rename ![0, 1] (sub2 R₂)) := by
        simp only [map_add]; ring
      rw [this]; exact dvd_add h₁ h₂
    | mul_X R₁ l h₁ =>
      have hxl : q ∣ (MvPolynomial.X l - rename (![0, 1] : Fin 2 → Fin 3) (sub2 (MvPolynomial.X l))) := by
        fin_cases l
        · simp [sub2]
        · simp [sub2]
        · simp [sub2, q]
      have hid : R₁ * MvPolynomial.X l - rename ![0, 1] (sub2 (R₁ * MvPolynomial.X l)) =
          (R₁ - rename ![0, 1] (sub2 R₁)) * MvPolynomial.X l +
          rename ![0, 1] (sub2 R₁) *
            (MvPolynomial.X l - rename ![0, 1] (sub2 (MvPolynomial.X l))) := by
        simp only [map_mul]; ring
      rw [hid]; exact dvd_add (h₁.mul_right _) (hxl.mul_left _)
  simpa only [hsubA, map_zero, sub_zero] using hdecomp A

omit [CharZero k] in
/-- Factor out the highest power of `q = X 2 + rename .[0, 1] φ` dividing a nonzero `A`. -/
lemma factor_graph_pow (φ : MvPolynomial (Fin 2) k) :
    ∀ (A : MvPolynomial (Fin 3) k), A ≠ 0 →
      ∃ (s : ℕ) (B : MvPolynomial (Fin 3) k),
        A = (MvPolynomial.X 2 + rename (![0, 1] : Fin 2 → Fin 3) φ) ^ s * B ∧
        ¬ ((MvPolynomial.X 2 + rename (![0, 1] : Fin 2 → Fin 3) φ) ∣ B) := by
  let q : MvPolynomial (Fin 3) k := MvPolynomial.X 2 + rename (![0, 1] : Fin 2 → Fin 3) φ
  let e : MvPolynomial (Fin 3) k →ₐ[k] Polynomial (MvPolynomial (Fin 2) k) :=
    aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1), Polynomial.X]
  let einv : Polynomial (MvPolynomial (Fin 2) k) →+* MvPolynomial (Fin 3) k :=
    Polynomial.eval₂RingHom (rename (![0, 1] : Fin 2 → Fin 3)).toRingHom (MvPolynomial.X 2)
  have he_inv : ∀ R, einv (e R) = R := fun R => by
    induction R using MvPolynomial.induction_on with
    | C a =>
      dsimp only [e, einv]
      rw [aeval_C, show (algebraMap k (Polynomial (MvPolynomial (Fin 2) k))) a =
        Polynomial.C (C a) from rfl, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact rename_C _ a
    | add R₁ R₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X R₁ l h₁ =>
      simp only [map_mul, h₁]; congr 1
      fin_cases l <;> simp [e, einv, Polynomial.eval₂_C, Polynomial.eval₂_X]
  have he_inj : Function.Injective e := fun R₁ R₂ h => by rw [← he_inv R₁, ← he_inv R₂, h]
  have hq_deg : (e q).natDegree = 1 := by
    have hren : e (rename (![0, 1] : Fin 2 → Fin 3) φ) = Polynomial.C φ := by
      induction φ using MvPolynomial.induction_on with
      | C a => dsimp only [e]; rw [rename_C, aeval_C]; rfl
      | add R₁ R₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X R₁ l h₁ =>
        rw [map_mul, map_mul, map_mul, h₁, rename_X]
        fin_cases l <;> simp [e]
    have hxq : e (MvPolynomial.X 2) = Polynomial.X := by simp [e]
    rw [show e q = Polynomial.X + Polynomial.C φ by simp only [q, map_add, hxq, hren]]
    exact Polynomial.natDegree_X_add_C φ
  have hq_ne : e q ≠ 0 := fun h0 => by simp [h0] at hq_deg
  suffices ∀ (d : ℕ) (A : MvPolynomial (Fin 3) k), A ≠ 0 → (e A).natDegree ≤ d →
      ∃ (s : ℕ) (B : MvPolynomial (Fin 3) k), A = q ^ s * B ∧ ¬ (q ∣ B) from
    fun A hA => this (e A).natDegree A hA le_rfl
  intro d; induction d with
  | zero =>
    intro A hA hd
    refine ⟨0, A, by simp, fun ⟨Q, hQ⟩ => ?_⟩
    have hQne : Q ≠ 0 := fun h0 => hA (by rw [hQ, h0, mul_zero])
    have heQ : e Q ≠ 0 := fun h0 => hQne (he_inj (by simpa using h0))
    have := Polynomial.natDegree_mul hq_ne heQ
    rw [← map_mul, ← hQ, hq_deg] at this; omega
  | succ d ih =>
    intro A hA hd
    by_cases hdvd : q ∣ A
    · rcases hdvd with ⟨Q, hQ⟩
      have hQne : Q ≠ 0 := fun h0 => hA (by rw [hQ, h0, mul_zero])
      have heQ : e Q ≠ 0 := fun h0 => hQne (he_inj (by simpa using h0))
      have hdeg : (e Q).natDegree ≤ d := by
        have := Polynomial.natDegree_mul hq_ne heQ
        rw [← map_mul, ← hQ, hq_deg] at this; omega
      rcases ih Q hQne hdeg with ⟨s, B, hQB, hnd⟩
      exact ⟨s + 1, B, by rw [hQ, hQB, pow_succ', mul_assoc], hnd⟩
    · exact ⟨0, A, by simp, hdvd⟩

/-- An irreducible closed subset `Y ⊆ X` cut out on a rational 3-chart `ch` by `u 2 + φ(u 0, u 1) = 0`
(with `φ(0) = 0` and `den(0) ≠ 0`) is a prime divisor of `X`. -/
lemma isPrimeDivisor_of_graphChart {n : ℕ} {X Y : Set (ProjSpace k (n + 1))}
    (hXc : IsProjClosed X) (hXi : IsProjIrreducible X)
    (hYc : IsProjClosed Y) (hYi : IsProjIrreducible Y) (hYX : Y ⊆ X)
    (ch : RatChart X 3) (hden0 : eval 0 ch.den ≠ 0)
    (φ : MvPolynomial (Fin 2) k) (hφ0 : eval 0 φ = 0)
    (hYiff : ∀ u : Fin 3 → k, eval u ch.den ≠ 0 → (ch.pt u ∈ Y ↔ u 2 + eval ![u 0, u 1] φ = 0)) :
    IsPrimeDivisor X Y := by
  classical
  have hφ00 : eval ![(0 : k), 0] φ = 0 := by
    have h0eq : (![(0 : k), 0] : Fin 2 → k) = 0 := funext fun l => by fin_cases l <;> simp
    rw [h0eq]; exact hφ0
  have h0Y : ch.pt 0 ∈ Y := (hYiff 0 hden0).mpr (by simp [hφ00])
  have h0U : ch.pt 0 ∈ ch.U := ch.bwd 0 hden0
  let sub2 : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
    aeval ![MvPolynomial.X 0, MvPolynomial.X 1, -φ]
  have hD2 : sub2 ch.den ≠ 0 := fun h0 => hden0 (by
    have : eval (0 : Fin 2 → k) (sub2 ch.den) = eval 0 ch.den := by
      dsimp only [sub2]; rw [eval_aeval_eq]
      refine congrArg (fun f => eval f ch.den) (funext fun l => ?_)
      have h0' : constantCoeff φ = 0 := by simpa using hφ0
      fin_cases l <;> simp [h0']
    rw [← this, h0, map_zero])
  have hssub : Y ⊂ X := by
    refine ssubset_iff_subset_ne.mpr ⟨hYX, fun heq => ?_⟩
    let lineD : MvPolynomial (Fin 1) k := aeval (![0, 0, MvPolynomial.X 0] : Fin 3 → MvPolynomial (Fin 1) k) (ch.den * MvPolynomial.X 2)
    have hline_ne : lineD ≠ 0 := by
      have hd1 : aeval (![0, 0, MvPolynomial.X 0] : Fin 3 → MvPolynomial (Fin 1) k) ch.den ≠ 0 :=
        fun h0 => hden0 (by
          have : eval (0 : Fin 1 → k) (aeval ![0, 0, MvPolynomial.X 0] ch.den) = eval 0 ch.den := by
            rw [eval_aeval_eq]
            exact congrArg (fun f => eval f ch.den) (funext fun l => by fin_cases l <;> simp)
          rw [← this, h0, map_zero])
      have hx1 : aeval (![0, 0, MvPolynomial.X 0] : Fin 3 → MvPolynomial (Fin 1) k)
          (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) k) ≠ 0 := by
        rw [aeval_X]; exact MvPolynomial.X_ne_zero (0 : Fin 1)
      change aeval (![0, 0, MvPolynomial.X 0] : Fin 3 → MvPolynomial (Fin 1) k)
        (ch.den * MvPolynomial.X 2) ≠ 0
      rw [map_mul]; exact mul_ne_zero hd1 hx1
    have : Infinite k := infinite_of_charZero k
    rcases exists_eval_ne_zero (k := k) hline_ne with ⟨t, ht⟩
    have hdt : eval ![0, 0, t 0] ch.den ≠ 0 ∧ t 0 ≠ 0 := by
      simp only [lineD, map_mul, eval_aeval_eq] at ht
      have h1 := left_ne_zero_of_mul ht
      have h2 := right_ne_zero_of_mul ht
      have heq1 : eval t (aeval (![0, 0, MvPolynomial.X 0] : Fin 3 → MvPolynomial (Fin 1) k) ch.den) =
          eval ![0, 0, t 0] ch.den := by
        rw [eval_aeval_eq]
        exact congrArg (fun f => eval f ch.den) (funext fun l => by fin_cases l <;> simp)
      rw [← eval_aeval_eq, heq1] at h1
      exact ⟨h1, by simpa using h2⟩
    have hmemX : ch.pt ![0, 0, t 0] ∈ Y := heq.symm ▸ ch.hU.1 (ch.bwd _ hdt.1)
    have h0 := (hYiff ![0, 0, t 0] hdt.1).mp hmemX
    exact hdt.2 (by simpa [hφ00] using h0)
  refine ⟨hYc, hYi, hssub, fun W hWc hWi hYW hWX => ?_⟩
  by_cases hWY : W ⊆ Y
  · exact Or.inl (Subset.antisymm hWY hYW)
  · refine Or.inr (Subset.antisymm hWX ?_)
    rcases Set.not_subset.mp hWY with ⟨w₁, hw₁W, hw₁Y⟩
    have hWU_open : IsRelOpen W (W ∩ ch.U) := isRelOpen_restrict hWX ch.hU
    have hWY_open : IsRelOpen W (W \ Y) := isRelOpen_diff W hYc
    have hW_out : ((W ∩ ch.U) ∩ (W \ Y)).Nonempty :=
      relOpen_inter_nonempty hWi hWU_open hWY_open ⟨ch.pt 0, hYW h0Y, h0U⟩ ⟨w₁, hw₁W, hw₁Y⟩
    rcases hWc with ⟨SW, hSW, rfl⟩
    suffices hUsub : ch.U ⊆ projZeroLocus SW by
      have := projClosure_relOpen_eq hXc hXi ch.hU ⟨ch.pt 0, h0U⟩
      rw [← this]; exact projClosure_minimal hUsub ⟨SW, hSW, rfl⟩
    intro z hzU P hPSW
    rcases hSW P hPSW with ⟨e, hPe⟩
    rcases ch.fwd z hzU with ⟨uz, hduz, rfl⟩
    let Φ : Fin (n + 1) → MvPolynomial (Fin 3) k :=
      fun j => ch.num j * ∏ j' ∈ Finset.univ.erase j, ch.qden j'
    let A : MvPolynomial (Fin 3) k := aeval Φ P
    have hA_iff : ∀ u : Fin 3 → k, eval u ch.den ≠ 0 →
        (eval u A = 0 ↔ ProjVanishes P (ch.pt u)) := fun u hdu => by
      have hD : (∏ j', eval u (ch.qden j')) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j' _ => ch.qden_ne j' u hdu
      have hΦu : (fun j => eval u (Φ j)) = (∏ j', eval u (ch.qden j')) • ch.ptVec u := by
        ext j; simp only [Φ, map_mul, map_prod, Pi.smul_apply, smul_eq_mul, RatChart.ptVec]
        have hqj := ch.qden_ne j u hdu
        rw [← Finset.mul_prod_erase Finset.univ (fun j' => eval u (ch.qden j')) (Finset.mem_univ j)]
        field_simp
      rw [show eval u A = eval (fun j => eval u (Φ j)) P from eval_aeval_eq u Φ P,
        hΦu, eval_smul_of_isHomogeneous hPe, mul_eq_zero,
        or_iff_right (pow_ne_zero e hD), ← projVanishes_mkProj_iff hPe (ch.ptVec_ne u)]; rfl
    suffices hA0 : A = 0 by
      have h0 : eval uz A = 0 := by rw [hA0, map_zero]
      exact (hA_iff uz hduz).mp h0
    by_contra hAne
    rcases factor_graph_pow φ A hAne with ⟨s, B, hAB, hndvd⟩
    have hnot_van : ∃ u₁ : Fin 3 → k, eval u₁ ch.den ≠ 0 ∧
        u₁ 2 + eval ![u₁ 0, u₁ 1] φ = 0 ∧ eval u₁ B ≠ 0 := by
      by_contra hall; push Not at hall
      exact hndvd (dvd_of_vanish_graph φ hD2 hall)
    rcases hnot_van with ⟨u₁, hdu₁, hgu₁, hBu₁⟩
    -- Build a nonvanishing point of `B` on `W ∩ ch.U` (namely `ch.pt u₁ ∈ Y ⊆ W`), while on
    -- `(W ∩ ch.U) ∩ (W \ Y)` we have `q ≠ 0` and `A = 0`, so `B = 0`.
    -- Express `eval u B` via a regular function on `ch.U` using free coordinates `u l = X (free l) / X i₀`.
    let rfree : Fin 3 → ProjSpace k (n + 1) → k := fun l p =>
      let vp := Classical.choose (exists_rep p); vp.1 (ch.free l) / vp.1 ch.i₀
    have hrfree : ∀ l, IsRegularOn (projZeroLocus SW) (projZeroLocus SW ∩ ch.U) (rfree l) :=
      fun l p hp => by
        rcases ch.fwd p hp.2 with ⟨up, _, hp_eq⟩
        let Wp := (projZeroLocus SW ∩ ch.U) ∩
          {r ∈ projZeroLocus SW | ¬ ProjVanishes (MvPolynomial.X ch.i₀) r}
        refine ⟨Wp, 1, MvPolynomial.X (ch.free l), MvPolynomial.X ch.i₀,
          isRelOpen_inter hWU_open (isRelOpen_nonvanish _ (MvPolynomial.isHomogeneous_X k ch.i₀)),
          ⟨hp, hp.1, fun hv => (one_ne_zero (α := k)) (by
            rw [hp_eq] at hv
            simpa [RatChart.ptVec, ch.num_i₀, ch.qden_i₀] using hv ⟨_, ch.ptVec_ne up⟩ rfl)⟩,
          inter_subset_left, MvPolynomial.isHomogeneous_X k _, MvPolynomial.isHomogeneous_X k _,
          fun r hr vr hvr => ?_⟩
        have hv0 : vr.1 ch.i₀ ≠ 0 := fun h0 =>
          hr.2.2 (hvr ▸ (projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k ch.i₀) vr.2).mpr (by simpa using h0))
        refine ⟨by simpa using hv0, ?_⟩
        dsimp only [rfree]
        set wr := Classical.choose (exists_rep r)
        have hwr : mkProj wr.1 wr.2 = r := Classical.choose_spec (exists_rep r)
        have hvw : mkProj vr.1 vr.2 = mkProj wr.1 wr.2 := hvr.trans hwr.symm
        rcases (mkProj_eq_iff vr.2 wr.2).mp hvw with ⟨c, hc, hcw⟩
        simp [hcw, mul_div_mul_left _ _ hc]
    have hpoly_reg : ∀ R : MvPolynomial (Fin 3) k,
        IsRegularOn (projZeroLocus SW) (projZeroLocus SW ∩ ch.U)
          (fun p => eval (fun l => rfree l p) R) := fun R => by
      induction R using MvPolynomial.induction_on with
      | C a => simpa only [eval_C] using isRegularOn_const _ _ hWU_open a
      | add R₁ R₂ h₁ h₂ => simpa only [map_add] using isRegularOn_add h₁ h₂
      | mul_X R₁ l h₁ => simpa only [map_mul, eval_X] using isRegularOn_mul h₁ (hrfree l)
    have hrfree_pt : ∀ u : Fin 3 → k, (fun l => rfree l (ch.pt u)) = u := fun u => by
      ext l; dsimp only [rfree]
      set wu := Classical.choose (exists_rep (ch.pt u))
      have hwu : mkProj wu.1 wu.2 = ch.pt u := Classical.choose_spec (exists_rep _)
      rcases (mkProj_eq_iff (ch.ptVec_ne u) wu.2).mp hwu.symm with ⟨c, hc, hcw⟩
      simp [hcw, RatChart.ptVec, ch.num_free, ch.qden_free, ch.num_i₀, ch.qden_i₀, hc]
    have hB_zero := eq_on_of_relOpen hWi (hpoly_reg B) (isRegularOn_const _ _ hWU_open 0)
      (isRelOpen_inter hWU_open hWY_open) inter_subset_left hW_out
      (fun p ⟨⟨hpW, hpU⟩, _, hpY⟩ => by
        rcases ch.fwd p hpU with ⟨up, hdup, rfl⟩
        change eval (fun l => rfree l (ch.pt up)) B = 0; rw [hrfree_pt up]
        have hAp : eval up A = 0 := (hA_iff up hdup).mpr (hpW P hPSW)
        have hqp : eval up (MvPolynomial.X 2 + rename (![0, 1] : Fin 2 → Fin 3) φ) ≠ 0 := by
          intro h0; apply hpY; refine (hYiff up hdup).mpr ?_
          have hren : eval up (rename (![0, 1] : Fin 2 → Fin 3) φ) = eval ![up 0, up 1] φ := by
            rw [eval_rename]
            exact congrArg (fun f => eval f φ) (funext fun l => by fin_cases l <;> simp)
          simpa [hren] using h0
        rw [hAB, map_mul, map_pow] at hAp
        exact (mul_eq_zero.mp hAp).resolve_left (pow_ne_zero s hqp))
      (ch.pt u₁) ⟨hYW ((hYiff u₁ hdu₁).mpr hgu₁), ch.bwd u₁ hdu₁⟩
    change eval (fun l => rfree l (ch.pt u₁)) B = 0 at hB_zero; rw [hrfree_pt u₁] at hB_zero; exact hBu₁ hB_zero

/-- Exact vanishing order `1` on `D₁` (graph `u 2 + φ(u 0, u 1) = 0`), transferred to every chart
`D α` by the invertible transition function `t`, and order `0` on all other prime divisors. -/
lemma hasVanishingOrder_graphChart {n : ℕ} {X Y : Set (ProjSpace k (n + 1))}
    (hXi : IsProjIrreducible X) (hYp : IsPrimeDivisor X Y)
    (ch₁ : RatChart X 3) (hden0 : eval 0 ch₁.den ≠ 0)
    (φ : MvPolynomial (Fin 2) k) (hφ0 : eval 0 φ = 0)
    {y₁ : ProjSpace k (n + 1) → k} (_hy₁_reg : IsRegularOn X ch₁.U y₁)
    (hy₁_eq : ∀ u : Fin 3 → k, eval u ch₁.den ≠ 0 → y₁ (ch₁.pt u) = u 2 + eval ![u 0, u 1] φ)
    (hy₁_zero : ∀ z ∈ ch₁.U, z ∈ Y ↔ y₁ z = 0)
    {U : Set (ProjSpace k (n + 1))} (hU : IsRelOpen X U)
    {y t : ProjSpace k (n + 1) → k} (hy_reg : IsRegularOn X U y)
    (hy_zero : ∀ z ∈ U, z ∈ Y ↔ y z = 0)
    (ht_reg : IsRegularOn X (ch₁.U ∩ U) t) (_ht_ne : ∀ z ∈ ch₁.U ∩ U, t z ≠ 0)
    (ht_eq : ∀ z ∈ ch₁.U ∩ U, y₁ z = t z * y z)
    (P : {P : Set (ProjSpace k (n + 1)) // IsPrimeDivisor X P})
    (hPU : (P.1 ∩ U).Nonempty) :
    HasVanishingOrder X P.1 U y (primeDivisor hYp P) := by
  classical
  by_cases hPY : P = ⟨Y, hYp⟩
  · subst hPY
    have hval : primeDivisor hYp ⟨Y, hYp⟩ = 1 := by simp [primeDivisor]
    rw [hval]
    have hmem1 : MemMaxIdealPow X Y 1 U y :=
      ⟨hU, hPU, hy_reg, U, 1, fun _ => y, fun _ => fun _ => 1,
        hU, Subset.rfl, hPU,
        fun _ => ⟨hy_reg, fun z hz => (hy_zero z hz.2).mp hz.1,
          hU, hPU, isRegularOn_const X U hU 1⟩,
        fun z _ => by simp⟩
    refine ⟨hmem1, fun hmem2 => ?_⟩
    -- Multiply `y = ∑ a_j b_j` (with `a_j, b_j ∈ 𝔪_{X, Y}`) by `t` to get `y₁ ∈ 𝔪_{X, Y}^2` on `ch₁.U`.
    rcases hmem2 with ⟨_, _, _, W, s, a, b, hW, hWU, hYW_ne, hab, hyeq⟩
    choose Wb sb ab bb hWb _ hYWb_ne habb hbeq using fun j : Fin s => (hab j).2.2.2.2.2
    have hWinS : ∀ S : Finset (Fin s), IsRelOpen X (W ∩ ⋂ j ∈ S, Wb j) := fun S => by
      induction S using Finset.induction_on with
      | empty =>
        have h0 : W ∩ (⋂ j ∈ (∅ : Finset (Fin s)), Wb j) = W := by simp
        rw [h0]; exact hW
      | @insert j S _ ih =>
        have h1 : W ∩ (⋂ i ∈ insert j S, Wb i) = Wb j ∩ (W ∩ ⋂ i ∈ S, Wb i) := by
          rw [Finset.set_biInter_insert]; ext z; simp only [mem_inter_iff]; tauto
        rw [h1]; exact isRelOpen_inter (hWb j) ih
    have hWin : IsRelOpen X (W ∩ ⋂ j ∈ (Finset.univ : Finset (Fin s)), Wb j) := hWinS Finset.univ
    have hYWin_ne : (Y ∩ (W ∩ ⋂ j ∈ (Finset.univ : Finset (Fin s)), Wb j)).Nonempty := by
      have : ∀ S : Finset (Fin s), (Y ∩ (W ∩ ⋂ j ∈ S, Wb j)).Nonempty := fun S => by
        induction S using Finset.induction_on with
        | empty => simpa using hYW_ne
        | @insert j S _ ih =>
          have ho1 : IsRelOpen Y (Y ∩ Wb j) := isRelOpen_restrict hYp.2.2.1.1 (hWb j)
          have ho2 : IsRelOpen Y (Y ∩ (W ∩ ⋂ i ∈ S, Wb i)) :=
            isRelOpen_restrict hYp.2.2.1.1 (hWinS S)
          rcases relOpen_inter_nonempty hYp.2.1 ho1 ho2 (hYWb_ne j) ih with
            ⟨z, ⟨hzY, hz1⟩, _, hzW, hz2⟩
          exact ⟨z, hzY, hzW, by rw [Finset.set_biInter_insert]; exact ⟨hz1, hz2⟩⟩
      exact this Finset.univ
    let W₀ := ch₁.U ∩ (W ∩ ⋂ j ∈ (Finset.univ : Finset (Fin s)), Wb j)
    have hW₀ : IsRelOpen X W₀ := isRelOpen_inter ch₁.hU hWin
    have h0Y : ch₁.pt 0 ∈ Y ∩ ch₁.U :=
      ⟨(hy₁_zero _ (ch₁.bwd 0 hden0)).mpr (by
        have h00 : eval ![(0 : k), 0] φ = 0 := by
          have he : (![(0 : k), 0] : Fin 2 → k) = 0 := funext fun l => by fin_cases l <;> simp
          rw [he]; exact hφ0
        exact (hy₁_eq 0 hden0).trans (by simp [h00])), ch₁.bwd 0 hden0⟩
    have hYW₀_ne : (Y ∩ W₀).Nonempty := by
      rcases relOpen_inter_nonempty hYp.2.1 (isRelOpen_restrict hYp.2.2.1.1 ch₁.hU)
        (isRelOpen_restrict hYp.2.2.1.1 hWin)
        ⟨ch₁.pt 0, h0Y⟩ hYWin_ne with ⟨z, ⟨hzY, hz1⟩, _, hz2⟩
      exact ⟨z, hzY, hz1, hz2⟩
    rcases hYW₀_ne with ⟨z₀, hz₀Y, hz₀W₀⟩
    rcases ch₁.fwd z₀ hz₀W₀.1 with ⟨u₀, hdu₀, rfl⟩
    have hgu₀ : u₀ 2 + eval ![u₀ 0, u₀ 1] φ = 0 := by
      rw [← hy₁_eq u₀ hdu₀]; exact (hy₁_zero _ hz₀W₀.1).mp hz₀Y
    -- Flatten `y₁ = ∑ j, (t * a j) * b j` where `b j = 0` on `Y ∩ W₀`.
    have hb_van : ∀ j : Fin s, ∀ z ∈ Y ∩ W₀, b j z = 0 := fun j z ⟨hzY, _, _, hzall⟩ => by
      have hzWb : z ∈ Wb j := (by simpa using hzall : ∀ i, z ∈ Wb i) j
      rw [hbeq j z hzWb]
      exact Finset.sum_eq_zero fun i _ => by rw [(habb j i).2.1 z ⟨hzY, hzWb⟩, zero_mul]
    let a' : Fin s → ProjSpace k (n + 1) → k := fun j z => t z * a j z
    have ha'_reg : ∀ j, IsRegularOn X W₀ (a' j) := fun j =>
      isRegularOn_mul
        (isRegularOn_mono ht_reg hW₀ fun z hz => ⟨hz.1, hWU hz.2.1⟩)
        (isRegularOn_mono (hab j).1 hW₀ fun z hz => hz.2.1)
    have hb_reg : ∀ j, IsRegularOn X W₀ (b j) := fun j =>
      isRegularOn_mono (hab j).2.2.2.2.1 hW₀ fun z hz => hz.2.1
    have ha'_van : ∀ j, ∀ z ∈ Y ∩ W₀, a' j z = 0 := fun j z ⟨hzY, hzW₀⟩ => by
      simp only [a', (hab j).2.1 z ⟨hzY, hzW₀.2.1⟩, mul_zero]
    have hy₁_sum : ∀ z ∈ W₀, y₁ z = ∑ j : Fin s, a' j z * b j z := fun z hz => by
      rw [ht_eq z ⟨hz.1, hWU hz.2.1⟩, hyeq z hz.2.1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [a']; ring
    -- Pull back each `a' j` and `b j` to polynomial ratios `Aa j / Ba j`, `Ab j / Bb j` at `u₀`.
    choose Wa Aa Ba hWa huWa hWaSub hBa0 hevA using
      fun j : Fin s => ch₁.pullback_regular (ha'_reg j) hdu₀ hz₀W₀
    choose Wb' Ab Bb hWb' huWb' hWb'Sub hBb0 hevB using
      fun j : Fin s => ch₁.pullback_regular (hb_reg j) hdu₀ hz₀W₀
    -- Helper: extract a single polynomial `R` with `R(u₀) ≠ 0` and `eval u R ≠ 0 → pt u ∈ V`
    have open_to_poly : ∀ {V : Set (ProjSpace k (n + 1))},
        IsRelOpen X V → ch₁.pt u₀ ∈ V →
        ∃ R : MvPolynomial (Fin 3) k, eval u₀ R ≠ 0 ∧
          ∀ u : Fin 3 → k, eval u ch₁.den ≠ 0 → eval u R ≠ 0 → ch₁.pt u ∈ V := by
      rintro _ ⟨_, _, ⟨SV, hSV, rfl⟩, rfl⟩ huV
      have hnf := huV.2
      simp only [projZeroLocus, mem_ofPred_eq, not_forall] at hnf
      rcases hnf with ⟨P, hPSV, hnp⟩
      rcases hSV P hPSV with ⟨e, hPe⟩
      let Φ : Fin (n + 1) → MvPolynomial (Fin 3) k :=
        fun j => ch₁.num j * ∏ j' ∈ Finset.univ.erase j, ch₁.qden j'
      refine ⟨aeval Φ P, ?_, fun u hdu hRu => ⟨ch₁.hU.1 (ch₁.bwd u hdu), fun hS => hRu ?_⟩⟩
      · intro h0; apply hnp
        have hD : (∏ j', eval u₀ (ch₁.qden j')) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j' _ => ch₁.qden_ne j' u₀ hdu₀
        have hΦu : (fun j => eval u₀ (Φ j)) = (∏ j', eval u₀ (ch₁.qden j')) • ch₁.ptVec u₀ := by
          ext j; simp only [Φ, map_mul, map_prod, Pi.smul_apply, smul_eq_mul, RatChart.ptVec]
          have hqj := ch₁.qden_ne j u₀ hdu₀
          rw [← Finset.mul_prod_erase Finset.univ (fun j' => eval u₀ (ch₁.qden j')) (Finset.mem_univ j)]
          field_simp
        rw [eval_aeval_eq, hΦu, eval_smul_of_isHomogeneous hPe, mul_eq_zero] at h0
        exact (projVanishes_mkProj_iff hPe _).mpr (h0.resolve_left (pow_ne_zero e hD))
      · have hΦu : (fun j => eval u (Φ j)) = (∏ j', eval u (ch₁.qden j')) • ch₁.ptVec u := by
          ext j; simp only [Φ, map_mul, map_prod, Pi.smul_apply, smul_eq_mul, RatChart.ptVec]
          have hqj := ch₁.qden_ne j u hdu
          rw [← Finset.mul_prod_erase Finset.univ (fun j' => eval u (ch₁.qden j')) (Finset.mem_univ j)]
          field_simp
        rw [eval_aeval_eq, hΦu, eval_smul_of_isHomogeneous hPe,
          hS P hPSV ⟨_, ch₁.ptVec_ne u⟩ rfl, mul_zero]
    choose Ra hRa0 hRaIn using fun j : Fin s => open_to_poly (hWa j) (huWa j)
    choose Rb hRb0 hRbIn using fun j : Fin s => open_to_poly (hWb' j) (huWb' j)
    rcases open_to_poly hW₀ hz₀W₀ with ⟨R₀, hR₀0, hR₀In⟩
    let Dtot : MvPolynomial (Fin 3) k :=
      ch₁.den * R₀ * (∏ j : Fin s, (Ra j * Rb j * Ba j * Bb j))
    have hDtot0 : eval u₀ Dtot ≠ 0 := by
      simp only [Dtot, map_mul, map_prod]
      refine mul_ne_zero (mul_ne_zero hdu₀ hR₀0) (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hRa0 j) (hRb0 j)) (hBa0 j)) (hBb0 j)
    have hDtot2 : aeval (![MvPolynomial.X 0, MvPolynomial.X 1, -φ] :
        Fin 3 → MvPolynomial (Fin 2) k) Dtot ≠ 0 := fun h0 => hDtot0 (by
      have : eval ![u₀ 0, u₀ 1] (aeval ![MvPolynomial.X 0, MvPolynomial.X 1, -φ] Dtot) =
          eval u₀ Dtot := by
        rw [eval_aeval_eq]
        refine congrArg (fun f => eval f Dtot) (funext fun l => ?_)
        fin_cases l <;> simp
        exact (eq_neg_of_add_eq_zero_left hgu₀).symm
      rw [← this, h0, map_zero])
    let q : MvPolynomial (Fin 3) k := MvPolynomial.X 2 + rename (![0, 1] : Fin 2 → Fin 3) φ
    have hdvdA : ∀ j : Fin s, q ∣ Aa j := fun j =>
      dvd_of_vanish_graph φ hDtot2 fun u hdu hgu => by
        simp only [Dtot, map_mul, map_prod] at hdu
        have hcd : eval u ch₁.den ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hdu)
        have hpr := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hdu) j (Finset.mem_univ j)
        have hraj : eval u (Ra j) ≠ 0 :=
          left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hpr))
        have hptWa : ch₁.pt u ∈ Wa j := hRaIn j u hcd hraj
        rcases hevA j u hcd hptWa with ⟨hbne, hfeq⟩
        have hYpt : ch₁.pt u ∈ Y :=
          (hy₁_zero (ch₁.pt u) (ch₁.bwd u hcd)).mpr ((hy₁_eq u hcd).trans hgu)
        rw [ha'_van j _ ⟨hYpt, (hWaSub j hptWa).2⟩, eq_comm, div_eq_zero_iff] at hfeq
        exact hfeq.resolve_right hbne
    have hdvdB : ∀ j : Fin s, q ∣ Ab j := fun j =>
      dvd_of_vanish_graph φ hDtot2 fun u hdu hgu => by
        simp only [Dtot, map_mul, map_prod] at hdu
        have hcd : eval u ch₁.den ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hdu)
        have hpr := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hdu) j (Finset.mem_univ j)
        have hrbj : eval u (Rb j) ≠ 0 :=
          right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hpr))
        have hptWb : ch₁.pt u ∈ Wb' j := hRbIn j u hcd hrbj
        rcases hevB j u hcd hptWb with ⟨hbne, hfeq⟩
        have hYpt : ch₁.pt u ∈ Y :=
          (hy₁_zero (ch₁.pt u) (ch₁.bwd u hcd)).mpr ((hy₁_eq u hcd).trans hgu)
        rw [hb_van j _ ⟨hYpt, (hWb'Sub j hptWb).2⟩, eq_comm, div_eq_zero_iff] at hfeq
        exact hfeq.resolve_right hbne
    choose Qa hQa using hdvdA
    choose Qb hQb using hdvdB
    let Sden : MvPolynomial (Fin 3) k := ∏ j : Fin s, (Ba j * Bb j)
    let Mnum : MvPolynomial (Fin 3) k :=
      ∑ j : Fin s, Qa j * Qb j * (∏ i ∈ Finset.univ.erase j, (Ba i * Bb i))
    have hpoly_id : Sden * q = q ^ 2 * Mnum := by
      rw [← sub_eq_zero]
      refine @mvpoly_eq_zero_of_open k _ (infinite_of_charZero k) 3 _ Dtot
        (fun h0 => hDtot0 (by rw [h0, map_zero])) fun u hdu => ?_
      simp only [Dtot, map_mul, map_prod] at hdu
      have hcd : eval u ch₁.den ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hdu)
      have hr0 : eval u R₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hdu)
      have hpr := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hdu)
      have hsum := hy₁_sum (ch₁.pt u) (hR₀In u hcd hr0)
      rw [hy₁_eq u hcd] at hsum
      have hqu : eval u q = u 2 + eval ![u 0, u 1] φ := by
        simp only [q, map_add, eval_X, eval_rename]
        exact congrArg (u 2 + ·)
          (congrArg (fun f => eval f φ) (funext fun l => by fin_cases l <;> simp))
      rw [map_sub, sub_eq_zero, map_mul, map_mul, map_pow, hqu]
      nth_rw 1 [hsum]
      simp only [Sden, Mnum, map_sum, map_prod, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := hpr j (Finset.mem_univ j)
      have hraj := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hj))
      have hrbj := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hj))
      rcases hevA j u hcd (hRaIn j u hcd hraj) with ⟨hbaj, hvaj⟩
      rcases hevB j u hcd (hRbIn j u hcd hrbj) with ⟨hbbj, hvbj⟩
      have hpa : eval u (Aa j) = a' j (ch₁.pt u) * eval u (Ba j) := (div_eq_iff hbaj).mp hvaj.symm
      have hpb : eval u (Ab j) = b j (ch₁.pt u) * eval u (Bb j) := (div_eq_iff hbbj).mp hvbj.symm
      have hqa : eval u (Aa j) = eval u q * eval u (Qa j) := by rw [hQa j, map_mul]
      have hqb : eval u (Ab j) = eval u q * eval u (Qb j) := by rw [hQb j, map_mul]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => eval u (Ba i) * eval u (Bb i))
          (Finset.mem_univ j)]
      have h1 : a' j (ch₁.pt u) * eval u (Ba j) = (u 2 + eval ![u 0, u 1] φ) * eval u (Qa j) := by
        rw [← hpa, hqa, hqu]
      have h2 : b j (ch₁.pt u) * eval u (Bb j) = (u 2 + eval ![u 0, u 1] φ) * eval u (Qb j) := by
        rw [← hpb, hqb, hqu]
      set pr := ∏ x ∈ Finset.univ.erase j, eval u (Ba x) * eval u (Bb x)
      have hmul : eval u (Ba j) * eval u (Bb j) * pr * (a' j (ch₁.pt u) * b j (ch₁.pt u)) =
          (a' j (ch₁.pt u) * eval u (Ba j)) * (b j (ch₁.pt u) * eval u (Bb j)) * pr := by ring
      rw [hmul, h1, h2]; dsimp only [pr]; ring
    have hq_ne : q ≠ 0 := fun h0 => by
      have : eval ![0, 0, (1 : k)] q = 1 := by
        have hφ00 : eval (![0, 0, (1 : k)] ∘ (![0, 1] : Fin 2 → Fin 3)) φ = 0 := by
          have he : (![0, 0, (1 : k)] ∘ (![0, 1] : Fin 2 → Fin 3)) = 0 :=
            funext fun l => by fin_cases l <;> simp
          rw [he]; exact hφ0
        simp [q, eval_rename, hφ00]
      rw [h0, map_zero] at this; exact (one_ne_zero (α := k)) this.symm
    have hS_eq : Sden = q * Mnum := mul_left_cancel₀ hq_ne (by
      calc q * Sden = Sden * q := mul_comm _ _
        _ = q * (q * Mnum) := by rw [hpoly_id]; ring)
    have hqu₀ : eval u₀ q = 0 := by
      simp only [q, map_add, eval_X, eval_rename]
      have he : (u₀ ∘ (![0, 1] : Fin 2 → Fin 3)) = ![u₀ 0, u₀ 1] :=
        funext fun l => by fin_cases l <;> simp
      rw [he]; exact hgu₀
    have hS0 : eval u₀ Sden = 0 := by rw [hS_eq, map_mul, hqu₀, zero_mul]
    have hSne : eval u₀ Sden ≠ 0 := by
      simp only [Sden, map_prod, map_mul]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (hBa0 j) (hBb0 j)
    exact hSne hS0
  · have hPne : P.1 ≠ Y := fun h => hPY (Subtype.ext h)
    have hval : primeDivisor hYp P = 0 := Finsupp.single_eq_of_ne hPY
    rw [hval]
    have _ := hXi
    refine ⟨⟨hU, hPU, hy_reg⟩, fun hmem1 => ?_⟩
    rcases hmem1 with ⟨_, _, _, W, s, a, b, hW, _, hPW_ne, hab, hyeq⟩
    have hy_van_W : ∀ z ∈ P.1 ∩ W, y z = 0 := fun z hz => by
      rw [hyeq z hz.2]
      exact Finset.sum_eq_zero fun j _ => by rw [(hab j).2.1 z hz, zero_mul]
    rcases P.2 with ⟨hPc, hPi, ⟨hPX, _⟩, hPmax⟩
    rcases hYp with ⟨hYc, hYi, ⟨hYX, hXY⟩, _⟩
    have hnot_sub : ¬ (P.1 ∩ U ⊆ Y) := fun hsub => by
      have hcl := projClosure_relOpen_eq hPc hPi (isRelOpen_restrict hPX hU) hPU
      have hPYsub : P.1 ⊆ Y := hcl ▸ projClosure_minimal hsub hYc
      rcases hPmax Y hYc hYi hPYsub hYX with h | h
      · exact hPne h.symm
      · exact hXY (h ▸ Subset.rfl)
    rcases Set.not_subset.mp hnot_sub with ⟨z₁, ⟨hz₁P, hz₁U⟩, hz₁Y⟩
    have hyz₁ : y z₁ ≠ 0 := fun h0 => hz₁Y ((hy_zero z₁ hz₁U).mpr h0)
    have hy_ne_open : IsRelOpen P.1 (P.1 ∩ {z ∈ U | y z ≠ 0}) :=
      isRelOpen_restrict hPX (isRelOpen_regular_ne_zero hy_reg)
    rcases relOpen_inter_nonempty hPi (isRelOpen_restrict hPX hW) hy_ne_open
      hPW_ne ⟨z₁, hz₁P, hz₁U, hyz₁⟩ with ⟨z₂, hz₂PW, _, _, hyz₂⟩
    exact hyz₂ (hy_van_W z₂ hz₂PW)

/-- Any `(X, V, W, base, m)` admitting a pairwise compatible `DivChart` atlas containing the
distinguished `x_1 = 1` chart and a separating point `q_diff ∈ V \ W` has `IsPrimeDivisor X V` and
`¬ IsUnmovable X V hVp`. -/
lemma prime_and_not_unmovable_of_atlas {n : ℕ} {X V W : Set (ProjSpace k (n + 1))}
    {base : ProjSpace k (n + 1) → ProjSpace k 4} {m : ℕ}
    (hXc : IsProjClosed X) (hXi : IsProjIrreducible X) (hbase : IsRegularMap X univ base)
    (hgen_ne : (X ∩ base ⁻¹' Ugen m).Nonempty)
    (hVc : IsProjClosed V) (hVi : IsProjIrreducible V) (hVX : V ⊆ X)
    (hWc : IsProjClosed W) (hWi : IsProjIrreducible W) (hWX : W ⊆ X)
    {ι : Type} (D : ι → DivChart X V W base m)
    (hcov : ∀ x ∈ X, ∃ α : ι, x ∈ (D α).ch.U)
    (hcompat : ∀ α β : ι, TransCompat X base m (D α) (D β))
    (α₁ : ι) (hden0 : eval 0 (D α₁).ch.den ≠ 0)
    (hv₁ : ∀ u : Fin 3 → k, eval u (D α₁).ch.den ≠ 0 →
      (D α₁).v ((D α₁).ch.pt u) = u 2 + u 0 * u 1)
    (hw₁ : ∀ u : Fin 3 → k, eval u (D α₁).ch.den ≠ 0 →
      (D α₁).w ((D α₁).ch.pt u) = u 2 + u 0 * u 1 + (u 0) ^ 2)
    (hsep : ∃ q ∈ V, q ∉ W) :
    ∃ hVp : IsPrimeDivisor X V, ¬ IsUnmovable X V hVp := by
  let φV : MvPolynomial (Fin 2) k := MvPolynomial.X 0 * MvPolynomial.X 1
  let φW : MvPolynomial (Fin 2) k := MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2
  have hVp : IsPrimeDivisor X V :=
    isPrimeDivisor_of_graphChart hXc hXi hVc hVi hVX (D α₁).ch hden0 φV (by simp [φV])
      fun u hdu => ((D α₁).v_zero ((D α₁).ch.pt u) ((D α₁).ch.bwd u hdu)).trans
        (by rw [hv₁ u hdu]; simp [φV])
  have hWp : IsPrimeDivisor X W :=
    isPrimeDivisor_of_graphChart hXc hXi hWc hWi hWX (D α₁).ch hden0 φW (by simp [φW])
      fun u hdu => ((D α₁).w_zero ((D α₁).ch.pt u) ((D α₁).ch.bwd u hdu)).trans (by
        have hpw : eval ![u 0, u 1] φW = u 0 * u 1 + u 0 ^ 2 := by simp [φW]
        rw [hw₁ u hdu, hpw, add_assoc])
  refine ⟨hVp, fun hunm => ?_⟩
  classical
  let idx : ProjSpace k (n + 1) → ι := fun x =>
    if hx : x ∈ X then Classical.choose (hcov x hx) else α₁
  have hidx : ∀ x ∈ X, x ∈ (D (idx x)).ch.U := fun x hx => by
    simp only [idx, dif_pos hx]; exact Classical.choose_spec (hcov x hx)
  choose tfn htfn_reg htfn_ne htfn_er using hcompat
  have htfn_vw : ∀ α β,
      (∀ z ∈ (D α).ch.U ∩ (D β).ch.U, (D α).v z = tfn α β z * (D β).v z) ∧
      (∀ z ∈ (D α).ch.U ∩ (D β).ch.U, (D α).w z = tfn α β z * (D β).w z) :=
    fun α β => transCompat_eq_vw hXi hbase hgen_ne (htfn_reg α β) (htfn_er α β)
  have hne_v : ∀ α, ∃ z ∈ (D α).ch.U, (D α).v z ≠ 0 := fun α => by
    rcases Set.exists_of_ssubset hVp.2.2.1 with ⟨z₀, hz₀X, hz₀V⟩
    rcases @exists_eval_ne_zero k _ (infinite_of_charZero k) _ _ (D α).ch.den_ne with ⟨u, hdu⟩
    rcases relOpen_inter_nonempty hXi (D α).ch.hU (isRelOpen_diff X hVc)
      ⟨_, (D α).ch.bwd u hdu⟩ ⟨z₀, hz₀X, hz₀V⟩ with ⟨z, hzU, _, hnzV⟩
    exact ⟨z, hzU, fun h0 => hnzV (((D α).v_zero z hzU).mpr h0)⟩
  have hne_w : ∀ α, ∃ z ∈ (D α).ch.U, (D α).w z ≠ 0 := fun α => by
    rcases Set.exists_of_ssubset hWp.2.2.1 with ⟨z₀, hz₀X, hz₀W⟩
    rcases @exists_eval_ne_zero k _ (infinite_of_charZero k) _ _ (D α).ch.den_ne with ⟨u, hdu⟩
    rcases relOpen_inter_nonempty hXi (D α).ch.hU (isRelOpen_diff X hWc)
      ⟨_, (D α).ch.bwd u hdu⟩ ⟨z₀, hz₀X, hz₀W⟩ with ⟨z, hzU, _, hnzW⟩
    exact ⟨z, hzU, fun h0 => hnzW (((D α).w_zero z hzU).mpr h0)⟩
  let cV : CartierRep X (primeDivisor hVp) :=
    { U := fun x => (D (idx x)).ch.U
      f := fun x => (D (idx x)).v
      trans := fun x y => tfn (idx x) (idx y)
      open_U := fun x hx => ⟨(D (idx x)).ch.hU, hidx x hx⟩
      reg_f := fun x _ => ⟨(D (idx x)).reg_v, hne_v (idx x)⟩
      reg_trans := fun x _ y _ =>
        ⟨htfn_reg _ _, htfn_ne _ _, (htfn_vw (idx x) (idx y)).1⟩
      order_eq := fun P x _ hPU =>
        hasVanishingOrder_graphChart hXi hVp (D α₁).ch hden0 φV (by simp [φV])
          (D α₁).reg_v (fun u hdu => by rw [hv₁ u hdu]; simp [φV]) (D α₁).v_zero
          (D (idx x)).ch.hU (D (idx x)).reg_v (D (idx x)).v_zero
          (htfn_reg α₁ (idx x)) (htfn_ne α₁ (idx x)) (htfn_vw α₁ (idx x)).1 P hPU }
  let cW : CartierRep X (primeDivisor hWp) :=
    { U := fun x => (D (idx x)).ch.U
      f := fun x => (D (idx x)).w
      trans := fun x y => tfn (idx x) (idx y)
      open_U := fun x hx => ⟨(D (idx x)).ch.hU, hidx x hx⟩
      reg_f := fun x _ => ⟨(D (idx x)).reg_w, hne_w (idx x)⟩
      reg_trans := fun x _ y _ =>
        ⟨htfn_reg _ _, htfn_ne _ _, (htfn_vw (idx x) (idx y)).2⟩
      order_eq := fun P x _ hPU =>
        hasVanishingOrder_graphChart hXi hWp (D α₁).ch hden0 φW (by simp [φW])
          (D α₁).reg_w (fun u hdu => by
            have hpw : eval ![u 0, u 1] φW = u 0 * u 1 + u 0 ^ 2 := by simp [φW]
            rw [hw₁ u hdu, hpw, add_assoc]) (D α₁).w_zero
          (D (idx x)).ch.hU (D (idx x)).reg_w (D (idx x)).w_zero
          (htfn_reg α₁ (idx x)) (htfn_ne α₁ (idx x)) (htfn_vw α₁ (idx x)).2 P hPU }
  have hnum : IsNumericallyEquivalent X (primeDivisor hWp) (primeDivisor hVp) :=
    ⟨cW, cV, fun _ _ _ _ _ _ =>
      ⟨fun ⟨s, ord, h1, h2, h3, h4⟩ =>
        ⟨⟨s.V, s.num, s.den, s.local_spec, s.compat⟩, ord, h1, h2, h3, h4⟩,
       fun ⟨s, ord, h1, h2, h3, h4⟩ =>
        ⟨⟨s.V, s.num, s.den, s.local_spec, s.compat⟩, ord, h1, h2, h3, h4⟩⟩⟩
  have heq := hunm (primeDivisor hWp) hnum
  have hVW : W = V := by
    have h1 : primeDivisor hWp ⟨W, hWp⟩ = primeDivisor hVp ⟨W, hWp⟩ := congrFun (congrArg DFunLike.coe heq) ⟨W, hWp⟩
    simp only [primeDivisor, Finsupp.single_eq_same] at h1
    by_contra hne
    have hne' : (⟨W, hWp⟩ : {P // IsPrimeDivisor X P}) ≠ ⟨V, hVp⟩ := fun h => hne (congrArg Subtype.val h)
    rw [Finsupp.single_eq_of_ne hne'] at h1
    exact (one_ne_zero (α := ℕ)) h1
  rcases hsep with ⟨q, hqV, hqW⟩
  rw [← hVW] at hqV; exact hqW hqV


noncomputable def RatChart.evalPoly {n d : ℕ} {S : Set (ProjSpace k (n + 1))}
    (ch : RatChart S d) (R : MvPolynomial (Fin d) k) (p : ProjSpace k (n + 1)) : k :=
  let vp := Classical.choose (exists_rep p)
  eval (fun l => vp.1 (ch.free l) / vp.1 ch.i₀) R

lemma RatChart.evalPoly_pt {n d : ℕ} {S : Set (ProjSpace k (n + 1))}
    (ch : RatChart S d) (R : MvPolynomial (Fin d) k) (u : Fin d → k) :
    ch.evalPoly R (ch.pt u) = eval u R := by
  unfold RatChart.evalPoly
  set wu := Classical.choose (exists_rep (ch.pt u))
  have hwu : mkProj wu.1 wu.2 = ch.pt u := Classical.choose_spec (exists_rep _)
  rcases (mkProj_eq_iff (ch.ptVec_ne u) wu.2).mp hwu.symm with ⟨c, hc, hcw⟩
  refine congrArg (fun f => eval f R) (funext fun l => ?_)
  simp [hcw, RatChart.ptVec, ch.num_free, ch.qden_free, ch.num_i₀, ch.qden_i₀, hc]

lemma RatChart.isRegularOn_evalPoly {n d : ℕ} {S : Set (ProjSpace k (n + 1))}
    (ch : RatChart S d) (R : MvPolynomial (Fin d) k) :
    IsRegularOn S ch.U (ch.evalPoly R) := by
  have hcoord : ∀ l : Fin d, IsRegularOn S ch.U (ch.evalPoly (MvPolynomial.X l)) :=
    fun l p hp => by
      rcases ch.fwd p hp with ⟨up, _, hpeq⟩
      refine ⟨ch.U ∩ {r ∈ S | ¬ ProjVanishes (MvPolynomial.X ch.i₀) r},
        1, MvPolynomial.X (ch.free l), MvPolynomial.X ch.i₀,
        isRelOpen_inter ch.hU (isRelOpen_nonvanish S (MvPolynomial.isHomogeneous_X k ch.i₀)),
        ⟨hp, ch.hU.1 hp, fun hv => (one_ne_zero (α := k)) (by
          rw [hpeq] at hv
          simpa [RatChart.ptVec, ch.num_i₀, ch.qden_i₀] using hv ⟨_, ch.ptVec_ne up⟩ rfl)⟩,
        inter_subset_left, MvPolynomial.isHomogeneous_X k _, MvPolynomial.isHomogeneous_X k _,
        fun r hr vr hvr => ?_⟩
      have hv0 : vr.1 ch.i₀ ≠ 0 := fun h0 =>
        hr.2.2 (hvr ▸ (projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k ch.i₀) vr.2).mpr
          (by simpa using h0))
      refine ⟨by simpa using hv0, ?_⟩
      simp only [eval_X, RatChart.evalPoly]
      set wr := Classical.choose (exists_rep r)
      have hwr : mkProj wr.1 wr.2 = r := Classical.choose_spec (exists_rep r)
      have hvw : mkProj vr.1 vr.2 = mkProj wr.1 wr.2 := hvr.trans hwr.symm
      rcases (mkProj_eq_iff vr.2 wr.2).mp hvw with ⟨c, hc, hcw⟩
      simp [hcw, mul_div_mul_left _ _ hc]
  induction R using MvPolynomial.induction_on with
  | C a =>
    exact isRegularOn_congr (isRegularOn_const S ch.U ch.hU a)
      fun _ _ => by simp [RatChart.evalPoly]
  | add R₁ R₂ h₁ h₂ =>
    exact isRegularOn_congr (isRegularOn_add h₁ h₂)
      fun _ _ => by simp [RatChart.evalPoly]
  | mul_X R₁ l h₁ =>
    exact isRegularOn_congr (isRegularOn_mul h₁ (hcoord l))
      fun _ _ => by simp [RatChart.evalPoly]

lemma transCompat_of_subset_Ugen {n : ℕ} {X V W : Set (ProjSpace k (n + 1))}
    {base : ProjSpace k (n + 1) → ProjSpace k 4} {m : ℕ}
    {D₁ D₂ : DivChart X V W base m}
    (hsub : D₁.ch.U ∩ D₂.ch.U ⊆ base ⁻¹' Ugen m) :
    TransCompat X base m D₁ D₂ := by
  have hU : IsRelOpen X (D₁.ch.U ∩ D₂.ch.U) := isRelOpen_inter D₁.ch.hU D₂.ch.hU
  have he1 : IsRegularOn X (D₁.ch.U ∩ D₂.ch.U) D₁.er :=
    isRegularOn_mono D₁.reg_er hU fun z hz => ⟨hz.1, hsub hz⟩
  have he2 : IsRegularOn X (D₁.ch.U ∩ D₂.ch.U) D₂.er :=
    isRegularOn_mono D₂.reg_er hU fun z hz => ⟨hz.2, hsub hz⟩
  exact ⟨fun z => D₂.er z / D₁.er z,
    isRegularOn_div he2 he1 (fun z hz => D₁.er_ne z ⟨hz.1, hsub hz⟩),
    fun z hz => div_ne_zero (D₂.er_ne z ⟨hz.2, hsub hz⟩) (D₁.er_ne z ⟨hz.1, hsub hz⟩),
    fun z ⟨hz, hzg⟩ => (mul_div_cancel₀ _ (D₁.er_ne z ⟨hz.1, hzg⟩)).symm⟩

end Divisors

section Tower

variable {k : Type*} [Field k] [CharZero k]

/-! ### Section 5: Explicit infinite two-step point-and-line blow-up tower over `ℙ^3` -/

abbrev stepDim (n r : ℕ) : ℕ := (n + 1) * r + n

lemma stepDim_succ (n r : ℕ) : stepDim n r + 1 = (n + 1) * (r + 1) := rfl

abbrev sIdx {n r : ℕ} (i : Fin (n + 1)) (c : Fin (r + 1)) : Fin (stepDim n r + 1) :=
  finProdFinEquiv (i, c)

lemma sIdx_inj {n r : ℕ} {i₁ i₂ : Fin (n + 1)} {c₁ c₂ : Fin (r + 1)}
    (h : sIdx i₁ c₁ = sIdx i₂ c₂) : i₁ = i₂ ∧ c₁ = c₂ :=
  Prod.mk.inj (finProdFinEquiv.injective h)

lemma mem_projClosure_of_curve {N : ℕ} {A : Set (ProjSpace k N)} {v : Fin N → k} (hv : v ≠ 0)
    (Γ : Fin N → MvPolynomial (Fin 1) k) (D : MvPolynomial (Fin 1) k) (hD : D ≠ 0)
    (h0 : ∀ i, eval 0 (Γ i) = v i)
    (hmem : ∀ t : k, eval ![t] D ≠ 0 →
      ∃ hne : (fun i => eval ![t] (Γ i)) ≠ 0, mkProj (fun i => eval ![t] (Γ i)) hne ∈ A) :
    mkProj v hv ∈ projClosure A := by
  rw [mem_projClosure_iff]
  intro e P hPe hPA
  rw [projVanishes_mkProj_iff hPe hv]
  have hPΓ : aeval Γ P = 0 :=
    @mvpoly_eq_zero_of_open k _ (infinite_of_charZero k) 1 _ D hD fun u hdu => by
      have hu : u = ![u 0] := funext fun i => by fin_cases i; rfl
      rw [hu] at hdu ⊢
      rcases hmem (u 0) hdu with ⟨hne, hA⟩
      rw [eval_aeval_eq]
      exact (projVanishes_mkProj_iff hPe hne).mp (hPA _ hA)
  have hev0 : eval (0 : Fin 1 → k) (aeval Γ P) = eval v P := by
    rw [eval_aeval_eq]; exact congrArg (fun f => eval f P) (funext h0)
  rw [← hev0, hPΓ, map_zero]

/-- Extend a `RatChart X 3` across a Segre-graph blow-up away from `Z` on the `c₀`-th chart. -/
noncomputable def extendRatChart {n r : ℕ}
    {X : Set (ProjSpace k (n + 1))} {X' : Set (ProjSpace k (stepDim n r + 1))}
    (ch : RatChart X 3) (U' : Set (ProjSpace k (stepDim n r + 1))) (hU' : IsRelOpen X' U')
    (c₀ : Fin (r + 1)) (hp : Fin (r + 1) → MvPolynomial (Fin 3) k) (hhp₀ : hp c₀ ≠ 0)
    (hbwd : ∀ u : Fin 3 → k, eval u (ch.den * hp c₀) ≠ 0 →
      mkProj (fun idx : Fin (stepDim n r + 1) =>
        let p := finProdFinEquiv.symm idx
        eval u (if p.2 = c₀ then ch.num p.1 else ch.num p.1 * hp p.2) /
          eval u (if p.2 = c₀ then ch.qden p.1 else ch.qden p.1 * hp c₀))
        (fun h0 => (one_ne_zero (α := k)) (by
          simpa [ch.num_i₀, ch.qden_i₀] using congrFun h0 (sIdx ch.i₀ c₀))) ∈ U')
    (hfwd : ∀ z ∈ U', ∃ u : Fin 3 → k, eval u (ch.den * hp c₀) ≠ 0 ∧
      z = mkProj (fun idx : Fin (stepDim n r + 1) =>
        let p := finProdFinEquiv.symm idx
        eval u (if p.2 = c₀ then ch.num p.1 else ch.num p.1 * hp p.2) /
          eval u (if p.2 = c₀ then ch.qden p.1 else ch.qden p.1 * hp c₀))
        (fun h0 => (one_ne_zero (α := k)) (by
          simpa [ch.num_i₀, ch.qden_i₀] using congrFun h0 (sIdx ch.i₀ c₀)))) :
    RatChart X' 3 where
  U := U'
  hU := hU'
  i₀ := sIdx ch.i₀ c₀
  free l := sIdx (ch.free l) c₀
  free_inj _ _ h := ch.free_inj (sIdx_inj h).1
  free_ne l h := ch.free_ne l (sIdx_inj h).1
  den := ch.den * hp c₀
  den_ne := mul_ne_zero ch.den_ne hhp₀
  num idx :=
    let p := finProdFinEquiv.symm idx
    if p.2 = c₀ then ch.num p.1 else ch.num p.1 * hp p.2
  qden idx :=
    let p := finProdFinEquiv.symm idx
    if p.2 = c₀ then ch.qden p.1 else ch.qden p.1 * hp c₀
  num_i₀ := by simp [sIdx, ch.num_i₀]
  qden_i₀ := by simp [sIdx, ch.qden_i₀]
  num_free l := by simp [sIdx, ch.num_free l]
  qden_free l := by simp [sIdx, ch.qden_free l]
  qden_ne idx u hdu := by
    rw [map_mul] at hdu
    have hd := left_ne_zero_of_mul hdu
    have hc := right_ne_zero_of_mul hdu
    dsimp only; split_ifs
    · exact ch.qden_ne _ u hd
    · rw [map_mul]; exact mul_ne_zero (ch.qden_ne _ u hd) hc
  bwd := hbwd
  fwd := hfwd

lemma extendRatChart_pt_eq_segre {n r : ℕ}
    {X : Set (ProjSpace k (n + 1))} {X' : Set (ProjSpace k (stepDim n r + 1))}
    (ch : RatChart X 3) (U' : Set (ProjSpace k (stepDim n r + 1))) (hU' : IsRelOpen X' U')
    (c₀ : Fin (r + 1)) (hp : Fin (r + 1) → MvPolynomial (Fin 3) k) (hhp₀ : hp c₀ ≠ 0)
    (hbwd) (hfwd) {u : Fin 3 → k} (hdu : eval u (ch.den * hp c₀) ≠ 0) :
    let ch' := extendRatChart ch U' hU' c₀ hp hhp₀ hbwd hfwd
    ∃ hy : (fun c => eval u (hp c)) ≠ 0,
      ch'.pt u = segre (ch.pt u) (mkProj (fun c => eval u (hp c)) hy) := by
  rw [map_mul] at hdu
  have hc : eval u (hp c₀) ≠ 0 := right_ne_zero_of_mul hdu
  have hy : (fun c => eval u (hp c)) ≠ 0 := fun h0 => hc (congrFun h0 c₀)
  refine ⟨hy, (mkProj_eq_iff _ _).mpr ⟨eval u (hp c₀), hc, ?_⟩⟩
  ext idx; simp only [RatChart.ptVec, extendRatChart, Pi.smul_apply, smul_eq_mul, segreVec]
  split_ifs with h
  · rw [h]; ring
  · rw [map_mul, map_mul]; field_simp [hc]

/-- Linear blow-up forms `H_m(x) = (x_0, x_1, x_3 - c_m x_2)` for the even step `2m → 2m + 1`. -/
def Hvec (m : ℕ) (x : Fin 4 → k) : Fin 3 → k :=
  ![x 0, x 1, x 3 - cVal m * x 2]

omit [CharZero k] in
lemma Hvec_smul (m : ℕ) (c : k) (x : Fin 4 → k) : Hvec m (c • x) = c • Hvec m x := by
  ext b; fin_cases b <;> simp [Hvec]; ring

lemma Hvec_eq_zero_iff (m : ℕ) {x : Fin 4 → k} (hx : x ≠ 0) :
    Hvec m x = 0 ↔ mkProj x hx = basePt m := by
  constructor
  · intro h
    have h0 : x 0 = 0 := congrFun h 0
    have h1 : x 1 = 0 := congrFun h 1
    have h2 : x 3 = cVal m * x 2 := sub_eq_zero.mp (congrFun h 2)
    have hx2 : x 2 ≠ 0 := fun hz => hx (by ext a; fin_cases a <;> simp [h0, h1, h2, hz])
    refine (mkProj_eq_iff hx (basePtVec_ne m)).mpr ⟨(x 2)⁻¹, inv_ne_zero hx2, ?_⟩
    ext a; fin_cases a <;> simp [basePtVec, h0, h1, h2, inv_mul_cancel₀ hx2]
    field_simp [hx2]
  · intro h
    rcases (mkProj_eq_iff (basePtVec_ne m) hx).mp h.symm with ⟨c, _, rfl⟩
    rw [Hvec_smul]; ext b; fin_cases b <;> simp [Hvec, basePtVec]

/-- Bilinear blow-up forms `G_m(x, y) = (x_0 y_0, x_1 y_1, (x_3 - c_m x_2) y_2, x_2 (y_0 + c_m y_1))`
for the odd step `2m + 1 → 2m + 2`. -/
def Gvec (m : ℕ) (x : Fin 4 → k) (y : Fin 3 → k) : Fin 4 → k :=
  ![x 0 * y 0, x 1 * y 1, (x 3 - cVal m * x 2) * y 2, x 2 * (y 0 + cVal m * y 1)]

omit [CharZero k] in
lemma Gvec_smul (m : ℕ) (cx cy : k) (x : Fin 4 → k) (y : Fin 3 → k) :
    Gvec m (cx • x) (cy • y) = (cx * cy) • Gvec m x y := by
  ext c; fin_cases c <;> simp [Gvec] <;> ring

lemma Gvec_eq_zero_iff (m : ℕ) {x : Fin 4 → k} (hx : x ≠ 0) {y : Fin 3 → k} (hy : y ≠ 0)
    (hrel : ∀ a b : Fin 3, y a * Hvec m x b = y b * Hvec m x a) :
    Gvec m x y = 0 ↔ mkProj x hx = basePt m ∧ y 0 + cVal m * y 1 = 0 := by
  constructor
  · intro h
    have hh0 : Hvec m x = 0 := by
      by_contra hne
      rcases Function.ne_iff.mp hne with ⟨b₀, hb₀⟩
      rcases Function.ne_iff.mp hy with ⟨a₀, ha₀⟩
      have hya : y b₀ ≠ 0 := fun hz => by
        have := hrel a₀ b₀; rw [hz, zero_mul] at this
        exact mul_ne_zero ha₀ hb₀ this
      have hc : Gvec m x y b₀.castSucc = Hvec m x b₀ * y b₀ := by
        fin_cases b₀ <;> simp [Gvec, Hvec]
      exact mul_ne_zero hb₀ hya (hc ▸ congrFun h b₀.castSucc)
    have hbp : mkProj x hx = basePt m := (Hvec_eq_zero_iff m hx).mp hh0
    have hx2 : x 2 ≠ 0 := by
      rcases (mkProj_eq_iff (basePtVec_ne m) hx).mp hbp.symm with ⟨c, hc, hcx⟩
      have := congrFun hcx 2; simp [basePtVec] at this; rw [this]; exact hc
    have h3 : x 2 * (y 0 + cVal m * y 1) = 0 := congrFun h 3
    exact ⟨hbp, (mul_eq_zero.mp h3).resolve_left hx2⟩
  · rintro ⟨hbp, hlin⟩
    have hh0 : Hvec m x = 0 := (Hvec_eq_zero_iff m hx).mpr hbp
    have h0 : x 0 = 0 := congrFun hh0 0
    have h1 : x 1 = 0 := congrFun hh0 1
    have h2 : x 3 - cVal m * x 2 = 0 := congrFun hh0 2
    ext c; fin_cases c <;> simp [Gvec, h0, h1, h2, hlin]

/-- Inductive state at even level `2m` of the blow-up tower over `ℙ^3(k)`. -/
def Uline (m : ℕ) : Set (ProjSpace k 4) :=
  {x ∈ (univ : Set (ProjSpace k 4)) | ¬ ProjVanishes (MvPolynomial.X 2) x ∧
    ∀ l < m, ¬ ProjVanishes (MvPolynomial.X 3 - C (cVal l) * MvPolynomial.X 2) x}

lemma Uline_subset_Ugen (m : ℕ) : Uline (k := k) m ⊆ Ugen m := fun _ ⟨_, hx2, hxl⟩ =>
  mem_Ugen.mpr ⟨hx2, fun l hl heq => hxl l hl (by
    rw [heq]
    have hh : (MvPolynomial.X 3 - C (cVal (k := k) l) * MvPolynomial.X 2 :
        MvPolynomial (Fin 4) k).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X k (3 : Fin 4)).sub
        (by convert (isHomogeneous_C (Fin 4) (cVal (k := k) l)).mul
              (MvPolynomial.isHomogeneous_X k (2 : Fin 4)) using 1)
    exact (projVanishes_mkProj_iff hh (basePtVec_ne l)).mpr (by simp [basePtVec]))⟩

structure EvenState (k : Type*) [Field k] [CharZero k] (m : ℕ) where
  n : ℕ
  hn : 3 ≤ n
  X : Set (ProjSpace k (n + 1))
  V : Set (ProjSpace k (n + 1))
  W : Set (ProjSpace k (n + 1))
  base : ProjSpace k (n + 1) → ProjSpace k 4
  K : ℕ
  bIdx : Fin 4 → Fin (K + 1) → Fin (n + 1)
  ix : Fin 4 → Fin (n + 1)
  ix_inj : Function.Injective ix
  hXc : IsProjClosed X
  hXi : IsProjIrreducible X
  hbase : IsRegularMap X univ base
  hbase_bIdx : ∀ (v : NonzeroVec k (n + 1)), mkProj v.1 v.2 ∈ X →
    ∃ (x : NonzeroVec k 4) (aux : NonzeroVec k (K + 1)),
      base (mkProj v.1 v.2) = mkProj x.1 x.2 ∧
      ∀ (a : Fin 4) (β : Fin (K + 1)), v.1 (bIdx a β) = x.1 a * aux.1 β
  hVc : IsProjClosed V
  hVi : IsProjIrreducible V
  hVX : V ⊆ X
  hWc : IsProjClosed W
  hWi : IsProjIrreducible W
  hWX : W ⊆ X
  ι : Type
  D : ι → DivChart X V W base m
  hcov : ∀ z ∈ X, ∃ α : ι, z ∈ (D α).ch.U
  hcompat : ∀ α β : ι, TransCompat X base m (D α) (D β)
  α₁ : ι
  hden₁ : eval 0 (D α₁).ch.den ≠ 0
  hbase₁ : ∀ u : Fin 3 → k, eval u (D α₁).ch.den ≠ 0 →
    base ((D α₁).ch.pt u) = mkProj ![u 0, 1, u 1, u 2]
      (fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 1))
  hv₁ : ∀ u : Fin 3 → k, eval u (D α₁).ch.den ≠ 0 →
    (D α₁).v ((D α₁).ch.pt u) = u 2 + u 0 * u 1
  hw₁ : ∀ u : Fin 3 → k, eval u (D α₁).ch.den ≠ 0 →
    (D α₁).w ((D α₁).ch.pt u) = u 2 + u 0 * u 1 + (u 0) ^ 2
  α₂ : ι
  hU₂ : (D α₂).ch.U = X ∩ base ⁻¹' Uline m
  hi₀₂ : (D α₂).ch.i₀ = ix 2
  hfree₂ : (D α₂).ch.free = ![ix 0, ix 1, ix 3]
  hden₂_iff : ∀ u : Fin 3 → k, eval u (D α₂).ch.den ≠ 0 ↔ ∀ l < m, u 2 ≠ cVal l
  hbase₂ : ∀ u : Fin 3 → k, eval u (D α₂).ch.den ≠ 0 →
    base ((D α₂).ch.pt u) = mkProj ![u 0, u 1, 1, u 2]
      (fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 2))
  hv₂ : ∀ u : Fin 3 → k, eval u (D α₂).ch.den ≠ 0 →
    (D α₂).v ((D α₂).ch.pt u) = u 0 + u 1 * u 2
  hw₂ : ∀ u : Fin 3 → k, eval u (D α₂).ch.den ≠ 0 →
    (D α₂).w ((D α₂).ch.pt u) = u 0 + u 1 * u 2 + (u 0) ^ 2
  her₂ : ∀ z ∈ (D α₂).ch.U, (D α₂).er z = 1
  hsep : ∃ q ∈ V, q ∉ W

/-- Equivalent bundle at odd level `2m + 1` together with the two blow-up steps `2m → 2m+1 → 2m+2`. -/
lemma evenState_gen_ne {m : ℕ} (S : EvenState k m) :
    (S.X ∩ S.base ⁻¹' Ugen m).Nonempty := by
  have hd : eval ![0, 0, cVal (k := k) m] (S.D S.α₂).ch.den ≠ 0 :=
    (S.hden₂_iff _).mpr fun l hl h => Nat.ne_of_gt hl (cVal_injective h)
  have hmem := (S.D S.α₂).ch.bwd ![0, 0, cVal m] hd
  rw [S.hU₂] at hmem; exact ⟨_, hmem.1, Uline_subset_Ugen m hmem.2⟩

lemma evenState_smooth {m : ℕ} (S : EvenState k m) : IsSmoothProjVariety S.X 3 :=
  isSmoothProjVariety_of_ratCharts S.hXc S.hXi S.hn
    fun z hz => let ⟨α, hα⟩ := S.hcov z hz; ⟨(S.D α).ch, hα⟩

lemma evenState_prime_not_unmovable {m : ℕ} (S : EvenState k m) :
    ∃ hVp : IsPrimeDivisor S.X S.V, ¬ IsUnmovable S.X S.V hVp :=
  prime_and_not_unmovable_of_atlas S.hXc S.hXi S.hbase (evenState_gen_ne S)
    S.hVc S.hVi S.hVX S.hWc S.hWi S.hWX S.D S.hcov S.hcompat S.α₁ S.hden₁ S.hv₁ S.hw₁ S.hsep

/-! #### Base state `m = 0`: `M_0 = ℙ^3(k)`, `V_0 = V(x_0 x_2 + x_1 x_3)`, `W_0 = V(x_0^2 + F)` -/

lemma isProjIrreducible_univ4 : IsProjIrreducible (univ : Set (ProjSpace k 4)) := by
  have hv0 : (![(1 : k), 0, 0, 0] : Fin 4 → k) ≠ 0 :=
    fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 0)
  refine ⟨⟨mkProj ![1, 0, 0, 0] hv0, mem_univ _⟩, fun F₁ F₂ hF₁ hF₂ hsub => ?_⟩
  rcases hF₁ with ⟨S₁, hS₁, rfl⟩; rcases hF₂ with ⟨S₂, hS₂, rfl⟩
  by_contra hnot; push Not at hnot; simp only [Set.not_subset] at hnot
  rcases hnot with ⟨⟨x₁, _, hnx₁⟩, ⟨x₂, _, hnx₂⟩⟩
  simp only [projZeroLocus, mem_ofPred_eq, not_forall] at hnx₁ hnx₂
  rcases hnx₁ with ⟨P₁, hP₁, hnp₁⟩
  rcases hnx₂ with ⟨P₂, hP₂, hnp₂⟩
  rcases hS₁ P₁ hP₁ with ⟨e₁, he₁⟩
  rcases hS₂ P₂ hP₂ with ⟨e₂, he₂⟩
  have hne₁ : P₁ ≠ 0 := fun h0 => hnp₁ (by rintro v _; simp [h0])
  have hne₂ : P₂ ≠ 0 := fun h0 => hnp₂ (by rintro v _; simp [h0])
  have _ := e₁; have _ := he₁; have _ := e₂; have _ := he₂
  have hne₃ : P₁ * P₂ * MvPolynomial.X 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hne₁ hne₂) (MvPolynomial.X_ne_zero 0)
  rcases @exists_eval_ne_zero k _ (infinite_of_charZero k) 4 _ hne₃ with ⟨v, hv⟩
  simp only [map_mul, eval_X] at hv
  have hvne : v ≠ 0 := fun h0 => right_ne_zero_of_mul hv (congrFun h0 0)
  have hv12 := left_ne_zero_of_mul hv
  rcases hsub (mem_univ (mkProj v hvne)) with h | h
  · exact left_ne_zero_of_mul hv12 (h P₁ hP₁ ⟨v, hvne⟩ rfl)
  · exact right_ne_zero_of_mul hv12 (h P₂ hP₂ ⟨v, hvne⟩ rfl)

noncomputable def stdChart4 (a : Fin 4) : RatChart (univ : Set (ProjSpace k 4)) 3 where
  U := {x ∈ univ | ¬ ProjVanishes (MvPolynomial.X a) x}
  hU := isRelOpen_nonvanish univ (MvPolynomial.isHomogeneous_X k a)
  i₀ := a
  free l := a.succAbove l
  free_inj := Fin.succAbove_right_injective
  free_ne l := Fin.succAbove_ne a l
  den := 1
  den_ne := one_ne_zero
  num := a.insertNth 1 MvPolynomial.X
  qden _ := 1
  num_i₀ := by simp
  qden_i₀ := rfl
  num_free l := by simp
  qden_free _ := rfl
  qden_ne _ _ _ := by simp
  bwd u _ := by
    refine ⟨mem_univ _, ?_⟩
    rw [projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k a)]
    simp
  fwd z hz := by
    rcases exists_rep z with ⟨v, rfl⟩
    have hva : v.1 a ≠ 0 := fun h0 =>
      hz.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k a) v.2).mpr (by simpa using h0))
    refine ⟨fun l => v.1 (a.succAbove l) / v.1 a, by simp, ?_⟩
    refine (mkProj_eq_iff v.2 _).mpr ⟨(v.1 a)⁻¹, inv_ne_zero hva, ?_⟩
    ext j; rcases eq_or_ne j a with rfl | hne
    · simp [inv_mul_cancel₀ hva]
    · rcases Fin.exists_succAbove_eq hne with ⟨l, rfl⟩
      simp [div_eq_inv_mul]

lemma stdChart4_ptVec (a : Fin 4) (u : Fin 3 → k) :
    (stdChart4 (k := k) a).ptVec u = a.insertNth 1 u := by
  ext j; rcases eq_or_ne j a with rfl | hne
  · simp [stdChart4, RatChart.ptVec]
  · rcases Fin.exists_succAbove_eq hne with ⟨l, rfl⟩
    simp [stdChart4, RatChart.ptVec]

noncomputable def baseDivChart (a : Fin 4) :
    DivChart (univ : Set (ProjSpace k 4))
      {x : ProjSpace k 4 | ProjVanishes polyF x}
      {x : ProjSpace k 4 | ProjVanishes polyG x} id 0 :=
  let ch := stdChart4 (k := k) a
  let vfn : ProjSpace k 4 → k := fun x =>
    let vx := Classical.choose (exists_rep x); eval vx.1 polyF / (vx.1 a) ^ 2
  let wfn : ProjSpace k 4 → k := fun x =>
    let vx := Classical.choose (exists_rep x); eval vx.1 polyG / (vx.1 a) ^ 2
  let erfn : ProjSpace k 4 → k := fun x =>
    let vx := Classical.choose (exists_rep x); (vx.1 a / vx.1 2) ^ 2
  have hxa : (MvPolynomial.X a ^ 2 : MvPolynomial (Fin 4) k).IsHomogeneous 2 := by
    simpa [sq] using (MvPolynomial.isHomogeneous_X k a).mul (MvPolynomial.isHomogeneous_X k a)
  have hx2 : (MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 4) k).IsHomogeneous 2 := by
    simpa [sq] using (MvPolynomial.isHomogeneous_X k (2 : Fin 4)).mul (MvPolynomial.isHomogeneous_X k 2)
  have hv_mk : ∀ (u : NonzeroVec k 4), vfn (mkProj u.1 u.2) = eval u.1 polyF / (u.1 a) ^ 2 :=
    fun u => by
      dsimp only [vfn]
      set wu := Classical.choose (exists_rep (mkProj u.1 u.2))
      have hwu : mkProj wu.1 wu.2 = mkProj u.1 u.2 := Classical.choose_spec (exists_rep _)
      rcases (mkProj_eq_iff u.2 wu.2).mp hwu.symm with ⟨c, hc, hcw⟩
      rw [hcw, eval_smul_of_isHomogeneous isHomogeneous_polyF]
      simp [mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
  have hw_mk : ∀ (u : NonzeroVec k 4), wfn (mkProj u.1 u.2) = eval u.1 polyG / (u.1 a) ^ 2 :=
    fun u => by
      dsimp only [wfn]
      set wu := Classical.choose (exists_rep (mkProj u.1 u.2))
      have hwu : mkProj wu.1 wu.2 = mkProj u.1 u.2 := Classical.choose_spec (exists_rep _)
      rcases (mkProj_eq_iff u.2 wu.2).mp hwu.symm with ⟨c, hc, hcw⟩
      rw [hcw, eval_smul_of_isHomogeneous isHomogeneous_polyG]
      simp [mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
  have her_mk : ∀ (u : NonzeroVec k 4), erfn (mkProj u.1 u.2) = (u.1 a / u.1 2) ^ 2 :=
    fun u => by
      dsimp only [erfn]
      set wu := Classical.choose (exists_rep (mkProj u.1 u.2))
      have hwu : mkProj wu.1 wu.2 = mkProj u.1 u.2 := Classical.choose_spec (exists_rep _)
      rcases (mkProj_eq_iff u.2 wu.2).mp hwu.symm with ⟨c, hc, hcw⟩
      simp [hcw, mul_div_mul_left _ _ hc]
  { ch := ch
    v := vfn
    w := wfn
    er := erfn
    reg_v := isRegularOn_ratio ch.hU isHomogeneous_polyF hxa fun z hz u hu => by
      subst hu
      have hua : u.1 a ≠ 0 := fun h0 =>
        hz.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k a) u.2).mpr (by simpa using h0))
      exact ⟨by simp [pow_ne_zero 2 hua], by change _ = vfn (mkProj u.1 u.2); rw [hv_mk u]; simp⟩
    reg_w := isRegularOn_ratio ch.hU isHomogeneous_polyG hxa fun z hz u hu => by
      subst hu
      have hua : u.1 a ≠ 0 := fun h0 =>
        hz.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k a) u.2).mpr (by simpa using h0))
      exact ⟨by simp [pow_ne_zero 2 hua], by change _ = wfn (mkProj u.1 u.2); rw [hw_mk u]; simp⟩
    v_zero := fun z hz => by
      rcases exists_rep z with ⟨u, rfl⟩
      have hua : u.1 a ≠ 0 := fun h0 =>
        hz.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k a) u.2).mpr (by simpa using h0))
      simp only [mem_ofPred_eq, projVanishes_mkProj_iff isHomogeneous_polyF u.2, hv_mk u,
        div_eq_zero_iff, pow_ne_zero 2 hua, or_false]
    w_zero := fun z hz => by
      rcases exists_rep z with ⟨u, rfl⟩
      have hua : u.1 a ≠ 0 := fun h0 =>
        hz.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k a) u.2).mpr (by simpa using h0))
      simp only [mem_ofPred_eq, projVanishes_mkProj_iff isHomogeneous_polyG u.2, hw_mk u,
        div_eq_zero_iff, pow_ne_zero 2 hua, or_false]
    reg_er := isRegularOn_ratio
      (isRelOpen_inter ch.hU (by simpa using isRelOpen_Ugen (k := k) 0)) hxa hx2
      fun z hz u hu => by
        subst hu
        have hu2 : u.1 2 ≠ 0 := fun h0 =>
          hz.2.1 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k 2) u.2).mpr (by simpa using h0))
        exact ⟨by simp [pow_ne_zero 2 hu2], by change _ = erfn (mkProj u.1 u.2); rw [her_mk u, div_pow]; simp⟩
    er_ne := fun z hz => by
      rcases exists_rep z with ⟨u, rfl⟩
      have hua : u.1 a ≠ 0 := fun h0 =>
        hz.1.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k a) u.2).mpr (by simpa using h0))
      have hu2 : u.1 2 ≠ 0 := fun h0 =>
        hz.2.1 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k 2) u.2).mpr (by simpa using h0))
      rw [her_mk u]; exact pow_ne_zero 2 (div_ne_zero hua hu2)
    fac_eq := fun z hz => by
      rcases exists_rep z with ⟨u, rfl⟩
      have hua : u.1 a ≠ 0 := fun h0 =>
        hz.1.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k a) u.2).mpr (by simpa using h0))
      have hu2 : u.1 2 ≠ 0 := fun h0 =>
        hz.2.1 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k 2) u.2).mpr (by simpa using h0))
      simp only [id, fAff_mkProj u.2, gAff_mkProj u.2, her_mk u, hv_mk u, hw_mk u, div_pow]
      exact ⟨by field_simp [hua, hu2], by field_simp [hua, hu2]⟩ }

lemma isProjIrreducible_quadric {Q : MvPolynomial (Fin 4) k} (hQ : Q.IsHomogeneous 2)
    (c : k) (hform : ∀ x : Fin 4 → k, eval x Q = c * (x 0) ^ 2 + x 0 * x 2 + x 1 * x 3) :
    IsProjIrreducible {x : ProjSpace k 4 | ProjVanishes Q x} := by
  -- Parameterize the dense open `{x_1 ≠ 0}` by `(u_0, u_2) ↦ [u_0, 1, u_2, -c u_0^2 - u_0 u_2]`
  -- and check every point with `x_1 = 0` is in its projective closure.
  let param : (Fin 2 → k) → Fin 4 → k := fun u => ![u 0, 1, u 1, -(c * (u 0) ^ 2 + u 0 * u 1)]
  have hp_ne : ∀ u, param u ≠ 0 := fun u h => (one_ne_zero (α := k)) (by simpa [param] using congrFun h 1)
  let A : Set (ProjSpace k 4) := {z | ∃ u : Fin 2 → k, z = mkProj (param u) (hp_ne u)}
  have hA_irred : IsProjIrreducible A := by
    refine ⟨⟨mkProj (param 0) (hp_ne 0), 0, rfl⟩,
      fun F₁ F₂ hF₁ hF₂ hsub => ?_⟩
    rcases hF₁ with ⟨S₁, hS₁, rfl⟩; rcases hF₂ with ⟨S₂, hS₂, rfl⟩
    by_contra hnot; push Not at hnot; simp only [Set.not_subset] at hnot
    rcases hnot with ⟨⟨_, ⟨u₁, rfl⟩, h1⟩, ⟨_, ⟨u₂, rfl⟩, h2⟩⟩
    simp only [projZeroLocus, mem_ofPred_eq, not_forall] at h1 h2
    rcases h1 with ⟨P₁, hP₁, hnp₁⟩
    rcases h2 with ⟨P₂, hP₂, hnp₂⟩
    let Φ : Fin 4 → MvPolynomial (Fin 2) k :=
      ![MvPolynomial.X 0, 1, MvPolynomial.X 1,
        -(C c * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1)]
    have hev : ∀ u R, eval u (aeval Φ R) = eval (param u) R := fun u R => by
      rw [eval_aeval_eq]; refine congrArg (fun f => eval f R) (funext fun a => ?_)
      fin_cases a <;> simp [Φ, param]
    have hR₁ : aeval Φ P₁ ≠ 0 := fun h0 => hnp₁ (by
      rcases hS₁ P₁ hP₁ with ⟨e₁, he₁⟩
      rw [projVanishes_mkProj_iff he₁, ← hev, h0, map_zero])
    have hR₂ : aeval Φ P₂ ≠ 0 := fun h0 => hnp₂ (by
      rcases hS₂ P₂ hP₂ with ⟨e₂, he₂⟩
      rw [projVanishes_mkProj_iff he₂, ← hev, h0, map_zero])
    rcases @exists_eval_ne_zero k _ (infinite_of_charZero k) 2 _ (mul_ne_zero hR₁ hR₂) with ⟨u, hu⟩
    rw [map_mul, hev, hev] at hu
    rcases hsub ⟨u, rfl⟩ with h | h
    · exact left_ne_zero_of_mul hu (h P₁ hP₁ ⟨_, hp_ne u⟩ rfl)
    · exact right_ne_zero_of_mul hu (h P₂ hP₂ ⟨_, hp_ne u⟩ rfl)
  have hcl : projClosure A = {x : ProjSpace k 4 | ProjVanishes Q x} := by
    refine Subset.antisymm (projClosure_minimal ?_ (isProjClosed_single hQ)) ?_
    · rintro _ ⟨u, rfl⟩
      change ProjVanishes Q _; rw [projVanishes_mkProj_iff hQ, hform]; simp [param]
    · intro x hx; rcases exists_rep x with ⟨v, rfl⟩
      have hv0 : c * (v.1 0) ^ 2 + v.1 0 * v.1 2 + v.1 1 * v.1 3 = 0 := by
        rw [← hform]; exact hx v rfl
      by_cases hv1 : v.1 1 ≠ 0
      · refine subset_projClosure A ⟨![v.1 0 / v.1 1, v.1 2 / v.1 1], ?_⟩
        refine ((mkProj_eq_iff _ v.2).mpr ⟨v.1 1, hv1, ?_⟩).symm
        ext a; fin_cases a <;> simp [param, mul_div_cancel₀ _ hv1]
        field_simp [hv1]; linear_combination hv0
      · push Not at hv1
        rw [mem_projClosure_iff]; intro e P hPe hPA
        rw [projVanishes_mkProj_iff hPe v.2]
        -- Curve `t ↦ .[v 0, t, v 2 - t * r, v 3]` with `c v_0^2 + v_0 v_2 = 0` and `-v_0 r + v_3 = 0`
        -- when `v 0 ≠ 0`, or `t ↦ .[-t * v 3, t * v 2, v 2, v 3]` when `v 0 = 0`.
        -- Clean unified polynomial-curve vanishing argument:
        have poly_lim : ∀ (Γ : Fin 4 → MvPolynomial (Fin 1) k) (D : MvPolynomial (Fin 1) k),
            D ≠ 0 → (∀ a, eval 0 (Γ a) = v.1 a) →
            (∀ t : k, eval ![t] D ≠ 0 → eval ![t] (Γ 1) ≠ 0 ∧
              eval (fun a => eval ![t] (Γ a)) Q = 0) →
            eval v.1 P = 0 := fun Γ D hD hΓ0 hΓQ => by
          have hPΓ : aeval Γ P = 0 :=
            @mvpoly_eq_zero_of_open k _ (infinite_of_charZero k) 1 _ D hD fun u hdu => by
              have hu : u = ![u 0] := funext fun i => by fin_cases i; rfl
              rw [hu] at hdu ⊢
              rcases hΓQ (u 0) hdu with ⟨hg1, hgQ⟩
              rw [eval_aeval_eq]
              set w : Fin 4 → k := fun a => eval ![u 0] (Γ a)
              have hw : w ≠ 0 := fun h0 => hg1 (congrFun h0 1)
              have hmem : mkProj w hw ∈ A := ⟨![w 0 / w 1, w 2 / w 1], by
                refine ((mkProj_eq_iff _ hw).mpr ⟨w 1, hg1, ?_⟩).symm
                ext a; fin_cases a <;> dsimp only [param, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
                · exact (mul_div_cancel₀ _ hg1).symm
                · exact (mul_one _).symm
                · exact (mul_div_cancel₀ _ hg1).symm
                · rw [hform] at hgQ
                  have hw1 : w 1 ≠ 0 := hg1
                  apply mul_left_cancel₀ hw1
                  change w 1 * w 3 = w 1 * (w 1 * -(c * (w 0 / w 1) ^ 2 + w 0 / w 1 * (w 2 / w 1)))
                  have hcalc : w 1 * (w 1 * -(c * (w 0 / w 1) ^ 2 + w 0 / w 1 * (w 2 / w 1))) =
                      -(c * w 0 ^ 2 + w 0 * w 2) := by field_simp [hw1]
                  rw [hcalc]; linear_combination hgQ⟩
              exact hPA _ hmem ⟨w, hw⟩ rfl
          have : eval (0 : Fin 1 → k) (aeval Γ P) = eval v.1 P := by
            rw [eval_aeval_eq]; exact congrArg (fun f => eval f P) (funext hΓ0)
          rw [← this, hPΓ, map_zero]
        by_cases hv00 : v.1 0 = 0
        · by_cases hv2 : v.1 2 ≠ 0
          · let Γ : Fin 4 → MvPolynomial (Fin 1) k :=
              ![-C (v.1 3) * MvPolynomial.X 0,
                MvPolynomial.X 0 * (C (v.1 2) - C (c * v.1 3) * MvPolynomial.X 0),
                C (v.1 2), C (v.1 3)]
            have hDne : Γ 1 ≠ 0 := fun h0 => by
              have hd : coeff (Finsupp.single 0 1) (Γ 1) = v.1 2 := by
                have hre : Γ 1 = C (v.1 2) * MvPolynomial.X 0 +
                    C (-(c * v.1 3)) * MvPolynomial.X 0 ^ 2 := by
                  dsimp only [Γ, Matrix.cons_val]; rw [map_neg]; ring
                rw [hre, coeff_add, coeff_C_mul, coeff_C_mul,
                  show (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ^ 2 =
                    monomial (Finsupp.single 0 2) 1 by
                    rw [sq, MvPolynomial.X, monomial_mul, one_mul, ← Finsupp.single_add],
                  show (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) =
                    monomial (Finsupp.single 0 1) 1 from rfl,
                  coeff_monomial, coeff_monomial]
                simp
              rw [h0, coeff_zero] at hd; exact hv2 hd.symm
            refine poly_lim Γ (Γ 1) hDne (fun a => by fin_cases a <;> simp [Γ, hv00, hv1])
              fun t ht => ⟨ht, ?_⟩
            rw [hform]; simp [Γ]; ring
          · push Not at hv2
            have hv3 : v.1 3 ≠ 0 := fun h3 =>
              v.2 (by ext a; fin_cases a <;> simp [hv00, hv1, hv2, h3])
            let Γ : Fin 4 → MvPolynomial (Fin 1) k :=
              ![-C (v.1 3) * MvPolynomial.X 0, MvPolynomial.X 0 ^ 2,
                MvPolynomial.X 0 * (1 + C (c * v.1 3)), C (v.1 3)]
            refine poly_lim Γ (MvPolynomial.X 0) (MvPolynomial.X_ne_zero 0)
              (fun a => by fin_cases a <;> simp [Γ, hv00, hv1, hv2])
              fun t ht => ⟨by
                have ht' : t ≠ 0 := by simpa using ht
                show eval ![t] (MvPolynomial.X 0 ^ 2) ≠ 0
                simpa using pow_ne_zero 2 ht',
                by rw [hform]; simp [Γ]; ring⟩
        · let Γ : Fin 4 → MvPolynomial (Fin 1) k :=
            ![C (v.1 0), MvPolynomial.X 0,
              C (v.1 2) - C (v.1 3 / v.1 0) * MvPolynomial.X 0, C (v.1 3)]
          refine poly_lim Γ (MvPolynomial.X 0) (MvPolynomial.X_ne_zero 0)
            (fun a => by fin_cases a <;> simp [Γ, hv1])
            fun t ht => ⟨by simpa [Γ] using ht, ?_⟩
          rw [hform]; simp only [Γ, eval_C, eval_X, map_sub, map_mul, Matrix.cons_val]
          have h02 : c * (v.1 0) ^ 2 + v.1 0 * v.1 2 = 0 := by simpa [hv1] using hv0
          have hmul : v.1 0 * (v.1 3 / v.1 0 * t) = v.1 3 * t := by
            rw [← mul_assoc, mul_div_cancel₀ _ hv00]
          linear_combination h02 - hmul
  rw [← hcl]; exact isProjIrreducible_projClosure hA_irred

noncomputable def evenStateZero : EvenState k 0 where
  n := 3
  hn := le_rfl
  X := univ
  V := {x | ProjVanishes polyF x}
  W := {x | ProjVanishes polyG x}
  base := id
  K := 0
  bIdx a _ := a
  ix := id
  ix_inj := Function.injective_id
  hXc := isProjClosed_univ 4
  hXi := isProjIrreducible_univ4
  hbase := ⟨fun _ h => h, fun _ hV => by simpa using hV, fun _ _ _ hg => by simpa using hg⟩
  hbase_bIdx v _ :=
    ⟨v, ⟨![1], fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 0)⟩,
      rfl, fun a β => by fin_cases β; simp⟩
  hVc := isProjClosed_single isHomogeneous_polyF
  hVi := isProjIrreducible_quadric isHomogeneous_polyF 0 fun x => by simp [polyF]
  hVX := subset_univ _
  hWc := isProjClosed_single isHomogeneous_polyG
  hWi := isProjIrreducible_quadric isHomogeneous_polyG 1 fun x => by simp [polyG]
  hWX := subset_univ _
  ι := Fin 4
  D := baseDivChart
  hcov z _ := by
    rcases exists_rep z with ⟨v, rfl⟩
    rcases Function.ne_iff.mp v.2 with ⟨a, ha⟩
    exact ⟨a, mem_univ _, fun h => ha (by simpa using h v rfl)⟩
  hcompat a b := by
    let Da := baseDivChart (k := k) a
    let Db := baseDivChart (k := k) b
    have hU : IsRelOpen (univ : Set (ProjSpace k 4)) (Da.ch.U ∩ Db.ch.U) :=
      isRelOpen_inter Da.ch.hU Db.ch.hU
    have hxa : (MvPolynomial.X a ^ 2 : MvPolynomial (Fin 4) k).IsHomogeneous 2 := by
      simpa [sq] using (MvPolynomial.isHomogeneous_X k a).mul (MvPolynomial.isHomogeneous_X k a)
    have hxb : (MvPolynomial.X b ^ 2 : MvPolynomial (Fin 4) k).IsHomogeneous 2 := by
      simpa [sq] using (MvPolynomial.isHomogeneous_X k b).mul (MvPolynomial.isHomogeneous_X k b)
    let t : ProjSpace k 4 → k := fun z =>
      let v := Classical.choose (exists_rep z); (v.1 b / v.1 a) ^ 2
    have ht_mk : ∀ u : NonzeroVec k 4, t (mkProj u.1 u.2) = (u.1 b / u.1 a) ^ 2 := fun u => by
      dsimp only [t]; set w := Classical.choose (exists_rep (mkProj u.1 u.2))
      rcases (mkProj_eq_iff u.2 w.2).mp (Classical.choose_spec (exists_rep _)).symm with ⟨c, hc, hcw⟩
      simp [hcw, mul_div_mul_left _ _ hc]
    refine ⟨t, isRegularOn_ratio hU hxb hxa fun z hz u hu => ?_, fun z hz => ?_, fun z ⟨hz, hzg⟩ => ?_⟩
    · subst hu
      have hua : u.1 a ≠ 0 := fun h0 =>
        hz.1.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k a) u.2).mpr (by simpa using h0))
      exact ⟨by simp [pow_ne_zero 2 hua], by change _ = t (mkProj u.1 u.2); rw [ht_mk u, div_pow]; simp⟩
    · rcases exists_rep z with ⟨u, rfl⟩
      have hua : u.1 a ≠ 0 := fun h0 =>
        hz.1.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k a) u.2).mpr (by simpa using h0))
      have hub : u.1 b ≠ 0 := fun h0 =>
        hz.2.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k b) u.2).mpr (by simpa using h0))
      rw [ht_mk u]; exact pow_ne_zero 2 (div_ne_zero hub hua)
    · rcases exists_rep z with ⟨u, rfl⟩
      have hua : u.1 a ≠ 0 := fun h0 =>
        hz.1.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k a) u.2).mpr (by simpa using h0))
      have hu2 : u.1 2 ≠ 0 := fun h0 =>
        hzg.1 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k 2) u.2).mpr (by simpa using h0))
      rw [ht_mk u]
      have her : ∀ c : Fin 4, (baseDivChart (k := k) c).er (mkProj u.1 u.2) = (u.1 c / u.1 2) ^ 2 :=
        fun c => by
          dsimp only [baseDivChart]
          set w := Classical.choose (exists_rep (mkProj u.1 u.2))
          rcases (mkProj_eq_iff u.2 w.2).mp (Classical.choose_spec (exists_rep _)).symm with
            ⟨s, hs, hsw⟩
          simp [hsw, mul_div_mul_left _ _ hs]
      rw [her a, her b]; field_simp [hua, hu2]
  α₁ := 1
  hden₁ := by simp [baseDivChart, stdChart4]
  hbase₁ u _ := by
    refine congrArg (Quotient.mk (projSetoid k 4)) (Subtype.ext ?_)
    exact (stdChart4_ptVec 1 u).trans (funext fun a => by fin_cases a <;> rfl)
  hv₁ u _ := by
    dsimp only [baseDivChart]
    set w := Classical.choose (exists_rep ((stdChart4 (k := k) 1).pt u))
    rcases (mkProj_eq_iff _ w.2).mp (Classical.choose_spec (exists_rep _)).symm with ⟨c, hc, hcw⟩
    have hpt : (stdChart4 (k := k) 1).ptVec u = ![u 0, 1, u 1, u 2] := by
      rw [stdChart4_ptVec]; ext a; fin_cases a <;> rfl
    rw [hcw, eval_smul_of_isHomogeneous isHomogeneous_polyF, hpt]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc; simp only [polyF, map_add, map_mul, eval_X, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]; rw [show (c * 1) ^ 2 = c ^ 2 by ring, mul_div_cancel_left₀ _ hc2]; ring
  hw₁ u _ := by
    dsimp only [baseDivChart]
    set w := Classical.choose (exists_rep ((stdChart4 (k := k) 1).pt u))
    rcases (mkProj_eq_iff _ w.2).mp (Classical.choose_spec (exists_rep _)).symm with ⟨c, hc, hcw⟩
    have hpt : (stdChart4 (k := k) 1).ptVec u = ![u 0, 1, u 1, u 2] := by
      rw [stdChart4_ptVec]; ext a; fin_cases a <;> rfl
    rw [hcw, eval_smul_of_isHomogeneous isHomogeneous_polyG, hpt]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc; simp only [polyG, map_add, map_mul, map_pow, eval_X, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]; rw [show (c * 1) ^ 2 = c ^ 2 by ring, mul_div_cancel_left₀ _ hc2]; ring
  α₂ := 2
  hU₂ := by ext x; simp [baseDivChart, stdChart4, Uline]
  hi₀₂ := rfl
  hfree₂ := by ext l; fin_cases l <;> rfl
  hden₂_iff u := by simp [baseDivChart, stdChart4]
  hbase₂ u _ := by
    refine congrArg (Quotient.mk (projSetoid k 4)) (Subtype.ext ?_)
    exact (stdChart4_ptVec 2 u).trans (funext fun a => by fin_cases a <;> rfl)
  hv₂ u _ := by
    dsimp only [baseDivChart]
    set w := Classical.choose (exists_rep ((stdChart4 (k := k) 2).pt u))
    rcases (mkProj_eq_iff _ w.2).mp (Classical.choose_spec (exists_rep _)).symm with ⟨c, hc, hcw⟩
    have hpt : (stdChart4 (k := k) 2).ptVec u = ![u 0, u 1, 1, u 2] := by
      rw [stdChart4_ptVec]; ext a; fin_cases a <;> rfl
    rw [hcw, eval_smul_of_isHomogeneous isHomogeneous_polyF, hpt]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc; simp only [polyF, map_add, map_mul, eval_X, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]; rw [show (c * 1) ^ 2 = c ^ 2 by ring, mul_div_cancel_left₀ _ hc2]; ring
  hw₂ u _ := by
    dsimp only [baseDivChart]
    set w := Classical.choose (exists_rep ((stdChart4 (k := k) 2).pt u))
    rcases (mkProj_eq_iff _ w.2).mp (Classical.choose_spec (exists_rep _)).symm with ⟨c, hc, hcw⟩
    have hpt : (stdChart4 (k := k) 2).ptVec u = ![u 0, u 1, 1, u 2] := by
      rw [stdChart4_ptVec]; ext a; fin_cases a <;> rfl
    rw [hcw, eval_smul_of_isHomogeneous isHomogeneous_polyG, hpt]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc; simp only [polyG, map_add, map_mul, map_pow, eval_X, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]; rw [show (c * 1) ^ 2 = c ^ 2 by ring, mul_div_cancel_left₀ _ hc2]; ring
  her₂ z hz := by
    rcases exists_rep z with ⟨u, rfl⟩
    have hu2 : u.1 2 ≠ 0 := fun h0 =>
      hz.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k 2) u.2).mpr (by simpa using h0))
    dsimp only [baseDivChart]
    set w := Classical.choose (exists_rep (mkProj u.1 u.2))
    rcases (mkProj_eq_iff u.2 w.2).mp (Classical.choose_spec (exists_rep _)).symm with ⟨c, hc, hcw⟩
    have hw2 : w.1 2 ≠ 0 := by rw [hcw]; exact mul_ne_zero hc hu2
    simp [div_self hw2]
  hsep := by
    have hv : (![(1 : k), 0, 0, 0] : Fin 4 → k) ≠ 0 :=
      fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 0)
    refine ⟨mkProj ![1, 0, 0, 0] hv, ?_, ?_⟩
    · change ProjVanishes polyF _; rw [projVanishes_mkProj_iff isHomogeneous_polyF hv]; simp [polyF]
    · change ¬ ProjVanishes polyG _; rw [projVanishes_mkProj_iff isHomogeneous_polyG hv]; simp [polyG]

end Tower

/-! #### Inductive two-step blow-up `2m → 2m + 1 → 2m + 2` -/

section TwoStep

variable {k : Type*} [Field k] [CharZero k]

noncomputable abbrev sFst {n r : ℕ} : ProjSpace k (stepDim n r + 1) → ProjSpace k (n + 1) :=
  @segreFst k _ (n + 1) (r + 1) _

omit [CharZero k] in
lemma sFst_segre {n r : ℕ} (q : ProjSpace k (n + 1)) (y : ProjSpace k (r + 1)) :
    sFst (segre q y) = q :=
  segreFst_segre q y

omit [CharZero k] in
lemma mkProj_congr {N : ℕ} {v w : Fin N → k} (hv : v ≠ 0) (hw : w ≠ 0) (h : v = w) :
    mkProj v hv = mkProj w hw := by
  subst h; rfl

omit [CharZero k] in
lemma projVanishes_segre {a b e : ℕ} {P : MvPolynomial (Fin (a * b)) k}
    (hP : P.IsHomogeneous e) {v : Fin a → k} (hv : v ≠ 0) {w : Fin b → k} (hw : w ≠ 0) :
    ProjVanishes P (segre (mkProj v hv) (mkProj w hw)) ↔ eval (segreVec v w) P = 0 :=
  projVanishes_mkProj_iff hP (segreVec_ne_zero hv hw)

omit [CharZero k] in
lemma isRegularMap_sFst {n r : ℕ} {X : Set (ProjSpace k (n + 1))}
    {X' : Set (ProjSpace k (stepDim n r + 1))}
    (hsub : X' ⊆ {z | ∃ q ∈ X, ∃ y : ProjSpace k (r + 1), z = segre q y}) :
    IsRegularMap X' X sFst :=
  isRegularMap_segreFst (a := n + 1) (b := r + 1) hsub

omit [CharZero k] in
lemma isRegularMap_comp {a b c : ℕ} {X : Set (ProjSpace k a)} {Y : Set (ProjSpace k b)}
    {Z : Set (ProjSpace k c)} {f : ProjSpace k a → ProjSpace k b}
    {g : ProjSpace k b → ProjSpace k c}
    (hf : IsRegularMap X Y f) (hg : IsRegularMap Y Z g) :
    IsRegularMap X Z (g ∘ f) :=
  ⟨hg.1.comp hf.1,
    fun V hV => by
      have := hf.2.1 _ (hg.2.1 V hV)
      convert this using 1; ext x; simp only [mem_inter_iff, mem_preimage, Function.comp_apply]
      exact ⟨fun ⟨hx, hgx⟩ => ⟨hx, hf.1 hx, hgx⟩, fun ⟨hx, _, hgx⟩ => ⟨hx, hgx⟩⟩,
    fun V h hV hr => by
      have : IsRegularOn X (X ∩ f ⁻¹' (Y ∩ g ⁻¹' V)) (h ∘ (g ∘ f)) :=
        hf.2.2 _ (h ∘ g) (hg.2.1 V hV) (hg.2.2 V h hV hr)
      convert this using 1; ext x; simp only [mem_inter_iff, mem_preimage, Function.comp_apply]
      exact ⟨fun ⟨hx, hgx⟩ => ⟨hx, hf.1 hx, hgx⟩, fun ⟨hx, _, hgx⟩ => ⟨hx, hgx⟩⟩⟩

omit [CharZero k] in
lemma isRegularOn_comp {a b : ℕ} {X U : Set (ProjSpace k a)} {Y V : Set (ProjSpace k b)}
    {f : ProjSpace k a → ProjSpace k b} {h : ProjSpace k b → k}
    (hf : IsRegularMap X Y f) (hV : IsRelOpen Y V) (hh : IsRegularOn Y V h) (hU : IsRelOpen X U)
    (hsub : ∀ x ∈ U, f x ∈ V) :
    IsRegularOn X U (h ∘ f) :=
  isRegularOn_mono (hf.2.2 V h hV hh) hU fun x hx => ⟨hU.1 hx, hsub x hx⟩

/-- A singleton `{p}` in `ProjSpace k (n + 1)` is a `0`-dimensional smooth projective variety. -/
lemma isSmoothProjVariety_singleton {n : ℕ} (p : ProjSpace k (n + 1)) :
    IsSmoothProjVariety ({p} : Set (ProjSpace k (n + 1))) 0 := by
  have hcl : IsProjClosed ({p} : Set (ProjSpace k (n + 1))) := isProjClosed_singleton p
  have hirr : IsProjIrreducible ({p} : Set (ProjSpace k (n + 1))) :=
    ⟨⟨p, rfl⟩, fun _ _ _ _ hsub =>
      (hsub rfl).imp (fun h _ hq => hq.symm ▸ h) (fun h _ hq => hq.symm ▸ h)⟩
  rcases exists_rep p with ⟨v, rfl⟩
  rcases Function.ne_iff.mp v.2 with ⟨i₀, hi₀⟩
  let ch : RatChart ({mkProj v.1 v.2} : Set (ProjSpace k (n + 1))) 0 :=
    { U := {mkProj v.1 v.2}
      hU := isRelOpen_self _
      i₀ := i₀
      free := Fin.elim0
      free_inj := fun l => Fin.elim0 l
      free_ne := fun l => Fin.elim0 l
      den := 1
      den_ne := one_ne_zero
      num := fun j => C (v.1 j / v.1 i₀)
      qden := fun _ => 1
      num_i₀ := by simp [div_self hi₀]
      qden_i₀ := rfl
      num_free := fun l => Fin.elim0 l
      qden_free := fun l => Fin.elim0 l
      qden_ne := fun _ _ _ => by simp
      bwd := fun _ _ => mem_singleton_iff.mpr
        ((mkProj_eq_iff v.2 _).mpr ⟨(v.1 i₀)⁻¹, inv_ne_zero hi₀,
          funext fun j => by simp [div_eq_inv_mul]⟩).symm
      fwd := fun _ hq => ⟨0, by simp, by
        rw [mem_singleton_iff.mp hq]
        exact ((mkProj_eq_iff v.2 _).mpr ⟨(v.1 i₀)⁻¹, inv_ne_zero hi₀,
          funext fun j => by simp [div_eq_inv_mul]⟩)⟩ }
  exact isSmoothProjVariety_of_ratCharts hcl hirr (Nat.zero_le n) fun _ hz => ⟨ch, hz⟩

omit [CharZero k] in
/-- If `f` is regular on `U ⊆ X` (`X` closed) and vanishes on `U ∩ A` (`A ⊆ X`), then `f = 0` on
`U ∩ projClosure A`. -/
lemma reg_zero_on_projClosure {N : ℕ} {X U A : Set (ProjSpace k N)} {f : ProjSpace k N → k}
    (hXc : IsProjClosed X) (hAX : A ⊆ X) (hf : IsRegularOn X U f)
    (hzero : ∀ z ∈ U ∩ A, f z = 0) :
    ∀ z ∈ U ∩ projClosure A, f z = 0 := by
  rcases isRelOpen_regular_ne_zero hf with ⟨_, F, hFc, heq⟩
  have hcl : IsProjClosed (X ∩ F) := isProjClosed_inter hXc hFc
  have hsub : A ⊆ X ∩ F := fun z hz => ⟨hAX hz, by
    by_contra hF
    have hm : z ∈ {w ∈ U | f w ≠ 0} := heq.symm.subset ⟨hAX hz, hF⟩
    exact hm.2 (hzero z ⟨hm.1, hz⟩)⟩
  intro z ⟨hzU, hzcl⟩
  by_contra hne
  have hm : z ∈ X \ F := heq.subset ⟨hzU, hne⟩
  exact hm.2 (projClosure_minimal hsub hcl hzcl).2

/-- Homogeneous coordinate ratio `X j₂ / X j₁` as a nonzero regular function where both are `≠ 0`. -/
noncomputable def coordRatio {N : ℕ} (j₁ j₂ : Fin N) (z : ProjSpace k N) : k :=
  let u := Classical.choose (exists_rep z)
  u.1 j₂ / u.1 j₁

omit [CharZero k] in
lemma coordRatio_mkProj {N : ℕ} (j₁ j₂ : Fin N) (u : NonzeroVec k N) :
    coordRatio j₁ j₂ (mkProj u.1 u.2) = u.1 j₂ / u.1 j₁ := by
  dsimp only [coordRatio]
  set w := Classical.choose (exists_rep (mkProj u.1 u.2))
  rcases (mkProj_eq_iff u.2 w.2).mp (Classical.choose_spec (exists_rep _)).symm with ⟨c, hc, hcw⟩
  simp [hcw, mul_div_mul_left _ _ hc]

omit [CharZero k] in
lemma isRegularOn_coordRatio {N : ℕ} {X U : Set (ProjSpace k N)} (j₁ j₂ : Fin N)
    (hU : IsRelOpen X U) (hne₁ : ∀ u : NonzeroVec k N, mkProj u.1 u.2 ∈ U → u.1 j₁ ≠ 0) :
    IsRegularOn X U (coordRatio j₁ j₂) :=
  isRegularOn_ratio hU (MvPolynomial.isHomogeneous_X k j₂) (MvPolynomial.isHomogeneous_X k j₁)
    fun _ hz u hu => by
      have hmk : mkProj u.1 u.2 = _ := hu
      rw [← hmk] at hz ⊢
      exact ⟨by simpa using hne₁ u hz, by simpa using (coordRatio_mkProj j₁ j₂ u).symm⟩

/-- Polynomial curve criterion inside a `RatChart`. -/
lemma RatChart.pt_mem_projClosure_of_curve {n d : ℕ} {X A : Set (ProjSpace k (n + 1))}
    (ch : RatChart X d) {u : Fin d → k} (hdu : eval u ch.den ≠ 0)
    (γ : Fin d → MvPolynomial (Fin 1) k) (R : MvPolynomial (Fin 1) k) (hR : R ≠ 0)
    (h0 : ∀ l, eval 0 (γ l) = u l)
    (hmem : ∀ t : k, eval (fun l => eval ![t] (γ l)) ch.den ≠ 0 → eval ![t] R ≠ 0 →
      ch.pt (fun l => eval ![t] (γ l)) ∈ A) :
    ch.pt u ∈ projClosure A := by
  classical
  let Φ : Fin (n + 1) → MvPolynomial (Fin 1) k := fun j =>
    aeval γ (ch.num j * ∏ j' ∈ Finset.univ.erase j, ch.qden j')
  have hev0 : ∀ P : MvPolynomial (Fin d) k, eval (0 : Fin 1 → k) (aeval γ P) = eval u P := fun P => by
    rw [eval_aeval_eq]; exact congrArg (fun f => eval f P) (funext h0)
  have hD : aeval γ ch.den * R ≠ 0 :=
    mul_ne_zero (fun h => hdu (by rw [← hev0, h, map_zero])) hR
  let c0 : k := ∏ j : Fin (n + 1), eval u (ch.qden j)
  have hc0 : c0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ch.qden_ne j u hdu
  have hΦu : ∀ w : Fin d → k, eval w ch.den ≠ 0 →
      (fun j => eval w (ch.num j * ∏ j' ∈ Finset.univ.erase j, ch.qden j')) =
        (∏ j, eval w (ch.qden j)) • ch.ptVec w := fun w hdw => by
    ext j; simp only [map_mul, map_prod, Pi.smul_apply, smul_eq_mul, RatChart.ptVec]
    have hqj := ch.qden_ne j w hdw
    rw [← Finset.mul_prod_erase Finset.univ (fun j' => eval w (ch.qden j')) (Finset.mem_univ j)]
    field_simp
  have hcv : c0 • ch.ptVec u ≠ 0 := smul_ne_zero hc0 (ch.ptVec_ne u)
  change mkProj (ch.ptVec u) (ch.ptVec_ne u) ∈ _
  rw [(mkProj_eq_iff (ch.ptVec_ne u) hcv).mpr ⟨c0, hc0, rfl⟩]
  refine mem_projClosure_of_curve hcv Φ (aeval γ ch.den * R) hD
    (fun j => by dsimp only [Φ]; rw [hev0]; exact congrFun (hΦu u hdu) j) fun t hdt => ?_
  rw [map_mul] at hdt
  set wt : Fin d → k := fun l => eval ![t] (γ l)
  have hdw : eval wt ch.den ≠ 0 := by
    rw [← eval_aeval_eq]; exact left_ne_zero_of_mul hdt
  have hct : (∏ j, eval wt (ch.qden j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => ch.qden_ne j wt hdw
  have hvec : (fun j => eval ![t] (Φ j)) = (∏ j, eval wt (ch.qden j)) • ch.ptVec wt := by
    ext j; dsimp only [Φ]; rw [eval_aeval_eq]; exact congrFun (hΦu wt hdw) j
  have hne : (fun j => eval ![t] (Φ j)) ≠ 0 := by
    rw [hvec]; exact smul_ne_zero hct (ch.ptVec_ne wt)
  refine ⟨hne, ?_⟩
  rw [((mkProj_eq_iff (ch.ptVec_ne wt) hne).mpr ⟨_, hct, hvec⟩).symm]
  exact hmem t hdw (right_ne_zero_of_mul hdt)

/-- Rational curve `t ↦ γn(t) / Q(t)` criterion inside a `RatChart` (with `Q(0) ≠ 0`). -/
lemma RatChart.pt_mem_projClosure_of_ratCurve {n d : ℕ} {X A : Set (ProjSpace k (n + 1))}
    (ch : RatChart X d) {u : Fin d → k} (hdu : eval u ch.den ≠ 0)
    (γn : Fin d → MvPolynomial (Fin 1) k) (Q R : MvPolynomial (Fin 1) k)
    (hQ0 : eval 0 Q ≠ 0) (hR : R ≠ 0)
    (h0 : ∀ l, eval 0 (γn l) / eval 0 Q = u l)
    (hmem : ∀ t : k, eval ![t] Q ≠ 0 →
      eval (fun l => eval ![t] (γn l) / eval ![t] Q) ch.den ≠ 0 → eval ![t] R ≠ 0 →
      ch.pt (fun l => eval ![t] (γn l) / eval ![t] Q) ∈ A) :
    ch.pt u ∈ projClosure A := by
  classical
  let hom1 : MvPolynomial (Fin d) k → ℕ → MvPolynomial (Fin 1) k := fun P e =>
    ∑ s ∈ P.support, C (coeff s P) * (∏ l : Fin d, γn l ^ s l) * Q ^ (e - ∑ l : Fin d, s l)
  have hhom1 : ∀ (P : MvPolynomial (Fin d) k) (e : ℕ), P.totalDegree ≤ e →
      ∀ (v : Fin 1 → k), eval v Q ≠ 0 →
      eval v (hom1 P e) = eval v Q ^ e * eval (fun l => eval v (γn l) / eval v Q) P :=
    fun P e hpe v hqv => by
      rw [eval_eq (X := fun l => eval v (γn l) / eval v Q) P, Finset.mul_sum]
      simp only [hom1, map_sum, map_mul, eval_C, map_prod, map_pow]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hle : (∑ l : Fin d, s l) ≤ e := le_trans (by
        simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hs) hpe
      have hpr : (∏ l : Fin d, (eval v (γn l) / eval v Q) ^ s l) =
          (∏ l : Fin d, eval v (γn l) ^ s l) / eval v Q ^ (∑ l : Fin d, s l) := by
        simp [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
      have hpow : eval v Q ^ e = eval v Q ^ (e - ∑ l, s l) * eval v Q ^ (∑ l, s l) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have hqs : eval v Q ^ (∑ l, s l) ≠ 0 := pow_ne_zero _ hqv
      conv_rhs =>
        rw [Finset.prod_subset (Finset.subset_univ s.support)
          (fun l _ hl => by rw [Finsupp.notMem_support_iff.mp hl, pow_zero]), hpr, hpow]
      field_simp [hqs]
  let PJ : Fin (n + 1) → MvPolynomial (Fin d) k := fun j =>
    ch.num j * ∏ j' ∈ Finset.univ.erase j, ch.qden j'
  let deg : ℕ := Finset.univ.sup fun j => (PJ j).totalDegree
  let Γ : Fin (n + 1) → MvPolynomial (Fin 1) k := fun j => hom1 (PJ j) deg
  let D : MvPolynomial (Fin 1) k := Q * hom1 ch.den ch.den.totalDegree * R
  have hQne : Q ≠ 0 := fun h => hQ0 (by rw [h, map_zero])
  have hden1 : hom1 ch.den ch.den.totalDegree ≠ 0 := fun h =>
    mul_ne_zero (pow_ne_zero _ hQ0) hdu (by
      have := hhom1 ch.den ch.den.totalDegree le_rfl 0 hQ0
      rwa [h, map_zero, funext h0, eq_comm] at this)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hQne hden1) hR
  have hPJu : ∀ w : Fin d → k, eval w ch.den ≠ 0 → ∀ j,
      eval w (PJ j) = (∏ j', eval w (ch.qden j')) * ch.ptVec w j := fun w hdw j => by
    simp only [PJ, map_mul, map_prod, RatChart.ptVec]
    have hqj := ch.qden_ne j w hdw
    rw [← Finset.mul_prod_erase Finset.univ (fun j' => eval w (ch.qden j')) (Finset.mem_univ j)]
    field_simp [hqj]
  let c0 : k := eval 0 Q ^ deg * ∏ j, eval u (ch.qden j)
  have hc0 : c0 ≠ 0 := mul_ne_zero (pow_ne_zero _ hQ0)
    (Finset.prod_ne_zero_iff.mpr fun j _ => ch.qden_ne j u hdu)
  have hcv : c0 • ch.ptVec u ≠ 0 := smul_ne_zero hc0 (ch.ptVec_ne u)
  change mkProj (ch.ptVec u) (ch.ptVec_ne u) ∈ _
  rw [(mkProj_eq_iff (ch.ptVec_ne u) hcv).mpr ⟨c0, hc0, rfl⟩]
  refine mem_projClosure_of_curve hcv Γ D hD
    (fun j => by
      dsimp only [Γ, c0, Pi.smul_apply, smul_eq_mul]
      rw [hhom1 (PJ j) deg (Finset.le_sup (f := fun j => (PJ j).totalDegree) (Finset.mem_univ j)) 0 hQ0,
        funext h0, hPJu u hdu j, mul_assoc])
    fun t hdt => ?_
  simp only [D, map_mul] at hdt
  have hqt : eval ![t] Q ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hdt)
  have hrt : eval ![t] R ≠ 0 := right_ne_zero_of_mul hdt
  set wt : Fin d → k := fun l => eval ![t] (γn l) / eval ![t] Q
  have hdwt : eval wt ch.den ≠ 0 := fun h0 =>
    right_ne_zero_of_mul (left_ne_zero_of_mul hdt)
      (by rw [hhom1 ch.den ch.den.totalDegree le_rfl ![t] hqt, h0, mul_zero])
  let ct : k := eval ![t] Q ^ deg * ∏ j, eval wt (ch.qden j)
  have hct : ct ≠ 0 := mul_ne_zero (pow_ne_zero _ hqt)
    (Finset.prod_ne_zero_iff.mpr fun j _ => ch.qden_ne j wt hdwt)
  have hvec : (fun j => eval ![t] (Γ j)) = ct • ch.ptVec wt := funext fun j => by
    dsimp only [Γ, ct, Pi.smul_apply, smul_eq_mul]
    rw [hhom1 (PJ j) deg (Finset.le_sup (f := fun j => (PJ j).totalDegree) (Finset.mem_univ j)) ![t] hqt, hPJu wt hdwt j, mul_assoc]
  have hne : (fun j => eval ![t] (Γ j)) ≠ 0 := by
    rw [hvec]; exact smul_ne_zero hct (ch.ptVec_ne wt)
  refine ⟨hne, ?_⟩
  rw [((mkProj_eq_iff (ch.ptVec_ne wt) hne).mpr ⟨ct, hct, hvec⟩).symm]
  exact hmem t hqt hdwt hrt

/-- Irreducibility and proper-transform properties of a strict transform along a Segre-graph
blow-up defined by a regular map `φ : X \ Z → ℙ^r`. -/
lemma strictTransform_props {n r : ℕ}
    {X Z Y : Set (ProjSpace k (n + 1))} {X' : Set (ProjSpace k (stepDim n r + 1))}
    {φ : ProjSpace k (n + 1) → ProjSpace k (r + 1)}
    (hX'c : IsProjClosed X')
    (hsub : X' ⊆ {z | ∃ q ∈ X, ∃ y : ProjSpace k (r + 1), z = segre q y})
    (hgraph : ∀ q ∈ X \ Z, segre q (φ q) ∈ X')
    (huniq : ∀ z ∈ X', sFst z ∉ Z → z = segre (sFst z) (φ (sFst z)))
    (hφ_reg : IsRegularMap (X \ Z) univ φ)
    (hZc : IsProjClosed Z) (hYc : IsProjClosed Y) (hYi : IsProjIrreducible Y)
    (hYX : Y ⊆ X) (hYZ_ne : (Y \ Z).Nonempty) :
    let Y' := projClosure (X' ∩ sFst ⁻¹' (Y \ Z))
    IsProjClosed Y' ∧ IsProjIrreducible Y' ∧ Y' ⊆ X' ∧
    IsProperTransform Z X' sFst Y Y' ∧
    (∀ z ∈ Y', sFst z ∈ Y) ∧
    (∀ z ∈ X', sFst z ∉ Z → (z ∈ Y' ↔ sFst z ∈ Y)) := by
  intro Y'
  have hY'c : IsProjClosed Y' := isProjClosed_projClosure _
  have hY'X' : Y' ⊆ X' := projClosure_minimal inter_subset_left hX'c
  have hpt : IsProperTransform Z X' sFst Y Y' :=
    (inter_eq_right.mpr hY'X').symm
  have hfst : IsRegularMap X' X sFst := isRegularMap_sFst hsub
  have hpreY : IsProjClosed (X' ∩ sFst ⁻¹' Y) := by
    have ho : IsRelOpen X' (X' ∩ sFst ⁻¹' (X \ Y)) :=
      hfst.2.1 _ (isRelOpen_diff X hYc)
    rcases ho with ⟨_, F, hFc, heq⟩
    have : X' ∩ sFst ⁻¹' Y = X' ∩ F := by
      ext z; constructor
      · rintro ⟨hz, hzY⟩
        refine ⟨hz, ?_⟩; by_contra hnf
        have hm : z ∈ X' ∩ sFst ⁻¹' (X \ Y) := heq ▸ ⟨hz, hnf⟩
        exact hm.2.2 hzY
      · rintro ⟨hz, hzF⟩
        refine ⟨hz, ?_⟩; by_contra hnY
        have hm : z ∈ X' \ F := heq.subset ⟨hz, hfst.1 hz, hnY⟩
        exact hm.2 hzF
    rw [this]; exact isProjClosed_inter hX'c hFc
  have htoY : ∀ z ∈ Y', sFst z ∈ Y := fun z hz =>
    (projClosure_minimal (A := X' ∩ sFst ⁻¹' (Y \ Z)) (F := X' ∩ sFst ⁻¹' Y) (fun _ hw => ⟨hw.1, hw.2.1⟩) hpreY hz).2
  have haway : ∀ z ∈ X', sFst z ∉ Z → (z ∈ Y' ↔ sFst z ∈ Y) := fun z hz hnz =>
    ⟨htoY z, fun hY => subset_projClosure _ ⟨hz, hY, hnz⟩⟩
  have hYZ_irr : IsProjIrreducible (Y \ Z) :=
    isProjIrreducible_relOpen hYi (isRelOpen_diff Y hZc) hYZ_ne
  let ψ : ProjSpace k (n + 1) → ProjSpace k (stepDim n r + 1) := fun q => segre q (φ q)
  have hψ_reg : IsRegularMap (Y \ Z) univ ψ := by
    have hloc : ∀ q ∈ Y \ Z, IsRegularMap (Y \ Z) univ ψ := fun _ _ => by
      refine isRegularMap_of_local (φ := ψ) fun q₀ hq₀ => ?_
      rcases exists_rep (φ q₀) with ⟨w₀, hw₀⟩
      rcases Function.ne_iff.mp w₀.2 with ⟨c₀, hc₀⟩
      let Vc : Set (ProjSpace k (r + 1)) :=
        {y ∈ univ | ¬ ProjVanishes (MvPolynomial.X c₀) y}
      have hVc : IsRelOpen univ Vc := isRelOpen_nonvanish univ (MvPolynomial.isHomogeneous_X k c₀)
      have hφY : IsRegularMap (Y \ Z) (univ : Set (ProjSpace k (r + 1))) φ :=
        isRegularMap_mono hφ_reg (fun _ hq => ⟨hYX hq.1, hq.2⟩) (fun _ _ => mem_univ _) Subset.rfl
      let W : Set (ProjSpace k (n + 1)) := (Y \ Z) ∩ φ ⁻¹' Vc
      have hW : IsRelOpen (Y \ Z) W := hφY.2.1 Vc hVc
      have hq₀W : q₀ ∈ W := ⟨hq₀, mem_univ _,
        fun h => hc₀ (by simpa using h w₀ hw₀)⟩
      have hu : ∀ c : Fin (r + 1), IsRegularOn W W (coordRatio c₀ c ∘ φ) := fun c =>
        isRegularOn_comp (isRegularMap_mono hφY hW.1 (fun _ _ => mem_univ _) Subset.rfl)
          hVc (isRegularOn_coordRatio c₀ c hVc fun u hu h0 =>
            hu.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k c₀) u.2).mpr
              (by simpa using h0)))
          (isRelOpen_self W) fun _ hz => hz.2
      have hidW : IsRegularMap W (univ : Set (ProjSpace k (n + 1))) id :=
        ⟨fun _ _ => mem_univ _,
         fun V hV => isRelOpen_restrict (subset_univ W) hV,
         fun V g _ hg x hx => by
           rcases hg x hx.2 with ⟨U, e, P, Q, hU, hxU, hUV, hP, hQ, hev⟩
           exact ⟨W ∩ U, e, P, Q, isRelOpen_restrict (subset_univ W) hU, ⟨hx.1, hxU⟩,
             fun z hz => ⟨hz.1, hUV hz.2⟩, hP, hQ, fun z hz => hev z hz.2⟩⟩
      refine ⟨W, hW, hq₀W, isRegularMap_segre_pair hidW hu (fun q hq => ?_)
        (fun _ _ => mem_univ _)⟩
      rcases exists_rep (φ q) with ⟨w, hw⟩
      have hwc₀ : w.1 c₀ ≠ 0 := fun h0 =>
        hq.2.2 (hw ▸ (projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k c₀) w.2).mpr
          (by simpa using h0))
      have hne : (fun c => (coordRatio c₀ c ∘ φ) q) ≠ 0 := fun h0 => by
        have := congrFun h0 c₀
        simp only [Function.comp_apply, ← hw, coordRatio_mkProj, div_self hwc₀] at this
        exact one_ne_zero this
      refine ⟨hne, ?_⟩
      dsimp only [ψ, id]; congr 1; rw [← hw]
      refine (mkProj_eq_iff w.2 hne).mpr ⟨(w.1 c₀)⁻¹, inv_ne_zero hwc₀, ?_⟩
      ext c; simp [Function.comp_apply, ← hw, coordRatio_mkProj, div_eq_inv_mul]
    rcases hYZ_ne with ⟨q, hq⟩; exact hloc q hq
  have himg : X' ∩ sFst ⁻¹' (Y \ Z) = ψ '' (Y \ Z) := by
    ext z; constructor
    · rintro ⟨hz, hY, hnZ⟩
      exact ⟨sFst z, ⟨hY, hnZ⟩, (huniq z hz hnZ).symm⟩
    · rintro ⟨q, ⟨hY, hnZ⟩, rfl⟩
      have h := hgraph q ⟨hYX hY, hnZ⟩
      refine ⟨h, ?_⟩; dsimp only [ψ]
      rcases exists_rep q with ⟨vq, rfl⟩; rcases exists_rep (φ (mkProj vq.1 vq.2)) with ⟨wq, hwq⟩
      rw [mem_preimage, ← hwq, sFst_segre]; exact ⟨hY, hnZ⟩
  have hY'i : IsProjIrreducible Y' := by
    dsimp only [Y']; rw [himg]
    exact isProjIrreducible_projClosure (isProjIrreducible_image hYZ_irr hψ_reg)
  exact ⟨hY'c, hY'i, hY'X', hpt, htoY, haway⟩

/-- General away `RatChart` extending `ch : RatChart X 3` across a Segre-graph blow-up on `{F c₀ ≠ 0}`
for a degree-`1` homogeneous tuple `F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) k`. -/
noncomputable def awayPoly {n r : ℕ} {X : Set (ProjSpace k (n + 1))}
    (ch : RatChart X 3) (F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) k) :
    Fin (r + 1) → MvPolynomial (Fin 3) k := by
  classical
  exact fun c => aeval (fun j => ch.num j * ∏ j' ∈ Finset.univ.erase j, ch.qden j') (F c)

omit [CharZero k] in
lemma eval_awayPoly {n r : ℕ} {X : Set (ProjSpace k (n + 1))}
    (ch : RatChart X 3) {F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) k}
    (hF : ∀ c, (F c).IsHomogeneous 1) {u : Fin 3 → k} (hdu : eval u ch.den ≠ 0) (c : Fin (r + 1)) :
    eval u (awayPoly ch F c) =
      (∏ j : Fin (n + 1), eval u (ch.qden j)) * eval (ch.ptVec u) (F c) := by
  classical
  dsimp only [awayPoly]; rw [eval_aeval_eq]
  have hΦ : (fun j => eval u (ch.num j * ∏ j' ∈ Finset.univ.erase j, ch.qden j')) =
      (∏ j, eval u (ch.qden j)) • ch.ptVec u := by
    ext j; simp only [map_mul, map_prod, Pi.smul_apply, smul_eq_mul, RatChart.ptVec]
    have hqj := ch.qden_ne j u hdu
    rw [← Finset.mul_prod_erase Finset.univ (fun j' => eval u (ch.qden j')) (Finset.mem_univ j)]
    field_simp
  rw [hΦ, eval_smul_of_isHomogeneous (hF c), pow_one]

noncomputable def awayRatChart {n r : ℕ}
    {X Z : Set (ProjSpace k (n + 1))} {X' : Set (ProjSpace k (stepDim n r + 1))}
    {φ : ProjSpace k (n + 1) → ProjSpace k (r + 1)}
    (hsub : X' ⊆ {z | ∃ q ∈ X, ∃ y : ProjSpace k (r + 1), z = segre q y})
    (hgraph : ∀ q ∈ X \ Z, segre q (φ q) ∈ X')
    (huniq : ∀ z ∈ X', sFst z ∉ Z → z = segre (sFst z) (φ (sFst z)))
    (ch : RatChart X 3) (F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) k)
    (hF : ∀ c, (F c).IsHomogeneous 1)
    (hFφ : ∀ (v : NonzeroVec k (n + 1)) (hFv : (fun c => eval v.1 (F c)) ≠ 0),
      mkProj v.1 v.2 ∈ X → mkProj v.1 v.2 ∉ Z ∧
        φ (mkProj v.1 v.2) = mkProj (fun c => eval v.1 (F c)) hFv)
    (c₀ : Fin (r + 1)) (hhp₀ : awayPoly ch F c₀ ≠ 0) :
    RatChart X' 3 :=
  let Pc₀ : MvPolynomial (Fin (stepDim n r + 1)) k :=
    rename (fun j => sIdx j c₀) (F c₀)
  let U' : Set (ProjSpace k (stepDim n r + 1)) :=
    (X' ∩ sFst ⁻¹' ch.U) ∩ {z ∈ X' | ¬ ProjVanishes Pc₀ z}
  have hPc₀_hom : Pc₀.IsHomogeneous 1 := by
    have hinj : Function.Injective (fun j : Fin (n + 1) => sIdx j c₀) :=
      fun _ _ h => (sIdx_inj h).1
    intro s hs
    classical
    have hmem : s ∈ (F c₀).support.image (Finsupp.mapDomain (fun j => sIdx j c₀)) := by
      rw [← MvPolynomial.support_rename_of_injective hinj]; exact mem_support_iff.mpr hs
    rcases Finset.mem_image.mp hmem with ⟨t, ht, rfl⟩
    have h1 := hF c₀ (mem_support_iff.mp ht)
    simp only [Finsupp.weight_apply] at h1 ⊢
    change (Finsupp.mapDomain _ t).sum (fun _ e => e • 1) = _
    rw [Finsupp.sum_mapDomain_index (fun _ => zero_smul ℕ (1 : ℕ)) (fun _ _ _ => add_smul _ _ (1 : ℕ))]
    exact h1
  have hU' : IsRelOpen X' U' :=
    isRelOpen_inter ((isRegularMap_sFst hsub).2.1 ch.U ch.hU)
      (isRelOpen_nonvanish X' hPc₀_hom)
  have hseg_eq : ∀ u : Fin 3 → k, eval u (ch.den * awayPoly ch F c₀) ≠ 0 →
      ∃ hy : (fun c => eval u (awayPoly ch F c)) ≠ 0,
        mkProj (fun idx : Fin (stepDim n r + 1) =>
          let p := finProdFinEquiv.symm idx
          eval u (if p.2 = c₀ then ch.num p.1 else ch.num p.1 * awayPoly ch F p.2) /
            eval u (if p.2 = c₀ then ch.qden p.1 else ch.qden p.1 * awayPoly ch F c₀))
          (fun h0 => (one_ne_zero (α := k)) (by
            simpa [ch.num_i₀, ch.qden_i₀] using congrFun h0 (sIdx ch.i₀ c₀))) =
        segre (ch.pt u) (mkProj (fun c => eval u (awayPoly ch F c)) hy) ∧
        segre (ch.pt u) (mkProj (fun c => eval u (awayPoly ch F c)) hy) =
        segre (ch.pt u) (φ (ch.pt u)) ∧ ch.pt u ∉ Z := fun u hdu => by
    have hd := left_ne_zero_of_mul (by rwa [map_mul] at hdu)
    have hc := right_ne_zero_of_mul (by rwa [map_mul] at hdu)
    have hy : (fun c => eval u (awayPoly ch F c)) ≠ 0 := fun h0 => hc (congrFun h0 c₀)
    have hqprod : (∏ j, eval u (ch.qden j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => ch.qden_ne j u hd
    have hFc0 : eval (ch.ptVec u) (F c₀) ≠ 0 := fun h0 =>
      hc (by rw [eval_awayPoly ch hF hd c₀, h0, mul_zero])
    have hFv : (fun c => eval (ch.ptVec u) (F c)) ≠ 0 := fun h0 => hFc0 (congrFun h0 c₀)
    rcases hFφ ⟨ch.ptVec u, ch.ptVec_ne u⟩ hFv (ch.hU.1 (ch.bwd u hd)) with ⟨hnZ, hφeq⟩
    have hmk : mkProj (fun c => eval u (awayPoly ch F c)) hy =
        mkProj (fun c => eval (ch.ptVec u) (F c)) hFv :=
      ((mkProj_eq_iff hFv hy).mpr ⟨_, hqprod, funext fun c => eval_awayPoly ch hF hd c⟩).symm
    refine ⟨hy, (mkProj_eq_iff _ _).mpr ⟨eval u (awayPoly ch F c₀), hc, funext fun idx => ?_⟩,
      by rw [hmk]; exact congrArg (segre (ch.pt u)) hφeq.symm, hnZ⟩
    simp only [Pi.smul_apply, smul_eq_mul, segreVec, RatChart.ptVec]
    split_ifs with h
    · rw [h]; ring
    · rw [map_mul, map_mul]; field_simp [hc]
  extendRatChart ch U' hU' c₀ (awayPoly ch F) hhp₀
    (fun u hdu => by
      have hd := left_ne_zero_of_mul (by rwa [map_mul] at hdu)
      have hc := right_ne_zero_of_mul (by rwa [map_mul] at hdu)
      rcases hseg_eq u hdu with ⟨hy, heq1, heq2, hnZ⟩
      rw [heq1]
      have hX' : segre (ch.pt u) (mkProj (fun c => eval u (awayPoly ch F c)) hy) ∈ X' := by
        rw [heq2]; exact hgraph _ ⟨ch.hU.1 (ch.bwd u hd), hnZ⟩
      refine ⟨⟨hX', by rw [mem_preimage, sFst_segre]; exact ch.bwd u hd⟩, hX', ?_⟩
      intro h
      have h0 := h ⟨segreVec (ch.ptVec u) (fun c => eval u (awayPoly ch F c)),
        segreVec_ne_zero (ch.ptVec_ne u) hy⟩ rfl
      dsimp only [Pc₀] at h0; rw [eval_rename] at h0
      have hsm : (segreVec (ch.ptVec u) (fun c => eval u (awayPoly ch F c)) ∘
          fun j => sIdx j c₀) = eval u (awayPoly ch F c₀) • ch.ptVec u := by
        ext j; simp [segreVec, mul_comm]
      rw [hsm, eval_smul_of_isHomogeneous (hF c₀), pow_one] at h0
      have hFc0 : eval (ch.ptVec u) (F c₀) ≠ 0 := fun hf =>
        hc (by rw [eval_awayPoly ch hF hd c₀, hf, mul_zero])
      exact mul_ne_zero hc hFc0 h0)
    (fun z hz => by
      rcases hz with ⟨⟨hzX', hzU⟩, _, hnv⟩
      rcases hsub hzX' with ⟨q, hqX, y, hzeq⟩
      rcases exists_rep q with ⟨vq, rfl⟩; rcases exists_rep y with ⟨wy, rfl⟩
      have hfstq : sFst z = mkProj vq.1 vq.2 := by rw [hzeq, sFst_segre]
      rw [mem_preimage, hfstq] at hzU
      rcases ch.fwd _ hzU with ⟨u, hd, hqu⟩
      have hnv' : eval (ch.ptVec u) (F c₀) ≠ 0 := fun h0 => hnv (by
        rw [hzeq, hqu]; exact (projVanishes_segre hPc₀_hom (ch.ptVec_ne u) wy.2).mpr (by
        dsimp only [Pc₀]; rw [eval_rename]
        have hsm : (segreVec (ch.ptVec u) wy.1 ∘ fun j => sIdx j c₀) = wy.1 c₀ • ch.ptVec u := by
          ext j; simp [segreVec, mul_comm]
        rw [hsm, eval_smul_of_isHomogeneous (hF c₀), pow_one, h0, mul_zero]))
      have hqp : (∏ j, eval u (ch.qden j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => ch.qden_ne j u hd
      have hdu : eval u (ch.den * awayPoly ch F c₀) ≠ 0 := by
        rw [map_mul, eval_awayPoly ch hF hd c₀]
        exact mul_ne_zero hd (mul_ne_zero hqp hnv')
      rcases hseg_eq u hdu with ⟨_, heq1, heq2, hnZ⟩
      refine ⟨u, hdu, ?_⟩
      rw [heq1, heq2]
      have hz2 := huniq z hzX' (by rwa [hfstq, hqu])
      rwa [hfstq, hqu] at hz2)

lemma awayRatChart_mem {n r : ℕ}
    {X Z : Set (ProjSpace k (n + 1))} {X' : Set (ProjSpace k (stepDim n r + 1))}
    {φ : ProjSpace k (n + 1) → ProjSpace k (r + 1)}
    (hsub : X' ⊆ {z | ∃ q ∈ X, ∃ y : ProjSpace k (r + 1), z = segre q y})
    (hgraph : ∀ q ∈ X \ Z, segre q (φ q) ∈ X')
    (huniq : ∀ z ∈ X', sFst z ∉ Z → z = segre (sFst z) (φ (sFst z)))
    (ch : RatChart X 3) (F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) k)
    (hF : ∀ c, (F c).IsHomogeneous 1)
    (hFφ : ∀ (v : NonzeroVec k (n + 1)) (hFv : (fun c => eval v.1 (F c)) ≠ 0),
      mkProj v.1 v.2 ∈ X → mkProj v.1 v.2 ∉ Z ∧
        φ (mkProj v.1 v.2) = mkProj (fun c => eval v.1 (F c)) hFv)
    (c₀ : Fin (r + 1))
    {z : ProjSpace k (stepDim n r + 1)} (hzX' : z ∈ X') (hzU : sFst z ∈ ch.U)
    {v : NonzeroVec k (n + 1)} (hv : sFst z = mkProj v.1 v.2) (hFv : eval v.1 (F c₀) ≠ 0) :
    ∃ hhp₀ : awayPoly ch F c₀ ≠ 0,
      z ∈ (awayRatChart hsub hgraph huniq ch F hF hFφ c₀ hhp₀).U := by
  rcases ch.fwd _ hzU with ⟨u, hd, hqu⟩
  rcases (mkProj_eq_iff v.2 (ch.ptVec_ne u)).mp (hv.symm.trans hqu) with ⟨s, hs, hsu⟩
  have hFu : eval (ch.ptVec u) (F c₀) ≠ 0 := by
    rw [hsu, eval_smul_of_isHomogeneous (hF c₀), pow_one]; exact mul_ne_zero hs hFv
  have hqp : (∏ j, eval u (ch.qden j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => ch.qden_ne j u hd
  have hhp₀ : awayPoly ch F c₀ ≠ 0 := fun h0 =>
    mul_ne_zero hqp hFu (by rw [← eval_awayPoly ch hF hd c₀, h0, map_zero])
  refine ⟨hhp₀, ⟨hzX', hzU⟩, hzX', ?_⟩
  have hFnz : (fun c => eval (ch.ptVec u) (F c)) ≠ 0 := fun h0 => hFu (congrFun h0 c₀)
  rcases hFφ ⟨ch.ptVec u, ch.ptVec_ne u⟩ hFnz (ch.hU.1 (ch.bwd u hd)) with ⟨hnZ, hφeq⟩
  have hz2 : z = segre (ch.pt u) (mkProj (fun c => eval (ch.ptVec u) (F c)) hFnz) := by
    have := huniq z hzX' (by rwa [hqu]); rw [hqu] at this; exact this.trans (congrArg (segre (ch.pt u)) hφeq)
  rw [hz2]; intro hp
  have hev := hp ⟨_, segreVec_ne_zero (ch.ptVec_ne u) hFnz⟩ rfl
  rw [eval_rename] at hev
  have hsm : (segreVec (ch.ptVec u) (fun c => eval (ch.ptVec u) (F c)) ∘ fun j => sIdx j c₀) =
      eval (ch.ptVec u) (F c₀) • ch.ptVec u := by ext j; simp [segreVec, mul_comm]
  rw [hsm, eval_smul_of_isHomogeneous (hF c₀), pow_one] at hev
  exact mul_ne_zero hFu hFu hev

/-- Pull back a `DivChart` along a Segre-graph blow-up away from `Z`. -/
noncomputable def liftDivChart {n r m m' : ℕ}
    {X V W : Set (ProjSpace k (n + 1))} {base : ProjSpace k (n + 1) → ProjSpace k 4}
    {X' V' W' : Set (ProjSpace k (stepDim n r + 1))}
    (hsub : X' ⊆ {z | ∃ q ∈ X, ∃ y : ProjSpace k (r + 1), z = segre q y})
    (hbase : IsRegularMap X univ base)
    (D : DivChart X V W base m) (ch' : RatChart X' 3)
    (hUsub : ∀ z ∈ ch'.U, sFst z ∈ D.ch.U)
    (hviff : ∀ z ∈ ch'.U, sFst z ∈ V ↔ z ∈ V')
    (hwiff : ∀ z ∈ ch'.U, sFst z ∈ W ↔ z ∈ W')
    (hm : m ≤ m') :
    DivChart X' V' W' (base ∘ sFst) m' :=
  have hfst : IsRegularMap X' X sFst := isRegularMap_sFst hsub
  have hbase' : IsRegularMap X' univ (base ∘ sFst) := isRegularMap_comp hfst hbase
  have hgm : Ugen (k := k) m' ⊆ Ugen m := Ugen_anti hm
  have hUg' : IsRelOpen X' (ch'.U ∩ (base ∘ sFst) ⁻¹' Ugen m') := by
    convert isRelOpen_inter ch'.hU (hbase'.2.1 _ (isRelOpen_Ugen (k := k) m')) using 1
    ext z; simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ch'.hU.1 h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  { ch := ch'
    v := D.v ∘ sFst
    w := D.w ∘ sFst
    er := D.er ∘ sFst
    reg_v := isRegularOn_comp hfst D.ch.hU D.reg_v ch'.hU hUsub
    reg_w := isRegularOn_comp hfst D.ch.hU D.reg_w ch'.hU hUsub
    v_zero := fun z hz => (hviff z hz).symm.trans (D.v_zero _ (hUsub z hz))
    w_zero := fun z hz => (hwiff z hz).symm.trans (D.w_zero _ (hUsub z hz))
    reg_er := isRegularOn_comp hfst
      (by convert isRelOpen_inter D.ch.hU (hbase.2.1 _ (isRelOpen_Ugen (k := k) m)) using 1
          ext q; simp only [mem_inter_iff, mem_preimage]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, D.ch.hU.1 h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩)
      D.reg_er hUg' fun z ⟨hz, hzg⟩ => ⟨hUsub z hz, hgm hzg⟩
    er_ne := fun z ⟨hz, hzg⟩ => D.er_ne _ ⟨hUsub z hz, hgm hzg⟩
    fac_eq := fun z ⟨hz, hzg⟩ => D.fac_eq _ ⟨hUsub z hz, hgm hzg⟩ }

lemma liftTransCompat {n r m m' : ℕ}
    {X V W : Set (ProjSpace k (n + 1))} {base : ProjSpace k (n + 1) → ProjSpace k 4}
    {X' V' W' : Set (ProjSpace k (stepDim n r + 1))}
    (hsub : X' ⊆ {z | ∃ q ∈ X, ∃ y : ProjSpace k (r + 1), z = segre q y})
    (hbase : IsRegularMap X univ base)
    {D₁ D₂ : DivChart X V W base m} (hc : TransCompat X base m D₁ D₂)
    (ch₁' ch₂' : RatChart X' 3)
    (hU₁ : ∀ z ∈ ch₁'.U, sFst z ∈ D₁.ch.U) (hU₂ : ∀ z ∈ ch₂'.U, sFst z ∈ D₂.ch.U)
    (hv₁ : ∀ z ∈ ch₁'.U, sFst z ∈ V ↔ z ∈ V') (hw₁ : ∀ z ∈ ch₁'.U, sFst z ∈ W ↔ z ∈ W')
    (hv₂ : ∀ z ∈ ch₂'.U, sFst z ∈ V ↔ z ∈ V') (hw₂ : ∀ z ∈ ch₂'.U, sFst z ∈ W ↔ z ∈ W')
    (hm : m ≤ m') :
    TransCompat X' (base ∘ sFst) m'
      (liftDivChart hsub hbase D₁ ch₁' hU₁ hv₁ hw₁ hm)
      (liftDivChart hsub hbase D₂ ch₂' hU₂ hv₂ hw₂ hm) := by
  rcases hc with ⟨t, ht_reg, ht_ne, ht_er⟩
  have hgm : Ugen (k := k) m' ⊆ Ugen m := Ugen_anti hm
  exact ⟨t ∘ sFst,
    isRegularOn_comp (isRegularMap_sFst hsub) (isRelOpen_inter D₁.ch.hU D₂.ch.hU) ht_reg (isRelOpen_inter ch₁'.hU ch₂'.hU)
      (fun z hz => ⟨hU₁ z hz.1, hU₂ z hz.2⟩),
    fun z hz => ht_ne _ ⟨hU₁ z hz.1, hU₂ z hz.2⟩,
    fun z ⟨hz, hzg⟩ => ht_er _ ⟨⟨hU₁ z hz.1, hU₂ z hz.2⟩, hgm hzg⟩⟩

/-- Linear polynomial tuple `(f 0, f 1, f 3 - c_m f 2)` corresponding to `Hvec m`. -/
noncomputable def Hlin {N : ℕ} (m : ℕ) (f : Fin 4 → MvPolynomial (Fin N) k) :
    Fin 3 → MvPolynomial (Fin N) k :=
  ![f 0, f 1, f 3 - C (cVal m) * f 2]

omit [CharZero k] in
lemma eval_Hlin {N : ℕ} (m : ℕ) (f : Fin 4 → MvPolynomial (Fin N) k) (v : Fin N → k) (b : Fin 3) :
    eval v (Hlin m f b) = Hvec m (fun c => eval v (f c)) b := by
  fin_cases b <;> simp [Hlin, Hvec]

omit [CharZero k] in
lemma isHomogeneous_Hlin {N e : ℕ} (m : ℕ) {f : Fin 4 → MvPolynomial (Fin N) k}
    (hf : ∀ c, (f c).IsHomogeneous e) (b : Fin 3) : (Hlin m f b).IsHomogeneous e := by
  fin_cases b
  · exact hf 0
  · exact hf 1
  · exact (hf 3).sub (by rw [← zero_add e]; exact (isHomogeneous_C (Fin N) (cVal (k := k) m)).mul (hf 2))

/-- Linear polynomial tuple `(f 0 0, f 1 1, f 3 2 - c_m f 2 2, f 2 0 + c_m f 2 1)` for `Gvec m`. -/
noncomputable def Glin {N : ℕ} (m : ℕ) (f : Fin 4 → Fin 3 → MvPolynomial (Fin N) k) :
    Fin 4 → MvPolynomial (Fin N) k :=
  ![f 0 0, f 1 1, f 3 2 - C (cVal m) * f 2 2, f 2 0 + C (cVal m) * f 2 1]

omit [CharZero k] in
lemma eval_Glin {N : ℕ} (m : ℕ) (f : Fin 4 → Fin 3 → MvPolynomial (Fin N) k)
    {v : Fin N → k} {x : Fin 4 → k} {y : Fin 3 → k} {s : k}
    (hf : ∀ c b, eval v (f c b) = s * x c * y b) (d : Fin 4) :
    eval v (Glin m f d) = s * Gvec m x y d := by
  fin_cases d <;> simp [Glin, Gvec, hf] <;> ring

omit [CharZero k] in
lemma isHomogeneous_Glin {N e : ℕ} (m : ℕ) {f : Fin 4 → Fin 3 → MvPolynomial (Fin N) k}
    (hf : ∀ c b, (f c b).IsHomogeneous e) (d : Fin 4) : (Glin m f d).IsHomogeneous e := by
  fin_cases d
  · exact hf 0 0
  · exact hf 1 1
  · exact (hf 3 2).sub (by rw [← zero_add e]; exact (isHomogeneous_C (Fin N) (cVal (k := k) m)).mul (hf 2 2))
  · exact (hf 2 0).add (by rw [← zero_add e]; exact (isHomogeneous_C (Fin N) (cVal (k := k) m)).mul (hf 2 1))

/-- Substitution `RatChart` composing `ch : RatChart X 3` with `(σ, η)`. -/
def sSymm {n r : ℕ} (idx : Fin (stepDim n r + 1)) : Fin (n + 1) × Fin (r + 1) :=
  (finProdFinEquiv : Fin (n + 1) × Fin (r + 1) ≃ Fin (stepDim n r + 1)).symm idx


lemma awayRatChart_notZ {n r : ℕ}
    {X Z : Set (ProjSpace k (n + 1))} {X' : Set (ProjSpace k (stepDim n r + 1))}
    {φ : ProjSpace k (n + 1) → ProjSpace k (r + 1)}
    (hsub : X' ⊆ {z | ∃ q ∈ X, ∃ y : ProjSpace k (r + 1), z = segre q y})
    (hgraph : ∀ q ∈ X \ Z, segre q (φ q) ∈ X')
    (huniq : ∀ z ∈ X', sFst z ∉ Z → z = segre (sFst z) (φ (sFst z)))
    (ch : RatChart X 3) (F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) k)
    (hF : ∀ c, (F c).IsHomogeneous 1)
    (hFφ : ∀ (v : NonzeroVec k (n + 1)) (hFv : (fun c => eval v.1 (F c)) ≠ 0),
      mkProj v.1 v.2 ∈ X → mkProj v.1 v.2 ∉ Z ∧
        φ (mkProj v.1 v.2) = mkProj (fun c => eval v.1 (F c)) hFv)
    (c₀ : Fin (r + 1)) (hhp₀ : awayPoly ch F c₀ ≠ 0)
    {z : ProjSpace k (stepDim n r + 1)}
    (hz : z ∈ (awayRatChart hsub hgraph huniq ch F hF hFφ c₀ hhp₀).U) :
    sFst z ∉ Z := fun hZ => by
  rcases hsub hz.1.1 with ⟨q, hqX, yr, hzeq⟩
  rcases exists_rep q with ⟨v, rfl⟩; rcases exists_rep yr with ⟨y, rfl⟩
  have hfq : sFst z = mkProj v.1 v.2 := by rw [hzeq, sFst_segre]
  have hFc0 : eval v.1 (F c₀) = 0 := by
    by_contra hne
    have hFv : (fun c => eval v.1 (F c)) ≠ 0 := fun h0 => hne (congrFun h0 c₀)
    exact (hFφ v hFv hqX).1 (hfq ▸ hZ)
  refine hz.2.2 (hzeq ▸ fun u hu => ?_)
  rcases (mkProj_eq_iff (segreVec_ne_zero v.2 y.2) u.2).mp hu.symm with ⟨s, _, hsu⟩
  have hsm : (u.1 ∘ fun j => sIdx j c₀) = (s * y.1 c₀) • v.1 := by
    ext j; simp [hsu, segreVec, sIdx]; ring
  change eval u.1 (rename (fun j => sIdx j c₀) (F c₀)) = 0
  rw [eval_rename, hsm, eval_smul_of_isHomogeneous (hF c₀), pow_one, hFc0, mul_zero]

lemma sSymm_sIdx {n r : ℕ} (i : Fin (n + 1)) (j : Fin (r + 1)) :
    sSymm (sIdx i j) = (i, j) :=
  finProdFinEquiv.symm_apply_apply (i, j)

omit [CharZero k] in
lemma projVanishes_sSegre {n r e : ℕ} {P : MvPolynomial (Fin (stepDim n r + 1)) k}
    (hP : P.IsHomogeneous e) {v : Fin (n + 1) → k} {w : Fin (r + 1) → k}
    (hv : v ≠ 0) (hw : w ≠ 0) :
    ProjVanishes P (segre (mkProj v hv) (mkProj w hw)) ↔ eval (segreVec v w) P = 0 :=
  projVanishes_segre hP hv hw

/-- For any `v : Fin (n + 1) → k` with `v j₀ = 1` and `c : k`, the line
`L = {segre [v] [y] | y 0 + c * y 1 = 0}` (when Zariski-closed) is a smooth irreducible projective
curve of dimension `1`. -/
lemma isSmoothProjVariety_segreLine {n : ℕ} (hn : 3 ≤ stepDim n 2)
    {v : Fin (n + 1) → k} (hv : v ≠ 0) {j₀ : Fin (n + 1)} (hvj : v j₀ = 1) (c : k)
    {L : Set (ProjSpace k (stepDim n 2 + 1))} (hLc : IsProjClosed L)
    (hL : L = {z | ∃ y : NonzeroVec k 3, z = segre (mkProj v hv) (mkProj y.1 y.2) ∧
      y.1 0 + c * y.1 1 = 0}) :
    IsSmoothProjVariety L 1 := by
  have pZ_ne : ∀ t : k, (![-c, 1, t] : Fin 3 → k) ≠ 0 :=
    fun _ h => (one_ne_zero (α := k)) (by simpa using congrFun h 1)
  let AZ : Set (ProjSpace k (stepDim n 2 + 1)) :=
    {z | ∃ t : k, z = segre (mkProj v hv) (mkProj ![-c, 1, t] (pZ_ne t))}
  have hAZ_irr : IsProjIrreducible AZ := by
    refine ⟨⟨_, 0, rfl⟩, fun F₁ F₂ hF₁ hF₂ hsub => ?_⟩
    rcases hF₁ with ⟨S₁, hS₁, rfl⟩; rcases hF₂ with ⟨S₂, hS₂, rfl⟩
    by_contra hn'; push Not at hn'; simp only [Set.not_subset] at hn'
    rcases hn' with ⟨⟨_, ⟨t₁, rfl⟩, h1⟩, ⟨_, ⟨t₂, rfl⟩, h2⟩⟩
    simp only [projZeroLocus, mem_ofPred_eq, not_forall] at h1 h2
    rcases h1 with ⟨P₁, hP₁, hnp₁⟩; rcases h2 with ⟨P₂, hP₂, hnp₂⟩
    rcases hS₁ P₁ hP₁ with ⟨e₁, he₁⟩; rcases hS₂ P₂ hP₂ with ⟨e₂, he₂⟩
    let Φ : Fin (stepDim n 2 + 1) → MvPolynomial (Fin 1) k := fun idx =>
      C (v (sSymm idx).1) * (![C (-c), 1, MvPolynomial.X 0] (sSymm idx).2)
    have hev : ∀ (t : k) (R : MvPolynomial (Fin (stepDim n 2 + 1)) k),
        eval ![t] (aeval Φ R) = eval (segreVec v ![-c, 1, t]) R := fun t R => by
      rw [eval_aeval_eq]; refine congrArg (fun f => eval f R) (funext fun idx => ?_)
      dsimp only [Φ, segreVec, sSymm]
      generalize ((finProdFinEquiv : Fin (n + 1) × Fin 3 ≃ Fin (stepDim n 2 + 1)).symm idx).2 = a
      fin_cases a <;> simp
    have hne1 : aeval Φ P₁ ≠ 0 := fun h0 => hnp₁
      ((projVanishes_sSegre he₁ hv (pZ_ne t₁)).mpr (by rw [← hev, h0, map_zero]))
    have hne2 : aeval Φ P₂ ≠ 0 := fun h0 => hnp₂
      ((projVanishes_sSegre he₂ hv (pZ_ne t₂)).mpr (by rw [← hev, h0, map_zero]))
    rcases @exists_eval_ne_zero k _ (infinite_of_charZero k) 1 _ (mul_ne_zero hne1 hne2) with
      ⟨u, hu⟩
    have hu' : u = ![u 0] := funext fun l => by fin_cases l; rfl
    rw [hu', map_mul, hev, hev] at hu
    rcases hsub ⟨u 0, rfl⟩ with h | h
    · exact left_ne_zero_of_mul hu (h P₁ hP₁ ⟨_, segreVec_ne_zero hv (pZ_ne (u 0))⟩ rfl)
    · exact right_ne_zero_of_mul hu (h P₂ hP₂ ⟨_, segreVec_ne_zero hv (pZ_ne (u 0))⟩ rfl)
  have hcl : projClosure AZ = L := by
    refine Subset.antisymm (projClosure_minimal ?_ hLc) ?_
    · rintro _ ⟨t, rfl⟩; rw [hL]; exact ⟨⟨_, pZ_ne t⟩, rfl, by simp⟩
    · rw [hL]; rintro _ ⟨y, rfl, hlin⟩
      by_cases hy1 : y.1 1 ≠ 0
      · refine subset_projClosure AZ ⟨y.1 2 / y.1 1, ?_⟩
        congr 1; refine (mkProj_eq_iff y.2 (pZ_ne _)).mpr ⟨(y.1 1)⁻¹, inv_ne_zero hy1, ?_⟩
        have hy0 : y.1 0 = -(c * y.1 1) := eq_neg_of_add_eq_zero_left hlin
        ext a; fin_cases a <;> simp [hy0, inv_mul_cancel₀ hy1, div_eq_inv_mul]
        field_simp [hy1]
      · push Not at hy1
        have hy0 : y.1 0 = 0 := by simpa [hy1] using hlin
        have hy2 : y.1 2 ≠ 0 := fun h2 => y.2 (by ext a; fin_cases a <;> simp [hy0, hy1, h2])
        have h001 : (![(0 : k), 0, 1] : Fin 3 → k) ≠ 0 :=
          fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 2)
        have hyeq : mkProj y.1 y.2 = mkProj ![0, 0, 1] h001 :=
          (mkProj_eq_iff y.2 h001).mpr ⟨(y.1 2)⁻¹, inv_ne_zero hy2,
            funext fun a => by fin_cases a <;> simp [hy0, hy1, inv_mul_cancel₀ hy2]⟩
        rw [hyeq]
        let Γ : Fin (stepDim n 2 + 1) → MvPolynomial (Fin 1) k := fun idx =>
          C (v (sSymm idx).1) * (![C (-c) * MvPolynomial.X 0, MvPolynomial.X 0, 1] (sSymm idx).2)
        refine mem_projClosure_of_curve (segreVec_ne_zero hv h001) Γ
          (MvPolynomial.X 0) (MvPolynomial.X_ne_zero 0)
          (fun idx => by
            dsimp only [Γ, segreVec, sSymm]
            generalize ((finProdFinEquiv : Fin (n + 1) × Fin 3 ≃ Fin (stepDim n 2 + 1)).symm idx).2 = a
            fin_cases a <;> simp)
          fun t ht => ?_
        have ht' : t ≠ 0 := by simpa using ht
        have hyt : (![-c * t, t, 1] : Fin 3 → k) ≠ 0 :=
          fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 2)
        have hvec : (fun idx => eval ![t] (Γ idx)) = segreVec v ![-c * t, t, 1] := funext fun idx => by
          dsimp only [Γ, segreVec, sSymm]
          generalize ((finProdFinEquiv : Fin (n + 1) × Fin 3 ≃ Fin (stepDim n 2 + 1)).symm idx).2 = a
          fin_cases a <;> simp
        have hne : (fun idx => eval ![t] (Γ idx)) ≠ 0 := by
          rw [hvec]; exact segreVec_ne_zero hv hyt
        refine ⟨hne, t⁻¹, ?_⟩
        change mkProj (fun idx => eval ![t] (Γ idx)) hne = _
        rw [show mkProj (fun idx => eval ![t] (Γ idx)) hne =
          segre (mkProj v hv) (mkProj ![-c * t, t, 1] hyt) from
          congrArg (Quotient.mk (projSetoid k _)) (Subtype.ext hvec)]
        congr 1; refine (mkProj_eq_iff hyt (pZ_ne t⁻¹)).mpr ⟨t⁻¹, inv_ne_zero ht', funext fun a => ?_⟩
        fin_cases a
        · simp; field_simp [ht']
        · simp [inv_mul_cancel₀ ht']
        · simp
  have hLi : IsProjIrreducible L := hcl ▸ isProjIrreducible_projClosure hAZ_irr
  have mkCh : ∀ (b b' : Fin 3) (η : Fin 3 → MvPolynomial (Fin 1) k),
      b' ≠ b → η b = 1 → η b' = MvPolynomial.X 0 →
      (∀ t : k, eval ![t] (η 0) + c * eval ![t] (η 1) = 0) →
      (∀ y : NonzeroVec k 3, y.1 0 + c * y.1 1 = 0 → y.1 b ≠ 0 →
        ∀ a, eval ![y.1 b' / y.1 b] (η a) = y.1 a / y.1 b) →
      ∃ ch : RatChart L 1, ch.U = {z ∈ L | ¬ ProjVanishes (MvPolynomial.X (sIdx j₀ b)) z} :=
    fun b b' η hbb hηb hηb' hlin hrec =>
      ⟨{ U := {z ∈ L | ¬ ProjVanishes (MvPolynomial.X (sIdx j₀ b)) z}
         hU := isRelOpen_nonvanish L (MvPolynomial.isHomogeneous_X k _)
         i₀ := sIdx j₀ b
         free := ![sIdx j₀ b']
         free_inj := fun l₁ l₂ _ => Subsingleton.elim l₁ l₂
         free_ne := fun l => by fin_cases l; exact fun h => hbb (sIdx_inj h).2
         den := 1
         den_ne := one_ne_zero
         num := fun idx => C (v (sSymm idx).1) * η (sSymm idx).2
         qden := fun _ => 1
         num_i₀ := by simp [sSymm_sIdx, hvj, hηb]
         qden_i₀ := rfl
         num_free := fun l => by fin_cases l; simp [sSymm_sIdx, hvj, hηb']
         qden_free := fun _ => rfl
         qden_ne := fun _ _ _ => by simp
         bwd := fun u _ => by
           have hu : u = ![u 0] := funext fun l => by fin_cases l; rfl
           have hηu : (fun a => eval u (η a)) ≠ 0 := fun h0 =>
             (one_ne_zero (α := k)) (by simpa [hηb] using congrFun h0 b)
           have hvec : (fun j => eval u (C (v (sSymm j).1) * η (sSymm j).2) / eval u 1) =
               segreVec v (fun a => eval u (η a)) := funext fun j => by
             simp [segreVec, sSymm]
           have hmk : mkProj (fun j => eval u (C (v (sSymm j).1) * η (sSymm j).2) / eval u 1)
               (fun h0 => (one_ne_zero (α := k)) (by simpa [sSymm_sIdx, hvj, hηb] using congrFun h0 (sIdx j₀ b))) =
               segre (mkProj v hv) (mkProj _ hηu) :=
             (mkProj_eq_iff _ (segreVec_ne_zero hv hηu)).mpr ⟨1, one_ne_zero, by simpa using hvec.symm⟩
           refine ⟨by rw [hmk, hL]; exact ⟨⟨_, hηu⟩, rfl,
             show eval u (η 0) + c * eval u (η 1) = 0 by rw [hu]; exact hlin (u 0)⟩, ?_⟩
           rw [hmk, projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _) hv hηu]
           simp [segreVec, hvj, hηb]
         fwd := fun z ⟨hzL, hnv⟩ => by
           rw [hL] at hzL; rcases hzL with ⟨y, rfl, hyl⟩
           have hyb : y.1 b ≠ 0 := fun h0 => hnv
             ((projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _) hv y.2).mpr
               (by simp [segreVec, h0]))
           refine ⟨![y.1 b' / y.1 b], by simp, ?_⟩
           refine (mkProj_eq_iff (segreVec_ne_zero hv y.2) _).mpr
             ⟨(y.1 b)⁻¹, inv_ne_zero hyb, funext fun idx => ?_⟩
           dsimp only [segreVec, sSymm]
           dsimp only [sSymm, Pi.smul_apply, smul_eq_mul, segreVec]
           rw [map_mul, eval_C, map_one, div_one, hrec y hyl hyb, div_eq_inv_mul]; ring }, rfl⟩
  rcases mkCh 1 2 ![C (-c), 1, MvPolynomial.X 0] (by omega) rfl rfl (fun _ => by simp)
    (fun y hyl hy1 a => by
      have hy0 : y.1 0 = -(c * y.1 1) := eq_neg_of_add_eq_zero_left hyl
      fin_cases a
      · simp [hy0, neg_div, mul_div_cancel_right₀ _ hy1]
      · simp [div_self hy1]
      · simp) with ⟨ch1, hch1⟩
  rcases mkCh 2 1 ![C (-c) * MvPolynomial.X 0, MvPolynomial.X 0, 1] (by omega) rfl rfl
    (fun _ => by simp)
    (fun y hyl hy2 a => by
      have hy0 : y.1 0 = -(c * y.1 1) := eq_neg_of_add_eq_zero_left hyl
      fin_cases a
      · simp [hy0, neg_div, mul_div_assoc]
      · simp
      · simp [div_self hy2]) with ⟨ch2, hch2⟩
  refine isSmoothProjVariety_of_ratCharts hLc hLi (by omega) fun z hz => ?_
  have hz' := hz; rw [hL] at hz'; rcases hz' with ⟨y, rfl, hyl⟩
  by_cases hy1 : y.1 1 ≠ 0
  · exact ⟨ch1, hch1 ▸ ⟨hz, fun h => mul_ne_zero (show v j₀ ≠ 0 by rw [hvj]; exact one_ne_zero) hy1
      (by simpa [segreVec] using (projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _) hv y.2).mp h)⟩⟩
  · push Not at hy1
    have hy0 : y.1 0 = 0 := by simpa [hy1] using hyl
    have hy2 : y.1 2 ≠ 0 := fun h2 => y.2 (by ext a; fin_cases a <;> simp [hy0, hy1, h2])
    exact ⟨ch2, hch2 ▸ ⟨hz, fun h => mul_ne_zero (show v j₀ ≠ 0 by rw [hvj]; exact one_ne_zero) hy2
      (by simpa [segreVec] using (projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _) hv y.2).mp h)⟩⟩

noncomputable def substRatChart {n r : ℕ}
    {X : Set (ProjSpace k (n + 1))} {X' : Set (ProjSpace k (stepDim n r + 1))}
    (ch : RatChart X 3) (U' : Set (ProjSpace k (stepDim n r + 1))) (hU' : IsRelOpen X' U')
    (i₀' : Fin (stepDim n r + 1)) (free' : Fin 3 → Fin (stepDim n r + 1))
    (hfinj : Function.Injective free') (hfne : ∀ l, free' l ≠ i₀')
    (σ : Fin 3 → MvPolynomial (Fin 3) k) (hden : aeval σ ch.den ≠ 0)
    (η : Fin (r + 1) → MvPolynomial (Fin 3) k)
    (hni₀ : aeval σ (ch.num (sSymm i₀').1) * η (sSymm i₀').2 = 1)
    (hqi₀ : aeval σ (ch.qden (sSymm i₀').1) = 1)
    (hnfr : ∀ l, aeval σ (ch.num (sSymm (free' l)).1) * η (sSymm (free' l)).2 = MvPolynomial.X l)
    (hqfr : ∀ l, aeval σ (ch.qden (sSymm (free' l)).1) = 1)
    (hbwd : ∀ u : Fin 3 → k, eval (fun l => eval u (σ l)) ch.den ≠ 0 →
      ∀ hη : (fun c => eval u (η c)) ≠ 0,
        segre (ch.pt (fun l => eval u (σ l))) (mkProj (fun c => eval u (η c)) hη) ∈ U')
    (hfwd : ∀ z ∈ U', ∃ u : Fin 3 → k, eval (fun l => eval u (σ l)) ch.den ≠ 0 ∧
      ∃ hη : (fun c => eval u (η c)) ≠ 0,
        z = segre (ch.pt (fun l => eval u (σ l))) (mkProj (fun c => eval u (η c)) hη)) :
    RatChart X' 3 :=
  let num' : Fin (stepDim n r + 1) → MvPolynomial (Fin 3) k := fun idx =>
    aeval σ (ch.num (sSymm idx).1) * η (sSymm idx).2
  let qden' : Fin (stepDim n r + 1) → MvPolynomial (Fin 3) k := fun idx =>
    aeval σ (ch.qden (sSymm idx).1)
  have hpt_eq : ∀ u : Fin 3 → k,
      (fun idx => eval u (num' idx) / eval u (qden' idx)) =
        segreVec (ch.ptVec (fun l => eval u (σ l))) (fun c => eval u (η c)) := fun u => by
    ext idx
    simp only [num', qden', sSymm, map_mul, eval_aeval_eq, segreVec, RatChart.ptVec, mul_div_right_comm]
  have hη_ne : ∀ u : Fin 3 → k, (fun c => eval u (η c)) ≠ 0 := fun u h0 => by
    have h1 : eval u (aeval σ (ch.num (sSymm i₀').1) * η (sSymm i₀').2) = 1 := by rw [hni₀, map_one]
    rw [map_mul, congrFun h0 _, Pi.zero_apply, mul_zero] at h1; exact zero_ne_one h1
  { U := U', hU := hU', i₀ := i₀', free := free', free_inj := hfinj, free_ne := hfne,
    den := aeval σ ch.den, den_ne := hden, num := num', qden := qden',
    num_i₀ := hni₀, qden_i₀ := hqi₀, num_free := hnfr, qden_free := hqfr,
    qden_ne := fun _ u hdu => by
      dsimp only [qden']; rw [eval_aeval_eq] at hdu ⊢; exact ch.qden_ne _ _ hdu,
    bwd := fun u hdu => by
      rw [eval_aeval_eq] at hdu
      rw [mkProj_congr _ (segreVec_ne_zero (ch.ptVec_ne _) (hη_ne u)) (hpt_eq u)]
      exact hbwd u hdu (hη_ne u),
    fwd := fun z hz => by
      rcases hfwd z hz with ⟨u, hdu, hη, rfl⟩
      exact ⟨u, by rwa [eval_aeval_eq],
        mkProj_congr (segreVec_ne_zero (ch.ptVec_ne _) hη) _ (hpt_eq u).symm⟩ }

/-- Bundle capturing the odd level `2m + 1`, the next even state `2m + 2`, and both blow-ups. -/
structure TwoStepOut {k : Type*} [Field k] [CharZero k] {m : ℕ} (S : EvenState k m) where
  Z : Set (ProjSpace k (S.n + 1))
  hZX : Z ⊆ S.X
  hZs : IsSmoothProjVariety Z 0
  X' : Set (ProjSpace k (stepDim S.n 2 + 1))
  V' : Set (ProjSpace k (stepDim S.n 2 + 1))
  Z' : Set (ProjSpace k (stepDim S.n 2 + 1))
  hX's : IsSmoothProjVariety X' 3
  hbl1 : IsBlowup S.X Z X' sFst
  hpt1 : IsProperTransform Z X' sFst S.V V'
  hV' : ∃ hVp : IsPrimeDivisor X' V', ¬ IsUnmovable X' V' hVp
  hZ'X' : Z' ⊆ X'
  hZ'V' : Z' ⊆ V'
  hZ's : IsSmoothProjVariety Z' 1
  next : EvenState k (m + 1)
  hn_next : next.n = stepDim (stepDim S.n 2) 3
  hbl2 : IsBlowup X' Z' (hn_next ▸ next.X) sFst
  hpt2 : IsProperTransform Z' (hn_next ▸ next.X) sFst V' (hn_next ▸ next.V)

/-- Explicit execution of the two blow-ups `M_{2m} ← M_{2m+1} ← M_{2m+2}`:
first blow up the smooth point `Z = {q_m} ⊆ V_{2m} ∩ W_{2m}` (where `V_{2m}` and `W_{2m}` share
their tangent plane), then blow up their common smooth projective line `Z' ⊆ V_{2m+1} ∩ W_{2m+1}`
in the exceptional divisor `A_m ≅ ℙ^2` (codimension `2` in `M_{2m+1}`, codimension `1` in
`V_{2m+1}`). Both `V` and `W` retain equal multiplicity along both exceptional divisors, keeping
`[V_i] ≡_num [W_i]` with `V_i ≠ W_i` at every stage. -/
noncomputable def σAP (cm : k) : Fin 3 → Fin 3 → MvPolynomial (Fin 3) k
  | 0 => ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1,
           C cm + MvPolynomial.X 0 * MvPolynomial.X 2]
  | 1 => ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0,
           C cm + MvPolynomial.X 0 * MvPolynomial.X 2]
  | 2 => ![(MvPolynomial.X 0 - C cm) * MvPolynomial.X 1,
           (MvPolynomial.X 0 - C cm) * MvPolynomial.X 2, MvPolynomial.X 0]

noncomputable def ηAP : Fin 3 → Fin 3 → MvPolynomial (Fin 3) k
  | 0 => ![1, MvPolynomial.X 1, MvPolynomial.X 2]
  | 1 => ![MvPolynomial.X 1, 1, MvPolynomial.X 2]
  | 2 => ![MvPolynomial.X 1, MvPolynomial.X 2, 1]

def freeAP {n : ℕ} (ix : Fin 4 → Fin (n + 1)) : Fin 3 → Fin 3 → Fin (stepDim n 2 + 1)
  | 0 => ![sIdx (ix 0) 0, sIdx (ix 2) 1, sIdx (ix 2) 2]
  | 1 => ![sIdx (ix 1) 1, sIdx (ix 2) 0, sIdx (ix 2) 2]
  | 2 => ![sIdx (ix 3) 2, sIdx (ix 2) 0, sIdx (ix 2) 1]

noncomputable def vAP (cm : k) : Fin 3 → MvPolynomial (Fin 3) k
  | 0 => 1 + MvPolynomial.X 1 * (C cm + MvPolynomial.X 0 * MvPolynomial.X 2)
  | 1 => MvPolynomial.X 1 + C cm + MvPolynomial.X 0 * MvPolynomial.X 2
  | 2 => MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 0

noncomputable def wAP (cm : k) : Fin 3 → MvPolynomial (Fin 3) k
  | 0 => 1 + MvPolynomial.X 1 * (C cm + MvPolynomial.X 0 * MvPolynomial.X 2) + MvPolynomial.X 0
  | 1 => MvPolynomial.X 1 + C cm + MvPolynomial.X 0 * MvPolynomial.X 2 +
         MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2
  | 2 => MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 0 +
         (MvPolynomial.X 0 - C cm) * MvPolynomial.X 1 ^ 2

noncomputable def erAP (cm : k) : Fin 3 → MvPolynomial (Fin 3) k
  | 0 => MvPolynomial.X 0
  | 1 => MvPolynomial.X 0
  | 2 => MvPolynomial.X 0 - C cm

noncomputable def gAPP (cm : k) : Fin 3 → Fin 4 → MvPolynomial (Fin 3) k
  | 0 => ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2,
           MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2, 1 + C cm * MvPolynomial.X 1]
  | 1 => ![MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2, MvPolynomial.X 0,
           MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2, MvPolynomial.X 1 + C cm]
  | 2 => ![(MvPolynomial.X 0 - C cm) * MvPolynomial.X 1 ^ 2,
           (MvPolynomial.X 0 - C cm) * MvPolynomial.X 2 ^ 2,
           MvPolynomial.X 0 - C cm, MvPolynomial.X 1 + C cm * MvPolynomial.X 2]

omit [CharZero k] in
lemma hgAPP_eq (m : ℕ) (b : Fin 3) (u : Fin 3 → k) :
    (fun d => eval u (gAPP (cVal m) b d)) =
      Gvec m ![eval u (σAP (cVal m) b 0), eval u (σAP (cVal m) b 1), 1, eval u (σAP (cVal m) b 2)]
        (fun c => eval u (ηAP b c)) := by
  ext d; fin_cases b <;> fin_cases d <;> (simp [gAPP, Gvec, σAP, ηAP]; try ring)

omit [CharZero k] in
lemma hH_σAP (m : ℕ) (b : Fin 3) (u : Fin 3 → k) :
    Hvec m ![eval u (σAP (cVal m) b 0), eval u (σAP (cVal m) b 1), 1, eval u (σAP (cVal m) b 2)] =
      eval u (erAP (cVal m) b) • (fun c => eval u (ηAP b c)) := by
  ext c; fin_cases b <;> fin_cases c <;> simp [Hvec, σAP, ηAP, erAP]

/-- Output of the even blow-up `2m → 2m + 1` along `Z = {qm}`. -/
structure EvenStepOut {m : ℕ} (S : EvenState k m) where
  hd_um : eval (![0, 0, cVal m] : Fin 3 → k) (S.D S.α₂).ch.den ≠ 0
  hbase_qm : S.base ((S.D S.α₂).ch.pt ![0, 0, cVal m]) = basePt m
  heq_qm : ∀ q ∈ S.X, q = (S.D S.α₂).ch.pt ![0, 0, cVal m] ↔ S.base q = basePt m
  qsep : ProjSpace k (S.n + 1)
  hqsepV : qsep ∈ S.V
  hqsepW : qsep ∉ S.W
  hqsep_ne : qsep ≠ (S.D S.α₂).ch.pt ![0, 0, cVal m]
  hZX : ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set (ProjSpace k (S.n + 1))) ⊆ S.X
  hZs : IsSmoothProjVariety ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set (ProjSpace k (S.n + 1))) 0
  X' : Set (ProjSpace k (stepDim S.n 2 + 1))
  hX'_sub : X' ⊆ {z | ∃ q ∈ S.X, ∃ y : ProjSpace k 3, z = segre q y}
  hX'_mk : ∀ {q}, q ∈ S.X → ∀ (y : NonzeroVec k 3) (x : NonzeroVec k 4),
    S.base q = mkProj x.1 x.2 → (∀ a b : Fin 3, y.1 a * Hvec m x.1 b = y.1 b * Hvec m x.1 a) →
    segre q (mkProj y.1 y.2) ∈ X'
  hX'_rel : ∀ {q}, q ∈ S.X → ∀ (y : NonzeroVec k 3) (x : NonzeroVec k 4),
    segre q (mkProj y.1 y.2) ∈ X' → S.base q = mkProj x.1 x.2 →
    ∀ a b : Fin 3, y.1 a * Hvec m x.1 b = y.1 b * Hvec m x.1 a
  hX'c : IsProjClosed X'
  hX'i : IsProjIrreducible X'
  hX's : IsSmoothProjVariety X' 3
  φE : ProjSpace k (S.n + 1) → ProjSpace k 3
  hφE_eq : ∀ {q}, q ∈ S.X → ∀ (x : NonzeroVec k 4), S.base q = mkProj x.1 x.2 →
    ∀ hH : Hvec m x.1 ≠ 0,
      q ∉ ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set _) ∧ φE q = mkProj (Hvec m x.1) hH
  hFE_φ : ∀ (β : Fin (S.K + 1)) (v : NonzeroVec k (S.n + 1))
    (hFv : (fun b => eval v.1 (Hlin m (fun c => MvPolynomial.X (S.bIdx c β)) b)) ≠ 0),
    mkProj v.1 v.2 ∈ S.X →
      mkProj v.1 v.2 ∉ ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set _) ∧
      φE (mkProj v.1 v.2) = mkProj _ hFv
  hE_graph : ∀ q ∈ S.X \ {(S.D S.α₂).ch.pt ![0, 0, cVal m]}, segre q (φE q) ∈ X'
  hE_uniq : ∀ z ∈ X', sFst z ∉ ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set _) →
    z = segre (sFst z) (φE (sFst z))
  V' : Set (ProjSpace k (stepDim S.n 2 + 1))
  W' : Set (ProjSpace k (stepDim S.n 2 + 1))
  hV'c : IsProjClosed V'
  hV'i : IsProjIrreducible V'
  hV'X' : V' ⊆ X'
  hV'to : ∀ z ∈ V', sFst z ∈ S.V
  hV'away : ∀ z ∈ X', sFst z ∉ ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set _) →
    (z ∈ V' ↔ sFst z ∈ S.V)
  hW'c : IsProjClosed W'
  hW'i : IsProjIrreducible W'
  hW'X' : W' ⊆ X'
  hW'to : ∀ z ∈ W', sFst z ∈ S.W
  hW'away : ∀ z ∈ X', sFst z ∉ ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set _) →
    (z ∈ W' ↔ sFst z ∈ S.W)
  hW_out : (S.W \ {(S.D S.α₂).ch.pt ![0, 0, cVal m]}).Nonempty
  hpt1 : IsProperTransform ({(S.D S.α₂).ch.pt ![0, 0, cVal m]}) X' sFst S.V V'
  hV' : ∃ hVp : IsPrimeDivisor X' V', ¬ IsUnmovable X' V' hVp
  hbase' : IsRegularMap X' univ (S.base ∘ sFst)
  hch₂_num :
    (S.D S.α₂).ch.num (S.ix 2) = 1 ∧ (S.D S.α₂).ch.qden (S.ix 2) = 1 ∧
    (S.D S.α₂).ch.num (S.ix 0) = MvPolynomial.X 0 ∧ (S.D S.α₂).ch.qden (S.ix 0) = 1 ∧
    (S.D S.α₂).ch.num (S.ix 1) = MvPolynomial.X 1 ∧ (S.D S.α₂).ch.qden (S.ix 1) = 1 ∧
    (S.D S.α₂).ch.num (S.ix 3) = MvPolynomial.X 2 ∧ (S.D S.α₂).ch.qden (S.ix 3) = 1
  DCA : Fin 3 → DivChart X' V' W' (S.base ∘ sFst) (m + 1)
  hchCA_U : ∀ b, (DCA b).ch.U =
    {z ∈ X' ∩ sFst ⁻¹' (S.D S.α₂).ch.U |
      z ∈ X' ∧ ¬ ProjVanishes (MvPolynomial.X (sIdx (S.ix 2) b)) z}
  hchCA_den : ∀ b, (DCA b).ch.den = aeval (σAP (cVal m) b) (S.D S.α₂).ch.den
  hchCA_num : ∀ b idx, (DCA b).ch.num idx =
    aeval (σAP (cVal m) b) ((S.D S.α₂).ch.num (sSymm idx).1) * ηAP b (sSymm idx).2
  hchCA_qden : ∀ b idx, (DCA b).ch.qden idx =
    aeval (σAP (cVal m) b) ((S.D S.α₂).ch.qden (sSymm idx).1)
  hchCA_pt : ∀ (b : Fin 3) (u : Fin 3 → k),
    ∃ hη : (fun c => eval u (ηAP b c)) ≠ 0,
      (DCA b).ch.pt u = segre ((S.D S.α₂).ch.pt (fun l => eval u (σAP (cVal m) b l)))
        (mkProj (fun c => eval u (ηAP b c)) hη)
  hchCA_er_zero : ∀ (b : Fin 3) (u : Fin 3 → k), eval u (DCA b).ch.den ≠ 0 →
    (sFst ((DCA b).ch.pt u) ∈ ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set _) ↔
      eval u (erAP (cVal m) b) = 0)
  hDCA_er : ∀ b, (DCA b).er = (DCA b).ch.evalPoly (erAP (cVal m) b)
  hDCA_v : ∀ b, (DCA b).v = (DCA b).ch.evalPoly (vAP (cVal m) b)
  hDCA_w : ∀ b, (DCA b).w = (DCA b).ch.evalPoly (wAP (cVal m) b)
  hCA_er_rel : ∀ (b₁ b₂ : Fin 3) z, z ∈ (DCA b₁).ch.U ∩ (DCA b₂).ch.U →
    (DCA b₂).er z = (DCA b₁).er z * coordRatio (sIdx (S.ix 2) b₁) (sIdx (S.ix 2) b₂) z
  ιEA : Type
  DEA : ιEA → DivChart X' V' W' (S.base ∘ sFst) (m + 1)
  hEA_notZ : ∀ (t : ιEA) z, z ∈ (DEA t).ch.U →
    sFst z ∉ ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set _)
  hcov' : ∀ z ∈ X', ∃ α' : Fin 3 ⊕ ιEA, z ∈ (Sum.elim DCA DEA α').ch.U
  hcompat' : ∀ α' β' : Fin 3 ⊕ ιEA, TransCompat X' (S.base ∘ sFst) (m + 1)
    (Sum.elim DCA DEA α') (Sum.elim DCA DEA β')
  α₁' : Fin 3 ⊕ ιEA
  hden₁' : eval (0 : Fin 3 → k) (Sum.elim DCA DEA α₁').ch.den ≠ 0
  hα₁'_pt0 : ∃ y0 : NonzeroVec k 3, y0.1 1 ≠ 0 ∧
    (Sum.elim DCA DEA α₁').ch.pt 0 = segre ((S.D S.α₁).ch.pt 0) (mkProj y0.1 y0.2)
  hfst_α₁' : ∀ u : Fin 3 → k, eval u (Sum.elim DCA DEA α₁').ch.den ≠ 0 →
    eval u (S.D S.α₁).ch.den ≠ 0 ∧ sFst ((Sum.elim DCA DEA α₁').ch.pt u) = (S.D S.α₁).ch.pt u
  hv₁' : ∀ u : Fin 3 → k, eval u (Sum.elim DCA DEA α₁').ch.den ≠ 0 →
    (Sum.elim DCA DEA α₁').v ((Sum.elim DCA DEA α₁').ch.pt u) = u 2 + u 0 * u 1
  hw₁' : ∀ u : Fin 3 → k, eval u (Sum.elim DCA DEA α₁').ch.den ≠ 0 →
    (Sum.elim DCA DEA α₁').w ((Sum.elim DCA DEA α₁').ch.pt u) = u 2 + u 0 * u 1 + u 0 ^ 2

omit [CharZero k] in
lemma v3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) ⟨0, by omega⟩ = a := rfl
omit [CharZero k] in
lemma v3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) ⟨1, by omega⟩ = b := rfl
omit [CharZero k] in
lemma v3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) ⟨2, by omega⟩ = c := rfl
omit [CharZero k] in
lemma v3_2' {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
omit [CharZero k] in
lemma v4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) ⟨0, by omega⟩ = a := rfl
omit [CharZero k] in
lemma v4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) ⟨1, by omega⟩ = b := rfl
omit [CharZero k] in
lemma v4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) ⟨2, by omega⟩ = c := rfl
omit [CharZero k] in
lemma v4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) ⟨3, by omega⟩ = d := rfl
omit [CharZero k] in
lemma v4_2' {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
omit [CharZero k] in
lemma v4_3' {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

lemma RatChart.pt_mem_projClosure_of_polyCurve {n d : ℕ} {X A : Set (ProjSpace k (n + 1))}
    (ch : RatChart X d) {u : Fin d → k} (hdu : eval u ch.den ≠ 0)
    (γ : Fin d → MvPolynomial (Fin 1) k) (R : MvPolynomial (Fin 1) k) (hR : R ≠ 0)
    (h0 : ∀ l, eval 0 (γ l) = u l)
    (hmem : ∀ t : k, eval (fun l => eval ![t] (γ l)) ch.den ≠ 0 → eval ![t] R ≠ 0 →
      ch.pt (fun l => eval ![t] (γ l)) ∈ A) :
    ch.pt u ∈ projClosure A :=
  ch.pt_mem_projClosure_of_ratCurve hdu γ 1 R (by simp) hR (fun l => by simpa using h0 l)
    (fun t _ hdw hrt => by simpa using hmem t (by simpa using hdw) hrt)

lemma chart_pt_ideal_gen {N : ℕ} {X : Set (ProjSpace k (N + 1))}
    (ch : RatChart X 3) (cm : k) (hd : eval (![0, 0, cm] : Fin 3 → k) ch.den ≠ 0)
    (U' : Set (ProjSpace k (N + 1))) (f : ProjSpace k (N + 1) → k)
    (hzU' : ch.pt ![0, 0, cm] ∈ U') (hf : MemIdealSheaf X {ch.pt ![0, 0, cm]} U' f) :
    let hP : Fin 3 → MvPolynomial (Fin 3) k := ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2 - C cm]
    ∃ (W : Set (ProjSpace k (N + 1))) (a : Fin 3 → ProjSpace k (N + 1) → k),
      IsRelOpen X W ∧ ch.pt ![0, 0, cm] ∈ W ∧ W ⊆ ch.U ∩ U' ∧
      (∀ b, IsRegularOn X W (a b)) ∧
      ∀ r ∈ W, f r = ∑ b : Fin 3, a b r * ch.evalPoly (hP b) r := by
  classical
  intro hP
  rcases ch.pullback_regular hf.1 hd hzU' with ⟨W, A, B, hW, hqW, hWsub, hB0, hev⟩
  rcases hev ![0, 0, cm] hd hqW with ⟨_, hf0⟩
  rw [hf.2 _ ⟨hzU', rfl⟩, eq_comm, div_eq_zero_iff] at hf0
  let sh : Fin 3 → MvPolynomial (Fin 3) k := ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2 + C cm]
  let unsh : Fin 3 → MvPolynomial (Fin 3) k := ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2 - C cm]
  have hsh0 : eval (0 : Fin 3 → k) (aeval sh A) = 0 := by
    rw [eval_aeval_eq]
    have : (fun l => eval (0 : Fin 3 → k) (sh l)) = ![0, 0, cm] := funext fun l => by fin_cases l <;> simp [sh]
    rw [this]; exact hf0.resolve_right hB0
  rcases taylor3_origin (aeval sh A) hsh0 with ⟨p₀, p₁, p₂, hp⟩
  let p : Fin 3 → MvPolynomial (Fin 3) k := ![p₀, p₁, p₂]
  let qP : Fin 3 → MvPolynomial (Fin 3) k := fun b => aeval unsh (p b)
  let W' : Set (ProjSpace k (N + 1)) := {r ∈ W | ch.evalPoly B r ≠ 0}
  have hBreg : IsRegularOn X W (ch.evalPoly B) :=
    isRegularOn_mono (ch.isRegularOn_evalPoly B) hW fun _ hr => (hWsub hr).1
  have hW' : IsRelOpen X W' := isRelOpen_regular_ne_zero hBreg
  refine ⟨W', fun b r => ch.evalPoly (qP b) r / ch.evalPoly B r, hW',
    ⟨hqW, by rwa [ch.evalPoly_pt]⟩, fun _ hr => hWsub hr.1,
    fun b => isRegularOn_div
      (isRegularOn_mono (ch.isRegularOn_evalPoly (qP b)) hW' fun _ hr => (hWsub hr.1).1)
      (isRegularOn_mono hBreg hW' fun _ hr => hr.1) (fun _ hr => hr.2),
    fun r ⟨hrW, _⟩ => ?_⟩
  rcases ch.fwd_pt r (hWsub hrW).1 with ⟨u, hdu, rfl⟩
  rcases hev u hdu hrW with ⟨_, hfu⟩
  have hAeq : eval u A = ∑ b : Fin 3, eval u (qP b) * eval u (hP b) := by
    have h1 : eval (fun l => eval u (unsh l)) (aeval sh A) = eval u A := by
      rw [eval_aeval_eq]
      exact congrArg (fun g => eval g A) (funext fun l => by fin_cases l <;> simp [sh, unsh])
    rw [← h1, hp]; simp only [Fin.sum_univ_three, qP, p, hP, unsh, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, v3_2', eval_aeval_eq,
      map_add, map_sub, map_mul, eval_X, eval_C]; ring
  rw [hfu, hAeq, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [ch.evalPoly_pt, ← div_eq_mul_inv, div_mul_eq_mul_div]

lemma chart_line_ideal_gen {N : ℕ} {X Z : Set (ProjSpace k (N + 1))}
    (ch : RatChart X 3) (gP : Fin 4 → MvPolynomial (Fin 3) k)
    (hg0 : ∀ z ∈ ch.U ∩ Z, ∀ d, ch.evalPoly (gP d) z = 0)
    (d₀ d₁ : Fin 4) (hne01 : d₀ ≠ d₁)
    (sh unsh : Fin 3 → MvPolynomial (Fin 3) k)
    (hd₀ : unsh 0 = gP d₀) (hd₁ : unsh 1 = gP d₁)
    (hinv : ∀ (u : Fin 3 → k) (P : MvPolynomial (Fin 3) k),
      eval (fun l => eval u (unsh l)) (aeval sh P) = eval u P)
    (hZsh : ∀ t : k, eval (fun l => eval (![0, 0, t] : Fin 3 → k) (sh l)) ch.den ≠ 0 →
      ch.pt (fun l => eval (![0, 0, t] : Fin 3 → k) (sh l)) ∈ Z)
    {z : ProjSpace k (N + 1)} (hz : z ∈ ch.U ∩ Z)
    (U' : Set (ProjSpace k (N + 1))) (f : ProjSpace k (N + 1) → k)
    (hzU' : z ∈ U') (hf : MemIdealSheaf X Z U' f) :
    ∃ (W : Set (ProjSpace k (N + 1))) (a : Fin 4 → ProjSpace k (N + 1) → k),
      IsRelOpen X W ∧ z ∈ W ∧ W ⊆ ch.U ∩ U' ∧
      (∀ d, IsRegularOn X W (a d)) ∧
      ∀ r ∈ W, f r = ∑ d : Fin 4, a d r * ch.evalPoly (gP d) r := by
  classical
  rcases ch.fwd_pt z hz.1 with ⟨u₀, hdu₀, rfl⟩
  rcases ch.pullback_regular hf.1 hdu₀ hzU' with ⟨W, A, B, hW, hzuW, hWsub, hBu₀, hev⟩
  have hW_open : IsRelOpen X W := hW
  rcases hW with ⟨_, _, ⟨SW, hSW, rfl⟩, hWeq⟩
  have hnw : ch.pt u₀ ∉ projZeroLocus SW := ((hWeq ▸ hzuW : _ ∈ X \ _)).2
  simp only [projZeroLocus, mem_ofPred_eq, not_forall] at hnw
  rcases hnw with ⟨PW, hPW, hnpW⟩
  rcases hSW PW hPW with ⟨eW, heW⟩
  let Φ : Fin (N + 1) → MvPolynomial (Fin 3) k := fun j =>
    ch.num j * ∏ j' ∈ Finset.univ.erase j, ch.qden j'
  have hΦu : ∀ u : Fin 3 → k, eval u ch.den ≠ 0 →
      (fun j => eval u (Φ j)) = (∏ j, eval u (ch.qden j)) • ch.ptVec u := fun u hdu => by
    ext j; simp only [Φ, map_mul, map_prod, Pi.smul_apply, smul_eq_mul, RatChart.ptVec]
    have hqj := ch.qden_ne j u hdu
    set P0 := ∏ x ∈ Finset.univ.erase j, eval u (ch.qden x)
    rw [← Finset.mul_prod_erase Finset.univ (fun j' => eval u (ch.qden j')) (Finset.mem_univ j)]
    change eval u (ch.num j) * P0 =
      eval u (ch.qden j) * P0 * (eval u (ch.num j) / eval u (ch.qden j))
    rw [mul_comm (eval u (ch.qden j)) P0, mul_assoc, mul_div_cancel₀ _ hqj, mul_comm]
  let RW : MvPolynomial (Fin 3) k := aeval Φ PW
  have hRW_u₀ : eval u₀ RW ≠ 0 := fun h0 => hnpW ((projVanishes_mkProj_iff heW _).mpr (by
    have hqp : (∏ j, eval u₀ (ch.qden j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => ch.qden_ne j u₀ hdu₀
    rw [eval_aeval_eq, hΦu u₀ hdu₀, eval_smul_of_isHomogeneous heW] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero eW hqp)))
  have hRW_in : ∀ u : Fin 3 → k, eval u ch.den ≠ 0 → eval u RW ≠ 0 → ch.pt u ∈ W :=
    fun u hdu hrw => hWeq ▸ ⟨ch.hU.1 (ch.bwd_pt u hdu), fun hs => hrw (by
      dsimp only [RW]; rw [eval_aeval_eq, hΦu u hdu, eval_smul_of_isHomogeneous heW,
        hs PW hPW _ rfl, mul_zero])⟩
  let Dtot : MvPolynomial (Fin 3) k := ch.den * RW * B
  let Dline : MvPolynomial (Fin 1) k :=
    aeval (![0, 0, MvPolynomial.X 0] : Fin 3 → MvPolynomial (Fin 1) k) (aeval sh Dtot)
  have hu₀_0 : eval u₀ (unsh 0) = 0 := by rw [hd₀, ← ch.evalPoly_pt]; exact hg0 _ hz d₀
  have hu₀_1 : eval u₀ (unsh 1) = 0 := by rw [hd₁, ← ch.evalPoly_pt]; exact hg0 _ hz d₁
  have hDline : Dline ≠ 0 := fun h0 => by
    have h1 : eval ![eval u₀ (unsh 2)] Dline = eval u₀ Dtot := by
      dsimp only [Dline]; rw [eval_aeval_eq]
      have hfv : (fun j => eval ![eval u₀ (unsh 2)]
          ((![0, 0, MvPolynomial.X 0] : Fin 3 → MvPolynomial (Fin 1) k) j)) =
          fun l => eval u₀ (unsh l) := funext fun l => by fin_cases l <;> simp [hu₀_0, hu₀_1]
      rw [hfv]; exact hinv u₀ Dtot
    have hd0 : eval u₀ Dtot = 0 := by rw [← h1, h0, map_zero]
    simp only [Dtot, map_mul] at hd0
    exact mul_ne_zero (mul_ne_zero hdu₀ hRW_u₀) hBu₀ hd0
  rcases @taylor3_line k _ (infinite_of_charZero k) (aeval sh A) Dline hDline (fun t hdt => by
    set ut : Fin 3 → k := fun l => eval (![0, 0, t] : Fin 3 → k) (sh l)
    have hdt' : eval ut Dtot ≠ 0 := by
      have heq1 : eval ![t] Dline = eval ut Dtot := by
        dsimp only [Dline, ut]; rw [eval_aeval_eq, eval_aeval_eq]
        exact congrArg (fun g => eval g Dtot) (funext fun l => congrArg (fun r => eval r (sh l))
          (funext fun i => by fin_cases i <;> simp))
      rwa [← heq1]
    simp only [Dtot, map_mul] at hdt'
    have hdut := left_ne_zero_of_mul (left_ne_zero_of_mul hdt')
    have hrwt := right_ne_zero_of_mul (left_ne_zero_of_mul hdt')
    have hptW : ch.pt ut ∈ W := hRW_in ut hdut hrwt
    rcases hev ut hdut hptW with ⟨hbt, hft⟩
    have hf0 : f (ch.pt ut) = 0 := hf.2 _ ⟨(hWsub hptW).2, hZsh t hdut⟩
    rw [hf0, eq_comm, div_eq_zero_iff] at hft
    rw [eval_aeval_eq]; exact hft.resolve_right hbt) with ⟨p₀, p₁, hp⟩
  let W' : Set (ProjSpace k (N + 1)) := {r ∈ W | ch.evalPoly B r ≠ 0}
  have hBreg : IsRegularOn X W (ch.evalPoly B) :=
    isRegularOn_mono (ch.isRegularOn_evalPoly B) hW_open fun _ hr => (hWsub hr).1
  have hW' : IsRelOpen X W' := isRelOpen_regular_ne_zero hBreg
  let afn : Fin 4 → ProjSpace k (N + 1) → k := fun d r =>
    if d = d₀ then ch.evalPoly (aeval unsh p₀) r / ch.evalPoly B r
    else if d = d₁ then ch.evalPoly (aeval unsh p₁) r / ch.evalPoly B r
    else 0
  refine ⟨W', afn, hW', ⟨hzuW, by rwa [ch.evalPoly_pt]⟩, fun _ hr => hWsub hr.1,
    fun d => ?_, fun r ⟨hrW, hrB⟩ => ?_⟩
  · dsimp only [afn]; split_ifs
    · exact isRegularOn_div
        (isRegularOn_mono (ch.isRegularOn_evalPoly _) hW' fun _ hr => (hWsub hr.1).1)
        (isRegularOn_mono hBreg hW' fun _ hr => hr.1) fun _ hr => hr.2
    · exact isRegularOn_div
        (isRegularOn_mono (ch.isRegularOn_evalPoly _) hW' fun _ hr => (hWsub hr.1).1)
        (isRegularOn_mono hBreg hW' fun _ hr => hr.1) fun _ hr => hr.2
    · exact isRegularOn_const X W' hW' 0
  · have _ := hrB
    rcases ch.fwd_pt r (hWsub hrW).1 with ⟨u, hdu, rfl⟩
    rcases hev u hdu hrW with ⟨_, hfu⟩
    have hAeq : eval u A =
        eval u (aeval unsh p₀) * eval u (gP d₀) + eval u (aeval unsh p₁) * eval u (gP d₁) := by
      rw [← hinv u A, hp, map_add, map_mul, map_mul, eval_X, eval_X, ← eval_aeval_eq,
        ← eval_aeval_eq, hd₀, hd₁]; ring
    rw [hfu, hAeq, add_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ d₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ d₁⟩),
      Finset.sum_eq_zero (fun d hd => by
        have h1 : d ≠ d₁ := (Finset.mem_erase.mp hd).1
        have h0 : d ≠ d₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
        simp only [afn, if_neg h0, if_neg h1, zero_mul]), add_zero]
    simp only [afn, if_pos rfl, if_neg hne01.symm, if_true, ch.evalPoly_pt, div_mul_eq_mul_div]

lemma dca_v_zero {m n' : ℕ} {X' A : Set (ProjSpace k (n' + 1))}
    (hX'c : IsProjClosed X') (hAX' : A ⊆ X') (chF : Fin 3 → RatChart X' 3)
    (haway0 : ∀ (b' : Fin 3) (u : Fin 3 → k), eval u (chF b').den ≠ 0 →
      eval u (erAP (cVal m) b') ≠ 0 → eval u (vAP (cVal m) b') = 0 → (chF b').pt u ∈ A)
    (haway1 : ∀ b' : Fin 3, ∀ r ∈ (chF b').U ∩ A, (chF b').evalPoly (vAP (cVal m) b') r = 0)
    (b : Fin 3) (z : ProjSpace k (n' + 1)) (hz : z ∈ (chF b).U) :
    z ∈ projClosure A ↔ (chF b).evalPoly (vAP (cVal m) b) z = 0 := by
  let cm : k := cVal m
  have hcm : cm ≠ 0 := cVal_ne_zero m
  refine ⟨fun hVz => reg_zero_on_projClosure hX'c hAX'
    ((chF b).isRegularOn_evalPoly (vAP cm b)) (haway1 b) z ⟨hz, hVz⟩, fun hv0 => ?_⟩
  rcases (chF b).fwd_pt z hz with ⟨u, hdu, rfl⟩
  rw [RatChart.evalPoly_pt] at hv0
  by_cases her : eval u (erAP cm b) ≠ 0
  · exact subset_projClosure A (haway0 b u hdu her hv0)
  · push Not at her
    clear hz; revert u hdu hv0 her; fin_cases b <;> intro u hdu hv0 her
    · have hu0 : u 0 = 0 := by simpa [erAP] using her
      have hu1 : u 1 = -cm⁻¹ := by
        have h1 : 1 + u 1 * cm = 0 := by simpa [vAP, cm, hu0] using hv0
        field_simp [hcm]; linear_combination h1
      let Q1 : MvPolynomial (Fin 1) k := C cm + C (u 2) * MvPolynomial.X 0
      have hQ0 : eval (0 : Fin 1 → k) Q1 = cm := by simp [Q1]
      exact (chF 0).pt_mem_projClosure_of_ratCurve hdu
        ![MvPolynomial.X 0 * Q1, -1, C (u 2) * Q1] Q1 (MvPolynomial.X 0)
        (hQ0 ▸ hcm) (MvPolynomial.X_ne_zero 0)
        (fun l => by
          fin_cases l
          · change eval 0 (MvPolynomial.X 0 * Q1) / eval 0 Q1 = u 0
            rw [map_mul, eval_X, Pi.zero_apply, zero_mul, zero_div, hu0]
          · change eval 0 (-1 : MvPolynomial (Fin 1) k) / eval 0 Q1 = u 1
            rw [map_neg, map_one, hQ0, hu1, neg_div, one_div]
          · change eval 0 (C (u 2) * Q1) / eval 0 Q1 = u 2
            rw [map_mul, eval_C, hQ0, mul_div_cancel_right₀ _ hcm])
        fun t hqt hdw ht => haway0 0 _ hdw
          (by simp [erAP, mul_div_cancel_right₀ _ hqt]; simpa using ht)
          (by
            have hq : cm + u 2 * t = eval ![t] Q1 := by simp [Q1]
            simp [vAP, mul_div_cancel_right₀ _ hqt]; field_simp [hqt]; linear_combination -hq)
    · have hu0 : u 0 = 0 := by simpa [erAP] using her
      have hu1 : u 1 = -cm := by
        have h1 : u 1 + cm = 0 := by simpa [vAP, cm, hu0] using hv0
        linear_combination h1
      exact (chF 1).pt_mem_projClosure_of_curve hdu
        ![MvPolynomial.X 0, C (-cm) - C (u 2) * MvPolynomial.X 0, C (u 2)]
        (MvPolynomial.X 0) (MvPolynomial.X_ne_zero 0)
        (fun l => by fin_cases l <;> simp [hu0, hu1])
        fun t hdw ht => haway0 1 _ hdw (by simpa [erAP] using ht) (by simp [vAP, cm]; ring)
    · have hu0 : u 0 = cm := sub_eq_zero.mp (by simpa [erAP, cm] using her)
      have hu1 : u 1 = -(u 2 * cm) := eq_neg_of_add_eq_zero_left (by simpa [vAP, cm, hu0] using hv0)
      exact (chF 2).pt_mem_projClosure_of_curve hdu
        ![C cm + MvPolynomial.X 0, C (-u 2) * (C cm + MvPolynomial.X 0), C (u 2)]
        (MvPolynomial.X 0) (MvPolynomial.X_ne_zero 0)
        (fun l => by fin_cases l <;> simp [hu0, hu1])
        fun t hdw ht => haway0 2 _ hdw (by simpa [erAP, cm] using ht) (by simp [vAP, cm])

lemma dca_w_zero {m n : ℕ} {X : Set (ProjSpace k (n + 1))}
    {X' A : Set (ProjSpace k (stepDim n 2 + 1))}
    (hX'c : IsProjClosed X') (hAX' : A ⊆ X')
    (ch₂ : RatChart X 3) (hd_um : eval (![0, 0, cVal m] : Fin 3 → k) ch₂.den ≠ 0)
    (chF : Fin 3 → RatChart X' 3)
    (hdenF : ∀ b', (chF b').den = aeval (σAP (cVal m) b') ch₂.den)
    (hptF : ∀ (b' : Fin 3) (u : Fin 3 → k), ∃ hη : (fun c => eval u (ηAP b' c)) ≠ 0,
      (chF b').pt u = segre (ch₂.pt (fun l => eval u (σAP (cVal m) b' l)))
        (mkProj (fun c => eval u (ηAP b' c)) hη))
    (haway0 : ∀ (b' : Fin 3) (u : Fin 3 → k), eval u (chF b').den ≠ 0 →
      eval u (erAP (cVal m) b') ≠ 0 → eval u (wAP (cVal m) b') = 0 → (chF b').pt u ∈ A)
    (haway1 : ∀ b' : Fin 3, ∀ r ∈ (chF b').U ∩ A, (chF b').evalPoly (wAP (cVal m) b') r = 0)
    (b : Fin 3) (z : ProjSpace k (stepDim n 2 + 1)) (hz : z ∈ (chF b).U) :
    z ∈ projClosure A ↔ (chF b).evalPoly (wAP (cVal m) b) z = 0 := by
  let cm : k := cVal m
  have hcm : cm ≠ 0 := cVal_ne_zero m
  have h1_w : ∀ v : Fin 3 → k, eval v (chF 1).den ≠ 0 → v 0 = 0 → v 1 = -cm →
      (chF 1).pt v ∈ projClosure A := fun v hdv hv0 hv1 => by
    by_cases hvc : v 2 + cm ^ 2 = 0
    · exact (chF 1).pt_mem_projClosure_of_curve hdv
        ![MvPolynomial.X 0, C (-cm), C (v 2)] (MvPolynomial.X 0) (MvPolynomial.X_ne_zero 0)
        (fun l => by fin_cases l <;> simp [hv0, hv1])
        fun t hdw ht => haway0 1 _ hdw (by simpa [erAP] using ht)
          (by simp [wAP]; linear_combination t * hvc)
    · let Q1 : MvPolynomial (Fin 1) k := C (v 2) + (C (-cm) + MvPolynomial.X 0) ^ 2
      have hQ0 : eval (0 : Fin 1 → k) Q1 ≠ 0 := by simpa [Q1] using hvc
      exact (chF 1).pt_mem_projClosure_of_ratCurve hdv
        ![-MvPolynomial.X 0, (C (-cm) + MvPolynomial.X 0) * Q1, C (v 2) * Q1]
        Q1 (MvPolynomial.X 0) hQ0 (MvPolynomial.X_ne_zero 0)
        (fun l => by
          fin_cases l
          · change eval 0 (-MvPolynomial.X 0 : MvPolynomial (Fin 1) k) / eval 0 Q1 = v 0
            rw [map_neg, eval_X, Pi.zero_apply, neg_zero, zero_div, hv0]
          · change eval 0 ((C (-cm) + MvPolynomial.X 0) * Q1) / eval 0 Q1 = v 1
            rw [map_mul, mul_div_cancel_right₀ _ hQ0, map_add, eval_C, eval_X, Pi.zero_apply, add_zero, hv1]
          · change eval 0 (C (v 2) * Q1) / eval 0 Q1 = v 2
            rw [map_mul, eval_C, mul_div_cancel_right₀ _ hQ0])
        fun t hqt hdw ht => haway0 1 _ hdw
          (by simp [erAP, div_eq_zero_iff, hqt]; simpa using ht)
          (by
            have hq : eval ![t] Q1 = v 2 + (-cm + t) ^ 2 := by simp [Q1]
            simp [wAP, mul_div_cancel_right₀ _ hqt]; field_simp [hqt]; rw [hq]; ring)
  refine ⟨fun hWz => reg_zero_on_projClosure hX'c hAX'
    ((chF b).isRegularOn_evalPoly (wAP cm b)) (haway1 b) z ⟨hz, hWz⟩, fun hw0 => ?_⟩
  rcases (chF b).fwd_pt z hz with ⟨u, hdu, rfl⟩
  rw [RatChart.evalPoly_pt] at hw0
  by_cases her : eval u (erAP cm b) ≠ 0
  · exact subset_projClosure A (haway0 b u hdu her hw0)
  · push Not at her
    clear hz; revert u hdu hw0 her; fin_cases b <;> intro u hdu hw0 her
    · have hu0 : u 0 = 0 := by simpa [erAP] using her
      have hu1 : 1 + u 1 * cm = 0 := by simpa [wAP, hu0] using hw0
      have hu1_ne : u 1 ≠ 0 := fun h => by simp [h] at hu1
      have hu1_eq : u 1 = -cm⁻¹ := by field_simp [hcm]; linear_combination hu1
      let v : Fin 3 → k := ![0, -cm, u 2 / u 1]
      have hdv : eval v (chF 1).den ≠ 0 := by
        rw [hdenF 1, eval_aeval_eq]
        have hf : (fun l => eval v (σAP cm 1 l)) = ![0, 0, cVal m] :=
          funext fun l => by fin_cases l <;> simp [σAP, v, cm]
        rwa [hf]
      have heq : (chF 0).pt u = (chF 1).pt v := by
        rcases hptF 0 u with ⟨hη0, hp0⟩; rcases hptF 1 v with ⟨hη1, hp1⟩
        rw [hp0, hp1]; congr 1
        · exact congrArg ch₂.pt (funext fun l => by fin_cases l <;> simp [σAP, hu0, v])
        · refine (mkProj_eq_iff hη0 hη1).mpr ⟨(u 1)⁻¹, inv_ne_zero hu1_ne, funext fun c => ?_⟩
          fin_cases c
          · simp [ηAP, v, hu1_eq]
          · simp [ηAP, v, inv_mul_cancel₀ hu1_ne]
          · simp [ηAP, v, div_eq_inv_mul]
      exact heq ▸ h1_w v hdv rfl rfl
    · have hu0 : u 0 = 0 := by simpa [erAP] using her
      have hu1 : u 1 = -cm := by
        have h1 : u 1 + cm = 0 := by simpa [wAP, hu0] using hw0
        linear_combination h1
      exact h1_w u hdu hu0 hu1
    · have hu0 : u 0 = cm := sub_eq_zero.mp (by simpa [erAP, cm] using her)
      have hu1 : u 1 = -(u 2 * cm) := eq_neg_of_add_eq_zero_left (by simpa [wAP, cm, hu0] using hw0)
      by_cases hu2 : u 2 = 0
      · have hu10 : u 1 = 0 := by simp [hu1, hu2]
        exact (chF 2).pt_mem_projClosure_of_curve hdu
          ![C cm + MvPolynomial.X 0, 0, 0] (MvPolynomial.X 0) (MvPolynomial.X_ne_zero 0)
          (fun l => by fin_cases l <;> simp [hu0, hu10, hu2])
          fun t hdw ht => haway0 2 _ hdw (by simpa [erAP, cm] using ht) (by simp [wAP, cm])
      · let v : Fin 3 → k := ![0, -cm, (u 2)⁻¹]
        have hdv : eval v (chF 1).den ≠ 0 := by
          rw [hdenF 1, eval_aeval_eq]
          have hf : (fun l => eval v (σAP cm 1 l)) = ![0, 0, cVal m] :=
            funext fun l => by fin_cases l <;> simp [σAP, v, cm]
          rwa [hf]
        have heq : (chF 2).pt u = (chF 1).pt v := by
          rcases hptF 2 u with ⟨hη2, hp2⟩; rcases hptF 1 v with ⟨hη1, hp1⟩
          rw [hp2, hp1]; congr 1
          · exact congrArg ch₂.pt (funext fun l => by fin_cases l <;> simp [σAP, hu0, v, cm])
          · refine (mkProj_eq_iff hη2 hη1).mpr ⟨(u 2)⁻¹, inv_ne_zero hu2, funext fun c => ?_⟩
            fin_cases c
            · simp [ηAP, v, hu1]; field_simp [hu2]
            · simp [ηAP, v, inv_mul_cancel₀ hu2]
            · simp [ηAP, v]
        exact heq ▸ h1_w v hdv rfl rfl

lemma dca_er_rel {m n : ℕ} {X : Set (ProjSpace k (n + 1))}
    {X' : Set (ProjSpace k (stepDim n 2 + 1))}
    (ch₂ : RatChart X 3) (j₂ : Fin (n + 1))
    (hj₂ : ch₂.num j₂ = 1 ∧ ch₂.qden j₂ = 1)
    (chF : Fin 3 → RatChart X' 3)
    (hptF : ∀ (b : Fin 3) (u : Fin 3 → k), ∃ hη : (fun c => eval u (ηAP b c)) ≠ 0,
      (chF b).pt u = segre (ch₂.pt (fun l => eval u (σAP (cVal m) b l)))
        (mkProj (fun c => eval u (ηAP b c)) hη))
    (b₁ b₂ : Fin 3) {z : ProjSpace k (stepDim n 2 + 1)}
    (hz : z ∈ (chF b₁).U ∩ (chF b₂).U) :
    (chF b₂).evalPoly (erAP (cVal m) b₂) z =
      (chF b₁).evalPoly (erAP (cVal m) b₁) z * coordRatio (sIdx j₂ b₁) (sIdx j₂ b₂) z := by
  rcases (chF b₁).fwd_pt z hz.1 with ⟨u₁, _, rfl⟩
  rcases (chF b₂).fwd_pt _ hz.2 with ⟨u₂, _, heq⟩
  rw [heq, RatChart.evalPoly_pt, ← heq, RatChart.evalPoly_pt]
  rcases hptF b₁ u₁ with ⟨hη₁, hpt₁⟩; rcases hptF b₂ u₂ with ⟨_, hpt₂⟩
  have hcr : coordRatio (sIdx j₂ b₁) (sIdx j₂ b₂) ((chF b₁).pt u₁) = eval u₁ (ηAP b₁ b₂) := by
    rw [hpt₁]; exact (coordRatio_mkProj _ _ ⟨_, segreVec_ne_zero (ch₂.ptVec_ne _) hη₁⟩).trans (by
      have h1 : ch₂.ptVec (fun l => eval u₁ (σAP (cVal m) b₁ l)) j₂ = 1 := by
        simp [RatChart.ptVec, hj₂.1, hj₂.2]
      have h2 : eval u₁ (ηAP b₁ b₁) = 1 := by fin_cases b₁ <;> simp [ηAP]
      simp [segreVec, sIdx, h1, h2])
  rw [hcr]
  have hseq := segre_injective (hpt₁.symm.trans (heq.trans hpt₂))
  have hweq := ch₂.pt_injective hseq.1
  have h0 := congrFun hweq 0; have h1 := congrFun hweq 1; have h2 := congrFun hweq 2
  fin_cases b₁ <;> fin_cases b₂ <;> simp [σAP, ηAP, erAP] at h0 h1 h2 ⊢
  · exact h0.symm
  · exact h1.symm
  · linear_combination -h2
  · exact h0.symm
  · exact h1.symm
  · linear_combination -h2
  · exact h0.symm
  · exact h1.symm
  · linear_combination -h2

omit [CharZero k] in
lemma segre_away_blowup_chart {n r : ℕ}
    {X Z : Set (ProjSpace k (n + 1))} {X' : Set (ProjSpace k (stepDim n r + 1))}
    (hsub : X' ⊆ {z | ∃ q ∈ X, ∃ y : ProjSpace k (r + 1), z = segre q y})
    (hZc : IsProjClosed Z)
    (F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) k) (hF : ∀ c, (F c).IsHomogeneous 1)
    (hrel : ∀ (v : NonzeroVec k (n + 1)) (y : NonzeroVec k (r + 1)),
      mkProj v.1 v.2 ∈ X → segre (mkProj v.1 v.2) (mkProj y.1 y.2) ∈ X' →
      ∀ c d, y.1 c * eval v.1 (F d) = y.1 d * eval v.1 (F c))
    (hmk : ∀ (v : NonzeroVec k (n + 1)) (y : NonzeroVec k (r + 1)),
      mkProj v.1 v.2 ∈ X \ Z → (fun c => eval v.1 (F c)) ≠ 0 →
      (∀ c d, y.1 c * eval v.1 (F d) = y.1 d * eval v.1 (F c)) →
      segre (mkProj v.1 v.2) (mkProj y.1 y.2) ∈ X')
    {q₀ : ProjSpace k (n + 1)} (hq₀ : q₀ ∈ X \ Z)
    (hFne : ∀ v : NonzeroVec k (n + 1), mkProj v.1 v.2 = q₀ → (fun c => eval v.1 (F c)) ≠ 0) :
    ∃ (U₀ : Set (ProjSpace k (n + 1))) (h : Fin (r + 1) → ProjSpace k (n + 1) → k),
      IsRelOpen X U₀ ∧ q₀ ∈ U₀ ∧ (∀ c, MemIdealSheaf X Z U₀ (h c)) ∧
      (∀ q ∈ U₀, q ∈ Z ↔ ∀ c, h c q = 0) ∧
      (∀ z ∈ X', sFst z ∈ U₀ → ∃ y : NonzeroVec k (r + 1),
        z = segre (sFst z) (mkProj y.1 y.2) ∧
        ∀ c d, y.1 c * h d (sFst z) = y.1 d * h c (sFst z)) ∧
      (∀ q ∈ U₀ \ Z, ∀ y : NonzeroVec k (r + 1),
        (∀ c d, y.1 c * h d q = y.1 d * h c q) → segre q (mkProj y.1 y.2) ∈ X') ∧
      (∀ q ∈ U₀ ∩ Z, ∀ U' f, IsRelOpen X U' → q ∈ U' → MemIdealSheaf X Z U' f →
        ∃ (W : Set (ProjSpace k (n + 1))) (a : Fin (r + 1) → ProjSpace k (n + 1) → k),
          IsRelOpen X W ∧ q ∈ W ∧ W ⊆ U₀ ∩ U' ∧
          (∀ c, IsRegularOn X W (a c)) ∧
          ∀ s ∈ W, f s = ∑ c : Fin (r + 1), a c s * h c s) := by
  classical
  rcases exists_rep q₀ with ⟨v₀, rfl⟩
  rcases Function.ne_iff.mp v₀.2 with ⟨i₀, hi₀⟩
  rcases Function.ne_iff.mp (hFne v₀ rfl) with ⟨c₀, hc₀⟩
  let U₀ : Set (ProjSpace k (n + 1)) :=
    {q ∈ X \ Z | ¬ ProjVanishes (MvPolynomial.X i₀) q} ∩
      {q ∈ X \ Z | ¬ ProjVanishes (F c₀) q}
  have hU₀ : IsRelOpen X U₀ := isRelOpen_trans (isRelOpen_diff X hZc)
    (isRelOpen_inter (isRelOpen_nonvanish _ (MvPolynomial.isHomogeneous_X k i₀))
      (isRelOpen_nonvanish _ (hF c₀)))
  have hq₀U₀ : mkProj v₀.1 v₀.2 ∈ U₀ :=
    ⟨⟨hq₀, fun h => hi₀ (by simpa using h v₀ rfl)⟩, hq₀, fun h => hc₀ (h v₀ rfl)⟩
  let h : Fin (r + 1) → ProjSpace k (n + 1) → k := fun c q =>
    let v := Classical.choose (exists_rep q); eval v.1 (F c) / v.1 i₀
  have hh_mk : ∀ c (v : NonzeroVec k (n + 1)),
      h c (mkProj v.1 v.2) = eval v.1 (F c) / v.1 i₀ := fun c v => by
    dsimp only [h]; set w := Classical.choose (exists_rep (mkProj v.1 v.2))
    rcases (mkProj_eq_iff v.2 w.2).mp (Classical.choose_spec (exists_rep _)).symm with ⟨s, hs, hsw⟩
    rw [hsw, eval_smul_of_isHomogeneous (hF c), pow_one]
    simp [mul_div_mul_left _ _ hs]
  have hh_reg : ∀ c, IsRegularOn X U₀ (h c) := fun c =>
    isRegularOn_ratio hU₀ (hF c) (MvPolynomial.isHomogeneous_X k i₀) fun q hq v hv =>
      ⟨fun h0 => hq.1.2 (hv ▸ (projVanishes_mkProj_iff
        (MvPolynomial.isHomogeneous_X k i₀) v.2).mpr h0),
       by rw [← hv, eval_X]; exact (hh_mk c v).symm⟩
  have hhc₀ : ∀ q ∈ U₀, h c₀ q ≠ 0 := fun q hq => by
    rcases exists_rep q with ⟨v, rfl⟩; rw [hh_mk]
    exact div_ne_zero (fun h0 => hq.2.2 ((projVanishes_mkProj_iff (hF c₀) v.2).mpr h0))
      (fun h0 => hq.1.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k i₀) v.2).mpr
        (by simpa using h0)))
  refine ⟨U₀, h, hU₀, hq₀U₀,
    fun c => ⟨hh_reg c, fun _ ⟨hU, hZ⟩ => False.elim (hU.1.1.2 hZ)⟩,
    fun q hq => ⟨fun hZ => False.elim (hq.1.1.2 hZ), fun ha => False.elim (hhc₀ q hq (ha c₀))⟩,
    fun z hz hzU => ?_, fun q ⟨hqU, _⟩ y hy => ?_,
    fun _ ⟨hU, hZ⟩ => False.elim (hU.1.1.2 hZ)⟩
  · rcases hsub hz with ⟨q, hqX, yr, hzeq⟩
    rcases exists_rep q with ⟨v, rfl⟩; rcases exists_rep yr with ⟨y, rfl⟩
    have hfq : sFst z = mkProj v.1 v.2 := by rw [hzeq, sFst_segre]
    rw [hfq]; refine ⟨y, hzeq, fun c d => ?_⟩
    simp only [hh_mk, mul_div_assoc']; exact congrArg (· / v.1 i₀) (hrel v y hqX (hzeq ▸ hz) c d)
  · rcases exists_rep q with ⟨v, rfl⟩
    have hvi : v.1 i₀ ≠ 0 := fun h0 => hqU.1.2
      ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k i₀) v.2).mpr (by simpa using h0))
    have hFv : (fun c => eval v.1 (F c)) ≠ 0 := fun h0 =>
      hqU.2.2 ((projVanishes_mkProj_iff (hF c₀) v.2).mpr (congrFun h0 c₀))
    refine hmk v y hqU.1.1 hFv fun c d => ?_
    have hcd := hy c d; simp only [hh_mk, mul_div_assoc', div_eq_div_iff hvi hvi] at hcd
    exact mul_right_cancel₀ hvi hcd

lemma coordRatio_transCompat {N m : ℕ} {X V W : Set (ProjSpace k (N + 1))}
    {base : ProjSpace k (N + 1) → ProjSpace k 4}
    (D₁ D₂ : DivChart X V W base m) (j₁ j₂ : Fin (N + 1))
    (hnv₁ : ∀ z ∈ D₁.ch.U, ¬ ProjVanishes (MvPolynomial.X j₁) z)
    (hnv₂ : ∀ z ∈ D₂.ch.U, ¬ ProjVanishes (MvPolynomial.X j₂) z)
    (hrel : ∀ z ∈ D₁.ch.U ∩ D₂.ch.U, D₂.er z = D₁.er z * coordRatio j₁ j₂ z) :
    TransCompat X base m D₁ D₂ :=
  let hU : IsRelOpen X (D₁.ch.U ∩ D₂.ch.U) := isRelOpen_inter D₁.ch.hU D₂.ch.hU
  ⟨coordRatio j₁ j₂,
   isRegularOn_coordRatio j₁ j₂ hU (fun u hu h0 => hnv₁ _ hu.1
     ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k j₁) u.2).mpr (by simpa using h0))),
   fun z hz => by
     rcases exists_rep z with ⟨u, rfl⟩; rw [coordRatio_mkProj]
     exact div_ne_zero
       (fun h0 => hnv₂ _ hz.2 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k j₂) u.2).mpr (by simpa using h0)))
       (fun h0 => hnv₁ _ hz.1 ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k j₁) u.2).mpr (by simpa using h0))),
   fun z ⟨hz, _⟩ => hrel z hz⟩

lemma center_away_compat {n r m : ℕ}
    {X V W : Set (ProjSpace k (n + 1))} {X' V' W' : Set (ProjSpace k (stepDim n r + 1))}
    {base : ProjSpace k (n + 1) → ProjSpace k 4}
    (hsub : X' ⊆ {z | ∃ q ∈ X, ∃ y : ProjSpace k (r + 1), z = segre q y})
    {D₂ Da : DivChart X V W base m} (hcomp : TransCompat X base m D₂ Da)
    (her₂ : ∀ q ∈ D₂.ch.U, D₂.er q = 1)
    (DC DE : DivChart X' V' W' (base ∘ sFst) (m + 1))
    (her_reg : IsRegularOn X' DC.ch.U DC.er)
    (hDC_sub : ∀ z ∈ DC.ch.U, sFst z ∈ D₂.ch.U)
    (hDE_sub : ∀ z ∈ DE.ch.U, sFst z ∈ Da.ch.U)
    (hDE_er : ∀ z ∈ DE.ch.U, DE.er z = Da.er (sFst z))
    (her_ne : ∀ z ∈ DC.ch.U ∩ DE.ch.U, DC.er z ≠ 0) :
    TransCompat X' (base ∘ sFst) (m + 1) DC DE ∧
      TransCompat X' (base ∘ sFst) (m + 1) DE DC := by
  rcases hcomp with ⟨t, ht_reg, ht_ne, ht_er⟩
  have hU12 : IsRelOpen X' (DC.ch.U ∩ DE.ch.U) := isRelOpen_inter DC.ch.hU DE.ch.hU
  have hU21 : IsRelOpen X' (DE.ch.U ∩ DC.ch.U) := isRelOpen_inter DE.ch.hU DC.ch.hU
  have htr12 : IsRegularOn X' (DC.ch.U ∩ DE.ch.U) (t ∘ sFst) :=
    isRegularOn_comp (isRegularMap_sFst hsub) (isRelOpen_inter D₂.ch.hU Da.ch.hU) ht_reg hU12
      fun z hz => ⟨hDC_sub z hz.1, hDE_sub z hz.2⟩
  have htr21 : IsRegularOn X' (DE.ch.U ∩ DC.ch.U) (t ∘ sFst) :=
    isRegularOn_comp (isRegularMap_sFst hsub) (isRelOpen_inter D₂.ch.hU Da.ch.hU) ht_reg hU21
      fun z hz => ⟨hDC_sub z hz.2, hDE_sub z hz.1⟩
  refine
    ⟨⟨fun z => t (sFst z) / DC.er z,
      isRegularOn_div htr12 (isRegularOn_mono her_reg hU12 inter_subset_left) her_ne,
      fun z hz => div_ne_zero (ht_ne _ ⟨hDC_sub z hz.1, hDE_sub z hz.2⟩) (her_ne z hz),
      fun z ⟨hz, hzg⟩ => by
        have h1 := ht_er (sFst z) ⟨⟨hDC_sub z hz.1, hDE_sub z hz.2⟩, Ugen_anti (Nat.le_succ m) hzg⟩
        rw [her₂ _ (hDC_sub z hz.1), one_mul] at h1
        rw [hDE_er z hz.2, h1, mul_div_cancel₀ _ (her_ne z hz)]⟩,
     ⟨fun z => 1 / t (sFst z) * DC.er z,
      isRegularOn_mul (isRegularOn_div (isRegularOn_const X' _ hU21 1) htr21
        fun z hz => ht_ne _ ⟨hDC_sub z hz.2, hDE_sub z hz.1⟩)
        (isRegularOn_mono her_reg hU21 inter_subset_right),
      fun z hz => mul_ne_zero (one_div_ne_zero (ht_ne _ ⟨hDC_sub z hz.2, hDE_sub z hz.1⟩))
        (her_ne z ⟨hz.2, hz.1⟩),
      fun z ⟨hz, hzg⟩ => by
        have h1 := ht_er (sFst z) ⟨⟨hDC_sub z hz.2, hDE_sub z hz.1⟩, Ugen_anti (Nat.le_succ m) hzg⟩
        rw [her₂ _ (hDC_sub z hz.2), one_mul] at h1
        rw [hDE_er z hz.1, h1, ← mul_assoc,
          mul_one_div_cancel (ht_ne _ ⟨hDC_sub z hz.2, hDE_sub z hz.1⟩), one_mul]⟩⟩

/-- Output of the geometric even blow-up `X' → S.X` along `Z = {qm}` (before atlas). -/
structure EvenBlowupOut {m : ℕ} (S : EvenState k m) where
  hd_um : eval (![0, 0, cVal m] : Fin 3 → k) (S.D S.α₂).ch.den ≠ 0
  hbase_qm : S.base ((S.D S.α₂).ch.pt ![0, 0, cVal m]) = basePt m
  heq_qm : ∀ q ∈ S.X, q = (S.D S.α₂).ch.pt ![0, 0, cVal m] ↔ S.base q = basePt m
  qsep : ProjSpace k (S.n + 1)
  hqsepV : qsep ∈ S.V
  hqsepW : qsep ∉ S.W
  hqsep_ne : qsep ≠ (S.D S.α₂).ch.pt ![0, 0, cVal m]
  hZX : ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set (ProjSpace k (S.n + 1))) ⊆ S.X
  hZs : IsSmoothProjVariety ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set (ProjSpace k (S.n + 1))) 0
  X' : Set (ProjSpace k (stepDim S.n 2 + 1))
  hX'_sub : X' ⊆ {z | ∃ q ∈ S.X, ∃ y : ProjSpace k 3, z = segre q y}
  hX'_mk : ∀ {q}, q ∈ S.X → ∀ (y : NonzeroVec k 3) (x : NonzeroVec k 4),
    S.base q = mkProj x.1 x.2 → (∀ a b : Fin 3, y.1 a * Hvec m x.1 b = y.1 b * Hvec m x.1 a) →
    segre q (mkProj y.1 y.2) ∈ X'
  hX'_rel : ∀ {q}, q ∈ S.X → ∀ (y : NonzeroVec k 3) (x : NonzeroVec k 4),
    segre q (mkProj y.1 y.2) ∈ X' → S.base q = mkProj x.1 x.2 →
    ∀ a b : Fin 3, y.1 a * Hvec m x.1 b = y.1 b * Hvec m x.1 a
  hX'c : IsProjClosed X'
  hX'i : IsProjIrreducible X'
  φE : ProjSpace k (S.n + 1) → ProjSpace k 3
  hφE_eq : ∀ {q}, q ∈ S.X → ∀ (x : NonzeroVec k 4), S.base q = mkProj x.1 x.2 →
    ∀ hH : Hvec m x.1 ≠ 0,
      q ∉ ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set _) ∧ φE q = mkProj (Hvec m x.1) hH
  hFE_φ : ∀ (β : Fin (S.K + 1)) (v : NonzeroVec k (S.n + 1))
    (hFv : (fun b => eval v.1 (Hlin m (fun c => MvPolynomial.X (S.bIdx c β)) b)) ≠ 0),
    mkProj v.1 v.2 ∈ S.X →
      mkProj v.1 v.2 ∉ ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set _) ∧
      φE (mkProj v.1 v.2) = mkProj _ hFv
  hE_graph : ∀ q ∈ S.X \ {(S.D S.α₂).ch.pt ![0, 0, cVal m]}, segre q (φE q) ∈ X'
  hE_uniq : ∀ z ∈ X', sFst z ∉ ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set _) →
    z = segre (sFst z) (φE (sFst z))
  V' : Set (ProjSpace k (stepDim S.n 2 + 1))
  W' : Set (ProjSpace k (stepDim S.n 2 + 1))
  hV'_def : V' = projClosure (X' ∩ sFst ⁻¹' (S.V \ {(S.D S.α₂).ch.pt ![0, 0, cVal m]}))
  hW'_def : W' = projClosure (X' ∩ sFst ⁻¹' (S.W \ {(S.D S.α₂).ch.pt ![0, 0, cVal m]}))
  hV'c : IsProjClosed V'
  hV'i : IsProjIrreducible V'
  hV'X' : V' ⊆ X'
  hV'to : ∀ z ∈ V', sFst z ∈ S.V
  hV'away : ∀ z ∈ X', sFst z ∉ ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set _) →
    (z ∈ V' ↔ sFst z ∈ S.V)
  hW'c : IsProjClosed W'
  hW'i : IsProjIrreducible W'
  hW'X' : W' ⊆ X'
  hW'to : ∀ z ∈ W', sFst z ∈ S.W
  hW'away : ∀ z ∈ X', sFst z ∉ ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set _) →
    (z ∈ W' ↔ sFst z ∈ S.W)
  hW_out : (S.W \ {(S.D S.α₂).ch.pt ![0, 0, cVal m]}).Nonempty
  hpt1 : IsProperTransform ({(S.D S.α₂).ch.pt ![0, 0, cVal m]}) X' sFst S.V V'
  hsep' : ∃ z ∈ V', z ∉ W'

noncomputable def evenBlowup (m : ℕ) (S : EvenState k m) : EvenBlowupOut S := by
  classical
  let cm : k := cVal m
  have hcm : cm ≠ 0 := cVal_ne_zero m
  let ch₂ : RatChart S.X 3 := (S.D S.α₂).ch
  let um : Fin 3 → k := ![0, 0, cm]
  have hd_um : eval um ch₂.den ≠ 0 :=
    (S.hden₂_iff um).mpr fun l hl h => Nat.ne_of_gt hl (cVal_injective (k := k) h)
  let qm : ProjSpace k (S.n + 1) := ch₂.pt um
  have hqmU₂ : qm ∈ ch₂.U := ch₂.bwd_pt um hd_um
  have hqmX : qm ∈ S.X := ch₂.hU.1 hqmU₂
  have hbase_qm : S.base qm = basePt m := by
    rw [S.hbase₂ um hd_um]; rfl
  have hbm_Ugen : basePt (k := k) m ∈ Uline m := by
    refine ⟨mem_univ _,
      fun h => (one_ne_zero (α := k)) (by simpa [basePtVec] using h ⟨_, basePtVec_ne m⟩ rfl),
      fun l hl h => Nat.ne_of_gt hl (cVal_injective (k := k) ?_)⟩
    have h0 := h ⟨basePtVec (k := k) m, basePtVec_ne m⟩ rfl
    simp only [map_sub, map_mul, eval_X, eval_C, basePtVec, Matrix.cons_val, mul_one,
      sub_eq_zero] at h0
    exact h0
  have heq_qm : ∀ q ∈ S.X, q = qm ↔ S.base q = basePt m := fun q hq => by
    refine ⟨fun h => h ▸ hbase_qm, fun hb => ?_⟩
    have hqU : q ∈ ch₂.U := by rw [S.hU₂]; refine ⟨hq, ?_⟩; rw [mem_preimage, hb]; exact hbm_Ugen
    rcases ch₂.fwd_pt q hqU with ⟨u, hdu, hqu⟩
    have hbu : S.base q = _ := (congrArg S.base hqu).trans (S.hbase₂ u hdu)
    rw [hbu] at hb; rw [hqu]
    rcases (mkProj_eq_iff _ (basePtVec_ne m)).mp hb with ⟨c, _, hc⟩
    have hc1 : c = 1 := by simpa [basePtVec] using (congrFun hc 2).symm
    have hu : u = um := by
      ext l; fin_cases l
      · simpa [basePtVec, hc1, um] using (congrFun hc 0).symm
      · simpa [basePtVec, hc1, um] using (congrFun hc 1).symm
      · simpa [basePtVec, hc1, um] using (congrFun hc 3).symm
    rw [hu]
  have hqmW : qm ∈ S.W :=
    ((S.D S.α₂).w_zero qm hqmU₂).mpr (by rw [S.hw₂ um hd_um]; simp [um])
  let qsep : ProjSpace k (S.n + 1) := Classical.choose S.hsep
  have hqsepV : qsep ∈ S.V := (Classical.choose_spec S.hsep).1
  have hqsepW : qsep ∉ S.W := (Classical.choose_spec S.hsep).2
  have hqsep_ne : qsep ≠ qm := fun h => hqsepW (h ▸ hqmW)
  -- Center `Z = {qm}`
  let Z : Set (ProjSpace k (S.n + 1)) := {qm}
  have hZc : IsProjClosed Z := isProjClosed_singleton qm
  have hZX : Z ⊆ S.X := fun _ h => h.symm ▸ hqmX
  have hZs : IsSmoothProjVariety Z 0 := isSmoothProjVariety_singleton qm
  have hZssub : Z ⊂ S.X := ssubset_iff_subset_ne.mpr
    ⟨hZX, fun h => hqsep_ne (mem_singleton_iff.mp (show qsep ∈ Z from h.symm ▸ S.hVX hqsepV))⟩
  -- =========================================================================
  -- PART A: EVEN BLOW-UP `2m → 2m + 1` (point `Z = {qm}` via `Hvec m`)
  -- =========================================================================
  let n' : ℕ := stepDim S.n 2
  have hn' : 3 ≤ n' := by have := S.hn; dsimp only [n', stepDim]; omega
  let X' : Set (ProjSpace k (n' + 1)) :=
    {z | ∃ q ∈ S.X, ∃ (y : NonzeroVec k 3) (x : NonzeroVec k 4),
      z = segre q (mkProj y.1 y.2) ∧ S.base q = mkProj x.1 x.2 ∧
      ∀ a b : Fin 3, y.1 a * Hvec m x.1 b = y.1 b * Hvec m x.1 a}
  have hX'_sub : X' ⊆ {z | ∃ q ∈ S.X, ∃ y : ProjSpace k 3, z = segre q y} :=
    fun _ ⟨q, hq, y, _, hz, _, _⟩ => ⟨q, hq, mkProj y.1 y.2, hz⟩
  have hX'_rel : ∀ {q} (hq : q ∈ S.X) (y : NonzeroVec k 3) (x : NonzeroVec k 4),
      segre q (mkProj y.1 y.2) ∈ X' → S.base q = mkProj x.1 x.2 →
      ∀ a b : Fin 3, y.1 a * Hvec m x.1 b = y.1 b * Hvec m x.1 a := by
    intro q _ y x ⟨q', _, y', x', heq, hbq', hrel⟩ hbq a b
    rcases segre_injective heq with ⟨rfl, hyy⟩
    rcases (mkProj_eq_iff y'.2 y.2).mp hyy.symm with ⟨cy, _, hcy⟩
    rcases (mkProj_eq_iff x'.2 x.2).mp (hbq'.symm.trans hbq) with ⟨cx, _, hcx⟩
    simp only [hcy, hcx, Pi.smul_apply, smul_eq_mul, Hvec_smul]
    have := hrel a b
    calc cy * y'.1 a * (cx * Hvec m x'.1 b) = cy * cx * (y'.1 a * Hvec m x'.1 b) := by ring
      _ = cy * cx * (y'.1 b * Hvec m x'.1 a) := by rw [this]
      _ = cy * y'.1 b * (cx * Hvec m x'.1 a) := by ring
  have hX'c : IsProjClosed X' := by
    let SH : Set (MvPolynomial (Fin (n' + 1)) k) :=
      {P | ∃ (β : Fin (S.K + 1)) (a b : Fin 3),
        P = Hlin m (fun c => MvPolynomial.X (sIdx (S.bIdx c β) a)) b -
            Hlin m (fun c => MvPolynomial.X (sIdx (S.bIdx c β) b)) a}
    have hSH : ∀ P ∈ SH, ∃ e, P.IsHomogeneous e := by
      rintro _ ⟨β, a, b, rfl⟩
      exact ⟨1, (isHomogeneous_Hlin m (fun _ => MvPolynomial.isHomogeneous_X k _) b).sub
        (isHomogeneous_Hlin m (fun _ => MvPolynomial.isHomogeneous_X k _) a)⟩
    have heq : X' = {z | ∃ q ∈ S.X, ∃ r : ProjSpace k 3, z = segre q r} ∩ projZeroLocus SH := by
      ext z; constructor
      · rintro ⟨q, hq, y, x, rfl, hbx, hrel⟩
        refine ⟨⟨q, hq, _, rfl⟩, ?_⟩
        rintro _ ⟨β, a, b, rfl⟩
        rcases exists_rep q with ⟨v, rfl⟩
        rcases S.hbase_bIdx v hq with ⟨x', aux, hbx', hvx⟩
        rcases (mkProj_eq_iff x.2 x'.2).mp (hbx.symm.trans hbx') with ⟨cx, _, hcx'⟩
        rw [projVanishes_segre ((hSH _ ⟨β, a, b, rfl⟩).choose_spec) v.2 y.2]
        simp only [map_sub, eval_Hlin]
        have h1 : (fun c => eval (segreVec v.1 y.1) (MvPolynomial.X (sIdx (S.bIdx c β) a))) =
            (cx * aux.1 β * y.1 a) • x.1 := by ext c; simp [segreVec, hvx, hcx']; ring
        have h2 : (fun c => eval (segreVec v.1 y.1) (MvPolynomial.X (sIdx (S.bIdx c β) b))) =
            (cx * aux.1 β * y.1 b) • x.1 := by ext c; simp [segreVec, hvx, hcx']; ring
        rw [h1, h2, Hvec_smul, Hvec_smul]; simp only [Pi.smul_apply, smul_eq_mul]
        have := hrel a b
        calc cx * aux.1 β * y.1 a * Hvec m x.1 b - cx * aux.1 β * y.1 b * Hvec m x.1 a
            = cx * aux.1 β * (y.1 a * Hvec m x.1 b - y.1 b * Hvec m x.1 a) := by ring
          _ = 0 := by rw [sub_eq_zero.mpr this, mul_zero]
      · rintro ⟨⟨q, hq, r, rfl⟩, hvan⟩
        rcases exists_rep q with ⟨v, rfl⟩; rcases exists_rep r with ⟨y, rfl⟩
        rcases S.hbase_bIdx v hq with ⟨x, aux, hbx, hvx⟩
        rcases Function.ne_iff.mp aux.2 with ⟨β, hβ⟩
        refine ⟨_, hq, y, x, rfl, hbx, fun a b => ?_⟩
        have h0 := hvan _ ⟨β, a, b, rfl⟩ ⟨_, segreVec_ne_zero v.2 y.2⟩ rfl
        simp only [map_sub, eval_Hlin] at h0
        have h1 : (fun c => eval (segreVec v.1 y.1) (MvPolynomial.X (sIdx (S.bIdx c β) a))) =
            (aux.1 β * y.1 a) • x.1 := by ext c; simp [segreVec, hvx]; ring
        have h2 : (fun c => eval (segreVec v.1 y.1) (MvPolynomial.X (sIdx (S.bIdx c β) b))) =
            (aux.1 β * y.1 b) • x.1 := by ext c; simp [segreVec, hvx]; ring
        rw [h1, h2, Hvec_smul, Hvec_smul] at h0
        simp only [Pi.smul_apply, smul_eq_mul] at h0
        have hmul : aux.1 β * (y.1 a * Hvec m x.1 b - y.1 b * Hvec m x.1 a) = 0 := by
          linear_combination h0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hβ)
    rw [heq]
    exact isProjClosed_inter (isProjClosed_segrePreimage S.hXc) ⟨SH, hSH, rfl⟩
  -- Rational map `φE : S.X \ Z → ℙ^2` and linear forms `FE β`
  let φE : ProjSpace k (S.n + 1) → ProjSpace k 3 := fun q =>
    let x := Classical.choose (exists_rep (S.base q))
    if h : Hvec m x.1 ≠ 0 then mkProj (Hvec m x.1) h
    else mkProj ![1, 0, 0] (fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 0))
  have hφE_eq : ∀ {q} (hq : q ∈ S.X) (x : NonzeroVec k 4) (hbx : S.base q = mkProj x.1 x.2)
      (hH : Hvec m x.1 ≠ 0), q ∉ Z ∧ φE q = mkProj (Hvec m x.1) hH := fun {q} hq x hbx hH => by
    have hnZ : q ∉ Z := fun h => hH ((Hvec_eq_zero_iff m x.2).mpr (hbx.symm.trans ((heq_qm _ hq).mp h)))
    refine ⟨hnZ, ?_⟩
    dsimp only [φE]
    set x' := Classical.choose (exists_rep (S.base q))
    have hx' : mkProj x'.1 x'.2 = S.base q := Classical.choose_spec (exists_rep _)
    rcases (mkProj_eq_iff x.2 x'.2).mp (hbx.symm.trans hx'.symm) with ⟨c, hc, hcx⟩
    have hH' : Hvec m x'.1 ≠ 0 := by rw [hcx, Hvec_smul]; exact smul_ne_zero hc hH
    change (if h : Hvec m x'.1 ≠ 0 then mkProj (Hvec m x'.1) h else _) = _
    rw [dif_pos hH']
    exact ((mkProj_eq_iff hH hH').mpr ⟨c, hc, by rw [hcx, Hvec_smul]⟩).symm
  let FE : Fin (S.K + 1) → Fin 3 → MvPolynomial (Fin (S.n + 1)) k := fun β =>
    Hlin m (fun c => MvPolynomial.X (S.bIdx c β))
  have hFE_hom : ∀ β b, (FE β b).IsHomogeneous 1 := fun β =>
    isHomogeneous_Hlin m fun _ => MvPolynomial.isHomogeneous_X k _
  have hFE_eval : ∀ (β : Fin (S.K + 1)) (v : NonzeroVec k (S.n + 1)) (x : NonzeroVec k 4)
      (aux : NonzeroVec k (S.K + 1)),
      (∀ c γ, v.1 (S.bIdx c γ) = x.1 c * aux.1 γ) →
      (fun b => eval v.1 (FE β b)) = aux.1 β • Hvec m x.1 := fun β v x aux hvx => by
    ext b; dsimp only [FE]; rw [eval_Hlin]
    have : (fun c => eval v.1 (MvPolynomial.X (S.bIdx c β))) = aux.1 β • x.1 := by
      ext c; simp [hvx c β, mul_comm]
    rw [this, Hvec_smul]
  have hFE_φ : ∀ (β : Fin (S.K + 1)) (v : NonzeroVec k (S.n + 1))
      (hFv : (fun b => eval v.1 (FE β b)) ≠ 0),
      mkProj v.1 v.2 ∈ S.X → mkProj v.1 v.2 ∉ Z ∧
        φE (mkProj v.1 v.2) = mkProj (fun b => eval v.1 (FE β b)) hFv := fun β v hFv hvX => by
    rcases S.hbase_bIdx v hvX with ⟨x, aux, hbx, hvx⟩
    have hev := hFE_eval β v x aux hvx
    have hβ : aux.1 β ≠ 0 := fun h0 => hFv (by simp [hev, h0])
    have hH : Hvec m x.1 ≠ 0 := fun h0 => hFv (by simp [hev, h0])
    rcases hφE_eq hvX x hbx hH with ⟨hnZ, hφ⟩
    exact ⟨hnZ, hφ.trans ((mkProj_eq_iff hH hFv).mpr ⟨aux.1 β, hβ, hev⟩)⟩
  have hφE_reg : IsRegularMap (S.X \ Z) univ φE := by
    refine isRegularMap_of_local_homog (fun _ _ => mem_univ _) fun q ⟨hqX, hqZ⟩ => ?_
    rcases exists_rep q with ⟨v, rfl⟩
    rcases S.hbase_bIdx v hqX with ⟨x, aux, hbx, hvx⟩
    rcases Function.ne_iff.mp aux.2 with ⟨β, hβ⟩
    have hH : Hvec m x.1 ≠ 0 := fun h0 =>
      hqZ ((heq_qm _ hqX).mpr (hbx.trans ((Hvec_eq_zero_iff m x.2).mp h0)))
    rcases Function.ne_iff.mp hH with ⟨b₀, hb₀⟩
    refine ⟨{r ∈ S.X \ Z | ¬ ProjVanishes (FE β b₀) r}, 1, FE β,
      isRelOpen_nonvanish _ (hFE_hom β b₀),
      ⟨⟨hqX, hqZ⟩, fun h => mul_ne_zero hβ hb₀ (by
        have := h v rfl; rwa [congrFun (hFE_eval β v x aux hvx) b₀] at this)⟩,
      hFE_hom β, fun u ⟨⟨huX, _⟩, hnu⟩ => ?_⟩
    have hne : (fun b => eval u.1 (FE β b)) ≠ 0 := fun h0 =>
      hnu ((projVanishes_mkProj_iff (hFE_hom β b₀) u.2).mpr (congrFun h0 b₀))
    exact ⟨hne, (hFE_φ β u hne huX).2⟩
  have hE_graph : ∀ q ∈ S.X \ Z, segre q (φE q) ∈ X' := fun q ⟨hqX, hqZ⟩ => by
    rcases exists_rep (S.base q) with ⟨x, hbx⟩
    have hH : Hvec m x.1 ≠ 0 := fun h0 =>
      hqZ ((heq_qm q hqX).mpr (hbx.symm.trans ((Hvec_eq_zero_iff m x.2).mp h0)))
    rw [(hφE_eq hqX x hbx.symm hH).2]
    exact ⟨q, hqX, ⟨Hvec m x.1, hH⟩, x, rfl, hbx.symm, fun a b => mul_comm _ _⟩
  have hE_uniq : ∀ z ∈ X', sFst z ∉ Z → z = segre (sFst z) (φE (sFst z)) := by
    rintro _ ⟨q, hqX, y, x, rfl, hbx, hrel⟩ hnZ
    rw [sFst_segre] at hnZ ⊢
    have hH : Hvec m x.1 ≠ 0 := fun h0 =>
      hnZ ((heq_qm q hqX).mpr (hbx.trans ((Hvec_eq_zero_iff m x.2).mp h0)))
    rw [(hφE_eq hqX x hbx hH).2]; congr 1
    rcases Function.ne_iff.mp hH with ⟨b₀, hb₀⟩
    rcases Function.ne_iff.mp y.2 with ⟨a₀, ha₀⟩
    have hyb₀ : y.1 b₀ ≠ 0 := fun h0 => mul_ne_zero ha₀ hb₀ (by rw [hrel a₀ b₀, h0, zero_mul])
    exact (mkProj_eq_iff y.2 hH).mpr ⟨Hvec m x.1 b₀ / y.1 b₀, div_ne_zero hb₀ hyb₀, funext fun a => by
      simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hyb₀]
      linear_combination -(hrel a b₀)⟩
  -- `X' = projClosure (X' ∩ sFst ⁻¹' (S.X \ Z))`, hence irreducible.
  have hX'_cl : X' = projClosure (X' ∩ sFst ⁻¹' (S.X \ Z)) := by
    refine Subset.antisymm ?_ (projClosure_minimal inter_subset_left hX'c)
    rintro z ⟨q, hqX, y, x, rfl, hbx, hrel⟩
    by_cases hqZ : q = qm
    · subst hqZ
      -- Curve `t ↦ segre (ch₂.pt .[t y_0, t y_1, cm + t y_2]) y`.
      let γ : Fin 3 → MvPolynomial (Fin 1) k :=
        ![C (y.1 0) * MvPolynomial.X 0, C (y.1 1) * MvPolynomial.X 0,
          C cm + C (y.1 2) * MvPolynomial.X 0]
      let Φq : Fin (S.n + 1) → MvPolynomial (Fin 1) k := fun j =>
        aeval γ (ch₂.num j * ∏ j' ∈ Finset.univ.erase j, ch₂.qden j')
      let Γ : Fin (n' + 1) → MvPolynomial (Fin 1) k := fun idx =>
        let p := finProdFinEquiv.symm idx; Φq p.1 * C (y.1 p.2)
      have hγ0 : ∀ l, eval (0 : Fin 1 → k) (γ l) = um l := fun l => by
        fin_cases l <;> simp [γ, um]
      have hΦu : ∀ w : Fin 3 → k, eval w ch₂.den ≠ 0 →
          (fun j => eval w (ch₂.num j * ∏ j' ∈ Finset.univ.erase j, ch₂.qden j')) =
            (∏ j, eval w (ch₂.qden j)) • ch₂.ptVec w := fun w hdw => by
        ext j; simp only [map_mul, map_prod, Pi.smul_apply, smul_eq_mul, RatChart.ptVec]
        have hqj := ch₂.qden_ne j w hdw
        rw [← Finset.mul_prod_erase Finset.univ (fun j' => eval w (ch₂.qden j')) (Finset.mem_univ j)]
        field_simp
      have hden0 : eval (0 : Fin 1 → k) (aeval γ ch₂.den) = eval um ch₂.den := by
        rw [eval_aeval_eq]; exact congrArg (fun f => eval f ch₂.den) (funext hγ0)
      have hD : aeval γ ch₂.den * MvPolynomial.X 0 ≠ 0 :=
        mul_ne_zero (fun h => hd_um (by rw [← hden0, h, map_zero])) (MvPolynomial.X_ne_zero 0)
      let c0 : k := ∏ j, eval um (ch₂.qden j)
      have hc0 : c0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ch₂.qden_ne j um hd_um
      have hvs : c0 • segreVec (ch₂.ptVec um) y.1 ≠ 0 :=
        smul_ne_zero hc0 (segreVec_ne_zero (ch₂.ptVec_ne um) y.2)
      have hmk0 : segre qm (mkProj y.1 y.2) = mkProj (c0 • segreVec (ch₂.ptVec um) y.1) hvs :=
        (mkProj_eq_iff _ hvs).mpr ⟨c0, hc0, rfl⟩
      rw [hmk0]
      refine mem_projClosure_of_curve hvs Γ (aeval γ ch₂.den * MvPolynomial.X 0) hD
        (fun idx => by
          dsimp only [Γ, Φq]; rw [map_mul, eval_C, eval_aeval_eq,
            show (fun l => eval (0 : Fin 1 → k) (γ l)) = um from funext hγ0,
            congrFun (hΦu um hd_um)]
          simp only [Pi.smul_apply, smul_eq_mul, segreVec, mul_assoc]; rfl)
        fun t hdt => ?_
      rw [map_mul] at hdt
      have ht : t ≠ 0 := by simpa using right_ne_zero_of_mul hdt
      let ut : Fin 3 → k := ![t * y.1 0, t * y.1 1, cm + t * y.1 2]
      have hγt : (fun l => eval ![t] (γ l)) = ut := by
        ext l; fin_cases l <;> simp [γ, ut, mul_comm]
      have hdut : eval ut ch₂.den ≠ 0 := by
        have := left_ne_zero_of_mul hdt; rwa [eval_aeval_eq, hγt] at this
      let ct : k := ∏ j, eval ut (ch₂.qden j)
      have hct : ct ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ch₂.qden_ne j ut hdut
      have hvec : (fun idx => eval ![t] (Γ idx)) = ct • segreVec (ch₂.ptVec ut) y.1 := by
        ext idx; dsimp only [Γ, Φq]; rw [map_mul, eval_C, eval_aeval_eq, hγt,
          congrFun (hΦu ut hdut)]
        simp only [Pi.smul_apply, smul_eq_mul, segreVec, mul_assoc]; rfl
      have hne : (fun idx => eval ![t] (Γ idx)) ≠ 0 := by
        rw [hvec]; exact smul_ne_zero hct (segreVec_ne_zero (ch₂.ptVec_ne ut) y.2)
      refine ⟨hne, ?_⟩
      change mkProj (fun idx => eval ![t] (Γ idx)) hne ∈ _
      rw [((mkProj_eq_iff (segreVec_ne_zero (ch₂.ptVec_ne ut) y.2) hne).mpr ⟨ct, hct, hvec⟩).symm]
      have hxt : (![ut 0, ut 1, 1, ut 2] : Fin 4 → k) ≠ 0 :=
        fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
      have hqtX : ch₂.pt ut ∈ S.X := ch₂.hU.1 (ch₂.bwd_pt ut hdut)
      have hHt : Hvec m ![ut 0, ut 1, 1, ut 2] = t • y.1 := by
        ext b; fin_cases b <;> simp [Hvec, ut, cm]
      have hX't : segre (ch₂.pt ut) (mkProj y.1 y.2) ∈ X' :=
        ⟨_, hqtX, y, ⟨_, hxt⟩, rfl, S.hbase₂ ut hdut,
          fun a b => by simp [hHt]; ring⟩
      refine ⟨hX't, ?_⟩
      have hsf : sFst (segre (ch₂.pt ut) (mkProj y.1 y.2)) = ch₂.pt ut := sFst_segre _ _
      change sFst (segre (ch₂.pt ut) (mkProj y.1 y.2)) ∈ S.X \ Z; rw [hsf]
      refine ⟨hqtX, fun h => smul_ne_zero ht y.2 ?_⟩
      rw [← hHt, Hvec_eq_zero_iff m hxt, ← S.hbase₂ ut hdut]
      exact (heq_qm _ hqtX).mp h
    · exact subset_projClosure _
        ⟨⟨q, hqX, y, x, rfl, hbx, hrel⟩, by rw [mem_preimage, sFst_segre]; exact ⟨hqX, hqZ⟩⟩
  have hX'i : IsProjIrreducible X' := by
    have hp := strictTransform_props hX'c hX'_sub hE_graph hE_uniq hφE_reg hZc S.hXc S.hXi
      Subset.rfl ⟨qsep, S.hVX hqsepV, hqsep_ne⟩
    rw [hX'_cl]; exact hp.2.1
  -- Strict transforms `V'` and `W'` on `X'`
  let V' : Set (ProjSpace k (n' + 1)) := projClosure (X' ∩ sFst ⁻¹' (S.V \ Z))
  let W' : Set (ProjSpace k (n' + 1)) := projClosure (X' ∩ sFst ⁻¹' (S.W \ Z))
  have hW_out : (S.W \ Z).Nonempty := by
    have hv : (![(0 : k), 1, 0, 0] : Fin 4 → k) ≠ 0 :=
      fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 1)
    let p₁ := (S.D S.α₁).ch.pt 0
    have hp₁U : p₁ ∈ (S.D S.α₁).ch.U := (S.D S.α₁).ch.bwd_pt 0 S.hden₁
    have hp₁W : p₁ ∈ S.W := ((S.D S.α₁).w_zero p₁ hp₁U).mpr (by rw [S.hw₁ 0 S.hden₁]; simp)
    have hp₁Z : p₁ ∉ Z := fun h => by
      have hb : S.base p₁ = basePt m := (heq_qm p₁ ((S.D S.α₁).ch.hU.1 hp₁U)).mp h
      rw [S.hbase₁ 0 S.hden₁] at hb
      rcases (mkProj_eq_iff hv (basePtVec_ne m)).mp hb with ⟨c, _, hc⟩
      have hc0 : c = 0 := by simpa [basePtVec] using (congrFun hc 1).symm
      exact (one_ne_zero (α := k)) (by simpa [basePtVec, hc0] using (congrFun hc 2).symm)
    exact ⟨p₁, hp₁W, hp₁Z⟩
  rcases strictTransform_props hX'c hX'_sub hE_graph hE_uniq hφE_reg hZc S.hVc S.hVi S.hVX
    ⟨qsep, hqsepV, hqsep_ne⟩ with ⟨hV'c, hV'i, hV'X', hpt1, hV'to, hV'away⟩
  rcases strictTransform_props hX'c hX'_sub hE_graph hE_uniq hφE_reg hZc S.hWc S.hWi S.hWX
    hW_out with ⟨hW'c, hW'i, hW'X', _, hW'to, hW'away⟩
  have hsep' : ∃ z ∈ V', z ∉ W' :=
    ⟨segre qsep (φE qsep),
      (hV'away _ (hE_graph qsep ⟨S.hVX hqsepV, hqsep_ne⟩)
        (by rw [sFst_segre]; exact hqsep_ne)).mpr (by rwa [sFst_segre]),
      fun h => hqsepW (by have := hW'to _ h; rwa [sFst_segre] at this)⟩
  exact
    { hd_um := hd_um, hbase_qm := hbase_qm, heq_qm := heq_qm,
      qsep := qsep, hqsepV := hqsepV, hqsepW := hqsepW, hqsep_ne := hqsep_ne,
      hZX := hZX, hZs := hZs, X' := X', hX'_sub := hX'_sub,
      hX'_mk := fun hq y x hbx hr => ⟨_, hq, y, x, rfl, hbx, hr⟩,
      hX'_rel := @hX'_rel, hX'c := hX'c, hX'i := hX'i,
      φE := φE, hφE_eq := @hφE_eq, hFE_φ := hFE_φ, hE_graph := hE_graph, hE_uniq := hE_uniq,
      V' := V', W' := W', hV'_def := rfl, hW'_def := rfl,
      hV'c := hV'c, hV'i := hV'i, hV'X' := hV'X', hV'to := hV'to, hV'away := hV'away,
      hW'c := hW'c, hW'i := hW'i, hW'X' := hW'X', hW'to := hW'to, hW'away := hW'away,
      hW_out := hW_out, hpt1 := hpt1, hsep' := hsep' }

noncomputable def mkChCA (m : ℕ) (S : EvenState k m) (B : EvenBlowupOut S)
    (hch₂_num :
      (S.D S.α₂).ch.num (S.ix 2) = 1 ∧ (S.D S.α₂).ch.qden (S.ix 2) = 1 ∧
      (S.D S.α₂).ch.num (S.ix 0) = MvPolynomial.X 0 ∧ (S.D S.α₂).ch.qden (S.ix 0) = 1 ∧
      (S.D S.α₂).ch.num (S.ix 1) = MvPolynomial.X 1 ∧ (S.D S.α₂).ch.qden (S.ix 1) = 1 ∧
      (S.D S.α₂).ch.num (S.ix 3) = MvPolynomial.X 2 ∧ (S.D S.α₂).ch.qden (S.ix 3) = 1)
    (b : Fin 3) : RatChart B.X' 3 :=
  let cm : k := cVal m; let ch₂ := (S.D S.α₂).ch
  let σA := σAP cm; let ηA := ηAP (k := k); let freeA := freeAP S.ix
  let UCA : Set (ProjSpace k (stepDim S.n 2 + 1)) :=
    (B.X' ∩ sFst ⁻¹' ch₂.U) ∩ {z ∈ B.X' | ¬ ProjVanishes (MvPolynomial.X (sIdx (S.ix 2) b)) z}
  have hUCA : IsRelOpen B.X' UCA :=
    isRelOpen_inter ((isRegularMap_sFst B.hX'_sub).2.1 ch₂.U ch₂.hU)
      (isRelOpen_nonvanish B.X' (MvPolynomial.isHomogeneous_X k _))
  have hdenA : aeval (σA b) ch₂.den ≠ 0 := fun h0 => B.hd_um (by
    let u0 : Fin 3 → k := if b = 2 then ![cm, 0, 0] else 0
    have : eval u0 (aeval (σA b) ch₂.den) = eval (![0, 0, cm] : Fin 3 → k) ch₂.den := by
      rw [eval_aeval_eq]; refine congrArg (fun f => eval f ch₂.den) (funext fun l => ?_)
      fin_cases b <;> fin_cases l <;> simp [σA, σAP, u0, cm]
    rw [← this, h0, map_zero])
  substRatChart ch₂ UCA hUCA (sIdx (S.ix 2) b) (freeA b)
    (fun l₁ l₂ h => by
      fin_cases b <;> fin_cases l₁ <;> fin_cases l₂ <;> dsimp only [freeA, freeAP] at h <;>
        first | rfl | exact absurd (congrArg Fin.val (sIdx_inj h).2) (by simp))
    (fun l h => by
      fin_cases b <;> fin_cases l <;> dsimp only [freeA, freeAP] at h
      · exact absurd (congrArg Fin.val (S.ix_inj (sIdx_inj h).1)) (by simp)
      · exact absurd (congrArg Fin.val (sIdx_inj h).2) (by simp)
      · exact absurd (congrArg Fin.val (sIdx_inj h).2) (by simp)
      · exact absurd (congrArg Fin.val (S.ix_inj (sIdx_inj h).1)) (by simp)
      · exact absurd (congrArg Fin.val (sIdx_inj h).2) (by simp)
      · exact absurd (congrArg Fin.val (sIdx_inj h).2) (by simp)
      · exact absurd (congrArg Fin.val (S.ix_inj (sIdx_inj h).1)) (by simp)
      · exact absurd (congrArg Fin.val (sIdx_inj h).2) (by simp)
      · exact absurd (congrArg Fin.val (sIdx_inj h).2) (by simp))
    (σA b) hdenA (ηA b)
    (by fin_cases b <;> simp [ch₂, sSymm_sIdx, hch₂_num, ηA, ηAP])
    (by simp [ch₂, sSymm_sIdx, hch₂_num])
    (fun l => by fin_cases b <;> fin_cases l <;> simp [ch₂, freeA, freeAP, sSymm_sIdx, hch₂_num, σA, σAP, ηA, ηAP])
    (fun l => by fin_cases b <;> fin_cases l <;> simp [ch₂, freeA, freeAP, sSymm_sIdx, hch₂_num])
    (fun u hdu hη => by
      set w : Fin 3 → k := fun l => eval u (σA b l)
      have hx : (![w 0, w 1, 1, w 2] : Fin 4 → k) ≠ 0 :=
        fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
      have hX'u : segre (ch₂.pt w) (mkProj (fun c => eval u (ηA b c)) hη) ∈ B.X' :=
        B.hX'_mk (ch₂.hU.1 (ch₂.bwd_pt w hdu)) ⟨_, hη⟩ ⟨_, hx⟩ (S.hbase₂ w hdu)
          fun a c => by rw [congrFun (hH_σAP (k := k) m b u) a, congrFun (hH_σAP (k := k) m b u) c]; simp; ring
      refine ⟨⟨hX'u, by simpa [sFst_segre] using ch₂.bwd_pt w hdu⟩, hX'u, fun h => ?_⟩
      have h0 := h ⟨_, segreVec_ne_zero (ch₂.ptVec_ne w) hη⟩ rfl
      have h1 : ch₂.ptVec w (S.ix 2) = 1 := by dsimp only [RatChart.ptVec]; rw [hch₂_num.1, hch₂_num.2.1]; simp
      have h2 : eval u (ηA b b) = 1 := by fin_cases b <;> simp [ηA, ηAP]
      simp [segreVec, sIdx, h1, h2] at h0)
    (fun z hz => by
      rcases hz with ⟨⟨hzX', hzU⟩, _, hnv⟩
      rcases B.hX'_sub hzX' with ⟨q, hqX, yr, hzeq⟩; rcases exists_rep yr with ⟨y, rfl⟩
      have hfq : sFst z = q := by rw [hzeq, sFst_segre]
      rw [mem_preimage, hfq] at hzU; rcases ch₂.fwd_pt q hzU with ⟨w, hdw, rfl⟩
      have hyb : y.1 b ≠ 0 := fun h0 => hnv (hzeq ▸
        (projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _) (ch₂.ptVec_ne w) y.2).mpr
          (by simp [segreVec, sIdx, h0]))
      have hx : (![w 0, w 1, 1, w 2] : Fin 4 → k) ≠ 0 :=
        fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
      have hrel := B.hX'_rel hqX y ⟨_, hx⟩ (hzeq ▸ hzX') (S.hbase₂ w hdw)
      have hmul : ∀ a c : Fin 3, y.1 c ≠ 0 →
          Hvec m ![w 0, w 1, 1, w 2] c * (y.1 a / y.1 c) = Hvec m ![w 0, w 1, 1, w 2] a :=
        fun a c hyc => by
          rw [mul_div_assoc', show Hvec m ![w 0, w 1, 1, w 2] c * y.1 a =
            y.1 c * Hvec m ![w 0, w 1, 1, w 2] a by linear_combination hrel a c,
            mul_div_cancel_left₀ _ hyc]
      let u : Fin 3 → k := match b with
        | 0 => ![w 0, y.1 1 / y.1 0, y.1 2 / y.1 0]
        | 1 => ![w 1, y.1 0 / y.1 1, y.1 2 / y.1 1]
        | 2 => ![w 2, y.1 0 / y.1 2, y.1 1 / y.1 2]
      have hσu : (fun l => eval u (σA b l)) = w := by
        ext l; fin_cases b <;> fin_cases l
        · simp [σA, σAP, u]
        · simpa [σA, σAP, u, Hvec] using hmul 1 0 hyb
        · have h2 : w 0 * (y.1 2 / y.1 0) = w 2 - cm := by simpa [Hvec, cm] using hmul 2 0 hyb
          change eval u (σA 0 2) = w 2; rw [show eval u (σA 0 2) = cm + w 0 * (y.1 2 / y.1 0) by simp [σA, σAP, u]]
          linear_combination h2
        · simpa [σA, σAP, u, Hvec] using hmul 0 1 hyb
        · simp [σA, σAP, u]
        · have h2 : w 1 * (y.1 2 / y.1 1) = w 2 - cm := by simpa [Hvec, cm] using hmul 2 1 hyb
          change eval u (σA 1 2) = w 2; rw [show eval u (σA 1 2) = cm + w 1 * (y.1 2 / y.1 1) by simp [σA, σAP, u]]
          linear_combination h2
        · simpa [σA, σAP, u, Hvec, cm] using hmul 0 2 hyb
        · simpa [σA, σAP, u, Hvec, cm] using hmul 1 2 hyb
        · simp [σA, σAP, u]
      have hη : (fun c => eval u (ηA b c)) ≠ 0 := fun h0 =>
        (one_ne_zero (α := k)) (by have := congrFun h0 b; fin_cases b <;> simp [ηA, ηAP] at this)
      refine ⟨u, by rwa [hσu], hη, ?_⟩
      rw [hzeq, hσu]; congr 1
      refine (mkProj_eq_iff y.2 hη).mpr ⟨(y.1 b)⁻¹, inv_ne_zero hyb, ?_⟩
      ext c; fin_cases b <;> fin_cases c <;>
        (simp [ηA, ηAP, u]; first | exact (inv_mul_cancel₀ hyb).symm | exact div_eq_inv_mul _ _))

noncomputable def mkDCA (m : ℕ) (S : EvenState k m) (B : EvenBlowupOut S)
    (chCA : Fin 3 → RatChart B.X' 3)
    (hchCA_den : ∀ b, (chCA b).den = aeval (σAP (cVal m) b) (S.D S.α₂).ch.den)
    (hchCA_pt : ∀ (b : Fin 3) (u : Fin 3 → k),
      ∃ hη : (fun c => eval u (ηAP b c)) ≠ 0,
        (chCA b).pt u = segre ((S.D S.α₂).ch.pt (fun l => eval u (σAP (cVal m) b l)))
          (mkProj (fun c => eval u (ηAP b c)) hη))
    (hchCA_er_zero : ∀ (b : Fin 3) (u : Fin 3 → k), eval u (chCA b).den ≠ 0 →
      (sFst ((chCA b).pt u) ∈ ({(S.D S.α₂).ch.pt ![0, 0, cVal m]} : Set _) ↔
        eval u (erAP (cVal m) b) = 0))
    (b : Fin 3) : DivChart B.X' B.V' B.W' (S.base ∘ sFst) (m + 1) :=
  let cm : k := cVal m; let ch₂ := (S.D S.α₂).ch
  let σA := σAP cm; let vA := vAP cm; let wA := wAP cm; let erA := erAP cm
  let base' := S.base ∘ sFst
  have hbase' : IsRegularMap B.X' univ base' :=
    isRegularMap_comp (isRegularMap_sFst B.hX'_sub) S.hbase
  have hCA_ver : ∀ (b' : Fin 3) (u : Fin 3 → k),
      let w := fun l => eval u (σA b' l)
      w 0 + w 1 * w 2 = eval u (erA b') * eval u (vA b') ∧
      w 0 + w 1 * w 2 + (w 0) ^ 2 = eval u (erA b') * eval u (wA b') := fun b' u => by
    constructor <;> (fin_cases b' <;> simp [σA, σAP, erA, erAP, vA, vAP, wA, wAP] <;> ring)
  { ch := chCA b
    v := (chCA b).evalPoly (vA b)
    w := (chCA b).evalPoly (wA b)
    er := (chCA b).evalPoly (erA b)
    reg_v := (chCA b).isRegularOn_evalPoly (vA b)
    reg_w := (chCA b).isRegularOn_evalPoly (wA b)
    reg_er := isRegularOn_mono ((chCA b).isRegularOn_evalPoly (erA b))
      (by
        convert isRelOpen_inter (chCA b).hU (hbase'.2.1 _ (isRelOpen_Ugen (k := k) (m + 1))) using 1
        ext z; simp only [mem_inter_iff, mem_preimage]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (chCA b).hU.1 h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩)
      inter_subset_left
    er_ne := fun z ⟨hz, hzg⟩ h0 => by
      rcases (chCA b).fwd_pt z hz with ⟨u, hdu, rfl⟩
      rw [RatChart.evalPoly_pt] at h0
      have hZ : sFst ((chCA b).pt u) = ch₂.pt ![0, 0, cm] := (hchCA_er_zero b u hdu).mpr h0
      exact (mem_Ugen.mp hzg).2 m (Nat.lt_succ_self m)
        (by change S.base (sFst _) = _; rw [hZ, B.hbase_qm])
    fac_eq := fun z ⟨hz, hzg⟩ => by
      rcases (chCA b).fwd_pt z hz with ⟨u, hdu, rfl⟩
      simp only [RatChart.evalPoly_pt]
      rcases hchCA_pt b u with ⟨_, hpt⟩
      have hdw : eval (fun l => eval u (σA b l)) ch₂.den ≠ 0 := by
        rwa [← eval_aeval_eq, ← hchCA_den b]
      have hgm : base' ((chCA b).pt u) ∈ Ugen m := Ugen_anti (Nat.le_succ m) hzg
      have hfq : sFst ((chCA b).pt u) = ch₂.pt (fun l => eval u (σA b l)) := by
        rw [hpt, sFst_segre]
      rcases (S.D S.α₂).fac_eq _ ⟨ch₂.bwd_pt _ hdw, by
        rw [mem_preimage]; rwa [← hfq]⟩ with ⟨hf2, hg2⟩
      rw [S.her₂ _ (ch₂.bwd_pt _ hdw), one_mul, S.hv₂ _ hdw] at hf2
      rw [S.her₂ _ (ch₂.bwd_pt _ hdw), one_mul, S.hw₂ _ hdw] at hg2
      change fAff (S.base (sFst _)) = _ ∧ gAff (S.base (sFst _)) = _
      rw [hfq, hf2, hg2]; exact hCA_ver b u
    v_zero := fun z hz => by
      rw [B.hV'_def]
      exact dca_v_zero B.hX'c inter_subset_left chCA
        (fun b' u hdu her hv0 => by
          have hnz := mt (hchCA_er_zero b' u hdu).mp her
          rcases hchCA_pt b' u with ⟨_, hpt⟩
          have hdw : eval (fun l => eval u (σA b' l)) ch₂.den ≠ 0 := by
            rwa [← eval_aeval_eq, ← hchCA_den b']
          have hV : ch₂.pt (fun l => eval u (σA b' l)) ∈ S.V :=
            ((S.D S.α₂).v_zero _ (ch₂.bwd_pt _ hdw)).mpr
              (by rw [S.hv₂ _ hdw, (hCA_ver b' u).1, hv0, mul_zero])
          exact ⟨(chCA b').hU.1 ((chCA b').bwd_pt u hdu), by
            rw [mem_preimage, hpt, sFst_segre]; exact ⟨hV, by rwa [hpt, sFst_segre] at hnz⟩⟩)
        (fun b' r hr => by
          rcases hr with ⟨hrU, _, hrV, hrZ⟩
          rcases (chCA b').fwd_pt r hrU with ⟨u, hdu, rfl⟩
          rw [RatChart.evalPoly_pt]
          have her : eval u (erA b') ≠ 0 := mt (hchCA_er_zero b' u hdu).mpr hrZ
          rcases hchCA_pt b' u with ⟨_, hpt⟩; rw [hpt, sFst_segre] at hrV
          have hdw : eval (fun l => eval u (σA b' l)) ch₂.den ≠ 0 := by
            rwa [← eval_aeval_eq, ← hchCA_den b']
          have h0 := ((S.D S.α₂).v_zero _ (ch₂.bwd_pt _ hdw)).mp hrV
          rw [S.hv₂ _ hdw, (hCA_ver b' u).1] at h0
          exact (mul_eq_zero.mp h0).resolve_left her) b z hz
    w_zero := fun z hz => by
      rw [B.hW'_def]
      exact dca_w_zero B.hX'c inter_subset_left ch₂ B.hd_um chCA hchCA_den hchCA_pt
        (fun b' u hdu her hw0 => by
          have hnz := mt (hchCA_er_zero b' u hdu).mp her
          rcases hchCA_pt b' u with ⟨_, hpt⟩
          have hdw : eval (fun l => eval u (σA b' l)) ch₂.den ≠ 0 := by
            rwa [← eval_aeval_eq, ← hchCA_den b']
          have hW : ch₂.pt (fun l => eval u (σA b' l)) ∈ S.W :=
            ((S.D S.α₂).w_zero _ (ch₂.bwd_pt _ hdw)).mpr
              (by rw [S.hw₂ _ hdw, (hCA_ver b' u).2, hw0, mul_zero])
          exact ⟨(chCA b').hU.1 ((chCA b').bwd_pt u hdu), by
            rw [mem_preimage, hpt, sFst_segre]; exact ⟨hW, by rwa [hpt, sFst_segre] at hnz⟩⟩)
        (fun b' r hr => by
          rcases hr with ⟨hrU, _, hrW, hrZ⟩
          rcases (chCA b').fwd_pt r hrU with ⟨u, hdu, rfl⟩
          rw [RatChart.evalPoly_pt]
          have her : eval u (erA b') ≠ 0 := mt (hchCA_er_zero b' u hdu).mpr hrZ
          rcases hchCA_pt b' u with ⟨_, hpt⟩; rw [hpt, sFst_segre] at hrW
          have hdw : eval (fun l => eval u (σA b' l)) ch₂.den ≠ 0 := by
            rwa [← eval_aeval_eq, ← hchCA_den b']
          have h0 := ((S.D S.α₂).w_zero _ (ch₂.bwd_pt _ hdw)).mp hrW
          rw [S.hw₂ _ hdw, (hCA_ver b' u).2] at h0
          exact (mul_eq_zero.mp h0).resolve_left her) b z hz }

noncomputable def evenStep (m : ℕ) (S : EvenState k m) : EvenStepOut S := by
  classical
  let B : EvenBlowupOut S := evenBlowup m S
  let cm : k := cVal m; have hcm : cm ≠ 0 := cVal_ne_zero m
  let ch₂ : RatChart S.X 3 := (S.D S.α₂).ch
  let um : Fin 3 → k := ![0, 0, cm]; have hd_um := B.hd_um
  let qm : ProjSpace k (S.n + 1) := ch₂.pt um
  have hqmU₂ : qm ∈ ch₂.U := ch₂.bwd_pt um hd_um
  have hbase_qm := B.hbase_qm; have heq_qm := B.heq_qm
  let Z : Set (ProjSpace k (S.n + 1)) := {qm}
  let n' : ℕ := stepDim S.n 2
  have hn' : 3 ≤ n' := by have := S.hn; dsimp only [n', stepDim]; omega
  let X' := B.X'; have hX'_sub := B.hX'_sub; have hX'_mk := @B.hX'_mk; have hX'_rel := @B.hX'_rel
  have hX'c := B.hX'c; have hX'i := B.hX'i
  let φE := B.φE; have hFE_φ := B.hFE_φ; have hE_graph := B.hE_graph; have hE_uniq := B.hE_uniq
  let V' := B.V'; let W' := B.W'
  have hV'c := B.hV'c; have hV'i := B.hV'i; have hV'X' := B.hV'X'; have hV'away := B.hV'away
  have hW'c := B.hW'c; have hW'i := B.hW'i; have hW'X' := B.hW'X'; have hW'away := B.hW'away
  have hsep' := B.hsep'
  let FE : Fin (S.K + 1) → Fin 3 → MvPolynomial (Fin (S.n + 1)) k := fun β =>
    Hlin m (fun c => MvPolynomial.X (S.bIdx c β))
  have hFE_hom : ∀ β b, (FE β b).IsHomogeneous 1 := fun β =>
    isHomogeneous_Hlin m fun _ => MvPolynomial.isHomogeneous_X k _
  have hFE_eval : ∀ (β : Fin (S.K + 1)) (v : NonzeroVec k (S.n + 1))
      (x : NonzeroVec k 4) (aux : NonzeroVec k (S.K + 1)),
      (∀ c γ, v.1 (S.bIdx c γ) = x.1 c * aux.1 γ) →
      (fun b => eval v.1 (FE β b)) = aux.1 β • Hvec m x.1 := fun β v x aux hvx =>
    funext fun b => by
      rw [eval_Hlin, show (fun c => eval v.1 (MvPolynomial.X (S.bIdx c β))) =
        aux.1 β • x.1 from funext fun c => by simp [hvx c β, mul_comm], Hvec_smul]
  let base' : ProjSpace k (n' + 1) → ProjSpace k 4 := S.base ∘ sFst
  have hbase' : IsRegularMap X' univ base' :=
    isRegularMap_comp (isRegularMap_sFst hX'_sub) S.hbase
  -- Build the `DivChart` atlas on `X'` (at level `m + 1`):
  -- 3 center charts `DCA (b : Fin 3)` over `ch₂.U` + away charts `DEA` over `X' \ A_m`.
  let σA := σAP cm; let ηA := ηAP (k := k); let freeA := freeAP S.ix
  let vA := vAP cm; let wA := wAP cm; let erA := erAP cm
  let UCA : Fin 3 → Set (ProjSpace k (n' + 1)) := fun b =>
    (X' ∩ sFst ⁻¹' ch₂.U) ∩
      {z ∈ X' | ¬ ProjVanishes (MvPolynomial.X (sIdx (S.ix 2) b)) z}
  have hUCA_open : ∀ b, IsRelOpen X' (UCA b) := fun b =>
    isRelOpen_inter ((isRegularMap_sFst hX'_sub).2.1 ch₂.U ch₂.hU)
      (isRelOpen_nonvanish X' (MvPolynomial.isHomogeneous_X k _))
  have hix_ne : ∀ a₁ a₂ : Fin 4, a₁ ≠ a₂ → S.ix a₁ ≠ S.ix a₂ :=
    fun _ _ h heq => h (S.ix_inj heq)
  have hch₂_num : ch₂.num (S.ix 2) = 1 ∧ ch₂.qden (S.ix 2) = 1 ∧
      ch₂.num (S.ix 0) = MvPolynomial.X 0 ∧ ch₂.qden (S.ix 0) = 1 ∧
      ch₂.num (S.ix 1) = MvPolynomial.X 1 ∧ ch₂.qden (S.ix 1) = 1 ∧
      ch₂.num (S.ix 3) = MvPolynomial.X 2 ∧ ch₂.qden (S.ix 3) = 1 :=
    ⟨S.hi₀₂ ▸ ch₂.num_i₀, S.hi₀₂ ▸ ch₂.qden_i₀,
      by have h := ch₂.num_free 0; rw [S.hfree₂] at h; exact h,
      by have h := ch₂.qden_free 0; rw [S.hfree₂] at h; exact h,
      by have h := ch₂.num_free 1; rw [S.hfree₂] at h; exact h,
      by have h := ch₂.qden_free 1; rw [S.hfree₂] at h; exact h,
      by have h := ch₂.num_free 2; rw [S.hfree₂] at h; exact h,
      by have h := ch₂.qden_free 2; rw [S.hfree₂] at h; exact h⟩
  let chCA : Fin 3 → RatChart X' 3 := mkChCA m S B hch₂_num
  have hH_σA := hH_σAP (k := k) m
  have hchCA_pt : ∀ (b : Fin 3) (u : Fin 3 → k),
      ∃ hη : (fun c => eval u (ηA b c)) ≠ 0,
        (chCA b).pt u = segre (ch₂.pt (fun l => eval u (σA b l)))
          (mkProj (fun c => eval u (ηA b c)) hη) := fun b u => by
    have hη : (fun c => eval u (ηA b c)) ≠ 0 := fun h0 =>
      (one_ne_zero (α := k)) (by have := congrFun h0 b; fin_cases b <;> simp [ηA, ηAP] at this)
    refine ⟨hη, congrArg (Quotient.mk (projSetoid k _)) (Subtype.ext ?_)⟩
    ext idx; simp only [chCA, mkChCA, substRatChart, sSymm, RatChart.ptVec, map_mul, eval_aeval_eq,
      segreVec, mul_div_right_comm]; rfl
  have hchCA_er_zero : ∀ (b : Fin 3) (u : Fin 3 → k), eval u (chCA b).den ≠ 0 →
      (sFst ((chCA b).pt u) ∈ Z ↔ eval u (erA b) = 0) := fun b u hdu => by
    rcases hchCA_pt b u with ⟨_, hpt⟩
    rw [hpt, sFst_segre]
    have hdw : eval (fun l => eval u (σA b l)) ch₂.den ≠ 0 := by rwa [← eval_aeval_eq]
    rw [mem_singleton_iff, heq_qm _ (ch₂.hU.1 (ch₂.bwd_pt _ hdw)), S.hbase₂ _ hdw]
    have hx : (![eval u (σA b 0), eval u (σA b 1), 1, eval u (σA b 2)] : Fin 4 → k) ≠ 0 :=
      fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
    rw [← Hvec_eq_zero_iff m hx, hH_σA b u]
    have hηb : eval u (ηAP b b) = 1 := by fin_cases b <;> simp [ηAP]
    exact ⟨fun h => by simpa [erA, hηb] using congrFun h b, fun h => smul_eq_zero.mpr (Or.inl h)⟩
  let DCA : Fin 3 → DivChart X' V' W' base' (m + 1) :=
    mkDCA m S B chCA (fun _ => rfl) hchCA_pt hchCA_er_zero
  -- Away `DivChart`s on `X'`
  let ιEA : Type :=
    {t : S.ι × Fin (S.K + 1) × Fin 3 // awayPoly (S.D t.1).ch (FE t.2.1) t.2.2 ≠ 0}
  let chEA : ιEA → RatChart X' 3 := fun t =>
    awayRatChart hX'_sub hE_graph hE_uniq (S.D t.1.1).ch (FE t.1.2.1)
      (hFE_hom t.1.2.1) (hFE_φ t.1.2.1) t.1.2.2 t.2
  have hEA_notZ : ∀ (t : ιEA) z, z ∈ (chEA t).U → sFst z ∉ Z := fun _ _ hz =>
    awayRatChart_notZ hX'_sub hE_graph hE_uniq _ _ _ _ _ _ hz
  let DEA : ιEA → DivChart X' V' W' base' (m + 1) := fun t =>
    liftDivChart hX'_sub S.hbase (S.D t.1.1) (chEA t)
      (fun _ hz => hz.1.2)
      (fun z hz => (hV'away z hz.1.1 (hEA_notZ t z hz)).symm)
      (fun z hz => (hW'away z hz.1.1 (hEA_notZ t z hz)).symm)
      (Nat.le_succ m)
  let ι' : Type := Fin 3 ⊕ ιEA
  let D' : ι' → DivChart X' V' W' base' (m + 1) := Sum.elim DCA DEA
  have hcov' : ∀ z ∈ X', ∃ α' : ι', z ∈ (D' α').ch.U := fun z hz => by
    by_cases hzZ : sFst z = qm
    · rcases hX'_sub hz with ⟨q, _, yr, hzeq⟩
      rcases exists_rep yr with ⟨y, rfl⟩
      rcases Function.ne_iff.mp y.2 with ⟨b, hb⟩
      have hfq : q = qm := by rw [← hzZ, hzeq, sFst_segre]
      subst hfq
      refine ⟨Sum.inl b, show z ∈ UCA b from ⟨⟨hz, by simpa [hzeq, sFst_segre] using hqmU₂⟩, hz, ?_⟩⟩
      rw [hzeq]; intro h
      have h1 : ch₂.ptVec um (S.ix 2) = 1 := by dsimp only [RatChart.ptVec]; rw [hch₂_num.1, hch₂_num.2.1]; simp
      exact hb (by simpa [segreVec, sIdx, h1] using h ⟨_, segreVec_ne_zero (ch₂.ptVec_ne um) y.2⟩ rfl)
    · rcases hX'_sub hz with ⟨q, hqX, _, hzeq⟩
      have hfq : sFst z = q := by rw [hzeq, sFst_segre]
      rcases S.hcov q hqX with ⟨α, hα⟩
      rcases exists_rep q with ⟨v, rfl⟩
      rcases S.hbase_bIdx v hqX with ⟨x, aux, hbx, hvx⟩
      rcases Function.ne_iff.mp aux.2 with ⟨β, hβ⟩
      have hH : Hvec m x.1 ≠ 0 := fun h0 =>
        hzZ (hfq.trans ((heq_qm _ hqX).mpr (hbx.trans ((Hvec_eq_zero_iff m x.2).mp h0))))
      rcases Function.ne_iff.mp hH with ⟨b, hb⟩
      rcases awayRatChart_mem hX'_sub hE_graph hE_uniq (S.D α).ch (FE β) (hFE_hom β) (hFE_φ β) b
        hz (hfq.symm ▸ hα) hfq (by
          rw [congrFun (hFE_eval β v x aux hvx) b]; exact mul_ne_zero hβ hb) with ⟨hhp, hmem⟩
      exact ⟨Sum.inr ⟨(α, β, b), hhp⟩, hmem⟩
  have hCA_er_rel : ∀ (b₁ b₂ : Fin 3) z, z ∈ UCA b₁ ∩ UCA b₂ →
      (DCA b₂).er z = (DCA b₁).er z *
        coordRatio (sIdx (S.ix 2) b₁) (sIdx (S.ix 2) b₂) z := fun b₁ b₂ _ hz =>
    dca_er_rel ch₂ (S.ix 2) ⟨hch₂_num.1, hch₂_num.2.1⟩ chCA hchCA_pt b₁ b₂ hz
  have hcompat' : ∀ α' β' : ι', TransCompat X' base' (m + 1) (D' α') (D' β') := fun α' β' => by
    have hca : ∀ (b : Fin 3) (t : ιEA),
        TransCompat X' base' (m + 1) (DCA b) (DEA t) ∧
          TransCompat X' base' (m + 1) (DEA t) (DCA b) := fun b t =>
      center_away_compat hX'_sub (S.hcompat S.α₂ t.1.1) S.her₂ (DCA b) (DEA t)
        ((chCA b).isRegularOn_evalPoly (erA b)) (fun _ hz => hz.1.2) (fun _ hz => hz.1.2)
        (fun _ _ => rfl) fun z hz h0 => by
          rcases (chCA b).fwd_pt z hz.1 with ⟨u, hdu, rfl⟩
          exact hEA_notZ t _ hz.2 ((hchCA_er_zero b u hdu).mpr
            (by rwa [show (DCA b).er ((chCA b).pt u) = eval u (erA b) from
              RatChart.evalPoly_pt _ _ _] at h0))
    rcases α' with b₁ | t₁ <;> rcases β' with b₂ | t₂
    · exact coordRatio_transCompat (DCA b₁) (DCA b₂)
        (sIdx (S.ix 2) b₁) (sIdx (S.ix 2) b₂) (fun _ hz => hz.2.2) (fun _ hz => hz.2.2)
        (hCA_er_rel b₁ b₂)
    · exact (hca b₁ t₂).1
    · exact (hca b₂ t₁).2
    · exact liftTransCompat hX'_sub S.hbase (S.hcompat t₁.1.1 t₂.1.1)
        (chEA t₁) (chEA t₂) (fun _ hz => hz.1.2) (fun _ hz => hz.1.2)
        (fun z hz => (hV'away z hz.1.1 (hEA_notZ t₁ z hz)).symm)
        (fun z hz => (hW'away z hz.1.1 (hEA_notZ t₁ z hz)).symm)
        (fun z hz => (hV'away z hz.1.1 (hEA_notZ t₂ z hz)).symm)
        (fun z hz => (hW'away z hz.1.1 (hEA_notZ t₂ z hz)).symm) (Nat.le_succ m)
  -- `α₁'` on `X'` (at `base = [0 : 1 : 0 : 0]`, `Hvec m = .[0, 1, 0]`, `b = 1`)
  have hα₁'_ex : ∃ β₁ : Fin (S.K + 1),
      eval (0 : Fin 3 → k) (awayPoly (S.D S.α₁).ch (FE β₁) 1) ≠ 0 := by
    let v1 : NonzeroVec k (S.n + 1) := ⟨(S.D S.α₁).ch.ptVec 0, (S.D S.α₁).ch.ptVec_ne 0⟩
    rcases S.hbase_bIdx v1 ((S.D S.α₁).ch.hU.1 ((S.D S.α₁).ch.bwd_pt 0 S.hden₁)) with
      ⟨x1, aux1, hbx1, hvx1⟩
    rcases Function.ne_iff.mp aux1.2 with ⟨β₁, hβ₁⟩
    refine ⟨β₁, ?_⟩
    rw [eval_awayPoly (S.D S.α₁).ch (hFE_hom β₁) S.hden₁ 1]
    have hqp : (∏ j, eval (0 : Fin 3 → k) ((S.D S.α₁).ch.qden j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => (S.D S.α₁).ch.qden_ne j 0 S.hden₁
    have hbx0 := (S.hbase₁ 0 S.hden₁).symm.trans hbx1
    rcases (mkProj_eq_iff _ x1.2).mp hbx0 with ⟨c, hc, hcx⟩
    have hx11 : Hvec m x1.1 1 ≠ 0 := by rw [hcx]; simpa [Hvec] using hc
    refine mul_ne_zero hqp ?_
    rw [congrFun (hFE_eval β₁ v1 x1 aux1 hvx1) 1]; exact mul_ne_zero hβ₁ hx11
  let β₁E : Fin (S.K + 1) := Classical.choose hα₁'_ex
  have hβ₁E : eval (0 : Fin 3 → k) (awayPoly (S.D S.α₁).ch (FE β₁E) 1) ≠ 0 :=
    Classical.choose_spec hα₁'_ex
  let t₁E : ιEA := ⟨(S.α₁, β₁E, 1), fun h => hβ₁E (by rw [h, map_zero])⟩
  let α₁' : ι' := Sum.inr t₁E
  have hden₁' : eval (0 : Fin 3 → k) (D' α₁').ch.den ≠ 0 := by
    change eval 0 ((S.D S.α₁).ch.den * awayPoly (S.D S.α₁).ch (FE β₁E) 1) ≠ 0
    rw [map_mul]; exact mul_ne_zero S.hden₁ hβ₁E
  have hfst_α₁' : ∀ u : Fin 3 → k, eval u (D' α₁').ch.den ≠ 0 →
      eval u (S.D S.α₁).ch.den ≠ 0 ∧ sFst ((D' α₁').ch.pt u) = (S.D S.α₁).ch.pt u := fun u hdu => by
    have hdu' : eval u ((S.D S.α₁).ch.den * awayPoly (S.D S.α₁).ch (FE β₁E) 1) ≠ 0 := hdu
    refine ⟨left_ne_zero_of_mul (by rwa [map_mul] at hdu'), ?_⟩
    change sFst ((chEA t₁E).pt u) = (S.D S.α₁).ch.pt u
    dsimp only [chEA, awayRatChart, t₁E]
    rcases extendRatChart_pt_eq_segre (S.D S.α₁).ch _ _ 1 (awayPoly (S.D S.α₁).ch (FE β₁E))
      _ _ _ hdu' with ⟨_, hpt⟩
    rw [hpt, sFst_segre]
  have hgen'_ne : (X' ∩ base' ⁻¹' Ugen (m + 1)).Nonempty := by
    let u0 : Fin 3 → k := ![0, 0, cVal (m + 1)]
    have hdu0 : eval u0 ch₂.den ≠ 0 :=
      (S.hden₂_iff u0).mpr fun l hl h => Nat.ne_of_gt (Nat.lt_succ_of_lt hl) (cVal_injective (k := k) h)
    have hq0X : ch₂.pt u0 ∈ S.X := ch₂.hU.1 (ch₂.bwd_pt u0 hdu0)
    have hq0g : S.base (ch₂.pt u0) ∈ Ugen (m + 1) := by
      rw [S.hbase₂ u0 hdu0]
      refine mem_Ugen.mpr ⟨fun h => (one_ne_zero (α := k)) (by simpa using h ⟨![u0 0, u0 1, 1, u0 2], _⟩ rfl), fun l hl heq => ?_⟩
      rcases (mkProj_eq_iff (basePtVec_ne l) _).mp heq.symm with ⟨c, _, hc⟩
      have hc1 : c = 1 := by simpa [basePtVec] using (congrFun hc 2).symm
      exact Nat.ne_of_gt hl (cVal_injective (k := k)
        (by simpa [basePtVec, hc1, u0] using congrFun hc 3))
    have hq0Z : ch₂.pt u0 ∉ Z := fun h =>
      (mem_Ugen.mp hq0g).2 m (Nat.lt_succ_self m) (hbase_qm ▸ congrArg S.base h)
    refine ⟨segre (ch₂.pt u0) (φE (ch₂.pt u0)), hE_graph _ ⟨hq0X, hq0Z⟩, ?_⟩
    rw [mem_preimage]; dsimp only [base', Function.comp]; rwa [sFst_segre]
  have hX's : IsSmoothProjVariety X' 3 :=
    isSmoothProjVariety_of_ratCharts hX'c hX'i hn'
      fun z hz => let ⟨α', hα'⟩ := hcov' z hz; ⟨(D' α').ch, hα'⟩
  have hv₁' : ∀ u : Fin 3 → k, eval u (D' α₁').ch.den ≠ 0 →
      (D' α₁').v ((D' α₁').ch.pt u) = u 2 + u 0 * u 1 := fun u hdu => by
    rcases hfst_α₁' u hdu with ⟨hd0, hf0⟩
    change (S.D S.α₁).v (sFst ((D' α₁').ch.pt u)) = _; rw [hf0]; exact S.hv₁ u hd0
  have hw₁' : ∀ u : Fin 3 → k, eval u (D' α₁').ch.den ≠ 0 →
      (D' α₁').w ((D' α₁').ch.pt u) = u 2 + u 0 * u 1 + u 0 ^ 2 := fun u hdu => by
    rcases hfst_α₁' u hdu with ⟨hd0, hf0⟩
    change (S.D S.α₁).w (sFst ((D' α₁').ch.pt u)) = _; rw [hf0]; exact S.hw₁ u hd0
  have hV' : ∃ hVp : IsPrimeDivisor X' V', ¬ IsUnmovable X' V' hVp :=
    prime_and_not_unmovable_of_atlas hX'c hX'i hbase' hgen'_ne
      hV'c hV'i hV'X' hW'c hW'i hW'X' D' hcov' hcompat' α₁' hden₁' hv₁' hw₁' hsep'
  have hα₁'_pt0 : ∃ y0 : NonzeroVec k 3, y0.1 1 ≠ 0 ∧
      (D' α₁').ch.pt 0 = segre ((S.D S.α₁).ch.pt 0) (mkProj y0.1 y0.2) := by
    have hd' : eval (0 : Fin 3 → k) ((S.D S.α₁).ch.den * awayPoly (S.D S.α₁).ch (FE β₁E) 1) ≠ 0 :=
      hden₁'
    change ∃ y0 : NonzeroVec k 3, y0.1 1 ≠ 0 ∧ (chEA t₁E).pt 0 = _
    dsimp only [chEA, awayRatChart, t₁E]
    rcases extendRatChart_pt_eq_segre (S.D S.α₁).ch _ _ 1 (awayPoly (S.D S.α₁).ch (FE β₁E))
      _ _ _ hd' with ⟨hy0, hpt0⟩
    exact ⟨⟨_, hy0⟩, hβ₁E, hpt0⟩
  exact
    { hd_um := hd_um, hbase_qm := hbase_qm, heq_qm := heq_qm,
      qsep := B.qsep, hqsepV := B.hqsepV, hqsepW := B.hqsepW, hqsep_ne := B.hqsep_ne,
      hZX := B.hZX, hZs := B.hZs, X' := X', hX'_sub := hX'_sub,
      hX'_mk := @hX'_mk, hX'_rel := @hX'_rel,
      hX'c := hX'c, hX'i := hX'i, hX's := hX's,
      φE := φE, hφE_eq := @B.hφE_eq, hFE_φ := hFE_φ, hE_graph := hE_graph, hE_uniq := hE_uniq,
      V' := V', W' := W',
      hV'c := hV'c, hV'i := hV'i, hV'X' := hV'X', hV'to := B.hV'to, hV'away := hV'away,
      hW'c := hW'c, hW'i := hW'i, hW'X' := hW'X', hW'to := B.hW'to, hW'away := hW'away,
      hW_out := B.hW_out, hpt1 := B.hpt1, hV' := hV', hbase' := hbase',
      hch₂_num := hch₂_num,
      DCA := DCA, hchCA_U := fun _ => rfl, hchCA_den := fun _ => rfl,
      hchCA_num := fun _ _ => rfl, hchCA_qden := fun _ _ => rfl,
      hchCA_pt := hchCA_pt, hchCA_er_zero := hchCA_er_zero,
      hDCA_er := fun _ => rfl, hDCA_v := fun _ => rfl, hDCA_w := fun _ => rfl,
      hCA_er_rel := hCA_er_rel, ιEA := ιEA, DEA := DEA, hEA_notZ := hEA_notZ,
      hcov' := hcov', hcompat' := hcompat', α₁' := α₁', hden₁' := hden₁',
      hα₁'_pt0 := hα₁'_pt0, hfst_α₁' := hfst_α₁', hv₁' := hv₁', hw₁' := hw₁' }

lemma evenStep_pt_chart {m : ℕ} (S : EvenState k m) (E : EvenStepOut S) :
    let ch₂ := (S.D S.α₂).ch; let qm := ch₂.pt ![0, 0, cVal m]
    ∃ (U₀ : Set (ProjSpace k (S.n + 1))) (h : Fin 3 → ProjSpace k (S.n + 1) → k),
      IsRelOpen S.X U₀ ∧ qm ∈ U₀ ∧ (∀ b, MemIdealSheaf S.X {qm} U₀ (h b)) ∧
      (∀ q ∈ U₀, q ∈ ({qm} : Set _) ↔ ∀ b, h b q = 0) ∧
      (∀ z ∈ E.X', sFst z ∈ U₀ → ∃ y : NonzeroVec k 3,
        z = segre (sFst z) (mkProj y.1 y.2) ∧ ∀ a b, y.1 a * h b (sFst z) = y.1 b * h a (sFst z)) ∧
      (∀ q ∈ U₀ \ {qm}, ∀ y : NonzeroVec k 3,
        (∀ a b, y.1 a * h b q = y.1 b * h a q) → segre q (mkProj y.1 y.2) ∈ E.X') ∧
      (∀ q ∈ U₀ ∩ {qm}, ∀ U' f, IsRelOpen S.X U' → q ∈ U' → MemIdealSheaf S.X {qm} U' f →
        ∃ (W : Set (ProjSpace k (S.n + 1))) (a : Fin 3 → ProjSpace k (S.n + 1) → k),
          IsRelOpen S.X W ∧ q ∈ W ∧ W ⊆ U₀ ∩ U' ∧
          (∀ b, IsRegularOn S.X W (a b)) ∧ ∀ r ∈ W, f r = ∑ b, a b r * h b r) := by
  intro ch₂ qm; let cm : k := cVal m
  let hP : Fin 3 → MvPolynomial (Fin 3) k := ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2 - C cm]
  let h : Fin 3 → ProjSpace k (S.n + 1) → k := fun b => ch₂.evalPoly (hP b)
  have hh_pt : ∀ u : Fin 3 → k, eval u ch₂.den ≠ 0 →
      (fun b => h b (ch₂.pt u)) = Hvec m ![u 0, u 1, 1, u 2] := fun u _ => by
    ext b; fin_cases b <;> simp [h, hP, RatChart.evalPoly_pt, Hvec, cm]
  have hZiff : ∀ q ∈ ch₂.U, q ∈ ({qm} : Set _) ↔ ∀ b, h b q = 0 := fun q hq => by
    rcases ch₂.fwd_pt q hq with ⟨u, hdu, hqu⟩; rw [hqu]
    have hx : (![u 0, u 1, 1, u 2] : Fin 4 → k) ≠ 0 :=
      fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
    rw [mem_singleton_iff, E.heq_qm _ (ch₂.hU.1 (hqu ▸ hq)), S.hbase₂ u hdu, ← Hvec_eq_zero_iff m hx,
      ← hh_pt u hdu, _root_.funext_iff]; exact Iff.rfl
  exact ⟨ch₂.U, h, ch₂.hU, ch₂.bwd_pt _ E.hd_um,
    fun b => ⟨ch₂.isRegularOn_evalPoly (hP b), fun q ⟨hqU, hqZ⟩ => (hZiff q hqU).mp hqZ b⟩, hZiff,
    fun z hz hzU => by
      rcases E.hX'_sub hz with ⟨q, hqX, yr, hzeq⟩; rcases exists_rep yr with ⟨y, rfl⟩
      have hfq : sFst z = q := by rw [hzeq, sFst_segre]
      rw [hfq] at hzU ⊢; rcases ch₂.fwd_pt q hzU with ⟨u, hdu, rfl⟩
      have hx : (![u 0, u 1, 1, u 2] : Fin 4 → k) ≠ 0 :=
        fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
      have hrel := E.hX'_rel hqX y ⟨_, hx⟩ (hzeq ▸ hz) (S.hbase₂ u hdu)
      exact ⟨y, hzeq, fun a b => by
        rw [congrFun (hh_pt u hdu) a, congrFun (hh_pt u hdu) b]; exact hrel a b⟩,
    fun q ⟨hqU, _⟩ y hrel => by
      rcases ch₂.fwd_pt q hqU with ⟨u, hdu, rfl⟩
      have hx : (![u 0, u 1, 1, u 2] : Fin 4 → k) ≠ 0 :=
        fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
      exact E.hX'_mk (ch₂.hU.1 hqU) y ⟨_, hx⟩ (S.hbase₂ u hdu) fun a b => by
        rw [← congrFun (hh_pt u hdu) a, ← congrFun (hh_pt u hdu) b]; exact hrel a b,
    fun q ⟨_, hqZ⟩ U' f _ hqU' hf => by
      rw [mem_singleton_iff.mp hqZ] at hqU' ⊢; exact chart_pt_ideal_gen ch₂ cm E.hd_um U' f hqU' hf⟩

lemma evenStep_isBlowup {m : ℕ} (S : EvenState k m) (E : EvenStepOut S) :
    IsBlowup S.X ({(S.D S.α₂).ch.pt ![0, 0, cVal m]}) E.X' sFst := by
  classical
  have hFE_eval : ∀ (β : Fin (S.K + 1)) (v : NonzeroVec k (S.n + 1))
      (x : NonzeroVec k 4) (aux : NonzeroVec k (S.K + 1)),
      (∀ c γ, v.1 (S.bIdx c γ) = x.1 c * aux.1 γ) →
      (fun b => eval v.1 (Hlin m (fun c => MvPolynomial.X (S.bIdx c β)) b)) =
        aux.1 β • Hvec m x.1 := fun β v x aux hvx =>
    funext fun b => by
      rw [eval_Hlin, show (fun c => eval v.1 (MvPolynomial.X (S.bIdx c β))) =
        aux.1 β • x.1 from funext fun c => by simp [hvx c β, mul_comm], Hvec_smul]
  have hrel : ∀ (β : Fin (S.K + 1)) (v : NonzeroVec k (S.n + 1)) (y : NonzeroVec k 3),
      mkProj v.1 v.2 ∈ S.X → segre (mkProj v.1 v.2) (mkProj y.1 y.2) ∈ E.X' →
      ∀ c d, y.1 c * eval v.1 (Hlin m (fun a => MvPolynomial.X (S.bIdx a β)) d) =
        y.1 d * eval v.1 (Hlin m (fun a => MvPolynomial.X (S.bIdx a β)) c) := fun β v y hq hz c d => by
    rcases S.hbase_bIdx v hq with ⟨x, aux, hbx, hvx⟩
    simp only [congrFun (hFE_eval β v x aux hvx), Pi.smul_apply, smul_eq_mul]
    linear_combination aux.1 β * E.hX'_rel hq y x hz hbx c d
  have hmk : ∀ (β : Fin (S.K + 1)) (v : NonzeroVec k (S.n + 1)) (y : NonzeroVec k 3),
      mkProj v.1 v.2 ∈ S.X \ {(S.D S.α₂).ch.pt ![0, 0, cVal m]} →
      (fun c => eval v.1 (Hlin m (fun a => MvPolynomial.X (S.bIdx a β)) c)) ≠ 0 →
      (∀ c d, y.1 c * eval v.1 (Hlin m (fun a => MvPolynomial.X (S.bIdx a β)) d) =
        y.1 d * eval v.1 (Hlin m (fun a => MvPolynomial.X (S.bIdx a β)) c)) →
      segre (mkProj v.1 v.2) (mkProj y.1 y.2) ∈ E.X' := fun β v y hq hFv hr => by
    rcases S.hbase_bIdx v hq.1 with ⟨x, aux, hbx, hvx⟩
    have hβ' : aux.1 β ≠ 0 := fun h0 => hFv (by simp [hFE_eval β v x aux hvx, h0])
    exact E.hX'_mk hq.1 y x hbx fun c d => mul_left_cancel₀ hβ' (by
      have := hr c d
      simp only [congrFun (hFE_eval β v x aux hvx), Pi.smul_apply, smul_eq_mul] at this
      linear_combination this)
  refine isBlowup_segreGraph S.hXi (isProjClosed_singleton _)
    (ssubset_iff_subset_ne.mpr
      ⟨E.hZX, fun h => E.hqsep_ne (mem_singleton_iff.mp (h.symm.subset (S.hVX E.hqsepV)))⟩)
    E.hX'c E.hX'i E.hX'_sub fun q₀ hq₀ => ?_
  by_cases hq₀Z : q₀ = (S.D S.α₂).ch.pt ![0, 0, cVal m]
  · rw [hq₀Z]; exact evenStep_pt_chart S E
  · rcases exists_rep q₀ with ⟨v₀, rfl⟩
    rcases S.hbase_bIdx v₀ hq₀ with ⟨x₀, aux₀, hbx₀, hvx₀⟩
    rcases Function.ne_iff.mp aux₀.2 with ⟨β, hβ⟩
    have hH₀ : Hvec m x₀.1 ≠ 0 := mt (Hvec_eq_zero_iff m x₀.2).mp
      (fun hb => hq₀Z ((E.heq_qm _ hq₀).mpr (hbx₀.trans hb)))
    exact segre_away_blowup_chart E.hX'_sub (isProjClosed_singleton _) _
      (isHomogeneous_Hlin m fun _ => MvPolynomial.isHomogeneous_X k _) (hrel β) (hmk β)
      ⟨hq₀, hq₀Z⟩ fun v hv => by
        rcases (mkProj_eq_iff v₀.2 v.2).mp hv.symm with ⟨s, hs, hsv⟩
        have he : (fun c => eval v.1 (Hlin m (fun a => MvPolynomial.X (S.bIdx a β)) c)) =
            (s * aux₀.1 β) • Hvec m x₀.1 := funext fun c => by
          rw [hsv, eval_smul_of_isHomogeneous
            (isHomogeneous_Hlin m (fun _ => MvPolynomial.isHomogeneous_X k _) c), pow_one,
            congrFun (hFE_eval β v₀ x₀ aux₀ hvx₀) c]; simp [mul_assoc]
        rw [he]; exact smul_ne_zero (mul_ne_zero hs hβ) hH₀

structure OddBlowupOut {m : ℕ} (S : EvenState k m) (E : EvenStepOut S) where
  Z' : Set (ProjSpace k (stepDim S.n 2 + 1))
  hZ'_def : Z' = {z | ∃ y : NonzeroVec k 3,
    z = segre ((S.D S.α₂).ch.pt ![0, 0, cVal m]) (mkProj y.1 y.2) ∧ y.1 0 + cVal m * y.1 1 = 0}
  hZ'V' : Z' ⊆ E.V'
  hZ'X' : Z' ⊆ E.X'
  hZ'c : IsProjClosed Z'
  hZ'i : IsProjIrreducible Z'
  hZ'ssub : Z' ⊂ E.X'
  hZ's : IsSmoothProjVariety Z' 1
  X'' : Set (ProjSpace k (stepDim (stepDim S.n 2) 3 + 1))
  hX''_sub : X'' ⊆ {p | ∃ z ∈ E.X', ∃ w : ProjSpace k 4, p = segre z w}
  hX''_mk : ∀ {z}, z ∈ E.X' → ∀ (w : NonzeroVec k 4) (q : ProjSpace k (S.n + 1))
    (y : NonzeroVec k 3) (x : NonzeroVec k 4),
    z = segre q (mkProj y.1 y.2) → q ∈ S.X → S.base q = mkProj x.1 x.2 →
    (∀ d e : Fin 4, w.1 d * Gvec m x.1 y.1 e = w.1 e * Gvec m x.1 y.1 d) →
    (∀ a b : Fin 3, w.1 a.castSucc * y.1 b ^ 2 = w.1 b.castSucc * y.1 a ^ 2) →
    segre z (mkProj w.1 w.2) ∈ X''
  hX''_rel : ∀ {q}, q ∈ S.X → ∀ (y : NonzeroVec k 3) (x : NonzeroVec k 4) (w : NonzeroVec k 4),
    segre (segre q (mkProj y.1 y.2)) (mkProj w.1 w.2) ∈ X'' → S.base q = mkProj x.1 x.2 →
    (∀ d e : Fin 4, w.1 d * Gvec m x.1 y.1 e = w.1 e * Gvec m x.1 y.1 d) ∧
    (∀ a b : Fin 3, w.1 a.castSucc * y.1 b ^ 2 = w.1 b.castSucc * y.1 a ^ 2)
  hX''c : IsProjClosed X''
  hX''i : IsProjIrreducible X''
  hZ'_iff : ∀ {q}, q ∈ S.X → ∀ (y : NonzeroVec k 3) (x : NonzeroVec k 4),
    segre q (mkProj y.1 y.2) ∈ E.X' → S.base q = mkProj x.1 x.2 →
    (segre q (mkProj y.1 y.2) ∈ Z' ↔ Gvec m x.1 y.1 = 0)
  φO : ProjSpace k (stepDim S.n 2 + 1) → ProjSpace k 4
  hφO_eq : ∀ {q}, q ∈ S.X → ∀ (y : NonzeroVec k 3) (x : NonzeroVec k 4),
    segre q (mkProj y.1 y.2) ∈ E.X' → S.base q = mkProj x.1 x.2 →
    ∀ hG : Gvec m x.1 y.1 ≠ 0,
      segre q (mkProj y.1 y.2) ∉ Z' ∧ φO (segre q (mkProj y.1 y.2)) = mkProj (Gvec m x.1 y.1) hG
  hFO_φ : ∀ (β : Fin (S.K + 1)) (u : NonzeroVec k (stepDim S.n 2 + 1))
    (hFu : (fun d => eval u.1 (Glin m (fun c b => MvPolynomial.X (sIdx (S.bIdx c β) b)) d)) ≠ 0),
    mkProj u.1 u.2 ∈ E.X' → mkProj u.1 u.2 ∉ Z' ∧
      φO (mkProj u.1 u.2) = mkProj _ hFu
  hO_graph : ∀ z ∈ E.X' \ Z', segre z (φO z) ∈ X''
  hO_uniq : ∀ p ∈ X'', sFst p ∉ Z' → p = segre (sFst p) (φO (sFst p))
  V'' : Set (ProjSpace k (stepDim (stepDim S.n 2) 3 + 1))
  W'' : Set (ProjSpace k (stepDim (stepDim S.n 2) 3 + 1))
  hV''_def : V'' = projClosure (X'' ∩ sFst ⁻¹' (E.V' \ Z'))
  hW''_def : W'' = projClosure (X'' ∩ sFst ⁻¹' (E.W' \ Z'))
  hV''c : IsProjClosed V''
  hV''i : IsProjIrreducible V''
  hV''X'' : V'' ⊆ X''
  hV''to : ∀ p ∈ V'', sFst p ∈ E.V'
  hV''away : ∀ p ∈ X'', sFst p ∉ Z' → (p ∈ V'' ↔ sFst p ∈ E.V')
  hW''c : IsProjClosed W''
  hW''i : IsProjIrreducible W''
  hW''X'' : W'' ⊆ X''
  hW''to : ∀ p ∈ W'', sFst p ∈ E.W'
  hW''away : ∀ p ∈ X'', sFst p ∉ Z' → (p ∈ W'' ↔ sFst p ∈ E.W')
  hpt2 : IsProperTransform Z' X'' sFst E.V' V''
  hsep'' : ∃ p ∈ V'', p ∉ W''

noncomputable def oddBlowup (m : ℕ) (S : EvenState k m) (E : EvenStepOut S) : OddBlowupOut S E := by
  classical
  let cm : k := cVal m
  have hcm : cm ≠ 0 := cVal_ne_zero m
  let ch₂ : RatChart S.X 3 := (S.D S.α₂).ch
  let um : Fin 3 → k := ![0, 0, cm]
  have hd_um := E.hd_um
  let qm : ProjSpace k (S.n + 1) := ch₂.pt um
  have hqmU₂ : qm ∈ ch₂.U := ch₂.bwd_pt um hd_um
  have hqmX : qm ∈ S.X := ch₂.hU.1 hqmU₂
  have hbase_qm := E.hbase_qm
  have heq_qm := E.heq_qm
  let qsep := E.qsep
  have hqsepV := E.hqsepV; have hqsepW := E.hqsepW; have hqsep_ne := E.hqsep_ne
  let Z : Set (ProjSpace k (S.n + 1)) := {qm}
  have hZX := E.hZX; have hZs := E.hZs
  let n' : ℕ := stepDim S.n 2
  let X' := E.X'; have hX'_sub := E.hX'_sub; have hX'_rel := @E.hX'_rel
  have hX'c := E.hX'c; have hX'i := E.hX'i; have hX's := E.hX's
  let φE := E.φE; have hE_graph := E.hE_graph; have hE_uniq := E.hE_uniq
  let V' := E.V'; let W' := E.W'
  have hV'c := E.hV'c; have hV'i := E.hV'i; have hV'X' := E.hV'X'
  have hV'to := E.hV'to; have hV'away := E.hV'away
  have hW'c := E.hW'c; have hW'i := E.hW'i; have hW'X' := E.hW'X'
  have hW'to := E.hW'to; have hW'away := E.hW'away
  have hW_out := E.hW_out; have hpt1 := E.hpt1; have hV' := E.hV'
  let base' : ProjSpace k (n' + 1) → ProjSpace k 4 := S.base ∘ sFst
  have hbase' := E.hbase'; have hch₂_num := E.hch₂_num
  let σA := σAP cm; let ηA := ηAP (k := k); let freeA := freeAP S.ix
  let vA := vAP cm; let wA := wAP cm; let erA := erAP cm
  let DCA := E.DCA; let chCA : Fin 3 → RatChart X' 3 := fun b => (DCA b).ch
  let UCA : Fin 3 → Set (ProjSpace k (n' + 1)) := fun b => (chCA b).U
  have hUCA_open : ∀ b, IsRelOpen X' (UCA b) := fun b => (chCA b).hU
  have hchCA_pt := E.hchCA_pt; have hchCA_er_zero := E.hchCA_er_zero
  have hCA_er_rel := E.hCA_er_rel
  let ι' : Type := Fin 3 ⊕ E.ιEA
  let D' : ι' → DivChart X' V' W' base' (m + 1) := Sum.elim DCA E.DEA
  have hEA_notZ := E.hEA_notZ; have hcov' := E.hcov'; have hcompat' := E.hcompat'
  let α₁' := E.α₁'; have hden₁' := E.hden₁'; have hfst_α₁' := E.hfst_α₁'
  have hH_σA := hH_σAP (k := k) m
  -- PART B: ODD BLOW-UP `2m + 1 → 2m + 2` (smooth curve `Z' ⊆ V' ∩ W'` via `Gvec m`)
  let Z' : Set (ProjSpace k (n' + 1)) :=
    {z | ∃ y : NonzeroVec k 3, z = segre qm (mkProj y.1 y.2) ∧ y.1 0 + cm * y.1 1 = 0}
  have hZ'V' : Z' ⊆ V' := by
    rintro _ ⟨y, rfl, hlin⟩
    by_cases hy1 : y.1 1 ≠ 0
    · let u : Fin 3 → k := ![0, -cm, y.1 2 / y.1 1]
      have hdu : eval u (chCA 1).den ≠ 0 := by
        rw [E.hchCA_den 1, eval_aeval_eq]
        have hf : (fun l => eval u (σAP (cVal m) 1 l)) = um := funext fun l => by fin_cases l <;> simp [σAP, u, um, cm]
        rwa [hf]
      have hpt : segre qm (mkProj y.1 y.2) = (chCA 1).pt u := by
        rcases hchCA_pt 1 u with ⟨hη, hp⟩; rw [hp]; congr 1
        · exact congrArg ch₂.pt (funext fun l => by fin_cases l <;> simp [σAP, u, um, cm])
        · refine (mkProj_eq_iff y.2 hη).mpr ⟨(y.1 1)⁻¹, inv_ne_zero hy1, ?_⟩
          have hy0 : y.1 0 = -(cm * y.1 1) := eq_neg_of_add_eq_zero_left hlin
          ext c; fin_cases c
          · simp [ηAP, u, hy0]; field_simp [hy1]
          · simp [ηAP, u, inv_mul_cancel₀ hy1]
          · simp [ηAP, u, div_eq_inv_mul]
      rw [hpt]
      exact ((DCA 1).v_zero _ ((chCA 1).bwd_pt u hdu)).mpr
        (by rw [E.hDCA_v 1, RatChart.evalPoly_pt]; simp [vAP, u, cm])
    · push Not at hy1
      have hy0 : y.1 0 = 0 := by simpa [hy1] using hlin
      have hy2 : y.1 2 ≠ 0 := fun h2 => y.2 (by ext c; fin_cases c <;> simp [hy0, hy1, h2])
      let u : Fin 3 → k := ![cm, 0, 0]
      have hdu : eval u (chCA 2).den ≠ 0 := by
        rw [E.hchCA_den 2, eval_aeval_eq]
        have hf : (fun l => eval u (σAP (cVal m) 2 l)) = um := funext fun l => by fin_cases l <;> simp [σAP, u, um, cm]
        rwa [hf]
      have hpt : segre qm (mkProj y.1 y.2) = (chCA 2).pt u := by
        rcases hchCA_pt 2 u with ⟨hη, hp⟩; rw [hp]; congr 1
        · exact congrArg ch₂.pt (funext fun l => by fin_cases l <;> simp [σAP, u, um, cm])
        · refine (mkProj_eq_iff y.2 hη).mpr ⟨(y.1 2)⁻¹, inv_ne_zero hy2, ?_⟩
          ext c; fin_cases c <;> simp [ηAP, u, hy0, hy1, inv_mul_cancel₀ hy2]
      rw [hpt]
      exact ((DCA 2).v_zero _ ((chCA 2).bwd_pt u hdu)).mpr
        (by rw [E.hDCA_v 2, RatChart.evalPoly_pt]; simp [vAP, u])
  have hZ'X' : Z' ⊆ X' := hZ'V'.trans hV'X'
  have hZ'c : IsProjClosed Z' := by
    let SZ' : Set (MvPolynomial (Fin (n' + 1)) k) :=
      {P | (∃ (β : Fin (S.K + 1)) (b d : Fin 3),
              P = Hlin m (fun c => MvPolynomial.X (sIdx (S.bIdx c β) b)) d) ∨
           (∃ j : Fin (S.n + 1),
              P = MvPolynomial.X (sIdx j 0) + C cm * MvPolynomial.X (sIdx j 1))}
    have hSZ' : ∀ P ∈ SZ', ∃ e, P.IsHomogeneous e := by
      rintro _ (⟨β, b, d, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨1, isHomogeneous_Hlin m (fun _ => MvPolynomial.isHomogeneous_X k _) d⟩
      · exact ⟨1, (MvPolynomial.isHomogeneous_X k _).add
          (by convert (isHomogeneous_C (Fin (n' + 1)) cm).mul (MvPolynomial.isHomogeneous_X k _) using 1)⟩
    have heq : Z' = X' ∩ projZeroLocus SZ' := by
      ext z; constructor
      · rintro ⟨y, rfl, hlin⟩
        refine ⟨hZ'X' ⟨y, rfl, hlin⟩, ?_⟩
        rcases S.hbase_bIdx ⟨ch₂.ptVec um, ch₂.ptVec_ne um⟩ hqmX with ⟨x, aux, hbx, hvx⟩
        have hH0 : Hvec m x.1 = 0 := (Hvec_eq_zero_iff m x.2).mpr (hbx.symm.trans hbase_qm)
        rintro _ (⟨β, b, d, rfl⟩ | ⟨j, rfl⟩)
        · refine (projVanishes_sSegre (isHomogeneous_Hlin m
            (fun _ => MvPolynomial.isHomogeneous_X k _) d) (ch₂.ptVec_ne um) y.2).mpr ?_
          rw [eval_Hlin]
          have : (fun c => eval (segreVec (ch₂.ptVec um) y.1)
              (MvPolynomial.X (sIdx (S.bIdx c β) b))) = (aux.1 β * y.1 b) • x.1 := by
            ext c; simpa only [eval_X, segreVec, sIdx, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] using (show ch₂.ptVec um (S.bIdx c β) * y.1 b = aux.1 β * y.1 b * x.1 c by
              have hc : ch₂.ptVec um (S.bIdx c β) = x.1 c * aux.1 β := hvx c β; rw [hc]; ring)
          rw [this, Hvec_smul, hH0, smul_zero]; rfl
        · refine (projVanishes_sSegre ((hSZ' _ (Or.inr ⟨j, rfl⟩)).choose_spec)
            (ch₂.ptVec_ne um) y.2).mpr ?_
          simp only [map_add, map_mul, eval_X, eval_C, segreVec, sIdx, Equiv.symm_apply_apply]
          linear_combination ch₂.ptVec um j * hlin
      · rintro ⟨hzX', hvan⟩
        rcases hX'_sub hzX' with ⟨q, hqX, yr, rfl⟩
        rcases exists_rep q with ⟨v, rfl⟩; rcases exists_rep yr with ⟨y, rfl⟩
        rcases S.hbase_bIdx v hqX with ⟨x, aux, hbx, hvx⟩
        rcases Function.ne_iff.mp aux.2 with ⟨β, hβ⟩
        rcases Function.ne_iff.mp y.2 with ⟨b, hb⟩
        have hH0 : Hvec m x.1 = 0 := by
          ext d
          have h0 := hvan _ (Or.inl ⟨β, b, d, rfl⟩) ⟨_, segreVec_ne_zero v.2 y.2⟩ rfl
          rw [eval_Hlin] at h0
          have : (fun c => eval (segreVec v.1 y.1) (MvPolynomial.X (sIdx (S.bIdx c β) b))) =
              (aux.1 β * y.1 b) • x.1 := by ext c; simpa only [eval_X, segreVec, sIdx, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] using (show v.1 (S.bIdx c β) * y.1 b = aux.1 β * y.1 b * x.1 c by rw [hvx c β]; ring)
          rw [this, Hvec_smul] at h0
          exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hβ hb)
        have hqm' : mkProj v.1 v.2 = qm :=
          (heq_qm _ hqX).mpr (hbx.trans ((Hvec_eq_zero_iff m x.2).mp hH0))
        rcases Function.ne_iff.mp v.2 with ⟨j, hj⟩
        have h0 := hvan _ (Or.inr ⟨j, rfl⟩) ⟨_, segreVec_ne_zero v.2 y.2⟩ rfl
        have h0' : v.1 j * y.1 0 + cm * (v.1 j * y.1 1) = 0 := by
          simpa only [map_add, map_mul, eval_X, eval_C, segreVec, sIdx, Equiv.symm_apply_apply] using h0
        have hlin : y.1 0 + cm * y.1 1 = 0 :=
          (mul_eq_zero.mp (show v.1 j * (y.1 0 + cm * y.1 1) = 0 by linear_combination h0')).resolve_left hj
        exact ⟨y, by rw [hqm'], hlin⟩
    rw [heq]; exact isProjClosed_inter hX'c ⟨SZ', hSZ', rfl⟩
  have hZ's : IsSmoothProjVariety Z' 1 :=
    isSmoothProjVariety_segreLine (by have := S.hn; dsimp only [stepDim]; omega)
      (ch₂.ptVec_ne um) (j₀ := S.ix 2) (by dsimp only [RatChart.ptVec]; rw [hch₂_num.1, hch₂_num.2.1]; simp) cm hZ'c rfl
  have hZ'i : IsProjIrreducible Z' := hZ's.2.1
  -- Define `X''` for the odd blow-up `2m + 1 → 2m + 2`.
  let n'' : ℕ := stepDim n' 3
  have hn'' : 3 ≤ n'' := by dsimp only [n'', stepDim]; omega
  let X'' : Set (ProjSpace k (n'' + 1)) :=
    {p | ∃ z ∈ X', ∃ (w : NonzeroVec k 4) (q : ProjSpace k (S.n + 1))
      (y : NonzeroVec k 3) (x : NonzeroVec k 4),
      p = segre z (mkProj w.1 w.2) ∧ z = segre q (mkProj y.1 y.2) ∧
      q ∈ S.X ∧ S.base q = mkProj x.1 x.2 ∧
      (∀ d e : Fin 4, w.1 d * Gvec m x.1 y.1 e = w.1 e * Gvec m x.1 y.1 d) ∧
      (∀ a b : Fin 3, w.1 a.castSucc * (y.1 b) ^ 2 = w.1 b.castSucc * (y.1 a) ^ 2)}
  have hX''_sub : X'' ⊆ {p | ∃ z ∈ X', ∃ w : ProjSpace k 4, p = segre z w} :=
    fun _ ⟨z, hz, w, _, _, _, hp, _⟩ => ⟨z, hz, mkProj w.1 w.2, hp⟩
  have hX''_rel : ∀ {q} (hq : q ∈ S.X) (y : NonzeroVec k 3) (x : NonzeroVec k 4)
      (w : NonzeroVec k 4),
      segre (segre q (mkProj y.1 y.2)) (mkProj w.1 w.2) ∈ X'' → S.base q = mkProj x.1 x.2 →
      (∀ d e : Fin 4, w.1 d * Gvec m x.1 y.1 e = w.1 e * Gvec m x.1 y.1 d) ∧
      (∀ a b : Fin 3, w.1 a.castSucc * (y.1 b) ^ 2 = w.1 b.castSucc * (y.1 a) ^ 2) := by
    intro q _ y x w ⟨_, _, w', q', y', x', hp, hz, _, hbx', hrG, hrW⟩ hbx
    rw [hz] at hp
    rcases segre_injective hp with ⟨hzeq, hww⟩
    rcases segre_injective hzeq with ⟨rfl, hyy⟩
    rcases (mkProj_eq_iff w'.2 w.2).mp hww.symm with ⟨cw, _, hcw⟩
    rcases (mkProj_eq_iff y'.2 y.2).mp hyy.symm with ⟨cy, _, hcy⟩
    rcases (mkProj_eq_iff x'.2 x.2).mp (hbx'.symm.trans hbx) with ⟨cx, _, hcx⟩
    refine ⟨fun d e => ?_, fun a b => ?_⟩
    · simp only [hcw, hcy, hcx, Pi.smul_apply, smul_eq_mul, Gvec_smul]
      linear_combination cw * cx * cy * hrG d e
    · simp only [hcw, hcy, Pi.smul_apply, smul_eq_mul]
      linear_combination cw * cy ^ 2 * hrW a b
  have hG_wy : ∀ {x : Fin 4 → k} {y : Fin 3 → k},
      (∀ a b : Fin 3, y a * Hvec m x b = y b * Hvec m x a) →
      ∀ a b : Fin 3, Gvec m x y a.castSucc * (y b) ^ 2 = Gvec m x y b.castSucc * (y a) ^ 2 := by
    intro x y hrel a b
    have hG : ∀ c : Fin 3, Gvec m x y c.castSucc = Hvec m x c * y c := fun c => by
      fin_cases c <;> rfl
    rw [hG a, hG b]; linear_combination -y a * y b * hrel a b
  have hX''c : IsProjClosed X'' := by
    let SG : Set (MvPolynomial (Fin (n'' + 1)) k) :=
      {P | (∃ (β : Fin (S.K + 1)) (d e : Fin 4),
              P = Glin m (fun c b => MvPolynomial.X (sIdx (sIdx (S.bIdx c β) b) d)) e -
                  Glin m (fun c b => MvPolynomial.X (sIdx (sIdx (S.bIdx c β) b) e)) d) ∨
           (∃ (j : Fin (S.n + 1)) (f : Fin 4) (a b : Fin 3),
              P = MvPolynomial.X (sIdx (sIdx j b) a.castSucc) *
                    MvPolynomial.X (sIdx (sIdx j b) f) -
                  MvPolynomial.X (sIdx (sIdx j a) b.castSucc) *
                    MvPolynomial.X (sIdx (sIdx j a) f))}
    have hSG : ∀ P ∈ SG, ∃ e, P.IsHomogeneous e := by
      rintro _ (⟨β, d, e, rfl⟩ | ⟨j, f, a, b, rfl⟩)
      · exact ⟨1, (isHomogeneous_Glin m (fun _ _ => MvPolynomial.isHomogeneous_X k _) e).sub
          (isHomogeneous_Glin m (fun _ _ => MvPolynomial.isHomogeneous_X k _) d)⟩
      · exact ⟨2, ((MvPolynomial.isHomogeneous_X k _).mul (MvPolynomial.isHomogeneous_X k _)).sub
          ((MvPolynomial.isHomogeneous_X k _).mul (MvPolynomial.isHomogeneous_X k _))⟩
    have heq : X'' = {p | ∃ z ∈ X', ∃ w : ProjSpace k 4, p = segre z w} ∩ projZeroLocus SG := by
      ext p; constructor
      · rintro ⟨z, hz, w, q, y, x, rfl, rfl, hq, hbx, hrG, hrW⟩
        refine ⟨⟨_, hz, _, rfl⟩, ?_⟩
        rcases exists_rep q with ⟨v, rfl⟩
        rcases S.hbase_bIdx v hq with ⟨x', aux, hbx', hvx⟩
        rcases (mkProj_eq_iff x.2 x'.2).mp (hbx.symm.trans hbx') with ⟨cx, _, hcx'⟩
        rintro _ (⟨β, d, e, rfl⟩ | ⟨j, f, a, b, rfl⟩)
        · refine (projVanishes_sSegre ((hSG _ (Or.inl ⟨β, d, e, rfl⟩)).choose_spec)
            (segreVec_ne_zero v.2 y.2) w.2).mpr ?_
          rw [map_sub,
            eval_Glin m _ (x := x.1) (y := y.1) (s := cx * aux.1 β * w.1 d)
              (fun c b => by simp [segreVec, sIdx, hvx c β, hcx']; ring),
            eval_Glin m _ (x := x.1) (y := y.1) (s := cx * aux.1 β * w.1 e)
              (fun c b => by simp [segreVec, sIdx, hvx c β, hcx']; ring)]
          linear_combination cx * aux.1 β * hrG d e
        · refine (projVanishes_sSegre ((hSG _ (Or.inr ⟨j, f, a, b, rfl⟩)).choose_spec)
            (segreVec_ne_zero v.2 y.2) w.2).mpr ?_
          simp only [map_sub, map_mul, eval_X, segreVec, sIdx, Equiv.symm_apply_apply]
          linear_combination (v.1 j) ^ 2 * w.1 f * hrW a b
      · rintro ⟨⟨z, hz, wr, rfl⟩, hvan⟩
        rcases hX'_sub hz with ⟨q, hq, yr, rfl⟩
        rcases exists_rep q with ⟨v, rfl⟩; rcases exists_rep yr with ⟨y, rfl⟩
        rcases exists_rep wr with ⟨w, rfl⟩
        rcases S.hbase_bIdx v hq with ⟨x, aux, hbx, hvx⟩
        rcases Function.ne_iff.mp aux.2 with ⟨β, hβ⟩
        rcases Function.ne_iff.mp v.2 with ⟨j, hj⟩
        rcases Function.ne_iff.mp w.2 with ⟨f, hf⟩
        refine ⟨_, hz, w, _, y, x, rfl, rfl, hq, hbx, fun d e => ?_, fun a b => ?_⟩
        · have h0 := hvan _ (Or.inl ⟨β, d, e, rfl⟩)
            ⟨_, segreVec_ne_zero (segreVec_ne_zero v.2 y.2) w.2⟩ rfl
          rw [map_sub,
            eval_Glin m _ (x := x.1) (y := y.1) (s := aux.1 β * w.1 d)
              (fun c b => by simp [segreVec, hvx c β]; ring),
            eval_Glin m _ (x := x.1) (y := y.1) (s := aux.1 β * w.1 e)
              (fun c b => by simp [segreVec, hvx c β]; ring)] at h0
          exact sub_eq_zero.mp ((mul_eq_zero.mp
            (show aux.1 β * (w.1 d * Gvec m x.1 y.1 e - w.1 e * Gvec m x.1 y.1 d) = 0 by
              linear_combination h0)).resolve_left hβ)
        · have h0 := hvan _ (Or.inr ⟨j, f, a, b, rfl⟩)
            ⟨_, segreVec_ne_zero (segreVec_ne_zero v.2 y.2) w.2⟩ rfl
          simp only [map_sub, map_mul, eval_X, segreVec, sIdx, Equiv.symm_apply_apply] at h0
          exact sub_eq_zero.mp ((mul_eq_zero.mp
            (show ((v.1 j) ^ 2 * w.1 f) *
              (w.1 a.castSucc * (y.1 b) ^ 2 - w.1 b.castSucc * (y.1 a) ^ 2) = 0 by
              linear_combination h0)).resolve_left (mul_ne_zero (pow_ne_zero 2 hj) hf))
    rw [heq]; exact isProjClosed_inter (isProjClosed_segrePreimage hX'c) ⟨SG, hSG, rfl⟩
  -- `Z'` characterization via `Gvec m x y = 0` and linear forms `FO β`
  have hZ'_iff : ∀ {q} (hq : q ∈ S.X) (y : NonzeroVec k 3) (x : NonzeroVec k 4),
      segre q (mkProj y.1 y.2) ∈ X' → S.base q = mkProj x.1 x.2 →
      (segre q (mkProj y.1 y.2) ∈ Z' ↔ Gvec m x.1 y.1 = 0) := fun hq y x hzX' hbx => by
    rw [Gvec_eq_zero_iff m x.2 y.2 (hX'_rel hq y x hzX' hbx), ← hbx, ← heq_qm _ hq]
    refine ⟨?_, fun ⟨hqm', hlin⟩ => ⟨y, by rw [hqm'], hlin⟩⟩
    rintro ⟨y', heq, hlin'⟩
    rcases segre_injective heq with ⟨rfl, hyy⟩
    rcases (mkProj_eq_iff y'.2 y.2).mp hyy.symm with ⟨cy, _, hcy⟩
    exact ⟨rfl, by simp only [hcy, Pi.smul_apply, smul_eq_mul]; linear_combination cy * hlin'⟩
  let FO : Fin (S.K + 1) → Fin 4 → MvPolynomial (Fin (n' + 1)) k := fun β =>
    Glin m (fun c b => MvPolynomial.X (sIdx (S.bIdx c β) b))
  have hFO_hom : ∀ β d, (FO β d).IsHomogeneous 1 := fun β =>
    isHomogeneous_Glin m fun _ _ => MvPolynomial.isHomogeneous_X k _
  have hFO_eval : ∀ (β : Fin (S.K + 1)) (v : NonzeroVec k (S.n + 1)) (y : NonzeroVec k 3)
      (x : NonzeroVec k 4) (aux : NonzeroVec k (S.K + 1)),
      (∀ c γ, v.1 (S.bIdx c γ) = x.1 c * aux.1 γ) →
      (fun d => eval (segreVec v.1 y.1) (FO β d)) = aux.1 β • Gvec m x.1 y.1 :=
    fun β v y x aux hvx => funext fun d =>
      eval_Glin m (fun c b => MvPolynomial.X (sIdx (S.bIdx c β) b)) (x := x.1) (y := y.1)
        (s := aux.1 β) (fun c b => by
          simp only [eval_X, segreVec, sIdx, Equiv.symm_apply_apply, hvx c β]; ring) d
  let φO : ProjSpace k (n' + 1) → ProjSpace k 4 := fun z =>
    let u := Classical.choose (exists_rep z)
    if h : ∃ β : Fin (S.K + 1), (fun d => eval u.1 (FO β d)) ≠ 0 then
      let β := Classical.choose h
      mkProj (fun d => eval u.1 (FO β d)) (Classical.choose_spec h)
    else basePt 0
  have hφO_eq : ∀ {q} (hq : q ∈ S.X) (y : NonzeroVec k 3) (x : NonzeroVec k 4),
      segre q (mkProj y.1 y.2) ∈ X' → S.base q = mkProj x.1 x.2 →
      ∀ hG : Gvec m x.1 y.1 ≠ 0,
        segre q (mkProj y.1 y.2) ∉ Z' ∧
        φO (segre q (mkProj y.1 y.2)) = mkProj (Gvec m x.1 y.1) hG :=
    fun {q} hq y x hzX' hbx hG => by
      refine ⟨mt (hZ'_iff hq y x hzX' hbx).mp hG, ?_⟩
      rcases exists_rep q with ⟨v, rfl⟩
      rcases S.hbase_bIdx v hq with ⟨x', aux, hbx', hvx⟩
      rcases (mkProj_eq_iff x.2 x'.2).mp (hbx.symm.trans hbx') with ⟨cx, hcx, hcx'⟩
      set z := segre (mkProj v.1 v.2) (mkProj y.1 y.2)
      dsimp only [φO]
      set u := Classical.choose (exists_rep z)
      rcases (mkProj_eq_iff (segreVec_ne_zero v.2 y.2) u.2).mp
        (Classical.choose_spec (exists_rep z)).symm with ⟨cu, hcu, hcu_eq⟩
      have hevu : ∀ β, (fun d => eval u.1 (FO β d)) = (cu * aux.1 β * cx) • Gvec m x.1 y.1 :=
        fun β => by
          ext d; rw [hcu_eq, eval_smul_of_isHomogeneous (hFO_hom β d), pow_one,
            congrFun (hFO_eval β v y x' aux hvx) d]; have hgs := Gvec_smul m cx 1 x.1 y.1; simp only [one_smul] at hgs
          rw [hcx', hgs]
          simp only [Pi.smul_apply, smul_eq_mul, mul_one]; ring
      rcases Function.ne_iff.mp aux.2 with ⟨β₀, hβ₀⟩
      have hex : ∃ β, (fun d => eval u.1 (FO β d)) ≠ 0 :=
        ⟨β₀, by rw [hevu β₀]; exact smul_ne_zero (mul_ne_zero (mul_ne_zero hcu hβ₀) hcx) hG⟩
      rw [dif_pos hex]
      set β := Classical.choose hex
      have hβ_spec : (fun d => eval u.1 (FO β d)) ≠ 0 := Classical.choose_spec hex
      have hsc : cu * aux.1 β * cx ≠ 0 := fun h0 => hβ_spec (by simp [hevu β, h0])
      exact ((mkProj_eq_iff hG hβ_spec).mpr ⟨_, hsc, hevu β⟩).symm
  have hFO_φ : ∀ (β : Fin (S.K + 1)) (u : NonzeroVec k (n' + 1))
      (hFu : (fun d => eval u.1 (FO β d)) ≠ 0),
      mkProj u.1 u.2 ∈ X' → mkProj u.1 u.2 ∉ Z' ∧
        φO (mkProj u.1 u.2) = mkProj (fun d => eval u.1 (FO β d)) hFu := fun β u hFu huX' => by
    rcases hX'_sub huX' with ⟨q, hq, yr, hzeq⟩
    rcases exists_rep q with ⟨v, rfl⟩; rcases exists_rep yr with ⟨y, rfl⟩
    rcases S.hbase_bIdx v hq with ⟨x, aux, hbx, hvx⟩
    rcases (mkProj_eq_iff (segreVec_ne_zero v.2 y.2) u.2).mp hzeq.symm with ⟨cu, hcu, hcu_eq⟩
    have hev : (fun d => eval u.1 (FO β d)) = (cu * aux.1 β) • Gvec m x.1 y.1 := by
      ext d; rw [hcu_eq, eval_smul_of_isHomogeneous (hFO_hom β d), pow_one,
        congrFun (hFO_eval β v y x aux hvx) d]; simp; ring
    have hsc : cu * aux.1 β ≠ 0 := fun h0 => hFu (by simp [hev, h0])
    have hG : Gvec m x.1 y.1 ≠ 0 := fun h0 => hFu (by simp [hev, h0])
    rcases hφO_eq hq y x (hzeq ▸ huX') hbx hG with ⟨hnZ', hφ⟩
    rw [← hzeq] at hnZ' hφ
    exact ⟨hnZ', hφ.trans ((mkProj_eq_iff hG hFu).mpr ⟨_, hsc, hev⟩)⟩
  have hφO_reg : IsRegularMap (X' \ Z') univ φO := by
    refine isRegularMap_of_local_homog (fun _ _ => mem_univ _) fun z ⟨hzX', hzZ'⟩ => ?_
    rcases hX'_sub hzX' with ⟨q, hq, yr, rfl⟩
    rcases exists_rep q with ⟨v, rfl⟩; rcases exists_rep yr with ⟨y, rfl⟩
    rcases S.hbase_bIdx v hq with ⟨x, aux, hbx, hvx⟩
    rcases Function.ne_iff.mp aux.2 with ⟨β, hβ⟩
    have hG : Gvec m x.1 y.1 ≠ 0 := mt (hZ'_iff hq y x hzX' hbx).mpr hzZ'
    rcases Function.ne_iff.mp hG with ⟨d₀, hd₀⟩
    refine ⟨{r ∈ X' \ Z' | ¬ ProjVanishes (FO β d₀) r}, 1, FO β,
      isRelOpen_nonvanish _ (hFO_hom β d₀),
      ⟨⟨hzX', hzZ'⟩, fun h => mul_ne_zero hβ hd₀ (by
        have := h ⟨_, segreVec_ne_zero v.2 y.2⟩ rfl
        rwa [congrFun (hFO_eval β v y x aux hvx) d₀] at this)⟩,
      hFO_hom β, fun u ⟨⟨huX', _⟩, hnu⟩ => ?_⟩
    have hne : (fun d => eval u.1 (FO β d)) ≠ 0 := fun h0 =>
      hnu ((projVanishes_mkProj_iff (hFO_hom β d₀) u.2).mpr (congrFun h0 d₀))
    exact ⟨hne, (hFO_φ β u hne huX').2⟩
  have hO_graph : ∀ z ∈ X' \ Z', segre z (φO z) ∈ X'' := fun z ⟨hzX', hzZ'⟩ => by
    rcases hX'_sub hzX' with ⟨q, hq, yr, rfl⟩
    rcases exists_rep yr with ⟨y, rfl⟩; rcases exists_rep (S.base q) with ⟨x, hbx⟩
    have hG : Gvec m x.1 y.1 ≠ 0 := mt (hZ'_iff hq y x hzX' hbx.symm).mpr hzZ'
    rw [(hφO_eq hq y x hzX' hbx.symm hG).2]
    exact ⟨_, hzX', ⟨_, hG⟩, q, y, x, rfl, rfl, hq, hbx.symm,
      fun _ _ => mul_comm _ _, hG_wy (hX'_rel hq y x hzX' hbx.symm)⟩
  have hO_uniq : ∀ p ∈ X'', sFst p ∉ Z' → p = segre (sFst p) (φO (sFst p)) := by
    rintro _ ⟨z, hzX', w, q, y, x, rfl, rfl, hq, hbx, hrG, _⟩ hnZ'
    rw [sFst_segre] at hnZ' ⊢
    have hG : Gvec m x.1 y.1 ≠ 0 := mt (hZ'_iff hq y x hzX' hbx).mpr hnZ'
    rw [(hφO_eq hq y x hzX' hbx hG).2]; congr 1
    rcases Function.ne_iff.mp hG with ⟨e₀, he₀⟩
    rcases Function.ne_iff.mp w.2 with ⟨d₀, hd₀⟩
    have hwe₀ : w.1 e₀ ≠ 0 := fun h0 => mul_ne_zero hd₀ he₀ (by rw [hrG d₀ e₀, h0, zero_mul])
    exact (mkProj_eq_iff w.2 hG).mpr ⟨Gvec m x.1 y.1 e₀ / w.1 e₀, div_ne_zero he₀ hwe₀,
      funext fun d => by
        simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hwe₀]
        linear_combination -hrG d e₀⟩
  -- `X'' = projClosure (X'' ∩ sFst ⁻¹' (X' \ Z'))`, hence irreducible.
  have hX''_cl : X'' = projClosure (X'' ∩ sFst ⁻¹' (X' \ Z')) := by
    refine Subset.antisymm ?_ (projClosure_minimal inter_subset_left hX''c)
    rintro _ ⟨z, hzX', w, q, y, x, rfl, rfl, hq, hbx, hrG, hrW⟩
    by_cases hzZ' : segre q (mkProj y.1 y.2) ∈ Z'
    · rcases hzZ' with ⟨y', heq, hlin'⟩
      rcases segre_injective heq with ⟨rfl, hyy⟩
      rcases (mkProj_eq_iff y'.2 y.2).mp hyy.symm with ⟨cy, _, hcy⟩
      have hlin : y.1 0 + cm * y.1 1 = 0 := by
        rw [hcy]; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination cy * hlin'
      rcases Function.ne_iff.mp y.2 with ⟨a₀, ha₀⟩
      let τ : k := w.1 a₀.castSucc / (y.1 a₀) ^ 2
      have hw_τ : ∀ a : Fin 3, w.1 a.castSucc = τ * (y.1 a) ^ 2 := fun a => by
        dsimp only [τ]; rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 ha₀)]
        linear_combination hrW a a₀
      -- Unified polynomial curve `y(t) = .[y_0 + w_3 t, y_1, y_2]`, `u(t) = t τ y(t) + um`,
      -- `w(t) = .[τ y(t)_0^2, τ y_1^2, τ y_2^2, w_3]` (works for both `τ ≠ 0` and `τ = 0`)
      let γy : Fin 3 → MvPolynomial (Fin 1) k :=
        ![C (y.1 0) + C (w.1 3) * MvPolynomial.X 0, C (y.1 1), C (y.1 2)]
      let γu : Fin 3 → MvPolynomial (Fin 1) k :=
        ![C τ * MvPolynomial.X 0 * γy 0, C τ * MvPolynomial.X 0 * γy 1,
          C cm + C τ * MvPolynomial.X 0 * γy 2]
      let γw : Fin 4 → MvPolynomial (Fin 1) k :=
        ![C τ * γy 0 ^ 2, C τ * γy 1 ^ 2, C τ * γy 2 ^ 2, C (w.1 3)]
      let Φq : Fin (S.n + 1) → MvPolynomial (Fin 1) k := fun j =>
        aeval γu (ch₂.num j * ∏ j' ∈ Finset.univ.erase j, ch₂.qden j')
      let Γ : Fin (n'' + 1) → MvPolynomial (Fin 1) k := fun idx =>
        let p1 := finProdFinEquiv.symm idx
        let p0 := finProdFinEquiv.symm p1.1
        Φq p0.1 * γy p0.2 * γw p1.2
      have hγu0 : (fun l => eval (0 : Fin 1 → k) (γu l)) = um := by
        ext l; fin_cases l <;> simp [γu, um]
      have hγy0 : (fun b => eval (0 : Fin 1 → k) (γy b)) = y.1 := by
        ext b; fin_cases b <;> simp [γy]
      have hγw0 : (fun d => eval (0 : Fin 1 → k) (γw d)) = w.1 := by
        ext d; fin_cases d
        · simpa [γw, γy] using (hw_τ 0).symm
        · simpa [γw, γy] using (hw_τ 1).symm
        · simpa [γw, γy] using (hw_τ 2).symm
        · simp [γw]
      rcases Function.ne_iff.mp w.2 with ⟨d₀, hd₀⟩
      let D : MvPolynomial (Fin 1) k :=
        aeval γu ch₂.den * MvPolynomial.X 0 * γy a₀ * γw d₀
      have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
        (fun h => hd_um (by change eval um ch₂.den = 0; rw [← hγu0, ← eval_aeval_eq, h, map_zero]))
        (MvPolynomial.X_ne_zero 0))
        (fun h => ha₀ (by rw [← hγy0]; simp [h])))
        (fun h => hd₀ (by rw [← hγw0]; simp [h]))
      have hΦu : ∀ r : Fin 3 → k, eval r ch₂.den ≠ 0 →
          (fun j => eval r (ch₂.num j * ∏ j' ∈ Finset.univ.erase j, ch₂.qden j')) =
            (∏ j, eval r (ch₂.qden j)) • ch₂.ptVec r := fun r hdr => by
        ext j; simp only [map_mul, map_prod, Pi.smul_apply, smul_eq_mul, RatChart.ptVec]
        have hqj := ch₂.qden_ne j r hdr
        rw [← Finset.mul_prod_erase Finset.univ (fun j' => eval r (ch₂.qden j')) (Finset.mem_univ j)]
        field_simp
      let c0 : k := ∏ j, eval um (ch₂.qden j)
      have hc0 : c0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ch₂.qden_ne j um hd_um
      have hv0 := segreVec_ne_zero (segreVec_ne_zero (ch₂.ptVec_ne um) y.2) w.2
      have hcv : c0 • segreVec (segreVec (ch₂.ptVec um) y.1) w.1 ≠ 0 := smul_ne_zero hc0 hv0
      change mkProj (segreVec (segreVec (ch₂.ptVec um) y.1) w.1) hv0 ∈ _
      rw [(mkProj_eq_iff hv0 hcv).mpr ⟨c0, hc0, rfl⟩]
      refine mem_projClosure_of_curve hcv Γ D hD
        (fun idx => by
          dsimp only [Γ, Φq]; rw [map_mul, map_mul, eval_aeval_eq, hγu0,
            congrFun (hΦu um hd_um), congrFun hγy0, congrFun hγw0]
          simp only [Pi.smul_apply, smul_eq_mul, segreVec, mul_assoc]; rfl)
        fun t hdt => ?_
      simp only [D, map_mul] at hdt
      have hdu := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hdt))
      have ht : t ≠ 0 := by
        simpa using right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hdt))
      have hya := right_ne_zero_of_mul (left_ne_zero_of_mul hdt)
      have hwd := right_ne_zero_of_mul hdt
      set ut : Fin 3 → k := fun l => eval ![t] (γu l)
      set yt : Fin 3 → k := fun b => eval ![t] (γy b)
      set wt : Fin 4 → k := fun d => eval ![t] (γw d)
      have hdut : eval ut ch₂.den ≠ 0 := by rwa [← eval_aeval_eq]
      have hyt : yt ≠ 0 := fun h0 => hya (congrFun h0 a₀)
      have hwt : wt ≠ 0 := fun h0 => hwd (congrFun h0 d₀)
      let ct : k := ∏ j, eval ut (ch₂.qden j)
      have hct : ct ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ch₂.qden_ne j ut hdut
      have hvec : (fun idx => eval ![t] (Γ idx)) =
          ct • segreVec (segreVec (ch₂.ptVec ut) yt) wt := by
        ext idx; dsimp only [Γ, Φq, ct]; rw [map_mul, map_mul, eval_aeval_eq,
          congrFun (hΦu ut hdut)]
        simp only [Pi.smul_apply, smul_eq_mul, segreVec, ut, yt, wt, mul_assoc]
      have hvt := segreVec_ne_zero (segreVec_ne_zero (ch₂.ptVec_ne ut) hyt) hwt
      have hne : (fun idx => eval ![t] (Γ idx)) ≠ 0 := by rw [hvec]; exact smul_ne_zero hct hvt
      refine ⟨hne, ?_⟩
      suffices hs : segre (segre (ch₂.pt ut) (mkProj yt hyt)) (mkProj wt hwt) ∈ X'' ∩ sFst ⁻¹' (X' \ Z') by
        have heq : mkProj (fun idx => eval ![t] (Γ idx)) hne =
            segre (segre (ch₂.pt ut) (mkProj yt hyt)) (mkProj wt hwt) :=
          ((mkProj_eq_iff hvt hne).mpr ⟨ct, hct, hvec⟩).symm
        exact heq.symm ▸ hs
      have hxt : (![ut 0, ut 1, 1, ut 2] : Fin 4 → k) ≠ 0 :=
        fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
      have hqtX : ch₂.pt ut ∈ S.X := ch₂.hU.1 (ch₂.bwd_pt ut hdut)
      have hHt : Hvec m ![ut 0, ut 1, 1, ut 2] = (τ * t) • yt := by
        ext b; fin_cases b <;> simp [Hvec, ut, yt, γu, cm]
      have hGt : Gvec m ![ut 0, ut 1, 1, ut 2] yt = t • wt := by
        ext d; fin_cases d <;> simp [Gvec, ut, yt, wt, γu, γy, γw, cm] <;> ring_nf
        linear_combination hlin
      have hztX' : segre (ch₂.pt ut) (mkProj yt hyt) ∈ X' :=
        E.hX'_mk hqtX ⟨yt, hyt⟩ ⟨_, hxt⟩ (S.hbase₂ ut hdut) (fun a b => by simp [hHt]; ring)
      have hptX'' : segre (segre (ch₂.pt ut) (mkProj yt hyt)) (mkProj wt hwt) ∈ X'' :=
        ⟨_, hztX', ⟨wt, hwt⟩, _, ⟨yt, hyt⟩, ⟨_, hxt⟩, rfl, rfl, hqtX, S.hbase₂ ut hdut,
          fun d e => by simp [hGt]; ring,
          fun a b => by fin_cases a <;> fin_cases b <;> simp [wt, yt, γw] <;> ring⟩
      refine ⟨hptX'', ?_⟩
      show sFst (segre (segre (ch₂.pt ut) (mkProj yt hyt)) (mkProj wt hwt)) ∈ X' \ Z'
      rw [sFst_segre]
      exact ⟨hztX', mt (hZ'_iff hqtX ⟨yt, hyt⟩ ⟨_, hxt⟩ hztX' (S.hbase₂ ut hdut)).mp
        (by rw [hGt]; exact smul_ne_zero ht hwt)⟩
    · exact subset_projClosure _
        ⟨⟨_, hzX', w, q, y, x, rfl, rfl, hq, hbx, hrG, hrW⟩,
          by rw [mem_preimage, sFst_segre]; exact ⟨hzX', hzZ'⟩⟩
  have hsep'_notZ' : ∀ z, sFst z ≠ qm → z ∉ Z' := fun _ hne ⟨_, hzy, _⟩ =>
    hne (by rw [hzy, sFst_segre])
  let zsep : ProjSpace k (n' + 1) := segre qsep (φE qsep)
  have hzsep_fst : sFst zsep = qsep := sFst_segre _ _
  have hzsepV' : zsep ∈ V' :=
    (hV'away zsep (hE_graph qsep ⟨S.hVX hqsepV, hqsep_ne⟩)
      (by rw [hzsep_fst]; exact hqsep_ne)).mpr (by rwa [hzsep_fst])
  have hzsepW' : zsep ∉ W' := fun h => hqsepW (by have := hW'to zsep h; rwa [hzsep_fst] at this)
  have hzsepZ' : zsep ∉ Z' := hsep'_notZ' zsep (by rw [hzsep_fst]; exact hqsep_ne)
  have hW'_out : (W' \ Z').Nonempty := by
    rcases hW_out with ⟨qw, hqwW, hqwZ⟩
    exact ⟨segre qw (φE qw),
      (hW'away _ (hE_graph qw ⟨S.hWX hqwW, hqwZ⟩) (by rw [sFst_segre]; exact hqwZ)).mpr (by rwa [sFst_segre]),
      fun ⟨_, hzy, _⟩ => hqwZ (by have := congrArg sFst hzy; simpa [sFst_segre] using this)⟩
  have hX''i : IsProjIrreducible X'' := by
    rw [hX''_cl]
    exact (strictTransform_props hX''c hX''_sub hO_graph hO_uniq hφO_reg hZ'c hX'c hX'i
      Subset.rfl ⟨zsep, hV'X' hzsepV', hzsepZ'⟩).2.1
  let V'' : Set (ProjSpace k (n'' + 1)) := projClosure (X'' ∩ sFst ⁻¹' (V' \ Z'))
  let W'' : Set (ProjSpace k (n'' + 1)) := projClosure (X'' ∩ sFst ⁻¹' (W' \ Z'))
  rcases strictTransform_props hX''c hX''_sub hO_graph hO_uniq hφO_reg hZ'c hV'c hV'i hV'X'
    ⟨zsep, hzsepV', hzsepZ'⟩ with ⟨hV''c, hV''i, hV''X'', hpt2, hV''to, hV''away⟩
  rcases strictTransform_props hX''c hX''_sub hO_graph hO_uniq hφO_reg hZ'c hW'c hW'i hW'X'
    hW'_out with ⟨hW''c, hW''i, hW''X'', _, hW''to, hW''away⟩
  have hsep'' : ∃ p ∈ V'', p ∉ W'' :=
    ⟨segre zsep (φO zsep),
      (hV''away _ (hO_graph zsep ⟨hV'X' hzsepV', hzsepZ'⟩)
        (by rw [sFst_segre]; exact hzsepZ')).mpr (by rwa [sFst_segre]),
      fun h => hzsepW' (by have := hW''to _ h; rwa [sFst_segre] at this)⟩
  -- `IsBlowup X' Z' X'' sFst` via `isBlowup_segreGraph` + `taylor3_line` on `UCA 1`, `UCA 2`.
  have hZ'ssub : Z' ⊂ X' := ssubset_iff_subset_ne.mpr
    ⟨hZ'X', fun h => hzsepZ' (h.symm ▸ hV'X' hzsepV')⟩
  exact
    { Z' := Z', hZ'_def := rfl, hZ'V' := hZ'V', hZ'X' := hZ'X',
      hZ'c := hZ'c, hZ'i := hZ'i, hZ'ssub := hZ'ssub, hZ's := hZ's,
      X'' := X'', hX''_sub := hX''_sub,
      hX''_mk := fun hz w q y x hzq hq hbx hrG hrW =>
        ⟨_, hz, w, q, y, x, rfl, hzq, hq, hbx, hrG, hrW⟩,
      hX''_rel := @hX''_rel, hX''c := hX''c, hX''i := hX''i,
      hZ'_iff := @hZ'_iff, φO := φO, hφO_eq := @hφO_eq, hFO_φ := hFO_φ,
      hO_graph := hO_graph, hO_uniq := hO_uniq,
      V'' := V'', W'' := W'', hV''_def := rfl, hW''_def := rfl,
      hV''c := hV''c, hV''i := hV''i, hV''X'' := hV''X'',
      hV''to := hV''to, hV''away := hV''away,
      hW''c := hW''c, hW''i := hW''i, hW''X'' := hW''X'',
      hW''to := hW''to, hW''away := hW''away,
      hpt2 := hpt2, hsep'' := hsep'' }

lemma oddBlowup_isBlowup {m : ℕ} (S : EvenState k m) (E : EvenStepOut S) (O : OddBlowupOut S E) :
    IsBlowup E.X' O.Z' O.X'' sFst := by
  let cm : k := cVal m; let ch₂ := (S.D S.α₂).ch; let um : Fin 3 → k := ![0, 0, cm]
  let qm := ch₂.pt um; have hqmU₂ : qm ∈ ch₂.U := ch₂.bwd_pt um E.hd_um
  let n' : ℕ := stepDim S.n 2; let X' := E.X'; let Z' := O.Z'; let X'' := O.X''
  have hX'_sub := E.hX'_sub; have hX'_rel := @E.hX'_rel; have hX'i := E.hX'i
  have hZ'X' := O.hZ'X'; have hZ'c := O.hZ'c; have hZ'ssub := O.hZ'ssub
  have hX''c := O.hX''c; have hX''i := O.hX''i; have hX''_sub := O.hX''_sub
  have hX''_rel := @O.hX''_rel; have hZ'_iff := @O.hZ'_iff
  have hch₂_num := E.hch₂_num; let σA := σAP cm; let ηA := ηAP (k := k)
  let chCA : Fin 3 → RatChart X' 3 := fun b => (E.DCA b).ch
  let UCA : Fin 3 → Set (ProjSpace k (n' + 1)) := fun b => (chCA b).U
  have hUCA_open : ∀ b, IsRelOpen X' (UCA b) := fun b => (chCA b).hU
  have hchCA_pt := E.hchCA_pt; have hH_σA := hH_σAP (k := k) m
  let gAP := gAPP cm; have hgAP_eq := hgAPP_eq (k := k) m
  have hG_wy : ∀ {x : Fin 4 → k} {y : Fin 3 → k},
      (∀ a b : Fin 3, y a * Hvec m x b = y b * Hvec m x a) →
      ∀ a b : Fin 3, Gvec m x y a.castSucc * y b ^ 2 = Gvec m x y b.castSucc * y a ^ 2 := by
    intro x y hr a b
    have h := hr a b; fin_cases a <;> fin_cases b <;> (simp [Gvec, Hvec] at h ⊢; try ring)
    · linear_combination -(y 0 * y 1) * h
    · linear_combination -(y 0 * y 2) * h
    · linear_combination -(y 1 * y 0) * h
    · linear_combination -(y 1 * y 2) * h
    · linear_combination -(y 2 * y 0) * h
    · linear_combination -(y 2 * y 1) * h
  let FO : Fin (S.K + 1) → Fin 4 → MvPolynomial (Fin (n' + 1)) k := fun β =>
    Glin m (fun c b => MvPolynomial.X (sIdx (S.bIdx c β) b))
  have hFO_hom : ∀ β d, (FO β d).IsHomogeneous 1 := fun β =>
    isHomogeneous_Glin m fun _ _ => MvPolynomial.isHomogeneous_X k _
  have hFO_eval : ∀ (β : Fin (S.K + 1)) (v : NonzeroVec k (S.n + 1)) (y : NonzeroVec k 3)
      (x : NonzeroVec k 4) (aux : NonzeroVec k (S.K + 1)),
      (∀ c γ, v.1 (S.bIdx c γ) = x.1 c * aux.1 γ) →
      (fun d => eval (segreVec v.1 y.1) (FO β d)) = aux.1 β • Gvec m x.1 y.1 :=
    fun β v y x aux hvx => funext fun d =>
      eval_Glin m _ (fun c b => by
        simpa only [eval_X, segreVec, sIdx, Equiv.symm_apply_apply] using
          (show v.1 (S.bIdx c β) * y.1 b = aux.1 β * x.1 c * y.1 b by rw [hvx c β]; ring)) d
  have hline_chart : ∀ (b : Fin 3) (d₀ d₁ : Fin 4)
      (sh unsh : Fin 3 → MvPolynomial (Fin 3) k),
      d₀ ≠ d₁ →
      (∀ u d, eval u (gAP b d₀) = 0 → eval u (gAP b d₁) = 0 → eval u (gAP b d) = 0) →
      gAP b d₀ = unsh 0 → gAP b d₁ = unsh 1 →
      (∀ u (P : MvPolynomial (Fin 3) k), eval (fun l => eval u (unsh l)) (aeval sh P) = eval u P) →
      (∀ t : k, eval (fun l => eval (![0, 0, t] : Fin 3 → k) (sh l)) (gAP b d₀) = 0 ∧
                eval (fun l => eval (![0, 0, t] : Fin 3 → k) (sh l)) (gAP b d₁) = 0) →
      ∀ z₀ ∈ UCA b,
      ∃ (U₀ : Set (ProjSpace k (n' + 1))) (h : Fin 4 → ProjSpace k (n' + 1) → k),
        IsRelOpen X' U₀ ∧ z₀ ∈ U₀ ∧
        (∀ d, MemIdealSheaf X' Z' U₀ (h d)) ∧
        (∀ z ∈ U₀, z ∈ Z' ↔ ∀ d, h d z = 0) ∧
        (∀ p ∈ X'', sFst p ∈ U₀ → ∃ w : NonzeroVec k 4,
          p = segre (sFst p) (mkProj w.1 w.2) ∧
          ∀ d e, w.1 d * h e (sFst p) = w.1 e * h d (sFst p)) ∧
        (∀ z ∈ U₀ \ Z', ∀ w : NonzeroVec k 4,
          (∀ d e, w.1 d * h e z = w.1 e * h d z) → segre z (mkProj w.1 w.2) ∈ X'') ∧
        (∀ z ∈ U₀ ∩ Z', ∀ U' f, IsRelOpen X' U' → z ∈ U' → MemIdealSheaf X' Z' U' f →
          ∃ (W : Set (ProjSpace k (n' + 1))) (a : Fin 4 → ProjSpace k (n' + 1) → k),
            IsRelOpen X' W ∧ z ∈ W ∧ W ⊆ U₀ ∩ U' ∧
            (∀ d, IsRegularOn X' W (a d)) ∧
            ∀ r ∈ W, f r = ∑ d : Fin 4, a d r * h d r) := by
    intro b d₀ d₁ sh unsh hne01 hd01 hd₀ hd₁ hinv hsh0 z₀ hz₀
    let h : Fin 4 → ProjSpace k (n' + 1) → k := fun d => (chCA b).evalPoly (gAP b d)
    have hZiff : ∀ z ∈ UCA b, z ∈ Z' ↔ ∀ d, h d z = 0 := fun z hz => by
      rcases (chCA b).fwd_pt z hz with ⟨u, hdu, rfl⟩
      rcases hchCA_pt b u with ⟨hη, hpt⟩
      have hdw : eval (fun l => eval u (σA b l)) ch₂.den ≠ 0 := by rwa [← eval_aeval_eq, ← E.hchCA_den]
      have hx : (![eval u (σA b 0), eval u (σA b 1), 1, eval u (σA b 2)] : Fin 4 → k) ≠ 0 :=
        fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
      have hzX' : (chCA b).pt u ∈ X' := (chCA b).hU.1 hz
      simp only [h, RatChart.evalPoly_pt]
      rw [hpt, hZ'_iff (ch₂.hU.1 (ch₂.bwd_pt _ hdw)) ⟨_, hη⟩ ⟨_, hx⟩ (hpt ▸ hzX')
        (S.hbase₂ _ hdw), ← hgAP_eq b u, _root_.funext_iff]; exact Iff.rfl
    refine ⟨UCA b, h, hUCA_open b, hz₀,
      fun d => ⟨(chCA b).isRegularOn_evalPoly (gAP b d), fun z ⟨hU, hZ⟩ => (hZiff z hU).mp hZ d⟩,
      hZiff,
      fun p hp hpU => by
        rcases hX''_sub hp with ⟨z, _, wr, hpeq⟩; rcases exists_rep wr with ⟨w, rfl⟩
        have hfz : sFst p = z := by rw [hpeq, sFst_segre]
        rw [hfz] at hpU; rw [hfz]; rcases (chCA b).fwd_pt z hpU with ⟨u, hdu, rfl⟩
        rcases hchCA_pt b u with ⟨hη, hpt⟩
        have hdw : eval (fun l => eval u (σA b l)) ch₂.den ≠ 0 := by rwa [← eval_aeval_eq, ← E.hchCA_den]
        have hx : (![eval u (σA b 0), eval u (σA b 1), 1, eval u (σA b 2)] : Fin 4 → k) ≠ 0 :=
          fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
        have hrG := (hX''_rel (ch₂.hU.1 (ch₂.bwd_pt _ hdw)) ⟨_, hη⟩ ⟨_, hx⟩ w
          (by have hp' : segre ((chCA b).pt u) (mkProj w.1 w.2) ∈ X'' := hpeq ▸ hp; rwa [hpt] at hp')
          (S.hbase₂ _ hdw)).1
        exact ⟨w, hpeq, fun d e => by
          dsimp only [h, gAP]; rw [RatChart.evalPoly_pt, RatChart.evalPoly_pt,
            congrFun (hgAP_eq b u) d, congrFun (hgAP_eq b u) e]; exact hrG d e⟩,
      fun z ⟨hzU, hzZ⟩ w hrG => by
        rcases (chCA b).fwd_pt z hzU with ⟨u, hdu, rfl⟩
        rcases hchCA_pt b u with ⟨hη, hpt⟩
        have hdw : eval (fun l => eval u (σA b l)) ch₂.den ≠ 0 := by rwa [← eval_aeval_eq, ← E.hchCA_den]
        have hx : (![eval u (σA b 0), eval u (σA b 1), 1, eval u (σA b 2)] : Fin 4 → k) ≠ 0 :=
          fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
        have hrG' : ∀ d e, w.1 d * Gvec m ![eval u (σA b 0), eval u (σA b 1), 1, eval u (σA b 2)]
            (fun c => eval u (ηA b c)) e =
            w.1 e * Gvec m ![eval u (σA b 0), eval u (σA b 1), 1, eval u (σA b 2)]
            (fun c => eval u (ηA b c)) d := fun d e => by
          have := hrG d e; dsimp only [h, gAP] at this
          rwa [RatChart.evalPoly_pt, RatChart.evalPoly_pt,
            congrFun (hgAP_eq b u) d, congrFun (hgAP_eq b u) e] at this
        set G := Gvec m ![eval u (σA b 0), eval u (σA b 1), 1, eval u (σA b 2)]
          (fun c => eval u (ηA b c))
        have hGne : G ≠ 0 := fun h0 => hzZ ((hZiff _ hzU).mpr fun d => by
          rw [show h d ((chCA b).pt u) = eval u (gAP b d) from RatChart.evalPoly_pt _ _ _,
            congrFun (hgAP_eq b u) d]; exact congrFun h0 d)
        rcases Function.ne_iff.mp hGne with ⟨e₀, he₀⟩
        have hwy := hG_wy (x := ![eval u (σA b 0), eval u (σA b 1), 1, eval u (σA b 2)])
          (y := fun c => eval u (ηA b c))
          (fun a c => by rw [congrFun (hH_σA b u) a, congrFun (hH_σA b u) c]; simp; ring)
        refine O.hX''_mk ((chCA b).hU.1 hzU) w _ ⟨_, hη⟩ ⟨_, hx⟩ hpt
          (ch₂.hU.1 (ch₂.bwd_pt _ hdw)) (S.hbase₂ _ hdw) hrG' fun a c => mul_right_cancel₀ he₀ ?_
        have ha := hrG' a.castSucc e₀; have hc := hrG' c.castSucc e₀
        linear_combination eval u (ηA b c) ^ 2 * ha + w.1 e₀ * hwy a c - eval u (ηA b a) ^ 2 * hc,
      fun z hz U' f _ hzU' hf => chart_line_ideal_gen (chCA b) (gAP b)
        (fun r hr d => (hZiff r hr.1).mp hr.2 d) d₀ d₁ hne01 sh unsh hd₀.symm hd₁.symm hinv
        (fun t hdut => (hZiff _ ((chCA b).bwd_pt _ hdut)).mpr fun d => by
          rw [show h d _ = _ from RatChart.evalPoly_pt _ _ _]
          exact hd01 _ d (hsh0 t).1 (hsh0 t).2) hz U' f hzU' hf⟩
  refine isBlowup_segreGraph hX'i hZ'c hZ'ssub hX''c hX''i hX''_sub fun z₀ hz₀ => ?_
  by_cases hz₀Z' : z₀ ∈ Z'
  · dsimp only [Z'] at hz₀Z'; rw [O.hZ'_def] at hz₀Z'; rcases hz₀Z' with ⟨y₀, rfl, hlin₀⟩
    have hzX0 : segre qm (mkProj y₀.1 y₀.2) ∈ X' := hZ'X' (O.hZ'_def.symm ▸ ⟨y₀, rfl, hlin₀⟩)
    have hvm2 : ch₂.ptVec um (S.ix 2) = 1 := by
      dsimp only [RatChart.ptVec]; rw [hch₂_num.1, hch₂_num.2.1]; simp
    by_cases hy1 : y₀.1 1 ≠ 0
    · have hzU1 : segre qm (mkProj y₀.1 y₀.2) ∈ UCA 1 := by
        dsimp only [UCA, chCA]; rw [E.hchCA_U 1]
        exact ⟨⟨hzX0, by simpa [sFst_segre] using hqmU₂⟩, hzX0, fun h =>
          mul_ne_zero (one_ne_zero (α := k)) hy1
            (by simpa [segreVec, sIdx, hvm2] using h ⟨_, segreVec_ne_zero (ch₂.ptVec_ne um) y₀.2⟩ rfl)⟩
      let sh1 : Fin 3 → MvPolynomial (Fin 3) k :=
        ![MvPolynomial.X 0, MvPolynomial.X 1 - C cm, MvPolynomial.X 2]
      let unsh1 : Fin 3 → MvPolynomial (Fin 3) k :=
        ![MvPolynomial.X 0, MvPolynomial.X 1 + C cm, MvPolynomial.X 2]
      exact hline_chart 1 1 3 sh1 unsh1 (by omega) (fun u d h0 h1 => by
          have h0' : u 0 = 0 := by simpa [gAP, gAPP] using h0
          fin_cases d <;> simp [gAP, gAPP, h0']
          simpa [gAP, gAPP] using h1) rfl rfl
        (fun u P => by
          rw [eval_aeval_eq]; exact congrArg (fun g => eval g P)
            (funext fun l => by fin_cases l <;> simp [sh1, unsh1]))
        (fun t => ⟨by simp [gAP, gAPP, sh1], by simp [gAP, gAPP, sh1]⟩) _ hzU1
    · push Not at hy1
      have hy0 : y₀.1 0 = 0 := by simpa [hy1] using hlin₀
      have hy2 : y₀.1 2 ≠ 0 := fun h2 => y₀.2 (by ext c; fin_cases c <;> simp [hy0, hy1, h2])
      have hzU2 : segre qm (mkProj y₀.1 y₀.2) ∈ UCA 2 := by
        dsimp only [UCA, chCA]; rw [E.hchCA_U 2]
        exact ⟨⟨hzX0, by simpa [sFst_segre] using hqmU₂⟩, hzX0, fun h =>
          mul_ne_zero (one_ne_zero (α := k)) hy2
            (by simpa [segreVec, sIdx, hvm2] using h ⟨_, segreVec_ne_zero (ch₂.ptVec_ne um) y₀.2⟩ rfl)⟩
      let sh2 : Fin 3 → MvPolynomial (Fin 3) k :=
        ![MvPolynomial.X 0 + C cm, MvPolynomial.X 1 - C cm * MvPolynomial.X 2, MvPolynomial.X 2]
      let unsh2 : Fin 3 → MvPolynomial (Fin 3) k :=
        ![MvPolynomial.X 0 - C cm, MvPolynomial.X 1 + C cm * MvPolynomial.X 2, MvPolynomial.X 2]
      exact hline_chart 2 2 3 sh2 unsh2 (by omega) (fun u d h0 h1 => by
          have h0' : u 0 - cm = 0 := by simpa [gAP, gAPP] using h0
          fin_cases d <;> simp [gAP, gAPP, h0']
          simpa [gAP, gAPP] using h1) rfl rfl
        (fun u P => by
          rw [eval_aeval_eq]; exact congrArg (fun g => eval g P)
            (funext fun l => by fin_cases l <;> simp [sh2, unsh2]))
        (fun t => ⟨by simp [gAP, gAPP, sh2], by simp [gAP, gAPP, sh2]⟩) _ hzU2
  · rcases hX'_sub hz₀ with ⟨q₀, hq₀, yr₀, hzeq₀⟩
    rcases exists_rep q₀ with ⟨v₀, rfl⟩; rcases exists_rep yr₀ with ⟨y₀, rfl⟩
    rcases S.hbase_bIdx v₀ hq₀ with ⟨x₀, aux₀, hbx₀, hvx₀⟩
    rcases Function.ne_iff.mp aux₀.2 with ⟨β, hβ⟩
    have hG₀ : Gvec m x₀.1 y₀.1 ≠ 0 :=
      mt (hZ'_iff hq₀ y₀ x₀ (hzeq₀ ▸ hz₀) hbx₀).mpr (hzeq₀ ▸ hz₀Z')
    exact segre_away_blowup_chart hX''_sub hZ'c (FO β) (hFO_hom β)
      (fun u w hzX' hp d e => by
        rcases hX'_sub hzX' with ⟨q, hq, yr, hzeq⟩
        rcases exists_rep q with ⟨v, rfl⟩; rcases exists_rep yr with ⟨y, rfl⟩
        rcases S.hbase_bIdx v hq with ⟨x, aux, hbx, hvx⟩
        rcases (mkProj_eq_iff (segreVec_ne_zero v.2 y.2) u.2).mp hzeq.symm with ⟨s, _, hsu⟩
        have hrel := (hX''_rel hq y x w (hzeq ▸ hp) hbx).1 d e
        simp only [hsu, eval_smul_of_isHomogeneous (hFO_hom β _), pow_one,
          congrFun (hFO_eval β v y x aux hvx), Pi.smul_apply, smul_eq_mul]
        linear_combination s * aux.1 β * hrel)
      (fun u w ⟨hzX', hzZ'⟩ hFu hr => by
        rcases hX'_sub hzX' with ⟨q, hq, yr, hzeq⟩
        rcases exists_rep q with ⟨v, rfl⟩; rcases exists_rep yr with ⟨y, rfl⟩
        rcases S.hbase_bIdx v hq with ⟨x, aux, hbx, hvx⟩
        rcases (mkProj_eq_iff (segreVec_ne_zero v.2 y.2) u.2).mp hzeq.symm with ⟨s, hs, hsu⟩
        have hβ' : aux.1 β ≠ 0 := fun h0 => hFu (funext fun d => by
          simp [hsu, eval_smul_of_isHomogeneous (hFO_hom β d),
            congrFun (hFO_eval β v y x aux hvx) d, h0])
        have hrG : ∀ d e, w.1 d * Gvec m x.1 y.1 e = w.1 e * Gvec m x.1 y.1 d := fun d e =>
          mul_left_cancel₀ (mul_ne_zero hs hβ') (by
            have := hr d e
            simp only [hsu, eval_smul_of_isHomogeneous (hFO_hom β _), pow_one,
              congrFun (hFO_eval β v y x aux hvx), Pi.smul_apply, smul_eq_mul] at this
            linear_combination this)
        have hGne : Gvec m x.1 y.1 ≠ 0 := mt (hZ'_iff hq y x (hzeq ▸ hzX') hbx).mpr (hzeq ▸ hzZ')
        rcases Function.ne_iff.mp hGne with ⟨e₀, he₀⟩
        have hwy := hG_wy (hX'_rel hq y x (hzeq ▸ hzX') hbx)
        refine O.hX''_mk hzX' w _ y x hzeq hq hbx hrG fun a c => mul_right_cancel₀ he₀ ?_
        have ha := hrG a.castSucc e₀; have hc := hrG c.castSucc e₀
        linear_combination y.1 c ^ 2 * ha + w.1 e₀ * hwy a c - y.1 a ^ 2 * hc)
      ⟨hz₀, hz₀Z'⟩ (fun u hu => by
        rcases (mkProj_eq_iff (segreVec_ne_zero v₀.2 y₀.2) u.2).mp
          (hzeq₀.symm.trans hu.symm) with ⟨s, hs, hsu⟩
        have : (fun d => eval u.1 (FO β d)) = (s * aux₀.1 β) • Gvec m x₀.1 y₀.1 := funext fun d => by
          rw [hsu, eval_smul_of_isHomogeneous (hFO_hom β d), pow_one,
            congrFun (hFO_eval β v₀ y₀ x₀ aux₀ hvx₀) d]; simp [mul_assoc]
        rw [this]; exact smul_ne_zero (mul_ne_zero hs hβ) hG₀)

def ybP : Fin 4 → Fin 3 := ![1, 1, 2, 2]
def wcP : Fin 4 → Fin 4 := ![1, 3, 2, 3]

noncomputable def σBP (cm : k) : Fin 4 → Fin 3 → MvPolynomial (Fin 3) k
  | 0 => ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1 - C cm, MvPolynomial.X 2]
  | 1 => ![(MvPolynomial.X 0 + C cm) * MvPolynomial.X 1, MvPolynomial.X 0, MvPolynomial.X 2]
  | 2 => ![MvPolynomial.X 0,
           (MvPolynomial.X 0 - C cm) * MvPolynomial.X 1 - C cm * MvPolynomial.X 2,
           MvPolynomial.X 2]
  | 3 => ![C cm + (MvPolynomial.X 0 + C cm * MvPolynomial.X 2) * MvPolynomial.X 1,
           MvPolynomial.X 0, MvPolynomial.X 2]

noncomputable def ωBP (cm : k) : Fin 4 → Fin 4 → MvPolynomial (Fin 3) k
  | 0 => ![(MvPolynomial.X 0 * MvPolynomial.X 1 - C cm) ^ 2, 1,
           MvPolynomial.X 2 ^ 2, MvPolynomial.X 1]
  | 1 => ![MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2, MvPolynomial.X 1,
           MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2, 1]
  | 2 => ![((MvPolynomial.X 0 - C cm) * MvPolynomial.X 1 - C cm * MvPolynomial.X 2) ^ 2,
           MvPolynomial.X 2 ^ 2, 1, MvPolynomial.X 1]
  | 3 => ![MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2,
           MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2, MvPolynomial.X 1, 1]

noncomputable def bFacP (cm : k) : Fin 4 → MvPolynomial (Fin 3) k
  | 0 => MvPolynomial.X 0
  | 1 => MvPolynomial.X 0 + C cm
  | 2 => MvPolynomial.X 0 - C cm
  | 3 => MvPolynomial.X 0 + C cm * MvPolynomial.X 2

noncomputable def erBP (cm : k) : Fin 4 → MvPolynomial (Fin 3) k
  | 0 => MvPolynomial.X 0 ^ 2
  | 1 => (MvPolynomial.X 0 + C cm) ^ 2 * MvPolynomial.X 1
  | 2 => (MvPolynomial.X 0 - C cm) ^ 2
  | 3 => (MvPolynomial.X 0 + C cm * MvPolynomial.X 2) ^ 2 * MvPolynomial.X 1

structure OddCenterOut {m : ℕ} (S : EvenState k m) (E : EvenStepOut S) (O : OddBlowupOut S E) where
  DCB : Fin 4 → DivChart O.X'' O.V'' O.W'' ((S.base ∘ sFst) ∘ sFst) (m + 1)
  hUCB : ∀ d, (DCB d).ch.U =
    (O.X'' ∩ sFst ⁻¹' (E.DCA (ybP d)).ch.U) ∩
      {p ∈ O.X'' | ¬ ProjVanishes (MvPolynomial.X (sIdx (sIdx (S.ix 2) (ybP d)) (wcP d))) p}
  hdenCB : ∀ d, (DCB d).ch.den = aeval (σBP (cVal m) d) (E.DCA (ybP d)).ch.den
  herCB : ∀ d, (DCB d).er = (DCB d).ch.evalPoly (erBP (cVal m) d)
  hchCB_pt : ∀ (d : Fin 4) (u : Fin 3 → k),
    ∃ hω : (fun e => eval u (ωBP (cVal m) d e)) ≠ 0,
      (DCB d).ch.pt u = segre ((E.DCA (ybP d)).ch.pt (fun l => eval u (σBP (cVal m) d l)))
        (mkProj (fun e => eval u (ωBP (cVal m) d e)) hω)
  herB_fac : ∀ (d : Fin 4) (u : Fin 3 → k),
    eval u (erBP (cVal m) d) =
      eval u (bFacP (cVal m) d) * eval (fun l => eval u (σBP (cVal m) d l)) (erAP (cVal m) (ybP d))

noncomputable def wBP (cm : k) : Fin 4 → MvPolynomial (Fin 3) k
  | 0 => MvPolynomial.X 1 + MvPolynomial.X 2 +
         (MvPolynomial.X 0 * MvPolynomial.X 1 - C cm) ^ 2
  | 1 => 1 + MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2
  | 2 => MvPolynomial.X 1 + MvPolynomial.X 2 +
         ((MvPolynomial.X 0 - C cm) * MvPolynomial.X 1 - C cm * MvPolynomial.X 2) ^ 2
  | 3 => 1 + MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2

lemma dcb_w_zero {m : ℕ} (S : EvenState k m) (E : EvenStepOut S) (O : OddBlowupOut S E)
    (chCB : Fin 4 → RatChart O.X'' 3)
    (hdenCB : ∀ d, (chCB d).den = aeval (σBP (cVal m) d) (E.DCA (ybP d)).ch.den)
    (hchCB_pt : ∀ (d : Fin 4) (u : Fin 3 → k),
      ∃ hω : (fun e => eval u (ωBP (cVal m) d e)) ≠ 0,
        (chCB d).pt u = segre ((E.DCA (ybP d)).ch.pt (fun l => eval u (σBP (cVal m) d l)))
          (mkProj (fun e => eval u (ωBP (cVal m) d e)) hω))
    (haway_w : ∀ (d' : Fin 4) (u : Fin 3 → k),
      eval u (chCB d').den ≠ 0 → eval u (bFacP (cVal m) d') ≠ 0 →
      (eval u (wBP (cVal m) d') = 0 ↔ (chCB d').pt u ∈ O.X'' ∩ sFst ⁻¹' (E.W' \ O.Z')))
    (hnotZ : ∀ (d' : Fin 4) (u : Fin 3 → k),
      eval u (chCB d').den ≠ 0 → sFst ((chCB d').pt u) ∉ O.Z' → eval u (bFacP (cVal m) d') ≠ 0)
    (d : Fin 4) (p : ProjSpace k (stepDim (stepDim S.n 2) 3 + 1)) (hp : p ∈ (chCB d).U) :
    p ∈ O.W'' ↔ (chCB d).evalPoly (wBP (cVal m) d) p = 0 := by
  let cm : k := cVal m; have hcm : cm ≠ 0 := cVal_ne_zero m
  have hcb0_w : ∀ u : Fin 3 → k, eval u (chCB 0).den ≠ 0 → u 0 = 0 → eval u (wBP cm 0) = 0 →
      (chCB 0).pt u ∈ O.W'' := fun u hdu hu0 hw0 => O.hW''_def ▸
    (chCB 0).pt_mem_projClosure_of_polyCurve hdu
      ![MvPolynomial.X 0, C (u 1), -C (u 1) - (MvPolynomial.X 0 * C (u 1) - C cm) ^ 2]
      (MvPolynomial.X 0) (MvPolynomial.X_ne_zero 0)
      (fun l => by
        fin_cases l <;> simp [hu0]
        have : u 1 + u 2 + cm ^ 2 = 0 := by simpa [wBP, hu0] using hw0
        linear_combination -this)
      fun t hdw ht => (haway_w 0 _ hdw (by simpa [bFacP] using ht)).mp (by simp [wBP]; ring)
  symm; refine ⟨fun hw0 => ?_, fun hWp => ?_⟩
  · rcases (chCB d).fwd_pt p hp with ⟨u, hdu, rfl⟩
    rw [RatChart.evalPoly_pt] at hw0
    by_cases hbf : eval u (bFacP cm d) ≠ 0
    · exact O.hW''_def ▸ subset_projClosure _ ((haway_w d u hdu hbf).mp hw0)
    · push Not at hbf
      fin_cases d
      · exact hcb0_w u hdu (by simpa [bFacP] using hbf) hw0
      · have hu0 : u 0 = -cm := eq_neg_of_add_eq_zero_left (by simpa [bFacP] using hbf)
        exact O.hW''_def ▸ (chCB 1).pt_mem_projClosure_of_polyCurve hdu
          ![C (-cm) + MvPolynomial.X 0, C (u 1), C (u 2 + cm ^ 2) - (C (-cm) + MvPolynomial.X 0) ^ 2]
          (MvPolynomial.X 0) (MvPolynomial.X_ne_zero 0) (fun l => by fin_cases l <;> simp [hu0])
          fun t hdw ht => (haway_w 1 _ hdw (by simpa [bFacP, cm] using ht)).mp
            (by have : 1 + u 1 * u 2 + u 1 * cm ^ 2 = 0 := by simpa [wBP, hu0] using hw0
                simp [wBP, cm]; linear_combination this)
      · have hu0 : u 0 = cm := sub_eq_zero.mp (by simpa [bFacP] using hbf)
        have hwu : u 1 + u 2 + cm ^ 2 * (u 2) ^ 2 = 0 := by
          have : u 1 + u 2 + (-(cm * u 2)) ^ 2 = 0 := by simpa [wBP, hu0, cm] using hw0
          linear_combination this
        by_cases hu2 : u 2 = 0
        · have hu1 : u 1 = 0 := by simpa [hu2] using hwu
          exact O.hW''_def ▸ (chCB 2).pt_mem_projClosure_of_polyCurve hdu
            ![C cm + MvPolynomial.X 0, 0, 0] (MvPolynomial.X 0) (MvPolynomial.X_ne_zero 0)
            (fun l => by fin_cases l <;> simp [hu0, hu1, hu2])
            fun t hdw ht => (haway_w 2 _ hdw (by simpa [bFacP, cm] using ht)).mp (by simp [wBP])
        · let v : Fin 3 → k := ![0, u 1 / (u 2) ^ 2, (u 2)⁻¹]
          have hdv : eval v (chCB 0).den ≠ 0 := by
            rw [hdenCB 0]; change eval v (aeval (σBP (cVal m) 0) (E.DCA 1).ch.den) ≠ 0
            rw [E.hchCA_den, eval_aeval_eq, eval_aeval_eq]
            have hf : (fun l => eval (fun l' => eval v (σBP (cVal m) 0 l')) (σAP (cVal m) 1 l)) =
                ![0, 0, cVal m] := funext fun l => by fin_cases l <;> simp [σBP, σAP, v]
            rw [hf]; exact E.hd_um
          have heqpt : (chCB 2).pt u = (chCB 0).pt v := by
            rcases hchCB_pt 2 u with ⟨hω2, h2⟩; rcases hchCB_pt 0 v with ⟨hω0, h0⟩
            rw [h2, h0]
            change segre ((E.DCA 2).ch.pt _) _ = segre ((E.DCA 1).ch.pt _) _; congr 1
            · rcases E.hchCA_pt 2 (fun l => eval u (σBP (cVal m) 2 l)) with ⟨hη2, ha2⟩
              rcases E.hchCA_pt 1 (fun l => eval v (σBP (cVal m) 0 l)) with ⟨hη1, ha1⟩
              rw [ha2, ha1]; congr 1
              · congr 1; ext l; fin_cases l <;> simp [σAP, σBP, hu0, v, cm]
              · refine (mkProj_eq_iff hη2 hη1).mpr ⟨(u 2)⁻¹, inv_ne_zero hu2, ?_⟩
                ext c; fin_cases c <;>
                  (simp [ηAP, σBP, hu0, v, cm, inv_mul_cancel₀ hu2]; try field_simp [hu2])
            · refine (mkProj_eq_iff hω2 hω0).mpr ⟨((u 2) ^ 2)⁻¹, inv_ne_zero (pow_ne_zero 2 hu2), ?_⟩
              ext e; fin_cases e <;>
                (simp [ωBP, hu0, v, cm, inv_mul_cancel₀ (pow_ne_zero 2 hu2), div_eq_inv_mul];
                 try field_simp [hu2])
          change (chCB 2).pt u ∈ O.W''; rw [heqpt]; refine hcb0_w v hdv rfl ?_
          simp [wBP, v, cm]; field_simp [hu2]; linear_combination hwu
      · have hu0 : u 0 = -(cm * u 2) := eq_neg_of_add_eq_zero_left (by simpa [bFacP] using hbf)
        let R3 : MvPolynomial (Fin 1) k :=
          MvPolynomial.X 0 + C cm * (C ((u 0) ^ 2) - (C (u 0) + MvPolynomial.X 0) ^ 2)
        have hR3 : R3 ≠ 0 := fun h0 => hcm (by
          have hc2 : coeff (Finsupp.single 0 2) R3 = -cm := by
            have hre : R3 = C (1 - 2 * cm * u 0) * MvPolynomial.X 0 +
                C (-cm) * MvPolynomial.X 0 ^ 2 := by
              dsimp only [R3]
              simp only [map_sub, map_neg, map_mul, map_one, map_pow, map_ofNat]; ring
            rw [hre, coeff_add, coeff_C_mul, coeff_C_mul,
              show (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ^ 2 =
                monomial (Finsupp.single 0 2) 1 by
                rw [sq, MvPolynomial.X, monomial_mul, one_mul, ← Finsupp.single_add],
              show (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) =
                monomial (Finsupp.single 0 1) 1 from rfl, coeff_monomial, coeff_monomial]; simp
          rw [h0, coeff_zero] at hc2; exact neg_eq_zero.mp hc2.symm)
        let γ3 : Fin 3 → MvPolynomial (Fin 1) k :=
          ![C (u 0) + MvPolynomial.X 0, C (u 1), C (u 2 + (u 0) ^ 2) - (C (u 0) + MvPolynomial.X 0) ^ 2]
        exact O.hW''_def ▸ (chCB 3).pt_mem_projClosure_of_polyCurve hdu γ3 R3 hR3
          (fun l => by fin_cases l <;> simp [γ3])
          fun t hdw hrt => (haway_w 3 _ hdw (by
            have hbe : eval (fun l => eval ![t] (γ3 l)) (bFacP (cVal m) 3) =
                eval ![t] R3 := by simp [γ3, bFacP, R3, hu0, cm]; ring
            rwa [hbe])).mp
            (by have : 1 + u 1 * u 2 + u 1 * (u 0) ^ 2 = 0 := by simpa [wBP] using hw0
                simp [γ3, wBP]; linear_combination this)
  · exact reg_zero_on_projClosure O.hX''c inter_subset_left
      ((chCB d).isRegularOn_evalPoly (wBP cm d))
      (fun r hr => by
        rcases hr with ⟨hrU, hrX'', hrW, hrZ⟩
        rcases (chCB d).fwd_pt r hrU with ⟨u, hdu, rfl⟩; rw [RatChart.evalPoly_pt]
        exact (haway_w d u hdu (hnotZ d u hdu hrZ)).mpr ⟨hrX'', hrW, hrZ⟩)
      p ⟨hp, O.hW''_def ▸ hWp⟩

omit [CharZero k] in
lemma freeB_inj {N : ℕ} {ix : Fin 4 → Fin (N + 1)} (hix : Function.Injective ix) (d : Fin 4) :
    let freeB : Fin 3 → Fin (stepDim (stepDim N 2) 3 + 1) := match d with
      | 0 => ![sIdx (sIdx (ix 1) 1) 1, sIdx (sIdx (ix 2) 1) 3, sIdx (sIdx (ix 2) 2) 1]
      | 1 => ![sIdx (sIdx (ix 2) 0) 3, sIdx (sIdx (ix 2) 1) 1, sIdx (sIdx (ix 2) 2) 3]
      | 2 => ![sIdx (sIdx (ix 3) 2) 2, sIdx (sIdx (ix 2) 2) 3, sIdx (sIdx (ix 2) 1) 2]
      | 3 => ![sIdx (sIdx (ix 2) 0) 3, sIdx (sIdx (ix 2) 2) 2, sIdx (sIdx (ix 2) 1) 3]
    Function.Injective freeB ∧ ∀ l, freeB l ≠ sIdx (sIdx (ix 2) (ybP d)) (wcP d) := by
  have h1 : ∀ {a₁ a₂ : Fin 4} {b₁ b₂ : Fin 3} {c₁ c₂ : Fin 4},
      sIdx (sIdx (ix a₁) b₁) c₁ = sIdx (sIdx (ix a₂) b₂) c₂ →
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := fun h =>
    ⟨hix (sIdx_inj (sIdx_inj h).1).1, (sIdx_inj (sIdx_inj h).1).2, (sIdx_inj h).2⟩
  fin_cases d <;> refine ⟨fun l₁ l₂ => ?_, fun l => ?_⟩
  · fin_cases l₁ <;> fin_cases l₂ <;> first | (intro _; rfl) | (intro h; exact absurd (h1 h) (by simp))
  · fin_cases l <;> (intro h; exact absurd (h1 h) (by simp [ybP, wcP]))
  · fin_cases l₁ <;> fin_cases l₂ <;> first | (intro _; rfl) | (intro h; exact absurd (h1 h) (by simp))
  · fin_cases l <;> (intro h; exact absurd (h1 h) (by simp [ybP, wcP]))
  · fin_cases l₁ <;> fin_cases l₂ <;> first | (intro _; rfl) | (intro h; exact absurd (h1 h) (by simp))
  · fin_cases l <;> (intro h; dsimp only [ybP, wcP] at h; exact absurd (h1 h) (by simp))
  · fin_cases l₁ <;> fin_cases l₂ <;> first | (intro _; rfl) | (intro h; exact absurd (h1 h) (by simp))
  · fin_cases l <;> (intro h; dsimp only [ybP, wcP] at h; exact absurd (h1 h) (by simp))

lemma mkChCB_fwd {m : ℕ} (S : EvenState k m) (E : EvenStepOut S) (O : OddBlowupOut S E)
    (d : Fin 4) (p : ProjSpace k (stepDim (stepDim S.n 2) 3 + 1))
    (hp : p ∈ (O.X'' ∩ sFst ⁻¹' (E.DCA (ybP d)).ch.U) ∩
      {p ∈ O.X'' | ¬ ProjVanishes (MvPolynomial.X (sIdx (sIdx (S.ix 2) (ybP d)) (wcP d))) p}) :
    ∃ u : Fin 3 → k, eval u (aeval (σBP (cVal m) d) (E.DCA (ybP d)).ch.den) ≠ 0 ∧
      ∃ hω : (fun e => eval u (ωBP (cVal m) d e)) ≠ 0,
        p = segre ((E.DCA (ybP d)).ch.pt (fun l => eval u (σBP (cVal m) d l)))
          (mkProj (fun e => eval u (ωBP (cVal m) d e)) hω) := by
  rcases hp with ⟨⟨hpX'', hpU⟩, _, hnv⟩
  let cm : k := cVal m; let ch₂ := (S.D S.α₂).ch; let chCA := fun b => (E.DCA b).ch
  let yb := ybP; let wc := wcP; let σB := σBP cm; let ωB := ωBP cm
  let gAP := gAPP cm; have hgAP_eq := hgAPP_eq (k := k) m
  rcases O.hX''_sub hpX'' with ⟨z, _, wr, hpeq⟩; rcases exists_rep wr with ⟨w, rfl⟩
  have hfz : sFst p = z := by rw [hpeq, sFst_segre]
  rw [mem_preimage, hfz] at hpU; rcases (chCA (yb d)).fwd_pt z hpU with ⟨r, hdr, rfl⟩
  rcases E.hchCA_pt (yb d) r with ⟨hη, hpt⟩
  have hdq : eval (fun l => eval r (σAP cm (yb d) l)) ch₂.den ≠ 0 := by rwa [← eval_aeval_eq, ← E.hchCA_den]
  have hx : (![eval r (σAP cm (yb d) 0), eval r (σAP cm (yb d) 1), 1,
      eval r (σAP cm (yb d) 2)] : Fin 4 → k) ≠ 0 :=
    fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
  rcases O.hX''_rel (ch₂.hU.1 (ch₂.bwd_pt _ hdq)) ⟨_, hη⟩ ⟨_, hx⟩ w
    (by have hp' : segre ((chCA (yb d)).pt r) (mkProj w.1 w.2) ∈ O.X'' := hpeq ▸ hpX''; rwa [hpt] at hp')
    (S.hbase₂ _ hdq) with ⟨hrG, hrW⟩
  have hww : w.1 (wc d) ≠ 0 := fun h0 => hnv (hpeq ▸
    (projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _) ((chCA (yb d)).ptVec_ne r) w.2).mpr
      (by simp only [eval_X, segreVec, sIdx, Equiv.symm_apply_apply]; exact mul_eq_zero_of_right _ h0))
  let u : Fin 3 → k := match d with
    | 0 => ![r 0, w.1 3 / w.1 1, r 2] | 1 => ![r 1, w.1 1 / w.1 3, r 2]
    | 2 => ![r 0, w.1 3 / w.1 2, r 2] | 3 => ![r 1, w.1 2 / w.1 3, r 2]
  have hG' : ∀ e₁ e₂, w.1 e₁ * eval r (gAP (yb d) e₂) = w.1 e₂ * eval r (gAP (yb d) e₁) :=
    fun e₁ e₂ => by rw [congrFun (hgAP_eq (yb d) r) e₁, congrFun (hgAP_eq (yb d) r) e₂]; exact hrG e₁ e₂
  have hσu : (fun l => eval u (σB d l)) = r := by
    ext l; fin_cases d
    · have h13 := hG' 1 3; simp [yb, ybP, gAP, gAPP, wc, wcP] at h13 hww
      fin_cases l <;> simp [σB, σBP, u]
      rw [mul_div_assoc', sub_eq_iff_eq_add, div_eq_iff hww]; linear_combination -h13
    · have h13 := hG' 1 3; simp [yb, ybP, gAP, gAPP, wc, wcP] at h13 hww
      fin_cases l <;> simp [σB, σBP, u]
      rw [mul_div_assoc', div_eq_iff hww]; linear_combination h13
    · have h23 := hG' 2 3; simp [yb, ybP, gAP, gAPP, wc, wcP] at h23 hww
      fin_cases l <;> simp [σB, σBP, u]
      rw [mul_div_assoc', sub_eq_iff_eq_add, div_eq_iff hww]; linear_combination -h23
    · have h23 := hG' 2 3; simp [yb, ybP, gAP, gAPP, wc, wcP] at h23 hww
      fin_cases l <;> simp [σB, σBP, u]
      rw [eq_comm, ← sub_eq_iff_eq_add', mul_div_assoc', eq_div_iff hww]; linear_combination -h23
  have hω : (fun e => eval u (ωB d e)) ≠ 0 := fun h0 =>
    (one_ne_zero (α := k)) (by have := congrFun h0 (wc d); fin_cases d <;> simp [ωB, ωBP, wc, wcP] at this)
  refine ⟨u, by rwa [eval_aeval_eq, hσu], hω, ?_⟩
  rw [hpeq, hσu]; congr 1
  refine (mkProj_eq_iff w.2 hω).mpr ⟨(w.1 (wc d))⁻¹, inv_ne_zero hww, ?_⟩
  ext e; fin_cases d
  · have h01 : w.1 0 = w.1 1 * r 1 ^ 2 := by simpa [yb, ybP, ηAP] using hrW 0 1
    have h21 : w.1 2 = w.1 1 * r 2 ^ 2 := by simpa [yb, ybP, ηAP] using hrW 2 1
    have hr1 : r 0 * (w.1 3 / w.1 1) - cm = r 1 := by simpa [σB, σBP, u] using congrFun hσu 1
    fin_cases e
    · exact (by simp [ωB, ωBP, u] : _ = (r 0 * (w.1 3 / w.1 1) - cm) ^ 2).trans
        (by rw [hr1]; symm; simpa [wc, wcP, h01] using inv_mul_cancel_left₀ hww (r 1 ^ 2))
    · exact (by simp [ωB, ωBP] : _ = (1 : k)).trans (inv_mul_cancel₀ hww).symm
    · exact (by simp [ωB, ωBP, u] : _ = r 2 ^ 2).trans
        (by symm; simpa [wc, wcP, h21] using inv_mul_cancel_left₀ hww (r 2 ^ 2))
    · exact (by simp [ωB, ωBP, u] : _ = w.1 3 / w.1 1).trans (div_eq_inv_mul _ _)
  · have h01 : w.1 0 = w.1 1 * r 1 ^ 2 := by simpa [yb, ybP, ηAP] using hrW 0 1
    have h21 : w.1 2 = w.1 1 * r 2 ^ 2 := by simpa [yb, ybP, ηAP] using hrW 2 1
    fin_cases e
    · exact (by simp [ωB, ωBP, u] : _ = w.1 1 / w.1 3 * r 1 ^ 2).trans
        (by simp [wc, wcP, h01, div_eq_inv_mul, mul_assoc])
    · exact (by simp [ωB, ωBP, u] : _ = w.1 1 / w.1 3).trans (div_eq_inv_mul _ _)
    · exact (by simp [ωB, ωBP, u] : _ = w.1 1 / w.1 3 * r 2 ^ 2).trans
        (by simp [wc, wcP, h21, div_eq_inv_mul, mul_assoc])
    · exact (by simp [ωB, ωBP] : _ = (1 : k)).trans (inv_mul_cancel₀ hww).symm
  · have h02 : w.1 0 = w.1 2 * r 1 ^ 2 := by simpa [yb, ybP, ηAP] using hrW 0 2
    have h12 : w.1 1 = w.1 2 * r 2 ^ 2 := by simpa [yb, ybP, ηAP] using hrW 1 2
    have hr1 : (r 0 - cm) * (w.1 3 / w.1 2) - cm * r 2 = r 1 :=
      by simpa [σB, σBP, u] using congrFun hσu 1
    fin_cases e
    · exact (by simp [ωB, ωBP, u] : _ = ((r 0 - cm) * (w.1 3 / w.1 2) - cm * r 2) ^ 2).trans
        (by rw [hr1]; symm; simpa [wc, wcP, h02] using inv_mul_cancel_left₀ hww (r 1 ^ 2))
    · exact (by simp [ωB, ωBP, u] : _ = r 2 ^ 2).trans
        (by symm; simpa [wc, wcP, h12] using inv_mul_cancel_left₀ hww (r 2 ^ 2))
    · exact (by simp [ωB, ωBP] : _ = (1 : k)).trans (inv_mul_cancel₀ hww).symm
    · exact (by simp [ωB, ωBP, u] : _ = w.1 3 / w.1 2).trans (div_eq_inv_mul _ _)
  · have h02 : w.1 0 = w.1 2 * r 1 ^ 2 := by simpa [yb, ybP, ηAP] using hrW 0 2
    have h12 : w.1 1 = w.1 2 * r 2 ^ 2 := by simpa [yb, ybP, ηAP] using hrW 1 2
    fin_cases e
    · exact (by simp [ωB, ωBP, u] : _ = w.1 2 / w.1 3 * r 1 ^ 2).trans
        (by simp [wc, wcP, h02, div_eq_inv_mul, mul_assoc])
    · exact (by simp [ωB, ωBP, u] : _ = w.1 2 / w.1 3 * r 2 ^ 2).trans
        (by simp [wc, wcP, h12, div_eq_inv_mul, mul_assoc])
    · exact (by simp [ωB, ωBP, u] : _ = w.1 2 / w.1 3).trans (div_eq_inv_mul _ _)
    · exact (by simp [ωB, ωBP] : _ = (1 : k)).trans (inv_mul_cancel₀ hww).symm

noncomputable def mkChCB (m : ℕ) (S : EvenState k m) (E : EvenStepOut S) (O : OddBlowupOut S E)
    (d : Fin 4) : RatChart O.X'' 3 :=
  let cm : k := cVal m; let ch₂ := (S.D S.α₂).ch; have hch₂_num := E.hch₂_num
  let chCA := fun b => (E.DCA b).ch
  let yb := ybP; let wc := wcP; let σB := σBP cm; let ωB := ωBP cm; let bFac := bFacP cm
  let gAP := gAPP cm; have hgAP_eq := hgAPP_eq (k := k) m
  let freeB : Fin 3 → Fin (stepDim (stepDim S.n 2) 3 + 1) := match d with
    | 0 => ![sIdx (sIdx (S.ix 1) 1) 1, sIdx (sIdx (S.ix 2) 1) 3, sIdx (sIdx (S.ix 2) 2) 1]
    | 1 => ![sIdx (sIdx (S.ix 2) 0) 3, sIdx (sIdx (S.ix 2) 1) 1, sIdx (sIdx (S.ix 2) 2) 3]
    | 2 => ![sIdx (sIdx (S.ix 3) 2) 2, sIdx (sIdx (S.ix 2) 2) 3, sIdx (sIdx (S.ix 2) 1) 2]
    | 3 => ![sIdx (sIdx (S.ix 2) 0) 3, sIdx (sIdx (S.ix 2) 2) 2, sIdx (sIdx (S.ix 2) 1) 3]
  let UCB : Set (ProjSpace k (stepDim (stepDim S.n 2) 3 + 1)) :=
    (O.X'' ∩ sFst ⁻¹' (chCA (yb d)).U) ∩
      {p ∈ O.X'' | ¬ ProjVanishes (MvPolynomial.X (sIdx (sIdx (S.ix 2) (yb d)) (wc d))) p}
  have hUCB : IsRelOpen O.X'' UCB :=
    isRelOpen_inter ((isRegularMap_sFst O.hX''_sub).2.1 _ (chCA (yb d)).hU)
      (isRelOpen_nonvanish O.X'' (MvPolynomial.isHomogeneous_X k _))
  have hdenB : aeval (σB d) (chCA (yb d)).den ≠ 0 := fun h0 => E.hd_um (by
    let u0 : Fin 3 → k := match d with
      | 0 => 0 | 1 => ![-cm, 0, 0] | 2 => ![cm, 0, 0] | 3 => 0
    have : eval u0 (aeval (σB d) (chCA (yb d)).den) = eval (![0, 0, cVal m] : Fin 3 → k) ch₂.den := by
      dsimp only [chCA]; rw [E.hchCA_den, eval_aeval_eq, eval_aeval_eq]
      exact congrArg (fun f => eval f ch₂.den)
        (funext fun l => by fin_cases d <;> fin_cases l <;> simp [σB, σBP, σAP, yb, ybP, u0, cm])
    rw [← this, h0, map_zero])
  have hG_σB : ∀ u : Fin 3 → k,
      (fun e => eval (fun l => eval u (σB d l)) (gAP (yb d) e)) =
        eval u (bFac d) • (fun e => eval u (ωB d e)) :=
    fun u => by ext e; fin_cases d <;> fin_cases e <;> (simp [gAP, gAPP, σB, σBP, bFac, bFacP, ωB, ωBP, yb, ybP]; try ring)
  have hwy_σB : ∀ (u : Fin 3 → k) (a b : Fin 3),
      eval u (ωB d a.castSucc) * eval (fun l => eval u (σB d l)) (ηAP (yb d) b) ^ 2 =
        eval u (ωB d b.castSucc) * eval (fun l => eval u (σB d l)) (ηAP (yb d) a) ^ 2 :=
    fun u a b => by fin_cases d <;> fin_cases a <;> fin_cases b <;> (simp [ωB, ωBP, σB, σBP, ηAP, yb, ybP]; try ring)
  substRatChart (chCA (yb d)) UCB hUCB (sIdx (sIdx (S.ix 2) (yb d)) (wc d)) freeB
    (freeB_inj S.ix_inj d).1 (freeB_inj S.ix_inj d).2 (σB d) hdenB (ωB d)
    (by fin_cases d <;> simp [chCA, E.hchCA_num, sSymm_sIdx, hch₂_num, ηAP, ωB, ωBP, yb, ybP, wc, wcP])
    (by fin_cases d <;> simp [chCA, E.hchCA_qden, sSymm_sIdx, hch₂_num, yb, ybP, wc, wcP])
    (fun l => by fin_cases d <;> fin_cases l <;>
      simp [freeB, chCA, E.hchCA_num, sSymm_sIdx, hch₂_num, σAP, ηAP, σB, σBP, ωB, ωBP, yb, ybP, cm])
    (fun l => by fin_cases d <;> fin_cases l <;>
      simp [freeB, chCA, E.hchCA_qden, sSymm_sIdx, hch₂_num, yb, ybP])
    (fun u hdu hω => by
      set r : Fin 3 → k := fun l => eval u (σB d l)
      set qv : Fin 3 → k := fun l => eval r (σAP cm (yb d) l)
      have hdq : eval qv ch₂.den ≠ 0 := by rwa [← eval_aeval_eq, ← E.hchCA_den]
      rcases E.hchCA_pt (yb d) r with ⟨hη, hpt⟩
      have hx : (![qv 0, qv 1, 1, qv 2] : Fin 4 → k) ≠ 0 :=
        fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
      have hX''u : segre ((chCA (yb d)).pt r) (mkProj _ hω) ∈ O.X'' :=
        O.hX''_mk ((chCA (yb d)).hU.1 ((chCA (yb d)).bwd_pt r hdu)) ⟨_, hω⟩ _ ⟨_, hη⟩ ⟨_, hx⟩
          hpt (ch₂.hU.1 (ch₂.bwd_pt qv hdq)) (S.hbase₂ qv hdq)
          (fun e₁ e₂ => by
            rw [← congrFun (hgAP_eq (yb d) r) e₁, ← congrFun (hgAP_eq (yb d) r) e₂,
              congrFun (hG_σB u) e₁, congrFun (hG_σB u) e₂]; simp; ring)
          (hwy_σB u)
      refine ⟨⟨hX''u, by simpa [sFst_segre] using (chCA (yb d)).bwd_pt r hdu⟩, hX''u, ?_⟩
      dsimp only [RatChart.pt]; rw [projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _) _ _]
      have h1 : (chCA (yb d)).ptVec r (sIdx (S.ix 2) (yb d)) = 1 := by
        fin_cases d <;> simp [chCA, E.hchCA_num, E.hchCA_qden, sSymm_sIdx, RatChart.ptVec, hch₂_num, ηAP, yb, ybP]
      have h2 : eval u (ωB d (wc d)) = 1 := by fin_cases d <;> simp [ωB, ωBP, wc, wcP]
      simp [segreVec, sIdx, h1, h2])
    (fun p hp => by
      rcases mkChCB_fwd S E O d p hp with ⟨u, hdu, hω, heq⟩
      exact ⟨u, by rwa [← eval_aeval_eq], hω, heq⟩)

noncomputable def oddCenterCharts (m : ℕ) (S : EvenState k m)
    (E : EvenStepOut S) (O : OddBlowupOut S E) : OddCenterOut S E O := by
  classical
  let cm : k := cVal m; have hcm : cm ≠ 0 := cVal_ne_zero m
  let ch₂ : RatChart S.X 3 := (S.D S.α₂).ch
  let um : Fin 3 → k := ![0, 0, cm]; have hd_um := E.hd_um
  have hbase_qm := E.hbase_qm; have hch₂_num := E.hch₂_num
  let n' : ℕ := stepDim S.n 2; let n'' : ℕ := stepDim n' 3
  let X' := E.X'; let V' := E.V'; let W' := E.W'
  let base' : ProjSpace k (n' + 1) → ProjSpace k 4 := S.base ∘ sFst
  let σA := σAP cm; let ηA := ηAP (k := k); let vA := vAP cm; let wA := wAP cm; let erA := erAP cm
  let DCA := E.DCA; let chCA : Fin 3 → RatChart X' 3 := fun b => (DCA b).ch
  let UCA : Fin 3 → Set (ProjSpace k (n' + 1)) := fun b => (chCA b).U
  have hUCA_open : ∀ b, IsRelOpen X' (UCA b) := fun b => (chCA b).hU
  have hchCA_pt := E.hchCA_pt; have hchCA_er_zero := E.hchCA_er_zero
  let Z' := O.Z'; let X'' := O.X''; let V'' := O.V''; let W'' := O.W''
  have hX''_sub := O.hX''_sub; have hX''_mk := @O.hX''_mk
  have hX''_rel := @O.hX''_rel; have hX''c := O.hX''c; have hZ'_iff := @O.hZ'_iff
  let gAP := gAPP cm; have hgAP_eq := hgAPP_eq (k := k) m
  let base'' : ProjSpace k (n'' + 1) → ProjSpace k 4 := base' ∘ sFst
  have hbase'' : IsRegularMap X'' univ base'' :=
    isRegularMap_comp (isRegularMap_sFst hX''_sub) E.hbase'
  let yb := ybP; let wc := wcP; let σB := σBP cm; let ωB := ωBP cm
  let bFac := bFacP cm; let erB := erBP cm
  let vB : Fin 4 → MvPolynomial (Fin 3) k
    | 0 => MvPolynomial.X 1 + MvPolynomial.X 2
    | 1 => 1 + MvPolynomial.X 1 * MvPolynomial.X 2
    | 2 => MvPolynomial.X 1 + MvPolynomial.X 2
    | 3 => 1 + MvPolynomial.X 1 * MvPolynomial.X 2
  let wB := wBP cm
  let chCB : Fin 4 → RatChart X'' 3 := mkChCB m S E O
  let UCB : Fin 4 → Set (ProjSpace k (n'' + 1)) := fun d => (chCB d).U
  have hG_σB : ∀ (d : Fin 4) (u : Fin 3 → k),
      (fun e => eval (fun l => eval u (σB d l)) (gAP (yb d) e)) =
        eval u (bFac d) • (fun e => eval u (ωB d e)) :=
    fun d u => by ext e; fin_cases d <;> fin_cases e <;> (simp [gAP, gAPP, σB, σBP, bFac, bFacP, ωB, ωBP, yb, ybP]; try ring)
  have hchCB_pt : ∀ (d : Fin 4) (u : Fin 3 → k),
      ∃ hω : (fun e => eval u (ωB d e)) ≠ 0,
        (chCB d).pt u = segre ((chCA (yb d)).pt (fun l => eval u (σB d l)))
          (mkProj (fun e => eval u (ωB d e)) hω) := fun d u => by
    have hω : (fun e => eval u (ωB d e)) ≠ 0 := fun h0 =>
      (one_ne_zero (α := k)) (by have := congrFun h0 (wc d); fin_cases d <;> simp [ωB, ωBP, wc, wcP] at this)
    refine ⟨hω, congrArg (Quotient.mk (projSetoid k _)) (Subtype.ext ?_)⟩
    ext idx; simp only [chCB, mkChCB, substRatChart, sSymm, RatChart.ptVec, map_mul, eval_aeval_eq,
      segreVec, mul_div_right_comm]; rfl
  have hchCB_bFac_zero : ∀ (d : Fin 4) (u : Fin 3 → k), eval u (chCB d).den ≠ 0 →
      (sFst ((chCB d).pt u) ∈ Z' ↔ eval u (bFac d) = 0) := fun d u hdu => by
    rcases hchCB_pt d u with ⟨_, hpt⟩
    rw [hpt, sFst_segre]
    set r : Fin 3 → k := fun l => eval u (σB d l)
    have hdr : eval r (chCA (yb d)).den ≠ 0 := by rwa [← eval_aeval_eq]
    have hdq : eval (fun l => eval r (σA (yb d) l)) ch₂.den ≠ 0 := by rwa [← eval_aeval_eq, ← E.hchCA_den]
    rcases hchCA_pt (yb d) r with ⟨hη, hptA⟩
    have hx : (![eval r (σA (yb d) 0), eval r (σA (yb d) 1), 1,
        eval r (σA (yb d) 2)] : Fin 4 → k) ≠ 0 :=
      fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
    have hzX' : (chCA (yb d)).pt r ∈ X' := (chCA (yb d)).hU.1 ((chCA (yb d)).bwd_pt r hdr)
    rw [hptA, hZ'_iff (ch₂.hU.1 (ch₂.bwd_pt _ hdq)) ⟨_, hη⟩ ⟨_, hx⟩ (hptA ▸ hzX') (S.hbase₂ _ hdq),
      ← hgAP_eq (yb d) r, hG_σB d u]
    have hω1 : eval u (ωB d (wc d)) = 1 := by fin_cases d <;> simp [ωB, ωBP, wc, wcP]
    exact ⟨fun h => by simpa [hω1] using congrFun h (wc d), fun h => by simp [h]⟩
  have hCB_ver : ∀ (d : Fin 4) (u : Fin 3 → k),
      let r := fun l => eval u (σB d l)
      eval r (vA (yb d)) = eval u (bFac d) * eval u (vB d) ∧
      eval r (wA (yb d)) = eval u (bFac d) * eval u (wB d) ∧
      eval u (erB d) = eval u (bFac d) * eval r (erA (yb d)) := fun d u => by
    refine ⟨?_, ?_, ?_⟩ <;>
      (fin_cases d <;> (simp [vA, vAP, wA, wAP, erA, erAP, σB, σBP, bFac, bFacP, vB, wB, wBP, erB, erBP, yb, ybP]; try ring))
  have hCB_er_ne_Ugen : ∀ (d : Fin 4) p, p ∈ UCB d ∩ base'' ⁻¹' Ugen (m + 1) →
      (chCB d).evalPoly (erB d) p ≠ 0 := fun d p ⟨hp, hpg⟩ h0 => by
    rcases (chCB d).fwd_pt p hp with ⟨u, hdu, rfl⟩
    rw [RatChart.evalPoly_pt, (hCB_ver d u).2.2] at h0
    have hdr : eval (fun l => eval u (σB d l)) (chCA (yb d)).den ≠ 0 := by rwa [← eval_aeval_eq]
    have herA0 : eval (fun l => eval u (σB d l)) (erA (yb d)) = 0 := by
      rcases mul_eq_zero.mp h0 with hb0 | ha0
      · have hZ' := (hchCB_bFac_zero d u hdu).mpr hb0
        rcases hchCB_pt d u with ⟨_, hpt⟩; rw [hpt, sFst_segre] at hZ'
        dsimp only [Z'] at hZ'; rw [O.hZ'_def] at hZ'; rcases hZ' with ⟨_, hzy, _⟩
        exact (hchCA_er_zero (yb d) _ hdr).mp (by rw [hzy, sFst_segre]; rfl)
      · exact ha0
    have hqm' := (hchCA_er_zero (yb d) _ hdr).mpr herA0
    rcases hchCB_pt d u with ⟨_, hpt⟩
    exact (mem_Ugen.mp hpg).2 m (Nat.lt_succ_self m) (by
      change S.base (sFst (sFst _)) = _; rw [hpt, sFst_segre, hqm', hbase_qm])
  let DCB : Fin 4 → DivChart X'' V'' W'' base'' (m + 1) := fun d =>
    { ch := chCB d
      v := (chCB d).evalPoly (vB d)
      w := (chCB d).evalPoly (wB d)
      er := (chCB d).evalPoly (erB d)
      reg_v := (chCB d).isRegularOn_evalPoly (vB d)
      reg_w := (chCB d).isRegularOn_evalPoly (wB d)
      reg_er := isRegularOn_mono ((chCB d).isRegularOn_evalPoly (erB d))
        (by
          convert isRelOpen_inter (chCB d).hU (hbase''.2.1 _ (isRelOpen_Ugen (k := k) (m + 1))) using 1
          ext p; simp only [mem_inter_iff, mem_preimage]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (chCB d).hU.1 h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩)
        inter_subset_left
      er_ne := hCB_er_ne_Ugen d
      fac_eq := fun p ⟨hp, hpg⟩ => by
        rcases (chCB d).fwd_pt p hp with ⟨u, hdu, rfl⟩
        simp only [RatChart.evalPoly_pt]
        rcases hchCB_pt d u with ⟨_, hpt⟩
        have hdr : eval (fun l => eval u (σB d l)) (chCA (yb d)).den ≠ 0 := by rwa [← eval_aeval_eq]
        have hfz : sFst ((chCB d).pt u) = (chCA (yb d)).pt (fun l => eval u (σB d l)) := by
          rw [hpt, sFst_segre]
        rcases (DCA (yb d)).fac_eq _ ⟨(chCA (yb d)).bwd_pt _ hdr,
          by rw [mem_preimage, ← hfz]; exact hpg⟩ with ⟨hf1, hg1⟩
        dsimp only [DCA] at hf1 hg1
        rw [E.hDCA_er, E.hDCA_v, RatChart.evalPoly_pt, RatChart.evalPoly_pt, (hCB_ver d u).1] at hf1
        rw [E.hDCA_er, E.hDCA_w, RatChart.evalPoly_pt, RatChart.evalPoly_pt, (hCB_ver d u).2.1] at hg1
        change fAff (base' (sFst _)) = _ ∧ gAff (base' (sFst _)) = _
        rw [hfz, hf1, hg1, (hCB_ver d u).2.2]; exact ⟨by ring, by ring⟩
      v_zero := fun p hp => by
        have haway_v : ∀ u : Fin 3 → k, eval u (chCB d).den ≠ 0 → eval u (bFac d) ≠ 0 →
            (eval u (vB d) = 0 ↔ (chCB d).pt u ∈ X'' ∩ sFst ⁻¹' (V' \ Z')) := fun u hdu hbf => by
          have hnZ' := mt (hchCB_bFac_zero d u hdu).mp hbf
          have hpX : (chCB d).pt u ∈ X'' := (chCB d).hU.1 ((chCB d).bwd_pt u hdu)
          have hiff : (chCB d).pt u ∈ X'' ∩ sFst ⁻¹' (V' \ Z') ↔ sFst ((chCB d).pt u) ∈ V' :=
            ⟨fun h => h.2.1, fun h => ⟨hpX, h, hnZ'⟩⟩
          rw [hiff]; rcases hchCB_pt d u with ⟨_, hpt⟩; rw [hpt, sFst_segre]
          have hdr : eval (fun l => eval u (σB d l)) (chCA (yb d)).den ≠ 0 := by rwa [← eval_aeval_eq]
          rw [(DCA (yb d)).v_zero _ ((chCA (yb d)).bwd_pt _ hdr)]
          dsimp only [DCA]; rw [E.hDCA_v, RatChart.evalPoly_pt, (hCB_ver d u).1, mul_eq_zero,
            or_iff_right hbf, eq_comm]
        symm; refine ⟨fun hv0 => ?_, fun hVp => ?_⟩
        · rcases (chCB d).fwd_pt p hp with ⟨u, hdu, rfl⟩
          rw [RatChart.evalPoly_pt] at hv0
          by_cases hbf : eval u (bFac d) ≠ 0
          · dsimp only [V'']; rw [O.hV''_def]; exact subset_projClosure _ ((haway_v u hdu hbf).mp hv0)
          · push Not at hbf; dsimp only [V'']; rw [O.hV''_def]
            fin_cases d
            · have hu0 : u 0 = 0 := by simpa [bFac, bFacP] using hbf
              exact (chCB 0).pt_mem_projClosure_of_polyCurve hdu
                ![MvPolynomial.X 0, C (u 1), C (u 2)] (MvPolynomial.X 0) (MvPolynomial.X_ne_zero 0)
                (fun l => by fin_cases l <;> simp [hu0])
                fun t hdw ht => (haway_v _ hdw (by simpa [bFac, bFacP] using ht)).mp (by simpa [vB] using hv0)
            · have hu0 : u 0 = -cm := eq_neg_of_add_eq_zero_left (by simpa [bFac, bFacP] using hbf)
              exact (chCB 1).pt_mem_projClosure_of_polyCurve hdu
                ![C (-cm) + MvPolynomial.X 0, C (u 1), C (u 2)] (MvPolynomial.X 0)
                (MvPolynomial.X_ne_zero 0) (fun l => by fin_cases l <;> simp [hu0])
                fun t hdw ht => (haway_v _ hdw (by simpa [bFac, bFacP] using ht)).mp (by simpa [vB] using hv0)
            · have hu0 : u 0 = cm := sub_eq_zero.mp (by simpa [bFac, bFacP] using hbf)
              exact (chCB 2).pt_mem_projClosure_of_polyCurve hdu
                ![C cm + MvPolynomial.X 0, C (u 1), C (u 2)] (MvPolynomial.X 0)
                (MvPolynomial.X_ne_zero 0) (fun l => by fin_cases l <;> simp [hu0])
                fun t hdw ht => (haway_v _ hdw (by simpa [bFac, bFacP] using ht)).mp (by simpa [vB] using hv0)
            · have hu0 : u 0 = -(cm * u 2) :=
                eq_neg_of_add_eq_zero_left (by simpa [bFac, bFacP] using hbf)
              exact (chCB 3).pt_mem_projClosure_of_polyCurve hdu
                ![C (u 0) + MvPolynomial.X 0, C (u 1), C (u 2)] (MvPolynomial.X 0)
                (MvPolynomial.X_ne_zero 0) (fun l => by fin_cases l <;> simp)
                fun t hdw ht => (haway_v _ hdw (by simpa [bFac, bFacP, hu0] using ht)).mp
                  (by simpa [vB] using hv0)
        · dsimp only [V''] at hVp; rw [O.hV''_def] at hVp
          exact reg_zero_on_projClosure hX''c inter_subset_left
            ((chCB d).isRegularOn_evalPoly (vB d))
            (fun r hr => by
              rcases hr with ⟨hrU, hrX'', hrV, hrZ⟩
              rcases (chCB d).fwd_pt r hrU with ⟨u, hdu, rfl⟩; rw [RatChart.evalPoly_pt]
              exact (haway_v u hdu (mt (hchCB_bFac_zero d u hdu).mpr hrZ)).mpr ⟨hrX'', hrV, hrZ⟩)
            p ⟨hp, hVp⟩
      w_zero := dcb_w_zero S E O chCB (fun _ => rfl) hchCB_pt
        (fun d' u hdu hbf => by
          have hnZ' := mt (hchCB_bFac_zero d' u hdu).mp hbf
          have hpX : (chCB d').pt u ∈ X'' := (chCB d').hU.1 ((chCB d').bwd_pt u hdu)
          have hiff : (chCB d').pt u ∈ X'' ∩ sFst ⁻¹' (W' \ Z') ↔ sFst ((chCB d').pt u) ∈ W' :=
            ⟨fun h => h.2.1, fun h => ⟨hpX, h, hnZ'⟩⟩
          rw [hiff]; rcases hchCB_pt d' u with ⟨_, hpt⟩; rw [hpt, sFst_segre]
          have hdr : eval (fun l => eval u (σB d' l)) (chCA (yb d')).den ≠ 0 := by rwa [← eval_aeval_eq]
          rw [(DCA (yb d')).w_zero _ ((chCA (yb d')).bwd_pt _ hdr)]
          dsimp only [DCA]; rw [E.hDCA_w, RatChart.evalPoly_pt, (hCB_ver d' u).2.1,
            mul_eq_zero, or_iff_right hbf, eq_comm])
        (fun d' u hdu hrZ => mt (hchCB_bFac_zero d' u hdu).mpr hrZ) d }
  exact
    { DCB := DCB, hUCB := fun _ => rfl, hdenCB := fun _ => rfl, herCB := fun _ => rfl,
      hchCB_pt := hchCB_pt, herB_fac := fun d u => (hCB_ver d u).2.2 }

lemma oddCB_CB {m : ℕ} (S : EvenState k m) (E : EvenStepOut S) (O : OddBlowupOut S E)
    (C0 : OddCenterOut S E O) (d₁ d₂ : Fin 4) :
    TransCompat O.X'' ((S.base ∘ sFst) ∘ sFst) (m + 1) (C0.DCB d₁) (C0.DCB d₂) := by
  let cm : k := cVal m; let ch₂ := (S.D S.α₂).ch; have hch₂_num := E.hch₂_num
  let n'' := stepDim (stepDim S.n 2) 3; let X'' := O.X''
  let σA := σAP cm; let ηA := ηAP (k := k); let erA := erAP cm; let gAP := gAPP cm
  let chCA : Fin 3 → RatChart E.X' 3 := fun b => (E.DCA b).ch
  let yb := ybP; let wc := wcP; let σB := σBP cm; let ωB := ωBP cm
  let bFac := bFacP cm; let erB := erBP cm
  let DCB := C0.DCB; let chCB : Fin 4 → RatChart X'' 3 := fun d => (DCB d).ch
  let UCB : Fin 4 → Set (ProjSpace k (n'' + 1)) := fun d => (chCB d).U
  let j₁ := sIdx (sIdx (S.ix 2) (yb d₁)) (wc d₁)
  let j₂ := sIdx (sIdx (S.ix 2) (yb d₁)) (wc d₂)
  have hU : IsRelOpen X'' (UCB d₁ ∩ UCB d₂) := isRelOpen_inter (chCB d₁).hU (chCB d₂).hU
  have hj₂_ne : ∀ u : NonzeroVec k (n'' + 1), mkProj u.1 u.2 ∈ UCB d₁ ∩ UCB d₂ →
      u.1 j₂ ≠ 0 := fun u ⟨hu1, hu2⟩ h0 => by
    have hu1' := (C0.hUCB d₁).subset hu1; have hu2' := (C0.hUCB d₂).subset hu2
    rcases O.hX''_sub hu1'.1.1 with ⟨z, hzX', wr, hpeq⟩
    rcases E.hX'_sub hzX' with ⟨q, _, yr, hzeq⟩
    rcases exists_rep q with ⟨v, rfl⟩; rcases exists_rep yr with ⟨y, rfl⟩
    rcases exists_rep wr with ⟨w, rfl⟩
    rcases (mkProj_eq_iff u.2 (segreVec_ne_zero (segreVec_ne_zero v.2 y.2) w.2)).mp
      (by rwa [hzeq] at hpeq) with ⟨c, hc, hcu⟩
    have h1 : u.1 j₁ ≠ 0 := fun h => hu1'.2.2
      ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k _) u.2).mpr (by simpa using h))
    have h2 : u.1 (sIdx (sIdx (S.ix 2) (yb d₂)) (wc d₂)) ≠ 0 := fun h => hu2'.2.2
      ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k _) u.2).mpr (by simpa using h))
    have hv2y1 : v.1 (S.ix 2) * y.1 (yb d₁) ≠ 0 := fun h => h1 (by
      have := congrFun hcu j₁
      simp only [j₁, Pi.smul_apply, smul_eq_mul, segreVec, sIdx, Equiv.symm_apply_apply] at this
      exact (mul_eq_zero.mp (by rw [← this, h, zero_mul])).resolve_left hc)
    have hw2 : w.1 (wc d₂) ≠ 0 := fun h => h2 (by
      have := congrFun hcu (sIdx (sIdx (S.ix 2) (yb d₂)) (wc d₂))
      simp only [Pi.smul_apply, smul_eq_mul, segreVec, sIdx, Equiv.symm_apply_apply, h, mul_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hc)
    have := congrFun hcu j₂
    simp only [j₂, Pi.smul_apply, smul_eq_mul, segreVec, sIdx, Equiv.symm_apply_apply, h0, mul_zero] at this
    exact mul_ne_zero hv2y1 hw2 this
  refine ⟨coordRatio j₁ j₂,
    isRegularOn_coordRatio j₁ j₂ hU (fun u hu h0 => ((C0.hUCB d₁).subset hu.1).2.2
      ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k _) u.2).mpr (by simpa using h0))),
    fun p hp => by
      rcases exists_rep p with ⟨u, rfl⟩; rw [coordRatio_mkProj]
      exact div_ne_zero (hj₂_ne u hp) (fun h0 => ((C0.hUCB d₁).subset hp.1).2.2
        ((projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k _) u.2).mpr (by simpa using h0))),
    fun p ⟨⟨hp1, hp2⟩, hpg⟩ => ?_⟩
  rcases (chCB d₁).fwd_pt p hp1 with ⟨u₁, hdu₁, rfl⟩
  rcases (chCB d₂).fwd_pt _ hp2 with ⟨u₂, hdu₂, heq⟩
  rw [C0.herCB d₂, C0.herCB d₁, heq, RatChart.evalPoly_pt, ← heq, RatChart.evalPoly_pt]
  rcases C0.hchCB_pt d₁ u₁ with ⟨hω₁, hpt₁⟩; rcases C0.hchCB_pt d₂ u₂ with ⟨_, hpt₂⟩
  set r₁ : Fin 3 → k := fun l => eval u₁ (σB d₁ l)
  set r₂ : Fin 3 → k := fun l => eval u₂ (σB d₂ l)
  have hcr : coordRatio j₁ j₂ ((chCB d₁).pt u₁) = eval u₁ (ωB d₁ (wc d₂)) := by
    dsimp only [chCB, DCB]; rw [hpt₁]
    let uv : NonzeroVec k (n'' + 1) :=
      ⟨segreVec ((E.DCA (ybP d₁)).ch.ptVec r₁) (fun e => eval u₁ (ωBP (cVal m) d₁ e)),
       segreVec_ne_zero ((E.DCA (ybP d₁)).ch.ptVec_ne r₁) hω₁⟩
    have hmk : coordRatio j₁ j₂ (segre ((E.DCA (ybP d₁)).ch.pt r₁)
        (mkProj (fun e => eval u₁ (ωBP (cVal m) d₁ e)) hω₁)) = uv.1 j₂ / uv.1 j₁ :=
      coordRatio_mkProj j₁ j₂ uv
    rw [hmk]
    have h1 : (chCA (yb d₁)).ptVec r₁ (sIdx (S.ix 2) (yb d₁)) = 1 := by
      fin_cases d₁ <;> simp [chCA, E.hchCA_num, E.hchCA_qden, sSymm_sIdx, RatChart.ptVec, hch₂_num, ηAP, yb, ybP]
    have h2 : eval u₁ (ωBP (cVal m) d₁ (wcP d₁)) = 1 := by fin_cases d₁ <;> simp [ωBP, wcP]
    simp [uv, j₁, j₂, chCA, yb, wc, ωB, cm, sIdx, segreVec, h1, h2]
  rw [hcr]
  have hzeq : (chCA (yb d₁)).pt r₁ = (chCA (yb d₂)).pt r₂ :=
    (segre_injective (by rw [← hpt₁, ← hpt₂, heq])).1
  have hdr₁ : eval r₁ (chCA (yb d₁)).den ≠ 0 := by rwa [← eval_aeval_eq, ← C0.hdenCB d₁]
  have hdr₂ : eval r₂ (chCA (yb d₂)).den ≠ 0 := by rwa [← eval_aeval_eq, ← C0.hdenCB d₂]
  have her_rel := E.hCA_er_rel (yb d₁) (yb d₂) _
    ⟨(chCA (yb d₁)).bwd_pt r₁ hdr₁, hzeq ▸ (chCA (yb d₂)).bwd_pt r₂ hdr₂⟩
  rw [E.hDCA_er, E.hDCA_er, hzeq, RatChart.evalPoly_pt, ← hzeq, RatChart.evalPoly_pt] at her_rel
  have hyr : coordRatio (sIdx (S.ix 2) (yb d₁)) (sIdx (S.ix 2) (yb d₂))
      ((chCA (yb d₁)).pt r₁) = eval r₁ (ηA (yb d₁) (yb d₂)) := by
    rcases E.hchCA_pt (yb d₁) r₁ with ⟨hη₁, hpA⟩; rw [hpA]
    let uv : NonzeroVec k (stepDim S.n 2 + 1) :=
      ⟨segreVec (ch₂.ptVec (fun l => eval r₁ (σAP (cVal m) (yb d₁) l))) (fun c => eval r₁ (ηAP (yb d₁) c)),
       segreVec_ne_zero (ch₂.ptVec_ne _) hη₁⟩
    have hmk : coordRatio (sIdx (S.ix 2) (yb d₁)) (sIdx (S.ix 2) (yb d₂))
        (segre ((S.D S.α₂).ch.pt (fun l => eval r₁ (σAP (cVal m) (yb d₁) l)))
          (mkProj (fun c => eval r₁ (ηAP (yb d₁) c)) hη₁)) =
        uv.1 (sIdx (S.ix 2) (yb d₂)) / uv.1 (sIdx (S.ix 2) (yb d₁)) :=
      coordRatio_mkProj _ _ uv
    rw [hmk]
    have h1 : (S.D S.α₂).ch.ptVec (fun l => eval r₁ (σAP (cVal m) (yb d₁) l)) (S.ix 2) = 1 := by
      dsimp only [RatChart.ptVec]; rw [hch₂_num.1, hch₂_num.2.1]; simp
    have h2 : eval r₁ (ηAP (yb d₁) (yb d₁)) = 1 := by fin_cases d₁ <;> simp [ηAP, yb, ybP]
    simp [uv, ch₂, ηA, sIdx, segreVec, h1, h2]
  rw [hyr] at her_rel
  have hy_rel : ∀ c : Fin 3,
      eval r₁ (ηA (yb d₁) c) = eval r₂ (ηA (yb d₂) c) * eval r₁ (ηA (yb d₁) (yb d₂)) := fun c => by
    rcases E.hchCA_pt (yb d₁) r₁ with ⟨h1, ha1⟩; rcases E.hchCA_pt (yb d₂) r₂ with ⟨h2, ha2⟩
    rcases (mkProj_eq_iff h2 h1).mp (segre_injective (by rw [← ha1, ← ha2, hzeq])).2.symm with
      ⟨s, _, hs⟩
    have hs' : s = eval r₁ (ηA (yb d₁) (yb d₂)) := by
      have := congrFun hs (yb d₂)
      have h22 : eval r₂ (ηAP (yb d₂) (yb d₂)) = 1 := by fin_cases d₂ <;> simp [ηAP, yb, ybP]
      simpa [ηA, h22] using this.symm
    have := congrFun hs c; simp only [Pi.smul_apply, smul_eq_mul, hs'] at this
    dsimp only [ηA] at this ⊢; linear_combination this
  have hy_ne : eval r₁ (ηA (yb d₁) (yb d₂)) ≠ 0 := fun h0 => by
    have := hy_rel (yb d₁)
    have h11 : eval r₁ (ηA (yb d₁) (yb d₁)) = 1 := by fin_cases d₁ <;> simp [ηA, ηAP, yb, ybP]
    rw [h11, h0, mul_zero] at this; exact one_ne_zero this
  have hg3 : eval r₁ (gAP (yb d₁) 3) =
      eval r₂ (gAP (yb d₂) 3) * eval r₁ (ηA (yb d₁) (yb d₂)) := by
    have h0 := hy_rel 0; have h1 := hy_rel 1
    fin_cases d₁ <;> fin_cases d₂ <;>
      (simp [gAP, gAPP, ηA, ηAP, yb, ybP] at h0 h1 ⊢;
       first | linear_combination h0 | linear_combination h0 + cm * h1)
  have hbf₁ : eval u₁ (bFac d₁) ≠ 0 := fun h0 =>
    (DCB d₁).er_ne _ ⟨hp1, hpg⟩ (by
      rw [C0.herCB d₁, RatChart.evalPoly_pt, C0.herB_fac d₁ u₁, h0, zero_mul])
  fin_cases d₁ <;> fin_cases d₂ <;>
    (dsimp only [erB, erBP, ωB, ωBP, σB, σBP, erA, erAP, gAP, gAPP, ηA, ηAP, bFac, bFacP,
      yb, ybP, wc, wcP, r₁, r₂, cm] at her_rel hg3 hy_ne hbf₁ ⊢;
     simp only [v3_2', v4_0, v4_1, v4_2, v4_3, v4_2', v4_3',
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, map_add, map_sub, map_mul, map_pow, eval_X, eval_C]
      at her_rel hg3 hy_ne hbf₁ ⊢)
  · have hs : u₁ 0 = u₂ 0 := by linear_combination -her_rel
    rw [hs, mul_one]
  · have h3 : u₁ 0 * u₁ 1 = u₂ 0 + cVal m := by linear_combination hg3
    have hs : u₁ 0 = (u₂ 0 + cVal m) * u₂ 1 := by linear_combination -her_rel
    have hu1_ne : u₁ 1 ≠ 0 := fun h0 => hbf₁ (by rw [hs, ← h3, h0, mul_zero, zero_mul])
    exact mul_right_cancel₀ hu1_ne (by
      linear_combination -(u₂ 0 + cVal m) * u₂ 1 * u₁ 1 * h3 - u₁ 0 * u₁ 1 ^ 2 * hs)
  · rw [her_rel]; ring
  · have h3 : u₁ 0 * u₁ 1 = (u₂ 0 + cVal m * u₂ 2) * u₁ 2 := by linear_combination hg3
    have hs : u₁ 0 * u₁ 2 = (u₂ 0 + cVal m * u₂ 2) * u₂ 1 := by linear_combination -her_rel
    have hu12 : u₂ 0 + cVal m * u₂ 2 ≠ 0 := fun h0 => mul_ne_zero hbf₁ hy_ne (by rw [hs, h0, zero_mul])
    exact mul_right_cancel₀ (mul_ne_zero hy_ne hu12) (by
      linear_combination -(u₂ 0 + cVal m * u₂ 2) * u₁ 0 * u₁ 2 * h3 -
        (u₂ 0 + cVal m * u₂ 2) ^ 2 * u₁ 2 * hs)
  · rw [her_rel]; ring
  · have h3 : u₁ 0 + cVal m = u₂ 0 + cVal m := by linear_combination hg3
    have hs : (u₁ 0 + cVal m) * u₁ 1 = (u₂ 0 + cVal m) * u₂ 1 := by linear_combination -her_rel
    rw [mul_one]; linear_combination -(u₂ 0 + cVal m) * hs - (u₁ 0 + cVal m) * u₁ 1 * h3
  · rw [her_rel]; ring
  · have h3 : u₁ 0 + cVal m = (u₂ 0 + cVal m * u₂ 2) * u₁ 2 := by linear_combination hg3
    have hs : (u₁ 0 + cVal m) * u₁ 1 * u₁ 2 = (u₂ 0 + cVal m * u₂ 2) * u₂ 1 := by linear_combination -her_rel
    rw [mul_one]; linear_combination -(u₂ 0 + cVal m * u₂ 2) * hs - (u₁ 0 + cVal m) * u₁ 1 * h3
  · rw [her_rel]; ring
  · have h3 : (u₁ 0 - cVal m) * u₁ 1 = (u₂ 0 + cVal m) * u₁ 2 := by linear_combination hg3
    have hs : (u₁ 0 - cVal m) * u₁ 2 = (u₂ 0 + cVal m) * u₂ 1 := by linear_combination -her_rel
    have hu20 : u₂ 0 + cVal m ≠ 0 := fun h0 => mul_ne_zero hbf₁ hy_ne (by rw [hs, h0, zero_mul])
    exact mul_right_cancel₀ (mul_ne_zero hy_ne hu20) (by
      linear_combination -(u₂ 0 + cVal m) * (u₁ 0 - cVal m) * u₁ 2 * h3 -
        (u₂ 0 + cVal m) ^ 2 * u₁ 2 * hs)
  · rw [her_rel]; ring
  · have hs : u₁ 0 - cVal m = (u₂ 0 + cVal m * u₂ 2) * u₂ 1 := by linear_combination -her_rel
    have h3 : (u₁ 0 - cVal m) * u₁ 1 = u₂ 0 + cVal m * u₂ 2 := by linear_combination hg3
    have hu1_ne : u₁ 1 ≠ 0 := fun h0 => hbf₁ (by rw [hs, ← h3, h0, mul_zero, zero_mul])
    exact mul_right_cancel₀ hu1_ne (by
      linear_combination -(u₂ 0 + cVal m * u₂ 2) * u₂ 1 * u₁ 1 * h3 - (u₁ 0 - cVal m) * u₁ 1 ^ 2 * hs)
  · rw [her_rel]; ring
  · have h3 : u₁ 0 + cVal m * u₁ 2 = (u₂ 0 + cVal m) * u₁ 2 := by linear_combination hg3
    have hs : (u₁ 0 + cVal m * u₁ 2) * u₁ 1 * u₁ 2 = (u₂ 0 + cVal m) * u₂ 1 := by linear_combination -her_rel
    rw [mul_one]; linear_combination -(u₂ 0 + cVal m) * hs - (u₁ 0 + cVal m * u₁ 2) * u₁ 1 * h3
  · rw [her_rel]; ring
  · have h3 : u₁ 0 + cVal m * u₁ 2 = u₂ 0 + cVal m * u₂ 2 := by linear_combination hg3
    have hs : (u₁ 0 + cVal m * u₁ 2) * u₁ 1 = (u₂ 0 + cVal m * u₂ 2) * u₂ 1 := by linear_combination -her_rel
    rw [mul_one]; linear_combination -(u₂ 0 + cVal m * u₂ 2) * hs - (u₁ 0 + cVal m * u₁ 2) * u₁ 1 * h3

lemma oddCB_OA {m : ℕ} (S : EvenState k m) (E : EvenStepOut S) (O : OddBlowupOut S E)
    (C0 : OddCenterOut S E O) (d : Fin 4)
    (α' : Fin 3 ⊕ E.ιEA) (β : Fin (S.K + 1)) (c0 : Fin 4)
    (hhp : awayPoly (Sum.elim E.DCA E.DEA α').ch
      (Glin m (fun c b => MvPolynomial.X (sIdx (S.bIdx c β) b))) c0 ≠ 0) :
    let FO := Glin m (fun c b => MvPolynomial.X (sIdx (S.bIdx c β) b))
    let chOA := awayRatChart O.hX''_sub O.hO_graph O.hO_uniq (Sum.elim E.DCA E.DEA α').ch
      FO (isHomogeneous_Glin m fun _ _ => MvPolynomial.isHomogeneous_X k _) (O.hFO_φ β) c0 hhp
    let DOA : DivChart O.X'' O.V'' O.W'' ((S.base ∘ sFst) ∘ sFst) (m + 1) :=
      liftDivChart O.hX''_sub E.hbase' (Sum.elim E.DCA E.DEA α') chOA (fun _ hp => hp.1.2)
        (fun p hp => (O.hV''away p hp.1.1
          (awayRatChart_notZ O.hX''_sub O.hO_graph O.hO_uniq _ _ _ _ _ _ hp)).symm)
        (fun p hp => (O.hW''away p hp.1.1
          (awayRatChart_notZ O.hX''_sub O.hO_graph O.hO_uniq _ _ _ _ _ _ hp)).symm) le_rfl
    TransCompat O.X'' ((S.base ∘ sFst) ∘ sFst) (m + 1) (C0.DCB d) DOA ∧
    TransCompat O.X'' ((S.base ∘ sFst) ∘ sFst) (m + 1) DOA (C0.DCB d) := by
  intro FO chOA DOA
  let cm : k := cVal m; let ch₂ := (S.D S.α₂).ch; let qm := ch₂.pt ![0, 0, cm]
  let n' := stepDim S.n 2; let n'' := stepDim n' 3
  let DCB := C0.DCB; let chCB := fun d' => (DCB d').ch; let UCB := fun d' => (chCB d').U
  have hFO_hom : ∀ e, (FO e).IsHomogeneous 1 :=
    isHomogeneous_Glin m fun _ _ => MvPolynomial.isHomogeneous_X k _
  have hFO_eval : ∀ (v : NonzeroVec k (S.n + 1)) (y : NonzeroVec k 3)
      (x : NonzeroVec k 4) (aux : NonzeroVec k (S.K + 1)),
      (∀ c γ, v.1 (S.bIdx c γ) = x.1 c * aux.1 γ) →
      (fun e => eval (segreVec v.1 y.1) (FO e)) = aux.1 β • Gvec m x.1 y.1 :=
    fun v y x aux hvx => funext fun e => eval_Glin m _ (fun c b => by
      simpa only [eval_X, segreVec, sIdx, Equiv.symm_apply_apply] using
        (show v.1 (S.bIdx c β) * y.1 b = aux.1 β * x.1 c * y.1 b by rw [hvx c β]; ring)) e
  have hnotAm : ∀ p ∈ UCB d, sFst (sFst p) ≠ qm → p ∈ ((S.base ∘ sFst) ∘ sFst) ⁻¹' Ugen (m + 1) :=
    fun p hp hnZ => by
      have hqU : sFst (sFst p) ∈ ch₂.U :=
        ((E.hchCA_U (ybP d)).subset ((C0.hUCB d).subset hp).1.2).1.2
      rw [S.hU₂] at hqU
      have hgm := mem_Ugen.mp (Uline_subset_Ugen m hqU.2)
      refine mem_Ugen.mpr ⟨hgm.1, fun l hl => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
      · exact hgm.2 l hlt
      · exact fun hb => hnZ ((E.heq_qm _ hqU.1).mpr hb)
  rcases α' with b' | te
  · by_cases hcase : c0 ≠ 3 ∨ d = 0 ∨ d = 2
    · have hsub : UCB d ∩ chOA.U ⊆ ((S.base ∘ sFst) ∘ sFst) ⁻¹' Ugen (m + 1) := fun p ⟨hp1, hp2⟩ => by
        refine hnotAm p hp1 fun hZ => ?_
        have hp1' := (C0.hUCB d).subset hp1
        rcases O.hX''_sub hp1'.1.1 with ⟨z, hzX', wr, hpeq⟩
        rcases E.hX'_sub hzX' with ⟨q, hq, yr, hzeq⟩
        rcases exists_rep q with ⟨v, rfl⟩; rcases exists_rep yr with ⟨y, rfl⟩
        rcases exists_rep wr with ⟨w, rfl⟩
        rcases S.hbase_bIdx v hq with ⟨x, aux, hbx, hvx⟩
        have hqm' : mkProj v.1 v.2 = qm := by simpa [hpeq, hzeq, sFst_segre] using hZ
        have hH0 : Hvec m x.1 = 0 := (Hvec_eq_zero_iff m x.2).mpr
          (hbx.symm.trans ((E.heq_qm _ hq).mp hqm'))
        have hG_ne : Gvec m x.1 y.1 c0 ≠ 0 := fun h0 => hp2.2.2 (by
          rw [hpeq, hzeq]; intro u hu
          rcases (mkProj_eq_iff (segreVec_ne_zero (segreVec_ne_zero v.2 y.2) w.2) u.2).mp hu.symm
            with ⟨c, _, hcu⟩
          rw [hcu]
          have hhom : (rename (fun j : Fin (n' + 1) => sIdx j c0) (FO c0)).IsHomogeneous 1 := by
            let emb : Fin (n' + 1) → Fin (n'' + 1) := fun j => sIdx j c0
            have hinj : Function.Injective emb := fun _ _ h => (sIdx_inj h).1
            intro s hs
            have hmem : s ∈ (FO c0).support.image (Finsupp.mapDomain emb) := by
              rw [← MvPolynomial.support_rename_of_injective hinj]; exact mem_support_iff.mpr hs
            rcases Finset.mem_image.mp hmem with ⟨s', hs', rfl⟩
            have h1 := hFO_hom c0 (mem_support_iff.mp hs')
            simp only [Finsupp.weight_apply] at h1 ⊢
            change (Finsupp.mapDomain emb s').sum (fun _ e => e • 1) = _
            rw [Finsupp.sum_mapDomain_index (fun _ => zero_smul ℕ (1 : ℕ)) (fun _ _ _ => add_smul _ _ (1 : ℕ))]
            exact h1
          rw [eval_smul_of_isHomogeneous hhom, eval_rename]
          have hsm : ((segreVec (segreVec v.1 y.1) w.1) ∘ fun j : Fin (n' + 1) => sIdx j c0) =
              w.1 c0 • segreVec v.1 y.1 := funext fun j => by simp [segreVec, sIdx, mul_comm]
          rw [congrArg (fun f => eval f (FO c0)) hsm, eval_smul_of_isHomogeneous (hFO_hom c0),
            congrFun (hFO_eval v y x aux hvx) c0]
          simp [h0])
        have hG012 : ∀ a : Fin 3, Gvec m x.1 y.1 a.castSucc = 0 := fun a => by
          have := congrFun hH0 a; fin_cases a <;> (simp [Gvec, Hvec] at this ⊢; simp [this])
        rcases hcase with hne3 | hd02
        · fin_cases c0
          · exact hG_ne (hG012 0)
          · exact hG_ne (hG012 1)
          · exact hG_ne (hG012 2)
          · exact hne3 rfl
        · have hww : w.1 (wcP d) ≠ 0 := fun h0 => hp1'.2.2 (by
            rw [hpeq, hzeq]
            exact (projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _)
              (segreVec_ne_zero v.2 y.2) w.2).mpr (by simp [segreVec, sIdx, h0]))
          have hrG := (O.hX''_rel hq y x w (hzeq ▸ hpeq ▸ hp1'.1.1) hbx).1 (wcP d) c0
          have hGwc : Gvec m x.1 y.1 (wcP d) = 0 := by
            rcases hd02 with rfl | rfl; exacts [hG012 1, hG012 2]
          rw [hGwc, mul_zero] at hrG; exact mul_ne_zero hww hG_ne hrG
      exact ⟨transCompat_of_subset_Ugen hsub, transCompat_of_subset_Ugen (inter_comm chOA.U (UCB d) ▸ hsub)⟩
    · push Not at hcase; rcases hcase with ⟨rfl, hne0, hne2⟩
      have hd13 : d = 1 ∨ d = 3 := by fin_cases d <;> tauto
      let Pnum : MvPolynomial (Fin (n'' + 1)) k :=
        MvPolynomial.X (sIdx (sIdx (S.ix 2) 0) 3) + C cm * MvPolynomial.X (sIdx (sIdx (S.ix 2) 1) 3)
      let Pden : MvPolynomial (Fin (n'' + 1)) k := MvPolynomial.X (sIdx (sIdx (S.ix 2) b') 3)
      have hPn : Pnum.IsHomogeneous 1 := (MvPolynomial.isHomogeneous_X k _).add
        (by convert (isHomogeneous_C (Fin (n'' + 1)) cm).mul (MvPolynomial.isHomogeneous_X k _) using 1)
      have hPd : Pden.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X k _
      let rfn : ProjSpace k (n'' + 1) → k := fun p =>
        let u := Classical.choose (exists_rep p); eval u.1 Pnum / eval u.1 Pden
      have hrfn_mk : ∀ u : NonzeroVec k (n'' + 1),
          rfn (mkProj u.1 u.2) = eval u.1 Pnum / eval u.1 Pden := fun u => by
        dsimp only [rfn]; set w := Classical.choose (exists_rep (mkProj u.1 u.2))
        rcases (mkProj_eq_iff u.2 w.2).mp (Classical.choose_spec (exists_rep _)).symm with ⟨c, hc, hcw⟩
        rw [hcw, eval_smul_of_isHomogeneous hPn, eval_smul_of_isHomogeneous hPd, pow_one]
        exact mul_div_mul_left _ _ hc
      have hPnPd_ne : ∀ u : NonzeroVec k (n'' + 1), mkProj u.1 u.2 ∈ UCB d ∩ chOA.U →
          eval u.1 Pnum ≠ 0 ∧ eval u.1 Pden ≠ 0 := fun u ⟨hu1, hu2⟩ => by
        have hu1' := (C0.hUCB d).subset hu1
        rcases O.hX''_sub hu1'.1.1 with ⟨z, hzX', wr, hpeq⟩
        rcases E.hX'_sub hzX' with ⟨q, hq, yr, hzeq⟩
        rcases exists_rep q with ⟨v, rfl⟩; rcases exists_rep yr with ⟨y, rfl⟩
        rcases exists_rep wr with ⟨w, rfl⟩
        rcases (mkProj_eq_iff (segreVec_ne_zero (segreVec_ne_zero v.2 y.2) w.2) u.2).mp
          (by rw [hzeq] at hpeq; exact hpeq.symm) with ⟨c, hc, hcu⟩
        have hwc3 : wcP d = 3 := by rcases hd13 with rfl | rfl <;> rfl
        have h1 : v.1 (S.ix 2) * y.1 (ybP d) * w.1 3 ≠ 0 := fun h0 => hu1'.2.2 (by
          rw [hpeq, hzeq, hwc3]
          exact (projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _)
            (segreVec_ne_zero v.2 y.2) w.2).mpr (by simpa [segreVec, sIdx, mul_assoc] using h0))
        have hv2 := left_ne_zero_of_mul (left_ne_zero_of_mul h1)
        have hw3 := right_ne_zero_of_mul h1
        have hzUb' := (E.hchCA_U b').subset (by
          have := hu2.1.2; rw [mem_preimage] at this; rwa [hpeq, sFst_segre, hzeq] at this)
        have hyb' : y.1 b' ≠ 0 := fun h0 => hzUb'.2.2
          ((projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _) v.2 y.2).mpr
            (by simp [segreVec, sIdx, h0]))
        have hlin : y.1 0 + cm * y.1 1 ≠ 0 := fun h0 => by
          rcases S.hbase_bIdx v hq with ⟨x, aux, _, hvx⟩
          refine hu2.2.2 (hpeq ▸ hzeq ▸ fun u' hu' => ?_)
          rcases (mkProj_eq_iff (segreVec_ne_zero (segreVec_ne_zero v.2 y.2) w.2) u'.2).mp hu'.symm
            with ⟨c', _, hcu'⟩
          rw [hcu']
          have hhom : (rename (fun j : Fin (n' + 1) => sIdx j (3 : Fin 4)) (FO 3)).IsHomogeneous 1 := by
            let emb : Fin (n' + 1) → Fin (n'' + 1) := fun j => sIdx j (3 : Fin 4)
            have hinj : Function.Injective emb := fun _ _ h => (sIdx_inj h).1
            intro s hs
            have hmem : s ∈ (FO 3).support.image (Finsupp.mapDomain emb) := by
              rw [← MvPolynomial.support_rename_of_injective hinj]; exact mem_support_iff.mpr hs
            rcases Finset.mem_image.mp hmem with ⟨s', hs', rfl⟩
            have h1' := hFO_hom 3 (mem_support_iff.mp hs')
            simp only [Finsupp.weight_apply] at h1' ⊢
            change (Finsupp.mapDomain emb s').sum (fun _ e => e • 1) = _
            rw [Finsupp.sum_mapDomain_index (fun _ => zero_smul ℕ (1 : ℕ)) (fun _ _ _ => add_smul _ _ (1 : ℕ))]
            exact h1'
          rw [eval_smul_of_isHomogeneous hhom, eval_rename]
          have hsm : (segreVec (segreVec v.1 y.1) w.1 ∘ fun j : Fin (n' + 1) => sIdx j (3 : Fin 4)) =
              w.1 3 • segreVec v.1 y.1 := funext fun j => by simp [segreVec, sIdx, mul_comm]
          rw [congrArg (fun f => eval f (FO 3)) hsm, eval_smul_of_isHomogeneous (hFO_hom 3),
            congrFun (hFO_eval v y x aux hvx) 3]
          simp [Gvec, cm, h0]
        refine ⟨?_, ?_⟩
        · rw [hcu, eval_smul_of_isHomogeneous hPn, pow_one]
          have : eval (segreVec (segreVec v.1 y.1) w.1) Pnum =
              v.1 (S.ix 2) * w.1 3 * (y.1 0 + cm * y.1 1) := by simp [Pnum, segreVec, sIdx]; ring
          rw [this]; exact mul_ne_zero hc (mul_ne_zero (mul_ne_zero hv2 hw3) hlin)
        · rw [hcu, eval_smul_of_isHomogeneous hPd, pow_one]
          simpa [Pden, segreVec, sIdx] using mul_ne_zero hc (mul_ne_zero (mul_ne_zero hv2 hyb') hw3)
      have hU12 := isRelOpen_inter (chCB d).hU chOA.hU
      have hU21 := isRelOpen_inter chOA.hU (chCB d).hU
      have her_id : ∀ p ∈ UCB d ∩ chOA.U, (DCB d).er p = DOA.er p * rfn p := fun p ⟨hp1, hp2⟩ => by
        rcases (chCB d).fwd_pt p hp1 with ⟨u, hdu, rfl⟩
        dsimp only [DCB, DOA, liftDivChart, Sum.elim]
        rw [C0.herCB d, RatChart.evalPoly_pt, C0.herB_fac d u]
        rcases C0.hchCB_pt d u with ⟨hω, hpt⟩
        set r : Fin 3 → k := fun l => eval u (σBP (cVal m) d l)
        have hdr : eval r (E.DCA (ybP d)).ch.den ≠ 0 := by rwa [← eval_aeval_eq, ← C0.hdenCB d]
        have hzUb' : (E.DCA (ybP d)).ch.pt r ∈ (E.DCA b').ch.U := by
          have := hp2.1.2; rw [mem_preimage] at this; dsimp only [chCB, DCB] at this
          rwa [hpt, sFst_segre] at this
        have hca := E.hCA_er_rel b' (ybP d) _ ⟨hzUb', (E.DCA (ybP d)).ch.bwd_pt r hdr⟩
        rw [E.hDCA_er (ybP d), RatChart.evalPoly_pt] at hca
        dsimp only [chCB, Function.comp]; rw [hpt, sFst_segre, hca]
        rcases E.hchCA_pt (ybP d) r with ⟨hη, hptA⟩
        set qv : Fin 3 → k := fun l => eval r (σAP (cVal m) (ybP d) l)
        have hv2 : ch₂.ptVec qv (S.ix 2) = 1 := by
          dsimp only [RatChart.ptVec]; rw [E.hch₂_num.1, E.hch₂_num.2.1]; simp
        have hcr : coordRatio (sIdx (S.ix 2) b') (sIdx (S.ix 2) (ybP d)) ((E.DCA (ybP d)).ch.pt r) =
            1 / eval r (ηAP (ybP d) b') := by
          rw [hptA]
          let uv : NonzeroVec k (n' + 1) :=
            ⟨segreVec (ch₂.ptVec qv) (fun c => eval r (ηAP (ybP d) c)),
             segreVec_ne_zero (ch₂.ptVec_ne qv) hη⟩
          have hmk : coordRatio (sIdx (S.ix 2) b') (sIdx (S.ix 2) (ybP d))
              (segre (ch₂.pt qv) (mkProj _ hη)) =
              uv.1 (sIdx (S.ix 2) (ybP d)) / uv.1 (sIdx (S.ix 2) b') := coordRatio_mkProj _ _ uv
          rw [hmk]; have hyy : eval r (ηAP (ybP d) (ybP d)) = 1 := by fin_cases d <;> simp [ηAP, ybP]
          simp [uv, segreVec, sIdx, hv2, hyy]
        have hrfn_val : rfn (segre ((E.DCA (ybP d)).ch.pt r) (mkProj _ hω)) =
            eval u (bFacP (cVal m) d) / eval r (ηAP (ybP d) b') := by
          have hw3 : eval u (ωBP (cVal m) d 3) = 1 := by rcases hd13 with rfl | rfl <;> simp [ωBP]
          rw [hptA]
          let uw : NonzeroVec k (n'' + 1) :=
            ⟨segreVec (segreVec (ch₂.ptVec qv) (fun c => eval r (ηAP (ybP d) c)))
               (fun e => eval u (ωBP (cVal m) d e)),
             segreVec_ne_zero (segreVec_ne_zero (ch₂.ptVec_ne qv) hη) hω⟩
          have hmk : rfn (segre (segre (ch₂.pt qv) (mkProj _ hη)) (mkProj _ hω)) =
              eval uw.1 Pnum / eval uw.1 Pden := hrfn_mk uw
          rw [hmk]; simp only [uw, Pnum, Pden, map_add, map_mul, eval_X, eval_C, segreVec, sIdx,
            Equiv.symm_apply_apply, hv2, hw3, one_mul, mul_one]
          congr 1; rcases hd13 with rfl | rfl <;> simp [bFacP, ηAP, σBP, r, ybP, cm]
        rw [hcr, hrfn_val]; ring
      exact ⟨⟨fun p => (rfn p)⁻¹,
        isRegularOn_ratio hU12 hPd hPn (fun p hp u hu =>
          ⟨(hPnPd_ne u (by rwa [show mkProj u.1 u.2 = p from hu])).1,
           by rw [← show mkProj u.1 u.2 = p from hu, hrfn_mk, inv_div]⟩),
        fun p hp => by
          rcases exists_rep p with ⟨u, rfl⟩; dsimp only; rw [hrfn_mk]
          exact inv_ne_zero (div_ne_zero (hPnPd_ne u hp).1 (hPnPd_ne u hp).2),
        fun p ⟨hp, _⟩ => by
          have hne : rfn p ≠ 0 := by
            rcases exists_rep p with ⟨u, rfl⟩; rw [hrfn_mk]
            exact div_ne_zero (hPnPd_ne u hp).1 (hPnPd_ne u hp).2
          rw [her_id p hp, mul_inv_cancel_right₀ hne]⟩,
        ⟨rfn,
          isRegularOn_ratio hU21 hPn hPd (fun p hp u hu =>
            ⟨(hPnPd_ne u (by rw [show mkProj u.1 u.2 = p from hu]; exact hp.symm)).2,
             by rw [← show mkProj u.1 u.2 = p from hu, hrfn_mk]⟩),
          fun p hp => by
            rcases exists_rep p with ⟨u, rfl⟩; rw [hrfn_mk]
            exact div_ne_zero (hPnPd_ne u hp.symm).1 (hPnPd_ne u hp.symm).2,
          fun p ⟨hp, _⟩ => her_id p hp.symm⟩⟩
  · have hsub : UCB d ∩ chOA.U ⊆ ((S.base ∘ sFst) ∘ sFst) ⁻¹' Ugen (m + 1) := fun p ⟨hp1, hp2⟩ =>
      hnotAm p hp1 (E.hEA_notZ te _ hp2.1.2)
    exact ⟨transCompat_of_subset_Ugen hsub, transCompat_of_subset_Ugen (inter_comm chOA.U (UCB d) ▸ hsub)⟩

structure GenChartOut {m : ℕ} (S : EvenState k m) (E : EvenStepOut S) (O : OddBlowupOut S E) where
  D₂'' : DivChart O.X'' O.V'' O.W'' ((S.base ∘ sFst) ∘ sFst) (m + 1)
  hU : D₂''.ch.U = O.X'' ∩ ((S.base ∘ sFst) ∘ sFst) ⁻¹' Uline (m + 1)
  hi₀ : D₂''.ch.i₀ = sIdx (sIdx (S.ix 2) 2) 2
  hfree : D₂''.ch.free = ![sIdx (sIdx (S.ix 0) 2) 2, sIdx (sIdx (S.ix 1) 2) 2,
    sIdx (sIdx (S.ix 3) 2) 2]
  hden_iff : ∀ u, eval u D₂''.ch.den ≠ 0 ↔ ∀ l < m + 1, u 2 ≠ cVal l
  hfst : ∀ u, eval u D₂''.ch.den ≠ 0 →
    eval u (S.D S.α₂).ch.den ≠ 0 ∧ sFst (sFst (D₂''.ch.pt u)) = (S.D S.α₂).ch.pt u
  hv : D₂''.v = (S.D S.α₂).v ∘ (sFst ∘ sFst)
  hw : D₂''.w = (S.D S.α₂).w ∘ (sFst ∘ sFst)
  her : ∀ p ∈ D₂''.ch.U, D₂''.er p = 1

noncomputable def mkGenChart (m : ℕ) (S : EvenState k m) (E : EvenStepOut S)
    (O : OddBlowupOut S E) : GenChartOut S E O := by
  classical
  let cm : k := cVal m; let ch₂ : RatChart S.X 3 := (S.D S.α₂).ch
  let n' : ℕ := stepDim S.n 2; let n'' : ℕ := stepDim n' 3
  let X' := E.X'; let X'' := O.X''; let V'' := O.V''; let W'' := O.W''
  let Z : Set (ProjSpace k (S.n + 1)) := {ch₂.pt ![0, 0, cm]}; let Z' := O.Z'
  let base' : ProjSpace k (n' + 1) → ProjSpace k 4 := S.base ∘ sFst
  let base'' : ProjSpace k (n'' + 1) → ProjSpace k 4 := base' ∘ sFst
  have hbase'' : IsRegularMap X'' univ base'' :=
    isRegularMap_comp (isRegularMap_sFst O.hX''_sub) E.hbase'
  let hp₂ : Fin 3 → MvPolynomial (Fin 3) k :=
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2 - C cm]
  have hhp₂_ne : hp₂ 2 ≠ 0 := fun h0 => by
    have := congrArg (eval (![0, 0, cm + 1] : Fin 3 → k)) h0; simp [hp₂] at this
  have hUgen_succ : ∀ u : Fin 3 → k,
      (eval u (ch₂.den * (MvPolynomial.X 2 - C cm)) ≠ 0 ↔ ∀ l < m + 1, u 2 ≠ cVal l) := fun u => by
    rw [map_mul, ne_eq, mul_eq_zero, not_or, ← ne_eq, ← ne_eq, S.hden₂_iff]
    simp only [map_sub, eval_X, eval_C, sub_ne_zero, cm]
    exact ⟨fun ⟨h1, h2⟩ l hl => (Nat.lt_succ_iff_lt_or_eq.mp hl).elim (h1 l) (fun he => he ▸ h2),
      fun h => ⟨fun l hl => h l (Nat.lt_succ_of_lt hl), h m (Nat.lt_succ_self m)⟩⟩
  have hUline_open : ∀ r, IsRelOpen (univ : Set (ProjSpace k 4)) (Uline r) := fun r => by
    induction r with
    | zero =>
      convert isRelOpen_nonvanish (univ : Set (ProjSpace k 4)) (MvPolynomial.isHomogeneous_X k 2)
        using 1; ext x; simp [Uline]
    | succ r ih =>
      convert isRelOpen_inter ih (isRelOpen_nonvanish univ
        ((MvPolynomial.isHomogeneous_X k 3).sub
          (by rw [← zero_add 1]; exact (isHomogeneous_C _ (cVal r)).mul (MvPolynomial.isHomogeneous_X k 2))))
        using 1
      ext x; simp only [Uline, mem_inter_iff, mem_ofPred_eq, mem_univ, true_and]
      exact ⟨fun ⟨h2, hl⟩ => ⟨⟨h2, fun l hl' => hl l (Nat.lt_succ_of_lt hl')⟩,
        hl r (Nat.lt_succ_self r)⟩,
        fun ⟨⟨h2, hl⟩, hr⟩ => ⟨h2, fun l hl' =>
          (Nat.lt_succ_iff_lt_or_eq.mp hl').elim (hl l) (fun he => he ▸ hr)⟩⟩
  let U₂'L : Set (ProjSpace k (n' + 1)) := X' ∩ base' ⁻¹' Uline (m + 1)
  have hU₂'L_open : IsRelOpen X' U₂'L := E.hbase'.2.1 _ (hUline_open (m + 1))
  have hbase_notH2 : ∀ u : Fin 3 → k, eval u ch₂.den ≠ 0 →
      (S.base (ch₂.pt u) ∈ Uline (m + 1) ↔ u 2 ≠ cm) := fun u hdu => by
    have hpt : S.base (ch₂.pt u) = mkProj ![u 0, u 1, 1, u 2]
        (fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 2)) := S.hbase₂ u hdu
    have hhom : ∀ l, (MvPolynomial.X 3 - C (cVal (k := k) l) * MvPolynomial.X 2 :
        MvPolynomial (Fin 4) k).IsHomogeneous 1 := fun l =>
      (MvPolynomial.isHomogeneous_X k 3).sub
        (by rw [← zero_add 1]; exact (isHomogeneous_C _ (cVal l)).mul (MvPolynomial.isHomogeneous_X k 2))
    simp only [Uline, hpt, mem_ofPred_eq, mem_univ, true_and,
      projVanishes_mkProj_iff (MvPolynomial.isHomogeneous_X k 2),
      projVanishes_mkProj_iff (hhom _), map_sub, map_mul, eval_X, eval_C, Matrix.cons_val,
      mul_one, sub_eq_zero, one_ne_zero, not_false_eq_true]
    have hlt := (S.hden₂_iff u).mp hdu
    exact ⟨fun h => h m (Nat.lt_succ_self m), fun h l hl =>
      (Nat.lt_succ_iff_lt_or_eq.mp hl).elim (hlt l) (fun he => he ▸ h)⟩
  let ch₂' : RatChart X' 3 :=
    extendRatChart ch₂ U₂'L hU₂'L_open 2 hp₂ hhp₂_ne
      (fun u hdu => by
        have hd := left_ne_zero_of_mul (by rwa [map_mul] at hdu)
        have h2ne : eval u (hp₂ 2) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hdu)
        have hc : u 2 ≠ cm := sub_ne_zero.mp (by simpa [hp₂] using h2ne)
        have hy : (fun b => eval u (hp₂ b)) ≠ 0 := fun h0 => h2ne (congrFun h0 2)
        have hseg : mkProj (fun idx : Fin (n' + 1) =>
            let p := finProdFinEquiv.symm idx
            eval u (if p.2 = 2 then ch₂.num p.1 else ch₂.num p.1 * hp₂ p.2) /
              eval u (if p.2 = 2 then ch₂.qden p.1 else ch₂.qden p.1 * hp₂ 2))
            (fun h0 => (one_ne_zero (α := k)) (by
              simpa [ch₂.num_i₀, ch₂.qden_i₀] using congrFun h0 (sIdx ch₂.i₀ 2))) =
            segre (ch₂.pt u) (mkProj (fun b => eval u (hp₂ b)) hy) := by
          refine (mkProj_eq_iff _ _).mpr ⟨eval u (hp₂ 2), h2ne, funext fun idx => ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul, segreVec, RatChart.ptVec]
          split_ifs with h
          · rw [h]; ring
          · rw [map_mul, map_mul]; field_simp [h2ne]
        rw [hseg]
        have hx : (![u 0, u 1, 1, u 2] : Fin 4 → k) ≠ 0 :=
          fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
        have hH : (fun b => eval u (hp₂ b)) = Hvec m ![u 0, u 1, 1, u 2] := by
          ext b; fin_cases b <;> simp [hp₂, Hvec, cm]
        refine ⟨E.hX'_mk (ch₂.hU.1 (ch₂.bwd_pt u hd)) ⟨_, hy⟩ ⟨_, hx⟩ (S.hbase₂ u hd)
          (fun a b => by dsimp only; rw [congrFun hH a, congrFun hH b, mul_comm]), ?_⟩
        rw [mem_preimage]; dsimp only [base', Function.comp]; rw [sFst_segre]
        exact (hbase_notH2 u hd).mpr hc)
      (fun z ⟨hzX', hzg⟩ => by
        have hqU : sFst z ∈ ch₂.U := by
          rw [S.hU₂]; exact ⟨(isRegularMap_sFst E.hX'_sub).1 hzX',
            mem_univ _, hzg.2.1, fun l hl => hzg.2.2 l (Nat.lt_succ_of_lt hl)⟩
        rcases ch₂.fwd_pt _ hqU with ⟨u, hd, hqu⟩
        have hc : u 2 ≠ cm := (hbase_notH2 u hd).mp
          (by rw [mem_preimage] at hzg; dsimp only [base', Function.comp] at hzg; rwa [hqu] at hzg)
        have h2ne : eval u (hp₂ 2) ≠ 0 := by simpa [hp₂] using sub_ne_zero.mpr hc
        have hdu : eval u (ch₂.den * hp₂ 2) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hd h2ne
        have hnZ : sFst z ∉ Z := fun hZ => hc (by
          have : S.base (ch₂.pt u) = basePt m := by rw [← hqu, hZ, E.hbase_qm]
          rw [S.hbase₂ u hd] at this
          rcases (mkProj_eq_iff _ (basePtVec_ne m)).mp this with ⟨s, _, hs⟩
          have hs1 : s = 1 := by simpa [basePtVec] using (congrFun hs 2).symm
          simpa [basePtVec, hs1, cm] using (congrFun hs 3).symm)
        have hz2 := E.hE_uniq z hzX' hnZ; rw [hqu] at hz2
        have hx : (![u 0, u 1, 1, u 2] : Fin 4 → k) ≠ 0 :=
          fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
        have hH : Hvec m ![u 0, u 1, 1, u 2] ≠ 0 :=
          fun h0 => sub_ne_zero.mpr hc (by simpa [Hvec, cm] using congrFun h0 2)
        rw [(E.hφE_eq (ch₂.hU.1 (ch₂.bwd_pt u hd)) ⟨_, hx⟩ (S.hbase₂ u hd) hH).2] at hz2
        refine ⟨u, hdu, hz2.trans ?_⟩
        have hHeq : (fun b => eval u (hp₂ b)) = Hvec m ![u 0, u 1, 1, u 2] := by
          ext b; fin_cases b <;> simp [hp₂, Hvec, cm]
        refine ((mkProj_eq_iff _ _).mpr ⟨eval u (hp₂ 2), h2ne, funext fun idx => ?_⟩).symm
        simp only [Pi.smul_apply, smul_eq_mul, segreVec, RatChart.ptVec, ← congrFun hHeq]
        split_ifs with h
        · rw [h]; ring
        · rw [map_mul, map_mul]; field_simp [h2ne])
  let U₂'' : Set (ProjSpace k (n'' + 1)) := X'' ∩ base'' ⁻¹' Uline (m + 1)
  have hU₂''_open : IsRelOpen X'' U₂'' := hbase''.2.1 _ (hUline_open (m + 1))
  let gp₂ : Fin 4 → MvPolynomial (Fin 3) k :=
    ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2, (MvPolynomial.X 2 - C cm) ^ 2,
      MvPolynomial.X 0 + C cm * MvPolynomial.X 1]
  have hgp₂_ne : gp₂ 2 ≠ 0 := pow_ne_zero 2 hhp₂_ne
  let ch₂'' : RatChart X'' 3 :=
    extendRatChart ch₂' U₂'' hU₂''_open 2 gp₂ hgp₂_ne
      (fun u hdu => by
        rw [map_mul] at hdu
        have hd' := left_ne_zero_of_mul hdu; have hgc := right_ne_zero_of_mul hdu
        have hd'2 : eval u (ch₂.den * hp₂ 2) ≠ 0 := hd'; rw [map_mul] at hd'2
        have hd := left_ne_zero_of_mul hd'2
        have hc : u 2 ≠ cm := sub_ne_zero.mp (by simpa [hp₂] using right_ne_zero_of_mul hd'2)
        rcases extendRatChart_pt_eq_segre ch₂ U₂'L hU₂'L_open 2 hp₂ hhp₂_ne _ _ hd' with ⟨hy, hpt'⟩
        have hw : (fun d => eval u (gp₂ d)) ≠ 0 := fun h0 => hgc (congrFun h0 2)
        have hseg : mkProj (fun idx : Fin (n'' + 1) =>
            let p := finProdFinEquiv.symm idx
            eval u (if p.2 = 2 then ch₂'.num p.1 else ch₂'.num p.1 * gp₂ p.2) /
              eval u (if p.2 = 2 then ch₂'.qden p.1 else ch₂'.qden p.1 * gp₂ 2))
            (fun h0 => (one_ne_zero (α := k)) (by
              simpa [ch₂'.num_i₀, ch₂'.qden_i₀] using congrFun h0 (sIdx ch₂'.i₀ 2))) =
            segre (ch₂'.pt u) (mkProj (fun d => eval u (gp₂ d)) hw) := by
          refine (mkProj_eq_iff _ _).mpr ⟨eval u (gp₂ 2), hgc, funext fun idx => ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul, segreVec, RatChart.ptVec]
          split_ifs with h
          · rw [h]; ring
          · rw [map_mul, map_mul]; field_simp [hgc]
        rw [hseg]
        have hx : (![u 0, u 1, 1, u 2] : Fin 4 → k) ≠ 0 :=
          fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
        have hG : (fun d => eval u (gp₂ d)) =
            Gvec m ![u 0, u 1, 1, u 2] (fun b => eval u (hp₂ b)) := by
          ext d; fin_cases d <;> (simp [gp₂, hp₂, Gvec, cm]; try ring)
        refine ⟨O.hX''_mk (ch₂'.hU.1 (ch₂'.bwd_pt u hd')) ⟨_, hw⟩ _ ⟨_, hy⟩ ⟨_, hx⟩ hpt'
          (ch₂.hU.1 (ch₂.bwd_pt u hd)) (S.hbase₂ u hd)
          (fun d e => by dsimp only; rw [congrFun hG d, congrFun hG e, mul_comm])
          (fun a b => by fin_cases a <;> fin_cases b <;> (simp [gp₂, hp₂]; try ring)), ?_⟩
        rw [mem_preimage]; dsimp only [base'', base', Function.comp]
        rw [sFst_segre, show ch₂'.pt u = _ from hpt', sFst_segre]
        exact (hbase_notH2 u hd).mpr hc)
      (fun p ⟨hpX'', hpg⟩ => by
        rcases ch₂'.fwd_pt _ ⟨(isRegularMap_sFst O.hX''_sub).1 hpX'', hpg⟩ with ⟨u, hd', hzu⟩
        have hd'2 : eval u (ch₂.den * hp₂ 2) ≠ 0 := hd'; rw [map_mul] at hd'2
        have hd := left_ne_zero_of_mul hd'2
        have hc : u 2 ≠ cm := sub_ne_zero.mp (by simpa [hp₂] using right_ne_zero_of_mul hd'2)
        have hgc : eval u (gp₂ 2) ≠ 0 := by simpa [gp₂] using pow_ne_zero 2 (sub_ne_zero.mpr hc)
        have hdu : eval u (ch₂'.den * gp₂ 2) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hd' hgc
        rcases extendRatChart_pt_eq_segre ch₂ U₂'L hU₂'L_open 2 hp₂ hhp₂_ne _ _ hd' with ⟨hy, hpt'⟩
        have hpt'_eq : ch₂'.pt u = segre (ch₂.pt u) (mkProj _ hy) := hpt'
        have hx : (![u 0, u 1, 1, u 2] : Fin 4 → k) ≠ 0 :=
          fun h0 => (one_ne_zero (α := k)) (by simpa using congrFun h0 2)
        have hGeq : (fun d => eval u (gp₂ d)) =
            Gvec m ![u 0, u 1, 1, u 2] (fun b => eval u (hp₂ b)) := by
          ext d; fin_cases d <;> (simp [gp₂, hp₂, Gvec, cm]; try ring)
        have hGne : Gvec m ![u 0, u 1, 1, u 2] (fun b => eval u (hp₂ b)) ≠ 0 :=
          fun h0 => hgc (by rw [congrFun hGeq 2]; exact congrFun h0 2)
        rcases O.hφO_eq (ch₂.hU.1 (ch₂.bwd_pt u hd)) ⟨_, hy⟩ ⟨_, hx⟩
          (hpt'_eq ▸ ch₂'.hU.1 (ch₂'.bwd_pt u hd')) (S.hbase₂ u hd) hGne with ⟨_, hφeq⟩
        have hp2 := O.hO_uniq p hpX'' (by rwa [hzu, hpt'_eq])
        rw [hzu, hpt'_eq, hφeq, ← hpt'_eq] at hp2
        refine ⟨u, hdu, hp2.trans ?_⟩
        refine ((mkProj_eq_iff _ _).mpr ⟨eval u (gp₂ 2), hgc, funext fun idx => ?_⟩).symm
        simp only [Pi.smul_apply, smul_eq_mul, segreVec, RatChart.ptVec, ← congrFun hGeq]
        split_ifs with h
        · rw [h]; ring
        · rw [map_mul, map_mul]; field_simp [hgc])
  have hU₂''_fst : ∀ p ∈ U₂'',
      sFst p ∉ Z' ∧ sFst (sFst p) ∉ Z ∧ sFst (sFst p) ∈ ch₂.U := fun p ⟨hpX'', hpg⟩ => by
    have hnot_bm : base'' p ≠ basePt m :=
      (mem_Ugen.mp (Uline_subset_Ugen (m + 1) hpg)).2 m (Nat.lt_succ_self m)
    have hnZ : sFst (sFst p) ∉ Z := fun h => hnot_bm (by
      change S.base (sFst (sFst p)) = _; rw [h, E.hbase_qm])
    have hnZ' : sFst p ∉ Z' := fun hZ' => by
      dsimp only [Z'] at hZ'; rw [O.hZ'_def] at hZ'
      rcases hZ' with ⟨_, hzy, _⟩; exact hnZ (by rw [hzy, sFst_segre]; rfl)
    have hqX : sFst (sFst p) ∈ S.X :=
      (isRegularMap_sFst E.hX'_sub).1 ((isRegularMap_sFst O.hX''_sub).1 hpX'')
    exact ⟨hnZ', hnZ, S.hU₂.symm ▸ ⟨hqX,
      mem_univ _, hpg.2.1, fun l hl => hpg.2.2 l (Nat.lt_succ_of_lt hl)⟩⟩
  have hfst2 : IsRegularMap X'' S.X (sFst ∘ sFst) :=
    isRegularMap_comp (isRegularMap_sFst O.hX''_sub) (isRegularMap_sFst E.hX'_sub)
  let D₂'' : DivChart X'' V'' W'' base'' (m + 1) :=
    { ch := ch₂''
      v := (S.D S.α₂).v ∘ (sFst ∘ sFst)
      w := (S.D S.α₂).w ∘ (sFst ∘ sFst)
      er := fun _ => 1
      reg_v := isRegularOn_comp hfst2 ch₂.hU (S.D S.α₂).reg_v hU₂''_open fun p hp => (hU₂''_fst p hp).2.2
      reg_w := isRegularOn_comp hfst2 ch₂.hU (S.D S.α₂).reg_w hU₂''_open fun p hp => (hU₂''_fst p hp).2.2
      v_zero := fun p hp => by
        rcases hU₂''_fst p hp with ⟨hnZ', hnZ, hqU⟩
        exact (O.hV''away p hp.1 hnZ').trans
          ((E.hV'away _ ((isRegularMap_sFst O.hX''_sub).1 hp.1) hnZ).trans
            ((S.D S.α₂).v_zero _ hqU))
      w_zero := fun p hp => by
        rcases hU₂''_fst p hp with ⟨hnZ', hnZ, hqU⟩
        exact (O.hW''away p hp.1 hnZ').trans
          ((E.hW'away _ ((isRegularMap_sFst O.hX''_sub).1 hp.1) hnZ).trans
            ((S.D S.α₂).w_zero _ hqU))
      reg_er := isRegularOn_const X'' _
        (by convert hU₂''_open using 1; ext p; simp only [U₂'', mem_inter_iff, mem_preimage]
            exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, Uline_subset_Ugen (m + 1) h.2⟩⟩) 1
      er_ne := fun _ _ => one_ne_zero
      fac_eq := fun p ⟨hp, hpg⟩ => by
        have hqU := (hU₂''_fst p hp).2.2
        rcases (S.D S.α₂).fac_eq _ ⟨hqU, Ugen_anti (Nat.le_succ m) hpg⟩ with ⟨hf2, hg2⟩
        rw [S.her₂ _ hqU] at hf2 hg2; exact ⟨hf2, hg2⟩ }
  refine ⟨D₂'', rfl, by change sIdx (sIdx ch₂.i₀ 2) 2 = _; rw [S.hi₀₂],
    funext fun l => by change sIdx (sIdx (ch₂.free l) 2) 2 = _; rw [S.hfree₂]; fin_cases l <;> rfl,
    fun u => ?_, fun u hdu => ?_, rfl, rfl, fun _ _ => rfl⟩
  · change eval u (ch₂.den * hp₂ 2 * gp₂ 2) ≠ 0 ↔ _
    rw [← hUgen_succ u]
    simp only [hp₂, gp₂, v3_2', v4_2', map_mul, pow_two, ne_eq, mul_eq_zero]; tauto
  · have hd' : eval u ch₂'.den ≠ 0 := left_ne_zero_of_mul
      (by rw [← map_mul]; exact (hdu : eval u (ch₂'.den * gp₂ 2) ≠ 0))
    have hd : eval u ch₂.den ≠ 0 := left_ne_zero_of_mul
      (by rw [← map_mul]; exact (hd' : eval u (ch₂.den * hp₂ 2) ≠ 0))
    rcases extendRatChart_pt_eq_segre ch₂' U₂'' hU₂''_open 2 gp₂ hgp₂_ne _ _ hdu with ⟨_, hp2⟩
    rcases extendRatChart_pt_eq_segre ch₂ U₂'L hU₂'L_open 2 hp₂ hhp₂_ne _ _ hd' with ⟨_, hp1⟩
    exact ⟨hd, by rw [show ch₂''.pt u = _ from hp2, sFst_segre,
      show ch₂'.pt u = _ from hp1, sFst_segre]⟩

noncomputable def twoStep (m : ℕ) (S : EvenState k m) : TwoStepOut S := by
  classical
  let E : EvenStepOut S := evenStep m S
  let O : OddBlowupOut S E := oddBlowup m S E
  let C0 : OddCenterOut S E O := oddCenterCharts m S E O
  let cm : k := cVal m
  let ch₂ : RatChart S.X 3 := (S.D S.α₂).ch
  let um : Fin 3 → k := ![0, 0, cm]; have hd_um := E.hd_um
  let qm : ProjSpace k (S.n + 1) := ch₂.pt um
  have hqmU₂ : qm ∈ ch₂.U := ch₂.bwd_pt um hd_um
  have hbase_qm := E.hbase_qm; have heq_qm := E.heq_qm
  let Z : Set (ProjSpace k (S.n + 1)) := {qm}
  let n' : ℕ := stepDim S.n 2; let X' := E.X'
  have hX'_sub := E.hX'_sub; have hX'_mk := @E.hX'_mk; have hE_uniq := E.hE_uniq
  let V' := E.V'; let W' := E.W'
  let base' : ProjSpace k (n' + 1) → ProjSpace k 4 := S.base ∘ sFst
  have hbase' := E.hbase'; have hch₂_num := E.hch₂_num
  let σA := σAP cm; let ηA := ηAP (k := k); let erA := erAP cm
  let DCA := E.DCA; let chCA : Fin 3 → RatChart X' 3 := fun b => (DCA b).ch
  let UCA : Fin 3 → Set (ProjSpace k (n' + 1)) := fun b => (chCA b).U
  have hchCA_pt := E.hchCA_pt; have hCA_er_rel := E.hCA_er_rel
  let ι' : Type := Fin 3 ⊕ E.ιEA
  let D' : ι' → DivChart X' V' W' base' (m + 1) := Sum.elim DCA E.DEA
  have hEA_notZ := E.hEA_notZ; have hcov' := E.hcov'; have hcompat' := E.hcompat'
  let α₁' := E.α₁'; have hden₁' := E.hden₁'; have hfst_α₁' := E.hfst_α₁'
  let Z' := O.Z'; have hZ'X' := O.hZ'X'
  let n'' : ℕ := stepDim n' 3
  have hn'' : 3 ≤ n'' := by have := S.hn; dsimp only [n'', n', stepDim]; omega
  let X'' := O.X''; have hX''_sub := O.hX''_sub; have hX''_mk := @O.hX''_mk
  have hX''_rel := @O.hX''_rel; have hX''c := O.hX''c; have hX''i := O.hX''i
  have hZ'_iff := @O.hZ'_iff
  let FO : Fin (S.K + 1) → Fin 4 → MvPolynomial (Fin (n' + 1)) k := fun β =>
    Glin m (fun c b => MvPolynomial.X (sIdx (S.bIdx c β) b))
  have hFO_hom : ∀ β d, (FO β d).IsHomogeneous 1 := fun β =>
    isHomogeneous_Glin m fun _ _ => MvPolynomial.isHomogeneous_X k _
  have hFO_eval : ∀ (β : Fin (S.K + 1)) (v : NonzeroVec k (S.n + 1)) (y : NonzeroVec k 3)
      (x : NonzeroVec k 4) (aux : NonzeroVec k (S.K + 1)),
      (∀ c γ, v.1 (S.bIdx c γ) = x.1 c * aux.1 γ) →
      (fun d => eval (segreVec v.1 y.1) (FO β d)) = aux.1 β • Gvec m x.1 y.1 :=
    fun β v y x aux hvx => funext fun d =>
      eval_Glin m _ (fun c b => by
        simpa only [eval_X, segreVec, sIdx, Equiv.symm_apply_apply] using
          (show v.1 (S.bIdx c β) * y.1 b = aux.1 β * x.1 c * y.1 b by rw [hvx c β]; ring)) d
  have hFO_φ := @O.hFO_φ; have hO_graph := O.hO_graph; have hO_uniq := O.hO_uniq
  let V'' := O.V''; let W'' := O.W''
  have hV''away := O.hV''away; have hW''away := O.hW''away
  let base'' : ProjSpace k (n'' + 1) → ProjSpace k 4 := base' ∘ sFst
  have hbase'' : IsRegularMap X'' univ base'' :=
    isRegularMap_comp (isRegularMap_sFst hX''_sub) hbase'
  let yb := ybP; let wc := wcP; let σB := σBP cm; let ωB := ωBP cm
  let bFac := bFacP cm; let erB := erBP cm
  let DCB := C0.DCB; let chCB : Fin 4 → RatChart X'' 3 := fun d => (DCB d).ch
  let UCB : Fin 4 → Set (ProjSpace k (n'' + 1)) := fun d => (chCB d).U
  have hUCB_open : ∀ d, IsRelOpen X'' (UCB d) := fun d => (chCB d).hU
  have hchCB_pt := C0.hchCB_pt
  -- Odd away `DivChart`s `DOA` extending `D'` across `X' \ Z'`
  let ιOA : Type :=
    {t : ι' × Fin (S.K + 1) × Fin 4 // awayPoly (D' t.1).ch (FO t.2.1) t.2.2 ≠ 0}
  let chOA : ιOA → RatChart X'' 3 := fun t =>
    awayRatChart hX''_sub hO_graph hO_uniq (D' t.1.1).ch (FO t.1.2.1)
      (hFO_hom t.1.2.1) (hFO_φ t.1.2.1) t.1.2.2 t.2
  have hOA_notZ : ∀ (t : ιOA) p, p ∈ (chOA t).U → sFst p ∉ Z' := fun _ _ hp =>
    awayRatChart_notZ hX''_sub hO_graph hO_uniq _ _ _ _ _ _ hp
  let DOA : ιOA → DivChart X'' V'' W'' base'' (m + 1) := fun t =>
    liftDivChart hX''_sub hbase' (D' t.1.1) (chOA t)
      (fun _ hp => hp.1.2)
      (fun p hp => (hV''away p hp.1.1 (hOA_notZ t p hp)).symm)
      (fun p hp => (hW''away p hp.1.1 (hOA_notZ t p hp)).symm)
      le_rfl
  let G2 : GenChartOut S E O := mkGenChart m S E O
  let D₂'' : DivChart X'' V'' W'' base'' (m + 1) := G2.D₂''
  -- Complete atlas `(Unit ⊕ Fin 4) ⊕ ιOA` on `X''` + pairwise `TransCompat`.
  let ι'' : Type := Unit ⊕ (Fin 4 ⊕ ιOA)
  let D'' : ι'' → DivChart X'' V'' W'' base'' (m + 1) :=
    Sum.elim (fun _ => D₂'') (Sum.elim DCB DOA)
  have hcov'' : ∀ p ∈ X'', ∃ α'' : ι'', p ∈ (D'' α'').ch.U := fun p hp => by
    by_cases hpZ' : sFst p ∈ Z'
    · rcases hX''_sub hp with ⟨z, _, wr, hpeq⟩; rcases exists_rep wr with ⟨w, rfl⟩
      have hfz : z = sFst p := by rw [hpeq, sFst_segre]
      rw [← hfz] at hpZ'; dsimp only [Z'] at hpZ'; rw [O.hZ'_def] at hpZ'
      rcases hpZ' with ⟨y, hzy, hlin⟩
      have hqmX : qm ∈ S.X := ch₂.hU.1 hqmU₂
      have hzX0 : z ∈ X' := hzy ▸ hZ'X' (O.hZ'_def.symm ▸ ⟨y, rfl, hlin⟩)
      have hrW := (hX''_rel hqmX y ⟨_, basePtVec_ne m⟩ w (hzy ▸ hpeq ▸ hp) hbase_qm).2
      have hvm2 : ch₂.ptVec um (S.ix 2) = 1 := by
        dsimp only [RatChart.ptVec]; rw [hch₂_num.1, hch₂_num.2.1]; simp
      by_cases hy1 : y.1 1 ≠ 0
      · have hzU1 : z ∈ UCA 1 := (E.hchCA_U 1).symm.subset
          ⟨⟨hzX0, by simpa [hzy, sFst_segre] using hqmU₂⟩, hzX0, fun h => by
            have h0 := (projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _)
              (ch₂.ptVec_ne um) y.2).mp (hzy ▸ h)
            simp [segreVec, sIdx, hvm2, hy1] at h0⟩
        have hw13 : w.1 1 ≠ 0 ∨ w.1 3 ≠ 0 := by
          by_contra hn; push Not at hn; refine w.2 (funext fun e => ?_)
          fin_cases e
          · exact (mul_eq_zero.mp (by simpa [hn.1] using hrW 0 1)).resolve_right (pow_ne_zero 2 hy1)
          · exact hn.1
          · exact (mul_eq_zero.mp (by simpa [hn.1] using hrW 2 1)).resolve_right (pow_ne_zero 2 hy1)
          · exact hn.2
        rcases hw13 with hw1 | hw3
        · exact ⟨Sum.inr (Sum.inl 0), (C0.hUCB 0).symm.subset ⟨⟨hp,
            by rw [mem_preimage, ← hfz]; exact hzU1⟩, hp, fun h => by
            have h0 := (projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _)
              (segreVec_ne_zero (ch₂.ptVec_ne um) y.2) w.2).mp (by rwa [hpeq, hzy] at h)
            simp [segreVec, sIdx, ybP, wcP, hvm2, hy1, hw1] at h0⟩⟩
        · exact ⟨Sum.inr (Sum.inl 1), (C0.hUCB 1).symm.subset ⟨⟨hp,
            by rw [mem_preimage, ← hfz]; exact hzU1⟩, hp, fun h => by
            have h0 := (projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _)
              (segreVec_ne_zero (ch₂.ptVec_ne um) y.2) w.2).mp (by rwa [hpeq, hzy] at h)
            simp [segreVec, sIdx, ybP, wcP, hvm2, hy1, hw3] at h0⟩⟩
      · push Not at hy1
        have hy0 : y.1 0 = 0 := by simpa [hy1] using hlin
        have hy2 : y.1 2 ≠ 0 := fun h2 => y.2 (by ext c; fin_cases c <;> simp [hy0, hy1, h2])
        have hzU2 : z ∈ UCA 2 := (E.hchCA_U 2).symm.subset
          ⟨⟨hzX0, by simpa [hzy, sFst_segre] using hqmU₂⟩, hzX0, fun h => by
            have h0 := (projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _)
              (ch₂.ptVec_ne um) y.2).mp (hzy ▸ h)
            simp [segreVec, sIdx, hvm2, hy2] at h0⟩
        have hw23 : w.1 2 ≠ 0 ∨ w.1 3 ≠ 0 := by
          by_contra hn; push Not at hn; refine w.2 (funext fun e => ?_)
          fin_cases e
          · exact (mul_eq_zero.mp (by simpa [hn.1] using hrW 0 2)).resolve_right (pow_ne_zero 2 hy2)
          · exact (mul_eq_zero.mp (by simpa [hn.1] using hrW 1 2)).resolve_right (pow_ne_zero 2 hy2)
          · exact hn.1
          · exact hn.2
        rcases hw23 with hw2 | hw3
        · exact ⟨Sum.inr (Sum.inl 2), (C0.hUCB 2).symm.subset ⟨⟨hp,
            by rw [mem_preimage, ← hfz]; exact hzU2⟩, hp, fun h => by
            have h0 := (projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _)
              (segreVec_ne_zero (ch₂.ptVec_ne um) y.2) w.2).mp (by rwa [hpeq, hzy] at h)
            simp [segreVec, sIdx, ybP, wcP, hvm2, hy2, hw2] at h0⟩⟩
        · exact ⟨Sum.inr (Sum.inl 3), (C0.hUCB 3).symm.subset ⟨⟨hp,
            by rw [mem_preimage, ← hfz]; exact hzU2⟩, hp, fun h => by
            have h0 := (projVanishes_sSegre (MvPolynomial.isHomogeneous_X k _)
              (segreVec_ne_zero (ch₂.ptVec_ne um) y.2) w.2).mp (by rwa [hpeq, hzy] at h)
            simp [segreVec, sIdx, ybP, wcP, hvm2, hy2, hw3] at h0⟩⟩
    · rcases hX''_sub hp with ⟨z, hzX', _, hpeq⟩
      have hfz : sFst p = z := by rw [hpeq, sFst_segre]
      rcases hcov' z hzX' with ⟨α', hα'⟩
      rcases hX'_sub hzX' with ⟨q, hq, yr, hzeq⟩
      rcases exists_rep q with ⟨v, rfl⟩; rcases exists_rep yr with ⟨y, rfl⟩
      rcases S.hbase_bIdx v hq with ⟨x, aux, hbx, hvx⟩
      rcases Function.ne_iff.mp aux.2 with ⟨β, hβ⟩
      have hG : Gvec m x.1 y.1 ≠ 0 :=
        mt (hZ'_iff hq y x (hzeq ▸ hzX') hbx).mpr (hzeq ▸ hfz ▸ hpZ')
      rcases Function.ne_iff.mp hG with ⟨d, hd⟩
      let uz : NonzeroVec k (n' + 1) := ⟨segreVec v.1 y.1, segreVec_ne_zero v.2 y.2⟩
      rcases awayRatChart_mem hX''_sub hO_graph hO_uniq (D' α').ch (FO β) (hFO_hom β) (hFO_φ β) d
        (v := uz) hp (hfz.symm ▸ hα') (hfz.trans hzeq) (by
          dsimp only [uz]; rw [congrFun (hFO_eval β v y x aux hvx) d]
          exact mul_ne_zero hβ hd) with ⟨hhp, hmem⟩
      exact ⟨Sum.inr (Sum.inr ⟨(α', β, d), hhp⟩), hmem⟩
  have hCB_CB : ∀ d₁ d₂ : Fin 4, TransCompat X'' base'' (m + 1) (DCB d₁) (DCB d₂) :=
    oddCB_CB S E O C0
  have hCB_OA : ∀ (d : Fin 4) (t : ιOA),
      TransCompat X'' base'' (m + 1) (DCB d) (DOA t) ∧
      TransCompat X'' base'' (m + 1) (DOA t) (DCB d) :=
    fun d t => oddCB_OA S E O C0 d t.1.1 t.1.2.1 t.1.2.2 t.2
  have hcompat'' : ∀ α'' β'' : ι'', TransCompat X'' base'' (m + 1) (D'' α'') (D'' β'') :=
    fun α'' β'' => by
      rcases α'' with _ | (d₁ | t₁)
      · exact transCompat_of_subset_Ugen fun _ hp => Uline_subset_Ugen (m + 1) hp.1.2
      · rcases β'' with _ | (d₂ | t₂)
        · exact transCompat_of_subset_Ugen fun _ hp => Uline_subset_Ugen (m + 1) hp.2.2
        · exact hCB_CB d₁ d₂
        · exact (hCB_OA d₁ t₂).1
      · rcases β'' with _ | (d₂ | t₂)
        · exact transCompat_of_subset_Ugen fun _ hp => Uline_subset_Ugen (m + 1) hp.2.2
        · exact (hCB_OA d₂ t₁).2
        · exact liftTransCompat hX''_sub hbase' (hcompat' t₁.1.1 t₂.1.1)
            (chOA t₁) (chOA t₂) (fun _ hp => hp.1.2) (fun _ hp => hp.1.2)
            (fun p hp => (hV''away p hp.1.1 (hOA_notZ t₁ p hp)).symm)
            (fun p hp => (hW''away p hp.1.1 (hOA_notZ t₁ p hp)).symm)
            (fun p hp => (hV''away p hp.1.1 (hOA_notZ t₂ p hp)).symm)
            (fun p hp => (hW''away p hp.1.1 (hOA_notZ t₂ p hp)).symm) le_rfl
  -- `K'', bIdx'', ix'', α₁'', α₂''` for `EvenState k (m + 1)`.
  let K'' : ℕ := stepDim (stepDim S.K 2) 3
  let bIdx'' : Fin 4 → Fin (K'' + 1) → Fin (n'' + 1) := fun c γ =>
    let p1 := finProdFinEquiv.symm γ
    let p0 := finProdFinEquiv.symm p1.1
    sIdx (sIdx (S.bIdx c p0.1) p0.2) p1.2
  have hbase_bIdx'' : ∀ v : NonzeroVec k (n'' + 1), mkProj v.1 v.2 ∈ X'' →
      ∃ (x : NonzeroVec k 4) (aux : NonzeroVec k (K'' + 1)),
        base'' (mkProj v.1 v.2) = mkProj x.1 x.2 ∧
        ∀ c γ, v.1 (bIdx'' c γ) = x.1 c * aux.1 γ := fun v hv => by
    rcases hX''_sub hv with ⟨z, hzX', wr, hpeq⟩
    rcases hX'_sub hzX' with ⟨q, hq, yr, hzeq⟩
    rcases exists_rep q with ⟨vq, rfl⟩; rcases exists_rep yr with ⟨y, rfl⟩
    rcases exists_rep wr with ⟨w, rfl⟩
    rcases S.hbase_bIdx vq hq with ⟨x, aux, hbx, hvx⟩
    rcases (mkProj_eq_iff (segreVec_ne_zero (segreVec_ne_zero vq.2 y.2) w.2) v.2).mp
      (hzeq ▸ hpeq).symm with ⟨s, hs, hsv⟩
    let aux'' : Fin (K'' + 1) → k :=
      s • segreVec (segreVec aux.1 y.1) w.1
    have haux'' : aux'' ≠ 0 :=
      smul_ne_zero hs (segreVec_ne_zero (segreVec_ne_zero aux.2 y.2) w.2)
    refine ⟨x, ⟨aux'', haux''⟩, ?_, fun c γ => ?_⟩
    · change S.base (sFst (sFst _)) = _
      rwa [hpeq, sFst_segre, hzeq, sFst_segre]
    · simp only [hsv, bIdx'', aux'', Pi.smul_apply, smul_eq_mul, segreVec, sIdx,
        finProdFinEquiv.symm_apply_apply, hvx]; ring
  let ix'' : Fin 4 → Fin (n'' + 1) := fun c => sIdx (sIdx (S.ix c) 2) 2
  have hix''_inj : Function.Injective ix'' :=
    fun _ _ h => S.ix_inj (sIdx_inj (sIdx_inj h).1).1
  -- `α₁''` on `X''` (at `base = [0 : 1 : 0 : 0]`, `y = [0 : 1 : 0]`, `Gvec m = .[0, 1, 0, 0]`, `d = 1`)
  have hα₁''_ex : ∃ β₁ : Fin (S.K + 1),
      eval (0 : Fin 3 → k) (awayPoly (D' α₁').ch (FO β₁) 1) ≠ 0 := by
    have hdu0 := hden₁'
    rcases E.hα₁'_pt0 with ⟨y0, hy01, hpeq⟩
    rcases S.hbase_bIdx ⟨(S.D S.α₁).ch.ptVec 0, (S.D S.α₁).ch.ptVec_ne 0⟩
      ((S.D S.α₁).ch.hU.1 ((S.D S.α₁).ch.bwd_pt 0 S.hden₁)) with ⟨x1, aux1, hbx1, hvx1⟩
    rcases Function.ne_iff.mp aux1.2 with ⟨β₁, hβ₁⟩
    refine ⟨β₁, ?_⟩
    rw [eval_awayPoly (D' α₁').ch (hFO_hom β₁) hdu0 1]
    have hqp : (∏ j, eval (0 : Fin 3 → k) ((D' α₁').ch.qden j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => (D' α₁').ch.qden_ne j 0 hdu0
    refine mul_ne_zero hqp ?_
    rcases (mkProj_eq_iff (segreVec_ne_zero ((S.D S.α₁).ch.ptVec_ne 0) y0.2)
      ((D' α₁').ch.ptVec_ne 0)).mp hpeq.symm with ⟨s, hs, hsv⟩
    rw [hsv, eval_smul_of_isHomogeneous (hFO_hom β₁ 1), pow_one,
      congrFun (hFO_eval β₁ ⟨_, (S.D S.α₁).ch.ptVec_ne 0⟩ y0 x1 aux1 hvx1) 1]
    rcases (mkProj_eq_iff _ x1.2).mp ((S.hbase₁ 0 S.hden₁).symm.trans hbx1) with ⟨cx, hcx, hcx1⟩
    have hx11 : x1.1 1 ≠ 0 := by rw [hcx1]; simpa using hcx
    exact mul_ne_zero hs (mul_ne_zero hβ₁ (by simpa [Gvec] using mul_ne_zero hx11 hy01))
  let β₁O : Fin (S.K + 1) := Classical.choose hα₁''_ex
  have hβ₁O : eval (0 : Fin 3 → k) (awayPoly (D' α₁').ch (FO β₁O) 1) ≠ 0 :=
    Classical.choose_spec hα₁''_ex
  let t₁O : ιOA := ⟨(α₁', β₁O, 1), fun h => hβ₁O (by rw [h, map_zero])⟩
  let α₁'' : ι'' := Sum.inr (Sum.inr t₁O)
  have hden₁'' : eval (0 : Fin 3 → k) (D'' α₁'').ch.den ≠ 0 := by
    change eval 0 ((D' α₁').ch.den * awayPoly (D' α₁').ch (FO β₁O) 1) ≠ 0
    rw [map_mul]; exact mul_ne_zero hden₁' hβ₁O
  have hfst_α₁'' : ∀ u : Fin 3 → k, eval u (D'' α₁'').ch.den ≠ 0 →
      eval u (D' α₁').ch.den ≠ 0 ∧ sFst ((D'' α₁'').ch.pt u) = (D' α₁').ch.pt u := fun u hdu => by
    have hdu' : eval u ((D' α₁').ch.den * awayPoly (D' α₁').ch (FO β₁O) 1) ≠ 0 := hdu
    have hd1 : eval u (D' α₁').ch.den ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hdu')
    have hfst : sFst ((chOA t₁O).pt u) = (D' α₁').ch.pt u := by
      dsimp only [chOA, awayRatChart, t₁O]
      rcases extendRatChart_pt_eq_segre (D' α₁').ch _ _ 1 (awayPoly (D' α₁').ch (FO β₁O))
        _ _ _ hdu' with ⟨_, hpt⟩
      rw [hpt, sFst_segre]
    exact ⟨hd1, hfst⟩
  let Snext : EvenState k (m + 1) :=
    { n := n'', hn := hn'', X := X'', V := V'', W := W'', base := base'',
      K := K'', bIdx := bIdx'', ix := ix'', ix_inj := hix''_inj,
      hXc := hX''c, hXi := hX''i, hbase := hbase'', hbase_bIdx := hbase_bIdx'',
      hVc := O.hV''c, hVi := O.hV''i, hVX := O.hV''X'',
      hWc := O.hW''c, hWi := O.hW''i, hWX := O.hW''X'',
      ι := ι'', D := D'', hcov := hcov'', hcompat := hcompat'',
      α₁ := α₁'', hden₁ := hden₁'',
      hbase₁ := fun u hdu => by
        rcases hfst_α₁'' u hdu with ⟨hd1, hf⟩; rcases hfst_α₁' u hd1 with ⟨hd0, hf0⟩
        change S.base (sFst (sFst _)) = _; rw [hf, hf0]; exact S.hbase₁ u hd0,
      hv₁ := fun u hdu => by
        rcases hfst_α₁'' u hdu with ⟨hd1, hf⟩
        change (D' α₁').v (sFst _) = _; rw [hf]; exact E.hv₁' u hd1,
      hw₁ := fun u hdu => by
        rcases hfst_α₁'' u hdu with ⟨hd1, hf⟩
        change (D' α₁').w (sFst _) = _; rw [hf]; exact E.hw₁' u hd1,
      α₂ := Sum.inl (),
      hU₂ := G2.hU,
      hi₀₂ := G2.hi₀,
      hfree₂ := G2.hfree,
      hden₂_iff := G2.hden_iff,
      hbase₂ := fun u hdu => by
        rcases G2.hfst u hdu with ⟨hd, hf⟩
        change S.base (sFst (sFst (G2.D₂''.ch.pt u))) = _; rw [hf]; exact S.hbase₂ u hd,
      hv₂ := fun u hdu => by
        rcases G2.hfst u hdu with ⟨hd, hf⟩
        change G2.D₂''.v (G2.D₂''.ch.pt u) = _; rw [G2.hv]; dsimp only [Function.comp]
        rw [hf]; exact S.hv₂ u hd,
      hw₂ := fun u hdu => by
        rcases G2.hfst u hdu with ⟨hd, hf⟩
        change G2.D₂''.w (G2.D₂''.ch.pt u) = _; rw [G2.hw]; dsimp only [Function.comp]
        rw [hf]; exact S.hw₂ u hd,
      her₂ := G2.her,
      hsep := O.hsep'' }
  exact ⟨Z, E.hZX, E.hZs, X', V', Z', E.hX's, evenStep_isBlowup S E, E.hpt1, E.hV',
    O.hZ'X', O.hZ'V', O.hZ's, Snext, rfl, oddBlowup_isBlowup S E O, O.hpt2⟩

end TwoStep

/-! ### Section 6: Assembly of the infinite blow-up sequence and disproof of `main` -/

section FinalDisproof

variable {k : Type*} [Field k] [CharZero k]

noncomputable def evenTower : ∀ m : ℕ, EvenState k m
  | 0 => evenStateZero
  | m + 1 => (twoStep m (evenTower m)).next

noncomputable def stepAt (m : ℕ) : TwoStepOut (evenTower (k := k) m) :=
  twoStep m (evenTower m)

lemma evenTower_n_succ (m : ℕ) :
    (evenTower (k := k) (m + 1)).n = stepDim (stepDim (evenTower (k := k) m).n 2) 3 := by
  simpa [evenTower, stepAt] using (stepAt (k := k) m).hn_next

/-- Fully polymorphic 2-step tower packaging (opaque predicates `SM, BL, PT, PD, UNM`). -/
lemma exists_from_poly {T : ℕ → Type*}
    (sF : ∀ {a b}, T (stepDim a b + 1) → T (a + 1))
    (SM : ∀ {a}, Set (T (a + 1)) → ℕ → Prop)
    (BL : ∀ {a b}, Set (T (a + 1)) → Set (T (a + 1)) → Set (T (b + 1)) → (T (b + 1) → T (a + 1)) → Prop)
    (PT : ∀ {a b}, Set (T (a + 1)) → Set (T (b + 1)) → (T (b + 1) → T (a + 1)) → Set (T (a + 1)) → Set (T (b + 1)) → Prop)
    (PD : ∀ {a}, Set (T (a + 1)) → Set (T (a + 1)) → Prop)
    (UNM : ∀ {a} (X V : Set (T (a + 1))), PD X V → Prop)
    (en : ℕ → ℕ)
    (EX EV EZ : ∀ m, Set (T (en m + 1)))
    (OX OV OZ : ∀ m, Set (T (stepDim (en m) 2 + 1)))
    (hen : ∀ m, en (m + 1) = stepDim (stepDim (en m) 2) 3)
    (hEX : ∀ m, SM (EX m) 3) (hOX : ∀ m, SM (OX m) 3)
    (hEZ : ∀ m, SM (EZ m) 0 ∧ EZ m ⊆ EX m)
    (hOZ : ∀ m, SM (OZ m) 1 ∧ OZ m ⊆ OX m ∧ OZ m ⊆ OV m)
    (hblE : ∀ m, BL (EX m) (EZ m) (OX m) sF ∧ PT (EZ m) (OX m) sF (EV m) (OV m))
    (hblO : ∀ m, BL (OX m) (OZ m) (hen m ▸ EX (m + 1)) sF ∧
      PT (OZ m) (hen m ▸ EX (m + 1)) sF (OV m) (hen m ▸ EV (m + 1)))
    (hEV : ∀ m, ∃ hv : PD (EX m) (EV m), ¬ UNM (EX m) (EV m) hv)
    (hOV : ∀ m, ∃ hv : PD (OX m) (OV m), ¬ UNM (OX m) (OV m) hv) :
    ∃ (n : ℕ → ℕ) (M Z : ∀ i, Set (T (n i + 1))) (dZ : ℕ → ℕ)
      (π : ∀ i, T (n (i + 1) + 1) → T (n i + 1))
      (V : ∀ i, Set (T (n i + 1))) (hV : ∀ i, PD (M i) (V i)),
      (∀ i, SM (M i) 3) ∧
      (∀ i, SM (Z i) (dZ i) ∧ Z i ⊆ M i ∧ dZ i + 2 ≤ 3) ∧
      (∀ i, BL (M i) (Z i) (M (i + 1)) (π i)) ∧
      (∀ i, PT (Z i) (M (i + 1)) (π i) (V i) (V (i + 1))) ∧
      {i : ℕ | Z i ⊆ V i ∧ dZ i + 2 = 3}.Infinite ∧
      (∀ i, ¬ UNM (M i) (V i) (hV i)) := by
  let n : ℕ → ℕ := fun i => if i % 2 = 0 then en (i / 2) else stepDim (en (i / 2)) 2
  let dZ : ℕ → ℕ := fun i => if i % 2 = 0 then 0 else 1
  have hn0 : ∀ i, i % 2 = 0 → en (i / 2) = n i := fun i h => (if_pos h).symm
  have hn1 : ∀ i, i % 2 ≠ 0 → stepDim (en (i / 2)) 2 = n i := fun i h => (if_neg h).symm
  let M : ∀ i, Set (T (n i + 1)) := fun i =>
    if h : i % 2 = 0 then hn0 i h ▸ EX (i / 2) else hn1 i h ▸ OX (i / 2)
  let V : ∀ i, Set (T (n i + 1)) := fun i =>
    if h : i % 2 = 0 then hn0 i h ▸ EV (i / 2) else hn1 i h ▸ OV (i / 2)
  let Z : ∀ i, Set (T (n i + 1)) := fun i =>
    if h : i % 2 = 0 then hn0 i h ▸ EZ (i / 2) else hn1 i h ▸ OZ (i / 2)
  have hcast_bl : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
      {X0 Z0 V0 : Set (T (a₁ + 1))} {X1 V1 : Set (T (b₁ + 1))} {p : T (b₁ + 1) → T (a₁ + 1)},
      BL X0 Z0 X1 p → PT Z0 X1 p V0 V1 →
      BL (ha ▸ X0) (ha ▸ Z0) (hb ▸ X1) (fun z => ha ▸ p (hb.symm ▸ z)) ∧
      PT (ha ▸ Z0) (hb ▸ X1) (fun z => ha ▸ p (hb.symm ▸ z)) (ha ▸ V0) (hb ▸ V1) := by
    rintro _ _ _ _ rfl rfl _ _ _ _ _ _ h1 h2; exact ⟨h1, h2⟩
  have hcast_sm : ∀ {a₁ a₂ d : ℕ} (ha : a₁ = a₂) {X0 : Set (T (a₁ + 1))},
      SM X0 d → SM (ha ▸ X0) d := by rintro _ _ _ rfl _ h; exact h
  have hcast_sub : ∀ {a₁ a₂ : ℕ} (ha : a₁ = a₂) {A B : Set (T (a₁ + 1))},
      A ⊆ B → (ha ▸ A : Set (T (a₂ + 1))) ⊆ (ha ▸ B) := by rintro _ _ rfl _ _ h; exact h
  have hcast_unm : ∀ {a₁ a₂ : ℕ} (ha : a₁ = a₂) {X0 V0 : Set (T (a₁ + 1))},
      (∃ hv : PD X0 V0, ¬ UNM X0 V0 hv) → ∃ hv : PD (ha ▸ X0) (ha ▸ V0), ¬ UNM (ha ▸ X0) (ha ▸ V0) hv := by
    rintro _ _ rfl _ _ h; exact h
  have heven_next : ∀ i, i % 2 = 0 → stepDim (en (i / 2)) 2 = n (i + 1) := fun i h =>
    (congrArg (fun r => stepDim (en r) 2) (show i / 2 = (i + 1) / 2 by omega)).trans
      (hn1 (i + 1) (by omega))
  have hodd_next : ∀ i, i % 2 ≠ 0 → stepDim (stepDim (en (i / 2)) 2) 3 = n (i + 1) := fun i h =>
    (hen (i / 2)).symm.trans
      ((congrArg en (show i / 2 + 1 = (i + 1) / 2 by omega)).trans (hn0 (i + 1) (by omega)))
  let π : ∀ i, T (n (i + 1) + 1) → T (n i + 1) := fun i =>
    if h : i % 2 = 0 then fun z => hn0 i h ▸ sF ((heven_next i h).symm ▸ z)
    else fun z => hn1 i h ▸ sF ((hodd_next i h).symm ▸ z)
  have hstep : ∀ i, BL (M i) (Z i) (M (i + 1)) (π i) ∧
      PT (Z i) (M (i + 1)) (π i) (V i) (V (i + 1)) := fun i => by
    have htr : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (S0 : Set (T (a + 1))),
        h2 ▸ (h1 ▸ S0) = (h1.trans h2) ▸ S0 := by rintro _ _ _ rfl rfl _; rfl
    by_cases h : i % 2 = 0
    · have hm1 : (i + 1) % 2 ≠ 0 := by omega
      have hd1 : (i + 1) / 2 = i / 2 := by omega
      simp only [M, Z, V, π, dif_pos h, dif_neg hm1]
      have hpair : ∀ (F : ∀ r, Set (T (stepDim (en r) 2 + 1))),
          hn1 (i + 1) hm1 ▸ F ((i + 1) / 2) = heven_next i h ▸ F (i / 2) := fun F => by
        generalize hn1 (i + 1) hm1 = e1, heven_next i h = e2; revert e1; rw [hd1]; intro _; rfl
      rw [hpair OX, hpair OV]
      exact hcast_bl (hn0 i h) (heven_next i h) (hblE (i / 2)).1 (hblE (i / 2)).2
    · have hm1 : (i + 1) % 2 = 0 := by omega
      have hd1 : (i + 1) / 2 = i / 2 + 1 := by omega
      simp only [M, Z, V, π, dif_neg h, dif_pos hm1]
      have hpair : ∀ (F : ∀ r, Set (T (en r + 1))),
          hn0 (i + 1) hm1 ▸ F ((i + 1) / 2) = hodd_next i h ▸ (hen (i / 2) ▸ F (i / 2 + 1)) := fun F => by
        rw [htr]; generalize hn0 (i + 1) hm1 = e1, ((hen (i / 2)).trans (hodd_next i h)) = e2
        revert e1; rw [hd1]; intro _; rfl
      rw [hpair EX, hpair EV]
      exact hcast_bl (hn1 i h) (hodd_next i h) (hblO (i / 2)).1 (hblO (i / 2)).2
  have hV_not : ∀ i, ∃ hv : PD (M i) (V i), ¬ UNM (M i) (V i) hv := fun i => by
    by_cases h : i % 2 = 0
    · simpa only [M, V, dif_pos h] using hcast_unm (hn0 i h) (hEV (i / 2))
    · simpa only [M, V, dif_neg h] using hcast_unm (hn1 i h) (hOV (i / 2))
  exact ⟨n, M, Z, dZ, π, V, fun i => (hV_not i).choose,
    fun i => if h : i % 2 = 0 then by simpa only [M, dif_pos h] using hcast_sm (hn0 i h) (hEX (i / 2))
      else by simpa only [M, dif_neg h] using hcast_sm (hn1 i h) (hOX (i / 2)),
    fun i => if h : i % 2 = 0 then by
        simp only [Z, M, dZ, dif_pos h, if_pos h]
        exact ⟨hcast_sm (hn0 i h) (hEZ (i / 2)).1, hcast_sub (hn0 i h) (hEZ (i / 2)).2, by omega⟩
      else by
        simp only [Z, M, dZ, dif_neg h, if_neg h]
        exact ⟨hcast_sm (hn1 i h) (hOZ (i / 2)).1, hcast_sub (hn1 i h) (hOZ (i / 2)).2.1, by omega⟩,
    fun i => (hstep i).1, fun i => (hstep i).2,
    Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 2 * m + 1)
      (fun _ _ h => by dsimp only at h; omega)
      (fun m => by
        have hm : (2 * m + 1) % 2 ≠ 0 := by omega
        simp only [mem_ofPred_eq, Z, V, dZ, dif_neg hm, if_neg hm]
        exact ⟨hcast_sub (hn1 _ hm) (hOZ _).2.2, trivial⟩),
    fun i => (hV_not i).choose_spec⟩

theorem main_disproof.{u} : ¬ (type_of% @OMA.S_mo_306537.main.{u}) := by
  intro hmain
  let K : Type u := AlgebraicClosure (ULift.{u} ℚ)
  have : CharZero (ULift.{u} ℚ) :=
    ⟨fun _ _ h => Nat.cast_injective (R := ℚ) (by simpa using congrArg ULift.down h)⟩
  have : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap (ULift.{u} ℚ) K).injective
  rcases exists_from_poly (T := ProjSpace K) (fun {a b} => @sFst K _ a b)
    (fun {a} X d => @IsSmoothProjVariety K _ a X d)
    (fun {a b} X Z X' f => @IsBlowup K _ a b X Z X' f)
    (fun {a b} X X' f V V' => @IsProperTransform K _ (a + 1) (b + 1) X X' f V V')
    (fun {a} X V => @IsPrimeDivisor K _ (a + 1) X V)
    (fun {a} X V hV => @IsUnmovable K _ (a + 1) X V hV)
    (fun m => (evenTower (k := K) m).n)
    (fun m => (evenTower (k := K) m).X)
    (fun m => (evenTower (k := K) m).V)
    (fun m => (stepAt (k := K) m).Z)
    (fun m => (stepAt (k := K) m).X')
    (fun m => (stepAt (k := K) m).V')
    (fun m => (stepAt (k := K) m).Z')
    (evenTower_n_succ (k := K))
    (fun m => evenState_smooth (evenTower (k := K) m))
    (fun m => (stepAt (k := K) m).hX's)
    (fun m => ⟨(stepAt (k := K) m).hZs, (stepAt (k := K) m).hZX⟩)
    (fun m => ⟨(stepAt (k := K) m).hZ's, (stepAt (k := K) m).hZ'X', (stepAt (k := K) m).hZ'V'⟩)
    (fun m => ⟨(stepAt (k := K) m).hbl1, (stepAt (k := K) m).hpt1⟩)
    (fun m => ⟨(stepAt (k := K) m).hbl2, (stepAt (k := K) m).hpt2⟩)
    (fun m => evenState_prime_not_unmovable (evenTower (k := K) m))
    (fun m => (stepAt (k := K) m).hV') with
    ⟨n, M, Z, dZ, π, V, hV, hM, hZ, hbl, hpt, hinf, hnot⟩
  rcases hmain K n 3 M Z dZ π V hV hM hZ hbl hpt hinf with ⟨i₀, hi₀⟩
  exact hnot i₀ (hi₀ i₀ le_rfl)

end FinalDisproof

end OMA.P_mo_306537

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306537.main) :=
  OMA.P_mo_306537.main_disproof
