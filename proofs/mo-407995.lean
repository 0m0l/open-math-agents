import OMAStatements.S_mo_407995

open scoped TensorProduct
open OMA.S_mo_407995

private lemma repr_comm {ι V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (b : Module.Basis ι (ZMod 2) V) (x : V ⊗[ZMod 2] V) (i j : ι) :
    (b.tensorProduct b).repr (TensorProduct.comm (ZMod 2) V V x) (i, j) =
      (b.tensorProduct b).repr x (j, i) := by
  let B := b.tensorProduct b
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul u v =>
    have h1 : TensorProduct.comm (ZMod 2) V V (u ⊗ₜ[ZMod 2] v) = v ⊗ₜ[ZMod 2] u := rfl
    rw [h1]
    simp [Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]

private lemma basis_sum_repr {ι V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (b : Module.Basis ι (ZMod 2) V) (x : V ⊗[ZMod 2] V) :
    ∑ p ∈ ((b.tensorProduct b).repr x).support,
      (b.tensorProduct b).repr x p • (b.tensorProduct b) p = x := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
    (b.tensorProduct b).linearCombination_repr x

private lemma mem_diag_iff {ι V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (b : Module.Basis ι (ZMod 2) V) (x : V ⊗[ZMod 2] V) :
    x ∈ diagSubmodule b ↔ ∀ i j : ι, i ≠ j → (b.tensorProduct b).repr x (i, j) = 0 := by
  classical
  let B := b.tensorProduct b
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩ i j hij
      dsimp only
      have hB : b k ⊗ₜ[ZMod 2] b k = B (k, k) := by simp [B]
      rw [hB, B.repr_self, Finsupp.single_apply]
      have hne : (k, k) ≠ (i, j) := by
        intro h
        exact hij ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
      simp [hne]
    · intro _ _ _; simp
    · intro u v _ _ hu hv i j hij; simp [hu i j hij, hv i j hij]
    · intro c u _ hu i j hij; simp [hu i j hij]
  · intro h
    rw [← basis_sum_repr b x]
    refine Submodule.sum_mem _ fun ⟨i, j⟩ hp => ?_
    have heq : i = j := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hp (h i j hne)
    subst heq
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨i, by simp⟩

private lemma mem_offDiag_iff {ι V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (b : Module.Basis ι (ZMod 2) V) (x : V ⊗[ZMod 2] V) :
    x ∈ offDiagSubmodule b ↔ ∀ i : ι, (b.tensorProduct b).repr x (i, i) = 0 := by
  classical
  let B := b.tensorProduct b
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, k, hjk, rfl⟩ i
      have hB : b j ⊗ₜ[ZMod 2] b k = B (j, k) := by simp [B]
      rw [hB, B.repr_self, Finsupp.single_apply]
      have hne : (j, k) ≠ (i, i) := by
        intro h
        exact hjk ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
      simp [hne]
    · intro _; simp
    · intro u v _ _ hu hv i; simp [hu i, hv i]
    · intro c u _ hu i; simp [hu i]
  · intro h
    rw [← basis_sum_repr b x]
    refine Submodule.sum_mem _ fun ⟨i, j⟩ hp => ?_
    have hne : i ≠ j := by
      intro heq
      subst heq
      exact Finsupp.mem_support_iff.mp hp (h i)
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨i, j, hne, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_407995.main := by
  classical
  intro ι V _ _ _ b
  let B := b.tensorProduct b
  refine ⟨?_, ?_, ?_⟩
  · rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hxT, hxF⟩
      apply B.repr.injective
      ext ⟨i, j⟩
      by_cases hij : i = j
      · subst hij
        exact (mem_offDiag_iff b x).mp hxF i
      · exact (mem_diag_iff b x).mp hxT i j hij
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      let s := (B.repr x).support
      let xT := ∑ p ∈ s.filter (fun p : ι × ι => p.1 = p.2), B.repr x p • B p
      let xF := ∑ p ∈ s.filter (fun p : ι × ι => p.1 ≠ p.2), B.repr x p • B p
      have hT : xT ∈ diagSubmodule b := by
        refine Submodule.sum_mem _ fun p hp => ?_
        have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1, ?_⟩)
        have hp' : p = (p.1, p.1) := Prod.ext rfl heq.symm
        rw [hp']
        simp [B]
      have hF : xF ∈ offDiagSubmodule b := by
        refine Submodule.sum_mem _ fun ⟨i, j⟩ hp => ?_
        have hne : i ≠ j := (Finset.mem_filter.mp hp).2
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, hne, by simp [B]⟩)
      have hsum : xT + xF = x := by
        have := Finset.sum_filter_add_sum_filter_not s (fun p : ι × ι => p.1 = p.2)
          (fun p => B.repr x p • B p)
        simpa [xT, xF, s, B, basis_sum_repr] using this
      rw [← hsum]
      exact Submodule.add_mem_sup hT hF
  · intro x hx
    apply B.repr.injective
    ext ⟨i, j⟩
    rw [repr_comm]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [(mem_diag_iff b x).mp hx j i (Ne.symm hij), (mem_diag_iff b x).mp hx i j hij]
  · ext x
    constructor
    · rintro ⟨hxF, hτ⟩
      have hsym : ∀ i j : ι, B.repr x (i, j) = B.repr x (j, i) := by
        intro i j
        have h1 := congrArg (fun z => B.repr z (i, j)) hτ
        rw [show B.repr (TensorProduct.comm (ZMod 2) V V x) (i, j) = B.repr x (j, i) from
          repr_comm b x i j] at h1
        exact h1.symm
      let s := (B.repr x).support
      let sLt := s.filter (fun p : ι × ι => p.1 < p.2)
      let sGt := s.filter (fun p : ι × ι => p.2 < p.1)
      have hdisj : Disjoint sLt sGt := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
      have hunion : sLt ∪ sGt = s := by
        ext p
        simp only [sLt, sGt, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hp
          rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
          · exact Or.inl ⟨hp, hlt⟩
          · exfalso
            have hp' : p = (p.1, p.1) := Prod.ext rfl heq.symm
            rw [hp'] at hp
            exact Finsupp.mem_support_iff.mp hp ((mem_offDiag_iff b x).mp hxF p.1)
          · exact Or.inr ⟨hp, hgt⟩
      have hsum_gt : (∑ p ∈ sGt, B.repr x p • B p) =
          ∑ p ∈ sLt, B.repr x p • B (p.2, p.1) := by
        refine Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hps, hgt⟩
          refine Finset.mem_filter.mpr ⟨?_, hgt⟩
          rw [Finsupp.mem_support_iff] at hps ⊢
          rwa [← hsym p.1 p.2]
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hps, hlt⟩
          refine Finset.mem_filter.mpr ⟨?_, hlt⟩
          rw [Finsupp.mem_support_iff] at hps ⊢
          rwa [← hsym p.1 p.2]
        · intro ⟨_, _⟩ _; rfl
        · intro ⟨_, _⟩ _; rfl
        · intro ⟨i, j⟩ _
          rw [hsym i j]
      have hx_eq : x = ∑ p ∈ sLt, B.repr x p • (B (p.1, p.2) + B (p.2, p.1)) := by
        calc
          x = ∑ p ∈ s, B.repr x p • B p := (basis_sum_repr b x).symm
          _ = ∑ p ∈ sLt ∪ sGt, B.repr x p • B p := by rw [hunion]
          _ = (∑ p ∈ sLt, B.repr x p • B p) + ∑ p ∈ sGt, B.repr x p • B p :=
                Finset.sum_union hdisj
          _ = (∑ p ∈ sLt, B.repr x p • B p) + ∑ p ∈ sLt, B.repr x p • B (p.2, p.1) := by
                rw [hsum_gt]
          _ = ∑ p ∈ sLt, B.repr x p • (B (p.1, p.2) + B (p.2, p.1)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => by rw [smul_add]
      rw [hx_eq]
      refine Submodule.sum_mem _ fun ⟨i, j⟩ hp => ?_
      have hlt : i < j := (Finset.mem_filter.mp hp).2
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨i, j, hlt, by simp [B]⟩
    · intro hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, j, hij, rfl⟩
        refine ⟨Submodule.add_mem _
          (Submodule.subset_span ⟨i, j, ne_of_lt hij, rfl⟩)
          (Submodule.subset_span ⟨j, i, ne_of_gt hij, rfl⟩), ?_⟩
        simp [add_comm]
      · exact ⟨Submodule.zero_mem _, map_zero _⟩
      · rintro u v _ _ ⟨huF, huτ⟩ ⟨hvF, hvτ⟩
        exact ⟨Submodule.add_mem _ huF hvF, by simp [huτ, hvτ]⟩
      · rintro c u _ ⟨huF, huτ⟩
        exact ⟨Submodule.smul_mem _ c huF, by simp [huτ]⟩
