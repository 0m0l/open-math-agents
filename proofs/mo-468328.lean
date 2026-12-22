import OMAStatements.S_mo_468328
import Mathlib

namespace OMA.Aux468328

open Module OMA.S_mo_468328

universe u v

theorem create_succ {𝕜 : Type u} {V : Type v} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {n : ℕ} (B : Fin (n + 1) → End 𝕜 V) (s : Fin (n + 1) → Bool) (x : V) :
    create B s x =
      if s 0 then B 0 (create (fun i : Fin n => B i.succ) (fun i : Fin n => s i.succ) x)
      else create (fun i : Fin n => B i.succ) (fun i : Fin n => s i.succ) x := rfl

theorem create_coe {𝕜 : Type u} {V : Type v} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (W : Submodule 𝕜 V) (n : ℕ) :
    ∀ (B : Fin n → End 𝕜 V) (B' : Fin n → End 𝕜 W),
      (∀ i (w : W), ((B' i w : W) : V) = B i (w : V)) →
      ∀ (s : Fin n → Bool) (w : W), ((create B' s w : W) : V) = create B s (w : V) := by
  induction n with
  | zero => intro B B' h s w; rfl
  | succ n ih =>
    intro B B' h s w
    have key := ih (fun i => B i.succ) (fun i => B' i.succ) (fun i w => h i.succ w)
      (fun i => s i.succ) w
    rw [create_succ, create_succ]
    split_ifs
    · rw [h, key]
    · exact key

theorem car_basis {𝕜 : Type u} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0) (n : ℕ) :
    ∀ (V : Type v) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
      (A B : Fin n → End 𝕜 V),
      (∀ i j, A i * A j + A j * A i = 0) →
      (∀ i j, A i * B j + B j * A i = if i = j then 1 else 0) →
      ∃ (m : ℕ) (vacuum : Fin m → V) (b : Basis (Fin m × (Fin n → Bool)) 𝕜 V),
        (∀ i j, A i (vacuum j) = 0) ∧ ∀ j s, b (j, s) = create B s (vacuum j) := by
  induction n with
  | zero =>
    intro V _ _ _ A B _ _
    refine ⟨finrank 𝕜 V, Module.finBasis 𝕜 V,
      (Module.finBasis 𝕜 V).reindex (Equiv.prodUnique _ _).symm, fun i => i.elim0, ?_⟩
    intro j s
    rw [Basis.reindex_apply]
    rfl
  | succ n ih =>
    intro V _ _ _ A B hAA hAB
    have haa : ∀ x, A 0 (A 0 x) = 0 := by
      intro x
      have h := congrArg (fun T : End 𝕜 V => T x) (hAA 0 0)
      simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply] at h
      have h' : A 0 (A 0 x) = (2 : 𝕜)⁻¹ • (A 0 (A 0 x) + A 0 (A 0 x)) := by
        rw [← two_smul 𝕜, smul_smul, inv_mul_cancel₀ h2, one_smul]
      rw [h', h, smul_zero]
    have hab : ∀ x, A 0 (B 0 x) + B 0 (A 0 x) = x := by
      intro x
      have h := congrArg (fun T : End 𝕜 V => T x) (hAB 0 0)
      simpa using h
    have hA : ∀ i : Fin n, ∀ w ∈ LinearMap.ker (A 0), A i.succ w ∈ LinearMap.ker (A 0) := by
      intro i w hw
      rw [LinearMap.mem_ker] at hw ⊢
      have h := congrArg (fun T : End 𝕜 V => T w) (hAA 0 i.succ)
      simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply, hw, map_zero,
        add_zero] at h
      exact h
    have hB : ∀ i : Fin n, ∀ w ∈ LinearMap.ker (A 0), B i.succ w ∈ LinearMap.ker (A 0) := by
      intro i w hw
      rw [LinearMap.mem_ker] at hw ⊢
      have h := congrArg (fun T : End 𝕜 V => T w) (hAB 0 i.succ)
      simp only [LinearMap.add_apply, Module.End.mul_apply, hw, map_zero, add_zero,
        (Fin.succ_ne_zero i).symm, if_false, LinearMap.zero_apply] at h
      exact h
    obtain ⟨m, vac, b', hvac, hb'⟩ := ih (LinearMap.ker (A 0))
      (fun i => (A i.succ).restrict (hA i)) (fun i => (B i.succ).restrict (hB i))
      (by
        intro i j
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        have h := congrArg (fun T : End 𝕜 V => T (w : V)) (hAA i.succ j.succ)
        simpa using h)
      (by
        intro i j
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        have h := congrArg (fun T : End 𝕜 V => T (w : V)) (hAB i.succ j.succ)
        by_cases hij : i = j
        · subst hij
          simpa using h
        · have hne : i.succ ≠ j.succ := fun h' => hij (Fin.succ_injective _ h')
          simpa [hij, hne] using h)
    have hcoe : ∀ (s : Fin n → Bool) (w : LinearMap.ker (A 0)),
        ((create (fun i => (B i.succ).restrict (hB i)) s w : LinearMap.ker (A 0)) : V)
          = create (fun i : Fin n => B i.succ) s (w : V) :=
      create_coe _ n (fun i => B i.succ) _ (fun i w => rfl)
    have hf0 : ∀ j (s : Fin n → Bool),
        create B (Fin.cons false s : Fin (n + 1) → Bool) (vac j : V) = (b' (j, s) : V) := by
      intro j s
      rw [hb', hcoe, create_succ]
      simp
    have hf1 : ∀ j (s : Fin n → Bool),
        create B (Fin.cons true s : Fin (n + 1) → Bool) (vac j : V) = B 0 (b' (j, s) : V) := by
      intro j s
      rw [hb', hcoe, create_succ]
      simp
    have hspan : ⊤ ≤ Submodule.span 𝕜
        (Set.range (fun p : Fin m × (Fin (n + 1) → Bool) => create B p.2 (vac p.1 : V))) := by
      intro x _
      have hw : ∀ w : LinearMap.ker (A 0), w ∈ Submodule.span 𝕜 (Set.range b') := by
        intro w
        rw [b'.span_eq]
        trivial
      have h1 : ∀ w : LinearMap.ker (A 0), (w : V) ∈ Submodule.span 𝕜
          (Set.range (fun p : Fin m × (Fin (n + 1) → Bool) => create B p.2 (vac p.1 : V))) := by
        intro w
        have hle : Submodule.span 𝕜 (Set.range b') ≤
            Submodule.comap (LinearMap.ker (A 0)).subtype (Submodule.span 𝕜
              (Set.range (fun p : Fin m × (Fin (n + 1) → Bool) =>
                create B p.2 (vac p.1 : V)))) := by
          rw [Submodule.span_le]
          rintro _ ⟨⟨j, s⟩, rfl⟩
          show ((b' (j, s) : LinearMap.ker (A 0)) : V) ∈ Submodule.span 𝕜 _
          rw [← hf0]
          exact Submodule.subset_span ⟨(j, Fin.cons false s), rfl⟩
        exact hle (hw w)
      have h3 : ∀ w : LinearMap.ker (A 0), B 0 (w : V) ∈ Submodule.span 𝕜
          (Set.range (fun p : Fin m × (Fin (n + 1) → Bool) => create B p.2 (vac p.1 : V))) := by
        intro w
        have hle : Submodule.span 𝕜 (Set.range b') ≤
            Submodule.comap ((B 0).comp (LinearMap.ker (A 0)).subtype) (Submodule.span 𝕜
              (Set.range (fun p : Fin m × (Fin (n + 1) → Bool) =>
                create B p.2 (vac p.1 : V)))) := by
          rw [Submodule.span_le]
          rintro _ ⟨⟨j, s⟩, rfl⟩
          show B 0 ((b' (j, s) : LinearMap.ker (A 0)) : V) ∈ Submodule.span 𝕜 _
          rw [← hf1]
          exact Submodule.subset_span ⟨(j, Fin.cons true s), rfl⟩
        exact hle (hw w)
      rw [← hab x]
      exact Submodule.add_mem _ (h1 ⟨A 0 (B 0 x), haa _⟩) (h3 ⟨A 0 x, haa _⟩)
    have hrk : LinearMap.range (A 0) = LinearMap.ker (A 0) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact haa y
      · intro hx
        rw [LinearMap.mem_ker] at hx
        refine ⟨B 0 x, ?_⟩
        have h := hab x
        rw [hx, map_zero, add_zero] at h
        exact h
    have hcard : Fintype.card (Fin m × (Fin (n + 1) → Bool)) = finrank 𝕜 V := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (A 0)
      rw [hrk] at h1
      have h3 := Module.finrank_eq_card_basis b'
      rw [← h1, h3]
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, pow_succ]
      ring
    refine ⟨m, fun j => (vac j : V), basisOfTopLeSpanOfCardEqFinrank _ hspan hcard, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun k => ?_) i
      · exact (vac j).2
      · have h := congrArg Subtype.val (hvac k j)
        simpa using h
    · intro j s
      rw [coe_basisOfTopLeSpanOfCardEqFinrank]

end OMA.Aux468328

theorem OMA.solution : type_of% @OMA.S_mo_468328.main := by
  intro 𝕜 V _ _ _ _ n A hAA _ hAB
  exact OMA.Aux468328.car_basis (two_ne_zero) n V A (fun i => (A i).adjoint) hAA hAB
