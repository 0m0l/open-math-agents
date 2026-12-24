import OMAStatements.S_mo_359524
import Mathlib

open OMA.S_mo_359524

namespace OMA.P_mo_359524

theorem serre {R : Type} [CommRing R] [IsNoetherianRing R]
    {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (h : LinearMap.range f = LinearMap.ker g)
    (h1 : Module.Finite R M₁) (h3 : Module.Finite R M₃) : Module.Finite R M₂ := by
  rw [Module.finite_def]
  apply Submodule.fg_of_fg_map_of_fg_inf_ker g
  · exact IsNoetherian.noetherian _
  · rw [top_inf_eq, ← h, LinearMap.range_eq_map]
    exact (Module.finite_def.mp h1).map f

noncomputable def filt (R : Type) [CommRing R] (k : ℕ) : Submodule R (ℕ →₀ R) :=
  Finsupp.supported R R {i | i < k}

noncomputable def phi (R : Type) [CommRing R] (k : ℕ) : filt R (k + 1) →ₗ[R] R :=
  (Finsupp.lapply k).comp (filt R (k + 1)).subtype

theorem phi_surj (R : Type) [CommRing R] (k : ℕ) : Function.Surjective (phi R k) := by
  intro r
  refine ⟨⟨Finsupp.single k r, Finsupp.single_mem_supported R r (by simp)⟩, ?_⟩
  simp [phi]

theorem phi_ker (R : Type) [CommRing R] (k : ℕ) :
    LinearMap.ker (phi R k) = (filt R k).comap (filt R (k + 1)).subtype := by
  ext ⟨x, hx⟩
  have hx' : ∀ i ∈ x.support, i < k + 1 := fun i hi =>
    ((Finsupp.mem_supported R x).mp hx) (Finset.mem_coe.mpr hi)
  rw [LinearMap.mem_ker, Submodule.mem_comap]
  change x k = 0 ↔ x ∈ Finsupp.supported R R {i | i < k}
  rw [Finsupp.mem_supported]
  constructor
  · intro h0 i hi
    have hi' : i ∈ x.support := Finset.mem_coe.mp hi
    have hne : i ≠ k := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hi') h0
    have := hx' i hi'
    show i < k
    omega
  · intro hs
    by_contra hne
    have hk : k ∈ x.support := Finsupp.mem_support_iff.mpr hne
    have : k < k := hs (Finset.mem_coe.mpr hk)
    omega

end OMA.P_mo_359524

open OMA.P_mo_359524

theorem OMA.solution : type_of% @OMA.S_mo_359524.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro R _ _ M₁ M₂ M₃ _ _ _ _ _ _ f g h h1 h3
    exact serre f g h h1 h3
  · intro R _ _ M _ _ d fil h0 hl hmono hq
    have key : ∀ i (hi : i < d + 1), Module.Finite R (fil ⟨i, hi⟩) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have : (⟨0, hi⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp)
        rw [this, h0]
        infer_instance
      | succ i ih =>
        intro hi
        have hq' : Module.Finite R (fil ⟨i + 1, hi⟩ ⧸
            (fil ⟨i, by omega⟩).comap (fil ⟨i + 1, hi⟩).subtype) := hq ⟨i, by omega⟩
        have hle : fil ⟨i, by omega⟩ ≤ fil ⟨i + 1, hi⟩ :=
          hmono (Fin.mk_le_mk.mpr (Nat.le_succ i))
        have hc : Module.Finite R ((fil ⟨i, by omega⟩).comap (fil ⟨i + 1, hi⟩).subtype) :=
          haveI := ih (Nat.lt_of_succ_lt hi)
          Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hle).symm
        exact serre (Submodule.subtype _) (Submodule.mkQ _)
          ((Submodule.range_subtype _).trans (Submodule.ker_mkQ _).symm) hc hq'
    have h2 : Module.Finite R (fil (Fin.last d)) := key d (by omega)
    rw [hl] at h2
    exact Module.Finite.equiv Submodule.topEquiv
  · intro R _ _ D Z Fi tLE tGT F _ _ i p δ d hT hL hA hS
    obtain ⟨T1, T2, T3, T4, T5, T6⟩ := hT
    obtain ⟨E1, E2, E3⟩ := hL
    obtain ⟨A1, A2⟩ := hA
    have iso1 : ∀ A n, Nonempty (F n (tLE n A) ≃ₗ[R] F n A) := by
      intro A n
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hs1 : ∀ j, j ≤ m + 1 → Subsingleton (F j (tGT (m + 1) A)) :=
        A1 _ (m + 1) (fun q hq => T3 A (m + 1) q hq)
      refine ⟨LinearEquiv.ofBijective (i A (m + 1) (m + 1)) ⟨?_, ?_⟩⟩
      · rw [← LinearMap.ker_eq_bot, ← E3 A (m + 1) m]
        haveI := hs1 m (by omega)
        refine eq_bot_iff.mpr ?_
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x 0, map_zero]
        exact zero_mem _
      · rw [← LinearMap.range_eq_top, E1 A (m + 1) (m + 1)]
        haveI := hs1 (m + 1) le_rfl
        exact eq_top_iff.mpr (fun x _ => LinearMap.mem_ker.mpr (Subsingleton.elim _ _))
    have iso2 : ∀ B k n, k + (d : ℤ) < n → Nonempty (F n B ≃ₗ[R] F n (tGT k B)) := by
      intro B k n hkn
      have hs : ∀ j, k + (d : ℤ) < j → Subsingleton (F j (tLE k B)) :=
        A2 _ k (fun q hq => T1 B k q hq)
      refine ⟨LinearEquiv.ofBijective (p B k n) ⟨?_, ?_⟩⟩
      · rw [← LinearMap.ker_eq_bot, ← E1 B k n]
        haveI := hs n hkn
        refine eq_bot_iff.mpr ?_
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x 0, map_zero]
        exact zero_mem _
      · rw [← LinearMap.range_eq_top, E2 B k n]
        haveI := hs (n + 1) (by omega)
        exact eq_top_iff.mpr (fun x _ => LinearMap.mem_ker.mpr (Subsingleton.elim _ _))
    have part2a : ∀ (A : D) (n : ℤ),
        Nonempty (F n A ≃ₗ[R] F n (tGT (n - (d : ℤ) - 1) (tLE n A))) := by
      intro A n
      obtain ⟨e1⟩ := iso1 A n
      obtain ⟨e2⟩ := iso2 (tLE n A) (n - (d : ℤ) - 1) n (by omega)
      exact ⟨e1.symm.trans e2⟩
    have win : ∀ N : ℕ, ∀ C a, (∀ q, q < a ∨ a + (N : ℤ) < q → Z C q) → (∀ q, Fi C q) →
        ∀ n, Module.Finite R (F n C) := by
      intro N
      induction N with
      | zero =>
        intro C a hz hf n
        exact hS C a (fun j hj => hz j (by omega)) (hf a) n
      | succ N ih =>
        intro C a hz hf n
        have h1 : ∀ n, Module.Finite R (F n (tLE a C)) := by
          refine hS (tLE a C) a (fun j hj => ?_) (T5 C a a (hf a))
          rcases lt_or_gt_of_ne hj with h | h
          · exact T2 C a j (hz j (Or.inl h))
          · exact T1 C a j h
        have h3 : ∀ n, Module.Finite R (F n (tGT a C)) := by
          refine ih (tGT a C) (a + 1) (fun q hq => ?_) (fun q => T6 C a q (hf q))
          rcases hq with h | h
          · exact T3 C a q (by omega)
          · exact T4 C a q (hz q (Or.inr (by push_cast at h ⊢; omega)))
        exact serre (i C a n) (p C a n) (E1 C a n) (h1 n) (h3 n)
    refine ⟨part2a, ?_⟩
    intro A hf n
    obtain ⟨e⟩ := part2a A n
    have hC := win d (tGT (n - (d : ℤ) - 1) (tLE n A)) (n - d) (fun q hq => by
      rcases hq with h | h
      · exact T3 _ _ q (by omega)
      · exact T4 _ _ q (T1 A n q (by omega))) (fun q => T6 _ _ q (T5 A n q (hf q))) n
    exact Module.Finite.equiv e.symm
  · intro R _ _
    refine ⟨ℕ →₀ R, inferInstance, inferInstance, filt R, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Finsupp.supported R R {i : ℕ | i < 0} = ⊥
      rw [show {i : ℕ | i < 0} = ∅ by simp]
      exact Finsupp.supported_empty
    · intro a b hab
      exact Finsupp.supported_mono (fun i (hi : i < a) => (lt_of_lt_of_le hi hab : i < b))
    · refine eq_top_iff.mpr (fun x _ => ?_)
      refine Submodule.mem_iSup_of_mem (x.support.sup id + 1) ?_
      refine (Finsupp.mem_supported R x).mpr (fun i hi => ?_)
      show i < x.support.sup id + 1
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_coe.mp hi))
    · intro k
      exact ⟨(Submodule.quotEquivOfEq _ _ (phi_ker R k).symm).trans
        ((phi R k).quotKerEquivOfSurjective (phi_surj R k))⟩
    · intro k
      exact Module.Finite.equiv ((Submodule.quotEquivOfEq _ _ (phi_ker R k).symm).trans
        ((phi R k).quotKerEquivOfSurjective (phi_surj R k))).symm
    · exact Module.not_finite_of_infinite_basis Finsupp.basisSingleOne
