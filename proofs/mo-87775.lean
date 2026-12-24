import OMAStatements.S_mo_87775
import Mathlib

theorem OMA.W286.aux.{u, v} : ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (r n : ℕ), 0 < n → Module.finrank k V = r+1 →
    ∀ m : Fin n → ℕ, (∀ i, m i ≤ r+1) → (∑ i, m i) = (n-1)*r+n →
      IsLeast {p : ℤ | ∃ U : Fin n → Submodule k V,
        (∀ i, Module.finrank k (U i) = m i) ∧
        (Module.finrank k ↥(⨅ i, U i : Submodule k V) : ℤ) < p+1} 1 := by
  classical
  intro k _ V _ _ _ r n hn hV m hm hsum
  set c : Fin n → ℕ := fun i => r + 1 - m i with hcdef
  have hc : ∑ i, c i = r := by
    have h1 : ∑ i, c i + ∑ i, m i = n * (r + 1) := by
      rw [← Finset.sum_add_distrib]
      simp only [hcdef, Nat.sub_add_cancel (hm _), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [hsum] at h1
    simp only [Nat.add_sub_cancel] at h1
    ring_nf at h1
    omega
  constructor
  · -- construction
    let ι := Option ((i : Fin n) × Fin (c i))
    have hcard : Fintype.card ι = r + 1 := by
      simp [ι, Fintype.card_option, Fintype.card_sigma, hc]
    let b : Module.Basis ι k V :=
      (Module.finBasisOfFinrankEq k V hV).reindex (Fintype.equivFinOfCardEq hcard).symm
    let Bc : Fin n → Finset ι := fun i =>
      Finset.univ.image (fun t : Fin (c i) => (some ⟨i, t⟩ : ι))
    have hBc : ∀ i, (Bc i).card = c i := by
      intro i
      rw [Finset.card_image_of_injective _ (fun x y h => sigma_mk_injective (Option.some_injective _ h))]
      simp
    let T : Fin n → Finset ι := fun i => (Bc i)ᶜ
    have hT : ∀ i, (T i).card = m i := by
      intro i
      rw [Finset.card_compl, hBc, hcard]
      simp only [hcdef]
      have := hm i
      omega
    refine ⟨fun i => Submodule.span k (b '' (T i : Set ι)), ?_, ?_⟩
    · intro i
      show Module.finrank k (Submodule.span k (b '' (T i : Set ι))) = m i
      rw [Set.image_eq_range]
      exact (finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)).trans
        (by simp [hT])
    · have hle : (⨅ i, Submodule.span k (b '' (T i : Set ι))) ≤ Submodule.span k {b none} := by
        intro v hv
        rw [Submodule.mem_iInf] at hv
        have hsub : ((b.repr v).support : Set ι) ⊆ {none} := by
          intro o ho
          rcases o with _ | x
          · rfl
          · exfalso
            have := (b.mem_span_image).mp (hv x.1) ho
            simp only [T, Bc, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe,
              Finset.mem_image, Finset.mem_univ, true_and, not_exists] at this
            exact this x.2 rfl
        have := (b.mem_span_image (s := ({none} : Set ι))).mpr hsub
        simpa [Set.image_singleton] using this
      have h1 := Submodule.finrank_mono hle
      rw [finrank_span_singleton (b.ne_zero none)] at h1
      push_cast
      omega
  · -- lower bound
    rintro p ⟨U, hU, hp⟩
    let f : V →ₗ[k] ((i : Fin n) → V ⧸ U i) := LinearMap.pi (fun i => (U i).mkQ)
    have hker : LinearMap.ker f = ⨅ i, U i := by
      simp [f, LinearMap.ker_pi, Submodule.ker_mkQ]
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hrange : Module.finrank k (LinearMap.range f) ≤ r := by
      calc Module.finrank k (LinearMap.range f)
          ≤ Module.finrank k ((i : Fin n) → V ⧸ U i) := Submodule.finrank_le _
        _ = ∑ i, Module.finrank k (V ⧸ U i) := Module.finrank_pi_fintype k
        _ = ∑ i, c i := by
          apply Finset.sum_congr rfl
          intro i _
          have := Submodule.finrank_quotient_add_finrank (U i)
          rw [hU, hV] at this
          simp only [hcdef]
          omega
        _ = r := hc
    rw [hker, hV] at hrn
    omega

theorem OMA.solution : type_of% @OMA.S_mo_87775.main := OMA.W286.aux
