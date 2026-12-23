import OMAStatements.S_mo_455499
import Mathlib

-- Problem: mo-455499
-- Upstream: https://mathoverflow.net/questions/455499
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux455499

open LieModule OMA.S_mo_455499

variable {K L V : Type} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
  {h e f : L} {v : V} {μ : K}

lemma psi_mem (f : L) (v : V) (k : ℕ) :
    ((toEnd K L V f) ^ k) v ∈ fOrbitSpan K L V f v :=
  Submodule.subset_span ⟨k, rfl⟩

lemma lie_mem_of_gen (x : L)
    (hx : ∀ k : ℕ, ⁅x, ((toEnd K L V f) ^ k) v⁆ ∈ fOrbitSpan K L V f v) :
    ∀ w ∈ fOrbitSpan K L V f v, ⁅x, w⁆ ∈ fOrbitSpan K L V f v := by
  intro w hw
  unfold fOrbitSpan at hw
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    exact hx k
  | zero => simp
  | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
  | smul c a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha

lemma part1 {t : IsSl2Triple h e f} (P : t.HasPrimitiveVectorWith v μ) :
    ∀ x ∈ ({h, e, f} : Set L), ∀ w ∈ fOrbitSpan K L V f v, ⁅x, w⁆ ∈ fOrbitSpan K L V f v := by
  intro x hx
  apply lie_mem_of_gen
  intro k
  rcases hx with rfl | rfl | rfl
  · rw [P.lie_h_pow_toEnd_f]
    exact Submodule.smul_mem _ _ (psi_mem f v k)
  · cases k with
    | zero => simp [P.lie_e]
    | succ k =>
      rw [P.lie_e_pow_succ_toEnd_f]
      exact Submodule.smul_mem _ _ (psi_mem f v k)
  · have : ⁅x, ((toEnd K L V x) ^ k) v⁆ = ((toEnd K L V x) ^ (k + 1)) v := by
      simp [pow_succ']
    rw [this]
    exact psi_mem x v (k + 1)

lemma pow_mem (U : Submodule K V) (hf : ∀ u ∈ U, ⁅f, u⁆ ∈ U) (u : V) (hu : u ∈ U) (k : ℕ) :
    ((toEnd K L V f) ^ k) u ∈ U := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    have : ((toEnd K L V f) ^ (k + 1)) u = ⁅f, ((toEnd K L V f) ^ k) u⁆ := by
      simp [pow_succ']
    rw [this]
    exact hf _ ih

lemma part2 (U : Submodule K V) (hv : v ∈ U) (hf : ∀ u ∈ U, ⁅f, u⁆ ∈ U) :
    fOrbitSpan K L V f v ≤ U := by
  unfold fOrbitSpan
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact pow_mem U hf v hv k

lemma part3 [CharZero K] [FiniteDimensional K V] {t : IsSl2Triple h e f} (P : t.HasPrimitiveVectorWith v μ)
    (U : Submodule K V) (hU : U ≠ ⊥) (hUW : U ≤ fOrbitSpan K L V f v)
    (he : ∀ u ∈ U, ⁅e, u⁆ ∈ U) (hf : ∀ u ∈ U, ⁅f, u⁆ ∈ U) :
    U = fOrbitSpan K L V f v := by
  classical
  refine le_antisymm hUW ?_
  obtain ⟨n, hn⟩ := P.exists_nat
  have hz : ∀ k, n < k → ((toEnd K L V f) ^ k) v = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + (n + 1) := ⟨k - (n + 1), by omega⟩
    rw [pow_add, Module.End.mul_apply, P.pow_toEnd_f_eq_zero_of_eq_nat hn, map_zero]
  have hW : fOrbitSpan K L V f v ≤
      Submodule.span K (Set.range fun i : Fin (n + 1) => ((toEnd K L V f) ^ (i : ℕ)) v) := by
    unfold fOrbitSpan
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : n < k
    · simp only [hz k hk]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hW (hUW huU))
  have hne : (Finset.univ.filter fun i : Fin (n + 1) => c i ≠ 0).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    apply hu0
    rw [← hc]
    apply Finset.sum_eq_zero
    intro i _
    have := hcon (Finset.mem_univ i)
    simp only [not_not] at this
    simp [this]
  obtain ⟨i0, hi0, hmin⟩ : ∃ i0 : Fin (n + 1), c i0 ≠ 0 ∧ ∀ i, c i ≠ 0 → i0 ≤ i := by
    refine ⟨Finset.min' _ hne, ?_, ?_⟩
    · have := Finset.min'_mem _ hne
      simpa using this
    · intro i hi
      exact Finset.min'_le _ _ (by simpa using hi)
  have key : ((toEnd K L V f) ^ (n - (i0 : ℕ))) u = c i0 • ((toEnd K L V f) ^ n) v := by
    rw [← hc, map_sum, Finset.sum_eq_single i0]
    · rw [map_smul, ← Module.End.mul_apply, ← pow_add]
      have : n - (i0 : ℕ) + (i0 : ℕ) = n := by omega
      rw [this]
    · intro i _ hi
      by_cases hci : c i = 0
      · simp [hci]
      · have h1 := hmin i hci
        have h2 : (i0 : ℕ) < (i : ℕ) := lt_of_le_of_ne h1 (fun h => hi (Fin.ext h.symm))
        rw [map_smul, ← Module.End.mul_apply, ← pow_add, hz _ (by omega), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  have hn_mem : ((toEnd K L V f) ^ n) v ∈ U := by
    have h1 : c i0 • ((toEnd K L V f) ^ n) v ∈ U := by
      rw [← key]
      exact pow_mem U hf u huU _
    have h2 := Submodule.smul_mem U (c i0)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hi0, one_smul] at h2
  have hdown : ∀ d j : ℕ, j + d = n → ((toEnd K L V f) ^ j) v ∈ U := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have : j = n := by omega
      rw [this]
      exact hn_mem
    | succ d ih =>
      intro j hj
      have h1 := he _ (ih (j + 1) (by omega))
      rw [P.lie_e_pow_succ_toEnd_f] at h1
      have hne : ((j : K) + 1) * (μ - j) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast Nat.succ_ne_zero j
        · rw [hn, sub_ne_zero]
          exact_mod_cast (show n ≠ j by omega)
      have h2 := Submodule.smul_mem U (((j : K) + 1) * (μ - j))⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
  have hv : v ∈ U := by simpa using hdown n 0 (by omega)
  exact part2 U hv hf

end OMA.Aux455499

theorem OMA.solution : type_of% @OMA.S_mo_455499.main := by
  intro K _ _ L _ _ V _ _ _ _ _ h e f t v μ hv he hh
  have P : t.HasPrimitiveVectorWith v μ := ⟨hv, hh, he⟩
  refine ⟨OMA.Aux455499.part1 P, ?_, ?_⟩
  · intro U hvU hinv
    exact OMA.Aux455499.part2 U hvU (hinv f (by simp))
  · intro U hU hUW hinv
    exact OMA.Aux455499.part3 P U hU hUW (hinv e (by simp)) (hinv f (by simp))
