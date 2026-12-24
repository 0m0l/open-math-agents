import OMAStatements.S_arxiv_1808_05851
import Mathlib

universe u v

theorem OMA.symplRestrHelper (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (p : ℕ) (hc : CharP K p)
    (ω : V →ₗ[K] V →ₗ[K] K) (hnd : ∀ v, (∀ w, ω v w = 0) → v = 0) (m : ℕ) (hm : 0 < m) :
    ((∀ x : Fin m → V, ∑ i, x i = 0 →
          (∀ y : Fin m → V, ∑ i, y i = 0 → ∑ i, ω (x i) (y i) = 0) → x = 0) ↔ ¬ p ∣ m) := by
  constructor
  · intro h hpm
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hmK : (m : K) = 0 := (CharP.cast_eq_zero_iff K p m).mpr hpm
    have hsum : ∑ _i : Fin m, v = 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K, hmK,
        zero_smul]
    have hx := h (fun _ => v) hsum (fun y hy => by
      rw [← map_sum, hy, map_zero])
    exact hv (congr_fun hx ⟨0, hm⟩)
  · intro hpm x hx hy
    have hmK : (m : K) ≠ 0 := fun h0 => hpm ((CharP.cast_eq_zero_iff K p m).mp h0)
    funext j
    apply hnd
    intro w
    have key := hy (fun i => (if i = j then w else 0) - ((m : K)⁻¹) • w) (by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K,
        smul_smul, mul_inv_cancel₀ hmK, one_smul, sub_self])
    simp only [map_sub, map_smul, Finset.sum_sub_distrib] at key
    rw [← Finset.smul_sum, ← LinearMap.sum_apply, ← map_sum, hx, map_zero, LinearMap.zero_apply,
      smul_zero, sub_zero] at key
    simpa [apply_ite] using key

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05851.main :=
  fun K V _ _ _ _ p _ hc ω _ hnd m hm => OMA.symplRestrHelper K V p hc ω hnd m hm
