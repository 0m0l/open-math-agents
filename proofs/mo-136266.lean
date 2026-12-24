import OMAStatements.S_mo_136266
import Mathlib

namespace OMA.MO136266

open OMA.S_mo_136266

open OMA.S_mo_136266

theorem main' : 
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V], Module.Projective K V) ∧
    (∀ (K : Type) [Field K],
      (∀ f : ℕ → K, ∃ g : ℕ → K, f * g * f = f) ∧
      ¬ ∃ s : ((ℕ → K) ⧸ finSuppIdeal K) →ₗ[ℕ → K] (ℕ → K),
          (Submodule.mkQ (finSuppIdeal K)).comp s = LinearMap.id)
    := by
  refine ⟨fun K V _ _ _ => inferInstance, fun K _ => ⟨fun f => ⟨f⁻¹, ?_⟩, ?_⟩⟩
  · funext n
    show f n * (f n)⁻¹ * f n = f n
    rcases eq_or_ne (f n) 0 with h | h
    · rw [h, mul_zero]
    · rw [mul_inv_cancel₀ h, one_mul]
  · rintro ⟨s, hs⟩
    have key : ∃ t : ℕ → K, t - 1 ∈ OMA.S_mo_136266.finSuppIdeal K ∧
        ∀ e : ℕ → K, e ∈ OMA.S_mo_136266.finSuppIdeal K → e * t = 0 := by
      refine ⟨s (Submodule.mkQ (OMA.S_mo_136266.finSuppIdeal K) 1), ?_, fun e he => ?_⟩
      · exact (Submodule.Quotient.eq _).mp
          (LinearMap.congr_fun hs (Submodule.mkQ (OMA.S_mo_136266.finSuppIdeal K) 1))
      · have hz : Submodule.mkQ (OMA.S_mo_136266.finSuppIdeal K) (e • (1 : ℕ → K)) = 0 := by
          rw [smul_eq_mul, mul_one]
          exact (Submodule.Quotient.mk_eq_zero _).mpr he
        show e • s (Submodule.mkQ (OMA.S_mo_136266.finSuppIdeal K) 1) = 0
        rw [← map_smul, ← map_smul, hz, map_zero]
    obtain ⟨t, ht1, ht2⟩ := key
    obtain ⟨n, hn⟩ := (show (Function.support (t - 1)).Finite from ht1).exists_notMem
    have ht : t n = 1 := sub_eq_zero.mp (Function.notMem_support.mp hn)
    have he : (Pi.single n (1 : K) : ℕ → K) ∈ OMA.S_mo_136266.finSuppIdeal K :=
      show (Function.support (Pi.single n (1 : K) : ℕ → K)).Finite from
        (Set.finite_singleton n).subset fun m hm => by
          by_contra h
          exact hm (Pi.single_eq_of_ne h 1)
    have h6 : (1 : K) * t n = 0 := by
      have h7 := congrFun (ht2 _ he) n
      simpa using h7
    rw [one_mul, ht] at h6
    exact one_ne_zero h6

end OMA.MO136266

theorem OMA.solution : type_of% @OMA.S_mo_136266.main := by
  exact OMA.MO136266.main'
