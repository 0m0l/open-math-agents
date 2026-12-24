import OMAStatements.S_mo_242894
import Mathlib.Tactic

open OMA.S_mo_242894

namespace OMA.P_mo_242894

theorem negClass {R M N P : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (x y : LinearMap.ker g) (z : M) (hz : f z = (x : N) + (y : N)) :
    let q := (LinearMap.range f).comap (LinearMap.ker g).subtype
    (Submodule.Quotient.mk x : _ ⧸ q) = -Submodule.Quotient.mk y := by
  let q := (LinearMap.range f).comap (LinearMap.ker g).subtype
  change q.mkQ x = -q.mkQ y
  rw [eq_neg_iff_add_eq_zero, ← map_add]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨z, hz⟩

def supported {K : Type} [Field K] (d : ℕ) (a : ℕ → ℕ → ℕ → K →ₗ[K] K)
    (p r s : ℕ) : K →ₗ[K] K :=
  if p + r + s = d then a p r s else 0

theorem supportedComp {K : Type} [Field K] (d : ℕ)
    (a b : ℕ → ℕ → ℕ → K →ₗ[K] K) (p r s i j k : ℕ)
    (h : i + j + k = p + r + s + 1) (x : K) :
    supported d a i j k (supported d b p r s x) = 0 := by
  by_cases hs : p + r + s = d
  · have ht : i + j + k ≠ d := by omega
    simp [supported, ht]
  · simp [supported, hs]

def exampleB {K : Type} [Field K] (d : ℕ)
    (a b c : ℕ → ℕ → ℕ → K →ₗ[K] K) :
    CechDolbeaultBicomplex K (fun _ _ _ => K) where
  δ := supported d a
  del := supported d b
  dbar := supported d c
  δ_sq p r s x := supportedComp d a a p r s _ _ _ (by omega) x
  del_sq p r s x := supportedComp d b b p r s _ _ _ (by omega) x
  dbar_sq p r s x := supportedComp d c c p r s _ _ _ (by omega) x
  del_dbar_anticomm p r s x := by
    rw [supportedComp d b c p r s _ _ _ (by omega) x,
      supportedComp d c b p r s _ _ _ (by omega) x, add_zero]
  δ_del_comm p r s x := (supportedComp d a b p r s _ _ _ (by omega) x).trans
    (supportedComp d b a p r s _ _ _ (by omega) x).symm
  δ_dbar_comm p r s x := (supportedComp d a c p r s _ _ _ (by omega) x).trans
    (supportedComp d c a p r s _ _ _ (by omega) x).symm

def B1 {K : Type} [Field K] : CechDolbeaultBicomplex K (fun _ _ _ => K) :=
  exampleB 0 (fun _ _ _ => LinearMap.id) (fun _ _ _ => LinearMap.id) (fun _ _ _ => 0)

def B2 {K : Type} [Field K] : CechDolbeaultBicomplex K (fun _ _ _ => K) :=
  exampleB 1 (fun _ _ s => if s = 0 then LinearMap.id else 0)
    (fun p _ _ => if p = 1 then LinearMap.id else 0)
    (fun _ r _ => if r = 1 then LinearMap.id else 0)

end OMA.P_mo_242894

open OMA.P_mo_242894

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_242894.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ C _ _ B
    have anti (p r s : ℕ) (x : C p r s) :
        B.dbar p (r + 1) s (B.del p r s x) =
          -B.del p r (s + 1) (B.dbar p r s x) :=
      eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans (B.del_dbar_anticomm p r s x))
    refine ⟨fun f => ?_, fun v => ?_, fun θ => ?_⟩
    all_goals
      simp [totDR01, totDR12, totDR23, totDbar01, totDbar12, B.δ_sq, B.del_sq, B.dbar_sq,
        B.δ_del_comm, B.δ_dbar_comm, anti, Prod.ext_iff] <;> abel
  · intro R _ C _ _ B f hd hδ
    have hdel : B.del 1 0 0 (B.δ 0 0 0 f) = 0 := (B.δ_del_comm 0 0 0 f).symm.trans hδ
    have hdbar : B.dbar 1 0 0 (B.δ 0 0 0 f) = 0 := by
      rw [← B.δ_dbar_comm, hd, map_zero]
    have hdβ : B.dbar 0 1 0 (B.del 0 0 0 f) = 0 := by
      simpa [hd] using B.del_dbar_anticomm 0 0 0 f
    refine ⟨?_, ?_, ?_⟩
    · simp [LinearMap.mem_ker, totDR12, B.δ_sq, hdel, hdbar]
    · simp [LinearMap.mem_ker, totDR12, hδ, B.del_sq, hdβ]
    · apply negClass (totDR01 B) (totDR12 B) _ _ f
      simp [totDR01, hd]
  · intro R _ C _ _ B ℓ θ hd hθ hp
    have hα : B.dbar 1 1 0 (B.del 1 0 0 ℓ) = 0 := by
      simpa [hd] using B.del_dbar_anticomm 1 0 0 ℓ
    have hδa : B.δ 1 1 0 (B.del 1 0 0 ℓ) = 0 := by rw [← hθ, B.δ_sq]
    have hδΩ : B.δ 0 1 1 (B.dbar 0 1 0 θ) = 0 := by rw [B.δ_dbar_comm, hθ, hα]
    have hpΩ : B.del 0 1 1 (B.dbar 0 1 0 θ) = 0 := by
      simpa [hp] using B.del_dbar_anticomm 0 1 0 θ
    refine ⟨⟨hδΩ, hpΩ, B.dbar_sq 0 1 0 θ⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · simp [LinearMap.mem_ker, totDR23, B.δ_sq, ← B.δ_del_comm, ← B.δ_dbar_comm, hd, hδa]
    · simp [LinearMap.mem_ker, totDR23, hδΩ, hpΩ, B.dbar_sq]
    · apply negClass (totDR12 B) (totDR23 B) _ _ (ℓ, θ, 0)
      simp [totDR12, hd, hθ, hp]
    · simp [LinearMap.mem_ker, totDbar12, hδa, hα]
    · simp [LinearMap.mem_ker, totDbar12, hδΩ, B.dbar_sq]
    · apply negClass (totDbar01 B) (totDbar12 B) _ _ θ
      simp [totDbar01, hθ]
  · intro K _ hK
    refine ⟨⟨B1, 1, ?_, ?_, ?_, ?_, ?_⟩, ⟨B2, 1, 1, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    all_goals try solve
      | simp [B1, B2, exampleB, supported, LinearMap.mem_ker, totDR12, totDR23, totDbar12]
    · intro he
      obtain ⟨t, ht⟩ := (Submodule.Quotient.eq _).mp he
      change totDR01 (B1 (K := K)) t = (0, 1, 0) - (1, 0, 0) at ht
      have h₁ := congrArg Prod.fst ht
      have h₂ := congrArg (fun v => v.2.1) ht
      simp [B1, exampleB, supported, totDR01, Prod.fst_sub, Prod.snd_sub] at h₁ h₂
      exact hK (by linear_combination h₁ - h₂)
    · intro he
      obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
      change totDR12 (B2 (K := K)) v = (1, 0, 0, 0, 0, 0) at hv
      have h₁ := congrArg Prod.fst hv
      have h₂ := congrArg (fun w => w.2.1) hv
      have h₅ := congrArg (fun w => w.2.2.2.2.1) hv
      simp [B2, exampleB, supported, totDR12] at h₁ h₂ h₅
      simp [h₁, h₅] at h₂
    · intro he
      obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
      change totDbar01 (B2 (K := K)) t = (1, 0) at ht
      have h₁ := congrArg Prod.fst ht
      have h₂ := congrArg Prod.snd ht
      simp [B2, exampleB, supported, totDbar01] at h₁ h₂
      simp [h₂] at h₁
