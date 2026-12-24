import OMAStatements.S_mo_389010
import Mathlib
namespace OMA_H_O
open OMA.S_mo_389010
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
theorem blk (N : Module.End K V) (w : V) (x : V × K) : block N w x = (N x.1 + x.2 • w, 0) := by
  simp [block]
theorem blkpow (N : Module.End K V) (w : V) (k : ℕ) (x : V × K) :
    (block N w ^ (k+1)) x = ((N ^ k) (N x.1 + x.2 • w), 0) := by
  induction k with
  | zero => rw [zero_add, pow_one, blk, pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, blk, pow_succ' N k, Module.End.mul_apply]
    simp
end OMA_H_O
open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_389010.main := by
  intro K V _ _ _ N n hN
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [pow_zero]; exact LinearMap.ker_id
  · rw [hN]; exact LinearMap.ker_zero
  · intro i
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [pow_succ', Module.End.mul_apply, hv, map_zero]
    · intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rwa [pow_succ, Module.End.mul_apply] at hv
  · intro f g h
    apply Subtype.ext
    apply LinearMap.ext_ring
    exact congrArg Subtype.val h
  · rintro ⟨v, hv⟩
    rw [LinearMap.mem_ker] at hv
    refine ⟨⟨(LinearMap.id : K →ₗ[K] K).smulRight v, fun a => by simp [hv]⟩, ?_⟩
    apply Subtype.ext
    simp
  · intro w
    apply LinearMap.ext
    intro x
    rw [blkpow, hN]
    rfl
  · intro w u
    constructor
    · rintro ⟨T, h1, h2, h3⟩
      have h := h3 (0, 1)
      rw [blk, blk, h2] at h
      simp only [map_zero, zero_add, one_smul, h1] at h
      have h' := congrArg Prod.fst h
      simp only at h'
      exact ⟨(T (0,1)).1, by rw [h']; abel⟩
    · rintro ⟨t, ht⟩
      refine ⟨(LinearMap.fst K V K + ((LinearMap.id : K →ₗ[K] K).smulRight t).comp (LinearMap.snd K V K)).prod (LinearMap.snd K V K), ?_, ?_, ?_⟩
      · intro v; simp
      · intro x; simp
      · intro x
        rw [blk, blk]
        have : w = N t + u := by rw [ht]; abel
        subst this
        simp [add_assoc]
