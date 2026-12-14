import OMAStatements.S_mo_202688
import Mathlib

open OMA.S_mo_202688

namespace Sol202688

theorem eps_mul (k : Type) [Field k] (z : DualNumber k) :
    DualNumber.eps * z = TrivSqZeroExt.inr z.fst := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul, TrivSqZeroExt.fst_inr]
  · rw [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, zero_mul, zero_add,
      one_mul, TrivSqZeroExt.snd_inr]

theorem tm_ext {k : Type} {x y : TrivialMod k} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simp only [TrivialMod.mk.injEq]
  exact h

end Sol202688

theorem OMA.solution : type_of% @OMA.S_mo_202688.main := by
  intro k _
  have mem_range : ∀ z : DualNumber k, z ∈ LinearMap.range (mulEps k) ↔ z.fst = 0 := by
    intro z
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      show (DualNumber.eps * y).fst = 0
      rw [Sol202688.eps_mul, TrivSqZeroExt.fst_inr]
    · intro h
      refine ⟨TrivSqZeroExt.inl z.snd, ?_⟩
      show DualNumber.eps * TrivSqZeroExt.inl z.snd = z
      rw [Sol202688.eps_mul, TrivSqZeroExt.fst_inl]
      exact TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_inr, h])
        (by rw [TrivSqZeroExt.snd_inr])
  have mem_ker : ∀ z : DualNumber k, z ∈ LinearMap.ker (mulEps k) ↔ z.fst = 0 := by
    intro z
    rw [LinearMap.mem_ker]
    show DualNumber.eps * z = 0 ↔ z.fst = 0
    rw [Sol202688.eps_mul]
    constructor
    · intro h
      have h' := congrArg TrivSqZeroExt.snd h
      rw [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at h'
      exact h'
    · intro h
      rw [h]
      exact TrivSqZeroExt.inr_zero _
  have mem_ker_aug : ∀ z : DualNumber k, z ∈ LinearMap.ker (augMap k) ↔ z.fst = 0 := by
    intro z
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      exact congrArg TrivialMod.val h
    · intro h
      show (⟨z.fst⟩ : TrivialMod k) = ⟨0⟩
      rw [h]
  refine ⟨Submodule.ext fun z => (mem_range z).trans (mem_ker z).symm,
    Submodule.ext fun z => (mem_range z).trans (mem_ker_aug z).symm, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨TrivSqZeroExt.inl x.val, Sol202688.tm_ext rfl⟩
  · intro f
    apply LinearMap.ext
    intro z
    show f (DualNumber.eps * z) = 0
    have h : f (DualNumber.eps • z) = DualNumber.eps • f z := f.map_smul _ _
    rw [smul_eq_mul] at h
    rw [h]
    apply Sol202688.tm_ext
    show (DualNumber.eps : DualNumber k).fst * (f z).val = 0
    rw [DualNumber.fst_eps, zero_mul]
  · refine ⟨{ toFun := fun f => (f 1).val
              invFun := fun c =>
                { toFun := fun z => ⟨z.fst * c⟩
                  map_add' := fun x y => Sol202688.tm_ext (by
                    show (x + y).fst * c = x.fst * c + y.fst * c
                    rw [TrivSqZeroExt.fst_add, add_mul])
                  map_smul' := fun r x => Sol202688.tm_ext (by
                    show (r * x).fst * c = r.fst * (x.fst * c)
                    rw [TrivSqZeroExt.fst_mul, mul_assoc]) }
              left_inv := ?_
              right_inv := ?_ }⟩
    · intro f
      apply LinearMap.ext
      intro z
      have h : f (z • (1 : DualNumber k)) = z • f 1 := f.map_smul _ _
      rw [smul_eq_mul, mul_one] at h
      exact h.symm
    · intro c
      show (1 : DualNumber k).fst * c = c
      rw [TrivSqZeroExt.fst_one, one_mul]
  · rintro ⟨s, hs⟩
    have h1 := hs ⟨1⟩
    have hfst : (s ⟨1⟩).fst = 1 := congrArg TrivialMod.val h1
    have h0 : (DualNumber.eps : DualNumber k) • (⟨1⟩ : TrivialMod k) = 0 := by
      apply Sol202688.tm_ext
      show (DualNumber.eps : DualNumber k).fst * 1 = 0
      rw [DualNumber.fst_eps, zero_mul]
    have h2 : s ((DualNumber.eps : DualNumber k) • (⟨1⟩ : TrivialMod k))
        = DualNumber.eps • s ⟨1⟩ := s.map_smul _ _
    rw [h0, map_zero, smul_eq_mul, Sol202688.eps_mul, hfst] at h2
    have h3 := congrArg TrivSqZeroExt.snd h2
    rw [TrivSqZeroExt.snd_zero, TrivSqZeroExt.snd_inr] at h3
    exact zero_ne_one h3
