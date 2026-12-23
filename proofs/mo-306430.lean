import OMAStatements.S_mo_306430

namespace MO306430

def pair : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ := LinearMap.mul _ _

lemma pair_apply (a b : ℤ) : pair a b = a * b := rfl

lemma bij (q : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ) (hq : ∀ a b, q a b = a * b) : Function.Bijective q := by
  constructor
  · intro a b h
    have := LinearMap.congr_fun h 1
    simpa [hq] using this
  · intro f
    refine ⟨f 1, ?_⟩
    ext
    simp [hq]

instance : pair.IsPerfPair :=
  ⟨bij pair pair_apply, bij pair.flip (by simp [pair_apply, mul_comm])⟩

def rt : Fin 2 ↪ ℤ := ⟨![2, -2], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩
def crt : Fin 2 ↪ ℤ := ⟨![1, -1], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩

lemma rt_apply (i : Fin 2) : rt i = ![2, -2] i := rfl
lemma crt_apply (i : Fin 2) : crt i = ![1, -1] i := rfl

def P : RootDatum (Fin 2) ℤ ℤ where
  toLinearMap := pair
  root := rt
  coroot := crt
  root_coroot_two i := by fin_cases i <;> simp [pair_apply, rt_apply, crt_apply]
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> simp [pair_apply, rt_apply, crt_apply]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> simp [pair_apply, rt_apply, crt_apply]

instance : P.IsReduced := ⟨fun i j _ => by
  fin_cases i <;> fin_cases j <;> simp [P, rt_apply]⟩

end MO306430

open MO306430

theorem OMA.solution : type_of% @OMA.S_mo_306430.main := by
  refine ⟨Fin 2, ℤ, ℤ, inferInstance, inferInstance, inferInstance, P, inferInstance,
    1, 2, 0, by norm_num, ⟨-1, ?_⟩, ?_⟩
  · rw [RootPairing.reflection_apply]
    simp [P, rt_apply, crt_apply, RootPairing.coroot', pair_apply]
  · simp [P, crt_apply, pair_apply]

