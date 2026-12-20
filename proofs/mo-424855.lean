import OMAStatements.S_mo_424855
import Mathlib

open OMA.S_mo_424855 Module
open scoped TensorProduct

namespace Cond
noncomputable section

abbrev V := Fin 2 → ℂ
abbrev T := V ⊗[ℂ] V

def C : T ≃ₗ[ℂ] (Fin 2 → V) := TensorProduct.piScalarRight ℂ ℂ V (Fin 2)

lemma dim {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (S : Submodule ℂ X) (p : X → Y) (q : Y → X)
    (ha : ∀ x y, p (x+y) = p x + p y) (hs : ∀ (c : ℂ) x, p (c • x) = c • p x)
    (hm : ∀ y, q y ∈ S) (hl : ∀ x ∈ S, q (p x) = x) (hr : ∀ y, p (q y) = y) :
    finrank ℂ S = finrank ℂ Y :=
  LinearEquiv.finrank_eq (show S ≃ₗ[ℂ] Y from
    { toFun := fun x => p x
      invFun := fun y => ⟨q y, hm y⟩
      left_inv := fun x => Subtype.ext (hl x x.property)
      right_inv := hr
      map_add' := fun x y => ha x y
      map_smul' := fun c x => hs c x })

lemma ct (x y : V) (i j : Fin 2) : C (x ⊗ₜ[ℂ] y) i j = y i * x j := by simp [C]

lemma swap (x : T) (i j : Fin 2) :
    C (TensorProduct.comm ℂ V V x) i j = C x j i := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [ct, mul_comm]
  | add x y hx hy => simp [hx, hy]

lemma sym (x : T) : x ∈ sym2Space ↔ C x 0 1 = C x 1 0 := by
  simp only [sym2Space, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, LinearEquiv.coe_coe]
  change TensorProduct.comm ℂ V V x = x ↔ _
  simp only [← C.injective.eq_iff, funext_iff, swap]
  constructor
  · intro h
    exact h 1 0
  · intro h i j
    fin_cases i <;> fin_cases j <;> simp [h]

lemma ds : finrank ℂ sym2Space = 3 := by
  rw [dim sym2Space (fun x => ![C x 0 0, C x 0 1, C x 1 1])
    (fun y => C.symm ![![y 0, y 1], ![y 1, y 2]])]
  · simp
  · intro x y
    ext i
    fin_cases i <;> simp
  · intro c x
    ext i
    fin_cases i <;> simp
  · intro y
    simp [sym]
  · intro x hx
    apply C.injective
    ext i j
    fin_cases i <;> fin_cases j <;> simp [(sym x).mp hx]
  · intro y
    ext i
    fin_cases i <;> simp

lemma mono (x : T) :
    C (sym2Monodromy steinbergMonodromy x) =
    ![![C x 0 1 + C x 1 0, C x 1 1], ![C x 1 1, 0]] := by
  induction x using TensorProduct.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | tmul x y =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sym2Monodromy, ct, steinbergMonodromy]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring

variable {I : Type} [Group I] (ψ : I →* ℂ)

lemma ps (g : I) (x : T) :
    C (TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) x) =
    ![![C x 0 0, ψ g * C x 0 1], ![ψ g * C x 1 0, ψ g ^ 2 * C x 1 1]] := by
  induction x using TensorProduct.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | tmul x y =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ct, principalSeriesInertia] <;> ring
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_add]

lemma d1 (S : Submodule ℂ T)
    (h : ∀ x, x ∈ S ↔ C x 0 1 = 0 ∧ C x 1 0 = 0 ∧ C x 1 1 = 0) :
    finrank ℂ S = 1 := by
  rw [dim S (fun x => C x 0 0) (fun y => C.symm ![![y, 0], ![0, 0]])]
  · simp
  · simp
  · simp
  · simp [h]
  · intro x hx
    obtain ⟨a,b,c⟩ := (h x).mp hx
    apply C.injective
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,b,c]
  · simp

lemma d2 (S : Submodule ℂ T)
    (h : ∀ x, x ∈ S ↔ C x 0 1 = 0 ∧ C x 1 0 = 0) :
    finrank ℂ S = 2 := by
  rw [dim S (fun x => ![C x 0 0, C x 1 1]) (fun y => C.symm ![![y 0, 0], ![0, y 1]])]
  · simp
  · intro x y; ext i; fin_cases i <;> simp
  · intro c x; ext i; fin_cases i <;> simp
  · simp [h]
  · intro x hx
    obtain ⟨a,b⟩ := (h x).mp hx
    apply C.injective
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,b]
  · intro y; ext i; fin_cases i <;> simp

lemma fixzero {a : ℂ} (ha : a ≠ 1) {X : Type} [AddCommGroup X] [Module ℂ X]
    {x : X} (hx : a • x = x) : x = 0 := by
  have e : (a - 1) • x = 0 := by rw [sub_smul, one_smul, hx, sub_self]
  exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ha)

lemma dv (S : Submodule ℂ V) (h : ∀ x, x ∈ S ↔ x 1 = 0) : finrank ℂ S = 1 := by
  rw [dim S (fun x => x 0) (fun y => ![y, 0])]
  · simp
  · simp
  · simp
  · simp [h]
  · intro x hx; ext i; fin_cases i <;> simp [(h x).mp hx]
  · simp

lemma triv (g : I) : trivialInertia I g = LinearMap.id := rfl

lemma st (I : Type) [Group I] :
    localConductor2 (trivialInertia I) steinbergMonodromy = 1 := by
  unfold localConductor2
  rw [dv]
  · simp
  · intro x
    simp [triv, steinbergMonodromy, funext_iff, Fin.forall_fin_two]

lemma pv (hp : ∃ g, ψ g ≠ 1) : localConductor2 (principalSeriesInertia ψ) 0 = 1 := by
  unfold localConductor2
  rw [dv]
  · simp
  · intro x
    simp [LinearMap.mem_ker, sub_eq_zero, principalSeriesInertia, funext_iff,
      Fin.forall_fin_two, Matrix.vecHead, Matrix.vecTail]
    obtain ⟨g,hg⟩ := hp
    exact ⟨fun h => fixzero hg (h g), fun h => by simp [h]⟩

lemma ram (hp : ∃ g, ψ g ≠ 1) : sym2Conductor (trivialInertia I) 0 ψ = 3 := by
  unfold sym2Conductor
  rw [ds]
  have e : (⨅ g : I, LinearMap.ker (ψ g • TensorProduct.map
      (trivialInertia I g) (trivialInertia I g) - LinearMap.id)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨g,hg⟩ := hp
    apply fixzero hg
    simp [triv, sub_eq_zero, LinearMap.mem_ker] at hx
    exact hx g
  rw [e, inf_bot_eq, finrank_bot]

lemma st2 (I : Type) [Group I] :
    sym2Conductor (trivialInertia I) steinbergMonodromy (1 : I →* ℂ) = 2 := by
  unfold sym2Conductor
  rw [ds, d1]
  · intro x
    simp [triv, sym, LinearMap.mem_ker]
    have eq (z : T) : z = 0 ↔ C z = 0 := by simp
    rw [eq (sym2Monodromy steinbergMonodromy x), mono]
    simp [funext_iff, Fin.forall_fin_two]
    constructor
    · rintro ⟨h, a,b⟩
      rw [h] at a
      have z : C x 1 0 = 0 := by linear_combination a / 2
      exact ⟨h.trans z,z,b⟩
    · rintro ⟨a,b,c⟩
      simp [a,b,c]

lemma pmem (hp : ∃ g, ψ g ≠ 1) (x : T) :
    x ∈ sym2Space ⊓ LinearMap.ker (sym2Monodromy 0) ⊓
        ⨅ g : I, LinearMap.ker ((1 : I →* ℂ) g • TensorProduct.map
          (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) - LinearMap.id) ↔
    C x 0 1 = 0 ∧ C x 1 0 = 0 ∧ ∀ g, ψ g ^ 2 * C x 1 1 = C x 1 1 := by
  simp [sym, sym2Monodromy, LinearMap.mem_ker, sub_eq_zero]
  have eq (z : T) : z = x ↔ C z = C x := C.injective.eq_iff.symm
  simp only [eq, ps, funext_iff, Fin.forall_fin_two]
  simp
  constructor
  · rintro ⟨h,hs⟩
    obtain ⟨g,hg⟩ := hp
    have z : C x 0 1 = 0 := fixzero hg (hs g).1
    exact ⟨z,h.symm.trans z,fun g => (hs g).2.2⟩
  · rintro ⟨a,b,c⟩
    simp [a,b,c]

open scoped Classical in
lemma pc (hp : ∃ g, ψ g ≠ 1) :
    sym2Conductor (principalSeriesInertia ψ) 0 (1 : I →* ℂ) =
      if ∀ g, ψ g ^ 2 = 1 then 1 else 2 := by
  classical
  unfold sym2Conductor
  rw [ds]
  split
  · next h =>
      rw [d2]
      intro x
      rw [pmem ψ hp]
      simp [h]
  · next h =>
      rw [d1]
      intro x
      rw [pmem ψ hp]
      obtain ⟨g,hg⟩ := not_forall.mp h
      exact and_congr_right' (and_congr_right'
        ⟨fun a => fixzero hg (a g), fun a => by simp [a]⟩)

lemma glob {N M : ℕ} (hn : N.Prime) (hm : Squarefree M) (hc : N.Coprime M)
    (a b : ℕ) : globalConductor N M a b = N ^ a * M ^ b := by
  have hnM : N ∉ M.primeFactors := fun h =>
    (hn.coprime_iff_not_dvd.mp hc) (Nat.mem_primeFactors.mp h).2.1
  unfold globalConductor
  rw [Nat.primeFactors_mul hn.ne_zero hm.ne_zero, hn.primeFactors,
    Finset.singleton_union, Finset.prod_insert hnM, if_pos rfl]
  congr 1
  calc
    _ = ∏ p ∈ M.primeFactors, p ^ b := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [if_neg (show p ≠ N from fun e => hnM (e ▸ hp))]
    _ = M ^ b := by rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hm]

end
end Cond

open Cond in
theorem OMA.solution : type_of% @OMA.S_mo_424855.main := by
  classical
  intro N M hn hm hc I J _ _ χ hχ η hη ψ hp
  have he : χ = 1 := MonoidHom.ext hχ
  subst χ
  have ne : N ^ 2 * M ^ 3 ≠ N * M ^ 3 := by
    have lt : N < N ^ 2 := by
      simpa [sq] using Nat.mul_lt_mul_of_pos_left hn.one_lt hn.pos
    exact (Nat.mul_lt_mul_of_pos_right lt (pow_pos (Nat.pos_of_ne_zero hm.ne_zero) 3)).ne'
  rw [st, st2, ram η hη, pv ψ hp, pc ψ hp, glob hn squarefree_one (Nat.coprime_one_right N)]
  rw [glob hn hm hc, glob hn hm hc]
  simp only [one_pow, mul_one, true_and]
  have nr := Ne.symm ne
  by_cases h : ∀ g, ψ g ^ 2 = 1
  · rw [if_pos h, pow_one]
    have nh : ¬ ∃ g, ψ g ^ 2 ≠ 1 := fun ⟨g,hg⟩ => hg (h g)
    tauto
  · rw [if_neg h]
    have ex := not_forall.mp h
    tauto
