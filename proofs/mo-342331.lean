import OMAStatements.S_mo_342331
import Mathlib

-- Problem: mo-342331
-- Upstream: https://mathoverflow.net/questions/342331
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_342331
open OMA.S_mo_342331
abbrev K := ZMod 2
abbrev V := ℕ → K
abbrev D := V →ₗ[K] K
abbrev N := Multiplicative K
abbrev H := Multiplicative (D × V)

structure G where
  x : D
  y : V
  z : K

instance : Group G where
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x b.y⟩
  one := ⟨0, 0, 0⟩
  inv a := ⟨-a.x, -a.y, -a.z + a.x a.y⟩
  mul_assoc a b c := by
    change G.mk (a.x + b.x + c.x) (a.y + b.y + c.y)
      (a.z + b.z + a.x b.y + c.z + (a.x + b.x) c.y) =
      G.mk (a.x + (b.x + c.x)) (a.y + (b.y + c.y))
      (a.z + (b.z + c.z + b.x c.y) + a.x (b.y + c.y))
    simp only [LinearMap.add_apply, map_add]
    congr 1 <;> abel
  one_mul a := by
    change G.mk (0 + a.x) (0 + a.y) (0 + a.z + (0 : D) a.y) = a
    simp
  mul_one a := by
    change G.mk (a.x + 0) (a.y + 0) (a.z + 0 + a.x 0) = a
    simp
  inv_mul_cancel a := by
    change G.mk (-a.x + a.x) (-a.y + a.y) (-a.z + a.x a.y + a.z + (-a.x) a.y) =
      G.mk 0 0 0
    simp only [LinearMap.neg_apply]
    congr 1 <;> abel

def inc : N →* G where
  toFun t := ⟨0, 0, t.toAdd⟩
  map_one' := rfl
  map_mul' a b := by
    change G.mk 0 0 (a.toAdd + b.toAdd) =
      G.mk (0 + 0) (0 + 0) (a.toAdd + b.toAdd + (0 : D) 0)
    simp

def proj : G →* H where
  toFun a := Multiplicative.ofAdd (a.x, a.y)
  map_one' := rfl
  map_mul' _ _ := rfl

def t : N := Multiplicative.ofAdd (1 : K)
def X (i : ℕ) : G := ⟨LinearMap.proj i, 0, 0⟩
def Y (j : ℕ) : G := ⟨0, Pi.single j 1, 0⟩

lemma rel (i j : ℕ) : X i * Y j = (Y j * X i) * inc (if i = j then t else 1) := by
  change G.mk ((X i).x + 0) (0 + (Y j).y) (0 + 0 + (Y j).y i) =
    G.mk (0 + (X i).x + 0) ((Y j).y + 0 + 0)
      (0 + 0 + (0 : D) 0 + (if i = j then t else 1).toAdd + (0 + (X i).x) 0)
  by_cases h : i = j <;> simp [Y, h, t]

lemma killed {n : ℕ} (r : G →* (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    r (inc t) = 1 := by
  by_contra hn
  have li : LinearIndependent ℂ (fun j => (r (Y j)).val) := by
    rw [linearIndependent_iff']
    intro s f hf i hi
    let A := (r (X i)).val
    let B := fun j => (r (Y j)).val
    have hz : ∑ j ∈ s, f j • (A * B j - B j * A) = 0 := by
      change ∑ j ∈ s, f j • B j = 0 at hf
      have e : A * (∑ j ∈ s, f j • B j) - (∑ j ∈ s, f j • B j) * A = 0 := by rw [hf, mul_zero, zero_mul, sub_self]
      simpa only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub, Finset.sum_sub_distrib] using e
    rw [Finset.sum_eq_single_of_mem i hi] at hz
    · rcases smul_eq_zero.mp hz with h | h
      · exact h
      have he : r (X i * Y i) = r (Y i * X i) := by
        rw [map_mul, map_mul]
        exact Units.ext (sub_eq_zero.mp h)
      rw [rel, if_pos rfl, map_mul] at he
      exact (hn (mul_left_cancel (he.trans (mul_one _).symm))).elim
    · intro j _ hj
      have he := congrArg r (rel i j)
      rw [if_neg (Ne.symm hj), map_one, mul_one, map_mul, map_mul] at he
      have hc : A * B j = B j * A := congrArg Units.val he
      rw [hc, sub_self, smul_zero]
  have := li.finite
  exact not_finite ℕ

noncomputable def signRep : N →* (Matrix (Fin 1) (Fin 1) ℂ)ˣ where
  toFun a := if a.toAdd = 0 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    change (if a.toAdd + b.toAdd = 0 then 1 else -1 : (Matrix (Fin 1) (Fin 1) ℂ)ˣ) =
      (if a.toAdd = 0 then 1 else -1) * (if b.toAdd = 0 then 1 else -1)
    generalize a.toAdd = x
    generalize b.toAdd = y
    fin_cases x <;> fin_cases y
    · exact (one_mul _).symm
    · exact (one_mul _).symm
    · exact (mul_one _).symm
    · change (1 : (Matrix (Fin 1) (Fin 1) ℂ)ˣ) = -1 * -1
      simp

noncomputable def ev (a : N) : CompletionPoints N :=
  (Pi.evalAlgHom ℂ (fun _ : N => ℂ) a).comp (coordinateAlgebra N).val

end OMA.Aux_mo_342331

open OMA.Aux_mo_342331 OMA.S_mo_342331 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342331.main) := by
  intro h
  have hi : Function.Injective inc := by
    intro a b hab
    exact congrArg (fun g : G => Multiplicative.ofAdd g.z) hab
  have hp : Function.Surjective proj := by
    intro a
    exact ⟨⟨a.toAdd.1, a.toAdd.2, 0⟩, rfl⟩
  have he : inc.range = proj.ker := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      rfl
    · intro ha
      change proj a = 1 at ha
      have hx : a.x = 0 := congrArg (fun u : H => u.toAdd.1) ha
      have hy : a.y = 0 := congrArg (fun u : H => u.toAdd.2) ha
      refine ⟨Multiplicative.ofAdd a.z, ?_⟩
      change G.mk 0 0 a.z = a
      rw [← hx, ← hy]
  have eq : completionMap inc (ev t) = completionMap inc (ev 1) := by
    have le : coordinateAlgebra G ≤
        (Pi.evalAlgHom ℂ (fun _ : G => ℂ) (inc t)).equalizer
          (Pi.evalAlgHom ℂ (fun _ : G => ℂ) (inc 1)) := by
      apply Algebra.adjoin_le
      rintro f ⟨n, r, a, b, rfl⟩
      change (r (inc t)).val a b = (r (inc 1)).val a b
      rw [killed, map_one, map_one]
    exact AlgHom.ext fun f => le f.property
  have bad := h N G H inc proj hi hp he eq
  let f : coordinateAlgebra N :=
    ⟨fun a => (signRep a).val 0 0, Algebra.subset_adjoin ⟨1, signRep, 0, 0, rfl⟩⟩
  have e := DFunLike.congr_fun bad f
  change (signRep t).val 0 0 = (signRep 1).val 0 0 at e
  rw [map_one] at e
  norm_num [signRep, t] at e
