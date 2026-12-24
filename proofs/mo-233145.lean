import OMAStatements.S_mo_233145
import Mathlib

-- Problem: mo-233145
-- Upstream: https://mathoverflow.net/questions/233145
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_233145
open OMA.S_mo_233145 TensorProduct
abbrev K := ZMod 2
abbrev V := K × K
abbrev G := V ≃ₗ[K] V
def e : V := (1,0)
def f : V := (0,1)
def s : G := LinearEquiv.prodComm K K K
def t : G where
  toFun x := (x.1 + x.2, x.2)
  invFun x := (x.1 - x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by ext <;> simp; ring
  map_smul' a x := by ext <;> simp [mul_add]

def r : G →* (V →ₗ[K] V) where
  toFun g := g.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

lemma expand (v : V) : v.1 • e + v.2 • f = v := by
  ext <;> simp [e,f]

lemma simple : IsSimpleRep K G V r := by
  refine ⟨inferInstance, ?_⟩
  intro W h
  by_cases he : e ∈ W
  · right
    have hf : f ∈ W := h s e he
    apply top_unique
    intro v _
    exact expand v ▸ W.add_mem (W.smul_mem v.1 he) (W.smul_mem v.2 hf)
  left
  apply bot_unique
  intro v hv
  have zero : ∀ w ∈ W, w.2 = 0 := by
    intro w hw
    by_contra hn
    have one : w.2 = 1 := (show ∀ a : K, a ≠ 0 → a = 1 by decide) _ hn
    apply he
    have eq : r t w - w = e := by
      change (w.1 + w.2, w.2) - w = e
      ext <;> simp [e, one]
    rw [← eq]
    exact W.sub_mem (h t w hw) hw
  change v = 0
  exact Prod.ext (zero _ (h s v hv)) (zero v hv)

noncomputable def x := e ⊗ₜ[K] f
noncomputable def d := f ⊗ₜ[K] e - e ⊗ₜ[K] f
noncomputable abbrev R := tensorRep K G V V r r

lemma alt (a b : V) :
    b ⊗ₜ[K] a - a ⊗ₜ[K] b = (a.1*b.2 - a.2*b.1) • d := by
  conv_lhs =>
    rw [← expand a, ← expand b]
  simp only [add_tmul, tmul_add, ← smul_tmul', tmul_smul, d,
    smul_sub, sub_smul]
  module

lemma nz : d ≠ 0 := by
  intro h
  have z := congrArg (TensorProduct.map (LinearMap.fst K K K) (LinearMap.snd K K K)) h
  have y := congrArg (LinearMap.mul' K K) z
  simp [d,e,f] at y

lemma act (g : G) (a b : V) :
    R g (a ⊗ₜ[K] b) = g a ⊗ₜ[K] g b := by
  exact TensorProduct.map_tmul _ _ _ _

lemma bad : ¬ IsSemisimpleRep K G (TensorProduct K V V) R := by
  intro h
  let W := Submodule.span K ({d} : Set (TensorProduct K V V))
  have hd : d ∈ W := Submodule.subset_span (by simp)
  have inv : IsInvariant K G _ R W := by
    intro g v hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul]
    apply W.smul_mem
    unfold d
    rw [map_sub, act, act, alt]
    exact W.smul_mem _ hd
  obtain ⟨U,hu,hc⟩ := h W inv
  have fix : R s d = d := by
    unfold d
    rw [map_sub, act, act]
    change e ⊗ₜ[K] f - f ⊗ₜ[K] e = d
    have neg : (-1 : K) = 1 := by decide
    calc
      _ = (-1 : K) • d := by unfold d; module
      _ = d := by rw [neg, one_smul]
  obtain ⟨w,hw,u,hU,eq⟩ := Submodule.mem_sup.mp
    (show x ∈ W ⊔ U by rw [hc.sup_eq_top]; trivial)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have diff : R s x - x = d := by unfold x; rw [act]; rfl
  rw [← eq, map_add, map_smul, fix, add_sub_add_left_eq_sub] at diff
  apply nz
  apply Submodule.disjoint_def.mp hc.disjoint d hd
  rw [← diff]
  exact U.sub_mem (hu s u hU) hU

end OMA.Aux_mo_233145

open OMA.Aux_mo_233145 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233145.main) := by
  classical
  intro h
  let : Finite G := Finite.of_injective (fun g : G => (g : V → V))
    (fun _ _ h' => LinearEquiv.ext (congrFun h'))
  let := Fintype.ofFinite G
  exact bad (h K G V r simple)
