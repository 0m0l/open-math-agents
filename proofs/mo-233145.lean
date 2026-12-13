import OMAStatements.S_mo_233145
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_233145
open scoped TensorProduct

namespace OMA.P_mo_233145

abbrev K := ZMod 2
abbrev V := K × K
abbrev G := V ≃ₗ[K] V
abbrev T := TensorProduct K V V

def e : V := (1, 0)
def f : V := (0, 1)
def swap : G := LinearEquiv.prodComm K K K
def shear : G := LinearEquiv.transvection (f := LinearMap.snd K K K) (v := e) rfl

noncomputable def cross : T := e ⊗ₜ[K] f + f ⊗ₜ[K] e

def rho : G →* (V →ₗ[K] V) := LinearEquiv.automorphismGroup.toLinearMapMonoidHom
noncomputable def act : G →* (T →ₗ[K] T) := tensorRep K G V V rho rho

lemma vector_cases (v : V) : v = 0 ∨ v = e ∨ v = f ∨ v = e + f := by
  have two : ∀ a : K, a = 0 ∨ a = 1 := by decide
  obtain ⟨a, b⟩ := v
  rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;>
    simp [e, f, Prod.mk_add_mk]

lemma simple : IsSimpleRep K G V rho := by
  refine ⟨inferInstance, ?_⟩
  intro W hW
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨v, hv, hn⟩ := W.ne_bot_iff.mp h
  have swap_e : swap e = f := rfl
  have swap_f : swap f = e := rfl
  have shear_f : shear f = e + f := by
    change f + (1 : K) • e = e + f
    simpa only [one_smul] using add_comm f e
  have he : e ∈ W := by
    rcases vector_cases v with rfl | rfl | rfl | rfl
    · exact (hn rfl).elim
    · exact hv
    · have hs : swap f ∈ W := hW swap f hv
      rwa [swap_f] at hs
    · have hh : shear (e + f) = f := by
        have hs : shear e = e := rfl
        have hd : e + e = 0 := by decide
        rw [map_add, hs, shear_f, ← add_assoc, hd, zero_add]
      have hf : shear (e + f) ∈ W := hW shear _ hv
      rw [hh] at hf
      have hs : swap f ∈ W := hW swap f hf
      rwa [swap_f] at hs
  have hf : swap e ∈ W := hW swap e he
  rw [swap_e] at hf
  apply top_unique
  intro x _
  rcases vector_cases x with rfl | rfl | rfl | rfl
  · exact W.zero_mem
  · exact he
  · exact hf
  · exact W.add_mem he hf

lemma double_zero (x : T) : x + x = 0 := by
  have h : (1 : K) + 1 = 0 := by decide
  simpa only [add_smul, one_smul, zero_smul] using congrArg (fun a : K => a • x) h

lemma act_tmul (g : G) (x y : V) : act g (x ⊗ₜ[K] y) = g x ⊗ₜ[K] g y :=
  TensorProduct.map_tmul _ _ _ _

lemma cross_fixed (g : G) : act g cross = cross := by
  have he0 : g e ≠ 0 := fun h => (by decide : e ≠ 0) (g.injective (h.trans (map_zero g).symm))
  have hf0 : g f ≠ 0 := fun h => (by decide : f ≠ 0) (g.injective (h.trans (map_zero g).symm))
  have hne : g e ≠ g f := fun h => (by decide : e ≠ f) (g.injective h)
  conv_lhs => rw [cross, map_add, act_tmul, act_tmul]
  rcases vector_cases (g e) with he | he | he | he
  · exact (he0 he).elim
  all_goals
    rcases vector_cases (g f) with hf | hf | hf | hf
    · exact (hf0 hf).elim
    all_goals rw [he, hf] at hne ⊢
    all_goals try exact (hne rfl).elim
    all_goals
      try simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
      first
      | (unfold cross; abel; done)
      | (rw [← add_zero cross, ← double_zero (e ⊗ₜ[K] e)]; unfold cross; abel; done)
      | (rw [← add_zero cross, ← double_zero (f ⊗ₜ[K] f)]; unfold cross; abel; done)

lemma cross_ne : cross ≠ 0 := by
  intro h
  let p := TensorProduct.map (LinearMap.fst K K K) (LinearMap.snd K K K)
  have hz := congrArg (fun t => TensorProduct.lid K K (p t)) h
  simpa [p, cross, e, f, TensorProduct.map_tmul, TensorProduct.lid_tmul] using hz

lemma not_semisimple : ¬ IsSemisimpleRep K G T act := by
  intro hs
  let W := Submodule.span K {cross}
  have fixed (g : G) (w : T) (hw : w ∈ W) : act g w = w := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, cross_fixed]
  obtain ⟨U, hU, hc⟩ := hs W (fun g w hw => (fixed g w hw).symm ▸ hw)
  have diff (t : T) : act shear t - t ∈ U := by
    have ht : t ∈ W ⊔ U := by rw [hc.sup_eq_top]; trivial
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp ht
    rw [map_add, fixed shear w hw, add_sub_add_left_eq_sub]
    exact U.sub_mem (hU shear u hu) hu
  have he : shear e = e := rfl
  have hf : shear f = e + f := by
    change f + (1 : K) • e = e + f
    simpa only [one_smul] using add_comm f e
  have hd : e ⊗ₜ[K] e ∈ U := by
    convert diff (e ⊗ₜ[K] f) using 1
    rw [act_tmul, he, hf, TensorProduct.tmul_add]
    abel
  have hdc : cross + e ⊗ₜ[K] e ∈ U := by
    convert diff (f ⊗ₜ[K] f) using 1
    rw [act_tmul, hf]
    simp only [cross, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  have hu : cross ∈ U := by simpa using U.sub_mem hdc hd
  have hw : cross ∈ W := Submodule.mem_span_singleton_self _
  exact cross_ne (Submodule.disjoint_def.mp hc.disjoint cross hw hu)

end OMA.P_mo_233145

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233145.main) := by
  intro h
  open OMA.P_mo_233145 in
  haveI : Finite G := Finite.of_injective (fun g : G => (g : V → V)) DFunLike.coe_injective
  open OMA.P_mo_233145 in
  letI : Fintype G := Fintype.ofFinite G
  exact OMA.P_mo_233145.not_semisimple (h _ _ _ _ OMA.P_mo_233145.simple)
