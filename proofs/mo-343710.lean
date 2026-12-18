import OMAStatements.S_mo_343710
import Mathlib

-- Problem: mo-343710
-- Upstream: https://mathoverflow.net/questions/343710
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_343710
open scoped Pointwise

namespace OMA.Aux_mo_343710

lemma scale {I : Type} (n : ℤ) (x : I → ℤ) : smulIntChain n x = n • x := by
  funext i
  simp [smulIntChain, Pi.smul_apply]

lemma diagonal {D F : Type} (u v : ChainW D F) (h : smithProj u = smithProj v) :
    ∃ b, smithTransfer b = addW u v := by
  refine ⟨((addW u v).1, (addW u v).2.1), ?_⟩
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  have e := congrFun h i
  simp only [smithProj, smithTransfer, addW, f2Add] at e ⊢
  cases a : u.2.1 i <;> cases b : u.2.2 i <;> cases c : v.2.1 i <;>
    cases d : v.2.2 i <;> simp_all

lemma cancel {D F : Type} (u v : ChainW D F) : addW (addW u v) v = u := by
  ext i <;> simp [addW, f2Add]

end OMA.Aux_mo_343710

open OMA.Aux_mo_343710

theorem OMA.solution : type_of% @OMA.S_mo_343710.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D₀ F₀ D₁ F₁ D₂ F₂ p q s t a b hp hq hpq hs ht ha hb es ea w hw
    have hr : a (smithProj w) = f2Zero := by
      rw [← ha, hw]
      rfl
    obtain ⟨r, hr'⟩ := ea _ hr
    let v : ChainW D₂ F₂ := (f2Zero, r, f2Zero)
    have hv : smithProj v = r := by funext i; simp [v, smithProj, f2Add, f2Zero]
    obtain ⟨x, hx⟩ := diagonal w (q v) (by rw [hb, hv, hr'])
    have he : smithTransfer (s x) = zeroW := by
      rw [← hs, hx, hp, hw, hpq]
      rfl
    have hz : s x = zeroB := congrArg (fun y : ChainW D₀ F₀ => (y.1, y.2.1)) he
    obtain ⟨y, hy⟩ := es _ hz
    exact ⟨addW (smithTransfer y) v, by rw [hq, ht, hy, hx, cancel]⟩
  · intro I₀ I₁ I₂ p q a b hp hn hpq ha hb ea z hz
    obtain ⟨y, hy⟩ := ea (mod2Chain z) (by rw [← ha, hz]; rfl)
    let w : I₂ → ℤ := fun i => if y i then 1 else 0
    have hw : mod2Chain w = y := by
      funext i
      cases h : y i <;> simp [mod2Chain, w, h]
    let x := fun i => (z i - q w i) / 2
    have e (i) : z i = q w i + 2 * x i := by
      have h := congrFun ((hb w).trans (by rw [hw, hy])) i
      simp [mod2Chain] at h
      dsimp [x]
      omega
    refine ⟨w, x, ?_, e⟩
    have he : addIntChain x x = addIntChain z (negIntChain (q w)) := by
      funext i
      simp only [addIntChain, negIntChain]
      have := e i
      omega
    have h := congrArg p he
    rw [hp, hp, hn, hpq, hz] at h
    funext i
    have hi := congrFun h i
    simp only [addIntChain, negIntChain, zeroIntChain] at hi ⊢
    omega
  · intro I B m g c h0 ha hn h
    let A : AddSubgroup (I → ℤ) :=
      { carrier := B
        zero_mem' := h0
        add_mem' := fun {x y} => ha x y
        neg_mem' := fun {x} => hn x }
    let U := AddSubgroup.toIntSubmodule A
    let S := Set.range (fun i : Fin m => g i.val)
    let P := Submodule.span ℤ S
    let J : Ideal ℤ := Ideal.span {2}
    have gen (i) (hi : i < m) : g i ∈ P := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have inc : P ≤ U ⊔ J • P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have comb (k) (hk : k ≤ m) : intLinComb (c i.val) g k ∈ P := by
        induction k with
        | zero => exact P.zero_mem
        | succ k ih =>
          rw [intLinComb, scale]
          exact P.add_mem (ih (by omega)) (P.smul_mem _ (gen k (by omega)))
      have rel := h i.val i.isLt
      rw [scale] at rel
      refine Submodule.mem_sup.mpr ⟨_, show g i.val + -((2 : ℤ) • intLinComb (c i.val) g m) ∈ U from rel,
        _, Submodule.smul_mem_smul (show (2 : ℤ) ∈ J from Ideal.subset_span (by simp))
          (comb m le_rfl), ?_⟩
      simp
    have fg : P.FG := Submodule.fg_span (Set.finite_range _)
    obtain ⟨n, hn', ann⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup fg le_rfl inc
    have hd : (2 : ℤ) ∣ n - 1 := Ideal.mem_span_singleton.mp hn'
    refine ⟨n, by omega, ?_⟩
    intro i hi
    rw [scale]
    exact ann (Submodule.smul_mem_pointwise_smul _ n P (gen i hi))
