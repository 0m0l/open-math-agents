import OMAStatements.S_mo_470917

-- Credit: @pankajarm

open OMA.S_mo_470917

namespace OMA.P_mo_470917

def walkProduct {V G : Type*} {T : SimpleGraph V} [Group G] (g : V → V → G) :
    {u v : V} → T.Walk u v → G
  | _, _, .nil => 1
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ _ p => g u w * walkProduct g p

theorem walkProduct_concat {V G : Type*} {T : SimpleGraph V} [Group G] (g : V → V → G)
    {u v w : V} (p : T.Walk u v) (e : T.Adj v w) :
    walkProduct g (p.concat e) = walkProduct g p * g v w := by
  induction p with
  | nil => simp [SimpleGraph.Walk.concat, SimpleGraph.Walk.append, walkProduct]
  | cons _ _ ih =>
    simp only [SimpleGraph.Walk.concat, SimpleGraph.Walk.append, walkProduct] at ih ⊢
    rw [ih, mul_assoc]

end OMA.P_mo_470917

open OMA.P_mo_470917

theorem OMA.solution : type_of% @OMA.S_mo_470917.main := by
  constructor
  · intro V T hT G _ g hg
    classical
    let root : V := hT.connected.nonempty.some
    choose p hp using fun v => (hT.existsUnique_path root v).exists
    refine ⟨fun v => (walkProduct g (p v))⁻¹, ?_⟩
    intro u v huv
    simp only [inv_inv]
    by_cases hv : v ∈ (p u).support
    · have he := hT.isAcyclic.path_concat (hp v) (hp u) huv.symm hv
      rw [he, walkProduct_concat, hg u v huv]
      simp [mul_inv_rev, mul_assoc]
    · have hu := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (hp v) (hp u) huv.symm hv
      have he := hT.isAcyclic.path_concat (hp u) (hp v) huv hu
      rw [he, walkProduct_concat, ← mul_assoc, inv_mul_cancel, one_mul]
  constructor
  · intro G _ _ _ I g
    exact ⟨fun i => PathConnectedSpace.somePath 1 (g i)⟩
  · intro B G P F _ _ _ π hπ φ hbase hequiv s
    let normalize : P × F → B × F :=
      fun (p, f) => ((φ p).1, (φ p).2⁻¹ • f)
    let repr : B × F → P × F :=
      fun (b, f) => (φ.symm (b, 1), f)
    have hlift : ∀ a b, s.r a b → normalize a = normalize b := by
      rintro ⟨p, f⟩ ⟨q, k⟩ ⟨g, hq, hk⟩
      change g • p = q at hq
      change g • f = k at hk
      subst q
      subst k
      simp only [normalize, hequiv, mul_inv_rev, mul_smul, inv_smul_smul]
    let ψ : Quotient s ≃ B × F :=
      { toFun := Quotient.lift normalize hlift
        invFun := fun y => Quotient.mk s (repr y)
        left_inv := by
          intro x
          induction x using Quotient.inductionOn with
          | _ a =>
            rcases a with ⟨p, f⟩
            apply Quotient.sound
            change ∃ g : G, g • φ.symm ((φ p).1, 1) = p ∧
              g • ((φ p).2⁻¹ • f) = f
            refine ⟨(φ p).2, φ.injective ?_, smul_inv_smul _ _⟩
            rw [hequiv, φ.apply_symm_apply, mul_one]
        right_inv := by
          rintro ⟨b, f⟩
          change ((φ (φ.symm (b, 1))).1, (φ (φ.symm (b, 1))).2⁻¹ • f) = (b, f)
          simp }
    exact ⟨ψ, fun p _ => hbase p⟩
