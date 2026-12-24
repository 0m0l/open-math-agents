import OMAStatements.S_mo_271706
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

open OMA.S_mo_271706

namespace OMA.P_mo_271706

noncomputable def ideleEquiv {m : Nat} {V : Type} (D : IdelicSetup m V) :
    AbGroupEquiv (ideleKG D) (piAbGroup (ideleKψ D)) := by
  classical
  let f : (ideleKG D).carrier → (piAbGroup (ideleKψ D)).carrier := fun x ψ =>
    ⟨fun w => (D.localEquiv w.1).toEquiv (x.1 w.1) ψ w.2, by
      obtain ⟨S, hS⟩ := x.2
      refine ⟨S.flatMap (fun v => (List.finRange (D.wCount ψ v)).map (fun j => ⟨v, j⟩)), ?_⟩
      rintro ⟨v,j⟩ hn
      apply (D.localUnit_iff v _).mp (hS v ?_) ψ j
      intro hv
      exact hn (List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨j, by simp, rfl⟩⟩)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext v
      apply (D.localEquiv v).toEquiv.injective
      funext ψ j
      exact congrArg (fun z : (piAbGroup (ideleKψ D)).carrier => (z ψ).1 ⟨v,j⟩) h
    · intro y
      choose S hS using fun ψ => (y ψ).2
      let x : (ideleKG D).carrier :=
        ⟨fun v => (D.localEquiv v).toEquiv.symm (fun ψ j => (y ψ).1 ⟨v,j⟩), by
          refine ⟨(List.finRange m).flatMap (fun ψ => (S ψ).map Sigma.fst), ?_⟩
          intro v hv
          apply (D.localUnit_iff v _).mpr
          intro ψ j
          change (D.U_loc ψ v j).mem
            ((D.localEquiv v).toEquiv ((D.localEquiv v).toEquiv.symm
              (fun ψ j => (y ψ).1 ⟨v,j⟩)) ψ j)
          rw [(D.localEquiv v).toEquiv.apply_symm_apply (fun ψ j => (y ψ).1 ⟨v,j⟩)]
          apply hS ψ ⟨v,j⟩
          intro hj
          exact hv (List.mem_flatMap.mpr ⟨ψ, by simp, List.mem_map.mpr ⟨⟨v,j⟩,hj,rfl⟩⟩)⟩
      refine ⟨x, ?_⟩
      funext ψ
      apply Subtype.ext
      funext w
      exact congrArg (fun z => z ψ w.2) ((D.localEquiv w.1).toEquiv.apply_symm_apply _)
  refine ⟨Equiv.ofBijective f hf, ?_⟩
  intro x y
  funext ψ
  apply Subtype.ext
  funext w
  exact congrArg (fun z => z ψ w.2) ((D.localEquiv w.1).map_mul (x.1 w.1) (y.1 w.1))

lemma mapInv {A B : AbGroup} (e : AbGroupEquiv A B) (x : A.carrier) :
    e.toEquiv (A.inv x) = B.inv (e.toEquiv x) := by
  have h := e.map_mul A.one (e.toEquiv.symm B.one)
  rw [A.one_mul, Equiv.apply_symm_apply, B.mul_comm, B.one_mul] at h
  have h' := e.map_mul (A.inv x) x
  rw [A.mul_left_inv, ← h] at h'
  have hh := congrArg (fun t => B.mul t (B.inv (e.toEquiv x))) h'.symm
  rw [B.mul_assoc, B.mul_comm (e.toEquiv x), B.mul_left_inv,
    B.mul_comm _ B.one, B.one_mul, B.one_mul] at hh
  exact hh

noncomputable def quotPi {I : Type} {A : AbGroup} {B : I → AbGroup}
    (e : AbGroupEquiv A (piAbGroup B)) (H : OMA.S_mo_271706.Subgroup A)
    (J : ∀ i, OMA.S_mo_271706.Subgroup (B i))
    (h : ∀ x, H.mem x ↔ ∀ i, (J i).mem (e.toEquiv x i)) :
    AbGroupEquiv (quotientAbGroup A H) (piAbGroup fun i => quotientAbGroup (B i) (J i)) := by
  classical
  have hr : ∀ x y : A.carrier, (modSetoid A H).r x y ↔
      ∀ i, (modSetoid (B i) (J i)).r (e.toEquiv x i) (e.toEquiv y i) := by
    intro x y
    change H.mem (A.mul x (A.inv y)) ↔ _
    rw [h, e.map_mul, mapInv e]
    rfl
  let f : (quotientAbGroup A H).carrier →
      (piAbGroup fun i => quotientAbGroup (B i) (J i)).carrier :=
    Quotient.lift (fun x i => Quotient.mk (modSetoid (B i) (J i)) (e.toEquiv x i))
      (fun x y hxy => funext fun i => Quotient.sound ((hr x y).mp hxy i))
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        intro he
        apply Quotient.sound
        apply (hr x y).mpr
        intro i
        exact Quotient.exact (congrFun he i)
  · intro y
    have hy : ∀ i, ∃ z, Quotient.mk (modSetoid (B i) (J i)) z = y i :=
      fun i => Quotient.exists_rep (y i)
    choose z hz using hy
    refine ⟨Quotient.mk (modSetoid A H) (e.toEquiv.symm z), ?_⟩
    funext i
    change Quotient.mk _ (e.toEquiv (e.toEquiv.symm z) i) = _
    rw [e.toEquiv.apply_symm_apply z]
    exact hz i
  · intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        funext i
        change Quotient.mk _ (e.toEquiv (A.mul x y) i) =
          Quotient.mk _ ((B i).mul (e.toEquiv x i) (e.toEquiv y i))
        rw [e.map_mul]
        rfl

end OMA.P_mo_271706

open OMA.P_mo_271706

theorem OMA.solution : type_of% @OMA.S_mo_271706.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro m V D
    let e := ideleEquiv D
    refine ⟨e, fun x ψ v j => rfl, ?_⟩
    intro P Q h
    let U : OMA.S_mo_271706.Subgroup (ideleKG D) := globalUnitSubgroup D.Gv D.Mv
    let W : ∀ ψ, OMA.S_mo_271706.Subgroup (ideleKψ D ψ) := fun ψ => globalUnitSubgroup
      (fun w : Σ v : V, Fin (D.wCount ψ v) => D.L ψ w.1 w.2)
      (fun w => D.U_loc ψ w.1 w.2)
    have hu : ∀ x, U.mem x ↔ ∀ ψ, (W ψ).mem (e.toEquiv x ψ) := by
      intro x
      exact ⟨fun hx ψ w => (D.localUnit_iff w.1 _).mp (hx w.1) ψ w.2,
        fun hx v => (D.localUnit_iff v _).mpr (fun ψ j => hx ψ ⟨v,j⟩)⟩
    refine ⟨quotPi e (mulSubgroup P U) (fun ψ => mulSubgroup (Q ψ) (W ψ)) ?_⟩
    intro x
    constructor
    · rintro ⟨p,u,hp,hu',rfl⟩ ψ
      exact ⟨e.toEquiv p ψ, e.toEquiv u ψ, (h p).mp hp ψ, (hu u).mp hu' ψ,
        congrFun (e.map_mul p u) ψ⟩
    · intro hx
      choose p u hp hu' he using hx
      refine ⟨e.toEquiv.symm p, e.toEquiv.symm u, ?_, ?_, ?_⟩
      · rw [h, e.toEquiv.apply_symm_apply p]; exact hp
      · rw [hu, e.toEquiv.apply_symm_apply u]; exact hu'
      · apply e.toEquiv.injective
        rw [e.map_mul]
        calc
          e.toEquiv x = (piAbGroup (ideleKψ D)).mul p u := funext he
          _ = _ := congrArg₂ (piAbGroup (ideleKψ D)).mul
            (e.toEquiv.apply_symm_apply p).symm (e.toEquiv.apply_symm_apply u).symm
  · intro Ω Ghat Y m mulΩ oneΩ invΩ actG actY orb rep hil hir hg hy hg1 hy1 horb hinv htrans
    choose s hs using htrans
    let F := fun f : {f : Ghat → Y // ∀ σ χ, f (actG σ χ) = actY σ (f χ)} =>
      fun ψ => (⟨f.1 (rep ψ), fun σ h => by
        rw [← f.2 σ (rep ψ), h]⟩ : {y : Y // ∀ σ, actG σ (rep ψ) = rep ψ → actY σ y = y})
    have comp : ∀ σ τ χ, actG σ (rep (orb χ)) = χ →
        actG τ (rep (orb χ)) = χ →
        actG (mulΩ (invΩ τ) σ) (rep (orb χ)) = rep (orb χ) := by
      intro σ τ χ hσ hτ
      calc
        _ = actG (invΩ τ) χ := by rw [hg, hσ]
        _ = actG (invΩ τ) (actG τ (rep (orb χ))) := congrArg (actG (invΩ τ)) hτ.symm
        _ = _ := by rw [← hg, hil, hg1]
    refine ⟨⟨F, ?_, ?_, ?_⟩⟩
    · intro y
      refine ⟨fun χ => actY (s χ) (y (orb χ)).1, ?_⟩
      intro σ χ
      have ho := hinv σ χ
      have hh : actG (mulΩ σ (s χ)) (rep (orb (actG σ χ))) = actG σ χ := by
        rw [ho, hg, hs]
      have hfix := (y (orb (actG σ χ))).2 _ (comp _ _ _ hh (hs _))
      rw [hy] at hfix
      have ht := congrArg (actY (s (actG σ χ))) hfix
      rw [← hy, hir, hy1, hy, ho] at ht
      change actY (s (actG σ χ)) (y (orb (actG σ χ))).1 =
        actY σ (actY (s χ) (y (orb χ)).1)
      rw [ho]
      exact ht.symm
    · intro f
      apply Subtype.ext
      funext χ
      change actY (s χ) (f.1 (rep (orb χ))) = f.1 χ
      rw [← f.2, hs]
    · intro y
      funext ψ
      apply Subtype.ext
      change actY (s (rep ψ)) (y (orb (rep ψ))).1 = (y ψ).1
      have hh := hs (rep ψ)
      rw [horb] at hh
      rw [horb]
      exact (y ψ).2 _ hh
  · refine ⟨fun ψ p => if ψ = 1 ∧ p = 7 then 2 else 1, ?_, ?_, by decide, by decide⟩
    · intro ψ p
      change 0 < (if ψ = 1 ∧ p = 7 then 2 else 1)
      split <;> decide
    · intro p
      simp
