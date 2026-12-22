import OMAStatements.S_mo_401951
open Equiv
open OMA.S_mo_401951

lemma liftUnique : UniqueLift := by
    classical
    intro n k w block h
    let f (b : Fin k) : Fiber w b ≃o Fiber block b :=
      (Fintype.orderIsoFinOfCardEq (Fiber w b) rfl).symm.trans
        (Fintype.orderIsoFinOfCardEq (Fiber block b) (h b).symm)
    let p : Equiv.Perm (Fin n) :=
      (sigmaFiberEquiv w).symm.trans
        ((sigmaCongrRight (fun b => (f b).toEquiv)).trans (sigmaFiberEquiv block))
    have eval (b : Fin k) (x : Fiber w b) : p x.1 = (f b x).1 := by
      change ((f (w x.1)) ⟨x.1,rfl⟩).1 = (f b x).1
      rcases x with ⟨a,ha⟩
      subst b
      rfl
    refine ⟨p, ⟨?_, fun b => ⟨f b, eval b⟩⟩, ?_⟩
    · intro i
      exact (f (w i) ⟨i,rfl⟩).2
    · intro q hq
      apply ext
      intro i
      obtain ⟨o,ho⟩ := hq.2 (w i)
      have hu : o = f (w i) := Subsingleton.elim _ _
      rw [hu] at ho
      exact (ho ⟨i,rfl⟩).trans (eval (w i) ⟨i,rfl⟩).symm
lemma bijection : TableauBijection := by
  classical
  intro n k block R C hB hR hC
  let src := {p : Equiv.Perm (Fin n) // standard R C p ∧ IsLift (block ∘ p) block p}
  let dst := {w : Fin n → Fin k // contentOK w block ∧ semi R C w}
  have H (p : Equiv.Perm (Fin n)) (hm : IsLift (block ∘ p) block p)
      {i j : Fin n} (hij : i < j) (hb : block (p i) = block (p j)) : p i < p j := by
    obtain ⟨o,ho⟩ := hm.2 (block (p j))
    let a : Fiber (block ∘ p) (block (p j)) := ⟨i,hb⟩
    let b : Fiber (block ∘ p) (block (p j)) := ⟨j,rfl⟩
    calc
      p i = (o a).1 := ho a
      _ < (o b).1 := o.strictMono (show a < b from hij)
      _ = p j := (ho b).symm
  have hs (p : Equiv.Perm (Fin n)) (hm : IsLift (block ∘ p) block p) :
      standard R C p ↔ semi R C (block ∘ p) := by
    constructor
    · intro hp
      refine ⟨fun i j hr => hB (hp i j (Or.inl hr)).le, ?_⟩
      intro i j hc
      have hh := hp i j (Or.inr hc)
      refine lt_of_le_of_ne (hB hh.le) ?_
      intro he
      exact (lt_asymm hh (H p hm (hC i j hc) he.symm))
    · intro hw i j h
      rcases h with hr | hc
      · rcases (hw.1 i j hr).lt_or_eq with hh | hh
        · exact lt_of_not_ge (fun h => (not_lt_of_ge (hB h)) hh)
        · exact H p hm (hR i j hr) hh
      · exact lt_of_not_ge (fun h => (not_lt_of_ge (hB h)) (hw.2 i j hc))
  have hcard (p : Equiv.Perm (Fin n)) : contentOK (block ∘ p) block := by
    intro b
    exact Fintype.card_congr (p.subtypeEquiv (fun _ => Iff.rfl))
  let forward (p : src) : dst := ⟨block ∘ p.1, hcard p.1, (hs p.1 p.2.2).1 p.2.1⟩
  have bi : Function.Bijective forward := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have hw : block ∘ a.1 = block ∘ b.1 := congrArg Subtype.val hab
      exact (liftUnique _ block (hcard b.1)).unique (hw ▸ a.2.2) b.2.2
    · intro w
      obtain ⟨p,hp,_⟩ := liftUnique w.1 block w.2.1
      have he : block ∘ p = w.1 := funext hp.1
      have hm : IsLift (block ∘ p) block p := he ▸ hp
      have hw : semi R C (block ∘ p) := he ▸ w.2.2
      exact ⟨⟨p,(hs p hm).2 hw,hm⟩, Subtype.ext he⟩
  exact ⟨ofBijective forward bi, fun _ => rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_401951.main :=
  ⟨liftUnique, bijection, by decide +kernel⟩
