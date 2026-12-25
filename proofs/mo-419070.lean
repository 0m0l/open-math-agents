import OMAStatements.S_mo_419070

/-!
Source: https://mathoverflow.net/questions/419070
Credit: @Kay0k1

Exact structural characterization of the equality H_Cant = WF in any
set-theoretic structure (M, mem) equipped with a Cantorian predicate
Cant : M -> Prop.

Define:
  WF x    := Acc mem x
  HCant x := forall y, Relation.ReflTransGen mem y x -> Cant y

We prove:
1. HCant = WF if and only if every well-founded set is Cantorian and every
   hereditarily Cantorian set is well-founded.
2. HCant is transitive (closed under mem) and any Cantorian Quine atom
   (mem q q and Cant q) strictly separates HCant from WF (q in HCant and
   not WF q), so H_Cant = WF rules out all Cantorian Quine atoms.
3. More generally, any descending mem-chain f : Nat -> M whose terms are
   all Cantorian witnesses f 0 in HCant and not WF (f 0).
4. Conversely, if every nonempty subset of HCant admits a mem-minimal
   element, then HCant is contained in WF.

Scope: general structural characterization of H_Cant = WF in membership
structures (including models of NFU); does not determine the consistency
strength of NFU + (WF |= ZFC) + H_Cant = WF.
-/

open OMA.S_mo_419070

theorem OMA.solution : type_of% @OMA.S_mo_419070.main := by
  intro M mem Cant WF HCant
  have htrans : ∀ x y, HCant x → mem y x → HCant y := by
    intro x y hx hy z hzy
    exact hx z (Relation.ReflTransGen.tail hzy hy)
  refine ⟨?_, htrans, ?_, ?_, ?_⟩
  · constructor
    · intro heq
      constructor
      · intro x hx
        have hxc : HCant x := heq.symm ▸ hx
        exact hxc x Relation.ReflTransGen.refl
      · intro x hx
        exact heq ▸ hx
    · rintro ⟨h1, h2⟩
      funext x
      apply propext
      constructor
      · exact h2 x
      · intro hx
        induction hx with
        | intro a ha ih =>
          intro y hya
          cases hya with
          | refl => exact h1 a (Acc.intro a ha)
          | tail h1' h2' =>
            exact ih _ h2' y h1'
  · intro q hqq hq_only hcq
    constructor
    · intro y hyq
      have hy_eq : y = q := by
        induction hyq using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | @head b c hbc _ ih =>
          subst ih
          exact hq_only b hbc
      exact hy_eq ▸ hcq
    · intro hacc
      have not_acc : ∀ a, a = q → ¬ WF a := by
        intro a ha hwa
        induction hwa with
        | intro x _ ih =>
          subst ha
          exact ih x hqq rfl
      exact not_acc q rfl hacc
  · intro f hchain hall
    refine ⟨hall, ?_⟩
    have not_acc : ∀ n, ¬ WF (f n) := by
      intro n hacc
      generalize hfn : f n = a at hacc
      induction hacc generalizing n with
      | intro a _ ih =>
        subst hfn
        exact ih (f (n + 1)) (hchain n) (n + 1) rfl
    exact not_acc 0
  · intro hmin
    by_contra hnot
    push_neg at hnot
    let S : Set M := { x | HCant x ∧ ¬ WF x }
    obtain ⟨m, hmS, hmin_m⟩ := hmin S hnot (fun x hx => hx.1)
    apply hmS.2
    refine Acc.intro m ?_
    intro y hym
    by_contra hy_not_wf
    exact hmin_m y ⟨htrans m y hmS.1 hym, hy_not_wf⟩ hym
