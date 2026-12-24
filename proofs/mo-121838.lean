import OMAStatements.S_mo_121838

open OMA.S_mo_121838
open ManyOutputs

private abbrev regular (P : PROP) : RightModule P where
  M := P.H
  act := P.seq
  out x u := P.seq x (P.wire u)
  actId := P.leftId
  actSeq := P.assoc
  outId := P.rightId
  outSeq x u v := by rw [P.assoc, P.wires]
  commute f x u := P.assoc f x _

private theorem freeRegular (P : PROP) : RegularFree P := by
  refine ⟨regular P, fun _ _ => Equiv.refl _, ?_, ?_, ?_⟩
  · intros; rfl
  · intros; rfl
  intro N x hx
  refine ⟨fun _ b f => N.act f (x b), ⟨fun n => N.actId (x n), ?_, ?_⟩, ?_⟩
  · intro a b c f y
    exact N.actSeq f y (x c)
  · intro a b c y u
    change N.act (P.seq y (P.wire u)) (x c) = N.out (N.act y (x b)) u
    rw [N.actSeq, N.commute, hx]
  · rintro F ⟨hunit, hact, _⟩
    funext a b f
    have h := hact a b b f (P.unit b)
    change F a b (P.seq f (P.unit b)) = N.act f (F b b (P.unit b)) at h
    have hb : F b b (P.unit b) = x b := hunit b
    rw [P.rightId, hb] at h
    exact h

private theorem generators (P : PROP) : ByGenerators P := by
  intro G i hi T v
  have agrees : ∀ F : ∀ a b, P.H a b → T.H a b, Representation P T F →
      (∀ a b (g : G a b), F a b (i a b g) = v a b g) →
      ∀ a b (d : Diagram G a b), F a b (evaluate P.toOperations i d) = evaluate T v d := by
    rintro F ⟨hw, hs, hp⟩ hg a b d
    induction d with
    | gen g => exact hg _ _ g
    | wire u => exact hw _ _ u
    | seq f g hf h' => simp only [evaluate, hs, hf, h']
    | par f g hf h' => simp only [evaluate, hp, hf, h']
  constructor
  · intro h
    choose rep hrep using fun a b f => hi a b f
    let F := fun a b (f : P.H a b) => evaluate T v (rep a b f)
    have spec (a b) (d : Diagram G a b) :
        F a b (evaluate P.toOperations i d) = evaluate T v d :=
      h a b _ d (hrep a b _)
    refine ⟨F, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro a b u
      exact spec a b (.wire u)
    · intro a b c f g
      obtain ⟨d, rfl⟩ := hi a b f
      obtain ⟨e, rfl⟩ := hi b c g
      rw [spec a b d, spec b c e]
      exact spec a c (.seq d e)
    · intro a b c d f g
      obtain ⟨s, rfl⟩ := hi a b f
      obtain ⟨t, rfl⟩ := hi c d g
      rw [spec a b s, spec c d t]
      exact spec _ _ (.par s t)
    · intro a b g
      exact spec a b (.gen g)
    · rintro K ⟨hk, hg⟩
      funext a b f
      obtain ⟨d, rfl⟩ := hi a b f
      exact (agrees K hk hg a b d).trans (spec a b d).symm
  · rintro ⟨F, ⟨hf, hg⟩, _⟩ a b d e h
    rw [← agrees F hf hg a b d, ← agrees F hf hg a b e, h]

-- A thin PROP: the number of wires is conserved modulo two.
private theorem liftEq {p q : Prop} (x : PLift p) (y : PLift q) : HEq x y := by
  have h : p = q := propext ⟨fun _ => y.down, fun _ => x.down⟩
  subst q
  exact heq_of_eq (Subsingleton.elim _ _)

private def parity : PROP where
  H a b := PLift (a % 2 = b % 2)
  wire {a b} u := ⟨by
    have h : a = b := by simpa using Fintype.card_congr u
    rw [h]⟩
  seq f g := ⟨f.down.trans g.down⟩
  par f g := ⟨by rw [Nat.add_mod, f.down, g.down, ← Nat.add_mod]⟩
  leftId := by intros; exact Subsingleton.elim _ _
  rightId := by intros; exact Subsingleton.elim _ _
  assoc := by intros; exact Subsingleton.elim _ _
  wires := by intros; exact Subsingleton.elim _ _
  parallelWires := by intros; exact Subsingleton.elim _ _
  interchange := by intros; exact Subsingleton.elim _ _
  symmetry := by intros; exact Subsingleton.elim _ _
  parLeft := by intros; exact liftEq _ _
  parRight := by intros; exact liftEq _ _
  parAssoc := by intros; exact liftEq _ _

private theorem states (P : PROP) : FromStates P := by
  intro X e hw hp
  let F := fun a b (f : P.H a b) (x : Fin a → X) => e b (P.seq ((e a).symm x) f)
  have spec (a b) (f : P.H a b) (s : P.H 0 a) :
      F a b f (e a s) = e b (P.seq s f) := by simp [F]
  refine ⟨F, ⟨⟨?_, ?_, ?_⟩, spec⟩, ?_⟩
  · intro a b u
    funext x
    obtain ⟨s, rfl⟩ := (e a).surjective x
    exact (spec a b _ s).trans (hw a b s u)
  · intro a b c f g
    funext x
    obtain ⟨s, rfl⟩ := (e a).surjective x
    change F a c (P.seq f g) (e a s) = F b c g (F a b f (e a s))
    simp [F, P.assoc]
  · intro a b c d f g
    funext x
    let l := fun i : Fin a => x (Fin.castAdd c i)
    let r := fun i : Fin c => x (Fin.natAdd a i)
    have split : Fin.append l r = x := by
      funext j
      refine Fin.addCases (m := a) (n := c) ?_ ?_ j
      · intro i
        exact Fin.append_left l r i
      · intro i
        exact Fin.append_right l r i
    change F _ _ (P.par f g) x = Fin.append (F a b f l) (F c d g r)
    calc
      _ = F _ _ (P.par f g) (Fin.append l r) := congrArg (F _ _ (P.par f g)) split.symm
      _ = _ := by
        obtain ⟨s, hs⟩ := (e a).surjective l
        obtain ⟨t, ht⟩ := (e c).surjective r
        rw [← hs, ← ht, ← hp, spec, ← P.interchange, hp, spec, spec]
  · rintro K ⟨_, hk⟩
    funext a b f x
    obtain ⟨s, rfl⟩ := (e a).surjective x
    exact (hk a b f s).trans (spec a b f s).symm

theorem OMA.solution : type_of% @OMA.S_mo_121838.main := by
  refine ⟨fun P => ⟨freeRegular P, generators P, states P⟩, parity, ?_, ?_⟩
  · exact ⟨PLift.up (by decide : 0 % 2 = 2 % 2)⟩
  · exact ⟨fun (x : PLift (0 % 2 = 1 % 2)) => (by decide : 0 % 2 ≠ 1 % 2) x.down⟩
