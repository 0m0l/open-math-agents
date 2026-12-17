import OMAStatements.S_mo_371362
import Mathlib

namespace OMA.Aux371362
open OMA.S_mo_371362

abbrev Mode := Option (Sum (List Bool) (List Bool))

def readMode (r : List Bool) : Mode := some (.inl r)
def writeMode (r : List Bool) : Mode := some (.inr r)

private lemma coding : ∃ e : Mode → ℕ, Function.Injective e ∧ e (readMode []) = 0 := by
  classical
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat Mode
  exact ⟨(Equiv.swap (f (readMode [])) 0) ∘ f, (Equiv.injective _).comp hf, by simp⟩

noncomputable def code : Mode → ℕ := coding.choose

private lemma decode (q : Mode) : Function.invFun code (code q) = q :=
  Function.leftInverse_invFun coding.choose_spec.1 q

def command (F : List Bool → List Bool) : Mode → Sym → Option (Mode × Sym × Dir)
  | none, _ => none
  | some (.inl r), .blank => some (writeMode (F r.reverse).reverse, .blank, .L)
  | some (.inl r), .one => some (readMode (true :: r), .one, .R)
  | some (.inl r), .zero => some (readMode (false :: r), .zero, .R)
  | some (.inr []), s => some (none, s, .R)
  | some (.inr (b::r)), _ => some (writeMode r, symOf b, .L)

noncomputable def machine (F : List Bool → List Bool) : TM :=
  ⟨fun n s => (command F (Function.invFun code n) s).map fun v => (code v.1,v.2)⟩

private lemma atCode (F : List Bool → List Bool) (q : Mode) (s : Sym) :
    (machine F).trans (code q) s = (command F q s).map (fun v => (code v.1,v.2)) := by
  simp [machine, decode]

private def cfg (q : ℕ) (l : List Sym) : List Sym → Cfg
  | [] => ⟨q,l,.blank,[]⟩
  | h::t => ⟨q,l,h,t⟩

private lemma run_split (M : TM) (a b : ℕ) (c : Cfg) :
    run M (a+b) c = run M b (run M a c) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih => simpa only [Nat.succ_add, run] using ih (step M c)

private lemma stay (M : TM) (c : Cfg) (hc : halted M c) (n : ℕ) : run M n c = c := by
  have hs : step M c = c := by simp [step, show M.trans c.st c.head = none from hc]
  induction n with
  | zero => rfl
  | succ n ih => simpa only [run, hs] using ih

private lemma readBits (F : List Bool → List Bool) (x r : List Bool) (l tail : List Sym) :
    run (machine F) x.length (cfg (code (readMode r)) l (symsOf x ++ tail)) =
      cfg (code (readMode (x.reverse ++ r))) ((symsOf x).reverse ++ l) tail := by
  induction x generalizing r l with
  | nil => rfl
  | cons a x ih =>
    cases a <;> simp only [symsOf, List.map_cons, List.cons_append, List.length_cons,
      run, cfg, step, atCode, readMode, command, symOf, Option.map_some, List.reverse_cons,
      List.append_assoc, List.singleton_append] <;>
      exact ih _ _

private lemma out_prefix (s : List Bool) (tail : List Sym) :
    bitsOf ((symsOf s ++ Sym.blank :: tail).takeWhile nonBlank) = s := by
  induction s with
  | nil => rfl
  | cons b l ih => cases b <;> exact congrArg (List.cons _) ih

private lemma stopCfg (q : ℕ) (l : List Sym) (done : List Bool) (tail : List Sym) :
    outBits (cfg q l (symsOf done ++ .blank :: tail)) = done := by
  cases done with
  | nil => rfl
  | cons b d => exact out_prefix (b::d) tail

private lemma writeBits (F : List Bool → List Bool) (r done : List Bool)
    (l tail : List Sym) (s : Sym) :
    let M := machine F
    let c := run M (r.length + 1) ⟨code (writeMode r),l,s, symsOf done ++ .blank :: tail⟩
    halted M c ∧ outBits c = r.reverse ++ done := by
  induction r generalizing done l s with
  | nil =>
    change halted _ (step _ _) ∧ outBits (step _ _) = _
    have hs : step (machine F) ⟨code (writeMode []),l,s, symsOf done ++ .blank :: tail⟩ =
        cfg (code none) (s::l) (symsOf done ++ .blank :: tail) := by
      cases done <;> simp [step, atCode, writeMode, command, symsOf, cfg]
    change halted _ (step (machine F) ⟨_,l,s,_⟩) ∧ outBits (step (machine F) ⟨_,l,s,_⟩) = _
    rw [hs]
    refine ⟨?_, stopCfg ..⟩
    cases done <;> simp [halted, cfg, symsOf, atCode, command]
  | cons b r ih =>
    change halted _ (run _ ((r.length + 1)+1) _) ∧ outBits (run _ ((r.length + 1)+1) _) = _
    have unfoldStep (c : Cfg) : run (machine F) ((r.length+1)+1) c = run (machine F) (r.length+1) (step (machine F) c) := rfl
    simp only [unfoldStep, List.reverse_cons, List.append_assoc, List.singleton_append]
    cases l with
    | nil => cases s <;> simpa only [step, atCode, writeMode, command, Option.map_some, symsOf, List.map_cons, List.cons_append] using ih (b::done) [] .blank
    | cons a l => cases s <;> simpa only [step, atCode, writeMode, command, Option.map_some, symsOf, List.map_cons, List.cons_append] using ih (b::done) l a

private lemma afterRead (F : List Bool → List Bool) (x : List Bool) (l tail : List Sym) :
    let M := machine F
    let c := run M ((F x).length + 2) ⟨code (readMode x.reverse),l,.blank,tail⟩
    halted M c ∧ outBits c = F x := by
  have H := writeBits F (F x).reverse [] 
  cases l with
  | nil =>
    simpa only [run, step, atCode, readMode, command, List.reverse_reverse, Option.map_some,
      List.length_reverse, List.append_nil, symsOf, List.map_nil, List.nil_append] using H [] tail .blank
  | cons s l =>
    simpa only [run, step, atCode, readMode, command, List.reverse_reverse, Option.map_some,
      List.length_reverse, List.append_nil, symsOf, List.map_nil, List.nil_append] using H l tail s

private lemma generalRun (F : List Bool → List Bool) (x : List Bool) (tail : List Sym)
    (ht : tail = [] ∨ ∃ t, tail = .blank :: t) (T : ℕ) (hT : x.length + ((F x).length + 2) ≤ T) :
    let M := machine F
    let c := run M T (initCfg (symsOf x ++ tail))
    halted M c ∧ outBits c = F x := by
  have hi : initCfg (symsOf x ++ tail) = cfg (code (readMode [])) [] (symsOf x ++ tail) := by
    rw [show code (readMode []) = 0 from coding.choose_spec.2]
    cases (symsOf x ++ tail) <;> rfl
  have H := readBits F x [] [] tail
  simp only [List.append_nil] at H
  let t := x.length + ((F x).length + 2)
  have h : let c := run (machine F) t (initCfg (symsOf x ++ tail))
      halted (machine F) c ∧ outBits c = F x := by
    simp only [t, hi, run_split _ x.length ((F x).length+2), H]
    rcases ht with rfl | ⟨z,rfl⟩
    · exact afterRead F x _ []
    · exact afterRead F x _ z
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hT
  dsimp only
  rw [hk, run_split _ (x.length + ((F x).length+2)) k, stay _ _ h.1 k]
  exact h

private lemma output_choices : ∃ y : List Bool, y ∈ formulaIsoLang ∧ [] ∉ formulaIsoLang := by
  let u := Formula.fvar 0
  refine ⟨encIsoInst u u, ⟨u,u,rfl,Equiv.refl _,?_⟩, ?_⟩
  · intro x
    simp [u, Formula.eval, permAssign, isoVars, Formula.occ] <;> rfl
  · rintro ⟨a,b,e,-⟩
    cases a <;> simp [encIsoInst, encFormula] at e

theorem all_sigma (L : Set (List Bool)) : InSigma2P L := by
  classical
  let F (x : List Bool) := if x ∈ L then [true] else [false]
  have len (x) : (F x).length = 1 := by simp [F]; split <;> rfl
  have ok (x y z : List Bool) :
      let M := machine F
      let c := run M (3 * (x.length + 1 + y.length + 1 + z.length)^1 + 3) (initCfg (tripleTape x y z))
      halted M c ∧ outBits c = F x := by
    simpa only [tripleTape, List.append_assoc, List.cons_append, List.nil_append] using
      generalRun F x (.blank :: (symsOf y ++ .blank :: symsOf z)) (Or.inr ⟨_,rfl⟩)
        (3 * (x.length + 1 + y.length + 1 + z.length)^1 + 3) (by rw [len, pow_one]; omega)
  refine ⟨3,1,0,1,0,1,machine F,fun x y z => (ok x y z).1,?_⟩
  intro x
  constructor
  · intro hx
    refine ⟨[],by simp,fun z _ => ?_⟩
    simpa only [accepts, F, if_pos hx] using (ok x [] z).2
  · rintro ⟨y,_,hy⟩
    by_contra hn
    have eq := (ok x y []).2.symm.trans (hy [] (by simp))
    simp [F, hn] at eq

theorem all_hard : NPHard formulaIsoLang := by
  classical
  intro L _
  obtain ⟨y,hy,hno⟩ := output_choices
  let F (x : List Bool) := if x ∈ L then y else []
  have le (x) : (F x).length ≤ y.length := by dsimp [F]; split <;> simp
  let c := y.length + 3
  have bound (x : List Bool) : x.length + ((F x).length + 2) ≤ c*x.length^1+c := by
    have hl := le x
    dsimp [c]
    rw [pow_one]
    nlinarith [Nat.zero_le (y.length*x.length)]
  refine ⟨c,1,machine F,?_,?_⟩
  · intro x
    simpa using (generalRun F x [] (Or.inl rfl) _ (bound x)).1
  · intro x
    have he := (generalRun F x [] (Or.inl rfl) _ (bound x)).2
    rw [List.append_nil] at he
    rw [he]
    by_cases hx : x ∈ L <;> simp [F,hx,hy,hno]

end OMA.Aux371362

theorem OMA.solution : type_of% @OMA.S_mo_371362.main := by
  exact ⟨OMA.Aux371362.all_sigma _, OMA.Aux371362.all_hard⟩
