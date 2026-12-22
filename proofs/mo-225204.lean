import OMAStatements.S_mo_225204

namespace OMA.S_mo_225204.Simulation

abbrev Program := Turing.ToPartrec.Code
private abbrev cell := Nat.Partrec.Code.pair
private abbrev next := Nat.Partrec.Code.comp .succ
private abbrev pcase (p q : F) : F := .prec .left (.pair p q)
private abbrev pfix (p : F) : F := .prec .right p
private abbrev E (p a b : F) : F := .prec .zero (.pair p (.pair a b))
private abbrev Q (a : F) : F := .prec .succ a

private def program : Program → F
  | .zero' => .zero
  | .succ => .succ
  | .tail => .left
  | .cons p q => .pair (program p) (program q)
  | .comp p q => .comp (program p) (program q)
  | .case p q => pcase (program p) (program q)
  | .fix p => pfix (program p)

private abbrev num := Nat.Partrec.Code.const
private def word : List ℕ → F
  | [] => .zero
  | a :: s => cell (num a) (word s)

private def readNat : F → ℕ
  | .comp .succ a => readNat a + 1
  | _ => 0
private def readWord : F → List ℕ
  | .pair a b => readNat a :: readWord b
  | _ => []
private def readProgram : F → Program
  | .succ => .succ
  | .left => .tail
  | .pair p q => .cons (readProgram p) (readProgram q)
  | .comp p q => .comp (readProgram p) (readProgram q)
  | .prec .left (.pair p q) => .case (readProgram p) (readProgram q)
  | .prec .right p => .fix (readProgram p)
  | _ => .zero'

private lemma read_num (n : ℕ) : readNat (num n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private lemma read_program (p : Program) : readProgram (program p) = p := by
  induction p <;> simp [program,readProgram, *]

private lemma inst_num (σ : F → F) (n : ℕ) : inst σ (num n) = num n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg next ih

private lemma inst_program (σ : F → F) (p : Program) : inst σ (program p) = program p := by
  induction p <;> simp [program,inst, *]

private def model (u : Program) : F → Prop
  | .prec .zero (.pair p (.pair a b)) => readWord b ∈ (readProgram p).eval (readWord a)
  | .prec .succ n => (u.eval [readNat n]).Dom
  | _ => False

private def env (l : List F) : F → F
  | .zero => l[0]!
  | .succ => l[1]!
  | .left => l[2]!
  | .right => l[3]!
  | .pair .zero .zero => l[4]!
  | .pair .succ .zero => l[5]!
  | _ => .zero

private def zeroPR : Rule := ([], E .zero (.rfind' .zero) (cell .zero (.rfind' .zero)))
private def succNilR : Rule := ([], E .succ .zero (cell (next .zero) .zero))
private def succCellR : Rule := ([], E .succ (cell (.rfind' .zero) (.rfind' .succ)) (cell (next (.rfind' .zero)) .zero))
private def tailNilR : Rule := ([], E .left .zero .zero)
private def tailCellR : Rule := ([], E .left (cell (.rfind' .zero) (.rfind' .succ)) (.rfind' .succ))
private def consNilR : Rule := ([E (.rfind' .zero) (.rfind' .left) .zero, E (.rfind' .succ) (.rfind' .left) (.rfind' .right)], E (.pair (.rfind' .zero) (.rfind' .succ)) (.rfind' .left) (cell .zero (.rfind' .right)))
private def consCellR : Rule := ([E (.rfind' .zero) (.rfind' .left) (cell (.rfind' (.pair .zero .zero)) (.rfind' (.pair .succ .zero))), E (.rfind' .succ) (.rfind' .left) (.rfind' .right)], E (.pair (.rfind' .zero) (.rfind' .succ)) (.rfind' .left) (cell (.rfind' (.pair .zero .zero)) (.rfind' .right)))
private def composeR : Rule := ([E (.rfind' .succ) (.rfind' .left) (.rfind' .right), E (.rfind' .zero) (.rfind' .right) (.rfind' (.pair .zero .zero))], E (.comp (.rfind' .zero) (.rfind' .succ)) (.rfind' .left) (.rfind' (.pair .zero .zero)))
private def caseNilR : Rule := ([E (.rfind' .zero) .zero (.rfind' .left)], E (pcase (.rfind' .zero) (.rfind' .succ)) .zero (.rfind' .left))
private def caseZeroR : Rule := ([E (.rfind' .zero) (.rfind' .left) (.rfind' .right)], E (pcase (.rfind' .zero) (.rfind' .succ)) (cell .zero (.rfind' .left)) (.rfind' .right))
private def caseSuccR : Rule := ([E (.rfind' .succ) (cell (.rfind' (.pair .zero .zero)) (.rfind' .left)) (.rfind' .right)], E (pcase (.rfind' .zero) (.rfind' .succ)) (cell (next (.rfind' (.pair .zero .zero))) (.rfind' .left)) (.rfind' .right))
private def fixNilR : Rule := ([E (.rfind' .zero) (.rfind' .succ) .zero], E (pfix (.rfind' .zero)) (.rfind' .succ) .zero)
private def fixZeroR : Rule := ([E (.rfind' .zero) (.rfind' .succ) (cell .zero (.rfind' .left))], E (pfix (.rfind' .zero)) (.rfind' .succ) (.rfind' .left))
private def fixSuccR : Rule := ([E (.rfind' .zero) (.rfind' .succ) (cell (next (.rfind' (.pair .zero .zero))) (.rfind' .left)), E (pfix (.rfind' .zero)) (.rfind' .left) (.rfind' .right)], E (pfix (.rfind' .zero)) (.rfind' .succ) (.rfind' .right))

private def library : System := [zeroPR, succNilR, succCellR, tailNilR, tailCellR, consNilR, consCellR, composeR, caseNilR, caseZeroR, caseSuccR, fixNilR, fixZeroR, fixSuccR]
private def family (u : Program) (n : ℕ) : System :=
  ([Q (num n)], .rfind' .zero) ::
  ([E (program u) (cell (.rfind' .zero) .zero) (.rfind' .succ)], Q (.rfind' .zero)) :: library

private lemma fromRule {h : System} (r : Rule) (hr : r ∈ h) (σ : F → F)
    {b : F} (hb : inst σ r.2 = b) (hp : ∀ a ∈ r.1,Proves h (inst σ a)) : Proves h b :=
  hb ▸ Proves.infer hr σ hp

private lemma do_zeroP {u : Program} {m : ℕ} {a : F}
     : Proves (family u m) (E .zero a (cell .zero a)) := by
  apply fromRule zeroPR (List.getElem_mem (l := family u m) (n := 2) (by change _ < 16; decide)) (env [a]) rfl
  simp [zeroPR]

private lemma do_succNil {u : Program} {m : ℕ} 
     : Proves (family u m) (E .succ .zero (cell (next .zero) .zero)) := by
  apply fromRule succNilR (List.getElem_mem (l := family u m) (n := 3) (by change _ < 16; decide)) (env []) rfl
  simp [succNilR]

private lemma do_succCell {u : Program} {m : ℕ} {a b : F}
     : Proves (family u m) (E .succ (cell a b) (cell (next a) .zero)) := by
  apply fromRule succCellR (List.getElem_mem (l := family u m) (n := 4) (by change _ < 16; decide)) (env [a, b]) rfl
  simp [succCellR]

private lemma do_tailNil {u : Program} {m : ℕ} 
     : Proves (family u m) (E .left .zero .zero) := by
  apply fromRule tailNilR (List.getElem_mem (l := family u m) (n := 5) (by change _ < 16; decide)) (env []) rfl
  simp [tailNilR]

private lemma do_tailCell {u : Program} {m : ℕ} {a b : F}
     : Proves (family u m) (E .left (cell a b) b) := by
  apply fromRule tailCellR (List.getElem_mem (l := family u m) (n := 6) (by change _ < 16; decide)) (env [a, b]) rfl
  simp [tailCellR]

private lemma do_consNil {u : Program} {m : ℕ} {p q a b : F}
    (h0 : Proves (family u m) (E p a .zero)) (h1 : Proves (family u m) (E q a b)) : Proves (family u m) (E (.pair p q) a (cell .zero b)) := by
  apply fromRule consNilR (List.getElem_mem (l := family u m) (n := 7) (by change _ < 16; decide)) (env [p, q, a, b]) rfl
  simpa [consNilR, inst, env] using And.intro h0 h1

private lemma do_consCell {u : Program} {m : ℕ} {p q a b n t : F}
    (h0 : Proves (family u m) (E p a (cell n t))) (h1 : Proves (family u m) (E q a b)) : Proves (family u m) (E (.pair p q) a (cell n b)) := by
  apply fromRule consCellR (List.getElem_mem (l := family u m) (n := 8) (by change _ < 16; decide)) (env [p, q, a, b, n, t]) rfl
  simpa [consCellR, inst, env] using And.intro h0 h1

private lemma do_compose {u : Program} {m : ℕ} {p q a b c : F}
    (h0 : Proves (family u m) (E q a b)) (h1 : Proves (family u m) (E p b c)) : Proves (family u m) (E (.comp p q) a c) := by
  apply fromRule composeR (List.getElem_mem (l := family u m) (n := 9) (by change _ < 16; decide)) (env [p, q, a, b, c]) rfl
  simpa [composeR, inst, env] using And.intro h0 h1

private lemma do_caseNil {u : Program} {m : ℕ} {p q b : F}
    (h0 : Proves (family u m) (E p .zero b)) : Proves (family u m) (E (pcase p q) .zero b) := by
  apply fromRule caseNilR (List.getElem_mem (l := family u m) (n := 10) (by change _ < 16; decide)) (env [p, q, b]) rfl
  simpa [caseNilR, inst, env] using h0

private lemma do_caseZero {u : Program} {m : ℕ} {p q a b : F}
    (h0 : Proves (family u m) (E p a b)) : Proves (family u m) (E (pcase p q) (cell .zero a) b) := by
  apply fromRule caseZeroR (List.getElem_mem (l := family u m) (n := 11) (by change _ < 16; decide)) (env [p, q, a, b]) rfl
  simpa [caseZeroR, inst, env] using h0

private lemma do_caseSucc {u : Program} {m : ℕ} {p q a b n : F}
    (h0 : Proves (family u m) (E q (cell n a) b)) : Proves (family u m) (E (pcase p q) (cell (next n) a) b) := by
  apply fromRule caseSuccR (List.getElem_mem (l := family u m) (n := 12) (by change _ < 16; decide)) (env [p, q, a, b, n]) rfl
  simpa [caseSuccR, inst, env] using h0

private lemma do_fixNil {u : Program} {m : ℕ} {p a : F}
    (h0 : Proves (family u m) (E p a .zero)) : Proves (family u m) (E (pfix p) a .zero) := by
  apply fromRule fixNilR (List.getElem_mem (l := family u m) (n := 13) (by change _ < 16; decide)) (env [p, a]) rfl
  simpa [fixNilR, inst, env] using h0

private lemma do_fixZero {u : Program} {m : ℕ} {p a b : F}
    (h0 : Proves (family u m) (E p a (cell .zero b))) : Proves (family u m) (E (pfix p) a b) := by
  apply fromRule fixZeroR (List.getElem_mem (l := family u m) (n := 14) (by change _ < 16; decide)) (env [p, a, b]) rfl
  simpa [fixZeroR, inst, env] using h0

private lemma do_fixSucc {u : Program} {m : ℕ} {p a b c n : F}
    (h0 : Proves (family u m) (E p a (cell (next n) b))) (h1 : Proves (family u m) (E (pfix p) b c)) : Proves (family u m) (E (pfix p) a c) := by
  apply fromRule fixSuccR (List.getElem_mem (l := family u m) (n := 15) (by change _ < 16; decide)) (env [p, a, b, c, n]) rfl
  simpa [fixSuccR, inst, env] using And.intro h0 h1
private lemma fix_stop {p : Program} {a w : List ℕ} (hw : w ∈ p.eval a) (h : w.headI = 0) :
    w.tail ∈ (Turing.ToPartrec.Code.fix p).eval a := by
  rw [Turing.ToPartrec.Code.fix_eval]
  apply PFun.mem_fix_iff.mpr
  exact Or.inl ((Part.mem_map_iff _).mpr ⟨w,hw,by simp [h]⟩)

private lemma fix_more {p : Program} {a b w : List ℕ} (hw : w ∈ p.eval a) (h : w.headI ≠ 0)
    (hb : b ∈ (Turing.ToPartrec.Code.fix p).eval w.tail) : b ∈ (Turing.ToPartrec.Code.fix p).eval a := by
  rw [Turing.ToPartrec.Code.fix_eval] at hb ⊢
  exact PFun.mem_fix_iff.mpr (Or.inr ⟨w.tail,(Part.mem_map_iff _).mpr ⟨w,hw,by simp [h]⟩,hb⟩)

private lemma sound {u : Program} {m : ℕ} (off : ¬ (u.eval [m]).Dom) {f : F}
    (pf : Proves (family u m) f) : model u f := by
  induction pf with
  | @infer r hr σ _ hp =>
    simp only [family,library,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [zeroPR,succNilR,succCellR,tailNilR,tailCellR,consNilR,consCellR,composeR,caseNilR,caseZeroR,caseSuccR,fixNilR,fixZeroR,fixSuccR,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,inst_num,inst_program,inst,model,readNat,readWord,readProgram,read_program,read_num] at hp ⊢
    · exact (off hp).elim
    · exact Part.dom_iff_mem.mpr ⟨_,hp⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact Part.mem_bind_iff.mpr ⟨[],hp.1, Part.mem_bind_iff.mpr ⟨_,hp.2,by simp⟩⟩
    · exact Part.mem_bind_iff.mpr ⟨_,hp.1, Part.mem_bind_iff.mpr ⟨_,hp.2,by simp⟩⟩
    · exact Part.mem_bind_iff.mpr ⟨_,hp.1,hp.2⟩
    · simpa using hp
    · simpa using hp
    · simpa using hp
    · exact fix_stop hp rfl
    · exact fix_stop hp rfl
    · exact fix_more hp.1 (by simp) hp.2

private lemma complete {u : Program} {m : ℕ} (p : Program) {a b : List ℕ} (hb : b ∈ p.eval a) :
    Proves (family u m) (E (program p) (word a) (word b)) := by
  induction p generalizing a b with
  | zero' =>
    have h : b = 0 :: a := by simpa using hb
    subst b; exact do_zeroP
  | succ =>
    have h : b = [a.headI.succ] := by simpa using hb
    subst b
    cases a with
    | nil => exact do_succNil
    | cons n l => exact do_succCell
  | tail =>
    have h : b = a.tail := by simpa using hb
    subst b
    cases a with
    | nil => exact do_tailNil
    | cons n l => exact do_tailCell
  | cons p q hp hq =>
    obtain ⟨l,hl,hr⟩ := Part.mem_bind_iff.mp hb
    obtain ⟨k,hk,h⟩ := Part.mem_bind_iff.mp hr
    have e : b = l.headI :: k := by simpa using h
    subst b
    cases l with
    | nil => exact do_consNil (hp hl) (hq hk)
    | cons n t => exact do_consCell (hp hl) (hq hk)
  | comp p q hp hq =>
    obtain ⟨v,hv,hw⟩ := Part.mem_bind_iff.mp hb
    exact do_compose (hq hv) (hp hw)
  | case p q hp hq =>
    cases a with
    | nil => exact do_caseNil (hp hb)
    | cons n l =>
      cases n with
      | zero => exact do_caseZero (hp hb)
      | succ n => exact do_caseSucc (hq hb)
  | fix p ih =>
    rw [Turing.ToPartrec.Code.fix_eval] at hb
    refine PFun.fixInduction' (C := fun x => Proves (family u m) (E (pfix (program p)) (word x) (word b))) hb ?_ ?_
    · intro x hx
      obtain ⟨w,hw,he⟩ := (Part.mem_map_iff _).mp hx
      cases w with
      | nil =>
        simp at he
        subst b
        exact do_fixNil (ih hw)
      | cons n t =>
        cases n with
        | zero =>
          simp at he
          subst b
          exact do_fixZero (ih hw)
        | succ n => simp at he
    · intro x y _ hx hy
      obtain ⟨w,hw,he⟩ := (Part.mem_map_iff _).mp hx
      cases w with
      | nil => simp at he
      | cons n t =>
        cases n with
        | zero => simp at he
        | succ n =>
          simp at he
          subst y
          exact do_fixSucc (ih hw) hy

private lemma ask {u : Program} {m n : ℕ} (on : (u.eval [n]).Dom) :
    Proves (family u m) (Q (num n)) := by
  obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp on
  apply fromRule _ (List.getElem_mem (l := family u m) (n := 1) (by change 1 < 16; decide))
    (env [num n,word b]) rfl
  simpa [family,inst,env,inst_program,word] using complete (u := u) (m := m) u hb

private lemma explode {u : Program} {m : ℕ} (on : (u.eval [m]).Dom) (a : F) :
    Proves (family u m) a := by
  apply fromRule _ (List.getElem_mem (l := family u m) (n := 0) (by change 0 < 16; decide))
    (fun _ => a) rfl
  simpa [family,inst,inst_num] using ask (m := m) on

private lemma compPred {A B : Type} [Primcodable A] [Primcodable B]
    {p : B → Prop} (h : ComputablePred p) {f : A → B} (hf : Computable f) :
    ComputablePred (fun a => p (f a)) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨fun a => d (f a),hd.comp hf⟩

private lemma computableQ : Primrec (fun n : ℕ => Q (num n)) :=
  Nat.Partrec.Code.primrec₂_prec.comp (Primrec.const _) Nat.Partrec.Code.primrec_const

private lemma family_comp (u : Program) : Computable (family u) := by
  apply Primrec.to_comp
  exact Primrec.list_cons.comp ((Primrec.list_cons.comp computableQ (Primrec.const [])).pair (Primrec.const _))
    (Primrec.const _)

private lemma universal : ∃ u : Program, ¬ComputablePred (fun n : ℕ => (u.eval [n]).Dom) := by
  let f : ℕ →. ℕ := fun n => (Denumerable.ofNat F n).eval 0
  have hf : Partrec f := Nat.Partrec.Code.eval_part.comp (Computable.ofNat F) (Computable.const 0)
  obtain ⟨u,hu⟩ := Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  refine ⟨u,fun h => ComputablePred.halting_problem 0 ?_⟩
  apply (compPred h (Primrec.encode (α := F)).to_comp).of_eq
  intro c
  have he := hu (⟨[Encodable.encode c],rfl⟩ : List.Vector ℕ 1)
  change u.eval [Encodable.encode c] = Part.map _ ((Denumerable.ofNat F (Encodable.encode c)).eval 0) at he
  rw [Denumerable.ofNat_encode] at he
  rw [he]
  rfl

private lemma classification (u : Program) (hu : ¬ComputablePred fun n : ℕ => (u.eval [n]).Dom) (m : ℕ) :
    ComputablePred (Proves (family u m)) ↔ (u.eval [m]).Dom := by
  constructor
  · intro h
    by_contra off
    apply hu
    apply (compPred h computableQ.to_comp).of_eq
    intro n
    exact ⟨fun hp => by simpa [model,read_num] using sound off hp, fun hn => ask hn⟩
  · intro hm
    apply (show ComputablePred (fun _ : F => True) from ⟨inferInstance,Computable.const true⟩).of_eq
    exact fun a => ⟨fun _ => explode hm a,fun _ => trivial⟩

end OMA.S_mo_225204.Simulation

open OMA.S_mo_225204.Simulation in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225204.main) := by
  intro h
  obtain ⟨u,hu⟩ := universal
  exact hu ((compPred h (family_comp u)).of_eq (classification u hu))

