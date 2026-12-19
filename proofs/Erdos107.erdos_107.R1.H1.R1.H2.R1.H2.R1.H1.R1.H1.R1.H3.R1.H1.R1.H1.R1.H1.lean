import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (1867 original clauses, 401
learned clauses, 13201 unit-propagation hints, max 88 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1

private abbrev C := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a b d ∧ fn a b d = fn a c d) ∨
    (fn a b c = fn a b d ∧ fn a c d = fn b c d) ∨
    (fn a b d = fn a c d ∧ fn a c d = fn b c d)

private def Mono (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a c d → fn a b d = fn a b c) ∧
    (fn a b d = fn b c d → fn a c d = fn a b d) ∧
    (fn a b c = fn b c d → fn a b d = fn a b c)

private def CupCap6 (fn : C) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    fn a b c = true ∧ fn b c d = true ∧ fn c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    fn a b c = false ∧ fn b c d = false ∧ fn c d e = false ∧ fn d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    fn a x y = true ∧ fn x y b = true ∧ fn a u v = false ∧ fn u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    fn a x b = true ∧ fn a u v = false ∧ fn u v w = false ∧ fn v w b = false)

private lemma mono_of_packet {fn : C} (hp : Packet fn) : Mono fn := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun _ => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun e => h2.trans e.symm, fun _ => h1.symm⟩
  · exact ⟨fun e => h1.trans e.symm, fun _ => h1.symm, fun e => (h1.trans h2).trans e.symm⟩

private inductive H
  | A | B | D | E | F | G | I | J | K | L | M | O | Q | R | S | T

private def H.toFin : H → Fin 16
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private def H.toNat : H → Nat
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private lemma H.toFin_val (x : H) : x.toFin.val = x.toNat := by cases x <;> rfl

private def H.ltb (x y : H) : Bool := decide (x.toNat < y.toNat)

private lemma H.lt_of_ltb {x y : H} (h : x.ltb y = true) : x.toFin < y.toFin := by
  change x.toFin.val < y.toFin.val
  rw [H.toFin_val, H.toFin_val]
  exact of_decide_eq_true h

private def H.succ : H → H × Bool
  | .A => (.B, false) | .B => (.D, false) | .D => (.E, false) | .E => (.F, false)
  | .F => (.G, false) | .G => (.I, false) | .I => (.J, false) | .J => (.K, false)
  | .K => (.L, false) | .L => (.M, false) | .M => (.O, false) | .O => (.Q, false)
  | .Q => (.R, false) | .R => (.S, false) | .S => (.T, false) | .T => (.A, true)

private inductive Cid
  | k (x y z : H)

private def cidSucc : Cid → Cid
  | .k x y z =>
      match z.succ with
      | (z', false) => .k x y z'
      | (z', true) =>
          match y.succ with
          | (y', false) => .k x y' z'
          | (y', true) => .k x.succ.1 y' z'

private inductive Lit
  | P (x y z : H)
  | N (x y z : H)

private def evalLit (fn : C) : Lit → Prop
  | .P x y z => fn x.toFin y.toFin z.toFin = true
  | .N x y z => fn x.toFin y.toFin z.toFin = false

private def negLit : Lit → Lit
  | .P x y z => .N x y z
  | .N x y z => .P x y z

private lemma evalLit_negLit (fn : C) (l : Lit) : evalLit fn (negLit l) ↔ ¬ evalLit fn l := by
  cases l <;> simp [evalLit, negLit]

private def EvalCl (fn : C) (cl : List Lit) : Prop :=
  ∃ l ∈ cl, evalLit fn l

-- Generic 16-way node (zero arithmetic!)
private structure V16 (α : Type) where
  xa : α
  xb : α
  xc : α
  xd : α
  xe : α
  xf : α
  xg : α
  xh : α
  xi : α
  xj : α
  xk : α
  xl : α
  xm : α
  xn : α
  xo : α
  xp : α

private def v16Const (v : α) : V16 α := ⟨v,v,v,v,v,v,v,v,v,v,v,v,v,v,v,v⟩

private def v16Get (t : V16 α) : H → α
  | .A => t.xa | .B => t.xb | .D => t.xc | .E => t.xd
  | .F => t.xe | .G => t.xf | .I => t.xg | .J => t.xh
  | .K => t.xi | .L => t.xj | .M => t.xk | .O => t.xl
  | .Q => t.xm | .R => t.xn | .S => t.xo | .T => t.xp

private def v16Set (t : V16 α) (k : H) (v : α) : V16 α :=
  match k with
  | .A => { t with xa := v } | .B => { t with xb := v } | .D => { t with xc := v } | .E => { t with xd := v }
  | .F => { t with xe := v } | .G => { t with xf := v } | .I => { t with xg := v } | .J => { t with xh := v }
  | .K => { t with xi := v } | .L => { t with xj := v } | .M => { t with xk := v } | .O => { t with xl := v }
  | .Q => { t with xm := v } | .R => { t with xn := v } | .S => { t with xo := v } | .T => { t with xp := v }

private lemma v16Get_const (v : α) (k : H) : v16Get (v16Const v) k = v := by cases k <;> rfl

private lemma v16All_set {α : Type} {P : H → α → Prop} {t : V16 α} {k : H} {v : α}
    (ht : ∀ j, P j (v16Get t j)) (hv : P k v) : ∀ j, P j (v16Get (v16Set t k v) j) := by
  intro j
  cases k <;> cases j <;> first | exact hv | exact ht _

-- 3-level 16-way optional trie (maps H × H × H → β with default d)
private inductive T1 (β : Type) | e | n (v : V16 β)
private inductive T2 (β : Type) | e | n (v : V16 (T1 β))
private inductive T3 (β : Type) | e | n (v : V16 (T2 β))

private def t1Get (d : β) : T1 β → H → β
  | .e, _ => d
  | .n v, k => v16Get v k

private def t2Get (d : β) : T2 β → H → H → β
  | .e, _, _ => d
  | .n v, j, k => t1Get d (v16Get v j) k

private def t3Get (d : β) : T3 β → H → H → H → β
  | .e, _, _, _ => d
  | .n v, i, j, k => t2Get d (v16Get v i) j k

private def t1Set (d : β) (t : T1 β) (k : H) (f : β → β) : T1 β :=
  match t with
  | .e => .n (v16Set (v16Const d) k (f d))
  | .n v => .n (v16Set v k (f (v16Get v k)))

private def t2Set (d : β) (t : T2 β) (j k : H) (f : β → β) : T2 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) j (t1Set d .e k f))
  | .n v => .n (v16Set v j (t1Set d (v16Get v j) k f))

private def t3Set (d : β) (t : T3 β) (i j k : H) (f : β → β) : T3 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) i (t2Set d .e j k f))
  | .n v => .n (v16Set v i (t2Set d (v16Get v i) j k f))

private lemma t1Set_pres {β : Type} {d : β} {P : H → β → Prop}
    (hd : ∀ k, P k d) {t : T1 β} (ht : ∀ k, P k (t1Get d t k))
    {k : H} {f : β → β} (hf : P k (f (t1Get d t k))) :
    ∀ k', P k' (t1Get d (t1Set d t k f) k') := by
  cases t with
  | e => exact v16All_set (fun j => by rw [v16Get_const]; exact hd j) hf
  | n v => exact v16All_set ht hf

private lemma t2Set_pres {β : Type} {d : β} {P : H → H → β → Prop}
    (hd : ∀ j k, P j k d) {t : T2 β} (ht : ∀ j k, P j k (t2Get d t j k))
    {j k : H} {f : β → β} (hf : P j k (f (t2Get d t j k))) :
    ∀ j' k', P j' k' (t2Get d (t2Set d t j k f) j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      (fun j' k' => by rw [v16Get_const]; exact hd j' k')
      (t1Set_pres (t := .e) (hd j) (fun k' => hd j k') hf)
  | n v =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      ht (t1Set_pres (hd j) (ht j) hf)

private lemma t3Set_pres {β : Type} {d : β} {P : H → H → H → β → Prop}
    (hd : ∀ i j k, P i j k d) {t : T3 β} (ht : ∀ i j k, P i j k (t3Get d t i j k))
    {i j k : H} {f : β → β} (hf : P i j k (f (t3Get d t i j k))) :
    ∀ i' j' k', P i' j' k' (t3Get d (t3Set d t i j k f) i' j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      (fun i' j' k' => by rw [v16Get_const]; exact hd i' j' k')
      (t2Set_pres (t := .e) (hd i) (fun j' k' => hd i j' k') hf)
  | n v =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      ht (t2Set_pres (hd i) (ht i) hf)

-- Assignment trie: Val records forced polarity for each (a, b, c)
private inductive Val | u | t | f | b

private def valOk (v : Bool) : Val → Prop
  | .u => True
  | .t => v = true
  | .f => v = false
  | .b => False

private def valSetT : Val → Val
  | .u => .t | .t => .t | _ => .b

private def valSetF : Val → Val
  | .u => .f | .f => .f | _ => .b

private def isFalseT : Val → Bool
  | .f => true | .b => true | _ => false

private def isFalseF : Val → Bool
  | .t => true | .b => true | _ => false

private abbrev BT := T3 Val

private def BTValid (fn : C) (bt : BT) : Prop :=
  ∀ i j k, valOk (fn i.toFin j.toFin k.toFin) (t3Get .u bt i j k)

private lemma btValid_e (fn : C) : BTValid fn .e := fun _ _ _ => trivial

private def hasFalse (bt : BT) : Lit → Bool
  | .P i j k => isFalseT (t3Get .u bt i j k)
  | .N i j k => isFalseF (t3Get .u bt i j k)

private def setLit (bt : BT) : Lit → BT
  | .P i j k => t3Set .u bt i j k valSetT
  | .N i j k => t3Set .u bt i j k valSetF

private lemma hasFalse_sound {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hf : hasFalse bt l = true) : ¬ evalLit fn l := by
  cases l with
  | P i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseT] at hf
    | t => simp [hg, isFalseT] at hf
    | f => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok
  | N i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseF] at hf
    | f => simp [hg, isFalseF] at hf
    | t => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok

private lemma btValid_setLit {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hl : evalLit fn l) : BTValid fn (setLit bt l) := by
  cases l with
  | P i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetT] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)
  | N i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetF] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)

-- Clause trie: maps Cid → Option (List Lit)
private abbrev CT := T3 (Option (List Lit))

private def CTValid (fn : C) (ct : CT) : Prop :=
  ∀ i j k, match t3Get none ct i j k with | none => True | some cl => EvalCl fn cl

private lemma ctValid_e (fn : C) : CTValid fn .e := fun _ _ _ => trivial

private def ctGet (ct : CT) : Cid → Option (List Lit)
  | .k x y z => t3Get none ct x y z

private def ctSet (ct : CT) : Cid → List Lit → CT
  | .k x y z, cl => t3Set none ct x y z (fun _ => some cl)

private lemma ctValid_set {fn : C} {ct : CT} {c : Cid} {cl : List Lit}
    (hct : CTValid fn ct) (hev : EvalCl fn cl) : CTValid fn (ctSet ct c cl) := by
  cases c with
  | k x y z =>
    exact t3Set_pres (d := (none : Option (List Lit)))
      (P := fun _ _ _ o => match o with | none => True | some c' => EvalCl fn c')
      (fun _ _ _ => trivial) hct hev

private inductive ScanRes | conf | unit (u : Lit) | open2

private def scanAux (bt : BT) : List Lit → Option Lit → ScanRes
  | [], none => .conf
  | [], some u => .unit u
  | l :: ls, cur =>
      match hasFalse bt l with
      | true => scanAux bt ls cur
      | false =>
          match cur with
          | none => scanAux bt ls (some l)
          | some _ => .open2

private lemma scanAux_some_ne_conf (bt : BT) : ∀ ls u, scanAux bt ls (some u) ≠ .conf
  | [], _ => by simp [scanAux]
  | l :: ls, u => by
    unfold scanAux
    cases hasFalse bt l
    · simp
    · exact scanAux_some_ne_conf bt ls u

private lemma scanAux_conf {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls, scanAux bt ls none = .conf → ∀ l ∈ ls, ¬ evalLit fn l
  | [], _, _, hl => absurd hl List.not_mem_nil
  | l :: ls, hsc, x, hx => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp only [hf] at hsc; exact absurd hsc (scanAux_some_ne_conf bt ls l)
    | true =>
      simp only [hf] at hsc
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact scanAux_conf hv ls hsc x hxs

private lemma scanAux_unit_some {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u0 u, scanAux bt ls (some u0) = .unit u → u = u0 ∧ ∀ l ∈ ls, ¬ evalLit fn l
  | [], u0, u, hsc => by simp [scanAux] at hsc; exact ⟨hsc.symm, fun _ hl => absurd hl List.not_mem_nil⟩
  | l :: ls, u0, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp [hf] at hsc
    | true =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls u0 u hsc
      refine ⟨heq, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs

private lemma scanAux_unit_none {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u, scanAux bt ls none = .unit u → u ∈ ls ∧ ∀ l ∈ ls, l ≠ u → ¬ evalLit fn l
  | [], u, hsc => by simp [scanAux] at hsc
  | l :: ls, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | true =>
      simp only [hf] at hsc
      obtain ⟨hu, hrest⟩ := scanAux_unit_none hv ls u hsc
      refine ⟨List.Mem.tail _ hu, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs hne
    | false =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls l u hsc
      subst heq
      refine ⟨List.Mem.head _, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd rfl hne
      · exact hrest x hxs

private def checkHints (ct : CT) : BT → List Cid → Bool
  | _, [] => false
  | bt, hid :: rest =>
      match ctGet ct hid with
      | none => false
      | some cl =>
          match scanAux bt cl none with
          | .conf => true
          | .unit u => checkHints ct (setLit bt u) rest
          | .open2 => false

private lemma checkHints_sound {fn : C} {ct : CT} (hct : CTValid fn ct) :
    ∀ hints bt, BTValid fn bt → checkHints ct bt hints = true → False
  | [], _, _, hc => by simp [checkHints] at hc
  | hid :: rest, bt, hv, hc => by
    unfold checkHints at hc
    cases hget : ctGet ct hid with
    | none => simp [hget] at hc
    | some cl =>
      simp only [hget] at hc
      have hev : EvalCl fn cl := by cases hid with | k x y z => have := hct x y z; dsimp [ctGet] at hget; rwa [hget] at this
      obtain ⟨w, hwmem, hwev⟩ := hev
      cases hsc : scanAux bt cl none with
      | conf => exact scanAux_conf hv cl hsc w hwmem hwev
      | unit u =>
        simp only [hsc] at hc
        obtain ⟨_, hrest⟩ := scanAux_unit_none hv cl u hsc
        have huev : evalLit fn u := by
          by_cases hwu : w = u
          · rwa [← hwu]
          · exact absurd hwev (hrest w hwmem hwu)
        exact checkHints_sound hct rest (setLit bt u) (btValid_setLit hv huev) hc
      | open2 => simp [hsc] at hc

private def assumeNeg : BT → List Lit → BT
  | bt, [] => bt
  | bt, l :: ls => assumeNeg (setLit bt (negLit l)) ls

private lemma assumeNeg_sound {fn : C} :
    ∀ ls bt, BTValid fn bt → (∀ l ∈ ls, ¬ evalLit fn l) → BTValid fn (assumeNeg bt ls)
  | [], _, hv, _ => hv
  | l :: ls, bt, hv, hne =>
    assumeNeg_sound ls (setLit bt (negLit l))
      (btValid_setLit hv ((evalLit_negLit fn l).mpr (hne l (List.Mem.head _))))
      (fun x hx => hne x (List.Mem.tail _ hx))

private def checkStep (ct : CT) (cl : List Lit) (hints : List Cid) : Bool :=
  checkHints ct (assumeNeg .e cl) hints

private lemma checkStep_sound {fn : C} {ct : CT} (hct : CTValid fn ct)
    {cl : List Lit} {hints : List Cid} (hc : checkStep ct cl hints = true) : EvalCl fn cl := by
  by_contra hne
  have hneg : ∀ l ∈ cl, ¬ evalLit fn l := fun l hl he => hne ⟨l, hl, he⟩
  exact checkHints_sound hct hints (assumeNeg .e cl) (assumeNeg_sound cl .e (btValid_e fn) hneg) hc

-- Original base clause specs using H directly
private inductive OrigSpec
  | m1F (a b c d : H) | m1T (a b c d : H)
  | m2F (a b c d : H) | m2T (a b c d : H)
  | m3F (a b c d : H) | m3T (a b c d : H)
  | k5 (a b c d e : H) | k6 (a b c d e f : H)
  | j44 (a b x y u v : H) | j35 (a b x u v w : H)

private def specClause : OrigSpec → Option (List Lit)
  | .m1F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P a c d, .N a b d] else none
  | .m1T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N a c d, .P a b d] else none
  | .m2F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b d, .P b c d, .N a c d] else none
  | .m2T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b d, .N b c d, .P a c d] else none
  | .m3F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P b c d, .N a b d] else none
  | .m3T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N b c d, .P a b d] else none
  | .k5 a b c d e => if a.ltb b && b.ltb c && c.ltb d && d.ltb e then some [.N a b c, .N b c d, .N c d e] else none
  | .k6 a b c d e f => if a.ltb b && b.ltb c && c.ltb d && d.ltb e && e.ltb f then some [.P a b c, .P b c d, .P c d e, .P d e f] else none
  | .j44 a b x y u v => if a.ltb x && x.ltb y && y.ltb b && a.ltb u && u.ltb v && v.ltb b then some [.N a x y, .N x y b, .P a u v, .P u v b] else none
  | .j35 a b x u v w => if a.ltb x && x.ltb b && a.ltb u && u.ltb v && v.ltb w && w.ltb b then some [.N a x b, .P a u v, .P u v w, .P v w b] else none

private lemma specClause_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) {sp : OrigSpec} {cl : List Lit}
    (hs : specClause sp = some cl) : EvalCl fn cl := by
  cases sp with
  | m1F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m1T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m2F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m2T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m3F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m3T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | k5 a b c d e =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h3 : fn c.toFin d.toFin e.toFin = true := by cases hv : fn c.toFin d.toFin e.toFin; exact absurd ⟨.N c d e, by simp, hv⟩ hne; rfl
      exact hnc (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, h1, h2, h3⟩)
    · cases hs
  | k6 a b c d e f =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hef⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h3 : fn c.toFin d.toFin e.toFin = false := by cases hv : fn c.toFin d.toFin e.toFin; rfl; exact absurd ⟨.P c d e, by simp, hv⟩ hne
      have h4 : fn d.toFin e.toFin f.toFin = false := by cases hv : fn d.toFin e.toFin f.toFin; rfl; exact absurd ⟨.P d e f, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, f.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, H.lt_of_ltb hef, h1, h2, h3, h4⟩))
    · cases hs
  | j44 a b x y u v =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxy⟩, hyb⟩, hau⟩, huv⟩, hvb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin y.toFin = true := by cases hv : fn a.toFin x.toFin y.toFin; exact absurd ⟨.N a x y, by simp, hv⟩ hne; rfl
      have h2 : fn x.toFin y.toFin b.toFin = true := by cases hv : fn x.toFin y.toFin b.toFin; exact absurd ⟨.N x y b, by simp, hv⟩ hne; rfl
      have h3 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h4 : fn u.toFin v.toFin b.toFin = false := by cases hv : fn u.toFin v.toFin b.toFin; rfl; exact absurd ⟨.P u v b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inl ⟨a.toFin, b.toFin, x.toFin, y.toFin, u.toFin, v.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxy, H.lt_of_ltb hyb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvb, h1, h2, h3, h4⟩)))
    · cases hs
  | j35 a b x u v w =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxb⟩, hau⟩, huv⟩, hvw⟩, hwb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin b.toFin = true := by cases hv : fn a.toFin x.toFin b.toFin; exact absurd ⟨.N a x b, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h3 : fn u.toFin v.toFin w.toFin = false := by cases hv : fn u.toFin v.toFin w.toFin; rfl; exact absurd ⟨.P u v w, by simp, hv⟩ hne
      have h4 : fn v.toFin w.toFin b.toFin = false := by cases hv : fn v.toFin w.toFin b.toFin; rfl; exact absurd ⟨.P v w b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inr ⟨a.toFin, b.toFin, x.toFin, u.toFin, v.toFin, w.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvw, H.lt_of_ltb hwb, h1, h2, h3, h4⟩)))
    · cases hs

private def loadInit : CT → Cid → List (List Lit) → CT × Cid
  | ct, idx, [] => (ct, idx)
  | ct, idx, cl :: rest => loadInit (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadInit_sound {fn : C} :
    ∀ cls ct idx, CTValid fn ct → (∀ cl ∈ cls, EvalCl fn cl) → CTValid fn (loadInit ct idx cls).1
  | [], _, _, hct, _ => hct
  | cl :: rest, ct, idx, hct, hev =>
    loadInit_sound rest (ctSet ct idx cl) (cidSucc idx)
      (ctValid_set hct (hev cl (List.Mem.head _)))
      (fun c hc => hev c (List.Mem.tail _ hc))

private def loadSpecs : CT → Cid → List OrigSpec → Option (CT × Cid)
  | ct, idx, [] => some (ct, idx)
  | ct, idx, sp :: rest =>
      match specClause sp with
      | none => none
      | some cl => loadSpecs (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadSpecs_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ sps ct idx ct' idx', CTValid fn ct → loadSpecs ct idx sps = some (ct', idx') → CTValid fn ct'
  | [], ct, idx, ct', idx', hct, hl => by simp [loadSpecs] at hl; obtain ⟨rfl, _⟩ := hl; exact hct
  | sp :: rest, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecs at hl
    cases hsp : specClause sp with
    | none => simp [hsp] at hl
    | some cl =>
      simp only [hsp] at hl
      exact loadSpecs_sound hm hnc rest _ _ ct' idx' (ctValid_set hct (specClause_sound hm hnc hsp)) hl

private inductive SpecTree
  | leaf (xs : List OrigSpec)
  | node (l r : SpecTree)

private def loadSpecTree (ct : CT) (idx : Cid) : SpecTree → Option (CT × Cid)
  | .leaf xs => loadSpecs ct idx xs
  | .node l r =>
      match loadSpecTree ct idx l with
      | none => none
      | some (ct', idx') => loadSpecTree ct' idx' r

private lemma loadSpecTree_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ tr ct idx ct' idx', CTValid fn ct → loadSpecTree ct idx tr = some (ct', idx') → CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', hct, hl => loadSpecs_sound hm hnc xs ct idx ct' idx' hct hl
  | .node l r, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecTree at hl
    cases h1 : loadSpecTree ct idx l with
    | none => simp [h1] at hl
    | some p =>
      simp only [h1] at hl
      exact loadSpecTree_sound hm hnc r p.1 p.2 ct' idx' (loadSpecTree_sound hm hnc l ct idx p.1 p.2 hct h1) hl

private def runSteps : CT → Cid → List (List Lit × List Cid) → Option (CT × Cid × Bool)
  | ct, idx, [] => some (ct, idx, false)
  | ct, idx, (cl, hints) :: rest =>
      match checkStep ct cl hints with
      | false => none
      | true =>
          match cl with
          | [] => some (ct, idx, true)
          | _ :: _ => runSteps (ctSet ct idx cl) (cidSucc idx) rest

private lemma runSteps_sound {fn : C} :
    ∀ st ct idx ct' idx' done, CTValid fn ct →
      runSteps ct idx st = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | [], ct, idx, ct', idx', done, hct, hr => by
    simp [runSteps] at hr; obtain ⟨rfl, rfl, rfl⟩ := hr; exact hct
  | (cl, hints) :: rest, ct, idx, ct', idx', done, hct, hr => by
    unfold runSteps at hr
    cases hcs : checkStep ct cl hints with
    | false => simp [hcs] at hr
    | true =>
      simp only [hcs] at hr
      have hev := checkStep_sound hct hcs
      cases cl with
      | nil => obtain ⟨_, hm, _⟩ := hev; exact absurd hm List.not_mem_nil
      | cons l ls => exact runSteps_sound rest _ _ ct' idx' done (ctValid_set hct hev) hr

private inductive StepTree
  | leaf (xs : List (List Lit × List Cid))
  | node (l r : StepTree)

private def runStepTree (ct : CT) (idx : Cid) : StepTree → Option (CT × Cid × Bool)
  | .leaf xs => runSteps ct idx xs
  | .node l r =>
      match runStepTree ct idx l with
      | none => none
      | some (ct', idx', true) => some (ct', idx', true)
      | some (ct', idx', false) => runStepTree ct' idx' r

private lemma runStepTree_sound {fn : C} :
    ∀ tr ct idx ct' idx' done, CTValid fn ct →
      runStepTree ct idx tr = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', done, hct, hr => runSteps_sound xs ct idx ct' idx' done hct hr
  | .node l r, ct, idx, ct', idx', done, hct, hr => by
    unfold runStepTree at hr
    cases h1 : runStepTree ct idx l with
    | none => simp [h1] at hr
    | some p =>
      rcases p with ⟨c1, i1, b1⟩
      simp only [h1] at hr
      have h1s := runStepTree_sound l ct idx c1 i1 b1 hct h1
      cases b1 with
      | true => exact False.elim h1s
      | false => exact runStepTree_sound r c1 i1 ct' idx' done h1s hr

private def checkProof (inits : List (List Lit)) (specs : SpecTree) (st : StepTree) : Bool :=
  let (ct1, i1) := loadInit .e (.k .A .A .A) inits
  match loadSpecTree ct1 i1 specs with
  | none => false
  | some (ct2, i2) =>
      match runStepTree ct2 i2 st with
      | some (_, _, true) => true
      | _ => false

private lemma checkProof_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn)
    {inits : List (List Lit)} {specs : SpecTree} {st : StepTree}
    (hinit : ∀ cl ∈ inits, EvalCl fn cl) (hchk : checkProof inits specs st = true) : False := by
  unfold checkProof at hchk
  have hct1 := loadInit_sound inits .e (.k .A .A .A) (ctValid_e fn) hinit
  cases hs : loadSpecTree (loadInit .e (.k .A .A .A) inits).1 (loadInit .e (.k .A .A .A) inits).2 specs with
  | none => simp [hs] at hchk
  | some p2 =>
    simp only [hs] at hchk
    have hct2 := loadSpecTree_sound hm hnc specs _ _ p2.1 p2.2 hct1 hs
    cases hr : runStepTree p2.1 p2.2 st with
    | none => simp [hr] at hchk
    | some p3 =>
      rcases p3 with ⟨c3, i3, b3⟩
      simp only [hr] at hchk
      cases b3 with
      | false => simp at hchk
      | true => exact runStepTree_sound st p2.1 p2.2 c3 i3 true hct2 hr

open H Lit Cid

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [P B D E], [P O R S], [P I L Q], [P E F G], [P R S T], [P J K M]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1F A B D F, .m1T A B D F, .m3F A B D F, .m3T A B D F, .m1F A B D G, .m1T A B D I, .m1T A B D L,
  .m3F A B D L, .m2F A B E F, .m1T A B E G, .m2F A B E G, .m3T A B E G, .m1T A B E I, .m1T A B F G, .m3T A B F G,
  .m2F A B F L, .m3F A B F L, .m3F A B I L, .m1F A B L M, .m3F A B L M, .m3F A D E I, .m2F A D F L, .m3F A D F L,
  .m3F A D F M, .m3F A D I L, .m3F A D L M, .m2T A E F G, .m3T A E F G, .m1F A E G I, .m3T A E G J, .m3T A E J M
]
private def sp1 : List (OrigSpec) := [
  .m1F A F G I, .m1F A F I L, .m3F A F I L, .m3T A G I J, .m3F A I K L, .m1T B D E F, .m3T B D E F, .m3T B D E G,
  .m3T B D E L, .m1F B D F G, .m1T B D F G, .m3F B D F G, .m3T B D F G, .m1F B D F I, .m3F B D F I, .m3T B D F I,
  .m1F B D F J, .m1F B D F L, .m2F B D F L, .m3F B D F L, .m1F B D G J, .m1F B D I L, .m3F B D I L, .m2F B D L M,
  .m3F B D L M, .m1F B D L Q, .m3T B E F G, .m1T B E F I, .m3T B E F I, .m1F B E F L, .m2F B E F L, .m3F B E F L
]
private def sp2 : List (OrigSpec) := [
  .m2F B E G I, .m1T B E G J, .m2T B E G J, .m3F B F G I, .m2F B F G J, .m3F B F G J, .m1T B F G L, .m3F B F G L,
  .m3T B F G L, .m3F B F I J, .m3F B F I L, .m3F B F J L, .m1F B F K L, .m2F B F L Q, .m2T B F L Q, .m3F B F L Q,
  .m3T B F L Q, .m3T B G I J, .m3T B G J M, .m2T B I L Q, .m3T B I L Q, .m2F B J K L, .m3F B J K L, .m1F D E F G,
  .m2T D E F G, .m3T D E F G, .m1F D E F I, .m2F D E F I, .m3F D E F I, .m3T D E F I, .m1F D E F K, .m2F D E F K
]
private def sp3 : List (OrigSpec) := [
  .m3F D E F K, .m1F D E F L, .m2F D E F L, .m3F D E F L, .m2F D E F M, .m3F D E F M, .m1F D E G I, .m2F D E G I,
  .m3F D E G I, .m1F D E G J, .m3F D E G J, .m3T D E G J, .m1F D E G K, .m2F D E G L, .m3F D E G L, .m1T D E I K,
  .m2F D E I K, .m2F D E I L, .m1F D E J K, .m3F D E K M, .m1F D F G I, .m1T D F G I, .m2F D F G I, .m3F D F G I,
  .m3F D F G J, .m1T D F G L, .m3T D F G L, .m2T D F G O, .m1F D F I J, .m1T D F I J, .m2T D F I J, .m1F D F I K
]
private def sp4 : List (OrigSpec) := [
  .m2F D F I K, .m2T D F I K, .m3F D F I K, .m3T D F I K, .m1F D F I L, .m2F D F I L, .m3F D F I L, .m3T D F I L,
  .m2F D F I M, .m3F D F I M, .m3F D F K L, .m2F D F L M, .m3F D F L M, .m1T D F L Q, .m2T D F L Q, .m3T D F L Q,
  .m2T D G I J, .m3T D G I J, .m2F D G I K, .m2F D G I L, .m3F D G I L, .m3F D G J L, .m2T D G J O, .m3T D G J O,
  .m2F D I J K, .m3F D I J K, .m3F D I K Q, .m3F D I K S, .m1F D I L Q, .m2T D I L Q, .m3T D I L Q, .m2F D I L S
]
private def sp5 : List (OrigSpec) := [
  .m3F D I Q R, .m2F D J K L, .m3F D J K L, .m3F D L M Q, .m3F D L M S, .m1T E F G I, .m1T E F G J, .m2T E F G J,
  .m3T E F G J, .m1T E F G K, .m3T E F G L, .m1T E F G M, .m2T E F G O, .m3T E F G O, .m1F E F I J, .m2T E F I J,
  .m1T E F I K, .m3T E F I K, .m1F E F I L, .m1T E F I L, .m2F E F I L, .m3F E F I L, .m1T E F J O, .m2T E F K M,
  .m2T E F L M, .m3F E F L M, .m3T E F L M, .m1T E F L Q, .m2T E F L Q, .m2T E F M O, .m2T E G I J, .m3T E G I J
]
private def sp6 : List (OrigSpec) := [
  .m3T E G I K, .m2F E G I L, .m3F E G I L, .m1F E G I O, .m2T E G I O, .m3T E G I O, .m1T E G J M, .m1F E G J O,
  .m2T E G J O, .m3T E G J O, .m1T E G K M, .m3T E G K M, .m2T E G K O, .m2T E G M O, .m3T E G M Q, .m2F E I J K,
  .m1T E I J M, .m2T E I J M, .m3T E I J M, .m2T E I J O, .m3T E I J O, .m2T E I K M, .m2T E I L M, .m2T E I L O,
  .m2F E J K L, .m3F E J K L, .m1T E J K M, .m3T E J K M, .m1F E J K O, .m1F E J M O, .m3T E J M R, .m3F E K M O
]
private def sp7 : List (OrigSpec) := [
  .m3T E K Q R, .m3T E M Q R, .m3T E O Q R, .m2T F G I J, .m3T F G I J, .m2F F G I K, .m3F F G I K, .m1F F G I L,
  .m2F F G I L, .m2T F G I L, .m3F F G I L, .m1F F G I M, .m2F F G I M, .m3F F G I M, .m2T F G I O, .m2F F G I Q,
  .m1F F G J K, .m2F F G J K, .m3F F G J K, .m2F F G J L, .m3F F G J L, .m1F F G J O, .m3T F G J O, .m3F F G J Q,
  .m2F F G K L, .m1F F G K M, .m2T F G K O, .m2F F G K Q, .m2F F G L M, .m1T F G L R, .m3T F G M O, .m1F F I J K
]
private def sp8 : List (OrigSpec) := [
  .m1T F I J K, .m2F F I J K, .m3F F I J K, .m3F F I J O, .m2F F I K L, .m3F F I K L, .m1F F I K M, .m2F F I K M,
  .m2T F I K M, .m3F F I K M, .m3T F I K M, .m1F F I K Q, .m2F F I K Q, .m3F F I K Q, .m2F F I L M, .m3F F I L M,
  .m2T F I L Q, .m3T F I L Q, .m2F F I L R, .m2F F I L S, .m3F F I L S, .m2F F J K L, .m3F F J K L, .m2T F J K M,
  .m2T F K L M, .m3F F K M O, .m1F F K M Q, .m3F F K M Q, .m3T F K M R, .m2T F L M Q, .m3F F L M Q, .m3F F L M R
]
private def sp9 : List (OrigSpec) := [
  .m3F F L M S, .m2F F L Q R, .m3F F L Q R, .m2F F L Q S, .m3F F L Q S, .m3F F L R S, .m1F F M O Q, .m3T F O Q R,
  .m1T G I J K, .m2F G I J K, .m1T G I J L, .m1T G I J M, .m2T G I J M, .m3T G I J M, .m1T G I J O, .m2T G I J O,
  .m3T G I J O, .m1T G I J Q, .m1T G I J R, .m1F G I K L, .m1T G I K L, .m2F G I K L, .m3F G I K L, .m3T G I K L,
  .m1T G I K M, .m2T G I K M, .m3T G I K M, .m2T G I K O, .m1T G I K Q, .m1T G I K R, .m2T G I L M, .m2T G I L O
]
private def sp10 : List (OrigSpec) := [
  .m3T G I L O, .m1F G I M O, .m2T G I M O, .m1T G I M R, .m2F G J K L, .m3F G J K L, .m1T G J K M, .m2T G J K M,
  .m3T G J K M, .m1F G J K O, .m2T G J K O, .m3F G J K O, .m3T G J K O, .m1F G J K Q, .m1T G J K Q, .m3T G J K Q,
  .m1T G J K R, .m3T G J K R, .m2T G J L M, .m2T G J L Q, .m2T G J M O, .m3F G J M O, .m3T G J M O, .m3F G J M Q,
  .m3T G J M Q, .m1F G J O Q, .m2T G J Q R, .m3T G J Q R, .m3T G K L Q, .m2F G K M O, .m2F G K M Q, .m3F G K M Q
]
private def sp11 : List (OrigSpec) := [
  .m1T G K Q R, .m3T G K Q R, .m2F G K R S, .m1F G M O Q, .m3T G M O Q, .m2T G M O T, .m3T G M O T, .m1T G M Q R,
  .m2T G M Q R, .m3T G M Q R, .m1T G O Q R, .m3T G O Q R, .m2F I J K L, .m3F I J K L, .m1F I J K M, .m1F I J K O,
  .m1F I J K Q, .m2F I J K Q, .m3F I J K Q, .m1F I J M O, .m3F I J M Q, .m3F I J M S, .m1F I J O Q, .m2T I K L M,
  .m3T I K L M, .m2T I K L S, .m2T I K M O, .m3F I K M O, .m3T I K M O, .m1F I K M Q, .m2F I K M Q, .m3F I K M Q
]
private def sp12 : List (OrigSpec) := [
  .m3T I K M R, .m1F I K O Q, .m2F I K O Q, .m2F I K Q R, .m2F I K Q S, .m3F I K Q S, .m2F I K R S, .m3F I K R S,
  .m2T I L M Q, .m3F I L M Q, .m3F I L M S, .m3T I L Q R, .m3F I L R S, .m3T I M Q R, .m2F I M R S, .m3T I O Q R,
  .m2F I Q R S, .m3F I Q R T, .m2F I Q S T, .m1F J K L M, .m1F J K L Q, .m3F J K L Q, .m2T J K M O, .m3T J K M O,
  .m1T J K M Q, .m3T J K M Q, .m1T J K M R, .m3T J K M R, .m2T J K O Q, .m1T J K Q R, .m2T J K Q R, .m3T J K Q R
]
private def sp13 : List (OrigSpec) := [
  .m3T J L M T, .m2T J L S T, .m1F J M O Q, .m2T J M O T, .m3T J M O T, .m1T J M Q R, .m2T J M Q R, .m3T J M Q R,
  .m2F J M R S, .m1T J O Q R, .m2F J O Q R, .m3T J O Q R, .m3T J O Q S, .m3T J O R S, .m2F J Q R S, .m2T K L M O,
  .m2T K L Q R, .m2T K L R S, .m2T K L S T, .m1F K M O Q, .m1T K M O Q, .m3T K M O Q, .m1F K M O R, .m3F K M O R,
  .m2F K M Q R, .m3F K M Q R, .m2F K M Q S, .m2F K M R S, .m3F K M R T, .m2F K M S T, .m1T K O Q R, .m3T K O Q R
]
private def sp14 : List (OrigSpec) := [
  .m3T K O Q S, .m2T K O R S, .m1F K Q R S, .m2F K Q R S, .m3F K Q R T, .m2F K Q S T, .m3F K Q S T, .m1F L M O Q,
  .m2F L M Q R, .m2T L M Q R, .m3F L M Q R, .m3F L M R T, .m2F L M S T, .m2F L Q R S, .m3F L Q R S, .m3F L Q R T,
  .m2F L Q S T, .m3F L Q S T, .m2T L R S T, .m3T L R S T, .m1T M O Q R, .m3T M O Q R, .m3T M O Q S, .m2T M O R S,
  .m2T M O R T, .m1T M Q R S, .m2F M Q R S, .m3F M Q R S, .m3F M Q R T, .m2F M Q S T, .m3F M Q S T, .m2T M R S T
]
private def sp15 : List (OrigSpec) := [
  .m3T M R S T, .m2F O Q R S, .m3F O Q R S, .m2T O R S T, .m3T O R S T, .m1F Q R S T, .k5 A B D E F, .k5 A B D E G,
  .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L, .k5 A B D E M, .k5 A B D E O, .k5 A B D F G, .k5 A B D F I,
  .k5 A B D F J, .k5 A B D F K, .k5 A B D F L, .k5 A B D G J, .k5 A B D G M, .k5 A B D G O, .k5 A B D I J, .k5 A B D I K,
  .k5 A B D J O, .k5 A B D L M, .k5 A B D L Q, .k5 A B E F G, .k5 A B E G J, .k5 A B E G M, .k5 A B E G O, .k5 A B E I J
]
private def sp16 : List (OrigSpec) := [
  .k5 A B E J O, .k5 A B E L M, .k5 A B F G J, .k5 A B F G O, .k5 A B F I J, .k5 A B F L Q, .k5 A B G J O, .k5 A B I J M,
  .k5 A B I J O, .k5 A B I L M, .k5 A D E F G, .k5 A D E G O, .k5 A D E I J, .k5 A D E I M, .k5 A D F G J, .k5 A D F G K,
  .k5 A D F G O, .k5 A D F I J, .k5 A D F I K, .k5 A D F J M, .k5 A D F K M, .k5 A D F L Q, .k5 A D G I J, .k5 A D G J O,
  .k5 A E F G J, .k5 A E F G M, .k5 A E F G O, .k5 A E F I J, .k5 A E F I K, .k5 A E F J M, .k5 A E G I J, .k5 A E G J O
]
private def sp17 : List (OrigSpec) := [
  .k5 A E G K M, .k5 A E G M O, .k5 A E G O T, .k5 A E I J O, .k5 A E I K M, .k5 A E M O T, .k5 A F G J O, .k5 A F G M O,
  .k5 A F I J M, .k5 A F I K M, .k5 A F I L O, .k5 A F J M O, .k5 A G I K M, .k5 A G I K O, .k5 A G I K Q, .k5 A G I K R,
  .k5 A G J K M, .k5 A G J M O, .k5 A J K M O, .k5 A J K M Q, .k5 A J K M R, .k5 A J K M S, .k5 B D E F G, .k5 B D E F I,
  .k5 B D E F J, .k5 B D E F K, .k5 B D E G J, .k5 B D E G K, .k5 B D E G M, .k5 B D E G O, .k5 B D E I J, .k5 B D E I K
]
private def sp18 : List (OrigSpec) := [
  .k5 B D E I O, .k5 B D E J M, .k5 B D E J O, .k5 B D E K M, .k5 B D E L M, .k5 B D E L O, .k5 B D E L Q, .k5 B D E M O,
  .k5 B D F G I, .k5 B D F G J, .k5 B D F G K, .k5 B D F G L, .k5 B D F G M, .k5 B D F G O, .k5 B D F I J, .k5 B D F I K,
  .k5 B D F I M, .k5 B D F J M, .k5 B D F J O, .k5 B D F K M, .k5 B D F K Q, .k5 B D F L M, .k5 B D F L O, .k5 B D F L Q,
  .k5 B D G I J, .k5 B D G J K, .k5 B D G J M, .k5 B D G J O, .k5 B D G K M, .k5 B D G K O, .k5 B D G K Q, .k5 B D G M O
]
private def sp19 : List (OrigSpec) := [
  .k5 B D I J M, .k5 B D I J O, .k5 B D I K M, .k5 B D I L O, .k5 B D J M O, .k5 B D K M O, .k5 B D M O T, .k5 B E F G J,
  .k5 B E F G O, .k5 B E F I J, .k5 B E F I K, .k5 B E F J M, .k5 B E F K M, .k5 B E G I J, .k5 B E G J M, .k5 B E G J O,
  .k5 B E G M O, .k5 B E I J M, .k5 B E I J O, .k5 B E I K M, .k5 B E J K M, .k5 B E J M O, .k5 B E K M O, .k5 B F G J M,
  .k5 B F G J O, .k5 B F G K M, .k5 B F G M O, .k5 B F I J M, .k5 B F I J O, .k5 B F I K M, .k5 B F I K Q, .k5 B F J K M
]
private def sp20 : List (OrigSpec) := [
  .k5 B F J M O, .k5 B F K M O, .k5 B F L Q R, .k5 B F L Q S, .k5 B G I J M, .k5 B G I J O, .k5 B G I K O, .k5 B G I L O,
  .k5 B G J K M, .k5 B G J L M, .k5 B G J M O, .k5 B G J O Q, .k5 B G J O S, .k5 B G J Q R, .k5 B G K M O, .k5 B G K Q R,
  .k5 B G M Q R, .k5 B J K M O, .k5 B J K M Q, .k5 B J K M R, .k5 B J K M S, .k5 B J M O T, .k5 D F G I J, .k5 D F G J K,
  .k5 D F G J O, .k5 D F G K M, .k5 D F G L M, .k5 D F G L O, .k5 D F G M O, .k5 D F I J M, .k5 D F I J O, .k5 D F I K M
]
private def sp21 : List (OrigSpec) := [
  .k5 D F I K O, .k5 D F I L M, .k5 D F I L O, .k5 D F J K M, .k5 D F K M O, .k5 D F K Q R, .k5 D F L M S, .k5 D F L Q R,
  .k5 D G I J M, .k5 D G I J O, .k5 D G I K M, .k5 D G I K O, .k5 D G I L O, .k5 D G I M O, .k5 D G J K M, .k5 D G J M O,
  .k5 D G J O R, .k5 D G K M O, .k5 D G M O T, .k5 D I K M O, .k5 D I K M Q, .k5 D I M R T, .k5 D J K M O, .k5 D J K M Q,
  .k5 E F G I J, .k5 E F G J K, .k5 E F G J M, .k5 E F G J O, .k5 E F G K M, .k5 E F G K O, .k5 E F G K Q, .k5 E F G K S
]
private def sp22 : List (OrigSpec) := [
  .k5 E F G L M, .k5 E F G L O, .k5 E F G L Q, .k5 E F G L S, .k5 E F G M O, .k5 E F I J M, .k5 E F I J O, .k5 E F I K M,
  .k5 E F I K O, .k5 E F I K Q, .k5 E F I L O, .k5 E F I M O, .k5 E F I M Q, .k5 E F J K M, .k5 E F J L M, .k5 E F J M O,
  .k5 E F K M O, .k5 E F L M Q, .k5 E F M Q R, .k5 E F O Q S, .k5 E G I J M, .k5 E G I J O, .k5 E G I K M, .k5 E G I K O,
  .k5 E G I K Q, .k5 E G I K R, .k5 E G I K S, .k5 E G I L O, .k5 E G I M O, .k5 E G I M Q, .k5 E G J K M, .k5 E G J K Q
]
private def sp23 : List (OrigSpec) := [
  .k5 E G J M O, .k5 E G J O R, .k5 E G J O T, .k5 E G J Q R, .k5 E G J R S, .k5 E G J R T, .k5 E G J S T, .k5 E G K M O,
  .k5 E G K M R, .k5 E G K Q R, .k5 E G M O T, .k5 E G M Q R, .k5 E G O Q S, .k5 E G O R S, .k5 E G Q R T, .k5 E I J M O,
  .k5 E I J Q R, .k5 E I K L M, .k5 E I K M O, .k5 E I L Q R, .k5 E I M O T, .k5 E I Q R T, .k5 E J K M O, .k5 E J K M Q,
  .k5 E J K M R, .k5 E J K M S, .k5 E J K Q R, .k5 E J K S T, .k5 E J M O T, .k5 E J M Q R, .k5 E J O Q S, .k5 E J O R S
]
private def sp24 : List (OrigSpec) := [
  .k5 E J O S T, .k5 E J Q S T, .k5 E J R S T, .k5 E K O Q S, .k5 E K R S T, .k5 E M O Q S, .k5 E M O R S, .k5 E M Q S T,
  .k5 E M R S T, .k5 E O Q S T, .k5 E O R S T, .k5 F G I L O, .k5 F G J M O, .k5 F I K L M, .k5 F I K M O, .k5 F I K M Q,
  .k5 F I K M S, .k5 F I K Q R, .k5 F I K Q T, .k5 F I K S T, .k5 F I L M Q, .k5 F I L Q R, .k5 F I R S T, .k5 F J K M O,
  .k5 F J K M Q, .k5 F L M Q R, .k5 F L Q R T, .k5 F M R S T, .k5 F O Q S T, .k5 F O R S T, .k5 G I J M O, .k5 G I J Q R
]
private def sp25 : List (OrigSpec) := [
  .k5 G I K L M, .k5 G I K M O, .k5 G I K M Q, .k5 G I K Q R, .k5 G I K Q S, .k5 G I L M O, .k5 G I L M Q, .k5 G I L O Q,
  .k5 G I L Q R, .k5 G I L Q T, .k5 G I L S T, .k5 G I M O T, .k5 G I M Q R, .k5 G I M S T, .k5 G I Q S T, .k5 G I R S T,
  .k5 G J K M O, .k5 G J K M Q, .k5 G J K M R, .k5 G J K M S, .k5 G J K M T, .k5 G J K Q R, .k5 G J K R S, .k5 G J K S T,
  .k5 G J M O T, .k5 G J M Q R, .k5 G J M Q T, .k5 G J M R S, .k5 G J M S T, .k5 G J O Q S, .k5 G J O R S, .k5 G J Q R T
]
private def sp26 : List (OrigSpec) := [
  .k5 G J Q S T, .k5 G J R S T, .k5 G K L M Q, .k5 G K O Q S, .k5 G K Q R T, .k5 G K Q S T, .k5 G K R S T, .k5 G M O Q S,
  .k5 G M O R S, .k5 G M O S T, .k5 G M Q R T, .k5 G M Q S T, .k5 G M R S T, .k5 G O Q S T, .k5 G O R S T, .k5 I J M Q R,
  .k5 I K L M Q, .k5 I K L M R, .k5 I K M Q R, .k5 I K M Q T, .k5 I K M S T, .k5 I K R S T, .k5 I L M Q T, .k5 I L O Q S,
  .k5 I L Q S T, .k5 I M O Q S, .k5 I M R S T, .k5 I O Q S T, .k5 I O R S T, .k5 J K M O Q, .k5 J K M O T, .k5 J K M Q R
]
private def sp27 : List (OrigSpec) := [
  .k5 J K M Q T, .k5 J K M S T, .k5 J K Q R T, .k5 J K Q S T, .k5 J K R S T, .k5 J L M Q T, .k5 J L M S T, .k5 J M O Q S,
  .k5 J M Q R T, .k5 J M Q S T, .k5 J M R S T, .k5 J O Q S T, .k5 J O R S T, .k5 K L M Q R, .k5 K L M Q S, .k5 K L M S T,
  .k5 K L R S T, .k5 K O Q S T, .k5 K O R S T, .k5 M O Q S T, .k5 M O R S T, .k6 A B D F G I, .k6 A B D F G L, .k6 A B D F I K,
  .k6 A B D F I L, .k6 A B D F I R, .k6 A B D F I S, .k6 A B D F K L, .k6 A B D F L M, .k6 A B D F L Q, .k6 A B D F L R, .k6 A B D F L S
]
private def sp28 : List (OrigSpec) := [
  .k6 A B D F L T, .k6 A B D F M S, .k6 A B D F Q S, .k6 A B D F S T, .k6 A B D G I L, .k6 A B D G J K, .k6 A B D G K L, .k6 A B D I K L,
  .k6 A B D I L M, .k6 A B D I L S, .k6 A B D I Q S, .k6 A B D I R S, .k6 A B D I S T, .k6 A B D J K L, .k6 A B D K L S, .k6 A B D L M S,
  .k6 A B D L Q R, .k6 A B D L Q S, .k6 A B D L R S, .k6 A B D L S T, .k6 A B D M Q R, .k6 A B D M S T, .k6 A B D Q S T, .k6 A B E F I L,
  .k6 A B E F K L, .k6 A B E F L M, .k6 A B E I K L, .k6 A B E J K L, .k6 A B F I K L, .k6 A B F I K M, .k6 A B F I L M, .k6 A B F I M Q
]
private def sp29 : List (OrigSpec) := [
  .k6 A B F J K L, .k6 A B F L M S, .k6 A B F L R S, .k6 A B F L S T, .k6 A B G I K L, .k6 A B G I L M, .k6 A B G J K L, .k6 A B I L S T,
  .k6 A B L M R S, .k6 A B L M S T, .k6 A B L Q R S, .k6 A B M Q R S, .k6 A D E F I L, .k6 A D E F K L, .k6 A D E F L M, .k6 A D E F L Q,
  .k6 A D E F L S, .k6 A D E J K L, .k6 A D F G I L, .k6 A D F I K L, .k6 A D F I L M, .k6 A D F I L S, .k6 A D F J K L, .k6 A D F K M Q,
  .k6 A D F L M Q, .k6 A D F L M S, .k6 A D F L Q S, .k6 A D F L S T, .k6 A D F M S T, .k6 A D F Q R S, .k6 A D I J K L, .k6 A D I K L S
]
private def sp30 : List (OrigSpec) := [
  .k6 A D I K Q S, .k6 A D I L S T, .k6 A D L Q R S, .k6 A D M Q R S, .k6 A E F I K L, .k6 A E F I Q S, .k6 A E F J K L, .k6 A E F L Q R,
  .k6 A E F L S T, .k6 A E F Q R S, .k6 A E G I K L, .k6 A E G I L S, .k6 A E G J K L, .k6 A E I J K L, .k6 A E I K M Q, .k6 A E I L M S,
  .k6 A E I L S T, .k6 A F G I K L, .k6 A F G J K L, .k6 A F I J K L, .k6 A F I K L S, .k6 A F I K Q S, .k6 A F I L S T, .k6 A F L M O Q,
  .k6 A F L M S T, .k6 A F L Q R S, .k6 A F L Q R T, .k6 A F L Q S T, .k6 A F M Q R S, .k6 A G I L S T, .k6 A I J K L S, .k6 A L M Q R S
]
private def sp31 : List (OrigSpec) := [
  .k6 B D F G I L, .k6 B D F I K L, .k6 B D F I K S, .k6 B D F I L M, .k6 B D F I L S, .k6 B D F I L T, .k6 B D F I Q S, .k6 B D F J K L,
  .k6 B D F K Q S, .k6 B D F L M S, .k6 B D F L Q R, .k6 B D F L R S, .k6 B D F L S T, .k6 B D F Q R S, .k6 B D G I K L, .k6 B D G I L M,
  .k6 B D G J K L, .k6 B D G L S T, .k6 B D I J K L, .k6 B D I K L S, .k6 B D I K M Q, .k6 B D I K M S, .k6 B D I K Q S, .k6 B D I K R S,
  .k6 B D I K S T, .k6 B D I L M S, .k6 B D I L R S, .k6 B D I L S T, .k6 B D I Q R S, .k6 B D I Q S T, .k6 B D L M O Q, .k6 B D L M R S
]
private def sp32 : List (OrigSpec) := [
  .k6 B D L M S T, .k6 B D L Q R S, .k6 B D L Q S T, .k6 B D M Q R S, .k6 B E F I K L, .k6 B E F I L S, .k6 B E F L S T, .k6 B E G I K L,
  .k6 B E G I Q S, .k6 B E G J K L, .k6 B E L Q R S, .k6 B F G I K L, .k6 B F G I L M, .k6 B F G I L S, .k6 B F G J K L, .k6 B F I J K L,
  .k6 B F I L S T, .k6 B F L M O Q, .k6 B F L M S T, .k6 B F L Q R S, .k6 B F L Q S T, .k6 B G L Q R S, .k6 B I J K L S, .k6 B L M Q R S,
  .k6 D E F I K L, .k6 D E F I K Q, .k6 D E F I L M, .k6 D E F I L S, .k6 D E F I Q S, .k6 D E F J K L, .k6 D E F K M Q, .k6 D E F K Q S
]
private def sp33 : List (OrigSpec) := [
  .k6 D E F L M Q, .k6 D E F L M S, .k6 D E F L Q R, .k6 D E F L Q S, .k6 D E F L Q T, .k6 D E F L R S, .k6 D E F L R T, .k6 D E F L S T,
  .k6 D E F M S T, .k6 D E F Q R S, .k6 D E F Q S T, .k6 D E G I K L, .k6 D E G I L M, .k6 D E G I L S, .k6 D E G I M Q, .k6 D E G I O R,
  .k6 D E G J K L, .k6 D E G J O R, .k6 D E G K M Q, .k6 D E G K Q S, .k6 D E G K R S, .k6 D E G M O R, .k6 D E I J K L, .k6 D E I K M Q,
  .k6 D E I K R S, .k6 D E I L S T, .k6 D E I M R S, .k6 D E I M S T, .k6 D E J K L T, .k6 D E K M O R, .k6 D E K M R S, .k6 D E K Q R S
]
private def sp34 : List (OrigSpec) := [
  .k6 D E L M O R, .k6 D E L M S T, .k6 D E L Q R S, .k6 D E L Q S T, .k6 D F G I K L, .k6 D F G I L M, .k6 D F G I L S, .k6 D F G I O R,
  .k6 D F G I Q S, .k6 D F G I R S, .k6 D F G J K L, .k6 D F G J O Q, .k6 D F G J O R, .k6 D F G K Q S, .k6 D F I J K L, .k6 D F I K L S,
  .k6 D F I K M Q, .k6 D F I K M S, .k6 D F I K Q S, .k6 D F I K R S, .k6 D F I L M S, .k6 D F I L S T, .k6 D F I M Q S, .k6 D F I Q R S,
  .k6 D F J K L S, .k6 D F J Q R S, .k6 D F K M O R, .k6 D F K M Q S, .k6 D F K Q R S, .k6 D F L M O Q, .k6 D F L M O R, .k6 D F L M Q R
]
private def sp35 : List (OrigSpec) := [
  .k6 D F L M R S, .k6 D F L M S T, .k6 D F L Q R S, .k6 D F L Q R T, .k6 D F L Q S T, .k6 D F M Q R S, .k6 D G I L M S, .k6 D G I L S T,
  .k6 D G J M R S, .k6 D G K Q R S, .k6 D I J K L Q, .k6 D I J K L S, .k6 D I J K R S, .k6 D I J M Q S, .k6 D I K M O R, .k6 D I K Q R S,
  .k6 D J K Q R S, .k6 D J M Q R S, .k6 D K M Q R S, .k6 D L M Q R S, .k6 E F I J K L, .k6 E F L Q R S, .k6 E F L Q R T, .k6 E G J K L Q,
  .k6 E G J L S T, .k6 E G K Q R S, .k6 E G L Q R S, .k6 E I J K L R, .k6 E I K M Q R, .k6 E I K M R S, .k6 F G I K L R, .k6 F G I K L S
]
private def sp36 : List (OrigSpec) := [
  .k6 F G I K M Q, .k6 F G I K M S, .k6 F G I K O R, .k6 F G I K Q S, .k6 F G I K R S, .k6 F G I L M S, .k6 F G I L R S, .k6 F G I L S T,
  .k6 F G I Q R S, .k6 F G J K L S, .k6 F G J K Q S, .k6 F G J K R S, .k6 F G J M O T, .k6 F G J Q R S, .k6 F G K M O R, .k6 F G K Q R S,
  .k6 F G L Q R S, .k6 F G M Q R S, .k6 F I J K L S, .k6 F I J K Q S, .k6 F I J K R S, .k6 F I K L R T, .k6 F I K M Q R, .k6 F I K M R S,
  .k6 F I K M S T, .k6 F I K Q R S, .k6 F I M Q R S, .k6 F K M Q R S, .k6 F L M Q R S, .k6 G I K Q R S, .k6 G J K L S T, .k6 I J K L Q R
]
private def sp37 : List (OrigSpec) := [
  .k6 I J K L R S, .k6 I J K L R T, .k6 I J K L S T, .k6 I J K Q R S, .k6 I J L Q R S, .k6 I J M Q R S, .k6 I K M Q R S, .j44 A G D F B E,
  .j44 A I B D E F, .j44 A I B D E G, .j44 A I B F E G, .j44 A I D E B G, .j44 A I D F B E, .j44 A I D F B G, .j44 A I D F E G, .j44 A I E F B G,
  .j35 A I D B E F, .j35 A I F B D G, .j44 A J B D E F, .j44 A J B D E G, .j44 A J B I E F, .j44 A J D F B E, .j44 A J D I B E, .j44 A J D I B F,
  .j44 A J D I E F, .j44 A J D I E G, .j44 A J F G B D, .j44 A J F I B D, .j44 A J F I B E, .j44 A J F I E G, .j44 A J G I B D, .j35 A J I B D F
]
private def sp38 : List (OrigSpec) := [
  .j44 A K B D E G, .j44 A K D E B G, .j44 A K D F B E, .j44 A K E F G J, .j44 A K F G B E, .j35 A K I B D F, .j44 A L B D E F, .j44 A L B D F I,
  .j44 A L B D G I, .j44 A L B D J K, .j44 A L D F J K, .j35 A L B D F I, .j35 A L B D F K, .j35 A L B D G K, .j35 A L B D I K, .j35 A L B E F I,
  .j35 A L B E G I, .j35 A L B E G K, .j35 A L B F I K, .j35 A L B F J K, .j35 A L D B E F, .j35 A L D B E I, .j35 A L D B E K, .j35 A L D B G I,
  .j35 A L D B G K, .j35 A L D B I K, .j35 A L D E F I, .j35 A L D E F K, .j35 A L D E G I, .j35 A L D E G K, .j35 A L D F G I, .j35 A L D F I K
]
private def sp39 : List (OrigSpec) := [
  .j35 A L D G J K, .j35 A L F B D G, .j35 A L F B D I, .j35 A L F B D K, .j35 A L F B G I, .j35 A L F D G K, .j35 A L F D I K, .j35 A L F E G I,
  .j35 A L F G I K, .j35 A L F I J K, .j44 A M F L E G, .j44 A M I J B D, .j35 A M B B D L, .j35 A M B D F L, .j35 A M B E I L, .j35 A M D E F L,
  .j35 A M F E G L, .j35 A M L B D F, .j35 A M L B D I, .j35 A M L B F I, .j35 A M L D E F, .j35 A M L D F I, .j35 A M L F I K, .j44 A Q L M F L,
  .j44 B I D F E G, .j44 B J D F E G, .j44 B J D I E F, .j44 B J D I E G, .j44 B J F I D G, .j44 B J F I E G, .j35 B J I D F G, .j44 B K D E G I
]
private def sp40 : List (OrigSpec) := [
  .j44 B K D F E G, .j44 B K D F E I, .j44 B K D F G I, .j44 B K D F G J, .j44 B K D G E J, .j44 B K D I E G, .j44 B K D I E J, .j44 B K D I G J,
  .j44 B K E F G I, .j44 B K F I E J, .j44 B L D E D F, .j44 B L D E G J, .j44 B L D E J K, .j44 B L D F E I, .j44 B L D F G I, .j44 B L D F J K,
  .j35 B L D E F I, .j35 B L D E F K, .j35 B L D E G I, .j35 B L D E G K, .j35 B L D E I K, .j35 B L D E J K, .j35 B L D F G I, .j35 B L D F I K,
  .j35 B L D F J K, .j35 B L D G I K, .j35 B L D G J K, .j35 B L D I J K, .j35 B L F D I K, .j35 B L F D J K, .j35 B L F E G I, .j35 B L F E I K
]
private def sp41 : List (OrigSpec) := [
  .j35 B L F G I K, .j35 B L F G J K, .j44 B M D F G J, .j44 B M D I E J, .j44 B M D J E G, .j44 B M D K F G, .j44 B M F J E G, .j44 B M F L E G,
  .j44 B M I J E G, .j44 B M I K E G, .j44 B M I L E G, .j35 B M D E F L, .j35 B M D F I L, .j35 B M L D F I, .j35 B M L D G I, .j35 B M L D I K,
  .j35 B M L E G I, .j35 B M L F I K, .j44 B O G J E G, .j44 B O G J F G, .j44 B Q D L G K, .j44 B Q F L G J, .j44 B Q F L G K, .j44 B Q F L J K,
  .j44 B Q F L J M, .j44 B Q I L F L, .j35 B Q L D F O, .j35 B Q L D G J, .j35 B Q L D G K, .j35 B Q L D I K, .j35 B Q L D I M, .j35 B Q L D J K
]
private def sp42 : List (OrigSpec) := [
  .j35 B Q L D J M, .j35 B Q L D K M, .j35 B Q L E J M, .j35 B Q L F G K, .j35 B Q L F I K, .j35 B Q M D F L, .j35 B Q M D I K, .j35 B Q M G I K,
  .j44 D J F I E G, .j44 D K F G E J, .j44 D K F I E G, .j44 D K F I E J, .j44 D K F I G J, .j44 D K G I E J, .j35 D K F E F I, .j35 D K F E G I,
  .j35 D L F E G I, .j35 D L F E G J, .j35 D L F E I K, .j35 D L F E J K, .j35 D L F G I K, .j35 D L F G J K, .j35 D L F I J K, .j35 D L I E J K,
  .j44 D M F G E J, .j44 D M F I E J, .j44 D M F I G J, .j44 D M F J E G, .j44 D M F K E F, .j44 D M F K E G, .j44 D M F K E J, .j44 D M F K G J
]
private def sp43 : List (OrigSpec) := [
  .j44 D M F K I J, .j44 D M F L E F, .j44 D M F L E G, .j44 D M F L E I, .j44 D M F L E J, .j44 D M F L G I, .j44 D M G I E J, .j44 D M G K E J,
  .j44 D M I J E G, .j44 D M I J F G, .j44 D M I K E G, .j44 D M I K E J, .j44 D M I K F G, .j44 D M I K F J, .j44 D M I K G J, .j44 D M I L E G,
  .j44 D M I L F G, .j44 D M J K F G, .j44 D M K L F G, .j35 D M F E F L, .j35 D M F E G I, .j35 D M F E G L, .j35 D M K F G J, .j35 D M L E F I,
  .j35 D M L E F K, .j35 D M L E F L, .j35 D M L E G I, .j35 D M L E I K, .j35 D M L F G I, .j35 D M L F G J, .j35 D M L F I K, .j35 D M L G I L
]
private def sp44 : List (OrigSpec) := [
  .j44 D O G J E G, .j44 D Q F G E O, .j44 D Q F I E G, .j44 D Q F I E O, .j44 D Q F J E O, .j44 D Q F K E I, .j44 D Q F K E J, .j44 D Q F K E M,
  .j44 D Q F K E O, .j44 D Q F K G M, .j44 D Q F K J M, .j44 D Q F L E F, .j44 D Q F L E M, .j44 D Q F L E O, .j44 D Q F L G M, .j44 D Q F L J M,
  .j44 D Q F M E J, .j44 D Q F M E O, .j44 D Q F M G J, .j44 D Q G L E K, .j44 D Q G L E O, .j44 D Q G L J M, .j44 D Q I J E O, .j44 D Q I K E O,
  .j44 D Q I L E K, .j44 D Q I L E O, .j44 D Q I L G K, .j44 D Q I L G M, .j44 D Q I L K M, .j44 D Q I L M O, .j44 D Q L M E O, .j44 D Q L M G J
]
private def sp45 : List (OrigSpec) := [
  .j44 D Q L M I J, .j35 D Q F E G O, .j35 D Q F E I M, .j35 D Q F E I O, .j35 D Q F G I M, .j35 D Q I E F K, .j35 D Q I E G K, .j35 D Q I F K M,
  .j35 D Q L E F I, .j35 D Q L E F J, .j35 D Q L E F K, .j35 D Q L E F M, .j35 D Q L E F O, .j35 D Q L E G I, .j35 D Q L E G J, .j35 D Q L E G K,
  .j35 D Q L E G M, .j35 D Q L E G O, .j35 D Q L E I K, .j35 D Q L E I M, .j35 D Q L E J K, .j35 D Q L E J M, .j35 D Q L E J O, .j35 D Q L E K M,
  .j35 D Q L E M O, .j35 D Q L F G I, .j35 D Q L F G J, .j35 D Q L F G K, .j35 D Q L F G M, .j35 D Q L F G O, .j35 D Q L F I K, .j35 D Q L F I M
]
private def sp46 : List (OrigSpec) := [
  .j35 D Q L F J K, .j35 D Q L F J M, .j35 D Q L F K M, .j35 D Q L G I K, .j35 D Q L G I M, .j35 D Q L G J M, .j35 D Q L G J O, .j35 D Q L G K M,
  .j35 D Q L G M O, .j35 D Q L I J K, .j35 D Q L I J M, .j35 D Q L I J O, .j35 D Q L I K M, .j35 D Q L I K O, .j35 D Q L I M O, .j35 D Q L J M O,
  .j35 D Q L K M O, .j35 D Q M E F I, .j35 D Q M E F K, .j35 D Q M E F L, .j35 D Q M E I K, .j35 D Q M F I K, .j44 D R F J E O, .j44 D R F L E O,
  .j44 D R G I E O, .j44 D R G J E O, .j44 D R G K E O, .j44 D R I J E O, .j44 D R I K E O, .j44 D R I M E J, .j44 D R I M E O, .j44 D R J K E O
]
private def sp47 : List (OrigSpec) := [
  .j44 D R J M E O, .j44 D R K M E O, .j44 D R L Q E O, .j35 D R I E F O, .j35 D R L E F M, .j35 D R L E F O, .j35 D R L E G I, .j35 D R L I K O,
  .j35 D S F E I Q, .j35 D S F E K Q, .j35 D S F G I R, .j35 D S F I K R, .j35 D S F L Q R, .j35 D S I F K R, .j35 D S L E I Q, .j35 D S L F G R,
  .j35 D S L F I R, .j35 D S L F J R, .j35 D S L F K Q, .j35 D S L F K R, .j35 D S L F L R, .j35 D S L F M R, .j35 D S L G K Q, .j35 D S L I J R,
  .j35 D S L I K Q, .j35 D S L I K R, .j35 D S L M Q R, .j35 D S M E K Q, .j35 D S M F I L, .j35 D S M F K Q, .j35 D S M G K Q, .j35 D S Q E K M
]
private def sp48 : List (OrigSpec) := [
  .j44 E K F G G J, .j44 E K F I G J, .j44 E L F G G I, .j44 E L F G J K, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K, .j44 E M F I G J,
  .j44 E M F K G J, .j44 E M F L G J, .j44 E M I K G J, .j44 E O G I K M, .j44 E Q F G J O, .j44 E Q F I G O, .j44 E Q F I J O, .j44 E Q F J G O,
  .j44 E Q F K G M, .j44 E Q F K G O, .j44 E Q F K J O, .j44 E Q F L G K, .j44 E Q F L G M, .j44 E Q F L G O, .j44 E Q F L J K, .j44 E Q F L J M,
  .j44 E Q F L J O, .j44 E Q F L K M, .j44 E Q F L M O, .j44 E Q F M G O, .j44 E Q G I J M, .j44 E Q G I J O, .j44 E Q G L J O, .j44 E Q G M J O
]
private def sp49 : List (OrigSpec) := [
  .j44 E Q I K G O, .j44 E Q I L G M, .j44 E Q I L G O, .j44 E Q I L J M, .j44 E Q I L J O, .j44 E Q I M J O, .j44 E Q J K G O, .j44 E Q K M G O,
  .j44 E Q L M J O, .j35 E Q F G J O, .j35 E Q F K M O, .j35 E Q F L M O, .j35 E Q K I J M, .j35 E Q K I M O, .j35 E Q L G I K, .j35 E Q L G J O,
  .j35 E Q L G M O, .j35 E Q L I J K, .j35 E Q L I J M, .j35 E Q L I J O, .j35 E Q L I K M, .j35 E Q L J M O, .j35 E Q L K M O, .j44 E R F G J O,
  .j44 E R F I G M, .j44 E R F I G O, .j44 E R F J G O, .j44 E R F K G O, .j44 E R F M G O, .j44 E R G I J O, .j44 E R G Q J O, .j44 E R I J G M
]
private def sp50 : List (OrigSpec) := [
  .j44 E R I J G O, .j44 E R I K G M, .j44 E R I K G O, .j44 E R I K J O, .j44 E R I M J O, .j44 E R I Q G O, .j44 E R I Q J O, .j44 E R J K G O,
  .j44 E R J M G O, .j44 E R J Q G O, .j44 E R K M G O, .j44 E R K Q G O, .j44 E R L Q G O, .j44 E S F L J O, .j44 E T M O J M, .j35 F L I G J K,
  .j35 F L K G I K, .j35 F L K G J K, .j44 F M I K G I, .j44 F M I K G J, .j35 F M L G I K, .j35 F M L G I L, .j44 F O I L G J, .j44 F Q I J G O,
  .j44 F Q I K G J, .j44 F Q I K G K, .j44 F Q I K G M, .j44 F Q I K G O, .j44 F Q I K J M, .j44 F Q I L G J, .j44 F Q I L G K, .j44 F Q I L G M
]
private def sp51 : List (OrigSpec) := [
  .j44 F Q I L G O, .j44 F Q I L J M, .j44 F Q I L K M, .j44 F Q I L L M, .j44 F Q I L L O, .j44 F Q I M G J, .j44 F Q I M G O, .j44 F Q J K G J,
  .j44 F Q J K G O, .j44 F Q K L G O, .j44 F Q K M G O, .j44 F Q L M G J, .j44 F Q L M G O, .j44 F Q L M I J, .j44 F Q L M I K, .j35 F Q I G J K,
  .j35 F Q K G J O, .j35 F Q K I M O, .j35 F Q K J M O, .j35 F Q L G I K, .j35 F Q L G I M, .j35 F Q L G I O, .j35 F Q L G J K, .j35 F Q L G J M,
  .j35 F Q L G J O, .j35 F Q L G K M, .j35 F Q L G K O, .j35 F Q L G M O, .j35 F Q L I J K, .j35 F Q L I J M, .j35 F Q L I J O, .j35 F Q L I K M
]
private def sp52 : List (OrigSpec) := [
  .j35 F Q L I K O, .j35 F Q L I M O, .j35 F Q L J M O, .j35 F Q L K M O, .j35 F Q M G I K, .j35 F Q M G I O, .j35 F Q M G J O, .j35 F Q M I J O,
  .j35 F Q M I K O, .j44 F R I K G J, .j44 F R I K G O, .j44 F R I L G M, .j44 F R I L G O, .j44 F R I L G Q, .j44 F R I Q G J, .j44 F R I Q G O,
  .j44 F R J K G O, .j44 F R J Q G K, .j44 F R J Q G O, .j44 F R K L G O, .j44 F R K M G O, .j44 F R K Q G O, .j44 F R L M G O, .j44 F R L Q G O,
  .j44 F R M Q G O, .j35 F R K G J O, .j35 F R L G I M, .j35 F R L G I O, .j35 F R L G J K, .j35 F R L G J M, .j35 F R L G J O, .j35 F R L G M O
]
private def sp53 : List (OrigSpec) := [
  .j35 F R L I J K, .j35 F R L I J M, .j35 F R L I K O, .j35 F R L J M O, .j35 F R L K M O, .j35 F R Q K M O, .j44 F S I K J R, .j44 F S I L J K,
  .j44 F S I Q G J, .j44 F S I Q J K, .j44 F S L Q G J, .j35 F S I J K L, .j35 F S L G I L, .j35 F S L G I R, .j35 F S L G J Q, .j35 F S L G J R,
  .j35 F S L G K Q, .j35 F S L G K R, .j35 F S L G M Q, .j35 F S L G M R, .j35 F S L G Q R, .j35 F S L I J Q, .j35 F S L I J R, .j35 F S L I K M,
  .j35 F S L I K O, .j35 F S L I K Q, .j35 F S L I K R, .j35 F S L I L R, .j35 F S L I M Q, .j35 F S L I M R, .j35 F S L I Q R, .j35 F S L J K L
]
private def sp54 : List (OrigSpec) := [
  .j35 F S L J Q R, .j35 F S L K M Q, .j35 F S L K M R, .j35 F S L K Q R, .j35 F S L L Q R, .j35 F S L M Q R, .j35 F S M I K Q, .j35 F S M L Q R,
  .j35 F S Q L Q R, .j35 F T L G L S, .j35 F T S K M O, .j35 F T S L Q R, .j44 G L I K J K, .j44 G Q I J M O, .j44 G Q I K J O, .j44 G Q I K M O,
  .j44 G Q I L J K, .j44 G Q I L J M, .j44 G Q I L J O, .j44 G Q I L K M, .j44 G Q I L M O, .j44 G Q I M J O, .j44 G Q I M M O, .j44 G Q J K M O,
  .j44 G Q K L J O, .j44 G Q L M J O, .j35 G Q I J M O, .j35 G Q I K M O, .j35 G Q L J M O, .j35 G Q L K M O, .j44 G R I J M O, .j44 G R I K J O
]
private def sp55 : List (OrigSpec) := [
  .j44 G R I L J O, .j44 G R I M J O, .j44 G R I Q J O, .j44 G R I Q M O, .j44 G R J K M O, .j44 G R J Q M O, .j44 G R K L J O, .j44 G R K M J O,
  .j44 G R K Q J M, .j44 G R K Q J O, .j44 G R K Q M O, .j44 G R M Q J O, .j44 G S I L M Q, .j44 G S I L Q R, .j44 G S K Q Q R, .j35 G S L K M R,
  .j35 G S L K Q R, .j44 G T R S M O, .j35 I O L J K L, .j44 I Q K M J O, .j44 I Q L M J O, .j44 I Q L M K O, .j35 I Q K J M O, .j35 I Q L J K L,
  .j35 I Q L J K O, .j35 I Q L J M O, .j35 I Q L K M O, .j44 I R K M J O, .j44 I R K Q J M, .j44 I R K Q J O, .j44 I R L M J O, .j44 I R L Q J K
]
private def sp56 : List (OrigSpec) := [
  .j44 I R L Q J M, .j44 I R L Q J O, .j44 I R L Q K M, .j44 I R L Q K O, .j44 I R M Q J O, .j35 I R K J M O, .j35 I R L J K O, .j35 I R L J M O,
  .j35 I R L K M O, .j44 I S L M J R, .j44 I S L M K Q, .j44 I S L M K R, .j44 I S L Q K M, .j44 I S L Q K R, .j44 I S M Q K M, .j35 I S K J K L,
  .j35 I S L J K L, .j35 I S L J K Q, .j35 I S L J K R, .j35 I S L J M Q, .j35 I S L J M R, .j35 I S L J Q R, .j35 I S L K M O, .j35 I S L K M Q,
  .j35 I S L K M R, .j35 I S L K Q R, .j35 I S L M Q R, .j35 I S M J K L, .j44 I T L Q Q S, .j44 I T L S J O, .j44 I T L S J R, .j44 I T L S M O
]
private def sp57 : List (OrigSpec) := [
  .j44 I T L S Q R, .j44 I T M R J O, .j44 I T Q R M O, .j44 I T Q S M O, .j44 I T R S M O, .j44 I T R S M R, .j35 I T L K M S, .j44 J R K Q M O,
  .j44 J R L Q M O, .j44 J S K M M R, .j44 J S K M Q R, .j44 J S L M Q R, .j35 J S L M Q R, .j44 J T L M M R, .j44 J T L M Q R, .j44 J T Q S M O,
  .j44 J T R S M O, .j44 J T R S M R, .j44 K Q L M M O, .j44 K R L Q M O, .j44 K S L M Q R, .j44 K S L Q M R, .j35 K S L M Q R, .j35 K S L O Q R,
  .j44 K T L M M O, .j44 K T L M M R, .j44 K T L Q Q S, .j44 K T L S M O, .j44 K T L S Q R, .j44 K T Q R M O, .j44 K T Q S M O, .j44 K T R S M O
]
private def sp58 : List (OrigSpec) := [
  .j44 K T R S M R, .j44 K T R S Q R, .j35 L S Q M Q R, .j35 L S R M Q R, .j44 L T R S M O, .j44 L T R S M R, .j44 L T R S M S, .j35 L T S M Q R,
  .j35 L T S M Q S, .j44 M T R S Q R, .j44 O T R S Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.leaf sp7) (.node (.leaf sp8) (.leaf sp9))) (.node (.node (.leaf sp10) (.leaf sp11)) (.node (.leaf sp12) (.leaf sp13))))) (.node (.node (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16))) (.node (.node (.leaf sp17) (.leaf sp18)) (.node (.leaf sp19) (.leaf sp20)))) (.node (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.leaf sp24))) (.node (.node (.leaf sp25) (.leaf sp26)) (.node (.leaf sp27) (.leaf sp28)))))) (.node (.node (.node (.node (.leaf sp29) (.node (.leaf sp30) (.leaf sp31))) (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.leaf sp35)))) (.node (.node (.node (.leaf sp36) (.leaf sp37)) (.node (.leaf sp38) (.leaf sp39))) (.node (.node (.leaf sp40) (.leaf sp41)) (.node (.leaf sp42) (.leaf sp43))))) (.node (.node (.node (.leaf sp44) (.node (.leaf sp45) (.leaf sp46))) (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.leaf sp50)))) (.node (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.leaf sp54))) (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.leaf sp58))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N I K M,P K M R,N K M Q,P M R S],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A O,k E D T,k B J M,k B S S,k E G O,k E J L,k B J L,k B S T,k B J K,k B O K,k J A A,k D L D,k D S D,k G A Q,k F E K,k F F O,k D F M,k I E F]), ([P K M R,P L S T,P M R S,N K M Q],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J G K,k B S S,k D Q G,k E J L,k E A F,k E E S,k F K M,k F M F,k J D G,k B S T,k D F Q,k F L F,k B O K,k F F I,k I R T,k I E B,k D Q K,k D F T,k I G Q,k G G K,k F I D]),
  ([P I L S,N G J O,P L S T,P E J K,P G J K,P F I L],[k A A B,k A A D,k A A I,k A A J,k A A M,k B D B,k F I D,k D F E,k D Q G,k B D A,k F L F,k F E F,k D S K,k I B D,k A R I,k D D Q,k A R G,k F O O,k D F T,k E Q K,k G I A]), ([P A B D,N E F L,P D G I,N F M Q,P G J Q,P F I K,P I K M,P B D F,P M Q R,N G J O,P D F L],[k A A G,k E K L,k D R S,k E S Q,k F T S,k G A E,k G L T,k F O S,k D I K]),
  ([N E F L,P A D F,P M Q R,P D F L,N G I K,P M S T,P I K M,N I K R,P A E G,P E G I,P D G I,N F M Q,P G J Q,P F I K,P B D F,N G J O],[k A A E,k A A G,k A A J,k A A K,k A A O,k J G O,k E B J,k B T M,k F O I,k G S L,k G E Q,k F D F,k D R S,k E Q I,k F T M,k J F B,k E O K,k E E A,k G G E]), ([N A B D,P E I L,P M Q R,N G I K,P A D L,P M S T,N G I L,P I K M,N I K R,P A E G],[k A A E,k A A G,k A A J,k A A K,k A A O,k D E Q,k D S I,k B T M,k E B J,k A D M,k F O I,k G S L,k G E Q,k F D F,k E E E,k E R Q,k F T O,k J F B,k E O K,k E E A,k G G E]),
  ([N E G J,P F I K,N G J O,P I K M,P M Q R,P F G J,P D F L,P M S T,N G I L,P L S T,N D F I],[k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k D D Q,k D J Q,k F M E,k F M G,k B K G,k D O L,k D S K,k D F E,k B M I,k J E J,k B F E,k F O O,k G A G,k F D G,k B M M,k D T A,k A D F,k E Q K,k E J B,k I R D,k I Q J,k J G Q,k A Q A,k J G R,k E K L,k I J K,k E S Q,k F T S,k G A E,k G L T,k F O S,k D I K]), ([P L M Q,P A B D,P K R S,P L S T,N G J O,P E G O,P B G I,N A D E,P F K M,P E I K,P I K M,P D F M,P M Q R],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k F K L,k E S Q,k F K A,k D B J,k E G O,k E E S,k F T S,k G K K,k G K G,k F O K,k I F K,k D B E,k G B A,k G D J,k I A A,k E M A]),
  ([P B G J,P E G O,P K R S,P F K Q,P A B D,P L S T,P L Q R,N B D F,P G J K],[k A A B,k A A J,k A A K,k A A M,k A A O,k G B A,k G D J,k D F E,k E G O,k E L R,k E M A,k G O J,k I A A,k I F K]), ([N D F I,N E J O,N G J O,P L S T,P M S T,P I K M,P M Q R,P F G J,N G I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k B K G,k B S K,k F O E,k D L F,k D M T,k D F T,k B S S,k E E G,k D F E,k E G O,k B S J,k E A F,k E D G,k E E S,k B S T,k E A O,k J G L,k E O S,k G G K,k G I A,k F D M,k J G M,k B J K,k B M K,k B B I,k F M G,k F I T,k J G S,k A Q E,k E J B,k B B F,k J E J,k F B I,k F E R,k I B D,k B T F,k D B K,k F E F,k A O L,k I G I,k I Q J,k I R D,k I F T,k G L R,k J G T,k E E E,k I J L,k B L J,k E K L,k J F B,k D G O,k I M D,k I K O,k J I A,k A F S,k D B E,k D A R,k F O K,k E M J,k F F E,k D J T]),
  ([P E F L,N B F I,P E J K,P D F I,P I K Q,N E J O,P M Q R,P F L M,P B E F,P A E F],[k A A G,k E M I,k G E K,k D A R,k F B A,k G B I,k G S D]), ([N L M Q,P A B F,P D F I,P E J K,N E J O,N D F G,N G J O,P G J K,P M Q R,P F I L,P A B D,N I L S,N G I L],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A L,k A A M,k E E E,k F G O,k E F T,k E E G,k D F E,k B B Q,k B L J,k E M O,k E Q B,k B F A,k F D J,k B B O,k J F B,k D D K,k D J I,k E E A,k J I D,k I B D,k D J Q,k F O F,k D A R,k G B I,k G D D,k G Q O,k E L R]),
  ([P A B F,P A B D,N G J O,N E J O,P G J K,P E J K,P D F I,P I K M,P M Q R,P F I L,N D F G,N I L S,N G I L],[k A A G,k A A J,k A A K,k A A M,k A A O,k E K G,k J I E,k I T M,k J D J,k D F E,k E G O,k D G M,k E S Q,k F K A,k B J J,k G K O,k I J E,k G A A,k G A D,k G K F,k G B I,k I A S,k D A R,k D J Q,k F O F]), ([P L M Q,N D M Q,P B G J,P G J K,P F I M,P B F I,P I K M,P D I M,P A B D,P M Q R],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k G D J,k E S Q,k F D F,k F K A,k J G A,k D F E,k E J T,k F T T,k G E S,k E L T,k G K F,k G B F,k D R G,k G T F]),
  ([P A B D,P D F I,P F I L,N G I L,P I K M,P M Q R,P L S T,N G J O,N A F G,N E J O,N D F G],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k A L E,k E K G,k F I D,k F G O,k B K G,k F O E,k B S S,k E E G,k D F E,k E G O,k E J T,k A L D,k D G M,k I T M,k J D J,k B F E,k E A F,k E E S,k B S T,k B J J,k J I F,k B Q Q,k I J E,k A B O,k D B B,k A L I,k D B E,k A L G,k G D J,k A B G,k E L R,k E M A,k E O J,k I A J,k J I G,k E E E,k B L J,k E L G,k F D J,k J F B,k G B F,k E E A,k G R M,k G G B,k D R G]), ([N E J O,N G I L,P M Q R,P F G J,P L S T,P I K M,N G J O,P M S T],[k A A B,k A A G,k A A J,k A A Q,k J I B,k F O E,k E E S,k E R T,k F G J,k I G Q,k F I D,k J I I,k J D J,k B T F,k B T O,k F E R,k E T A,k E T D,k E E E,k J E E,k F D F,k J E J,k G E M,k D T A,k I J D])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P L M Q,P E J O,P K R S,P L S T,N G J O,P B G I,P I K M,P M Q R,N I M Q,N D F G],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A R G,k E S Q,k F K A,k F O E,k B S S,k D F E,k E G O,k A R I,k E E S,k B S T,k F E R,k I B D,k B J K,k B T F,k F E F,k I R D,k I D K,k A J D,k G A B,k A J B,k F T S,k D G M,k I J E,k I J J,k G K F,k J G T,k I A S,k I F T,k I Q J]), ([N G I L,N G J O,P M Q R,P L S T,P M S T,P I K M,P F G J],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J I J,k B K G,k B S K,k F O E,k D L F,k B S S,k E E G,k D F E,k E G O,k A R G,k B F E,k B S J,k D L T,k E A F,k E E S,k B S T,k A R I,k J G L,k G B L,k F G J,k I G Q,k B J K,k F E R,k I B D,k B M K,k J G M,k B T F,k A I T,k F E F,k E J B,k J D J,k J I K,k E E E,k B B Q,k B L J,k F D J,k B B O,k J F B,k I A S,k I B M,k E K L,k E O O,k E E A,k I Q J,k B B L,k I F T,k J I A,k D B E,k F O K,k F O Q,k G S B,k F T Q,k E R A]),
  ([N B G J,N E F I,N F L S,P E F L,P E I K,N L M Q,P F G J,N A E G,N J Q R,N G J O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k D L M,k D B E,k D L K,k E G R,k E J M,k D F F,k I J K,k A B J,k I R D,k E O O,k E M I,k E M J,k D J I,k I L F,k D J T,k D L D,k F F E,k F O K]), ([P B G J,P E G O,P K R S,P A B D,P L S T,N K Q R,N L M Q,P E F L,P E J O,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B Q G,k F M T,k B S S,k D F E,k E D M,k E G O,k E E T,k B O S,k B S T,k A J A,k G D J,k B J K,k A I T,k E L T,k E M A,k G T D,k I A J,k A O L,k G S A,k I J L,k I M D,k I M F,k E K L,k J I A]),
  ([N E F I,P E J O,N F L S,P K R S,N B G J,N L M Q,P F G J,N J Q R,N G J O,P G J K],[k A A B,k A A K,k A A O,k A R G,k D L L,k E G O,k A R I,k I G M,k E R L,k I A S,k J I M,k I Q J,k I F T]), ([P E J O,P A B D,P F G J,N G J O,N L M Q,P L S T,P M Q R,P M S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A R G,k F M T,k E J O,k B S S,k D F E,k B M A,k A R I,k J F E,k B S J,k E F M,k D L T,k E D G,k E E S,k J G L,k I E G,k G B L,k F D M,k I B D,k I G Q,k B M K,k F F S,k F E F,k E J B,k J E K,k J F B,k J I O,k J I Q,k A O O,k F D J,k J A B,k A S A,k A S B]),
  ([P E F I,P A B D,N L M Q,N D F G,P K R S,P F I L,P L S T],[k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A Q D,k E G R,k B S S,k D F E,k E G O,k B S T,k A I L,k F D G,k F D J,k F E F,k B J K,k A I K,k E K G,k D G M,k I J L,k I L J,k B D R,k J B K]), ([N F I K,P E F L,N E J O,P E J K,P M Q R,P F I L,P A B F,P G I L,N L M Q,N E F I],[k A A A,k A A G,k A A J,k A A K,k A A L,k D D L,k D J J,k D R G,k D R I,k D F T,k B S S,k B L G,k B J Q,k G G K,k E A O,k D R L,k J A B,k B B O,k E M O,k J I D]),
  ([N B G I,N F M Q,N K Q R,N I K O],[k A A D,k A A K,k A A M,k A A O,k D L E,k D L D,k D Q G,k E J L,k I L B,k J A M]), ([P E F L,P A B G,N L M Q,P M Q R,P G I L,P A B D,P F G J,N B G J,P I K M,P M S T,N E J O,P L S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A G B,k B K G,k F O E,k D F T,k B S S,k A O J,k D F E,k B R T,k E J T,k D L G,k A G D,k E A F,k B S T,k E A O,k A T G,k F E F,k F E E,k F G J,k A B Q,k E O S,k G I A,k B Q Q,k I R D,k I M L,k E J B,k J I S,k J I T,k E M L,k F M G,k I L G,k J E J,k D L M,k I J K,k B D R,k E K L,k J F B,k J J A,k E O B,k E O D,k F O K,k D S F,k J A B,k F F E,k D K L,k D J T,k F G O,k A F K,k G A G,k E M I,k A B L]),
  ([P F I K,N B D F,P B E G,P M Q R,N K Q R,P D L M,P A B G,P G I L,N F M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A B K,k B J M,k F K A,k B S S,k E J L,k E J T,k A D L,k B J L,k B S T,k B Q O,k E R B,k B O K,k I L G,k J J A,k E O B,k E O D,k D S F,k J A B,k G A G,k D R E,k F G O]), ([N B G J,P A B D,P M Q R,N L M Q,P M S T,N G J O,P F G J,P I K M,P L S T],[k A A B,k A A E,k A A G,k A A J,k A A Q,k D B E,k D L K,k A G B,k J I L,k J I R,k F O E,k D L G,k A G D,k D F T,k J J B,k B M I,k E A F,k F G J,k I G Q,k A B Q,k D R S,k I B D,k B M L,k G I A,k A Q D,k D J Q,k A L L,k E K L,k F I S,k A L K,k F J D,k J F B,k J J D,k D G Q,k D R G,k J A D,k E M O,k E Q B,k G B I,k F O F,k D A R]),
  ([N F I K,P D I L,P E J K,P A B D,N D L R,N L M Q,P B G J,N E F I,P G J K],[k A A A,k A A G,k A A K,k A A O,k D R G,k I A S,k B S S,k E J L,k E J T,k B J Q,k A F T,k B S T,k G T F,k B O K,k G B E,k J A B,k E L G]), ([P I L M,N I K O,P G I L,N D L S,P K R S,P B G J,P G J K,N D F G,P M Q R,P D F L,P A B D,P D G I,N I L S],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k F J E,k G K Q,k G D J,k A G S,k D M E,k I A J,k D F E,k E G O,k E J L,k J F B,k F T L,k I I D,k E O K,k E K L,k D G M,k G B A,k I M D,k I A A,k G R T,k I F K,k D F M,k F E L,k D S D,k D S F,k J A M,k G G F]),
  ([P A B D,N L M Q,P M S T,N G J O,P M Q R,P I K M,P L S T,P F G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J I L,k J I R,k J J E,k B J O,k A T B,k E J O,k F O E,k B S S,k D F E,k B R T,k E G O,k E J T,k D F T,k A T J,k F L F,k B S J,k D Q F,k E A F,k E E S,k E A O,k B S A,k A T G,k J D B,k E L M,k E O S,k G I A,k G I F,k F G J,k G D J,k G D S,k B M J,k A F B,k A B G,k E L T,k E M A,k E J B,k D I G,k A B R,k I A B,k I A J,k J I S,k J J F,k F M G,k I M T,k J E J,k J J G,k E D Q,k J A B,k D R E,k D S D,k F G O,k I J M,k E K L,k E S G,k D G M,k G A G,k G B A,k J F B,k D J Q,k I A A,k I M D,k F E R,k G R T,k D B K,k I F K]), ([P E G I,P D I K,P M Q R,N K Q R,P B L M,N A B D,P A E G,P G I L],[k A A A,k A A B,k A A G,k F O I,k F R R,k B J M,k A D B,k B J L,k E O K,k E R J,k G G E,k E E A])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P F I K,N K Q R,P M Q R,P B L M,N A B D,P A E G,P G I L,N F L S,P K R S,N F L R],[k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k I Q J,k I R D,k B T M,k B Q S,k D Q G,k E B J,k E J L,k I Q G,k G S L,k J J J,k D S D,k D S F,k J A M,k I L B]), ([N L M Q,N G J O,P M Q R,P M S T,P F G J,P L S T,P I K M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A O,k A A Q,k J I L,k J J I,k B J O,k A T B,k E J O,k F O E,k B S S,k B R T,k E B J,k B T F,k B T I,k B T M,k A T J,k F L F,k B S J,k D F A,k E A F,k E D G,k E E S,k B S T,k B S A,k A T G,k J D B,k F R I,k G I A,k F E R,k F G J,k A S T,k B M J,k D D Q,k B T O,k G M O,k E J B,k E T F,k E T K,k E T L,k A F G,k F A R,k A F F,k J F B,k J J K,k B A Q,k G G K,k A K O,k E T A,k G S K,k J B K,k J B I,k I L I,k D T B]),
  ([N A B D,N F I K,N I M Q,N B L M,P L S T,P F J K,P E J K,P F G J,P G J K],[k A A B,k A A G,k A A J,k A A K,k A A O,k F G J,k B T F,k B T I,k B T M,k B S S,k E B J,k B T O,k F E R,k G G K,k G I A,k B S T,k E T F,k G E M,k E T L,k A S T,k I J D,k G L B,k D T A,k I Q R]), ([N D F I,N F I K,N G J O,P G J K,P D E I,P E J K],[k A A J,k A I K,k G G K,k I A S,k D F T,k A R I,k A R G]),
  ([N F I K,P L Q S,P Q S T,P E J K,N G J O,N A L M,P G J K,N D L M,N I M Q,N B L M,P L S T,P F J K,P F G J],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B G I,k B A Q,k J J M,k F G J,k I G Q,k B T D,k B S S,k D F E,k E G O,k J G J,k E G A,k F D M,k B J K,k A O Q,k D F O,k J J O,k A L E,k E K G,k F J B,k D G M,k I J E,k I M F,k A L I,k G A D,k G K F,k A L G,k D R G,k I A S,k F T T,k A R I,k D J Q,k A R G,k F O F,k D A R,k G B E,k G D D,k G R M,k E L R]), ([N E G J,P A B D,N A L M,P M Q R,P L S T,N D F I,N G I K,N G J O,P F I K,P G I L,P L Q S,P Q S T,N J Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k A R I,k D D Q,k D J Q,k D S S,k D T A,k F M T,k E J T,k A R G,k B O J,k J F E,k D F T,k B Q Q,k E A F,k G G M,k G I A,k E L B,k F J B,k D I K,k I K R,k D S F,k F O O,k G A G,k E Q K,k F T S,k I R D,k G L T]),
  ([P A B D,N G J O,P L S T,P K R S,P L M Q,P I K M,P M Q R,P F I K,P G I L,P Q S T,N J Q R],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B R J,k B B I,k F M E,k B T D,k E S Q,k F K A,k F M L,k J F T,k B Q S,k B S S,k D F E,k D Q G,k E G O,k B R G,k B B F,k E E S,k J G J,k G K O,k B Q R,k I I B,k B J K,k J J R,k F E R,k I B D,k D F M,k F D T,k F E F,k I K R,k I Q J,k I R D,k D L E,k I F T,k I D K,k A J D,k G A B,k A J B,k J G T]), ([N G J O,P F G J,P L S T,P M Q R,P Q S T,P M S T,P I K M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A O,k A A Q,k J I L,k J J L,k B J O,k A T B,k B S K,k B T D,k F O E,k E B J,k E J T,k B R J,k E S Q,k F D F,k F K A,k F M L,k J F T,k F L F,k B S J,k J G J,k E A F,k E D G,k E E S,k B R G,k I I B,k J D J,k J D B,k B Q Q,k F G J,k J J Q,k B M J,k F M G,k E J B,k J E J,k J J S,k B T F,k B T I,k B T M,k B T O,k F E R,k G I A,k D D Q,k E T J,k E T L,k I K R,k I Q J,k D S F,k G S L,k F O I,k G E Q]),
  ([P F G J,P I K M,P L S T,P Q S T,P M S T,P M Q R],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J J T,k A T B,k B S K,k B T D,k F O E,k D F E,k B R T,k E J L,k I I E,k B S J,k J G J,k E A F,k E D G,k E E S,k B S A,k I M I,k I M O,k A T F,k J G L,k B O K,k A T R,k F E D,k B D L,k I K G,k I L E,k I R T,k I B D,k B A I,k E S L,k F J D,k F L F,k D F J,k F L S,k J D J,k I S D,k G K B,k D D O,k D S D,k J A S,k E S I,k F I T,k F L R,k G I A,k D F T,k I D O,k I D Q,k F T R,k F T J,k I S I,k F M L]), ([N D F L,P E G L,P D E G,P M S T,P G J O,P L Q R,P M Q R,P E J O,P D E I,P E I M,P A J K,P D E L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k F F K,k G J A,k A I T,k F F E,k B S S,k E J L,k J D K,k F M L,k A R R,k B S T,k J F E,k A S K,k B O K,k D L T,k G I A,k I D G,k I S I,k G B Q,k B T I,k I R F,k G K D,k E K S]),
  ([P E J O,P A B D,P I K M,P F I K,P L S T,P Q S T,P M S T,P M Q R],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k B B I,k F M G,k F M E,k J K A,k B K G,k D F E,k D Q G,k E J L,k F M J,k D F D,k D M B,k E A I,k J E J,k B M I,k A O G,k A T A,k D D G,k D Q K,k F D G,k G B L,k I B A,k B O I,k B M M,k A O F,k A O Q,k D R E,k I E D,k E J B,k D F J,k D F O,k J A S,k F L R,k I D O,k J K B,k F I T,k I D G,k E R G,k I Q J,k I S Q,k F G B,k I I B,k D G I,k E K L]), ([P F L M,P A B D,P I J O,N F G J,P D F L,P M Q R],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k E K L,k B S K,k B S S,k D Q G,k D Q K,k E J L,k D G I,k B S J,k B S T,k F I R,k B O K,k J A O,k I R T,k F G D]),
  ([P A B D,P F I K,P I K M,P M Q R,P Q S T,P L S T,P M S T],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k B B I,k F M E,k J K A,k J K D,k B K G,k B T D,k B S S,k D F E,k D Q G,k E J L,k E J T,k F M J,k E A F,k A O G,k A T A,k D Q K,k D F T,k J G J,k E A O,k F D G,k A T K,k A O F,k G I A,k B Q Q,k I S D,k D R E,k A J K,k J A S,k J K E,k F I T,k B A L,k I I B,k I K R,k I S I,k D S F,k F K A,k G K J]), ([N F L M,P B E G,P G I M,P M Q R,P G J O,N I K O,P I K M],[k A A D,k A A G,k A A K,k A A M,k A A O,k B S S,k D Q G,k E J L,k B S T,k A T M,k I I B,k B O K,k B A L,k D S F,k I S I,k G E R,k F D F]),
  ([P F I K,P I K M,P M Q R,P M S T,P Q S T,P L S T],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k B B I,k F M E,k F M G,k J K A,k J K F,k B K G,k B T D,k D F E,k D Q G,k E J L,k E J T,k F M J,k D F A,k E A F,k J E J,k A O G,k A T A,k D Q K,k A A R,k B T I,k J G J,k F D G,k F R I,k B O I,k A O F,k G I A,k B Q Q,k D R E,k I R T,k I S D,k D A L,k A E T,k J A S,k F A S,k F D A,k G R E,k I K R,k D A A,k J K G,k B D O,k F B T,k J A B,k J F B,k E T Q,k J A M,k D O K,k I K A]), ([P D F L,P F L M,P E J K,N F I K,N F G J,P M Q R],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A L L,k F I Q,k B S S,k D Q G,k D Q K,k I B A,k E I L,k E J L,k F J D,k B S T,k B L Q,k B O K,k I L D,k I R T,k B E Q,k A T G,k J A B,k J K E,k F G D,k B T I,k B T O,k G G K,k E T A])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N D F L,P D E G,P M S T,P G J O,P M Q R,P D E I,P A J K,P D E L,N I M Q,N F I J,P E J K],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A I T,k G I A,k B S S,k I B A,k E J L,k D F T,k B S T,k B O K,k I E B,k I E D,k A O T,k D R E,k J A S,k F L R,k J K B,k I D O]), ([P I K M,P L S T,P M Q R,P M S T,P Q S T],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J K A,k J K I,k B S K,k B T D,k F O E,k D Q G,k E J L,k A O G,k A T A,k D Q K,k B S J,k J G J,k D F A,k D L T,k E A F,k A O F,k A O Q,k J G L,k B O K,k G B L,k D F J,k D F O,k B M K,k I R T,k E J B,k F L F,k J D J,k I S D,k J K K,k A T M,k J K J,k A T L,k B A L,k I I B,k I S I,k I S Q,k E S Q,k F K A,k B L F,k G K J,k G K L,k B L E,k D B O,k E Q K,k G A D,k I O M,k G G K,k I F M,k D F T]),
  ([P L M Q,P E G O,P K R S,P B G J,P A B D,P L S T,P L Q R,P F K M,P D F M,P M Q R],[k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k E S Q,k F K A,k F M K,k B S S,k D F E,k E G O,k F T S,k E E S,k B S T,k G K G,k J I A,k B J K,k I B S]), ([P L S T,P M Q R,P M S T,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K L,k B J M,k F M T,k B S K,k B T D,k D F E,k B R T,k E D M,k E G O,k E J L,k B J L,k J F E,k B S J,k J G J,k B S A,k D Q B,k E D G,k E D T,k E E S,k J G K,k B J K,k F D M,k B K R,k J A K,k E I D,k B E R,k D L D,k D O I,k D S D,k B E Q,k E O B,k G A Q,k G D I,k G I B,k F E K,k I B B,k D B E,k B T F,k D F M,k F E F,k E L F,k E L T,k E M A,k I B Q,k I E F,k I R D,k D I S,k G T D,k I A J,k I Q R,k A K A,k I D K,k A O L,k G S A,k E D Q,k A J B,k I J J,k I M F,k J K M,k G M R,k I J L,k A O B,k E K L,k J F B,k J I A,k I M D]),
  ([N D E G,P F L M,P M Q R,N I K R,N L Q R,P G J K,P D E L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B R G,k B T F,k D F J,k A I G,k D F E,k E G O,k E J L,k E G S,k I B D,k J A S,k A I T,k G K A,k G K I,k B E R,k D L D,k E K L,k B E Q,k D G M,k I L J,k I M F,k F D G,k G S A,k D R E,k E M B,k E R A,k F G O,k A F G,k A D G,k G D J,k F O M,k D B E]), ([P F L M,P M Q R,N L M Q,N L Q S,N I Q S,P G I L,N J S T,P G J K,N I K R,N L Q R,P D E L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k J K Q,k D F E,k E J L,k F E R,k J A S,k D T E,k B E R,k D S D,k B E Q,k G G R,k D D Q,k D J Q,k D Q K,k A L L,k F R R,k F S L,k F T F,k I O G,k I O J,k A L K,k G A F,k A D J,k A D A,k E R A,k E O K,k G R S,k G G D,k D R E,k G A G,k F G O]),
  ([P M Q R,P M S T,P Q S T],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J K O,k B S K,k B T D,k B S Q,k E G O,k E J L,k B M A,k B R L,k B R R,k J G G,k J G J,k B M R,k J E M,k J E O,k J F I,k B R Q,k B R S,k E E I,k J D L,k B J K,k B M S,k B M J,k D M A,k E E T,k J A S,k E J B,k G B L,k B E R,k J B M,k B E Q,k J K R,k D Q K,k I J L,k I J K,k A O M,k D T A,k A O L,k F E R,k D F M]), ([N F I J,P E I K,P K M Q,N K M O,N I J O,N E F J],[k A A A,k A A B,k A A J,k D R E,k A O Q,k B J M,k D F G,k D E A,k B J L,k E R O,k F D G,k E B O]),
  ([N F G O,P E G O],[k A A M,k A O L,k A O M]), ([P G I K,P F K R,P K R S,P A B D,P L S T,N B D F,P B G I],[k A A A,k A A B,k G A T,k B J M,k I A A,k B J L,k E M A,k G D I]),
  ([P E G J,N L Q R,N G J O,P M S T,P G J K,N F L M,P Q S T],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J K S,k F E R,k F K F,k I B D,k E F O,k J A Q,k D F E,k B S Q,k E G O,k E K B,k E I Q,k B T F,k D F M,k J A S,k E J B,k A J A,k B S R,k J F A,k I G L,k J L A,k D L D,k A I T,k F G A,k I M E,k I M F,k J B M,k J F D,k B R K,k E K M,k E O Q,k I F T,k I M B,k B R L,k F D O,k I F K,k J L B,k E D S,k F F F,k F O K,k D B E,k G B A,k G D J,k I A A,k E M A]), ([P F G O,P I K M,P A E G,P D F L,P B E G,P K M Q,P Q S T,P M R S,N L Q R,N F L M],[k A A A,k A A D,k A A J,k A A K,k A A L,k A A O,k J A Q,k E B J,k E G O,k E J L,k E J B,k I M F,k J A S,k F J B,k D S D,k J B M,k I L J,k F G R,k G A G,k E K M,k B T M,k F O I,k G S L,k F A B]),
  ([N A B D,P I K M,P K M Q,P Q S T,N L Q R,P A E G],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A L,k A A O,k A A Q,k B T M,k J A Q,k J A T,k E B J,k E J L,k E J B,k D F B,k G S T,k J A S,k F R I,k D S D,k F A T,k F O I,k J B M,k F A B,k G S L]), ([N L Q R,P G J K,N F L M,N G J O,P M S T,P Q S T],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J K S,k J L D,k B J M,k E F O,k E D D,k E E G,k J A F,k D Q K,k B S Q,k E J T,k E K B,k E I Q,k D D Q,k D F J,k D J Q,k B J L,k J A S,k F G J,k B S R,k J B A,k J F A,k D S D,k E R J,k G G R,k E D S,k J L E,k J L F,k D G M,k E K G,k E K M,k D M R,k I K Q]),
  ([P I K M,P D E J,P K M Q,P L Q R,N G J O,P G J K,P D E I,N D F I],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k F O E,k E K B,k B S B,k J A J,k E A E,k G G K,k G I A,k I K Q,k F I T]), ([N K M O,N F L S,P D E G,N I K M,P M R S,N D F K],[k A A D,k A A K,k A A O,k E D S,k D O B,k E J L,k G G Q,k I Q T,k D S D,k J A K])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P D F L,N B F I,P A B D,P M S T,P F G J,N M Q R,P D E J,P D E G,N F K O,N I K M,P G J K,P B D F,P L S T,P A D F,P L Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k E K M,k E K Q,k F E R,k I G S,k B S Q,k B T B,k E K B,k I K E,k E K K,k B S R,k B S G,k B S B,k J L J,k B D I,k G I M,k G I O,k D T K,k E A M,k I K F,k D S R,k J A I,k J E F,k J E R,k D K K,k D O G,k I R A,k E S A,k I Q E,k G L I,k F O S,k I S O,k D I Q]), ([N I J M,P B D G,P A B D,N B F I],[k A A A,k A A B,k A A D,k D K K,k D O G,k E S A,k F O S]),
  ([N F G O,P A B D,P L Q R,N M Q R,N G J O,N F L M,P G J K,P M S T,P L S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J L A,k B G I,k B G D,k B J M,k B E O,k D Q K,k E K B,k E I Q,k A R G,k D F M,k B A J,k B J L,k A R B,k A T O,k B A B,k F B O,k F G J,k I G Q,k B S B,k D F T,k D F R,k F L R,k D B A,k D B R,k D G M,k E K G,k J L I,k D M Q,k E M L,k J L K,k G I D,k G J B,k D D F,k D I K,k E A M,k A B D,k J L L,k E O E,k J A I,k D L J,k I K F,k I R S,k E S I,k E L B,k A D T,k F S S,k D O I,k G M D,k B B A,k D J B,k F Q K]), ([N D F L,N J M O,P A B D,N I K M,P L Q R,N M Q R,N F L M,N G J O,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A L,k A A M,k B G D,k B J M,k G I D,k D Q K,k B J L,k D I K,k D O Q,k B A B,k A E F,k F L R,k G K R,k A R G,k D F T,k G J B,k E A M,k I K F,k I R S,k E S I,k E L B,k F S S,k D O J,k G M D,k F T G,k D J B,k F Q O]),
  ([P B D G,N F L Q,N M Q R,N G J O,N J M O,P A B D,P G J K],[k A A B,k A A J,k A A M,k A A Q,k B G I,k E L D,k B G D,k A E F,k D Q K,k E I Q,k D Q M,k D O Q,k B G B,k G K R,k I K I,k I K F,k E L E,k A R G,k E A M,k D F T,k G J F]), ([P D F I,P E J M,P L Q R,N B D I,N E J O,N M Q R,P B E G,N D F G,P F I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k A E O,k A S M,k B J M,k F G O,k B S S,k E A Q,k A F J,k A S K,k B T O,k B J L,k E B D,k E Q A,k F B B,k F O F,k D R E,k D A R,k J B B,k G D D,k G E A,k E L R,k G Q Q,k G R O,k D R K]),
  ([N A D F,N D F I,N F L Q,P A E G],[k A A D,k A A G,k A A K,k A A O,k D B S,k F O O,k B S S,k E J L,k D S D,k B S T,k I K O,k B O K]), ([N I J O,N D F I,N F L Q,P A B D,P F K L,N I K M,P I J M,P B E G,P D E G,N B D I],[k A A A,k A A B,k A A D,k A A G,k A A K,k B K A,k D I S,k B J M,k D S D,k B S S,k B J L,k G A G,k E I I,k F B F,k E K K,k E D S,k G I R,k I L A]),
  ([N E G O,P I J M,P M R S,N I K M,P A B D,P L S T,P D F L,P L Q R,N M Q R,N G J O,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A R G,k B J M,k F I T,k D F M,k B S F,k B S S,k E F O,k D Q K,k D F T,k B J L,k F E R,k B S E,k E A O,k F G J,k I G S,k D D Q,k D J Q,k J A I,k D S R,k J L Q,k I I A,k I K F,k D I K,k E A M,k G J O,k E L F,k J L R,k J L S,k J L T,k E Q K,k I K O,k J A K,k D G O,k I Q T,k E K K,k G I O]), ([P I J O,P E I K,P M R S,P Q S T,P E G O,P L Q R,P D F L,P A B D,P F K L,N D F I,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D M Q,k B J M,k B R O,k B T D,k F I T,k D F E,k E G O,k E J L,k B J L,k B R S,k J G J,k A I S,k F D G,k B R R,k B J K,k B O K,k F F T,k I B M,k I D D,k I K O,k I F A,k F E F,k D B S,k D G O,k D F O,k I Q O,k A D F,k E K K,k I G D,k E Q T,k G L D,k G O T,k I R A,k J A M]),
  ([P B D F,P B G I,P K M Q,P E G O,N I K M,N F L S,P M R S,P L Q R,P I J M,P D I J,P D F L,P A B D,P F K L],[k A A J,k A A K,k A A O,k A F A,k E K O,k E K K,k E G O,k E K B,k E L R,k G I R,k I O B,k I Q T,k E D S,k I G J,k G A Q,k G Q F]), ([N D F K,N B D F,N F L Q,N I K M,P B G I,P I J M,P D I J],[k A A G,k A A K,k A A O,k D I A,k G A T,k B S S,k E K B,k E D S,k B S T,k I L A,k B S D]),
  ([P F K M,N D F I,N G J O,P B G I,P L Q R,P K R S,P A B D,N B D F,P L S T,P E G O,P G J K,P K M Q,P D F K],[k B D K,k E Q F,k J I A,k F O M,k D B E]), ([P B G J,P G J M,P M R S,P F M Q,P L S T,P A B D,P L Q R,P E G O,N B D F,P G J K],[k A A B,k A A J,k A A K,k A A M,k A A O,k G D T,k G D J,k D F E,k E G O,k E L R,k E M A,k G O K,k I A D,k I F L]),
  ([N D F I,P I J M,P M R S,P F M Q,P A B D,P L Q R,P G J K,N I K M,N G J O,P D F L,N M Q R,P Q S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k D M Q,k E G T,k B J M,k B R O,k B T D,k F I T,k B S F,k B S S,k D F E,k D Q K,k E G O,k B J L,k B R M,k B R S,k J G J,k B S E,k I G S,k B R R,k B J K,k J A I,k J M A,k J L Q,k A R I,k I D D,k D I K,k E R L,k F E D,k F E F,k I M L,k E J B,k I Q J,k I F T,k J M B,k D L D,k D M O,k I K M,k E F I,k G J O,k E L F,k D I S,k J M D,k J M E,k J M G,k J M F,k D B E,k I B G,k A B J,k E O M,k E M J,k F O K,k D J T,k F F E]), ([N B G J,N F K M,P F K L,P E G J,N F I J,N I K M,N B E G,N J M O,N G J O],[k A A A,k A A B,k A A J,k A A M,k D L J,k D B E,k B J M,k D F E,k D Q K,k I B G,k A B L,k B J L,k I I A,k E M G,k F D G,k D J I])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P B G J,P D F I,P F J M,N G M R,N I L S,N M Q R,P I J M,P F G O,P L S T,P A B D,P L Q R,P M R S,P E G O,N B D F,P G J K,P K R S],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k B J G,k J I A,k B J M,k G D J,k D F E,k E G O,k B J L,k E M A,k B J J,k I M D,k I M G,k J D I,k J M G,k I I K,k B E K,k F D G,k B G A,k I F I,k E E Q,k G T R]), ([P I J M,N I K M,P M R S,N G J O,N M Q R,P F G O,P A B D,P L Q R,P G J K,P Q S T,N F L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k E G T,k B A E,k B R O,k B T D,k B S F,k B S S,k E F O,k D F E,k E G O,k A T T,k I G Q,k I G S,k B R M,k B R S,k J G J,k B S E,k I M G,k A T S,k B R R,k B J K,k J A I,k F D M,k B I B,k J L O,k D R Q,k B A O,k F I T,k J M A,k J M I,k A R I,k I D D,k E K G,k F G O,k F I D,k F B I,k F E D,k F E F,k I M L,k I Q A,k E J B,k J M K,k D L J,k J M J,k I B J,k I L A,k I Q T,k J K T,k J A K]),
  ([P F K M,P A B F,P G J K,P A B D,N I J M,P L Q R,P I M Q,N G J O,N I K M],[k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k B B G,k B E M,k E D O,k E K B,k B D F,k E M Q,k F M J,k B E L,k J L L,k B S B,k D I J,k I K T,k G I D,k F I T]), ([P E G O,N B G J,P G J K,P L S T,P L Q T,N G J O,P J M O],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A R I,k D B E,k D L K,k G E T,k B I D,k B G D,k D F E,k D Q K,k B R T,k E K B,k F E R,k I A R,k I B D,k B M T,k A B L,k A G T,k F K G,k I G S,k D F L,k A T S,k F E B,k F E E,k F E F,k J E L,k F D M,k I K E,k I O A,k D L R,k J E F,k D J K,k I R A,k E M G,k I B R]),
  ([P B D F,P K Q R,P L S T,P G M Q,P G J K,N G J O,N G I K,P A B D,N I J M,P A B F,N I K M],[k A A B,k A A G,k A A K,k A A M,k A A O,k B G I,k B F J,k E D T,k F M O,k D Q K,k E K B,k D Q M,k B E L,k J F E,k I G Q,k I G S,k A T S,k B S B,k E K G,k E K K,k E M R,k D M M,k D M Q,k A G I,k F M I,k J L L,k I R Q,k D I J,k D I Q,k G I D,k G L I,k E K Q,k I R A]), ([P K Q R,P B E G,N I J M,P L S T,P F G O,P G M Q,P G J K,N G J O,N G I K,P A B D,P A B F,N I K M],[k A A A,k A A B,k A A G,k B A E,k D S E,k J M Q,k I R L,k F G J,k I G Q,k G A G,k D G L,k F G O,k F I D,k D K K,k J D I,k E M L,k I I J]),
  ([N B G J,N I J M,P G J K,P L Q R,P L S T,P F G O,N G J O,P A B D,N I K M,P L Q T,N M Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A O,k B A E,k D B E,k G F A,k B J M,k B E M,k D L B,k E D O,k E K B,k A B Q,k B J L,k B E L,k J M O,k E O B,k A G T,k D F M,k D L R,k F E R,k D J O,k J M R,k J E F,k I K E,k I R R,k E S I,k F T B]), ([P B F I,P K Q R,P F G O,N I J M,P F I L,P L S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k F B R,k B J M,k F B Q,k B S S,k D F E,k E G O,k J D I,k B J L,k D R D,k B S T,k F D G,k B J K,k I I K]),
  ([P D E G,N I J M,P L S T,P F G O,P K Q R,P G J K,N G J O,P A B D,N I K M,N M Q R,N E J M],[k A A A,k A A B,k A A D,k B A E,k B J M,k F E R,k D S B,k I G Q,k B J L,k A R E,k D D Q,k D J Q,k J M T,k F E K,k D T K,k F O J,k J M R]), ([N I K M,P A B D,P G J K,P F G O,N G J O,N M Q R,P L Q R,P M O T,P M R S,P Q S T,N F L M],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k B A E,k J M L,k B G D,k B R O,k B T D,k B S F,k B S S,k D F E,k E G O,k E K B,k A T T,k I G S,k E D O,k B R S,k J G J,k B S E,k A T S,k J E R,k B R R,k B J K,k F D M,k J M S,k G B K,k G D J,k G D S,k F F T,k E M A,k F D A,k I F D,k I K E,k I K T,k D F S,k J E F,k D D M,k J O A,k A J K,k D F M,k I B D,k I B Q,k I F J,k E R G,k G T S,k I Q R,k I R A,k D G S,k I G I,k E K K,k G L E]),
  ([P B G J,P A B D,N G J O,P G J K,P K M Q,P I K M,P F K M,P L Q R],[k A A B,k A A G,k A A L,k E O E,k G D J,k G D S,k I I T,k A B D,k E L R,k F D A,k D D F,k G Q T,k I K Q,k G B A,k G G L,k E K G]), ([P D F I,N K M R,P K M Q,P G J K,N G J O,P F K M,P L Q R,P I K M,P A B D],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B G I,k F G R,k J O D,k B G D,k I I T,k D F E,k E G O,k E J T,k D Q M,k D B E,k B G B,k A L E,k E K G,k B Q E,k F I T,k I K I,k D L O,k D T F,k F S G,k E Q T,k G Q T,k G A R,k D J Q,k F E R,k I A S,k D F M,k E O L,k I G J,k F Q S,k G Q F]),
  ([P A B D,P G J K,N G J O,P Q S T,N F L M,P M S T],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J K S,k J L G,k B T D,k D F E,k D Q K,k B S Q,k B T B,k E G O,k E K B,k E I Q,k B R Q,k I G Q,k B S R,k B S G,k B S B,k B R R,k J L M,k J O B,k J A J,k D L S,k E A E,k G B L,k J G M,k F F T,k J D G,k I F B,k I M B,k D F Q,k J O E,k J J O,k J L I,k I K Q,k D F T,k F D T,k A R G,k I B D,k A R I]), ([P F L Q,N I K M,P G J K,N G J O,P M O T,N A B D,P L Q R],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k F D A,k F I T,k B T I,k B T M,k D Q K,k E B J,k G I D,k G I A,k A M F,k E A E,k A M E,k J F Q,k D A G,k F L K,k G D M,k G S Q]),
  ([N D G J,N F L S,N M Q R,N D F I,P M R T,P L Q R,P D G K,P G K L,N A B D,N G J O],[k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k B R I,k D A A,k D D F,k D O R,k A L R,k B T I,k B T M,k D Q K,k B S R,k E B J,k F R M,k D A E,k G S I,k E O G,k E O J,k I O Q,k E A T,k J E S,k A S O,k G I I,k I Q M,k G S M,k G F O,k E E L,k J B B,k G E O,k D O I]), ([N I J O,P D I M,P B F L,P L Q R,P A E G,N M Q R,N D L M,N A B D,N D F I],[k A A A,k A A B,k A A D,k A A G,k A A J,k D M O,k D S D,k B T F,k F B Q,k F O I,k G K J,k F O J,k E E L,k A B S,k G F O,k E O J])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P G J M,P A D F,P L Q R,P F K L,P D G J,N A B D,N F L S,P M R S,N D L Q,N M Q R,N I K M,P B F L,P A E G,N D L M,N D F I],[k A A G,k A A J,k A A K,k A A O,k F J G,k G R D,k G I J,k B T I,k B T M,k E B J,k E J L,k B O E,k E A M,k I Q M,k B O I,k G S O,k J O J,k G R K,k J A K,k J B B,k D A E,k I Q T,k G F O,k G I O,k E O J,k F R L]), ([N D F I,N A B D,P M O T,P L Q R,N M Q R,P M R T,N G J O,P G J K,P L S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k B T Q,k B R I,k B G I,k B G D,k B T F,k B T G,k B T I,k B T M,k B S S,k D Q K,k B S R,k E B J,k E K B,k E I Q,k J G D,k D Q M,k B G B,k F E R,k B S T,k I G S,k B S B,k J L I,k D D Q,k A S T,k J O G,k G L M,k J L S,k A F A,k E T K,k E T L,k A E T,k F A Q,k F A S,k I M L,k E J B,k I O S,k G S J,k J O I,k J O K,k D S R,k J A I,k J E R,k D M M,k D S B,k I Q E,k F O I,k G S K,k E T T]),
  ([P G J K,N G J O,P Q S T,N F L M,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k B G I,k J K S,k J L G,k J O F,k B G D,k B J M,k B T D,k D Q K,k B S Q,k B T B,k E B J,k E K B,k D Q M,k E I Q,k B T F,k B T M,k B G B,k B J L,k B R Q,k J G J,k F G J,k I G Q,k B S R,k B S G,k B S B,k A T S,k F E R,k B R R,k A S T,k B T O,k D D Q,k J O L,k E T F,k A L E,k E S S,k E T B,k G L B,k E T J,k E T L,k I K E,k I K I,k I Q R,k D T A,k I I G,k J D I,k J E F,k D S R,k I I A,k J A J,k J D G,k D T F,k G S S,k F Q R,k F R S,k G F S,k E O J]), ([N B L Q,P F G M,N M Q R,N F I J,P D E G,N D I J,N I L S,P M R S,P D E O,N G J K,P B D J,P D J K],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G F Q,k B E I,k E L M,k E B J,k B G G,k E F D,k E D R,k A A R,k E F I,k J D I,k D A K,k G F R,k G S R,k J D B,k D R D,k G J G,k F B B,k D T K,k I I J]),
  ([P A E G,N A B D,N F I J,P M R S,N G J K,P K R S,P L S T,N M Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k B E I,k B T F,k B T M,k B S F,k B S S,k J A F,k A D L,k E B J,k E K B,k D S O,k E E R,k E D R,k B S E,k B S T,k A Q Q,k F Q A,k F Q M,k J F A,k J A J,k A S T,k F O I,k G M I,k E T T,k F A K,k F Q I,k J B T,k G S Q,k I T B,k D R B,k J O O,k E O J,k F R O,k F R T,k G J J,k D R F,k D T K,k F R Q,k I I Q]), ([N D I J,N F I K,P J M Q,N A B L,P K S T,P K R S,N A E G,N G J K,P L S T,P B I L,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k D A E,k E B M,k B T F,k B T M,k B S S,k J A F,k E B J,k E G O,k E K B,k B G G,k E E R,k A F D,k B S T,k B G F,k J F A,k A S T,k B S D,k D D R,k F A S,k G M I,k J A J,k F F B,k F A K,k B G R,k J B T,k E F S,k I T B,k D D S,k G J G,k G J J,k J A I,k F A F,k F A G,k F R O,k I L J,k I O E,k D D J,k G S E,k F Q G,k G Q S,k D R Q]),
  ([N F I K,P B F I,N F K M,N A B D,P J M Q,N A B L,P K S T,P K R S,N A E G,N G J K,P L S T,P B I L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O R,k B S S,k J A F,k E G O,k E K B,k E E R,k A M I,k E T T,k B S T,k J F A,k F J O,k A E M,k B J K,k D E I,k D R F,k B T O,k F O G,k D D J,k G Q M,k I I R,k F A S,k F R F]), ([P B L Q,N A B D,P M R S,P J M Q,P K S T,P D F I,P K R S,N A E G,N G J K,P L S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k B E I,k F G O,k A A R,k B T M,k B S F,k B S S,k A I A,k J A F,k E B J,k E K B,k E E R,k E D R,k D A K,k B S E,k B S T,k A I B,k J F A,k A S T,k E O J,k G M I,k A L B,k F I T,k A G O,k I L A,k A G R,k A B S,k D B B,k J O S,k B A R,k E S S,k F B B,k G D F,k F S A,k B T R,k D R D,k F A S,k J A I,k G Q S,k D E K]),
  ([P F I K,N A B D,P J M Q,P M R S,P L Q R,P K S T,P D F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k B A S,k B J M,k F G O,k B T E,k B S F,k B S S,k B J L,k F D M,k B S E,k E Q A,k E S S,k F D G,k A A T,k B T R,k D R D,k D B B,k J A I,k G D F,k D R Q,k F A S,k G Q S]), ([N A D L,N F K M,N I L M,N A B D,P J M Q,N F I K,P K S T,P K R S,N A E G,N G J K,P L S T],[k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k A B F,k B T M,k B S S,k E B J,k E K B,k E E R,k B S T,k A S T,k B S D,k G M I,k J A J,k A D I,k D K M,k A B E,k J O S,k D B I]),
  ([N B D F,N A B D,N M Q R,N F I J,N B L Q,P M R S,N G J K,P K R S,P L S T,P E F I,N D L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k B T O,k B T R,k J O Q,k B T F,k B T M,k B S F,k B S S,k E B J,k E G O,k E K B,k B G G,k A D K,k B S E,k B S T,k E F I,k A S T,k B J K,k G Q S,k G M I,k G Q M,k D D J,k F O G,k E T T,k F A K,k J B T,k G S Q,k I T B,k D D S,k D E F,k G J G,k J O O,k J A I,k F O T,k D R Q]), ([N A B D,P D F I,N M Q R,P M R S,N G J K,P L S T,P K R S,P K S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k F G O,k E J M,k B T F,k B T M,k B S F,k B S S,k J A F,k E B J,k E K B,k B G G,k E E R,k J O Q,k B L I,k B S E,k B S T,k E F I,k J F A,k A D K,k J A J,k A S T,k J O T,k J Q A,k G M I,k B B J,k D K M,k D R F,k B B G,k J Q B,k E Q T,k J Q D,k A E M,k E T T,k F A K,k J B T,k G S Q,k I T B,k D D S,k D E F,k G J G,k G J J,k J O O,k J A I,k G F M,k A E R,k I I L,k D K R]),
  ([P B D F,P A B D,N I K M,N M Q R,P F G L,P D F I],[k A A E,k A A G,k A A J,k A A K,k A A L,k A A O,k E K E,k A E O,k E K F,k E K G,k E K I,k A E E,k B S S,k E D M,k E G O,k E K B,k E B M,k A T G,k E D E,k B S T,k B S B,k E L F,k E L K,k B J K,k I S B,k G T A,k I I R,k D M L,k A O L,k I I Q,k D F M,k D T K,k G J J]), ([N G M O,N D L Q,N G J K,P K R S,N B D F,P D F I,P L S T,N F I K,P G M Q,N D I K,N E G M],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k D J R,k D R B,k E G O,k D S O,k G Q L,k I I J,k I I Q,k G A I,k D G M,k F I D,k J B T,k J D I,k I L R,k E F D,k G Q R]),
  ([P G M O,P K R S,P L S T,N G J K],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k B S S,k E K B,k D E R,k B S T,k I T B,k A E A,k B S D,k J B T,k I S B,k E S M]), ([N E G M,N D L Q,P A B D,N B D F,N G J K,P K R S,N F I K,P L S T,N M Q R],[k A A A,k A A E,k A A G,k A A M,k A A Q,k D G Q,k J Q I,k D T K,k E B M,k D S O,k D J R,k D R B,k J Q G,k I I J,k E L F,k F J Q,k G A K,k E F D,k G R I])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P F G O,P D I K,P E F I,N D L Q,P L S T,P A B D,N F K M,P K R S,N I L S,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k F M T,k B S S,k D F E,k E G O,k B O S,k B S T,k I L J,k B L L,k B J K,k I A I,k I L L,k I I K,k E M A,k F J Q,k G B R,k I M D,k D J L,k G O J]), ([P B E G,N B D J,P J M Q,N D L Q,P E G M,P E G J,N B D I],[k A A D,k A A G,k A A K,k A A O,k G E B,k G A K,k E K B,k F J S,k G R J,k B S B,k E D O,k G R Q]),
  ([P D I K,N D L Q,P K S T,P E F I,P J M Q,P M R S,P E G M,P E G J,N B D F,P F G J,P L S T,P A B D,N F K M,P K R S,N I L S,N F I K],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k J Q K,k A M G,k E B M,k B S F,k B S S,k B A D,k D J G,k J L A,k E L M,k E L F,k B S E,k D G T,k J Q L,k G Q S,k D A O,k F O R,k E Q O,k D I R,k G A J,k J A I,k D R Q]), ([N D L Q,N F I K,P L S T,P A B D,P M R S,P Q S T,P K R S,N B D F,P K S T,P F G J,N F K M,N I L S,N G J K,N M Q R],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k D I A,k J Q I,k J Q J,k J B T,k B D G,k B T D,k B S F,k D F E,k E G O,k B G G,k D S O,k E E R,k D R B,k B G S,k D I D,k J G J,k A I O,k E F I,k J D E,k B E T,k A I S,k B J K,k D R F,k E E Q,k G O G,k J Q M,k A J R,k D I T,k G J J,k G J L,k E L K,k D F M,k D G M,k I D R,k I D T,k I L Q,k J D I,k A J S,k A M R,k I M D,k A F E,k G O D,k E M A,k I F K,k I A A]),
  ([P F G O,N A D L,N I K M,P K R S,N B D L,N F I K],[k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k D M Q,k D R F,k B S S,k D F E,k E G O,k B S T,k A I J,k I L J,k B J K,k F F G,k I I R,k D K A,k A Q D,k G B R,k A Q B,k D A K,k F S D]), ([N F I K,P A B D,P K R S,N I L R,P L S T,N M Q R,P M R S,P Q S T,N B D F,P K S T,P F G J,N F K M,N I L S,N G J K],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k J Q I,k J Q O,k E B M,k J A F,k E K B,k B G G,k E E R,k D R B,k A M M,k E F I,k J B G,k J F A,k A M O,k D R F,k E L R,k E Q T,k G D K,k A D I,k J Q Q,k D D J,k D J G,k J L A,k F S J,k F O R,k I I Q,k I I S,k D A O,k D T K,k G E E,k G E I,k G D G,k F S I,k D R M,k F Q B]),
  ([N J M O,P A B E,N A F I,P J M Q,N F L Q,N E J M],[k A A D,k D K D,k E D O,k F Q L,k I K M]), ([P A B E,P B E F,N E F I,N E I J,N A F I,P J M Q,N F L Q,N A D L,N A D F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k F S B,k B S S,k E K B,k I D F,k B S T,k J Q S,k B S D,k J A I,k D E G,k D J S,k F G O,k F O L]),
  ([P B E G,N B F I,P E G J,N B D F],[k A A A,k A A B,k A A D,k G A M,k A Q Q,k F G O,k G A G]), ([N B E F,N E I J,P J M Q,N F L Q,N E F I],[k A F L,k D J I,k D J S,k I K M]),
  ([P F I J,N E G O,N B D F,N F L Q,P F J K,N E I J,P E G J,P J M Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k I K M,k F B Q,k F G O,k B S S,k E K B,k D J S,k D T Q,k J R A,k B S T,k D A O,k B S D,k F O L,k I K T,k E Q E,k D G S]), ([N A D L,P A B E,P J M Q,N F L Q,N A D F,N E I J,P F I K],[k A A A,k A A B,k A A J,k A A M,k B J M,k D F E,k B J L,k F D G,k F S Q,k J R B,k J Q T]),
  ([P A B E,N J M O,N A D F,P J M Q,P D E J,P L Q R,N F L Q,N E I J,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A M,k J R E,k B A S,k D F E,k E Q T,k F D M,k G Q D,k D R Q,k D K D,k G Q S,k F Q D]), ([N E G O,P F I K,P J M Q,P L Q R,P E G J,N B D F,N F L Q,N G J O],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A R F,k B A S,k B J M,k A Q Q,k D F M,k B S S,k D F E,k E K B,k D F T,k B J L,k A J G,k B S T,k F D M,k F D G,k F F E,k B S D,k J R D,k D G O,k D R D,k E Q A,k J A I,k D R Q,k J R F,k D A O,k G A I,k G A M,k G Q S,k G D F,k F A S]),
  ([N E I J,N A B E,P F I R,P L S T,P A B D,N B D F,P E I K,N F L S,P J R S,P I R S,P E G O],[k A A A,k A A B,k A A K,k A A O,k D A Q,k B J M,k E G O,k B J L,k I F R,k G D B,k I Q E,k E M A,k D G O,k G T R]), ([N A B E,P F J R,P J R S,P L S T,P A B D,N B D F,N F L Q,P J M Q,N E L Q,P F I R,P E I K,P I R S,P E G O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k B S S,k D A K,k E G O,k E K B,k B S T,k B J K,k B S D,k I D D,k F B E,k J R I,k E R M,k I E T,k A B M,k E D O,k D B F,k I K T,k G D K,k D G S,k E M A,k G T S])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P E I J,P F K L,P A B E,N E F J,N F L Q,P D F K,N G J K,P J M Q,N E L Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A O,k I E T,k I E S,k F F E,k F K K,k I B E,k D F G,k B S S,k E G O,k E K B,k D S B,k E D O,k E F D,k D F R,k E J R,k B S T,k F I L,k A R A,k F E D,k B J K,k I O A,k I B S,k D J K,k E M G]), ([P A B D,N I L R,P Q S T,P D F L,N G J K,P L S T,N B D F,P K R S,N G J O,P M R S,N M Q R,P K S T,N I L S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k B E I,k J B T,k B T D,k B S F,k B S S,k J A F,k D F E,k D Q I,k E G O,k E K B,k B G G,k D S O,k E E R,k E D R,k B G S,k J G J,k B S E,k A I S,k E F I,k J F A,k B E T,k E F S,k B J K,k F F T,k F I T,k E E Q,k I L A,k D I A,k J Q R,k B A S,k B B D,k F D G,k J R G,k F D M,k B B B,k I D D,k I F I,k I F J,k F E F,k I Q J,k I F T,k J R J,k J R K,k D F O,k J R B,k E M G,k F S B,k I B S,k E Q T,k F I L,k G O T,k E E A]),
  ([N A B D,N B D F,N M Q R,P M R S,N G J K,P L S T,P K R S,P K S T],[k B T Q,k J Q E]), ([N I L S,P D F L,P Q S T,N G J K,P L S T,N B D F,P K R S,N G J O,P M R S,N M Q R,P K S T,P L R S],[k J R M,k B L L,k J R L]),
  ([N E G O,P I L S,P L S T,P A B D,P F G M,N M Q R,N B D F,P J M Q,N I K M,P L Q R,P E G J,N F L Q,N G J O],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k J R G,k F M T,k B K F,k D F M,k B S S,k D E I,k D R F,k B K I,k D T L,k E S E,k I I Q,k I I R,k I I S,k D T K,k D D J,k D J G,k G J J,k G J Q,k A M K,k E Q S,k A M Q,k F O R,k E M A,k D A O,k G D K,k G E E,k G E J,k G D G,k E O F,k D R M,k F Q B]), ([N B D F,P L S T,N M Q R,N G J O,P Q S T,N G J K,P K R S,P M R S,P K S T,P L R S,N F L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J Q I,k J R M,k D I D,k B T D,k B S F,k B S S,k J A F,k D F E,k E G O,k E K B,k B G G,k D S O,k E E R,k D R B,k J R O,k J G J,k B S E,k E F I,k J F A,k B J K,k J A J,k F I T,k J R Q,k I D D,k J L A,k F E F,k I I R,k B D A,k B D B]),
  ([N F L Q,P E G O,N D F I,N G J K,P M R S,P Q S T,P A B D,P F K L,N D F K,P K R S,P L S T],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J L A,k B E I,k B T D,k B S F,k B S S,k D F E,k E G O,k E E R,k E D R,k J G J,k B S E,k I M F,k B J K,k I L A,k J A J,k I D D,k D D B,k G I L,k D M Q,k A J A,k F E F,k A A S,k A Q F,k A I T,k I Q J,k E M L,k D G A,k I F T,k A I Q,k J M B,k I B S,k D K L,k I R A,k I K L,k E F D]), ([P E G O,P A B D,P K R S,N F L M,P B D F,N D F I,N G J K,P M R S,P Q S T,P F K L,P L S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k A B A,k E K K,k B E I,k B T D,k A E D,k A E E,k B S F,k B S S,k J A F,k E G O,k E K B,k E E R,k J R S,k E D R,k J G J,k A B I,k B S E,k J F A,k E K M,k B J K,k J A J,k E R F,k E S I,k I R K,k G I S,k I D T,k I B E,k E L A,k A Q G,k D F O,k D G B,k G G T,k A J S,k I F T,k F S T,k G T K,k D I T]),
  ([P F L Q,P A B D,P E G J,P D G M,N G M O,N M Q R,N F L M,P D E G,P L Q R],[k A A A,k A A B,k A A G,k A A L,k E S I,k F I T,k G I E,k G I T,k D J R,k D T K,k G A K,k G M K,k F S T]), ([P A B D,P L S T,P B D F,N M Q R,N G J K,N F L M,P K R S,P M R S,P Q S T,P F G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k E D I,k J Q I,k B E I,k B S F,k B S S,k J A F,k E K B,k D O O,k D S O,k E E R,k B L I,k E D R,k B S E,k A L S,k J F A,k J A J,k J Q F,k D M S,k B B B,k E K K,k J R T,k D F M,k G G G,k E S A,k F O S,k D I Q,k J S A,k I K L,k I L A,k E F D,k G I M,k D T K,k G L I,k G L O,k I R A,k E K Q]),
  ([N F L Q,P E G I,N A B D,N G M O,N D F J,P F I J,P J R S,P L S T,P B D F,P J M Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A O,k I K M,k B T F,k B T M,k B S S,k E B J,k E D O,k B S T,k E G F,k A S T,k I K T,k G L M,k G I K,k E T L,k D D S,k I Q E,k F O I,k G S K,k E T T]), ([N G J O,N F L M,P Q S T,P M S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J K S,k J O M,k B E O,k I T T,k J A F,k B S Q,k B T B,k E B J,k E K B,k B G G,k D S O,k E E R,k E E T,k E F B,k B F Q,k B S R,k B S G,k B S B,k E F I,k A Q Q,k B O Q,k J F A,k J F I,k J F R,k B Q M,k D Q S,k J A J,k J G B,k B R L,k J Q I,k J R R,k J S B,k B T F,k B T M,k J Q E,k D M Q,k G G G,k B A S,k F M B,k E T F,k B G S,k G S Q,k E F S,k J S D,k E T J,k F D A,k G I T,k G D M,k D D S,k F Q A]),
  ([N D F L,N A B D,N F L M,P F L Q,P M S T,P G I L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k D O E,k B J M,k G I E,k B T F,k B T I,k B T M,k D Q G,k B S Q,k B T B,k E B J,k E J L,k E K B,k J G E,k B J L,k D A E,k G G R,k G I A,k B S G,k F L E,k D S D,k E A E,k J A S,k J B G,k J F Q,k F D A,k D S E,k G D L,k F L B,k G S L]), ([N I J O,P G J O],[k A A D,k B E Q,k B E R]),
  ([N I K M,P A B D,N G L Q,N M Q R,N A F L,P G K L,N E I K,P K R S,N D F L,N E G I],[k A A D,k A A E,k A A J,k A A K,k A A M,k A A O,k D T T,k D S E,k D S B,k D T S,k D Q G,k E J L,k E K B,k F T G,k G I B,k A T E,k F L B,k F Q O,k D D E,k D I G,k F L O,k I G A,k J B D,k F T D,k F S S,k D F T,k D J B,k G J F,k G M D,k E A M]), ([P F L Q,N F L M,N M Q R,P G K L,N I L S,P G I L,P G J K,P M S T,P L Q R,P Q R T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k E S J,k F J A,k F K E,k I R K,k B J M,k D Q G,k B S Q,k E J L,k E K B,k J G J,k E I Q,k D I D,k J S F,k A Q J,k I B D,k I B E,k B J L,k A T J,k B S R,k B S B,k B O K,k E L A,k A Q G,k D F J,k D F O,k F L R,k D G B,k G G R,k G G T,k D S B,k J D B,k B M J,k E J B,k J S I,k F K R,k J A J,k D S J,k E A E,k B L E,k G I A,k D F T,k I D O,k I F M,k A J M,k G T J,k F S S,k D I G])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N D F L,P A B D,N F G J,N J M O,N F L Q,N M Q R,N F L M,P G I L,P D E L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k E B L,k A I T,k B J M,k B S S,k D Q G,k E J L,k I B I,k B J L,k B S T,k E J F,k D F J,k B O K,k G G R,k I D G,k D F T,k G I A,k G J B,k E A E,k E A M,k J A J,k G L Q,k D S E,k D J B,k E R S,k F Q J]), ([P G I K,N F K M,N M Q R,P D E K,P A B D,P F K L,P L S T,P D F L,N J M O,P I J O,N F G J,N F L Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k B J M,k B S S,k A O G,k D Q G,k E J L,k B J L,k B S T,k E J F,k A O F,k A T E,k I K A,k J B B,k E R S,k F G B,k B O K,k D F J,k A T D,k J A M,k I K B,k F Q J,k D B O,k D G I,k F E K,k D J B,k E Q A,k E Q K,k E K K,k D S L,k I R A,k A I Q,k I K S,k G L J,k I B T,k E A M,k D F T,k G I I]),
  ([N D F G,P I K R,P K R S,N I K M,P F I L,P A B D,P L S T,P D F L,N F G J],[k D B O,k D G I,k E Q K,k E K G,k I Q J,k D M Q]), ([N G I K,N I K M,P K S T,P F G K,P K R S,P A B D,P L S T,P D F L,N F G J,P G J O],[k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k B F J,k D E L,k D O J,k J S G,k B K F,k B S S,k D D G,k E J L,k B F O,k B S T,k I S Q,k J A S,k D Q R,k B O K,k I R O,k I R T,k A T G,k E S M,k J S M,k J D I,k A K B,k I T I,k F I A,k G Q K,k D R F,k E Q T,k F S J]),
  ([N I K M,P D F L,P L S T,N M Q R,P A B D,N F L Q,P G J O,P M S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k J S G,k B J M,k B S S,k D F E,k D Q G,k B R T,k B S Q,k E J L,k E K B,k B J L,k B S T,k A I S,k F M S,k B S R,k J A K,k J A S,k J B B,k B S B,k B O K,k I T E,k B Q L,k J F R,k F F T,k I K B,k I K G,k I R T,k B Q M,k I E Q,k I F A,k B F I,k I S S,k D Q J,k A T J,k D F J,k D F O,k D Q L,k B E L,k B A G,k F F J,k J S O,k J A I,k A S D,k A T D,k F E K,k D G A,k D S L,k J S L,k I K S,k B B E]), ([N D F G,P A B D,P D E I,P I R S,P G J O,P D F L,P L S T,P E J K,N F G K,N F G J],[k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k J S G,k A K J,k D B Q,k D G J,k G G I,k D M F,k D M E,k B S S,k E J L,k E Q K,k A F A,k D F T,k I A R,k B S T,k J A S,k I O M,k D F J,k B O K,k E L R,k I F M,k I B L,k I R T,k G O M,k I Q B,k A T G,k I S T,k I F O,k E K G,k I Q O,k G K T]),
  ([P E J O,N F L S,P G J O,P L S T,P A B D,P G R S,P D F G,N G I R,N F L Q],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k J S G,k B S S,k A I G,k D Q G,k B R T,k E J L,k B S T,k A K F,k B S A,k F E S,k F G L,k I F F,k I F M,k J A S,k B O K,k B E D,k D J F,k G T Q,k I D G,k I R T,k B A M,k E M A,k A T G,k G B T,k G B R,k D A L,k I B O,k F S B,k F I F,k E Q T,k I S T,k G O M]), ([N D L Q,N E J O,N A D F,N K M O,N B D G,P K M Q,P F K M,P G K M],[k A A J,k A A Q,k G Q T,k G R F,k D F T,k D Q E,k E A E,k A J T,k G B B,k G Q F,k D A R,k D K E,k F Q T]),
  ([N E J O,N K M O,P K M Q,N F L Q,P B E F,P L Q R,N A D F,N B D G,P F K M,P G K M],[k A A B,k A A D,k A A G,k A A L,k A A M,k A A Q,k I K I,k J S T,k I S A,k D Q G,k E A E,k E Q T,k F A S,k F S O,k G D D,k D A R,k F R B,k F S B,k D K E,k I D I]), ([P A B D,P L S T,P G J O,N F L Q,N M Q R,P M S T,N F L M],[k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J S G,k E D I,k B S S,k D Q G,k B S Q,k E J L,k E K B,k E I Q,k B L I,k B S T,k B S R,k J A S,k J B B,k B S B,k B O K,k I K B,k I K G,k I K O,k I R T,k I S S,k A O G,k D D G,k D J F,k D Q J,k F L F,k J E D,k A O F,k A O Q,k B E L,k D F J,k D F O,k J A I,k J D B,k F F J,k B M J,k A S E,k E J B,k D G B,k J S K,k J S Q,k J A J,k J D G,k E A E,k I T F,k F E T,k I K I,k A O I,k D Q Q,k J S R,k D R R,k B I T,k A K F,k E O T,k F G I,k A K E,k E L B,k J T A,k I D G,k J S S,k E R G]),
  ([P E J O,P L Q R,N A B D,P A E F,N F L Q],[k A A G,k A A J,k A A K,k A A O,k B T I,k B S S,k E J L,k B S T,k B O K,k G Q E,k I D G,k F A S,k F R E]), ([P D L Q,N F G J,N A B D,P G I L,P D F L,P L Q R],[k A A D,k A A G,k A A M,k E Q T,k F A S,k D Q G,k A D F,k G D E,k A A T,k D A T]),
  ([P D F G,P D E G,N D L Q,P G J O,P J O S,P K M Q,P F J M,P K R S,P Q S T,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k J S G,k B J M,k B T D,k B O M,k B S S,k D Q G,k E K B,k B J L,k J G J,k B O L,k G Q I,k F G B,k B S D,k G R K,k I R T,k I S T,k I R O,k I S Q,k D A E,k E S R,k F G E,k F A F,k F A L,k B T R,k B T S,k J D I,k G J M,k G O F,k I T I,k J A J,k G O E,k D R R,k A O I]), ([P K M R,P B D G,P G K Q,P D E O,P L Q R,N F L S,P K R S,P A D F,P F I L,N F I K,N G L S,P M R S,N I L S],[k A A G,k A A K,k A A M,k A A O,k I T Q,k J D G,k E B J,k D Q L,k D M Q,k I O S,k F R K,k G S J,k E O J,k G F L]),
  ([N F L M,P M S T,P Q S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J K S,k J S E,k B J M,k B T D,k J A F,k D Q G,k B S Q,k B T B,k E B J,k E J L,k E J T,k E K B,k E I Q,k J S G,k B J L,k J G J,k B S R,k B T A,k B S B,k J A S,k J B B,k A S T,k B O K,k B Q Q,k B R Q,k I R T,k I S G,k J A G,k B R R,k A T J,k B G L,k F L F,k A T G,k F L R,k J S J,k I K B,k I K G,k J T B,k I S S,k A O G,k D D G,k D Q J,k B T F,k B T I,k B T M,k J E D,k J T D,k B E L,k I S L,k G L M,k G M B,k E A R,k J D B,k D R Q,k J T E,k B M J,k G R E,k E J B,k D A A,k J T F,k E T S,k A E L,k D B O,k E T L,k I O M,k G S G,k E T O,k I R O,k I S Q,k J D I,k I Q J,k I T I,k G O Q,k J T G,k D T G,k E A G,k I K I,k G G I]), ([N A B D,N B F L,N D F L,P M O T,P L S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k B J M,k G I E,k B T F,k B T I,k B T M,k B S S,k D Q G,k E B J,k E K B,k B J L,k D A E,k G I A,k B S T,k G D L,k E A E,k A S T,k B S D,k G S L,k J F Q,k G M F,k G M I,k J A J,k F L B,k F A K,k G J J,k D S E,k J B T,k J D I,k G G R,k G S Q,k E A J,k I S B,k G D M,k I R R,k D D S,k D S O,k F Q A])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P B D I,P D E G,P D G M,N I K M,N M Q R,N A F L,P A B D,N B F L],[k A A E,k A A L,k F S T,k B K F,k G M K,k G J Q,k D T K]), ([N E G O,P B E J,N D I J,N A F L,N I K M,P E G J,P D G M,N M Q R,P A B D,N B F L],[k A A A,k A A B,k A A J,k B J M,k D F M,k B J L,k J T K,k D I T,k G A K,k F T E,k D A O,k F Q E]),
  ([N E J K,N I K M,P D E I,P L S T,N D I J,N A F L,P K R S,P E G J,P D G M,N M Q R,P A B D,N B F L],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k A R Q,k B S S,k E G O,k D K B,k D E B,k B S T,k J T L,k B J K,k I G F,k I D T,k J B T,k E R R]), ([N G I L,P K R S,P F S T,P A B D,N A F L,N D F L,P D E L,P D E I,P L S T,N M Q R,N B F L,N A F I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k B J M,k G I E,k D O L,k B S S,k E J L,k E K B,k E I Q,k B J L,k F O S,k B S T,k B S B,k I S A,k G G T,k B O K,k I S B,k I R T,k D I Q,k D I K,k G I D,k B G E,k D S O,k E E R,k E F I,k J A J,k D K A,k J T M,k G I A,k D F S,k D F T,k I E A,k I G A,k A J S,k G B M,k F S T,k E L A,k D I T,k G T K]),
  ([N I K M,P K R S,N A F L,P A B D,P F S T,P G I L,N D F L,P D E I,N M Q R,N G L Q],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A O,k B J M,k B E J,k E G O,k B J L,k B G B,k G G T,k D K A,k J S I,k A F R,k A J F,k G G R,k G B O,k A M B,k D F M,k E L A,k A M A,k I F T,k F S T,k G T K,k D I T]), ([P K R S,N A F L,P A B D,P M R T,N D F L,N G L Q,P F S T,N D L Q,N E F L,N M Q R,P L S T,N B F L,N A F I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k A L M,k I B E,k B S S,k E I L,k E J L,k E K B,k E I Q,k D F O,k B S T,k B S B,k B L Q,k B O K,k G O A,k A S F,k D G D,k J T O,k J T Q,k B K Q,k J A J,k B K O,k D L S,k E A E,k E E R,k G M T,k G B Q,k G I A,k I B D,k E L A,k D F T,k D F J,k I D O,k I G B,k G G R,k A J M,k J E D,k I F M,k F S S,k G T J,k D I G]),
  ([N K R S,P M R S],[k A A O,k A A Q,k B Q K,k E J B,k J E I,k B M J]), ([N D F L,N B F L,P M R T,N A F L,N E F L,N M Q R,P A B D,N A F I,P Q S T,P F L Q,P F G L,N B D I,P B J K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k G B Q,k G I E,k B T D,k B S R,k E J L,k D I S,k J T S,k J A S,k B R Q,k F L R,k I R K,k B R R,k E L A,k J T R,k G T L]),
  ([N B F L,P G I L,N A F L,P F L Q,P M R T,N E F L,N M Q R,P A B D,N A F I,P Q S T,P F G L,N B D I,P B J K,P G J K],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k J T T,k G D S,k E J L,k A D E,k F I T,k J A S,k D L D,k J S G,k F S F,k D B E]), ([P B F L,N A F L,P A B D,P L M Q,P F L M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A B R,k B D O,k E J L,k A B G,k F D A,k G F I,k G D K,k J A S,k A B T,k D B G]),
  ([N A F L,P A B D,N M Q R,P M R T,P Q S T,P F L M,N K M O],[k A A B,k A A E,k A A J,k A A L,k A A M,k A A Q,k E J M,k D F E,k D L S,k D Q E,k E A E,k E E R,k E I M,k E I Q,k B D O,k B L I,k I J A,k K A B,k F D R,k A M T,k I B A,k A D T,k A M S,k F T A,k D J D,k G M L,k F S T,k J T T,k K A A,k F I M,k E E D]), ([N L Q R,N E G J,P F L M,P L M Q],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A L,k A A M,k A A O,k D F J,k E A A,k E E G,k D F E,k E J L,k F D R,k J A S,k A O T,k D S D,k J S G,k D R E,k G G R,k D D Q,k F G O,k E Q G,k F O O]),
  ([N K M O,P M O T,N M Q R,P M R T,P Q S T,P F L M],[k A A B,k A A E,k A A G,k A A J,k A A M,k A A Q,k E J M,k B T D,k D F E,k E E R,k B D O,k F D R,k I B D,k K A E,k B R Q,k E S I,k F D A,k F I T,k B R R,k K A D,k J T J]), ([P M S T,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k J K S,k J T I,k I T T,k J A F,k D F E,k D Q G,k B S Q,k B T B,k E K B,k E J M,k B D G,k B S R,k B S G,k B S B,k F D R,k I J A,k J T S,k K A F,k I B E,k A T F,k B O Q,k I O D,k I R J,k J A J,k J F A,k J F G,k D F O,k E S F,k F B S,k F I M,k F E I,k F L R,k B R L,k A D T,k I E K,k J T J,k D G B,k J T Q,k J T O]),
  ([P F L M,N A F L,P A B D,P Q R T,N G I L,N D F L,P L S T,N M Q R,N B F L,P L Q R,P L M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k B R I,k B D O,k G I E,k D O L,k B L I,k I J A,k D F E,k E J L,k E K B,k J G J,k E I Q,k B D Q,k F K D,k I R K,k E E D,k A D T,k B S B,k B O K,k I S A,k B D S,k I B E,k F O S,k I R T,k F E I,k D F O,k D I K,k I E K,k G I D,k D G B,k B G E,k E E R,k J T O,k I E J,k E B B,k J F Q,k J F S,k D G A,k E F G,k A S R,k J A I,k G M G,k D I R,k F S T]), ([N K R S,N A F L,N D I J,P A B D,N G K M,N G I L,N M Q R,P Q R T],[k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J T S,k D O L,k D Q L,k E G E,k E J B,k E K B,k J F S,k E J J,k B S B,k B I S,k B M Q,k B O F,k I I O,k I R R,k I R S,k A D T,k E E R,k F O S,k J F Q,k D I L,k E F G,k G M J,k J A I,k F S T,k D I R])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N A F I,N A F L,P Q S T,N B F L,N D F L,P L Q R,N G I L,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k G I E,k B T D,k D E J,k D O L,k E E I,k D F E,k E J L,k E K B,k B M A,k B S M,k J G J,k A T I,k F O S,k B R R,k B S L,k E I R,k E J D,k B O K,k B S D,k I S A,k K A I,k I R T,k I S B,k K A J,k D I D,k G I S,k D I K,k D I Q,k A Q G,k G I D,k D G B,k J S B,k A I T,k E G L,k I B E,k B J I,k D F O,k G L O,k J T O,k I R K]), ([N A F L,N G I L,P Q S T,N B F L,N D F L,P L Q R,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K A K,k B J M,k B T D,k B F R,k E E F,k E K B,k B S M,k A D S,k A D T,k B J L,k J G J,k B F Q,k B S L,k E I R,k D M T,k I J B,k A E B,k B S D,k D Q S,k I I T,k D I E,k F R D,k J Q F,k D O B,k J A J]),
  ([N G I L,N D F L,P Q S T,N B F L,P A B D,P L Q R],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K A L,k B T D,k B F R,k E B K,k E E I,k D F E,k E G O,k E J L,k E K B,k B M A,k B S M,k E S I,k J G J,k B F Q,k B R R,k B S L,k E J D,k D I F,k G L K,k B J K,k B O K,k B S D,k D Q S,k B D O,k E K D,k A Q L,k I R T,k I S B,k D G E,k D M L,k A I T,k I D D,k I D G,k I D J,k D F M,k D F T,k D G F,k G I T,k G I A,k G L L,k D T J,k D T K,k E A E,k A S S,k G L O,k I I Q,k J A J,k J F Q,k E B G,k D I Q,k A G J,k J S B,k J L L,k J L O,k J A I]), ([N F L Q,P G J K,P A B D,N M Q R,P G I L,N D F L,P L Q R,P L M Q],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B D O,k G I D,k B S S,k D F E,k E J L,k E K B,k B S T,k G I S,k B S B,k B O K,k A Q G,k D G B,k A I T,k I B D,k I D G,k D F J,k D F T,k G G R,k G J B,k D S B,k E A M,k J A I,k D O Q,k J S K,k I K F]),
  ([P K M O,N A F L,N G L Q,P A B D,P Q R T,N D F L,N M Q R,P G K L,N E G I,N E I K,N E F Q],[k A A D,k A A E,k A A J,k A A K,k A A L,k A A O,k D T S,k E K B,k B S B,k I E J,k J A J,k D G A,k D S E,k J S I,k G I B,k E B B,k J F S,k D I G,k A S R,k F S S,k G M A]), ([P G J K,N D F L,P Q S T,P A B D,P G I L,P L Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K A G,k B G D,k B J M,k B T D,k D F E,k D Q G,k E J L,k B M A,k B S M,k B G B,k B J L,k J G J,k A T J,k B S L,k E J D,k B O K,k F L R,k K A O,k B D T,k E S I,k F D T,k I R G,k I R K,k B D S,k I B D,k I B E,k F E J,k D F J,k D F O,k G G R,k G G T,k D S D,k K A Q,k J B B,k D E T,k D L S,k E A E,k E I O,k F R J,k G B L,k G B Q,k G I A,k E Q M,k E L A,k D F T,k I D O,k I F M,k A J M,k F S S,k D I G,k G O B,k G T J,k D S L,k J E B]),
  ([N D F L,P L Q R,P A B D,P Q S T,N B F L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K A M,k G I E,k B R O,k B T D,k D Q G,k E G O,k E K B,k B S M,k B E J,k K A R,k B R M,k J G J,k A T J,k B S L,k B G G,k D L G,k D O O,k D S O,k E E R,k F L E,k B J K,k B S D,k F L R,k G B K,k A M D,k G G S,k J B G,k A I T,k A M A,k D F M,k I B E,k I D D,k D F O,k E S I,k I R K,k F S T,k J T Q,k D I R,k J F Q,k J A I,k E F G]), ([N K R S,N G L Q,N B F L,N F L Q,N M Q R,P Q R T],[k A A A,k A A K,k A A L,k A A M,k A A O,k A A Q,k J T S,k D Q T,k E G E,k E J B,k E K B,k J F S,k E J J,k A G F,k B S B,k B I S,k B M Q,k B O F,k G F F,k I K L,k G F G,k D L S,k I S M,k J F Q,k D K I,k D M D,k I I O,k J A I,k A G J,k D K K]),
  ([P G I L,N G J K,P D F K,N F L Q,P J M Q,N E L Q,N E L M,N B F L,P L Q R,N B D F,N I K M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B E I,k B E J,k B S S,k D F E,k D Q G,k E G O,k D L G,k D S O,k B F B,k B F F,k B S T,k A T J,k G F D,k B J K,k A T G,k B A A,k B A G,k B I I,k A G J,k A G K,k D K M,k D K Q,k F D G,k J R G,k F D M,k I D D,k A F O,k A F Q,k D A S,k J R B,k J R K]), ([P E I J,N G J K,P D F K,N F L Q,P J M Q,N E L Q,N E L M,N B F L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k I E T,k D L A,k F F E,k I B E,k D F E,k E K B,k E D O,k B R M,k A F O,k A I J,k F E D,k A F Q,k A L A,k I O A,k B A S,k D J K,k F D M]),
  ([N B E F,P J M Q,N B F L,N F L Q,N I K M,N E I J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k J R B,k B J M,k B S S,k D F E,k D J G,k E G O,k B J L,k B S T,k F D G,k B J K,k D K M,k I I R,k A G J]), ([P E F L,P B E F,N B F L],[k A F Q,k A F O]),
  ([N G J K,N I K M,N B F L,P Q S T,P A B D,P L Q R,P D F K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K A S,k B E I,k B J M,k B R O,k B T D,k I T T,k D F E,k D Q I,k E G O,k E K B,k B G G,k B M A,k D L G,k D S O,k E E R,k B S M,k A E T,k F I T,k E D R,k F O B,k B R M,k B R S,k J G J,k A I S,k B G T,k B O Q,k F I J,k B S L,k E F J,k A F A,k G F D,k B R R,k B J K,k B S D,k F F T,k D Q R,k F F R,k F I O,k B I A,k B I I,k A G F,k K B A,k K B B,k K A T,k I S B,k K B D,k D K J,k K B E,k I D D,k D F M,k J R G,k J R Q,k D K M,k D R F,k B L L,k A G J,k I I Q,k I L K,k D T K,k E G L,k G E F,k G J J,k J Q R,k D A O,k E L F,k E F F,k F O R,k I O F,k E Q O,k D R M,k G A J]), ([N F I L,P G J K,P F G L],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A T G,k I G Q,k B S S,k E J L,k D Q K,k B S T,k I R T,k B O K]),
  ([P G J O,P F I K,P K R S,N B D F,N F L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k J S G,k B J M,k B S S,k D Q G,k E J L,k B J L,k B S T,k B O K,k I K G,k I K O,k D G I,k D G O,k F G B,k F I A,k I S Q]), ([P K M O,P L Q R,P A B D,P Q S T,N B F L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K A G,k K A S,k B R O,k B T D,k I T T,k D Q G,k E I L,k E K B,k B S M,k A E T,k F I T,k B R S,k J G J,k B O Q,k B S L,k A F A,k B R R,k B L Q,k B S D,k F I O,k I K D,k I L A,k J A J,k B F Q,k D I A,k D Q S,k K B F,k A G F,k F L R,k G D J,k K B G,k K A T,k A G J,k D K M,k K B I,k D K G,k F G J,k D G M,k J M S,k J A I,k J M L,k D L J,k E J J,k I K F,k B O F])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N G J O,N B D F,P A B D,P G J K,P L Q R,P F K M,N F L Q,P M O T,P Q S T,P G J M,P E J K],[k A A B,k A A D,k A A G,k A A M,k A A O,k A A Q,k K A G,k B I D,k B R O,k B T D,k D Q K,k B M A,k B S M,k E D O,k B R S,k F G J,k I G Q,k I K F,k B S L,k E I R,k E J D,k B R R,k D G M,k B O F,k B D O,k J G M,k E J J,k J M L,k I K Q,k J D G,k D G Q,k J O E]), ([P L Q R,P A B D,N B F L,P Q S T],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K A S,k K B J,k B R O,k B T D,k D Q G,k E J L,k B S M,k A E T,k F I T,k B M F,k D L S,k E A E,k E E R,k E I O,k B R S,k J G J,k B S L,k E I R,k A F A,k B M E,k A I E,k I B A,k G D J,k B R R,k B O K,k A I D,k A G F,k F L R,k K B G,k D L J,k A G L,k A E J,k K A T,k A G J,k D K S,k D I G,k K B K,k I K G,k I R T,k K B I,k D G I,k D J F,k F J F,k D K O,k E O T,k K B E,k J D I,k I D G,k I T I,k J T A,k G F E,k D L O]),
  ([N L Q R,N B F L,P Q S T],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k D K T,k K A G,k B J M,k E E G,k J A F,k E J L,k E K B,k E I S,k B J L,k J A S,k J F A,k D L D,k J S G,k E E R,k G D R,k G D S,k E D S,k D B E,k J B L,k F T B,k E S K]), ([P F L Q,N B F L,P Q S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k K B M,k B J M,k B T D,k E G O,k E K B,k B D T,k F I T,k K B L,k B J L,k B R Q,k J G J,k B D S,k G I E,k A A R,k B T F,k B T I,k B T T,k B R R,k B J K,k B S D,k D A E,k G I A,k E T M,k J T J,k G D L,k A S K,k E A E,k G M S,k E A L,k J A J,k D A O,k J A I,k G J J,k D S B,k D T J,k G D O,k I S B]),
  ([N B F L,P Q S T],[k A A G,k A A J,k A A K,k A A O,k K B M,k K B O,k B T D,k E B J,k K B L,k D B D,k J G J,k B T M,k A B B,k A S T,k G L M,k A E T,k A F A]), ([N M O T,P A E G,N A B D,P L S T,N E G J,N J K Q,N E M O,P J O T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k B O A,k B J M,k B S S,k E B E,k B O B,k I G O,k B J L,k E B D,k J E F,k A R E,k J A I,k D T J,k D S B,k I S B,k E R J,k E R K,k I R Q,k J D I]),
  ([P J M O,P G J Q,P F G J,N F L S,P L S T,N A B D,P A E G,P M O T,N J K Q],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A O,k I O O,k F L L,k B G Q,k I J F,k B M B,k B T M,k B S S,k I I M,k B R T,k E B J,k E D M,k E K B,k J E R,k J E Q,k B I G,k F G J,k I G S,k B S T,k B S A,k J E F,k J E G,k I O Q,k K B Q,k B T O,k A S T,k B E F,k B S D,k B E D,k I R A,k I R B,k G S I,k A E S,k E T F,k J A I,k I O A,k G L G,k E T R,k F A S,k D S B,k D D A,k D A B,k D A D,k F R L,k G R G,k E O J,k J S D,k G F J,k D K K,k A K K,k J M T]), ([P G J K,N I K M,N A B D,P L Q R,N M Q R,N D L M,N G J O,P L S T,P B D F,P B F L,N F L R,N F L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D A I,k B G I,k B J M,k B T F,k B T I,k B T L,k B T M,k B S S,k D Q K,k E B J,k E K B,k F A S,k D Q M,k B J L,k F E R,k B S T,k I K E,k G S F,k B S B,k A T S,k D D Q,k D S T,k A S T,k E T L,k G Q G,k E T F,k K B R,k G L B,k I Q R,k D T A,k K B S,k D S R,k I I A,k I K F,k I M M,k E S S,k E A M,k E J J,k J O L,k G I I,k I Q M,k D Q D,k J D S,k J O J]),
  ([P A E G,N I L S,P L Q R,N G J K,P E F I,N F I K,N I L R,N M Q R,N A B D,N F I J,P K R S,P L S T],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O Q,k J Q I,k J B T,k B T M,k A D L,k E B J,k D S O,k E G L,k D R B,k G S Q,k F Q A,k B J I,k I L K,k I I J,k F R Q,k J D I,k E O J,k E F D,k G F Q]), ([P I J M,P K R S,P L Q R,N G J K,N A B D,P Q S T,N I K M,P B D F,N F L Q],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K B Q,k B E I,k B R O,k B T D,k A E E,k B T F,k B T M,k E B J,k E G O,k B G G,k D S O,k B S M,k A E S,k E D R,k B R M,k B R S,k J G J,k B G F,k B S L,k E F J,k F A S,k B R R,k A S T,k D Q L,k B K B,k I K M,k G R J,k J Q I,k G L M,k G M I,k G G G,k D A E,k E T L,k E S S,k F A J,k F A K,k I O S,k D R F,k J D D,k B G R,k G O G,k K D A,k B I J,k D D S,k G J J,k G O R,k F A F,k B J F,k I L J,k E G L,k D D J,k J Q E,k B R D,k E F F,k E B T,k A M J,k G F M,k F A M,k E O J,k I O I,k F R O,k D R M,k F Q G]),
  ([P E G M,N F J M,P B D F,P D E G,N I K M,N I J M],[k A A A,k A A B,k A A Q,k G I K,k G J G,k B D F,k E T F,k E T T,k G I M,k B A S,k A E O,k A L A]), ([P K R S,N G J K,P L Q R,N A B D,P B D F,N I K M,N F L Q,P Q S T,P F G K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A O,k K A G,k K D B,k B E I,k B R O,k B T D,k B T F,k B T M,k E B J,k E K B,k B S M,k D S B,k E D O,k E D R,k B R M,k B R S,k J G J,k B S L,k B R R,k A S T,k B S D,k J Q I,k G L M,k G M I,k I K T,k E T L,k K D D,k D D S,k D T J,k F O I,k J E R,k E T T,k F A J,k F A K,k G S K,k I Q E,k D M M,k D R D,k E S S,k K D A]),
  ([N I K M,N A B D,P L Q R,P B D F,N F L Q,P Q S T,N G J O],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K B Q,k B K F,k B R O,k B T D,k B T F,k B T M,k E B J,k E J T,k E K B,k B S M,k E I B,k A E S,k B R M,k B R S,k J G J,k B S L,k E I E,k F A S,k B R R,k A S T,k B Q Q,k A O A,k G L M,k J A G,k E T K,k B G J,k K B T,k D Q M,k B E G,k D S O,k E E R,k K D E,k G O O,k B Q K,k B R A,k E F E,k E G E,k J F Q,k J F S,k E G L,k E E B,k I M R,k B I S,k B J I,k B J R,k G G G,k I I O,k G O R,k E T B,k D T J,k J D D,k I T D]), ([N A B D,N G J O,P L Q R,N F L Q,P B D F,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K B Q,k K D F,k B R O,k B T D,k A A R,k B T F,k B T M,k D Q K,k E B J,k E G O,k E J T,k E K B,k B S M,k A E S,k B J O,k B R M,k B R S,k J G J,k E I R,k F A S,k B R R,k A S T,k B J K,k B Q Q,k B S D,k G R L,k G L M,k G M I,k G O S,k J A G,k J A I,k J A J,k D A F,k E T K,k D A O,k B G J,k E E R,k F A K,k D Q M,k B G D,k F B I,k I K I,k B G B,k D D Q,k D S R,k D T F,k I M M,k F Q R,k F R S,k E J J,k E O J,k J D G,k G F S,k G S S]),
  ([P I K M,P G J K,N G J O,N D F I,P K M Q,N E L Q,N F L Q],[k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k I F B,k I K Q,k F O E,k E K B,k D F Q,k B S B,k J J O,k J A J,k E A E]), ([P D E G,P G J K,P L S T,P A B D,N G J O,P B D F,N I K M,N F L Q,N M Q R,N F L S,P M R S,N D L Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A B A,k B J M,k F E R,k B S F,k B S S,k D Q K,k E K B,k B J L,k A R I,k D D Q,k B S E,k I G S,k I K E,k A R G,k E K K,k D F T,k J L J,k I L A,k G I M,k G I O,k D T K,k E A M,k I K F,k D S R,k J A I,k J E F,k D S B,k J M Q,k E R J])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P M R S,N G J O,P L Q R,P Q S T,P B D F,N F L Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J T S,k K A G,k K B Q,k K D G,k B E O,k B R O,k B T D,k A E D,k A E E,k B S F,k B S S,k D Q K,k E D M,k E G O,k E K B,k B S M,k E J Q,k A E S,k A B A,k B F Q,k B R M,k B R S,k J G J,k A F M,k B S E,k B S L,k E I R,k E L R,k A B I,k E M S,k D Q S,k E L T,k B R R,k B J K,k F B J,k G T D,k E O A,k J S B,k A T T,k I G Q,k I G S,k I K E,k A T S,k E K G,k E K K,k E R E,k K D I,k K D J,k D F M,k A O L,k I B Q,k J M L,k I Q R,k E D O,k I G I,k I F D,k J E F,k D F S,k I R A,k G L E]), ([N I J M,P G J K,P B D F,P L S T,P A B D,N G J O,P G M Q,N I K M,N F L S,N E F M,N J K Q,P I M Q,P L Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A B A,k B J M,k D S B,k E D O,k D Q K,k E K B,k J M M,k B J L,k I G S,k J E F,k A Q F,k E K K,k I R A,k J M Q,k D G A,k F E K,k A I Q,k D F L,k I B R]),
  ([P G J K,P J M R,N D L Q,N F L S,P G M R,N M Q R,N F L Q,N G J O,P A B D,N E L Q,P B D F,P L S T,N E F M,P I M Q,P L Q R,P K M Q,N F L R],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B J I,k B O F,k D Q K,k E K B,k I G Q,k I G S,k I K E,k I K F,k I M L,k B S B,k E K G,k E K K,k E J B,k K D I,k D M Q,k K D L,k I Q J,k I E T,k J A I,k D F O,k B I B,k D S R,k J L Q,k E R L,k D I Q,k D D S,k G L I,k I F S,k I R A,k G O T,k J A L]), ([P I J M,P J M R,N D L Q,N F L S,P G M R,P G M Q,N D F K,P K M O,P D G J,N B F I,N D F I,P E G J,N G J M,N G J O,P J M Q,N E L Q,N F L Q],[k A A G,k A A J,k A A K,k A A L,k A A O,k I E T,k I K M,k F O D,k E K B,k D F O,k G A L,k G G G,k B S B,k D F L,k J A I,k J A J,k I E R,k E F G,k D K M,k D I Q,k J F Q,k G L I,k I Q J,k I R A,k I F S,k J A L,k G O T]),
  ([N G J O,P B D F,N F L Q,P L Q R,P Q S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K B Q,k K D G,k K D K,k B J M,k B E O,k B R O,k B T D,k A E D,k A E E,k D Q K,k E K B,k B M A,k B S M,k A E S,k A B A,k E D K,k E G L,k E I J,k E J J,k B J L,k B F Q,k B R M,k B R S,k J G I,k A F M,k E I R,k E J D,k E L R,k D Q S,k E L T,k E M T,k B R R,k B J I,k B L M,k B O F,k B S B,k F B J,k B L I,k G T B,k I M M,k E O A,k K D M,k D O O,k D S O,k E E R,k J A J,k J Q F,k D M Q,k D M S,k E M L,k B B B,k E K K,k K D O,k D K K,k J L L,k I K L,k E F D,k I S F,k I R A,k D I Q,k G L I]), ([P K Q R,P A B D,N M Q R,P D F L,P L S T,N J M O,N F L Q,P D E G,P G J O,P F M Q,N B D G,N F L S,N G L S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k B I E,k J S G,k B J M,k D I G,k I R A,k I T R,k B S S,k D R A,k E J L,k B G G,k B J L,k B D J,k D I O,k B S T,k K B G,k A J L,k B O K,k B B B,k I J R,k I R T,k J S L,k F J F,k I R O,k J D I]),
  ([N I K M,N F L S,P G J O,P D E G,N D L Q,P F K Q,N G I K,N D F I],[k A A G,k A A K,k A A O,k D S E,k D M Q,k E J L,k G O M,k B B K,k I S T,k I Q O]), ([N B D G,N D F I,N F L Q,P B D F,P Q S T,P L Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k A E I,k A E K,k K A G,k K B Q,k K D Q,k B J M,k D I G,k B R O,k B T D,k D M T,k A E D,k E J L,k E K B,k B M A,k B S M,k A E S,k A G E,k A G G,k J S G,k B J L,k B R M,k B R S,k J G J,k A F M,k B S L,k E I R,k E J D,k F A S,k F D D,k B B B,k B R R,k B O K,k B S D,k F B J,k I T K,k J B B,k G R E,k I K G,k I R T,k I E Q,k I F A,k G R B,k D A A,k D I I,k D I J,k D A T,k D F J,k D F O,k E K K,k E L T,k K A O,k I S L,k E O A,k G O R,k E K R,k A O K,k I R I,k D R T,k K D R,k D O D,k I T I,k J A M,k G O Q,k G R A,k K D S,k J A J,k D T F,k E A E,k E I O,k I K I,k J S R,k E E Q,k J E B,k G T E,k D S L]),
  ([P I K M,P B D G,P D E I,P G J O,N D F G,P Q S T,P L Q R,N F L Q,N D F I,P D E G],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k J S G,k A E L,k K A G,k K B Q,k B J O,k D M E,k B R O,k B T D,k E J L,k E K B,k B M A,k B S M,k A E S,k B R S,k J G J,k B S L,k E I R,k E J D,k A E G,k B R R,k B O K,k B S D,k J B B,k I K Q,k B D O,k I K G,k I R T,k J A I,k J A J,k I K B,k G G J,k E A E,k E I O,k D T F,k G G K,k I K I,k B T I,k E L B,k J S K,k D O M,k J S R,k J E B]), ([P A B D,N F L R,N M Q R,P D F L,P D E K,P L S T,P I J O,N J M O,N F G J,N F L Q,N I K M,P B D G,P G K L,P G I L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k E G T,k E L E,k E L B,k B J M,k B S S,k D Q G,k D O J,k B J L,k E J F,k A T E,k I G R,k I K I,k J S L,k D O S,k I L A]),
  ([P D F L,P B D G,N J M O,N I K M,P D E G,N D L Q,P G J O,N D F I,N M Q R,P D E K,P L S T,N F L Q,P B D F,P L R S],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k J S G,k A L F,k E T L,k E T K,k B J M,k F M R,k B S S,k D Q G,k E B J,k E J L,k I Q K,k B J L,k B S T,k I M O,k I T E,k J B B,k I S R,k A S T,k I K B,k K E B,k B T I,k B T M,k G L A,k I Q O,k I S T,k G O M,k D S E,k D S L,k E T O,k G J E,k G S G,k E A L,k I O M,k J E B]), ([N D F L,P G I L,P Q S T,P L Q R,N F L Q,P G J K],[k A A G,k A A J,k A A K,k A A O,k K A R,k B T D,k E B J,k B T M,k J G J,k G L M,k A S T]),
  ([N I K M,P D E O,P B D G,P D E J,P G J O,P B D I,P L Q R,P B D F,P D F L,P D E G,N D L Q,N M Q R,P D E K,P L S T,N F L Q,P L R S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k J S G,k E T L,k E T K,k B J M,k B S S,k D Q G,k E B J,k E I L,k E J L,k E K B,k B J L,k B S T,k I M K,k I M O,k J B B,k B S B,k A S T,k B O K,k B F Q,k D Q J,k I K B,k G M I,k I R T,k D Q S,k B E L,k B F I,k F A K,k E S R,k A T G,k J A I,k D Q L,k D B O,k K E D,k A K D,k E Q A,k F R K,k E T O,k E B O,k E O J,k I R O,k G F M,k J D I,k G J K,k I T I,k E A L,k G F L,k J F Q,k G S J,k I O S]), ([N A B D,P D E G,N D L Q,P K M Q,N F L Q,P G J O,P L Q R,P B D F,P D F L,N M Q R,P L S T,P L R S],[k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J S G,k B T I,k B T J,k B T M,k B S S,k D Q G,k E J L,k E K B,k B S T,k J B B,k B S B,k B O K,k G R E,k G R K,k I R T,k D A A,k D A E,k E S R,k F L F,k K E F,k B K M,k J A J,k J D I,k E A E,k I T I,k G G I,k G O Q,k I K I,k D T F]),
  ([P B D F,P L Q R,P Q S T,N F L Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K B Q,k K D Q,k B R O,k B T D,k A E D,k D Q G,k E J L,k E K B,k B S M,k A E S,k J S G,k B R M,k B R S,k J G J,k A F M,k B S L,k E I R,k F A S,k F M R,k B R R,k B O K,k B S D,k F B J,k J B B,k I T E,k G R E,k I K G,k I R T,k I E Q,k I F A,k I K B,k D O O,k D Q J,k A T J,k E S R,k D F J,k D F O,k K E E,k B E L,k A T G,k G Q A,k E T K,k K E G,k J A I,k E K G,k K D T,k K E A,k A S D,k K E B,k D G A]), ([P G J O,N G K Q,P L S T,N G I K],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k B S S,k D Q G,k E J L,k B S T,k I T I,k B O K,k I R O,k I R T,k J D I,k F L F])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N A B D,N G J K,N M Q R,N B D F,P L Q R,P L S T,P E F I,N D L Q,N F J M,P D F G,N I K M,P B D I],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k B E I,k E T T,k F K B,k B T M,k B S S,k D Q I,k E B J,k E G O,k E K B,k B G G,k E D R,k B S T,k G Q J,k B S B,k B G F,k A S T,k B J K,k D Q L,k G M E,k G M I,k G Q M,k G Q K,k F A K,k D D J,k J D D,k B I K,k I T D,k B I J,k D R B,k B I R,k G J I,k G J L,k G Q L,k E G E,k J A I,k B J F,k D R Q,k E G L,k F Q G,k J Q D,k F R O,k E O J]), ([N K R S,N G K Q,P Q R T],[k A A G,k A A O,k B R A,k E G E,k I T O,k B I R]),
  ([P D E G,P J M Q,N D L Q,N D I J,N B D F,P A B D,P L S T,N F K M,P K R S,N F I K,N M Q R,P F G M,N I K M,P L Q R,P E G J,N F L Q,N G J O,P E G M],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k D R F,k A J J,k G J G,k G J J,k G O R,k E B M,k B S S,k D Q K,k E G O,k E K B,k G Q D,k B J I,k E L F,k B S T,k B S B,k E G L,k G A K,k B J K,k J A I,k G O S,k D K D,k D A O,k J R Q,k E M K,k J Q K,k J Q M,k D J G,k E A K,k E M F,k G A J,k I O F,k D R M]), ([N G J K,N K Q R,P A B D,N I K M,P Q S T,N D L Q,P K R S,P F G M,P L Q R,N F L Q,N G J O],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k E F D,k K E I,k B E I,k B R O,k B T D,k D F E,k E G O,k E K B,k D S O,k E E R,k E E T,k B M G,k G R I,k I K L,k E E A,k B R S,k J G J,k B Q G,k D G O,k B R R,k B J K,k B S D,k A I J,k G Q O,k I L A,k G O T,k D R F,k J Q J,k D I A,k D E B,k G O G,k K E M,k A I F,k D F M,k D G M,k I D T,k I L Q,k I M D,k E R R,k B L S,k G O J,k J Q K,k B L T,k I F K,k D I T,k G T M,k E L L]),
  ([N K Q R,N G K Q,P A B D,P L Q R,N G J O,N I K M,P Q S T,N F L Q,N D L Q],[k A A B,k A A D,k A A E,k A A J,k A A K,k A A M,k A A O,k B I S,k E G B,k K A G,k K D Q,k B K F,k D Q K,k E G O,k E K B,k E G E,k B R Q,k B S M,k I T J,k B R R,k B S L,k E I E,k D R B,k B D O,k K E O,k F G J,k I K E,k D G M,k J E F,k I M D,k E D O,k J M L,k E J J,k I T G,k D L J,k D S R,k J I A,k F E R,k D F M]), ([N D I K,P E G O,P K Q R,P L S T,P D E K],[k A A G,k A A K,k A A L,k A A O,k A J Q,k A J R,k B S S,k E G O,k B S T,k B J K,k I D R,k I D T,k J D I,k F F I]),
  ([P I J M,N D L S,P F I R,N E F I,N D L Q,P I M Q,N B D F,N G J M,N F L R,P J M R],[k A A K,k A A O,k B B T,k I M S,k E K B,k D G O,k J B F,k G Q Q,k G T R,k E F G,k D R K,k J E B]), ([P D E I,N G I M,P M O S,N B D F,N E F I,N D L Q,P I M Q,N G J M,N F L R,P J M R,P Q S T,P E G M,P G M R,P L S T,P A B D,P E F K,P F K L,N F L Q,P E G O],[k A A A,k A A B,k A A G,k A A K,k A A O,k A I M,k G Q A,k K A G,k I F G,k A O R,k B J M,k F F E,k B S S,k A I R,k G O J,k B S M,k B J L,k I F Q,k B S E,k A J R,k E F J,k E L F,k J R B,k G B S,k E M A,k K E S,k D I R,k D R D,k D T Q,k I A F,k F G O,k J E R,k D G R,k E A B,k I J S]),
  ([N M R S,P G J K,P A B D,P F J R,N F L Q,P L Q R,N G J O,P F G O,N I K M,N E F I,N D L Q,P Q S T,P E G M,P E F K,P E G O],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k B A E,k K D Q,k A R I,k B R O,k B S J,k D F F,k D Q G,k B T B,k E G L,k E G O,k E I J,k E J J,k E K B,k F G J,k I G S,k I B D,k B R M,k B R S,k B S K,k A I R,k G O J,k B T A,k D G L,k E O M,k F E D,k B R R,k B L M,k B O F,k B S B,k I M D,k I M J,k I M M,k I M Q,k F F Q,k E G I,k K E T,k D B L,k D B M,k I E L,k I E M,k E D O,k J M S,k E E K,k I J T,k G D J,k J E R,k D G S,k E M A,k G T S]), ([P G J K,N E F I,N F L Q,P A B D,P F G O,P L Q R,N G J O,N I K M,P Q S T,P F J R,N D L Q,P E G M,P E F K,P E G O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k K A G,k K D Q,k A R I,k K F A,k B T D,k D F F,k B S S,k B S M,k E J Q,k I B D,k B S F,k G O J,k B S L,k F D S,k B S E,k J M L,k J O B,k B E M,k D R D,k E E K,k F G O,k I J S,k D G R]),
  ([N D E G,P K R S,P A B D,N D L Q,P Q S T,N I K M,N F L Q,N G J O,P L Q R,P K Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k K A G,k K D Q,k B Q T,k B J M,k F M Q,k B K F,k B R O,k B T D,k F O A,k D F K,k D F L,k D F M,k A I G,k D F E,k B T B,k E G O,k E K B,k B S M,k D I F,k B R E,k B J L,k J F J,k B R M,k J G J,k F K I,k J L A,k D G J,k D G L,k B T A,k B S L,k E I A,k E I E,k A I S,k B R D,k B R R,k F M R,k B J K,k B S D,k B I Q,k B D O,k F F T,k I M A,k I D D,k I J G,k I K K,k F E D,k F E F,k F D M,k E G I,k I O S,k I R A,k I F J,k D I B,k I B S,k A I O,k E O M,k K E R,k F J Q,k I D R,k I I K,k F D G,k I F I,k K F B,k B E G,k B G E,k B G R,k J R R,k B F G,k B F M,k E F I,k E F S,k E F K,k E G L,k E E L,k E E Q,k K E T,k J R J,k D B L,k J R K]), ([N E F I,N I J M,N G J O,N F L Q,P L Q R,N E G O,P J M Q,N B D F,N I K M],[k A A A,k A A B,k A A D,k D R D,k D R F,k D S B,k F G O,k J R G,k G A G,k D J Q]),
  ([N I J M,N E J M,P D E G,P L S T,P A B D,N G J O,P K Q R,N I K M,N M Q R,N B D F,N D L Q,P K R S,N E G M,N F L Q,P L Q R,P J M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k B J M,k B S S,k A I I,k D Q K,k E G O,k B J L,k B S T,k B J K,k G O S,k K F E,k F D G,k J Q J,k F G J,k J O A,k D G M]), ([N M R S,P K R S,N D L Q,N B D F,P A B D,P L S T,N M Q R,N F L Q,P L Q R,N G J O,P D E G,P K Q R,N I K M,P D E J],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k B S S,k D Q K,k E G L,k E G O,k E J J,k E K B,k B S T,k B J I,k B O F,k B S B,k B J K,k G O R,k G Q D,k I K F,k G O S,k K F F,k J A I,k D S R,k F E R,k J R G,k J Q J]),
  ([N G K Q,N D L Q,N G J O,N I K M,P L Q R,P Q S T,P A B D,N F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k K A G,k K D Q,k K E Q,k B E O,k B K F,k B R O,k B T D,k D Q K,k E G O,k B S M,k D I F,k B R M,k B R S,k B R B,k J F S,k J G J,k B S L,k E I E,k B R R,k B R D,k K F D,k B J K,k B D O,k G O S,k A R B,k A R G,k D F R,k D F T,k F F E,k K F G,k J R R,k F G J,k J M A,k D G M,k A R T,k J O A,k A R S]), ([P J M O,N D L Q,P A B D,N I K M,P Q S T,P L Q R,N F L Q,N G J O],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K E I,k B I D,k K F I,k B R O,k B T D,k D F E,k D Q K,k E K B,k B G F,k B R S,k J G J,k D Q L,k B R R,k B S D,k F L Q,k G Q K,k I I O,k I K T,k J E F,k D G L,k D G S,k B J T,k G R I,k I K E,k G Q R,k A K M,k K E O,k D R M,k F I D,k E G E,k G O I,k J D D,k I L S])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N G J K,N D L Q,N I K M,P Q S T,P A B D,P L Q R,N F L Q,N G J O],[k A A G,k A A M,k A A O,k A A Q,k K F I,k K F J,k B G G,k E E R,k B I B,k B G F,k E F G,k D R B,k D Q L,k J F Q,k F L Q,k K E O]), ([N D L Q,P A B D,P L Q R,N F L Q,N G J O,N I K M,P Q S T],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k K A G,k K D Q,k K F I,k K F J,k K F K,k B K F,k B R O,k B T D,k D Q K,k B S M,k E D O,k B G M,k B R S,k F B O,k F G J,k I K E,k B S L,k E I E,k B A F,k F L M,k B R R,k A E J,k D G M,k B D O,k B A K,k B M M,k D I K,k J M L,k E J B,k E J J,k B O D,k G R D,k D L J,k D S R,k J I A,k F E R,k D F M]),
  ([P G J K,P A B D,N F L Q,N G J O,N I K M,P L Q R,P Q S T],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k K A G,k K B L,k K D Q,k K F L,k B K F,k B R O,k B T D,k D Q K,k E K B,k B S M,k E L R,k E Q T,k B R M,k B R S,k J G J,k E R T,k F G J,k B S L,k E I E,k G D J,k F S R,k B R R,k B S D,k D G M,k B D O,k D B E,k J M S,k A B O,k J A I,k J M L,k E M T,k D E S,k E J J,k I M M]), ([N F I K,P F I L,N A D L,N I K M,N B D L,P K R S],[k A A M,k D R F,k J Q Q,k F S J,k D D J]),
  ([N M R S,N E I J,P L S T,P A B D,N F L Q,N E L Q,N A D L,N A D F,N B D F,P D F I,P L Q R,N G J O,N I K M,N B D L,P I J S,N J M O,N G J K,N M Q R],[k A A A,k A A E,k A A K,k A A L,k A A M,k A A O,k A A Q,k B I B,k B E I,k E G L,k E G O,k E J J,k B G G,k D S O,k E E R,k D R B,k E D R,k B J I,k B O F,k E F G,k I I Q,k J F Q,k K F O,k F I A,k J R E,k J R G,k D A Q,k I F T,k G D B]), ([P F I K,P I R S,P L S T,P A B D,N B D F,N F L Q,P J M Q,N E L Q,P J R S,N A D L,N A D F,N E I J,P K R S,P D F I,P L Q R,P E G J,N G J O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k J R E,k F I A,k J R G,k B A S,k B J M,k D F E,k E G O,k D A K,k B J L,k F D M,k I F T,k F B B,k I F J,k I F I,k J R J]),
  ([P I J M,P A B D,N I K M,N F L Q,P L Q R,N G J O,P Q S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K D Q,k K F L,k K F M,k B J M,k B R O,k B T D,k D F E,k E K B,k B S M,k D I F,k A M M,k E L R,k E Q T,k B E G,k B G G,k D S O,k E E R,k B J L,k B R S,k J G J,k B S L,k A I S,k A M O,k G D K,k A D F,k B F J,k E F J,k E F L,k B R R,k B S D,k F F T,k A D I,k E E M,k I K M,k B K D,k J A I,k I E T,k D B S,k B I B,k E F G,k K F Q,k D R B,k J F Q,k B L O,k B O G,k K F R,k D R F,k J Q Q,k K F O,k D D J,k D J G,k J L A,k I I Q,k I I S,k F O R,k D T K,k D R Q,k D A O,k F Q B,k G E I,k F S I]), ([P K R S,N E G O,N B I K,N I K M,N M Q R,N A D I,P E F I,N A D L,N B D L,N F I K,P L S T,N G J K],[k A A L,k A A M,k J Q Q,k K F O,k J Q I,k D J G,k D R B,k F O R,k I I Q,k D A O,k D T K,k G E I]),
  ([N E G O,N A D L,N B D L,P Q R T,N I K M,N M Q R,N A D I,P L S T,N G J K,N I J M,N G J O,N F L Q,P L Q R,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A J,k A A L,k A A M,k A A Q,k E G Q,k B E I,k G D K,k B E M,k D O G,k D F M,k D S O,k K F E,k E D R,k D B F,k B F I,k A J E,k J R G,k F S I,k D Q L,k F F E,k K F T,k D J S,k K E L,k I I O,k A Q D,k G B R,k A Q B,k D A K,k F S D]), ([N F I K,N A D L,P E I L,N I J M,N B D L,P F I L,N I K M,N B D F],[k A A A,k A A B,k A A J,k A A M,k D M Q,k D R F,k D F E,k G B R,k A I J,k D A K,k F F E,k F S D,k D J S]),
  ([P A B D,N G J O,N I K M,N F L Q,P L Q R,P Q S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K D Q,k K F L,k K F M,k K F S,k B J M,k F M Q,k B R O,k B T D,k D F E,k E G O,k E K B,k B S M,k D I F,k A M M,k E L R,k E Q T,k E E R,k E D O,k B J L,k B R S,k J G J,k B S L,k A M O,k A D F,k B R R,k B J K,k B S D,k A D I,k I K T,k I L A,k K G A,k D D B,k I D T,k J L A,k I I R,k I J I,k K G B,k B A S,k F D G,k F D M,k D R D,k D D M,k I K L,k F S K,k E F D,k I B S,k F I L]), ([P F I K,P D E G,P L Q R,P B F I,N F L Q,N B D F,P E G J,P J M Q,N G J O],[k A A A,k A A B,k A A G,k A A K,k A A O,k J R G,k B J M,k B S S,k E G O,k B J L,k B S T,k G D F,k B J K,k F A S,k G O S]),
  ([P F G O,P B E F,P L Q R,P E F I,P D F G],[k A A G,k A A K,k A A L,k A A O,k B S S,k E G O,k B S T,k B J K,k G Q M,k I I R,k F A S,k G B R]), ([N G J O,N I K M,P L Q R,N F L Q,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K D Q,k K G D,k B R O,k B T D,k D Q K,k E B J,k B S M,k A A R,k A B B,k B T F,k B T M,k B T O,k B T Q,k B T R,k B R S,k J G J,k B S L,k D A K,k F G J,k F G O,k B R R,k A S T,k B G G,k D S O,k D B B,k G M I,k E F I,k K G E,k D R F,k K G F,k D D J,k F O G,k A F E,k F A S,k G Q S,k K E K]),
  ([N I K M,P L Q R,N F L Q,P Q S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K A G,k K E I,k K G G,k B J M,k B R O,k B T D,k D F E,k D Q G,k E J L,k B S M,k D I F,k J S G,k B J L,k B R S,k J G J,k B S L,k A I S,k B R R,k B O K,k J B B,k F F T,k I K G,k I R T,k I K B,k I E Q,k D G I,k D J F,k B F I,k F G B,k D Q L,k D S E,k K E J,k G Q K,k E Q T,k F A S,k F S L,k G B T,k D D R,k D A L,k I D A,k F S B]), ([P A B E,N A D L,P K M Q,N F L Q,N K M O,P B E F],[k A A B,k A A Q,k F S B,k E A E,k I D I,k A S I,k D K E,k A S G,k F S E])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N A B E,N B D L,P D F G,N G I M,P G I L,P M O T,N B E J,N E G J],[k A A D,k A A K,k A A M,k A A O,k D A R,k D A L,k D Q G,k E J L,k G B T,k D S L,k I F M,k J E B,k F G I]), ([N B D L,P D F G,N K M O,P K M Q,P D F I,P G K Q,P L Q R,N F L Q,P B E F,N G I M,N E G J],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k B S S,k A O E,k D Q G,k E J L,k B M A,k D E T,k D S O,k E A E,k E I O,k B S T,k A K E,k D R O,k F R I,k F G J,k G D D,k I B A,k B O K,k B D D,k D Q K,k K B G,k G B S,k I R T,k G B R,k D R R,k E L B,k E O T,k K G K,k K G J,k E Q T,k G F B,k G Q I,k D L O,k I S T,k J S T,k F I F,k I B O]),
  ([N F G O,N K M O,P K M Q,P L S T,N B D F,P L Q R,P D F I,N F L Q,N G I M,N G I K,N M Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k J L A,k B Q B,k D G M,k F M T,k D J G,k D Q G,k E J L,k E E R,k E I O,k D F M,k J F F,k A K E,k F G J,k F E R,k B O K,k D Q K,k I R T,k I T K,k K E J,k E O T,k K G L,k F A S,k G O Q,k G Q L,k A O I,k D T F,k D R B,k D R R,k I T S,k G Q T,k B T S,k E L B,k E M A,k J S T,k G T Q,k I F F]), ([N D L Q,P L Q R,N F L Q,P Q S T],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K E I,k K G I,k B R O,k B T D,k D F E,k D Q G,k E G O,k E J L,k E K B,k B S M,k E I S,k B J O,k B R S,k J G J,k B S L,k B S O,k E I R,k F K S,k B R R,k B J K,k B O K,k B S D,k J B O,k B K Q,k I K Q,k J A I,k J A J,k I K B,k D G Q,k E A E,k E E R,k E I O,k K G M,k G Q M,k I I R,k B T O,k D G I,k F I D,k I K G,k J D I,k I M D,k G O J,k D R R,k J O D,k K B K,k D L J]),
  ([N D F G,N A D L,N K M O,N B G J,P K M Q,N F L Q,N B D F],[k A A B,k A A G,k A A K,k A A O,k A A Q,k D G I,k D G J,k B S S,k E J L,k B M A,k I K I,k B S T,k D L I,k D L O,k B O K,k B G B,k I K G,k F S G,k D B E]), ([P L Q R,N F L Q,P Q S T],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K E I,k K G I,k K G O,k B R O,k B T D,k D F E,k D Q G,k E G O,k E J L,k E K B,k B S M,k E I S,k D I F,k E Q T,k F A S,k B R S,k J G J,k B S L,k B S O,k E I R,k F K S,k A D F,k B R R,k B J K,k B S D,k J B O,k B K Q,k I K Q,k J A J,k I K B,k D B T,k E E R,k K G M,k G D J,k I I R,k K G Q,k F I D,k A I F,k F G J,k J D I,k F E R,k B A E,k D J F,k I T I,k K G L]),
  ([N F L Q,P Q S T],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K A G,k K G R,k B J M,k J A F,k E G O,k E J L,k E J T,k E K B,k B S M,k E D D,k B J L,k I M F,k J A S,k J B A,k J F A,k E I R,k J L A,k D S D,k J S G,k E E R,k D F M,k D Q K,k F E K,k F E R,k F G J,k E D S,k D D Q,k D G M,k I K Q,k J L F,k D M R,k E K G]), ([P Q S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k K A G,k K B Q,k K G S,k B J M,k J A F,k E G O,k E J L,k E J T,k E K B,k E I S,k A G Q,k F D A,k F D B,k B J L,k A G M,k B L K,k J A S,k J F A,k J B L,k J B E,k D L D,k D S D,k E D S,k B M E,k F E K,k G A Q,k G D I,k E D O,k B T F,k D F M,k A F I,k J A R,k E M E,k E J J,k I A Q,k J F D,k I G J]),
  ([P D F L,N E G J,P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K G T,k F I T,k D F E,k E J L,k E I G,k E A A,k J A S,k E Q J,k F E A,k D S D,k J S G,k A O T,k D D Q,k D R E,k F O O,k F G O]), ([P I M O,P B D F,P A B D,P E I Q,P F L Q,P L Q R,P M O T,N I Q R],[k A A A,k A A B,k A A G,k A A J,k K G T,k J D T,k F K D,k J E A,k I R K,k I B E,k E L A,k D F O,k G T G]),
  ([N K M O,P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k B S S,k D F E,k D Q G,k E J L,k D L S,k E A E,k E E R,k E I O,k E I G,k E G M,k E I K,k E J K,k G B L,k I B A,k B E B,k F E A,k B E A,k I B D,k I B E,k D F J,k K I A,k D F O,k G B Q,k G I A,k B T I,k D F T,k E K T,k G M S,k G O A,k A R G,k A S A,k I R T,k J A S,k G G R,k E S I,k F L R,k I R F,k I D M,k I D O,k E K S,k F L G,k A J M,k G K D,k I G E,k F S S,k I S I,k K I B,k D I G,k D S L,k G J D,k G O B,k F M L,k J B B]), ([P A B D,N E G I,N A F L,P K M O,N G L Q,N D F L,P G K L,N E I K,N E F Q],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k K G T,k D S B,k D T S,k B S S,k D Q G,k E J S,k E K A,k B Q A,k J A I,k J A J,k D S E,k F K Q,k F T G,k G I B,k J F E,k F Q O,k D I G,k K A Q,k D J B,k F S S,k E J G,k G M D]),
  ([P G J O,P K M O,N B F L,N D F L,N A F L,N G L Q,N E I K,N E F Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k K G T,k G I E,k D T S,k B S S,k J A F,k D Q G,k E B I,k E J K,k E K A,k I E I,k I R T,k I S G,k I E J,k J A J,k D F J,k G G R,k D S B,k D S E,k K I E,k J A I,k B T I,k B T M,k D A E,k G I A,k G D L,k A S J,k G M F,k E A L,k F L A,k J F O]), ([N E G I,N A B D,P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K I D,k B J M,k A Q Q,k D S B,k D S D,k D S K,k B T E,k B T G,k B T I,k B T J,k B T K,k B S S,k D Q G,k E J L,k E K B,k E I G,k B J L,k D S O,k K I A,k E K A,k A T J,k J A S,k F F M,k F E A,k G G T,k G I A,k J A I,k J A J,k E S I,k F D A,k F F T,k F L R,k A S J,k A Q K,k E A L,k K I F,k J O G]),
  ([N A B D,P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K I D,k K I G,k B J M,k A A R,k B T E,k B T F,k B T G,k B T I,k B T K,k B T M,k B S S,k B B R,k J A F,k D Q G,k E K B,k E I G,k B J L,k F F E,k E B I,k E K A,k B B S,k J F A,k F E A,k D A Q,k J A J,k A T F,k E S I,k F D A,k F F T,k F I T,k A Q D,k F L R,k A D T,k G D Q,k A Q K,k G G R,k G I A,k G I E,k D R F,k K I F,k I S B,k D A E,k G D L,k G J J,k G M F,k D D S,k D T J,k F M I,k J F O,k J O G,k E A J,k D S O,k F M A,k F Q M]), ([P D E G,P M O T,N B F L,N A F L,P D E I,P K M O,P A B D,N B D G,N D F L,N D F I,P D G J,P E G I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k K G T,k A J I,k G G R,k G I D,k G I E,k B S S,k J F O,k G I A,k D S O,k E E S,k E G M,k E K A,k D K B,k G G G,k I S B,k J A J,k F L T,k F M A,k D I Q,k J F E,k I E E,k J T L])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P M O T,P E G I,P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K G T,k K I D,k K I I,k B J M,k B S S,k B B R,k J A F,k D F E,k D Q G,k E G O,k E K B,k E I G,k J F O,k B J L,k E G M,k E K A,k B B S,k J F A,k F E A,k J A J,k A T F,k B D T,k E S I,k F D A,k F I T,k A Q D,k I B B,k I B E,k F L R,k B D S,k A D T,k A L E,k D R F,k D O J,k D F O,k F E I,k F O S,k G G T,k I E J,k D K A,k K I F,k D G A,k D I K,k K I J,k D F M,k I D R,k I D T,k F M I,k G B M,k I G K,k J F M,k G T I,k I R K,k E L A]), ([P E G I,P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K G T,k K I D,k K I I,k K I K,k B J M,k B S S,k B B R,k J A F,k D F E,k D Q G,k E K B,k E I G,k B J L,k E K A,k B B S,k J F A,k F E A,k J A J,k A T F,k B D T,k E S I,k F D A,k F I T,k I B B,k I B E,k F L R,k B D S,k A D T,k F T I,k G I E,k D O J,k D F O,k I S M,k F E I,k F O S,k G G T,k K I F,k D I K,k G I D,k B G E,k E F G,k J A I,k D I R,k F T K,k F S T,k D J E,k G M M]),
  ([P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k K I D,k K I I,k K I L,k B J M,k J A F,k D Q G,k E K B,k A Q Q,k D D O,k D S K,k B J L,k J F A,k A Q O,k K I A,k A D L,k A T J,k B F D,k B D T,k E S I,k D F O,k F L R,k B D S,k G G T,k E R I,k K I E]), ([N D F L,N E G I,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k K G T,k K I M,k B J M,k A Q Q,k D S K,k B S S,k D F E,k D Q G,k D O F,k B J L,k D S O,k E J K,k E K A,k G L K,k A Q L,k D G E,k A I T,k I D G,k D F T,k G I A,k E A E,k E A F,k J A J,k J E T,k D S E,k K A O,k F K Q,k J F E]),
  ([P L S T,N I K M,P G J K,P A B D,P I J M,P D F L,N M Q R,N E G O,P G J M,P G I K,N F K M,P D E K,P F K L,P I J O],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k K G T,k K I M,k B G D,k B S S,k D Q G,k E J L,k B G B,k E I K,k E J K,k E K A,k J A S,k B F A,k B K E,k J A I,k F L F,k J S L,k J D D,k I K F,k I K G,k B O D,k J M A,k E J J]), ([P K M O,N E G I,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K I M,k K I O,k B J M,k A Q Q,k D S B,k D S D,k B S S,k A O D,k D Q G,k E J L,k B J L,k A Q O,k D S O,k E I K,k E J S,k E K A,k D R J,k D F O,k I K D,k B Q A,k I L A,k J A I,k J A J,k B B B,k A R D,k I B K,k D S R,k D S E,k D G A,k F G B,k F K Q,k I K A,k J F E,k J A M,k K I Q,k J F K,k J F L,k E A L,k E J G,k I D L,k I K F,k F L G,k D G I,k E A D,k E K K,k E K Q,k G L D,k I R A]),
  ([N I K M,N E G I,N K M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k K G T,k K I M,k D S E,k B K L,k B J M,k D S D,k B S S,k D Q G,k E J L,k B K J,k B J L,k E J K,k D S L,k F K Q,k J A A,k I K B,k J F E,k J B B]), ([P B D F,P I M O,P M O T,P G I L,P D F L,P D E I,N F G K,P A B D,P E J K,N F G J],[k A A D,k A A M,k A A O,k E K Q,k D Q G,k D Q K,k J E B,k E K D,k I O L,k J S R,k J D Q]),
  ([N M Q R,N E G I,P A B D],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K I M,k K I O,k K I R,k A Q Q,k D J M,k D S D,k D S K,k B S S,k A O D,k D Q G,k E J L,k E I Q,k E A E,k E D F,k E I O,k K I S,k A Q O,k A F J,k E J K,k J A S,k J B B,k F K R,k I K Q,k D F O,k I K O,k I K B,k A Q R,k A O S,k D S L,k D T F,k D R R,k J E A,k I K I,k A T R,k K I T,k D G I,k D G O,k E O T,k F G G,k A K E,k I D M,k E L B,k J T A]), ([N F G J,P G I M,P M Q R,P G I L,P B E G,P I K M,N B D F,P I J O,P A B D,P D F L],[k A A D,k A A G,k A A K,k A A M,k K G T,k D G I,k B S S,k D Q G,k E J K,k F G D,k G K L,k J A B,k F K A]),
  ([P G K Q,N E J O,P E J K,P B E G,N D F G,P L S T,P A B D,P D F L,P D G K,P K Q S,P F G K],[k A A B,k I A E,k I O R,k E M A,k E Q K,k G D D,k F O F,k D A R]), ([P I K O,N G K Q,N E G I,N I L S],[k A A D,k A A G,k A A K,k A A M,k A A O,k K G T,k B S S,k D Q G,k E J T,k E I K,k F K T,k B K S,k A Q R,k J D I,k D T I]),
  ([P L S T,N B D F,N E G I,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k K G T,k K I M,k K I O,k K I R,k K J A,k F M T,k D J M,k D S D,k D S K,k B S S,k A O D,k D Q G,k E A E,k E D F,k E E R,k K I S,k J F E,k E I K,k E J K,k E J S,k F L F,k B M I,k I K D,k I K O,k J D J,k E J A,k A R D,k D G O,k D S M,k A K E,k K J B,k E L B,k A T R,k F G J,k I K G,k I K J,k A R G,k D I M,k K J D,k K J E,k D R G,k F G S,k G K O,k E I S,k F K A,k J J I]), ([P G I K,P D F L,P I J O,P I K M],[k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k K I M,k D Q G,k E J L,k F K S,k I I B,k I K A,k E I S,k J A M,k F I S,k J F B]),
  ([P F L M,N E G I,P A B D],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k K G T,k K I M,k K I O,k K I R,k K J A,k A Q Q,k D J M,k D S D,k D S K,k B S S,k A O D,k D Q G,k B M A,k B D O,k E K L,k E A E,k E E R,k K I S,k J K E,k E I K,k E J K,k E J S,k D R J,k K J F,k K J G,k F G J,k I K D,k I K G,k I K O,k J A B,k D S F,k A R D,k D S T,k D G O,k F L D,k I K R,k A R G,k J D M,k E Q B,k E J E,k I A L,k F O F,k E M D,k D A R,k G E L,k G B I]), ([N B D F,N D F G,P A B D,N E G I],[k A A D,k A A G,k A A I,k A A K,k A A Q,k K G T,k K I M,k D G G,k D G I,k D G K,k D G M,k K I O,k K I R,k K J A,k K J F,k K J I,k A Q Q,k D J M,k D S D,k D S K,k B S S,k A K I,k E A E,k E E R,k K I S,k A T G,k E G M,k E I K,k E J K,k A M A,k I K E,k I I B,k I J L,k I K D,k I K G,k I K O,k D S G,k J G F,k A R D,k D S T,k D G O,k E I T,k A R G,k J D M,k F J Q,k E L I,k E Q D,k G B E,k F O F,k D A R])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P B D F,N E G I,P A B D],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K I M,k K I O,k K I R,k K J A,k K J I,k B S S,k A O D,k D Q G,k E J L,k E K Q,k E A E,k K I S,k B S K,k E J S,k D R J,k I I B,k B S J,k E K G,k D S F,k D S J,k J T S,k I K R,k B L E,k G G K,k I O M,k D F T,k I F M]), ([N E G I,P A B D],[k A A B,k A A D,k A A G,k A A I,k A A M,k A A Q,k K I O,k K I R,k K J A,k K J K,k D J M,k D S D,k D S K,k D Q G,k E E R,k K I S,k K J J,k F G E,k F G J,k J D J,k K J B,k D S M]),
  ([N G I L,P M Q R,P D F G,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k A A Q,k K G T,k B J M,k B S S,k B J L,k E G M,k E J K,k E K A,k I R T,k I S B,k D Q K,k D R B,k A K G,k F G J,k G J S,k G J T,k E E R,k E E S,k E E T,k J A J,k F J T,k J F E,k B Q G,k G J L,k E L O,k F I G,k F J K,k F J R,k E Q Q,k G E D,k D K Q,k I J G,k F Q F,k D B A]), ([P M Q R,P D F G,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K G T,k K J L,k K J M,k B S S,k A I G,k E I L,k E J K,k F E L,k F E M,k F E Q,k J B R,k J D J,k J F E,k E E S,k F G J,k D Q K,k B E Q,k I S D,k J A B,k G K J,k F K A]),
  ([N K M O,P L S T,P L Q R,P D F G,N B D F,N G I M,N M Q R,P B E F,P G K Q,N E G J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k K G T,k K I M,k B J M,k B S S,k D Q G,k E I Q,k B J L,k E G M,k A K F,k F G B,k K G L,k K G M,k F A S,k G Q M]), ([P F G K,P E J K,P E G I,P G I L,P B E F,N E G J,P L Q R,P D F G,P G K Q],[k A A G,k K G T,k K I M,k F G M,k G Q K,k E J A,k E Q T,k F A S,k I D E,k G B T,k F S B,k D A L]),
  ([N K M O,P G M Q,P D F G,N I L S,P L Q R,N B D F,N G I M,N M Q R,P B E F,P G K Q,N E G J],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k K I M,k K J Q,k D Q G,k E I L,k E I O,k E I Q,k A K F,k F G F,k J D Q,k K G L,k B F T,k F A S,k D R B,k G Q L]), ([N F G J,P G I L,P E G I,P L Q R,P D F G,N B D F,N G I M,N M Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K G T,k A Q T,k B J M,k B S S,k A I G,k A O G,k D J F,k D Q J,k D Q K,k E J L,k F K J,k B J L,k E J K,k E K A,k A J O,k F E M,k A O F,k I T K,k F E K,k I S L,k F F T,k I R O,k J D I,k I T I,k K J S,k I F E,k I S M,k D Q L,k F G M,k K J R,k J F O,k A S J,k E A L]),
  ([P G K Q,N B D L,P F I L,P B E I,P E I L,N G J M,P L Q R,P K M O,P D F G,P F G K],[k A A A,k A A G,k A A K,k A A L,k A A M,k K G T,k K I M,k F G M,k G Q K,k B S S,k E J A,k J F O,k E Q T,k E K A,k I K L,k E F G,k F S D,k J A I,k D A K,k D R D,k G B R]), ([N D L Q,P J M Q,N I L S,P D F G,P I J O,P F G J],[k A A G,k A A K,k A A M,k A A O,k K G T,k G Q J,k B S S,k E K B,k E I K,k E J K,k B K E,k G R K,k J D D,k I T D,k D R B,k G J I,k G Q L,k J D A,k E G K]),
  ([N G K Q,P J M Q,P A B D,N B D F,N E L Q,N A D L,N A D F,N E I J,P D F I,P L Q R,N G J O,N G J K,N B D L,P F I L,N J Q R,N I L S,N G I K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k K G T,k K I M,k B G O,k B F L,k J B R,k B S S,k D S O,k E E R,k E G D,k B I K,k E F Q,k E E O,k E K A,k B R A,k J B S,k E F S,k B L R,k J A J,k E F D,k K F O,k J F L,k K F R]), ([P G I L,N E L Q,P A B D,N B D F,P D F G,P I J O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K J L,k K J O,k B J M,k B S S,k A I G,k D Q G,k E J L,k A Q T,k I A T,k B J L,k E I K,k E J K,k E J S,k E K A,k F E M,k A K F,k E O T,k J A S,k J B B,k A Q S,k A T G,k F E K,k B K E,k I F A,k J A G,k F E O,k J D D,k K J T,k F G J,k F G K,k B G G,k E E R,k B G J,k E F I,k D Q M,k K K B,k E L R,k E Q T,k K K D,k F G M,k K K A,k J F O,k D J S,k E F G,k J A I]),
  ([P G K Q,N G J M,P L Q R,P K M O,P D F G,P F G K,N E I J,N G M O,P K M Q],[k A A G,k A A L,k K G T,k F G M,k G Q K,k B I O,k I I O,k J F O,k F A S,k B J B,k D T J,k E F G,k I D S,k J A I,k K K A,k D J S]), ([P F I K,N E I K,P L Q R,N B D F,P E G J,P J M Q,N G J O,P D F I,P K Q S],[k A A G,k A A K,k K G T,k K I M,k F G T,k B S S,k J R G,k E G M,k I D R]),
  ([N F I K,N A D I,P E G J,N B D I,P J M Q,N M Q R,P F G M,N A D L,N I K M,N B D L,P K R S],[k A A A,k A A B,k A A L,k A A M,k K G T,k D R F,k J Q Q,k K F O,k G D K,k D J G,k J L A,k I I Q,k F O R,k D T K,k E G K,k D A O,k G A K,k G E G,k F J M]), ([N A D L,N B D L,N E I J,P L Q R,N B D F,P E G J,P J M Q,N G J O,P D F I,P K Q S,N B D I,N M Q R,P F G M,N I K M,P D I L,P D F L],[k A A A,k A A B,k A A G,k K I M,k A D I,k A D F,k B J M,k B R A,k B J L,k K K I,k J R E,k K K G,k D A Q,k G D B])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N D L Q,N B D I,P D F J,P J M Q,P I J O,P D F G],[k A A G,k A A K,k A A L,k A A M,k K G T,k G Q S,k B S S,k E G M,k E J K,k E K A,k G Q M,k G R K,k D J G,k D I R,k G A J,k J A I,k D R Q]), ([P I J O,P D F G,P D F L,N B D F,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K J L,k K J O,k B J M,k B S S,k A I G,k D F E,k D Q G,k E J L,k E I Q,k E J M,k B J L,k E J K,k E K A,k A J G,k A I S,k A K F,k J A S,k B L I,k F F E,k F F T,k K K E,k I R T,k I S A,k I S B,k D Q K,k D Q L,k D R B,k A K G,k F G J,k G J R,k B G E,k D S O,k E E R,k E F I,k J A J,k K K F,k G J L,k E G D,k E L F,k K K K,k E L R,k E Q T,k K K J]),
  ([P K Q S,P D I J,N G J K,N E I J,N B D F,N G J O,P D F I,N A D L,N B D I,N M Q R,N B D L,P D I L,P D F L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A M I,k F J J,k B R A,k E K B,k B G G,k D S O,k E E R,k F J L,k E F I,k F J O,k J F A,k I T B,k K K J,k D R B]), ([P D L Q,P D F G,N B D F,P D F L,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K J L,k K J O,k K K L,k A M M,k J A F,k A I G,k D Q G,k E K B,k E I G,k B E R,k B J Q,k J S G,k A M O,k A J G,k A K F,k E L S,k B F K,k D Q K,k F F E,k F G O,k A F E,k D Q M,k F G J,k D J T,k D R E,k D I S,k B G G,k E E R,k J F A,k E Q T,k K K M,k E G D,k I I O,k A Q D,k K K A,k A Q B]),
  ([P G M O,N G K Q,N G J K],[k A A A,k A A G,k A A K,k A A O,k K G T,k B S S,k E K B,k E K A,k I T J,k I S F,k F O A]), ([P D F G,N B D F,P A B D,P D F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k K G T,k K J O,k K K L,k K K O,k B J M,k B S S,k A I G,k D Q G,k E J M,k B E R,k B J Q,k J S G,k B J L,k E G M,k A K F,k A O A,k B F K,k D Q K,k G O S,k G Q M,k F G O,k D Q M,k F G J,k G K M,k D J G,k D R E,k G Q K,k D S O,k E E R,k E F I,k K K Q,k B K K,k D R B,k G J L,k G J S,k G Q L,k E L F,k E L M,k D T K,k D I S,k J Q L,k E Q O,k D A O,k F O R]),
  ([P D I J,N F I J,P A B D,N D L Q,P K R S,P D I K,N G J Q,N G J K,P F G O,P J M Q],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A M,k K G T,k G R J,k B E I,k G R I,k B S S,k D F E,k D R D,k E D R,k E F D,k E G M,k F D G,k F J Q,k I I K]), ([N J K Q,P M O T,P A B D,P J M Q,N E L Q,P I R S,P J R S,N B D F,N G J O,P D F I,P K Q S,P F G O,P D I K,N G J K],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K I M,k A K Q,k D S Q,k E F D,k B E I,k B M D,k F G O,k B S S,k D F E,k E G O,k E E R,k F I L,k F J Q,k E D R,k E G M,k I M F,k I I K,k I J G,k I J I,k F D G,k F G Q,k J R G,k K K G,k F D M,k D J I,k J F K,k I B S,k I F I,k I F J,k E M G,k J R J]),
  ([P D F I,N D L Q,P A B D,P J M Q,N E L Q,P I R S,N B D F,N G J O,P F G O,N G J K,N B D I,P K Q S,N G J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k K G T,k B I F,k F G O,k B R A,k B S S,k D F E,k E E R,k E F R,k E G M,k E K A,k B O O,k I I F,k I I R,k J A J,k D I T,k K K S,k D I R,k J A I,k E F G,k K K T,k B J S,k J B S,k F G T,k F D K,k D R F]), ([N D F I,P D I K,P A B D,P J M Q,N E L Q,P I R S,P J R S,P F K L,N B D F,N G I M,N G J K,P L Q R,N G J O,P I M Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k K G T,k K I M,k D G O,k D G Q,k D G R,k B S S,k D F E,k D S O,k E E R,k F L T,k I K L,k I K M,k B A S,k E G M,k E K A,k J R G,k B G Q,k E D O,k F D M,k I K S,k I D D,k E F R,k I K T,k I B Q,k E E K,k D D M,k D G S,k J F K,k F I I,k E R G,k E D Q,k I Q D]),
  ([N B D I,P I R S,P K Q S,N M Q R,P D F L,P A B D,N B D F,N G J K,N G J Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K K R,k D J A,k B S S,k J A F,k D F E,k E K B,k B G G,k D S O,k E E R,k E F R,k D G L,k D G M,k E G M,k E K A,k A I S,k B E K,k E F I,k J F A,k B O O,k B I I,k I J I,k J A J,k E E L,k F F T,k D I T,k K L B,k A I J,k K L A,k F F E,k E L R,k E Q T,k K K J]), ([N G J K,N G K Q,N M Q R,P D F L,N B D F,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k K G T,k K I M,k B G O,k K K Q,k K K R,k B E I,k B S S,k E E R,k E G D,k B E S,k D G M,k E D R,k E G F,k E G M,k E E O,k I L A,k I I R,k B L R,k D I A,k A L D,k K L D,k E L F,k E L I,k A K R,k J B S,k I I K,k E F D,k J D I]),
  ([P B D I,N F I K,N B D F,P A B D,P F G O,P G J K,N G J M,N D L Q,N J K Q,N G K Q,P D I L],[k A A G,k A A J,k A A K,k A A M,k A A O,k K G T,k A F E,k E L I,k B S S,k D F E,k D Q O,k E G O,k E K B,k E G D,k E G M,k A T D,k I I K,k B F L,k J D I,k E E O,k E G B,k I M D,k J E F,k F D Q,k D E S,k D L J,k D S R,k F R A,k G B A,k I A S,k G T T,k E R D,k E M A,k I L Q,k J D R]), ([N B D I,N G J M,P G J K,N D I K],[k A A A,k A A G,k A A K,k A A L,k K G T,k D I T,k G B F,k B S S,k B J O,k D L J,k E K A,k J A I]),
  ([P F I K,P D F I,N D I K],[k A K T,k A K R]), ([P B D I,N F I K,P F G J,P K M Q,N B D F,P A B D,P F G O,P G J K,N G K Q,P D I L,P I Q S],[k K G T,k K I M,k E L I,k E L J,k I K E,k A M L,k K L F,k I I A,k I K F,k J D F,k E J I])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N F I K,N D I K,P K M Q,P G J K,N G K M,P F G J,N B D F,P A B D,P F G O,N G K Q,P D I L,P I Q S],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K G T,k K I M,k K L J,k I G Q,k B S S,k D F E,k D I T,k K L G,k E J K,k E K A,k I K F,k I K G,k J A J,k E J I,k D T F,k J D F,k G B D,k F D K,k D J Q,k I A S]), ([N D I K,P G J K,P K M Q,N B D F,N G K M,P F G J,P A B D,P F G O,N G K Q,P D I L,P D G K],[k K G T,k K I M,k A L T,k B F L,k E E O,k K L K,k I K Q,k K L I,k D I T,k A E Q]),
  ([N D F I,N G I M,N K L S,N E F J,P G J K,N B D F,N G J O,N E F I,P L Q R,P J M Q,N I K M,P E G I],[k A A B,k A A D,k A A G,k A A K,k K G T,k K I M,k D G O,k D G R,k B G K,k G A G,k B S S,k I K M,k D J Q,k E G M,k E K A,k E D O,k K F E,k I B D,k I K S,k B M E,k I K T,k I B Q,k E E K,k D D M,k D G S,k J E Q,k J F K,k F I I,k E R G,k E D Q,k I Q D]), ([N G J M,P F I K,N K L S,P L Q R,P G J K,N B D F,P A B D,N G J O,N E F J,N M Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K I M,k K J L,k B G I,k E F I,k B J M,k B E K,k D F G,k B S S,k D Q J,k E G O,k E I Q,k B J L,k E E L,k E G A,k E G M,k E K A,k I K E,k I K Q,k F D G,k I K R,k E J A,k K L M,k A I J,k F G O,k F G T,k D R D,k J A E,k D E S,k D L J,k D S R,k E F G,k F S R,k G D J,k J R G,k E Q T,k I B M,k G Q Q,k F I F,k D R K,k I G D,k B K J,k J E A,k J F K,k G T O,k E M A]),
  ([P D F I,P G J M,N G J O,P D F L,P L Q R,P A B D,P G J K,N M Q R,P I J M,P M Q S,P Q R T,N K L S,P F I K,P K Q S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k B S I,k F G T,k B J M,k F G O,k E F O,k D F E,k E I Q,k B J L,k B K Q,k F D G,k D R E,k J A M,k J B B,k J F L,k F I E,k J M A,k I B F,k A R I]), ([P F I K,P G J K,P A B D,N B D F,N M Q R,P K Q S,N B D I,P D F L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K I M,k K J L,k K K R,k B A S,k B J M,k B R A,k B S S,k D F E,k E G O,k E I Q,k D G I,k D G J,k D G M,k B J L,k K B I,k E J K,k F D M,k I K Q,k F L I,k I K I,k I M F,k I M G,k K L O,k B I D,k I K F,k E D O,k B O F,k E J G,k E J I,k E J J,k K L Q,k D G O,k D G R,k G A G,k I K O,k D J Q,k D I S,k D L D,k F E R,k I B D,k J M E,k D F M,k F I K,k I B G,k F D Q,k I M D,k J F L,k F E F,k J M G,k I Q L,k D B E,k E E L,k E O B,k B F G]),
  ([P E G O,P D F K,P K M Q,P B G K,N E F K,N G J O,P G J K,P K R S,N B D F,P F K Q,P A B D,P D L S,P Q R T,N F I K,P I Q S],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K I M,k J L A,k A R I,k B G D,k D F I,k D Q K,k E G O,k I A S,k B G B,k I G Q,k I M F,k F D L,k F D K,k I L Q,k J D R,k E M A,k J I A,k G B R,k D B E,k D J L,k F S G,k G Q T,k E Q T]), ([N G K Q,N M Q R,P A B D,N B D F,P D F L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K I M,k K K R,k K L E,k B J M,k B S S,k D F E,k D Q O,k E G O,k E K B,k E I Q,k E G D,k A E L,k A K J,k D G I,k D G M,k B G D,k B J L,k E G M,k E J K,k B I Q,k B R A,k D I O,k K B G,k F L J,k I M F,k B G B,k I K G,k A L D,k K L L,k E L F,k K L R,k A K S,k A T D,k D G Q,k I I K,k B F L,k A I J,k E Q R,k F J Q,k I A G,k E E O,k A D D,k D L Q,k D T I,k E G B,k I M D,k J E F,k F D Q,k K L S,k D B K,k F E R,k D D Q,k D S R,k F S M,k I I A,k E Q T,k G R L]),
  ([P G J K,N E J O,N G K M,N D F G,P G K Q,N G M O,P A B D,P D F L,P D G K,P F G K,P D E G,P F G J],[k A A B,k A A G,k A A K,k K G T,k K I M,k F E R,k F L I,k F J I,k B S S,k I K E,k E A O,k E A J,k E J A,k I K G,k F F A,k D J Q,k A R K,k D T F,k K J D,k D T J,k J F K]), ([N E G O,N M Q R,N B D F,P A B D,P D F L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k K G T,k K I M,k K K R,k K L T,k D F M,k B S S,k D T M,k J A F,k D F E,k E I Q,k A E L,k D G I,k D G J,k D G L,k D G M,k E J K,k E J S,k E K A,k B I L,k B I O,k F L Q,k I I O,k I K I,k I M F,k I K G,k I K J,k I K K,k D I L,k A R G,k A R L,k K M A,k B G E,k D S O,k E E R,k E F D,k E F I,k A S Q,k J A J,k J R G,k D R F,k F D K,k J B S,k J F O,k B J E,k D T J,k B J D,k A R J,k G O R,k D D T,k E Q T,k F S M]),
  ([P D L Q,N I J M,P E I L,N F I K,P F I L,N I K M,N B D F,P L Q R],[k A A G,k E Q T,k F A S,k K G B]), ([N G J K,N F I K,P E I L,N B D F,P F G O,N K Q R],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K I M,k E B S,k E F D,k B S S,k D F E,k E G O,k B G G,k E E R,k B J R,k E G M,k E K A,k I M F,k I I R,k J A J,k D R F,k F D K,k J B S,k J D D,k J F O,k I L T,k E F G,k I K T,k J A I,k D G S,k K M D,k G O I,k G Q R,k D R M]),
  ([N F I K,P E F L,P F G O,P G K Q,P F G K,P E G J,P F G J,P E I L,N B D F],[k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K G T,k K I M,k I I I,k F L Q,k I I O,k D F E,k E G O,k K M E,k I A S,k I K E,k F D K,k E I T,k E J A,k B L D,k I O R,k B L B,k F E F,k F D L,k J D R,k I L Q]), ([P G J K,N M Q R,N B D F,P A B D,P D F L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K I M,k K K R,k K L T,k K M B,k B J M,k B S S,k D F E,k E G O,k E I Q,k A E L,k D G I,k D G J,k D G M,k B J L,k E G M,k E J K,k F L I,k I K E,k A T S,k I M F,k I D D,k I D T,k I K G,k E J A,k F D M,k A R I,k D I K,k K M F,k I K Q,k K L O,k K L R,k G J O,k E L F]),
  ([N M Q R,N B D F,P A B D,P D F L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k K G T,k K I M,k K K R,k K L T,k K M B,k K M G,k B J M,k B S S,k D F E,k D G J,k D G M,k B E G,k B G G,k E E R,k B J L,k E G M,k E K A,k F L Q,k I D T,k E E A,k E F D,k K M E,k I K L,k F D G,k D G O,k D R D,k F G T,k J A I,k J F O,k E F G]), ([P K L S,P F I K,N B D F],[k A A A,k A A B,k B J M,k F L T,k B J L,k D G O,k F G Q])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N L M Q,P E K Q,P K Q S,P A B D,P E F L,N K Q R,P F I K,P F G O],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K I M,k B S S,k D F E,k E G O,k B M A,k B D M,k E G M,k E J S,k I M D,k I J L,k I K R,k F D Q,k A Q I,k F D S,k J J A,k E J E,k F E G,k I R E,k E E A,k G A Q,k G B G,k I A K,k G E K,k E M D]), ([P E G O,N K Q R,N G J O,P F I K,P M Q R,N B D F,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K I M,k J L A,k A R I,k B Q G,k B J M,k B S S,k D F E,k E G O,k B M K,k B Q I,k E E T,k B J L,k E J S,k I G K,k I M D,k I M F,k E J B,k B M I,k I B D,k I K R,k E I T,k E J A,k K M K,k J G F,k F E F,k J I A,k I Q I,k I R D,k D B E,k E E A,k J J A,k E O B]),
  ([N K Q R,P F I K,N B D F,N G J O,P M Q R,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A Q,k K G T,k K M J,k B Q G,k K J L,k K M L,k B J M,k J F E,k E E T,k D F M,k B J L,k B M I,k F E R,k F E K,k E J A,k D J Q,k E E A,k G A G,k F G T]), ([P D E G,P F I K,P M Q R,P F I L,P L M S,P E G I,N B D F,N G J O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k K M J,k B J M,k B S S,k A I I,k J F E,k B J L,k E F M,k E E S,k F D G,k F E K,k F E R,k E D T,k D J Q,k G A G,k F G O,k F I B,k G K O,k D R E,k F K A,k J A B]),
  ([P F I K,N G J O,N B D F,P M Q R,P F G O,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k K G T,k K I M,k K M J,k K J L,k K M M,k B J M,k B S S,k D F E,k J F E,k F M I,k J F B,k B J L,k E F M,k E G M,k E E S,k B B D,k I J J,k K M O,k D F J,k D F M,k I B D,k I D R,k F D S,k I J L,k F K A,k G K G,k I B S,k F I L,k I R A,k A K T,k G A S,k G B A,k E O R,k D G O,k D B E,k I K O,k D J T,k D L D,k F F E,k F O K]), ([P K Q R,P G J K,N G J O,N F I K,N D F G,P D F I,P E J K,P F I L,P A B D,P D I L,P I K R,P I K Q],[k A A G,k A A J,k A A K,k A A M,k B L A,k F J Q,k J D I,k B S S,k D F E,k F I F,k E L I,k E Q D,k E F M,k F D K,k G B E,k I A S,k I B O,k D J Q,k D A R,k F O F]),
  ([P L S T,P B E G,P A B D,P K Q S,N B D F,N K Q R,P I K M,N E J O,N A F G,P E J K,P D F L],[k A A G,k A A K,k A A L,k A A O,k K G T,k K I M,k K J L,k A S L,k K K R,k K M I,k B S S,k E G O,k G A G,k A E L,k D G I,k D G J,k D G M,k E A O,k E B A,k E G M,k I M D,k I K G,k I K J,k I I R,k D I M,k J I I,k K J D,k G B T,k D T I,k E M A,k G A R,k G T T]), ([P E G K,P D L M,P K Q S,P F K Q,P A B D,P B E G,N B D F,P G K L],[k A A B,k A A Q,k G A R,k G D A,k B M A,k I A M,k A F G,k E L Q,k E M D,k E J E]),
  ([P B D L,P D M S,P A B D,P D L M],[k A A E,k A F G,k E L Q,k E M D,k E J Q]), ([N E G J,P E J K,P A B D,P K Q S,N K Q R,N B D F,P G K L,P Q R T,P I K M,N A F G,P D F L,N J Q R],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K G T,k K I M,k K J L,k K K R,k K M I,k D T A,k B S S,k I B A,k E G O,k D S O,k A E L,k D G I,k D G J,k D G M,k E I F,k E J K,k E J S,k K B G,k I M D,k I K G,k I K J,k A R I,k D I K,k D J Q,k D I M,k A R G,k G A G,k K M S,k J G F,k B R F,k G M Q,k K M T,k D T I,k I A O,k K O A,k G B T,k G D D,k E E D,k D A R,k E Q B,k F O F]),
  ([P G J K,N B D F,P A B D,P D F L],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K I M,k K K R,k K M G,k B G D,k B S S,k D F E,k E G O,k A K J,k D G I,k D G M,k B S K,k B G B,k E G M,k E J K,k K B G,k E R T,k F L I,k I K E,k B S J,k I K G,k A L D,k J F E,k E J A,k J T S,k K M Q,k E A F,k F L K,k D G Q,k E B Q,k I I K,k I L J,k K M R,k B M O,k E I T,k K O B,k I A S,k I B D,k F D J,k F D K,k J B J,k J D J,k F D S,k I J E,k I J L,k G K F,k F K A]), ([N B D F,P D F L,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k K G T,k K K R,k K M I,k K O D,k B S S,k D F E,k D G M,k E E S,k E G M,k F O E,k J F E,k I I R,k J B R,k K M J,k F D K,k D R F]),
  ([P E G O,P M Q R,P A B D,P B D F,P D E M,N F L M,N F M Q],[k A A G,k A A K,k K G T,k J L A,k B S S,k E G M,k I D K,k I J L,k A J B,k E S Q,k F T S]), ([P F I K,P D E J,N F L S,P F G J,P D E G,P A B D,P B D F,P M Q R],[k A A A,k A A B,k A A G,k A A Q,k K G T,k K J L,k B A S,k B J M,k B D E,k I Q Q,k B J L,k B D D,k J F E,k F E K,k E K K,k B M I,k E E S,k E D T,k E J A,k F E R,k I Q F,k I Q I,k J E J,k E E A,k D T A,k I R A,k I O O,k G L E,k E A S]),
  ([N D F I,N F I K,P D E J],[k A A G,k A A K,k A A L,k A A Q,k K G T,k D M Q,k G G K,k B S S,k E A E,k E K A,k J A J]), ([P K L S,P B D F,P A B D,N F L S],[k A A A,k A A B,k A A Q,k E S O,k I Q Q,k F Q Q,k D O A])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N I K M,N F I K,P B D F,N K L S,P A B D],[k A A D,k A A E,k A A G,k A A M,k D M Q,k E B Q,k B K F,k D Q G,k J F E,k E K D,k I G T,k J Q F,k B F O,k D M J]), ([N F I K,N F L S,N D L Q,P A B D,P B D F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K I M,k K J L,k A B A,k K O J,k B A T,k A E D,k B S S,k D Q G,k E J L,k K O K,k A B I,k E I K,k E J K,k E K A,k E K D,k I K D,k J A J,k B F Q,k E A E,k E D F,k E E R,k D M K,k E R E,k K B G,k A O Q,k E K G,k D F O,k G G K,k A I K,k J J O,k D F T,k I A S,k I B O,k D F J,k I Q O,k G O M,k I S T]),
  ([P I K M,N F L S,P F I K,P A B D,P B D F,N F L M,N E F O],[k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k K G T,k K I M,k A B A,k B S S,k D Q G,k I K Q,k E M M,k D S A,k E J K,k I I B,k B M I,k E I Q,k A G A,k E J A,k I R D,k I Q I,k B E E,k I R O,k A Q M,k D K G,k D G F,k K O F,k A R G,k D F M,k D F T,k K O G]), ([P M Q R,P B D F,P A B D,N F L M,N I K M,N D F K,N F L S,N E F O],[k A A A,k A A B,k A A G,k A A J,k A A K,k K J K,k K O J,k B J M,k I R D,k B S S,k J F E,k B J L,k D S A,k E D T,k B E E,k F E K,k A Q M,k D F M,k D G F,k K O F]),
  ([N K M O,P I J M,N E F I,N F L S,P K M Q,P E G I,N E L Q,N D F K,N I K M],[k A A G,k A A K,k A A O,k K G T,k K I M,k D O B,k D Q A,k E D S,k E J L,k B D K,k I Q S,k A K Q,k I E O,k I R A,k E J I,k J A M,k I K M,k D M O]), ([P E J M,P D G J,P F I K,N D F K,N M Q R,N F L S,N E L Q,P E G I,N I K M],[k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k K G T,k K I M,k A K T,k E G T,k B S S,k D F E,k E J L,k E J K,k E K A,k G G O,k I F D,k E D O,k K O Q,k I F E,k I L A,k D G A,k G I O,k G I Q,k A I Q,k D F T,k E F G,k E F I,k I B T,k J F O,k I K M,k I R A,k I Q I,k D M O,k J A M]),
  ([N I K Q,N K Q R,P J M R,P I J Q],[k A A D,k A A K,k A A O,k J A L,k B J S,k E K B,k E D O,k J E F]), ([N D E G,N I K M,N F L S,P F I K,N D F K,N M Q R,P E G I,P D E L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K G T,k K I M,k B A S,k B J M,k A E F,k B T F,k D F J,k D F M,k B S S,k D F E,k E G O,k B J L,k D I G,k J L A,k E G M,k E J K,k E K A,k F D M,k I M F,k I D D,k A O F,k I B Q,k F F T,k A I T,k I K G,k I Q R,k K M I,k D I K,k E D Q,k I G I,k A B A,k A F A,k K O R,k E M L,k E L R,k D F S,k I G G,k G L E,k I R A,k K O S,k G R A,k I Q I,k E D S,k E J A,k J F O,k I K L,k E A L,k D K K,k J A I]),
  ([P I K Q,N G I Q,N E G M,N F L S,P K M O,P F I K],[k A A G,k A A K,k A A O,k K G T,k B B M,k I Q I,k E K B,k I Q O,k J F O,k I T A,k D T J]), ([P D F L,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k K G T,k K I M,k K J L,k K O E,k B J M,k B S S,k D F E,k D Q G,k E I G,k A B A,k A F A,k E K L,k E K Q,k G B J,k B J L,k E D L,k E G M,k E K A,k E L S,k G O L,k K O L,k B B D,k E M L,k K O M,k B B B,k A G A,k E K K,k K O O,k K O T,k F E K,k G O M,k G O S,k E D S,k I L A,k G I M,k D T K,k K Q A,k E E A,k I R Q,k I R A,k A R M,k D K J,k D G F,k I O T,k G L F,k E B F]),
  ([P G M Q,P F I K,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k K G T,k K I M,k K J L,k K Q B,k B J M,k B S S,k D F E,k G L O,k B J L,k E J K,k E J S,k E K A,k G L K,k B B D,k I K R,k A Q L,k D G E,k A I T,k I B B,k I D B,k I D G,k I D J,k D O K,k D F L,k D F T,k D G F,k G G R,k G I A,k G L L,k I S B,k E A E,k E B F,k D I Q,k D O T,k I T L,k F O S,k E S B,k E S E,k J F K]), ([P F I K,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k K G T,k K I M,k K J L,k K Q B,k K Q D,k B A S,k B J M,k B S S,k D F E,k D Q G,k D D D,k B D E,k B J L,k E G M,k E J K,k E K A,k G L K,k A A S,k B D D,k B J A,k A Q L,k E M L,k A L J,k D G E,k A G A,k A I T,k I D D,k I D G,k D F M,k D F T,k G G R,k G I A,k I R T,k E A E,k E A F,k D K G,k I L A,k G I M,k D D S,k D T K,k J F E,k E S B,k F L I,k F L T,k D S O,k F Q M]),
  ([P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k K G T,k K I M,k K Q B,k K Q E,k B S S,k D F E,k D I F,k E J K,k E K A,k G L K,k A Q L,k D G E,k A I T,k I D G,k D F T,k G I A,k K O I,k E A E,k E K J,k J A J,k K O K,k E S O,k I O K,k F Q Q,k D O A]), ([P K L S,P K M R,N I K M,P E G I,P B D F,P D F I],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k K G T,k K Q F,k A E O,k B J M,k F D E,k F M T,k J B R,k B K F,k B S S,k E I G,k B T F,k B T M,k B J L,k E T B,k E B I,k E J K,k E K A,k B R M,k F E M,k F A A,k E D B,k G M I,k I R T,k I S B,k G J J,k F A J,k D Q K,k D R B,k G A O,k I I Q,k G K S,k A R O,k D T K,k I L M,k J G F,k D T O]),
  ([N G M Q,N K L S,P B D I,N M Q R,N F I K,N I K M,P K M S],[k A A A,k A A B,k A A E,k A A J,k A A K,k A A M,k A A O,k K G T,k K Q F,k D T K,k E G J,k E T T,k B K F,k E J L,k E G K,k B T F,k I T K,k B Q J,k G J G,k G J J,k G J Q,k D Q K,k F A E,k I I A,k E B S,k E F I,k J F L,k J D A,k F A K]), ([N F I L,P G M Q],[k A A D,k A A G,k A A K,k A A L,k A A M,k K G T,k B S S,k I I Q,k D Q G,k E K A,k D R B,k I S B,k A T G,k A T J])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N G M O,P K M O,N F I K,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k K G T,k K I M,k K Q F,k B I M,k B A T,k I T T,k B S S,k E G G,k J A F,k D R B,k E I G,k B T F,k B T I,k B T M,k D Q M,k B O Q,k E B I,k E G A,k E G F,k B Q F,k J F A,k B R M,k K O I,k A T D,k G L M,k G M I,k B Q A,k J A J,k A E O,k A F A,k E T K,k D R F,k D S E,k E B R,k F A J,k A E T,k F A O,k F A S,k K Q G,k J F E,k K Q I,k G O R,k I I Q,k D D S,k D T J,k E T B,k J F K,k J F Q,k K E G,k K D A,k K B T]), ([P L S T,P L Q R,N D L M,N I K M,N M Q R,P B D F,P G J K,P K M Q],[k A A G,k A A J,k A A K,k K G T,k K I M,k K Q F,k B R O,k B S S,k B T F,k B T M,k D A I,k B R M,k E B I,k F A S,k G L M,k A E T,k E T K,k K E G,k K B T]),
  ([P K M O,P B D F,N F I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K I M,k K Q F,k K Q K,k E B M,k I T T,k A E E,k B S S,k J A F,k D Q G,k E K B,k A A R,k B T F,k B T I,k B T M,k B O Q,k E B I,k E G M,k E I K,k E J S,k E K A,k J F A,k F F D,k K O I,k G L M,k B J A,k I K D,k B Q A,k I K K,k I R M,k I S B,k J A J,k D A M,k A F A,k K Q J,k B F S,k B F T,k D D I,k E S R,k D R F,k F A O,k F A S,k E T B,k B F I,k I S E,k G I G,k A O D,k F R Q,k G O G,k G R G,k J D D,k D M I,k J D J,k F B F,k G O M,k E O J,k D A B,k I T D,k I R Q,k I T A,k G F K,k J D I,k D O O,k I T J,k K Q L,k G G A,k J D Q,k J D R,k E A L,k E I T,k I S J,k I J Q,k D K F]), ([P K M Q,N K M O,P B D F,N I L S,P I K M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K I M,k K Q F,k B Q B,k B Q D,k B K Q,k J D F,k B J O,k D Q G,k E J L,k D E T,k E A E,k E E R,k B T F,k B T I,k B K T,k J D I,k E J I,k J A I,k F R I,k F E R,k I K D,k D S R,k I K F,k I R S,k D Q K,k E S R,k B E Q,k I T I,k G G I,k J A S,k I K I,k F A S,k D T F,k G O Q]),
  ([P G J O,N L S T,N I L S,N J K Q,N G I Q,N G I K],[k A A G,k A A K,k A A O,k K G T,k B S S,k E J L,k E J K,k I S T,k I R O,k J D R,k J D I,k E I T]), ([N L S T,P B D F,N F I K],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K Q F,k K Q M,k B S S,k D Q G,k E B J,k B T F,k B T I,k B T M,k E A E,k E B O,k E D F,k E E R,k E B I,k K O I,k F F L,k I B A,k E T F,k F E R,k B O T,k K B G,k A K L,k E D A,k E T B,k G M E,k G S K,k E E J,k K Q O,k J D D,k J D O,k E S R,k B M I,k D T A,k D T D,k G G I,k G K S,k E J A,k A T D,k B L B,k E T E,k A T Q,k K Q Q,k D M G,k I I G,k I L O,k J D I,k J D R,k E I T]),
  ([P F G J,P B D F,N F I K],[k A A B,k A A G,k A A J,k A A K,k A A Q,k K G T,k K I M,k K Q F,k K Q M,k K Q R,k B S S,k B T F,k B T I,k B T M,k E A E,k E B O,k E D F,k E E R,k E B I,k K O I,k G I A,k E T F,k F E R,k I G Q,k I K E,k E T L,k G L B,k E T A,k E T B,k E J A,k I Q R,k K Q O,k D T A,k E I Q,k I I G,k J D J,k J B J,k J J M,k B D R,k F D F,k I J K]), ([P B D F,N F I K],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K Q F,k K Q M,k K Q R,k K Q S,k B S S,k D Q G,k E J L,k B T I,k D E T,k E A E,k E B O,k D Q K,k E J K,k F R I,k G I A,k J S G,k I R T,k E T L,k J A S,k K J G,k E S R,k F A S,k K E J,k G G I,k G Q B,k I O R,k E J A]),
  ([N F G J,N I L S,P D F G,P D F J,N A B F],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K I M,k K Q F,k D A T,k B J M,k B S S,k A O G,k D J F,k D Q G,k D Q K,k E J L,k B T M,k B J L,k E B I,k E J K,k E K A,k A O F,k D R M,k J S G,k F B K,k G L M,k I R T,k E T F,k J A S,k I R O,k F B L,k J T E,k J D I,k J A B,k G Q I,k G Q R,k I T I,k A O A,k K Q Q,k G Q K,k G K L,k D Q L,k I S D,k I S K,k J D J,k K J Q]), ([N I L S,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K Q F,k K Q T,k J B R,k B S S,k J A F,k E K B,k A A R,k B T M,k A B B,k B T O,k B T R,k E B I,k E J K,k E J S,k E K A,k D A K,k K R A,k G M I,k J A G,k F G J,k F G K,k E E R,k E E S,k E F A,k B G J,k J A J,k J F A,k J F E,k D Q M,k D R F,k K G F,k D D J,k F O G,k A F E,k K Q I,k F A S,k G Q K,k G Q L,k K K Q,k D R B]),
  ([N F I K],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k K G T,k K Q F,k K Q T,k K R B,k E B M,k B S S,k D Q G,k A A R,k B T O,k E J K,k E K A,k D A K,k F G E,k E E G,k I R T,k I S B,k D Q K,k D R B,k F G J,k E E R,k E E S,k E F A,k J A J,k D R F,k G J L,k F B D,k K G F,k I I Q,k D D J,k F O G,k F A A,k J F E,k K Q I]), ([P D F I,P L Q R,P E G J,P J M Q,N G J O],[k A A A,k A A B,k A A J,k K I M,k K Q F,k K R D,k B J M,k F G O,k B T F,k B J L,k E Q A,k E S S,k A A T,k K G E,k D B B]),
  ([N G J K,N M Q R,P I L S,N G J O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k K G T,k K I M,k K Q F,k K R D,k B E I,k B S S,k J A F,k E K B,k B G G,k D S O,k E E R,k B T F,k B T G,k B T M,k B A S,k E D R,k E B I,k E K A,k E F I,k A Q Q,k J F A,k F F E,k B B D,k G L M,k F E M,k K R E,k B D B,k I S B,k B T Q,k G G G,k B D A,k E T F,k F L T,k I K M,k E T L,k D T Q,k J F K,k I K T,k D T J,k G I K]), ([N M O T,N E M O,N J K Q,N E G J,P J O T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k K R D,k D E D,k B O A,k B J M,k B S S,k E B E,k B O B,k I G O,k B J L,k E B D,k J E F,k A D Q,k A R E,k J A I,k F M I,k A D O,k D T J,k D S B,k I R Q,k E R J]),
  ([N K M O,N I K M],[k A A A,k A A B,k A A J,k K Q F,k E D S,k K I S,k B J M,k B T F,k B J L,k F E K]), ([N M Q R,P F G J,P I L S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k K G T,k K I M,k K Q F,k K R D,k B J M,k B S S,k J A F,k E K B,k E I Q,k B T F,k B T L,k B T M,k B J L,k E B I,k E J K,k E K A,k I K Q,k B B D,k G L M,k I K G,k K R I,k B D B,k K R F,k J F A,k B D A,k F E R,k F G J,k F L I,k I K E,k D S T,k B T O,k A F A,k E T L,k F A S,k J F K,k G Q G,k K R G])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P K L S,P F G J],[k A A A,k A A B,k A A J,k A A Q,k K Q F,k K R D,k F L I,k F L T,k J B Q,k B T F,k K M J,k D S O,k E S T,k G G G]), ([N I K Q,N G I L,P M Q R,P B D I,P I K M,N G I K],[k A A B,k A A E,k A A G,k A A J,k A A K,k A A Q,k K G T,k K Q F,k B K Q,k E E A,k B S S,k B T I,k B T M,k E A F,k J F B,k E B I,k G I F,k G M F,k F A I,k G E Q,k E E E,k F D F]),
  ([P I K Q,P F G J,P M Q R,N L S T],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A Q,k K G T,k K I M,k K Q F,k K R D,k K R K,k A T B,k B S S,k B M A,k B T F,k B T M,k F M I,k J F E,k I K A,k E B I,k E J K,k E J S,k B M I,k E E S,k G L M,k I K G,k I K R,k E I T,k E J A,k F E R,k F G J,k D S F,k J G F,k F G T,k I R E,k D D Q,k B T O,k B D M,k I J O,k F O O,k G L S,k E T I,k E Q L,k E J E]), ([N K Q R,N I K Q],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A O,k K Q F,k E E A,k B J M,k E J L,k B T F,k B J L,k J A M,k F E K,k D S D]),
  ([P F G J,P I L S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A Q,k K G T,k K I M,k K Q F,k K R D,k K R K,k K R J,k B J M,k A T B,k B S S,k B T F,k B T M,k J F E,k B J L,k E B I,k E J K,k E J S,k E A F,k E E S,k B B D,k G L M,k I K G,k B Q A,k I K R,k F E R,k F G J,k J G M,k K R I,k D D Q,k B T O,k K R M,k E S S,k K R O,k J L S,k J F B,k E Q I,k I I B,k D S F,k E R K,k F O I,k K R L]), ([P I L S],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K G T,k K I M,k K Q F,k K R D,k K R Q,k B J M,k B S S,k D Q G,k E J L,k A A R,k B T F,k B T M,k A T A,k D D G,k D Q K,k B J L,k E B I,k E J K,k E J S,k E K A,k J S G,k E R B,k G L M,k I R T,k I K R,k J A S,k D R D,k F B M,k F E M,k F L F,k J T D,k J T E,k J A I,k D A T,k D S F,k D A R,k D A J,k F K Q,k I K A,k K J G,k A E T,k J A M,k J A A,k K I S,k A B S,k J F L,k J F E,k J F K,k E O J,k E J G,k E A L,k G F T]),
  ([P G I K,P K Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k K G T,k K I M,k K Q F,k K R D,k K R R,k B E I,k B J M,k F M M,k J F B,k B S S,k D Q G,k E J L,k B T F,k B T I,k B T M,k J B R,k B J L,k B L J,k E B I,k E J K,k E K A,k F E K,k F G B,k F K O,k G L M,k D S B,k D S D,k B T O,k B O R,k J A E,k J A B,k K J G,k A F A,k E S S,k J A A,k K I S,k F A S,k J F E,k A O A,k J B B,k K Q L,k I K B,k J F K,k D S L,k E A L,k I K S,k G I I]), ([N L S T,N M Q R,N G M O,P K Q R],[k A A A,k A A B,k A A G,k A A J,k A A Q,k K I M,k K Q F,k K R D,k K R R,k K R S,k E I Q,k B T F,k F M I,k E E J,k J B R,k I K Q,k D E O,k J F L,k E D S,k F R G,k E D J,k E G J,k J F K,k F A S,k D T J,k G O R]),
  ([P B D F,N D L M,P L S T,N G J O,P L Q R,N M Q R,N J K Q,P B F L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K G T,k K I M,k K Q F,k K R D,k B J M,k B S S,k E I Q,k B T F,k B T G,k B T M,k B A S,k B J L,k E B I,k I K Q,k F F E,k E T F,k E S S,k G L M,k K Q L,k G L B,k E T L,k B G Q,k D S O,k I Q R,k E F R,k G G G,k D T R,k I Q D]), ([N D L Q,N M Q R,N G J O,P L Q R,P L S T,N J K Q],[k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k K G T,k K I M,k K Q F,k K R D,k E J M,k B S S,k D Q K,k E I Q,k B T F,k B T M,k D A J,k A O A,k E B I,k E G M,k E K A,k I K Q,k G L M,k G O S,k K R I,k A E T,k G R R,k K S A,k B T O,k F G J,k G K E,k D S O,k E F I,k J R G]),
  ([P D L Q,P L Q R],[k A A A,k A A B,k A A G,k K I M,k K Q F,k K R D,k B J M,k E Q T,k F A S,k A L O,k B J L,k A L Q,k G D F,k A D F,k A F A,k A A T,k B T Q,k D B B,k F G O]), ([N M Q R,N G J O,N G M O,P K Q R],[k A A A,k A A E,k A A G,k A A O,k K R D,k K R S,k K R T,k F O A,k E D R,k B R T,k F M D,k B O R,k K S B,k K S D]),
  ([N I K Q],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A Q,k K G T,k K Q F,k K R R,k K R O,k B S S,k B T F,k B T M,k J B R,k J F B,k K R S,k E B I,k E J K,k E K A,k D S G,k G M F,k I R O,k I R Q,k K S E,k J F E,k E D T,k E E S,k F E R,k D D Q,k F O I,k F A D,k G E Q,k K R L,k E I S,k F R R,k E O I]), ([P M Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k K G T,k K I M,k K Q F,k K R D,k K R R,k K S F,k B S S,k D Q G,k A A R,k B T F,k B T M,k J B R,k E B I,k E J S,k I K A,k J F E,k G L M,k I K R,k B M I,k E E S,k D E M,k D S F,k E J A,k F E R,k B L D,k E S D,k F G T,k I Q I,k D A L,k B L B,k A D R,k B T Q,k F B G,k E T L,k K Q Q,k K R M,k D E E]),
  ([P J M O],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K G T,k K I M,k K R D,k K S F,k B S S,k D F E,k E K B,k F M I,k E K A,k F D I,k J E F,k J A I,k I K L,k D R D]), ([P J K Q],[k A A A,k A A D,k A A J,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G T,k K I M,k K Q F,k K R D,k K R R,k K S F,k K S I,k D F E,k D Q G,k E J L,k B M G,k B M I,k I K L,k B T I,k J B S,k F D I,k I K A,k I K Q,k D R E,k E D S,k J A S,k J F O,k K S D,k E A L,k G Q D])
]
private def rs25 : List (List Lit × List Cid) := [
  ([],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k K G T,k K I M,k K Q F,k K R D,k K R R,k K S F,k K S G,k K S I,k K S J,k B S S,k D Q G,k B T I,k B T M,k J B R,k B B M,k E I Q,k E J A,k E B I,k E J F,k I K A,k B B L,k I K Q,k F G T,k I Q I,k G L M,k E D S,k B T Q,k I L A,k E T G,k E T L,k G I O,k J F K,k E A L])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))) (.node (.node (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15))) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))) (.node (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21))) (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.leaf rs25)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  by_contra hnc
  have he0 : EvalCl fn [N I J K] := ⟨N I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [N J K L] := ⟨N J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P G I J] := ⟨P G I J, List.Mem.head _, p2⟩
  have he3 : EvalCl fn [P K L M] := ⟨P K L M, List.Mem.head _, p3⟩
  have he4 : EvalCl fn [N Q R S,N M O Q] := by by_contra hne; exact p4 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 10 11 12 <;> first | rfl | exact absurd ⟨N M O Q, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P I L O] := ⟨P I L O, List.Mem.head _, p6⟩
  have he7 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p7.1⟩
  have he8 : EvalCl fn [P O R S] := ⟨P O R S, List.Mem.head _, p7.2⟩
  have he9 : EvalCl fn [P I L Q] := ⟨P I L Q, List.Mem.head _, p8.1⟩
  have he10 : EvalCl fn [P E F G] := ⟨P E F G, List.Mem.head _, p8.2⟩
  have he11 : EvalCl fn [P R S T] := ⟨P R S T, List.Mem.head _, p9.1⟩
  have he12 : EvalCl fn [P J K M] := ⟨P J K M, List.Mem.head _, p9.2⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact he0
    · exact he1
    · exact he2
    · exact he3
    · exact he4
    · exact he5
    · exact he6
    · exact he7
    · exact he8
    · exact he9
    · exact he10
    · exact he11
    · exact he12
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1.main
