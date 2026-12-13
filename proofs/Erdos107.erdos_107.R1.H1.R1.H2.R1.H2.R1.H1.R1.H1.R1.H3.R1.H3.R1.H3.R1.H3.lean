import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3`

Verified kernel-checked V16 Trie-LRAT refutation (2191 original clauses, 460
learned clauses, 14540 unit-propagation hints, max 86 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [N O R S,N R S T], [N O R S], [P K O R], [N I K M,N I K O], [N I K M], [P F G I]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D E, .m3F A B D E, .m1F A B D G, .m3F A B D G, .m3T A B E G, .m1F A B E L, .m3F A B E L, .m1F A B F G,
  .m3F A B L M, .m3F A B L O, .m3T A D E F, .m1F A D E G, .m3F A D G L, .m1F A E F G, .m1F A E F I, .m1F A E F L,
  .m3F A E G L, .m3F A E G M, .m3F A E L M, .m3F A E L O, .m3F A G I L, .m3F A G L M, .m3F A G L O, .m1F B D E F,
  .m3F B D E F, .m1F B D E G, .m2F B D E G, .m1F B D E K, .m1F B D E L, .m2F B D E L, .m3F B D E L, .m2F B D E Q
]
private def sp1 : List (OrigSpec) := [
  .m3F B D E Q, .m1F B D F G, .m3F B D F G, .m2F B D F I, .m3F B D F I, .m3T B D F I, .m3T B D F K, .m2F B D G I,
  .m3T B D G K, .m1F B D G L, .m2F B D G L, .m1T B D I K, .m3T B D I K, .m1F B D K L, .m1F B E F G, .m1F B E F I,
  .m2F B E G I, .m1F B E G L, .m1T B E G L, .m2F B E G L, .m2T B E G L, .m3F B E G L, .m3T B E G L, .m1F B E G M,
  .m3F B E G M, .m3F B E G Q, .m3F B E I L, .m1F B E K L, .m3F B E L M, .m2F B E L O, .m3F B E L O, .m3F B E L Q
]
private def sp2 : List (OrigSpec) := [
  .m3T B E L Q, .m2F B F G L, .m3F B F G L, .m2T B G I K, .m3T B G I K, .m3F B G I L, .m3F B G I M, .m3F B G K L,
  .m2F B G L M, .m3F B G L M, .m1F B G L O, .m3F B G L O, .m3F B G L Q, .m2F B J K L, .m3F B J K L, .m3F B L M O,
  .m3F B L M Q, .m1F D E F G, .m1T D E F G, .m1F D E F I, .m1T D E F I, .m2F D E F I, .m3F D E F I, .m2T D E F J,
  .m1T D E F K, .m3T D E F K, .m3T D E F L, .m3F D E G I, .m2T D E G J, .m3T D E G K, .m1F D E G L, .m2F D E G L
]
private def sp3 : List (OrigSpec) := [
  .m3F D E G L, .m2F D E G M, .m3F D E G M, .m2T D E I J, .m1T D E I K, .m3T D E I K, .m1F D E I L, .m2F D E I L,
  .m3F D E I L, .m2T D E J M, .m3F D E K L, .m3F D E L M, .m3F D E L O, .m3T D E L O, .m3F D E L Q, .m2T D F G I,
  .m3T D F G I, .m2T D F G J, .m3T D F G K, .m1F D F G L, .m2F D F G L, .m3F D F G L, .m2T D F I J, .m3T D F I K,
  .m2F D F I L, .m3F D F I L, .m2T D F J M, .m3T D F J M, .m1F D G I L, .m3F D G I L, .m3F D G I M, .m2F D G K O
]
private def sp4 : List (OrigSpec) := [
  .m3F D G K O, .m3F D G L Q, .m1T D I K O, .m2F D I K O, .m3F D I K O, .m2T D I L O, .m2F D J K L, .m3F D J K L,
  .m3T D K O R, .m3F D L M O, .m1F E F G I, .m2T E F G I, .m3T E F G I, .m2T E F G J, .m2F E F G L, .m2T E F G L,
  .m3F E F G L, .m1F E F G O, .m2F E F G Q, .m2F E F G S, .m3F E F G S, .m2F E F I K, .m3F E F I K, .m2F E F I L,
  .m3F E F I L, .m3T E F I M, .m2T E F J M, .m1F E F K O, .m1T E F L M, .m2F E F L O, .m2F E F L S, .m2T E G I J
]
private def sp5 : List (OrigSpec) := [
  .m3T E G I J, .m1F E G I K, .m2T E G I K, .m3F E G I K, .m1F E G I L, .m1T E G I L, .m2F E G I L, .m3F E G I L,
  .m3T E G I L, .m1F E G I M, .m3F E G I M, .m1F E G I O, .m2F E G I O, .m3F E G I O, .m3F E G I Q, .m1F E G J K,
  .m3F E G K L, .m3F E G K O, .m2F E G L M, .m3F E G L M, .m1F E G L O, .m2F E G L O, .m2T E G L O, .m3F E G L O,
  .m2F E G L Q, .m3F E G L Q, .m2F E G L S, .m3F E G L S, .m2F E G M O, .m3F E G M O, .m1F E G M S, .m3F E G O S
]
private def sp6 : List (OrigSpec) := [
  .m1F E I J K, .m1F E I L M, .m2F E I L M, .m3F E I L M, .m2T E I L O, .m3T E I L O, .m2F E J K L, .m3F E J K L,
  .m2T E K L M, .m3T E K L M, .m2F E K M O, .m3T E K M O, .m1F E L M O, .m1T E L M O, .m2F E L M O, .m3F E L M O,
  .m3T E L M O, .m2F E L M Q, .m3F E L M Q, .m3T E L M Q, .m1F E L M R, .m2F E L M S, .m3F E L M S, .m2F E L O Q,
  .m3T E L O Q, .m1T E L O R, .m1T E L O S, .m2F E L O S, .m3F E L O S, .m2F E L Q S, .m3F E L Q S, .m3F E L Q T
]
private def sp7 : List (OrigSpec) := [
  .m2F E L S T, .m3T E M O R, .m3F E M Q R, .m2F E O Q R, .m2F E O Q S, .m3F E Q R S, .m2T F G I J, .m3T F G I J,
  .m1T F G I K, .m3T F G I K, .m1T F G I L, .m3T F G I L, .m3T F G I M, .m3F F G K L, .m1T F G L S, .m2T F G O Q,
  .m2F F I J K, .m3F F I J K, .m1F F I K L, .m2F F I K L, .m3F F I K L, .m2F F I K M, .m3F F I K M, .m1T F I K O,
  .m2T F I K R, .m3T F I L M, .m2T F I L O, .m3T F I L O, .m3F F I L Q, .m2F F I L S, .m3F F I L S, .m2T F I M O
]
private def sp8 : List (OrigSpec) := [
  .m2F F I M S, .m2F F J K L, .m3F F J K L, .m3T F J Q R, .m3T F K L M, .m2T F K L O, .m3T F K M O, .m2F F K M Q,
  .m3F F K O Q, .m2T F K O R, .m2T F M O Q, .m2T F M Q R, .m3T G I J O, .m2F G I K L, .m2F G I K M, .m3F G I K M,
  .m1F G I K O, .m1T G I K O, .m3F G I K O, .m3T G I K O, .m3F G I K Q, .m3T G I K Q, .m1F G I L M, .m2F G I L M,
  .m2T G I L M, .m1F G I L O, .m1T G I L O, .m2T G I L O, .m3T G I L O, .m1F G I L Q, .m2F G I L Q, .m2T G I L Q
]
private def sp9 : List (OrigSpec) := [
  .m3F G I L Q, .m2F G I L S, .m3F G I L S, .m1F G I M O, .m2F G I M O, .m3F G I M O, .m1F G I M Q, .m2F G I M Q,
  .m3F G I M Q, .m3F G I M R, .m1F G I M S, .m2F G I O Q, .m2T G I O R, .m1F G I O S, .m3F G I Q S, .m1T G K L M,
  .m2T G K L M, .m3T G K L M, .m2T G K L Q, .m2F G K M O, .m2F G K O Q, .m3T G K O Q, .m2F G K O S, .m3F G K Q S,
  .m1T G L M O, .m2F G L M O, .m3F G L M O, .m3T G L M O, .m1F G L M Q, .m2F G L M Q, .m3F G L M Q, .m2F G L M S
]
private def sp10 : List (OrigSpec) := [
  .m3F G L M S, .m1F G L O Q, .m2F G L O Q, .m3F G L O Q, .m2F G L O S, .m3F G L O S, .m2F G L Q S, .m3F G L Q S,
  .m2F G M O S, .m3F G M O S, .m2F G M O T, .m3F G M O T, .m3F G O Q R, .m1F I J K M, .m1T I K L M, .m3T I K L M,
  .m2F I K L O, .m1T I K L R, .m2F I K M O, .m3F I K M O, .m1F I K M Q, .m2F I K M Q, .m3F I K M Q, .m2F I K O Q,
  .m3T I K O Q, .m2T I K O R, .m3T I K O R, .m2F I K O S, .m3F I K O S, .m2F I K Q R, .m2T I K Q R, .m3T I K Q R
]
private def sp11 : List (OrigSpec) := [
  .m2F I K Q S, .m3F I K Q S, .m2F I K R S, .m3F I K R S, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1F I L M Q,
  .m1T I L M Q, .m2F I L M Q, .m2T I L M Q, .m3F I L M Q, .m2T I L M R, .m1T I L M S, .m2F I L M S, .m3F I L M S,
  .m2F I L M T, .m3F I L M T, .m1T I L O Q, .m2T I L O Q, .m3T I L O Q, .m2T I L O R, .m3T I L O R, .m1T I L O S,
  .m3T I L O S, .m2T I L Q R, .m3F I L Q R, .m1F I M O Q, .m2T I M O Q, .m2F I M O R, .m2T I M O R, .m3T I M O R
]
private def sp12 : List (OrigSpec) := [
  .m1T I M O S, .m2T I M Q R, .m3T I M Q R, .m2T I M R S, .m2T I O Q R, .m3F I O R S, .m2F I Q S T, .m1F J K L M,
  .m1F J K L O, .m1F J K M O, .m2T J K M O, .m3F J K M O, .m2T J K M R, .m2T J K O Q, .m3T J K O Q, .m2T J K O R,
  .m3T J K O R, .m2T J K Q R, .m1T J M O Q, .m1T J M O R, .m1T J M Q R, .m2T K L M O, .m3T K L M Q, .m2T K L O Q,
  .m2T K L Q R, .m1F K M O Q, .m1T K M O Q, .m2T K M O Q, .m3T K M O Q, .m1T K M O R, .m2F K M O R, .m1T K M Q R
]
private def sp13 : List (OrigSpec) := [
  .m2F K M Q R, .m2T K M Q R, .m3F K M Q R, .m3T K M Q R, .m2T K M R S, .m1F K O Q R, .m2T K O Q R, .m3F K O Q R,
  .m1T L M O Q, .m2F L M O Q, .m2F L M O R, .m1F L M O S, .m2F L M Q R, .m2T L M Q R, .m3F L M Q R, .m2F L M Q S,
  .m1F L M Q T, .m2F L M Q T, .m3F L M Q T, .m2F L M S T, .m3F L M S T, .m2F L O Q R, .m3F L O Q R, .m2F L O Q S,
  .m3F L O Q T, .m2F L O R S, .m3F L O R S, .m2F L O R T, .m3F L O R T, .m2F L O S T, .m3F L O S T, .m2F L Q R S
]
private def sp14 : List (OrigSpec) := [
  .m2F L Q S T, .m3F L Q S T, .m1F M O Q R, .m2F M O Q R, .m2T M O Q R, .m3F M O Q R, .m2F M O R S, .m3F M O R S,
  .m2F M O R T, .m3F M O R T, .m2F M O S T, .m2F M Q R S, .m3F M Q R S, .m2F M Q R T, .m2T O Q R T, .m2F O Q S T,
  .m2T O Q S T, .m2F O R S T, .m3F O R S T, .m1F Q R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F J, .k5 A B D G J,
  .k5 A B D I J, .k5 A B D J M, .k5 A B D L O, .k5 A B E F J, .k5 A B E G J, .k5 A B E G K, .k5 A B E I J, .k5 A B E I K
]
private def sp15 : List (OrigSpec) := [
  .k5 A B F I J, .k5 A B F J M, .k5 A B G I J, .k5 A B G L O, .k5 A B J M R, .k5 A D E F J, .k5 A D E F K, .k5 A D E I J,
  .k5 A D E J M, .k5 A D E K M, .k5 A D F I J, .k5 A D F J M, .k5 A D F O Q, .k5 A D G I J, .k5 A D J M R, .k5 A D J O R,
  .k5 A E F I J, .k5 A E F J M, .k5 A E F K M, .k5 A E F K Q, .k5 A E F K R, .k5 A E G I J, .k5 A E G K M, .k5 A E G K R,
  .k5 A F G I J, .k5 A F I L O, .k5 A F J Q R, .k5 A F L M O, .k5 A G I L O, .k5 A G I M O, .k5 A G L M O, .k5 A J K O Q
]
private def sp16 : List (OrigSpec) := [
  .k5 A J K O R, .k5 B D F I J, .k5 B D F J M, .k5 B D F O R, .k5 B D G I J, .k5 B D G L O, .k5 B D G M Q, .k5 B D I K R,
  .k5 B D J O R, .k5 B D K M Q, .k5 B D K M R, .k5 B D K O R, .k5 B E F I J, .k5 B E F J M, .k5 B E F K M, .k5 B E F K R,
  .k5 B E G I J, .k5 B E G K M, .k5 B E G M Q, .k5 B E G O Q, .k5 B E I M O, .k5 B E I M R, .k5 B E K M R, .k5 B E K O Q,
  .k5 B E K O R, .k5 B E L O Q, .k5 B F G I J, .k5 B F I K Q, .k5 B F K M R, .k5 B F K O R, .k5 B F K Q R, .k5 B G I K O
]
private def sp17 : List (OrigSpec) := [
  .k5 B G I K Q, .k5 B G I M O, .k5 B G K M Q, .k5 B G K M R, .k5 B G K O R, .k5 B G L M O, .k5 B G L M Q, .k5 B G L M R,
  .k5 B G L O Q, .k5 B G L O R, .k5 B G L O S, .k5 B G L Q R, .k5 B I K O R, .k5 B J K O R, .k5 B L M O Q, .k5 D E F G I,
  .k5 D E F I J, .k5 D E F I K, .k5 D E F I Q, .k5 D E F J M, .k5 D E F K M, .k5 D E F K Q, .k5 D E F K R, .k5 D E F L O,
  .k5 D E F M O, .k5 D E F O Q, .k5 D E F Q R, .k5 D E G I J, .k5 D E G J M, .k5 D E G K M, .k5 D E G K R, .k5 D E G M O
]
private def sp18 : List (OrigSpec) := [
  .k5 D E G M Q, .k5 D E I K Q, .k5 D E I K R, .k5 D E I K S, .k5 D E I L M, .k5 D E I L O, .k5 D E I M O, .k5 D E I M Q,
  .k5 D E I O Q, .k5 D E I O R, .k5 D E J L O, .k5 D E J M R, .k5 D E J O R, .k5 D E K M O, .k5 D E K M Q, .k5 D E K M R,
  .k5 D E K O Q, .k5 D E K O R, .k5 D E L M O, .k5 D E L M Q, .k5 D E L M R, .k5 D E L O Q, .k5 D E L Q R, .k5 D E M O Q,
  .k5 D F G I J, .k5 D F I K O, .k5 D F I K Q, .k5 D F I K R, .k5 D F I K S, .k5 D F I L O, .k5 D F I L Q, .k5 D F I M O
]
private def sp19 : List (OrigSpec) := [
  .k5 D F I M Q, .k5 D F I M R, .k5 D F I O Q, .k5 D F I O R, .k5 D F I Q R, .k5 D F I R S, .k5 D F J K O, .k5 D F J M R,
  .k5 D F J O R, .k5 D F J Q R, .k5 D F K M Q, .k5 D F K M R, .k5 D F K M T, .k5 D F K O Q, .k5 D F K O R, .k5 D F K Q R,
  .k5 D F L M O, .k5 D F L M Q, .k5 D F M Q R, .k5 D G I K Q, .k5 D G I K R, .k5 D G I L O, .k5 D G I M O, .k5 D G I M Q,
  .k5 D G I O Q, .k5 D G I Q R, .k5 D G K M Q, .k5 D G K M R, .k5 D G K O R, .k5 D G L M O, .k5 D G L M Q, .k5 D G L O Q
]
private def sp20 : List (OrigSpec) := [
  .k5 D G L Q R, .k5 D G M O Q, .k5 D G M O S, .k5 D I K O Q, .k5 D I K O R, .k5 D I K Q R, .k5 D I L M O, .k5 D I L O Q,
  .k5 D I L O R, .k5 D I L Q R, .k5 D I M O R, .k5 D I O Q R, .k5 D J K O R, .k5 D K L M O, .k5 D K M Q R, .k5 D K O R T,
  .k5 D K R S T, .k5 D L M O R, .k5 E F G I J, .k5 E F I K Q, .k5 E F I K R, .k5 E F I L M, .k5 E F I L O, .k5 E F I M O,
  .k5 E F I O Q, .k5 E F I Q R, .k5 E F J K O, .k5 E F K M Q, .k5 E F K M T, .k5 E F K O Q, .k5 E F K O R, .k5 E F L M O
]
private def sp21 : List (OrigSpec) := [
  .k5 E F L M Q, .k5 E F L O Q, .k5 E F L O R, .k5 E F L Q R, .k5 E F M O Q, .k5 E G I K Q, .k5 E G I K R, .k5 E G I L M,
  .k5 E G I L O, .k5 E G I L Q, .k5 E G I M O, .k5 E G I M Q, .k5 E G I O Q, .k5 E G K M Q, .k5 E G K O Q, .k5 E G K O R,
  .k5 E G K Q R, .k5 E G L M O, .k5 E G L M Q, .k5 E G L O Q, .k5 E G L O R, .k5 E G L O T, .k5 E G L Q R, .k5 E G L Q T,
  .k5 E G M O Q, .k5 E G M O R, .k5 E G M Q R, .k5 E G M Q S, .k5 E I K O Q, .k5 E I K O R, .k5 E I K Q R, .k5 E I L M O
]
private def sp22 : List (OrigSpec) := [
  .k5 E I L M Q, .k5 E I L O Q, .k5 E I L O R, .k5 E I L O S, .k5 E I L O T, .k5 E I M O R, .k5 E J K O Q, .k5 E J K O R,
  .k5 E K L M O, .k5 E K L M Q, .k5 E L M O Q, .k5 E L M O R, .k5 E L O S T, .k5 E M R S T, .k5 F G I J O, .k5 F G I J Q,
  .k5 F G I J R, .k5 F G I K O, .k5 F G I K Q, .k5 F G I K R, .k5 F G I K S, .k5 F G I L M, .k5 F G I L O, .k5 F G I M O,
  .k5 F G I M Q, .k5 F G I M R, .k5 F G I O Q, .k5 F G I O R, .k5 F G I O S, .k5 F G I Q R, .k5 F G I Q T, .k5 F G I R S
]
private def sp23 : List (OrigSpec) := [
  .k5 F G J Q R, .k5 F G K L M, .k5 F G K M O, .k5 F G K M Q, .k5 F G K M R, .k5 F G K O Q, .k5 F G K O R, .k5 F G K Q R,
  .k5 F G L M O, .k5 F G L M Q, .k5 F G L M R, .k5 F G L O Q, .k5 F G L O R, .k5 F G L O T, .k5 F G L Q R, .k5 F G M O Q,
  .k5 F G M O R, .k5 F G M Q R, .k5 F G O Q R, .k5 F G R S T, .k5 F I K L M, .k5 F I K O Q, .k5 F I K O R, .k5 F I K Q R,
  .k5 F I L M O, .k5 F I L M Q, .k5 F I L M R, .k5 F I L O Q, .k5 F I L O R, .k5 F I L O S, .k5 F I L Q R, .k5 F I M O Q
]
private def sp24 : List (OrigSpec) := [
  .k5 F I M O R, .k5 F I M Q R, .k5 F I M Q S, .k5 F J K M O, .k5 F J K M R, .k5 F J K O Q, .k5 F J K O R, .k5 F J R S T,
  .k5 F K L M O, .k5 F K L M T, .k5 F K M O Q, .k5 F K M O R, .k5 F K M Q R, .k5 F K O Q R, .k5 F L M O Q, .k5 F L M O R,
  .k5 F L M Q R, .k5 F O Q S T, .k5 G I K O R, .k5 G I K Q R, .k5 G I L O Q, .k5 G J K O R, .k5 G K L M O, .k5 G K L M Q,
  .k5 G L M O Q, .k5 G L Q S T, .k5 I K L M O, .k5 I K L M T, .k5 I L M O Q, .k5 I L M O R, .k5 I L M O T, .k5 I L M Q R
]
private def sp25 : List (OrigSpec) := [
  .k5 I L O Q R, .k5 I L O S T, .k5 I L Q S T, .k5 I O Q S T, .k5 J K M O Q, .k5 J K M O R, .k5 J K M Q R, .k5 J K M Q S,
  .k5 J K M R S, .k5 J K M R T, .k5 J K O Q R, .k5 J K O Q S, .k5 J K O Q T, .k5 J K O R T, .k5 J K O S T, .k5 J K Q R T,
  .k5 J K Q S T, .k5 J K R S T, .k5 J L M O R, .k5 J L M Q S, .k5 J M O Q R, .k5 J M O S T, .k5 J M Q R T, .k5 J M Q S T,
  .k5 J M R S T, .k5 J O Q S T, .k5 K L M O Q, .k5 K L M O R, .k5 K L M O S, .k5 K L M O T, .k5 K L M Q R, .k5 K L M Q S
]
private def sp26 : List (OrigSpec) := [
  .k5 K L M Q T, .k5 K L M S T, .k5 K L Q R T, .k5 K L Q S T, .k5 K L R S T, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O S T,
  .k5 K M Q S T, .k5 K M R S T, .k5 M O Q R T, .k5 M O Q S T, .k6 A B D E F G, .k6 A B D E G I, .k6 A B D E G L, .k6 A B D E G M,
  .k6 A B D E G O, .k6 A B D E G Q, .k6 A B D E G S, .k6 A B D E G T, .k6 A B D E I L, .k6 A B D E K L, .k6 A B D E L M, .k6 A B D E L O,
  .k6 A B D E L Q, .k6 A B D E L S, .k6 A B D E L T, .k6 A B D E M Q, .k6 A B D E M S, .k6 A B D E M T, .k6 A B D E O Q, .k6 A B D E O S
]
private def sp27 : List (OrigSpec) := [
  .k6 A B D E O T, .k6 A B D E Q S, .k6 A B D E Q T, .k6 A B D E S T, .k6 A B D F G L, .k6 A B D F K L, .k6 A B D G I L, .k6 A B D G K L,
  .k6 A B D G L M, .k6 A B D G L Q, .k6 A B D G L S, .k6 A B D I L Q, .k6 A B D I L S, .k6 A B D J K L, .k6 A B D K O Q, .k6 A B D L M Q,
  .k6 A B D Q S T, .k6 A B E F G S, .k6 A B E F G T, .k6 A B E G I L, .k6 A B E G M T, .k6 A B E G O Q, .k6 A B E G Q T, .k6 A B E G S T,
  .k6 A B E I L Q, .k6 A B E I L S, .k6 A B E I O S, .k6 A B E K O Q, .k6 A B E L M O, .k6 A B E L M Q, .k6 A B E L M S, .k6 A B E L O S
]
private def sp28 : List (OrigSpec) := [
  .k6 A B E L O T, .k6 A B E L Q S, .k6 A B E L S T, .k6 A B E M Q R, .k6 A B E M Q S, .k6 A B E M S T, .k6 A B E Q S T, .k6 A B G I L M,
  .k6 A B G I L Q, .k6 A B G I L S, .k6 A B G I O S, .k6 A B G K O Q, .k6 A B G L M O, .k6 A B G L M Q, .k6 A B G L M S, .k6 A B G L M T,
  .k6 A B G L O Q, .k6 A B G L O S, .k6 A B G L Q S, .k6 A B G L S T, .k6 A B G M O T, .k6 A B G M Q R, .k6 A B G M Q T, .k6 A B G M S T,
  .k6 A B G O Q R, .k6 A B G O S T, .k6 A B G Q S T, .k6 A B L M O Q, .k6 A B L M O S, .k6 A B L M O T, .k6 A B L M Q R, .k6 A B L M Q S
]
private def sp29 : List (OrigSpec) := [
  .k6 A B L M Q T, .k6 A B L M S T, .k6 A B L O Q R, .k6 A B L O R S, .k6 A B L O S T, .k6 A B L Q R S, .k6 A B L Q S T, .k6 A B M Q R S,
  .k6 A B O Q R S, .k6 A D E F G T, .k6 A D E F L S, .k6 A D E G L M, .k6 A D E G L O, .k6 A D E G L Q, .k6 A D E G L S, .k6 A D E G L T,
  .k6 A D E G M S, .k6 A D E G M T, .k6 A D E G O Q, .k6 A D E G O S, .k6 A D E G Q S, .k6 A D E G Q T, .k6 A D E G S T, .k6 A D E I L M,
  .k6 A D E I L S, .k6 A D E I M T, .k6 A D E I S T, .k6 A D E J K L, .k6 A D E L Q S, .k6 A D E L Q T, .k6 A D E L R S, .k6 A D E L S T
]
private def sp30 : List (OrigSpec) := [
  .k6 A D E Q S T, .k6 A D F G K L, .k6 A D F G L Q, .k6 A D F G L S, .k6 A D F G L T, .k6 A D F G M Q, .k6 A D F G M S, .k6 A D F G Q S,
  .k6 A D F I L S, .k6 A D F L O S, .k6 A D G I O Q, .k6 A D G L M Q, .k6 A D G L O S, .k6 A D G M O T, .k6 A D G Q S T, .k6 A D L M Q S,
  .k6 A E F I L Q, .k6 A E G I K L, .k6 A E G I K M, .k6 A E G I L M, .k6 A E G I L Q, .k6 A E G I L S, .k6 A E G I L T, .k6 A E G I M Q,
  .k6 A E G I O Q, .k6 A E G I O S, .k6 A E G I Q S, .k6 A E G L M O, .k6 A E G L O S, .k6 A E G L Q T, .k6 A E G L S T, .k6 A E G M O T
]
private def sp31 : List (OrigSpec) := [
  .k6 A E G M Q T, .k6 A E I L M Q, .k6 A E I L M S, .k6 A E I M R S, .k6 A E L M O Q, .k6 A E L M O S, .k6 A E L M O T, .k6 A E L M Q S,
  .k6 A E L M Q T, .k6 A E L M S T, .k6 A E L O S T, .k6 A E L Q R S, .k6 A E L Q S T, .k6 A E M Q R S, .k6 A E O Q R S, .k6 A F G L M S,
  .k6 A F G L Q S, .k6 A F G L Q T, .k6 A G I K O Q, .k6 A G I L M Q, .k6 A G I L M S, .k6 A G I L M T, .k6 A G I L Q S, .k6 A G I L Q T,
  .k6 A G I L S T, .k6 A G I M Q S, .k6 A G I O S T, .k6 A G I Q S T, .k6 A G L M O Q, .k6 A G L M O S, .k6 A G L M O T, .k6 A G L M Q S
]
private def sp32 : List (OrigSpec) := [
  .k6 A G L M Q T, .k6 A G L M S T, .k6 A G L O Q R, .k6 A G L O R S, .k6 A G L O S T, .k6 A G L Q R S, .k6 A G L Q S T, .k6 A G M Q R S,
  .k6 A G O Q R S, .k6 A L M O R S, .k6 A L M O S T, .k6 A L M Q R S, .k6 A L M Q S T, .k6 A L O Q R S, .k6 A M O Q R S, .k6 A O Q R S T,
  .k6 B D E F G K, .k6 B D E F G L, .k6 B D E F G M, .k6 B D E F G O, .k6 B D E F G Q, .k6 B D E F G R, .k6 B D E F G S, .k6 B D E F G T,
  .k6 B D E F I L, .k6 B D E F I Q, .k6 B D E F K L, .k6 B D E F K O, .k6 B D E F L S, .k6 B D E F M S, .k6 B D E G I L, .k6 B D E G I M
]
private def sp33 : List (OrigSpec) := [
  .k6 B D E G I O, .k6 B D E G J K, .k6 B D E G K L, .k6 B D E G L M, .k6 B D E G L O, .k6 B D E G L Q, .k6 B D E G L S, .k6 B D E G L T,
  .k6 B D E G M S, .k6 B D E G M T, .k6 B D E G O Q, .k6 B D E G O T, .k6 B D E G Q T, .k6 B D E G R S, .k6 B D E G S T, .k6 B D E I K L,
  .k6 B D E I K Q, .k6 B D E I L M, .k6 B D E I L Q, .k6 B D E I L S, .k6 B D E I L T, .k6 B D E I M Q, .k6 B D E I O S, .k6 B D E J K L,
  .k6 B D E L M O, .k6 B D E L M Q, .k6 B D E L M S, .k6 B D E L M T, .k6 B D E L O Q, .k6 B D E L O S, .k6 B D E L Q S, .k6 B D E L R S
]
private def sp34 : List (OrigSpec) := [
  .k6 B D E L S T, .k6 B D E M O T, .k6 B D E M Q R, .k6 B D E M R S, .k6 B D E M S T, .k6 B D E O S T, .k6 B D E Q S T, .k6 B D F G K L,
  .k6 B D F G L M, .k6 B D F G L Q, .k6 B D F G L S, .k6 B D F G L T, .k6 B D F G Q T, .k6 B D F G S T, .k6 B D F I K L, .k6 B D F I K M,
  .k6 B D F I L M, .k6 B D F I L Q, .k6 B D F I L S, .k6 B D F I L T, .k6 B D F I M Q, .k6 B D F I M T, .k6 B D F J K L, .k6 B D F K L Q,
  .k6 B D F K O Q, .k6 B D F K O S, .k6 B D F L M S, .k6 B D F L O S, .k6 B D G I L Q, .k6 B D G I L S, .k6 B D G K O Q, .k6 B D G L M O
]
private def sp35 : List (OrigSpec) := [
  .k6 B D G L M Q, .k6 B D G L M S, .k6 B D G L M T, .k6 B D G L O Q, .k6 B D G L O S, .k6 B D G L Q R, .k6 B D G L Q S, .k6 B D G L S T,
  .k6 B D G M O T, .k6 B D I K O Q, .k6 B D I L M S, .k6 B D I L S T, .k6 B D L M O S, .k6 B D L M O T, .k6 B D L O S T, .k6 B E F I K L,
  .k6 B E F I L M, .k6 B E F I L Q, .k6 B E F I L S, .k6 B E F I O Q, .k6 B E G I K L, .k6 B E G I K M, .k6 B E G I L M, .k6 B E G I L Q,
  .k6 B E G I L S, .k6 B E G I L T, .k6 B E G I M O, .k6 B E G I O Q, .k6 B E G I O S, .k6 B E G I S T, .k6 B E G K O Q, .k6 B E G K Q S
]
private def sp36 : List (OrigSpec) := [
  .k6 B E G L Q S, .k6 B E I K O S, .k6 B E I K R S, .k6 B E I L M Q, .k6 B E I L M S, .k6 B E I L M T, .k6 B E I M Q T, .k6 B E L M O Q,
  .k6 B E L M O S, .k6 B E L M O T, .k6 B E L M Q S, .k6 B E L M Q T, .k6 B E L M R S, .k6 B E L M S T, .k6 B E L O Q R, .k6 B E L O R S,
  .k6 B E L O S T, .k6 B E L Q R S, .k6 B E L Q S T, .k6 B E M Q R S, .k6 B E O Q R S, .k6 B F I K O S, .k6 B F I L M S, .k6 B G I K M O,
  .k6 B G I K O Q, .k6 B G I L M Q, .k6 B G I L M S, .k6 B G I L M T, .k6 B G I L Q S, .k6 B G I L Q T, .k6 B G I L R S, .k6 B G I L S T
]
private def sp37 : List (OrigSpec) := [
  .k6 B G I M O Q, .k6 B G I M O T, .k6 B G I M Q S, .k6 B G I M Q T, .k6 B G I O S T, .k6 B G I Q S T, .k6 B G K M O Q, .k6 B G L M O Q,
  .k6 B G L M O R, .k6 B G L M O S, .k6 B G L M O T, .k6 B G L M Q R, .k6 B G L M Q S, .k6 B G L M Q T, .k6 B G L M R S, .k6 B G L M S T,
  .k6 B G L O Q R, .k6 B G L O R S, .k6 B G L O S T, .k6 B G L Q R S, .k6 B G L Q S T, .k6 B G M Q R S, .k6 B G M Q S T, .k6 B G O Q R S,
  .k6 B I K Q R S, .k6 B L M O R S, .k6 B L M O S T, .k6 B L M Q R S, .k6 B L M Q S T, .k6 B L O Q R S, .k6 B L Q R S T, .k6 B M O Q R S
]
private def sp38 : List (OrigSpec) := [
  .k6 B M Q R S T, .k6 B O Q R S T, .k6 D E G L Q S, .k6 D F I J K M, .k6 D F I L M S, .k6 D F I L M T, .k6 D F I L S T, .k6 D F J K L Q,
  .k6 D F J K L S, .k6 D G I L Q T, .k6 D G I M Q T, .k6 D G L M O T, .k6 D I K O Q T, .k6 D L M O S T, .k6 D L O Q R S, .k6 D O Q R S T,
  .k6 E F I J K L, .k6 E F I J K M, .k6 E F I K M O, .k6 E F I K O S, .k6 E F I K Q S, .k6 E F I K R S, .k6 E F I L M Q, .k6 E F I L M S,
  .k6 E F I L M T, .k6 E F I L Q S, .k6 E F I L Q T, .k6 E F I L R S, .k6 E F I L S T, .k6 E F I M O Q, .k6 E F I M O S, .k6 E F I M Q T
]
private def sp39 : List (OrigSpec) := [
  .k6 E F I O Q T, .k6 E F I O S T, .k6 E F L M O Q, .k6 E F L Q S T, .k6 E F M Q R S, .k6 E F O Q R S, .k6 E G I K L Q, .k6 E G I K M O,
  .k6 E G I K M Q, .k6 E G I K M R, .k6 E G I K M S, .k6 E G I K O Q, .k6 E G I K O S, .k6 E G I K Q S, .k6 E G I K R S, .k6 E G I L M Q,
  .k6 E G I L M S, .k6 E G I L M T, .k6 E G I L Q S, .k6 E G I L Q T, .k6 E G I L R S, .k6 E G I L S T, .k6 E G I M O Q, .k6 E G I M O S,
  .k6 E G I M O T, .k6 E G I M Q S, .k6 E G I M Q T, .k6 E G I M R S, .k6 E G I M S T, .k6 E G I O Q S, .k6 E G I O Q T, .k6 E G I O R S
]
private def sp40 : List (OrigSpec) := [
  .k6 E G I O S T, .k6 E G I Q R S, .k6 E G I Q S T, .k6 E G K M O Q, .k6 E G K M O S, .k6 E G L M O Q, .k6 E G L M O S, .k6 E G L M O T,
  .k6 E G L M Q S, .k6 E G L M Q T, .k6 E G L M R S, .k6 E G L M S T, .k6 E G L O Q S, .k6 E G L O R S, .k6 E G L O S T, .k6 E G L Q R S,
  .k6 E G L Q S T, .k6 E G M O R S, .k6 E G M O S T, .k6 E G M Q R S, .k6 E G M Q S T, .k6 E G O Q R S, .k6 E I K M O Q, .k6 E I K M O S,
  .k6 E I K M Q T, .k6 E I K O Q T, .k6 E I K Q R S, .k6 E I M Q R S, .k6 E I O Q R S, .k6 E I O R S T, .k6 E L M O R S, .k6 E L M O S T
]
private def sp41 : List (OrigSpec) := [
  .k6 E L M Q R S, .k6 E L M Q S T, .k6 E L O Q R S, .k6 E L Q R S T, .k6 E M O Q R S, .k6 E M O R S T, .k6 E M Q R S T, .k6 E O Q R S T,
  .k6 F I L M Q T, .k6 F K O Q R S, .k6 F L O Q R S, .k6 F M O Q R S, .k6 G I K M O Q, .k6 G I K M O S, .k6 G I K M Q T, .k6 G I L M Q S,
  .k6 G I L M Q T, .k6 G I L M R T, .k6 G I L M S T, .k6 G I L Q R S, .k6 G I L Q S T, .k6 G I M O R S, .k6 G I M Q R S, .k6 G I M Q S T,
  .k6 G I O Q R S, .k6 G I O R S T, .k6 G I Q R S T, .k6 G K M Q R S, .k6 G L M O R S, .k6 G L M O S T, .k6 G L M Q R S, .k6 G L M Q S T
]
private def sp42 : List (OrigSpec) := [
  .k6 G L O Q R S, .k6 G L O R S T, .k6 G L Q R S T, .k6 G M O Q R S, .k6 G M O R S T, .k6 G M Q R S T, .k6 G O Q R S T, .k6 I J K L O S,
  .k6 I J K M O S, .k6 I K M O R S, .k6 I K M O S T, .k6 I K M Q R S, .k6 I K M Q S T, .k6 I L M Q R S, .k6 I M Q R S T, .k6 I O Q R S T,
  .k6 K O Q R S T, .k6 L M O Q R S, .k6 L M O R S T, .k6 L M Q R S T, .k6 L O Q R S T, .k6 M O Q R S T, .j44 A G B E D F, .j35 A G B D E F,
  .j35 A G E B D F, .j35 A I G B D E, .j35 A I G D E F, .j44 A K B D F G, .j44 A K B E D F, .j44 A K B G D E, .j44 A K E G B D, .j44 A K E G B F
]
private def sp43 : List (OrigSpec) := [
  .j44 A K E G D F, .j44 A K E I B D, .j44 A K G I B D, .j44 A K G I D E, .j44 A L B D F G, .j44 A L B D J K, .j44 A L B E J K, .j44 A L B G D E,
  .j44 A L B G J K, .j44 A L D E F G, .j44 A L D E J K, .j44 A L D F J K, .j44 A L D G J K, .j44 A L E G J K, .j35 A L B B D E, .j35 A L B D E G,
  .j35 A L B D E I, .j35 A L B D E K, .j35 A L B D F G, .j35 A L B D F K, .j35 A L B E G I, .j35 A L B F J K, .j35 A L E B D F, .j35 A L E B D G,
  .j35 A L E B D I, .j35 A L E B D K, .j35 A L E D F G, .j35 A L G B D E, .j35 A L G B D I, .j35 A L G B D K, .j35 A L G B E F, .j35 A L G B E I
]
private def sp44 : List (OrigSpec) := [
  .j35 A L G B J K, .j35 A L G D J K, .j35 A L G E F I, .j44 A M B L J K, .j44 A M E L J K, .j35 A M B D E G, .j35 A M B F G K, .j35 A M B G I L,
  .j35 A M E B D G, .j35 A M E B G L, .j35 A M E G I L, .j35 A M G B D E, .j35 A M G G I L, .j35 A M L B D E, .j35 A M L B G I, .j35 A M L E G I,
  .j35 A O B D E G, .j35 A O B D E I, .j35 A O E B D G, .j35 A O E B F G, .j35 A O G B D E, .j35 A O L B D E, .j35 A O L B E I, .j35 A O L B G I,
  .j35 A O L B G K, .j35 A O L E G I, .j35 A O M B E L, .j35 A O M B G L, .j35 A O M E G I, .j35 A Q O B D E, .j35 A Q O B E L, .j35 A Q O B L M
]
private def sp45 : List (OrigSpec) := [
  .j35 A Q O E L M, .j35 A Q O G L M, .j35 B I G D E F, .j44 B J D F D E, .j44 B K E G D F, .j44 B K E G D J, .j44 B K E G F J, .j44 B K E I D F,
  .j44 B K E I D J, .j44 B K G I D E, .j44 B K G I D F, .j44 B K G I D J, .j35 B K I D E F, .j44 B L D F J K, .j44 B L E F J K, .j44 B L E G D F,
  .j35 B L E D E G, .j35 B L E D F G, .j35 B L E D F I, .j35 B L E D F K, .j35 B L E D G I, .j35 B L E D I K, .j35 B L E D J K, .j35 B L E E G I,
  .j35 B L E F I K, .j35 B L E G I K, .j35 B L G D E F, .j35 B L G D E G, .j35 B L G D E I, .j35 B L G D E K, .j35 B L G D F G, .j35 B L G D F I
]
private def sp46 : List (OrigSpec) := [
  .j35 B L G D F K, .j35 B L G D I K, .j35 B L G D J K, .j35 B L G E F I, .j35 B L G E G I, .j35 B L G E I K, .j44 B M E G D I, .j44 B M E G J K,
  .j44 B M E L D I, .j44 B M E L J K, .j44 B M G L F K, .j44 B M G L I K, .j44 B M G L J K, .j35 B M E D F G, .j35 B M E D I K, .j35 B M E D I L,
  .j35 B M E F I L, .j35 B M E G I K, .j35 B M E G I L, .j35 B M G D E F, .j35 B M G D E L, .j35 B M G D F I, .j35 B M G D I L, .j35 B M L D E G,
  .j35 B M L D F G, .j35 B M L D F I, .j35 B M L D F K, .j35 B M L D I K, .j35 B M L E F I, .j35 B M L E F K, .j35 B M L E G I, .j44 B O E I J M
]
private def sp47 : List (OrigSpec) := [
  .j44 B O E L D F, .j44 B O E L F K, .j44 B O E L G I, .j44 B O G L D I, .j44 B O G L E K, .j44 B O G L F I, .j44 B O G L F K, .j44 B O G M E I,
  .j44 B O L M E F, .j44 B O L M G I, .j35 B O G D E F, .j35 B O G D F M, .j35 B O G G L M, .j35 B O L D E F, .j35 B O L D E G, .j35 B O L D E I,
  .j35 B O L D E M, .j35 B O L D F G, .j35 B O L D F I, .j35 B O L D F K, .j35 B O L D F M, .j35 B O L D G I, .j35 B O L D G K, .j35 B O L E G I,
  .j35 B O L G I M, .j35 B O L G K M, .j35 B O L I K M, .j35 B O M D E G, .j35 B O M D E I, .j35 B O M D E L, .j35 B O M D F I, .j35 B O M D G I
]
private def sp48 : List (OrigSpec) := [
  .j35 B O M E G I, .j35 B O M E I K, .j35 B O M F I K, .j35 B O M G I K, .j35 B Q D F G L, .j35 B Q E D I L, .j35 B Q E F K O, .j35 B Q E G I L,
  .j35 B Q E G L O, .j35 B Q G D F L, .j35 B Q G D I L, .j35 B Q G E K O, .j35 B Q L D E G, .j35 B Q L D F I, .j35 B Q L E K O, .j35 B Q L G I M,
  .j35 B Q L G I O, .j35 B Q L G K O, .j35 B Q M D E G, .j35 B Q M D E L, .j35 B Q M D F I, .j35 B Q M D K O, .j35 B Q M E I L, .j35 B Q M G I K,
  .j35 B Q M G I L, .j35 B Q M G K O, .j35 B Q O D E G, .j35 B Q O D L M, .j35 B Q O E G I, .j35 B Q O E L M, .j35 B Q O G I K, .j35 B Q O G L M
]
private def sp49 : List (OrigSpec) := [
  .j44 B S G L E G, .j44 D K E G F J, .j44 D K E G G J, .j44 D K E I F J, .j44 D K E I G J, .j44 D K F I I J, .j44 D K G I F J, .j44 D L E F J K,
  .j44 D L E G F I, .j44 D L E G J K, .j35 D L E F G K, .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G I K, .j35 D L E I J K, .j35 D L G F J K,
  .j35 D L G I J K, .j35 D L I F J K, .j44 D M E F J K, .j44 D M E I J K, .j44 D M E L F G, .j44 D M E L F I, .j44 D M E L G I, .j44 D M E L G K,
  .j44 D M E L I K, .j44 D M E L J K, .j44 D M F I J K, .j44 D M F L J K, .j44 D M G I J K, .j44 D M G L J K, .j35 D M E F G L, .j35 D M E F I L
]
private def sp50 : List (OrigSpec) := [
  .j35 D M E G I L, .j35 D M G F J K, .j35 D M L F G K, .j35 D M L F I K, .j35 D M L F J K, .j44 D O E I J M, .j44 D O E L F G, .j44 D O E L F I,
  .j44 D O E L G I, .j44 D O E L G K, .j44 D O E L J M, .j44 D O E L K M, .j44 D O E M G I, .j44 D O F I J M, .j44 D O G L J M, .j44 D O I L K M,
  .j35 D O E F L M, .j35 D O E G I M, .j44 D Q E I K O, .j44 D Q E L K O, .j44 D Q E M G I, .j44 D Q E M K O, .j44 D Q E O G I, .j44 D Q E O G K,
  .j44 D Q E O I K, .j44 D Q E O K M, .j44 D Q F I J O, .j44 D Q F K J M, .j44 D Q F O J M, .j44 D Q G I J M, .j44 D Q G L J O, .j44 D Q G L K O
]
private def sp51 : List (OrigSpec) := [
  .j44 D Q G M K O, .j44 D Q G O I K, .j44 D Q I M F O, .j44 D Q L O G J, .j35 D Q E F G L, .j35 D Q E F I L, .j35 D Q E G I M, .j35 D Q E G I O,
  .j35 D Q E J K L, .j35 D Q E K M O, .j35 D Q O G I M, .j35 D Q O G L M, .j44 D R E O G I, .j44 D R E O J M, .j44 D R E Q G I, .j44 D R F I J M,
  .j44 D R G I J M, .j44 D R I L J M, .j44 D R K O F J, .j44 D R K O F K, .j35 D S E F I L, .j35 D S E G I O, .j35 D S E G I Q, .j35 D S E G L O,
  .j35 D S E J K L, .j35 D S E K M Q, .j35 D S Q F L M, .j35 D S Q G I M, .j35 D S Q G I O, .j44 E K G I F J, .j35 E L F I J K, .j35 E L G F G K
]
private def sp52 : List (OrigSpec) := [
  .j35 E L G F I K, .j35 E L G F J K, .j35 E L G I J K, .j35 E L I F J K, .j44 E M F I J K, .j44 E M F L J K, .j44 E M G I I L, .j44 E M G I J K,
  .j44 E M G L F I, .j44 E M G L F K, .j44 E M G L I K, .j44 E M G L J K, .j44 E M I L J K, .j35 E M G F I K, .j35 E M G F I L, .j35 E M G F J K,
  .j35 E M L F I K, .j35 E M L F J K, .j35 E M L G I K, .j35 E M L G I L, .j35 E M L G J K, .j35 E M L I J K, .j44 E O F L K M, .j44 E O F M I K,
  .j44 E O G I F K, .j44 E O G I K M, .j44 E O G L F I, .j44 E O G L F K, .j44 E O G L I K, .j44 E O G L J M, .j44 E O G L K M, .j44 E O G M F I
]
private def sp53 : List (OrigSpec) := [
  .j44 E O G M F K, .j44 E O G M I K, .j44 E O I L F I, .j44 E O I L F K, .j44 E O I L G I, .j44 E O I L G K, .j44 E O I L J M, .j44 E O L M F I,
  .j44 E O L M G I, .j44 E O L M G K, .j44 E O L M I K, .j35 E O G F I M, .j35 E O G F K M, .j35 E O G G L M, .j35 E O G I K M, .j35 E O L F G K,
  .j35 E O L F I K, .j35 E O L F I M, .j35 E O L F J M, .j35 E O L G I K, .j35 E O L G I M, .j35 E O L G K M, .j35 E O L I K M, .j35 E O M F I K,
  .j35 E O M G I K, .j44 E Q F L K O, .j44 E Q F M I K, .j44 E Q F M K O, .j44 E Q F O I K, .j44 E Q F O J M, .j44 E Q G I J O, .j44 E Q G I K O
]
private def sp54 : List (OrigSpec) := [
  .j44 E Q G K F J, .j44 E Q G L J O, .j44 E Q G L K M, .j44 E Q G L K O, .j44 E Q G M F I, .j44 E Q G M I L, .j44 E Q G M K O, .j44 E Q G O F G,
  .j44 E Q G O F I, .j44 E Q G O F J, .j44 E Q G O F K, .j44 E Q G O I K, .j44 E Q G O J M, .j44 E Q G O K M, .j44 E Q G O L M, .j44 E Q I M K O,
  .j44 E Q I O F J, .j44 E Q L M G I, .j44 E Q L M K O, .j44 E Q L O F I, .j44 E Q L O F J, .j44 E Q L O F K, .j44 E Q L O F M, .j44 E Q L O G I,
  .j44 E Q L O G K, .j44 E Q L O I K, .j44 E Q L O I M, .j44 E Q L O K M, .j44 E Q M O G I, .j35 E Q G F I L, .j35 E Q G F I M, .j35 E Q G F I O
]
private def sp55 : List (OrigSpec) := [
  .j35 E Q G F K O, .j35 E Q G F L M, .j35 E Q G I K O, .j35 E Q G I L M, .j35 E Q G J K L, .j35 E Q G J K M, .j35 E Q G K M O, .j35 E Q G L M O,
  .j35 E Q L F I O, .j35 E Q L F K O, .j35 E Q L G I L, .j35 E Q L G I M, .j35 E Q L G I O, .j35 E Q L G K O, .j35 E Q L I K M, .j35 E Q L I K O,
  .j35 E Q M F G K, .j35 E Q M F I L, .j35 E Q M F I O, .j35 E Q M G I K, .j35 E Q M G I L, .j35 E Q M G I O, .j35 E Q M G K O, .j35 E Q M G L O,
  .j35 E Q M I K O, .j35 E Q O F I K, .j35 E Q O G I K, .j35 E Q O G I L, .j35 E Q O G I M, .j35 E Q O G L M, .j44 E R G O F I, .j44 E R G Q F I
]
private def sp56 : List (OrigSpec) := [
  .j44 E R I K F I, .j44 E R I K L O, .j44 E R I L J M, .j44 E R L O F I, .j44 E R L O G I, .j44 E R L Q F I, .j44 E R L Q G I, .j35 E R L F I M,
  .j35 E R L F J M, .j44 E S G L L O, .j44 E S L M K O, .j44 E S L O F G, .j35 E S G F I L, .j35 E S G F I O, .j35 E S G F I Q, .j35 E S G F L Q,
  .j35 E S G F M Q, .j35 E S G F M R, .j35 E S G I K O, .j35 E S G I L M, .j35 E S G I L Q, .j35 E S G I M R, .j35 E S G I O R, .j35 E S G K M Q,
  .j35 E S G K O Q, .j35 E S G L M O, .j35 E S G L M Q, .j35 E S G L O R, .j35 E S G L Q R, .j35 E S G M Q R, .j35 E S G O Q R, .j35 E S I K M Q
]
private def sp57 : List (OrigSpec) := [
  .j35 E S L F I L, .j35 E S L F I O, .j35 E S L F I Q, .j35 E S L G I L, .j35 E S L G I O, .j35 E S L G I Q, .j35 E S L G I R, .j35 E S L G M Q,
  .j35 E S L I K Q, .j35 E S L I K R, .j35 E S L I Q R, .j35 E S L O Q R, .j35 E S M F I O, .j35 E S M F I Q, .j35 E S M G I O, .j35 E S M G I Q,
  .j35 E S M G K Q, .j35 E S M G L O, .j35 E S M G L Q, .j35 E S M L Q R, .j35 E S O G I R, .j35 E S O I K R, .j35 E S Q F I L, .j35 E S Q F I M,
  .j35 E S Q F I O, .j35 E S Q G I L, .j35 E S Q G I O, .j35 E S Q G I R, .j35 E S Q G L M, .j35 E S Q G L O, .j35 E S Q I K R, .j35 E S Q I M R
]
private def sp58 : List (OrigSpec) := [
  .j35 E S Q L M O, .j35 E S Q L O R, .j35 E S Q M O R, .j35 E S Q M Q R, .j35 E S Q O Q R, .j44 E T L O Q S, .j35 E T G I L M, .j35 E T G I L Q,
  .j35 E T G I L S, .j35 E T G I M O, .j35 E T G K M Q, .j35 E T G K O Q, .j35 E T G L M O, .j35 E T G L M Q, .j35 E T G L M S, .j35 E T G L O S,
  .j35 E T G L Q S, .j35 E T L F I L, .j35 E T L M O S, .j35 E T L M Q S, .j35 E T M L M Q, .j35 E T M L O S, .j35 E T M L Q S, .j35 E T O L M Q,
  .j35 E T O L O S, .j35 E T O Q R S, .j35 E T Q L M O, .j35 E T Q L M S, .j35 E T Q L O S, .j35 E T Q L Q S, .j35 E T Q O R S, .j35 E T S G I L
]
private def sp59 : List (OrigSpec) := [
  .j35 E T S G L O, .j35 E T S L M O, .j35 E T S L M Q, .j35 E T S L M R, .j35 E T S L O R, .j35 E T S M Q R, .j35 E T S O Q R, .j44 F K G I I J,
  .j35 F L G I J K, .j44 F M G I J K, .j44 F M G L I K, .j44 F M G L J K, .j44 F M I L J K, .j44 F M K L J K, .j44 F O G I J M, .j44 F O G I K M,
  .j44 F O G L I K, .j44 F O G L I M, .j44 F O G L J M, .j44 F O G L K M, .j44 F O G M I K, .j44 F O I L J M, .j44 F O I L K M, .j35 F O K I K M,
  .j35 F O L I K M, .j44 F Q G I I K, .j44 F Q G I I L, .j44 F Q G I J M, .j44 F Q G I J O, .j44 F Q G I K O, .j44 F Q G L J O, .j44 F Q G L K O
]
private def sp60 : List (OrigSpec) := [
  .j44 F Q G M K O, .j44 F Q G O I K, .j44 F Q G O I M, .j44 F Q G O J M, .j44 F Q G O K M, .j44 F Q G O L M, .j44 F Q I L J K, .j44 F Q I L K O,
  .j44 F Q I M J O, .j44 F Q I M K O, .j35 F Q G I K M, .j35 F Q G I K O, .j35 F Q G I L M, .j35 F Q G J K L, .j35 F Q G K M O, .j35 F Q G L M O,
  .j35 F Q I J K L, .j44 F R G I J M, .j44 F R I L J M, .j44 F R I L K Q, .j44 F R I O J M, .j44 F R I O K M, .j44 F R L Q J M, .j44 F S G I K O,
  .j44 F S G I K R, .j44 F S G L K Q, .j44 F S G M I L, .j44 F S G M L O, .j44 F S G Q I L, .j44 F S G Q I R, .j44 F S G Q K R, .j44 F S G Q L M
]
private def sp61 : List (OrigSpec) := [
  .j44 F S G Q L O, .j44 F S I L K O, .j44 F S I M K R, .j44 F S I O K R, .j44 F S I Q K R, .j44 F S L O K R, .j44 F S L Q K R, .j44 F S M O K R,
  .j44 F S M Q K R, .j35 F S G I K O, .j35 F S G I K R, .j35 F S G I L M, .j35 F S G I L Q, .j35 F S G I L R, .j35 F S G K M O, .j35 F S G K M Q,
  .j35 F S G K O Q, .j35 F S G K Q R, .j35 F S G L M O, .j35 F S G L M Q, .j35 F S G L M R, .j35 F S G L O R, .j35 F S G L Q R, .j35 F S G M Q R,
  .j35 F S G O Q R, .j35 F T G I L Q, .j35 F T G I L S, .j35 F T G I M Q, .j35 F T G I M S, .j35 F T G I O S, .j35 F T G I Q S, .j35 F T G K O Q
]
private def sp62 : List (OrigSpec) := [
  .j35 F T G L M O, .j35 F T G L M Q, .j35 F T G L M S, .j35 F T G L O S, .j35 F T G L Q S, .j44 G M K L I L, .j44 G M K L J K, .j44 G O I L K M,
  .j44 G O L M I K, .j35 G O L I K M, .j44 G Q L M I K, .j44 G Q L M I O, .j44 G Q L M K O, .j44 G Q L O I K, .j44 G Q L O I M, .j44 G Q L O K M,
  .j35 G Q L I K M, .j35 G Q L I K O, .j35 G Q L I M O, .j35 G Q L K M O, .j35 G Q M I K O, .j44 G R L Q I L, .j44 G R L Q J M, .j44 G R M O I M,
  .j44 G S L M K O, .j44 G S L M K R, .j44 G S L Q K R, .j35 G S L I M O, .j35 G S L I M Q, .j35 G S L I M R, .j35 G S L I O R, .j35 G S L I Q R
]
private def sp63 : List (OrigSpec) := [
  .j35 G S L K M O, .j35 G S L K M Q, .j35 G S L K O Q, .j35 G S L K Q R, .j35 G S L M O R, .j35 G S L M Q R, .j35 G S L O Q R, .j35 G S M I L Q,
  .j35 G S M I Q R, .j35 G S M L O R, .j35 G S O L M Q, .j35 G S Q I K R, .j35 G S Q I L M, .j35 G S Q I O R, .j35 G S Q K M R, .j35 G S Q K O Q,
  .j35 G S Q L M O, .j35 G S Q L O R, .j35 G S Q O Q R, .j44 G T Q S L O, .j35 G T L I L M, .j35 G T L I L S, .j35 G T L I M O, .j35 G T L I M Q,
  .j35 G T L I M S, .j35 G T L I O S, .j35 G T L I Q S, .j35 G T L K M O, .j35 G T L K O Q, .j35 G T L M O R, .j35 G T L M O S, .j35 G T L M Q S
]
private def sp64 : List (OrigSpec) := [
  .j35 G T L Q R S, .j35 G T M I L M, .j35 G T M I Q S, .j35 G T M L M S, .j35 G T M L O S, .j35 G T M L Q S, .j35 G T O L M Q, .j35 G T O Q R S,
  .j35 G T Q I L M, .j35 G T Q I M S, .j35 G T Q I O R, .j35 G T Q K O Q, .j35 G T Q L M O, .j35 G T Q L M S, .j35 G T Q L O S, .j35 G T Q L Q S,
  .j35 G T Q O R S, .j35 G T S I L M, .j35 G T S I L Q, .j35 G T S I L R, .j35 G T S I M R, .j35 G T S I O R, .j35 G T S L M O, .j35 G T S L M Q,
  .j35 G T S L M R, .j35 G T S L O R, .j35 G T S L O S, .j35 G T S O Q R, .j44 I M K L J K, .j35 I O L J K L, .j35 I O L J K M, .j44 I Q L M J O
]
private def sp65 : List (OrigSpec) := [
  .j44 I Q L M K O, .j44 I Q L O J K, .j44 I Q L O J M, .j44 I Q L O K M, .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L K M O, .j35 I Q M J K L,
  .j44 I R L M K Q, .j44 I R L O K M, .j44 I R L O K Q, .j44 I R L O M Q, .j44 I R L Q J M, .j44 I R L Q K M, .j44 I R L Q M O, .j44 I S K Q Q R,
  .j44 I S L M J R, .j44 I S L M K O, .j44 I S L M K Q, .j44 I S L M K R, .j44 I S L M Q R, .j44 I S L O K Q, .j44 I S L O K R, .j44 I S L O Q R,
  .j44 I S L Q K M, .j44 I S L Q K R, .j44 I S L Q O R, .j44 I S M O K Q, .j44 I S M O K R, .j44 I S M O Q R, .j44 I S M Q K R, .j44 I S M Q O R
]
private def sp66 : List (OrigSpec) := [
  .j44 I S O Q J R, .j35 I S L J Q R, .j35 I S L K M O, .j35 I S L K M Q, .j35 I S L K M R, .j35 I S L K O Q, .j35 I S L K Q R, .j35 I S L M O R,
  .j35 I S L M Q R, .j35 I S L O Q R, .j35 I S M O Q R, .j35 I S O J O R, .j35 I S O K M R, .j35 I S Q K M R, .j35 I S Q M O R, .j35 I S Q O Q R,
  .j44 I T L O M R, .j44 I T L O Q R, .j44 I T L O R S, .j44 I T L Q O R, .j44 I T L Q R S, .j44 I T L S K M, .j44 I T L S O R, .j44 I T L S Q R,
  .j44 I T M O L M, .j44 I T M O Q R, .j44 I T M O R S, .j44 I T M Q O R, .j44 I T M Q R S, .j44 I T M S O R, .j44 I T O Q R S, .j44 I T O S M R
]
private def sp67 : List (OrigSpec) := [
  .j44 I T O S Q R, .j44 I T Q S O R, .j35 I T L K M Q, .j35 I T L K O Q, .j35 I T L K Q R, .j35 I T L O R S, .j35 I T L Q R S, .j35 I T S M O R,
  .j44 J Q K O K L, .j44 J Q K O L M, .j44 J R K O K L, .j44 J R K O K M, .j44 K S L M O Q, .j44 K S L M Q R, .j44 K S L O Q R, .j44 K S L Q M R,
  .j44 K S M O Q R, .j44 K T L M O Q, .j44 K T L M Q S, .j44 K T L S Q R, .j44 K T M S Q R, .j44 K T Q R O Q, .j35 L S M O Q R, .j35 L S O M Q R,
  .j35 L S Q M O R, .j35 L S Q O Q R, .j44 L T Q S M R, .j44 L T Q S O Q, .j44 L T Q S O R, .j35 L T M O R S, .j35 L T O Q R S, .j35 L T Q M O R
]
private def sp68 : List (OrigSpec) := [
  .j35 L T Q M R S, .j35 L T Q O R S, .j35 L T S M O R, .j35 L T S M Q R, .j35 L T S O Q R, .j35 M S Q O Q R, .j35 M S R O Q R, .j44 M T O Q R S,
  .j44 M T O S Q R, .j44 M T Q R O R, .j44 M T Q S O R, .j44 M T R S O R, .j35 M T O Q R S, .j35 M T Q O R S, .j35 M T S O Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16)))))) (.node (.node (.node (.node (.leaf sp17) (.leaf sp18)) (.node (.leaf sp19) (.leaf sp20))) (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.leaf sp24)))) (.node (.node (.node (.leaf sp25) (.leaf sp26)) (.node (.leaf sp27) (.leaf sp28))) (.node (.node (.leaf sp29) (.leaf sp30)) (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33))))))) (.node (.node (.node (.node (.node (.leaf sp34) (.leaf sp35)) (.node (.leaf sp36) (.leaf sp37))) (.node (.node (.leaf sp38) (.leaf sp39)) (.node (.leaf sp40) (.leaf sp41)))) (.node (.node (.node (.leaf sp42) (.leaf sp43)) (.node (.leaf sp44) (.leaf sp45))) (.node (.node (.leaf sp46) (.leaf sp47)) (.node (.leaf sp48) (.node (.leaf sp49) (.leaf sp50)))))) (.node (.node (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.leaf sp54))) (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.node (.leaf sp58) (.leaf sp59))))) (.node (.node (.node (.leaf sp60) (.leaf sp61)) (.node (.leaf sp62) (.leaf sp63))) (.node (.node (.leaf sp64) (.leaf sp65)) (.node (.leaf sp66) (.node (.leaf sp67) (.leaf sp68)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N B E G,P M O S,P R S T,N M O Q,P F I L,N L M Q,N G M Q],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k D D D,k D D A,k E F M,k B S D,k E B I,k D I K,k A L O,k B S B,k F Q M,k F R R,k G D D,k G D T,k G G M,k D T T,k D I E,k I S B,k E E F,k G S K,k D S R,k I G F,k K J I,k B S I,k J I B,k E I M]), ([P M O S,N L M Q,P R S T,P F I L,N M O Q,N G M Q,P G I M],[k A A D,k A A E,k A A K,k A A O,k K L T,k E F M,k B S D,k B S B,k F Q M,k G F R,k G S S,k D Q D,k D F O,k F E J,k G S J,k K A S,k D Q K]),
  ([P E G L,N B L M,N D G M,N F I Q,N M O Q,N M O S,P M O T,P G I M,P D E G],[k A A G,k A A K,k A A L,k A A Q,k A A S,k E G S,k F E J,k E B I,k B B S,k K A I,k K A O,k E A T,k K F R,k E E F,k D J F,k I G B,k G S L,k B S I]), ([N D F I,P E F I,N E G O,N M O S,N F I Q,N I M Q],[k A A G,k D J F,k D J A,k K F R,k I O O]),
  ([N B L M,N D F J,P M O T,P D E G,N L M Q,P D F I,P F I M,N D G M,N F I Q,N M O Q,N M O S,P G I M],[k A A K,k G S L,k D E S,k K M B,k B S I,k D Q D,k E I E,k F A S,k J G Q,k G K O,k D I E]), ([N I M O,P D F I,N L M Q,P D E G,P M O T,P F I L,P E F I,N D G M,N F I Q,N M O Q,N M O S,P G I M,N E G M,P I K O],[k A A E,k A A K,k A A L,k A A Q,k E A T,k B I D,k E F M,k F D K,k E B I,k E E F,k I G B,k I L T,k K M E,k B T G,k E M R,k G J T,k D Q D,k F O M,k G Q T,k B S I,k E I E,k G J S,k J G Q,k D I E]),
  ([P E F I,N D G M,N I M Q,P F I L,P E I L,N L M Q,P M O T,N M O Q,N M O S,N E G M,N K O Q,N G M Q],[k A A B,k A A D,k A A K,k A A L,k A A S,k A A T,k D L B,k D G A,k I R F,k D R I,k E B G,k I L R,k D S K,k B G O,k F F J,k E A G,k B G M,k F E O,k K M D,k K M F,k F O B,k K A I,k B T D,k F E J,k E M F,k D Q D,k I L B,k A G L,k A I J,k G Q Q,k G Q T,k D G J,k B S I,k J G L,k E I E]), ([P D E F,N L M Q,P L M O,P M O T],[k A A D,k A A K,k A A T,k D M D,k F D B,k F D J,k D T L,k J R A,k F O M,k D O A,k G Q M]),
  ([P G L M,N I M Q,P F I L,P E I L,N L M Q,P M O T,N M O Q,N M O S,N K O Q,N G M Q],[k A A B,k A A D,k A A E,k A A L,k A A T,k E F M,k D A T,k A T J,k B F M,k F R O,k G B J,k K M I,k A T I,k B F L,k G J Q,k G J R,k D F A,k E R R,k E S T,k K M G]), ([N D G M,P M O T,N L M Q,N M O S,N I M Q,P F I L,P E I L,N M O Q,N K O Q,N G M Q],[k A A B,k A A D,k A A E,k A A G,k A A L,k A A T,k D L D,k D B I,k K M J,k E F M,k E B G,k A T J,k D I K,k D S K,k D K S,k D T L,k K M I,k A T I,k A K S,k D F A,k K M G,k A J B,k E S T,k D A G,k G A K,k K F R,k D K L,k I S B,k A J O,k E T I,k F L L,k I E Q,k G K J,k G Q B,k B S I]),
  ([P G M O,P E G M,N M O S,P M O T,P G I M,N E M Q,P D G M],[k A A D,k A A G,k A A K,k A A T,k A Q R,k E S T,k E R R,k A Q Q,k D A G,k B T R,k F G B,k G A K,k I I F,k K F R,k D S R]), ([N B D G,P G I Q,P M O T,N M O Q,N E M Q],[k A A D,k A A K,k D B F,k A D L,k I I F,k D D A,k F G B,k I S Q]),
  ([P E L M,N D F J,P F G L,P D G L,P B D G,P L M O,P M O T],[k A A D,k A A T,k E T I,k F L L,k D I K,k G K J,k G Q B,k B S I]), ([P E G M,P M O T,P E G L,N L M Q,P F G L,P D G L,N M O Q,N K O Q,P B G L,N E M Q,N M O S,P G I O,P G I M,P D G M],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A S,k A A T,k K M L,k E F M,k E B G,k B B S,k D I K,k B E F,k K M I,k K F R,k D S R,k K M M,k A E L,k F J R,k I G D,k D T G,k B F E,k E E F,k I G F,k K M O,k I M B,k I S B,k B T G,k D F O,k G J T,k G S J,k E M R]),
  ([P M Q R,N M O Q,N K O Q,P G I O,P F I L,P E I L,P R S T],[k A A G,k A A K,k A A T,k G E I,k G G G,k G G S,k G I E,k K L Q,k D S K,k K M A,k K M J,k K M K,k D E I,k D K S,k D Q D,k D T L,k K M Q,k D D D,k D Q K,k A D L,k F J K]), ([P A B D,N I M Q,P R S T,P L M Q,P D G I,P G I M,P E L O,P D E O,N A O Q],[k A A G,k A A K,k A A T,k E I J,k E J A,k G M R,k I F I,k J I L,k J I J,k I J S,k K I Q,k D S T])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N B D G,N B O Q,P R S T,N A O Q,N L O Q,N E O Q,N M Q R,N D O Q],[k A A D,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k D B F,k E F S,k D L J,k A D L,k E B I,k K E E,k D A K,k D D M,k A K Q,k D D A,k E E I,k A E B,k I J O,k J J L,k J J O,k I J M,k B L D,k B L B,k D S R,k I I I,k I S J,k K M S,k B S I,k G J F,k I G F,k I D O]), ([P E F I,N I R S,N M Q R,N A O Q,N L O Q,N B O Q,P B D F,N E F J,N E L Q,N L Q R],[k A A D,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k J B G,k E F S,k E A O,k D M M,k D R J,k K E E,k D S T,k D J G,k F D K,k E E I,k J B I,k G Q T,k B T G,k J J L,k D F O,k I D T,k I L O,k E O Q,k G J T,k J R S,k G M T,k E B B,k G S L]),
  ([P D E F,P J K M,N B O Q,P L M Q,N G O Q],[k A A D,k A A K,k A A L,k A A Q,k A A T,k D R J,k E B I,k D M D,k F D B,k F D E,k J J O,k J L G,k I D T,k I L G,k G Q M]), ([N D F I,N I M Q,P E F I,N E G Q,P R S T,P L M Q,P G L M,P D E G,N G O Q,N I Q R],[k A A G,k A A K,k D J F,k I R K,k F E O,k K B I,k K B J,k K I Q,k J A T,k D J G]),
  ([P A B D,N A G L,N G O Q,P L M Q,P J K M,P D E G],[k A A K,k A A L,k A A Q,k E I A,k G K O,k D L Q,k I R S,k I F L]), ([P G L M,N E O Q,P R S T,P L M Q,N G O Q,P J K M,P F I L,N B O Q,N I L Q,N D O Q,N A O Q],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A T,k B F S,k J A R,k I D T,k K O B,k I J O,k G O B,k D L Q,k E B I,k A T J,k B D T,k I E L,k I E T,k A T I,k G F M,k I D M,k K O E,k D F A,k B S I,k G Q T,k I F M,k K O D,k I S S]),
  ([P D E G,N L O Q,P R S T,N A O Q,P E G L,N M Q R,N D E F,N D F J,P L M O,P D G L,N B O Q],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A J A,k E F S,k E D F,k E G S,k F E F,k F E J,k G Q A,k I D M,k D J I,k D R J,k K E E,k A T J,k F F K,k F D S,k B S I,k K B A,k E E I,k A T I,k I L J,k I M B,k D F A,k J R S,k B T G,k J A T,k B L D,k E B B,k G J T,k B L B,k G M T,k G S L,k G S Q,k D J F,k D J G,k B S O,k I S E,k K I D,k E L A]), ([N D F I,N M Q R,N A O Q,N L O Q,N B O Q,P E F I,P R S T,P E L O,P F G L,N B E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k F S A,k E F S,k E B I,k K E E,k D I K,k B T M,k D B B,k E E I,k G I I,k G K M,k G Q B,k G O A,k E L A,k G M S,k I M B,k K I D,k K K S,k K O A]),
  ([P B D F,N B E G,P J K M,N A O Q,P L M Q,N B O Q,P D F I,P F I M,P F G L],[k A A D,k A A L,k A A Q,k A A T,k G S L,k E B I,k A K A,k D D M,k G M T,k G Q B,k A E S,k A B I,k I D R,k B S O,k I M B]), ([P O Q R,P R S T],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k F B T,k F R B,k F R T,k G E J,k G G I,k G G T,k G I A,k G I F,k G I G,k D E R,k D L Q,k D R J,k E B I,k A T J,k B K D,k D S M,k D R B,k E A O,k K E E,k E F M,k A T I,k K M R,k E E I,k E F S,k K M T,k J J L,k K O B,k K O F,k D F A,k G R Q,k I F R,k I L O,k J J O,k A E L,k I D O,k I G F,k K O G,k D F O,k J A Q,k B L D,k E B B,k B L B,k D S R,k I D Q,k I S J,k K O I,k K O J,k B S I,k E I J,k G K J,k I F G,k G O A]),
  ([P E L M,N E M O,P A B D,P D G L,N I M Q,P L M Q,P M Q T,P Q S T],[k A A D,k A A K,k A A O,k A A T,k E T K,k J I F,k G E B,k G K J,k E I R,k K F T,k D B F,k D S O,k I G Q]), ([P M O R,P E G L,P D F I,P B D F,P L M Q,P A D E,P G I M,N G L T,N E L M,P G I O,P R S T],[k A A D,k A A G,k A A O,k G I E,k G I D,k K L R,k I O K,k K A J,k D F O,k E B B,k G J T,k G S L,k E O A]),
  ([P D G L,P B D F,P D F I,P L M Q,N E L M,P R S T,P J K M,P B D I,P B D G],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K O K,k F J A,k K D S,k D B A,k D R J,k E B I,k E D G,k F G T,k A K A,k D M D,k B O I,k E E M,k E G G,k G L F,k I L O,k I M B,k J J L,k J J O,k I M F,k E A J,k A T M,k F D B,k F G L,k F G O,k B I J,k F I E,k B T G,k J S D,k K J G,k D S O,k K O M,k D R O,k E B A,k G S L,k E M O,k A B G,k G J T,k B S Q,k D F O,k F K O]), ([P L M O,P B D F,P D F I,P J K M,P M O Q,P G L M],[k A A I,k A A L,k A A Q,k F O J,k B J I,k E B I,k G Q T,k J J Q]),
  ([N A B D,N E L M,P D F I,P L M Q,P R S T,P J K M],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k K O K,k I M G,k K D S,k D L Q,k D R J,k E B I,k E D G,k D S I,k E G G,k F F J,k I M B,k I M F,k A J E,k A I J,k A I Q,k B S K,k B S I,k B S J,k K O O,k I F R,k K O Q,k D R O,k K L R,k F O R,k G F A,k G Q T,k E A K]), ([P M Q T,N E L Q,P I O Q,P R S T,N E L T,P A B D,P J K M,P L M Q,P A G L],[k A A D,k A A K,k A A L,k A A O,k A A Q,k A A T,k F B A,k D R J,k E B I,k A T J,k D M D,k I L O,k J J O,k A T I,k E G Q,k E G S,k A T M,k D F A,k D F O,k J I B,k I T Q,k K J G,k D S O])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N E L M,P D F I,P J K M,P L M Q,P R S T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K O K,k K O R,k F R E,k K D S,k D E R,k D L Q,k D R J,k E B I,k D M D,k B O I,k E E M,k E G G,k G R L,k I F L,k E G Q,k A D Q,k E I K,k E I M,k G K O,k D F A,k E J T,k I M A,k E A J,k B I J,k K O S,k K L R,k D M B,k B J I,k F A Q,k J J Q,k I L O,k J I B,k E G S,k K J G,k D F O,k D S O,k I T Q]), ([P L M O,P E L M,P R S T,P I O Q,P J K M,P D F I,P E O Q,N D F J],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k A R T,k K O K,k B J I,k K D S,k D J I,k D L Q,k A R F,k E G G,k J J L,k J J Q,k G D R,k E T F,k F L J,k I T J,k D S O,k G Q D,k B S I,k E I B,k E I S,k D F O,k I E K,k G A I,k G B G,k I F R,k G K J,k D B F,k I J J,k E J D,k J I M,k J I S,k K I M,k I J Q,k D S T]),
  ([P D F I,P J K M,P L M Q,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k K O K,k K O T,k K D Q,k B S G,k E B I,k D S I,k B O I,k E E A,k E E M,k A S D,k F F L,k B S F,k J J L,k A S J,k I E O,k I E Q,k E A J,k B I J,k K Q A,k E F O,k G E G,k K L R,k F L O,k G F A,k J G R,k E A K,k G Q D,k B S I,k E I E,k D F O,k I E K,k G A M,k G B L,k K O L,k D K R]), ([P F G L,N L M O,N M Q R,N D F I,P Q S T,P G I M,P M Q T,P L M Q],[k A A D,k A A I,k A A K,k A A O,k A A T,k B J G,k A T J,k D I K,k D M D,k D I T,k A T I,k F D B,k B T M,k D B B,k D F A,k E R F,k G K D,k G K M,k F S T,k E O A,k E T K,k G S K,k I O J,k E A B,k D J E,k K A T,k K F T]),
  ([P I M Q,N E L Q,P M Q T,P F I M],[k A A D,k A A K,k A A T,k F S T,k J Q O,k A T J,k D M D,k A T I,k F D J,k D F A]), ([N E L M,P M Q T,P L M Q,N L M O,N A G L,N E I J,N B G M,N G M O,N D F I,N D E I,N M Q S,P J K M],[k A A D,k A A I,k A A O,k A A T,k B Q D,k D I D,k D A S,k B T J,k B J G,k A T J,k D M D,k B Q B,k A Q D,k D I T,k A T I,k E Q R,k K Q E,k K F T,k D G L,k D J E,k G T J,k I M T,k B S S,k D B Q,k E K D,k G K S,k J R B,k D M T]),
  ([N E F I,P M Q T,P L M Q,N L M O,P A B E,N A E L],[k A A D,k A A T,k A T J,k D M D,k A T I,k D A A,k D B Q,k A B T,k E K D,k D A O,k J R B]), ([N L M O,P J K M,P L M Q,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k K Q B,k E F O,k B S G,k G I E,k B J G,k D B A,k D I R,k G G F,k K L R,k B S F,k D I T,k D S J,k G E K,k K Q D,k D Q T,k D T K,k B F S,k F B A,k F O R,k G B L,k G F T,k B F R,k G J K,k G Q Q,k G J R,k I L D,k E M I,k E T A,k K Q F,k E T K,k F L O,k G J I,k K Q G,k F S T,k I M T,k K F T,k D J E]),
  ([N E L M,P E F I,P J K M,P R S T,P L M Q],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K O K,k K O T,k K Q I,k F S B,k I M G,k K D S,k B S D,k D L Q,k E B I,k I M A,k D I K,k E E A,k E E M,k A I G,k G I D,k B T M,k E G G,k B S B,k I F L,k I F M,k I M B,k A K J,k D I M,k I E G,k B T J,k F F Q,k F S R,k D J S,k B I J,k B K T,k D L M,k J K R,k B K S,k D J E,k F K E,k F T B,k I S T,k I T K,k B S O,k B L A,k E I K,k E Q R,k B S K,k K L B,k J B E,k D J G,k B L E,k K I F,k K I M,k K L A,k B D S,k E R D,k D T M,k A Q D,k K B Q,k G R I,k E K I]), ([P E F I,P J K M,P R S T,P L M Q],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A T,k K O K,k K Q B,k K Q I,k K Q J,k F S B,k K D S,k D B A,k D L Q,k E B I,k E D G,k D I K,k B O I,k E E M,k D I R,k B T M,k D B B,k E G G,k I F M,k J R I,k A M K,k E T F,k F L J,k I T J,k F S R,k E R B,k F T D,k G K M,k G J I,k D T J,k I F O,k J J O,k B F F,k G B G,k G O T,k E K G,k E K I,k K B Q,k K D A,k K I M,k J A S,k D J G]),
  ([P J K M,P L M Q,P R S T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A T,k K O K,k K Q I,k K Q K,k K D S,k D R J,k E B I,k A T J,k D M D,k E G G,k A T I,k D F A,k F D B,k F D F,k J J O,k J L T,k F O J,k I L G,k G Q M]), ([P K M R,N F G T,P F I L,P R S T,N L Q R],[k A A I,k A A O,k A A S,k K E L,k K E R,k K L B,k J Q L]),
  ([N E F I,P K M O,P R S T,N J K M,N I L M],[k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k K O K,k D M G,k B G S,k A T J,k D M D,k E E M,k B A E,k A T I,k D B Q,k D F A,k A D J,k F D B,k F D F,k F D J,k F D M,k D M S,k F I K,k J K T,k J Q T,k G G D,k K Q M,k D J O,k E E K,k J L S,k K L J]), ([P L O R,N K M R,P K M O,N G I K,P I L Q,P R S T],[k A A D,k A A I,k A A K,k A A O,k A A T,k G G B,k K L B,k D S I,k B E A,k F M R,k G A E,k B D S,k G O L,k D A G,k D G T,k E S R,k I M S]),
  ([N K M R,P M O Q,P R S T,P E F I,P K M O,N J K M],[k A A D,k A A I,k A A K,k A A S,k A A T,k E B F,k E E K,k B I E,k G D I,k G E Q,k K E I,k B I D,k K Q Q,k F S R,k B K I,k D R D,k E A Q,k F F D,k F S M,k I S R,k I E E,k K L A,k B J Q,k D J B,k D S L,k F I B,k G A I,k B S I,k D F O,k E I B]), ([P M O Q,N I L M,P K M O,P R S T,N J K M],[k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K Q O,k E B I,k G E Q,k K E I,k D A K,k D S G,k K Q R,k B E A,k K E L,k B D S,k G G B,k K L B,k F A B,k F A J,k F M R,k F R L,k G A E,k J K E,k G O D,k I E I,k D A G,k D F O,k D F F,k E S R,k I M O,k D J S,k G O M,k B S I,k E I E,k G I L,k J G J,k D G F])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P I L Q,N G I K,P E F I,P J M O,P L Q T],[k A A I,k A A K,k A A L,k A A Q,k A A T,k F S M,k E B I,k D S I,k J K G,k F M R,k G A E,k G O D,k I K R,k D F E]), ([N F I L,N E G K,P R S T,N E L Q,P I O Q,N G I K,P J M O,N I L Q],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k K O K,k J K G,k E B I,k D S I,k E E M,k B B D,k J L J,k B B B,k D J S,k D M S,k F D M,k D F E,k I K R,k F D S,k I T Q,k I E B,k D S O,k B T O,k K J G,k G J A,k E S I]),
  ([P E G I,N E L Q,N F I K,P F I L,N D E F,P R S T,P K M O,P J M O,P I O Q],[k A A I,k A A L,k A A O,k A A Q,k A A T,k K O K,k I T Q,k E B I,k A T K,k D S I,k E E M,k D S O,k J J S,k J J T,k D T I,k K J G,k D F F,k I T R,k E S I,k F K L,k I T L,k G O I,k D D R,k B T B,k G I T]), ([P K M R,P J M O,P R S T,P I O Q,N F I K,P K M O,P E F I],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K O K,k D R J,k E B I,k K E L,k A T K,k E E M,k F F J,k G G B,k K L B,k D T I,k J R L,k K Q T,k K E R,k F Q S,k G E E,k I T K,k I T R,k K R A,k A M K,k F D K,k K R B,k D F O,k I K R,k I B Q,k A I J,k D F E,k J J S,k J K D,k G F L,k I D A,k A L S,k J M G,k E G S,k D F F,k B S I,k I T A,k G O M,k D J S]),
  ([P L M O,N J K M,P R S T,P K M Q],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K O K,k B J I,k G I D,k B M A,k D R J,k E B I,k B I I,k E E M,k E E G,k F F J,k B I J,k B I E,k K Q O,k K Q S,k F S D,k E F F,k K R D,k B L Q,k E E K,k D G O,k K L J,k I O I,k F R Q,k F T A,k G D L,k K J E,k F F F,k A J F,k I E E,k D I B,k D J J,k J G O,k J J S,k J K G,k G A S,k G F L,k D F O,k D J E,k E I E,k F I E,k B S I]), ([P L M Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K Q L,k G I E,k K D R,k D R J,k E B I,k A T J,k D M D,k D S I,k B L J,k E E I,k A T I,k B I I,k K R E,k B I G,k B J G,k B M G,k E F D,k D S J,k K L R,k F O E,k F R M,k G A M,k G D K,k G E S,k G F A,k K J D,k D F O,k A R A,k G O L,k I E I,k D Q T,k E A K,k D G R,k F F F,k J G M,k D G I,k E I E,k F L I,k B S I,k B S S,k F I E,k D I T,k F S T,k J Q O,k D B Q,k E K D]),
  ([P D E F,P K O Q,N G M Q],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A T,k E B I,k D M D,k B B D,k F D D,k B B B,k J L A,k F D M,k D M S]), ([P D E G,P F I L,P R S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K O K,k K R F,k D R J,k E B I,k B G T,k A T J,k B O I,k E E M,k E D J,k E F S,k F F J,k A T I,k F E D,k F R A,k G G G,k D O T,k I D D,k K R G,k J R Q,k D F A,k F E E,k I L A,k I L B,k E A I,k E A J,k A I J,k K E A,k B I J,k F S K,k I L S,k I S T,k K K R,k E G T,k B K I,k B S I,k B K G,k F I A,k D J E]),
  ([P B D F,P F I L,P R S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A T,k K O K,k K R F,k K R I,k D L Q,k D I K,k D M D,k E E A,k E E M,k E D J,k E F S,k D F O,k I E L,k F G J,k G E I,k A L M,k D T I,k J A J,k J A I,k J R Q,k A O B,k F G K,k D Q R,k D T Q,k K E A,k K K R,k F S K]), ([N L M T,P E G I,P D F I,P R S T],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k K O K,k K R F,k E D O,k K K R,k B O I,k E E A,k E E M,k E F S,k B K I,k K K B,k G E I,k B K G,k D S O,k J A G,k B I J,k K I S,k E A J,k D S T,k I E O,k J B F,k F F Q]),
  ([P F I L,P R S T],[k A A D,k A A E,k A A K,k A A L,k A A Q,k A A S,k A A T,k K O K,k K R F,k K R I,k K R J,k B G T,k A T J,k E E M,k D F O,k A T I,k D B B,k K R K,k F R G,k K E A,k D S B,k E A I,k I M D,k I E O,k F F O]), ([P R S T],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K O K,k K R F,k K R L,k B G T,k D S I,k E E M,k E F S,k E A L,k E A Q,k B A F,k G G G,k K K R,k E A I,k F M O,k G A B,k K B B,k J S F,k D F O,k G O L,k F E L,k D I B,k I R I]),
  ([P M Q R,N E I K,P K O Q,P D F I,N D F J,P D E G,P I L M,P L M T,P A D E],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A T,k B K B,k F R G,k G G R,k B J F,k B J I,k D S I,k B K A,k A T M,k D R L,k D S J,k F M O,k D T K,k G F I,k B T D,k E L T,k G Q R,k D I B,k I R T,k E Q L,k D G G,k F L G,k J G I,k E I E,k B S I,k F I G,k G O J,k J L L,k D J S]), ([P I L M,P L M T,P D F I,P D E G,P K O Q,P I K O,P E F I,P B D G,P A E G,N F I O],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A T,k K R M,k F R G,k B A M,k B J F,k B J I,k B M A,k E B I,k E E R,k D S I,k A T M,k B A T,k K I K,k E B K,k E F O,k E F B,k F A G,k F M O,k K A F,k K B K,k K D B,k D T K,k B R K,k K L O,k B T D,k G O D,k F E J,k F E Q,k F E S,k F J D,k G F B,k E L T,k D F J,k D F K,k I L B,k I T D,k I E T,k J D B,k B T G,k K R O,k B B O,k B O R,k E F S,k D F M,k E A S,k G E T,k I T B,k I T E,k A M D,k K L M,k D K A,k D G G,k G F F,k G I L,k B S I,k G R A,k D J S,k I O E,k D F I,k J M S,k J O I,k E M M,k I B L]),
  ([N D E F,P G I M,P D E G,P I L Q,P L M O,P F M Q,N J K M,N F I L,N E F K],[k A A I,k A A L,k A A O,k A A Q,k A A T,k B T I,k D F F,k B A O,k E E R,k D S I,k J K I,k E E G,k G F G,k K K K,k K K T,k B A T,k G F F,k K D D,k D F K,k K L M,k E Q I,k J D A]), ([P G I M,N E I L,N O Q R,N E I M,P L M O,P I L Q,P D E G,P F M Q,N J K M,N F I L,N E F K],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k K R R,k D M I,k D R D,k F D T,k D R J,k D M D,k D S I,k G O D,k A O G,k F F J,k A G G,k E L K,k F M Q,k F Q B,k G I J,k K K K,k B T K,k D R G,k I M R,k F O A,k E F F])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P D E F,N E I L,N F G L,N D F K,N J K M,P G I Q,P L M O,P L O R,P I L Q,P E F I],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k D R E,k F D L,k G O D,k D R J,k E B I,k A L Q,k D S I,k B Q L,k F F J,k J M A,k A G G,k E L K,k F M Q,k F M S,k F Q B,k G I J,k E G E,k K K K,k B T K,k F O G,k E E G,k J B D,k J K E,k E F K,k D J O,k K G R]), ([P D E I,P I L Q,P K M Q,P L M O,N J K M,N F I L,N E F J,N D F K,P G I Q,N D G I,N O Q R,P D E G,P F M Q,P F K O,P I M Q],[k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k D K G,k D M I,k E A Q,k F F D,k F F G,k E E R,k A T M,k I O E,k K R T,k K R S,k A I K,k B T G,k D F F,k D K I,k D I B,k J K I,k A R O,k E E G,k K J J,k K K K,k E Q M,k G F F,k J D T,k K L M]),
  ([P M O R,P I L Q,P D E G,P E I L,P L M O],[k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k K K K,k E E R,k D S I,k J D F,k K K T,k F E S,k K D D]), ([P F K O,P K M Q,P K O Q,N F I L,N J K M,P L M O,P D E G,P I M Q,P B D G,P B D F],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k B B K,k J L J,k F I K,k G E L,k B J I,k D I R,k E A Q,k E B I,k E D G,k A T M,k D S I,k J K R,k B B J,k F E B,k J K T,k F I Q,k A M T,k F E G,k I L B,k K S A,k A I E,k B T J,k D G F,k K S B,k E E G,k J K I,k D F F,k I M O,k I T A,k K A B,k E Q F]),
  ([P K M O,N F K O,N O Q R,N F I L,P B D F,N E G I],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k E B R,k D D A,k D F O,k D O K,k E A Q,k E A R,k D J S,k D M S,k E B I,k J K J,k A T M,k A D L,k B Q L,k B B D,k A T K,k B B B,k D T I,k F D M,k F I J,k G R A,k F I S,k F Q B,k J R L,k G O M,k I K R,k F M S,k B T G,k D F E,k J K D,k J M D,k E F F,k E F K,k K E I,k B E A,k E L K,k F M Q,k B D S,k K J T,k E O R,k D K O,k I M S,k F O I,k D G T,k G I R]), ([P I L Q,P B G L,P L Q S],[k A A D,k A A I,k A A T,k D S I,k B E A,k F M Q,k B D S,k B T D,k E M D]),
  ([N M Q R,P B D F,P K O Q,N E G I,N F I L,P L M O,N J K M,N F I M],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k E E I,k E B B,k D D A,k D F O,k D O K,k B O J,k D R J,k E B I,k E E R,k A D L,k A R J,k B B D,k K S D,k A R I,k B B B,k D J S,k D M S,k K S E,k G R A,k F D M,k E E G,k K K K,k K L D,k K S F,k E A S,k F Q E,k J S A,k G O M,k I K R,k F M T,k B T G,k K G J,k D O M,k I B T,k E O G,k G J T,k G K B,k I R D,k D G R]), ([P B D F,P L M O,N E G I,N F I L,P K O Q,P L M R,P L M Q,N J K M,N F I M],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K S G,k D F O,k D O K,k B O J,k D R J,k E B I,k E E R,k B A I,k B O Q,k F B O,k F Q O,k B R F,k A R J,k B B D,k A T K,k E A I,k G F E,k G S J,k K L D,k A R I,k B B B,k D T I,k J L J,k D J S,k D M S,k G R A,k F D M,k F Q E,k J S B,k G O M,k I K R,k F M T,k B T G,k K G J,k D O M,k A G I,k G L S,k F Q G,k I R I,k D I B,k G I R,k G K B,k I D B,k E O G]),
  ([P A B D,P L Q R,P K O Q,P Q R T,P D E G],[k A A B,k A A G,k A A K,k A A L,k A A Q,k E G S,k E I D,k D L Q,k D R J,k J D Q,k A L J,k A R J,k A L I,k A R I,k E I G,k D I B,k I R E,k F B G,k G K O,k G K R,k I I E,k D B O]), ([N I L Q,N B D F,N E G I,P K O Q,N F I L],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A Q,k A A S,k E A S,k D D A,k D F O,k B O G,k D R J,k E B I,k B G T,k A D L,k F F J,k J L I,k B A F,k E E T,k E A I,k K S J,k B S I,k A I J,k I E T,k I K R,k F J G,k J S B]),
  ([P M O R,P K M Q,N E G S,P I L Q,N D E K,P L M O],[k A A I,k A A L,k A A O,k A A Q,k A A T,k K K K,k B M S,k E E R,k D S I,k D G T,k G F F,k J D J,k K L M]), ([N I L M,N F I L,P K O Q,N E G I],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k K R M,k B A L,k E A K,k E A L,k E A M,k D O J,k D F O,k B M A,k B O J,k D R J,k E B I,k B L T,k A R J,k F F J,k J J Q,k A R I,k K S I,k A D J,k K S K,k B E A,k G F E,k B D S,k B O Q,k F E G,k E E I,k I L B,k A I J,k B S O,k D B R,k B S I,k J K G,k E I B,k E I D,k E I G,k B M E,k E F F,k I T F,k D I B,k K S L,k E F K,k E K O,k E E G,k I T I,k D D I,k K J T,k F A I,k J D F,k G I L,k D G F]),
  ([P A G I,P G M Q,P I L M],[k A A E,k A A G,k A A I,k A A T,k D S I,k F A E,k G L Q,k E F S,k F B J]), ([P A B D,P Q R T,P K O Q,P I L M,P D E G],[k A A E,k A A G,k A A I,k A A K,k A A Q,k B J I,k E G S,k E G T,k E I B,k E I D,k D L R,k D R K,k D Q B,k E I G,k D I B,k I R I,k K S O,k G I L,k D G G,k I T E,k E F S,k F B J,k J D R,k A D G,k G L O,k G K R,k I I G,k D B O]),
  ([N B G M,N I M Q,P K O Q,P B D F,P D F I,P G L M],[k A A B,k A A L,k A A Q,k G S G,k A G L,k E B I,k J L L,k B B D,k D J S,k B B B,k G R A]), ([P M Q R,N D E F,P K O Q,P B D F,P D F I,P E I L,P I L Q,P D E G,P A D E,P E K O,P I K O,P B E G,P G L M,P E I M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A T,k K R M,k A E F,k F I B,k E O O,k G D O,k B M A,k D S I,k A E E,k E A Q,k K E J,k K S R,k E F B,k B E A,k A F J,k F Q G,k F M E,k I R G,k J A K,k E Q A,k E Q B,k G L G,k J T J,k J T L,k E O J,k E G E,k I D F,k I D I,k K B D,k A E T,k G O J,k J O F,k D J S,k D B T,k I M O])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P E I L,P I L Q,P I L M,P L O R,P D F I,P D E G,P B D F,P K O Q,P I K O,P B E G,N E I J,N D I K],[k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k K R M,k A R E,k F I A,k B J F,k B J I,k F F B,k B M A,k D S I,k A R D,k A T M,k D A L,k D S J,k E B K,k A I E,k A J F,k B T J,k E F B,k D T K,k D I B,k E O O,k K S S,k E F S,k B J L,k E T B,k F L E,k I T E,k F I F,k A B S,k B S S,k E Q F,k E Q G,k E K R,k J T Q,k K A B,k G Q E,k E G B,k D J S,k K B L,k I M O,k J O D,k D A F]), ([N G Q S,P I M S,P B D F,P F K R,P I L M],[k A A D,k A A E,k A A I,k A A L,k A A Q,k A A T,k K R M,k B J F,k B M A,k D I K,k D S I,k D S J,k E F B,k J T Q,k J M S,k E G B,k F G Q,k K B L]),
  ([P L M Q,N E I L,P D E G,P I L M,P B D F,P D F I,P E F I,P I L Q,N L M T],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A T,k K R M,k F I A,k B J L,k B Q A,k E B L,k B J I,k I O D,k B M A,k E B I,k E E R,k D S I,k A T M,k F I F,k E F O,k B A M,k E F B,k I L E,k F M L,k G E T,k D T K,k B T D,k G O D,k K L M,k E L R,k B T G,k D F J,k B R B,k G R A,k D J S,k I O E,k D F I,k J O D,k J O I,k K T A,k E M M,k E Q F,k I B L,k I T B,k D K A]), ([P I L Q,N A G I,P D E G,P K O Q,P D F I,P I K O,P I L M,P E F I,N L M T,P L O R,P B E G,N E I J],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k K R M,k K K B,k B J F,k D A Q,k B M A,k D R J,k E B I,k E E R,k D A R,k B E A,k E F B,k F F J,k B R S,k B D J,k A J E,k K S Q,k F E E,k B S K,k I L B,k F J L,k A I J,k B S I,k K S T,k K T B,k B M I,k E F S,k G F I,k K S R,k F Q G,k J S F,k K R G,k B T G,k G J E,k D I B,k I R I,k E Q A,k E Q B,k G L G,k J T J,k J T L,k E O J,k E G E,k I D F,k I D K,k K B D,k G O M,k J O F,k D J S,k D F I,k I M O]),
  ([N A G I,P I L M,P K O Q,N F I L,P D E G,N L M T,P B E G,N E I J],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k E B L,k B J I,k D A Q,k D I R,k D M I,k E A Q,k E B I,k A T M,k B A D,k F D S,k D T K,k E A I,k F E E,k K T D,k I L B,k B J J,k B J O,k E A S,k J L J,k K S K,k E F S,k D J S,k D M S,k K S R,k G R A,k F D M,k F Q G,k F Q E,k B T G,k J S F,k I R E,k G J E,k D I B]), ([N I L Q,N B G K,P A D E,P I L M,P B D F,N G I K,P K O Q,N E G L,P A G L,N F I L],[k A A G,k A A I,k A A Q,k A A T,k E A S,k J L J,k D S I,k F B G,k D J S,k I R E,k G O M,k D I B,k E L J,k G I R]),
  ([N F I L,N E G I,P K O Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k K S M,k A O A,k D A G,k D D A,k D F O,k B A O,k D I R,k D M I,k D O K,k E A Q,k B M A,k D R J,k E B I,k E E R,k B G T,k A T M,k B J I,k A M T,k A D L,k J R G,k E F B,k F F J,k B A F,k D T K,k A T R,k E A I,k F E E,k D T I,k K R Q,k I L B,k K K B,k K T E,k A I J,k B R S,k A D F,k F A D,k F A E,k G L J,k K S O,k K S Q,k F B E,k B M I,k E F S,k K R G,k B S I,k E O J,k B T G,k I D F,k I D L,k K T F,k B E A,k F A I,k I D K,k E G E,k G O M,k F A O,k D J S,k J O F,k I M O,k D F I]), ([P I L M,P E F I,P K O Q,N E G I,P E I L],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k K R M,k K T G,k I L I,k A O A,k D A G,k D F O,k F F B,k B M A,k B O G,k D R J,k E B I,k E E R,k B G T,k F S I,k F S J,k I L S,k B D J,k A M T,k E F B,k F F J,k E F S,k E G B,k A D B,k A J D,k E G T,k F E K,k F E L,k F E E,k A J E,k E T R,k F G F,k I L A,k I L B,k B S K,k J A B,k E A I,k E A J,k A I J,k F J L,k J A K,k B I J,k B S I,k A J F,k D G D,k J A D,k F I A,k D I B,k K F L,k D J E,k I Q T,k I R E,k J T K,k K B G,k D J F,k K J B,k J E R]),
  ([N G S T,N E G Q,P E F I,N D F I,P I O R,P G I M,P G L M,P L M Q],[k A A L,k A A Q,k K D J,k E E R,k K D G,k K I O,k B E G,k I S S,k D I T]), ([N Q S T,N D F I,N I L R,P G L Q,P E F I,N E G S,N O Q S,P I O R],[k A A B,k A A G,k A A L,k A A Q,k E F L,k B M A,k D L Q,k E E R,k B L T,k K J B,k J B S,k D J F,k I I M,k B K L,k B T T,k F B G,k G L B]),
  ([N D F I,P G L M,P D E G,N I L Q,P K O Q,N I L R,N I L M,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k D I S,k B D K,k A I D,k A I F,k F E E,k B M A,k B O J,k D E R,k D L Q,k E B I,k B G S,k A T J,k D G F,k I L D,k E F B,k I E J,k I L B,k A T I,k B T J,k A L S,k D F E,k B T M,k D F A,k I L A,k A K J,k D I L,k D I M,k D I O,k A I K,k D J S,k K E A,k B I J,k K F E,k K F L,k D I B,k J K T,k B G A,k B G I,k E Q F,k E R J,k I S T,k I T A,k D J E,k D F F,k K T J,k E Q I,k J B T,k J D I,k J D K,k K T K,k B S E,k F B I,k F Q F,k G F T,k G L A,k G R D,k G R E,k K F S,k B S O,k I S S,k G K T,k D I T,k I F M,k G F G,k E E G,k J L S,k E F F,k G S T,k I G G,k B T F,k B S L,k J M I,k K S J]), ([P G L M,N I L Q,P K O Q,P F I L,P B D F,P D E G,N I L M,N D E F],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k B D K,k F E E,k B M A,k D B A,k E B I,k E E R,k K J M,k B G S,k A T J,k E F B,k G J R,k I L B,k E G F,k A T I,k B T G,k D F A,k A B O,k F S O,k I L A,k K T L,k E A I,k A K L,k F I D,k G Q T,k K E A,k A K K,k K G G,k B F S,k E L R,k E R O,k F O Q,k B T D,k A K Q,k F M K,k D K F,k K F L,k K F S,k F Q F,k F I F,k E G O,k K L M,k F O A,k E B A]),
  ([P G L Q,N I L S,N Q S T,N K M O,N G L M,P B G L,P L Q S],[k A A D,k A A G,k A A L,k A A Q,k A A S,k A A T,k F Q E,k E B I,k E E R,k D A K,k F A A,k D T M,k J J O,k B O Q,k E E G,k E E I,k K L M,k K G E]), ([P M O R,P J O Q,N G L S,P D F I,P B D F,P L M Q,P A B L,N I L S,N Q S T],[k A A B,k A A L,k A A O,k A A Q,k A A T,k K G J,k B M A,k E B I,k E E R,k D S J,k B L T,k F I I,k K L M,k D J K,k E M T,k J S Q,k G S L,k J L K]),
  ([P D F I,N Q S T,P B D F,N D E F,N E G I,P K O Q,N I L Q],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A S,k K T G,k E E D,k D F O,k B M A,k D R J,k E B I,k F G T,k F I A,k F I D,k G Q T,k B L T,k F F J,k E A I,k K T M,k D G Q,k K E A,k K G G,k E F L,k E G O,k K E I,k K T O,k I R B,k J S B,k A J A,k F E I,k I K R,k F F L,k B T G,k G J T,k K T Q,k D R O,k E E G,k E M O,k I L J,k G S L,k J S D,k E B A]), ([N G L Q,N M O R,N D F I,P E F I,N I L Q,N Q S T,P K O Q,P D E G,P B D F,P E F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k A I G,k E D L,k F S A,k K E F,k E F O,k B O G,k D L Q,k B G T,k D I K,k D S I,k A I I,k B Q T,k B T M,k B M J,k B B R,k A B M,k B G E,k E R B,k D T I,k D T J,k B F F,k E Q D,k A Q I,k A R T,k I M A,k A K J,k D I M,k A I K,k D J S,k B I J,k D I B,k J K T,k I R E,k E R E,k A J A,k J T D,k E Q Q,k E Q S,k E G O,k I T K,k K E I,k D J E,k E E G,k B K S,k I F M,k J B J])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N M O R,N D F I,P K O Q,P D E G,N Q S T,N I L Q,N D E F,N G L M,P B D F],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A Q,k A A S,k A A T,k E E D,k A I F,k B O J,k D L Q,k D R J,k E B I,k E D G,k E E R,k B G T,k A T J,k I E J,k F E B,k A T I,k A M T,k D F A,k B T J,k K T S,k B G J,k E O R,k B G I,k I L A,k I L B,k I L M,k I L O,k E Q F,k D I M,k D F E,k A J G,k E E G,k B I J,k D I B,k K E I,k I S T,k E F F,k E G O,k D J E,k J J S,k J D K,k K D G,k E Q I]), ([P G L Q,P M O R,P F I L,P E F I,N D F I,N G L M,P D E G,P L Q S],[k A A L,k A A O,k A A Q,k F R D,k E E R,k D Q B,k I L K,k K L D,k D I T,k F S Q,k K G J]),
  ([N E G L,N D E I,P K O Q,N G L Q,N G L M],[k A A Q,k A A S,k I R E,k I L M,k D I B,k A J G]), ([N Q S T,N I L Q,P K O Q,P B D F,N D E F,N E G I],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k E E D,k D O L,k K T G,k K T R,k A O A,k D A G,k D F O,k B M A,k D R J,k E E R,k B G T,k A T J,k B Q T,k A I F,k A M T,k B L T,k F F J,k B B R,k A T I,k D G G,k B T J,k D G Q,k F E D,k D F A,k D O T,k F S O,k K T I,k K T L,k J R Q,k K T T,k K L M,k L A A,k L A B,k A D A,k A J A,k E O S,k E O T,k E T J,k E Q Q,k J T D,k K A Q,k I M A,k E E E,k E F L,k B S A,k A K J,k I T K,k I Q S,k E E S,k D J S,k D J E,k J S T,k J M J,k K J B,k D J F,k B E B,k J E D,k K I I,k E Q T]),
  ([N D F I,N I M O,N G L T,P I K R,P K O Q,N F G M,P E F I,N E G Q,P Q S T,N F I K],[k A A L,k A A Q,k K R M,k D I T,k A K J,k B M A,k I S S,k D J S,k E F B,k J L A,k K F S,k K A T]), ([P M Q S,P G I M,N B G K,P A D E,P B D F,N G I K,P K O Q,N E G M,N F I M,P Q S T,N G L T,P L M Q],[k A A Q,k G F J,k K A T,k F B Q,k J L L,k I R I,k D J S,k D I B,k G O M,k G I R,k G L S]),
  ([P M O R,N E G M,N D E F,P B D F,N G I K,P Q S T,N G L T,N B L Q,N B G K,P A D E,P K O Q,P L M Q,N E G Q,N F I K,N I L S],[k A A D,k A A L,k A A O,k A A Q,k A A T,k K R M,k A I A,k D F B,k K G J,k B M A,k E E R,k D I K,k D S E,k D S J,k E F B,k K A R,k G S K,k L A E,k G S L,k I B R,k L A F,k D Q O,k E B D,k B E I,k I B T,k K A M,k G O M,k J O F,k D J S,k D F I,k I O A]), ([P F K O,N F I Q,N D E F,P Q S T,N G L T,P K O Q,N E L Q],[k A A L,k A A Q,k A A T,k K R M,k I T L,k B M A,k J K R,k D F I,k E F B,k K A M,k J O F]),
  ([P D F K,P F J M,N I L Q,N O Q R,N M O R,P I O Q,N B L Q,P B D F,N B L M,N G I K],[k A A S,k A A T,k G S M,k G O M,k E B O,k I D A,k K E I,k J J S,k E F F]), ([P E G L,N G L Q,N D E F,P K O Q,N I L Q,N E G I,P B D F],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k A O G,k A O K,k L A D,k A O A,k D A G,k D F O,k B M A,k B O G,k B O J,k D L Q,k D R J,k E B I,k B G T,k A T J,k A M T,k A D A,k A J A,k E G S,k F E E,k F E I,k F E J,k E F B,k F F J,k B B R,k A T I,k A J J,k A J E,k F E D,k D F A,k B S K,k D O T,k J R Q,k F F L,k I M A,k E A I,k E A J,k J S B,k B I J,k D O I,k I K R,k K F L,k B T G,k D F E,k B R B,k E T Q,k G J T,k B R A,k I T K,k E O I,k F J O,k A I A,k I B Q,k I D B,k G S J,k L A G,k B R F,k L A J,k D Q M,k D J S,k K A T,k I T A,k L A I,k K F S,k D F F,k I B R,k I S S,k D J E,k I F M,k J S S,k E E G,k J J T]),
  ([N G L Q,N I L Q,P K O Q,N D E F,N E G I,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k D O L,k K T G,k L A D,k L A K,k K E F,k D F O,k B O J,k D L Q,k D R J,k E B I,k B G T,k A T J,k D Q I,k D Q J,k I R E,k B M J,k I E J,k A R J,k I L B,k B B R,k A T I,k B R A,k D I B,k B G E,k A L S,k A M J,k A R I,k B T G,k D F E,k A Q A,k D F A,k A I L,k G K B,k J K D,k D O T,k F S Q,k I L A,k K T I,k E O G,k E F F,k E A I,k K T M,k I D B,k K E I,k J S B,k D Q B,k I L L,k G I R,k G O L,k E B O,k F B L,k K G J,k G L S,k D O M]), ([P M O R,P G L Q,P B D F,P E F I,P F I L,N G L M,P D E G,P Q S T],[k A A K,k A A O,k F E G,k D Q B,k K K K,k F Q F,k L A A,k G Q T]),
  ([P L Q S,N I L Q,P K O Q,P D E G,P J M O,P E F I,P I O Q,P F I L,P B D F,P Q S T,P G L Q],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A M K,k F B I,k F Q F,k F R D,k K B T,k B S E,k D L Q,k E B I,k F T E,k G L D,k G Q T,k F E Q,k G L B,k G R D,k I L B,k I S T,k D A B,k I G R,k B S L,k B T S,k K S J,k J M I]), ([N I L Q,P B D F,P K O Q,N D E F,N E G I],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k K T G,k L A D,k L A L,k K E F,k D A G,k D F O,k B M A,k B O G,k B O J,k D L Q,k D R J,k E B I,k B G T,k A T J,k D I K,k B M J,k F E G,k E F B,k I E J,k A T I,k F G L,k I L B,k A M J,k D F A,k B T G,k D F E,k I L A,k K T I,k A B O,k E A J,k K T M,k B I J,k I L M,k I L O,k L A M,k E E G,k K E I,k E F F,k J J S,k J K D,k L A O,k E R M,k K F L,k D G D,k D K F,k G Q Q,k F M J,k E M A,k B T D]),
  ([P G L O,N E Q S,P E F I,P I K S,N D F I,N G Q T,P L O S],[k A A I,k A A L,k A A Q,k K B S,k B D O,k E E R,k E E S,k K B M,k B I O,k D J E,k J F K]), ([N M O R,N G I O,N K M O,N F G M],[k A A L,k A A Q,k A A T,k E E G,k E A A,k E B I,k B E E,k J J L])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P Q S T,N D F I,P E F I,N G Q T,P L M S,P B D F,P F I L,P G L Q,P D E G,N F G M,N G Q S,N E G O,P D J M,P F J M,P B E Q,P A B E,P F I Q],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k K R M,k A I G,k A M K,k E L I,k I R K,k F D K,k F E G,k B M A,k E E R,k B G T,k A I O,k J F I,k K A D,k A L S,k E F B,k I L A,k E E M,k A K J,k D I O,k D I Q,k L A Q,k D J S,k K F I,k E S A,k L A R,k I M M,k I M O,k D J E,k D A D,k J T R,k J K E,k L A S,k K G J,k L A M,k D I T,k K B R,k J F J,k K I R]), ([N K M O,N F G L,N G Q S,N M O R,N O S T],[k A A E,k A A L,k A A Q,k E E G,k E G J,k E F O,k E B I,k K A A,k J J O]),
  ([P B D F,N D E F,P K O Q,N E G I],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k K T G,k L A Q,k A O A,k D D A,k D F O,k D O K,k B M A,k D L Q,k E B I,k E E R,k B G T,k A T J,k D I K,k B A Q,k B K D,k F I B,k J K M,k A M T,k E F B,k I E J,k B B R,k A T I,k A I F,k B D S,k B E O,k A M J,k F E D,k B T M,k D F A,k B T J,k F E G,k F G L,k F E M,k D O T,k E S A,k F K B,k F S L,k I S R,k K T I,k I L A,k I L B,k A F L,k E I B,k E Q F,k E Q G,k B J K,k D I L,k D I O,k B S O,k D A B,k J T T,k K B O,k B E J,k J T O,k K F E,k E K K,k E R G,k A O D,k B O T,k G O K,k B S L,k L A T,k B S A,k E G O,k K K Q,k K L M,k D Q F,k K E L,k L B A,k K A E,k B I D,k B L O,k F S R,k E E L,k D J B,k K I A]), ([P G L O,P K M O,P D E G,P K O Q,P F I L,P E F I,P E I L,N B D F,P B D G],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k K R M,k B M L,k A D M,k A D J,k F E F,k B M A,k B O J,k D R J,k E B I,k B I E,k K E E,k E F B,k F F J,k I L B,k B G E,k A I J,k B S O,k B G D,k B S I,k E K G,k E I B,k E I D,k E I E,k E I F,k I O S,k I S R,k J B Q,k D G D,k K E I,k K G G,k K F L,k E G M,k E G O,k K S J,k F B I,k J I A,k G K O,k D I I]),
  ([P K M O,N D E F,N E G I,P K O Q],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A S,k A A T,k K T G,k L B B,k D D A,k D F O,k B O J,k D L Q,k D R J,k E B I,k A T J,k A D J,k A D L,k I E J,k F F J,k A T I,k A M J,k D B Q,k L B D,k J R L,k I K R,k A I J,k D B R,k B S I,k E G S,k E I B,k A L S,k I S R,k J K D,k K E I,k E F F]), ([N M O R,N F G L,N G L O,N K M O],[k A A E,k A A L,k A A Q,k E E G,k E F O,k E B I,k B F M,k J J O]),
  ([P Q S T,N L Q R,P A B D,N E G T,P L Q S,P G L Q],[k A A K,k J I A,k F B I,k D I I,k G K O]), ([P J K M,P M O R,P K O Q,P D E G,P F I L,P E F I,P E I L,N G L O,N I L M,N B D F,N F G L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A Q,k K R M,k K D Q,k B M A,k D R J,k E B I,k E E R,k E F B,k F F J,k J J O,k B F M,k F E E,k I L A,k I L B,k E A I,k A I J,k I M Q,k K E A,k B S I,k B F S,k G F S,k E I B,k E I D,k E I E,k E I F,k K L L,k I S R,k I T G,k D G D,k K S J,k K F L,k L B G,k E G K,k F A T,k J D M,k G K O,k D I D]),
  ([N L Q R,P M Q S,N J K M,N K M O,P D E G,P K O Q,N I L M,N B D F,P E F I,P L Q S,P B D G,N F G L],[k A A B,k A A K,k A A Q,k A A S,k A A T,k E B E,k D T S,k B G S,k D S G,k F E G,k F J I,k F D S,k I L A,k I E T,k K S M,k E A I,k B S I,k K E A,k E I D,k J B Q,k K G E,k E E I,k B O Q,k B O S]), ([P A B D,P L Q R,P K O Q,P D E G],[k A A L,k A A Q,k K S J,k B O G,k E E R,k K K G,k B R S]),
  ([P L Q R,N F G L,P K O Q,N E G I,N B D F,P L R T],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A S,k D D A,k D F O,k D R J,k E B I,k A D L,k L B K,k F F J,k B S I,k A I J,k I E T,k I K R,k I L B,k F J G,k F E E,k J S B,k J J M,k E A I]), ([N F G L,N G L O,P K O Q,N B D F,P E F I,P E I L,N K M O,N E G I],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A Q,k A A S,k K R M,k D T R,k L B F,k K T G,k K T I,k D D A,k D F O,k B M A,k D R J,k E B I,k E E R,k B G T,k A D L,k L B I,k E F B,k F F J,k B Q O,k L B L,k D T S,k F E G,k I L A,k I L B,k E A I,k A I J,k I M Q,k B S I,k E I B,k E I E,k E I F,k I S R,k D G D,k K F L,k L B G,k L B J,k K L M]),
  ([P E G L,P E F I,N E G I,P K O Q,N B D F],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A Q,k A A S,k A O K,k D F O,k D R J,k E B I,k B G T,k A J A,k E G S,k F E E,k F E G,k F F J,k B B R,k B S I,k F E D,k A I J,k D O T,k I K R,k J R Q,k J S B,k F F L,k E A I,k I M A]), ([P M Q S,P A B D,P L M Q,N F G L,P L Q S,N K M O,P D E G,P K O Q,N I L M,N B D F,P E F I,P B D G],[k A A K,k A A L,k A A Q,k L B K,k E G S,k E I D,k D L Q,k D R J,k L B J,k J D M,k I L O,k I F L,k F A T,k G K O]),
  ([N D E F,N E G I,P K O Q],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k K T G,k L B B,k L B E,k D D A,k D F O,k D O K,k B M A,k B O G,k D L Q,k D R J,k E B I,k E E R,k B G T,k A T J,k A D J,k A D L,k E F B,k I E J,k F F J,k B B R,k A T I,k A M J,k F E D,k D B Q,k D Q A,k K T I,k L B O,k B F F,k A L S,k I L A,k I L B,k L B M,k E A I,k A I J,k B G B,k K E A,k B S I,k E I B,k E I E,k E I F,k L B K,k I S R,k I T D,k D G D,k K F L,k L B G,k L B Q,k E G K,k K L M,k I T G,k E E G]), ([N M Q S,N I L Q,N K M O,N Q S T],[k A A A,k A A L,k A A Q,k E G K,k E E R,k K E G,k K L M,k E E G])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P L M O,P J K M,P D E F,P M O Q],[k A A D,k A A K,k A A L,k A A Q,k A A T,k D R J,k E B I,k D M D,k F D B,k F D F,k J J O,k J L T,k F O J,k I L G,k G Q M]), ([P L M Q,P J K M,P D E F,P M Q S],[k A A D,k A A K,k A A L,k A A Q,k A A T,k D R J,k E B I,k D M D,k F D B,k F D I,k J J O,k J Q E,k F O Q,k I L G,k G Q M]),
  ([N L M Q,P D I L,P B D I,P G M Q,P J O Q],[k A A D,k A A E,k A A G,k A A T,k E F S,k D R S,k F Q G,k K D T,k G S I]), ([N Q S T,N L Q R,P D E F,P B D I,P G M Q,P F I L,N O Q S],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A Q,k A A S,k A A T,k E F L,k E G O,k E B I,k B G T,k D M D,k B A E,k F D F,k F D I,k F D M,k J L R,k D M S,k E G E,k J O Q,k D L L,k K E I,k L D B,k B B I,k L B S,k J O T,k L D A,k E E I,k B O Q,k B O S]),
  ([P M Q S,N J K M,P K O Q,P B D G,P Q S T,N L Q R,P D E F],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R G,k D R J,k G G Q,k D M D,k F Q I,k A R J,k E E I,k F D B,k F D I,k G S E,k A R I,k B O Q,k J Q J,k D T M,k I Q O,k A G L,k D I B,k G Q R]), ([P B G L,P E I L,N E I J,P I K R,P D E F,P Q S T,P G L Q,P G L M,P L M S],[k A A D,k A A K,k A A L,k A A Q,k A A T,k K R M,k F Q F,k E L S,k B M A,k D M D,k E F B,k G I J,k K F L,k B T J,k F F D]),
  ([N L M O,P G L M,P Q S T,N L Q R,P D E F,N E I J,P G L Q,P I K R,N I L M],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A T,k K R M,k D L I,k D Q T,k B M A,k D B A,k D R J,k D M D,k E F B,k F F J,k E G Q,k F D F,k F D J,k K F E,k A J E,k L D F,k B S K,k G J K,k G Q M,k D M T,k D O E,k J M T,k J R F,k E M M,k K F L,k I B M]), ([N G Q S,N E F L,N F G Q,P L O S,P G L O],[k A A O,k J O A,k K A B,k D O D]),
  ([N B G L,P K M O,N I Q S,N I L R,P B D I,P K O Q,P Q S T,P G L O,P I K R,N L Q R,P D E F],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k G Q M,k B M A,k D B A,k D L Q,k D R J,k D M D,k D O E,k E F B,k G J K,k G R D,k A R J,k E G Q,k F D F,k F D I,k F D J,k K F I,k A R I,k B S L,k J R F,k L D I,k G Q R,k K F L,k E M M,k D I B,k I B M,k I B O,k D L K,k I K B,k J Q G,k E F K,k I M I,k K G R,k D D I]), ([P G L M,P I K R,N E I J,P D E F,P Q S T,N I Q S,N I L R,P K O Q,N L Q R,N J K M,N I L M],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k K R M,k K R G,k B M A,k D R J,k D M D,k B F Q,k E F B,k F F J,k E G Q,k L D G,k K F E,k A J E,k B F M,k G F Q,k B S K,k E E G,k L D J,k F Q B,k L D F,k D R D]),
  ([N A D E,P K M O,N F G L,N E F K,N I Q S,P B G L,N I L R,P I L Q,N E I J],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k K R M,k B T I,k B T J,k B K D,k D M S,k D R J,k A D K,k F F D,k K G T,k F F J,k D R D,k E E M,k B T K,k F Q B,k F I K,k J B D,k J K E,k E F K,k D J O,k K G R]), ([P B G L,N J K M,P Q S T,P L O Q,P D E F,N I L R,N E I J,N E G R,P F I Q,P L M O,P I K R,P G L Q],[k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k B I B,k A G Q,k F Q F,k B J I,k A D K,k F D L,k B M A,k D L Q,k D I K,k D M D,k D S I,k K K K,k D M G,k E F B,k F G L,k E G Q,k F D F,k F D I,k F D J,k E E G,k B A E,k B J E,k K F L,k J O M,k J Q S,k F D M,k B J D,k F I B,k L D L,k A K J,k G I J,k E L K,k E M A,k E M M,k J K E,k J R L,k J M Q,k J M R,k D J O,k G O O,k K G F,k B S L,k E F K,k I J T]),
  ([N J K M,N L Q R,P K O Q,P D E F,N E I J,N E G R,N E G L,P F I L,P B D G],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k K R G,k D Q I,k B L J,k F D K,k B M A,k B O J,k D B A,k D L Q,k D R J,k K J M,k B G T,k D M D,k B L T,k E E A,k A R J,k F F J,k E G F,k B A E,k E G Q,k F D F,k F D I,k F D J,k A R I,k A J E,k F D M,k G J G,k J O R,k B S K,k D M S,k B K L,k J Q A,k D M L,k L D D,k J Q S,k L D E,k E E J,k E F E,k J L M,k J L Q,k D M F,k L D K,k D Q B,k L D M,k A E M,k G Q M,k G Q R,k G R D,k D O E,k D I B,k B S L,k J R F,k K K K,k E E G,k L D J,k G T F,k I G S,k I M S,k B M E,k D D I,k E F K,k K G R]), ([N B G L,N L Q R,P K O Q,P F I L,P D E F,N E I J,P G L M,N L M O],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A T,k D E O,k K R G,k D R K,k E B K,k E D M,k A D K,k D B A,k D R J,k D M D,k G Q R,k F D M,k G Q T,k G J K,k F F J,k E G Q,k F D F,k F D I,k D I B,k D M S,k A J E,k J Q A,k B S K,k G R B,k L D D,k D L F,k J L O,k D I O,k L D G,k J L Q,k E F S,k E M G,k J Q J,k G S E,k I Q O]),
  ([N L Q R,N E I J,P K O Q,P D E F,P F I L,N E G R,N E G L,P B D G],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R G,k D Q I,k L D O,k B O J,k D R J,k E B I,k B G T,k D M D,k D S I,k B L L,k F F J,k I L O,k J J R,k E G Q,k F D F,k F D I,k E F F,k A J E,k F D M,k L B T,k B S K,k D M S,k L D Q,k J Q A,k A G L,k L D D,k F Q G,k E F S,k E L R,k F J A,k J L Q,k B T D,k G I J,k A K R,k L D G,k B T J,k D K F,k F E T,k F M K,k D Q R]), ([N E G I,P K O Q],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k K T G,k L B R,k A O A,k D D A,k D F O,k D R J,k B G T,k D M D,k A M T,k A D L,k A R J,k B A E,k F D B,k F D G,k F D I,k A R I,k F D M,k E A E,k D M S,k F E R,k J K T,k F E G,k L D R,k F Q E,k J Q I,k G Q M,k G Q R,k I Q L,k D I B])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P G I K,N D I J,N B G L,P K O Q],[k A A D,k A A E,k A A K,k A A Q,k A A S,k A A T,k L D S,k B G T,k A T J,k D I K,k E S D,k F K G,k F T O,k I M D,k A T I,k A F D,k D L F,k E A I,k G Q G,k B S K,k E I I,k G I K,k I E O,k D B B]), ([N I L M,P Q S T,P E G L,P G L M,P D F I,P I L Q,P I K R,N L M O],[k A A K,k A A L,k A A Q,k K R M,k E A K,k B M A,k I J G,k E F B,k F G I,k K F E,k J F Q]),
  ([P Q S T,P G L M,P K O Q,P D K O,P A B D,P I K R,N L M O,P G L Q],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k K R M,k L D S,k B J G,k B M A,k A T J,k D I K,k D S I,k D S J,k E F B,k A T I,k A O J,k A O M,k G D A,k K F L,k E S F,k J A F,k G I K,k E I O,k D B B,k L E A,k F T T,k I G A,k E F S,k D B F,k E T R,k G D E,k G L K,k I J A]), ([N L M O,P A B D,P G L Q,P K O Q,P I K O,P D K O,P I K R,N B G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k L D S,k D E G,k E F O,k B J G,k E E R,k A T J,k D I K,k D S I,k L E B,k D S J,k A T I,k A O J,k K L M,k G B T,k G A L,k G B K,k K E J,k K E A,k E G E,k E S E,k G A D,k J F D,k G I K,k E A S,k E I Q,k D B B,k I F T]),
  ([P G L M,N Q S T,P E G L,P L O Q,P L M O],[k B F M,k G B G,k G B Q,k E G O]), ([P G L O,N I L Q,N J K M,N Q S T,P L M R,P L O Q,P E G L],[k A A O,k A A S,k G B Q,k G B R,k E G O,k B O M,k K E I,k E E G]),
  ([N I L Q,P I M Q,P E G I,N Q S T,N J K M,N O Q R,P L M R,N D F J,P G L Q,P I K R],[k A A A,k A A D,k A A G,k A A I,k A A S,k A A T,k E E D,k E E A,k B G R,k D A K,k D S I,k F A A,k A O J,k G B T,k L E F,k K E Q,k D J J,k J K D,k E F F,k K E I,k E E G,k L B S,k K E S,k G A L,k D S J]), ([N Q S T,N D F J,N O Q R,P E G I,P G L Q,P I K R,P I K Q,N B G L,P L M O],[k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k E E A,k D E R,k E E R,k D S I,k A O J,k G B T,k L E E,k D E J,k G R Q,k B O Q,k E E I,k B I G,k L E G,k G A D,k K K M,k K K Q,k E E L,k K E L]),
  ([P G L O,P I L Q,P D F I,P A B D,P E G L,P L O S],[k A A I,k A A K,k A A O,k J F R,k G B R,k E J B,k E A Q,k I J G]), ([P D E Q,N I Q S,N B D K,P F J M,N D E L,P K M O,P E G I,P I R S,P L O R,P Q S T,P A B D],[k A A I,k A A K,k A A O,k A A S,k A A T,k K R M,k E J B,k D S I,k J F O,k J G B,k J F L,k J M B,k I G O,k E F K,k D B M,k K G F]),
  ([N B D I,P G L Q,N B G L,P K O Q,N D I J],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L D S,k B S K,k L D T,k B M A,k B O J,k D E R,k E B I,k K J M,k D I K,k D S I,k D S B,k D S D,k D S E,k D S F,k J J J,k E F B,k E G F,k A G G,k A O J,k B D R,k B J D,k K F I,k G A F,k A G F,k A Q L,k A G E,k A Q K,k A E O,k E I K,k D B O,k I E Q,k L E D,k L E I,k G B D,k G D A,k K F L,k K K K,k E S F,k G I K,k D B B,k D B D,k L E J,k B F M,k D E L,k G R Q,k E E G,k L E K,k I J F,k I J G,k J K D,k J M D,k E F F,k E F K,k I J L,k K G R,k D B M]), ([P K M O,P A B D,N A E G,N K M R,P G K M,P M O Q,N D I L],[k A A I,k G B E,k I G T,k G I S,k D B M]),
  ([P A B D,N D E Q,P G L Q,P K O Q,N B G L,N G L O,N I Q S,P I L Q,N G I K,P B D I],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L D S,k D E M,k E J O,k B O J,k E B I,k E D D,k A T L,k D I K,k D S E,k D S I,k B Q L,k I F B,k D T B,k I J F,k E S F,k G A D,k J A F,k G A F,k A G J,k G I K,k A E G,k D B D,k I J G,k J K D,k J M D,k E F F,k E F K,k K G R,k D E E,k L E M,k L B F,k K K K,k D L I,k L E D,k F T T,k D B O,k E F S,k G J D,k E T R,k G L M]), ([P M Q R,P B D F,P K O Q,P F K O,P E M Q,P A B E,P E G M],[k A A D,k A A G,k A A T,k E L E,k G D E,k D I K,k J L A,k G R R]),
  ([N D E Q,P Q S T,P B D I,P K O Q,N B G L,N G L O,P G L Q,N G I K],[k A A B,k A A D,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L D S,k B T E,k G T E,k B M A,k D L Q,k E B I,k D I K,k D S E,k D S I,k A L G,k B L T,k E F B,k G R D,k I J F,k A G G,k A O J,k B D R,k G R F,k A E J,k A F A,k G D A,k G B D,k A B F,k I E I,k K F L,k J A F,k L E O,k B S I,k B S L,k B S M,k G O M,k A E M,k D J S,k I G S,k G T I,k B M E,k E F K,k K G R,k D D Q,k J K E,k L B F,k K G S,k K K K,k D D F,k D E G,k A O L,k L E Q,k E F S,k F T T,k D L I,k K F E,k I B G,k J F Q,k E L I]), ([N A B D,N I Q S,N G L O,P K M O,N G I R,N D G I,N B G L,N D F J],[k A A B,k A A D,k A A I,k A A L,k A A Q,k A A S,k A A T,k K R M,k B S I,k D K G,k D L Q,k J R L,k D I K,k A G G,k G R D,k G Q S,k G O M,k B S L,k J K E,k I K A,k D J O,k E F K,k K G R])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P Q S T,N G L O,P G L Q,N B G L,P B D I,P K O Q,N G I K],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k D E L,k L D S,k L E R,k B M A,k D E R,k E B I,k A T L,k D I K,k D S E,k D S F,k D S I,k A E A,k F G I,k E F B,k D T B,k A G G,k A O J,k B D R,k A D T,k J F L,k J G B,k B J D,k A G J,k A E J,k A F E,k G D A,k G B D,k J F O,k I E I,k A G A,k K F L,k E S F,k J A F,k J G E,k E F S,k F T T,k K F E,k J F Q,k D E G,k G R Q,k K K K,k E E G,k L E S,k E I K,k G I K,k D B D,k J M B,k L E K,k E F K,k G I S,k K G F,k I Q G,k D E E]), ([N G L O,P B D I,P K O Q,P G L Q,N B G L,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A T,k L D S,k B T E,k D E L,k L E T,k K D R,k B O J,k E B I,k E D D,k E E R,k D S D,k D S E,k D S I,k K K Q,k A G G,k A O J,k G R F,k G A D,k A E J,k G B T,k J F D,k A B F,k I E I,k D L L,k L E I,k B M G,k D E G,k L B S,k G B K,k K E A,k F J M,k G R T,k E G B,k E L G]),
  ([P Q S T,P B D I,P D I L,P I K R,P A B E,P E Q S,P E G L,P G L Q],[k A A L,k A A Q,k K R M,k E L I,k G D A,k B M A,k I B G,k E F B,k K F L]), ([P G L Q,N D I J,N B G L,P K O Q],[k A A B,k A A D,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A T,k K R M,k L D S,k L D T,k L E L,k B M A,k B O J,k D B A,k E B I,k E E R,k D R S,k D S I,k D S D,k D S E,k L F A,k E F B,k E E A,k G J K,k A G G,k A O J,k G R F,k K F I,k A E J,k G B Q,k G B R,k J A J,k A B F,k J F R,k I E I,k D L K,k L F B,k E F L,k L E I,k B F O,k E F O,k K L M,k E L F,k G B K,k G R T,k K D T]),
  ([P F G L,N B G L],[k A A D,k A A T,k A G B,k D D M,k A G D]), ([P L M Q,P E L M,P K O Q,N B G L,P G L M],[k A A A,k A A B,k A A K,k B F S,k F F L,k L F D,k I E S]),
  ([P D E L,N B E L],[k A A K,k A D R,k A D S]), ([P D K O,P I L M,P A B D,P G L M,P L Q R,N G L Q,P K O Q,N D E L],[k A A D,k A A G,k A A I,k A A K,k A A T,k I I T,k I I E,k D S I,k E J K,k J F E,k D B F,k E I Q,k I G A]),
  ([P G L M,N B G L,P K O Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A T,k L F E,k L D S,k B F A,k D L Q,k E B I,k D S I,k B F B,k A L J,k A G G,k A O J,k A G J,k A L I,k A F E,k A Q E,k D E F,k L F G,k A Q D,k I E Q,k I E S,k L F F,k L D T,k L F D,k D D T,k D E O,k J K T,k K E A,k D J S,k E S E,k G O M,k B S I,k L F I,k D B O,k G I S,k G K L,k I T R,k E T O]), ([N A E L,N G L Q,P K O Q,P B D G,P A B D],[k A A B,k A A L,k A A Q,k G K J,k D L Q,k I I T,k A L J,k D B O,k A L I,k G K L]),
  ([N B G L,P K O Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L F E,k L D S,k L F J,k B O G,k B O J,k E B I,k E E R,k K J M,k D S I,k D E G,k G R O,k J J M,k E G F,k A G G,k A O J,k D E Q,k A T K,k G A F,k A F E,k F T O,k D T I,k D T J,k L F G,k B F F,k I E Q,k I E S,k L F D,k B G B,k D E O,k J K T,k B K M,k D D R,k D J S,k G R M,k G O M,k B S I,k D B D,k J K D,k E F F,k K E I,k E B O,k F B L,k G D S,k K L D,k G A G,k K G J,k D E B,k G L T,k I F I,k D B F,k L F K,k E T O,k I I E,k I T R,k D B O,k G I S]), ([N E L Q,P M O R,N D E L,P A B D,P B D K,P L M Q,P K O Q],[k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k A S D,k L D S,k E E R,k D S I,k D I D,k I M D,k F B L,k K L D,k A T L,k G A G,k D T I,k K G J,k I T R,k D S J,k G I S,k G L T]),
  ([P M O R,N D E L,P L M Q,P K O Q,N G L Q,P A B D,P B D G,P B D K],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L D S,k L F K,k E J S,k L F M,k A B B,k B M A,k E E R,k B G T,k A T J,k D I K,k D S I,k E T O,k E F B,k A T I,k B B R,k E J I,k D L A,k D T S,k J S G,k E J J,k E J M,k E J F,k B K L,k D K Q,k A E I,k D B B,k D K L,k J T D,k I K E,k I E O,k B D S,k B B L,k E A I,k K E S,k D B E,k A L E,k F T O,k D K I,k A L F,k D K F,k G J D,k A E Q,k K F L,k E L B,k E T Q,k E D B,k K L M,k E T J,k F A L,k G R K,k I J D]), ([P E L Q,N D E L,N M O R,P A E L,P K O Q,N D L M,N G L Q,P A B D,P B D G],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L D S,k D M B,k A B E,k E T O,k A B B,k B M A,k D E R,k B G T,k A T J,k D I K,k D S I,k D L A,k D T S,k E F B,k A T I,k B B R,k E J I,k J S G,k E J M,k E J F,k E J J,k B K L,k D B B,k D K Q,k D K L,k I E O,k E L O,k J T D,k B D S,k E A I,k K E R,k F T O,k D E E,k D K F,k K F L,k E L B,k E T Q,k E G O,k E T F,k J S E,k G R L,k E E G]),
  ([N D E L,N D K O,N G L Q,P A B D,P K O Q,N G L M],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L D S,k A B B,k B O J,k D B O,k D E R,k D L Q,k E B I,k B G T,k D D M,k D I K,k D S I,k A G S,k A L J,k B B D,k I E Q,k B B R,k E K E,k A G R,k A L I,k B B B,k I E M,k A E S,k A E R,k G K L,k D T I,k A K T,k J R Q,k A L A,k E J T,k A E K,k L F O,k L F Q,k A S D,k I T R,k I F K,k I F L,k D D B,k G I S,k A L D,k E E G,k D L O,k J S E,k E S K,k E F F,k J J T,k J J S,k D B S,k D B D,k I T L,k E J G,k D J S]), ([P K M O,N E G K,N B E G,N D F J,P K O Q,N E L Q,N G I O,N G L Q],[k A A D,k A A Q,k A A T,k D D B,k B O J,k D D M,k J J T,k J S E,k A E S,k E F F,k D B S,k J J S,k I T L,k D B D,k D J S,k G O F])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N M O R,N G I R,N K M O,P I O R],[k A A L,k A A Q,k A A T,k E E G,k B K S,k E B I,k B E L,k J J L]), ([N D K O,N G L M,N G L Q,P A B D,P K O Q],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L D S,k L F R,k A B B,k A L K,k B O G,k D B O,k D L T,k E B I,k D S I,k A L O,k E I I,k E I K,k E I L,k D M A,k A O J,k E K E,k I M A,k I M D,k I M E,k J E E,k A O I,k A T K,k E A I,k E A J,k D S E,k D S F,k E I F,k D T I,k I T T,k K E A,k B I J,k B J D,k A K T,k I T R,k G J B,k I E E,k I T Q,k J E I,k A L A,k G I S,k D S O,k L F S,k A E K,k B M R,k L F T,k E J I,k E G L,k K G J,k D G I,k D K I,k E T E,k E S J,k G L T,k K F S,k F B O,k F B Q,k B L B,k K J B,k D K L,k E S M]),
  ([N E L Q,P M O R,P K O Q,P D K O,P A B D],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L D S,k I I E,k E J S,k B M A,k B O G,k E E R,k D S I,k A L O,k E I I,k E I L,k E I M,k A D O,k E F B,k A O J,k I M A,k I M D,k J E E,k D D K,k A O I,k E A J,k D S E,k K G J,k I S D,k E I F,k B I J,k D S J,k I I D,k I T Q,k I T O,k J E M,k D S O,k K F S,k D S R,k J E G,k K J B,k F B Q,k J I E,k G L R,k I I G]), ([N E L M,P G I M,P K O Q,P D K O,N G L Q,P M O R,P A B D],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k I I T,k E J S,k L G B,k B M S,k D L Q,k E E R,k E I K,k D B M,k D I D,k D I F,k I F I,k I F L,k K K K,k K K T,k K L D,k D B F,k A S T,k G K J,k A T A,k E T O,k E T Q,k E J E,k B O Q,k K L M,k E E I,k I K L]),
  ([P M Q S,P E L M,P L M Q,P A B D,P G I Q,N D E Q,P I O Q,P D G L,P E G I,P G I M],[k A A D,k A A K,k A A L,k A A Q,k A A T,k E T J,k G E B,k G A L,k E E R,k G K J,k D B F,k I J J,k D S O,k K I O,k K J B,k J J D,k I K I,k E J E]), ([P G I M,P M O R,P A B D,P K O Q,N G L Q,N G L M],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L D S,k B D J,k L G A,k B R J,k B M A,k B O G,k E E R,k B B S,k B G T,k A T J,k D I K,k I I T,k L G B,k L G D,k B R I,k E F B,k B E T,k A T I,k E I K,k G D S,k G A O,k I E M,k D T K,k D T I,k E J F,k J R Q,k D B B,k G E A,k I E O,k B L B,k E A I,k E A J,k D S R,k F T O,k B I J,k B D S,k D S E,k K F E,k K F L,k A S I,k A S R,k E J B,k L G E,k K F S,k K L M,k I J I,k E T Q,k D B F,k G K J]),
  ([P M O R,N G L M,P K O Q,N G L Q,P A B D],[k A A I,k A A L,k A A O,k A A Q,k A A T,k L D S,k L G F,k E E R,k D S I,k D S J,k B J G,k K G J,k K L D,k G A G]), ([N I L Q,P D G I,P I O Q,P F J M,P A B D,N O Q R,P Q S T,P E L Q,P K M O,P I K R],[k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k B M A,k K E I,k E F B,k E F F,k K F L,k J J S,k J I R,k I J J,k E J D]),
  ([P I L Q,N G L Q],[k A A I,k A A T,k B D S,k D S I,k B E A]), ([P E L Q,P I O Q,N I L Q,P A B D,N O Q R,P Q S T,P K M O,P I K R,P D G L],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A T,k K R M,k E I K,k B M A,k E B I,k D I K,k E F B,k I E Q,k A K E,k K F L,k E T Q,k G K I,k G K J,k D B D,k D B F,k L G I]),
  ([N G I M,N M O R,N G L Q,P A B D,P Q S T,P K O Q],[k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L G J,k L D S,k A B B,k B O J,k E B I,k B B T,k D S I,k E G R,k J J L,k A T L,k D S D,k D S E,k B D I,k E K E,k E E G,k D T I,k B I J,k L G A,k I I T,k L G K,k I T Q,k I T R,k I E B,k L F S]), ([N E L Q,N M O R,P K O Q,P G I M],[k A A E,k A A I,k A A Q,k A A S,k A A T,k L D S,k E F O,k B O G,k B O J,k A L O,k I T O,k B J I,k B R F,k B L D,k E D T,k B K S,k A S D,k D S O,k I M A,k I T Q,k E A J,k B I J]),
  ([P G I O,P I O Q,P A B D,P D G L,P Q S T,P E L Q,N I L Q,P K O Q,N D E M],[k A A D,k A A E,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L D S,k E I K,k B M A,k B G T,k A T J,k D I K,k E S K,k E F B,k A T I,k G I K,k D B B,k I E O,k E A I,k F T O,k D S E,k K F L,k E T Q,k J I R,k G K J,k E J D,k D B F,k I J J]), ([N G I O,N M O R,P G I M],[k A A T,k B E E,k D S O,k J S J,k B K S]),
  ([N M O R,P Q S T,P K O Q,P A B D,N G L Q],[k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k L D S,k L G J,k L G L,k E F O,k B O G,k B O J,k B G T,k A T J,k D I K,k L G M,k L G Q,k B J I,k B R F,k A T I,k E I K,k G A T,k E D T,k B L F,k A S B,k B F S,k D S R,k E I O,k L F R,k I I T,k L G O,k B I J,k B D G,k E A J,k E S B,k I E O,k G I K,k D B B]), ([N I K Q,N D E L,P E G I,P A B D,N K Q R],[k A A A,k A A B,k A A D,k A A E,k A A S,k A A T,k E A J,k E D E,k B G T,k A L O,k D I K,k E S D,k I E O,k F S A,k G I K,k D B B])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P G I O,P Q S T,N G L Q,P A B D,P K O Q],[k A A E,k A A G,k A A I,k A A K,k A A Q,k L G J,k L D S,k L F L,k L G R,k B O G,k B O J,k L G G,k E E A,k B F S,k F O K,k B G E,k E F S,k I O K,k E I I,k L G S,k B I J,k I T Q,k J A G,k E I O,k E T R,k L G O,k A D D,k D B G,k L F K]), ([P E L Q,P Q S T,P K O Q,N G L Q,P A B D],[k A A D,k A A I,k A A K,k A A O,k A A Q,k A A T,k L G J,k L G R,k L G T,k D S I,k L G G,k D S O,k B F S,k B I L,k K F M,k B I M,k E T Q,k J I I,k K E A,k L F K,k E I R,k D B F,k I G A]),
  ([P Q S T,P A B D,P K O Q,N G L Q],[k A A I,k A A L,k A A Q,k A A T,k K R M,k L D S,k L G R,k L G T,k L I A,k B M A,k D S I,k A L O,k L G G,k D S O,k L G B,k E F B,k B F S,k B I L,k D B O,k B I M,k F S G,k K E A,k A T K,k E S E,k D T I,k G I S,k I T R]), ([N M O R,N K M O,P K O Q,N E L Q],[k A A L,k A A Q,k A A T,k E E G,k L G M,k E B I,k J J L]),
  ([N G I O,N E L Q,P K O Q,N G L Q,P A B D],[k A A I,k A A K,k A A L,k A A Q,k A A T,k K R M,k L D S,k A B B,k B M A,k E B I,k D S I,k D S O,k A L O,k E F B,k A O J,k E K E,k B I L,k A O I,k B I M,k F S G,k E I F,k I T T,k A T K,k I E E,k D T I,k I T R,k L F S,k L I D,k L G B,k L G G,k D B O,k B F S,k G I S,k K E A,k E S E]), ([N I O Q,P A B D,P K O Q,N Q S T],[k A A K,k A A Q,k A A S,k A A T,k B I J,k L D S,k B O G,k D S D,k L G S,k I M D,k E I I]),
  ([N E L Q,P A B D,N G L Q,P K O Q],[k L D S,k L I B,k L I E,k L I F,k I T Q]), ([P G I O,P A B D,N G L Q,P K O Q],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A S,k A A T,k L G J,k L D S,k L G T,k L I G,k B M A,k D L Q,k E B I,k D I K,k E D L,k L I F,k E I K,k B L T,k E J R,k A S S,k G A R,k J A G,k I E Q,k D B K,k A S R,k E F L,k E G O,k E I O,k D J K,k E J B,k I I S,k K E I,k J K S,k I J J,k L B S,k I F S,k B T R,k D B F,k J R O,k L G G,k A B Q,k G K J,k E R T,k L F Q]),
  ([N M O Q,P A B D,N G L Q,P K O Q],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k B M O,k L D S,k L I B,k L I G,k L I I,k B O J,k E B I,k D I K,k D S I,k B M Q,k E G O,k E I K,k E F F,k B I E,k I E Q,k J J S,k K G G,k D B D,k E S G,k G I K]), ([N M O R,N K M O,N G I O],[k A A T,k L A S,k L G Q,k A T Q]),
  ([P A B D,N G L Q,P K O Q],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L G J,k L D S,k L I B,k L I G,k L I I,k L I J,k B M A,k E B I,k E E R,k D I K,k D S I,k E I K,k D S O,k K E I,k B L T,k I E Q,k B I L,k K J B,k L I K,k D J K,k B I M,k L G G,k B F S,k K E A,k G A A,k K J Q,k E F L,k J K Q,k J K S,k J E T,k I F S,k E I Q]), ([P F G L,P M Q S,N D E L,P E L Q,P G K M,P K O Q,P G K O,P B D F],[k A A D,k A A G,k A A L,k A A Q,k A A T,k D L Q,k D I K,k F G K,k F G M,k G Q B,k J R Q,k J T B,k F M B,k F L M,k D I F,k I F L,k B O Q,k E E I]),
  ([N F G L,P B D F,P E L Q,P K O Q,N G L Q],[k A A B,k A A G,k A A L,k A A Q,k D T S,k J K T,k E B I,k F M B,k D J S,k B B D,k G Q E,k B B B]), ([P E L Q,P L Q S,N K M O,P G K M,P K O Q,P G K O,N G L Q],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A T,k L G J,k L I L,k F F S,k E B I,k D I K,k I E Q,k B S I,k L I O,k G Q B,k L I M,k F M D,k L B S]),
  ([N D E L,P E G M,P K O Q,P B E L,P I O R,P B D F,N E L Q,P M O R,N E L M],[k A A D,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L D S,k D I D,k B I L,k B M A,k D R J,k E E R,k D I K,k D S I,k I M D,k F Q L,k E F B,k K L D,k I F F,k A T L,k G A G,k D T I,k K G J,k I T R,k D S J,k A O T,k G S S,k I T O,k B S Q,k G O F,k K F S,k E L D,k D J S,k J E J,k J L A]), ([N Q S T,N G L S,P I O R,P D E L,P E G I,P F J O,N O Q S],[k A A K,k A A L,k A A Q,k A A T,k E F L,k E E R,k J K Q,k K J B,k B E S,k J E G,k B E B,k F G A,k K I I])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P F G L,P B D F,P K O Q,P I O R,N E L Q,P M O R,P L Q T],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L D S,k B I L,k B M A,k E B I,k B G T,k A T J,k A T M,k A T O,k D I K,k B L T,k E F B,k F I I,k A T I,k B B R,k F D S,k A K G,k E J F,k F G K,k F G M,k G Q B,k D J K,k A K I,k F G J,k A K K,k J T F,k B S K,k D T I,k D F T,k I T R,k J R Q,k J T D,k A S D,k L I R,k L I S,k B R A,k F J O,k K G J,k D S J,k I T O,k K F S,k F Q Q,k G D F,k G S K,k G S S,k J L A,k G O F,k D J S]), ([P I O R,P M O R,P K O Q,N G L Q],[k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L D S,k L G J,k L I L,k B I L,k E B I,k E E R,k G G L,k D S I,k G A T,k K F M,k B I M,k K I E,k F D S,k B D D,k A T L,k D T D,k D T I,k L I Q,k I T R,k I E B,k B S I,k L I T,k J K T,k D J S,k G O F,k F K I,k F K K,k K E A,k K G J,k B F S,k D S J,k D T K,k G S S,k F Q L]),
  ([N E L Q,P G K M,N A B D,P K O Q,P G I O],[k A A D,k A A E,k A A G,k A A K,k A A Q,k A A S,k A A T,k K R M,k L D S,k B F B,k B O G,k D A K,k D I K,k D S A,k I T Q,k B I J,k D Q S,k D S D,k A O B,k I M D,k I T R,k A S D,k D T I,k E F S,k F G J,k G I O,k G L I,k I E M,k B S I,k E O J,k F F M,k I D G,k K J Q,k I K D,k K G A,k E B J]), ([P D F J,P G K M,P K O Q,P G I O,P M O R,P E L Q],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A T,k K R M,k L D S,k E B I,k K J M,k D A K,k F E A,k I E Q,k E G F,k I E B,k F F S,k I D E,k F F T,k K K K,k I O K,k A S F,k F F L,k E F S,k A T D,k E O J,k J A I,k G L I,k D T I]),
  ([P M O R,N G L Q,P K O Q],[k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L G J,k L D S,k L I L,k L J A,k B M A,k B G T,k G G L,k A T J,k D I K,k D S I,k B K R,k D S O,k E F B,k A T I,k B B R,k F D S,k D S L,k B B S,k L J B,k L J D,k B S I,k F G J,k L I O,k D T I,k F G K,k G Q B,k L I Q,k J R Q,k J S M,k K F L,k K K K,k D F S,k D S E,k I O K,k F K S,k F T O,k E K R,k E A I,k G I I,k F G S,k B T M]), ([N M O Q,P B E L,P E G I,P E L Q,N I L Q,N O Q R,N O Q S],[k A A L,k A A Q,k A A S,k A A T,k K R M,k E G G,k E G O,k B M A,k F T J,k F M D,k E F B,k D S E,k K F L]),
  ([N D E L,P E L Q,P K O Q,N G L Q],[k A A B,k A A D,k A A E,k A A I,k A A L,k A A Q,k A A S,k A A T,k L D S,k L G J,k L I L,k L J E,k B O J,k D L Q,k E B I,k B G T,k D I K,k D S I,k E F O,k I E Q,k B B R,k B S I,k I E M,k L I O,k D T I,k F G M,k G Q B,k J T D,k L J F,k F L J,k K E I,k I F L,k E E G]), ([P E L Q,N G L Q,P K O Q],[k A A E,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L G J,k L D S,k L J E,k L J G,k B M A,k E F O,k F F S,k E F B,k F F K,k K F L,k I M D,k D S E]),
  ([N G L Q,P K O Q],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L G J,k L D S,k L J E,k L J I,k B O J,k D R J,k E B I,k D I K,k D S I,k L G M,k L I D,k B B D,k F D S,k B B T,k K E I,k B B B,k A I B,k A T L,k D S D,k E F F,k D T I,k B I J,k I T R,k I T Q,k A I R,k A O T,k I E B,k J J S,k J J T,k D I B,k D F Q,k L F S,k B T O,k D J J,k D F F,k E K E,k J S I,k I T L,k D J S,k G I Q,k G K E,k I B S,k E O G]), ([N M O R,N Q S T,N I L Q,N D F J,P K O Q,N F G L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k L D S,k L F L,k L J J,k K E F,k E F O,k D J I,k B O J,k B G R,k D S I,k F Q E,k B M J,k A O J,k K E Q,k L E E,k D J J,k D T M,k J J O,k E E G,k L E F,k K E I,k J K D,k E F F]),
  ([N E L M,N K M Q,N L Q R,N D E L],[k A A L,k A A Q,k D I F,k D L Q,k B O Q,k I F L,k E E I]), ([N G I K,N B E G,P K O Q,P E M S,P B F I,P F I L,P M Q S,N F G L,P M O R,N D E L,N I M Q],[k A A E,k A A G,k A A O,k A A Q,k A A T,k L F L,k L J J,k E D D,k A T L,k D S D,k F Q E,k D T I,k B I G,k L J L,k G D S,k D T K,k F O Q,k E F S,k K E A,k F M I,k G S A,k E G B,k F M E,k E L G,k J A I,k B S R]),
  ([P L Q S,N I L Q,P K O Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L D S,k L F L,k L J J,k E B I,k E E R,k B G T,k A T J,k D A K,k D S I,k B D T,k E M D,k F Q E,k F Q F,k A T I,k F A A,k A O J,k B B R,k A O S,k A B J,k B T D,k E A S,k F L A,k J F D,k A T R,k A Q K,k B T A,k D T I,k F F S,k I E Q,k L J K,k K E S,k K L M,k D S J,k F O D,k L J M,k A O E,k G Q L,k G S B,k I M D,k J A I,k F L M,k F M E,k E F S]), ([N D E L,P E L M,P Q S T,P D I K,N A E G,N B E G,P K O Q,P E G K,P F I K],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A Q,k A A S,k A A T,k I E S,k B G T,k A T J,k D I K,k D S I,k I E O,k A T I,k B B R,k B T M,k D B B,k I E M,k G I I,k G I K,k D T I,k B S K,k J A I,k G Q G,k G R S,k E K R,k E L E,k E F S]),
  ([N I L Q,P K O Q],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L D S,k L J J,k L J O,k K E F,k B M A,k B G T,k D M D,k E E D,k K F K,k B F D,k E F B,k B O F,k K F L,k D S E,k A O E,k E S B,k F K F,k F T O,k I M D,k D L F,k E A I,k L J Q,k A J O,k F F L,k F G E,k E F S,k A T D,k J A A,k J A I,k D T I]), ([P E L M,P D E L,P E M Q],[k A A E,k A A K,k A J O,k F F L,k F G D,k E F S])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N E Q S,P E G K,N A B D,N E L O,N M O R,P K O Q,P G K O,P I R S,P I K R],[k A A D,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L D S,k L J J,k L J R,k A Q B,k F K S,k I O G,k B M A,k D L Q,k E B I,k E D G,k D I K,k D S I,k J F O,k A Q G,k F F D,k E F B,k J F L,k J F S,k I E E,k I E F,k B S I,k B S J,k F G L,k F I Q,k F I S,k L B F,k I Q G,k D K O,k K G F,k E F K,k I K A,k J M B,k B S L,k B T O,k G O K,k G I I,k E K K]), ([P E G K,N A B D,P D E Q,N E L O,P K O Q,N E L M],[k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L D S,k L F L,k L J J,k L J R,k B M A,k E B I,k E E R,k D I K,k I M D,k K S F,k E F B,k A T L,k D S E,k D S F,k D T I,k B J D,k A Q B,k I O L,k A Q G,k K K K,k L J T,k F G I,k E G E,k K K Q,k F R J,k D T Q,k B S I,k F G L]),
  ([P D E L,P K O Q],[k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L F G,k L D S,k L F L,k L J J,k L J R,k B M A,k D L Q,k E B I,k E D G,k E E R,k D I K,k D S I,k B K F,k K S F,k E F B,k A O J,k E S F,k F D S,k F K J,k I T M,k J A F,k F F Q,k A I T,k A F T,k A J S,k E I K,k L J S,k A L B,k A S E,k I M D,k L K A,k D S F,k B S R,k D A I,k G O G,k I E B,k I E D,k B J D,k B S L,k B S I,k B S J,k F G L,k G O F,k F I Q,k F J A,k F J E,k B T R,k D T K,k J J O,k D T Q,k K K K,k K K Q,k E E G,k E L I,k E R S,k J K E,k J F O,k D J O,k I K A,k J T S,k E F K]), ([N E Q S,N D F K,P D J M,N D G I,P K M O,N F G L,P E G I,P I R S,P L O S],[k A A I,k A A S,k K R M,k J F O,k D K G,k I K A,k A O J,k J F L,k E F K,k J F R,k K G F,k J K E,k D J O]),
  ([P B D F,P Q S T,N F G L,P K O Q,P K M O,P I K R,P I R S,N E G K],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A Q,k A A S,k A A T,k K R M,k L D S,k L F L,k L J J,k L J R,k L K B,k B M A,k D L Q,k D R J,k K J M,k D D M,k D I K,k D S I,k B K F,k I E S,k E F B,k A O T,k E G F,k A E B,k A O J,k B D R,k E S F,k F K J,k K F I,k G A F,k F I Q,k G B D,k G I K,k B S Q,k G O F,k G O G,k B S K,k D J S,k B S L,k L K D,k E L I,k L F B,k I B I,k I B K,k I K B,k J K E,k E F K,k D D Q,k K G R]), ([P Q S T,N F G L,P I R S,P K M O,N E G K,P K O Q,P I K R],[k A A A,k A A B,k A A I,k A A L,k A A Q,k A A S,k A A T,k K R M,k L D S,k L J J,k L J R,k L K B,k L K E,k J J K,k B M A,k B O J,k E B I,k D S I,k D B B,k B L T,k E F B,k I E Q,k A O J,k B D R,k E S F,k K F I,k B S I,k D B D,k G B D,k G I S,k L E J,k D T Q,k J K D,k L E K,k B M E,k E F F,k E F K,k I J L,k K G R,k D B M]),
  ([N Q S T,N J K M,N L Q S,P L M R],[k A A I,k A A L,k A A Q,k A A S,k K K M,k E E R,k E E L,k K K Q,k K E L]), ([P G L O,P Q S T,P I L Q,N B E G,P B G L,P L O Q,P E G L,P L O S],[k A A D,k A A I,k A A K,k A A O,k A A T,k I B K,k J F R,k F Q B,k A T J,k D I K,k E L I,k F G I,k E A Q,k A T I,k G I I,k I J G,k B T M]),
  ([N K M R,N F G L,N G L O,N O Q R,P E G K,P K M O,N D F J,N F G K],[k A A L,k A A Q,k D T F,k B M A,k G B E,k B L Q,k E F F,k D J J,k J K D]), ([P E Q S,N G I K,P Q S T,P K M O,P K O Q],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k B M L,k L D S,k L F L,k L J J,k L J R,k L K B,k F G I,k B M A,k B O J,k D L Q,k E B I,k A T L,k D I K,k D S E,k D S F,k D S I,k K E E,k B L T,k E F B,k I E Q,k I J F,k A O J,k B D R,k E S F,k F K J,k B J D,k K F I,k G B D,k L K F,k L K I,k L K J,k K G R,k E F K,k B M E,k J K D,k A K O,k B T O,k D B D,k A K M,k G I I,k G I K,k E L I,k B S L,k I B J,k G O O]),
  ([P K M R,N E Q S,N M O R,P K O Q,P I R S,P I K R,P Q S T,P K M O],[k A A B,k A A D,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L D S,k L J J,k L J R,k L K B,k E B I,k K E L,k D I K,k D S I,k F T J,k J F O,k I E Q,k J G B,k E S F,k J F L,k A T L,k K G F,k D T I,k E F K,k J M B,k B T O,k D B D,k E R D,k G I K,k L K E,k L J T]), ([N F G L,N K M R,P K M O,P I R S,P Q S T,P K O Q,P I K R],[k A A B,k A A I,k A A L,k A A Q,k A A S,k A A T,k K R M,k L D S,k L K B,k L K F,k B M A,k B O J,k E B I,k D S I,k F T J,k E F B,k I E Q,k A O J,k A T L,k L K K,k K F I,k L K J,k J F R]),
  ([N E L M,P K O Q],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L D S,k L F L,k L J J,k L J R,k L K B,k B M A,k D L Q,k E B I,k K J M,k D D M,k D I K,k D S I,k I M D,k K S F,k D I D,k D I F,k E F B,k I F L,k I E Q,k E G F,k B D R,k A T L,k D S E,k D S F,k K K K,k L K G,k G A F,k K F I,k B J D,k E E G,k G B D,k L K K,k L K L,k B L Q,k D T F,k E E L,k L K M,k D J J,k I F J,k A K G,k F G L,k I B F,k I J F,k A K F,k B S I,k E J D,k E J L,k E K A,k A E K,k D B F,k D B M,k L E K,k I F I,k I G O,k B K G,k D S L,k J I Q,k D S O,k K I T,k I K Q]), ([P F G L,P Q S T,P M R S,P K O Q],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L D S,k L J J,k L J R,k L K B,k L K O,k B M A,k D B A,k E B I,k E E R,k B G T,k A T J,k A T M,k A T O,k D D M,k D I K,k E F B,k G J M,k I E Q,k A T I,k A O J,k J A F,k J A O,k I B F,k A K G,k E R D,k F G L,k I J F,k A O I,k A K F,k B T M,k B S I,k E R A,k A R B,k I E O,k E I O,k E I S,k E J D,k E J L,k E K A,k J F T,k E A I,k I F T,k D B F,k D S L,k F T O,k I I B,k I K O,k D S E,k K F E,k K F Q,k I K M,k J I O,k J G A,k K I R,k E B T,k D S O,k J G D,k I G Q]),
  ([N E Q S,P I K R,P E G I,P G L M,P E M Q],[k A A E,k A A G,k A A I,k A A L,k A A Q,k A A T,k K R M,k J G E,k B M A,k D S I,k E F S,k E F B,k A O J,k F T T,k J F Q,k K F E]), ([N B D F,P G L M,P B G L,P E G I,P I L Q,N L M O,P Q S T,P I K R,N D F J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A T,k K R M,k K S F,k L G J,k B S I,k B K F,k B M A,k A L O,k D S I,k K K L,k E F B,k F S A,k A O J,k J A F,k E E M,k F T S,k D B B,k L E B,k L E A,k D B O,k F T T,k G J D,k E F S,k G L M,k E T R])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P I L M,P G L M,P B G L,P E M Q,P E G I],[k A A D,k A A E,k A A G,k A A I,k A A T,k D S I,k F T T,k E F S,k E T R,k F M E,k G L L,k G S D,k B T D]), ([P I K R,P Q S T,N K M R,P K O Q],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A O,k A A Q,k A A T,k K R M,k L D S,k L F L,k L J J,k L J R,k L K B,k L K O,k B I M,k B M A,k E B I,k A T J,k D I K,k D S I,k E G L,k B K F,k I E S,k F T O,k E F B,k I E Q,k A T I,k A O J,k E S F,k F K J,k J A F,k L K Q,k D S F,k K F I,k B J D,k L K I,k L K M,k L B F,k G D S,k D T K,k L K R,k L K S,k L K T,k G I K,k D L I,k L E A,k B S K,k B T M,k L F B,k G I I]),
  ([P Q S T,N K M R,P K O Q],[k A A I,k A A Q,k A A T,k L D S,k L J R,k L K B,k L K O,k L L A,k D S I,k D S E,k E S F,k F K J,k A O E,k F T O,k D L F,k E A I,k L J Q]), ([N Q S T,N L Q S,P B G L,P G L Q,N D F J,P E G I,P L O Q],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k E G E,k K K O,k D J I,k D L Q,k E E R,k B G T,k D I K,k D S I,k B M I,k B S A,k I J K,k K K Q,k F T I,k F T T,k E E B,k E E S,k B K I,k D S B,k D S F,k B Q J,k B K G,k K F B,k B I O,k E G O,k D S O,k B O T,k J F M,k K L M,k E J B,k E D R,k B S I,k F O J,k F G L,k D T M,k J J O,k L K G]),
  ([P K O Q],[k A A B,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A S,k L D S,k L F L,k L J J,k L J R,k L K B,k L K O,k E B I,k B K F,k K S F,k A R K,k I E Q,k A R L,k L L D,k A J M,k L L B,k D I B,k B M R,k F T L,k K E L,k A R M,k L K K,k A R Q,k J G B]), ([P G I K,P B D I,P L M O,N E Q S,P E G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A S,k A A T,k L L E,k B G T,k F K G,k F T J,k I M D,k A L O,k D I K,k E E M,k F F K,k J G A,k F S A,k J G F,k K K A,k J A M,k D L G,k E A J,k G Q G,k I E O,k E K Q,k B T M,k G I I]),
  ([N B E I,N D E O,N E O R,N I L S,N A B D,N F K M,N E I K,P B D F],[k A A L,k A A Q,k A A S,k K R M,k G O J,k D L Q,k D J O,k G O K,k K G F,k B S L,k E F K,k I J R]), ([N D E L,N G I R,N I L S,N D F J,N E O Q,N E O R,N A B D,N E I K,N I O S,P E G I,N E L O,P I K O,N M O R,N E L M,N D L O,N E L S],[k A A D,k A A G,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L L E,k B S I,k A J R,k A S L,k D I G,k I Q E,k B L G,k D L Q,k D D M,k D I K,k D S Q,k E E M,k B E Q,k I F L,k I G I,k A O R,k B D B,k I G K,k F B R,k F Q R,k B G Q,k E E G,k A O Q,k I G L,k I A J,k B I D,k I G O,k A E S,k I Q F,k D K J,k K G K,k D L S,k J L F,k L L G,k G M I,k B S O,k B S R,k G I I,k I Q G,k B T O,k D K O,k J B K,k K G F,k E F K]),
  ([P K M R,P B E I,P E G I,N D F J,N G I R,N I L S,N K Q R],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k B M T,k B M A,k K G F,k D I K,k D S I,k E E M,k K E E,k B M B,k E F K,k F D S,k K G L,k F B R,k F Q R,k D J L,k J M B,k A I B,k D S M,k B T O,k D F E,k I A J,k I S A,k G I I,k G M I]), ([N A B E,N B E G,N E L O,P G K M,N E L M,N M O R],[k A A L,k A A Q,k B S Q,k B S R,k E D G,k I Q G,k I M F,k E E G]),
  ([N K M O,P B E F,P E G I,N E L O,P L M O,P O S T,P I K R,P E F K,N M O Q],[k A A L,k A A Q,k A A T,k K R M,k E B M,k E E F,k B M A,k E B I,k G S R,k E F B,k J J L,k F Q M,k I Q F,k K F Q]), ([P B E G,N E L O,P E G I,N I L S,P I K O,P L M O,P I K R,N M O Q,P Q S T,P F J Q],[k A A D,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k B M A,k D A K,k D S I,k E E M,k E E Q,k E F B,k E K E,k K G L,k B R T,k K F I,k D S M,k I A J,k E O F,k F Q R,k G K F,k I S F,k I S J,k K E E,k A B R,k B S O,k D S S,k B L I,k F K R,k J M K,k D A F,k L L L,k B I D,k B L O,k F K M,k E E I,k D S K,k K G K]),
  ([N A B E,N F G K,P E G I,N D F J,N G I R,N I L S,N K Q R,N E L O,N B E G,N E L M,N M O R,N E I K],[k L L K,k B S T,k D T F,k L L J]), ([P K M Q,N G I R,N D G I,N I L S,N A B D,N E I K,P B D F,P E I O,P A B E,N G O Q,N F G O],[k A A G,k A A I,k A A L,k A A Q,k A A S,k K R M,k E A D,k J L F,k D L Q,k K E E,k F B R,k G M I,k G O J,k G O K,k D J O,k B S L,k K G F,k I K A,k E F K]),
  ([P K M O,N E L O,P E G I,N I L S,N K M Q,P I K O],[k A A A,k A A G,k A A I,k A A T,k B I D,k K D S,k I Q F,k E E I,k D S K,k K G K]), ([N A B D,N M O R,P E G I,N D F J,P Q S T,N E Q S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k B S I,k E F O,k A T G,k B M A,k D B A,k D E R,k D L Q,k B G T,k A L O,k D D M,k D I K,k D R T,k D S I,k E E M,k E E O,k E E Q,k B J I,k E F B,k G J G,k F S A,k A E B,k B B R,k J F L,k A T E,k B R G,k J G F,k A T F,k B R T,k A K I,k F G J,k K G B,k K G L,k B S K,k D J L,k D S M,k L L F,k A O R,k G B A,k B D E,k D S D,k D S E,k D S F,k A O Q,k G D G,k K G I,k J F G,k K F E,k K F I,k B J D,k A S O,k F J S,k J F F,k A S I,k A S Q,k L L I,k L L M,k A D R,k L L O,k A B I,k E O F,k A G T,k I A B,k I A G,k G S K,k L L Q,k D T T,k L L R,k E E F,k G R J,k I F Q,k G D D,k I Q F,k K F Q])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N E L O,P J K M,P A B D,P O S T,P L M O,N M O Q,P E G I],[k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k A R T,k B M A,k D L Q,k E B I,k I M D,k E F B,k I F L,k J J L,k D S E,k E I M,k I Q F,k K F Q,k F B M,k J I D,k G L R,k D I J]), ([N K M O,P A B D,P E G I,N E Q S,P L M O,P O S T,N M O Q],[k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k K R M,k E E F,k E G G,k E G I,k B J I,k B M A,k D L Q,k L L T,k J G F,k A T F,k E F B,k E I J,k I F L,k G D T,k K K A,k L G S,k J A M,k D S E,k K F E,k K F I,k A S I,k A S O]),
  ([N M O R,N D F J,P E G I,N E Q S,P Q S T],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L L S,k E F O,k B M A,k A L O,k D I K,k D S I,k E E M,k E E O,k E E Q,k E F B,k J F L,k B R G,k J G F,k A T F,k B R T,k K G L,k L M A,k D S M,k B I E,k F S D,k F T J,k A T K,k D S D,k D S E,k D S F,k K G I,k K F I,k B J D,k D T J,k A S O,k J F F,k A S Q,k L L R,k K E E,k F B R,k G M G,k G M L,k I I J,k I I L,k G I K,k D B D,k J M B,k E F K,k K G F,k D B M,k D K O,k G I S,k I Q G]), ([P L M O,P A B D,N E Q S,N K M O,P O S T,P E G I],[k A A G,k A A L,k L L E,k L M A,k E E M,k G I B]),
  ([P A B D,N E L O,P E G I,N E Q S,N K M O,P O S T],[k A A G,k A A I,k A A K,k A A L,k A A T,k L L E,k L M D,k D S I,k E E M,k E E O,k J F L,k A T F,k K G L,k A S M,k D S M,k I O K,k A S I,k E I I,k K K I,k D I G]), ([N L M O,P B D F,N E L O,P B D G,N E L S,P E G I,P G I O],[k A A D,k A A E,k A A G,k A A L,k A A Q,k A A T,k K R M,k L L E,k A O R,k I O K,k E D I,k E F M,k B M A,k D I K,k E E M,k A Q G,k A S I,k E F B,k F G J,k F B S,k K J R,k K K I,k G M Q,k D T J,k D T O,k I S K,k F G K,k D A J,k J S L]),
  ([N E L O,P M O R,P E G I,N D F J,N E Q S,P O S T],[k A A D,k A A G,k A A I,k A A L,k A A O,k A A S,k A A T,k L L E,k G G L,k A T J,k D I K,k D S I,k E E M,k E E O,k L M E,k A K B,k J F L,k A T F,k B S I,k B S J,k K G J,k K G L,k A S M,k D S J,k D S M,k A O M,k L M F,k G D B,k F Q L,k G I B,k G S K,k D T T]), ([N L O S,P B D I,P E L O,N A M O,N B E G,N D E L,P E G I,N E O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k K R M,k K D R,k B M A,k B G T,k A L O,k D I K,k K J S,k E F B,k F S A,k K F I,k D S E,k J A M,k D L G,k E A J,k G Q G,k I E O,k G M M,k B T M,k G I I]),
  ([P L O S,P E L O,N E O S],[k A S Q,k A S O]), ([N D F J,N E Q S,P E G I,P Q S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k K R M,k L L E,k L M B,k K D R,k B M A,k A L O,k D S I,k E E M,k E E O,k E E Q,k J G D,k E F B,k F S A,k J F L,k B R E,k J G F,k A T F,k B R T,k A K I,k K G L,k J G E,k L M G,k D S M,k A R S,k L M J,k E F M,k K F I,k K J S,k F B S,k F Q T,k D S E,k I A R,k I B A,k J A E,k L M I,k L G S,k B S K]),
  ([P E L O,P D E L,P E G I,N E O S],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L M J,k I A R,k B M A,k E E M,k E F B,k F Q T,k K F I,k E F M,k D S E,k F F K,k I M D]), ([N L O S,N E L O,P E G I],[k A A G,k A A I,k A A L,k A A O,k A A T,k L L E,k K F J,k B Q M,k E E M,k D S R,k B Q I,k I S J]),
  ([P L M O,P D F J,P E G I,N E Q S],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k D R J,k E B I,k A L O,k D S I,k E E M,k E E O,k F F J,k I E Q,k J F L,k G I B,k A T F,k A I J,k F F K,k K G L,k L M L,k I M A,k I M B,k D S M,k E A G,k E E F,k A O R,k I Q I,k L L R,k A O Q,k I E E,k K E E,k G T T,k F Q R]), ([N E Q S,P Q S T,P E G I],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k L L E,k L M K,k E B I,k D S I,k E E M,k E E O,k L M O,k I E Q,k J F L,k A T F,k E F M,k K G L,k L M L,k F Q T,k D S M,k A S M,k A O R,k I O K,k A O Q,k A S I,k F F O,k I A Q,k K K I,k K K D,k I E E,k I S J,k I S L,k D S R,k K E T]),
  ([P D E L,N L M O,N E L O,P E G I,P O S T,P L S T],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k K R M,k L L E,k L M M,k E F M,k A D S,k F G A,k B M A,k E B I,k A T J,k D R T,k D S I,k E E M,k F J S,k E F B,k G A G,k F Q T,k K G B,k K G L,k D T A,k D S M,k A O R,k I O K,k A O Q,k A S I,k E I I,k I A Q,k K J R,k K K I,k I J E,k I S J,k B S J,k D S R,k L M F,k B I S,k B S I,k J E L,k I E E]), ([N L M O,N E L O,P E G I,P O S T,P L S T,P Q R T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A T,k L L E,k L M R,k E F R,k E B I,k D I K,k D S I,k E E M,k D I D,k D I G,k B R M,k I E Q,k A O J,k G A G,k K K I,k K G L,k E T L,k F L R,k G B O,k D S M,k D K R,k D T K,k I G K,k G Q B,k D B F,k B S I,k G K J])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N B D F,N A E G,P K M O,N E L O,N F G K,N I L S,N I O R,N D E L],[k A A B,k A A D,k A A G,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k D I G,k I G O,k D T I,k E B I,k A T J,k D S O,k E E M,k I E Q,k A T I,k I G K,k F B R,k B S I,k D B D,k D B B,k B T R,k I G J,k A B D,k J M F,k G M K,k E F K,k K G F,k D B M,k D E E,k G I S,k I Q G]), ([N K M R,N B E G,P B D F,P K M O,N E L O,N F K M,N F G K],[k D J O,k D T F,k G O F,k I Q G]),
  ([N D E L,N E L O,P E G I,P Q S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L L E,k D I G,k B S E,k B M A,k D L Q,k E B I,k B G T,k D I K,k D R T,k D S I,k E E M,k E E Q,k B L T,k I E Q,k I G I,k A O J,k B B R,k F B R,k F Q R,k K L F,k B R T,k A O I,k I E M,k G A G,k L M S,k A J K,k K G B,k K G L,k A R T,k G I B,k D G K,k D S M,k I F K,k I F L,k A O O,k G A T,k G M L,k I A J,k D L E,k E E F,k G D G,k I Q I,k L L R,k L M T,k J L F,k G I K,k L O A,k K G F,k E F K,k B M E,k B M F,k I G M,k J L E,k B S L,k B T O,k G O K,k G I I,k G M I]), ([P A B D,P B D F,P E G I,P G I O,N G L O],[k A A D,k A A G,k A A L,k A A T,k L L E,k D I K,k E E M,k E J F,k G I K,k D T O,k G M L,k F B R]),
  ([N B L O,P B D F,P E G I,N E L O,N I L S,N G I R,N E I K,P O S T,N B E G,N G L S,P L M O],[k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L L E,k L M M,k A G T,k A R T,k B M A,k D E R,k D L Q,k D Q R,k E B I,k D D M,k D I K,k E E M,k B G G,k I M D,k E F B,k F I I,k A E B,k G S K,k I A B,k G I B,k J T I,k K G L,k A T L,k D S D,k D S E,k D T T,k D D E,k D S M,k K G I,k J T F,k A O Q,k I A G,k L O D,k L L O,k L L Q,k L L R,k E E F,k G R J,k I F Q,k G D D,k I Q F,k K F Q]), ([P B D F,N E L O,P E G I,P Q S T],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L M M,k L M Q,k L O B,k B M A,k E B I,k A L O,k D D M,k D R T,k D S I,k E E M,k E E Q,k J G G,k L F G,k E F B,k F I I,k A E B,k A O J,k B R T,k A I T,k B Q R,k F G A,k F J J,k G A G,k L M R,k K G B,k A R T,k G I B,k D J L,k I M A,k I M D,k E A G,k D S E,k D S F,k J E L,k L L M,k B J D,k A E S,k J E I,k L O E,k E O F,k F Q R,k A B I,k I S F,k B S O]),
  ([N D F J,N E O Q,P E G I,N E L O,N I L S,N G I R,P O S T,P L M O,N B D F],[k A A B,k A A G,k A A K,k A A L,k A A S,k A A T,k K R M,k L L E,k A R T,k B S I,k D B D,k G O E,k B L K,k E E M,k I M D,k J M B,k D G M,k G I B,k K G L,k A T L,k D S B,k E F K,k A R I,k L L T,k D S M,k K G F,k E I G,k E E F,k D T F,k D G T,k L L R,k I Q G,k I S O,k F B R,k G M G,k G M L,k I I L,k G I S,k D B M]), ([N E L O,P Q S T,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L M M,k L M Q,k L O B,k L O F,k B M A,k E B I,k A L O,k D S I,k E E M,k E E Q,k J G G,k A D S,k E F B,k F S A,k F D S,k B R T,k D B B,k B Q R,k F J S,k F G A,k G A G,k L M R,k J E O,k K G L,k A L L,k A R T,k D S M,k I G E,k I M D,k A O R,k A T K,k D S D,k D S E,k D S F,k A O Q,k K G I,k J E L,k B J D,k D T J,k J E I,k L O G,k I E B,k I E E,k I S K,k G T T,k F Q R]),
  ([P D E L,P O S T,P E L O,P E G I],[k A A K,k A J Q,k L M L,k F G G]), ([P K M O,P D G I,N I L S,N D E O,N K M Q,P I K O],[k A A A,k A A G,k A A I,k A A T,k B I D,k K D S,k I I B,k E E I,k D S K,k K G K]),
  ([P I K R,P L M O,P O S T,N I L S,P I K O,P A B D,P E L O,P E G L],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k A R S,k B M A,k D B A,k E B I,k E E M,k E F B,k G E D,k G E F,k K F I,k K E E,k E T M,k G B S,k J I K,k D K T,k E J A,k G K J,k D B F,k L O K,k E E F,k G L F,k J J L,k G D T,k I I B,k K F Q]), ([P L M O,P A B D,P E G I,N F I K,P O S T,P E L O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L O J,k E A F,k A R F,k E G R,k D L Q,k E A I,k E E M,k A O O,k I E L,k G D Q,k G E D,k G D G,k D S M,k D L J,k G B A,k B K J,k L O L,k D S E,k F T J,k I E R,k I M D,k D B F,k G D T,k K K A,k E A J,k J A M,k E T S,k A D E,k G M D,k G K K,k I J B,k D B J]),
  ([N B D F,P Q S T,P E G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L O I,k B M A,k E B I,k B G T,k A L O,k D S I,k E E M,k E E Q,k A R F,k E F B,k F S A,k A O J,k G E D,k B R T,k G D Q,k D B B,k L O J,k D S M,k I E O,k I E Q,k E A G,k B S I,k L O M,k E F M,k G E F,k I Q K,k D S E,k K F I,k E T M,k G B S,k J I G,k D K T,k E I R,k G K J,k I G Q,k D B F]), ([P L O S,P B D F,P E L O,P O S T,P E G L],[k A A D,k A A G,k A A L,k A A T,k L L E,k F M A,k G B S,k D I K,k E E M,k G Q B,k G E D,k D T O]),
  ([P F I K,P L M O,N G O Q,P E F I,N K Q R,P B D I,P E L M,P B D F,N B E G,N D E L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A S,k A A T,k L L E,k F S A,k B G T,k F G T,k D D M,k D I K,k E E M,k B T M,k G I I,k E K Q,k G Q G,k G Q K,k D L G,k B T A,k J A L,k J L B,k E T S,k G M E]), ([N F I K,P E L O,P B D F,P E G I,N I K R,N K Q R],[k A A G,k A A I,k A A L,k A A T,k L L E,k D I O,k E A J,k D S E,k E E M,k J A M,k G E D,k F M F,k E A O,k A F S,k G Q D])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P Q S T,P E G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L O I,k L O O,k K D R,k B M A,k E B I,k B G T,k A L O,k D I K,k D S I,k E E M,k E E Q,k A R F,k E F B,k F I I,k F S A,k A O J,k B R T,k A O O,k A K I,k L O J,k L O Q,k G D G,k K F I,k K J S,k D S E,k L O S,k E S B,k F K F,k I M D,k F G S,k G I K,k B T M,k B S K,k G I I,k L O R,k E F M,k F B S,k G E F,k G M M,k I Q J,k G Q G,k D L E]), ([N B E L,P F I K,P E F I,P E G L,N I K Q,P B D I,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A S,k A A T,k L L E,k K D R,k B G T,k D I K,k G Q G,k G Q B,k D L E,k D L G,k F S E,k J K A,k K J S,k E E S,k G B S]),
  ([P F I K,P B D F,P E G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L O T,k B A A,k B M A,k B G T,k F G T,k A L O,k D I K,k D S I,k B L S,k F I I,k E F B,k A J T,k A M I,k F S A,k I L A,k I M A,k B B R,k E F A,k F S G,k A M G,k A K I,k B T M,k F G J,k F S F,k D K F,k A O B,k E S B,k F K F,k G I K,k G I I,k B S K,k L Q A,k A F Q,k E K S,k E G B,k K J R,k E L G,k D T J,k J F A]), ([P O S T,P E L M,P Q R T,P E G I,P L O S,P B D F],[k A A I,k A A T,k B Q S,k D S I,k B Q R,k A O J,k L O Q,k A R T,k L M S]),
  ([N E L O,P E L M,P B D F,P G K Q,P B E L,P E G I,P Q R T],[k A A D,k A A E,k A A G,k A A I,k A A L,k A A T,k L L E,k A R T,k L M M,k D I K,k B F G,k E E M,k B J G,k E F M,k L Q D,k D S J,k K L S,k E E S,k F L R,k G A Q,k J S K,k K K I,k K G M,k F G K,k D S M,k D T O,k A O R,k A Q G]), ([P E L O,P A D F,P I K S,P E G I,P B E L,P L O S],[k A A D,k A A G,k A A I,k A A L,k A A T,k L L E,k E K T,k F M A,k A R F,k D I K,k E E M,k E E S,k G I I,k G D Q,k B I O,k D S M,k F K Q]),
  ([P I O Q,P Q R T,P E G I],[k A A B,k A A G,k A A I,k A A L,k A A T,k L L E,k L O T,k D S I,k E E M,k K J K,k K G L,k E G E,k G A G,k G A D,k K L F,k B K E]), ([N L S T,P G I S,P Q R T,P B D F,N E L O,P E G I],[k A A D,k A A L,k A A T,k L L E,k L Q G,k D I K,k E E M,k D S M,k K L F,k A O R,k I S J,k A Q G,k D S R,k D T O,k K I J,k F G M,k B E B]),
  ([N O S T,N E L O,N E L M,P B E L,P E G I,P Q R T,P B D F,P I K S,P G K S],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L Q G,k E E S,k D L Q,k E B I,k D D M,k D I K,k D S I,k E E M,k D S M,k B F I,k B I O,k F I I,k I O K,k B E R,k F K Q,k J E F,k G I B,k L Q I,k A E S,k E L D,k F G A,k G A G,k B S O,k G I I,k I F L,k B T O,k E E F,k I Q D,k K G D,k E F G]), ([N A B E,N B E G,P E G I,N E L O,P I K O,N M O Q,N E L M,N D F J,N I L S],[k A A D,k A A L,k A A Q,k A A S,k A A T,k L L E,k B S Q,k L O T,k E D G,k A T J,k D I K,k B L S,k I M F,k A L R,k G I I,k B L R,k E E F,k B T O,k L L R,k I Q D,k K G E,k B M D,k E F J]),
  ([N B E G,N E L O,P B D F,P E G I,P O S T,N I L S,P L M O,P I R S,P I K R,P L O S,P B E L,N E L M],[k A A B,k A A G,k A A L,k A A Q,k A A S,k A A T,k L L E,k L O F,k B Q S,k A F I,k B I M,k E B I,k I M D,k B L S,k E E M,k B Q R,k F I I,k D S D,k E F A,k G I B,k L Q K,k A B I,k E L D,k E O F,k J E I,k J E K,k L O E,k A Q M,k A Q O]), ([N E L O,P I K R,P E G I,P L O S,P B D F,P B E L,P Q R T,P I K S,P G K Q],[k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L O I,k L Q G,k L Q E,k B I M,k B M A,k D B A,k E B I,k D S I,k B L S,k E E M,k D S M,k I M D,k E F B,k F D S,k E F A,k A O R,k I O K,k D S D,k B J D,k B F J,k A Q G,k G I B,k L Q J,k G B A,k B K J,k L Q L,k F K T,k I A J,k D F R,k E O F,k F Q R,k J R T,k L L R,k E E F,k G L E,k J J L,k F Q M,k F K M,k K F O]),
  ([N E L M,N O S T,P Q R T,N I L S,N K M Q,N D E L,P E G I],[k A A G,k A A L,k A A Q,k A A S,k L L E,k D I D,k D L Q,k E E M,k I F L,k G I B,k E E I,k E E F,k K L K,k K G D]), ([N K Q R,P B E L,P E G I,P B D F],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L O T,k L Q B,k D B A,k B G R,k B L S,k E E M,k A T K,k B A B,k E A G,k E A J,k E E T,k E F A,k D T J,k B J B,k F T R,k K F G,k D S E,k L Q M,k F F R,k F L S,k F M A,k L Q F,k E A O,k K E D,k K E E,k E E S,k B T M,k G J O,k E F J,k F I A,k F I D,k K F B,k L Q O,k F I M,k F L M,k F L R,k E D A,k K L S,k K L K,k E B S,k F L K]),
  ([P G I K,P B E L,P L O S,P E G I,P I K O],[k A A L,k F T Q,k I Q E,k E E S,k F M A]), ([P E L M,P B E L,P L M R,N E L Q],[k A A E,k A A G,k F L Q,k A S D,k B R O,k E F T])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P M O Q,N F G L,P B G L,P L M R],[k A A G,k A A L,k L L E,k E E M,k G I B,k K L I,k D T K,k F O S]), ([N K M Q,N B E G,P B D F,N E L O,P K M O,N F K M],[k A A D,k A A S,k A A T,k D J M,k D D A,k G O F,k F T J,k I Q G,k A T L,k D T E]),
  ([P B E L,P B D F,P E G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k L L E,k L Q B,k L Q Q,k K D R,k D L Q,k E B I,k E E R,k K J M,k D D M,k D I K,k D S I,k E A G,k K J R,k K J S,k F I I,k B M K,k A E B,k A O J,k G A A,k L Q R,k F M B,k A F E,k A O I,k D S D,k D S E,k G D M,k K E K,k K E M,k K G I,k B I R,k L Q S,k F L T,k F Q B,k B E D,k E S G,k F I R,k F K K,k G A G,k G B B,k B E B,k G I K,k L Q I,k F G M,k L Q T,k D R M,k K L D,k L B F,k J K E,k L R A,k G G O,k E F I,k I I R,k J K O,k B S L,k B T O,k G O K,k G I I,k E K L]), ([P I L S,N M Q R,P E G I,P K M T,P B D F,N E L O],[k A A B,k A A D,k A A I,k A A L,k A A Q,k A A T,k L L E,k L R B,k D L Q,k D I K,k D S I,k B L S,k E E M,k D D L,k L F G,k G Q I,k E S G,k G A G,k B L R,k G I K,k K L F,k B S L,k E F I,k I G M,k B M D]),
  ([N E L O,P K M O,P B D F,P E G I],[k A A B,k A A D,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k L L E,k L O F,k L R B,k D E R,k D L Q,k E B I,k D D M,k D I K,k D S I,k E E M,k D D L,k G T A,k A G S,k G Q I,k B B D,k A E B,k G Q B,k G Q J,k G G A,k A G R,k B B B,k G Q F,k A E S,k J K E,k A F O,k G Q E,k D B S,k L R A,k D D J,k D J Q,k G G O,k A M O,k L R D,k F T G,k K G E,k K G L,k E F J,k D K K,k I I Q,k L O D,k B S L]), ([P K M O,P B D F,P E G I],[k A A A,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L L E,k L R B,k L R E,k K D S,k B M A,k B I E,k F T J,k A L O,k D I K,k D S I,k B L S,k E E M,k E F B,k B I D,k D S D,k D S E,k G Q B,k A O J,k G E D,k K F I,k D T O,k E A O,k K E E,k L O Q,k G B R,k G Q D,k E E I,k K E M,k K E O,k E E T,k D J A,k K L K,k F S S]),
  ([P G L M,P D I L,P B D I,P I K R,P E M S,P A B E,P E G L,P Q R T,P M O S],[k A A E,k A A L,k A A Q,k K R M,k L L E,k G B I,k B M A,k E E M,k E F M,k E F B,k K L S,k E L G,k G B O,k G R T,k K F E]), ([P E L O,N K M O,P E G L,P B D F,N F I K,N B E L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A T,k L L E,k A F G,k L F G,k B L M,k D B A,k D L Q,k D D M,k D I K,k D S I,k B L S,k E E M,k D D A,k I E S,k G J I,k A E B,k G Q B,k G E D,k L O T,k G Q F,k D L J,k D T O,k E A O,k E F A,k B T R,k G B R,k G Q D,k D I M,k D I O,k K E M,k K F G,k E E T,k E R Q,k E S Q,k G B S,k J F B,k G I K,k E F G,k B S K,k L R G,k B F K,k I F R,k G G E,k E E F]),
  ([P Q R T,P B D F,P E G I],[k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A T,k L L E,k L O T,k L Q B,k L Q G,k L R B,k L R F,k E B I,k D I K,k D M D,k D S I,k B L S,k E E M,k E A G,k D S M,k B B D,k G Q B,k A O J,k E F A,k A O R,k G A T,k I O F,k B B B,k L R I,k A M B,k A F M,k G Q E,k A Q G,k D D L,k G T A,k G T D,k I Q E,k F T G,k D J R,k L B F,k K K I,k K L F,k B T D,k D E A,k B T Q,k G T B,k B K R,k G A G,k D D G,k K G I,k A O L,k D D S,k G D B,k J M L,k B F T,k E M E,k E R I,k D T T,k G I B,k K L S,k D E G,k G B O]), ([P B D F,P E G I],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A T,k K R M,k L L E,k L Q B,k L R B,k L R F,k L R J,k E E R,k D D M,k D I K,k D S I,k B L S,k K J K,k E A G,k B M R,k A E B,k G Q B,k A O J,k E E T,k E G D,k E G L,k G Q F,k L R I,k K J R,k G B T,k D D L,k I Q E,k G A A,k B G E,k D K E,k L B F,k K E K,k K G I,k G B M,k G A G,k D T K,k K L D]),
  ([P I K Q,P M O R,N F G L,P M R S,P E G I,P K Q R],[k A A E,k A A G,k A A I,k A A L,k A A Q,k A A T,k K G I,k K J R,k E E R,k D S I,k A O J,k G A A,k G A G,k K E K,k K L D,k G B M,k D T K]), ([P G I K,N E L O,P E G I,P L M S],[k A A A,k A A B,k A A E,k A A K,k A A S,k A A T,k L L E,k I Q E,k L R K,k B G T,k I M D,k A L O,k E A G,k F F M,k F S A,k I E O,k D B B]),
  ([N E L O,N F G L,P E G I,N Q R T],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k L L E,k L R K,k B M A,k E B I,k E E R,k B G T,k D S I,k B L S,k B L T,k A O J,k B B R,k E E T,k A O I,k A T R,k K J R,k D T G,k L R M,k D S D,k D S E,k G D M,k K E M,k K G I,k B I R,k B Q Q,k G B R,k E S G,k F F E,k G A G,k J E E,k G B B,k I E E,k B Q R,k B S I,k D B D,k E I L,k J K D,k J K O,k I G L,k B M E,k E F G,k E F I,k E F K,k G G O,k L R L,k D K M,k L B F,k G B F,k I G O,k G I S,k D B L]), ([N F G L,N Q R T,P E G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k A A T,k L L E,k L R K,k L R O,k J J K,k K D R,k B G T,k D S I,k B L S,k E E M,k D B B,k A O J,k E E T,k G E D,k K J S,k D T O,k F F R,k G B R,k G B S,k I E O,k K E M,k E E S,k E A G,k D S D,k F T Q]),
  ([P G I K,P I K O,P K Q R,N G L M,P E G I],[k A A G,k A A L,k A A S,k J R K,k F T Q,k F T J,k I M D,k E E S,k K K A,k G D T]), ([P E L O,P F I L,P K Q R,N G L M,P E G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L R K,k K D R,k E B I,k E E R,k B G T,k A L O,k K J S,k F S A,k F F R,k D B B,k I E Q,k I E O,k B S I,k E A G,k L R R,k D S D,k K E M,k K G I,k J J F,k I K F,k E J E])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N Q R T,P E G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L R K,k L R Q,k D E R,k E B I,k E E R,k A L O,k D A K,k D M D,k D S I,k B L S,k A T M,k G O R,k F S A,k A M A,k E E T,k A K F,k A K K,k D B B,k A M J,k K J R,k E T T,k F R F,k L R S,k L R M,k D S D,k D S E,k F Q K,k G D M,k K E K,k K G I,k B I R,k B E D,k E R K,k F F E,k F R I,k I K F,k J E A,k G B B,k B E B,k I E E,k B S I,k B T O,k E I L,k E J E,k E J M,k E J Q,k J K O,k D B F,k A E O,k E F I,k I G K,k G G O,k D B L,k I G O,k L I K,k B R L,k K L D,k B R K,k D I D,k J J E]), ([P I K Q,P K Q R,P E G I],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k L R K,k L R T,k K G I,k D L Q,k E B I,k D S I,k K J F,k G A G,k J I T,k K K E,k F R K,k I K K,k B S I,k E J E]),
  ([P K Q R,P E G I],[k A A E,k A A G,k A A I,k A A Q,k A A S,k A A T,k L R T,k L S A,k K J R,k B O I,k D S I,k D S D,k A O J,k F T M,k L R M,k K K F,k G E D,k G B O,k E A O,k L R S]), ([N I K Q,P E G I],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A S,k A A T,k L L E,k L R K,k L S B,k B G T,k A L O,k D S D,k E E M,k B I T,k E A J,k F S A,k I M D,k B I S,k D B B,k D S R,k I E O,k F F K,k F F M,k E F M,k K K I,k F Q T,k I S J,k I A R]),
  ([P D E M,P E L O,P E G I],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A T,k L L E,k L O T,k L R K,k L R T,k L S D,k E B I,k B L S,k L Q G,k E F A,k D S M,k B J B,k K F G,k F F R,k I E Q,k B S I,k E I Q,k E I R,k J E S,k J I G,k B I O,k E E S]), ([P G L M,P L Q R,P Q R T,P L O S,N L O Q,P E G L,P L M S,N D E M,P M R S],[k A A D,k A A E,k A A I,k A A T,k G B O,k G B M,k E E A,k D A K,k B O R,k K L S,k E T T,k E F M,k D T O,k G B I,k G B S,k K L K]),
  ([N F G L,N O S T,P E G I,N M O Q,N G L M,N L O Q],[k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k L L E,k L R Q,k L S D,k D T O,k D R B,k E B I,k K E E,k B I K,k A O F,k J J O,k G B R,k E E F,k E E I,k B I D,k K E O,k K L K,k D S K,k G A J]), ([P K M O,P M Q R,P F G L,P E G I,P M O S,P G K M],[k A A I,k A A S,k A A T,k L R T,k J R J,k B I E,k K G D,k L Q G,k B I D,k G A G,k B K D,k G A J,k K L E,k D S K,k B J M]),
  ([P M Q R,P L M O,P A B D,P I Q R,P E G I,N B E L,P F G L,P G K M,N O S T],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A T,k L L E,k L R K,k L R T,k D E R,k E B I,k E E M,k K J A,k K L K,k L Q G,k G O R,k G I B,k L S I,k D S M,k A K F,k E E F,k G R L,k J J L,k E T G,k G A J,k G K J,k K I L,k D B F,k J J B,k I K G,k E J E]), ([N M Q R,P I Q R,P E G I,N K M Q],[k A A G,k A A L,k A A Q,k A A T,k B L B,k E E I,k G B B,k E B I,k B L D,k J J L,k B E K]),
  ([P M O Q,P E L M,P A B D,P L M S,P D G L,P G I O,N D E M,P Q R T],[k A A D,k A A G,k A A L,k L L E,k E E M,k G E F,k K L S,k I G Q,k E T L,k D B F,k G K J]), ([P L M O,P F G L,P E G I,P I Q R,P E L O],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L R K,k L S D,k G B B,k K F J,k E B I,k D A K,k E E M,k B D F,k J K L,k F F R,k G E D,k A T L,k G J L,k I E Q,k K E E,k B S I,k D T E,k L S K,k A B A,k L O M,k E K T,k L S J]),
  ([P F G L,P I Q R,P E G I,P E L O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k L L E,k L O T,k L R K,k L R T,k L S D,k L S E,k L S M,k K F J,k D E R,k E B I,k D I K,k B L S,k L Q G,k A S A,k B J G,k E F M,k F F R,k G O R,k I F S,k E F A,k D S M,k D S J,k I E Q,k A K F,k B D J,k B S I,k K F D,k L S L]), ([P I Q R,P E L O,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L O T,k L R K,k L R T,k L S B,k L S D,k L S E,k L S O,k G B B,k K F J,k B M A,k E B I,k B G R,k D S I,k B L S,k E E M,k K I B,k J J K,k F F R,k B M B,k A O J,k B D R,k E F A,k G E D,k D B B,k I E Q,k D T S,k D T O,k E A O,k K E D,k K E E,k B S I,k G B S,k J J A,k I F T,k B M F,k L S K,k E J E,k K F D,k E F K,k I K F,k I K J,k L S F,k L Q O,k D K S,k G E A]),
  ([N M O Q,N F G L,P E G I,N L O Q],[k A A A,k A A E,k A A I,k A A S,k L O T,k L R Q,k L S D,k D T O,k E F M,k D R B,k K E B,k K E E,k B J I,k A O F,k E F A,k E G K,k K F G,k G B S,k L S G,k G B I,k G B K,k K L K,k E D T]), ([N F G L,P L M S,P E G I,N L O Q],[k A A I,k L R Q,k L S R,k D R B,k E E A,k B O L,k A O F,k K L S,k D T L,k G B O])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P M O Q,P E L O,P A B D,P L M S,P D G L,P G I O,N D E M,P Q R T],[k A A G,k A A L,k L L E,k L S L,k E E M,k A R R,k G E F]), ([N E L M,N K M Q,P E G I,N O S T,N D E L,N B E L],[k A A I,k A A L,k A A Q,k A A T,k L R T,k D I E,k D E R,k D S I,k L Q O,k G R L,k G A G,k E E I,k K L E]),
  ([P M Q R,P A B D,P Q R T,N D E M,P G I Q,P I O S,P G I O,P D G L,P L M O,P E L M,N O S T],[k A A D,k A A K,k K L K,k E T G,k G K J,k D B F,k I I F,k I K G,k J J G,k E J E]), ([P E L O,P E G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L O T,k L R K,k L R T,k L S D,k L S E,k L S Q,k D B A,k D E R,k E B I,k B G R,k A L O,k D A K,k B L S,k E E M,k L Q G,k D S R,k G O R,k F S A,k E F A,k G E D,k D S M,k D B B,k B J B,k F S F,k K F G,k E A O,k K E D,k K E E,k F F R,k L M J,k I F T,k E F J,k G J M,k I E Q,k K F D,k B S I,k L S S,k A B A,k E I T,k A K F,k E T T,k E K T,k L S T,k E D K,k I I A,k L O M,k E E S,k L T A,k B I O,k L T B,k E D A,k E T J,k G K J,k D B F,k I I I,k I K G,k J J I,k E J E]),
  ([P E L M,P E M S,P G I O,P Q R T,N B D F,N E L O,P E G L],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A Q,k L L E,k A R T,k E B I,k E E M,k E F M,k K L S,k F G F,k A J O,k D I G,k I E Q,k K K I,k B S I,k G B O,k L S L,k D K R]), ([P A B D,N K M Q,N O S T,P E G I],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A T,k L L E,k L R K,k L R T,k L S D,k L T D,k E G R,k E E S,k D L Q,k D S I,k E E M,k L Q G,k B I K,k I E L,k D S M,k B I Q,k B I O,k J E F,k J E S,k E I L,k L T E,k D I G,k L Q O,k K L F,k G A G]),
  ([P M Q R,N O S T,P E G I],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L R K,k L R T,k L S B,k L S D,k L T D,k E E S,k E B I,k G G O,k A L O,k D S I,k E E M,k L Q G,k B I K,k L T F,k F D S,k D S M,k B I Q,k F S E,k B S I,k B I O,k A T K,k I E B,k I E Q,k J E F,k D T J,k F G A,k I S K,k K L F]), ([P D F J,N M Q R,P L Q S,N E L M,N D E I],[k A A B,k A A K,k A A L,k A A Q,k A A S,k D R J,k E B I,k F F J,k I E E,k I E Q,k A I J,k F F S,k I M B,k I T S,k E E I]),
  ([N O S T,P E G I],[k A A E,k A A I,k A A K,k A A L,k A A O,k A A T,k L L E,k L R K,k L R T,k L S D,k L T D,k L T G,k E E B,k E E S,k A L O,k D S I,k E E M,k E E O,k L Q G,k B I K,k B R E,k B Q J,k D S M,k B I Q,k F S E,k E F O,k A O R,k G A T,k B I O,k A T K,k A R T,k A O Q,k E S L,k J E F,k F F I,k L T I,k B S I,k E I L,k L T F,k D I G,k B M M,k K L F,k L M T,k G A G]), ([P K M Q,N M Q R,P E G I],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L L E,k L O T,k L R K,k L R T,k L T D,k E B I,k F T K,k K E E,k D S I,k B L S,k B M M,k E E M,k L Q G,k A T L,k D S F,k E F A,k I Q I,k F B R,k F Q R,k K L F,k D S M,k B J A,k G A G,k A O R,k G A T,k G M L,k K G E,k A O Q,k L M T,k E F J,k G T T,k F G A,k I E E,k J E G,k D B D,k J K O]),
  ([P J K M,P E G I],[k A A G,k A A L,k A A Q,k A A T,k L L E,k L O T,k L R K,k L R T,k L S D,k L T D,k L T J,k E B I,k B L S,k E E M,k L M M,k J J L,k E F A,k B Q S,k I Q F,k B Q R,k K F O,k L M S,k F R R,k G I B,k I G F,k L L T,k B S I]), ([P E G I],[k A A G,k A A I,k A A L,k A A S,k A A T,k L L E,k L R T,k L S D,k L T D,k L T J,k L T L,k E E M,k L Q G,k B I K,k L M M,k D S M,k B Q S,k G B A,k B Q R,k B K J,k L M S,k G I B,k E E F,k L L R,k G G O,k L T K]),
  ([N B D F,P G I O,P O S T,N G L O,P K M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A S,k K R M,k L T M,k B D M,k K D R,k A D J,k B M A,k D E R,k D R J,k E B I,k J R L,k D F O,k B M G,k B L T,k E F B,k G O S,k A R J,k F F J,k D O I,k I K R,k B J I,k A R I,k K F I,k A I J,k D B R,k B Q S,k B S I,k B Q R,k E G S,k E I E,k E I G,k A L S,k I M S,k J K D,k D G T,k B M E,k E F K,k K G F,k F A K,k J G K,k G I L,k D G F]), ([P A B D,P B D F,P K M O,N G L O],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A T,k L L E,k L T M,k E B I,k D I K,k D M D,k D F O,k B B D,k E J F,k E G Q,k E G S,k B B B,k J K E,k E J G,k D F F,k D J R,k I M O]),
  ([P I O S,N E G L,P O S T,N G L O,P K M O,P G I O],[k A A D,k A A G,k A A K,k A A L,k A A S,k A A T,k L L E,k I M S,k F A M,k F O F,k K A L,k L T O,k J R L,k D I K,k D M D,k E E M,k G O L,k G O M,k F G O,k G F K,k B T L,k D J R,k J K E,k I M O,k D F F,k E O L,k G I M,k J Q R,k D M K]), ([N D F K,N F K M,N A L O,P G I O,N A B D,N B L O,N E G L,N G L O,N M O R,N G I K,N I O S],[k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K R M,k D J O,k B B Q,k D J S,k D L Q,k D R J,k D M D,k K G Q,k K G O,k I M O,k F F J,k D R R,k E F K,k D F F,k A T B,k B M E,k I A A,k I M R,k A J L,k B T K,k B S L,k G I J,k G O O,k G M J])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P D F K,N E K M,P K M O,N F G K,N B L O,N I O S,N A L O,P G I O,P B D F,N G I K,N F I K],[k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k K R M,k L L E,k L T M,k A K D,k I A E,k B D B,k G O M,k B K J,k B L G,k E B I,k I A M,k A E D,k B A J,k D M R,k G M J,k I K R,k I A I,k G O Q,k B T G,k D F E,k J M F,k E F K,k K G F,k D G T,k D K O,k G I R,k I A L]), ([N E G L,P G I O,P K M O,N A L O,N G L O,N B L O,N M O R,N F G K,N F I K,P O S T],[k A A D,k A A S,k A A T,k I M S,k L T O,k L T R,k J R L,k D M D,k L T Q,k L T T,k L T S,k J K E,k A L S,k A M A]),
  ([P G I O,P K M Q,N F G K,N M O R,P O S T],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L T M,k B D Q,k D L Q,k D R J,k B I I,k K E E,k D I K,k D M D,k D R T,k B M M,k E E M,k E E Q,k D A G,k D F O,k F F J,k F B R,k F Q R,k G E M,k G G A,k B Q K,k G T S,k J K K,k J R L,k L T O,k B Q R,k M A A,k I A B,k L T Q,k E S S,k F E J,k J T I,k K A G,k K A L,k I R R,k J L F,k K G B,k K G I,k L T T,k D J O,k D J T,k K G F,k I R M,k D R R,k E F K,k D F F,k A T B,k B M F,k I A A,k I R Q,k A J L,k B T K,k B S L,k G I J,k G O O,k G M J]), ([P D E F,P L S T,N I L M,P I L S,P A D E],[k A A D,k A A T,k D M D,k D S G,k E O L,k F A K,k J Q M,k G I M,k D M G]),
  ([P K M Q,P O S T,N M O R,N F G K],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L T M,k M A B,k E F O,k D R J,k D T I,k E B I,k K E E,k D S I,k B M M,k E E M,k E E Q,k D F O,k D O Q,k B J I,k F F J,k B D A,k I M L,k J J T,k B Q K,k K G L,k I K R,k B Q R,k A I J,k F A K,k F M T,k G O L,k B T L,k M A D,k D F F,k I M K,k D J R,k G O M,k B S I,k E I E,k G I L,k J G K,k D G F]), ([P A B D,P I K Q,N E L O,P O S T,P L M O,P J K M],[k A A D,k A A I,k A A K,k A A L,k A A Q,k K R M,k L L E,k L T M,k A R T,k B J I,k B M A,k D L Q,k D R J,k E E M,k D F O,k E F B,k I F L,k I L Q,k E G S,k G K O,k E I F,k I L O,k B F M,k F B D,k F B F,k I S L,k K F I,k D G D]),
  ([N E G L,N E I K,P A D E,P E I L,P B L O,P O S T,P B G L,P L M Q,P J K M],[k A A G,k A A I,k A A L,k A A Q,k K R M,k L L E,k B M A,k D R J,k E E M,k E F B,k I L O,k F Q R,k I D T,k D Q E,k E O K,k F Q D,k A B L,k K F I,k G K A,k D G D]), ([P D F K,P I K Q,P L M Q,P A D E,P O S T,P J K M,N E L O,P L M O,P F K M],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k K R M,k L L E,k L T M,k A R T,k M A F,k B B F,k B J I,k B M A,k D R J,k E B I,k E E M,k D F O,k E F B,k E Q O,k I L J,k I L Q,k I M B,k A I J,k B S I,k G R A,k G S M,k A G T,k F Q R,k I S L,k M A G,k E O Q,k G J T,k J R R,k J R S,k E M T,k D O I,k K F S]),
  ([N L O Q,P A B L,P B D F,N M Q R,N I Q R,N D E F,P G I M,N G L O,N E L O,P E F M,P F K Q],[k A A D,k A A E,k A A L,k A A Q,k A A T,k K R M,k J R S,k I S I,k I S G,k E F S,k B M A,k A T J,k E B B,k D F I,k E F B,k A T I,k J O K,k D F A,k E M T,k I S E,k G S L,k D J F]), ([P E G L,N D E F,N M Q R,N E L O,P O S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L T M,k E F S,k B M A,k D L Q,k D R J,k E B I,k B G T,k A T J,k D E T,k D S I,k E E M,k D F O,k K J L,k E F B,k F F J,k A T I,k B B R,k B R E,k A J A,k E G S,k F E F,k F E I,k F E J,k D F A,k F E D,k E F D,k F F L,k J T I,k D O S,k I M A,k I O T,k M A E,k B O E,k E B Q,k E E I,k B O B,k E G L,k B L O,k I F D,k I L J,k I M B,k E A J,k L I K,k J S R,k A I J,k B T G,k K A L,k B L B,k B S I,k G J T,k M A I,k D J T,k M A J,k E O D,k G T S,k I R K,k I R M,k D J F,k D F I,k I A D,k J O E]),
  ([N D E F,P O S T,N M Q R,N E L O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k M A K,k E F S,k B M A,k D L Q,k D R J,k E B I,k B G T,k A T J,k D E T,k D S I,k E E M,k K J L,k E F B,k I E J,k F F J,k I L B,k A T I,k B B R,k B R E,k A L S,k A I J,k B T G,k D F A,k I K T,k E F D,k I L A,k M A E,k A R T,k B O E,k E B Q,k E E I,k B O B,k B L O,k I F D,k I F L,k I L O,k E A J,k L B F,k G F R,k M A F,k M A I,k G G A,k B S I,k D J T,k I S I,k I S G,k D K D,k D F I,k J O J,k J O K,k G T O,k F O Q,k J T M,k G J J,k E M L]), ([N B G L,N M Q S,N E L O,N L O Q,N K Q R,P J K M,P B D I,P E I L],[k A A A,k A A E,k A A K,k A A L,k A A Q,k K R M,k K D Q,k G Q Q,k B M A,k D L Q,k G R B,k E F B,k I F E,k D L G,k I S M,k I S L,k K F S,k D G D]),
  ([P O S T,N M Q R,N E L O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L T M,k M A L,k E F S,k B M A,k D R J,k E B I,k B G T,k D M D,k E E M,k A O A,k K J L,k E F B,k F F J,k E G Q,k F D A,k F D B,k F D E,k B R E,k A M T,k E F D,k M A E,k A J E,k B J I,k B O E,k E E I,k B S K,k B O B,k B L O,k I L Q,k J J O,k J J Q,k L D A,k L B F,k F D K,k G G A,k M A M,k A G O,k E L Q,k F Q D,k F Q J,k G I J,k K F I,k B T J,k D M F,k F E T,k J L B,k D Q S]), ([P G L O,N M Q R,N E L O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L T M,k A Q G,k M A O,k E F S,k D L Q,k D R J,k E B I,k B G R,k A T J,k E E M,k E E Q,k D D A,k A Q J,k D R Q,k F F J,k A T I,k G G A,k B R T,k A D L,k I L B,k D I G,k D R B,k E A O,k K E D,k K E E,k F J F,k A I J,k E F J,k E E I,k I F R,k L D A,k F A T,k F O Q,k D F A,k G K O,k G Q Q,k I S E,k B S I,k I F E,k G Q T,k I S M,k D J F,k B L D,k B L B]),
  ([N L O Q,N D E F,N M Q R,N E L O],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L T M,k A S K,k M A L,k M A Q,k E F S,k D R J,k E B I,k K E E,k A T J,k D F O,k D Q E,k A S D,k B O K,k F F J,k B O E,k E E I,k A T I,k E G S,k F E I,k E G L,k B L L,k I L J,k I M B,k D F A,k E F G,k J R S,k J S R,k A I J,k B T G,k I S E,k E B B,k B L B,k B S I,k G J T,k D J F,k E M Q,k G S L]), ([P J K M,N B L M,P E F I,N M Q R,N O S T,N D L M,N G L M,N I L Q],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k K R M,k L L E,k L T M,k K D S,k D R J,k E B I,k K J O,k A L Q,k E E M,k D F O,k E G J,k I L J,k I L O,k I G F,k J J O,k E G L,k B R E,k G S J,k E G S,k F E I,k F D B,k B R G,k D Q L,k I L T,k B S I,k J S O,k J S R,k J T I,k B G L,k B T G,k E A T,k B L B,k B G K,k G S L,k E Q E,k D J F,k I R K])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P E G L,P B D I,P K M Q,P L O Q,N Q S T,N M Q R,N F G O,P F J M],[k A A D,k A A G,k A A K,k A A L,k A A S,k L L E,k L T M,k E E M,k A O G,k D F O,k A J A,k F E I,k A J J,k J T I,k J L E,k E F I,k E F J,k K L F,k K G E,k F J O]), ([P B D F,P L O Q,N M Q R,N G L O,N O S T,N D E F],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k L L E,k L T M,k E F S,k D L Q,k E B I,k A T J,k D I K,k D S I,k B L S,k E E M,k E E Q,k K J L,k I E J,k F I I,k A T I,k B L R,k B Q I,k B R E,k F Q R,k F R S,k B R T,k A K I,k D F A,k B Q G,k B R G,k E F D,k I A B,k G F E,k A G T,k A L L,k B F M,k M A S,k E E F,k E E I,k J R L,k L T Q,k I K R,k B S K,k D F E,k M A T,k A L S,k J K D,k J K E,k B M D,k E F G,k D F F,k E F I,k K G D,k I M O,k K L F,k D J R,k F M T,k G O M]),
  ([N D E F,N M Q R,N E L O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L T M,k M A L,k M A Q,k M A R,k E F S,k D L Q,k D R J,k E B I,k A T J,k D S I,k B L S,k E E M,k D F O,k M B A,k K J L,k I E J,k F F J,k A T I,k B L R,k B Q I,k B R E,k F Q R,k F R S,k A D J,k D F A,k B Q G,k B R G,k E F D,k G F E,k A G T,k A L L,k B F M,k B J I,k M A S,k E E F,k J R L,k I K R,k A I J,k D B R,k B S I,k E G S,k E I E,k A L S,k J K D,k B M D,k E F G,k E F I,k K G D,k K L F,k F A K,k J G K,k G I L,k D G F]), ([P E F I,P L S T,P K O S,P D E F],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A T,k L L E,k F D K,k G O D,k E B I,k D S I,k B B D,k F M T,k B B B,k J O B,k F D M,k D M R]),
  ([P L S T,P D E F,N G L O,N O S T,P K M O,N I L M],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L L E,k L T M,k A D K,k E E S,k D L Q,k D R J,k B I E,k G G L,k J R L,k D M D,k E E M,k L T Q,k M B D,k F F J,k B I D,k B I Q,k F D B,k F D J,k B R G,k D M G,k B I O,k D T O,k J K B,k J Q M,k F Q R,k A M L,k K G D,k K G L,k D O F,k E F G,k D O Q,k I A F,k J K D,k A K M,k A M M,k B S L,k B T K,k G O O,k G I J,k E L M]), ([N M Q R,N E L O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k M A O,k M A Q,k M B B,k E F S,k D L Q,k D R J,k E B I,k D M D,k D S I,k B L S,k E E M,k E E S,k A D K,k K J L,k F F J,k B B D,k E G Q,k F D B,k F D I,k B R E,k B B B,k D T O,k J Q K,k E F D,k L B F,k F D M,k F Q R,k B J I,k J K E,k J R L,k D M R,k G T R,k M B E,k D M Q,k F I L,k K L F,k K I G,k E E T,k E F I,k J Q B,k I Q R,k I I O,k B T K,k B S L,k G I J,k G O O,k E L L]),
  ([P F I L,P I L S,P L M S,P K Q R,P D E F,P M R S,N L M O,P K O S],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A T,k L L E,k L T M,k B A S,k B J S,k E D M,k E F M,k A D K,k B O I,k E B I,k A T J,k D M D,k A O A,k B A R,k B B A,k G E O,k F I I,k A T I,k E G Q,k F D B,k F D I,k A M T,k F D Q,k F D R,k A K I,k D T K,k J O O,k D M T,k B S K,k D Q T,k J Q F,k F F E,k K E K,k B T J,k D G B,k G I J,k I M J,k E L S,k D L E,k G R B]), ([N F I L,N L M O,P D E F,P L M S],[k A A I,k A A K,k A A T,k E A K,k D M I,k D S I,k G O D,k F M M]),
  ([N L S T,P M O R,P M R S,P D E F,P L O Q,P L O T],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L T M,k B Q R,k A D K,k E B I,k E E R,k B G T,k A T J,k D M D,k B L S,k E E M,k A O A,k E E S,k F I I,k K L D,k A T I,k E G Q,k F D B,k G G A,k K K I,k K L F,k A M T,k A K I,k D T K,k M B I,k E E T,k B S K,k F D K,k M B G,k K G I,k D M E,k J K A,k D L E,k D Q Q,k G R B,k F E T,k E L S,k B T J,k G I J]), ([N B G L,N L M O,N G L O,N I L S,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k L L E,k L F E,k D E K,k E D M,k E F M,k E F Q,k G Q M,k D R J,k D M D,k D S I,k B L S,k E E M,k B R I,k D M T,k I K S,k F F J,k E G Q,k F D I,k F D J,k A G G,k K G L,k K K I,k A J E,k J Q F,k G O D,k B J T,k J R D,k B S K,k D M K,k K L S,k G R B,k G T G,k E E T,k D L E,k K E K,k J K A,k D D O]),
  ([N L M O,N I L S,N G L O,P D E F],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A T,k L L E,k L T M,k M B K,k E D M,k E F M,k E F R,k A T J,k D A K,k D M D,k B L S,k E E M,k A O A,k A T I,k F D B,k A M T,k D T K,k D T O,k L Q T,k K K I,k B J T,k E L S,k F O T,k M B I,k A B J,k G I J,k B R M,k K L S,k F D K,k B T A,k B T J,k E E S,k E E T,k F E T,k K E K,k D Q Q,k D M E,k F M G]), ([P L M O,N K M O,P D E F,P M Q S,P M O T],[k A A G,k A A L,k L L E,k K M I,k E E M,k L D A,k G I B,k E E F]),
  ([N G L O,P D E F,P M Q S,P F K M],[k A A D,k A A G,k A A K,k A A L,k A A Q,k A A T,k L L E,k B R O,k E E R,k D M D,k E E M,k F D B,k F D J,k D T O,k D T R,k J K E,k K K I,k L B F,k B R L,k M B J,k M B M,k M B I,k M B L,k J Q M]), ([P I L S,P D E F,P M Q R],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L L E,k L T M,k B R Q,k B K J,k B K K,k A D K,k E B I,k B G T,k G G O,k A T J,k D M D,k D S I,k B L S,k E E M,k A O A,k B B D,k F I I,k A T I,k E G Q,k F D D,k F D I,k F D J,k A M T,k B B B,k A K I,k F D M,k B S K,k D M O,k M B O,k B D L,k G G A,k G F K,k D L J,k D R B,k E A O,k F J O,k F F E,k B A S,k F D K,k F I D,k J M M,k B T J,k B A R,k D M K,k B T M,k G I J,k E O M,k J Q R,k E M B,k D O B,k E E S,k G R B,k E R L,k J Q G,k D L E,k K E O,k J O L,k D J A,k D I M,k K E M,k E E T,k K L E,k K L K,k D K B,k J Q D,k E F M,k K L S,k E M J,k J Q Q,k G S I,k B J R]),
  ([N B G L,N L M O,P D E L,N L O Q,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k K R M,k L L E,k D R K,k E D M,k E F M,k E A O,k E E A,k K E B,k A D K,k A D S,k G Q M,k B M A,k D B A,k D M D,k G Q R,k G G E,k G Q T,k A E M,k D M T,k D O B,k E F B,k G J K,k E G Q,k F D D,k F D I,k F D J,k D I A,k I F A,k J Q G,k B S K,k G R B,k D L E,k J K F,k D I M,k D I O,k K E M,k K F I,k E E T,k J M O,k J R E,k K L S,k E E S,k E M J,k J R D,k G S F,k J B M]), ([N L M O,P D E F,P G L O,P D E L],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k K R M,k L L E,k L T M,k B F O,k E D M,k E F M,k E F Q,k B D O,k A D K,k B M A,k A T J,k D A K,k D M D,k B L S,k E E M,k A O A,k B R I,k E F B,k A T I,k F B S,k F Q T,k G F K,k G G A,k A M T,k D R B,k E A O,k M B R,k F D K,k F O S,k G M O,k D M K,k A B J,k G I J,k I A S,k B T A,k B T J,k F E T,k F F B,k D Q Q,k I B D,k D I M,k D I O,k K E K,k K F E,k E E T,k F O T,k K L S])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P M O S,P B G L,P L M O,N F G L,N F G S,P F K M],[k A A G,k A A L,k A A Q,k L L E,k F O L,k J O S,k E B I,k E E M,k J J O,k G I B,k E E F]), ([N K Q R,P B G L,P L M O,P D E F,P M Q R],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L T M,k B R Q,k B M A,k E B I,k B G T,k G G O,k D M D,k B L S,k E E M,k A O A,k D F O,k E F B,k B B D,k F D B,k F D E,k F D I,k E E T,k A M T,k B B B,k F D M,k D M O,k M B O,k M B T,k A G O,k F E F,k F Q A,k K L K,k F Q J,k E A O,k F Q D,k F D K,k K F I,k K K J,k D M F,k D Q D,k J L B,k E L Q,k D Q S,k G I J,k F E T,k B T J]),
  ([P B G L,P L M O,P D E F,P M Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L T M,k M B Q,k M D A,k B R Q,k K D R,k E B I,k G G O,k D M D,k K G I,k K J S,k B B D,k F D B,k F D I,k D O G,k B B B,k F D M,k D M O,k M B O,k M B T,k E M B,k K K A,k B T D,k F M J]), ([P K Q R,N F G S,P I K O,N E F I,P F L O,N F G T],[k A A G,k A A I,k A A L,k A A O,k B I A,k J Q G,k K J S,k K E M,k J R E,k D M E,k E E S,k J O L]),
  ([P D E F,N E L O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k M B F,k A D K,k B M A,k D L Q,k E B I,k B G T,k A T J,k D M D,k B L S,k E E M,k B R Q,k G G O,k E F B,k B B D,k F I I,k A T I,k E G Q,k F D I,k F D J,k B B B,k A K I,k J Q J,k F D M,k B S K,k D M O,k M B O,k G G A,k D I G,k D R B,k E A O,k M B S,k F D K,k A R T,k G I B,k M D B,k G Q M,k G Q Q,k G Q T,k G R B,k A M Q,k D O B,k B T M,k D L E,k M D D,k D L G,k E E T,k I Q M,k D G D,k K F I,k E R L,k J R E,k K L K,k J O S,k J Q D,k E E F,k I F O]), ([P J K M,P I O S,P Q R T,N E L O,P L M O,N F I Q,N I O Q,N B G L,P F I L,P D E L,P M O S],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k L T M,k M B F,k M D E,k A R T,k A D S,k D E R,k D R J,k E B I,k D D A,k D F D,k A E M,k G R Q,k I L J,k I M B,k G R E,k I E T,k F A R,k G F I,k B S O,k G K O,k B S I,k G Q T,k D J A,k D J D,k D J F,k F S S,k J B R,k K I L,k E K J,k K D I]),
  ([N O S T,N F I Q,N F G S,P Q R T,N E L O,P L M O,N B G L,N I O Q,P F I L,P D E L,P I K S],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k L L E,k L T M,k M B F,k M D E,k L F G,k A D S,k E E S,k E B I,k E E M,k D F O,k G G O,k K L K,k A I M,k D F D,k A F E,k A E M,k B I O,k G I B,k A M J,k G R E,k I L B,k I E T,k M D F,k G Q Q,k B S O,k E E F,k D G K,k G D J,k J O S,k K G D,k E K M,k D J M,k J B Q,k G O J,k E I D,k B S I]), ([P G L O,N F G S,N B G L,P L M O,P Q R T,N E L O,P I K Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k K R M,k L L E,k L F E,k A Q G,k M A Q,k M D E,k B D O,k B M A,k D R J,k E B I,k E E M,k J J K,k A Q J,k E F B,k F F J,k G F K,k G G A,k D F A,k I L B,k D I G,k D R B,k E A O,k I S L,k I S E,k A I J,k G Q Q,k D G D,k D G E,k K F I,k M D G,k B Q S,k F B F,k B Q R,k G K O,k F S Q,k B S I,k K G K,k G Q T,k D J A,k K M D,k I L K,k G F R]),
  ([N G L O,N F G L,P L M O,P E K M,N E G L],[k A A G,k A A L,k A A Q,k L L E,k B F M,k I M S,k D R J,k E E M,k I L O,k G I B,k E E F]), ([N B G L,P L M O,N E L O,P Q R T,P I K Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L T M,k L F E,k M B F,k M D E,k D R J,k E B I,k E E R,k D M D,k E E M,k D F O,k J J K,k G G O,k A R J,k F F J,k G Q O,k D F A,k A R I,k I L B,k G Q R,k A I J,k B T G,k D G S,k M D J,k G G A,k M D I,k D I G,k E A O,k I S E,k A M F,k A T S,k J B O,k A M E,k A M S,k E I D,k E Q I,k E Q T,k B S I,k K D L,k K D M,k K L E,k G Q T,k K E O,k K L K,k D E I,k D J F,k D J A,k K D I,k F S S,k K I L]),
  ([P G L M,P A D E,P L M O,P I K Q,N E I K,P B G L,P G L O,P M Q R,P Q R T],[k A A D,k A A G,k A A I,k A A L,k A A Q,k K R M,k L T M,k A G L,k E L Q,k F O L,k F O O,k B J I,k B M A,k A G K,k B T D,k K L K,k D R A,k E F B,k F Q D,k K F I,k D G D,k D O I,k G K A,k I D J,k A B K,k E O J]), ([P G L O,P L M O,P Q R T,P I K Q,N E L O],[k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k L L E,k B F L,k A Q G,k M A Q,k M D E,k M D K,k D R J,k E B I,k A T J,k E E M,k A Q J,k F Q B,k A T I,k F Q A,k G G E,k I L B,k E A Q,k D F A,k I S L,k B T G,k M D L,k D Q D,k I L O,k K K J,k K L E,k E E F,k F Q D,k F S Q,k K L K,k K G D]),
  ([N I L S,P D F K,N B L O,P I M O,N G L O,P O S T,P K M O,P M Q R],[k A A G,k A A S,k L T M,k K G K,k J R L,k B K O,k D O O,k D O Q,k I A K,k L T O,k G O M]), ([N F G L,P O S T,N G L O,P B G L,P M Q R,P I K O,P Q R T,N M O R],[k A A D,k A A G,k A A I,k A A S,k A A T,k D T O,k D T R,k B R F,k L B F,k G G O,k D S I,k B Q R,k F Q R,k B I D,k J K E,k D J M,k M D O,k B E D,k F M T,k B E B,k B T D,k E M E]),
  ([P K M O,P O S T,N E L O,N K M R,N M O S,N G L O,P F I L,P E G L,N G M Q,P I K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L T M,k M A O,k M D E,k B I D,k B M A,k D R J,k E B I,k I Q I,k J R L,k E E M,k A O G,k D F O,k B O D,k E F B,k F F J,k A R A,k D O I,k I K R,k J J J,k A J A,k E G S,k F E J,k A J E,k K F I,k A I J,k B T G,k D F A,k A J J,k B S K,k B Q S,k B S I,k G J T,k I Q B,k B Q R,k E O F,k F J O,k G T S,k K G K,k K G L,k M D O,k D J A,k D O Q,k D J M,k I A D,k K A L,k I O Q,k J O E,k D F I]), ([P F K R,P D F I,P B D F,P O S T,P A B L,N I O S,N F L O],[k A A L,k A A Q,k K R M,k B M A,k E F B,k J O E,k J O G,k I A D,k E O F])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P D F K,P O S T,P A B L,P I K Q,N G L M,P L M O,P J K M,N E L O,P F K M,P B D F],[k A A I,k A A L,k A A Q,k K R M,k L T M,k M A O,k G S M,k B M A,k A G T,k E M S,k E F B,k E O F,k J R M,k K F I,k D O I]), ([P B L O,P O S T,P I K Q,N G L O,P A B L],[k A A I,k A A L,k A A O,k A A Q,k K R M,k L L E,k L T M,k E O F,k E O E,k B M A,k E E M,k E F B,k B Q I,k K F I,k J R R,k D O I]),
  ([N M O S,P L M O,N K Q R,N E L O],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L L E,k L T M,k A R T,k M B F,k M D E,k B R J,k D L Q,k D R J,k E B I,k A T J,k B L S,k E E M,k D F O,k B O A,k B R D,k I E J,k F F J,k A T I,k E E T,k D F A,k K L K,k I M A,k E A G,k E A J,k M D K,k M D M,k B F M,k M D Q,k A L S,k A T M,k E G S,k F E I,k F E J,k J T G,k J T I,k M D R,k E B M,k E E F,k L I K,k I F D,k I L J,k I M B,k K A L,k F T F,k G F I,k A I J,k B T G,k B B M,k B S I,k G J T,k D F L,k M D T,k M E A,k A M R,k D J T,k G T S,k I R K,k I R M,k K M D,k D F I,k M D S]), ([P J K M,N B L M,P E F I,P Q R T,N M O Q,N E G O,P M O S,P M Q R,N D L M,N G L M,N E L M],[k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k L L E,k L T M,k D E R,k D R J,k E B I,k I M A,k D F O,k G R L,k I L J,k I L O,k I G F,k I M B,k E A G,k G S J,k G F I,k E G S,k F E I,k F E J,k D Q K,k B K Q,k B S I,k J S O,k J T G,k B G L,k K A S,k E A T,k I R F,k B E M,k E E S,k G S L,k G S Q,k B E B,k B I Q,k D J D,k D J F,k B S O,k B I O,k K I J,k J E B,k E L D]),
  ([P K M O,N G L O,P Q R T,N K M Q,P G K M,P M O S],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A S,k L L E,k L T M,k J T A,k G G K,k J R J,k E B I,k G E R,k K G D,k E E M,k D F O,k E E I,k I K R,k F E I,k M B Q,k D Q E,k I M S,k B T G,k K L F,k D G S,k F A K,k G J E]), ([P L M O,N K Q R,N E L O],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L T M,k A R T,k M B F,k M D E,k M E B,k D R J,k E B I,k B G T,k A T J,k D S I,k B L S,k E E M,k D D A,k D F O,k G G O,k A T I,k B B R,k E E T,k G I B,k A D L,k D F A,k F E D,k I M A,k D O R,k E A J,k M D K,k M D M,k A E L,k F O L,k M E E,k F J Q,k E E F,k I L O,k I M B,k B T G,k G J T,k E M Q,k G S J,k M E D,k D Q K,k E Q E,k B G L,k B G K]),
  ([N D F I,P D E L,N I L M,P E F I,N L M O,N F I Q,N I O Q],[k A A G,k A A K,k D J F,k D J D,k K F F,k I O J,k F F M]), ([P B D F,P E G L,N D E F,P M S T,N L M O,N G O Q,N J Q R],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k K R M,k L L E,k L T M,k E D M,k E F M,k B J G,k B M A,k E B I,k A T J,k D D M,k D E T,k E E M,k D F O,k D O M,k E F B,k F I I,k A T I,k A E B,k F Q T,k G G E,k A J A,k F E E,k F E J,k D J L,k D F A,k I A O,k B D J,k K A K,k I R J,k I R K,k I R L,k K G M,k A T T,k B T G,k D O Q,k M E G,k D F L,k G J T,k I A T,k F G S,k E A G,k J R K,k D K F,k K F E,k E O B,k G S J,k G S L,k G T K,k G T L,k J O D,k G O M,k D B T,k D J R,k I O A]),
  ([P E G L,N J Q R,N L M O,N D E F,P Q R T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L T M,k E F M,k B J G,k D R J,k E B I,k D S A,k E E M,k A O A,k D F O,k D O M,k F F J,k F Q T,k K L S,k A M T,k E G S,k F E E,k F E I,k I A O,k A J E,k B D J,k J T I,k B S K,k M E I,k B S I,k A I J,k I K R,k I R L,k J R K,k B B E,k D A M,k D L E,k E B J,k G K G,k G S O,k K F A,k E O B]), ([P L M S,P A B D,N L M O,P M S T,P G L M],[k A A D,k A A K,k L T M,k F B B,k D F O,k G K O,k E I E,k D I D,k J G S]),
  ([P A B D,N L M O,P E F I,P M S T,P G L M,P I K O],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k K R M,k L L E,k L T M,k M E K,k E F M,k B M A,k E E M,k D F O,k E F B,k G G E,k K K I,k E G T,k D R B,k E A O,k I O B,k E I F,k I L S,k D G D,k K F E]), ([N I L M,P G L O,P I K O,P B D F,P D E L,P E F I,N L M O,N F I Q,N L M S],[k A A D,k A A G,k A A L,k A A Q,k K R M,k L L E,k L T M,k E A K,k E D Q,k K F F,k B M A,k E E M,k D J F,k E F B,k F B S,k F Q T,k G Q T,k K F E,k G M O,k D O I,k B T D,k I B E]),
  ([N L M S,P Q R T,N E F J,P B D I,P B D F,P I K O,N L M O,N E L O,N F G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k K R M,k L L E,k L T M,k M D E,k J J K,k E G B,k K J R,k B M A,k E E M,k D F O,k B T G,k D F A,k E F B,k K K I,k I Q A,k B K F,k D I G,k D L J,k D R B,k D T O,k E A O,k I S E,k E A J,k B K E,k M E M,k I S L,k E Q J,k F I A,k F K A,k G R T,k I L S,k D G D,k D J D,k D J F,k B S O,k E Q B,k K F I,k E L G,k K B F,k J E Q,k K J A]), ([N K Q R,N E L O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L T M,k M D E,k M E F,k B M A,k D L Q,k D R J,k E B I,k B G T,k A T J,k D S I,k B L S,k E E M,k A O A,k D F O,k E F M,k B M B,k I E J,k F F J,k A T I,k E E T,k A M T,k G G E,k D F A,k K L S,k M E J,k A J E,k A L S,k D Q B,k I L A,k I L B,k E A G,k A I J,k B T G,k M E L,k B S I,k B S K,k M E O,k B Q F,k F O T,k G F D,k K B E,k B Q E,k D L I,k E A K,k E Q B,k F J O,k G Q T,k I M T,k K G L,k D J D]),
  ([P M S T,P B D F,P F I L,N L M O,P I K O,N F I K,P K Q R,P E F I],[k A A E,k A A G,k L T M,k K J R,k B Q F,k B Q E,k F S Q,k K G I,k D I M,k D O G,k G Q T,k J R K,k F O T]), ([P D F I,P B D F,N L M O,P K Q R,P I K O,P F I L],[k A A D,k A A E,k A A G,k A A Q,k L T M,k F I D,k G Q T,k E F M,k K J R,k B O I,k K G I,k F Q T,k D O G,k I B E,k J R K,k B T D,k E L S])
]
private def rs26 : List (List Lit × List Cid) := [
  ([P B D F,N F I K,P E F I,P K Q R,N I L M,N L M O,P I K O],[k A A D,k A A G,k A A K,k A A L,k A A Q,k A A T,k L L E,k L T M,k E A K,k E D S,k E E R,k A O A,k D F O,k F D K,k M E R,k M E S,k B R K,k A M T,k B R M,k A I F,k A K J,k D I M,k E E S,k B T J,k D J R,k K E K,k K G I,k J M J,k J B Q,k B E B,k E Q I,k E O S,k K D K,k D Q B]), ([N G L M,N B D F,N L M O,P I K O],[k A A B,k A A D,k A A K,k A A L,k A A Q,k L T M,k D Q B,k J R K,k D R J,k E B I,k D F O,k F F J,k I K R,k E G S,k A I J,k B S I]),
  ([P I K O,N I L M,N L M O,N E L O],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A T,k L L E,k L T M,k D Q T,k E A K,k E D Q,k M D E,k M E Q,k E B I,k A T J,k E E M,k D D A,k D F O,k K J R,k A T I,k G G E,k A D L,k D F A,k I Q A,k M E T,k M F A,k B G A,k F J B,k B F T,k I E T,k F E K,k B S I,k I O B,k E I D,k E I F,k J B Q,k D G B,k K G I]), ([P F I K,P L M S,P E F I],[k A A D,k A A E,k A A K,k A A S,k L T M,k B G T,k I M A,k D F O,k I L A,k F F M,k A J A]),
  ([N L M O,N G L M,N E L O],[k A A D,k A A E,k A A G,k A A I,k A A T,k L L E,k L T M,k M D E,k M E Q,k B J G,k A T J,k K J R,k D O M,k A T I,k B D J,k D F A,k M F B,k M F D,k E A G]), ([N I L S,N G L T,P L M O,P K Q R,N D E F,N G L S,N G L O,N D F J],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L T M,k B F M,k J T E,k K G I,k K J R,k B O I,k D R J,k B G T,k A T J,k D R T,k D S I,k D F O,k B I F,k D O G,k G I B,k A T I,k K G B,k B B R,k D O O,k J R L,k D F A,k D J L,k F E D,k E E F,k K K A,k M F D,k I R A,k I L O,k J S O,k D I M,k B T G,k E G S,k E A T,k G J T,k B S I,k E M Q,k G S L]),
  ([P E G L,N D F J,P K Q R,N D E F,P L M O],[k A A D,k A A I,k A A K,k A A T,k L T M,k D S I,k D F O,k F E F,k F E I,k F E J,k M F F,k B E B,k B E D]), ([N G L O,P I L S,P A D E,P G K M,P K M O,N K M Q,N E G L],[k A A G,k A A I,k A A K,k A A L,k A A S,k L L E,k D Q E,k I M S,k J R J,k J R L,k E E M,k D G S,k F Q R,k G O L,k I A L,k E L L,k G I R]),
  ([P I L S,N E I K,P K Q R,P E F I,P A D E,P G K M,P K M O,N K M Q,N E G L],[k A A D,k A A G,k A A I,k A A L,k A A Q,k L T M,k M F I,k B O I,k E E R,k D F O,k G G A,k D R B,k E A O,k E Q K,k J B Q,k D G B,k E Q I,k K E M,k K D L]), ([N E G L,N M O Q,P G K M,P K Q R,P M Q R,N D E F,N G L M],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L T M,k D Q D,k G F O,k B O I,k D R J,k E B I,k I L M,k A T J,k K K J,k I L O,k I L B,k A T I,k E E F,k B T G,k D F A,k M F J,k K G I,k D G B,k D O G,k F M J,k J R L,k B T D,k G G A,k E M B,k D R B,k G Q Q]),
  ([N G L M,N E L O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L T M,k M B F,k M D E,k M E Q,k M F E,k K D R,k D R J,k E B I,k B G T,k D S I,k E E M,k D A G,k D F O,k G G O,k A R T,k K J S,k F F J,k B B R,k G I B,k F E D,k D O R,k M F K,k E S Q,k M F G,k A I J,k I K R,k I M B,k J R L,k E E F]), ([P D E I,P M R T,P G I M,P K Q R,N D E F,N B G L,P E F M,N D F J,P A D E,P I L M],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k L L E,k L T M,k A I F,k E Q J,k K J R,k B J I,k B O I,k E E R,k D I K,k D S I,k A O G,k D R B,k D R F,k F R F,k E B K,k F A F,k G G A,k B Q O,k G I L,k B S I,k G R A,k D J R,k I M O,k D F G,k J M E,k J Q B,k K D E,k F G R]),
  ([N G L O,N E L O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L T M,k M D E,k M E Q,k M F L,k E B I,k E E R,k B G T,k A T J,k D S I,k E E M,k D D A,k D F O,k K J R,k B F M,k A T I,k B D I,k A D L,k F E E,k E F M,k E F R,k D F A,k F J B,k D Q G,k I L B,k G E O,k B R K,k I L A,k I E T,k B Q O,k B T G,k D F K,k E A G,k I M Q,k M F B,k F M M,k F S J,k B T D,k D A L,k E L S,k M F M,k D G G,k E T D,k F L F,k J D E,k A B S,k E I D,k E Q I,k B S I,k K D E,k G O J,k J M E,k D J R,k D A E,k I M O]), ([P I K Q,P E F I,P G L O,P K Q R],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k L T M,k K G I,k K E M,k B O I,k E E R,k D F O,k G G A,k K D L,k E A O,k F E S,k J B Q]),
  ([P E I K,N E G S,N E L O],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A S,k A A T,k L L E,k L T M,k M D E,k M E Q,k M F L,k M F O,k B G T,k I Q I,k A T J,k E E M,k D F O,k K J R,k K K A,k A T I,k G G A,k F E E,k D F A,k D I G,k I L A,k F F M,k E A G,k I O M,k J D D,k G F R,k E E S]), ([P B G L,P G I K,P K Q R,P G L M,P L M O,P G L O],[k A A D,k A A G,k A A S,k E L Q,k F O L,k B T D,k K K A,k F M J])
]
private def rs27 : List (List Lit × List Cid) := [
  ([N E L O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L T M,k M D E,k M E Q,k M F L,k M F O,k E B I,k B G T,k A T J,k E E M,k D D A,k D F O,k K J R,k A T I,k G G A,k A D L,k F E E,k D F A,k D R B,k E A O,k F J B,k I L A,k M F Q,k F S J,k I E T,k E A G,k D I M,k D O G,k M F B,k M F S,k G Q Q,k G Q T,k D G B,k B S I,k M F R,k E I D]), ([N E G S,P L M O,P K Q R,P G L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k M F T,k K J R,k K D R,k J D O,k B G A,k K J S,k D L K,k K E L,k K E M,k B G F,k F F R,k B O B,k A Q T,k A J I,k G F S,k D G B,k D I E,k I O S,k J D L,k K K A]),
  ([P L M O,P G L M,P K Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L L E,k L T M,k M F T,k B F M,k M G A,k K D R,k B O I,k D R J,k E B I,k E E R,k B G T,k A T J,k D M D,k A O A,k D A G,k D D A,k D F O,k A R F,k K J S,k G E D,k F F J,k A T I,k A M T,k E S O,k A D L,k E I D,k F E S,k A R G,k F F R,k D L J,k E A O,k A J E,k F I T,k K D L,k K D M,k A J K,k I E Q,k B S K,k A K Q,k K E M,k E E S,k B S I,k D G B,k D K E,k M F S,k G Q T,k G R B,k G R G,k D I M,k D L E,k B S S,k I L A,k J O L,k D B Q,k E K B]), ([P E G S,N B G L,P K Q R,N G M O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k L L E,k L T M,k M F T,k K J R,k B O I,k D R J,k E E R,k B G T,k A O A,k D D A,k D F O,k A R F,k G E D,k F F J,k A M T,k I E A,k E I D,k F E S,k A R G,k D E K,k A J E,k B F T,k G Q Q,k K D L,k B S K,k F E K,k K E M,k G R B,k D G B,k D L E,k I O B]),
  ([N B G L,N G M O,P K Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L L E,k L T M,k M F T,k L F E,k M G D,k K J R,k K D R,k D R J,k B G T,k D M D,k A O A,k D F O,k A R F,k J J K,k J D O,k K J S,k F F J,k A M T,k G Q O,k A R G,k K E M,k A S Q,k A J E,k G Q Q,k A S G,k D G B,k A Q S,k I O B,k D L E,k E A G,k G R B,k I L A,k B S K,k D F A,k E G Q]), ([P B G L,P K Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L L E,k L T M,k M F T,k K D R,k B O I,k D B A,k E B I,k B G T,k A T J,k D M D,k A O A,k D D A,k D F O,k A R F,k K J S,k G E D,k A T I,k A M T,k A F B,k A R G,k F F R,k E K T,k F L T,k F M A,k A I S,k A J A,k A J K,k G J M,k B S S,k K E M,k E E S,k D K T,k I L B,k D G B,k E M B,k B S O,k F L B,k G I J,k E A G,k D F A,k F J T]),
  ([P K Q R],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L T M,k M F T,k M G F,k B O I,k D E R,k B G T,k D S I,k D F O,k A R F,k M G E,k G E D,k B B R,k G Q O,k A R G,k G G E,k K E E,k A G J,k G Q Q,k E F M,k D E D,k M G B,k G R Q,k I L M,k E E I,k D G B,k M F K,k K G I,k M B Q]), ([N G L M,N O S T,N F G S,P F K M,N E G L],[k A A G,k A A I,k A A L,k A A Q,k A A S,k L L E,k M F T,k M G G,k D Q B,k D R J,k B L S,k E E M,k I L O,k E E T,k G E D,k G I B,k K E E,k E E F,k E E I,k J O S,k K L K]),
  ([P M Q R,P L M O,N F G S,N D F L,P G L M,N O S T],[k A A G,k A A L,k L L E,k M G G,k G F S,k B L S,k D K B,k E E T,k J Q D,k K L K]), ([N M Q R,P M Q S,P D E F],[k A A E,k A A G,k A A I,k A A L,k A A S,k L L E,k M F T,k E F S,k E E M,k L D A,k G E D,k E E I,k K E E]),
  ([P L O S,P D E F,P A B G,P I K Q,N E G L,P F L O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A S,k A A T,k L L E,k M F T,k M G G,k G G J,k A D K,k B G R,k D M D,k B I K,k B L S,k E E M,k E E Q,k F F R,k B B G,k F I O,k E G Q,k F D D,k F D I,k F D J,k E E T,k G E D,k I E S,k F D O,k J M O,k J R E,k D L J,k K E D,k K E E,k B S K,k B R T,k E E S,k D M O,k E F J,k M G I,k M G K,k G F S,k M G J,k D K B,k E F M,k K L S,k E M J,k J R D,k G S I,k K F B]), ([P D E F,P I K Q,N B G L],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k K R M,k L L E,k M F T,k L F E,k A D K,k G Q M,k B M A,k D B A,k D M D,k E E M,k A R F,k A L T,k E F B,k G J K,k F D E,k F D I,k G E D,k A R G,k J Q K,k D O B,k E A O,k G Q Q,k M G L,k G Q T,k K F I,k D G D,k D I O,k I Q Q,k J L B,k G T M,k E M K]),
  ([N L M O,P E F I,N B G L,P I K O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k K R M,k L L E,k L T M,k M F T,k M G G,k D E G,k E F M,k B M A,k E B I,k B L S,k E E M,k D D A,k D F O,k A R F,k E F B,k E E T,k F Q T,k G E D,k G E F,k G G E,k F E E,k G D Q,k K L S,k I A R,k D E K,k E A O,k I Q J,k I L B,k M E L,k I E Q,k G R E,k B S I,k B S O,k G Q T,k D I O,k D I Q,k D J D,k K F I,k I M T,k A F K,k E K F,k E L G,k K B F,k J E Q,k E E S,k B I O]), ([P E G S,P M R T,N E G O,N B G L,P E F I,P L M O,P G L M],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k L L E,k L T M,k M F T,k M G G,k I O R,k B J I,k D R J,k E B I,k B L S,k E E M,k D F O,k B D K,k F F J,k I L B,k E E T,k G E D,k E I D,k F E S,k A I J,k E A O,k K D F,k K D I,k K D O,k B S I,k I R K,k G Q T,k D J B,k D J F,k I O O,k K I L]),
  ([P M Q R,P G L M,N B G L,P L O S,P L M O,P E F I],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k K R M,k L L E,k L T M,k M F T,k M G G,k B F M,k B O O,k G F S,k B J I,k B M A,k D B A,k E B I,k B L S,k D A G,k D F O,k F F R,k B G G,k M F D,k E G A,k B D K,k E A L,k E F B,k E E T,k E S O,k D I E,k G J M,k I E Q,k B G F,k G F I,k G R E,k B R R,k I L B,k E Q E,k B S O,k M G Q,k E K Q,k J D L,k K L K,k J G T,k E I E,k B S I,k G Q D,k D I O,k D J A,k K F Q,k I O O]), ([N M Q R,P L O S,N B G L,P E F I,P L M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k K R M,k L L E,k L T M,k M F T,k M G G,k B O O,k E F S,k B M A,k D B A,k D L Q,k E B I,k B G R,k B L S,k E E M,k D D A,k D F O,k A R F,k F F R,k M F D,k B M B,k E F B,k E E T,k G E D,k G Q O,k A R G,k G J M,k I E Q,k E A O,k K E D,k K E E,k I L B,k J B L,k A J K,k G R E,k B M F,k E E I,k B G F,k B S O,k E F K,k B L L,k I F E,k I F L,k E Q E,k E K T,k I R S,k K D O,k E K J,k J D G,k J D L,k E F G,k J G T,k E I E,k B S I,k G Q D,k D I O,k D J B,k K F Q,k I O O])
]
private def rs28 : List (List Lit × List Cid) := [
  ([P L O S,P E F I,N B G L,P L M O],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k L L E,k L T M,k M F T,k M G G,k M G S,k D E R,k E B I,k B L S,k E E M,k D F O,k F F R,k M G R,k E E T,k G E D,k G I B,k G Q O,k I E Q,k D E I,k G R Q,k E A O,k I L B,k I L K,k K L E,k E E F,k G R E,k F S Q,k B S O,k K G D,k K G K,k E K T,k K L K,k D J A,k J G T,k G Q D,k E I E,k B S I]), ([P I K Q,N B G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k K R M,k L L E,k L T M,k M F T,k L F E,k M G M,k B M A,k D R J,k E B I,k B G T,k B I K,k E E M,k D F O,k A R F,k J J K,k E F B,k F F J,k G E D,k G Q O,k A R G,k D F A,k D E K,k D L J,k E A O,k I L B,k G Q Q,k I L A,k M G O,k A I J,k M G T,k K F I,k D G D,k D I O,k G Q T,k B S I,k E I A,k E I D,k I R O,k J D S,k F B K,k A D I,k G M F,k G K Q,k I I K,k D B J]),
  ([N B G L],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A Q,k A A S,k A A T,k L T M,k M G G,k L F E,k M I A,k D R J,k B G T,k D M D,k A O A,k D F O,k J J K,k D L G,k E A J,k F F J,k A M T,k G Q O,k G R B,k A J E,k I L A,k B S K,k D F A,k E G Q]), ([P L M O,N E F I],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k K R M,k L L E,k L T M,k M F T,k M G G,k M I B,k B M A,k D R J,k E B I,k B G T,k A T J,k D M D,k E E M,k A O A,k D D A,k E F B,k A T I,k G E D,k A M T,k A F B,k D F A,k K E E,k A F S,k F D B,k F D E,k M D A,k A F R,k E E I,k M G K,k A G M,k I L F,k J J O,k F Q J,k E L Q,k J L D,k G I J,k K F S,k B T J,k D M F,k F E T,k J L B,k D Q S]),
  ([N E F I],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A S,k A A T,k L L E,k L T M,k M F T,k M I B,k M I D,k A T J,k D M D,k E E M,k A O A,k A R F,k B J G,k E F M,k A T I,k A M T,k D M J,k F B S,k F Q T,k K L G,k D F A,k B A G,k I A Q,k M B O,k B T J,k G M O,k G I J]), ([N L M O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k K R M,k L L E,k L T M,k M F T,k M G G,k M I B,k M I E,k E D M,k E F M,k B M A,k E B I,k B L S,k E E M,k A O A,k D D A,k D F O,k A R F,k A S A,k E F B,k E E T,k F B S,k F Q T,k G E D,k A M T,k A F B,k K L S,k I A O,k I A Q,k E A O,k G M M,k F L R,k A Q F,k B S S,k I L A,k I L B,k E A G,k B S O,k I B B,k F K A,k D G D,k K F E]),
  ([P G L M,P M Q S,P A D E,P G L O,N E I K,P I K Q],[k A A E,k A A L,k L L E,k M G G,k M I B,k M I F,k B L S,k F O Q,k E E T,k E F S,k M D L]), ([P I K R,N E G L,P I K Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k K R M,k L L E,k L T M,k M F T,k M G G,k M I B,k M I E,k M I F,k I L D,k B M A,k D B A,k D L Q,k E B I,k B G R,k B L S,k E E M,k E E Q,k D D A,k A F F,k E F B,k I L B,k E E T,k G E D,k G I B,k A D L,k K F I,k D Q E,k E A O,k K E D,k K E E,k E K T,k F F R,k F M A,k F J F,k B S O,k B S S,k G J M,k B R T,k F K D,k F L D,k E F J,k M I G,k I F R,k E E F,k E E I,k K G D,k K L K]),
  ([P D E I,N E G L,P I K Q],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k L L E,k L T M,k M F T,k M I B,k M I E,k M I F,k M I I,k F F A,k E B I,k E E M,k A R F,k D O I,k J B A,k J B B,k I L B,k G E D,k A R G,k B A K,k E A Q,k K E E,k A J K,k F D K,k F F R,k B T G,k D F I,k G M B,k E O K,k I D S,k B T D,k E L Q,k D Q D,k I L L,k K K J,k E B Q]), ([N E G L,P I K Q],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A S,k L L E,k L T M,k M I B,k M I F,k M I I,k M I J,k I L D,k E E M,k D F O,k D O I,k D G D,k B T J,k I L M,k E L Q,k G T Q,k B T D,k F Q J,k I D S,k I R O,k E O K,k G M A]),
  ([P I K Q],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k K R M,k L L E,k L T M,k M F T,k M I K,k B M A,k E E M,k D F O,k E F B,k G E D,k A J A,k F E F,k F F R,k J R R,k K F I,k D O I]), ([],[k A A D,k A A E,k A A K,k A A S,k L T M,k M G G,k M I E,k M I F,k M I L,k B G T,k D F O,k E A J,k I L A,k I M A,k A J A,k F F K])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))) (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.leaf rs13))))) (.node (.node (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16))) (.node (.node (.leaf rs17) (.leaf rs18)) (.node (.leaf rs19) (.leaf rs20)))) (.node (.node (.node (.leaf rs21) (.leaf rs22)) (.node (.leaf rs23) (.leaf rs24))) (.node (.node (.leaf rs25) (.leaf rs26)) (.node (.leaf rs27) (.leaf rs28)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
  by_contra hnc
  have he0 : EvalCl fn [N I J K] := ⟨N I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [N J K L] := ⟨N J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P G I J] := ⟨P G I J, List.Mem.head _, p2⟩
  have he3 : EvalCl fn [P K L M] := ⟨P K L M, List.Mem.head _, p3⟩
  have he4 : EvalCl fn [N Q R S,N M O Q] := by by_contra hne; exact p4 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 10 11 12 <;> first | rfl | exact absurd ⟨N M O Q, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P I L O] := ⟨P I L O, List.Mem.head _, p6⟩
  have he7 : EvalCl fn [N B D E,N O R S] := by by_contra hne; exact p7 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne)⟩
  have he8 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [P J K O] := ⟨P J K O, List.Mem.head _, p9⟩
  have he10 : EvalCl fn [N O R S,N R S T] := by by_contra hne; exact p10 ⟨(by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨N R S T, by simp, hv⟩ hne)⟩
  have he11 : EvalCl fn [N O R S] := ⟨N O R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 11 13 14 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [P K O R] := ⟨P K O R, List.Mem.head _, p12⟩
  have he13 : EvalCl fn [N I K M,N I K O] := by by_contra hne; exact p13 ⟨(by cases hv : fn 6 8 10 <;> first | rfl | exact absurd ⟨N I K M, by simp, hv⟩ hne), (by cases hv : fn 6 8 11 <;> first | rfl | exact absurd ⟨N I K O, by simp, hv⟩ hne)⟩
  have he14 : EvalCl fn [N I K M] := ⟨N I K M, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 6 8 10 <;> first | rfl | exact absurd hv p14⟩
  have he15 : EvalCl fn [P F G I] := ⟨P F G I, List.Mem.head _, p15⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact he13
    · exact he14
    · exact he15
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3.main
