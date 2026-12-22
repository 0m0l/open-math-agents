import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1570 original clauses, 248
learned clauses, 8727 unit-propagation hints, max 97 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [P B D E], [P O R S], [N I L Q,N E F G], [P I L Q], [N E F J], [P F J K]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1F A B D G, .m1T A B D G, .m3F A B D G, .m2F A B D I, .m3F A B D I, .m1F A B D J, .m3F A B D L,
  .m1F A B E F, .m1T A B E F, .m3T A B E F, .m1F A B E G, .m2F A B E G, .m2F A B E I, .m1T A B E J, .m2F A B E L,
  .m1F A B F I, .m1T A B G J, .m2F A B G L, .m1F A D E G, .m1T A D E I, .m3F A D E I, .m3F A D E L, .m3T A D G Q,
  .m2T A D I J, .m3T A D I J, .m3F A D I K, .m3F A D I L, .m3T A D J Q, .m1F A D M Q, .m3T A E F M, .m3T A E G I
]
private def sp1 : List (OrigSpec) := [
  .m3T A E I M, .m3T A F G O, .m3T A F I J, .m3F A G I L, .m3F A I K Q, .m2F A I M Q, .m3F A L M Q, .m3F A L O Q,
  .m1T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G, .m1T B D E I, .m2F B D E I, .m3T B D E I, .m3T B D E J,
  .m1T B D E L, .m3T B D E L, .m3T B D E M, .m1F B D F G, .m1F B D G I, .m2F B D G I, .m3T B D G I, .m1T B D G J,
  .m2T B D G J, .m3T B D G J, .m1T B D G L, .m3F B D G L, .m3T B D G L, .m3F B D G Q, .m1T B D I J, .m2T B D I J
]
private def sp2 : List (OrigSpec) := [
  .m3T B D I J, .m1F B D I L, .m1T B D I L, .m3F B D I L, .m3T B D I L, .m1T B D I M, .m3T B D I M, .m3F B D J L,
  .m3F B D L M, .m3T B D L M, .m3F B D M Q, .m3T B E F M, .m1T B E G J, .m3F B E G J, .m3T B E G J, .m1T B E I J,
  .m2F B E I J, .m3T B E I J, .m3F B E I L, .m2F B E J M, .m1T B F G J, .m3T B F G J, .m3T B F G K, .m3T B F G M,
  .m1T B F I J, .m3T B F I J, .m1F D E F G, .m3F D E F G, .m1F D E F I, .m1T D E F I, .m2F D E F I, .m1F D E F J
]
private def sp3 : List (OrigSpec) := [
  .m2F D E F J, .m3F D E F J, .m1F D E G I, .m2F D E G I, .m2F D E G J, .m3T D E G J, .m2F D E G L, .m1F D E G M,
  .m1T D E I J, .m2F D E I J, .m2T D E I J, .m2F D E I K, .m3F D E I K, .m1F D E I L, .m1T D E I L, .m2F D E I L,
  .m3F D E I L, .m1F D E I Q, .m3F D E J K, .m1F D E J M, .m3F D E J Q, .m2F D E L M, .m3F D E L M, .m1T D E L Q,
  .m2F D E L Q, .m3T D E L Q, .m1F D E M Q, .m2F D E M Q, .m2F D F G I, .m2F D F G J, .m1T D F I J, .m1F D F J K
]
private def sp4 : List (OrigSpec) := [
  .m2F D F M Q, .m2T D G I J, .m3T D G I J, .m2F D G I K, .m2F D G I L, .m3F D G I L, .m1F D G I M, .m3F D G I M,
  .m2F D G I Q, .m3F D G I Q, .m2F D G I R, .m3F D G I R, .m3F D G J K, .m2F D G J L, .m2T D G L Q, .m2F D G M Q,
  .m3F D I J K, .m1T D I J Q, .m3F D I K R, .m2F D I L M, .m2T D I L Q, .m3T D I L Q, .m2F D I L S, .m2F D I M Q,
  .m3F D I M Q, .m3T D I M R, .m3F D I O Q, .m2F D J M Q, .m3T D J M Q, .m3F D L M O, .m1F D L M Q, .m2F D L M Q
]
private def sp5 : List (OrigSpec) := [
  .m3F D L M Q, .m3F D L O Q, .m2F D L Q R, .m3F D L Q R, .m3F D M O Q, .m3F E F G I, .m3T E F G K, .m3T E F G O,
  .m1T E F I J, .m2F E F I J, .m1F E F J K, .m1F E F J M, .m1F E F J O, .m3F E F J O, .m1T E G I J, .m2T E G I J,
  .m3T E G I J, .m2F E G I K, .m1T E G I L, .m2F E G I L, .m3F E G I L, .m3F E G I Q, .m3T E G J M, .m1T E G M Q,
  .m1T E I J K, .m2F E I J K, .m3F E I J K, .m2T E I J O, .m3T E I J O, .m3F E I K L, .m2T E I K M, .m2T E I K O
]
private def sp6 : List (OrigSpec) := [
  .m3F E I K Q, .m2T E I L O, .m3F E I M O, .m3T E J K Q, .m2F E J M Q, .m2F E K M Q, .m2F E L M Q, .m3F E L M Q,
  .m3F E L M R, .m3F E L O Q, .m3F E L O R, .m3F E L Q R, .m1F E M O Q, .m2T E M Q R, .m3T E O Q R, .m1T F G I J,
  .m3T F G I J, .m3F F G I L, .m1T F G I M, .m1T F G I O, .m1T F G J K, .m2F F G J L, .m1T F G J M, .m1T F G J O,
  .m2T F G J O, .m3F F G J O, .m1F F G K O, .m3F F G K O, .m2T F G M O, .m2F F I J K, .m3F F I J K, .m1T F I J L
]
private def sp7 : List (OrigSpec) := [
  .m1T F I J O, .m1T F I K R, .m2T F I K R, .m3T F I K R, .m1T F J K M, .m2T F J K M, .m3T F J K M, .m1T F J K O,
  .m2T F J K O, .m3T F J K O, .m1T F J K R, .m2T F J K R, .m3T F J K R, .m2T F J O R, .m2T F J Q R, .m3T F K L M,
  .m1T F K M O, .m2T F K M O, .m3F F K M Q, .m3F F K M R, .m3T F K O Q, .m3T F K Q R, .m3T F O Q R, .m2F G I J K,
  .m1T G I J L, .m3T G I J M, .m2T G I J O, .m3T G I J O, .m3F G I K L, .m2T G I K M, .m2T G I K O, .m2F G I L M
]
private def sp8 : List (OrigSpec) := [
  .m3F G I L M, .m3T G I L M, .m1F G I L O, .m3T G I L O, .m3T G I L Q, .m3T G I L R, .m2F G I L S, .m3F G I L S,
  .m2F G I L T, .m3F G I L T, .m3T G I M R, .m2F G I O Q, .m2F G J K L, .m2T G J K M, .m2T G J K O, .m1T G J M O,
  .m2T G J M O, .m2T G J Q R, .m3T G J Q R, .m1F G K O Q, .m3F G K O Q, .m1F G K O R, .m2T G K Q R, .m3T G K Q R,
  .m3F G L M Q, .m1F G L O Q, .m3F G L O Q, .m2F G L R S, .m3T G O Q R, .m2F I J K L, .m3F I J K L, .m2F I J K M
]
private def sp9 : List (OrigSpec) := [
  .m3F I J K M, .m1F I J K O, .m2T I J K O, .m3F I J K O, .m1F I J K Q, .m2F I J K Q, .m3F I J K Q, .m1F I J K R,
  .m3F I J K R, .m2F I J K T, .m2F I J L Q, .m2F I J O Q, .m3F I J Q T, .m1T I K L Q, .m1F I K M Q, .m3F I K M Q,
  .m2T I K O Q, .m1F I K O R, .m3F I K O R, .m3T I K O T, .m2F I K R S, .m1F I L M O, .m3F I L M O, .m2T I L M Q,
  .m3F I L M Q, .m3F I L M R, .m1T I L M T, .m2F I L M T, .m3F I L M T, .m2T I L O Q, .m1T I L O T, .m3T I L O T
]
private def sp10 : List (OrigSpec) := [
  .m1T I L Q R, .m3T I L Q S, .m3T I L Q T, .m3F I L R S, .m1F I M O R, .m3F I M O R, .m2F I M Q R, .m3T I M Q R,
  .m3T I O Q R, .m2F I O Q T, .m3F I O Q T, .m3T I O Q T, .m2F J K L T, .m3F J K L T, .m2T J K M O, .m3F J K M Q,
  .m3T J K M R, .m1T J K O Q, .m2F J K O Q, .m3F J K O Q, .m3F J K O R, .m3T J K Q R, .m1F J K Q T, .m3F J L M Q,
  .m3T J M O Q, .m1T J O Q R, .m3T J O Q R, .m3T J O Q S, .m2F J O Q T, .m3F J O Q T, .m2T J O R S, .m3T J O R S
]
private def sp11 : List (OrigSpec) := [
  .m2T K L M O, .m2T K L M Q, .m2T K L M S, .m1T K L Q R, .m2T K L Q R, .m3T K L Q R, .m2T K L R S, .m2F K M Q R,
  .m2T K M Q R, .m3T K M Q R, .m1T K O Q R, .m3T K O Q R, .m3T K O Q S, .m2F K O Q T, .m3F K O Q T, .m2T K O R S,
  .m3F K O S T, .m2F K Q R S, .m3F K Q R S, .m3T K R S T, .m1F L M O Q, .m1F L M Q R, .m2F L M Q R, .m2T L M Q R,
  .m3F L M Q R, .m3T L M Q T, .m3F L O R T, .m2F L O S T, .m2F L Q R S, .m3F L Q R S, .m2F L Q S T, .m1T M O Q R
]
private def sp12 : List (OrigSpec) := [
  .m3T M O Q R, .m3T M O Q S, .m2F M O Q T, .m3F M O Q T, .m2T M O R S, .m3T M O R S, .m2F M O S T, .m2F M Q S T,
  .m2F M R S T, .m3F M R S T, .m2F O Q R S, .m3F O Q R S, .m2F O Q R T, .m3F O Q R T, .m1T O Q S T, .m3T O Q S T,
  .m1T O R S T, .m3T O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J,
  .k5 A B D E L, .k5 A B D E O, .k5 A B D G J, .k5 A B D G O, .k5 A B D I J, .k5 A B D L Q, .k5 A B E F K, .k5 A B E F M
]
private def sp13 : List (OrigSpec) := [
  .k5 A B E F O, .k5 A B E G J, .k5 A B E I J, .k5 A B E M O, .k5 A B F G K, .k5 A B F G M, .k5 A B F G O, .k5 A B F J K,
  .k5 A B F K O, .k5 A B F M O, .k5 A B G I J, .k5 A B G J K, .k5 A B J K O, .k5 A D E F K, .k5 A D E F M, .k5 A D E G J,
  .k5 A D E I J, .k5 A D E J M, .k5 A D E J O, .k5 A D G I J, .k5 A D G J K, .k5 A D G M O, .k5 A D I J M, .k5 A D I J O,
  .k5 A D I K M, .k5 A D J K O, .k5 A D J M O, .k5 A D M Q R, .k5 A E F K O, .k5 A E F M O, .k5 A E G I J, .k5 A E G J M
]
private def sp14 : List (OrigSpec) := [
  .k5 A E G K O, .k5 A E M Q R, .k5 A F G I J, .k5 A F G K O, .k5 A F G M O, .k5 A F J K Q, .k5 A F J K R, .k5 A F O R S,
  .k5 A G I J O, .k5 A G J K O, .k5 A G J M O, .k5 A I J M O, .k5 B D E F G, .k5 B D E F K, .k5 B D E F M, .k5 B D E F O,
  .k5 B D E G J, .k5 B D E G K, .k5 B D E G O, .k5 B D E I J, .k5 B D E I K, .k5 B D E I O, .k5 B D E J K, .k5 B D E J M,
  .k5 B D E J O, .k5 B D E K M, .k5 B D E K O, .k5 B D E L M, .k5 B D E L O, .k5 B D E L Q, .k5 B D E M O, .k5 B D E Q R
]
private def sp15 : List (OrigSpec) := [
  .k5 B D F G K, .k5 B D F G M, .k5 B D F G O, .k5 B D F I J, .k5 B D F I K, .k5 B D F J K, .k5 B D F K M, .k5 B D F K O,
  .k5 B D F K R, .k5 B D F M O, .k5 B D F Q R, .k5 B D G I J, .k5 B D G J K, .k5 B D G J M, .k5 B D G J O, .k5 B D G K M,
  .k5 B D G K O, .k5 B D G M O, .k5 B D I J M, .k5 B D I J O, .k5 B D I J Q, .k5 B D I K M, .k5 B D I K Q, .k5 B D I L O,
  .k5 B D I M O, .k5 B D I M R, .k5 B D I Q R, .k5 B D J K M, .k5 B D J K O, .k5 B D J M O, .k5 B D J O S, .k5 B D J Q R
]
private def sp16 : List (OrigSpec) := [
  .k5 B D L Q R, .k5 B D L Q S, .k5 B D M Q R, .k5 B E F G M, .k5 B E F K M, .k5 B E F K O, .k5 B E G I J, .k5 B E G J K,
  .k5 B E G J O, .k5 B E G K O, .k5 B E G M O, .k5 B E I J M, .k5 B E I J O, .k5 B E I K M, .k5 B E J K M, .k5 B E J K O,
  .k5 B E J M O, .k5 B E J Q R, .k5 B E M Q R, .k5 B F G I J, .k5 B F G J K, .k5 B F G K M, .k5 B F G K O, .k5 B F G M O,
  .k5 B F G M S, .k5 B F G Q R, .k5 B F J K M, .k5 B F J K O, .k5 B F J K Q, .k5 B F J K R, .k5 B F J M O, .k5 B F J R S
]
private def sp17 : List (OrigSpec) := [
  .k5 B F K O Q, .k5 B F K Q R, .k5 B F K R S, .k5 B F M R S, .k5 B G I K M, .k5 B G I L O, .k5 B G I M Q, .k5 B G J M O,
  .k5 B G K Q R, .k5 B I J M O, .k5 B I L M Q, .k5 B J K M O, .k5 D E G I J, .k5 D E M Q R, .k5 D F G I J, .k5 D F G J O,
  .k5 D F J K M, .k5 D F J K O, .k5 D F J K R, .k5 D G I J M, .k5 D G I J O, .k5 D G I K M, .k5 D G I L O, .k5 D G J K M,
  .k5 D G J K O, .k5 D G J K Q, .k5 D G J M O, .k5 D G J Q R, .k5 D G M Q R, .k5 D I O R S, .k5 D J K M O, .k5 D L M Q R
]
private def sp18 : List (OrigSpec) := [
  .k5 D L R S T, .k5 D M O Q R, .k5 D M O Q S, .k5 E F M Q R, .k5 E G I J M, .k5 E G I J O, .k5 E G I K M, .k5 E G I K Q,
  .k5 E G I K R, .k5 E G I K S, .k5 E G I L O, .k5 E G I M Q, .k5 E G J K M, .k5 E G J K O, .k5 E G J M O, .k5 E G J Q R,
  .k5 E G M O T, .k5 E I J M O, .k5 E I K L M, .k5 E I L O Q, .k5 E J K M O, .k5 E J K M Q, .k5 E J K M R, .k5 E J K Q R,
  .k5 E J M Q R, .k5 E J O Q R, .k5 E K M Q R, .k5 E L M Q R, .k5 E L O Q T, .k5 E M O Q R, .k5 E O R S T, .k5 F G I J M
]
private def sp19 : List (OrigSpec) := [
  .k5 F G I J O, .k5 F G I J Q, .k5 F G I J R, .k5 F G I K M, .k5 F G I K O, .k5 F G I K Q, .k5 F G I K R, .k5 F G I L M,
  .k5 F G I L O, .k5 F G I M O, .k5 F G I M Q, .k5 F G I M R, .k5 F G I Q R, .k5 F G J K M, .k5 F G J K O, .k5 F G J K R,
  .k5 F G J L O, .k5 F G J M O, .k5 F G J O S, .k5 F G J Q R, .k5 F G J R S, .k5 F G K Q R, .k5 F G K R S, .k5 F G M O T,
  .k5 F G M Q R, .k5 F G M R S, .k5 F G O Q R, .k5 F G O Q S, .k5 F G O R S, .k5 F I K M Q, .k5 F I K O T, .k5 F I K Q R
]
private def sp20 : List (OrigSpec) := [
  .k5 F I K Q S, .k5 F I K R S, .k5 F I L M O, .k5 F I L M Q, .k5 F I L Q R, .k5 F I M Q R, .k5 F I R S T, .k5 F J K M O,
  .k5 F J K M Q, .k5 F J K M R, .k5 F J K M S, .k5 F J K O Q, .k5 F J K O T, .k5 F J K Q R, .k5 F J K Q S, .k5 F J K R S,
  .k5 F J K R T, .k5 F J L M O, .k5 F J L Q R, .k5 F J M O T, .k5 F J M Q R, .k5 F J M R S, .k5 F J O Q R, .k5 F J O Q S,
  .k5 F J O R S, .k5 F J O S T, .k5 F J R S T, .k5 F K L M Q, .k5 F K M Q R, .k5 F K O Q R, .k5 F K O Q S, .k5 F K O R S
]
private def sp21 : List (OrigSpec) := [
  .k5 F K R S T, .k5 F M O Q R, .k5 F M O Q S, .k5 F M O R S, .k5 F M Q R T, .k5 F O R S T, .k5 G I J M O, .k5 G I K Q R,
  .k5 G I L M O, .k5 G I L M Q, .k5 G I L O Q, .k5 G I L Q R, .k5 G I L Q S, .k5 G I L Q T, .k5 G I M Q R, .k5 G I O Q S,
  .k5 G I O R S, .k5 G I Q R T, .k5 G I R S T, .k5 G J K M O, .k5 G J L M O, .k5 G J M Q R, .k5 G J M R S, .k5 G J O Q R,
  .k5 G J O Q S, .k5 G J Q R T, .k5 G J R S T, .k5 G K L M Q, .k5 G K M Q R, .k5 G K O Q R, .k5 G K O Q S, .k5 G K O R S
]
private def sp22 : List (OrigSpec) := [
  .k5 G K Q R T, .k5 G K Q S T, .k5 G K R S T, .k5 G M O Q R, .k5 G M O Q S, .k5 G M O R S, .k5 G O R S T, .k5 I L O Q S,
  .k5 I L O Q T, .k5 I L O R S, .k5 I L R S T, .k5 I O R S T, .k5 J K O R S, .k5 J M O Q R, .k5 J M O Q S, .k5 J M O Q T,
  .k5 J M O R S, .k5 J M Q R T, .k5 J O R S T, .k5 K L M Q R, .k5 K L M R S, .k5 K L M S T, .k5 K L R S T, .k5 K M O Q R,
  .k5 K M O Q S, .k5 K M O R S, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 K O R S T, .k5 M O R S T, .k6 A B D F G I
]
private def sp23 : List (OrigSpec) := [
  .k6 A B D G I L, .k6 A B D G I T, .k6 A B D G K L, .k6 A B D G L M, .k6 A B D G L S, .k6 A B D G L T, .k6 A B D G M S, .k6 A B D G R S,
  .k6 A B D G S T, .k6 A B D I J K, .k6 A B D I K L, .k6 A B D I L M, .k6 A B D I L R, .k6 A B D I L S, .k6 A B D I L T, .k6 A B D I R S,
  .k6 A B D L M Q, .k6 A B D L M S, .k6 A B D L Q R, .k6 A B D L Q S, .k6 A B D L Q T, .k6 A B D L R S, .k6 A B D L S T, .k6 A B D M R S,
  .k6 A B D M S T, .k6 A B D Q R S, .k6 A B E G I L, .k6 A B E G L M, .k6 A B E I K L, .k6 A B E I L M, .k6 A B E I L S, .k6 A B E I L T
]
private def sp24 : List (OrigSpec) := [
  .k6 A B E J K L, .k6 A B F G I L, .k6 A B F I L T, .k6 A B G I L T, .k6 A B G J Q T, .k6 A B I J K L, .k6 A B I Q R S, .k6 A B L Q R S,
  .k6 A D E G I L, .k6 A D E I K L, .k6 A D E I L M, .k6 A D E I L S, .k6 A D E I L T, .k6 A D E J K L, .k6 A D E L M Q, .k6 A D E L M S,
  .k6 A D E L Q T, .k6 A D G I K L, .k6 A D G I L M, .k6 A D G I L S, .k6 A D G I L T, .k6 A D G K L T, .k6 A D G L M T, .k6 A D G L S T,
  .k6 A D I J K L, .k6 A D I K L S, .k6 A D I K L T, .k6 A D I K R S, .k6 A D I L M S, .k6 A D I L M T, .k6 A D I L S T, .k6 A D J K L T
]
private def sp25 : List (OrigSpec) := [
  .k6 A D K Q R S, .k6 A D L M O Q, .k6 A D L M Q T, .k6 A D L M R S, .k6 A D L Q R S, .k6 A D M Q R S, .k6 A E F G I L, .k6 A E F G K L,
  .k6 A E G I L T, .k6 A E I J K L, .k6 A E I L R S, .k6 A E L M Q R, .k6 A E L M R S, .k6 A E L Q R S, .k6 A F G I L T, .k6 A F I L M T,
  .k6 A G I K L T, .k6 A G I K Q T, .k6 A G I L M T, .k6 A G I M R S, .k6 A G L Q R S, .k6 A I J K L T, .k6 A I J O Q T, .k6 A L M Q R S,
  .k6 A L Q R S T, .k6 A M Q R S T, .k6 B D G I K L, .k6 B D G I L M, .k6 B D G I L S, .k6 B D G I L T, .k6 B D G J K L, .k6 B D I J K L
]
private def sp26 : List (OrigSpec) := [
  .k6 B D I K L T, .k6 B D I L M S, .k6 B D I L M T, .k6 B D L M O R, .k6 B D L M R S, .k6 B D L Q R S, .k6 B D M Q R S, .k6 B E F G I L,
  .k6 B E F J O R, .k6 B E I J K L, .k6 B E I K L T, .k6 B E I L M S, .k6 B E L M O R, .k6 B E L Q R S, .k6 B F G I K L, .k6 B L M Q R S,
  .k6 B L Q R S T, .k6 D E F G I L, .k6 D E F G I S, .k6 D E F G I T, .k6 D E F G J L, .k6 D E F G K L, .k6 D E F I L T, .k6 D E F I M T,
  .k6 D E F J L T, .k6 D E F J O R, .k6 D E G I K L, .k6 D E G I L M, .k6 D E G I L S, .k6 D E G I L T, .k6 D E G I M Q, .k6 D E G I Q T
]
private def sp27 : List (OrigSpec) := [
  .k6 D E G J K L, .k6 D E G J M Q, .k6 D E G J Q T, .k6 D E G L R S, .k6 D E G M Q T, .k6 D E I J K L, .k6 D E I J K O, .k6 D E I J K R,
  .k6 D E I K L S, .k6 D E I K L T, .k6 D E I K R S, .k6 D E I L M S, .k6 D E I L M T, .k6 D E I L R S, .k6 D E I M O Q, .k6 D E I M Q T,
  .k6 D E I O Q T, .k6 D E I Q R S, .k6 D E J K L S, .k6 D E J K L T, .k6 D E J K Q T, .k6 D E J M O R, .k6 D E J M Q T, .k6 D E L M Q S,
  .k6 D E L M Q T, .k6 D E L M R S, .k6 D E L M S T, .k6 D E L Q R S, .k6 D E L Q S T, .k6 D E L R S T, .k6 D E M Q R S, .k6 D E M Q S T
]
private def sp28 : List (OrigSpec) := [
  .k6 D F I J K L, .k6 D F J M Q T, .k6 D G I K L S, .k6 D G I K L T, .k6 D G I K R S, .k6 D G I L M R, .k6 D G I L M S, .k6 D G I L M T,
  .k6 D G I L R S, .k6 D G I M Q T, .k6 D G I M R S, .k6 D G I O Q T, .k6 D G I Q R S, .k6 D G I R S T, .k6 D G J K L Q, .k6 D G J K L T,
  .k6 D G J K Q T, .k6 D G J K R S, .k6 D G J M Q T, .k6 D G K Q R S, .k6 D G L M R S, .k6 D G L Q R S, .k6 D G M Q R S, .k6 D I J K L O,
  .k6 D I J K L Q, .k6 D I J K L R, .k6 D I J K L S, .k6 D I J K L T, .k6 D I J K M O, .k6 D I J K M Q, .k6 D I J K M R, .k6 D I J K O R
]
private def sp29 : List (OrigSpec) := [
  .k6 D I J K R S, .k6 D I J L M S, .k6 D I J M O Q, .k6 D I J M R S, .k6 D I J O Q T, .k6 D I J Q R S, .k6 D I K M O Q, .k6 D I K M O R,
  .k6 D I K Q R S, .k6 D I L M S T, .k6 D I M O Q T, .k6 D I M Q R S, .k6 D J M Q R S, .k6 D L M Q R S, .k6 D L Q R S T, .k6 D M Q R S T,
  .k6 E F G I K L, .k6 E F G I L M, .k6 E F G I L R, .k6 E F G I L S, .k6 E F G I L T, .k6 E F G I M T, .k6 E F G I O Q, .k6 E F G I O R,
  .k6 E F G J K L, .k6 E F G J L T, .k6 E F G J O Q, .k6 E F G J O R, .k6 E F G K L T, .k6 E F I O Q T, .k6 E F J O Q T, .k6 E G J K M Q
]
private def sp30 : List (OrigSpec) := [
  .k6 E G J M Q T, .k6 E I J K L S, .k6 E I J K L T, .k6 E I J K M Q, .k6 E I J K O R, .k6 E I J K O S, .k6 E I K M O Q, .k6 E I K Q R S,
  .k6 E J K Q R S, .k6 E L M Q R S, .k6 E L Q R S T, .k6 E M Q R S T, .k6 F G I L M T, .k6 F K Q R S T, .k6 F L Q R S T, .k6 G I K Q R S,
  .k6 G I L M S T, .k6 G I L R S T, .k6 G I M Q R S, .k6 G I Q R S T, .k6 G J K O S T, .k6 G K Q R S T, .k6 G L M Q R S, .k6 G L Q R S T,
  .k6 I J K L S T, .k6 I J K M Q T, .k6 I J K O Q T, .k6 I J K O S T, .k6 I J K Q R S, .k6 I J K Q R T, .k6 I J K R S T, .k6 I J L M S T
]
private def sp31 : List (OrigSpec) := [
  .k6 I J L O R T, .k6 I J L Q R S, .k6 I J M O Q T, .k6 I J M Q R S, .k6 I J O Q R S, .k6 I J Q R S T, .k6 I K M O Q T, .k6 I K M Q R S,
  .k6 I K Q R S T, .k6 I M Q R S T, .k6 I O Q R S T, .k6 J O Q R S T, .k6 L M Q R S T, .k6 L O Q R S T, .k6 M O Q R S T, .j44 A G B D E F,
  .j44 A G D E B F, .j44 A I B D E G, .j44 A I B D F G, .j44 A I D E B F, .j35 A I D B E G, .j44 A J B D E F, .j44 A J B E F G, .j44 A J B G E F,
  .j44 A J D E B F, .j44 A J D G B E, .j44 A J D G B F, .j44 A J D G E F, .j44 A J D I B E, .j44 A J D I B F, .j44 A J D I E G, .j44 A J D I F G
]
private def sp32 : List (OrigSpec) := [
  .j44 A J E G B F, .j44 A J E I B F, .j44 A J G I B D, .j44 A J G I B E, .j44 A J G I B F, .j44 A J G I E F, .j35 A J I B D F, .j35 A J I B D G,
  .j44 A L B D E G, .j44 A L B D G I, .j44 A L B D G J, .j35 A L B B D I, .j35 A L B D G I, .j35 A L D B E G, .j35 A L D B E I, .j35 A L D B F I,
  .j35 A L D B G I, .j35 A L D E G I, .j35 A L D E I K, .j35 A L D E J K, .j35 A L D F G I, .j35 A L D G I K, .j35 A L D G J K, .j35 A L D I J K,
  .j35 A L E D G I, .j35 A L E D I K, .j35 A L G B D I, .j44 A M D L B J, .j44 A M I K B D, .j44 A M I L B D, .j35 A M D E G L, .j35 A M D E I L
]
private def sp33 : List (OrigSpec) := [
  .j35 A M D G I L, .j35 A M L B D G, .j35 A M L B D I, .j35 A M L B E G, .j35 A M L B E J, .j35 A M L D E I, .j35 A M L D G I, .j35 A M L E I K,
  .j35 A O J B D M, .j35 A O L B D M, .j35 A O L D E J, .j35 A O L E F M, .j35 A O L I J M, .j35 A Q L B D G, .j35 A Q L B D I, .j35 A Q L B D J,
  .j35 A Q L B E J, .j35 A Q L B G J, .j35 A Q L B J K, .j35 A Q L D E I, .j35 A Q L D G I, .j35 A Q L D G K, .j35 A Q L D I K, .j35 A Q L E G M,
  .j35 A Q L F G O, .j35 A Q L G I K, .j35 A Q L G I M, .j35 A Q L G I O, .j35 A Q L I J K, .j35 A Q L I J O, .j35 A Q M I J K, .j44 A R M Q J O
]
private def sp34 : List (OrigSpec) := [
  .j44 A T M Q I L, .j44 B I D E F G, .j35 B I D E F G, .j44 B J D E F G, .j44 B J D G E F, .j44 B J D I D F, .j44 B J D I E F, .j44 B J D I F G,
  .j44 B J E I F G, .j44 B J G I E F, .j35 B J I E F G, .j44 B K D E E I, .j44 B L D E E I, .j44 B L D E F I, .j44 B L D E F J, .j44 B L D E F K,
  .j44 B L D E G I, .j44 B L D E G K, .j44 B L D E J K, .j35 B L D E G I, .j35 B L D E G J, .j35 B L D E G K, .j35 B L D E I K, .j35 B L D E J K,
  .j35 B L D F G I, .j35 B L D G I K, .j35 B L D G J K, .j35 B L D I J K, .j44 B M D E F K, .j44 B M D G E J, .j44 B M D G F K, .j44 B M D I E G
]
private def sp35 : List (OrigSpec) := [
  .j44 B M D I E J, .j44 B M D I F G, .j44 B M D I F J, .j44 B M D I F K, .j44 B M D L F J, .j44 B M D L J K, .j44 B M E I F K, .j35 B M D E F K,
  .j35 B M D E G L, .j35 B M D E I L, .j35 B M D F G K, .j35 B M D G I L, .j35 B M L D G I, .j35 B M L G J K, .j44 B O D I F J, .j44 B O D L E I,
  .j44 B Q D I I M, .j44 B Q D L D G, .j44 B Q D L E G, .j44 B Q D L E I, .j44 B Q D L F M, .j35 B Q D E I M, .j35 B Q D E J K, .j35 B Q D E J M,
  .j35 B Q D F J M, .j35 B Q D F J O, .j35 B Q I E G M, .j35 B Q L D G I, .j35 B Q L D J M, .j35 B Q L E I M, .j35 B Q L E J M, .j35 B Q L G I M
]
private def sp36 : List (OrigSpec) := [
  .j35 B Q L G J K, .j35 B Q L G J M, .j35 B Q L I J K, .j35 B Q L I J O, .j44 B S D I I L, .j44 D J G I E F, .j44 D J G I E G, .j35 D J I E F G,
  .j35 D L E G I K, .j35 D L E G J K, .j35 D L E I J K, .j35 D L G E I K, .j35 D L G I J K, .j35 D L I E F J, .j35 D L I E J K, .j44 D M G I F K,
  .j44 D M G I J K, .j44 D M G L E F, .j44 D M G L E I, .j44 D M G L E K, .j44 D M I J E F, .j44 D M I J F G, .j44 D M I K E F, .j44 D M I K E I,
  .j44 D M I K F G, .j44 D M I L E F, .j44 D M I L E J, .j44 D M I L F J, .j44 D M I L F K, .j35 D M E G I L, .j35 D M G E I L, .j35 D M G E J K
]
private def sp37 : List (OrigSpec) := [
  .j35 D M I E F J, .j35 D M I E G J, .j35 D M I E J K, .j35 D M L E F G, .j35 D M L E F J, .j35 D M L E F K, .j35 D M L E G I, .j35 D M L E I K,
  .j35 D M L E J K, .j35 D M L F G J, .j35 D M L G I K, .j35 D M L G J K, .j35 D M L I J K, .j44 D O G L E M, .j44 D O I J E I, .j35 D O L E F G,
  .j35 D O L E F J, .j35 D O L E F K, .j35 D O L E F M, .j35 D O L E G J, .j35 D O L E G M, .j35 D O L F G K, .j35 D O L G J M, .j35 D O M E F J,
  .j44 D Q G K J M, .j44 D Q G K J O, .j44 D Q G L E M, .j44 D Q G L F K, .j44 D Q G L I K, .j44 D Q G L I O, .j44 D Q G L J K, .j44 D Q G M E I
]
private def sp38 : List (OrigSpec) := [
  .j44 D Q I K E J, .j44 D Q I K F M, .j44 D Q I K G M, .j44 D Q I L E O, .j44 D Q I L F M, .j44 D Q I L G K, .j44 D Q I L G M, .j44 D Q I L J K,
  .j44 D Q I M E I, .j44 D Q I M E J, .j44 D Q I M F G, .j44 D Q I M J K, .j35 D Q E E I O, .j35 D Q G E I M, .j35 D Q G J K M, .j35 D Q K E J M,
  .j35 D Q L E F O, .j35 D Q L E G I, .j35 D Q L E G J, .j35 D Q L E G K, .j35 D Q L E G M, .j35 D Q L E I K, .j35 D Q L E I M, .j35 D Q L E I O,
  .j35 D Q L E J K, .j35 D Q L E J M, .j35 D Q L E L M, .j35 D Q L F G J, .j35 D Q L F G K, .j35 D Q L F I M, .j35 D Q L F J M, .j35 D Q L F J O
]
private def sp39 : List (OrigSpec) := [
  .j35 D Q L G I K, .j35 D Q L G I M, .j35 D Q L G I O, .j35 D Q L G J K, .j35 D Q L G J M, .j35 D Q L G J O, .j35 D Q L G M O, .j35 D Q L I J K,
  .j35 D Q L I J M, .j35 D Q L I J O, .j35 D Q L I M O, .j35 D Q L J K M, .j35 D Q M G J K, .j35 D Q M I J K, .j35 D Q M I J O, .j44 D R G J E O,
  .j44 D R G K J M, .j44 D R G Q J K, .j44 D R I K G M, .j44 D R I Q G J, .j44 D R I Q G K, .j44 D R I Q G M, .j44 D R I Q J K, .j44 D R J M E O,
  .j44 D R M Q E L, .j44 D R M Q E M, .j44 D R M Q G O, .j44 D R M Q L O, .j35 D R G F K O, .j35 D R I F G J, .j35 D R I F G K, .j35 D R L G J O
]
private def sp40 : List (OrigSpec) := [
  .j35 D R M I J O, .j35 D R Q I J O, .j35 D S G E I L, .j35 D S G I K R, .j35 D S G I M R, .j35 D S G L Q R, .j35 D S L F K R, .j35 D S L G I R,
  .j35 D S L G K R, .j35 D S L G M R, .j35 D S L I J R, .j35 D S L I K R, .j35 D S L I M R, .j35 D S M G I R, .j35 D S M L Q R, .j35 E L I F G I,
  .j35 E L I F G K, .j44 E M G I F J, .j44 E M G I F K, .j44 E M G I J K, .j44 E M G L F K, .j44 E M I J F G, .j44 E M I J F K, .j44 E M I K F G,
  .j44 E M I L F G, .j44 E M I L F J, .j44 E M I L F K, .j44 E M I L G K, .j44 E M J K F G, .j35 E M I F G J, .j35 E M I F G K, .j35 E M I G J K
]
private def sp41 : List (OrigSpec) := [
  .j35 E M L F G I, .j35 E M L F G J, .j35 E M L F G K, .j35 E M L G J K, .j35 E M L I J K, .j44 E O G I F J, .j44 E O G I F K, .j44 E O G I F M,
  .j44 E O G I J M, .j44 E O G K F M, .j44 E O G L F J, .j44 E O G L F K, .j44 E O G L F M, .j44 E O G M F K, .j44 E O I J F G, .j44 E O I J F M,
  .j44 E O I K F G, .j44 E O I K F M, .j44 E O I L F J, .j44 E O I L F K, .j44 E O I L F M, .j44 E O I L J M, .j44 E O I M F J, .j44 E O I M F K,
  .j44 E O J K F M, .j44 E O J M F K, .j44 E O L M F J, .j35 E O I F G M, .j35 E O I F K M, .j35 E O I G J K, .j35 E O L F G J, .j35 E O L F G K
]
private def sp42 : List (OrigSpec) := [
  .j35 E O L F G M, .j35 E O L F J M, .j35 E O L I J M, .j44 E Q G I F O, .j44 E Q G K F O, .j44 E Q G L F O, .j44 E Q G L J K, .j44 E Q G L J M,
  .j44 E Q G L M O, .j44 E Q G M F O, .j44 E Q I J F O, .j44 E Q I K F G, .j44 E Q I K F O, .j44 E Q I L F O, .j44 E Q I L G K, .j44 E Q I L G M,
  .j44 E Q I L L O, .j44 E Q I M F G, .j44 E Q I M F O, .j44 E Q J K F O, .j44 E Q J M F G, .j44 E Q J M F O, .j44 E Q L M F O, .j35 E Q G F K O,
  .j35 E Q G F M O, .j35 E Q L F G I, .j35 E Q L F G J, .j35 E Q L F G K, .j35 E Q L F G O, .j35 E Q L F J M, .j35 E Q L F J O, .j35 E Q L F M O
]
private def sp43 : List (OrigSpec) := [
  .j35 E Q L G J K, .j35 E Q L G J M, .j35 E Q L G J O, .j35 E Q L I J K, .j35 E Q L I J M, .j35 E Q L I J O, .j35 E Q L I M O, .j35 E Q L J M O,
  .j35 E Q M G J K, .j35 E Q M I J K, .j35 E Q M I J O, .j44 E R G I F O, .j44 E R G I J O, .j44 E R G K F O, .j44 E R G M F K, .j44 E R G M F O,
  .j44 E R I J F O, .j44 E R I K F O, .j44 E R I K J O, .j44 E R I M F O, .j44 E R I Q F K, .j44 E R I Q F O, .j44 E R I Q G J, .j44 E R I Q J K,
  .j44 E R I Q J M, .j44 E R J K F O, .j44 E R J M F K, .j44 E R J M F O, .j44 E R J Q F M, .j44 E R J Q F O, .j44 E R L Q F O, .j44 E R L Q I O
]
private def sp44 : List (OrigSpec) := [
  .j44 E R M Q F J, .j44 E R M Q F O, .j44 E R M Q G J, .j44 E R M Q G K, .j44 E R M Q G O, .j44 E R M Q J K, .j44 E R M Q J O, .j44 E R M Q K O,
  .j44 E R M Q L O, .j35 E R L F G J, .j35 E R L F J O, .j35 E R L I J O, .j44 E T K Q G L, .j44 F M J K G I, .j44 F M J L G K, .j44 F O G I K M,
  .j44 F O J K G M, .j44 F Q I K G O, .j44 F Q I K K O, .j44 F Q I L G K, .j44 F Q J K G O, .j44 F Q J K M O, .j44 F Q J L G O, .j35 F Q L I J K,
  .j44 F R J K G O, .j44 F R J K K O, .j44 F S J R K O, .j44 F T O Q K L, .j44 F T O R I L, .j44 G M I L J K, .j44 G O I L J K, .j44 G O I L J M
]
private def sp45 : List (OrigSpec) := [
  .j44 G O I L K M, .j35 G O I J K M, .j44 G Q I K J M, .j44 G Q I K J O, .j44 G Q I K M O, .j44 G Q I L J K, .j44 G Q I L J M, .j44 G Q I L J O,
  .j44 G Q I L K O, .j44 G Q I L M O, .j44 G Q I M J K, .j44 G Q I M J O, .j44 G Q I M K O, .j35 G Q I J M O, .j35 G Q L I M O, .j35 G Q L J K M,
  .j35 G Q L K M O, .j44 G R I K J O, .j44 G R I K M O, .j44 G R I Q J K, .j44 G R I Q J O, .j44 G R I Q K M, .j44 G R I Q K O, .j44 G R I Q M O,
  .j44 G R J Q M O, .j44 G R M Q J K, .j44 G R M Q J O, .j35 G R L J K M, .j44 G S I L J R, .j35 G S I J K L, .j35 G S I J L M, .j35 G S L I K R
]
private def sp46 : List (OrigSpec) := [
  .j35 G S L I M R, .j35 G S L I Q R, .j35 G S L K Q R, .j35 G S L M Q R, .j35 G S M L Q R, .j44 G T I L O Q, .j44 G T K Q M S, .j35 G T I J K L,
  .j35 G T I J L M, .j35 G T L I M Q, .j35 G T L I O Q, .j35 G T L K R S, .j35 G T L Q R S, .j35 G T S L Q R, .j35 I O L J K L, .j35 I O L J K M,
  .j44 I Q L M J K, .j44 I Q L M J O, .j44 I Q L O J K, .j35 I Q K J M O, .j35 I Q K K M O, .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J K O,
  .j35 I Q L J L O, .j35 I Q L J M O, .j35 I Q L K M O, .j44 I R L M J K, .j44 I R L M J O, .j44 I R L Q J K, .j44 I R L Q J M, .j44 I R L Q J O
]
private def sp47 : List (OrigSpec) := [
  .j44 I R L Q M O, .j44 I R M Q J K, .j44 I R M Q J O, .j44 I R O Q J K, .j44 I R O Q J M, .j35 I R K J K M, .j35 I R L J K M, .j35 I R L J K O,
  .j35 I R L J M O, .j35 I R L K M O, .j35 I R M J K O, .j35 I R Q J K O, .j35 I R Q K M O, .j44 I S L Q J R, .j44 I S L Q K R, .j44 I S M Q K R,
  .j35 I S L J K L, .j35 I S L J K Q, .j35 I S L J K R, .j35 I S L J M R, .j35 I S L J Q R, .j35 I S L K Q R, .j35 I S L M Q R, .j44 I T L S K O,
  .j44 I T L S Q R, .j44 I T Q R K O, .j44 I T R S K O, .j35 I T L J K L, .j35 I T L J K Q, .j35 I T L J M Q, .j35 I T L J O Q, .j35 I T L J R S
]
private def sp48 : List (OrigSpec) := [
  .j35 I T L K R S, .j35 I T L M O Q, .j35 I T L M R S, .j35 I T L Q R S, .j44 J S O Q K O, .j44 J T O Q K L, .j44 J T O R R S, .j44 J T R S M O,
  .j35 J T L Q R S, .j44 K R L Q M O, .j44 K S L M Q R, .j44 K S O Q Q R, .j35 K S L M Q R, .j44 K T L M R S, .j44 K T L Q R S, .j44 K T L S M O,
  .j44 K T L S Q R, .j44 K T M Q R S, .j44 K T O Q Q R, .j44 K T O Q R S, .j44 K T Q R M O, .j44 K T R S M O, .j35 K T L M R S, .j35 K T L Q R S,
  .j35 L S R M Q R, .j44 L T R S Q R, .j35 L T M Q R S, .j35 L T S M Q R, .j44 M S O Q Q R, .j44 M S O R Q R, .j44 M T O Q Q R, .j44 M T Q R O Q
]
private def sp49 : List (OrigSpec) := [
  .j35 M T S Q R S, .j35 O T Q Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.leaf sp3) (.node (.leaf sp4) (.leaf sp5)))) (.node (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))) (.node (.leaf sp9) (.node (.leaf sp10) (.leaf sp11))))) (.node (.node (.node (.leaf sp12) (.node (.leaf sp13) (.leaf sp14))) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))) (.node (.node (.leaf sp18) (.node (.leaf sp19) (.leaf sp20))) (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.leaf sp24)))))) (.node (.node (.node (.node (.leaf sp25) (.node (.leaf sp26) (.leaf sp27))) (.node (.leaf sp28) (.node (.leaf sp29) (.leaf sp30)))) (.node (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33))) (.node (.leaf sp34) (.node (.leaf sp35) (.leaf sp36))))) (.node (.node (.node (.leaf sp37) (.node (.leaf sp38) (.leaf sp39))) (.node (.leaf sp40) (.node (.leaf sp41) (.leaf sp42)))) (.node (.node (.leaf sp43) (.node (.leaf sp44) (.leaf sp45))) (.node (.node (.leaf sp46) (.leaf sp47)) (.node (.leaf sp48) (.leaf sp49))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N I L T,P L M T,N L M Q,P R S T],[k A A A,k A A B,k A A G,k A A Q,k B F L,k I A K,k G R R,k I D F,k D L M]), ([P G I L,P J K Q,N G L Q,P O Q T,P L M T,P I L M,N E I L],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k B A R,k E E T,k E L F,k A Q A,k D I A,k B L J,k B A Q,k B Q A,k F L D,k B D J,k B L K,k E D E,k B M B,k B R M,k F Q O,k F A T,k G E K,k D A L,k D M M,k E S J]),
  ([P K O Q,P G K Q,N A I J,P I L M,P L M T,N D I J,N F G K,N G J K,N G I L,P O Q T],[k A A A,k A A J,k A A M,k E S J,k G O G,k A A L,k D F G,k D J O,k B R A,k F L F,k F A Q,k B M B,k E D M,k F B F,k F R D,k B T R]), ([N K Q R,P L M T,P O Q T,N G L Q,P R S T,N E M Q,N D M Q,N A M Q,N L M Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B D O,k D Q K,k B M A,k B L J,k D R I,k A A L,k D L M,k B L L,k B L K,k D R F,k B E E,k F F O,k F T M,k G J I,k G R R,k E S R,k B K B,k E T D,k B S A,k E J L,k G B R,k G E T,k I E A,k D K D,k D M E,k D G J,k D J G,k G O D,k G G O,k B I M,k I E B,k B R S,k B I L,k D M M,k G F A,k B R M,k E I A,k F L F,k D J R,k D K A,k G R G,k E I T,k D L S,k D B F,k F L M,k E D M,k E F T,k F A B,k F F T,k B M O]),
  ([N G I L,N D G J,P G I T,P A B D,P J O Q],[k A A I,k A A M,k D F E,k G O F,k D S S,k B T O]), ([P L Q R,N L M Q,P M S T,P O R T,P R S T,P O Q T,N E M Q,N D M Q,N A M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B D O,k D Q K,k E R J,k E S F,k I D J,k B L J,k A A L,k B S M,k I D T,k I E D,k B L K,k D R F,k E S D,k E S L,k I B J,k I B K,k I D F,k B K B,k E K J,k E S Q,k B D B,k B I A,k B G M,k E Q L,k G F J,k D L S,k D Q B,k B G L,k B R A,k D M E,k E I G,k E Q I,k B M B,k D J O,k E L Q,k G R F,k I E E,k E E O,k E R R,k D I R,k G R S]),
  ([P M Q R,P M S T,P R S T,P O R T,P O Q T],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A Q,k E F I,k E O Q,k E R K,k E T L,k G S D,k A S M,k I E F,k A S O,k B J D,k D L B,k G S M,k B J B,k B R E,k D L Q,k D L M,k A D T,k I B M,k G R R,k E E Q]), ([P I L T,P E F M,P G I L,N M Q R,P D E L,P O Q T,P A B D,P I K Q,N D M Q,N A M Q,P R S T,P J O R],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D A T,k G A G,k F F Q,k D S A,k B L J,k A A L,k A E T,k G L J,k F E G,k B F G,k E Q B,k G A I,k D F T,k F D M,k A R R,k D I R,k A R M,k F F R,k A S F,k G S Q,k G S T,k B S Q,k D K L,k E S F,k A E D,k A M F,k A K K,k B D G,k A E B,k A M G,k G L B,k F D L,k A G E,k B R T,k E T E,k D T O,k E I M,k D L F,k A J Q,k F M I,k E S I,k A O T,k B R M,k D M L,k G D B]),
  ([P J O Q,P A B D,P J K Q,P G I L,N M Q R,P O Q T,P I K Q,N D M Q,N A M Q,P R S T,N E M Q],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A O,k B I M,k B E B,k F F O,k D S A,k E Q O,k G K R,k B I L,k E T D,k A R E,k D M G,k B E L,k B I E,k A T O,k B S M,k G L E,k B E I,k B S G,k A I R,k F B E,k B T J,k A K R,k D G A,k I E I,k I A L,k I A O,k B J M,k B D S,k B F A]), ([N A B D,N D M Q,P O Q T,N M Q R,P G I L],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B M B,k B L J,k D R I,k A A L,k F L D,k B L K,k G A K,k E G S,k F O Q,k F O R,k D I R,k D K L,k D M E,k G A J,k I A O,k B M K,k E F M]),
  ([P J O Q,P I L T,P L S T,P I K Q,P J K Q,N M Q R,P G I L,N D M Q,P O Q T,N E M Q,P R S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B Q K,k D A T,k I E K,k B E B,k G J I,k D S A,k E T K,k G R T,k A A L,k E Q O,k G K R,k I E J,k B E K,k E T D,k A O G,k B S A,k A M Q,k A R E,k B F G,k E Q B,k D M G,k A D M,k A T O,k E Q M,k A I O,k B S M,k D I R,k G L E,k A S A,k E F E,k G S Q,k G S T,k B S G,k D K L,k E F G,k E S F,k A M F,k F S M,k A I R,k G L B,k A E F,k B D G,k A M G,k A R T,k F B E,k B R T,k F E I,k A G E,k D K G,k B T J,k E I M,k D F S,k D T O,k A L Q,k A K R,k B L A,k A J Q,k A L B,k F M J,k A D F,k D G A,k B K T,k A O T,k D I G,k A A S,k F L S,k A M K,k E B A,k B R M,k A D L,k D A Q,k G D B,k A B E,k F A T,k D M L,k F E T,k F F I,k E S I,k D E B,k D E K,k E T E]), ([P I L T,N D M Q,N M Q R,P J K Q,P L S T,P I K Q,P G I L,P O Q T,N E M Q,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k D A T,k I E K,k I E L,k D S A,k B L J,k B G S,k A R E,k D M F,k I B B,k B S M,k G E T,k B J Q,k A J Q,k D L Q,k D T O,k G S S,k A G D,k A M F,k F J R]),
  ([N D M Q,N E M Q,P R S T,N M Q R,P O S T,P J K Q,P L S T,P I K Q,P G I L,P O Q T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D A T,k I E K,k I E M,k G J I,k D S A,k G R T,k A S M,k I A L,k B S A,k A M Q,k E T M,k B J M,k B J R,k D K O,k B J Q,k B D S,k D L Q,k I A O,k G S M,k G S S,k D M E,k E F G,k F S E,k A E F,k G F E,k F E I,k I A S,k D F S]), ([N I L T,N E M Q,P O Q T,P J K Q,P R S T,N M Q R,P O S T],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k G J I,k I A L,k I B A,k G R T,k D R I,k A A L,k A S M,k B S A,k B J M,k E T M,k G L G,k B J O,k B J R,k D K O,k D Q M,k B J Q,k B D S,k G F Q,k D L Q,k I A O,k D K E,k G L D,k G S M,k G S S,k G T A,k D I I,k D M E,k D Q F,k G L A,k B S E,k E F G,k E O O,k E S F,k E J R,k B R S,k A E F,k A M S,k F S E,k B D J,k F E J,k F O R,k F Q A,k G F E,k G E J,k B O M,k I A S,k D R A,k D S F,k F Q B,k G F L,k G R Q,k A Q F,k D M L,k D G L,k A R D,k G Q A,k G L L,k A Q D,k G R J,k G E D]),
  ([N J O Q,P A B D,P O Q T,P G I L,P I L T,P R S T,N E M Q,N M Q R,P J K Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B I,k B G T,k G J I,k D S A,k G R T,k B L J,k D R I,k A A L,k G K R,k B B G,k B S A,k A R E,k E T M,k B I K,k B J L,k D M F,k D Q G,k G L G,k B S M,k B I O,k B J Q,k G E T,k G F O,k D D Q,k D L Q,k A J Q,k E B L,k D K B,k G S M,k G T A,k D T O,k G K T,k E S F,k F J O,k B O Q,k F Q M,k E I M,k D T D,k G E D,k B T K,k E L K]), ([P E F K,P F K O,P A B D,P I O Q,P O Q T,P D E L,N E G I,P G L T,N G L O],[k A A D,k G E E,k G E K,k E L K,k A J E,k B T K,k D T D])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N E F K,N D L Q,P O Q T,P J Q T,P A E G,N D I J,N J Q R,P I L T,P A B D,N E M Q,P G I L,N M Q R],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A O,k E E G,k D B T,k D S A,k B R M,k B L J,k A O R,k D G B,k A M R,k F L D,k B L K,k D R F,k D G Q,k F O B,k A L D,k E D B,k A M S,k D M B,k A L B,k A R B,k D T O,k D B S,k F G E,k A G K,k B M O,k F O T,k A B K,k F A I,k D M S,k E B B,k F T B,k E S T,k D E F]), ([P D G I,N E J K,P O Q T,N E G I,N M Q R,P B E M,P E F K,N D G J,N F G I,N D L Q,P I M Q,P I O Q,P G I L,P A B D,P I K Q],[k A A A,k A A G,k A A K,k A A M,k A A O,k F S S,k E L K,k D S R,k F S R,k B L J,k G B T,k F G B,k D G E,k B L K,k D M L,k A G K,k G S E,k G E F,k D I B,k D M S,k E T E]),
  ([P A B D,N E M Q,P L S T,P I K Q,P O Q T,N M Q R,P J K Q,P G I L,P I L T,P R S T],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k B Q S,k D B T,k D E M,k B B I,k I E M,k I E R,k B E B,k G J I,k D S A,k A A L,k B B G,k A K J,k B I M,k E Q O,k E T K,k B E K,k E T D,k A O G,k A O I,k B S A,k A R E,k E Q B,k B I L,k D M G,k E Q M,k A K I,k A R Q,k D I R,k G L E,k A S A,k D K A,k E O B,k G S Q,k G S T,k B S G,k D K J,k D K L,k E O O,k E S F,k G L B,k F S E,k F S G,k B D G,k B D I,k B R T,k A D R,k E I M,k E I T,k A D Q,k I E T,k I E S,k D M M,k D M Q,k B J O,k E S J,k G L F,k B J M,k D G M,k B S J,k E L R,k I F A,k B Q A,k B T K,k A A S,k D T D,k E B A,k F M A,k F O M,k F Q O,k D I J,k D I M,k D A L,k G O Q,k F A T,k D F O,k E E S,k E T E,k D E B]), ([N E M Q,P I K Q,N M Q R,P R S T,P G I L,P L S T,P O Q T,P J K Q,P O S T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k B Q S,k I E O,k I E Q,k G J I,k G R T,k A A L,k I F B,k A O G,k E T M,k E Q B,k B M B,k B M D,k D I Q,k E I E,k F L D,k E I M,k D L B,k E D B,k E F M,k A O O,k E G R,k E O O,k A A T,k B M J,k E T Q,k A M O,k A M S,k F T A,k A D O,k F O B,k B O K,k F O T,k D M B,k D M S,k F K S,k E S T,k D G O]),
  ([P I L T,N A B D,N M Q R,P J K Q,P R S T,P O Q T,P G I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k D S A,k G R T,k B M B,k B M D,k B M E,k B F G,k E T M,k F L D,k E I M,k E J D,k B F J,k E D B,k E F M,k A O R,k D G B,k A O G,k A A T,k B M J,k E I E,k E I F,k B O J,k D L B,k D L D,k E G R,k E O O,k F K Q,k F T A,k G B S,k B O K,k D G L,k D M B,k G R Q,k F K S,k D S F,k D G O,k E S T]), ([N A B D,P J K Q,P O S T,P O Q T,P R S T,N M Q R,P G I L],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I F E,k G R T,k B M B,k A A L,k I A L,k E T M,k E G S,k B J M,k D I R,k B J R,k I A O,k B J Q,k D M E,k D L Q,k F O R,k G S M,k A M S,k E O O]),
  ([N I L T,P A B D,P O Q T,P J K Q,P R S T,N M Q R,P O S T],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A L,k I B A,k G R T,k A A L,k A S M,k B J M,k E T M,k B J O,k B J R,k D K O,k D L L,k D M M,k B J Q,k B D S,k D L Q,k I A O,k G S M,k G S S,k G T A,k D M E,k D Q F,k E O O,k E R J,k E S F,k B G J,k A M S,k A R I,k B S M,k G J A,k B D J,k B G I,k F O R,k G F O,k B S A,k B R M,k E J R,k F S E,k G F E,k I A S,k D S F,k G R Q,k D J M,k G F M,k G Q A,k B R R,k E I Q,k G E D,k I E S,k G R J]), ([P E F M,P I O Q,P A B D,P G L T,P O Q T,P D E L,N E G I,P F M O,N G L O],[k A A D,k G E F,k G E L,k E L K,k A J E,k B T K,k D T D]),
  ([N M O Q,N G L O,P G I L,P A B D,P J K Q,N D L Q,P O Q T,P I L T,N E L Q],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B B I,k G J A,k G R T,k B S M,k B L J,k A A L,k B B G,k A O I,k A R I,k B K S,k B L K,k D M T,k D R O,k D S G,k E Q B,k B L B,k G F S,k G R Q,k A R Q,k D I Q,k D M D,k D J M,k G T B,k F T A,k G I R,k B R R,k E I M,k I F I,k A O K,k B R O,k B S F,k F L D,k F S G,k D S R,k E D B,k D B O,k F G B,k F A I,k B M Q]), ([N G I M,N A D G,N J M O,N D L Q,P G J M,P M Q T,N B E F,N M Q R,N E G I,P J K M],[k A A A,k A A J,k A A O,k G D A,k E S I,k G B S,k B S E,k D M L,k D M B,k G B T,k E K E,k E L T,k B M O,k D B R,k F A I]),
  ([P D G I,N E G I,N D L Q,N M Q R,N D I J,P M O Q,P O Q T,P A B D,P I L T,P G I L,P I K Q],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k B L A,k I D Q,k A L D,k E D B,k F S R,k A O R,k D E L,k D G B,k B F Q,k B L J,k B K T,k B L L,k A L B,k D G E,k D G G,k E S T,k B L O,k B L Q,k B L S,k D T O,k E T E,k D G O,k B K K,k E T G,k F G E,k D L F,k D L M,k I F K,k I F B,k A L F,k E L I,k A J F,k G S S,k E K Q,k D L Q,k G T Q]), ([N D G L,N G L Q,P M O Q,P E M Q,P D E L],[k A A J,k F Q J,k A J E,k B S O,k G G G]),
  ([P L Q R,N D L Q,P O Q T,N M Q R,P I L T,P G I L,P A B D,P I K Q,P E M Q,P J K Q,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A M,k A A Q,k B B I,k F T F,k E R J,k E R O,k E S F,k G R T,k A A L,k B B G,k B S M,k G J A,k G M F,k B D J,k E T M,k E Q B,k B S A,k I F J,k A R Q,k D D A,k D E O,k D I Q,k B L A,k I F M,k E S T,k B K T,k A L B,k D T D,k D J S,k D T O,k B T K,k I F L,k A Q B,k E I M,k A Q A,k A I J,k B R R,k E B L,k B R M,k E Q R,k G I R,k E T R,k D M B,k D J O,k D J Q,k B O F,k E S J,k G S S,k F I T,k D M M,k E J Q,k E O J,k G F F]), ([N L Q R,P I J O,P O S T],[k A A A,k A A K,k A A M,k A A Q,k G S M,k G S Q,k D L Q,k D M G,k B J Q,k A T I,k E S K]),
  ([N K Q R,P G I L,N M Q R,P O Q T,P R S T,P O S T,P L S T],[k A A A,k A A D,k A A G,k A A M,k A A Q,k A A L,k A S M,k D L M,k D K Q,k I F F,k I F D,k I F G,k E Q B,k D I R,k I F Q,k E O O,k I F O]), ([P G I L,N M Q R,P O Q T,P O R T,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B D O,k B A G,k B L J,k D R I,k A A L,k B D M,k B B L,k B L K,k B K J,k B K K,k I F R,k B J G,k E R M,k E S D,k E T G,k I B K,k I D F,k B J I,k B D B,k E Q T,k I A K,k A T T,k B E Q,k B S A,k E Q B,k A T B,k E J I,k D I Q,k D J A,k D M B,k A O S,k E E R,k E L A,k B Q A,k F L D,k E D D,k B M B,k B R O,k F Q G,k F A T,k G E I,k D A M,k D M S,k E S T])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P B D G,N J K Q,P K L T,P A B D,P D G I],[k A A A,k A A B,k D S S,k E F D,k G R F,k F B F,k D F I]), ([N I K Q,N G M O,P A B D,N M Q R,N G I L,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k B D O,k D S A,k B B A,k D F E,k D O J,k B L J,k A A L,k A S M,k B D M,k B F G,k E T M,k D O Q,k D K Q,k B A L,k B A S,k B E R,k B J G,k E S L,k I D F,k D O O,k G L T,k B J I,k E M K,k E Q T,k I F T,k B E O,k A T F,k B G Q,k B S A,k B T S,k D M E,k E J I,k G O A,k G D F,k B T O,k B R B,k D K G,k E L Q,k F Q T,k D J M,k E D J,k F A Q]),
  ([N J K M,P D G M,P I L T,N D I J,P A B D,N G M O,N M Q R,N E I K,P M O Q,P O Q T,N G J K],[k A A M,k D J M,k D Q A,k A A L,k E T E,k G D F,k D D F,k D K G,k F G F,k F R E,k D T O]), ([N D I L,P D G M,N M Q R,P D E L],[k A A E,k A A M,k A J Q,k D S A,k F R E,k A A L,k B F G,k D K G,k G D G]),
  ([N F G M,N B D I,P M O Q,P O Q T,N E I M,P I L T,P D E I,N D L M,N M Q R,N G I L,N J M O,N G J K,N D I J],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B L A,k D F Q,k D K G,k D E D,k B L J,k G O I,k B K T,k B F G,k A F B,k B L K,k D D F,k B T L,k F G F,k D J O,k D J S,k E S J,k E L T,k D M M,k D M B,k F O B,k G D I,k B R M,k E B L,k G E M,k G F F,k E J B,k E O J,k E T R,k F I T,k B O F]), ([N F G J,P E F K,N E I M,P M O Q,P O Q T,N B D I,P F G M,N G J K],[k A A A,k A A G,k A A K,k D D B,k D J O,k B L J,k F I S,k E S J,k E O J,k D M O,k G F F]),
  ([P D G M,N K Q R,N G I L,N D L Q,N M Q R,P M O Q,P O Q T,P I L T,P D E I,P A B D,P D E L,N E L M,N E I K],[k A A A,k A A I,k A A J,k A A M,k A A Q,k F T E,k B L A,k I G D,k D I K,k D J G,k A A L,k D L M,k B K T,k D T O,k A M R,k B F G,k G D R,k F T F,k G O D,k F F T,k D O O,k B T T,k I G B,k A E G,k E J Q,k E S T,k E S I,k B T D,k I G E,k D Q L,k F O A,k G D G,k G D O,k B R M,k E B L,k B S R,k I G F,k F G F,k F O I,k A I E,k B O B,k D D E,k D Q D,k D D S,k G O G,k E K S,k B A B,k D D O,k G F I,k F A G,k E K E]), ([P M O Q,P A B D,N M Q R,P O Q T,N G I L,P I L T,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k D S A,k D E D,k D O K,k G O I,k B F G,k E F G,k E O O,k E R J,k I G A,k A R F,k B S M,k B E B,k E T G,k E T D,k D L M,k F F L,k G J A,k G O D,k B S A,k F S D,k I G G,k B Q D,k B T S,k A A S,k A F B,k F B F,k D T O,k D F F,k D F K,k A J Q,k B D R,k F E S,k G D I,k E S T,k D M B,k D E F,k G O E]),
  ([P B D I,P F G J,P D E L,P F M O,P A B D,P I L T],[k A A A,k A A I,k A A J,k A A M,k D T O,k D T I,k A A L,k A J Q,k F L F,k G F B,k B R O]), ([P D I J,N D L Q,P R S T],[k A A A,k A A B,k A A G,k A A Q,k F T F,k E M K,k D L M,k I D F]),
  ([P F G J,N J K M,P R S T,P I L T,P D E I,P M S T,P F M O,N F G M,N G K M,N A I J,N D I J,N B D I],[k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k A F R,k F G F,k A A L,k F G E,k D D J,k A F Q,k B O D,k D D D,k D D G,k F L F,k A I G,k A B J,k B R O,k E A T,k G F B,k G M A,k E A Q,k E B L,k G R E,k A G Q,k F A G,k D B O,k E K A,k E K B,k I D F,k D L M]), ([P I L T,N B D I,N G I L,P M S T,P R S T,N M Q R,P O Q T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A Q,k D E D,k D O J,k D O K,k A A L,k A F B,k E T M,k E F G,k E O O,k E R J,k A E F,k I G K,k A R I,k B M L,k B T T,k I G I,k D M S,k D R A,k D R M,k D S F,k G F R,k F E L,k G F T,k G M Q,k G M R,k G R Q,k B S A,k B T M,k I G L,k D J M,k E L Q,k F T A,k I D F,k D L M]),
  ([N B D I,N M Q R,P O Q T,P R S T,P O S T,N G I L,P M S T],[k A A A,k A A B,k A A G,k A A M,k A A Q,k I G M,k D O K,k I A K,k E O O,k I D F,k I G K,k D L M,k B M L,k I F G]), ([N I L T,N M Q R,P R S T,P O Q T,P O S T,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k G R D,k I A K,k D O J,k B L J,k D O K,k A A L,k I D F,k D K K,k E O O,k D L M,k A M S,k I F G,k F O Q,k B M B]),
  ([P D E F,N G J K,N G I L,P O Q T,N M Q R,N D I J,N D L M],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k B L J,k A A L,k F O B,k B L K,k F L F,k D M B,k D J M,k G O E,k B D R,k G R Q,k D J S,k D S F,k E S T]), ([N D E F,N M Q R,P O Q T,N G I L,P I L T,P R S T,P B D I],[k A A G,k A A I,k A A J,k A A M,k D O J,k B M B,k B R O,k D O K,k E T M,k D T O,k I G I,k E R J,k D M S,k B S M,k G F B,k A J Q])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P M S T,P O Q T,P R S T,P O S T,P O R T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A Q,k I E G,k A A L,k D S A,k I F S,k D J G,k D O K,k I G O,k I G Q,k E O O,k E F Q,k I G S,k A M R,k E I A,k I G R,k G O D,k G R F,k D L M,k I D F]), ([P D E F,N G I L,P R S T,P O Q T,N M Q R,N D L M],[k A A B,k A A G,k A A I,k A A M,k A A Q,k D J G,k D O K,k A A L,k E O O,k E I A,k I G K,k I G R,k G O D,k G R F,k D L M,k I D F]),
  ([P G J K,P D G J,P R S T,N G I L],[k A A B,k A A G,k A A M,k A A Q,k E L Q,k G O D,k I D F,k D L M]), ([P O Q T,P O R T,P O S T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I G T,k B L J,k A A L,k B L E,k B L G,k I D R,k B L K,k D R F,k B L A,k B L I,k D S A,k I F S,k D M S,k D R A,k D R M,k D S F,k D E D,k D O K,k I G Q,k G M Q,k G R Q,k E F G,k E O O,k E R J,k D D J,k A E F,k A M R,k I G K,k A R I,k I I A,k G F R,k B R O,k I G S,k F E K,k G F B,k A F B,k B T T,k D A B,k B T M,k G F T,k E T D,k I I B,k B S A,k D J M,k E B L,k F G F,k A I F,k B O D,k D E A,k A B I,k F A G,k G K L,k F E R,k D B O,k E K A,k F S G,k I D F,k D L M]),
  ([N M O Q,N B D I,P J K Q,N D L Q,P I L T,N D I J,N B I J,N G J K,P D E I,N E L O,P E F M,N A L O],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k B T T,k D A B,k B L J,k A A L,k B K S,k B L K,k D M T,k D R B,k D R O,k D S G,k B L B,k B K R,k F E K,k G F B,k G F R,k G F S,k G R Q,k D S O,k E B L,k D M D,k D D J,k D J M,k E T D,k G S O,k F G F,k E F G,k A I F,k B O D,k D E A,k A B I,k F A G,k G K L,k F S G,k F E R,k D B O]), ([P F G J,N J M O,P E F K,N D L Q,N A D E,N G I L,N E L Q,N F G K,N M Q R,N D I J,N B D I,N E I M],[k A A M,k A A O,k A O E,k F G F,k G D M,k A I E,k B O B,k D D E,k D Q D,k G O G,k G I M,k D D R,k D D O,k G F I,k F A G,k F S I]),
  ([N L M Q,N A I J,P L M T,P A B D,N D I J,N G J K,N G I L,N K Q R,P E F K,P D E I],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k D O I,k D Q K,k B L J,k A A L,k E J L,k B L K,k G B R,k G F A,k D K D,k D M M,k G G O,k G O G,k G S F,k B Q R,k D F G,k D G M,k F B F,k F A O,k B T R,k E D M,k F R D]), ([N L M T,P R S T],[k A A A,k A A E,k A A G,k A A M,k A A Q,k I B M,k I D J,k D L Q,k G S M]),
  ([N L Q R,P I J O,P I L T,P R S T],[k A A A,k A A K,k A A M,k A A Q,k I F Q,k D L B,k G S M,k G S Q,k B L R,k A T L,k G M L,k A T M]), ([P J K Q,N B E F,N J K O,P R S T,N M Q R,P K R S,P E F K,P J O S,P G I L,P I L T,P I O Q,P A B D,P D J K,P G J K],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k B B I,k B E E,k E T J,k B I Q,k A A L,k B B G,k B E D,k E Q B,k D I R,k G S Q,k G S T,k E O O,k E R J,k E S F,k F T A,k G I R,k F Q O,k B R R,k D T D,k E I M,k B T K,k B Q O,k E D B,k F S R,k F S S,k F S T,k A D A,k D G E,k D G I,k G B T,k B F B,k D M L,k E L M,k F T K,k G J L,k D L F,k B O T,k G S J,k F S G,k D M S,k D B O,k G E F,k F A I,k B M Q]),
  ([N B D I,N M Q R,N J K O,P D E I,P R S T,P J O S,P G I L,P I L T,P I O Q,N J K R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k B D O,k E J D,k B A G,k E T J,k B I Q,k D R L,k A A L,k A T I,k A T L,k D L Q,k B D M,k A O I,k B B L,k B I J,k G M I,k E Q B,k A T K,k A S R,k A R Q,k D I Q,k D I R,k A S A,k D J O,k G S Q,k D K J,k E G R,k E O O,k F L A,k F T I,k A F O,k B M L,k F G E,k D A L,k D B D,k I I K,k D L M,k B J G,k E S D,k E T G,k I D F,k B A A,k B D A,k D A E,k D J D,k E D Q,k E J I,k A T B,k E D J,k E L A,k A O S,k D M B,k A D D,k B Q A,k F L D,k E D D,k B O O,k F Q G,k G E I,k B Q J,k D M S,k G S A]), ([P K Q R,N M Q R,N J K O,P B D I,P D E I,N F G I,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A O,k A A Q,k B J G,k A E M,k B D O,k D I Q,k E R M,k E S D,k E T G,k I D F,k B L J,k D L K,k B J I,k B D M,k D J D,k B L K,k B D B,k A T T,k E F R,k E G J,k E E R,k E L A,k A T B,k A L A,k A O S,k F L D,k D M B,k B M B,k B R O,k F Q G,k F A T,k G E I,k D A M,k D M S,k G S A]),
  ([P A B D,P I K Q,N A L Q,N J K O,P G I L,N M Q R,P J K Q,N I L M,P D E L,N F K R,P I L T,P B D I,P D F J],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k D T O,k F F L,k B L J,k A J Q,k A L B,k F R F,k F B E,k B L K,k A L D,k B Q I,k D A L,k B T G,k F L D,k A B E,k F A T,k F M L,k B R O,k F E T,k F F I,k D M L,k G F B,k D F D,k G S E,k D M S,k D E K,k G S J]), ([P L M Q,N J K O,P I L T,P G I L,P D E I,P R S T,P J O S,P I O Q,N J K R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k E J D,k E T L,k B I Q,k B F G,k A A L,k A S M,k A T L,k D E S,k A O I,k I I L,k E Q B,k A T K,k A R Q,k D I R,k I I M,k D J O,k G S Q,k D K Q,k D L M,k E F G,k E O O,k E R J,k F T A,k B S M,k I I O,k B M B,k B M J,k F L D,k E F M]),
  ([N J K R,N O S T,P R S T,P I L T,P D E I,P G I L,N O Q T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k I I I,k B M A,k I D S,k B F O,k A A L,k D L Q,k B L T,k B G K,k E Q B,k I D A,k D I R,k G S F,k I I J,k A T I,k E S F,k D M E,k D M I,k I I Q,k B F F,k B K I,k G R S,k D J J,k B L F,k E E T,k E L F,k B A Q,k E R R,k B Q A,k F L D,k I B J,k E D E,k B M B,k D L M,k F A T,k F Q O,k D A L]), ([P M Q R,P A B D,N G L Q,P J K Q,P G I L,P D E I,N F G I,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k I I I,k E T I,k E T L,k G R T,k D J J,k G R R,k B D J,k E T M,k B A Q,k E E T,k E J L,k E L F,k F A T,k A Q A,k B Q A,k F L D,k E D E,k B R M,k F Q O,k G E K,k D A L,k D M M,k G S F])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N D G I,P F K O,N G L O,P D E L,P A B D,P G L T],[k A A D,k A A J,k A A O,k B T K,k F L D,k D T D,k B R M,k A J E,k G E K]), ([N D E F,N B D I,N E L Q,N M Q R,N D L Q,P I M O,P I L T,N D I J,N B I J,P J K Q,P D E I,N A L O,N E I O,P J K O,P G I L,N G I O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k B M L,k B T T,k A I M,k B B I,k B A T,k A Q S,k B R L,k B R M,k B R O,k B S M,k B L J,k G S F,k E K R,k B B G,k E Q B,k D M O,k A R Q,k D D A,k G E E,k G F A,k I I T,k E I M,k E B L,k E D B,k B R R,k E T R,k G F M,k B O F,k B Q B,k I I E,k F T J,k G S I,k F I T,k D J S,k D M B,k F T B]),
  ([P J K O,N M Q R,N G L O,N D L Q,N E L Q,P I L T,N D I J,N B I J,P J K Q,P D E I,N A L O,P G I L,P A B D,P I M Q,P I O Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B I,k F S F,k B E A,k B E E,k E J E,k D S A,k E S L,k G R T,k B S M,k B L J,k G S F,k A A L,k B B G,k A O I,k A M R,k A M S,k B L K,k B J J,k D M O,k E Q B,k D S M,k I I T,k A R Q,k D D A,k D E O,k D I Q,k E T D,k I I J,k A L D,k D S R,k E D B,k F S S,k F S T,k D K A,k E F G,k A L B,k A F A,k D J I,k D T O,k B T D,k F G E,k I J A,k A I J,k A I Q,k F O B,k F O S,k E I M,k D M B,k B M O,k D B B,k B Q O,k F S I,k G L Q,k A B K,k D S F,k F E S,k G S I,k D B R,k D E F,k F A I,k F T B]), ([P D G I,N J K O,P J K Q,N D L Q,N E G I,N M Q R,P I M Q,P G I L,P I L T,P I O Q,P A B D,P I K Q],[k A A A,k A A D,k A A G,k A A M,k A A O,k A A Q,k B G S,k F S S,k A L D,k E D B,k F S T,k F S R,k F T F,k A O R,k B Q O,k D G D,k A T I,k G B S,k A L B,k D G E,k D G M,k A D A,k E T B,k A T G,k D M B,k D T O,k F T A,k A F R,k F G E,k D A L,k D B D,k G B T,k D M L,k F T K,k D L F,k G S J,k B I G,k D M S,k G E G,k G E F,k B O S,k B M Q,k F S G,k F A I,k D B O]),
  ([P A B D,P J K R,P I L T,P I O Q,P G I L,P D E I,P R S T],[k A A A,k A A D,k A A G,k A A J,k A A M,k A A O,k A A Q,k B B I,k E J F,k E S O,k B F M,k G S M,k A A L,k A S M,k B B G,k A O I,k B J S,k B K M,k E F G,k E G R,k E O O,k E R J,k E S F,k E Q B,k B J T,k D K R,k D L O,k B K L,k A E F,k I G K,k B S M,k B D J,k A R Q,k F F L,k F K T,k I I S,k E R S,k B K F,k G S S,k B F I,k I J B,k A T I,k D E S,k D J O,k A T G,k F B E,k G I R,k B T F,k B R R,k E I M,k I J D,k B T K,k D T D,k F Q K,k F Q O,k B A D,k D A L,k I I O,k A F O]), ([P J K R,P I O Q,P G I L,P I L T,P R S T,P D E I],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k I I I,k I J E,k E J F,k E S O,k E T J,k B F M,k G S M,k A A L,k B M B,k B M D,k A O G,k B J S,k E G R,k E O O,k E Q B,k F L D,k E I M,k E I E,k D L O,k A M S,k D I Q,k E D B,k E F M,k E L F,k A O O,k A A T,k B M J,k D K T,k D L A,k F T A,k A M M,k E T L,k B O K,k D G L,k F O B,k G R Q,k D M B,k D S F,k F K S,k G S I,k D G O]),
  ([P J K Q,P A B D,N D L Q,N J K O,P D G I,P G I L,P I L T,P I O Q,N M Q R,N E G I],[k A A A,k A A D,k A A K,k A A Q,k B E E,k D G D,k A T I,k B E D,k D M G,k I J D,k G S T]), ([P D G I,N J K O,P R S T,P G I L,P I L T,P I O Q,P D E I],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I I I,k A L D,k E F M,k I J F,k B D O,k E J D,k E T J,k A A L,k A T I,k E L F,k A L B,k B D M,k A O I,k E Q B,k D M E,k D M G,k A J M,k A R Q,k D I R,k G R S,k G S Q,k E T L,k I I Q,k E K K,k E O O,k D J T,k F T D,k G I T,k B M J,k B R R,k E I M,k I J G,k D L M,k E T G,k I D F,k D G F,k E L A]),
  ([P K Q R,N O Q T,P G I L,P D E I,P R S T,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k B D O,k B A G,k B J T,k B M A,k E S D,k E S L,k E T G,k I D F,k B F O,k A A L,k B D M,k B B L,k B J S,k I B T,k I B D,k B G K,k E Q B,k E J I,k E S O,k B I A,k D J D,k I J I,k A O S,k E E R,k B Q A,k F L D,k E D D,k B M B,k B R Q,k F Q I,k F A T,k G G B,k D A O,k G M K,k I I Q,k D M K]), ([N O Q T,P G I L,P I L T,P D E I,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B I,k I J J,k E J D,k B M A,k B F O,k B F T,k A A L,k A S M,k B B G,k D L M,k A O I,k B L T,k B G K,k E Q B,k D K Q,k B K O,k I J F,k A R Q,k D I R,k E S G,k A T L,k D E T,k D L Q,k I I R,k D J Q,k I I J,k A T K,k B J E,k B J Q,k E F G,k E G R,k E R J,k E S F,k E R S,k E S B,k F K T,k B S M,k I J I,k B T K,k F L D,k B M B,k D T D,k I I S,k F Q O,k B K F,k D A L,k B F I,k A F O,k I I O]),
  ([P O Q T,P R S T],[k A A G,k A A K,k B M A,k B L J,k B L L,k B L O,k I I D]), ([P I L T,P G I L,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A Q,k I J L,k A A L,k I J K,k E Q B,k B S A,k D I R,k E Q T,k I I J,k I D F,k E R J,k D L M,k G J A]),
  ([N D E I,P G I L,P R S T,P L M Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I J M,k B S A,k D R I,k G S D,k A A L,k A S M,k I A K,k E E I,k E Q S,k A S O,k I D F,k D K Q,k D L M,k B E B,k G J A,k B E J,k E R J,k D L T,k G S M,k D D M,k D L Q,k A I I,k F G O,k B J E,k B J Q,k I B O,k E K M,k E R D,k E B R,k A R J,k A T I,k A D B,k F A A,k D M G,k G L K,k B Q F,k D I R,k F F S,k B O D,k G F R,k D R D,k I B I,k D L F,k E M M,k G E B,k I B S,k E K G]), ([N L Q R,P M O R,P G I L,P F G I,N J K R,N G K O,N M Q R,P R S T,P D G J],[k A A A,k A A B,k A A D,k A A E,k A A J,k A A K,k A A M,k A A Q,k A R S,k I J M,k B A G,k D S A,k D Q Q,k G S D,k A A L,k D D M,k D L Q,k A S D,k I J O,k B I B,k I B I,k F G O,k E J D,k B G O,k D L F,k D G S,k G S E,k D Q L,k I B S,k E K G,k I A M,k G D T,k D Q D,k B R A,k G D S,k F D B,k D J O,k E D T,k F O K]),
  ([P J K M,P J M Q,P R S T,N I L T,P K R S],[k A A A,k A A M,k B D R,k G S E,k I A M,k I B S]), ([N I J O,N J K R,N M Q R,N J K O,P G I L,P F G I,P R S T,N B D G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k B D T,k I J M,k B D O,k B A K,k D S A,k A A L,k A S M,k D L Q,k I A K,k B D M,k B A J,k B A O,k I J O,k E G F,k E G S,k I A R,k I D F,k E O R,k B T O,k E J D,k A E G,k B R O,k D K Q,k D L M,k A Q L,k G E O,k G E Q,k A Q K,k B S T,k D O A,k B S G,k G O T,k I J Q,k B T S,k E F G,k E O O,k A M R,k F S G,k F T A,k F T F,k D J O,k B Q F,k F O I,k F F E,k D Q D,k F T T,k I J R,k D I E,k G D L,k I D E,k D K I])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N J K R,N J K O,N B D G,N M Q R,P R S T,P G I L,P F G I],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k I J M,k I J S,k B D O,k D S A,k D R L,k A A L,k A S M,k A T I,k D L Q,k I A K,k B D M,k I J O,k E G S,k D M G,k I A R,k I D F,k E O R,k B R O,k B R Q,k G S Q,k G S T,k B E T,k D K Q,k D L M,k G O S,k E F G,k E O O,k B T O,k F S D,k F S E,k F T F,k F T A,k G E R,k G E S,k G J S,k G J T,k D J O,k D O A,k B R F,k B S G,k G D M,k G O T,k A D S,k F S G,k D Q D,k B T S,k F A Q,k I J R,k F F E,k D I E,k G D L,k F T T,k I D E,k D K I]), ([P M O R,N M R S,N A L Q,N I Q R,N D I J,P F G J,P A B D,N E I K,N B D G,P K M O,N G I Q],[k A A M,k G T L,k G Q F,k A A L,k B T S,k G D F,k D D F,k D K I,k F G F,k G A D,k F E O]),
  ([N M O R,P F G J,P D E I,N A L Q,P J K Q,N D L Q,N I Q R,P J K R,N E L O,N J K O,P E F M],[k A A J,k A A K,k A A Q,k D O A,k D R D,k D D K,k G F G,k G L R,k F S G,k G K F,k F G A,k F F A,k B O D,k F A G]), ([N J K M,N A L Q,P R S T,N K L T,N I Q R,N D I J,P F G J,P A B D,N E I K,N B D G,P M O R,N G I Q],[k A A Q,k D L F,k D L I,k I K A,k I D E]),
  ([N J K O,P F G I,N M Q R,P R S T,P A B D,P G I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I J L,k A R S,k I J M,k B A G,k D S A,k D R L,k A A L,k A S M,k D D K,k D R G,k I A K,k I B A,k A S D,k I J O,k A O D,k E G S,k I D F,k F G O,k A I O,k B R O,k D K Q,k D L M,k A K L,k D S R,k I J T,k E S O,k G S M,k G S S,k E F G,k E K K,k E O O,k A R I,k G I I,k F S D,k F S E,k F T F,k G Q A,k G Q E,k D J O,k B T R,k I K B,k I K D,k G S E,k D Q L,k G D O,k D D E,k D K E,k F G F,k G A B,k F E O]), ([P F G J,N J M O,P D E I,N A L Q,N F G K,N I Q R,P E J M,N D L Q,P D F J,N M R S,N M Q R,N E L M],[k A A J,k A A M,k A A L,k G D S,k D Q D,k D Q E,k F S I,k F S O,k G K G,k F G A,k D D O,k F F A,k B O B,k F A G]),
  ([P M O R,N A L Q,P A B D,N M Q R,N I Q R,N D L Q,P G I L,P F G I,N J R S,N G J K,P D E I,N F G K,N M R S,P F K O,P I M O,N E L R],[k A A A,k A A B,k A A E,k A A J,k A A M,k A A O,k A A Q,k B K Q,k E J D,k D S B,k G S R,k A A L,k F T J,k A O G,k A R G,k A R K,k E G F,k E G S,k A I O,k A E G,k B R M,k B R O,k A K L,k B T D,k G I Q,k D S R,k A T R,k B T L,k G D E,k G S I,k G F I,k I K F,k D D B,k D J S,k D K B,k E A S,k F T B,k G A A,k B O F,k D M B,k F E O,k F I T]), ([P F G I,P G I L,N M Q R,P A B D,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I J L,k I J M,k I K E,k D S A,k A A L,k A S M,k D R G,k I D S,k I A K,k I B A,k G S F,k I J O,k A O D,k E G S,k G B Q,k I D F,k D M M,k D Q M,k I D A,k A I O,k B R M,k A J R,k D L M,k D K S,k D L Q,k A K L,k B E F,k G S M,k G S S,k G T A,k D S R,k I A Q,k B K M,k E F G,k E K K,k E O O,k E Q E,k B K L,k A R I,k G I I,k A M S,k F S E,k F T F,k D O R,k E K M,k G F Q,k G Q A,k G F F,k D K E,k B T L,k B G B,k I A T,k I K G,k D R R,k D S I,k F Q E,k G R Q,k B B M,k D J M,k B T Q,k D D D,k G A B,k F G F,k F E O]),
  ([N D I Q,N J K M,N I L T,P R S T,P A B D,N A L Q,P I O Q,P F M O,N E I K,N E G I,P G I Q],[k A A D,k A A G,k A A J,k A A K,k A A O,k A A Q,k A M J,k A L G,k E S A,k D F M,k A L I,k F L D,k B R O,k G E F,k G E S,k F F K,k B E S,k F A T,k I A R,k D A K,k D L Q,k G A E]), ([P B D G,P J K R,P D J K,P R S T,P A B D,P D G L,N A L Q],[k A A G,k D T D,k F E M,k G R L,k F T S]),
  ([P D G I,N D L Q,P J K Q,N D G J,N B E F,N E G I,P E F K,P J M O,P F M O,P I O Q,P G I Q,N A L Q],[k A A J,k F S T,k F F B,k G E E,k G E F,k G E G,k B Q B,k A T S,k B M Q,k B S F,k G M S,k F A I,k F S G,k D B O]), ([N M O R,N D I J,P R S T,P A B D,P G I Q,N I L T,P D E I,P I J M,N F G J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I J L,k I A K,k B L D,k D O A,k D R R,k D S I,k I D M,k B B B,k A S B,k A S M,k I D S,k I D F,k B L B,k G R Q,k I K I,k D K D,k D K Q,k D L M,k A T E,k D J M,k B Q T,k A T D,k D M D,k G S O,k G T B,k E F G,k E O O,k E R J,k E S F,k B B K,k F S D,k F T A,k G I R,k F F G,k B R R,k D K L,k F R S,k F S A,k I K J,k A L S,k F E O,k F E Q,k F G E,k D A K,k D B B,k F Q O,k I K L,k B T K,k F L D,k D T D,k I K K,k B R O,k D L Q,k G E I,k G R K,k B D D]),
  ([N J K M,N J M R,N K L T,P R S T],[k A A Q,k A T E,k D L I,k D M D,k I D E]), ([N J K R,N A L Q,P A B D,P R S T,N J M O,N M Q R,N F G I,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k I J L,k I A K,k A R R,k D I R,k D I T,k A S M,k A T L,k D L Q,k I D F,k A S B,k I A Q,k B J Q,k I A R,k I D A,k D K Q,k D L M,k D K D,k G M J,k D J E,k G S F,k A T F,k F F I,k D M G,k F A T,k G S Q,k G S T,k D A L,k D A M,k E O O,k E S F,k F S R,k F Q O,k B Q A,k B T K,k F F D,k D T D,k F E M,k G R K,k F T R,k I K O,k F L R,k F R O,k G R I,k I B S]),
  ([N D G I,P F K M,P J K R,P R S T,N A L Q,P I M Q,P M O Q,P A B D,N G L M,P D E I],[k A A A,k A A D,k A A G,k A A J,k A A M,k A A O,k A J A,k B T K,k E T O,k G S M,k F L D,k F E M,k E R J,k E S F,k B R M,k F R M,k B S M,k G B T,k G D B,k F F J,k G O O,k A J E,k F A T,k G F F,k I K K,k D M M,k D A L,k G S F]), ([P E F K,N D I M,N B D I,N M R S,P G J M,N E L R,P B F G,P D E I,N A L Q,P G I Q,N D L Q,N I Q R,P F K R,P F K M,N G I M],[k A A Q,k D A I,k D A J,k G K B,k G B T,k B G E,k A J S,k F F A,k F R S,k A K G,k B O Q,k E T R,k G I S,k B O F,k D M B,k F I T])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P F K M,N A L Q,P D E I,N M Q R,N D I J,N I L T,P R S T,P A B D,N F G I],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k A R R,k D D A,k D I Q,k D S A,k I B A,k B F R,k D J L,k I K M,k B K Q,k G T G,k D J S,k I K Q,k E S O,k G S M,k G S S,k B K M,k E O O,k E R J,k E S F,k B K L,k B S M,k B D G,k E K M,k I K R,k A L I,k F F B,k F S S,k A L G,k D J I,k D J K,k F E O,k F T J,k I A T,k F G E,k F J A,k D D T,k I K S,k A O J,k B M O,k B R M,k B S E,k F M R,k D M B,k F S I,k F T B,k D B R,k F A I]), ([N A L Q,N D I J,P A B D,N F G I,N M Q R,P D E I,P R S T,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A Q,k I K T,k I A K,k A R R,k D I Q,k I B A,k G S D,k A S M,k D M L,k I D F,k B F R,k D J L,k G S E,k D K Q,k D L M,k I K M,k D L F,k G T G,k G T I,k I B I,k I K Q,k D J A,k E O O,k E S F,k F F I,k F S R,k F A T,k B T K,k D A K,k F Q O,k I K K]),
  ([N L Q R,P I J O,P R S T],[k A A A,k A A K,k A A M,k A A Q,k I F Q,k G S M,k G S Q,k B L R,k A T L,k D L Q,k D M G,k I B E,k B J Q,k A T F,k G M J]), ([P G I L,P A B D,P R S T,N M Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A Q,k I J M,k I K I,k D S A,k I A K,k D I R,k I J O,k I D F,k I L B,k D L M,k E F G,k E O O,k I L A,k F T F]),
  ([N J K R,N I L T,P A B D,P R S T,N M Q R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I J L,k I L D,k I A K,k D S A,k I B A,k A A L,k A S M,k D L Q,k B B A,k B B B,k D O K,k I D F,k I A R,k I D A,k D O R,k E F G,k E O O,k E R J,k D K Q,k D L M,k G S F,k B E S,k I G K,k A R F,k F F L,k G J A,k G O D,k B S A,k D F G,k D J O,k F S D,k F B F,k F L F,k G D S,k B R O,k D Q D,k G E S,k I J R,k D O A,k I K D]), ([N J K M,N I Q R,N A L Q,P A B D,N E L O,P D E I,N D L Q,P J K R,N G I Q,N K L T,P R S T,N G J K],[k A A A,k A A G,k A A J,k A A K,k A A M,k B G R,k D O S,k I G K,k I J L,k D F F,k D J M,k D Q A,k B A F,k E S O,k I D F,k A A L,k G Q D,k I D E,k B L M,k D I L,k B I D,k D O F,k F L F,k G T A,k A M S,k F F L,k F S D,k A E I,k B R O,k F S F,k F B F,k B T Q,k I K A,k D R D,k I K B,k G F K,k G S F,k B S S,k D Q M,k F Q D,k D D D,k D K E,k F G F,k G A B,k F E O]),
  ([P F K O,P F G J,P R S T,P D E I,N A L Q,N J M O,N F G K,N D L Q,P D F J,N I L T,N M Q R,N E L M,P M O R,P E F K,N E I M],[k A A G,k G F I,k G F F,k I B A,k B G D,k I K F,k I A T]), ([P F G J,P D F J,N B D G,P R S T,P A B D,N I L T,N M Q R,P E F K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A K M,k I J L,k I L D,k I L E,k I A K,k D S A,k I B A,k A A L,k D R G,k I D S,k B B B,k D O K,k I I B,k E S O,k G S S,k I D F,k E F G,k E O O,k E R J,k B I D,k I G K,k A R F,k A R I,k G J A,k B S A,k F S E,k I L F,k B D R,k G R Q,k G S E,k D S F,k D S I,k D Q L,k G S I,k G D O,k D K E,k I L G,k D M M,k G O G,k B T R,k D D E,k G A B,k F G F,k F E O]),
  ([N D E F,N B D G,P A B D,N I L T,N M Q R,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A Q,k I J L,k I L D,k I L E,k I A K,k I B A,k A E I,k B R M,k I D S,k B B B,k D O K,k B E G,k G S S,k I D F,k B T D,k G Q A,k E F G,k E O O,k E R J,k I A Q,k B I D,k I L I,k B T L,k G J A,k D D B,k D J M,k D J O,k D K B,k B S A,k B D R,k G R Q,k G S F,k G A A,k F S E,k D S F,k D M M,k F E O,k G O I,k G S I,k G F F,k G E M,k D J S,k F T J,k F T B,k F I Q,k D M B,k D B F,k F I T,k F M S,k G K E,k B O F,k F F A,k E T R]), ([P D E F,N J M O,N M Q R,N G I L,N D L M,N D I J],[k A A M,k A A O,k A A L,k F O B,k F L F,k D M B,k D J S,k G O E]),
  ([N I L T,P A B D,N M Q R,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k I J L,k I L D,k I L E,k I A K,k D S A,k I B A,k D R G,k I D S,k B B B,k D O K,k I D F,k G Q A,k E F G,k E O O,k E R J,k B I D,k A E E,k A M R,k I G K,k A R I,k F F L,k G J A,k B S A,k I L F,k B D R,k G R Q,k D S F,k G O I,k G S I,k I L K,k B R M,k I L J,k A B A,k A E J,k F B F,k F D S,k A B L,k D F G,k D F L,k G S F,k F F F,k D M M,k G E M]), ([P B D G,P D F J,N G I L,N M Q R,N J M O,P I L T,P A B D,N A I J],[k A A E,k A A I,k A A M,k F B F,k D S A,k D E D,k D F J,k B F G,k A F B,k G O E,k D T O,k D M B,k F M K]),
  ([P G J M,N G J K,N D L Q,N B D I,P M O Q,P E F K,P I L T,P D E I,N M Q R,N J Q R,N G I L,N E L M],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k D I K,k D J G,k B L J,k G O E,k G O I,k A A L,k B F G,k B L K,k D M B,k G D R,k G D S,k G D I,k D O O,k D D B,k D J O,k E B L,k F S E,k G S F,k D M M,k G E M,k G F F,k F T J,k F I Q,k F I T,k D B F,k B O F,k F M S,k E T R]), ([N J M O,P A B D,P R S T,N M Q R],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k I I I,k I J L,k I L D,k I L L,k D S A,k A A L,k D R Q,k D J G,k D O K,k B F K,k B F G,k G O I,k E F G,k E O O,k E R J,k E Q D,k I G A,k A M R,k I G K,k A R F,k B S M,k D O O,k B E B,k E T G,k I L K,k E T D,k D L M,k A E I,k B R M,k F F L,k G J A,k G O D,k B T D,k B S A,k I L M,k F S D,k F S E,k B T S,k I G D,k D T O,k I L O,k D J S,k F G F,k D D F,k G D F,k G D G,k G S J,k E B L,k D L F,k I I F,k G S E,k G D O,k D Q L]),
  ([N B D I,N G J R,P R S T,N D L Q,P I L T,N E L O,N A L O,P D E I,P J M O,N B L Q,P F G J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k I G K,k B D O,k A A L,k A F R,k B T T,k D A B,k F G F,k B D M,k E Q G,k F L F,k A F Q,k G S I,k E T D,k B R O,k B B S,k I I E,k D D I,k D L M,k E T G,k I D F,k G G K,k E J I]), ([P F G J,P D E I,P R S T,N M Q R,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A Q,k I J L,k I L D,k I L L,k I L Q,k A A L,k D R G,k I D S,k D O K,k D O L,k E F G,k E G R,k E O O,k E R J,k B K L,k A E F,k I G K,k A R I,k B S M,k F L F,k E K M,k A E I,k G L I,k B T D,k I L R,k A K M,k D T O,k I G J,k A J Q,k I G D,k D M S,k G F D,k G O I,k B S F,k B T S,k I G A,k F L O,k F B F,k E T G,k F F L,k D I F])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P J K M,P J M O],[k A A A,k A A G,k A A I,k A A K,k A A M,k B D R,k G R Q,k B L J,k G S I,k D S G]), ([P G J K,P A B D,P R S T,N G J M,N G I L],[k A A G,k A A I,k A A M,k A A Q,k I I B,k D F E,k G O D,k B T M,k D L M,k I F T,k I D F]),
  ([P A B D,N M Q R,P R S T],[k A A G,k A A I,k A A J,k A A M,k I J L,k I L D,k I L Q,k D R G,k D O K,k G M Q,k I L T,k E O O,k E R J,k I M A,k I G K,k A R I,k D J M,k I L S,k A E O,k B S A,k B T T,k G F T]), ([N G I L,N J K M,P R S T,P D E F],[k A A B,k A A G,k A A I,k A A M,k A A Q,k D J G,k D O K,k A A L,k E O O,k E I A,k I G K,k F L F,k D J M,k G O D,k G R F,k D L M,k I D F]),
  ([N J K M,N A B D,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k A A Q,k I J L,k B M B,k B M E,k A A L,k F L D,k I M D,k B A G,k E G S,k I J K,k E I B,k D I R,k I A K,k I B A,k D J M,k I L B,k I D F,k D J L,k E G R,k E O O,k D L M,k F K K,k F T A,k B M J]), ([P G I L,N M Q R,P R S T],[k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k I J M,k I L D,k B A G,k D S A,k A A L,k I B A,k B M B,k I M E,k E G S,k E I B,k F L D,k I L T,k D I R,k D J L,k D J S,k I L B,k E G R,k E O O,k F K K,k A M R,k B M J,k F O B,k F T B,k D M B]),
  ([N M Q R,P R S T],[k A A E,k A A G,k A A J,k A A M,k I M B,k I M F,k D S A,k B M B,k I M E,k D O K,k I L T,k E O O,k A M R,k I G K,k I L K]), ([N A B D,N L M O,P L M T,P I L M,N D I J,P F G I],[k A A A,k A A B,k A A I,k A A J,k A A M,k A A O,k B M L,k E R L,k B D O,k B M B,k A A L,k E F T,k D O J,k E I A,k F L F,k F L M,k G S G,k D L S,k D J R,k G R G]),
  ([P D E F,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A O,k I I I,k I J L,k I M G,k B D O,k B M A,k A A L,k F L D,k D R G,k I D S,k E O Q,k E T L,k I D R,k I D O,k A I K,k G S G,k B K B,k I D T,k A O B,k A I T,k I J M,k F Q F,k D E D,k D G J,k D J G,k D O G,k D O K,k D M E,k E I A,k E F G,k E O O,k G O F,k I G K,k F L F,k I M I,k D J R,k G R G,k D L S,k E I G,k F L M,k I B G,k D T K,k E D M,k E O I,k D K A,k A F B,k D A A,k F F T,k I B J,k F R T,k B T O,k F F M,k D B G,k I I B,k F A B,k I I G,k B M O]), ([P D I L,N L M Q,N G I L,N D I J,P L M T,P E F K,N I M Q,N G I M,N E L Q,P M S T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k D O I,k D J J,k B F E,k E D M,k E O I,k I M I,k A D I,k I B J,k A D G,k D L M,k G J A,k G O D,k B S A,k I I G]),
  ([P R S T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k I I I,k I J L,k I M G,k I M J,k A A L,k E T I,k E T L,k I D R,k B M B,k B R M,k B R Q,k D M K,k I D T,k B F K,k I J M,k D J G,k D O K,k E Q D,k E F G,k E O O,k E R J,k I G K,k B S M,k I M K,k A J O,k A J Q,k G G M,k G M K,k I D F,k D L M,k F F L,k G O D,k I I G]), ([N D I L,P E I L],[k A A I,k A A J,k A J Q,k D A F,k F G L,k A E L]),
  ([N D E L,P F G K,N K Q R,P G K L],[k A A A,k A A J,k A A K,k A A M,k A A Q,k I M L,k F G S,k A S M,k D S M,k D E G,k A S O,k B J J,k G M A,k G S F,k A S Q,k D D K,k F G O]), ([N L M Q,N K Q R,P E I L,P F G J,N D I J,P A B D,N G I L,N D L Q],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k I M M,k D O I,k D Q K,k B L J,k D O K,k A A L,k D L M,k D R E,k D S M,k D T K,k B L K,k B J J,k A F R,k F G F,k B D L,k G O G,k G S F,k A F Q,k D D E,k D D K,k E E F,k I M O,k E K K,k G I L,k G J A,k B O E,k B S A,k A B I,k E B J,k E A M,k F A G,k A G Q,k F S G,k D B Q]),
  ([N B D I,N E L Q,P E F O,P L M Q,N K Q R,N B E F,N D L Q,N E L M,N G K O,N G M O,P F G J,N D I J],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I M L,k A M R,k A F R,k B T T,k F G F,k D A F,k B L J,k A A L,k A S M,k D L M,k D R E,k D D E,k D D F,k B L K,k D Q O,k D R B,k D K Q,k G J A,k G D T,k G I K,k B D L,k G S F,k G S I,k B S A,k B D F,k D Q R,k G I L,k D A L,k D D K,k D A M,k F S D,k B D E,k B O E,k G D F,k D D I,k A B J,k F A M,k G S J,k D L F,k F T K,k D Q L,k E F F,k E O L,k I D K,k G I B,k E D O,k F E B,k I A E,k D B Q,k G G S,k F O G,k F E D,k F A G]), ([P F G K,P B E I,P E F O,N I L T,P Q R T,P L M Q,N B E F,N E I K,N F G O,N G M O,P F G J,N D L Q,P J K Q,N I L S,P D F G,N D I R,N E L M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k A O F,k A S J,k A S K,k A S L,k F S L,k G A M,k G A O,k A Q J,k E S M,k F T F,k G T S,k B S K,k B L J,k D O D,k G D T,k D Q J,k D Q T,k B D E,k F L F,k D Q S,k D M O,k D M T,k G J R,k G J S,k G T T,k B M B,k G S F,k G T M,k A L T,k G K I,k E K L,k F S G,k I M R,k A E Q,k F G A,k D A L,k D D F,k D D I,k F M G,k G S J,k D L F,k F T K,k D Q L,k E F F,k I A E,k F D T,k F R J])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N J K M,N K R S,N G M O,N E J K],[k A A M,k I M L,k D I B,k A A L,k I D D,k G D L,k D K F]), ([P D E L,N K Q R,N D L Q,P E F O,P F G J,N B E F,P A B D,N D I J,N G I L,N B D F],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k B L J,k D O K,k D O L,k A A L,k A S M,k D L M,k D O D,k D R E,k D S M,k D S O,k B L K,k E K K,k B K L,k F L F,k D K Q,k B E E,k B J J,k B A E,k B D L,k B K R,k G I J,k G J A,k B R M,k G O G,k G S F,k G G M,k G I L,k G O I,k B S A,k A J Q,k I M Q,k B S T,k E J M,k F S D,k A M R,k A R F,k B B D,k F O I,k I M R,k D O T,k A E L,k D T M,k D T O,k F B K,k D T Q,k I A B,k E B F,k D Q I,k G K M,k I M S,k D D E,k F G A,k F S G,k D B Q,k G K I,k G T T,k D M R,k I M T,k B D R,k G T E,k D S L,k I A A,k G K J,k F K O,k D Q D,k E F F,k I A E,k F D T,k F R I]),
  ([N K Q R,N D L Q,N B D F,N D I J,P E F O,P F G J,N B E F,P A B D,N G I L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I M L,k I O A,k B D O,k A R R,k B B A,k D O J,k B L J,k D O K,k D R E,k D S M,k D S O,k A E S,k A K F,k B S K,k B S L,k B S M,k F G T,k B D M,k A M S,k B L K,k D O Q,k E S S,k B J J,k A Q S,k G G R,k E E M,k B D L,k B K R,k G O G,k G S F,k F J Q,k F R L,k I M Q,k D D K,k A E L,k B S A,k B S B,k F F S,k B I F,k E R I,k F G O,k D D E,k G M E,k G L O,k B O E,k D Q L,k F A M,k E R A,k F D I,k D E K,k D A D,k E R E]), ([N B F G,N G J M,P L Q R,P K Q R,N D I J,P K M Q,P E J K,P A B D,N B E F,P D F G,N I K M,N G M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k B B Q,k D D F,k B D O,k E R G,k B L J,k G S E,k A A L,k A S M,k D R E,k F M D,k F M G,k B D M,k D D L,k B L K,k D Q G,k D R B,k A T E,k G D F,k E O G,k D T J,k B D L,k G S I,k D A A,k G L S,k B O E,k A B J,k F A M,k E A R,k A D J,k E D I,k F D I,k D B R,k E D R,k I B L,k E E M,k D M B,k G J D,k F R Q,k B S A,k F A G,k E B I]),
  ([P B F G,P K Q R,P E F O,P A B D,P F G J,N D I J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k I M L,k F G F,k B D O,k E S L,k F G A,k B L J,k D O D,k B D M,k B L K,k D T J,k B A E,k G G M,k G I A,k I M M,k A J T,k D T M,k A J K,k I A D,k G G L]), ([P B D I,P K Q R,P E F O,P A B E,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k I M L,k B D O,k A E L,k B L J,k D O D,k B D M,k B L K,k E A L,k B A E,k G G L,k G G M,k I A D,k E A O]),
  ([N E I K,N D L M,P A B F,P K Q R,P F G M,P E F O],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k E S L,k B S B,k B L J,k A A L,k D O D,k D S O,k D D L,k B L K,k G D F,k B A E,k B K R,k G G L,k G G M,k G I A,k G S J,k I A D,k D L F,k E B K,k F O G,k F A G]), ([N D L Q,P F G J,P A B D,N B E F,P E F O,N D I J,N G I L,N B D F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I M L,k I O B,k B D O,k D O J,k B L J,k D O K,k A S M,k D O D,k D R E,k D R T,k D S O,k E S L,k I B J,k I O E,k B D M,k A M S,k B L K,k D D L,k B A E,k B D L,k B I J,k B K R,k G G M,k G I A,k G M B,k G O I,k I M M,k B O E,k B S T,k D D F,k A B J,k F A M,k I O F,k E D L,k D A A,k D O G,k A M M,k F O I,k I O G,k E R F,k D A E,k F D I,k E E M,k G J D,k B S A,k F O F,k D K M,k I O D]),
  ([P F G O,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k B D O,k B L J,k A A L,k D R E,k D S M,k E S S,k B L K,k B D L,k B J K,k G I L,k G M E,k G S F,k E K K,k D D K,k F G O]), ([P E L Q,P D I K,P F G I,P D I L,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k I M L,k I O J,k B D O,k E E M,k E K K,k D S M,k B D M,k A J M,k F L J,k F D I,k B S A,k F F S,k E R B,k B O E,k D D K,k F A M]),
  ([N D E I,N E L Q,P L R S,P L M S,P E J K,N F G O,N G J O,P F G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k I M L,k A S G,k A E O,k B S A,k B S D,k B S M,k F F S,k B L J,k A S M,k D R K,k D S O,k E Q S,k G J A,k B O E,k B L K,k D M F,k A S O,k G K Q,k B R D,k D D L,k B K R,k G J D,k A D T,k A I I,k D A A,k A B R,k F A A,k E B D,k A D E,k E B M,k E B Q,k E E B,k B S F,k G E B,k G J F,k A T E,k D L G,k D E I,k I B L,k F T G,k D M B]), ([P A B F,P D E I,P E I K,P L M O,P L Q R,N B E F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k I M L,k A B J,k A Q I,k B D O,k E J D,k B L J,k A S M,k D S M,k D S O,k E A R,k B D M,k B L K,k E A L,k E B I,k E J G,k B J K,k B K R,k D B K,k G S F,k G S I,k D D K,k D B R,k F A G,k F A S,k F B T,k E D S,k E E B,k F O F,k F O G,k F S I,k D K M,k A T E,k I B L,k D M B]),
  ([P E J M,P D E J,P B F G,N E I J,P L Q R,N G J M,P J M Q,P E I K],[k A A A,k A A B,k A A G,k A A K,k I M L,k F S I,k B D O,k D S O,k E G D,k B D M,k E K D,k F I E,k D J S,k F G G]), ([N J M O,N E J M,P A B D,P L Q T,N B D I,P B F G,P E J K,N G J M,P J M Q],[k A A B,k A A D,k D B R,k D J S,k D O E,k F I F,k F G F,k E A B,k F T G]),
  ([N I J M,P K M O,P A B D,N E I J,P J R S,N K L S,N B E F,N G M O,P E I K,N B D I],[k A A A,k A A B,k A A K,k A A M,k I M L,k D B K,k B T T,k B D O,k A A L,k D O D,k B D M,k G D D,k E A L,k F I E,k D K F,k B M R,k I B Q,k G J R,k E A E,k G B J]), ([N J K M,P B F G,N E I J,P E I K,P A B D,N B D I,P J R S,N K L S,N G I L],[k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I M L,k A Q G,k D J G,k B L J,k D O K,k D O M,k A A L,k A T E,k D L F,k D L G,k D S O,k B L K,k F F T,k I B L,k B K R,k D M B,k G O I,k G O E,k I O R,k G S I,k D J S,k I O Q,k F G A,k I O O])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P K Q R,N B D I,P A B D,P E I K,N G I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I M L,k A Q I,k B D O,k B J T,k E R F,k I B J,k D A F,k D J G,k B L J,k D O K,k D O L,k A A L,k A S M,k D R T,k B D M,k B J S,k D A E,k B L K,k I O J,k B K L,k F F T,k A Q M,k B A L,k I O K,k B I J,k G O A,k I O L,k E J D,k E J G,k E J J,k E J K,k A T A,k D O G,k D O I,k A S T,k I O M,k A T J,k B O E,k D M J,k I O S,k B D R,k G T D,k B D Q,k B J G,k F O F,k E O M]), ([N E I J,P F G J,P E I K,P L Q R,P I K Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k I O J,k A Q R,k B S A,k B E M,k D S M,k E J S,k F S D,k G T K,k E E B,k E G D,k D D K,k F B T,k F I E,k F A S,k F G G,k B O E]),
  ([N B D I,P E I K,N G I L,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I M L,k I O T,k D A F,k D J G,k D O K,k A A L,k A S M,k D S M,k D L M,k I O J,k F F T,k A S O,k D K Q,k B J J,k G O D,k A E G,k G S F,k B T A,k D D K,k D J O,k I Q A,k E J D,k G J A,k A I L,k F F S,k E K K,k B R Q,k B O E,k F L J,k F A M,k I O B,k A D K,k E E B]), ([P E I K,N G I L,P A B D],[k A A A,k A A B,k A A J,k I Q B,k B D O,k A E L,k B D M,k F G K,k D T J,k A J K]),
  ([P D L Q,P A D I,P L Q R],[k A A G,k A A M,k E E B,k A M B,k A D K,k A M D]), ([N D I L,P D E F,P G J K,N G I L,N J L M,P D F M],[k A A B,k A A G,k A A I,k A A M,k A A O,k D J G,k F R B,k A A L,k A I S,k F L M,k E G T,k F L O,k D L S,k G Q M,k B F E,k F M I,k G M M,k D G A,k D I D,k I B L]),
  ([P D E F,P D F M,N G I L,P G J K,P B D I,P A B D,P G J L],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I M L,k I Q D,k D J G,k B L J,k G O D,k A A L,k D S O,k D G T,k B L K,k D L M,k E G T,k D T J,k B K R,k I B J,k G Q M,k G Q O,k I Q F,k D T K,k D T M,k G M M,k I A D,k D L F,k D L G,k F Q S,k G S B,k I B L,k F M E,k D G A]), ([N F G J,P B D I,P A B D,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I M L,k A B D,k I Q D,k B D O,k B B A,k D J G,k D O J,k A E O,k B L J,k D O K,k D O D,k D R T,k D S M,k D S O,k A B B,k G S G,k B L K,k D O Q,k I O J,k I Q E,k D J R,k B A E,k B I J,k B J K,k B K R,k F S F,k G O F,k G S F,k G O I,k A Q S,k D E Q,k D J O,k A S L,k B S L,k D S Q,k G O D,k B T I,k D L M,k I Q G,k B R Q,k G G L,k G G M,k I A D,k A J Q,k D T M]),
  ([P B D I,N G I L,P A B D],[k A A A,k A A B,k A A J,k A A M,k A B D,k I Q I,k D T I,k D O K,k A A L,k A B B,k E B D,k F L F,k I Q E,k F G J,k A E I,k B R Q,k I O I]), ([N D L Q,P F G J,P E F O,P A B D,N G I L],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k I Q D,k I Q J,k A R R,k B L J,k A A L,k D O D,k B L K,k F F T,k B A E,k A E G,k G G L,k I O I,k A L R,k F T F,k E O G,k D L M]),
  ([P K M O,P D I J,N B D Q,P E F O,P F G J,N A D L,N G M O,N E I K],[k A A A,k A A G,k A A K,k A A M,k A A Q,k I M L,k A L R,k B L J,k D R D,k A A L,k D O D,k B L K,k E O F,k B A E,k D B M,k G D F,k G G L,k G G M,k B R B,k D K F,k E O G,k F B O,k I D D,k D L M,k F A E,k E M R,k F K E,k G K I]), ([P B E I,P E J M,N B D Q,P F G J,N K M Q,N B D M,P D L M,N E L Q,N G I L,N B E F,P E I L,N A D L],[k A A G,k A A K,k A A M,k I M L,k A G T,k F J I,k F B O,k B L J,k D O K,k A A L,k D S M,k D S O,k D O G,k D O I,k A B J,k B L K,k I O J,k E G L,k E O M,k B J K,k B O E,k G D S,k D Q L,k G O G,k D Q D,k F J J,k F K F,k B R A,k F A E]),
  ([N M Q R,P F G K,N E L Q,N K M Q],[k A A E,k A A M,k D Q L,k D S A,k A A L,k A R F,k G D T]), ([P D I J,P F G J,N E L Q,N G I L,N B D Q,N B E F,N A D L,P E F O,N E I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k I M L,k A L R,k A Q J,k F D F,k B L J,k D O K,k A A L,k D O D,k D R T,k D S M,k D S O,k A O I,k B L K,k I O J,k E Q K,k E M Q,k B A E,k B K R,k B B O,k D D K,k G G L,k G G M,k G O I,k A I I,k E O G,k I Q L,k D L M,k B G O,k D L F,k F T M,k B R K,k E M M,k E M O,k F O L,k A G J,k D S L,k E O A,k G K K,k I Q M,k F G G,k B O E,k D D E,k F A S,k F B Q,k I Q O,k E E D,k E O M,k F D Q,k D L A]),
  ([P F G J,P E F O,N G I L,P A B D],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I M L,k I Q D,k I Q J,k I Q K,k A R R,k B L J,k D O K,k A A L,k D S M,k B S B,k D A F,k B L K,k A O A,k E E B,k I O J,k I Q E,k F F T,k A J M,k B J K,k A M T,k E K K,k G S F,k E A I,k D D K,k I Q Q,k F A M,k F G F,k B O E]), ([P E F O,N G I L,P A B D],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k I Q D,k I Q J,k I Q R,k B L J,k D O D,k D S M,k D S O,k B S B,k B L K,k B A E,k B J K,k B K R,k G G L,k G G M,k G S F,k D J O,k G O D,k D L M,k E O G,k I B J,k D A D,k E J K,k G S J,k G M M,k D L F])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P G J K,P D E F,N G I L,N B D I,P A B E,P D E G],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I M L,k E I R,k D A F,k D G J,k D J G,k G M O,k B L J,k G O D,k A A L,k D S O,k A T I,k B L K,k D L M,k E G T,k D M F,k B K R,k I B J,k G Q M,k G O F,k D B G,k F A B,k A D K,k E D G,k E D L,k B T T,k D O G,k G M M,k G S I,k E D S,k D L G,k I L K,k I B L]), ([N L M Q,P A B E,N E I J,P F G J,P D E F,N G I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k I M L,k D O I,k B D O,k D Q K,k D G J,k B L J,k A A L,k D S M,k B F E,k B L K,k E I B,k E I D,k F L F,k B J K,k D Q B,k E D G,k G O G,k E M S,k F A B,k D D E,k I B J,k D B I,k F G G,k D K D,k E A M,k G G O]),
  ([P M Q R,P D I J,P L M Q],[k A A A,k A A B,k A A G,k A A Q,k E M J,k E O M,k I B L,k F O L,k D L G]), ([P J K M,N E I J,P F G J,P A B E,N G K O,P E G K,N I L M,P L M R,N E L Q,N M Q R,P D I J],[k A A A,k I M L,k E M M,k E M O,k F O L,k D Q L,k I Q O,k D S L,k G D K,k D D E,k E E A,k F G G,k F B O]),
  ([N G I L,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I M L,k I Q D,k I Q J,k I Q S,k D G J,k D J G,k B L J,k D O K,k A A L,k D S M,k D S O,k A Q J,k B S B,k D A F,k B R Q,k B L K,k F F T,k A J M,k A I K,k B J K,k B K R,k B M R,k E K K,k G O G,k G S F,k G O I,k I Q T,k D J O,k F L F,k I R A,k A L R,k E D G,k B F G,k B K D,k I R B,k F A B,k D B I,k D B J,k I R D,k D L F,k E O E,k D B M,k G D F,k D K G,k F S B,k G G Q,k E E B,k F B O]), ([P B E I,P A B E,P L Q R,P E F O,P E I L,P D I J],[k A A A,k A A B,k A A G,k A A K,k A A Q,k I M L,k F B O,k A L R,k B D O,k B L J,k D O D,k E E B,k B D M,k B L K,k F T F,k E A L,k B A E,k D L M,k G G L,k E O G]),
  ([N B E I,P L M O,P F G J,P L Q R,N B E F,P L R S,P L M S,N E L Q,N I K M],[k A A A,k A A B,k A A D,k I O J,k D B M,k A R R,k A S I,k A Q I,k I O L,k E J D,k I O M,k F G G,k B O E]), ([N J K M,P F G J,P D I J,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k I R E,k A L R,k E M F,k E M G,k E M I,k E M J,k F L J,k A R R,k B L J,k A A L,k D L F,k D L J,k D O D,k D S O,k D S E,k B L K,k E E E,k E G F,k E G S,k G B Q,k B I R,k B I T,k E O F,k I B I,k B A E,k B R Q,k E K K,k I O J,k G I J,k I R G,k E G I,k I R F,k G G J,k G J R,k A B I,k E O D,k B O E,k B B T,k D Q I,k F I G,k D Q J,k D T T,k G B J,k F T F,k E A E,k D L M,k I B R]),
  ([P F G J,N M Q R,P A B D,P D I J],[k A A A,k A A B,k A A D,k A A E,k A A J,k A A K,k A A M,k A A Q,k I M L,k I R E,k I R I,k F L J,k A R R,k D S A,k A A L,k A S M,k D O D,k D R E,k D R T,k D S M,k E M M,k E M O,k F O L,k B F G,k E G S,k A S O,k E Q K,k E M Q,k D Q L,k D S L,k D T R,k B R Q,k B B O,k D D K,k F I G,k A I I,k D D E,k G D T,k I Q O,k E B O,k E K F,k E K I,k D S K,k G S K,k E K L,k A T L,k G M G,k D M J,k B O E,k G T M,k F A A,k G J R,k E J D]), ([N L Q R,P L M Q,P A B D,P D G J,P G J K,P B F G],[k A A B,k A A D,k A A K,k A A M,k A A Q,k I M L,k I R E,k E L O,k D R T,k D S O,k G S Q,k I B I,k D I R,k D L F,k F I G,k F O K,k D T R]),
  ([P A B E,N A B F,N E L Q,P D E G,P I M Q,P F K M,N A D L,N I L M,N G L M,N F G I],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k I M L,k A B G,k D I R,k B S M,k B L J,k D R T,k D S M,k D S O,k A D E,k B L K,k B I J,k B J K,k B K R,k G I O,k G J D,k G S F,k B O R,k A T G,k B O G,k B Q L,k G D B,k G D J,k F B M,k F B O,k D B E,k F J E,k E I O,k E J O,k D J I]), ([N B E F,N E I M,P D G I,P M R S,P F K M,N E G I,N A B E],[k A A K,k I M L,k B M O,k B M R,k D O D,k G B T,k G K A,k E L J]),
  ([P B E F,N B G J,P G I L,N A D L,P F K M,N B D M],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k I M L,k F J F,k B L J,k F G I,k D R T,k D S M,k B L K,k F B R,k E G G,k B J K,k F A F,k G S F,k B Q L,k A T G]), ([N A B E,P M R S,P D G I,P F K M,N B E F,P G I L,N B D L,N B D Q,P I M Q,N E G J,N E I J],[k B M S,k B M T,k F I A,k F K D,k I R M]),
  ([P J K M,N M Q R,P A B D,P D I J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k I M L,k I R E,k I R J,k E M M,k E M O,k F O L,k F L J,k F L L,k A K S,k D S A,k D R T,k D S M,k D M L,k B J G,k D S L,k A K T,k A M R,k B F G,k D T R,k E M Q,k D L M,k A T I,k D D K,k D J O,k A T G,k A I D,k F I J,k F I G,k I R K,k D I R,k B K D,k E E B,k E K K,k G A R,k G A S,k G S T,k E M B,k A D E,k G I R,k G J A,k E A F,k E A I,k B O Q,k I R O,k D B D,k I R Q,k G D B,k I R L,k F B M,k F A R,k D B E,k F B S]), ([N D L Q,N B E F,P A B D,P K M O,N F G M,P B F G,P D I J,P J M Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A Q,k I M L,k I R E,k D B A,k F T G,k A L R,k D T I,k E M L,k F T F,k B D O,k E M J,k A K S,k B L J,k D O D,k D S O,k D I Q,k I R I,k D L M,k D L O,k B D M,k B L K,k E G S,k F F S,k D J M,k E O G,k B J S,k E G O,k B A E,k B K R,k B R Q,k E J D,k E L S,k G O B,k G G L,k A T L,k I O R,k D M J])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P A B E,N J M O,N G L Q,P J M Q,N A G I,P B E G,N A D L],[k A A D,k F B M,k F B A,k G G F,k D B R]), ([N B E F,P J M Q,P K M O,N F J M,N F G J,P L Q R,P A B D,P D I J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A Q,k I M L,k A S E,k I R E,k A L R,k E M L,k B D O,k F L J,k F L L,k A K S,k B L J,k D O D,k D S O,k D D J,k D J M,k B D M,k E K K,k E M D,k A K T,k B L K,k E O F,k A I D,k B K R,k I R S,k D T T,k E E B,k F I G,k F D E,k D I Q,k D J A,k E M T,k G J B,k F D D,k B R J,k D M A,k A J J,k G I S,k I D D,k A J D,k E L B,k E I J,k D B E,k I R T,k B M R,k B M T,k G J S,k F I E]),
  ([N M Q R,P D I J,P A B D],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k I M L,k I R E,k I R J,k I R R,k A L R,k B D O,k E M G,k A A L,k D S O,k A T E,k D L F,k B D M,k D M B,k E O F,k I B I,k I S A,k E G F,k F G I,k D I Q,k D J A,k F T G,k F I I,k D T T]), ([P B E F,P M Q R,P G I L,P D I J],[k A A D,k A A G,k A A K,k A A M,k A A O,k I M L,k I R B,k B L J,k A A L,k F G I,k D R T,k B L K,k E G F,k B I J,k D I R,k F T O,k G R S,k E G E,k F J K]),
  ([N F G I,P M Q R,P G I L,P D I J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k I M L,k I R B,k I S D,k F L J,k F L L,k A K S,k A R R,k D I R,k D I S,k B L J,k D O D,k D R T,k D S M,k B F F,k A K T,k E O D,k B L K,k G S Q,k E M Q,k D J J,k B I I,k B A E,k E K K,k E M D,k D J O,k F T O,k G R S,k G J D,k E E D,k B A Q,k E L E,k A J J,k F D R,k I B J,k D L M,k G I R,k A J D,k E I K,k B Q O,k F D O,k G G D,k G G E,k B M R,k D B Q,k F B A]), ([P D I J,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k I R E,k I S B,k A L R,k B D O,k E M I,k E M J,k F L J,k B L J,k A A L,k D O D,k D R E,k D R K,k D R T,k I R B,k I S E,k B D M,k D S E,k I B L,k B L K,k E G S,k E O S,k E Q F,k D L G,k B A E,k B D L,k B I J,k B R Q,k G R R,k F O L,k G R S,k D L M,k G I A,k G M B,k B A J,k B J B,k E O G,k I B J,k E K K,k G G L,k D T S,k I O L,k F I E,k E J D,k D B L]),
  ([N L M Q,P D I L,P A B D,P D E L,P E F O,N I L M],[k A A A,k A A E,k A A G,k A A K,k A A Q,k I M L,k I S F,k D E J,k G R R,k B L J,k D O D,k D R T,k D L M,k B L K,k I B J,k B A E,k B I J,k G I E,k G R S,k A K E,k D A A,k A K D,k A F S,k D T S]), ([P L Q R,P B D I,P A B D,P D E J,P L M Q,N I L T,P E F O,N I L S,N I L R,P D G J,P A D I,P D E L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A Q,k I M L,k I O J,k I Q J,k I S F,k I Q E,k B D O,k A K T,k B L J,k D O D,k D S M,k D S O,k A J I,k A M R,k B D M,k A L D,k B L K,k G T F,k D T J,k A L B,k B A E,k F B K,k F R R,k G G J,k E B F,k A E I,k B R M,k I A B,k B S T,k G K M,k F Q R,k I A D,k D L M,k F S G,k F T A,k D B Q,k G K I,k D J O,k G T T,k F O I,k F S K,k D M R,k G Q G,k I M T,k B D R,k G T E,k D S L,k I A A,k G K J,k F K O,k D Q D,k E F F,k I A E,k F D T,k F R I]),
  ([N I J O,P E F O,P A B D,P L M Q,N I L T,N I L S,N I L R,P D E L,P D I L,N B D G,N G I O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k I S F,k B A J,k B D S,k B D O,k B L J,k D O D,k B Q F,k D A A,k B T O,k B D M,k B L K,k A E L,k A E O,k A G A,k D T J,k B A E,k E G I,k F O O,k G G J,k A Q K,k A Q Q,k I A B,k B S G,k B S J,k G K M,k I S I,k A J K,k A K B,k G K O,k G S M,k G J S,k A K G,k D L Q,k E A A,k G T O]), ([P M Q R,P B D I,P A B D,P J K Q,P D J K,P L M Q,N I L S],[k A A G,k E F F,k I A E,k F D T,k F R K]),
  ([P D G J,N F G K,N D E J,N D L R,P J K M,N D L M],[k A A A,k A A D,k A A J,k A A K,k I M L,k F O K,k A K T,k B M F,k D F R,k D R T,k D S M,k I R E,k G A Q,k E L G,k G T F,k B B O,k D J O,k D D E,k F G A]), ([N M Q R,N D E J,P B D L,P F G I,P A B D,P J K M],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I M L,k A B F,k I R E,k D S A,k A E Q,k A E R,k A E S,k B S G,k G S E,k A A L,k A I S,k A S M,k D O D,k D R K,k D R T,k D S M,k B F G,k D T R,k A B Q,k A O L,k B J I,k D M L,k D Q L,k D S J,k E O T,k E Q A,k E Q B,k G B Q,k A E I,k E Q F,k D S L,k D R J,k G T F,k A J Q,k B T B,k E A D,k A T I,k D D K,k A K L,k A T G,k D S R,k I S J,k G S L,k G S Q,k E E L,k A O A,k E E M,k G D T,k G I I,k I S L,k A F G,k B T L,k B T O,k A I B,k G E A,k G Q B,k G Q J,k E A S,k B R R,k I A G,k B O G,k F S B,k E A E,k F I O,k G J Q,k G B I]),
  ([N D E J,P B D L,P A B D,P F G I,P J K M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I M L,k A B F,k I R E,k I S M,k A E R,k A E S,k B S G,k B L J,k A A L,k A I S,k A S M,k D O D,k D R T,k D S M,k A B Q,k A O L,k B L K,k E O S,k E O T,k E Q A,k G B Q,k A E I,k B A E,k B I J,k G T F,k I A E,k A J Q,k B T B,k D D K,k G G T,k I S G,k A K L,k B K G,k D T R,k E E K,k E F F,k D S R,k B K E,k G D R,k G E B,k I O J,k G O K,k B S A,k B T O,k F E D,k F O K,k F A G,k D J O,k B O E,k F G A]), ([N I M Q,N B D I,P E F O,N E L Q,N B E F,P L M Q,N K Q R,N G M O,N D I J,N D L Q,N G I M],[k A A A,k A A K,k A A M,k A A Q,k I M L,k A R F,k D L M,k D S M,k G O J,k B J J,k G O L,k G S F,k I M R,k D J O]),
  ([N B D I,P J K R,N G I Q,N I L S,P A B D,P B D L,P M R S,P E F O,N J M Q,N K M Q,N B L Q,P B E I,N E L Q,N B E F,P L M Q,N K Q R,N G M O,N D L Q,N G I M,P E J M,P B E J],[k A A A,k A A G,k A A J,k A A K,k A A M,k I M L,k I S F,k D T R,k F I R,k A E G,k G S M,k D O D,k D S M,k I S Q,k I O J,k B J J,k E O K,k F K M,k B S T,k G S F,k D Q D,k D R S,k G K A,k F O I,k G B L,k D J O,k E A E,k G Q A,k I A G]), ([P B D L,P J K M,P A B D,P F G I],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k I M L,k I L T,k A B F,k I R E,k I S F,k I S O,k B D R,k A E R,k A E S,k B L J,k G S E,k A A L,k D O D,k D R K,k D R T,k D S M,k A I R,k A J G,k A J I,k B D Q,k A B Q,k B L K,k D R O,k E G F,k E G S,k E O S,k E O T,k E Q A,k E Q B,k G B Q,k E Q F,k A K O,k B A E,k B R M,k B R Q,k D R J,k G T E,k G T F,k A J Q,k A K L,k G G J,k E A D,k D S L,k I S G,k D S R,k I A B,k I A A,k D T R,k I S J,k G K M,k G K K,k F O F,k F O G,k G S L,k G S Q,k G G L,k A R A,k D B Q,k G K I,k E E L,k A O A,k E B F,k E E M,k I A D,k A G S,k F I M,k G T T,k G D R,k F S I,k G I I,k F T E,k D M R,k I S R,k A B D,k A B B,k I S I,k A F I,k A J B,k B T L,k D A L,k A G O,k G Q A,k I S K,k E B E,k D R S,k G Q I,k I A G,k F K J,k E A E,k G J O,k G B I])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P J K M,P F G I,P A B D],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k I L T,k I R E,k I S F,k I S S,k B D R,k B L J,k G S E,k A A L,k D R T,k D S M,k A R S,k B A G,k F I G,k B D Q,k B L K,k E G F,k E G S,k E O S,k E O T,k G B Q,k A S D,k B I J,k B R Q,k G T E,k G T F,k I M M,k D S L,k D D K,k A G A,k A I D,k F G O,k D A A,k E Q J,k I S G,k G S L,k G S Q,k B B O,k B B R,k E K I,k E K K,k I O J,k D D E,k D D F,k G E B,k B O E,k I Q O,k F A M,k F A S,k E F F,k E O M,k I Q E,k F E F,k I M R,k I O G]), ([P A B F,P D I K,P E F O,P K R T,P L M O,P D E I,P L Q R,N B E F,N D I J],[k A A A,k A A G,k A A K,k A A M,k A A Q,k I M L,k I O M,k B L J,k B K A,k D O D,k D S M,k B L K,k G J S,k B J K,k E D K,k G S F,k F A M,k D D K]),
  ([N B D I,P F G I,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I M L,k I R E,k I S F,k I S T,k B D O,k G R O,k B L J,k A A L,k D O D,k D R T,k D S O,k A R S,k B A G,k B T T,k D A A,k F G E,k A T E,k D D J,k D L F,k D L G,k B D M,k B L K,k E G S,k E O T,k E Q A,k A S D,k G S Q,k B I R,k E O R,k B I J,k B R Q,k G T G,k G T I,k G T R,k F G O,k I O J,k D M A,k D A D,k I B L,k E K K,k I B Q,k I D D,k D M B,k G J D,k G T T,k B S A,k D L R,k I T A,k B O E,k F G F,k F I G,k D J S,k D T T,k E A E,k G M T,k G B K,k F S D,k G J S]), ([N F G J,P B D L,P A B D,P D G K,P K M O,N K L S,P E F O,N F J M,N D L Q,N G I Q,N B D G,N E L Q,N K Q R],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A Q,k I M L,k G R Q,k B L J,k A S B,k D L M,k D O D,k D S O,k D J M,k B L K,k D K D,k F T A,k G I R,k B K R,k B T M,k B R R,k G O M,k F S A,k D M A,k G J M,k I B Q,k I D D,k E A E,k G B G]),
  ([P F G I,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k I R E,k I S F,k I S T,k I T B,k B D O,k B L J,k G S D,k A A L,k D O D,k D S O,k A T E,k D E R,k D L F,k D L G,k G L M,k A B D,k A E L,k A E O,k B D M,k B L K,k E G F,k E G S,k E O T,k E Q A,k E Q B,k G B Q,k A K O,k I B I,k B I S,k A B B,k E G I,k D T J,k B A E,k A E G,k B R Q,k G T I,k G T R,k A G T,k A J R,k I M M,k A K L,k I O J,k I Q E,k G G J,k B A M,k F M F,k E G M,k A G A,k D S R,k B S T,k I A B,k A Q O,k G I I,k B T Q,k F M G,k B S I,k A J K,k G G L,k I A D,k I T D,k A K M,k F S K,k I S I,k G Q G,k F G A,k D D F]), ([N B D G,P J K Q,P E F O,P A B D,P B D L,N D L Q,P B D I,P I K Q],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k I Q S,k I T E,k A B F,k A F J,k A F L,k A F E,k E S L,k A E R,k D O D,k D R T,k D S M,k D S O,k A R R,k D I Q,k D I R,k A B T,k A L B,k F S R,k A B Q,k B J J,k G S Q,k D T K,k D T L,k D T M,k D J A,k D J B,k G S F,k E B F,k E E M,k E F B,k G R R,k G T I,k A T I,k D D K,k D J O,k D L L,k D L F,k A T G,k F K R,k F T A,k G I R,k I A F,k I A J,k G O Q,k G T E,k A F F,k B T O,k B R R,k E A E,k D S L,k D A L,k G B F,k I A A,k I S K,k G J K,k G K K,k D M L,k G Q J,k E B G,k F S B,k G J Q,k G B I,k F I M,k F I O,k D B Q,k B O G,k F M Q,k F A G]),
  ([P M Q R,P E I Q,P B D I,P A B D,P D E I,P L M Q,N I L S],[k A A G,k E F F,k I A E,k F D T,k F R G]), ([P J K M,P I M R,N G L S,P D F K,N D G I,N M Q R,N I L R],[k A A A,k A A M,k I M L,k G T E,k G S E,k D S L,k D M L,k G Q R,k F L Q]),
  ([N K Q R,P B D I,N D L Q,P E F O,P A B D,P B D L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k A B D,k I Q J,k I T E,k A B F,k A E L,k A E O,k A E S,k B L J,k G S D,k A S M,k D L M,k D O D,k D R T,k D S M,k D S O,k D I Q,k D I R,k A B M,k B L K,k B J A,k D K Q,k B J J,k G S Q,k B A E,k B K R,k D S E,k F S D,k I T F,k G S F,k E B F,k F R R,k G G M,k G S I,k G J S,k D S R,k A T I,k A E I,k A J Q,k E E J,k A J A,k A T G,k D T K,k D T M,k F D J,k G G A,k B T F,k G R R,k E F B,k G G D,k A J E,k D T B,k G Q S,k G K D,k I T G,k G S T,k F K M,k G K A,k I T I,k A T E,k D L F,k D M A,k G S J,k I D D,k D F D,k G Q Q]), ([P B D I,P B D L,N D L Q,P A B D,P E F O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k I M L,k I T J,k B D O,k A E O,k A E S,k B L J,k D O D,k B D M,k B L K,k D T J,k B A E,k G G M,k A J Q,k D T M,k I A D,k G G L,k A J K,k A J L]),
  ([N J K M,N I L S,N D L Q,P E F O,P B D L,P A B D,N M Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k A B F,k I Q S,k I S F,k I T E,k I T K,k B D O,k G T R,k A E R,k G S D,k A S M,k A T E,k D E R,k D L F,k D O D,k D S O,k B A G,k A R R,k D I Q,k A F R,k B D M,k A B Q,k A T D,k D M B,k F G D,k B K Q,k I B I,k B B L,k B T E,k G S I,k G S J,k E E M,k D A M,k D J S,k D M A,k D A D,k D J A,k G J B,k G I S,k I B Q,k I D D,k B S A,k B R R,k E A E,k E I J,k G B E,k G B K,k G J K,k A S S,k G J S,k D L E,k F L K,k F S D,k G B F,k D K Q,k B Q A,k B T K,k E D F,k D S T,k G Q T,k F Q G]), ([N D G I,P J K M,N B D I,P A B D,P E M Q,P D E L,P I M R,P D F K,N M Q R,N I L R],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A Q,k I M L,k I L T,k I T I,k G T E,k B T K,k D F B,k B L J,k G S E,k D R J,k D R T,k D S M,k D S L,k D T B,k D R O,k D M L,k D S J,k B D K,k G S Q,k G T F,k I F M,k F L Q,k D T F,k D D K,k G R M,k E F A,k G A L,k D T G,k F B B,k G B B,k B O G,k F J A]),
  ([N I L S,N M Q R,P A B D,N D L Q,P E F O,P B D L],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I M L,k I R E,k I S B,k I T E,k A B F,k I T K,k I T L,k D S A,k A E R,k A E S,k B L J,k D O D,k D R T,k D S M,k D S O,k A R R,k D I Q,k D I R,k A F R,k F G E,k G S E,k A B Q,k F S J,k B L K,k G K S,k B K Q,k G S Q,k G S T,k A E G,k B J I,k D M L,k D S J,k G E B,k B A E,k B I J,k B J K,k E E M,k B T D,k D S L,k I D I,k B S A,k F R R,k G S F,k G I O,k I A A,k B G A,k F S E,k B R M,k D A L,k D D K,k D J O,k A T G,k G K K,k G K A,k A K Q,k G D Q,k I T M,k B R R,k E L J,k D J I,k G B T,k F T J,k E B G,k F I R,k F J A,k D B Q,k B O G,k F M T,k F A G]), ([P J K M,P I L S,P E F K,N D L Q,N M Q R,N B D I,P A B D,P E M Q,P D E L,P I M R,P D F K,N I L R],[k A A A,k A A D,k A A E,k A A J,k A A K,k A A M,k I M L,k I R E,k I S T,k B G F,k I T M,k D S A,k G S E,k D S M,k A R R,k F S S,k F S J,k D M L,k G T F,k G B T,k D J O,k E I L,k G E A,k B R R]),
  ([N M Q R,P B D L,P E F O,N D L Q,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I M L,k A B F,k I Q S,k I S B,k I T E,k I T K,k I T O,k B D O,k A E R,k A E S,k B L J,k D O D,k D R T,k D S M,k D S O,k D I Q,k D I R,k A F R,k A F T,k F G E,k B B F,k B F S,k B D M,k A B Q,k B L K,k G K S,k B K Q,k G S Q,k G S T,k F L B,k A E G,k B B E,k B K L,k B A E,k B I J,k B J K,k G S I,k E E M,k A M E,k B T D,k F R R,k G G M,k G S F,k G J D,k E A E,k B R M,k D A L,k B S A,k A K Q,k E J M,k F S E,k G A T,k G K A,k I T Q,k A T E,k D L F,k D M A,k G S J,k I B Q,k D A D,k D J A,k E J G,k E K T,k G G L,k B T K,k E O G,k D T B,k D T G,k I D B,k F Q L,k G R M]), ([N J K M,P D E I,P E F O,N F G I,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A Q,k I M L,k B D O,k B L J,k D L G,k D L I,k D O D,k B D M,k B L K,k E T F,k I B L,k B J F,k B A E,k D J A,k E J G,k E R Q,k G G L])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N D G L,P B D G,P D E I,P A B D,P M Q R,P E F O,P E I M,P D E L],[k A A D,k A A G,k A A K,k A A M,k I M L,k I T E,k F L T,k A J E,k B L J,k D O D,k D R T,k D I R,k E S E,k B L K,k G S Q,k B A E,k B I J,k G G D,k G G M,k G R S,k G R B,k F M O,k D T E]), ([N D G I,P M Q R,P A B D,P D E I,P E F O,P D E L,P D J K],[k A A D,k A A G,k A A K,k I M L,k I T E,k A J A,k B T K,k D F B,k B L J,k D O D,k D R T,k I T S,k B L K,k F L R,k B A E,k B I J,k E R T,k G G A,k G G T,k I T T,k D T A,k D T B,k B A Q,k G Q S,k G R A,k G R S,k G K D,k E F F,k F Q Q,k F D S]),
  ([P L M Q,P G I M,P B D L,P E F O,P A B D,N D L Q],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k A B F,k D T R,k I S F,k I T E,k I T K,k I T R,k B A I,k A E R,k A E S,k B L J,k D O D,k D R T,k D S M,k A R R,k D I R,k A F R,k E F F,k E R I,k E R T,k A B Q,k B L K,k G S Q,k B A E,k B I J,k B J K,k E E M,k G G T,k G S F,k G J D,k D A L,k D J O,k D L L,k B S A,k F E D,k I T S,k J A A,k B D Q,k G E A,k F O J,k B O Q,k D J B,k F O E,k I A J,k G G A,k G J K,k E L L,k G B F,k I A I,k E A E,k I D K]), ([P I L M,P B D L,N D L Q,P A B D,P E F O],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I M L,k A B F,k I R E,k I S F,k I T E,k I T K,k I T R,k B F D,k A E R,k A E S,k B L J,k A S M,k D O D,k D R T,k D S M,k A R R,k D I R,k A F R,k D A G,k A B Q,k B L K,k G S Q,k A M A,k B A E,k B I J,k B J K,k E E M,k A G G,k D T S,k G G M,k G S F,k G J D,k D S D,k I B J,k D A L,k D J O,k D L L,k B S A,k E A G,k D K Q,k D L M,k E B J,k J A A,k G I R,k F S R,k B O Q,k D J B,k E I K,k I A J,k G J K,k G B M]),
  ([P B D L,P E F O,P A B D,N D L Q],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k I M L,k A B F,k I Q S,k I S F,k I T E,k I T K,k I T R,k J A D,k A E R,k A E S,k B L J,k D O D,k D R T,k D S M,k A R R,k D I R,k A F R,k A G B,k A B Q,k B L K,k I D L,k G S Q,k I S G,k B A E,k B I J,k B J K,k E E M,k J A B,k G G M,k G S F,k G J D,k D J I,k D J J,k D J K,k D A L,k D J O,k B S A,k G J E,k I A E,k B G E,k I T S,k J A A,k E B K,k G D Q,k E L L,k B O Q,k G G A,k E I L]), ([N E G I,N E I J,N B D L,P I J O,P E F O,P M Q R,P E G L,P D G I,N D L Q],[k A A D,k A A G,k A A K,k I M L,k D B E,k B L J,k D O D,k D R T,k B L K,k G J K,k B A E,k B I J,k A L K,k G G A,k A L J,k E L L,k B G E,k G K D,k A M I,k B B J,k F K A,k A L E,k B M T,k E M E,k E A K,k G G I,k B A Q,k F E A,k G R S,k E F F]),
  ([P L M Q,P G I M,P G J K,P E G I,P J K M,N D L Q,P D E L],[k A A J,k A M R,k F S J,k F O E,k G E A,k B R R]), ([P G I M,P E G I,P G I L,P G J K,P D E I,P I J O,P J K M,N D L Q,P M Q R,P E F O],[k A A E,k A A G,k A A K,k A A M,k A A Q,k I M L,k A Q B,k B L J,k D R T,k A Q A,k B L K,k G S Q,k A J R,k B I J,k E K K,k J A G,k G R S,k E B J,k E I K,k E J K,k B O Q,k I B J,k G I R,k D L M]),
  ([P D E I,P D G I,P M Q R,N F G I,N D L Q,P E F O,N B D L,P G I L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k I M L,k I T S,k D A R,k D A S,k A L D,k E J D,k A R R,k D I R,k B L J,k D O D,k D R K,k D S M,k B K L,k E M D,k B L K,k E L G,k B A E,k B G G,k G T F,k G G D,k F S F,k D J O,k J A F,k J A I,k D J I,k D J J,k A Q T,k I A E,k G D Q,k E I L,k B R R]), ([P D G I,P M Q R,P G I L,N F G I,N D L Q,P E F O,N B D L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A Q,k I M L,k D A R,k J A J,k F I K,k A R R,k D I R,k B L J,k D R T,k D S M,k A I T,k B S A,k B L K,k B R R,k E Q S,k E R B,k B I J,k I B L,k D D K,k D J O,k G J D,k G J J,k D L G,k A I G,k E K K,k E K O,k G E A,k F G M,k F M M,k E R I,k D L A]),
  ([P M Q R,P E F O,P A B D,N D L Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k I M L,k I Q S,k I T E,k J A E,k B L J,k D O D,k D S M,k B A G,k F I K,k J A K,k B L K,k B T K,k B A E,k B J K,k A E J,k G G M,k G S F,k F I B,k I M M,k A O Q,k A G A,k B S A,k A F O,k A J M,k D A L,k J A A]), ([N D G I,P D E I,P E F O,N D L Q,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I M L,k A J A,k I Q S,k J A E,k J A L,k B D O,k B T K,k D F A,k D F B,k B L J,k F L D,k D O D,k D R T,k D S M,k D S O,k D B E,k D A R,k D A S,k D S A,k B D M,k A F K,k F J S,k B L K,k A E I,k B R M,k B R O,k G K S,k G S T,k B K Q,k F J T,k B K L,k A M R,k F L K,k B A E,k B J K,k F R M,k G S I,k G I G,k G J S,k G G M,k G I F,k G S F,k G K A,k A J R,k E J M,k I M M,k B T F,k D D K,k I F M,k A G A,k F J B,k E F B,k I T M,k D M A,k A E A,k D L F,k F B B,k G S J,k I D D,k B O I,k D A D,k F K B,k G B A,k D O B,k D T G,k G R M]),
  ([P K M O,P D E G,N B D L,P G K L,P E F O,N D L Q,P D G I,N B D G,N F G I,N G L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k I M L,k B M M,k B D O,k B L J,k A S M,k D O D,k D S O,k J A L,k B D M,k B L K,k B K Q,k B A E,k G O R,k G S J,k B T Q,k D J A,k E I J,k F S R,k D B E,k D K Q,k F I D,k E M A,k G G B]), ([P D E I,P E F O,N D L Q,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k I Q S,k I T E,k J A E,k J A L,k J A M,k B L J,k D O D,k D R T,k D S M,k D S O,k B A G,k A R R,k D D A,k D I Q,k D I R,k D A R,k D A S,k D S A,k A L D,k D S R,k B L K,k G K S,k B K Q,k B B L,k G S T,k B K L,k A M R,k A L B,k A L M,k E M D,k A F A,k B A E,k B I J,k B J K,k G S I,k F S E,k F S S,k E L G,k A G A,k A J M,k A G F,k B T D,k F R R,k G G D,k G S F,k D J S,k G K A,k D J I,k E K K,k F S Q,k B R M,k D A L,k D D K,k D J O,k F T J,k A T G,k A K Q,k F J B,k D M B,k G I S,k B R R,k E J A,k J A O,k D L F,k F T K,k G Q K,k I T Q,k D M L,k D S L,k F J A,k G B T,k I A A,k B O G,k E B G,k G K K,k F A G,k F S I]),
  ([P E F O,N D L Q,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A Q,k I M L,k I Q S,k I T E,k J A E,k J A L,k J A Q,k B D O,k B L J,k D R T,k D S M,k D S O,k A R R,k D I R,k D A R,k F I K,k D S A,k B S A,k B S B,k B D M,k B L K,k B K Q,k A M R,k A G R,k A O Q,k E R B,k B I J,k A G I,k A G M,k A T I,k D D K,k D J O,k G J D,k D A T,k A E J,k A T G,k A K G,k E E M,k E K K,k B T K,k A K J,k F G R,k F G T,k F L I,k F D G,k F L G,k F A J,k D E B,k B O G,k E R E,k F I L,k D E K,k D M L,k E Q Q]), ([N M Q R,N K M Q,P E F K,N D L Q,P D E F],[k A A E,k D M L,k D S A,k F O D,k A M R])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P L M Q,P M Q R,N F G I,P D G I,P G I L,P A B E,P J K M,P D E J,N D L Q],[k A A A,k A A D,k A A G,k A A K,k I M L,k A M R,k A R R,k E F F,k E G Q,k I D G,k D S M,k F O G,k E L G,k G T F,k D B Q,k D J O,k F J M,k F O K,k A G L,k F A I,k E A J,k E D A,k F E E,k I A E,k D G K]), ([P I L M,P A B E,P D E J,N D L Q,P G J K,P G I L,P D G I],[k A A A,k A A E,k A A G,k A A K,k A A Q,k I M L,k B A R,k E B T,k E L D,k E L E,k D S M,k D S B,k I B J,k E L J,k D L M,k G T J,k F S G,k F T A,k D B Q,k F A I]),
  ([P M Q R,P A B E,N F G I,P G I L,P D G I,P D E J,N D L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k I M L,k B D O,k A R R,k D I R,k B L J,k D R T,k D S M,k B D M,k B L K,k I D L,k B I J,k B J K,k G S F,k D J O,k J B A,k G R S,k J A T,k D L F,k D L G,k G S J,k I B L,k D J A,k E K T]), ([N M Q R,N D L Q,N F G I,N E F O,N B D G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k I M L,k B D O,k A R R,k B T K,k D E O,k D I Q,k D S A,k D J G,k B R Q,k B L J,k A O M,k D S M,k D S O,k B D M,k A M R,k A I J,k A I S,k B L K,k B K Q,k F O B,k B J K,k G S I,k D M B,k G S F,k D J S,k F S I,k A T G,k E I S,k F T B,k D B R,k A F I,k F G B,k A G O,k D A L,k B M R,k D B D,k E A J,k E A R,k F A I,k J A S,k E B S,k F T K,k D G E,k D I B,k G S J]),
  ([N D L Q,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I M L,k I R E,k I S F,k I T E,k J A R,k B D O,k B L J,k D S M,k A R R,k A O L,k B R Q,k B D M,k B L K,k B S G,k F L D,k B J K,k A L D,k D S R,k G S F,k A L B,k J B D,k D J O,k J B B,k B M R,k F G B,k F G E,k A L L,k F T A,k D T J,k D T M,k D L M,k A L A,k I A D,k D J D]), ([P I L M,P B E I,P A B D,P E I L,P D G I],[k A A D,k A A E,k A A G,k A A K,k A A M,k I M L,k I T E,k J B E,k E G K,k F J I,k D R T,k D I R,k D S D,k G S Q,k E A G,k G B O]),
  ([N A B E,P D E I,P A B D,P D G I,P M Q R,N E M O,N E I J],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k I M L,k I R E,k I S F,k I T E,k J B E,k B O A,k B M T,k B L J,k D O D,k D R T,k D S M,k A L D,k D I Q,k D I R,k B L K,k A L B,k E T A,k G S Q,k B A E,k B I J,k B J K,k D T T,k E E B,k G S F,k A G A,k F G E,k B M R,k G G M,k G I D,k I T S,k J B F,k A I A,k G R S,k E O M,k F D K,k F J D,k B O L]), ([P D E J,P M Q R,P D G I,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k I M L,k I R E,k I S F,k I T E,k J B E,k B L J,k D I O,k D R T,k D S M,k A L D,k A J G,k A J I,k A R R,k D I Q,k D I R,k A M B,k B L K,k A L B,k E T A,k G S Q,k A L S,k A R O,k B I J,k B J K,k A J M,k E M D,k I Q E,k A M L,k G S F,k E K K,k A K A,k D J O,k E K O,k A R L,k J B G,k F A L,k D B Q,k E J T,k I B L,k D L G,k F M T,k F O G,k E O K,k E O M,k D J J,k G R S,k B A Q,k E L E,k I B J,k D L M,k G G E,k G I R,k E A K,k A J D,k D B E,k E I K]),
  ([P I L M,P E G L,P A B D,P D G I],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k I R E,k I T E,k J B E,k B L J,k B F G,k D R T,k D S M,k B A R,k E L E,k F M M,k A R R,k D I R,k B L K,k D S A,k B A Q,k D S D,k I B J,k G S Q,k B J K,k E K O,k D L M,k G B O,k G S F,k E A G,k D J O,k F J G,k G J G,k D B E,k B R R,k E I K]), ([P M Q R,P D G I,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k I M L,k I R E,k I T E,k J B E,k J B I,k B L J,k D O D,k D R T,k D S M,k A L D,k A R R,k D I R,k A I S,k B S E,k B L K,k G S Q,k B R Q,k B A E,k B I J,k B J K,k D T T,k E E B,k E M D,k G S F,k F D A,k G G D,k D J O,k J B J,k F D E,k G R S,k E O M,k E R I,k B S K,k A D E,k E K K,k G J D,k B O R,k I T S,k F J D,k G E A,k B O L,k B O Q,k A B O,k A B S,k F B M,k F B R,k D B E,k E I L,k F O E,k I A E,k D E E]),
  ([P J K M,P D G I,N A B F,N F G I,N B D L,N B D Q,N B E F,P G I L,N A D L,N M Q R],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k I M L,k A L D,k A R R,k D I R,k D S A,k B L J,k G S E,k B O F,k D R T,k D S M,k B F G,k B L K,k B J I,k D M L,k G S Q,k G S T,k G S L,k B I J,k B J K,k D S L,k A T Q,k F K I,k G S F,k E M B,k A T G,k D J O,k B O G,k F G Q,k A D E,k E K I,k E K K,k G E A,k G E B,k B O Q,k I R Q,k I R L]), ([P D G I,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k I M L,k I R E,k I S F,k I T E,k J B E,k J B K,k B D O,k B L J,k D O D,k D R T,k D S M,k D S O,k A L D,k A R R,k D I Q,k D I R,k B D M,k B L K,k B K Q,k A L B,k G S Q,k B J K,k G S I,k A O A,k D T T,k E E B,k E M D,k I Q E,k G S F,k D J S,k A M T,k A G A,k D D K,k E A I,k F G E,k F A M,k J B L,k A T E,k D L F,k D M A,k D M B,k G S J,k I D D,k D J A,k E L B,k F D D,k F L G,k A D E,k E K K,k G I S,k G J B,k B O Q,k E I J,k D B E,k I R T,k B M R,k B M T,k G J S,k F I E]),
  ([P A B D],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I M L,k I S F,k I T E,k J B E,k J B M,k B D O,k B L J,k D O D,k D R T,k D S M,k D S O,k D I Q,k D I R,k A M B,k B T K,k F L D,k B D M,k B L K,k G S Q,k A M D,k A E K,k B R Q,k B A E,k B J K,k B K R,k A O A,k D T T,k G B D,k I Q E,k F L E,k G S F,k G S I,k A M T,k A F K,k D T G,k A D I,k A O Q,k D D K,k E A I,k B Q I,k B S A,k A F M,k A J M,k F L K,k A L O,k J A A,k G G L,k G R M,k D R S,k D S J,k F K G,k F R O,k D M A,k D L F,k G S J,k I D B,k B Q G,k E O G]), ([P G I L,P L Q R,N F J M,P K M Q,N I K M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k I M L,k J B O,k B D O,k B A G,k B L J,k A A L,k D S O,k B M B,k B D M,k B L K,k E G S,k E I B,k F L D,k B K R,k D I Q,k D J A,k G S I,k E B S,k E F J,k E K T,k D J S,k A A T,k B M J,k I B L,k B O J,k D M B,k F I I,k F T B,k E G D]),
  ([N E G J,N G J M,P K M O,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I M L,k J B O,k A Q E,k B Q Q,k D G O,k D G J,k D J G,k G R Q,k B L J,k A A L,k D I O,k D S O,k B M B,k B M I,k E T S,k D G L,k B L K,k E G T,k E F Q,k G O D,k A R O,k B K R,k G Q M,k F R A,k G M D,k G O I,k G S I,k D G R,k B Q E,k F M B,k I B F,k I B Q,k B Q M,k E D O,k E T Q,k G Q L,k E F O,k F T Q]), ([P F G M,P L M O,N I K M],[k A A A,k A A B,k A A J,k A A K,k A A M,k I M L,k J B O,k B D O,k A A L,k D S O,k A A R,k B M B,k B M E,k B D M,k G D F,k F O A,k E J D,k E G A,k B M T,k F I E])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I M L,k J B O,k G R O,k B L J,k G S D,k A A L,k A T E,k D L F,k D L G,k D S O,k B M B,k B M D,k B L K,k B I R,k I B I,k B K R,k B F E,k G S J,k J B Q,k J B S,k D J F,k G O I,k E G T,k B R B,k E T T,k E F Q,k F L F,k D J M,k E I R,k G Q M,k J B R,k I B L,k G O E,k D M B]), ([N M Q R,N G I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k I M L,k J B O,k J B T,k D S A,k D J G,k B L J,k D O K,k A A L,k D S M,k B M B,k B M G,k G S E,k B F G,k B L K,k E K K,k G M M,k B J K,k I Q O,k G O G,k G S F,k B R A,k D J O,k E T T,k F L F,k E F Q]),
  ([P D I J,N G K O,P F G I,P M Q R],[k A A A,k A A B,k A A E,k A A J,k A A M,k J B O,k I R B,k E F Q,k A A L,k B M B,k D Q K,k E T T,k E I D,k B R A]), ([N G I L],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I M L,k J B O,k J B T,k J D A,k D J G,k B L J,k A A L,k D I O,k D S M,k B M B,k B M I,k B L K,k A R O,k B J K,k F R A,k G O G,k G S F,k J D B,k B M L,k F L F,k D J O,k G M M,k G O D,k E F S,k D L M,k I B J]),
  ([P I L M,P B D I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I M L,k J B O,k J D D,k A E L,k B L J,k B F G,k D S M,k B M B,k B M D,k E G I,k B L K,k D S A,k F L D,k E I K,k B J K,k A F D,k E F K,k E L E,k A O O,k G S F,k F J K,k B M J,k I B J,k D G M,k E G E,k D L M,k F T L]), ([P M Q R],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k I M L,k J B O,k J B T,k J D D,k B L J,k A A L,k D I O,k D R T,k D S M,k B M B,k B M I,k B A G,k B L K,k E G S,k F L D,k E I B,k A R O,k B I J,k B J K,k D I R,k I S E,k F R A,k G S F,k G S Q,k B M L,k D J O,k A G A,k J D E,k E G D,k G R S,k A M R,k E G Q,k F O K,k B M J,k E F L,k F J L,k I A E,k D J J]),
  ([P B D L],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k I M L,k J B O,k J B T,k J D D,k J D F,k B L J,k A A L,k D I O,k D R T,k D S M,k B M B,k B M I,k B D R,k G S E,k B A G,k D S A,k B L K,k E G S,k E I I,k F L D,k B J I,k D M L,k E I B,k B F G,k B J K,k D I R,k D S L,k G S F,k G S L,k G S Q,k A T G,k D J O,k E G B,k F O B,k F O D,k F O K,k D M B,k B Q L,k B M J,k F A D,k F A K,k E F L,k F B L,k I A A,k E B F,k G A F,k F K L]), ([],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k I M L,k J B O,k J B T,k J D D,k J D F,k J D G,k B L J,k D R T,k D S M,k A A R,k B M B,k B M D,k G S E,k B A G,k D S A,k F B I,k B L K,k E I I,k F L D,k B J I,k D M L,k F B J,k B F G,k B R G,k F B D,k B J K,k A L D,k D S L,k G S L,k G S F,k E M B,k A T G,k B R I,k B Q L,k E I R,k G D B,k B M S,k F B G,k F I A,k B Q O])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.leaf rs7)))) (.node (.node (.node (.leaf rs8) (.leaf rs9)) (.node (.leaf rs10) (.leaf rs11))) (.node (.node (.leaf rs12) (.leaf rs13)) (.node (.leaf rs14) (.leaf rs15))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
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
  have he9 : EvalCl fn [N I L Q,N E F G] := by by_contra hne; exact p8 ⟨(by cases hv : fn 6 9 12 <;> first | rfl | exact absurd ⟨N I L Q, by simp, hv⟩ hne), (by cases hv : fn 3 4 5 <;> first | rfl | exact absurd ⟨N E F G, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [P I L Q] := ⟨P I L Q, List.Mem.head _, p9⟩
  have he11 : EvalCl fn [N E F J] := ⟨N E F J, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 3 4 7 <;> first | rfl | exact absurd hv p10⟩
  have he12 : EvalCl fn [P F J K] := ⟨P F J K, List.Mem.head _, p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2.main
