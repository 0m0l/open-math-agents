import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1988 original clauses, 383
learned clauses, 12239 unit-propagation hints, max 88 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [N F J K], [N D E F,N O Q R], [N D E F], [P O Q R], [N I L O]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D F, .m1T A B D G, .m3T A B D G, .m1T A B D J, .m1F A B E F, .m3F A B E F, .m3F A B E Q, .m3F A B F K,
  .m3F A B J K, .m3F A B J M, .m3F A B J Q, .m3F A B M O, .m3F A B M Q, .m2F A D E F, .m3F A D E F, .m1T A D E G,
  .m3T A D E G, .m3T A D F G, .m1F A D G J, .m3F A F M Q, .m3T A G I L, .m3F A K M O, .m3F A K M Q, .m3F A M O Q,
  .m2F B D E F, .m3F B D E F, .m1F B D E G, .m3F B D E G, .m1F B D E J, .m3F B D G M, .m1F B D I J, .m3F B D J M
]
private def sp1 : List (OrigSpec) := [
  .m1F B D K M, .m1F B E F K, .m1F B E F M, .m1F B E F Q, .m3F B E F Q, .m3F B E G I, .m2F B F G J, .m3F B F G J,
  .m3T B F G M, .m3F B F I M, .m3F B F I Q, .m2F B F J K, .m3F B F J K, .m1F B F J M, .m1T B F J M, .m3F B F J M,
  .m3T B F J M, .m3F B F J Q, .m1T B F K M, .m3F B F K M, .m3T B F K M, .m1F B F K Q, .m2F B F M O, .m3F B F M O,
  .m1T B F M Q, .m3F B F M Q, .m3F B F O Q, .m3F B K M O, .m3F B K M Q, .m3F B K O Q, .m3F B M O Q, .m3F D E F M
]
private def sp2 : List (OrigSpec) := [
  .m1F D E F Q, .m3F D E F Q, .m1F D E G I, .m2F D E G I, .m2T D E G I, .m3F D E G I, .m3T D E G I, .m1F D E G J,
  .m3T D E G J, .m1T D E G L, .m2T D E G L, .m3T D E G L, .m1F D E I J, .m3F D E I J, .m1T D E I L, .m2T D E I L,
  .m3T D E I L, .m2F D E J K, .m2T D E J L, .m3T D E J M, .m2F D E J Q, .m1F D E L M, .m2F D F G I, .m1F D F I J,
  .m3F D F K Q, .m3F D F Q R, .m1F D G I J, .m1F D G I L, .m2T D G I L, .m3F D G I L, .m3T D G I L, .m1F D G J L
]
private def sp3 : List (OrigSpec) := [
  .m2T D G J L, .m3T D G J L, .m1T D G J M, .m3T D G J M, .m2T D G K L, .m3T D G K L, .m3F D G L M, .m1F D I J L,
  .m2T D I J L, .m1F D I K M, .m3T D I M O, .m2T D J K L, .m3F D J K Q, .m1F D J L M, .m2F E F G I, .m2T E F G L,
  .m2T E F I M, .m1T E F I Q, .m2F E F J K, .m3F E F J K, .m3T E F J M, .m2F E F J Q, .m3F E F K M, .m3T E F K M,
  .m3F E F K O, .m3F E F K Q, .m2T E F M O, .m3T E F M O, .m1F E F M Q, .m3F E F M Q, .m3T E F M Q, .m3F E F O Q
]
private def sp4 : List (OrigSpec) := [
  .m1F E G I J, .m1T E G I J, .m3F E G I J, .m1F E G I K, .m2F E G I K, .m3F E G I K, .m1F E G I L, .m1T E G I L,
  .m2T E G I L, .m3T E G I L, .m1F E G I M, .m3F E G I M, .m1F E G J L, .m1T E G J L, .m2F E G J M, .m3T E G J M,
  .m3T E G K L, .m1F E G K M, .m2F E G K Q, .m1F E G L M, .m3T E I J K, .m1F E I J L, .m1T E I K O, .m2F E I L M,
  .m2F E I L O, .m1T E I M O, .m2F E I M O, .m3T E I O Q, .m1F E J K M, .m3T E J K M, .m2F E J K Q, .m3F E J L M
]
private def sp5 : List (OrigSpec) := [
  .m2F E J M Q, .m3F E J M Q, .m2F E K L M, .m1T E L M O, .m3T E L M O, .m1F F G I J, .m3F F G I J, .m1F F G I K,
  .m3F F G I K, .m1F F G I M, .m3F F G I M, .m3F F G I O, .m2T F G J K, .m1F F G J M, .m1F F G J Q, .m1F F G K M,
  .m3F F G K Q, .m1F F G L M, .m1F F G M O, .m1F F G M Q, .m2T F I J K, .m2T F I J L, .m1F F I J M, .m2T F I J M,
  .m1F F I J O, .m1F F I J Q, .m2F F I K M, .m3F F I K M, .m1F F I K O, .m1F F I M O, .m2T F I M O, .m3T F I M O
]
private def sp6 : List (OrigSpec) := [
  .m3F F I M R, .m1F F J K M, .m2F F J K M, .m3F F J K M, .m1F F J K O, .m2F F J K O, .m3F F J K O, .m1F F J K Q,
  .m2F F J K Q, .m3F F J K Q, .m2F F J K R, .m3F F J K R, .m1F F J K S, .m2F F J K S, .m3F F J K S, .m2F F J K T,
  .m3F F J K T, .m1F F J L M, .m3F F J L M, .m2F F J L Q, .m1F F J M O, .m2F F J M O, .m2T F J M O, .m3T F J M O,
  .m1F F J M Q, .m2F F J M Q, .m1F F J M R, .m1F F J M S, .m2F F J M S, .m2F F J M T, .m1F F J O Q, .m2F F J O Q
]
private def sp7 : List (OrigSpec) := [
  .m2F F J O R, .m3F F J O R, .m2F F J Q R, .m2F F J Q S, .m2F F J R S, .m1F F K M O, .m3F F K M O, .m1F F K M Q,
  .m2F F K M Q, .m3F F K M Q, .m1F F K M R, .m3T F K M R, .m3F F K O Q, .m1F F K O R, .m2F F K O R, .m3F F K O R,
  .m2F F K Q R, .m2T F K Q R, .m3F F K Q R, .m1F F L M O, .m1F F M O Q, .m2F F M O Q, .m3F F M O Q, .m1F F M O R,
  .m2F F M O R, .m3F F M O R, .m3F F M O S, .m2F F M Q R, .m2T F M Q R, .m3T F M Q R, .m2F F M Q S, .m3F F M Q S
]
private def sp8 : List (OrigSpec) := [
  .m2F F M Q T, .m3F F M Q T, .m2T F O Q T, .m3T F O R T, .m2F F Q R S, .m3F F Q R S, .m3F F Q S T, .m2T G I J K,
  .m3T G I J K, .m1F G I J L, .m2T G I J L, .m2F G I J M, .m2T G I J M, .m3F G I J M, .m3T G I J M, .m1F G I J O,
  .m3F G I J O, .m2F G I J Q, .m3F G I J Q, .m2T G I K L, .m1T G I K M, .m2F G I K M, .m3T G I K M, .m1T G I K O,
  .m2F G I K Q, .m2F G I L M, .m2F G I L O, .m3F G I L O, .m2F G I L Q, .m1T G I M O, .m3T G I M O, .m3T G I M Q
]
private def sp9 : List (OrigSpec) := [
  .m2T G J K L, .m3T G J K L, .m1F G J K M, .m1T G J K M, .m2F G J K M, .m2T G J K M, .m3F G J K M, .m1F G J K O,
  .m2F G J K Q, .m3F G J K Q, .m2F G J K T, .m3F G J K T, .m1F G J L M, .m3F G J L O, .m2F G J M O, .m1F G K L M,
  .m2F G K L M, .m1T G K L O, .m2F G K L R, .m3F G K L R, .m3F G K O Q, .m3F G K O R, .m1T G L M O, .m3T G L M O,
  .m3T G L O R, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m3T I J K M, .m1T I J K O, .m3T I J K O, .m1T I J K Q
]
private def sp10 : List (OrigSpec) := [
  .m2F I J K Q, .m2T I J K Q, .m3T I J K Q, .m2T I J L O, .m1T I J L Q, .m1T I J M O, .m2F I J M O, .m2T I J M O,
  .m3T I J M O, .m2T I J O Q, .m1F I K L O, .m1T I K M O, .m2T I K M O, .m3T I K M O, .m2T I K M R, .m3F I K M R,
  .m2T I K O Q, .m2T I K O R, .m2T I K O S, .m3T I K O S, .m2T I K Q R, .m3T I K Q R, .m2T I K Q S, .m1T I L M O,
  .m3T I L M O, .m1F I L O Q, .m2F I M O Q, .m3F I M O Q, .m2F I M O R, .m3F I M O R, .m2F I M O S, .m3F I M O S
]
private def sp11 : List (OrigSpec) := [
  .m2T I M Q R, .m2T I M R S, .m3T I M R S, .m2T I O Q R, .m3T I O Q R, .m3T J K L M, .m1T J K L Q, .m3T J K L Q,
  .m1T J K L R, .m1F J K M O, .m1T J K M O, .m2F J K M O, .m2T J K M O, .m3F J K M O, .m1F J K M Q, .m1T J K M Q,
  .m2F J K M Q, .m2T J K M Q, .m3F J K M Q, .m3T J K M Q, .m1F J K M R, .m3F J K M R, .m3T J K M R, .m3T J K M S,
  .m2F J K M T, .m3F J K M T, .m1F J K O Q, .m2F J K O Q, .m3F J K O Q, .m1F J K O R, .m2F J K Q R, .m3F J K Q R
]
private def sp12 : List (OrigSpec) := [
  .m2F J K Q T, .m3F J K Q T, .m2F J K S T, .m1F J M O Q, .m2F J M O Q, .m3F J M O Q, .m2F J M O R, .m3F J M O R,
  .m3F J M Q R, .m2F K L M Q, .m2F K L O R, .m2F K M O Q, .m3F K M O Q, .m2F K M O R, .m2T K M O R, .m3F K M O R,
  .m3T K M O R, .m1T K M O S, .m2F K M O S, .m3T K M O S, .m2F K M Q R, .m2T K M Q R, .m3T K M Q R, .m2F K M Q S,
  .m2F K M R S, .m2T K M R S, .m2F K M S T, .m2T K O Q R, .m3T K O Q R, .m2F K O Q S, .m2F K O R S, .m2T K O R S
]
private def sp13 : List (OrigSpec) := [
  .m2F K O R T, .m2T K O R T, .m2F K O S T, .m3F K O S T, .m1T K Q R S, .m2T K Q R S, .m2F K Q S T, .m2T K Q S T,
  .m1T L M O Q, .m1T L M O R, .m2T L M O R, .m3T L M O R, .m3T L O Q R, .m2F L O R S, .m2T L O R S, .m3F L O R S,
  .m3F L O R T, .m1F M O Q R, .m1T M O Q R, .m2T M O Q R, .m3T M O Q R, .m1F M O Q S, .m3T M O Q S, .m2F M O Q T,
  .m3F M O Q T, .m1F M O R S, .m3F M O R S, .m3T M O R S, .m2F M O R T, .m3F M O R T, .m2F M O S T, .m3F M O S T
]
private def sp14 : List (OrigSpec) := [
  .m2F M Q R S, .m2T M Q R S, .m3F M Q R S, .m2F M Q S T, .m2T M Q S T, .m2F O Q R S, .m2T O Q R S, .m3T O Q R S,
  .m1T O Q R T, .m3T O Q R T, .m2F O Q S T, .m2T O Q S T, .m3F O Q S T, .m3T O Q S T, .m1F O R S T, .m1T O R S T,
  .m2F O R S T, .m2T O R S T, .m3F O R S T, .m3T O R S T, .m1F Q R S T, .m2F Q R S T, .m3F Q R S T, .m3T Q R S T,
  .k5 A B D G I, .k5 A B D G K, .k5 A B D G L, .k5 A B D G M, .k5 A B D G O, .k5 A B D I K, .k5 A B D I L, .k5 A B D I M
]
private def sp15 : List (OrigSpec) := [
  .k5 A B D J L, .k5 A B D J M, .k5 A B D K L, .k5 A B E G I, .k5 A B E G L, .k5 A B E I L, .k5 A B E J L, .k5 A B F G M,
  .k5 A B F J L, .k5 A B F K M, .k5 A B F M O, .k5 A B G I L, .k5 A B G K L, .k5 A B J K L, .k5 A D E G I, .k5 A D E G L,
  .k5 A D E I L, .k5 A D E J L, .k5 A D E K L, .k5 A D G I L, .k5 A D G I M, .k5 A D G I R, .k5 A D G J R, .k5 A D G L O,
  .k5 A D G L R, .k5 A D I K L, .k5 A D J K L, .k5 A E F K M, .k5 A E F M O, .k5 A E G I L, .k5 A E G J L, .k5 A E J K L
]
private def sp16 : List (OrigSpec) := [
  .k5 A G I K L, .k5 A G I K M, .k5 A G I K Q, .k5 A G I L S, .k5 A G I O R, .k5 A G J K L, .k5 A G L M O, .k5 A G L O R,
  .k5 A G L O S, .k5 A I J K L, .k5 B D F J M, .k5 B E F J M, .k5 B E G I L, .k5 B E I O R, .k5 B E J K L, .k5 B F J M O,
  .k5 B F J M Q, .k5 B F J O R, .k5 B F M O S, .k5 B F M Q R, .k5 B F M R S, .k5 B G I K L, .k5 B G M O S, .k5 B I J K L,
  .k5 B J M O R, .k5 B K M O R, .k5 D E G I J, .k5 D E G I K, .k5 D E G I L, .k5 D E G I M, .k5 D E G I O, .k5 D E G I R
]
private def sp17 : List (OrigSpec) := [
  .k5 D E G I T, .k5 D E G J L, .k5 D E G J M, .k5 D E G J O, .k5 D E G K L, .k5 D E G K O, .k5 D E G K Q, .k5 D E G M O,
  .k5 D E G Q R, .k5 D E I J K, .k5 D E I K L, .k5 D E I L R, .k5 D E I M O, .k5 D E I M R, .k5 D E I O R, .k5 D E J K L,
  .k5 D E K Q R, .k5 D E L M O, .k5 D E M O R, .k5 D F G M R, .k5 D F I M O, .k5 D F I M R, .k5 D F I O R, .k5 D F I Q R,
  .k5 D F J M O, .k5 D F J M Q, .k5 D F Q R S, .k5 D G I J K, .k5 D G I K L, .k5 D G I K M, .k5 D G I K Q, .k5 D G I M O
]
private def sp18 : List (OrigSpec) := [
  .k5 D G I M Q, .k5 D G I M R, .k5 D G I O R, .k5 D G I O S, .k5 D G I Q R, .k5 D G I Q S, .k5 D G I R S, .k5 D G J K L,
  .k5 D G J M O, .k5 D G J M R, .k5 D G J O R, .k5 D G K O R, .k5 D G K R S, .k5 D G L M O, .k5 D G L O R, .k5 D G L O S,
  .k5 D G L R S, .k5 D G M O R, .k5 D G M O S, .k5 D I J K L, .k5 D I J K M, .k5 D I J K O, .k5 D I K M O, .k5 D I K O S,
  .k5 D I K R S, .k5 D I L R S, .k5 D I M O R, .k5 D I M O S, .k5 D I M Q R, .k5 D I M R S, .k5 D I O Q R, .k5 D I O R S
]
private def sp19 : List (OrigSpec) := [
  .k5 D J K M O, .k5 D J K O R, .k5 D J K O S, .k5 D J K R S, .k5 D J M R S, .k5 D K M O R, .k5 D K M O S, .k5 D K O Q R,
  .k5 D L M O R, .k5 E F I M O, .k5 E F I M Q, .k5 E F I O R, .k5 E F J M O, .k5 E F J M Q, .k5 E F J Q R, .k5 E F K M O,
  .k5 E F K M Q, .k5 E F K M R, .k5 E F K O R, .k5 E F K S T, .k5 E F L M O, .k5 E F M O R, .k5 E F M O S, .k5 E F M O T,
  .k5 E F M Q R, .k5 E F M R S, .k5 E F M S T, .k5 E F O Q R, .k5 E F O R S, .k5 E F Q R S, .k5 E F Q R T, .k5 E F Q S T
]
private def sp20 : List (OrigSpec) := [
  .k5 E G I J K, .k5 E G I J M, .k5 E G I K L, .k5 E G I K M, .k5 E G I K Q, .k5 E G I M O, .k5 E G I M Q, .k5 E G I M R,
  .k5 E G I O Q, .k5 E G I O R, .k5 E G I Q R, .k5 E G I R S, .k5 E G J K L, .k5 E G J K O, .k5 E G J M O, .k5 E G J M Q,
  .k5 E G J M R, .k5 E G J O R, .k5 E G L M O, .k5 E G L O R, .k5 E G L O S, .k5 E G L Q R, .k5 E G M O R, .k5 E G M O S,
  .k5 E G O Q R, .k5 E I J K L, .k5 E I J K M, .k5 E I J K O, .k5 E I K R S, .k5 E I M O R, .k5 E I M Q R, .k5 E I M R S
]
private def sp21 : List (OrigSpec) := [
  .k5 E I O Q R, .k5 E J K M O, .k5 E J K M R, .k5 E J K O R, .k5 E J K O S, .k5 E J K R S, .k5 E J M O R, .k5 E J M O S,
  .k5 E J M R S, .k5 E K M O R, .k5 E K M Q R, .k5 E L M O R, .k5 E L M Q R, .k5 E L O Q R, .k5 E L O R S, .k5 E L O S T,
  .k5 F I J K L, .k5 F I J K M, .k5 F I J K O, .k5 F I J K Q, .k5 F I M O R, .k5 F J M O R, .k5 F K M Q R, .k5 F K M Q S,
  .k5 F M O R S, .k5 F Q R S T, .k5 G I J K L, .k5 G I J K M, .k5 G I J K O, .k5 G I J K Q, .k5 G I K M O, .k5 G I K O R
]
private def sp22 : List (OrigSpec) := [
  .k5 G I K O S, .k5 G I K Q R, .k5 G I K Q S, .k5 G I K R S, .k5 G I L R S, .k5 G I M O R, .k5 G I M O S, .k5 G I M O T,
  .k5 G I M Q R, .k5 G I M R S, .k5 G I O Q R, .k5 G I O R S, .k5 G I O R T, .k5 G J K M O, .k5 G J K M Q, .k5 G J K M R,
  .k5 G J K M S, .k5 G J K O R, .k5 G J K O S, .k5 G J K R S, .k5 G J M O R, .k5 G J M O S, .k5 G J M O T, .k5 G J M Q R,
  .k5 G J M R S, .k5 G J O Q R, .k5 G J O R S, .k5 G J Q R S, .k5 G J Q S T, .k5 G K M O R, .k5 G K M O S, .k5 G K M Q R
]
private def sp23 : List (OrigSpec) := [
  .k5 G K O Q R, .k5 G K O R S, .k5 G L M O R, .k5 G L M O S, .k5 G L M O T, .k5 G L M Q R, .k5 G L M Q S, .k5 G L M R S,
  .k5 G L O Q R, .k5 G L O R S, .k5 G L O R T, .k5 G L O S T, .k5 G L R S T, .k5 G M Q S T, .k5 G O Q R T, .k5 G O R S T,
  .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R,
  .k5 I J K M S, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K O T, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K Q T
]
private def sp24 : List (OrigSpec) := [
  .k5 I J K R S, .k5 I J K R T, .k5 I J K S T, .k5 I J L M O, .k5 I J L O R, .k5 I J L R S, .k5 I J L R T, .k5 I J M O R,
  .k5 I J M O S, .k5 I J M O T, .k5 I J M Q R, .k5 I J M R S, .k5 I J M S T, .k5 I J O Q R, .k5 I J O R S, .k5 I J O R T,
  .k5 I J O S T, .k5 I J Q R S, .k5 I J Q S T, .k5 I J R S T, .k5 I K M O R, .k5 I K M O S, .k5 I K M Q R, .k5 I K M Q S,
  .k5 I K M R S, .k5 I K M S T, .k5 I K O Q R, .k5 I K O R S, .k5 I K O S T, .k5 I K Q R S, .k5 I K Q S T, .k5 I K R S T
]
private def sp25 : List (OrigSpec) := [
  .k5 I L R S T, .k5 I M O Q R, .k5 I M Q R S, .k5 I M Q R T, .k5 I O Q R T, .k5 I O R S T, .k5 I Q R S T, .k5 J K M Q R,
  .k5 J K M R S, .k5 J K O R S, .k5 J K Q S T, .k5 J L R S T, .k5 J M O Q R, .k5 J M O Q T, .k5 J M O R S, .k5 J M O R T,
  .k5 J M Q R S, .k5 J Q R S T, .k5 K M O Q R, .k5 K M O Q T, .k5 K M O R T, .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T,
  .k5 K M R S T, .k5 K O Q R S, .k5 K O Q R T, .k5 K O R S T, .k5 K Q R S T, .k5 L M O Q R, .k5 L M O R S, .k5 L M O R T
]
private def sp26 : List (OrigSpec) := [
  .k5 L M O S T, .k5 L M Q R S, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 M O Q R S,
  .k5 M O R S T, .k5 O Q R S T, .k6 A B D E F M, .k6 A B D E F Q, .k6 A B E F K Q, .k6 A B E F Q R, .k6 A B E F Q T, .k6 A B E F R S,
  .k6 A B E F S T, .k6 A B E J K Q, .k6 A B F J K M, .k6 A B F J K Q, .k6 A B F J K R, .k6 A B F J K S, .k6 A B F J K T, .k6 A B F J M O,
  .k6 A B F K M Q, .k6 A B F K M S, .k6 A B F K M T, .k6 A B F K O R, .k6 A B F K Q R, .k6 A B F K Q T, .k6 A B F K S T, .k6 A B F M O Q
]
private def sp27 : List (OrigSpec) := [
  .k6 A B F M Q R, .k6 A B F M Q S, .k6 A B F M Q T, .k6 A B F M S T, .k6 A B F O R S, .k6 A B F O R T, .k6 A B F Q R S, .k6 A B F Q R T,
  .k6 A B F Q S T, .k6 A B F R S T, .k6 A B G J K Q, .k6 A B K M O Q, .k6 A B K O R S, .k6 A B K Q R S, .k6 A B M O R S, .k6 A B M Q R S,
  .k6 A B M Q S T, .k6 A B O R S T, .k6 A B Q R S T, .k6 A D E F I J, .k6 A D E F K Q, .k6 A D E F K T, .k6 A D E F M O, .k6 A D E F M Q,
  .k6 A D E F M R, .k6 A D E F M T, .k6 A D E F O Q, .k6 A D E F Q T, .k6 A D E F R S, .k6 A D E F R T, .k6 A D E F S T, .k6 A D E G J K
]
private def sp28 : List (OrigSpec) := [
  .k6 A D E G J M, .k6 A D E G K T, .k6 A D E J K M, .k6 A D E J K Q, .k6 A D F Q S T, .k6 A D J M O Q, .k6 A D J M Q S, .k6 A E F M Q T,
  .k6 A E F Q S T, .k6 A E J K Q T, .k6 A F J M O Q, .k6 A F J M Q R, .k6 A F J Q R S, .k6 A F K Q R S, .k6 A F M O Q S, .k6 A F M O R S,
  .k6 A F M Q R S, .k6 A F Q R S T, .k6 A G I J S T, .k6 A I J M O Q, .k6 A K M O R S, .k6 A K O R S T, .k6 A K Q R S T, .k6 A M Q R S T,
  .k6 B D E F I J, .k6 B D E F J K, .k6 B D E F K M, .k6 B D E F K O, .k6 B D E F K Q, .k6 B D E F K S, .k6 B D E F K T, .k6 B D E F L Q
]
private def sp29 : List (OrigSpec) := [
  .k6 B D E F M O, .k6 B D E F M Q, .k6 B D E F M R, .k6 B D E F M S, .k6 B D E F M T, .k6 B D E F O Q, .k6 B D E F O T, .k6 B D E F Q R,
  .k6 B D E F Q S, .k6 B D E F Q T, .k6 B D E F R S, .k6 B D E F R T, .k6 B D E F S T, .k6 B D E G I J, .k6 B D E G I K, .k6 B D E G I M,
  .k6 B D E G I O, .k6 B D E G J K, .k6 B D E G J M, .k6 B D E G J Q, .k6 B D E G K M, .k6 B D E G K Q, .k6 B D E G L M, .k6 B D E G L O,
  .k6 B D E G O Q, .k6 B D E I J M, .k6 B D E I J Q, .k6 B D E I K M, .k6 B D E I K Q, .k6 B D E J K M, .k6 B D E J K O, .k6 B D E J K Q
]
private def sp30 : List (OrigSpec) := [
  .k6 B D E J M Q, .k6 B D E J O Q, .k6 B D E L O Q, .k6 B D E M O Q, .k6 B D E M S T, .k6 B D E Q R S, .k6 B D E Q R T, .k6 B D F G I J,
  .k6 B D F J K M, .k6 B D F J K O, .k6 B D F J K Q, .k6 B D F J K S, .k6 B D F J K T, .k6 B D F K M T, .k6 B D F K Q T, .k6 B D F M O Q,
  .k6 B D F M O R, .k6 B D F O R S, .k6 B D F Q R T, .k6 B D F Q S T, .k6 B D F R S T, .k6 B D G I J M, .k6 B D G I J O, .k6 B D G I J Q,
  .k6 B D G I J T, .k6 B D G I K M, .k6 B D G I K O, .k6 B D G I L O, .k6 B D G I O Q, .k6 B D G J K M, .k6 B D G J K Q, .k6 B D G J M Q
]
private def sp31 : List (OrigSpec) := [
  .k6 B D G J M T, .k6 B D G J O Q, .k6 B D G M Q S, .k6 B D I K M Q, .k6 B D I M O Q, .k6 B D J K O Q, .k6 B D J K Q R, .k6 B D J K Q T,
  .k6 B D J K R S, .k6 B D J M O Q, .k6 B D J Q R S, .k6 B D J Q S T, .k6 B D M O R S, .k6 B D M O R T, .k6 B D Q R S T, .k6 B E G I J M,
  .k6 B E G I J Q, .k6 B E G I K M, .k6 B E G J K M, .k6 B E G J K Q, .k6 B E G J K S, .k6 B E I M O Q, .k6 B E I M Q S, .k6 B E I M R S,
  .k6 B E J K O Q, .k6 B E J K Q T, .k6 B E K O R S, .k6 B E M O R S, .k6 B E M O R T, .k6 B E Q R S T, .k6 B F G I J M, .k6 B F G I J Q
]
private def sp32 : List (OrigSpec) := [
  .k6 B F G I K M, .k6 B F G I K O, .k6 B F G I K Q, .k6 B F G J K M, .k6 B F G J K Q, .k6 B F G M O Q, .k6 B F I M O Q, .k6 B F I M Q S,
  .k6 B F I M R S, .k6 B F J K M O, .k6 B F J K M Q, .k6 B F J K M R, .k6 B F J K M S, .k6 B F J K M T, .k6 B F J K O Q, .k6 B F J K O R,
  .k6 B F J K Q R, .k6 B F J K Q S, .k6 B F J K Q T, .k6 B F J K R S, .k6 B F J K S T, .k6 B F J M O Q, .k6 B F J M O R, .k6 B F J M Q R,
  .k6 B F J M Q S, .k6 B F J M Q T, .k6 B F J M S T, .k6 B F J O Q S, .k6 B F J O R S, .k6 B F J O R T, .k6 B F J Q R S, .k6 B F J Q R T
]
private def sp33 : List (OrigSpec) := [
  .k6 B F J Q S T, .k6 B F K M O Q, .k6 B F K M O R, .k6 B F K O Q T, .k6 B F K O R S, .k6 B F K Q R S, .k6 B F K R S T, .k6 B F M O Q S,
  .k6 B F M O Q T, .k6 B F M O R S, .k6 B F M O R T, .k6 B F M O S T, .k6 B F M Q R S, .k6 B F M Q S T, .k6 B F M R S T, .k6 B F O R S T,
  .k6 B F Q R S T, .k6 B G I M O Q, .k6 B G K M O Q, .k6 B J K M O Q, .k6 B J M O R S, .k6 B J M O R T, .k6 B J M Q R S, .k6 B K M O Q T,
  .k6 B K M O R S, .k6 B K M O R T, .k6 B K O R S T, .k6 B K Q R S T, .k6 B M O R S T, .k6 B M Q R S T, .k6 D F Q R S T, .k6 D G I L O Q
]
private def sp34 : List (OrigSpec) := [
  .k6 D G I L O R, .k6 D G L O R T, .k6 D G L O S T, .k6 D J M O R S, .k6 E F M O S T, .k6 E F Q R S T, .k6 E G I J M T, .k6 E G I J Q T,
  .k6 E G I K M S, .k6 E G I K M T, .k6 E G I K O Q, .k6 E G I K Q R, .k6 E G I K Q T, .k6 E G I K R S, .k6 E G I K S T, .k6 E G I M O Q,
  .k6 E G I O Q T, .k6 E G J K O Q, .k6 E G J K Q T, .k6 E G J M O Q, .k6 E K O R S T, .k6 E M O R S T, .k6 E M Q R S T, .k6 F G I J M Q,
  .k6 F G I J O Q, .k6 F G I J Q R, .k6 F G I J Q T, .k6 F G I K M O, .k6 F G I K M Q, .k6 F G I K M R, .k6 F G I K M T, .k6 F G I K O Q
]
private def sp35 : List (OrigSpec) := [
  .k6 F G I K O R, .k6 F G I K Q R, .k6 F G I K Q S, .k6 F G I K Q T, .k6 F G I K R S, .k6 F G I K R T, .k6 F G I L O Q, .k6 F G I L O R,
  .k6 F G I L O S, .k6 F G I M O Q, .k6 F G I M O R, .k6 F G I O Q T, .k6 F G J K M Q, .k6 F G J K M S, .k6 F G J K M T, .k6 F G J K O Q,
  .k6 F G J K Q R, .k6 F G J K Q S, .k6 F G J K Q T, .k6 F G J K S T, .k6 F G J L R S, .k6 F G J M O Q, .k6 F G J M Q R, .k6 F G J M Q S,
  .k6 F G J M Q T, .k6 F G J M S T, .k6 F G J O R S, .k6 F G J O R T, .k6 F G J Q R S, .k6 F G J Q R T, .k6 F G J Q S T, .k6 F G K M O Q
]
private def sp36 : List (OrigSpec) := [
  .k6 F G K O R S, .k6 F G K O R T, .k6 F G K O S T, .k6 F G K Q R S, .k6 F G K R S T, .k6 F G M O Q S, .k6 F G M O Q T, .k6 F G M O R S,
  .k6 F G M O R T, .k6 F G M O S T, .k6 F G M Q R S, .k6 F G O R S T, .k6 F G Q R S T, .k6 F I K M O Q, .k6 F I K M Q T, .k6 F I K M R S,
  .k6 F I K M R T, .k6 F I K R S T, .k6 F I M O R S, .k6 F I M O S T, .k6 F I O R S T, .k6 F I Q R S T, .k6 F J K M O Q, .k6 F J K M O R,
  .k6 F J K M Q R, .k6 F J K M Q S, .k6 F J K M Q T, .k6 F J K M R S, .k6 F J K M R T, .k6 F J K M S T, .k6 F J K O Q S, .k6 F J K O Q T
]
private def sp37 : List (OrigSpec) := [
  .k6 F J K O R S, .k6 F J K O R T, .k6 F J K O S T, .k6 F J K Q R S, .k6 F J K Q R T, .k6 F J K Q S T, .k6 F J K R S T, .k6 F J M O Q S,
  .k6 F J M O Q T, .k6 F J M O R S, .k6 F J M O R T, .k6 F J M O S T, .k6 F J M Q R S, .k6 F J M Q R T, .k6 F J M Q S T, .k6 F J M R S T,
  .k6 F J O R S T, .k6 F J Q R S T, .k6 F K M O Q S, .k6 F K M O Q T, .k6 F K M O R S, .k6 F K M O R T, .k6 F K M O S T, .k6 F K M R S T,
  .k6 F K O R S T, .k6 F K Q R S T, .k6 F M O Q S T, .k6 F M O R S T, .k6 F M Q R S T, .k6 G J Q R S T, .k6 I K O R S T, .k6 J K O R S T
]
private def sp38 : List (OrigSpec) := [
  .k6 J K Q R S T, .k6 J M O R S T, .k6 J M Q R S T, .k6 K L Q R S T, .k6 K M O R S T, .k6 K M Q R S T, .j44 A G B F D E, .j44 A I B F D E,
  .j44 A J B D G I, .j44 A J B E D G, .j44 A J B E D I, .j44 A J B E G I, .j44 A J B F D E, .j44 A J B F D G, .j44 A J B F D I, .j44 A J B F G I,
  .j44 A J B G D E, .j44 A J D E G I, .j44 A J D F E G, .j44 A J E F G I, .j35 A J B D E G, .j35 A J B D E I, .j35 A J F D E G, .j35 A J F D G I,
  .j35 A J F E G I, .j35 A K B D E F, .j35 A K B D E I, .j35 A K B D F J, .j35 A K F B E J, .j35 A K F B G J, .j44 A M B D I J, .j44 A M B E D G
]
private def sp39 : List (OrigSpec) := [
  .j44 A M B F D E, .j44 A M B F I J, .j44 A M B G D E, .j44 A M D E I J, .j44 A M D F E G, .j44 A M E J B G, .j35 A M B D E F, .j35 A M B D E J,
  .j35 A M B D F K, .j35 A M B D G L, .j35 A M B G I J, .j35 A M F B E G, .j35 A M F B E K, .j35 A M F B G K, .j35 A M F D E J, .j35 A M F D I J,
  .j35 A M F E G K, .j35 A M K B F J, .j35 A M K D E G, .j35 A O M G I J, .j44 A Q B D I J, .j35 A Q B D E F, .j35 A Q B D F K, .j35 A Q B G I J,
  .j35 A Q F B E G, .j35 A Q F B E J, .j35 A Q F B E K, .j35 A Q F B G K, .j35 A Q F D E J, .j35 A Q F D E K, .j35 A Q F D J K, .j35 A Q F D J M
]
private def sp40 : List (OrigSpec) := [
  .j35 A Q F E J M, .j35 A Q F F J K, .j35 A Q F G I J, .j35 A Q K B F J, .j35 A Q K B F M, .j44 B I E F D E, .j44 B J E G D I, .j35 B J F D E G,
  .j35 B J F D E I, .j35 B J F D G I, .j35 B J F E G I, .j35 B J F F G I, .j44 B K E F F J, .j35 B K F D E F, .j35 B K F D E G, .j35 B K F D E J,
  .j35 B K F D G J, .j35 B K F E G J, .j44 B L F J D E, .j44 B L F K D E, .j44 B L J K D E, .j44 B L J K D G, .j44 B M E G D I, .j44 B M E J D G,
  .j44 B M E J D I, .j44 B M E J D K, .j44 B M E J G I, .j44 B M E K D I, .j44 B M F J D E, .j44 B M F J D I, .j44 B M F K D I, .j44 B M F K E I
]
private def sp41 : List (OrigSpec) := [
  .j44 B M G J D I, .j44 B M G K D I, .j44 B M J K D I, .j35 B M D F J K, .j35 B M E F J K, .j35 B M E G I K, .j35 B M F D E F, .j35 B M F D E G,
  .j35 B M F D E I, .j35 B M F D E J, .j35 B M F D E K, .j35 B M F D E L, .j35 B M F D G I, .j35 B M F D G J, .j35 B M F D G K, .j35 B M F D G L,
  .j35 B M F D I J, .j35 B M F D I K, .j35 B M F D J K, .j35 B M F E G I, .j35 B M F E G K, .j35 B M F E J K, .j35 B M F F J K, .j35 B M F G I J,
  .j35 B M F G I K, .j35 B M F G J K, .j35 B M J D E I, .j35 B M J E G I, .j35 B M J F G I, .j35 B M J F J K, .j35 B M K D E F, .j35 B M K D E G
]
private def sp42 : List (OrigSpec) := [
  .j35 B M K D E I, .j35 B M K D E L, .j35 B M K D F I, .j35 B M K D G I, .j35 B M K D G J, .j35 B M K D G L, .j35 B M K E G I, .j35 B M K F G I,
  .j44 B O E J D I, .j44 B O E K D I, .j44 B O F J D I, .j44 B O F K D I, .j44 B O F M D I, .j44 B O F M D K, .j44 B O G K D I, .j35 B O F D E J,
  .j35 B O F D E L, .j35 B O F D G J, .j35 B O K D E G, .j35 B O K D E I, .j35 B O K D E L, .j35 B O K F G I, .j35 B O M D E F, .j35 B O M D E I,
  .j35 B O M D E L, .j35 B O M D G I, .j35 B O M D G L, .j35 B O M D J K, .j35 B O M F J K, .j44 B Q E F F J, .j35 B Q D D E F, .j35 B Q F D E F
]
private def sp43 : List (OrigSpec) := [
  .j35 B Q F D E G, .j35 B Q F D E J, .j35 B Q F D E K, .j35 B Q F D E M, .j35 B Q F D G J, .j35 B Q F D G L, .j35 B Q F D G M, .j35 B Q F D G O,
  .j35 B Q F D I J, .j35 B Q F D I K, .j35 B Q F D J K, .j35 B Q F D J M, .j35 B Q F D J O, .j35 B Q F D M O, .j35 B Q F E G K, .j35 B Q F E G M,
  .j35 B Q F E I M, .j35 B Q F E J K, .j35 B Q F E M O, .j35 B Q F F J K, .j35 B Q F F M O, .j35 B Q F G J K, .j35 B Q F G M O, .j35 B Q F J K M,
  .j35 B Q F J K O, .j35 B Q J F J K, .j35 B Q K D E F, .j35 B Q K D F M, .j35 B Q K D G L, .j35 B Q K D I M, .j35 B Q K D J M, .j35 B Q K E I M
]
private def sp44 : List (OrigSpec) := [
  .j35 B Q K E I O, .j35 B Q K F I M, .j35 B Q K F I O, .j35 B Q K F J M, .j35 B Q K F J O, .j35 B Q K F M O, .j35 B Q K J M O, .j35 B Q M D E F,
  .j35 B Q M D F K, .j35 B Q M D G L, .j35 B Q M F J K, .j35 B Q M F M O, .j44 B R M Q J K, .j35 B R F D I K, .j35 B R F D I M, .j35 B R O F J K,
  .j35 B R Q D J K, .j35 B R Q D J M, .j35 B R Q E I M, .j35 B R Q F I M, .j35 B R Q F J K, .j35 B R Q F J M, .j35 B R Q F M O, .j44 B T K Q F J,
  .j44 D J E G G I, .j44 D M E G I J, .j44 D M E G I K, .j44 D M E I G L, .j44 D M E J G I, .j44 D M E J G K, .j44 D M E J G L, .j44 D M E J I K
]
private def sp45 : List (OrigSpec) := [
  .j44 D M E J I L, .j44 D M E K G L, .j44 D M E K I L, .j44 D M F J E G, .j44 D M F J E I, .j44 D M F J G I, .j44 D M F J G L, .j44 D M F J I L,
  .j44 D M F K E I, .j44 D M F K G L, .j44 D M G J I L, .j44 D M J K G L, .j44 D M J K I L, .j35 D M F G I J, .j35 D M F G I K, .j35 D M J G I L,
  .j44 D O E G I L, .j44 D O E I G L, .j44 D O E I I L, .j44 D O E J G L, .j44 D O E K G I, .j44 D O E K G L, .j44 D O E K I L, .j44 D O E M G L,
  .j44 D O E M I K, .j44 D O E M I L, .j44 D O F I G L, .j44 D O F J E I, .j44 D O F J G I, .j44 D O F J G L, .j44 D O F J I L, .j44 D O F K E I
]
private def sp46 : List (OrigSpec) := [
  .j44 D O F K G L, .j44 D O F M G L, .j44 D O G K I L, .j44 D O G K J L, .j44 D O G M I J, .j44 D O G M I K, .j44 D O G M I L, .j44 D O I M G L,
  .j44 D O J K G L, .j44 D O J K I L, .j44 D O J M G K, .j44 D O J M G L, .j35 D O F G I K, .j35 D O M G I J, .j44 D Q I K G O, .j35 D Q F G L O,
  .j35 D Q F I L O, .j35 D Q F I M O, .j35 D Q F J M O, .j44 D R F J G L, .j44 D R G O I L, .j44 D R I K G O, .j44 D R J M G L, .j44 D R J O G L,
  .j44 D R M O G L, .j44 D R M O I L, .j35 D R Q G I J, .j35 D R Q G M O, .j35 D R Q J L O, .j44 E K I J G I, .j44 E M F J G I, .j44 E M F J G L
]
private def sp47 : List (OrigSpec) := [
  .j44 E M F J I L, .j44 E M F K G I, .j44 E M F K G L, .j44 E M F K I L, .j44 E M F K J L, .j44 E M G J G I, .j44 E M G J I K, .j44 E M G J I L,
  .j44 E M G K I L, .j44 E M J K G I, .j44 E M J K G L, .j35 E M F G I J, .j35 E M F G I K, .j35 E M F G I L, .j35 E M F G J K, .j35 E M F G K L,
  .j44 E O F J G I, .j44 E O F J G L, .j44 E O F J I L, .j44 E O F K G I, .j44 E O F K G L, .j44 E O F K I L, .j44 E O F K I M, .j44 E O F M G I,
  .j44 E O F M G K, .j44 E O F M G L, .j44 E O F M I K, .j44 E O F M I L, .j44 E O G K I L, .j44 E O G K I M, .j44 E O G M I K, .j44 E O G M I L
]
private def sp48 : List (OrigSpec) := [
  .j44 E O I M G L, .j44 E O J K G I, .j44 E O J K G L, .j44 E O J M G I, .j44 E O J M G L, .j44 E O J M I L, .j44 E O K M G I, .j44 E O K M G L,
  .j35 E O F F J K, .j35 E O F G I J, .j35 E O F G I K, .j35 E O F G I L, .j35 E O F G I M, .j35 E O F G J K, .j35 E O K G I L, .j35 E O M G I J,
  .j44 E Q F J M O, .j44 E Q F K G I, .j44 E Q F K G M, .j44 E Q F K I L, .j44 E Q F K I M, .j44 E Q F K I O, .j44 E Q F M G I, .j44 E Q F M I J,
  .j44 E Q F M I K, .j44 E Q F M I O, .j44 E Q F M J K, .j44 E Q G J I K, .j44 E Q G K I M, .j44 E Q G K I O, .j44 E Q G K J O, .j44 E Q G K M O
]
private def sp49 : List (OrigSpec) := [
  .j44 E Q G M I J, .j44 E Q G M I K, .j44 E Q G M I O, .j44 E Q G M J K, .j44 E Q J K G I, .j44 E Q J M G I, .j44 E Q K M G I, .j35 E Q F F J K,
  .j35 E Q F G I J, .j35 E Q F G I K, .j35 E Q F G I M, .j35 E Q F G I O, .j35 E Q F G J K, .j35 E Q F G J M, .j35 E Q F G K M, .j35 E Q F G K O,
  .j35 E Q F G L M, .j35 E Q F G L O, .j35 E Q F G M O, .j35 E Q F I K M, .j35 E Q F I K O, .j35 E Q F I L O, .j35 E Q F I M O, .j35 E Q F J K M,
  .j35 E Q F J K O, .j35 E Q F J L O, .j35 E Q F J M O, .j35 E Q F K M O, .j44 E R F J L M, .j44 E R F K I M, .j44 E R F M G I, .j44 E R F M I K
]
private def sp50 : List (OrigSpec) := [
  .j44 E R F O G I, .j44 E R F O G K, .j44 E R F O I K, .j44 E R F O I L, .j44 E R F O I M, .j44 E R F O J K, .j44 E R F O J L, .j44 E R F O J M,
  .j44 E R F Q G I, .j44 E R F Q G L, .j44 E R F Q I K, .j44 E R F Q I L, .j44 E R F Q I M, .j44 E R F Q I O, .j44 E R F Q J K, .j44 E R F Q J L,
  .j44 E R F Q J M, .j44 E R F Q J O, .j44 E R G O J K, .j44 E R G Q I K, .j44 E R G Q I M, .j44 E R G Q J K, .j44 E R G Q J L, .j44 E R G Q J M,
  .j44 E R G Q K L, .j44 E R G Q K O, .j44 E R J O G K, .j44 E R J O G L, .j44 E R J O I K, .j44 E R J Q G I, .j44 E R J Q G K, .j44 E R J Q I K
]
private def sp51 : List (OrigSpec) := [
  .j44 E R J Q K M, .j44 E R M O I L, .j44 E R M O K L, .j44 E R M Q G L, .j35 E R F G I K, .j35 E R F G I Q, .j35 E R F I K M, .j35 E R F I K Q,
  .j35 E R F J K Q, .j35 E R F L M Q, .j35 E R Q G I K, .j35 E R Q G J M, .j35 E R Q J K M, .j35 E S F G I J, .j35 E S F G I M, .j35 E S F G I Q,
  .j35 E S F G O R, .j35 E S F I K Q, .j35 E S F I K R, .j35 E S F I O R, .j35 E S F J K M, .j35 E S F J K R, .j35 E S F J O Q, .j35 E S F J O R,
  .j35 E S F K O R, .j35 E S F M O R, .j35 E S M G I K, .j35 F M G G J K, .j35 F M J G I K, .j35 F M J G I L, .j35 F M K G I J, .j35 F M K G I L
]
private def sp52 : List (OrigSpec) := [
  .j35 F M K G J K, .j35 F O J G I L, .j35 F O K G I J, .j35 F O K G I L, .j35 F O M G I J, .j35 F O M G I K, .j35 F O M G I L, .j35 F O M G K L,
  .j44 F Q K M M O, .j35 F Q K G I J, .j35 F Q K G I M, .j35 F Q K G I O, .j35 F Q K G J M, .j35 F Q K G J O, .j35 F Q K G M O, .j35 F Q K I M O,
  .j35 F Q K J M O, .j35 F Q M G I J, .j35 F Q M G I K, .j35 F Q M G I O, .j35 F Q M G J K, .j35 F Q M I K O, .j35 F Q M J K M, .j35 F Q M J K O,
  .j35 F Q M J M O, .j35 F Q M K M O, .j35 F Q O G I J, .j35 F Q O G J K, .j44 F R K M M O, .j44 F R M O G I, .j44 F R M O I K, .j44 F R M Q G I
]
private def sp53 : List (OrigSpec) := [
  .j44 F R M Q J K, .j44 F R M Q J O, .j44 F R O Q G I, .j44 F R O Q M O, .j35 F R M G I J, .j35 F R M I K Q, .j35 F R M J K O, .j35 F R M J K Q,
  .j35 F R M J M Q, .j35 F R O G J K, .j35 F R Q G I J, .j35 F R Q G I K, .j35 F R Q G I L, .j35 F R Q G I M, .j35 F R Q G I O, .j35 F R Q G J K,
  .j35 F R Q G J L, .j35 F R Q G J M, .j35 F R Q G M O, .j35 F R Q I K O, .j35 F R Q I M O, .j35 F R Q J K M, .j35 F R Q J K O, .j35 F R Q J M O,
  .j35 F R Q K M O, .j44 F S M Q J R, .j44 F S O Q Q R, .j44 F S O R J O, .j44 F S Q R I L, .j44 F S Q R J K, .j44 F S Q R K L, .j44 F S Q R K O
]
private def sp54 : List (OrigSpec) := [
  .j44 F S Q R M O, .j44 F S Q R M Q, .j35 F S K G J K, .j35 F S K J O R, .j35 F S K M O R, .j35 F S K M Q R, .j35 F S M G J K, .j35 F S M J K M,
  .j35 F S M J K Q, .j35 F S M J O Q, .j35 F S M J O R, .j35 F S M J Q R, .j35 F S M K O R, .j35 F S M K Q R, .j35 F S Q G I J, .j35 F S Q G I K,
  .j35 F S Q G I O, .j35 F S Q G J K, .j35 F S Q G J M, .j35 F S Q G J R, .j35 F S Q G K L, .j35 F S Q G M O, .j35 F S Q I K M, .j35 F S Q I O R,
  .j35 F S Q J K M, .j35 F S Q J K O, .j35 F S Q J K Q, .j35 F S Q J K R, .j35 F S Q J M O, .j35 F S Q J M R, .j35 F S Q J O R, .j35 F S Q J Q R
]
private def sp55 : List (OrigSpec) := [
  .j35 F S Q K M O, .j35 F S Q K M R, .j35 F S Q K O R, .j35 F S Q K Q R, .j35 F S Q M O R, .j35 F S R J K M, .j35 F S R J K Q, .j35 F S R J M Q,
  .j35 F S R K M O, .j44 F T Q R J K, .j44 F T Q S G I, .j44 F T Q S M O, .j44 F T Q S M Q, .j44 F T Q S O Q, .j35 F T J Q R S, .j35 F T K G I J,
  .j35 F T K G O Q, .j35 F T K I O Q, .j35 F T K J K M, .j35 F T K J M Q, .j35 F T K J O Q, .j35 F T K M O R, .j35 F T K M O S, .j35 F T K Q R S,
  .j35 F T M G J K, .j35 F T M I O Q, .j35 F T M J K M, .j35 F T M J K Q, .j35 F T M J K S, .j35 F T M J O Q, .j35 F T M J O R, .j35 F T M J Q R
]
private def sp56 : List (OrigSpec) := [
  .j35 F T M J Q S, .j35 F T M K O S, .j35 F T M K R S, .j35 F T M O Q S, .j35 F T M O R S, .j35 F T M Q R S, .j35 F T O Q R S, .j35 F T Q I M O,
  .j35 F T Q I R S, .j35 F T Q J K M, .j35 F T Q J K O, .j35 F T Q J K Q, .j35 F T Q J K R, .j35 F T Q J K S, .j35 F T Q J M O, .j35 F T Q J M R,
  .j35 F T Q J M S, .j35 F T Q J O R, .j35 F T Q J Q R, .j35 F T Q J Q S, .j35 F T Q J R S, .j35 F T Q K R S, .j35 F T Q L O R, .j35 F T Q M O R,
  .j35 F T Q M O S, .j35 F T Q M Q R, .j35 F T Q M Q S, .j35 F T Q M R S, .j35 F T Q O R S, .j35 F T Q Q R S, .j35 F T R J K Q, .j35 F T R J M Q
]
private def sp57 : List (OrigSpec) := [
  .j35 F T R J Q S, .j35 F T S J K M, .j35 F T S J K Q, .j35 F T S J M Q, .j35 F T S J M S, .j35 F T S J Q R, .j35 F T S K M O, .j35 F T S K Q R,
  .j35 F T S M O R, .j35 F T S M Q R, .j44 G M J K I L, .j44 G O J K I L, .j44 G O J M I K, .j44 G O J M I L, .j44 G O K M I L, .j44 G O L M I L,
  .j44 G Q J K I O, .j44 G Q J K M O, .j44 G R I O M O, .j44 G R J O I K, .j44 G R J Q I L, .j44 G R J Q M O, .j44 G R M O I L, .j44 G R M O J L,
  .j44 G R M O K L, .j44 G R M Q I L, .j44 G R M Q J K, .j44 G R M Q J L, .j44 G R O Q J K, .j44 G R O Q J L, .j35 G R Q I M O, .j44 G S J Q M R
]
private def sp58 : List (OrigSpec) := [
  .j44 I O J K K M, .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O, .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K L M, .j44 I R J K L O,
  .j44 I R J K M O, .j44 I R J M L O, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K M L O, .j44 I R K Q L O, .j44 I R K Q M O, .j44 I S J K L O,
  .j44 I S J K M O, .j44 I S J K M R, .j44 I S J K O R, .j44 I S J K Q R, .j44 I S J M L R, .j44 I S J M O R, .j44 I S J M Q R, .j44 I S J Q L O,
  .j44 I S J Q L R, .j44 I S J Q M O, .j44 I S J Q M R, .j44 I S J Q O R, .j44 I S J R L O, .j44 I S K M L O, .j44 I S K M L R, .j44 I S K M O R
]
private def sp59 : List (OrigSpec) := [
  .j44 I S K M Q R, .j44 I S K O M R, .j44 I S K Q L O, .j44 I S K Q L R, .j44 I S K Q M O, .j44 I S K Q O R, .j44 I S K R L O, .j44 I S K R M O,
  .j44 I S M Q O R, .j35 I S J L M Q, .j35 I S J L O R, .j44 I T J K L O, .j44 I T J K O Q, .j44 I T J K O R, .j44 I T J K R S, .j44 I T K M O Q,
  .j44 I T K M O R, .j44 I T K M O S, .j44 I T K M Q R, .j44 I T K M R S, .j44 I T K O R S, .j44 I T K Q O R, .j44 I T K Q O S, .j44 I T K Q R S,
  .j44 I T K R O S, .j44 I T K S O R, .j44 I T K S Q R, .j44 I T M Q O R, .j44 I T M Q O S, .j44 I T M Q R S, .j44 I T M S Q R, .j44 I T Q R O S
]
private def sp60 : List (OrigSpec) := [
  .j44 I T Q S O R, .j35 I T J M O Q, .j35 I T J O R S, .j44 J R M Q K M, .j35 J R Q K M O, .j44 J S M R K M, .j35 J S K M O R, .j35 J S Q K M O,
  .j35 J S Q M O R, .j35 J T K M O R, .j35 J T K M O S, .j35 J T K O R S, .j35 J T K Q R S, .j35 J T M O R S, .j35 J T Q L O S, .j35 J T S M O R,
  .j44 K R M Q L O, .j44 K R O Q M O, .j44 K S M O L R, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S M R L O, .j44 K S O Q L R, .j44 K S O Q Q R,
  .j44 K S O R M O, .j44 K S Q R L O, .j44 K S Q R M O, .j35 K S Q M O R, .j44 K T M O O R, .j44 K T M O R S, .j44 K T M Q O R, .j44 K T M Q O S
]
private def sp61 : List (OrigSpec) := [
  .j44 K T M Q Q R, .j44 K T M Q R S, .j44 K T M R O S, .j44 K T M S O R, .j44 K T M S Q R, .j44 K T O Q R S, .j44 K T O R R S, .j44 K T Q R M O,
  .j44 K T Q R O S, .j44 K T Q S L R, .j44 K T Q S M O, .j44 K T Q S O R, .j44 K T R S M O, .j35 K T M L R S, .j35 K T M O R S, .j35 K T M Q R S,
  .j35 K T Q L O R, .j35 K T Q L R S, .j35 K T Q M O R, .j35 K T Q M O S, .j35 K T Q M R S, .j35 K T Q O R S, .j35 K T R M O S, .j35 K T S M O R,
  .j35 K T S M Q R, .j44 L T M O R S, .j44 L T O Q R S, .j44 L T O R R S, .j44 M S Q R O R, .j44 M T Q R O S, .j44 M T Q R R S, .j44 M T Q S O R
]
private def sp62 : List (OrigSpec) := [
  .j35 M T Q O R S, .j35 M T S O R S, .j35 M T S Q R S, .j44 O T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.node (.leaf sp15) (.leaf sp16)) (.node (.leaf sp17) (.leaf sp18))) (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.leaf sp22)))) (.node (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.leaf sp26))) (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.leaf sp30)))))) (.node (.node (.node (.node (.node (.leaf sp31) (.leaf sp32)) (.node (.leaf sp33) (.leaf sp34))) (.node (.node (.leaf sp35) (.leaf sp36)) (.node (.leaf sp37) (.leaf sp38)))) (.node (.node (.node (.leaf sp39) (.leaf sp40)) (.node (.leaf sp41) (.leaf sp42))) (.node (.node (.leaf sp43) (.leaf sp44)) (.node (.leaf sp45) (.leaf sp46))))) (.node (.node (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.leaf sp50))) (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.leaf sp54)))) (.node (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.leaf sp58))) (.node (.node (.leaf sp59) (.leaf sp60)) (.node (.leaf sp61) (.leaf sp62))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P J K M,P I O Q,N E F M,N D E I,P Q R S,P R S T,N I K M,P O R S,P M S T,P M Q T],[k A A K,k F M J,k F M M,k E D E,k J I Q,k F Q L,k D E O,k I D I]), ([N F J O,N E F K,P O R S,P Q S T,P O Q T,P G I K,P E G I,P R S T,P Q R S,N I K M,P M S T,N B F J],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D B S,k B B G,k G S M,k A A F,k A K A,k A R B,k A D I,k A A D,k J L K,k J L M,k G B G,k E F M,k G T R,k G T T,k D J T,k A R R,k E R L,k B Q G,k D R J,k B T R,k J Q D,k A S M,k B Q F,k F G L,k E K I,k J R B,k E A D,k A T E,k F R B,k G S S,k D K D,k D S T,k D R D,k A S B,k J G A,k J K S,k G O E,k F O D,k B S J,k J J D,k E S G,k D F T]),
  ([N J K M,N I O R,P G I K,P O Q T,N E F K,P E G I,P E L M,P Q R S,P R S T,P O R S],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k B B G,k E A D,k E A E,k A A F,k A A D,k F R B,k E F M,k D S T,k B L K,k F F F,k F Q A,k F M Q,k G F S,k G S S,k G S T,k E A J,k D R D,k A G J,k F Q G,k J K S,k B S J,k I A A,k E S G,k D F T]), ([N E F K,N B F J,P R S T,N I K M,P O R S,P M S T,P E G I,P O Q T,P G I K,P Q S T,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R D,k B F K,k G S M,k D O R,k A A F,k G B G,k A Q G,k E F M,k F M B,k B Q G,k D E O,k B Q F,k A M G,k A O B,k J R E,k A R A,k F M E,k F M J,k F O G,k E D B,k E D E,k B G G,k F Q K,k F Q L,k E B M,k J A M,k E O B,k I A F,k I D I,k D R J]),
  ([P E F K,P E G I,P O Q T,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D O R,k D Q J,k E M I,k E M K,k E M O,k E M G,k I K T,k I T Q,k E B M,k J K T,k J A B,k D J K,k G T R,k I T S,k D R J]), ([N I O Q,P B F K,P O Q T,N I K M,P E G I,N E F K],[k A A G,k A A O,k A A F,k D R J,k E F M,k I A A,k B I J,k F E A,k B I K,k E D J,k B G K]),
  ([P E G I,P G I K,P O Q T,P Q R S,P R S T,P O R S,P M S T,N I K M,P Q S T],[k A A A,k A A G,k A A K,k J R G,k A A F,k J R F,k A E L,k J R I,k J J Q,k B M J,k F B M,k F D B,k E A D,k J G T,k F R B,k J R E,k D O K]), ([P I O Q,N E G I,P O R S,P M S T,P O Q T,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k J J Q,k D K R,k F J K,k B M J,k A O E,k D D O,k D L I,k J G T,k F D B,k F K A,k G B F,k D L L]),
  ([N E G I,N I K M,P R S T,P O Q T,P O R S,P M S T],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R K,k A J O,k A A F,k A A D,k D I O,k D L G,k D M R,k E F M,k A O K,k B I J,k B I K,k D J J,k B G K,k A O I,k E D J,k F L E,k F M Q,k E A J,k E M D,k F F J,k F Q G,k J O O,k G I A,k G I D,k I L A,k A G B,k A L I,k D D L,k A I O,k A L G,k G G T,k A I L,k B T R,k D M G,k B S O,k F R E,k I T R,k G G K,k E K D,k E I J,k D J Q,k A D D,k F R B,k F T T,k D M E]), ([N I K M,P O Q T,P O R S,P R S T,P Q R S,P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J R L,k D Q J,k A A F,k A A D,k J R G,k J R J,k E F M,k B D E,k D F M,k D Q O,k F F F,k F Q A,k F R B,k D O K,k D R D,k D S T,k G F S,k J K S,k G S T,k E S G,k A G J,k B S J]),
  ([N M O R,P I O Q,P O Q T,N E F K,P E G I,N K M R,N J M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k B L O,k E B F,k D Q J,k A Q B,k D J T,k G T K,k A Q L,k E O B,k J A I]), ([P F K O,P E G K,N F M O,P O Q T,P J O Q,P O R S,P R S T],[k A A A,k A A J,k A A K,k A A M,k A A O,k F Q G,k A R B,k E A J,k J A M,k F M Q,k E O B,k D S R,k I A G]),
  ([P I O Q,P E G I,P I K M,P O R S,P R S T,P O Q T,P Q S T,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k F G R,k J R G,k E A F,k J J L,k B F J,k D Q J,k A A F,k A Q B,k A D I,k A A D,k B D K,k D J S,k A R A,k B F I,k B B Q,k E O M,k E F M,k B D A,k D S I,k B Q G,k F O G,k D E B,k B Q F,k J R O,k F L O,k F Q K,k J R Q,k D J T,k J M B,k J O O,k F O O,k B K G,k E R M,k F B M,k F G I,k F G E,k D F L,k J G B,k G B I,k D T G,k B S J,k G Q R]), ([P M O R,P F K O,P O Q T,P O R S,P R S T,P E G I,P G I O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k F I D,k F Q K,k D Q J,k A R B,k I A F,k I B Q,k E O B,k E B M,k J A M]),
  ([P E G I,P O Q T,P O R S,P R S T,P I K M,P Q S T,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J R G,k J R R,k E A F,k D O R,k D Q J,k E A A,k A A F,k D R J,k A R A,k A O D,k E O M,k E F M,k I A A,k A O M,k F O G,k J R S,k F L E,k E B F,k J F G,k G T K,k D E B,k E M R,k I L B,k J R Q,k E B M]), ([P O Q T,P O R S,P R S T,P Q S T,P Q R S,P O S T,P O R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B F J,k E A A,k A A F,k A Q B,k A D I,k A A D,k B F I,k E F M,k B Q G,k B Q L,k B Q O,k J R M,k A Q K,k F L M,k F L R,k A O I,k A Q J,k E A D,k J R T,k F L E,k A Q S,k D K T,k F O G,k F I O,k J O M,k J O O,k E B D,k E A J,k F M Q,k E D J,k I L D,k J E L,k E M R,k E R Q,k F E G,k F Q K,k G O O,k D M E,k J F F,k B S G,k G E F,k G E M,k D D S,k D G F,k G T O])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P G J L,P E G M,P R S T,P Q R S,P J L R,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J F F,k D O R,k A A F,k A O D,k E F M,k I O R,k I E T,k E O F]), ([P J K R,P B M O,P R S T,P O R S,N A B F,P A D E,P E J M,N E F O,N F O R],[k A A B,k A A K,k I G D,k D E Q,k F R L,k F T F,k G L Q,k A B K,k E J S]),
  ([N J M O,P A D E,P J K O,N O Q T,P R S T,P O R S,P J L R,P F M O,P B D G,P J K M,N D E G,P Q R S,N M O R],[k A A A,k A A B,k A A K,k A A M,k E E M,k D O E,k D S B,k E B F,k D I A,k A B O,k E K E,k B A E,k G M I,k A B M,k B A D,k J S B,k E K J,k D D S,k G T O,k D G F,k G E M,k A F F,k E I Q,k A F E,k F E Q,k A B B,k I G E,k J S D,k B T E,k D S A,k J O D,k F A G,k F B O,k D E Q,k F R L]), ([P K R S,P A D E,P F M O,P G K M,P B D G,N K O R,P E G K,P F J M,P J M O,N O Q T,P R S T,N K M O],[k A A B,k A A K,k A A M,k J O D,k B J L,k E F A,k J M M,k F B O,k J B O,k E K K,k I E Q,k I F G,k D G K,k D E Q,k G E O,k F R L,k E I Q]),
  ([P G K R,P J M O,P I K M,P D I K,P O R S,P R S T,N E F O,P E G K,N J O R],[k A A G,k A A J,k A A M,k A A O,k I F S,k I I J,k A A F,k F E Q,k J D L,k E F M,k G G Q,k E O I,k G M Q,k I F J]), ([N D E G,P F M O,P R S T,P O R S,P I K M,N O Q T,P Q R S,N M O R,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k A G E,k B T O,k D D J,k D D K,k D D L,k D D M,k D D Q,k B F J,k E A A,k A A F,k A A D,k A G B,k A O E,k F I K,k F I M,k F I O,k I K L,k I K S,k B D D,k I M T,k D S T,k E F M,k B S G,k E A D,k B L O,k J O M,k F O R,k E K J,k F J I,k E A J,k E B D,k J S E,k B G E,k F D D,k F K D,k E B M,k B D T,k B E L,k D G F,k B D R,k E S S,k D E B,k J F A,k J S F,k D I G,k D S A,k J S G,k D G L,k G E O,k A F F,k E I Q,k F E Q,k F R L,k I G D,k D E Q]),
  ([N D E J,P D E G,N G O R,N O Q T,P R S T,P J K O],[k A A A,k A A B,k A A G,k A A J,k A A O,k A G F,k D E Q,k D O R,k D G F,k A O D,k F J Q,k J O D,k E A R,k I G T,k J F L,k E Q G]), ([P G J K,P J K R,P F M O,N M O R,P O R S,P R S T,P D E J,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A O,k B D T,k D O R,k A A F,k A O D,k E F M,k I O I,k F K D,k F E Q,k D O E,k A F F,k G E I]),
  ([P E G J,P D E G,N M O R,P F J M],[k A A G,k A A J,k A A O,k A A F,k E O T,k G B F,k E F M,k D S B,k F D D]), ([P F M O,P I K M,P R S T,N M O R,P O R S,N O Q T,P Q R S,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k J S I,k D K R,k B F J,k A A F,k A Q B,k A O E,k B F I,k E F M,k A Q K,k D K T,k F L M,k A O I,k F I M,k I K L,k D S M,k E A D,k A O T,k B L O,k J S L,k F L K,k E A J,k D L L,k J S J,k F J Q,k E Q M,k J S K,k J O D,k D O D]),
  ([P I K M,N M O R,N E G I,P R S T,P O R S,N O Q T,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k J S M,k D K R,k E M I,k D K D,k I L E,k I M M,k A O E,k A K B,k E O B,k D D L,k D L K,k J S L,k J J O,k D L L,k J A G]), ([P E G J,P D E G,N M O R,P K M O,P O R S,P R S T,P K O Q],[k A A G,k A A J,k A A K,k A A O,k A A F,k E O S,k G B F,k E F M,k F B O,k D R S,k F F J,k J Q D,k A F K,k F B T,k G F Q,k J E S,k D M E]),
  ([N E G J,N M O R,P R S T,P O R S,P Q R S,P K O Q,N G J M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A L Q,k D L L,k D O R,k A A F,k D M E,k A O D,k E M G,k E F M,k F J Q,k E A J,k J Q D,k F J T,k E A M,k J G A,k F Q I,k D J I,k I L O,k A O I]), ([N M O R,N E G I,P R S T,P O R S,P Q R S,N O Q T],[k A A A,k A A G,k A A K,k A A O,k A A Q,k J S O,k D K R,k A A F,k B Q A,k B F K,k E D B,k A O E,k B I G,k E F M,k E D E,k E B F,k F M E,k B L K,k F K D,k J S R,k J S Q,k D D L,k I L A,k J E J,k F Q G,k F G S,k E A J]),
  ([P B F J,P K O Q,P R S T,P O R S,P J K M],[k A A A,k A A K,k F B M,k F B O,k J O O,k E A J]), ([N E G I,P O R S,P R S T,P Q R S,N O Q T],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k J S S,k D K R,k B F J,k F Q K,k F R B,k A O E,k B F I,k I L E,k E A D,k D K T,k D D L,k I L D,k E D J,k J S T,k G B F,k D L L,k F J O,k F J Q,k J O O,k E A J])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P M O R,P K O R,P R S T,P O R S,P E G I,P Q S T,P Q R S,P K O Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k F Q G,k F Q O,k F Q S,k F R B,k J O O,k J Q R,k J Q S,k D M I,k D Q J,k A D I,k E M I,k A A D,k B G J,k E A D,k D J L,k B K I,k F B M,k F M J,k I T T,k J A J,k A Q T,k B K G,k G B G,k J M B,k E M O,k E O B,k E R M,k F G E,k F O O,k I A A,k J G B,k D R J,k D T G,k J R B,k G Q R,k F G I,k B S J,k D F L,k G B I]), ([N G I K,N B F J,P K Q T,N J K M,N M O R,N I K M],[k A A A,k A A G,k A A J,k A A M,k A A O,k B D E,k D A S,k D F M,k D Q K,k A A F,k A A D,k D R D,k G B I,k D S T,k E F M,k F R G,k B S J,k J G A,k G O K,k E T F]),
  ([P D G L,P J M O,P K Q T,P G L M,N F K M,N D E L],[k A A G,k A A J,k A A K,k A A M,k A A O,k G O I,k A G J,k A A F,k A D I,k E M I,k E F M,k E R O,k G S Q,k I L R]), ([P F J M,N D G I,P E G I,N F K O,P O R S,P R S T,P F M O,P J M O,N I J M],[k A A G,k A A J,k A A M,k A A O,k A Q F,k A A F,k A Q M,k E F M,k F M B,k I L R,k D F T,k E M L,k I A A]),
  ([N B F J,N F K O,P E G I,P O R S,P K Q T,P Q S T,N M O R,P B D I,P R S T,P F M O,P B D G,N J K M,N I K M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k J T D,k B F K,k D Q K,k A A F,k A D I,k E M I,k F G L,k E B F,k G B I,k G B J,k D S T,k E F M,k A D G,k J T F,k G D L,k G D M,k G S Q,k D E T,k D I J,k B T B,k I B R,k J G A,k A R G,k F O D,k E G L,k J J D,k I A A,k D F T]), ([N J K O,P E G I,P O R S,P Q S T,P R S T,P Q R S],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k E A I,k E A J,k E A K,k A A F,k A Q B,k E M I,k A A D,k F F J,k F I B,k F Q G,k J Q D,k J T B,k B M O,k E F M,k I B O,k B L O,k D O K,k D S T,k F L S,k F O E,k B L R,k B G Q,k B K D,k A F K,k A T E,k B F K,k G F O,k G F S,k E B F,k D K D,k J T E,k A I L,k B S J,k B S O,k J T G,k F B T,k F D D,k J G A,k G S O,k D R D]),
  ([P B F J,P J M O,P J K O],[k A A G,k A A K,k A A O,k A A F,k A R E,k F B O,k E F M,k A S D,k B L K,k F D D,k I L G,k A Q S]), ([N F J M,N E F O,P E G I,P R S T,P O R S,P J K O,N B F J,N M Q R,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B F J,k D O R,k D Q J,k A A F,k A Q S,k A R E,k I B G,k A D I,k A A D,k B F I,k G B J,k E F M,k D Q E,k A Q G,k D B K,k G S O,k G S Q,k E R I,k B L K,k F M B,k D R G,k B T B,k G O E,k B I J,k B S J,k G B I,k D F L,k D F T,k F G J,k I E K,k E G O,k J B J,k J D L,k J K B,k I F R,k D G E]),
  ([N G I M,N D G I,P E G I,N E F O,P R S T,P O R S,P G I O,P F I M,N M Q R],[k A A G,k A A J,k A A M,k A A O,k D A B,k D F R,k D F S,k A A F,k E O R,k A Q R,k E F M,k A B R,k B I J,k I E K,k E K K,k J B G,k J D L,k D G E,k I F R]), ([N D G L,N E F O,P R S T,P O R S,N G J M,P J K O,N M O R,P E G I,P F I M,N M Q R,N E F M,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D S B,k D K D,k B F J,k D I A,k D M I,k D Q J,k A A F,k A R E,k A A D,k I B K,k A Q M,k B F I,k A K R,k E O M,k E F M,k A R D,k B S J,k A I L,k F M B,k I B M,k A K G,k G B I,k A J F,k B S O,k D A A,k D F L,k D F T,k B S R,k A B R,k G T L,k I B J,k J T L,k E T I,k E D B,k E D J,k F G Q,k G S S,k F M E,k D I J,k D R Q,k G T I,k F Q F,k F A G,k I F G,k D J B,k G D G,k E K K,k I G F,k J D L]),
  ([P G I K,P G I M,P R S T,N E F O,P D G I,P O R S,N G J M,P J K O,P E G I,N M O R,N E F M],[k A A J,k A A K,k A A M,k A A O,k G T D,k I B J,k I B L,k G T L,k A R E,k I B M,k E D J,k E D S,k E D B,k A R D,k F M E,k A K G,k D R Q,k G T I,k G S S,k E Q O,k I F G,k F Q F,k G M L,k E O I,k D S G,k J D L,k I G F]), ([N E F Q,N G I K,N J O R,P E I K,P D G K,P G K M,N O Q T,P R S T,P J M O,P G K O,P E G K],[k A A G,k A A J,k A A O,k I E Q,k A A F,k J O D,k E F M,k D R A,k B L D,k I F J,k I I L,k B L B,k G M M,k E Q S]),
  ([N G I M,N E F M,P E G I,P R S T,N M O S,N E F K,N E F O,P E I M,P E I K,P D G L,P O R S,P J M O,P F J M,P E I O],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D R E,k A J R,k B Q J,k A M B,k A A F,k A A D,k I B K,k A M J,k I A E,k A K R,k D J G,k D S T,k E F M,k F Q G,k E R A,k I F E,k E A J,k A I D,k E O I,k I B M,k A G J,k J B F,k J D L,k G S T,k J Q I,k I F T,k I G B,k D R B,k D R I,k I G A,k F Q F,k A G Q,k D R Q,k B S O,k F M E,k E T B,k D J D,k J M M,k A J I,k D I G]), ([N F Q T,N G I K,N E F O,P E I K,N K M O,P R S T,P O R S,P J M O,P F J M],[k J D L,k J B O,k I F T,k J M M,k D R A]),
  ([P J M O,N O Q T,P R S T,P O R S,P J K O,P O S T,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k F Q S,k F Q Q,k J T J,k J T A,k B F J,k D M I,k D O R,k D Q J,k D T R,k A A F,k A R E,k A A D,k B Q A,k B F I,k A K R,k G B G,k B I G,k D S T,k E F M,k A Q G,k A R D,k A S D,k F O R,k D E J,k F I A,k F M B,k E M K,k B A E,k E M R,k A L A,k D E O,k B A D,k G T M,k G T Q,k E O D,k J T K,k A Q E,k E L J,k F O K,k J T M,k A I O,k A J D,k G M K,k F S F,k J T R,k A A S,k J T O,k B T L,k B D B,k D Q Q,k F E T,k J T S,k E O I,k I F B,k J T Q,k D S R]), ([P E I K,N E F O,P O R S,P R S T,P E G I,P J K O,N J M O,N G I K,N O Q T,N E F Q],[k A A A,k A A B,k A A J,k A A M,k A A O,k A L A,k F Q Q,k D Q J,k D Q Q,k I F B,k D S R,k J O D,k D R A,k I F T,k J B B,k E O B,k G T K,k I A G,k E B F,k F Q K])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P D E I,P O R S,P R S T,P J K O,N J M O],[k A A A,k A A B,k A A J,k A A K,k D M I,k E Q I,k G B G,k E B F,k G I L,k F F L]), ([P M O R,N G I K,P R S T,P Q R S,P J K O,P O R S,N J M O,N O Q T],[k A A A,k A A B,k A A J,k A A K,k A A M,k F F L,k F Q K,k F Q Q,k J Q R,k K A B,k J T A,k B F J,k D Q J,k A Q B,k E M I,k A A D,k G I E,k D Q Q,k B F I,k D A R,k D E J,k F R G,k F S A,k I A J,k K A A,k G I K,k E L F,k G L F,k I M D,k F F M,k J O D,k I M R,k D J A]),
  ([N G I K,N O Q T,P R S T,P J K O,N J M O,P Q R S,P O R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k F Q Q,k J T A,k K A D,k D Q J,k A Q B,k D Q Q,k E B F,k G T K,k E M R,k E M S,k I M O,k I M D,k D R A,k J O D]), ([P E F M,P J K O,P G I K],[k A A G,k A A J,k A A K,k A A M,k A A O,k E M R,k E M S,k I L D,k I M F,k E D J]),
  ([P O R S,P O R T,P R S T,P O S T,P Q S T,P Q R S],[k A A A,k A A B,k A A K,k A A O,k J S A,k D Q J,k J T A,k J T I,k F M T,k J T T,k B J J,k B J K,k K A B,k K A E,k B L S,k K A F,k G T K,k G T L,k E B F,k E D I,k F Q K,k J Q R,k I A F,k J R B,k D R J]), ([P J K O,P G I K,P Q R S,P R S T,P O R T,N O R S,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B B G,k D I A,k A O G,k A A F,k A R E,k F M S,k F M T,k A D I,k A A D,k A O E,k E F M,k E F O,k A R D,k D S S,k E D K,k B M Q,k B L M,k E M K,k I L D,k E A R,k B L Q,k E A F,k D J S,k B A E,k E R Q,k F E J,k B G M,k A R A,k A O Q,k F Q L,k G O O,k F O J,k F L G,k B S G,k J E L,k G E M,k D G F,k B E F,k I O Q,k J F J,k F K K,k F E R,k E B O,k G J E,k G R B]),
  ([N G J K,N E G I,N B F J,N J K O],[k A A J,k A A Q,k D L M,k J E K,k G B F,k D D L]), ([P J K M,P G J K,N B F M,P O R T,N J K O,N M Q R,P B D J],[k A A A,k A A G,k A A J,k A A M,k A A Q,k B E E,k G E T,k D I D,k D O T,k E A J,k A A D,k G R I,k A O D,k B S O,k F J L,k G E R,k J M O,k E B J,k F K G]),
  ([N E G I,N M Q R,P Q R S,P R S T,N J M O,P M O R,P O R T,N B F M,N J K O,N G J L],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k B F O,k D K R,k D M K,k A A F,k E M I,k A A D,k B G F,k A O E,k B I G,k D J L,k D L D,k A E Q,k B D I,k G B G,k K A J,k A G B,k B S G,k G E Q,k A I R,k B S R,k K A K,k B F L,k E A D,k E B J,k F Q D,k J O T,k I K Q,k F J T,k D D L,k E A M,k E O S,k F Q I,k D L O,k I L L]), ([P G J K,N M Q R,N E F K,P E I M,P E G I,P Q R S,P R S T,P M O R,P O R T,N E F Q,N E F M],[k A A A,k A A B,k D M I,k A K R,k G T O,k I E L,k E A D,k E A M,k F Q D,k F Q I,k G S S,k I D B,k D R G]),
  ([N F K M,N B F J,N I M O,N D E L,P E G I,N E F K,P G L M],[k A A A,k A A B,k A A J,k A A M,k G S S,k G S T,k D Q J,k A A D,k D F Q,k A G J,k G B I,k B S J]), ([P F M O,N E F M,N O R S,N J K O,P O R T,P G I K,P Q R S,P R S T,N J M O],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S E,k E E O,k B B G,k B F O,k D M K,k A A F,k A A D,k E E L,k A S F,k F E J,k I O A,k J A D,k J D F,k A O E,k B G A,k B G F,k E B O,k B I G,k B A E,k A E Q,k A S O,k E M O,k E O I,k A O M,k F K K,k F Q L,k G B G,k F O S,k F L G,k B E M,k D E L,k K A L,k A M F,k G T L,k I E G,k K A M,k G E K,k E D E,k J G J,k D T I,k B F E,k K A O,k F Q D,k D R M,k F M J,k I F F,k I A S,k I A T,k D R K,k A G J,k J K K,k B S J,k I E J,k G B I,k D F Q]),
  ([P E G I,P J K M,P O R T,P Q R S,P R S T,N E F M,N I M R,N F M O,N O R S,N K M S,P G I K],[k A A A,k A A J,k A A K,k A A M,k A A Q,k D K D,k D K F,k I A F,k G T L,k B B G,k G S M,k A A D,k I A K,k B I M,k B Q L,k D R K,k J I R,k F M L,k J J R,k J G L,k F B M,k J B I,k D T I,k G B G,k E O I,k I A I,k A G R,k A G J,k B S J,k G B I,k D F Q,k D G B,k I E J,k I D E,k J K K,k F Q L,k F M J,k E D E]), ([N B F J,P B F M,P F M Q,P O R T,P D E G,P J K M,N E I L,N E G I,N J K O],[k A A A,k A A G,k A A J,k K A J,k D K R,k D M K,k E A J,k A O E,k G B K,k G B G,k F J L,k B T R,k J M O,k F R E,k E I T]),
  ([N M Q R,P D E G,N E I L,P G I K,P O R T,P J K M,N E G I,N J K O,P Q R S,P R S T,N J M O,P M O R,N G J L,N E F M],[k A A A,k A A G,k A A J,k A A K,k K A L,k D K G,k D M K,k E A J,k A R A,k K A S,k E G T,k F B J,k E D E,k J M O,k F A R,k F D I,k F R E,k E B J,k B T R,k E Q I]), ([P B F J,P J K M,P R S T,P Q R S,N B M Q],[k A A A,k A A K,k F B M,k G L J,k J O Q,k E A M])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P J K M,N E F M,P R S T,N J K O,P G I K,P O R T,N J M O,P Q R S,N O R S,P M S T],[k A A A,k A A G,k A A K,k A A Q,k B J M,k E E I,k E E O,k K A Q,k B B G,k E A L,k F M M,k J M L,k I A K,k I L E,k A O E,k B M R,k B Q L,k B B I,k F J D,k F M L,k B G O,k K A R,k D D L,k K A T,k F F M,k F Q L,k K B A,k K A J,k F J O,k I M B,k J O Q,k E A M]), ([N E G I,P A D E,P K Q T,N J M O,N B K M,P J M Q,N B F J,P Q R S,P R S T,P M O R,P O R T,N M Q R,N J K O,N G J L,N G I L],[k A A A,k A A G,k K A J,k K A L,k D D L,k D K R,k A E T,k E K Q,k A O E,k G B K,k D L O,k F R E,k I L L,k E I M]),
  ([N B F J,N F K M,N O R S,P O R T,N F M O,N E F M,P K Q T,N J M O,N B K M,P J M Q,P Q R S,P R S T,N M Q R,N J K O,P B D G],[k A A A,k A A G,k A A J,k A A M,k A A Q,k D Q G,k D B Q,k B F O,k D M K,k D Q L,k I A K,k I L E,k B G F,k G B G,k G B I,k B B I,k B T R,k D F Q,k K B D,k G S S,k I A F,k E K B,k E K D,k D F T,k I L J,k J A A,k J K K]), ([N E F M,N J M O,P R S T,N O R S,P O R T,P Q R S,N J K O,P G I K,P M S T],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k E E O,k K A Q,k K B B,k E M I,k A A D,k A K K,k B F L,k E A D,k E A E,k D J L,k A K J,k F F I,k F Q D,k J O T,k F R D,k F J A,k D K G,k E B J,k B F Q,k A S G,k F O S,k J G J,k D O O,k D T I,k A O A,k I A I,k G F S,k A G J,k B S J,k K B E,k F B T,k G L A,k E A M,k F F K]),
  ([N J M O,P G I K,P O R T,P Q R S,P R S T,N O R S,N J K O,P M S T],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k E E O,k K B F,k B F O,k A D I,k A A D,k E M S,k E O B,k G F O,k E B O,k I L T,k F F I,k J A O,k E A D,k E R G,k J A J,k G Q O,k J O Q,k B S O,k E A M,k J A K,k J K D,k J K F,k D I Q,k D R K,k G G J,k G Q L,k G L J,k D G E,k F F M,k I M Q]), ([N E G I,N A B F,N E I L,N M Q R,N B J M,N F K Q,N G I L,N I M O],[k A A G,k A A J,k D D L,k D L D,k G F L,k I L J,k F R E,k D M O,k B T R,k G F J]),
  ([P B F J,N M Q R,N F K M,N E I L,N B J M,N G I L,P Q R S,P R S T,N O R S,P J K T,P K Q T,P K R T,P J O R,P O R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k F D M,k D O R,k D Q J,k A A F,k A E L,k A R R,k E I E,k F B T,k A D I,k E M I,k E M G,k E F M,k A R Q,k E A M,k J F T,k A D G,k J G A,k E M O,k F E D,k F F K,k D T G,k A B D,k D J I,k K B I,k G T S,k B T D,k E O M,k G S S,k B T Q,k D R G,k G K Q,k G K S,k D E L,k F R F]), ([N J K Q,P E G I,N E F K,N B F J,N D E L,N F K M,N M Q R],[k A A A,k A A G,k A A O,k A A Q,k A A F,k J F T,k E F M,k B O G,k J G A,k D T D,k K A O]),
  ([P E G I,N F K M,N E F K,N B F J,N D E L,N O R S,N I K Q,P Q R S,N M Q R],[k A A G,k A A K,k A A Q,k K B K,k A A F,k F O A,k E F O,k J G M,k J G O,k D T I,k K A O,k B F F]), ([P G I K,N O R S,P R S T,P Q R S,P O R T,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K A I,k B B G,k B F J,k D M I,k A O G,k A A F,k A D I,k E M I,k A A D,k B F O,k E A L,k A O E,k B I G,k E B A,k E F M,k E F O,k E B M,k E B O,k B M R,k B Q M,k B Q O,k K B G,k B J L,k B L A,k F F D,k F O J,k J L I,k F Q D,k J O T,k F Q T,k A R T,k G S R,k I K M,k A R R,k E R L,k F J A,k K B J,k A R Q,k G O F,k G B G,k G B T,k E M O,k B S O,k B T R,k K B L,k G D M,k D D L,k K A J,k D I L,k B E K,k F J T,k B E J,k E A M,k J G A,k E K S,k F L A,k D E L,k I D L]),
  ([N J K Q,N G I K,P R S T,P Q R S,P O R T,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B R D,k B B F,k B F T,k D Q A,k D Q M,k E A M,k A A F,k E M I,k A A D,k J F T,k A O L,k D G F,k B F S,k E M G,k B M K,k F F K,k F Q I,k J M F,k J O Q,k E F M,k D O M,k D T G,k D A T,k D F O,k D L B,k F K S,k A F M,k A T L,k J G A,k F S A,k E O M,k B D F,k G I B,k D J I,k D R K,k J J M,k A R R,k B K G,k A R Q,k E M O,k I A B,k I A D,k A G J,k B T Q,k B S J,k E S R,k G B I,k E I E,k F B M,k A B B,k B E D,k D R O,k B T D,k B D B,k F R D,k D R G,k G K Q,k G K S,k D E L,k F R F]), ([P B F J,N M Q R,P E G I,P O R T,N O R S,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B R Q,k B S A,k B F J,k D Q J,k D T S,k A A F,k A R I,k F B T,k A D I,k A A D,k B F I,k E F O,k A R G,k J O R,k E R J,k J O T,k E M L,k D T I,k E A D,k A R A,k F B J,k G E B,k E F D,k F A L,k K B M,k I B Q,k D F L,k E B O,k F D M,k A R B,k G Q M,k D J T,k B S J,k J M O,k E S D,k F D I,k E B J]),
  ([P G L O,P D G L,P Q R S,P R S T,P B D J,N M Q R,P A B F,P O R T,P E G I,N O R S,P D G I,N D F J,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A M,k F F S,k G Q M,k D Q J,k A A F,k D O O,k B F F,k E F O,k G O E,k F O J,k G R K,k A D Q,k E T M,k G R M,k E B O,k A S S,k I M S,k J B S,k A S R,k E M S,k E O I,k E J D,k G T K,k G G R,k E B J,k A G J,k G J K,k I B B,k E J E,k E Q R,k I G S,k G Q A]), ([N G L O,P O R T,N J Q R,N O R S],[k A A A,k A A B,k A A G,k A A Q,k D T I,k D Q J,k D T S,k B O R,k J G J,k J O R,k J J K,k F I J,k B K R]),
  ([N M Q R,P O R T,P R S T,P Q R S,P E G I,N O R S,P D G I,P A G I,P J K Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k K B Q,k D M I,k D Q J,k A R I,k A D I,k A A D,k G B G,k F R Q,k G B I,k F O S,k E R J,k F R G,k B S J,k K B S,k K B R]), ([P O R T,P O S T,P R S T,P Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K A G,k B F J,k D M I,k D Q J,k A A F,k A D I,k A A D,k K B M,k B F I,k E F M,k K B O,k D A R,k D F L,k D K T,k A R I,k E R J,k F O A,k K B T,k F O S,k D Q S,k E M F,k F F M,k F Q L,k K B S,k A D F,k G L J,k G A A,k G B G,k G B I,k E B O,k D E J,k B S J,k I D G,k G Q M,k E O B,k J A O])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P D G L,N D E L,P E I K,P R S T,P Q R S,P O S T,P G L O,N F M O,P F O R,N E F Q,N D F K],[k A A A,k A A J,k A A M,k A G J,k G Q R,k I A I,k A T M,k E O B,k J A S,k J A T,k J B D,k E A K,k I G J,k K A F,k D R A]), ([P J K Q,P G L O,P Q R S,N F M Q,N E M Q,N B F J,P O S T,P R S T,N O R S,N B M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B F J,k D M I,k D O R,k D Q J,k A A F,k A R I,k A D I,k G L F,k A A D,k B F I,k G B G,k A O D,k I L S,k E F M,k A Q I,k A R G,k F O S,k D E J,k I M B,k A F O,k B A E,k F M D,k G L G,k J G J,k D L L,k G I E,k I L E,k D O O,k G B F,k D K L,k G I G,k D D L,k K D B,k B S J,k G B I,k D A A,k D F L,k D G B,k A B R,k I E I,k I D E,k E K I,k J A K,k J B D,k J K F,k I G G,k D G E]),
  ([P G L O,N K M S,P Q R S,N F M Q,P F K M,P J K M,P R S T,N E M Q,P O S T,N O R S,N B M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k B R D,k K B A,k B F J,k D O R,k D Q J,k A D I,k E M J,k A A D,k K D D,k B F I,k A O D,k E A M,k F Q I,k J M F,k J O Q,k A T L,k B K L,k E R M,k F J O,k G Q R,k K A J,k B S J,k I B S,k G B I,k D F L,k D G B,k F G I,k J I R]), ([P M Q R,N O R S,P R S T,P Q R S,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k F F M,k F I E,k F Q L,k F Q T,k F R D,k J Q T,k D Q J,k E M I,k E A E,k I L S,k D J M,k F M M,k A Q T,k K D E,k D T G,k D T I,k J F T,k J G J,k A R I,k F O S]),
  ([N J K M,N K R T,P O S T,P D G L,N D J K],[k A A G,k D I R,k G O K,k A A F,k J Q E,k D T A]), ([N G L O,P O S T,P Q R S,P R S T,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D T I,k K D F,k D B I,k D Q J,k D T S,k E A A,k A A D,k D T G,k B D J,k F J F,k J G F,k J L R,k B L J,k J F T,k B B R,k A R I,k B J R,k B G A,k F O S,k F I F,k J G J,k J G I,k F I J,k G A B,k J L O,k E T O,k D B G,k D G Q,k D M B,k G S L,k A D B,k A L I,k B S R,k G A F,k G A T,k I E G,k E J T,k E L S,k E O I,k G L R,k I Q E,k J B L,k D I T,k K D G,k A R A,k I Q D,k J B Q,k J M T]),
  ([N F M O,N D E I,P D G L,P G L O,N E F M],[k A A Q,k I A I,k I A K,k A G J,k A G R]), ([P E G I,P F M O,P O S T,P M O R,P F J M,P Q R S,P I J Q],[k A A A,k A A B,k A A J,k A A M,k D Q J,k E M R,k I E G,k G T K,k E O F,k E O I,k I Q F,k J D G,k E B G]),
  ([P I J Q,P D G L,P J L R,P Q R S,P R S T,P M O R,P O S T,N K M O,P F J M,P G L O],[k A A A,k A A B,k A A G,k A A J,k A A M,k E A D,k B F J,k D M I,k D O R,k D Q J,k A A F,k A A D,k B G B,k E Q J,k A O D,k B B T,k I L S,k B F F,k B D L,k E M S,k K D J,k B A I,k K D K,k A G B,k B S G,k G E Q,k G J D,k G L I,k F E K,k F E O,k G M E,k F E R,k B M A,k E J T,k I O R,k I Q F,k B M I,k A B L,k A I S,k D O F,k D S D,k E A R,k E S M,k D L L,k E O T,k B T O,k F T F,k G A D,k D E Q,k I G O]), ([N M O S,N F Q R,P Q R S,P R S T,P M O R,P D G L,P G L M,N E F Q,P F M O,N E G I,P E G J,P J K M],[k A A A,k A A B,k A A J,k A A K,k A A M,k B Q I,k B A I,k B F J,k A R A,k F M F,k A D I,k E M R,k A A D,k B A K,k B F I,k I Q F,k B M A,k E D D,k E R R,k G T O,k D K T,k D O F,k D S D,k B M I,k D G F,k G O O,k E O T,k D S A,k B S G,k B T O,k I G O,k G D D,k G E M,k D E Q,k G L L,k G M E,k F T F,k E J T,k A B L]),
  ([N B F M,N E G I,P D G L,P G L M,P F J M],[k A A A,k A A B,k A A J,k A A M,k G E Q,k A E Q,k D M I,k A A D,k G B G,k B S G,k A G B]), ([P F M O,N E G I,P Q R S,P R S T,P M O R,P D G L,P G L M,P J K M,P J L R,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B A I,k D K R,k A R A,k F M F,k B Q B,k A O E,k K D O,k F E K,k F E O,k G K B,k G M E,k B M A,k F E R,k E J T,k B M I,k I Q F,k E A R,k D S D,k I O Q,k D L L,k E O T,k K D M,k B T O,k G A D]),
  ([N E G I,P D G L,P J K M,N M Q R,P Q R S,P R S T,P M O R,P G L M,P J L R,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K D Q,k B F J,k D M I,k I L E,k B F I,k A I O,k D B L,k D K T,k A G B,k A D J,k G B G,k E S I,k F B J,k E D E]), ([N E G L,N D E G,P D G L],[k A G K,k A G J]),
  ([N F M O,P F J O,N M Q R,N O R S,P G L O,P E G L],[k A A A,k A A B,k A A G,k A A J,k A A M,k I A I,k D Q J,k E M S,k I L B,k I M S,k E B O]), ([P B F M,N I J M,P F J M,P Q R S,P R S T,P M O R,P F M O,P O S T],[k A A O,k F E K,k B Q B,k E B G,k G K B,k I Q F,k F E R])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N M O S,P D G I,P E I K,N J Q R,P Q R S,P R S T,P M O R,P F J M,N D F M,N I J M,N I M O,N K M O],[k A A J,k A A M,k A A O,k B Q I,k E B G,k D R E,k B M A,k E D D,k B Q B,k I Q F,k B M I,k G O O,k E O F,k F E R,k D R A,k I F J,k I I Q,k G M L,k G I S]), ([P D G L,N J Q R,P R S T,P J K M,P O S T,P Q R S,P M O R,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J L B,k K D F,k K D I,k B F J,k D Q J,k A A F,k A R A,k A D I,k A A D,k B Q B,k F F T,k B F I,k B F F,k B I G,k E R G,k B O O,k G Q M,k E B D,k K D L,k K D R,k J G K,k E O M,k K D S,k I A R,k K D T,k E M R,k E R Q,k G T K,k G T M,k B G D,k E B J,k K E A,k A I O,k E B O,k G E G,k G E Q,k D E J,k A A T,k K E B,k B T K,k F O K,k J D G,k G R K,k I B B,k E O I,k E Q R,k D E Q,k G Q A,k I F F,k I G S,k E D E,k F E R,k G F G,k G J K,k D A R,k F R G]),
  ([N D E G,P J L R,N B F Q,P B D G,N G M O,N M Q R,P J K M,N E F M,N B F M,N J M O,N E G I],[k A A A,k A A B,k A A J,k A A M,k A A Q,k D E F,k D D L,k D I A,k A A D,k J E M,k G E M,k D G F,k G T O,k D D S,k J F K,k G J E,k G J Q,k G R E,k G B E,k B S O]), ([P I K M,N E G I,P O S T,N B F M,N D E L,N J M O,N G M O,N B F Q,P B D G,P J K M,N E F M,N M Q R,P R S T,N E F Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D K R,k B F J,k D I A,k D M I,k E A A,k G F E,k A A D,k A O E,k B F I,k G B G,k D K T,k D E J,k F I L,k F I O,k J O M,k E B D,k K E E,k G B F,k G E F,k D L L,k D L O,k I A O,k I A Q,k E D J,k A G Q,k F J Q,k B S O,k E A K,k G E R,k J M Q,k E B J,k F K G]),
  ([N E G I,N B F Q,P B D G,N G M O,N M Q R,P J K M,N E F M,N B F M,N J M O,N O R S,N K M S,P O S T,N D E L,P R S T,N E F Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K E F,k D K R,k B F J,k G F E,k E D E,k J I M,k A O E,k B O O,k F J L,k E B D,k D L L,k K E E,k G B F]), ([P F Q R,N J M O,P O S T,N E F Q,P J K M,P G I M,N E F M,P B D G,N G M O,N B F M,N O R S,N K M S,N D E L,P R S T,P Q R S],[k A A A,k A A B,k A A K,k G E L,k E L S,k F E R,k K D F,k B F J,k D Q J,k K E G,k B F I,k G T K,k I E J,k D F L,k E B J,k G T L,k E D E,k F M J,k I F F,k J K L,k D A Q,k D G A,k G A R,k I B A]),
  ([P E G I,N D G I,P J K M,P R S T,N M Q R,N F Q R,N E F Q,P G I M,N E F M],[k A A A,k A A B,k A A K,k I G G,k I E J,k B F J,k D G E,k B F I,k J K M,k D F L,k F M J,k G T L,k E D E]), ([N I K M,N B F J,N E G I,N F Q R,P J K M,N O R S,N M Q R],[k A A A,k A A G,k A A K,k A A O,k D L A,k E D E,k D K R,k A A F,k A O E,k E F M,k F J L,k B L K,k K A J,k F I Q,k I Q E,k E D K]),
  ([N G J K,N E G I,N J M O,N B F J,P B D G,N B F M],[k A A B,k A A J,k A A Q,k D G F,k D L L,k G E M,k G B F,k J E M,k D D L]), ([P M O S,P F M O,P J K M,P B D G,N O R S,P O S T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B Q Q,k F E K,k F G B,k J D G,k K D F,k B F J,k D I A,k D M I,k D O R,k D Q J,k A A F,k A Q B,k A R A,k A A D,k B Q O,k G F E,k E O I,k B F I,k A O D,k B I G,k A O F,k A Q E,k F O K,k F M M,k G B G,k G B I,k A O M,k F M A,k D F L,k F L I,k D E L,k D F Q,k A M F,k G E K,k K E I,k K E J,k K E K,k K E L,k B D D,k F I L,k B E E,k I O Q,k G E O,k E A R,k B M Q,k J M S,k F K T,k F K G,k G Q T,k E B J,k B S O,k G E R]),
  ([P G J K,P J K R,N G Q R,N M O S,P F M O,P B D G,P Q R S,P R S T,N M Q R,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J F J,k B E E,k D I A,k D O R,k A A F,k I M R,k A O D,k E F M,k I O Q,k F K D,k E O F,k F E R,k D O F,k E B G,k A F I,k G J E,k G E I,k D G T,k D E Q,k I E T,k I I D,k G M I,k G I R]), ([N J M O,N E G I,P Q R S,P R S T,P J K R,P M O R,P F M O,P E G J,P B D G,P D G J,N M O S],[k A A B,k A A J,k A A M,k A A O,k D O F,k D S D,k B Q B,k E O T,k G E M,k B T O,k G K B,k G L K,k G M E,k F E R,k E J T,k A B L,k G A D,k F T F,k I G O,k D E Q]),
  ([N E G I,P D K M,N J Q R,P B D K,P G K M,N K R S,N G K L,P B D G,P Q R S,P R S T,P E G J,P F J M,P M O R,P F M O,P O S T,P D G J,N M O S],[k A A A,k A A B,k A A J,k A A M,k A A O,k E A R,k D B I,k B Q B,k K E Q,k E M A,k F D D,k I Q F,k K E A,k G B F,k E L S,k E O F,k G E O,k D E B,k I F J,k D G L,k G F B,k G D I,k I I O,k B T A,k G A I]), ([P F M O,N J Q R,P R S T,P M O R,P O S T,P Q R S,N G Q R,P J K M,N O R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k J L B,k K D F,k K E D,k B F J,k D Q J,k A R A,k E M R,k A A D,k B Q B,k B F I,k B S J,k K E M,k B M A,k B Q I,k D J E,k D S O,k E D D,k B M I,k E A R,k K E O,k B D S,k D G F,k D L L,k A I R,k B D R,k A J K,k B S T,k K E R,k G T K,k G T L,k E B G,k D F L,k F D D,k G B I]),
  ([P E G I,P G I M,P J K M,P O S T,N D G I,N M Q R,N F M O,N E F M],[k A A A,k A A B,k A A K,k A A M,k A A Q,k A G A,k I A F,k B F J,k I A K,k D G A,k B F I,k B T R,k D F L,k G T L,k E D E,k J J S,k F M J,k J B I,k J K L,k E K K,k I E J]), ([N B F M,P B D G,P J K M,P O S T,N M Q R,N F M O,P B D I,P B D K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D B T,k G G M,k D D F,k D I A,k D O R,k D Q J,k A R A,k G F E,k G E E,k D J F,k A D O,k G E R,k A O D,k A Q E,k F O K,k G B I,k G E T,k E B J,k F M A,k D F Q,k K E T,k K E L,k B E E,k F J L,k F J Q,k F K G,k D I T,k J M Q])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P G J K,N E I L,P D E G,N M Q R,P B F M,P O S T,P K O Q,P J K M,P J K Q],[k A A A,k A A B,k A A G,k A A J,k B E E,k D M I,k D O R,k A O D,k F B A,k F J L,k F J Q,k I M B,k E A K,k J M Q,k E I T,k F K G,k F R E,k E B J,k B T R,k E Q I]), ([N E G I,P B F M,N M Q R,P J K M,P O S T,P J K Q,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k B F J,k A R A,k I L E,k B F I,k A L I,k D D L,k D K T,k A L G,k I L D,k E D J,k K F B,k D G F,k D L L,k A G F,k E O T,k G B F,k E Q M,k D S F,k F B J,k F B O,k F D I,k D O B,k J M Q]),
  ([P J M Q,N K M Q,P O S T,P F J M,P B D G,N O R S,P Q R S,P R S T,P E G I,N F M O,P B F M,P F J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k F O L,k A S I,k B F J,k D Q J,k A Q B,k I L E,k E D E,k A F I,k E M S,k B F I,k E O M,k F E R,k G T L,k B D A,k D F L,k D E B,k G B I,k I A G,k F D I,k D S S,k J M Q,k I Q A,k D Q R]), ([P I J M,P J K Q,P R S T,N M Q R,P B D G,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B F J,k D Q J,k B F I,k E S D,k G T K,k D F L,k E M S,k E O B,k I L T,k I M Q,k J A K,k D G E,k J K F]),
  ([P J K Q,P J K M,P O S T,N O R S,P Q R S,P R S T,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K D F,k D O R,k D Q J,k D T S,k A Q B,k A R A,k A R I,k A A D,k A O D,k A O F,k A Q E,k F O S,k A O O,k K E D,k F L L,k B S J,k K E S,k I L E,k I L F,k A I L,k A J B,k B S O,k B S T,k K F A,k K F D,k K F F,k E B J,k A S I,k K F E,k A F I,k E M S,k F B J,k F E R,k G B I,k I Q B,k K E T,k D F Q]), ([P J K M,P O S T,N O R S,P Q R S,P R S T,P M O R],[k A A A,k K D F,k K F G,k B J O,k E A M,k J L A,k B M D]),
  ([N J K Q,P B F M,P E G I,N M Q R,P G L O,P K M Q,P Q R S,P R S T],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k D Q A,k D Q M,k E A M,k A A F,k E M G,k E O M,k E M E,k F F K,k E F M,k A F L,k G L D,k J G A,k G F O,k D J I,k D A L,k D K G,k I A I,k I A K,k G B B,k B T Q,k A B B,k B T B,k B T D,k G G E,k D R G,k G K Q,k G K S,k D E L,k F R F]), ([P K Q T,N E G L,P E G I,P B F K,P J K Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k D Q J,k A R I,k F B T,k A D I,k A R G,k G B J,k A D G,k E I M,k B T B,k A B D]),
  ([P B F M,P E G I,P M O R,P K M O,P O S T,P Q R S,P R S T,P J M Q,N M Q R,P G L O,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B O T,k K F J,k D Q J,k A A F,k A R I,k B F F,k A R G,k A S I,k F O S,k E M L,k A F I,k E M S,k F E R,k I Q G,k A F B,k D A K,k G S S,k G S T,k K F K,k J Q A,k D K E,k D R E,k E I Q,k J G K,k A B B,k E T R,k B T B]), ([N G I M,P F M O,P G L M,N D F J,P Q R S,P M O R,P O S T,P E G I,N J Q R,N M R S,N M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k D R I,k D R E,k B F J,k D Q J,k A A D,k B I L,k J G G,k J G K,k B F I,k I E G,k K D K,k A F S,k E O F,k E O I,k G O E,k E R D,k I O O,k J B L,k B S J,k E S F,k D F L,k D G A,k I J J,k J K G]),
  ([N K Q T,P J K Q,P Q R S,P R S T,P M O R,N J K M,P E G I,P G L M,P O S T,N E F M],[k A A A,k A A J,k A A K,k A A M,k A A O,k B F L,k E A D,k E A F,k A R I,k A D I,k E M I,k A A D,k B Q B,k J Q A,k J Q B,k F O S,k E R J,k D K E,k E B G,k K F M,k A L K,k G S O,k G T I,k I Q F,k E Q Q,k E O F,k F E R,k I E T,k I F J,k G J S,k D G T,k G M L,k G D F,k B S G]), ([P J K Q,P E G I,N J K M,P M O R,P Q R S,P R S T,P O S T,P G L M,N B F M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D M J,k D Q K,k E A D,k A A F,k A Q B,k A R I,k G E E,k B Q B,k A K R,k F R B,k B I G,k A O F,k A R G,k F O S,k K F O,k G T M,k F K Q,k E M L,k B K S,k F B T,k F G T,k J B K,k B K R,k G B G,k B E A,k E O I,k F G F,k J G J,k J G K,k D O O,k D E L,k A O B,k A L J,k G E K,k I E T,k K A O,k F Q E,k D D E,k D R E,k D S D,k G T I,k I F J,k E L I,k F A I,k F T D,k G D J,k B T K]),
  ([P G I M,N D F M,P G L O,P R S T,P E G I,N E F Q,P O S T,P J M Q,P Q R S,N I J M,N B F M,N F K Q,N F K M],[k A A G,k A A J,k A A K,k A A M,k A A O,k I E J,k B B O,k G S S,k A A F,k E M I,k A A D,k A K T,k E M O,k E F M,k G S O,k I E M,k J A F,k A E Q,k I L R,k J A A,k I G G,k D S D,k J K M,k J A E,k D G E,k G Q S,k G B I,k B S J]), ([N F Q R,N F K Q,P I M Q,N I M O,P M O S,P O S T,N D E G,N B F M,P D G I,N L R S,P G L O,N B K Q,N D E L,P I L R],[k A A A,k A A B,k A A J,k A A K,k A A M,k D O R,k D Q J,k E M I,k G K J,k A A D,k E M G,k I G K,k D J I,k A G Q,k A E I,k B S O,k G K M,k G R F,k B S J,k D G R,k G B I,k I G I,k A E Q,k B T Q,k D J L,k J L J,k A R R,k E I E,k A R Q,k F R F,k E K D,k D E L,k I D B]),
  ([P E G I,P O S T,P G L O,N M Q R,P Q R S,P R S T,N O Q T,N J K M,P M O R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k E E F,k B O T,k B F L,k D O S,k D Q K,k E A D,k A A F,k A D I,k E M I,k E B J,k E M G,k E O M,k B F F,k B I G,k K F L,k D D A,k G E E,k K F Q,k G T M,k E A M,k J F S,k J F T,k J G A,k F F K,k F Q I,k D O L,k J Q J,k D J I,k G K J,k G K K,k A T F,k G E K,k D R B,k A E I,k K F R,k D F Q,k D R E,k D R G,k K F S,k J A F,k E M O,k G S T,k I D B,k K A O,k B T Q,k D E L,k A E Q,k F R F,k D J L,k E I E,k J L J]), ([P B F J,N B F Q,N M Q R,P Q R S,P R S T,N E G I,N B F M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A E S,k A E M,k A E Q,k A A F,k G K A,k E M I,k A R F,k B I G,k E F M,k D J O,k G S R,k I K M,k J G A,k J L L,k K B I,k E I E])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N F J M,P G I M,P R S T,P Q R S,P K M O,P O S T,N M Q R,N B F J,P M O R,N G Q R,N A F Q,N B F Q,N D G L,N E G I,P E I M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k J F O,k D K R,k A A D,k B I F,k A O E,k I K M,k A I L,k D D L,k B S O,k G B F,k G D M,k D L L,k D I K,k D I L,k J Q A,k I L J,k F J T,k F Q I,k E A M]), ([P M O S,P J K Q,N B F J,N B F M,N E G I,P F J M,P O S T,P K M O],[k A A A,k A A G,k F O K,k J Q A,k D K R,k B J K,k A O E,k K A J,k F J T]),
  ([P J K Q,N I M O,N B F J,N B F Q,P K O Q,N J K M,N D F Q,N E G I,N B F M,P F J M,P O S T],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k B F L,k D K R,k E A D,k A A D,k E D S,k B I F,k A O E,k K G D,k D I K,k E B G,k F K D,k G R T,k B S S,k G J J,k G O L,k B S O,k G D R,k G D T,k G K D,k G K G,k K A J]), ([N I M O,N B F Q,P Q R S,P R S T,N E G I,N J K M,N D F Q,P O S T,N M Q R,P M O R,N A F Q,N D G L,P F M Q],[k A A A,k A A G,k A A J,k A A O,k A A Q,k D L D,k E E F,k B O T,k A F I,k B F L,k D K R,k D M J,k E A D,k B I F,k A O J,k B L K,k K G A,k B G D,k E B J,k A O E,k A Q A,k G B G,k E B M,k F L L,k D E L,k K G B,k K G E,k B K J,k E A M,k K A J,k F Q I,k A T F,k I L L,k I L R,k I K Q,k D L O,k D D L,k E O S]),
  ([P F Q R,P M O R,P Q R S,P R S T,N E G I,N J K M,P O S T,N M Q R,P G L M],[k A A A,k A A J,k A A K,k A A M,k E L S,k F E R,k F F O,k B A L,k B O T,k D I B,k D M J,k A A D,k B A M,k A F I,k K G A,k G B G,k A G B,k B S G,k G E Q,k K G F,k G R S,k J G A,k B S Q,k A R I,k G J G,k F O S,k J G K]), ([N B F J,P J K Q,N F Q R,N I J M,P K M O,P O S T,P M O R,N E G I,N J K O],[k A A A,k A A G,k A A J,k A A M,k A A Q,k I Q G,k D K S,k K A J,k D M K,k A A F,k A A D,k A O E,k G B G,k B I G,k F J T,k I O Q,k A G B,k I K Q,k J Q A,k J G G,k A I O,k E B G,k D I K,k A I L,k I Q F,k B S O,k G D M]),
  ([P J K Q,P M O R,N F Q R,N I J M,P K M O,P O S T,N E G I,N J K O,P Q R S,P R S T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I Q G,k D K S,k K G I,k A A F,k A R I,k A D I,k B Q B,k A O E,k E I A,k F B T,k B I G,k F D O,k E R J,k J Q A,k I K Q,k E B G,k D D L,k F D D,k G O A,k D M F,k I O T,k J F D,k B T F,k E Q A,k F B B,k D L L]), ([P B F J,P M O S,P O S T,P A B F,N A K M],[k A A J,k A A K,k A A M,k F T S,k E I E,k E M I,k J L J,k D J L]),
  ([P O S T,P Q R S,P R S T,P Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D A,k D O R,k D T T,k A A F,k A A D,k B R G,k B R O,k A O D,k E M G,k F R A,k B I G,k E F M,k E F Q,k K D F,k K D I,k K F I,k B F F,k B F L,k E A D,k E A E,k E A F,k K F T,k E B J,k B L M,k K G G,k I Q E,k I Q G,k K G J,k I K Q,k E A M,k J G A,k A L I,k D B L,k D D L,k E M E,k F F K,k F Q I,k D J I,k D L D,k A L G,k D M D,k A D J,k A D E,k A F L,k I L L,k A O I,k I L J,k G K L,k G F Q,k G G F,k I L O,k D I L,k D M O,k A I L,k D M F,k G F R,k B S O,k B T R,k F R E,k K G K,k G B F,k G D M,k D L O,k F O K]), ([N E G I,N F K Q,N B F J,P Q R S,P R S T,N G I L,P K M T,N I M O,N J K O],[k A A A,k A A G,k A A J,k A A M,k A A O,k A L I,k D D L,k D L D,k K A J,k D K R,k D M K,k A A D,k E D S,k A L G,k G B F,k I L J,k B B F,k A O E,k G B G,k F I O,k F J O,k A G R,k B F K,k E A E,k A G Q,k F R D,k B S O,k D I L,k E B J,k G D M,k I L L,k I L R,k D L O]),
  ([N J K M,P F J M,N B F J,N D E L,P E G I,P J L R,P R S T,P Q R S,N J K Q],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k B F L,k D Q K,k E A E,k E A M,k A A F,k A A D,k J F T,k A Q F,k F R D,k F F K,k F Q I,k E F M,k D T G,k E B J,k G K J,k A T I,k I L Q,k I L R,k K B K,k E M O,k J A A,k J A F,k I G G,k I G Q,k A G T,k B S R,k G K O,k G R K,k B S J,k G B I,k D F Q,k D G E,k I E J,k J K M]), ([P F J M,P E G I,N B F J,P Q S T,P Q R S,P R S T,N F K O,N J K Q,N D E L,P J L R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B S B,k K G O,k D Q M,k E A M,k B F J,k A D I,k A A D,k J F T,k A Q T,k B J T,k F Q I,k J O Q,k B F I,k D T G,k E M J,k J M R,k E R M,k I B S,k B R A,k G Q R,k F M M,k B S J,k G B I,k D F L,k D G B,k F G I,k J I R]),
  ([N J K Q,N B F J,P Q S T,P Q R S,P R S T,N O Q T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B R L,k D Q M,k E A M,k E A Q,k B F J,k A A F,k E M I,k A A D,k J F T,k F F K,k F Q I,k J M F,k J O Q,k E F M,k D O M,k D T G,k J Q J,k A F M,k A T L,k B K L,k J G A,k B F F,k E B D,k G I B,k I L A,k K G M,k K G Q,k A Q S,k D B Q,k G S O,k J T E,k D F Q,k B S J,k G B I]), ([N F J M,P E G I,P G I K,P Q R S,P R S T,P M O S,P M O R,N J Q R,N B F J,N E F K,N D E L,P G L M,N D F J],[k A A A,k A A G,k A A K,k A A M,k D B Q,k D B R,k D B J,k B B G,k A K A,k A Q S,k F Q S,k F Q T,k A D G,k G B J,k G S Q,k K A O,k K B L,k B T B,k J G G,k I E I,k F O E,k E G M,k J J F,k I O K]),
  ([P I M O,P E G I,P R S T,P G I K,P Q R S,P M O R,P F I M,N K Q R],[k A A J,k A A M,k I Q B,k J G O,k E O F,k I E I]), ([P J K M,N A F Q,N J Q R,P E G I,P A D E,N D G I,N I M Q,P R S T,P K M Q,N E F Q],[k A A B,k A A K,k I F F,k F M J,k D E Q,k J K M,k G A L,k D G E,k I I M])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P F Q R,P E G I,P J K Q,P G I M,N D G I,P R S T,P Q R S,N D G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k E L S,k F E R,k F G D,k F Q R,k J B D,k J B E,k D F K,k B F J,k D O R,k A A F,k A R I,k A A D,k G A S,k I E J,k E O B,k E O E,k A K T,k B F I,k E F M,k A Q I,k F O S,k F S G,k I B K,k I E L,k D F L,k F M D,k A I L,k D A A,k D B D,k D G F,k G T L,k D G B,k B S O,k A B Q,k A B T,k I D E,k G A O,k F Q L,k D I L,k E D E,k K I A,k D I R,k G T I,k I F K,k A G S,k G J S,k G D K,k D E R,k F R I,k G A J]), ([N E F Q,P G I M,P R S T,P Q R S,N F Q R,P E G I,N D G I,P J K M,P J K Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k I G G,k B F J,k D O R,k E O Q,k A R I,k D A D,k D G E,k B F I,k A Q I,k A B R,k D F L,k F M D,k I E I,k D G B,k J K F,k J A K,k E K I,k I D E,k K E J,k F Q L]),
  ([P E G I,N D G L,P J K Q,P Q R S,P M O R,P R S T,N B F J,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k F Q R,k B F J,k D O R,k D Q J,k A A F,k A R I,k A D I,k A A D,k B F I,k E O M,k D G M,k A R G,k F O S,k E R J,k B S J,k A G I,k E M L,k G B I,k D F L,k K G S,k A Q E,k K G T,k D F Q,k K A O,k K I B,k I Q G,k E A D,k I Q D,k K I D,k E O I,k G L F,k J B I,k F F M,k K F F,k E B J,k A S I,k E M S,k G T L,k E D G,k J K A,k J D K,k D G E,k I F O]), ([N D E G,P J K M,N B F J,P B D G,P M O R,N E G I,P Q R S,P R S T,P E F Q,N G J L],[k A A G,k A A K,k A A M,k A A Q,k B T O,k D D L,k F G D,k D D S,k A R A,k G A D,k I L E,k I Q F,k E J T,k E K E,k G M E,k G T O,k K E L]),
  ([P J K M,P E F Q,P J K Q,N B F J,P B D G,P M O R,N E G I,P Q R S,P R S T,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k F G D,k D K R,k B F J,k E A A,k E O I,k G L F,k A O E,k G B I,k B F I,k J B I,k F F M,k D F L,k J O M,k K E K,k E B D,k F I L,k I O R,k K I F,k G B F,k D L L,k I M B,k I O Q,k E A R,k J M S,k B A R,k B A S]), ([P E F Q,N D G L,P M O R,P R S T,N B F J,N O R S,P M O S,P J K Q,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k F G D,k K I E,k D M I,k D O R,k A A F,k A R I,k E G K,k E O I,k G B G,k A O D,k B I G,k A R G,k B S J,k J B K,k E M L,k K I G,k B F L,k E A D,k E A F,k I Q G,k J M G,k J Q B,k I K Q,k I Q E,k E B K,k A I L,k D D L,k K A J,k I O S,k B S O,k G B F,k I O Q,k D L O,k E A R,k J G G,k I Q F,k J D D,k D E L,k G D M,k I F M,k D I M]),
  ([N F Q R,P B D I,N B F J,N M R S,N E F Q,P M O R,N D G J,P J M R,P G J K],[k A A A,k A A B,k A A G,k A A J,k D M I,k D O R,k G B G,k A O D,k I O Q,k I O S,k J G G,k D G G,k D E L,k I Q F,k I G L,k G D M,k D I M]), ([P D E G,N G K M,N M R S,P M O R,P J M R,P J K Q,P G J K,P Q R S,P R S T,N B F J,N E F Q,N D G J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k B E I,k B B F,k D I A,k D M I,k D Q J,k A A F,k A A D,k B E G,k F Q M,k A O G,k G B G,k G B K,k B I G,k E Q D,k A O R,k G T G,k F L L,k A G R,k B T R,k A G Q,k F R E,k B S O,k K I J,k E J E,k E L S,k G I R,k G J G,k G K D,k I I F,k J G K,k D E L,k I I B,k D I M,k G D G,k G D S,k G J S,k G A K,k D E Q,k F R R]),
  ([N J K M,P G J K,P R S T,N E G I,P M O R,P J K Q,P Q R S,N B F J,N E F Q,N D G J,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B E I,k I E L,k B B F,k B F L,k D I B,k D K R,k E A D,k E A F,k B F J,k E A A,k A A F,k A A D,k B Q B,k B E G,k A O G,k A O E,k B I G,k I F K,k A O R,k F K Q,k F J T,k F L L,k B E Q,k J O S,k J Q B,k E B D,k E B K,k K I K,k B T O,k D D S,k D E B,k D E G,k I O R,k A L T,k E L S,k F E R,k G A M,k G J O,k G M T,k G B E,k B S O]), ([N D E G,N A F Q,N E G J,P I K M,N B F M,P J K M,N E F Q,N E G I,P J L R,P B D G,N M Q R,N B F Q,N J M O,N E F M,N G Q R],[k A A A,k A A B,k A A J,k A A M,k A A O,k A G G,k K E E,k D E G,k B F J,k D I A,k A A D,k E E L,k D E Q,k B F I,k I E T,k G F D,k G M J,k B S M,k D A I,k G B E,k F R J,k G A G]),
  ([P B D I,N I K R,N K M Q,P R S T,N M Q R,P G J M,N B F M],[k A A A,k A A B,k A A G,k E D E,k D I A,k D O R,k G E S,k G E R,k A O D,k D I G,k E B J,k J M S,k F K G]), ([P F Q R,N K M Q,N O R S,P R S T,P G J M,P J K Q,P B D G,P F G M,P Q S T,P J L R,P E I K,N E G J,P J K M,N E F Q,N E G I,P F M Q,P F O Q,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k A K M,k A Q A,k B S B,k E L S,k F E R,k F Q L,k D K R,k B J D,k E A A,k A A F,k A A D,k F L L,k K G L,k A D A,k A F I,k D O J,k E D E,k A O E,k E F M,k B R Q,k A M T,k G E J,k F K D,k G E K,k K I M,k G I R,k I I A,k I I E,k I I G,k K I O,k A G T,k B T T,k B S O,k B S R,k A G Q,k G Q E,k G E T,k I B D,k I I I,k F T O,k J O E,k D E Q,k D J A,k I I D]),
  ([P G J K,P B D G,N O R T,P J K Q,P R S T,P Q S T,N E F Q,N E G I,P Q R S,N B F J,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k E S O,k B R T,k I E L,k B B F,k D K R,k B F J,k D I A,k D M I,k E A A,k A A F,k A A D,k A O G,k A O E,k G B K,k B F I,k G B G,k E F O,k F J T,k I M B,k I M K,k D E J,k K I L,k J O S,k F Q L,k B E E,k F J L,k I K K,k E B D,k B E B,k K I Q,k I O Q,k I O R,k E A R,k D D S,k F L B,k J M S,k J O E,k E Q B,k F K G,k B F D,k E B J,k I A L,k A G R,k B T R,k A G Q,k F R E,k B S O,k E I T,k G E R]), ([N F Q R,N E F Q,N B F J,N O R T,P R S T,N E G I,P B D G,N G J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k B R T,k K A J,k D K R,k B F J,k D L L,k A A F,k I Q E,k G B I,k B F I,k G B F,k B I G,k E F M,k E F O,k E D K,k J O E,k D F L,k B T O,k D D L,k D S A,k I L D,k I K M,k I G O,k I Q F,k D E Q,k K E L,k F R L,k E I Q]),
  ([N D G L,N B F J,P R S T,P Q R S,N O R T,N O Q T,P Q S T,P M O S],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B R T,k B R L,k K G R,k A A F,k A A D,k B Q K,k B Q E,k A R I,k B I G,k D G M,k B S J,k K I E,k K I I,k F O S,k K I R,k B D S,k D G F,k D L L,k K A J,k K I S,k B D R,k G B F,k E L S,k F E R,k I Q J,k B T O,k D D L,k D E B,k G J B,k A F J,k F J E,k I L E,k J E J,k J F B,k G G S,k J Q J,k A F F,k F M E,k D S J,k D I I,k K E L,k J E O,k B K M,k I F J,k G E O,k F O E,k G M R,k D G L,k G A L,k I I O]), ([N D G I,N B F M,P D G L],[k A A G,k A A J,k A A M,k A A Q,k A I O,k A A F,k A A D,k J E Q,k B S G,k G E Q])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P J M O,P G L O,P R S T,P E G L,N G I L,N L R S,P E I K,P F M Q,P J K Q,P Q R S,P D G L,P M O R,N E F Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A I O,k B L F,k D Q J,k A A F,k A R I,k I E F,k A A D,k B Q B,k B F F,k F O S,k I F J,k G S Q,k G M O,k E L J,k F O Q,k I Q F,k E Q Q,k F S F,k F E R,k G T J,k A A S,k A F I,k G I S,k B K B,k F M E,k B T K,k I I Q,k F O E,k I B F,k D R A,k I I R,k G F G,k E D G]), ([N E F Q,N B F M,P Q R S,P R S T,P J K Q,P D G L,N D E I,N O R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J A,k B R T,k B F J,k D Q J,k A A F,k A R I,k G E E,k A A D,k A F T,k A G B,k B F I,k B I G,k E F M,k E F O,k F O S,k G M G,k K D S,k G T K,k I E G,k D E J,k G T M,k I E L,k J G J,k J G K,k D T I,k J Q K,k B G D,k B F F,k I A I,k E B O,k G E Q,k B A E,k A A T,k F Q L,k K J B,k B T K,k E B J,k G R K,k I B B,k A M S,k E Q R,k A M O,k A M R,k G Q A,k I G S,k E L S,k F E R,k G A Q,k G I T,k G J A,k G J K,k A B A,k G M S,k G Q F,k F R G,k B T M,k I F K,k G J T,k D A R,k D R M,k G E D,k G K F,k E D E]),
  ([P M R S,P F J M,N E F M,N O R S,P F O R,N I J M,N F Q T,P R S T,P E G L],[k A A Q,k F O Q,k J D K,k J G I,k B A F,k D T I,k I A I]), ([N J M O,P B F Q,P R S T,P Q R S,N O S T,P D G L,N B F J,N B F M,N F Q T,P F O R,N F Q S,N E Q R,N F Q R,N E F K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k B R R,k D B Q,k A F G,k K J A,k J D L,k B F J,k D M I,k D O R,k D Q J,k A A F,k A D I,k G E E,k A A D,k E E Q,k F F M,k B F I,k G B G,k A O D,k G B I,k I O J,k B I G,k A D G,k A F T,k A G B,k A O M,k A A T,k A E A,k K D S,k G T K,k G T M,k I O T,k E B J,k K J E,k B T K,k D D B,k E B K,k A S J,k J D B,k J I L,k D T K,k B F E,k G R K,k I B B,k G S T,k E Q R,k I Q G,k D E Q,k E A D,k G F D,k I J L,k E D G,k G F G,k D A R,k F R G,k F R K,k G L S,k A B E,k E J T]),
  ([N B F M,N B F J,N O S T,P R S T,P Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B R R,k B R J,k D M I,k D Q J,k A A F,k A D I,k E M I,k G E E,k A A D,k B R T,k K G R,k G B G,k E F M,k E F Q,k E F R,k A D G,k A R I,k B J E,k E R J,k K I T,k A R G,k A S A,k K J A,k K J D,k E M L,k E M Q,k G B I,k A E B,k A K O,k E O F,k E O G,k E O I,k G I O,k G I Q,k D K B,k B S K,k F A M,k B A D,k I O J,k J B K,k E T O,k E O D,k G S K,k D K L,k K J F,k I Q F,k A Q S,k A R S,k G O E,k D J S,k G B T,k B F E,k J Q B,k D E S,k D T K,k D T F,k J I L,k I F L,k J D B]), ([N G L O,P E G L,P Q R S,P R S T,P D G L,N J Q R,N O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B R R,k D T K,k D B I,k D Q J,k A A D,k D T J,k F J G,k J G F,k J G J,k A I O,k A L I,k A R K,k G A B,k I E G,k E T O,k E O I,k G S J,k J D B,k J I L]),
  ([N M R S,N F Q R,N O R T,P R S T,N B F J,P Q R S,P B F M,P E G L,P G L O,P F J O,N K M S,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B R T,k B Q R,k B M I,k E D G,k E E G,k B F J,k D O R,k D Q J,k A A F,k E Q F,k A D I,k A A D,k B Q T,k E A R,k B F I,k A O D,k E F M,k E F O,k K D T,k B J G,k I O Q,k E I Q,k E M R,k E R Q,k I O R,k F R Q,k D A R,k G O O,k G T L,k B S G,k K I F,k K I S]), ([N F Q T,P E G L,P Q R S,P R S T,N B F J,P Q S T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k J D M,k B B E,k K G L,k B F J,k D M I,k D Q J,k E A A,k A A F,k A D I,k B R J,k B R R,k K J G,k B F I,k G B G,k G B K,k E F R,k K G R,k B R T,k E F Q,k D E J,k A E G,k K I T,k A R I,k E R J,k J B K,k I O T,k A R G,k F O S,k J O S,k E M L,k K J I,k B F E,k G O S,k G Q M,k I A B,k G S T,k I Q G,k E A D,k I Q D,k I S G,k K J J,k F E O,k B A I,k I A I,k I L B,k I L E,k K D T,k E O B,k E B O,k E B R,k A L I,k D R B,k F F M,k I Q K,k G L F,k A T M,k I G J,k I G K,k I G M,k I G S,k J A T,k B T R,k D R K,k G Q A,k D R A,k E K T,k K A F,k I A S]),
  ([N F M O,N E F Q,N O R S,P E I O,P E I K,P F K R,P R S T,P Q R S,P E G L,P G L O],[k A A A,k A A J,k A A M,k I A I,k E O B,k J A T,k J B D,k E A R,k I G J,k I G O,k D R A,k I A T,k K A F]), ([P E G L,N B F J,P R S T,P Q R S,P Q S T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K G L,k K J K,k B F J,k D M I,k A A F,k A D I,k B R J,k B R R,k K J G,k E O I,k B F I,k G B G,k E F M,k E F R,k B A T,k K G R,k B R T,k E F Q,k A E R,k D E J,k K I T,k B B A,k A R I,k E R J,k A R G,k F O S,k A K I,k K J I,k B F F,k G O S,k G Q M,k I A B,k G S T,k A T M,k K J L,k B A F,k G K B,k F E O,k F E R,k I Q F,k I Q G,k I B B,k E A D,k I G R,k I Q D,k J L D,k K J J]),
  ([N B F J,P Q R S,P R S T,P Q S T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K G L,k K J M,k D M I,k D T T,k A A F,k B R J,k B R R,k G B G,k F R A,k B I G,k D L T,k E F R,k K G R,k B R T,k E F Q,k D M D,k K I T,k A R I,k A G J,k K D S,k A R G,k A G R,k A D K,k A G D,k G B F,k E M L,k G J D,k D L L,k G T A,k F E R,k K I R,k I Q G,k K I G,k E A D]), ([N J K M,N A D E,P B F J,P F K Q,N A B Q,N M R S,N F Q R,N E G I,P M O R,N J Q R,N D F J,N E J K],[k A A A,k A A G,k A A J,k A A K,k A A O,k A A Q,k A M M,k D M S,k D K R,k D M J,k A A F,k A J T,k B Q B,k D O G,k I Q G,k A O E,k B I G,k I O S,k G T A,k I K Q,k B T R,k D A M,k E Q J,k J G K,k D L D,k I O M,k D M Q,k G O B,k G O G,k F D D,k G A E,k D L O,k F R T]),
  ([N A D E,N M R S,P D E G,N F Q R,N E G L,N M Q R,P B F J,P F K Q,N A B Q,P M O R,N J Q R,P J K Q,N E J L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B O T,k B T S,k B F J,k D O R,k D Q J,k A D I,k E Q Q,k B F I,k A O D,k E O M,k E R J,k D K T,k K J Q,k I O K,k A R A,k F B J,k F B L,k F D D,k E D E,k B M I,k D M L,k D O D,k E Q K,k I O Q,k B T R,k D L L,k A L G,k E O T,k J E M]), ([P A B F,P B F J,P Q R S,P R S T],[k A A A,k A A J,k A A K,k A A M,k E I A,k E I E,k E M I,k E A M,k J L L,k E M E,k D J O,k G B A]),
  ([N J K Q,N F Q R,P R S T,P B F J,P Q R S,N O R T,N O Q T,N O Q S],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J S,k D Q A,k D Q M,k E A M,k A A F,k A D I,k E M I,k J F T,k E M G,k A T R,k B M K,k F F K,k F Q I,k J O Q,k E F M,k A D G,k D T G,k J Q J,k A T Q,k G K J,k F B M,k J G A,k A B D,k I K T,k I L A,k B F L,k E A E,k D J I,k E B M,k D R B,k F R D,k G L B,k I G K,k E B J,k G T S,k B T D,k G L A,k B T B,k D J L,k G L E,k K B I,k E O M,k G F K,k K F J,k B T Q,k D R G,k A E I,k G K Q,k F R F,k D E L]), ([N B F M,P A D E,P R S T,P Q R S,N F Q R,N I M O,N K Q T,N A B F,P M O R,P E G I,P B E G,P B F K],[k A A M,k B T J,k A E D,k G F A,k A F A,k A Q O,k I M L,k A Q Q,k J Q B,k A E I,k D R I,k F R F,k D E L,k G L T,k I G L,k E J T,k G A D])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N E F Q,P F M R,P E G I,N M Q R,P B F J,P R S T,P B E G,N E F K,N M R S,N F Q R,P E I M,P E I K],[k A A A,k A A G,k A A J,k A A K,k A A O,k I G G,k I G L,k I G J,k A A F,k A D J,k A E L,k B I T,k D R I,k E F M,k B I S,k G S S,k D G E,k A T J,k F D S,k F E E,k E A D,k D R A,k F B J,k E S I,k E D E]), ([N M R S,P E I M,P E G I,P B F J,P Q R S,P R S T,P A D E,N M Q R,P B E G,N E F K,N F Q R,P E I K,N E F M],[k A A A,k A A B,k A A K,k A A M,k A E D,k D K I,k D Q J,k A K A,k K K B,k E T Q,k G A D,k E B K,k E J T,k G L T,k G M D,k D R I,k G S O]),
  ([N D E I,N E F M,P E G I,P R S T,N M Q R,P B F J,N K Q T,P B F M,P Q R S,P A D E,P B E G,N E F K,N F Q R,N I M O],[k A A A,k A A B,k A A K,k D E L,k D E I,k E A Q,k B F J,k D Q J,k A K R,k B F I,k E T Q,k F A A,k D E J,k E B J,k K K D,k F E O,k J Q B,k I F Q,k D J S,k D R Q,k A Q S,k F B J,k F D I,k E D E,k J M S,k E T S,k D R A]), ([P J K M,P K R S,P R S T,P B F J,P J M Q],[k A A K,k A R A,k F B J,k F D I,k J M S]),
  ([N E G L,P E G I,P R S T,P B F J,P Q R S,P J K Q,N F Q R,P M O R],[k A A A,k A A B,k A A J,k A A K,k A A M,k K J S,k D I A,k D M I,k D Q J,k A E L,k A R I,k F B T,k G K I,k G L J,k A D I,k A A D,k E O M,k A R G,k F D O,k F F M,k A D G,k E R J,k B T Q,k K D S,k E M L,k A B D,k A I F,k B S J,k B T B,k K F F,k E T R,k E B J,k J G K,k A S I,k D F B,k K K A,k E K F,k K K E,k A G L,k F R F,k F S D,k E L A,k A B J,k E J T,k G M A,k G M B,k D O D,k K K F,k D M T,k G T I,k J Q B,k D R I]), ([N G L M,P E G L,P R S T,P Q R S,N J Q R,N O S T,N G M O],[k A A G,k B F E,k A A F,k K J I,k D G M]),
  ([P E G I,N F Q R,P Q R S,P R S T,P B F J,N O S T,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B R R,k B F J,k B J E,k D Q J,k D T S,k A A F,k A E L,k A R I,k G L J,k E M I,k B R T,k B F I,k E F M,k E F Q,k A R G,k A S A,k F D O,k F F M,k K K G,k E M L,k E M Q,k A J Q,k D K B,k A O S,k I O T,k K K I,k G S Q,k G S T,k A E Q,k F D D,k F D S,k E A D,k F B J,k E D E,k J L R,k D T I,k G T S,k I B B,k K D T,k B A I,k E M R,k G M E,k F E O,k G T K,k G T L,k E J T,k E B J,k E B K,k D A R,k E Q R,k I G R,k F R S,k G A D]), ([P E G L,P J K R,N F Q R,N A B Q,N A B M,N E G I,P G L O,N J M O,P G L M],[k A A B,k A A J,k A A M,k I B B,k E Q E,k B T O,k F T F,k G A D,k D E Q,k I G O]),
  ([P A D E,N A B M,N J M O,N F Q R,P J K R,N G M O,N E G I,N A B Q,N A B J],[k A A A,k A A B,k A A G,k A A M,k A A Q,k D K R,k D M I,k G A D,k A O E,k F S D,k I G O,k I O Q,k D E Q,k D L L,k F T F,k F S B,k I B D,k D D L,k D E K,k I O L]), ([N M R S,N J M O,P B F J,P M O R,P J K Q,N E G I,N F Q R,N G M O,P G L O,P G L M,P Q R S,P R S T,N K M S],[k A A A,k A A B,k A A G,k A A K,k B Q R,k B M I,k D K R,k A R I,k G K I,k G L J,k B Q T,k E A R,k A O E,k A R G,k F D O,k G M B,k I O Q,k E J T,k D L L,k A B J,k A B L,k K K K,k K K L,k A L L,k B T O,k K J R]),
  ([P J K M,N E G I,P B F J,P R S T,P M O R,P J K Q,N F Q R,P Q R S,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K B A,k K J S,k D K R,k B F J,k B J F,k D M I,k D T S,k A R A,k F B J,k F B L,k G F E,k F F M,k A O E,k B F I,k F D E,k B L I,k E D E,k J L R,k A O M,k D K T,k D T D,k D T I,k I O T,k F A R,k I O K,k K K M,k F E O,k B A I,k I L E,k A L I,k D D L,k A L G,k F R E,k B T R,k E Q I,k E Q K,k E B J,k D M L,k K K F]), ([N A D E,N F Q R,N M R S,N E G I,P M O R,P K M O,P Q R S,P R S T,P B F J,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B T O,k I Q G,k B Q R,k D K R,k B F J,k D M I,k A A F,k A R I,k A D I,k B Q T,k I K O,k B I G,k E B A,k A R G,k F D O,k E R J,k E B K,k I K Q,k E M L,k A L I,k G T A,k G T B,k B T R,k K J R,k E Q J,k E J T,k J G K,k G M D,k D L D,k G O B,k I O M,k D M Q]),
  ([N F Q R,P Q R S,P R S T,P B F J,N O S T,N O Q T,N O Q S],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k K J S,k B R R,k D O R,k D Q J,k A A F,k A E L,k B R T,k K J T,k A O D,k B I G,k E F M,k E F Q,k A E K,k A R I,k F B T,k K K J,k F D O,k K K O,k E A D,k E A F,k F D S,k J Q B,k I K Q,k K K Q,k D D L,k F R E,k F A Q,k F B B,k J G K,k D L L,k D L D,k F S B,k G G F,k A B G,k E J K]), ([P Q R S,P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G L,k K J O,k D I A,k D Q J,k A A F,k A D I,k E M I,k B R J,k A E L,k K J S,k E F M,k A D G,k B R L,k A B D,k K K R,k F E R,k I Q J,k I T O,k J B D,k A E S,k A F D,k G K A,k E O B,k A S O,k D J O,k G M F,k E A M,k J F T,k J G A,k G T T,k J L L,k B O E,k J O Q,k D T G,k B T D,k E R L,k F D B,k F B M,k G T S,k A I F,k J I A,k E A E,k B T B,k D F F,k F R D,k A E J,k D K G,k A F I,k K G A,k E O M,k G F A,k B T Q,k D R G,k F R F,k G J R,k D E L]),
  ([N M Q R,N G I K,N K Q R,N Q R S,N E F Q,P E G L,P E I K],[k A A G,k E F D,k E F S,k A A F,k I F A,k I E R,k D Q O,k D T A,k J M J]), ([P E G I,N E F Q,N Q R S,P Q R T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k D K M,k B F J,k D M I,k D Q J,k A D I,k A A D,k E G A,k B F I,k I E G,k E R T,k J F T,k E B S,k G R R,k A R I,k F O B,k F D Q,k J A Q,k A T S,k E D M,k G B G,k E O B,k I E I,k A G O,k D E J,k G T K,k D F L,k J G B,k G B I,k B S J,k A G J,k K K T,k B M B,k F O M,k A T K,k A Q S])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N B F J,P F Q R,N Q R S,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B F J,k D I A,k D M I,k D O R,k D Q J,k A D I,k E O F,k A A D,k E G A,k B F I,k G B G,k A O D,k G B K,k E R T,k K L A,k F J E,k I F D,k J F T,k D E J,k G R R,k D D L,k B T R,k F O B,k B S O,k G B F,k F R E,k E D M,k E J F,k I D K,k G J G,k F K M,k E B S]), ([P F Q R,N Q R S,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L B,k B F J,k D M I,k E O F,k E G A,k B F I,k K L A,k F J E,k I F D,k J F T,k D K T,k D D L,k A R I,k E I A,k F B R,k F D Q,k E D M,k E B S,k F A T,k E Q J,k F R E,k B T R]),
  ([N A B F,N Q R S,N F Q R,N B F J],[k A A A,k A A B,k A A G,k A A O,k A A Q,k B T G,k B F J,k D Q J,k E G A,k A Q D,k F R Q,k F J E,k I Q L,k D B A]), ([P E I L,N I J M,N Q R S,N F Q R,N E F M],[k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A A F,k E M I,k B R F,k I A K,k B I G,k B R E,k I Q R,k G S R,k E F O,k E B G,k I Q F]),
  ([P J K M,N L O S,P I J Q,N Q R S,N F Q R,P K M Q,N I J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D K M,k B F J,k D M I,k D O R,k D Q J,k E A B,k A A F,k A R A,k F B J,k F M I,k I M E,k I Q D,k A A D,k B R F,k E O I,k B F I,k E Q J,k A O D,k I Q O,k A Q T,k K L E,k B Q S,k E M S,k B R E,k D E J,k E I G,k E B K,k E D G,k K L F,k E F O,k G D A,k I O S,k J B Q,k F I L,k I Q F,k A G Q,k D F L,k D S D,k B S O,k E S F,k I Q R,k E T A,k B S J,k I A J,k K D J,k D I F,k D T K,k J M T]), ([P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K K S,k B F J,k D O R,k D Q J,k A A F,k A D I,k A A D,k B R F,k E G A,k K L D,k B F I,k A O D,k B R E,k F J E,k J F T,k D F J,k D K M,k I Q M,k E F O,k A R I,k E R J,k F O B,k F O D,k A F R,k E O I,k J G Q,k A R G,k B O D,k E R E,k J B T,k E M L,k E A R,k D S K,k E B S,k I O Q,k J B L,k I L S,k D L L,k I Q S,k J D I,k E Q A,k B Q S,k E E R,k E F D,k D D L,k F I F,k E B K,k K L G,k I J K,k B K E,k D R M,k B L M,k J M J,k I Q E,k D S D,k D T A,k E F R,k D R T,k I Q F,k I Q Q,k G O E,k I A A,k B S J,k E S F,k D F L,k D G A,k I J J,k J K G]),
  ([N F Q R,N Q R T,P M O R,N Q R S,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D O R,k D Q J,k A A F,k A R K,k I Q M,k E G A,k A O D,k A R J,k A S T,k J G Q,k F J E,k I O Q,k A T R,k D S K,k E B S,k D L L,k I L S,k E Q A,k E M S,k I Q S,k D D L,k B Q S,k G T K,k D K I,k B A K,k E F D,k K L G,k B K E,k D R M,k B L M,k J M J,k I Q E,k E F R,k D R T,k J O G]), ([P J K O,P D E G,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k D O R,k F B O,k A O D,k G B F,k F J Q,k D L L]),
  ([N E G I,P O S T,N Q R T],[k A A A,k A A G,k A A K,k A A O,k A A Q,k D K R,k E F J,k E G B,k A O E,k F J E,k J F T,k D D L,k K L K,k E A K,k J O G,k F B R,k F J R,k K A J]), ([N J K O,P O S T,N K Q S,N Q R T,N E F Q,N J K M,P G L M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L L,k B F O,k D M J,k D Q K,k E A K,k E A L,k E A O,k B F J,k A A D,k E E B,k E G B,k B G A,k J O G,k B M T,k B F I,k I E K,k I F D,k I F I,k F B R,k G B G,k A G R,k B T R,k A G T,k B S R,k E T E,k G O K,k B S J,k G B I,k D F L,k D G A,k F G K,k F G O,k J K Q,k J K E,k B I E,k J D O,k D G D,k E K M,k I J D]),
  ([N M O S,N J K M,N E F Q,N K Q S,N Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D M J,k D Q K,k B F J,k A A F,k A A D,k E E B,k E F J,k B F I,k D T A,k E F R,k K L L,k K L M,k E O M,k I E K,k F B O,k F M T,k I F G,k G B G,k G T J,k D E J,k K D S,k I F B,k B S J,k B I A,k G B I,k B G T,k D G A]), ([P O S T,P E L M,N K Q S,N Q R T,N E F Q,N J K M],[k A A A,k A A J,k A A K,k A A M,k K L O,k E A D,k E A G,k E A O,k J Q M,k J Q A,k B L T,k B M F,k J D O,k F M T,k E O K,k K L M,k I J I,k D T E]),
  ([P L O S,P K Q R,P E I K,P F J Q,P Q S T,N K Q S,N I J Q],[k A A J,k A A M,k A A Q,k J I F,k J I T,k J D R,k I J F,k E O K]), ([N J K M,N E F Q,P Q S T,N Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B S B,k D M J,k D O S,k D Q K,k E A D,k B F J,k A A F,k A D I,k A A D,k E G B,k A O D,k B F I,k A D G,k F J E,k I F D,k J F T,k A M D,k A R I,k F O D,k A R G,k B O D,k K L O,k A K I,k E A R,k J M J,k B K O,k F B R,k F J R,k F I I,k G B G,k D L L,k A G R,k D E J,k G B F,k A G T,k D E S,k K L R,k D D L,k B S R,k K L Q,k G B J,k E T E,k D T K,k B F F,k I E S,k G O K,k B T B,k B S J,k G B I,k D F L,k F G K,k J J B,k D F Q,k K A O,k G T I,k I T G,k I J G,k E G Q]),
  ([P K Q R,N O S T,N Q R S,N E F Q,P Q S T,P L O Q,P J K M,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B F J,k D M I,k D O R,k D Q J,k A R A,k A A D,k E G F,k F J E,k I F D,k J F T,k B F I,k A O D,k F M E,k A R I,k B K Q,k F B R,k F O D,k I O F,k F J R,k B K O,k G B G,k E M T,k D L L,k F I I,k A G R,k D E J,k G B F,k I F B,k K L R,k D D L,k B G L,k D T K,k G T K,k I E S,k J G B,k A G J,k F O O,k B S J,k G B I,k D F L,k D F Q,k G T L,k I E J,k E D F,k E D T,k F M G]), ([P D G I,P B D G,P L O Q,P J K M,N Q R S],[k A A A,k A A B,k A A K,k A A Q,k D Q J,k A R A,k E S D,k G B I,k J G B,k F B J,k F D F,k E F D])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P B F J,P D E G,N E I L,N Q R S,P L O Q,N B F G,P J K M],[k A A A,k A A B,k A A J,k A A K,k A A Q,k D M I,k A R A,k E G T,k F B J,k F R E,k E F D,k B T R,k F D F,k E Q I,k J G B]), ([N O S T,P L O Q,N Q R S,P J K M,P K O Q,N E F Q,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k K L T,k B F J,k D I A,k D M I,k D O R,k D T S,k A A D,k F J E,k I F D,k E D M,k B F I,k A O D,k J M I,k D O Q,k D T K,k E Q T,k I E S,k A G Q,k A G J,k B S O,k B S J,k K M A,k D F L,k F A T,k I E I,k I L T,k D D L,k K L K,k K M B,k B J I,k G B F,k G B G,k K A J,k D L O,k B T R,k F J L,k F R E,k E F D,k E I R,k F K E,k G E R,k J G B]),
  ([P G I K,P I K M,N Q R S,P E G I,P J K Q,N E F Q],[k A A J,k A A K,k A A M,k G T L,k I E I,k E M T,k E D M,k I O F]), ([N K M Q,P E I K,P F J M,P O S T,N Q R T,N K Q S,N Q R S,N E F Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L L,k E A O,k D Q J,k A Q B,k E F I,k E G A,k I F B,k I F D,k J G D,k E Q K,k K M E,k B T R,k D Q R,k D Q T,k J M Q,k J O G,k I J F,k I O D,k E K M,k E K G,k J D Q,k G T K,k J G B]),
  ([P E I K,N Q R T,P O S T,N E F Q,P J K M,N K Q S,N Q R S],[k A A K,k A A O,k K L L,k A R A,k E G F,k A L A,k K M F,k F M E,k F M G,k I E O,k J Q M,k D S O]), ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L I,k B F J,k D M I,k A A F,k B S B,k E F J,k E G B,k J R A,k B F I,k J F T,k E F O,k F O D,k B O D,k E A R,k K L J,k E O F,k K L S,k A R A,k K M D,k K M G,k D E J,k E Q I,k G B G,k J G B,k F B J,k F D F,k E F D]),
  ([P D E I,P F J M,P M Q R,P L O Q],[k A A A,k A A B,k A A J,k A A Q,k D M I,k E Q I,k G B G,k J G B,k F D F]), ([P J M Q,P J K M,P I K M,P F Q R,P M Q R,P R S T,P M Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B L G,k F Q T,k K M I,k B F J,k D O R,k D Q J,k D T S,k A R A,k A D I,k E O F,k A A D,k B R F,k E G A,k B F I,k A O D,k E L K,k F D F,k F O Q,k I O G,k I T F,k B R M,k F J E,k I F D,k K M J,k F K E,k E M T,k E O J,k E S B,k B R K,k B T R,k D E J,k A I I,k G T E,k I J E,k F S E,k J M D,k D D L,k D T K,k G T L,k G R Q,k D F L,k B S J,k G B I]),
  ([N B D G,P I J M,N O S T,P L O Q,N E F Q,N Q R S,N D E L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D M I,k D Q J,k D T S,k A D J,k A A D,k F J E,k I F D,k J F T,k E Q I,k B S J,k D B L,k B T R,k A G J,k G T K,k I E S,k E K G,k D T K,k I O F,k J M I]), ([N K M Q,N E F Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M I,k E A E,k B F J,k D I A,k D O R,k D Q J,k A A D,k B S D,k E F F,k A R A,k B F I,k A O D,k B R I,k B S E,k D K O,k E F E,k E G B,k B R K,k F J E,k I F D,k J F T,k J G D,k K M J,k K M K,k A G R,k B T R,k J G B,k A G Q,k B B M,k F A O,k K M L,k B S O,k B B K,k E S D,k G E R,k D F L,k K M E,k D D L,k E K R,k F R E,k D L L,k E I R,k I M B]),
  ([P G J K,P K M Q,P M O S,P J K Q,N Q R S],[k A A A,k A A B,k A A G,k D O R,k A O D,k F J L,k F J R,k E A D,k J M J]), ([P B F J,P K M Q,P M O S,P J K Q,N Q R S],[k A A K,k K M O,k F B J,k F B R,k D R M,k J M J]),
  ([N B D G,N J K M,N E F Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M I,k K M M,k D M J,k D Q K,k E A D,k B F J,k A A F,k A D K,k A A D,k B S D,k B F I,k B S G,k B S J,k B S L,k B R I,k B S E,k D T O,k E G B,k J R A,k K D S,k B R K,k F F Q,k I F D,k J F T,k I E S,k E F R,k A M D,k D T I,k D T K,k J M J,k K M Q,k J G F,k G B G,k F O E,k A G R,k B T R,k D E J,k J J E,k A G Q,k A G T,k B S O,k B S R,k E T E,k G O K,k D B E,k D T B,k A D B,k J O J,k F R Q,k I T E,k E J I,k E K L,k G L M,k I J F,k G R O]), ([N J K M,N E F Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M I,k K M M,k K M R,k D M J,k D Q K,k E A D,k B F J,k A A F,k B S D,k B F I,k B R I,k B S E,k E G B,k B R K,k F J E,k I F D,k J F T,k E F R,k J M J,k K M O,k K M Q,k B K Q,k D L L,k G B G,k G B I,k F O E,k G B F,k B T R,k D F L,k D D L,k F I S,k E D O,k I T E,k E K L,k I J B,k I J G,k J J F,k G T I,k D F Q]),
  ([N E F Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M I,k K M M,k K M S,k B F J,k D M I,k D O R,k D Q J,k A A F,k A A D,k B S D,k B J T,k F B J,k F M G,k F M J,k I F F,k B F I,k A O D,k E F M,k B R I,k E F J,k E G B,k B J R,k G B G,k E E A,k J Q O,k B R B,k D E Q,k F J L,k F M E,k B R K,k F J E,k I F D,k F I F,k D E J,k D L L,k A G R,k B T R,k E B K,k I F A,k I F B,k G B F,k A G Q,k F R L,k B K B,k D I E,k E D I,k B G L,k D D L,k B S O,k F O E,k I T D,k I E J,k E J I,k D F Q,k D R I,k G L M,k G B I,k G L O,k J J E,k B S J,k D T K,k G R F]), ([P R S T],[k A A A,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M I,k K M T,k B S D,k E O F,k B S E,k E G B,k I T I,k I Q M,k J F T,k E A T,k B K S,k B O F])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P J K M,N E F M,N D E I,N I J M,N Q S T,N F Q S,N M S T,P M O S,N F Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K O A,k D K J,k B F J,k D Q J,k A R A,k I Q D,k I S G,k A A D,k B A O,k B F I,k A S K,k I S L,k E F G,k E D I,k E F F,k A T A,k E B F,k E B I,k I S M,k F I L,k E B T,k J Q Q,k I T K,k J G I,k D F L,k D T J,k E S F,k K D J,k B S J]), ([N Q S T,N F Q R,N F Q S,N K Q S,N E F K,N K Q T,P F J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K O A,k E E J,k B O F,k B F J,k D M I,k D O R,k D Q J,k I T J,k A A F,k A D I,k A A D,k D K A,k E A T,k B F I,k A O D,k I O J,k E R J,k A R L,k I R S,k E D A,k A T A,k D L L,k A T B,k D S L,k E B T,k E O J,k E Q A,k E Q J,k I L S,k I M J,k D D R,k E M S,k I T L,k I T M,k G T K,k B R B,k B R K,k E B L,k E F R,k I R T,k K O B,k B K F,k D R M,k B L T,k I S R,k J O J,k I S I,k G S S,k D S E,k D T B,k D R S,k D R F,k I S L,k J O K,k G O E,k E F Q,k B S J,k J G G,k E S F,k I S K,k D F L,k E D Q,k I J B]),
  ([P I M O,N D G I,N F Q S,P O R T,P M O S,N F Q T],[k A A A,k A A B,k A A G,k A A K,k B I Q,k J G R,k B F J,k B I O,k J B M,k B F I,k I R R,k D F L,k D F T,k I R Q,k J K I]), ([N D G I,P M O S,N D F J,N F Q S,N E F K,N F Q T,N I J M,P K M O,N K Q S,N F Q R],[k A A A,k A A B,k A A G,k A A K,k A A Q,k K O A,k I S R,k B F J,k A I E,k A A F,k A K A,k B F I,k B I G,k D F L,k I K Q,k I O K,k E D Q,k I S K,k J G F,k E G E,k J M K,k E B F,k E F Q,k I S L,k K O E,k D F B,k D F Q,k A O I,k G S O,k I S D,k D D L,k D M E,k G O A]),
  ([P M O S,N I J M,N F Q S,N D F J,P K M O,N K Q S,N J Q S,N J Q R,P B D G,N E F K,N F Q T,N F Q R],[k A A A,k A A B,k A A G,k A A O,k A A Q,k K O A,k J L F,k K O F,k E A O,k D I A,k D Q J,k A A F,k B J Q,k A I J,k E S F,k G B I,k E F M,k E S Q,k J G J,k J I I,k E G E,k J M K,k D R D,k D S B,k G O D,k F D D]), ([P F J M,P D E G,N M O R,N G J M,P M R S,N F Q S],[k J S L,k I S M,k D L R]),
  ([N I M O,N M O R,P J K Q,P B D I,N G J M,P M R S,N F Q S,N F K M,N M O S],[k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D I J,k D M M,k D Q B,k D R D,k A R I,k A D I,k E D S,k B I F,k A O I,k A R G,k E R J,k I K Q,k E M L,k G S S,k G T A,k D D L,k K O I,k G D M,k G O A,k G O B,k E I A,k D M E,k B T R,k F B D,k F R E]), ([N D G I,P O S T,N F Q T,P M R S,P K O Q,N G I M],[k A A A,k A A B,k A A G,k A A K,k D F S,k B F J,k J G S,k B F I,k J B M,k D F L,k B M T,k F I Q,k B O A,k J I S]),
  ([N J K M,N D G L,P J K Q,N F Q S,N F Q T,N F Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k B J Q,k B K A,k B F L,k D I B,k D O S,k D Q K,k E A D,k E A F,k B J E,k A A F,k A R I,k I S J,k J B K,k A D I,k A A D,k D Q I,k A O D,k B I G,k D G M,k E F M,k A R G,k A S A,k A S I,k E R J,k B S J,k I S Q,k B L K,k E M L,k E M Q,k E M S,k A I F,k K O D,k D K B,k J D A,k K O G,k D K E,k E B G,k E F R,k B A A,k F K D,k B R S,k J D E,k J D F,k B O I,k E F T,k I S S,k D A K,k G S T,k G T A,k I K Q,k A I L,k B S O,k K O J,k F J I,k K O K,k E S F,k G B I,k J I J,k E I A,k D F D,k D L F,k A B B,k F B E,k E O M,k B T D,k B T Q,k F A D,k F R F,k D E M]), ([P K O R,N D E G,P E F Q,N E F K,P G L O,P Q S T,P O R T,N K M Q,P O R S],[k A A J,k A A M,k J M B,k E O G,k E O I,k G L F,k I S T,k J D J,k E J R,k I A B,k A K O,k B T Q,k F T E]),
  ([N D E G,N A D E,P J O Q,N F Q S,P O R S,P B F K,N D G L,P G L O,N E F K,N F M O],[k A A A,k A A B,k A A J,k A A K,k A B R,k B T Q,k B F J,k D Q J,k A K A,k D A G,k I A B,k I A I,k B F I,k G T S,k F E B,k I S O,k E A J,k I I K,k K A F,k E Q S,k D A R,k F R S]), ([N E G I,P D G I,N F Q T,P F K M,P M O R,P O R S,N F Q S,P B D G,N D F J,P E G J,N D M O,N I O R],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A Q,k A G B,k F Q B,k A K S,k D L I,k B F J,k E S K,k E A D,k A G M,k G B G,k E S L,k G I I,k B F I,k D A M,k E Q M,k A E L,k D M R,k E J O,k D K T,k F R T,k E S J,k F T G,k E D J,k G Q Q,k F B O,k F E B,k D O A]),
  ([P K O R,N I O R,N E F K,P E G I,P E F Q,P G L O,P Q S T,N K M Q,P O R S],[k A A A,k A A B,k A A J,k A A M,k D Q J,k E O G,k E O M,k I S T,k K O M,k I A A,k D R L]), ([P D G I,N D G L,P E F Q,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k A I K,k A I M,k B F J,k D I A,k D Q J,k A A F,k A R I,k A D I,k A F S,k E G K,k E O F,k E O G,k E O I,k E G I,k A J G,k B B J,k A I J,k E F M,k A K D,k A R G,k E R J,k B S J,k I S J,k J B K,k K O L,k I S Q,k B S R,k B D R,k A I B,k E M L,k E S D,k E S E,k E S F,k E S O,k G B I,k A R A,k K O D,k E B M,k J G J,k D L L,k A E L,k F B J,k G E A,k G F E,k A Q T,k F D D,k E T K,k D G O,k E G E,k E B F,k J I K,k E T L,k F E I,k K O Q,k E O M,k K O R,k D E B,k K O O,k D R S,k F B O,k G I L,k D S R,k E J O,k I A G,k F T E]),
  ([P E G I,N K O S,N K M O,N F Q T,N E F M,P G I O,P G I K,N E F O],[k I A F,k G T L,k I B J,k E D D,k E D L,k J D G]), ([P G I L,N M Q S,P G I K,N K M O,P O R T,N F Q T,N F Q R],[k A A A,k A A B,k A A G,k A A Q,k K O A,k E A A,k I O L,k I L E,k E D R,k J D F,k J M A,k E D B,k F I L])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N K O R,P F J M,P M R S,N D G L,N K M O,P Q S T,P E F Q,N D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O A,k D F K,k E A J,k B F J,k D I A,k D M I,k D O R,k E G K,k E O F,k E O G,k E O I,k E E T,k E F K,k A O E,k A R E,k B F I,k I S I,k J B J,k A Q G,k D F L,k I S F,k I O K,k K A F,k D F T,k E D Q,k A K O,k I S K,k B A D,k J D J,k E A S,k E O D,k B M S,k K O T,k K Q A,k A I L,k A L I,k D D L,k B S O,k A L G,k K L K,k E D J,k F A S,k I L D,k I T B,k K O I,k F K D,k E B F,k E Q I,k G E R,k B T R,k E I Q,k F R E]), ([N E F M,N D G I,P J K M,P K O R,P Q S T,P E F Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K O A,k A K O,k D F K,k B F J,k A R A,k E O F,k E O G,k E O I,k A O E,k B F I,k A Q T,k I Q E,k I S G,k J D J,k D F L,k A K E,k I O K,k E D Q,k I S K,k J G F,k E G E,k I S T,k J M B,k F B J,k F I L,k F J L,k J I Q,k K A J,k D F T,k I A A]),
  ([N D G L,P E F Q,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K O S,k B F J,k D O R,k D Q J,k A A F,k A R I,k A D I,k E O F,k E O G,k E O I,k G L F,k B F I,k E M G,k E F M,k A R G,k E R F,k I S J,k J B K,k K O L,k D F L,k A J S,k E M L,k A R A,k F M E,k I Q D,k I O K,k K O D,k A Q T,k E F G,k E D Q,k J D A,k K Q B,k I S K,k K Q D,k J G F,k E M R,k E M S,k E O A,k E G E,k I L E,k A T G,k I L S,k I R L,k D A A,k J M B,k J I K,k I A D,k A B S,k E J R,k D F T,k F T E,k F T G,k I M A,k B T R,k A M K,k G Q Q]), ([P K O R,P E G J,N D F J,N E F K,N I O R,P E F Q,P Q S T,N K M Q,P O R S,P D G L,N J M Q,P E F M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k D J R,k J M B,k D M I,k E M R,k E O A,k G L F,k I L E,k I R L,k E J R,k I A D,k F T E,k B T R,k E Q I,k J G B,k D T G,k G Q R,k K O R,k F T G,k D A M,k F R T]),
  ([P E F M,P E F Q,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K Q E,k B F J,k D O R,k D Q J,k E A A,k A R I,k A D I,k E M R,k E M S,k E M T,k E O A,k E O B,k E O F,k E O G,k G L F,k E G I,k B F I,k A O D,k A R G,k E R J,k I L B,k A S I,k I L S,k I O B,k I R G,k J A K,k I R K,k I M B,k A T G,k E M L,k E B M,k E D A,k J G J,k D L L,k K O D,k A S Q,k E G E,k J A R,k J B A,k J I K,k K Q F,k D J T,k D R S,k A R B,k I M F,k K A F,k I R J,k J M E,k D A R,k D K T,k D T L,k E O M,k G S A,k K D S,k I Q I,k I I K,k E J R,k E Q S,k F T E,k F R S]), ([N K M Q,P O R T,N I J M,N F Q T,P B D J,N E F M,P E G L,P D G L,N L O R,N F Q S,N M Q S],[k A A A,k A A B,k A A G,k A A K,k A A O,k K O A,k D Q F,k E A A,k A A F,k B S A,k A Q S,k J M A,k B O I,k E F M,k D T L,k E F T,k B F G,k I S M,k I A I,k G S E,k I T B,k E T I,k E B F]),
  ([N K O R,N I J O,N F Q S,N D F J,N F Q T,N E F M,N M Q S,P D G L,N G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O A,k D Q Q,k E A J,k B F J,k D M I,k D Q J,k E A A,k A A F,k A A D,k E F K,k A R E,k B F I,k B L J,k E F M,k I S O,k D A R,k D K T,k B O I,k E B Q,k F R G,k E O M,k G T K,k E F T,k K D S,k K Q I,k B L K,k E T D,k F B O,k D A J,k G B G,k D E J,k I A J,k I T B,k D S T,k E B F,k G O E,k G O K,k E L D,k I S L,k I S M,k F M E,k G S E,k J L T,k D T L]), ([P O R S,P F M O,P E G L,N E F K,N F Q S,P K O R],[k A A G,k I T B,k I S T,k A A F,k A T D,k D S T,k G S T]),
  ([P J K M,P J M R,N F Q S,N F Q R],[k A A K,k K O A,k A R A,k I Q D,k I S M,k E F G]), ([N O R S,P E G L,N E F K,N F Q S,N F Q R,N I J M],[k A A A,k A A B,k A A G,k A A K,k A A Q,k K O A,k D O R,k A A F,k E G E,k E G G,k A O D,k J G F,k J G I,k I O Q,k I S K,k K Q L,k D R M,k I Q G,k J O L,k G S T,k D T B]),
  ([N G I K,N F Q T,N F Q S,N K Q S,N J Q S,N E F M,N E F K,N M Q S,N F Q R,N D F J,P D G L,N E F O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K O A,k B B F,k B F J,k D M I,k D Q J,k A Q B,k B F I,k I R O,k D K T,k E O M,k G T K,k I B I,k K D S,k K Q J,k K Q M,k I S T,k J J J,k J M B,k K Q K,k I A B,k I A D,k D K D,k B F G,k D T J,k J L G,k J M K,k D T L,k D F G,k D Q O,k D R M,k I S E,k F B J,k J O A,k G B G,k J B R,k D E K,k J I B]), ([N F M O,P J K M,N K M S,N M Q S,P G I K,N E F M,N L O R,P E G L],[k A A A,k A A B,k A A J,k A A K,k A A Q,k K O A,k I A I,k D M I,k E A A,k I A K,k B F G,k A L F,k D T L,k G T L,k J M A,k J I O,k F B J,k D E K,k G B G]),
  ([P J K M,P E G L,P G I K,N M Q S,N F Q T,N F Q R,N F Q S,N E F M,P D G L],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k I O K,k A A F,k I S G,k A D I,k E D Q,k E F M,k I S K,k F M E,k J G F,k E G E,k K Q Q,k E R Q,k I T B,k E D B,k E F B,k G O O,k K Q A,k A I O]), ([P E G L,N F Q S,N E F K,N K Q S,P G I K,N M Q S,N F Q T,N F Q R,N E F M,P D G L],[k A A A,k A A G,k A A K,k A A Q,k K O A,k K Q R,k I O K,k A A F,k B F L,k E A D,k E A F,k E D Q,k B I G,k K Q M,k I S K,k J M K,k J G E,k D S T,k E F T,k G S T,k I S S]),
  ([N J K M,P D E G,P F J M,P M R S,N F Q S,P O R S,N K Q S],[k A A A,k A A G,k A A O,k B F L,k D O S,k E A D,k A A F,k A O D,k J M K,k E F M,k E B F,k K O I,k F K D]), ([N M O R,P D G L,P G I K,N M Q S,N K M O,N F Q T,N F Q R,N E F M],[k A A J,k A A M,k A A O,k E D B,k E F B,k D K D,k A D I,k E E T,k K Q A,k E R Q,k A I O,k G O O])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P E F Q,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K Q E,k K Q G,k D I A,k D O R,k D Q J,k A A F,k A R I,k A D I,k E O F,k E O G,k E O I,k A K O,k A O D,k B I G,k E F M,k A R G,k E R J,k I O J,k I S J,k J B K,k B A D,k E M L,k A I F,k E D A,k E O D,k K O D,k I S A,k J D A,k J D J,k K Q O,k I O K,k K Q S,k E D Q,k A G J,k D L T,k K D S,k I S K,k G D B,k A J E,k G O E,k A D K,k E O M,k J G E,k J G F,k A D M,k G E Q,k E F T,k D M A,k E G E,k G I J,k G Q J,k K Q T,k I S F,k A Q T,k F F A,k K R A,k E J O,k E T L,k F E I,k F T I,k I L E,k D A E,k A I O,k E S M,k K O Q,k D L L]), ([P D G L,P G I K,N M Q R,P J K M,N E G L,N F M O,N E F M,P G L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K D S,k K D J,k D M I,k I L E,k A D K,k G B G,k A I O,k F B J,k E S I,k E D E]),
  ([P D E G,P O R S,N M Q S,P J K M,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k K L K,k D O R,k D Q J,k E A J,k A O D,k E O M,k J M B,k F B J,k F J L,k K A J]), ([P G I K,N M Q S,P J K M,N E F M,P M O R,N F Q S],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k B B G,k I S G,k A A D,k E G I,k B B D,k B Q T,k I O K,k E D Q,k I S K,k J G F,k E G E,k I T B,k I L D,k I L E,k K Q Q,k E D J,k D M A,k K R E,k K R D,k D D L,k B S J,k G T L,k I A F,k E D E,k J I Q,k F B J,k D F T,k G B I]),
  ([P B F J,N M Q S,P O R S,P K O Q,P J K M],[k A A A,k A A K,k F B J,k F B O,k J M B,k E A J]), ([N M Q S,N F Q S,N E F M,P M O R,N E F Q,N J Q R,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K O A,k E A D,k B F J,k D M I,k D Q J,k E A B,k A Q B,k E E S,k K R F,k B F I,k A O F,k B B D,k D Q O,k D K T,k I S B,k K Q L,k E O M,k G T K,k D E B,k J G I,k E G E,k I T B,k I A G,k D S R,k K R G,k G B G,k D E J,k I A J,k I F A,k D Q Q,k J M B]),
  ([N B F J,N F M Q,N E F M,P O R S,N K Q S,N F M O,P E G J],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k B F J,k D M I,k G B F,k I L E,k B F I,k G B G,k D D L,k D E J,k I A F,k I D G,k D R J,k J J D,k I D I,k D E O]), ([N D E G,N A B J,N I O R,N E F M,N F M O,N F M Q,N J M Q],[k A A A,k A A B,k A A G,k A A O,k A A Q,k D M I,k D Q J,k I L E,k D D L,k G T K,k I A F,k J G B,k D R J,k D T G,k I D I,k I A I,k D E O,k B T Q,k F S D]),
  ([N F Q S,N E F M,P J K Q,P M O R,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k E A D,k B F J,k D M I,k D O R,k D Q J,k A R I,k I S J,k A D I,k B Q B,k E G I,k D K Q,k A R A,k B F I,k A O D,k E R G,k I S Q,k A Q T,k K R I,k B A O,k B Q D,k F O O,k B A Q,k B A J,k D K G,k I D F,k I D J,k I M B,k I A K,k I L E,k J G J,k D L L,k E G E,k K R J,k A E L,k F D R,k G F M,k G L J,k J I K,k E J Q,k A B I,k K R K,k E O M,k F S B,k D A M,k D K T,k D L I,k B T R,k F R T,k I L D,k I M A,k F T G,k E D J,k D M R,k F B O,k G Q Q,k D O A,k F E B]), ([P D E I,N F K O,N E G I,P F K Q,P O R S,N K Q S,P F Q S,N O Q S,P B F M,N J M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B R E,k B F J,k D M I,k A D I,k B F I,k E Q I,k D K T,k E B J,k J G B,k F E L,k E G D,k I L T,k E S A,k J J D,k A I G,k D L I,k G Q Q,k I M A,k D M R]),
  ([P O R S,N E I L,P J K Q,P D E G,P F Q S,P B F J,P J K M,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K O A,k K L K,k K R E,k D O R,k D Q J,k A E L,k A R A,k A R I,k E G T,k F B S,k G F E,k G F M,k G L J,k E G I,k E A J,k E A K,k A O D,k E O M,k F D G,k A R G,k F E B,k B M M,k K R M,k B T R,k F R E,k F A O,k F B A,k E B J,k D L L,k E J Q,k F S B,k A B I]), ([P L O R,P B F M,N K M Q,N J Q R],[k A A A,k A A B,k A A G,k A A Q,k K O A,k D Q J,k D T S,k J G J,k E E S,k J L R,k I L S,k F E L]),
  ([P B F J,P D E G,P J K Q,P F Q S,P J K M,N E F M,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K O A,k B F J,k D Q J,k A R I,k F B J,k G F E,k E G I,k B F I,k E O M,k F D O,k D K T,k K R Q,k E G E,k F E I,k I A K,k I L D,k K R O,k E D J]), ([P I K O,P O R S,P M O R,P D E G,N G M O,P E I K],[k A A A,k A A B,k A A G,k A A J,k I A O,k B F J,k D Q J,k G E F,k B F I,k E O M,k F E I,k D K T,k I L D]),
  ([P O R S,N D E I,P J K Q,P F G M,P D E G,P G J K,P J K M,N B F G,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k B E I,k B E E,k F L F,k B B F,k B F J,k D I A,k D O R,k A A D,k E G I,k B E G,k B E B,k A O G,k B F I,k A O D,k E Q D,k D E J,k F J S,k I M B,k K R S,k E D J,k F J Q,k K R E,k E A J,k F K F,k F K R,k I A L,k A G R,k B T R,k A G Q,k F R E,k B S O,k E I S,k G E F,k G E R,k G F I,k E B J,k E L R,k F L J,k I D S,k I E A,k J J D,k D E Q,k D E O,k F R R,k I D T,k F T M,k D I O,k G G O]), ([P D E G,P F Q S,P J K Q,P J K M,P M O R,P F G M,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k K O A,k K R R,k D M I,k D O R,k D Q J,k D T S,k E G I,k G B F,k G B G,k A O D,k G B K,k D L L,k B E I,k F J L,k K R T,k F K L,k E G E,k J G J,k J L R,k K R Q,k F L J,k G E F,k I D R])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P L O R,P E I K,N E F Q,N K M O,N E F M,N D E G,N K Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k K O A,k E A D,k D Q J,k D T S,k B O L,k F J F,k J G M,k E F L,k A R A,k D D L,k G T K,k I E I,k J G B,k D Q O,k F O L,k I F A,k J L R]), ([P K O R,P J M Q,P F J M,P I K Q,P E I K,N K M Q,N L O R,N D J K,P D G L],[k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k B J S,k E Q L,k E G E,k K R B,k F M R,k J M B,k G R G,k F O O,k D T G,k D T J,k I F D,k J M O,k J O K,k B T R,k J E A,k I J S,k E K O]),
  ([N G I K,N K M Q,P F Q S,N J M O,N E F Q,N L O R,N M Q R,P J K M,N B F M,N K Q R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k D Q S,k B F J,k D M I,k D Q J,k A R A,k G F E,k A A D,k B F I,k G B G,k D A R,k D D D,k D F L,k D E J,k F R G,k F R Q,k G F F,k G B I,k G E T,k E B J,k B S I,k B S J,k D A J,k K S D,k D Q Q,k I F B,k D S R,k G R J,k E L E,k G J K,k E F F,k E J G]), ([P J M Q,P I K O,N B F M,P O R S,P M O R,P F Q S,N D E G,N M Q R,P J K M,N E G I,N G M O,N E F M,N J O R,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B O T,k J Q L,k A G E,k B T O,k D D J,k D D K,k B L E,k B F J,k D I A,k E A A,k G F E,k E O G,k A A D,k B L B,k A G B,k A O E,k I L D,k B L F,k B F I,k F I G,k B S G,k J E L,k E B Q,k F K F,k I E M,k J E G,k J M A,k D D S,k E K O,k E B D,k I K I,k I O R,k K E E,k E J E,k F R O,k F S R,k D A I,k G Q G]),
  ([N M Q S,P A B F,N B F M,N J M O,N M Q R,P J K M,N E G I,N G M O,N E F M,P F Q S,N D E G,N K M Q],[k A A A,k A A B,k A A J,k A A M,k A G E,k E F F,k B F J,k E A A,k A A D,k A G B,k E J G,k J M A,k B S G,k E B D,k K E E]), ([N K O Q,N K Q S,N M Q R,P G J L,N B F M,P J K M,N E G I,N G M O,N E F M,P F Q S,N D E G,N K M Q,P O R S,P M O R,N J O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k A G E,k D D L,k B O T,k B L E,k B F J,k D B I,k D I A,k E A A,k A A D,k E D J,k A G B,k I L E,k B L F,k B F I,k K S F,k B S G,k E L Q,k E B J,k F S S,k F T Q,k K S G,k D A I,k G R D,k E S T,k J F I,k J F K,k E D R,k E B E,k J M E,k J O I,k F Q J]),
  ([N K M Q,N M Q R,N B F M,P J K M,P J K Q,N G M O,N E F M,P F Q S,N D E G,P M O R,N L O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K O A,k B M E,k D S Q,k E D E,k K R B,k B F J,k D M I,k D O R,k D Q J,k A Q B,k A R A,k G F E,k A A D,k E G E,k B M D,k E B B,k A O D,k A O F,k G B G,k F O I,k K S E,k G T L,k A G B,k B S G,k G E O,k K E L,k F J S,k G T O,k D D S,k D E A,k F K J,k K S I,k B K K,k F J Q,k F I G,k E A J,k E B Q,k F K R,k K A K,k G R A,k B S R]), ([N D G I,N M Q S,P O R S,N E F Q,P E G I,N G I O,N I M O],[k D F T,k D F Q,k J J G,k I E J]),
  ([P K M Q,N L O R,P M O R,P J K Q,N D E G,N B F J,N K M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k K O A,k B J R,k K R B,k E A D,k B F J,k D M I,k D O R,k D Q J,k A A D,k E G E,k A R A,k F M I,k I F F,k B F I,k G B G,k A Q E,k F O I,k D E Q,k D E J,k F L T,k A G G,k E Q R,k I F A,k I E M,k I B D,k D Q O,k J E M,k A G R,k D E K,k D D L,k I B A,k I E I,k K S K,k G B I,k B S J,k A G J,k I B B,k B F G,k D T J,k D T L,k J Q Q,k J J A,k F O D]), ([P D G L,P J O Q,P E G I,N E F O,N E F Q,P O R S,P M Q R,N B F M,P M O R,N K M O,N E F M,N D E G],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K J A,k K D S,k E A D,k B F J,k D M I,k D Q J,k E A A,k A D I,k A A D,k D K K,k E G I,k A R A,k G F E,k B F I,k A K R,k G T K,k F O I,k F O L,k G T O,k J G B,k D T G,k E G B,k I A I,k I B B,k I B F,k B A B,k B A I,k G E I,k G E J,k J E I,k B A G,k B A K,k D E Q,k G Q A,k G Q D,k E O L,k E R S,k I K E,k I K F,k I K G,k D R S,k I F G,k E D J,k J M E,k G R L,k D T L,k D A R,k G S F,k F R G,k F R Q,k G J L,k E J E]),
  ([P E G I,N B F M,P J K Q,N E F M,P M O R,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k K R L,k E A D,k B F J,k D M I,k D O R,k D Q J,k A A F,k A R I,k A A D,k E G I,k A R A,k G F E,k B F I,k A K R,k A O D,k E O M,k G T K,k B I G,k B B B,k F O A,k A Q E,k G B G,k G T O,k A O M,k G T M,k E O J,k D E J,k D G F,k K S B,k E G E,k K S L,k F L F,k F L T,k K S J,k B G D,k F O L,k E B M,k J G B,k A S Q,k E G B,k A K Q,k K S M,k A I L,k A I Q,k B S J,k B S O,k B S R,k G B I,k G E T,k D A A,k D F L,k A B R,k G T L,k I B J,k I J B,k E D J,k B I B,k D G B,k I D E,k I E D,k I E E,k E L R,k J E I,k G E I,k E K O,k D E Q,k G F D,k I F G,k I K B,k F R I,k D I S,k J I Q,k F T L,k I K G,k D F T,k G G I,k I E K,k D I O]), ([N G K O,N E G J,N B F M,P G K M,N D G K,N D E G],[k A A A,k A A B,k A A J,k A A M,k A A Q,k D E D,k D I A,k A A D,k G Q T,k G F B,k B S O,k G B E]),
  ([N L R S,N B F Q,P B D G,N G O R,P D I L,P G J L],[k A A O,k K O A,k E D R,k E E K,k G S B,k J F M,k G J F]), ([P L R S,N K Q S,P F M O,P G J L,N K O Q],[k A A A,k A A B,k A A G,k A A O,k B F J,k D O R,k E A A,k A A F,k A O D,k J M E,k E F M,k F K B,k F Q J,k E B E,k J O I]),
  ([P D I L,P F Q R,P B D G,N L R S,P G J L,N B F M,P A D E,N E F S,P O R S,N E M O,N D E G],[k A A O,k A A Q,k K O A,k G O R,k G Q I,k E G I,k I J R,k F S R,k K S R,k E J E]), ([N B F M,N E F M,P J K Q,N K M O,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k K R L,k K S O,k E A D,k B F J,k D I A,k D M I,k D O R,k A Q B,k A A D,k B Q B,k E G I,k A R A,k G F E,k B F I,k A O D,k A O F,k F O A,k G B G,k A O M,k A G B,k D E J,k K S A,k B S G,k B T O,k D D L,k D D M,k K S B,k F J E,k I L E,k J E O,k F J I,k E G E,k K S L,k E G B,k B A E,k B A I,k G E O,k E L Q,k F L F,k F O I,k D E F,k K S J,k J E M,k K E L,k B A K,k J E I,k A L O,k F J S,k G T O,k E K O,k F T O,k D D S,k K S Q,k I K I,k D E Q,k F K R,k G F D,k E A J,k F J Q,k E D J,k K S S,k B G K,k K S T,k B S O,k G B E,k G E S,k F T K,k D A I,k F R J])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P G I L,P B F M,P M O R],[k A A G,k A A Q,k K O A,k F J F,k I L E,k E G E,k F E I]), ([P B F J,N K Q S,N E F M,N F M O,P O R S,N I J Q,P B F M,N I J M,N D E G,P K O Q,P J K M,P J K Q],[k A A A,k A A K,k A A O,k A A Q,k K O A,k K R G,k A R A,k A R I,k F B O,k G F M,k G L J,k E G I,k F D G,k E A K,k E B J,k J G B,k B M M,k E J Q,k F E L,k E G D,k A B I,k F D R,k K R K,k J I K]),
  ([N K Q S,P O R S,N G I L,P B F M,N I M O,N E F M,N F M O,P B D G,N D E G,P J K M,P J K Q],[k A A A,k A A B,k A A O,k D D L,k K R B,k B F J,k D Q J,k I A F,k B B J,k B F I,k G T K,k I E G,k B D R,k D E B,k I A G,k D S R,k K T D,k G B I,k D F L,k D F T,k I E I,k J J D]), ([P O R S,N L R S,P B F M,N E F R,P J K Q,N D E G,P J K M,N E F M,P M O R,P F I M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K O A,k B O M,k K R B,k F E I,k K T B,k F L T,k B F J,k D M I,k D Q J,k A A D,k D T L,k E G I,k B O Q,k D D L,k B F I,k F O A,k B F G,k A K R,k I A F,k I A I,k G T O,k K D S,k D G F,k B S J,k K T E,k B O B,k F B S,k G B I,k D A A,k D F L,k K S K,k F R M,k F G M,k E I S,k B I B,k I D E,k D G B]),
  ([P L O R,N I J Q,P F J Q,N E F Q,N K M O,N E F M,N D E G,N K Q R],[k A A A,k A A B,k A A J,k A A Q,k K O A,k K S B,k B F J,k D M I,k J G J,k E F L,k B F I,k F D O,k D E J,k G B G]), ([P F M Q,N B F J,N E F M,P E G I,N K M Q,P B F M,P M Q S],[k A A A,k A A B,k A A O,k K O A,k E I S,k B F J,k D Q J,k E G I,k B F I,k F R Q,k F E L,k D A R,k E D E,k G T L]),
  ([N B F J,N K M Q,N E F M,P E G I,P I O Q,N K Q R,P B F M,P M Q S,N L O R,N E I L],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k K O A,k A E O,k K T I,k B F J,k D M I,k D Q J,k A A D,k E F L,k D K G,k I D E,k I D I,k B F I,k G B G,k G T K,k F F E,k D E J,k J G B,k I D G,k D T G,k B I D,k G O S,k B I B,k B S J,k D G B,k G B I]), ([P B F J,N E F M,N F M O,P O R S,N I J Q,P B F M,N I J M,N D E G,P K O Q,P J K M,P J K Q],[k A A K,k K T D,k F B S]),
  ([N E F M,P M O R,P J K Q,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k K R L,k K T A,k E A D,k B F J,k D O R,k D Q J,k E A A,k A R I,k E G I,k K T B,k A R A,k B F I,k A O D,k B B B,k F O A,k A Q E,k B D A,k A O M,k E O J,k K S A,k D D L,k D E B,k G T K,k I E G,k K T G,k E G E,k F E I,k K T F,k I A F,k I A G,k I A K,k D R J,k D S R,k K T K,k K S L,k J M A,k K T J]), ([N D G I,N G I O,P O R S,N E F Q,P E G I,N K Q S],[k A A A,k A A B,k D F T,k B F J,k J J D,k B F I,k I E I,k D F L]),
  ([N J K O,N B F J,P J K Q,P E F M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k D M K,k D O T,k D Q L,k E A J,k A R I,k E G J,k E M S,k E O A,k E O B,k E G I,k G B G,k A O D,k A R G,k I L S,k I R G,k I R K,k I M B,k A K I,k J G J,k K A J,k E G E,k I R L,k I A A,k I A D,k K T M,k A G R,k D E K,k G B I,k B S J,k A G J,k I A B,k B F G,k D T J,k D T L,k J O K,k J I G,k J A R]), ([N B F J,P E F M,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O A,k K Q G,k K T O,k B F J,k D M I,k D Q J,k E A A,k E G J,k E M R,k E M S,k E M T,k E O A,k E G I,k A R E,k K A F,k B F I,k G B G,k I L B,k I M F,k I O E,k D A R,k D F L,k E B M,k E F K,k F R G,k F R Q,k A F T,k G B I,k I R I,k I R J,k B S J,k J M E,k K D S,k D T L,k G S F,k I G I,k G J L,k E J E]),
  ([P G L R,P D G L,P E G L,P E F M,P B F J,P B M Q,N D F J,P A G I,N E M Q,N L O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K O A,k I J A,k B F G,k D Q J,k E M R,k E G E,k E G I,k G Q M,k I L B,k E J Q,k F D L,k E B M,k F T E,k I I K,k F R S,k E Q S]), ([P G L O,P L R S,N F M Q,P O R S,P J O Q,P B F J,N E F K,P E G L,N D F J,P D G L],[k A A A,k A A B,k A A K,k I A B,k G Q M,k E A A,k A E L,k F D K,k F E B,k J M E,k E A J,k F B O]),
  ([P D G L,P A G I,P B M Q,N K Q S,N J M Q,N L O R,P B F J,N E F K,P E G L,N D F J,N K M Q,P E F M,N E M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K T R,k E A O,k D O R,k D Q J,k E A A,k E M R,k E M S,k E G E,k D T L,k A O D,k B E T,k I L B,k J M A,k I M B,k B F A,k E B M,k K T S,k B E S,k D T G,k D T J,k D S R,k J G B,k F B O,k F T J,k D R S,k E J R,k J O K]), ([P A G I,P D G I,P E G L,P E F M,P B M Q,P B F J,N J M Q,N L O R,N K Q S,N E F K,N D F J,N K M Q,N E M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O A,k K T T,k E A O,k D O R,k D Q J,k E A A,k A E L,k A K A,k E G J,k E M R,k E M S,k E G E,k E G I,k D G O,k A O D,k B S J,k I L B,k G T S,k I A B,k I M B,k E S D,k E B M,k F D L,k F E B,k E B J,k F D K,k D R S,k E J Q,k F B O,k F T E,k J M E,k F R S,k D G R,k E Q S,k I I K])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N A G I,P E G L,N E F K,N L O R,P E F M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k K O A,k B F J,k E M R,k E O A,k E G E,k B F I,k I L E,k D A R,k A D B,k K A F,k D B F,k E A J,k I A B,k I R L]), ([P E G L,P E F M,N E F K,N L O R,P B M Q,P B F J,N J M Q,N K Q S,N D F J,N K M Q,N E M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K O A,k L A B,k E A O,k B F J,k D O R,k A E L,k E M S,k E G E,k K T T,k L A A,k B F I,k A O D,k D G O,k D F L,k I M B,k I A B,k K A F,k F E B,k D R S]),
  ([N I K Q,P A D F,N F K O,P E G J,N E G L,P F K M,N J M Q,P E F M,P B M Q,P M Q S,N K Q S,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k E D O,k J J D,k D Q J,k E M J,k E M S,k E J R,k I A D,k F T E,k F T G,k B T Q,k B T R,k E O M,k G Q Q,k D L I,k D M R,k I M A]), ([N G I K,P E F M,P B M Q,N E G L,N J M Q,P B D G],[k A A A,k A A B,k A A J,k A A M,k A A O,k K O A,k B F J,k D Q J,k E G I,k B F I,k D F L,k D K T,k E S D,k E O M,k E B J,k B T Q,k E J Q,k F T E]),
  ([P E F M,P F K M,P J K M,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K Q G,k K T Q,k D O R,k D Q J,k A R I,k A D I,k E M J,k E M R,k E M S,k E G I,k A K L,k A E L,k E G T,k F B J,k F B S,k G L J,k A O D,k G I M,k E R G,k I L E,k A S I,k I L S,k F D O,k I M B,k A B D,k J G J,k D L L,k E G E,k L A D,k B T B,k A D J,k L A F,k I L D,k I L T,k K A F,k E D J,k E D O,k D R S,k K R G,k F E B,k E J R,k L A E,k F T E,k F R T,k B T Q,k D A M,k E O M]), ([N A D E,P I J M,P E K M,N M O R,P J K O,N E G L,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A O,k K O A,k B T Q,k D B I,k D M I,k E A A,k A A F,k K L K,k F T A,k E Q I,k E F M,k B T R,k E R A,k I I S,k I I T,k E D R,k B T T,k J M E,k G E J,k F E F]),
  ([P D E G,N K O Q,N E F Q,N M O R,P F G M,P I J M,P F M O,P A D E,N B F G],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K O A,k F R E,k D B I,k D I A,k E A A,k A A F,k A A D,k E F I,k D O K,k E F M,k F S O,k E I Q,k G E F,k G E K,k G E R,k D M E,k B S O,k F L D,k A G Q,k J M E,k E D R,k G S I,k I G K,k G J M,k E J E]), ([N K O Q,N J M O,P J K Q,P G K M,P B D G,P F M O,N E G I,P J K M,N M O R,P I J M,P F G M,P A D E,N B F G],[k A A A,k A A B,k A A G,k A A M,k A A O,k K O A,k K R B,k D D G,k D K R,k D I A,k E A A,k E K E,k E E L,k L A J,k A O E,k D D L,k G M I,k I E T,k J F E,k J F G,k E D R,k D E B,k J M E,k E L O,k F E F,k F T R,k A E M,k K E L,k F J S,k G T O,k K S S,k D A O]),
  ([N J M Q,P B D G,P F M O,N E G I,P J K O,P J K Q,P G K M,P J K M,N M O R,P F G M,N B F G,P E K M,N E G L],[k A A A,k A A B,k A A G,k A A K,k A A O,k K R B,k D K R,k A A F,k B Q A,k A O E,k E F M,k E B J,k B L D,k L A I,k L A K,k F B O,k F J Q,k I F G,k K E L,k D E Q,k E I Q,k F R L]), ([P G I K,N E G L,P G K M,P J K M,P J K O,P J K Q,P F G M,P E K M,N M O R,P I K M,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k K R B,k D K D,k G T L,k B B G,k B J D,k E A A,k F A R,k F I K,k F I L,k I K L,k A D I,k A A D,k A O E,k B E R,k E E T,k E R Q,k G O O,k B S G,k L A L,k F I F,k E B F,k F D D,k F K D,k F O F,k B D T,k B E L,k D L L,k B D R,k G B F,k D D L,k D E B,k F J E,k A L S,k E G D,k I E T,k F O O,k J F E,k J M A,k E D R]),
  ([N E G L,N M O R,P G K M,P J K M,P J K O,P J K Q,P F G M,P E K M,P I K M,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L A M,k B F J,k D Q J,k A A F,k A R A,k A A D,k B B F,k B F I,k E F M,k D L L,k D F L,k D K T,k J S L,k G T K,k K D S,k E B F,k B S J,k F D D,k G B I]), ([N G I K,P B D M,N M O R,N E F Q,P E G L,N O Q S,N B F J,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K O A,k D Q Q,k B F J,k D M I,k D Q J,k E A A,k A A F,k A A D,k E G I,k B F I,k G B G,k E F M,k D A R,k D F L,k D E J,k F R Q,k G B I,k I F B,k B S J,k J M E,k D T L,k G S G,k I G I,k G J M,k E J E]),
  ([N I J M,N K M Q,N M O R,P E G L,N E F M,P I K M,N E F Q,N K O R,P B K M,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k E B F,k E A J,k E A A,k A A F,k A R A,k A A D,k B Q A,k J T J,k D J G,k D O K,k E F M,k D O J,k E B J,k A M A,k F O F,k I F J,k I E T,k A M L,k D B O,k A D L,k E T I,k A J M,k A J K,k B S T,k A D R,k L A Q,k G T L,k A L F,k A L I,k I F D,k J F E,k E G D,k E D R,k F O O,k J M A]), ([N K M O,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k E A D,k D B I,k D O R,k D Q J,k E A A,k A A F,k A D I,k A A D,k E E T,k A R A,k A O D,k A Q T,k A O M,k L A G,k K T L,k B L R,k B O S,k D D I,k D K D,k D O I,k D O K,k D S M,k D S T,k E D B,k B L O,k D K G,k E R Q,k E A J,k L A O,k A M A,k E Q E,k I E T,k J F G,k A L R,k I E O,k L A R,k E M A,k F A O,k G O M,k G T K,k B S G,k A L F,k A L I,k B T O,k I F D,k J F E,k L A K,k E D R,k F B O,k F J Q,k F M O,k J M A,k K E L,k E G D,k F E M]),
  ([N M O R,P E G L,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k L A S,k D O R,k D Q J,k A A F,k A Q B,k A R I,k E M I,k A A D,k A O D,k B I G,k B O K,k D O K,k D S T,k E F M,k A R G,k B O J,k E F T,k A M A,k E Q E,k G S Q,k F L M,k F M E,k A K I,k I E T,k B F K,k E A F,k G T J,k G S T,k D G S,k E B F,k E Q Q,k F O T,k I S S,k B E O,k F D D,k F K D,k I F J,k D E A,k A J A,k G M O,k I E L,k B S J,k D G O,k J E J,k G B I,k G D F,k I E S,k D A A,k G J S,k E G D,k F R M,k E J G]), ([P J M O,N D G I,P E G L,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k L A S,k L A T,k B F J,k A A F,k E M I,k E G I,k B Q B,k F M F,k B F I,k B I G,k E B A,k F O A,k I F J,k D F L,k A M Q,k A L M,k I E L,k J E J,k A I O,k A L I,k D G M,k I E I,k G S Q,k J G M,k F O I,k E G E])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N D G I,P E G L,P J K Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k K O A,k K R B,k L A S,k L A T,k L B A,k A A F,k A R I,k F M F,k B J K,k B I G,k A R G,k B F L,k B F O,k A K I,k E B I,k B G F,k J O L,k D F Q,k B D I,k G S T,k G T J,k F Q B,k J E E,k E G E,k E O L,k J G F,k I K D]), ([P G L M,N J M O,P J K Q,P E G L],[k A A A,k A A J,k A A K,k A A M,k A A Q,k K O A,k K R B,k L A S,k L A T,k A R I,k F M F,k A R G,k B F L,k G T J,k A K I,k E B I,k G S T,k J O L,k F Q B,k J E E,k E G E,k E O L,k J G F,k I K D]),
  ([P L O R,P K R S,P E G I,N J K M,P A G I,P D G I,P F J Q,P Q R T,N I J Q,N K Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K O A,k D M J,k D Q K,k B F J,k A A F,k A A D,k J G F,k J G J,k J G M,k B S F,k B F I,k B I G,k F R G,k A R K,k F D A,k J E D,k E T G,k A S T,k F R Q,k G B G,k G B I,k E O L,k G O L,k E J E,k D E J,k B S L,k I J M,k B S O,k I J T,k J J J,k G J I,k D T Q,k G S D]), ([N J M O,P E G L,P J K Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k K O A,k K R B,k L A S,k L A T,k L B B,k L B D,k D Q J,k A A F,k A R I,k E G I,k B L Q,k F M F,k B F F,k B I G,k D B E,k D T B,k J E Q,k F O A,k J O L,k A D B,k A L I,k B M B,k J O F,k I E G,k D T D,k L B E,k D T I,k D T J,k J M K,k J O T,k J Q F,k F O D,k B K S,k J Q Q,k B K T,k J J I,k E L T]),
  ([N L O R,P E G L,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L A S,k L A T,k L B B,k L B F,k D Q J,k A A F,k E M I,k E G E,k E G I,k B L Q,k B I G,k F G A,k F O I,k J M K,k F O A,k G O Q,k G S Q,k F O D,k B M B,k B F F,k D B E,k D T D,k D T J,k A D B,k J L Q,k J Q Q,k E L T,k J J I]), ([P E G L,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k L A S,k L A T,k L B B,k L B G,k B F J,k D Q J,k A A F,k A R I,k A A D,k E G I,k F M F,k B O L,k F F R,k B F I,k F O A,k I E S,k A L I,k J G M,k I E G,k I E I,k J G J,k D A R,k E L L,k F R G,k F S F,k E T J,k D A F,k A J L,k G O K,k D T B,k J O F,k J O L,k L B E]),
  ([N B D G,N E G L],[k A A J,k A A M,k A D K,k A A D,k K D S,k B S J]), ([P B F J,P L O R,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K O A,k K R B,k D M I,k D Q J,k A R I,k E I A,k B O L,k F J F,k E G I,k I F D,k F D O,k J G J,k E Q J,k F A Q,k I E G,k B T R,k D D L,k F R E]),
  ([P L O R,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k L B I,k L B K,k B F J,k D I A,k D M I,k D O R,k D Q J,k A A D,k B O L,k F J F,k J G F,k E G I,k L B J,k B F I,k G B G,k A O D,k G B K,k I F D,k F O A,k G B I,k D E J,k A G R,k B T R,k J G M,k D F L,k A G Q,k I E I,k B S O,k D D L,k F R E,k G B F,k D L L,k I D K,k I O Q,k F K L,k E J E,k J G J,k G J G]), ([P D E G,P I J Q,N B F J,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k B F R,k K R B,k L A S,k L B L,k D I A,k D M I,k D O R,k D Q J,k A A F,k A D K,k G B F,k A Q B,k A A D,k E G E,k E Q J,k A O D,k B B T,k F A Q,k I L I,k B I G,k B O I,k E F M,k D L L,k A O F,k B D G,k A K I,k E F T,k B L L,k F L M,k E S O,k F J S,k F K Q,k E Q D,k B L K,k B F K,k J M K,k G T G,k F J Q,k E B F,k E F Q,k A G R,k B T R,k E A J,k F K D,k A G Q,k F R E,k J O K,k D G I,k B S O,k G J G,k E J G,k I R S,k I S M,k I S T,k J G S,k G D M,k D E M,k D I J,k I A E]),
  ([P I J Q,N B F J,P J K Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k K O A,k B F R,k K R B,k L A S,k L B L,k L B M,k D O R,k D Q J,k A A F,k A Q B,k E G E,k A O D,k I E G,k B I G,k E F M,k D D K,k D D L,k F L M,k F M E,k F I T,k B F K,k J E J,k J M K,k I E L,k E B F,k D D T,k F K D]), ([P G I O,N E J M,P B D I,P J K Q,P A B E,P E G I,N J K O],[k A A G,k A A O,k K R B,k I A S,k A A F,k I E K,k E G S,k E F M,k D I O,k G D G,k B I J,k A J J,k B I K]),
  ([N M O R,N J K O,P J K Q,N D G I,P B D I,P A B E,P E G I],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k K O A,k K R B,k L A S,k E A K,k A A F,k A D I,k E G G,k E G I,k B J M,k J F R,k E F M,k E F Q,k A D G,k B M O,k F O A,k B F L,k D F M,k E B F,k F G M,k I E I,k I F J,k B I B,k L B Q,k D G B,k D F T,k K T M,k J K D,k F O D,k J D T,k J K R,k E G R,k I J Q]), ([P M O R,P E G I,N E F K,N B F J,P G L M,N D E L,N K Q R,N I K Q,P K M O,P O R S],[k J G O,k F Q B,k K A O]),
  ([N G J K,N B F J,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k L A S,k L B I,k L B L,k B F J,k D L L,k D Q J,k A A F,k A R I,k A A D,k E G I,k L B J,k E G E,k B F I,k G B F,k B I G,k B O I,k D L T,k E F M,k A R G,k F O A,k G B I,k A G K,k K D S,k E F T,k B L L,k F M E,k A K I,k D F L,k B L K,k D R R,k J E J,k B M G,k A I L,k D D L,k F J B,k B S O,k G B J,k I E I,k B I B,k B T B,k L B S,k D G B,k L B R,k F M R,k I F G,k B G S,k G T I,k D F T,k B D Q,k I E K,k B I J]), ([N B F J,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k L A S,k L B I,k L B L,k L B O,k L B T,k D M I,k D O R,k D Q J,k A A F,k A Q B,k A A D,k L B J,k E G E,k B B F,k B E I,k I E L,k G B G,k A O D,k G B K,k B I G,k B O I,k E F M,k A O F,k E S O,k F I K,k B E G,k F J S,k E F T,k B L L,k B F K,k J M K,k B L K,k E B F,k E F Q,k F J Q,k F K D,k E A J,k D D T,k D G I,k G O J,k G T F,k F K R,k J O K,k E Q D,k B S O,k B T R,k F K O,k F R E,k J I J,k D E M,k I A M,k D I J,k G D M,k G D R,k I S M,k G K D,k E J G])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P G J K,P D E G,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k B E I,k L A S,k L B L,k L D A,k B B F,k D I A,k D M I,k D O R,k A A F,k A D K,k A R I,k A D I,k B E G,k E G E,k A E L,k E I A,k F B I,k F B S,k A O G,k A O D,k B I G,k B O I,k E F M,k E S O,k E R J,k E Q D,k B F L,k B K A,k J M K,k A E E,k F B B,k E F T,k F D S,k F K Q,k A I J,k B L K,k E B F,k E F Q,k E J J,k F R E,k I K Q,k G T G,k F B O,k F D D,k B T K,k B T R,k E A J,k E Q J,k G O B,k J O K,k D M M,k F D R,k F E S,k J I J,k D F S]), ([N E G I,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k L A S,k L B L,k L D A,k D K R,k B F J,k A A F,k A R I,k A D I,k E G E,k A E L,k E I A,k F B I,k F B R,k F B S,k B F I,k B I G,k B O I,k E F M,k A R G,k E R F,k E R J,k B F L,k B K A,k E A G,k J M K,k D K T,k E F T,k F D S,k A K I,k B L K,k E B F,k E F Q,k B M G,k I K Q,k G T A,k F B O,k F D D,k F J B,k D D L,k E A J,k B I B,k G O A,k L D B,k J O K,k D L J,k D M E,k D L L,k F D R,k E Q A,k B B S,k J F Q,k J I J,k D F A,k D L F,k F B D,k F J I,k F R E,k D M M,k B T R,k G O B]),
  ([P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O A,k K R B,k L A S,k L B I,k L B L,k L D A,k L D D,k D I A,k D M I,k D Q J,k A A F,k A R I,k A D I,k E G E,k A E L,k E I A,k F B I,k F B S,k A L E,k A K R,k E O M,k I E G,k B O I,k E F M,k A R G,k G I M,k E R J,k B K A,k J M K,k I E L,k B T Q,k E F T,k F D S,k A K I,k A B D,k A I F,k B L K,k E F Q,k G S S,k B T D,k F B O,k D R D,k D R S,k F A D,k J O K,k F D R,k J I J,k D E M,k D F D,k F R F,k F B E]), ([P E G I,N M O R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k A A F,k A Q B,k A D I,k E M I,k A A D,k B Q A,k E G I,k E A M,k J F T,k B I G,k B O K,k E F M,k B M D,k E F T,k J G A,k F L Q,k F M K,k D M M,k D R D,k B F K,k A L J,k G S O,k G T I,k E B F,k F D D,k F O F,k I L R,k I M G,k E G D,k A T T,k E L M,k F E D,k I T A,k E M S,k A T R,k G B Q,k E O G,k E S A,k G T M,k I E T,k I F J,k G R T,k D G S,k A I A,k G M L,k A I T,k D E T,k B S G,k D A A,k G D F,k F R M,k F S L,k E J E,k F S Q,k G J T]),
  ([P F J M,P A B F,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D F,k B F J,k D M I,k D O R,k A A F,k A Q B,k A D I,k A A D,k B Q A,k E G G,k E G I,k E A M,k J F T,k B F I,k A O D,k B I G,k D S T,k E F M,k A O F,k A A R,k B M D,k B M K,k D K T,k J G A,k F L A,k A B M,k F M R,k F I M,k D I J,k B F K,k E B F,k E I F,k F K D,k F O F,k I L R,k G B G,k K A J,k B E L,k E G D,k E I L,k E L M,k I T A,k A G B,k E J G,k E L B,k E L G,k B S G,k G R T,k G B R,k A I T,k G O J,k D G S,k B S O,k G K E,k I E T,k G D R,k G D E,k F S M,k G B S,k D D S,k G T F,k G B O,k B T R,k I D Q,k F S T,k D E T]), ([P A B F,N M O R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L D E,k L D F,k L D G,k A A F,k E M I,k A A D,k E A M,k A J O,k A Q S,k B I G,k D O K,k E F M,k A K B,k G S R,k I K M,k J G A,k D K D,k D D L,k D I J,k D J I,k E I Q,k A O I,k G E F,k G E K,k D M E,k A G Q,k I L O,k B S O,k E I L,k G D O]),
  ([N F J M,N M O R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k D Q D,k L D F,k L D I,k A A F,k A Q S,k A D I,k E M I,k B Q A,k E G I,k E A M,k A J O,k B I G,k E F M,k B T I,k A K B,k G S R,k I K M,k J G A,k F E D,k D K D,k D A M,k D D L,k D J I,k K B I,k E R Q,k A O I,k G L E,k I L O,k E J M,k D M E,k F T B,k G O A,k F S K]), ([N M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D F,k L D I,k L D J,k B F J,k D M I,k D O R,k A A F,k A D I,k B Q A,k E G G,k E G I,k E A M,k B F I,k A O D,k B I G,k D S T,k E F M,k A D G,k B M D,k B M K,k D K T,k A B D,k F M R,k F I M,k B T A,k B F K,k E B F,k F D D,k F K D,k I L R,k A E F,k G B G,k K A J,k B E L,k F E D,k G B S,k D D S,k G T F,k F R E,k B T R]),
  ([N B F K,P D E G,N A B F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K O A,k L D E,k D M I,k D Q J,k G B O,k A E L,k A Q B,k E G I,k E A M,k G B G,k G B K,k A O F,k B M K,k F R E,k F L A,k B M L,k B T R,k B F B,k I A L]), ([N B F J,P D E G,N A B F],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k K O A,k L D E,k L D L,k D M I,k D Q J,k E G I,k E A M,k J F T,k G B G,k G B K,k B M K,k F E D,k D T G,k F R E,k B M L,k E Q F,k B T R,k A T L,k A L G,k I L A]),
  ([P A D E,P D E G,N E G I,N A B F],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k K O A,k L D E,k L D K,k F R E,k L D L,k L D M,k D K R,k B F J,k E A M,k J F T,k B Q B,k A E K,k A O E,k B F I,k B M K,k B O L,k J G A,k D K T,k E G E,k D L D,k F A R,k G G F,k F F G,k E A D,k F B A,k F B L,k D L L,k J I Q,k F S B,k D L I,k A B G,k G I D,k E J L]), ([P J K M,N I K M,N F K O,N F K Q,N E G I,P D E I,P E G J,P B F J,P F J M],[k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D K,k A Q T,k F B K,k F B L,k A D I,k I L A,k J G L,k E R G,k D A M,k E G E,k F R T,k J I Q,k D L I,k I L K,k D M R,k G I F,k G Q Q,k E J O,k F T G]),
  ([N J K M,P B F J,N E G I,P B F M,N I M Q,P D E I],[k A A A,k A A G,k A A J,k A A K,k A A O,k A A Q,k K O A,k L D E,k L D K,k D L E,k A G E,k E A D,k E A E,k A J O,k A E L,k E G I,k E A M,k J F T,k A D K,k G B D,k F E D,k B O L,k E G B,k A D T,k E G E,k F A K,k F F G,k G F R,k G G A,k A M I,k D M O,k D M R,k J Q G,k I L K,k F D B,k D F T,k J G T]), ([P D E G,P F J M,N E G I,N A B F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L D L,k L D M,k L D O,k D K R,k D M I,k A D I,k E G I,k E A M,k J F T,k B Q B,k A E Q,k A O E,k A D G,k B M K,k F E D,k B O L,k D T G,k E G B,k J G A,k K T B,k A D S,k B M L,k F B Q,k E G E,k E Q F,k D L D,k A T L,k B F O,k F A J,k A L G,k I L J,k E B M,k B T R,k I L M,k E Q I,k L D R,k E R G,k F B L,k J O B,k F D J,k J I D,k D L I,k I L K,k D M R,k A M E,k G Q K,k E Q K,k F D L,k L D Q,k D L S]),
  ([N D E G,P B E G,N E G I],[k A A A,k A A G,k A A O,k A A Q,k K O A,k L D E,k L D K,k D D K,k D D L,k A A F,k E G I,k E A M,k A O G,k F J F,k K T B,k B I G,k F L A,k E G E,k I K Q,k D E E,k F Q B,k G F B,k J E O]), ([N A B F,N E G I],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k A A F,k A D I,k E M I,k E G I,k E A M,k J F T,k B Q B,k B I G,k A D G,k B O L,k E G B,k J G A,k A B D,k E G E,k B T A,k L D T,k L D L,k L D M,k L D S,k F E D,k A R A,k D J L,k G S R,k I K M,k E A E,k F F B,k J L E,k K B I,k F D B,k J Q G])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P B F J,P A B F],[k A A A,k A A J,k A A K,k A A M,k A A Q,k K O A,k L D K,k E G T,k E I B,k E I D,k E M I,k E A D,k J G F,k E G E,k E M B,k J L E,k F T S,k D J L]), ([P B F K,P G J M,N E G I,P K M Q,N I J M,N E G J,P B D I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E A,k B B L,k D K S,k D I A,k D L L,k D M I,k E G I,k B J T,k E A M,k J F T,k B Q B,k A B F,k L E B,k F J J,k A O E,k G B E,k E A D,k E I L,k B O L,k E G B,k G B G,k B G D,k A D J,k E J K,k I L L,k E G E,k E B M,k G F O,k G G B,k E B J,k I L M,k J Q G,k D G J,k E I O,k F K A,k I R A,k I R D,k J G T,k G G J,k D E O,k D I O,k I D I]),
  ([N B F K,P K M Q,P G J K,N D E I,N F K M,P B D I,P D E G],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k K O A,k L D E,k L D K,k G D O,k B B F,k D O R,k G B O,k E G I,k E A M,k J F T,k B Q B,k A O G,k A O D,k B O L,k E G B,k J G A,k F L A,k E G E,k A J J,k D E L,k D I O,k G D Q,k I D L,k I D M,k D I L,k D B M,k J Q G,k J G T,k F K A]), ([N J K M,N E G I],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E A,k B F L,k D K R,k D M J,k E A D,k E A E,k A A F,k A A D,k E A M,k J F T,k B Q B,k L E B,k A O E,k J L S,k B I G,k B O L,k D T G,k E G B,k J G A,k G B G,k B K L,k E G E,k B F F,k D L D,k A G B,k K A J,k F F G,k F Q B,k B S G,k I K Q,k G G D,k D D L,k A I L,k E O S,k B S O,k L E E,k E I L,k L E D,k I L J,k D L O,k F O I,k J L E,k G D M,k F K A,k D I L,k J Q G]),
  ([P B F K,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L E A,k L E F,k D K R,k D M I,k A A D,k E G I,k E A M,k J F T,k A B F,k L E B,k A R A,k A O E,k B M K,k E I L,k B O L,k D O M,k E G B,k E J M,k G B G,k A Q T,k B M L,k E I K,k E G E,k A G B,k A F A,k E I I,k E M J,k A F M,k B K L,k I K T,k B S G,k J O B,k I A D,k G I B,k K A J,k E B M,k E J A,k A G Q,k E S M,k I L M,k I R E,k B S O,k D G J,k J G T,k I R J,k D E O,k G G J,k I D D,k D I O]), ([N E G K,P E I O,P G J K,P A B F,N B F K,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E B,k B E E,k B B F,k D M I,k D O R,k A A D,k E G I,k E A M,k J F T,k B E B,k A O G,k G B G,k A O D,k B M K,k B O L,k E G B,k F L A,k F J M,k B M L,k F I R,k E G E,k I D M,k J O B,k B F B,k B F M,k D I O,k I A L,k E B M,k A G R,k B T R,k I D O,k A G Q,k B S O,k G G G,k G G K,k G G O,k I R L,k E J A,k G F D,k G F I,k G G L,k D E Q,k E L Q,k F R R,k F T M]),
  ([N D E G,N E G I],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k A G E,k B T O,k D D K,k D D L,k L E A,k L E F,k A A D,k E A M,k B Q B,k A G B,k A O G,k F J F,k I L E,k K T B,k L E B,k B J O,k F M F,k B M K,k B S G,k E G E,k E K E,k B L D,k J E O,k F K R,k K E L,k G E O,k G T O,k K S Q]), ([N E G I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L E A,k L E F,k L E G,k L E J,k D K R,k D I A,k D M I,k A A D,k E A M,k J F T,k L E B,k B J O,k G B O,k A O E,k B O L,k E G B,k G B F,k G B G,k E G E,k D L L,k D L Q,k F J M,k L E I,k J O B,k D E O,k G O T,k F K I,k J G T,k B S O,k J I D,k I R E,k G E R,k E J A]),
  ([N F M S,N B F J,N E F K,P G J K],[k A A A,k A A B,k A A G,k A A O,k A A Q,k K O A,k L D E,k L E K,k D O R,k D Q J,k E G I,k E A M,k J F T,k A O D,k B M K,k I R M,k D T G,k I R E,k B M L,k I B S,k J I A,k A T L,k D G B,k I A B,k G B I,k L B J]), ([N B F K,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k D M I,k A A F,k A E L,k G B M,k J F T,k B Q B,k A K R,k L E L,k B O L,k D O M,k D T G,k J G A,k E O A,k E G E,k A O B,k B F F,k G T O,k E A D,k F F G,k F Q B,k G F S,k K A O]),
  ([P K M O,N B F J,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E M,k D O R,k D Q J,k A A F,k J F T,k B Q B,k F D T,k A O D,k B O L,k D O M,k D T G,k J G A,k E G E,k A O B,k B F F,k F F G,k G F O,k G F S,k K A O,k E M M,k I Q T,k I R B,k J G T,k I A F,k I A I,k D F T,k L B J,k G B I]), ([N B F J,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k L E K,k L E O,k D M I,k D O R,k E A D,k A K R,k A O D,k G T O,k I K R,k E O A,k E M J,k L E L]),
  ([P J K M,P G J K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L E K,k L E M,k L E Q,k D M I,k A R A,k A D I,k E G I,k E A M,k J F T,k E G T,k A K R,k A Q T,k A D G,k B M K,k F E D,k D T G,k E T T,k E M J,k A B D,k B M L,k B T B,k A T L,k I A B]), ([N E F K,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E M,k L E Q,k L E R,k B B F,k D M I,k D O R,k A A F,k A D I,k E G I,k E A M,k J F T,k B Q B,k G B L,k L E B,k E A D,k A L D,k E O O,k A K R,k E M G,k F E D,k B O L,k D T G,k J G A,k A B D,k F D S,k A L B,k E G E,k B F F,k D J I,k G S S,k F F G,k G S T,k B D O,k G F T,k B T B,k B T Q,k D R J,k F A B,k I D D,k J G T,k D E O,k D F E,k F R F,k F S J,k G K T,k E J M]),
  ([P G J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E Q,k L E R,k L E S,k B B F,k D O R,k A D I,k E G I,k E A M,k J F T,k L E B,k E A D,k E M M,k E O O,k A O D,k E M G,k A D G,k B O L,k D T G,k I Q T,k A B D,k E G E,k F F G,k I R B,k J G T,k G F O,k D J K,k I A F,k I A I,k I A K,k D R J,k B T Q,k B T D,k F S I,k E J M,k G K R,k G K T,k D E O,k F R F]), ([N I O R,N A B F,P A D E,P I O Q,N B K Q,N E I O],[k A A A,k A A B,k A A M,k D E O,k D O R,k F R F,k E K A,k G K T,k D J K])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P J K S,N F K S],[k A A K,k A R M,k A R O]), ([P E F K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E T,k D Q J,k E M I,k E M J,k E M M,k E G I,k E A M,k J F T,k E O M,k L F B,k B O L,k D T G,k E G E,k I R B,k J G T,k J L E,k D J L,k A Q T,k D R M,k E M B,k F F G,k G F O,k D A L,k I A F,k I A I,k I A K,k D F T,k D R J,k B T Q,k L B J,k F S I,k G B I,k E J M,k F T S,k A B B,k L F A,k B T D,k G K R]),
  ([P I O Q,P E I O,N I O R,N A B F],[k A A A,k A A B,k A A K,k A A O,k K O A,k L D E,k L E T,k L F D,k D Q J,k E G I,k E A M,k J E R,k I D D,k D B B,k F E D,k F R Q,k A E L]), ([P G I O,N A B F,N I Q R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E T,k L F D,k E A M,k J F T,k B Q B,k D G F,k I A A,k B M K,k B O L,k E G B,k J E S,k B M L,k E G E,k B D M,k A T L,k B K L,k F E B,k I R L,k G S S,k J E F,k J E K,k A E L,k E O A,k F Q B,k E O L,k F R M,k I A F,k I B E,k I K G,k D A A,k F E I,k G Q B,k G E J]),
  ([N A B F,N I O R,N I Q R],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A Q,k K O A,k L D E,k L E K,k L F D,k L F F,k D M I,k D Q J,k E E D,k E E E,k E A M,k J F T,k D B B,k D R J,k E O M,k B M K,k D T G,k F R Q,k L F E,k A E L,k D E O,k A E K,k F E B,k I A B,k B T Q,k F S D,k L F A,k A B G,k E J M]), ([N G I O,N B F J,N I O R],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E T,k L F D,k D B B,k D F T,k D R K,k D M I,k D Q J,k A A D,k D R J,k E G I,k B F T,k E A M,k J F T,k J E T,k G B G,k F R Q,k G B I,k F R G,k B G I,k B M K,k D T G,k D E O,k B S J,k L B J,k B K J,k B F E,k I D D,k G R G,k G S T,k A T T,k I R M,k F Q B,k A T O,k E O A,k D R M,k E J B,k I A I,k G E T,k A F F]),
  ([P G I O],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E T,k L F D,k A A D,k E A M,k J F T,k B Q B,k D G F,k J E R,k I A A,k B M K,k B O L,k E G B,k J E S,k B J B,k D I O,k A T Q,k B M L,k E G E,k B D M,k B J A,k A T O,k A T L,k B K L,k I R L,k G S S,k L F F,k J E F,k I A S,k J E K,k E O A,k F Q B,k E J B,k E O L,k I A F,k D R M,k I B E,k I K G,k A F F,k E L Q,k G E J,k G F D,k G Q B,k G Q E,k D A A,k B S O,k F R I,k G G I,k F T L]), ([N E F S,N E F M,P J K M,N B F J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L F J,k B F J,k D M I,k D Q J,k A A D,k J F T,k B Q B,k L F I,k B F I,k G B G,k B O L,k D T G,k E G B,k J G A,k E G E,k I K A,k G O S,k B S J,k G B I,k D F L,k D F Q,k G T L,k I J O,k J I Q,k F M M,k I K B,k J K O,k I E B,k D G B]),
  ([N E F M,P J K M,N B F J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L E K,k L F D,k L F J,k L F K,k B F J,k D Q J,k A R A,k B F T,k E A M,k J F T,k D R J,k L F I,k E O L,k B F I,k G T K,k B F S,k B O L,k D T G,k E G B,k J D S,k B G R,k E G E,k J E F,k J I D,k A T L,k I B S,k J E B,k I A B,k J O B,k L B J,k G B I,k D F L,k D G B,k F G G,k J J T]), ([P E F M,P I O R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E T,k L F D,k B F J,k D Q J,k A F Q,k E M S,k E O A,k E O B,k B J B,k E G I,k B F T,k E A M,k J F T,k B Q B,k A K F,k B F I,k B F S,k I R M,k B O L,k D T G,k E G B,k I M I,k B G R,k I B S,k E G E,k D R M,k A T L,k J G T,k I R F,k I A B,k A R O,k J A L,k J O B,k L B J,k A S L,k E R B,k J I D,k E S D,k D F L,k D G B,k I K J,k J K J]),
  ([N B F J],[k A A A,k A A G,k A A J,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E T,k L F D,k L F J,k A A F,k J F T,k B Q B,k L F I,k B O L,k D O M,k D T G,k J G A,k L F M,k E G E,k A O B,k B F F,k L F L,k D R M,k F F G,k F Q B,k G F S,k K A O]), ([P I M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L F D,k L F J,k L F O,k D O R,k D Q J,k A A F,k E G I,k B F T,k E A M,k J F T,k B Q B,k D R J,k A E L,k G B L,k L E B,k E M G,k E O M,k B F S,k B O L,k D T G,k J G A,k B I I,k F E D,k A B D,k B G R,k B O I,k D J I,k I D A,k A T L,k E F T,k B T D,k I A B,k F B G,k F A F,k B T Q,k D E L,k F R F]),
  ([P I Q R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L E K,k L E T,k L F O,k L F Q,k D Q J,k A D I,k B J A,k E G I,k E A M,k J F T,k B I R,k L F M,k J I A,k E G B,k G T K,k E R K,k F D B,k J I E,k J Q G,k B J S,k D R O,k D F I,k F B L,k F D J,k J O B]), ([P J K M],[k A A A,k A A B,k A A K,k A A O,k A A Q,k K O A,k L D E,k L E K,k L F O,k L F R,k D Q J,k A R A,k E A M,k J F T,k E G T,k F B L,k B O L,k E G B,k L F G,k E G E,k J O B,k L F M,k F D J,k G T K,k J I D]),
  ([],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E T,k L F D,k L F J,k L F O,k L F Q,k L F R,k L F S,k D O R,k D Q J,k A A F,k E G I,k E A M,k E A Q,k J F T,k B Q B,k D R J,k A E L,k G B L,k L E B,k B I M,k D R M,k D R O,k E M G,k E O M,k B O L,k D T G,k E G B,k J E S,k B I I,k F E D,k A B D,k L F G,k F D S,k D J I,k E G E,k B F F,k D E F,k I D A,k G S S,k J G T,k G S T,k I B T,k B T D,k F D B,k B T Q,k B O E,k J Q G,k D T M,k D R G,k F A E,k F B F,k D E L,k F R F])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.leaf rs9) (.node (.leaf rs10) (.leaf rs11))))) (.node (.node (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14))) (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17)))) (.node (.node (.leaf rs18) (.node (.leaf rs19) (.leaf rs20))) (.node (.leaf rs21) (.node (.leaf rs22) (.leaf rs23)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p6 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p7⟩
  have he8 : EvalCl fn [N F J K] := ⟨N F J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 7 8 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [N D E F,N O Q R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨N D E F, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [N D E F] := ⟨N D E F, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 2 3 4 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p11⟩
  have he12 : EvalCl fn [N I L O] := ⟨N I L O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 6 9 11 <;> first | rfl | exact absurd hv p12⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2.main
