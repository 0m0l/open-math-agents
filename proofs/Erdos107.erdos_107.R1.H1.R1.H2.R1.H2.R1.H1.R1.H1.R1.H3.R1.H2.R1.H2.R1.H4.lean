import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H4`

Verified kernel-checked V16 Trie-LRAT refutation (2608 original clauses, 551
learned clauses, 16203 unit-propagation hints, max 89 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [N K O Q,N O Q R], [P K O Q], [N M Q R,N J K M], [N M Q R], [N M O S]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1F A B D F, .m1T A B D F, .m3F A B D F, .m1F A B D G, .m1T A B D G, .m3F A B D G, .m2F A B D I,
  .m3F A B D I, .m1F A B D J, .m1T A B E F, .m2F A B E F, .m3T A B E F, .m3T A B E G, .m1F A D E F, .m3F A D E F,
  .m3F A D E G, .m3F A D E L, .m2F A D F G, .m3F A D F G, .m3F A D F L, .m3F A D G I, .m1F A D G L, .m3F A D G L,
  .m1F A D I L, .m3T A D I M, .m3T A E F J, .m3T A E F K, .m3T A E G K, .m3T A F G J, .m2F A F G L, .m3F A F G L
]
private def sp1 : List (OrigSpec) := [
  .m3T A F I J, .m3F A L M O, .m1T B D E F, .m2T B D E F, .m3T B D E F, .m1T B D E G, .m2T B D E G, .m3T B D E G,
  .m1T B D E I, .m3T B D E I, .m1T B D E L, .m3T B D E L, .m1F B D F G, .m1T B D F G, .m3F B D F G, .m3T B D F G,
  .m1F B D F I, .m3F B D F I, .m1F B D F J, .m2T B D F J, .m3T B D F J, .m1F B D F L, .m3F B D F L, .m3T B D F L,
  .m1F B D G I, .m3F B D G I, .m3T B D G J, .m1F B D G K, .m1F B D G L, .m2F B D G L, .m3F B D G L, .m3F B D G M
]
private def sp2 : List (OrigSpec) := [
  .m1T B D I J, .m3T B D I J, .m1F B D I K, .m1T B D I K, .m1F B D I L, .m3F B D I L, .m1F B D L M, .m3F B D L M,
  .m2F B E F G, .m3F B E F G, .m3T B E F I, .m1T B E F K, .m3T B E F M, .m3F B E G I, .m1T B E I K, .m2F B F G I,
  .m3T B F G J, .m2F B F G K, .m3T B F G K, .m2F B F G L, .m3F B F G L, .m1T B F I J, .m3F B F I K, .m3T B F I L,
  .m3T B F J O, .m3F B F L M, .m2T B G I J, .m3T B G I J, .m2F B I L M, .m3F B I L M, .m1F D E F G, .m2F D E F G
]
private def sp3 : List (OrigSpec) := [
  .m2T D E F G, .m3F D E F G, .m1F D E F I, .m2F D E F I, .m2T D E F I, .m3F D E F I, .m3T D E F I, .m1F D E F J,
  .m2F D E F J, .m2T D E F J, .m3T D E F J, .m1F D E F K, .m3F D E F K, .m1F D E F L, .m2F D E F L, .m3F D E F L,
  .m1F D E G I, .m2F D E G I, .m2T D E G I, .m3T D E G I, .m1F D E G J, .m1T D E G J, .m2F D E G J, .m3F D E G J,
  .m1F D E G K, .m2F D E G K, .m1F D E G L, .m1T D E G L, .m2F D E G L, .m1T D E I J, .m1F D E I K, .m1F D E I L
]
private def sp4 : List (OrigSpec) := [
  .m2F D E I L, .m3F D E I L, .m3F D E J L, .m3F D E K L, .m1F D E L M, .m2F D E L M, .m2F D E L O, .m3F D E L O,
  .m1F D F G I, .m2F D F G I, .m2T D F G I, .m3F D F G I, .m2F D F G J, .m2T D F G J, .m3F D F G J, .m3T D F G J,
  .m1F D F G K, .m1F D F G L, .m1T D F G L, .m2F D F G L, .m2T D F G L, .m3F D F G L, .m3T D F G L, .m2F D F G O,
  .m1T D F I J, .m2T D F I J, .m3T D F I J, .m1F D F I K, .m1F D F I L, .m1T D F I L, .m2F D F I L, .m2T D F I L
]
private def sp5 : List (OrigSpec) := [
  .m3F D F I L, .m3T D F I L, .m1F D F J K, .m2T D F J K, .m3T D F J K, .m3T D F J L, .m2F D F J M, .m3F D F J M,
  .m1F D F L M, .m1T D F L M, .m2F D F L M, .m3F D F L M, .m2F D F L O, .m3F D F L Q, .m2F D F L S, .m3F D F L S,
  .m2F D F L T, .m3F D F L T, .m1T D F M O, .m2F D F M Q, .m1F D G I J, .m2T D G I J, .m3T D G I J, .m1F D G I K,
  .m1F D G I L, .m2F D G I L, .m2T D G I L, .m3F D G I L, .m3F D G I M, .m1F D G I O, .m1F D G J K, .m1F D G J L
]
private def sp6 : List (OrigSpec) := [
  .m2T D G J L, .m3F D G J L, .m1F D G J M, .m3F D G J M, .m1F D G K L, .m3T D G K M, .m1F D G L M, .m2F D G L M,
  .m2T D G L M, .m3F D G L M, .m3T D G L M, .m3F D I J K, .m3F D I K L, .m3T D I K M, .m1F D I L M, .m2F D I L M,
  .m2T D I L M, .m2T D I L O, .m2T D I M Q, .m3T D I M Q, .m2F D J K L, .m3F D J K L, .m3T D J K Q, .m3T D J L M,
  .m2T D K L M, .m2F D L M O, .m3F D L M O, .m1F E F G I, .m1T E F G I, .m2F E F G I, .m2T E F G I, .m3F E F G I
]
private def sp7 : List (OrigSpec) := [
  .m3T E F G I, .m1F E F G J, .m2T E F G J, .m3T E F G J, .m1T E F G K, .m2T E F G K, .m3F E F G K, .m3T E F G K,
  .m2F E F G L, .m3F E F G L, .m1T E F I J, .m2T E F I J, .m3T E F I J, .m1F E F I K, .m1T E F I K, .m3F E F I K,
  .m3T E F I K, .m1F E F I L, .m2F E F I L, .m2T E F I L, .m3F E F I L, .m2T E F I Q, .m1F E F J K, .m2F E F J K,
  .m2T E F J K, .m3F E F J K, .m3T E F J K, .m1F E F J O, .m1F E F K L, .m3F E F K L, .m1T E F K Q, .m2T E F K Q
]
private def sp8 : List (OrigSpec) := [
  .m3T E F K Q, .m1T E F L M, .m2T E G I J, .m3T E G I J, .m1F E G I K, .m1T E G I K, .m1F E G I L, .m2F E G I L,
  .m3F E G I L, .m3F E G I M, .m1F E G J K, .m2T E G J K, .m3F E G J K, .m3T E G J K, .m2T E G J M, .m3F E G J M,
  .m2T E G J Q, .m3F E G J Q, .m1F E G K L, .m1T E G L M, .m2F E G L M, .m2F E G L O, .m3F E G L O, .m1T E G L Q,
  .m1T E G O Q, .m2F E I J K, .m3F E I J M, .m2F E I J O, .m3T E I K Q, .m2F E I L M, .m2T E I L M, .m3F E I L M
]
private def sp9 : List (OrigSpec) := [
  .m2T E I L O, .m3T E I L O, .m1T E I M Q, .m2F E J K L, .m3F E J K L, .m1T E J K M, .m1T E J K Q, .m3T E J K Q,
  .m1T E J L M, .m1T E J O Q, .m3T E J O R, .m3T E K L M, .m1T E K O Q, .m2T E K O Q, .m3T E K O Q, .m3T E K Q R,
  .m1F F G I J, .m1T F G I J, .m2T F G I J, .m3T F G I J, .m1F F G I K, .m1T F G I K, .m3T F G I K, .m1F F G I L,
  .m1T F G I L, .m2F F G I L, .m2T F G I L, .m3F F G I L, .m3T F G I L, .m1F F G I M, .m1T F G I M, .m2F F G I M
]
private def sp10 : List (OrigSpec) := [
  .m3F F G I M, .m2F F G I S, .m3F F G I S, .m1F F G J K, .m1T F G J K, .m2F F G J K, .m2T F G J K, .m3F F G J K,
  .m3T F G J K, .m2F F G J L, .m1F F G K L, .m2F F G K L, .m3F F G K L, .m1F F G K M, .m1T F G K M, .m2T F G K Q,
  .m1F F G L M, .m1T F G L M, .m3T F G L M, .m3F F G L O, .m1T F G L Q, .m1F F G L S, .m3T F G M Q, .m2T F G O Q,
  .m3T F G O Q, .m1T F I J K, .m2F F I J K, .m3F F I J K, .m1T F I J L, .m2F F I J L, .m1T F I J M, .m2T F I J Q
]
private def sp11 : List (OrigSpec) := [
  .m2T F I J R, .m1F F I K L, .m2F F I K L, .m3F F I K L, .m2F F I K M, .m3T F I K M, .m2T F I K Q, .m3F F I K Q,
  .m1F F I L M, .m2F F I L M, .m3F F I L M, .m3T F I L M, .m2T F I L O, .m3T F I L O, .m1F F I L Q, .m2F F I L S,
  .m3F F I L S, .m2F F I L T, .m3F F I L T, .m3F F I M Q, .m3T F I M Q, .m2F F I O T, .m3T F I Q R, .m2F F J K L,
  .m3F F J K L, .m1F F J K M, .m1T F J K M, .m2F F J K M, .m3F F J K M, .m1F F J K O, .m2T F J K O, .m1F F J K Q
]
private def sp12 : List (OrigSpec) := [
  .m2F F J K Q, .m2T F J K Q, .m3F F J K Q, .m3T F J K Q, .m2F F J L T, .m3F F J L T, .m1T F J M Q, .m3T F J M Q,
  .m2F F J M T, .m1T F J O Q, .m3T F J O R, .m2F F J S T, .m3T F K L M, .m3T F K L O, .m2T F K L Q, .m3T F K L Q,
  .m1F F K L S, .m2F F K L S, .m2F F K L T, .m3F F K L T, .m3T F K M O, .m1T F K M Q, .m3T F K M S, .m3F F K M T,
  .m1T F K O Q, .m3T F K O Q, .m1F F K O S, .m3T F K Q R, .m1F F L M O, .m2F F L M O, .m3F F L M O, .m2T F L M Q
]
private def sp13 : List (OrigSpec) := [
  .m3F F L M Q, .m2F F L M S, .m3F F L M S, .m2F F L M T, .m2T F L O Q, .m1F F L O S, .m2F F L S T, .m3F F L S T,
  .m2F F M O S, .m3F F M O S, .m3T F O Q T, .m1T G I J K, .m2F G I J K, .m1T G I J L, .m1T G I J O, .m2T G I J Q,
  .m3T G I J Q, .m2T G I J R, .m1F G I K L, .m2F G I K L, .m3F G I K L, .m1T G I K M, .m2T G I K M, .m2T G I K O,
  .m2T G I K Q, .m3F G I K Q, .m3T G I K Q, .m2T G I K R, .m3T G I K R, .m1F G I L M, .m1T G I L M, .m2F G I L M
]
private def sp14 : List (OrigSpec) := [
  .m2T G I L M, .m3T G I L M, .m1F G I L O, .m2T G I L O, .m3T G I L O, .m2F G I L S, .m3F G I L S, .m2F G I L T,
  .m3F G I L T, .m1F G I M O, .m2T G I M O, .m3T G I M O, .m2T G I M Q, .m3F G I M Q, .m3T G I M Q, .m1F G I M S,
  .m2F G I M S, .m1T G I O Q, .m2T G I O Q, .m3T G I O Q, .m3T G I O R, .m2F G I O S, .m2T G I Q R, .m3T G I Q R,
  .m2F G I S T, .m2T G I S T, .m2F G J K L, .m3F G J K L, .m1F G J K M, .m2T G J K M, .m3T G J K M, .m3F G J K O
]
private def sp15 : List (OrigSpec) := [
  .m2T G J K Q, .m3T G J K Q, .m3T G J L M, .m2T G J L Q, .m2T G J M Q, .m3T G J M Q, .m1T G J O Q, .m2T G J O Q,
  .m3T G J O Q, .m3T G J O R, .m3T G J Q R, .m2T G K L M, .m3T G K L M, .m2F G K L T, .m3F G K L T, .m2F G K M O,
  .m3F G K M O, .m3T G K M O, .m1T G K M Q, .m3T G K M Q, .m1T G K O Q, .m2T G K O Q, .m3T G K O Q, .m3T G K O R,
  .m3T G K Q R, .m3F G L M O, .m2T G L M Q, .m2F G L M S, .m3F G L M S, .m2T G L O Q, .m3F G L O Q, .m3T G L O Q
]
private def sp16 : List (OrigSpec) := [
  .m2F G L O S, .m3F G L O S, .m2F G L O T, .m3F G L O T, .m2T G M O Q, .m3F G M O Q, .m2F G M O S, .m3F G M O S,
  .m2F I J K L, .m3F I J K L, .m1F I J K M, .m2F I J K M, .m3F I J K M, .m1F I J K O, .m2F I J K O, .m3F I J K O,
  .m1F I J K Q, .m3F I J K Q, .m1F I J L M, .m2F I J L O, .m2F I J M O, .m1T I J M Q, .m3T I K L M, .m1T I K L O,
  .m1T I K M O, .m2F I K M O, .m3T I K M O, .m1F I K M Q, .m1T I K M Q, .m2T I K M Q, .m3T I K M Q, .m1T I K O Q
]
private def sp17 : List (OrigSpec) := [
  .m2T I K O Q, .m3T I K O Q, .m2F I K Q R, .m2T I K Q R, .m3F I K Q R, .m3T I K Q R, .m2F I K Q S, .m3F I K Q S,
  .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1T I L M Q, .m2T I L M Q, .m2F I L M S, .m3F I L M S, .m3T I L M S,
  .m1F I L M T, .m1T I L M T, .m2F I L M T, .m2T I L M T, .m3F I L M T, .m2T I L O Q, .m3T I L O Q, .m1T I L O S,
  .m3T I L O S, .m1T I L O T, .m3T I L O T, .m3F I L Q T, .m1F I L S T, .m3F I L S T, .m3T I L S T, .m2T I M O Q
]
private def sp18 : List (OrigSpec) := [
  .m3F I M O Q, .m3T I M O Q, .m3T I M O T, .m2F I M Q R, .m3T I M Q T, .m3F I M R T, .m2F I O Q R, .m2F I O Q S,
  .m3T I O R T, .m3T I O S T, .m3F J K L O, .m1F J K L Q, .m3F J K L Q, .m2F J K L T, .m3F J K L T, .m1T J K M O,
  .m2F J K M O, .m3T J K M O, .m1T J K M Q, .m2T J K M Q, .m3T J K M Q, .m1T J K M R, .m2F J K M T, .m2T J K O Q,
  .m3T J K O Q, .m1T J K O R, .m3T J K O R, .m1T J K Q R, .m2T J K Q R, .m3T J K Q R, .m2F J K Q T, .m2F J L M O
]
private def sp19 : List (OrigSpec) := [
  .m2T J L M O, .m3F J L M O, .m1T J L O Q, .m2F J L S T, .m2T J M O Q, .m2F J M O S, .m3F J M O S, .m2F J O Q R,
  .m3T J Q R T, .m3T K L M O, .m2T K L M Q, .m3T K L M R, .m1T K L M S, .m1T K L M T, .m1T K L O Q, .m2F K L O Q,
  .m1T K L O R, .m1T K L O T, .m2T K L Q R, .m1T K L Q T, .m1T K L S T, .m3F K L S T, .m3T K L S T, .m1T K M O Q,
  .m2F K M O Q, .m3F K M O Q, .m2F K M O S, .m3F K M O S, .m2F K M Q R, .m3F K M Q R, .m2F K M Q S, .m1T K M Q T
]
private def sp20 : List (OrigSpec) := [
  .m2F K M R S, .m3T K M S T, .m1T K O Q R, .m3T K O Q T, .m1T K O R T, .m3T K Q R T, .m2T K R S T, .m3T K R S T,
  .m1F L M O Q, .m2T L M O Q, .m2F L M O S, .m3F L M O S, .m1F L M O T, .m2F L M Q R, .m2F L M Q S, .m2F L M Q T,
  .m2F L M R S, .m3F L M R S, .m2F L M S T, .m3F L M S T, .m2F L O Q R, .m3F L O Q R, .m2F L O Q S, .m2F L O R S,
  .m2F M O R S, .m2F M O S T, .m3F M O S T, .m3F M Q R S, .m2F O Q R T, .m3F O Q R T, .m2F O Q S T, .m2T O R S T
]
private def sp21 : List (OrigSpec) := [
  .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E M, .k5 A B D E O, .k5 A B D F G,
  .k5 A B D F I, .k5 A B D F J, .k5 A B D G I, .k5 A B D G J, .k5 A B D G K, .k5 A B D I J, .k5 A B D I K, .k5 A B D I O,
  .k5 A B D J K, .k5 A B D L M, .k5 A B D M O, .k5 A B D M Q, .k5 A B E F G, .k5 A B E F J, .k5 A B E F K, .k5 A B E F Q,
  .k5 A B E G J, .k5 A B E G K, .k5 A B E I J, .k5 A B E J K, .k5 A B E J Q, .k5 A B E K Q, .k5 A B E M Q, .k5 A B F G J
]
private def sp22 : List (OrigSpec) := [
  .k5 A B F G K, .k5 A B F I J, .k5 A B F J K, .k5 A B F J Q, .k5 A B F O Q, .k5 A B G I J, .k5 A B G J Q, .k5 A D E F J,
  .k5 A D E F K, .k5 A D E G I, .k5 A D E G J, .k5 A D E G K, .k5 A D E I J, .k5 A D E J K, .k5 A D F G J, .k5 A D F I J,
  .k5 A D F I K, .k5 A D F J K, .k5 A D F K Q, .k5 A D G I J, .k5 A D G J K, .k5 A D G K Q, .k5 A D G L M, .k5 A D G L O,
  .k5 A D G M Q, .k5 A D I J Q, .k5 A D J K Q, .k5 A D M O Q, .k5 A E F G J, .k5 A E F G K, .k5 A E F I J, .k5 A E F J K
]
private def sp23 : List (OrigSpec) := [
  .k5 A E F J Q, .k5 A E F K Q, .k5 A E F O Q, .k5 A E G I J, .k5 A E G J K, .k5 A E I K Q, .k5 A E J K M, .k5 A E J K Q,
  .k5 A E J O Q, .k5 A E K O Q, .k5 A E K Q R, .k5 A F G I J, .k5 A F G K Q, .k5 A F G L O, .k5 A F J K Q, .k5 A F J M Q,
  .k5 A F J O Q, .k5 A G I J Q, .k5 A I L S T, .k5 A I M O Q, .k5 A J K O Q, .k5 A J K Q R, .k5 B D E F G, .k5 B D E F I,
  .k5 B D E F J, .k5 B D E F K, .k5 B D E F M, .k5 B D E F O, .k5 B D E F R, .k5 B D E G J, .k5 B D E G K, .k5 B D E G L
]
private def sp24 : List (OrigSpec) := [
  .k5 B D E G M, .k5 B D E G R, .k5 B D E I J, .k5 B D E I K, .k5 B D E I M, .k5 B D E I Q, .k5 B D E J K, .k5 B D E J M,
  .k5 B D E J O, .k5 B D E J Q, .k5 B D E K Q, .k5 B D E L M, .k5 B D E L O, .k5 B D E M O, .k5 B D F G I, .k5 B D F G J,
  .k5 B D F G K, .k5 B D F G L, .k5 B D F G M, .k5 B D F G O, .k5 B D F G Q, .k5 B D F I J, .k5 B D F I K, .k5 B D F I Q,
  .k5 B D F J K, .k5 B D F J M, .k5 B D F J Q, .k5 B D F J R, .k5 B D F K M, .k5 B D F K Q, .k5 B D F K R, .k5 B D F L M
]
private def sp25 : List (OrigSpec) := [
  .k5 B D F L O, .k5 B D F L Q, .k5 B D F M O, .k5 B D F M Q, .k5 B D F O Q, .k5 B D G I J, .k5 B D G J K, .k5 B D G J M,
  .k5 B D G J Q, .k5 B D G J R, .k5 B D G K M, .k5 B D G K Q, .k5 B D G K R, .k5 B D G L M, .k5 B D G L O, .k5 B D G L Q,
  .k5 B D G M O, .k5 B D G M Q, .k5 B D I J M, .k5 B D I J O, .k5 B D I J Q, .k5 B D I K M, .k5 B D I K Q, .k5 B D I K R,
  .k5 B D I L O, .k5 B D I L T, .k5 B D I M O, .k5 B D I M Q, .k5 B D I O Q, .k5 B D J K M, .k5 B D J K Q, .k5 B D J K R
]
private def sp26 : List (OrigSpec) := [
  .k5 B D J L M, .k5 B D J M Q, .k5 B D K M Q, .k5 B D L M O, .k5 B D L M Q, .k5 B D L O Q, .k5 B E F G J, .k5 B E F G K,
  .k5 B E F I J, .k5 B E F I K, .k5 B E F J K, .k5 B E F K M, .k5 B E F K Q, .k5 B E F L Q, .k5 B E F O Q, .k5 B E G I J,
  .k5 B E G J K, .k5 B E G K Q, .k5 B E G L O, .k5 B E G O Q, .k5 B E I J Q, .k5 B E I K Q, .k5 B E I K R, .k5 B E I M Q,
  .k5 B E I Q R, .k5 B E J K M, .k5 B E J K Q, .k5 B E J M Q, .k5 B E K M Q, .k5 B F G I J, .k5 B F G I K, .k5 B F G J K
]
private def sp27 : List (OrigSpec) := [
  .k5 B F G J O, .k5 B F G J Q, .k5 B F G J R, .k5 B F G K Q, .k5 B F G K R, .k5 B F G L M, .k5 B F G L O, .k5 B F G M Q,
  .k5 B F G O Q, .k5 B F G Q R, .k5 B F I J Q, .k5 B F I J R, .k5 B F I K Q, .k5 B F I K R, .k5 B F I L M, .k5 B F I L O,
  .k5 B F I Q R, .k5 B F I S T, .k5 B F J K Q, .k5 B F J K R, .k5 B F J M Q, .k5 B F J O Q, .k5 B F J Q R, .k5 B F J R S,
  .k5 B F K M Q, .k5 B F K Q R, .k5 B F L M O, .k5 B F L M Q, .k5 B F L Q T, .k5 B G I J Q, .k5 B G I K M, .k5 B G I K Q
]
private def sp28 : List (OrigSpec) := [
  .k5 B G I L M, .k5 B G I L O, .k5 B G I L T, .k5 B G I M Q, .k5 B G I O Q, .k5 B G J K Q, .k5 B G J M Q, .k5 B G J O Q,
  .k5 B G J Q R, .k5 B G K M Q, .k5 B I J M Q, .k5 B I K M Q, .k5 B I K Q R, .k5 B I L M O, .k5 B I L O Q, .k5 B J K M Q,
  .k5 B J K O Q, .k5 B J K Q R, .k5 B L M O Q, .k5 D E F J K, .k5 D E L M Q, .k5 D F G I J, .k5 D F G J K, .k5 D F G J O,
  .k5 D F G K Q, .k5 D F G L M, .k5 D F G L O, .k5 D F G M O, .k5 D F G M Q, .k5 D F I J M, .k5 D F I J Q, .k5 D F I K M
]
private def sp29 : List (OrigSpec) := [
  .k5 D F I K Q, .k5 D F I K R, .k5 D F I L O, .k5 D F I L T, .k5 D F I M O, .k5 D F I M Q, .k5 D F I O Q, .k5 D F I Q R,
  .k5 D F I S T, .k5 D F J K M, .k5 D F J K Q, .k5 D F J L M, .k5 D F J L O, .k5 D F J M Q, .k5 D F K M O, .k5 D F K M Q,
  .k5 D F K O Q, .k5 D F K Q R, .k5 D F L M O, .k5 D F L M Q, .k5 D F L O Q, .k5 D F L S T, .k5 D F M O Q, .k5 D G I J M,
  .k5 D G I K Q, .k5 D G I L M, .k5 D G I L O, .k5 D G I M Q, .k5 D G I O Q, .k5 D G I Q R, .k5 D G J K M, .k5 D G J K Q
]
private def sp30 : List (OrigSpec) := [
  .k5 D G J K R, .k5 D G J L M, .k5 D G J L O, .k5 D G J M Q, .k5 D G J O Q, .k5 D G K M O, .k5 D G K M Q, .k5 D G K O Q,
  .k5 D G L M O, .k5 D G L M Q, .k5 D G L M R, .k5 D G L O Q, .k5 D G M O Q, .k5 D I J O Q, .k5 D I K M O, .k5 D I K M Q,
  .k5 D I K M R, .k5 D I K O Q, .k5 D I L M O, .k5 D I L M Q, .k5 D I L O Q, .k5 D I L S T, .k5 D I M O Q, .k5 D J K M Q,
  .k5 D J K O Q, .k5 D J K Q R, .k5 D J L M Q, .k5 D J L O Q, .k5 D J M O Q, .k5 D J Q R T, .k5 D K L M O, .k5 D L M O Q
]
private def sp31 : List (OrigSpec) := [
  .k5 D L M R T, .k5 D M O Q T, .k5 E F G I J, .k5 E F G J K, .k5 E F G J Q, .k5 E F G J R, .k5 E F G K M, .k5 E F G K Q,
  .k5 E F G K R, .k5 E F G L M, .k5 E F G L O, .k5 E F G M O, .k5 E F G M Q, .k5 E F G O Q, .k5 E F G Q R, .k5 E F G S T,
  .k5 E F I J M, .k5 E F I J Q, .k5 E F I K M, .k5 E F I K Q, .k5 E F I K R, .k5 E F I K S, .k5 E F I L O, .k5 E F I L T,
  .k5 E F I M O, .k5 E F I M Q, .k5 E F I O Q, .k5 E F I Q R, .k5 E F J K M, .k5 E F J K O, .k5 E F J K Q, .k5 E F J K R
]
private def sp32 : List (OrigSpec) := [
  .k5 E F J K T, .k5 E F J M O, .k5 E F J M Q, .k5 E F J O Q, .k5 E F J Q R, .k5 E F K L M, .k5 E F K M Q, .k5 E F K O Q,
  .k5 E F K Q R, .k5 E F L M O, .k5 E F L M Q, .k5 E F M O Q, .k5 E F Q R T, .k5 E G I J M, .k5 E G I J Q, .k5 E G I K M,
  .k5 E G I K Q, .k5 E G I K R, .k5 E G I L O, .k5 E G I L Q, .k5 E G I M O, .k5 E G I M Q, .k5 E G I O Q, .k5 E G I Q R,
  .k5 E G J K M, .k5 E G J K Q, .k5 E G J K R, .k5 E G J L O, .k5 E G J M Q, .k5 E G J O Q, .k5 E G J Q R, .k5 E G K M Q
]
private def sp33 : List (OrigSpec) := [
  .k5 E G K O Q, .k5 E G K Q R, .k5 E G L M O, .k5 E G L M Q, .k5 E G M O Q, .k5 E G Q R T, .k5 E I J M Q, .k5 E I J O Q,
  .k5 E I K L M, .k5 E I K M Q, .k5 E I K M R, .k5 E I K O Q, .k5 E I K Q R, .k5 E I L M O, .k5 E I L M Q, .k5 E I L O Q,
  .k5 E I L S T, .k5 E I M O Q, .k5 E I O S T, .k5 E I Q R T, .k5 E I Q S T, .k5 E J K M Q, .k5 E J K M R, .k5 E J K O Q,
  .k5 E J K Q R, .k5 E J K Q T, .k5 E J M O Q, .k5 E J M Q T, .k5 E J O Q T, .k5 E J Q R T, .k5 E J Q S T, .k5 E J R S T
]
private def sp34 : List (OrigSpec) := [
  .k5 E K L S T, .k5 E K M O Q, .k5 E K Q R T, .k5 E K Q S T, .k5 E K R S T, .k5 E L M O Q, .k5 F G I J M, .k5 F G I J O,
  .k5 F G I J Q, .k5 F G I J R, .k5 F G I K M, .k5 F G I K O, .k5 F G I K Q, .k5 F G I K R, .k5 F G I L M, .k5 F G I L O,
  .k5 F G I L S, .k5 F G I L T, .k5 F G I M O, .k5 F G I M Q, .k5 F G I M R, .k5 F G I O Q, .k5 F G I Q R, .k5 F G J K M,
  .k5 F G J K Q, .k5 F G J L O, .k5 F G J M Q, .k5 F G J O Q, .k5 F G J Q R, .k5 F G K M O, .k5 F G K M Q, .k5 F G K O Q
]
private def sp35 : List (OrigSpec) := [
  .k5 F G K Q R, .k5 F G L M O, .k5 F G L M Q, .k5 F G L M S, .k5 F G L O Q, .k5 F G L Q T, .k5 F G L S T, .k5 F G M O Q,
  .k5 F G Q R T, .k5 F I K L M, .k5 F I K M Q, .k5 F I K M R, .k5 F I K O Q, .k5 F I K Q R, .k5 F I L M O, .k5 F I L M Q,
  .k5 F I L O Q, .k5 F I L O R, .k5 F I L O S, .k5 F I L S T, .k5 F I M O Q, .k5 F I O S T, .k5 F I Q R T, .k5 F J K M Q,
  .k5 F J K M R, .k5 F J K O Q, .k5 F J K Q R, .k5 F J K Q T, .k5 F J L M O, .k5 F J L O Q, .k5 F J M O Q, .k5 F J M Q T
]
private def sp36 : List (OrigSpec) := [
  .k5 F J Q R T, .k5 F J R S T, .k5 F K L M O, .k5 F K L M Q, .k5 F K L M S, .k5 F K M O Q, .k5 F K Q R T, .k5 F K Q S T,
  .k5 F K R S T, .k5 F L M O Q, .k5 G I J M O, .k5 G I J M Q, .k5 G I J O Q, .k5 G I J Q R, .k5 G I K L M, .k5 G I K M Q,
  .k5 G I K M R, .k5 G I K O Q, .k5 G I K Q R, .k5 G I L M O, .k5 G I L M Q, .k5 G I L O Q, .k5 G I L O R, .k5 G I L O S,
  .k5 G I L S T, .k5 G I M O Q, .k5 G I O Q R, .k5 G I Q R T, .k5 G I Q S T, .k5 G J K M Q, .k5 G J K M R, .k5 G J K O Q
]
private def sp37 : List (OrigSpec) := [
  .k5 G J K Q R, .k5 G J K Q T, .k5 G J L M O, .k5 G J L O Q, .k5 G J M O Q, .k5 G J M Q T, .k5 G J Q R T, .k5 G J R S T,
  .k5 G K L M O, .k5 G K L M Q, .k5 G K L M S, .k5 G K M O Q, .k5 G K O Q R, .k5 G K O R T, .k5 G K Q R T, .k5 G K R S T,
  .k5 G L M O Q, .k5 G L M R T, .k5 G M O Q R, .k5 I K L M O, .k5 I K L M Q, .k5 I K L M S, .k5 I K M O Q, .k5 I K O Q R,
  .k5 I K O Q T, .k5 I K Q R T, .k5 I K R S T, .k5 I L M O T, .k5 I L O Q R, .k5 I L O Q T, .k5 J K M O Q, .k5 J K M Q T
]
private def sp38 : List (OrigSpec) := [
  .k5 J K O Q R, .k5 J K O Q T, .k5 J K O S T, .k5 J K Q R T, .k5 J K Q S T, .k5 J K R S T, .k5 J L M O Q, .k5 J L Q R T,
  .k5 J M O Q T, .k5 J M O R T, .k5 J O Q R T, .k5 K L M O Q, .k5 K L M O R, .k5 K L M O T, .k5 K L M R T, .k5 K L M S T,
  .k5 K L Q R T, .k5 K L R S T, .k5 K M O Q S, .k5 K M O Q T, .k5 K M O R T, .k5 K O Q R T, .k5 M O Q R T, .k6 A B D F G I,
  .k6 A B D F G L, .k6 A B D F G M, .k6 A B D F G S, .k6 A B D F G T, .k6 A B D F I K, .k6 A B D F I L, .k6 A B D F I M, .k6 A B D F I S
]
private def sp39 : List (OrigSpec) := [
  .k6 A B D F I T, .k6 A B D F J M, .k6 A B D F K L, .k6 A B D F L M, .k6 A B D F L S, .k6 A B D F L T, .k6 A B D F M S, .k6 A B D F M T,
  .k6 A B D F O T, .k6 A B D F S T, .k6 A B D G I L, .k6 A B D G I S, .k6 A B D G I T, .k6 A B D G K L, .k6 A B D G L M, .k6 A B D G L S,
  .k6 A B D G L T, .k6 A B D G M O, .k6 A B D G M S, .k6 A B D G M T, .k6 A B D G O S, .k6 A B D G O T, .k6 A B D G S T, .k6 A B D I K L,
  .k6 A B D I L M, .k6 A B D I L S, .k6 A B D I L T, .k6 A B D I M S, .k6 A B D J K L, .k6 A B D J M T, .k6 A B D K L T, .k6 A B D L M O
]
private def sp40 : List (OrigSpec) := [
  .k6 A B D L M S, .k6 A B D L M T, .k6 A B D L O T, .k6 A B D L Q S, .k6 A B D L Q T, .k6 A B D L R S, .k6 A B D L S T, .k6 A B D M O S,
  .k6 A B D M S T, .k6 A B E F L S, .k6 A B E G L S, .k6 A B E G L T, .k6 A B E I L M, .k6 A B E I L S, .k6 A B E I L T, .k6 A B F G I L,
  .k6 A B F G L S, .k6 A B F G L T, .k6 A B F G S T, .k6 A B F I L T, .k6 A B F J L T, .k6 A B F L M S, .k6 A B F L S T, .k6 A B F M O S,
  .k6 A B G I L S, .k6 A B G I L T, .k6 A B G I O S, .k6 A B G J L T, .k6 A B J K L S, .k6 A B L M O S, .k6 A B L M S T, .k6 A D E F G L
]
private def sp41 : List (OrigSpec) := [
  .k6 A D E F L S, .k6 A D E G I T, .k6 A D E I K L, .k6 A D E I L S, .k6 A D E I L T, .k6 A D E L M S, .k6 A D F G S T, .k6 A D F I L S,
  .k6 A D F I L T, .k6 A D F J K L, .k6 A D F L M S, .k6 A D F L S T, .k6 A D F M O S, .k6 A D G I K L, .k6 A D G I L S, .k6 A D G I L T,
  .k6 A D G L M O, .k6 A D G L M S, .k6 A D G L O S, .k6 A D G L S T, .k6 A D G M S T, .k6 A D I J K L, .k6 A D I L M S, .k6 A D I L S T,
  .k6 A D I M O S, .k6 A D L M O S, .k6 A D L M S T, .k6 A E F G L M, .k6 A E F G L S, .k6 A E F G L T, .k6 A E F G S T, .k6 A E F I K L
]
private def sp42 : List (OrigSpec) := [
  .k6 A E F I L S, .k6 A E F I L T, .k6 A E F J K L, .k6 A E F L M S, .k6 A E G K L S, .k6 A E G L M O, .k6 A E G L M S, .k6 A E G L O T,
  .k6 A E G L S T, .k6 A E G M O S, .k6 A E I L M S, .k6 A F G I L S, .k6 A F G I L T, .k6 A F G J K L, .k6 A F G L M O, .k6 A F G L M S,
  .k6 A F G L O S, .k6 A F G L O T, .k6 A F G L S T, .k6 A F G M O S, .k6 A F G Q R S, .k6 A F I K L S, .k6 A F I L M S, .k6 A F I L S T,
  .k6 A F L M O S, .k6 A F L M S T, .k6 A G I K L S, .k6 A G I L M S, .k6 A G I L S T, .k6 A G J K L T, .k6 A G L M O S, .k6 A G L M R S
]
private def sp43 : List (OrigSpec) := [
  .k6 A G L M S T, .k6 A I J K L S, .k6 A I J K L T, .k6 A I L M R S, .k6 A I L M S T, .k6 A I L Q R S, .k6 A I M Q R S, .k6 A L M O S T,
  .k6 A L M Q R S, .k6 A L O Q R S, .k6 A M O Q R S, .k6 B D F G I L, .k6 B D F G L T, .k6 B D F I L S, .k6 B D F J K L, .k6 B D F L M S,
  .k6 B D F L S T, .k6 B D G I K L, .k6 B D G I L S, .k6 B D G I L T, .k6 B D G L M S, .k6 B D G L S T, .k6 B D G M O S, .k6 B D I J K L,
  .k6 B D I K L S, .k6 B D I K O S, .k6 B D I L M S, .k6 B D I L R S, .k6 B D I L S T, .k6 B D I M O S, .k6 B D I Q R S, .k6 B D J M O S
]
private def sp44 : List (OrigSpec) := [
  .k6 B D K M O S, .k6 B D L M O S, .k6 B D L M R S, .k6 B D L M S T, .k6 B D L O R S, .k6 B D L Q R S, .k6 B D M O S T, .k6 B D M Q R S,
  .k6 B E F G I L, .k6 B E F G J O, .k6 B E F G K L, .k6 B E F G L M, .k6 B E F G L S, .k6 B E F G L T, .k6 B E F I K L, .k6 B E F I L M,
  .k6 B E F I L S, .k6 B E F I L T, .k6 B E F J K L, .k6 B E F L M S, .k6 B E F L O S, .k6 B E G I L S, .k6 B E G J K L, .k6 B E G L M S,
  .k6 B E G M O S, .k6 B E I K O S, .k6 B E I M O S, .k6 B E L M O S, .k6 B F G I K L, .k6 B F G I L M, .k6 B F G J K L, .k6 B F I K L S
]
private def sp45 : List (OrigSpec) := [
  .k6 B F I L M S, .k6 B F I L S T, .k6 B F I Q R S, .k6 B F K M O S, .k6 B F L M O S, .k6 B I J K L T, .k6 B I J K O S, .k6 B I K M O S,
  .k6 B L M Q R S, .k6 B L O Q R S, .k6 B M O Q R S, .k6 D E F G I L, .k6 D E F G I S, .k6 D E F G I T, .k6 D E F G J L, .k6 D E F G J O,
  .k6 D E F G K L, .k6 D E F G L M, .k6 D E F G L S, .k6 D E F G L T, .k6 D E F G M S, .k6 D E F G S T, .k6 D E F I K L, .k6 D E F I L M,
  .k6 D E F I L S, .k6 D E F I L T, .k6 D E F I M S, .k6 D E F J K L, .k6 D E F J O S, .k6 D E F K L S, .k6 D E F K L T, .k6 D E F K O S
]
private def sp46 : List (OrigSpec) := [
  .k6 D E F L M S, .k6 D E F L O S, .k6 D E F L R S, .k6 D E F L S T, .k6 D E G I K L, .k6 D E G I L M, .k6 D E G I L S, .k6 D E G I L T,
  .k6 D E G I M S, .k6 D E G I O S, .k6 D E G I S T, .k6 D E G J K L, .k6 D E G K L T, .k6 D E G K O S, .k6 D E G L M O, .k6 D E G L M S,
  .k6 D E G L S T, .k6 D E G M O S, .k6 D E G Q R S, .k6 D E I J K L, .k6 D E I K L S, .k6 D E I K L T, .k6 D E I K O S, .k6 D E I K Q R,
  .k6 D E I L M S, .k6 D E I L R S, .k6 D E I L S T, .k6 D E I M O S, .k6 D E I Q R S, .k6 D E J K L S, .k6 D E J K L T, .k6 D E J M O S
]
private def sp47 : List (OrigSpec) := [
  .k6 D E K M O S, .k6 D E K Q R S, .k6 D E L M O S, .k6 D E L M R S, .k6 D E L M S T, .k6 D E L Q R S, .k6 D E M O Q R, .k6 D E M Q R S,
  .k6 D E O Q R S, .k6 D F G I K L, .k6 D F G I L M, .k6 D F G I L S, .k6 D F G I L T, .k6 D F G I O T, .k6 D F G J K L, .k6 D F G K L S,
  .k6 D F G K L T, .k6 D F G K O S, .k6 D F G L M S, .k6 D F G M O S, .k6 D F G M R S, .k6 D F I J K L, .k6 D F I K L S, .k6 D F I K L T,
  .k6 D F I K O S, .k6 D F I K R S, .k6 D F I L M S, .k6 D F I L Q S, .k6 D F I L S T, .k6 D F I M O S, .k6 D F I M R S, .k6 D F I M S T
]
private def sp48 : List (OrigSpec) := [
  .k6 D F I O R S, .k6 D F I Q R S, .k6 D F J K L S, .k6 D F J M O S, .k6 D F K M O S, .k6 D F L M O S, .k6 D F L M Q R, .k6 D F L M R S,
  .k6 D F L M S T, .k6 D F L O Q R, .k6 D F L Q R S, .k6 D F M Q R S, .k6 D G I K L S, .k6 D G I K L T, .k6 D G I K O S, .k6 D G I K R S,
  .k6 D G I L M S, .k6 D G I L S T, .k6 D G I M O S, .k6 D G I M Q R, .k6 D G I O R S, .k6 D G I Q R S, .k6 D G J K L T, .k6 D G J L M S,
  .k6 D G J M O S, .k6 D G J Q R S, .k6 D G K M O S, .k6 D G L M O S, .k6 D G L M Q R, .k6 D G L M R S, .k6 D G L M S T, .k6 D G L O Q R
]
private def sp49 : List (OrigSpec) := [
  .k6 D G L O R S, .k6 D G L Q R S, .k6 D G M O R S, .k6 D G M Q R S, .k6 D G O Q R S, .k6 D I J K L S, .k6 D I J M O S, .k6 D I K M O S,
  .k6 D I K Q R S, .k6 D I L M R S, .k6 D I L M S T, .k6 D I M Q R S, .k6 D I O Q R S, .k6 D J K M O S, .k6 D J M Q R S, .k6 D K M Q R S,
  .k6 D L M O Q R, .k6 D L M O R S, .k6 D L M O S T, .k6 D L M Q R S, .k6 D L O Q R S, .k6 D M O Q R S, .k6 E F G I K L, .k6 E F G I L M,
  .k6 E F G I L S, .k6 E F G I L T, .k6 E F G I M O, .k6 E F G J K L, .k6 E F G L M S, .k6 E F G L O S, .k6 E F I J K L, .k6 E F I L M S
]
private def sp50 : List (OrigSpec) := [
  .k6 E F I L Q S, .k6 E F I M O S, .k6 E F J K L S, .k6 E F J K L T, .k6 E F J M O S, .k6 E F L M O S, .k6 E F M Q R S, .k6 E F O Q R S,
  .k6 E G I L M S, .k6 E G J K L S, .k6 E G J K L T, .k6 E G J M O S, .k6 E G K M O S, .k6 E G L M O S, .k6 E G L M R S, .k6 E G L M S T,
  .k6 E G L O Q R, .k6 E G M Q R S, .k6 E I J K L R, .k6 E I J K L S, .k6 E I J K L T, .k6 E I J M O S, .k6 E I K M O S, .k6 E I K Q R S,
  .k6 E I M Q R S, .k6 E J K M O S, .k6 E J M Q R S, .k6 E K M Q R S, .k6 E L M O S T, .k6 E L M Q R S, .k6 E L O Q R S, .k6 E M O Q R S
]
private def sp51 : List (OrigSpec) := [
  .k6 F G I K L S, .k6 F G I K L T, .k6 F G I K M S, .k6 F G I K O S, .k6 F G I L M S, .k6 F G I L Q S, .k6 F G I L S T, .k6 F G I M O S,
  .k6 F G I M R S, .k6 F G I M S T, .k6 F G I O R S, .k6 F G I Q R S, .k6 F G J K L S, .k6 F G J K L T, .k6 F G J K Q S, .k6 F G J K R S,
  .k6 F G J M O S, .k6 F G J Q R S, .k6 F G K M O S, .k6 F G K Q R S, .k6 F G L M O S, .k6 F G L M R S, .k6 F G L M S T, .k6 F G L O R S,
  .k6 F G L Q R S, .k6 F G M Q R S, .k6 F G O Q R S, .k6 F I J K L S, .k6 F I J K L T, .k6 F I J K O S, .k6 F I J M O S, .k6 F I K M O S
]
private def sp52 : List (OrigSpec) := [
  .k6 F I K Q R S, .k6 F I L M R S, .k6 F I L M S T, .k6 F I L Q R S, .k6 F I M O S T, .k6 F I M Q R S, .k6 F I O Q R S, .k6 F J K Q R S,
  .k6 F J L M O S, .k6 F J M Q R S, .k6 F J O Q R S, .k6 F K M Q R S, .k6 F L M O Q R, .k6 F L M O R S, .k6 F L M O S T, .k6 F L M Q R S,
  .k6 F L O Q R S, .k6 F M O Q R S, .k6 G I K M O S, .k6 G I K Q R S, .k6 G I L M R S, .k6 G I L M S T, .k6 G I L Q R S, .k6 G I M Q R S,
  .k6 G I O Q R S, .k6 G J K L S T, .k6 G J K M O S, .k6 G J K M Q R, .k6 G J K M S T, .k6 G J K O R S, .k6 G J K Q R S, .k6 G J K Q R T
]
private def sp53 : List (OrigSpec) := [
  .k6 G J L M O S, .k6 G J M Q R S, .k6 G J O Q R S, .k6 G K M O R S, .k6 G K M Q R S, .k6 G L M O R S, .k6 G L M O S T, .k6 G L M Q R S,
  .k6 G L O Q R S, .k6 G M O Q R S, .k6 I J K L S T, .k6 I J K M O S, .k6 I J K M Q R, .k6 I J K O R S, .k6 I J K Q R S, .k6 I J K Q R T,
  .k6 I J L M O S, .k6 I J L M S T, .k6 I J L O Q R, .k6 I J L O R S, .k6 I J M O Q R, .k6 I J M Q R S, .k6 I J O Q R S, .k6 I K M Q R S,
  .k6 I K Q R S T, .k6 I L M Q R S, .k6 I M O Q R S, .k6 J M O Q R S, .k6 K M O Q R S, .k6 L M O Q R S, .k6 L M Q R S T, .k6 L O Q R S T
]
private def sp54 : List (OrigSpec) := [
  .k6 M O Q R S T, .j44 A G B D E F, .j44 A G D E B F, .j44 A G D F B E, .j35 A G D B E F, .j44 A I B D E F, .j44 A I D E B F, .j44 A I D F B E,
  .j35 A I D B E F, .j35 A I D B E G, .j35 A I D D E F, .j35 A I E B D F, .j35 A I F B D G, .j35 A I G B D F, .j44 A J B D E F, .j44 A J D E B F,
  .j44 A J D F B E, .j44 A J D G B E, .j44 A J D G B F, .j44 A J D I B E, .j44 A J D I F G, .j44 A J F G B D, .j44 A J F I B D, .j44 A J F I D G,
  .j44 A J G I B D, .j35 A J F B D G, .j35 A J G B D F, .j35 A J I B D F, .j35 A J I B D G, .j35 A J I E F G, .j44 A K B D E F, .j44 A K B D E G
]
private def sp55 : List (OrigSpec) := [
  .j44 A K D E B F, .j44 A K D E B G, .j44 A K D F B E, .j44 A K D F B G, .j44 A K D G B E, .j44 A K D G E F, .j44 A K F G B D, .j44 A L B D E I,
  .j44 A L B D J K, .j44 A L D F E G, .j44 A L D F J K, .j44 A L D G J K, .j35 A L B B D F, .j35 A L B E J K, .j35 A L D B E F, .j35 A L D B E G,
  .j35 A L D B E I, .j35 A L D B F G, .j35 A L D B G K, .j35 A L D E F I, .j35 A L D F G I, .j35 A L D F J K, .j35 A L D G I K, .j35 A L F B D G,
  .j35 A L F B D I, .j35 A L F B E I, .j35 A L F D E I, .j35 A L F E G K, .j35 A L G B D F, .j35 A L G B D J, .j35 A L G D E I, .j35 A L I B D F
]
private def sp56 : List (OrigSpec) := [
  .j35 A L I B D G, .j35 A L I E G J, .j35 A M I D G J, .j35 A M I E F J, .j35 A M L B D F, .j35 A M L B D G, .j35 A M L B D J, .j35 A M L B E I,
  .j35 A M L B F I, .j35 A M L D E I, .j35 A M L D E J, .j35 A M L D F K, .j35 A M L D G J, .j35 A M L E F I, .j35 A M L E F J, .j35 A M L I J K,
  .j35 A O L B F K, .j35 A O L D I K, .j35 A O L F J K, .j35 A O L G I K, .j35 A O L I J K, .j35 A O M B D F, .j35 A O M B D G, .j35 A O M B D I,
  .j35 A O M B D L, .j35 A O M B E G, .j35 A O M B E I, .j35 A O M B F I, .j35 A O M B F K, .j35 A O M B G L, .j35 A O M B I K, .j35 A O M D E L
]
private def sp57 : List (OrigSpec) := [
  .j35 A O M D F L, .j35 A O M E F I, .j35 A O M E F L, .j35 A O M F G L, .j35 A O M I J K, .j44 B I D E F G, .j44 B I D F E G, .j35 B I D E F G,
  .j44 B J D I E F, .j44 B J D I E G, .j44 B J D I F G, .j44 B J F I D G, .j44 B J G I D F, .j44 B J G I E F, .j35 B J I E F G, .j44 B K D E F G,
  .j44 B K D E F I, .j44 B K D E F J, .j44 B K D F E G, .j44 B K D F G I, .j44 B K D F G J, .j44 B K D G E F, .j44 B K D G F J, .j44 B K D I E F,
  .j44 B K D I E G, .j44 B K D I F G, .j44 B K D I G J, .j44 B K F I E G, .j44 B K G I E F, .j44 B L D E F G, .j44 B L D E F I, .j44 B L D E F J
]
private def sp58 : List (OrigSpec) := [
  .j44 B L D E G I, .j44 B L D E J K, .j44 B L D F E G, .j44 B L D F E I, .j44 B L D F G I, .j44 B L D F G J, .j44 B L D F J K, .j44 B L D G J K,
  .j44 B L F G J K, .j35 B L D E F G, .j35 B L D E F I, .j35 B L D E F J, .j35 B L D E F K, .j35 B L D E G I, .j35 B L D E G K, .j35 B L D E I K,
  .j35 B L D F G I, .j35 B L D F G K, .j35 B L D F I K, .j35 B L D F J K, .j35 B L D G I K, .j35 B L D G J K, .j35 B L F E G I, .j35 B L F I J K,
  .j44 B M D G F J, .j44 B M D I E J, .j44 B M D I F G, .j44 B M D I F J, .j44 B M D I F K, .j44 B M D L E G, .j44 B M D L E J, .j44 B M D L F G
]
private def sp59 : List (OrigSpec) := [
  .j44 B M D L F K, .j44 B M D L J K, .j44 B M I L E K, .j35 B M D E I L, .j35 B M D F G L, .j35 B M D F I L, .j35 B M F E G I, .j35 B M F I J K,
  .j35 B M L D I K, .j35 B M L E F G, .j35 B M L E F K, .j35 B M L E J K, .j35 B M L I J K, .j44 B O D L F G, .j35 B O L D F K, .j35 B O L I J K,
  .j35 B O M D F L, .j35 B O M D G K, .j35 B O M D G L, .j35 B O M D I K, .j35 B O M E F I, .j35 B O M E G I, .j35 B O M E G L, .j35 B O M E I K,
  .j35 B O M F I K, .j35 B O M G I K, .j44 B T G I D L, .j44 D J F I E G, .j44 D J G I E F, .j44 D J G I E G, .j35 D J I E F G, .j44 D K F G E J
]
private def sp60 : List (OrigSpec) := [
  .j44 D K F I E G, .j44 D K F J E F, .j44 D K G I E F, .j44 D K G I E J, .j44 D L F G E I, .j44 D L F G E K, .j44 D L F G J K, .j44 D L F I J K,
  .j35 D L E F G I, .j35 D L E F G K, .j35 D L E F I K, .j35 D L F E G I, .j35 D L F E G J, .j35 D L F E G K, .j35 D L F E I K, .j35 D L F E J K,
  .j35 D L F G I K, .j35 D L F G J K, .j35 D L F I J K, .j35 D L G E F I, .j35 D L G E F J, .j35 D L G E F K, .j35 D L G E G K, .j35 D L G E I K,
  .j35 D L G E J K, .j35 D L G F G K, .j35 D L G F I K, .j35 D L G F J K, .j35 D L G I J K, .j35 D L I E F G, .j35 D L I E F J, .j35 D L I E F K
]
private def sp61 : List (OrigSpec) := [
  .j35 D L I E G I, .j35 D L I E G J, .j35 D L I E G K, .j35 D L I E J K, .j35 D L I F G J, .j35 D L I F G K, .j44 D M F I E K, .j44 D M F L E G,
  .j44 D M F L E J, .j44 D M F L G J, .j44 D M F L G K, .j44 D M F L J K, .j44 D M G I E J, .j44 D M G I E K, .j44 D M G L E I, .j44 D M G L E J,
  .j44 D M G L E K, .j44 D M G L F J, .j44 D M G L F K, .j44 D M G L J K, .j44 D M I K E F, .j44 D M I K E G, .j44 D M I L E F, .j44 D M I L E G,
  .j44 D M I L E J, .j44 D M I L E K, .j44 D M I L F G, .j44 D M I L F J, .j44 D M I L G K, .j44 D M I L J K, .j35 D M F E F L, .j35 D M F E G I
]
private def sp62 : List (OrigSpec) := [
  .j35 D M F E I L, .j35 D M G E I L, .j35 D M G E J K, .j35 D M G F J K, .j35 D M I E F J, .j35 D M I E F K, .j35 D M I E G J, .j35 D M I E J K,
  .j35 D M I F G J, .j35 D M I F G K, .j35 D M I G J K, .j35 D M I I J K, .j35 D M L E F G, .j35 D M L E F I, .j35 D M L E F J, .j35 D M L E F K,
  .j35 D M L E G I, .j35 D M L E G J, .j35 D M L E G K, .j35 D M L E I K, .j35 D M L E J K, .j35 D M L F G I, .j35 D M L F G J, .j35 D M L F G K,
  .j35 D M L F G L, .j35 D M L F I K, .j35 D M L F I L, .j35 D M L F J K, .j35 D M L G I K, .j35 D M L G J K, .j35 D M L I J K, .j44 D O F I K M
]
private def sp63 : List (OrigSpec) := [
  .j44 D O F L G I, .j44 D O F L G K, .j44 D O F L J K, .j44 D O F L J M, .j44 D O F L K M, .j44 D O F M G I, .j44 D O F M G J, .j44 D O F M G K,
  .j44 D O F M I K, .j44 D O F M J K, .j44 D O G L E J, .j44 D O G L E K, .j44 D O G L F J, .j44 D O G L F K, .j44 D O G L I K, .j44 D O G L J K,
  .j44 D O G L J M, .j44 D O G L K M, .j44 D O G M E I, .j44 D O G M F I, .j44 D O G M F K, .j44 D O G M I K, .j44 D O G M J K, .j44 D O I L E F,
  .j44 D O I L E I, .j44 D O I L E J, .j44 D O I L E K, .j44 D O I L F G, .j44 D O I L F I, .j44 D O I L F J, .j44 D O I L F K, .j44 D O I L F M
]
private def sp64 : List (OrigSpec) := [
  .j44 D O I L G J, .j44 D O I L G K, .j44 D O I L G M, .j44 D O I L J K, .j44 D O I L K M, .j44 D O L M E F, .j44 D O L M E G, .j44 D O L M E I,
  .j44 D O L M E J, .j44 D O L M E K, .j44 D O L M F G, .j44 D O L M F I, .j44 D O L M F J, .j44 D O L M F K, .j44 D O L M G I, .j44 D O L M G J,
  .j44 D O L M G K, .j44 D O L M I J, .j44 D O L M I K, .j44 D O L M J K, .j35 D O L E F K, .j35 D O L E G J, .j35 D O L E G K, .j35 D O L E I K,
  .j35 D O L E J K, .j35 D O L F G K, .j35 D O L F I K, .j35 D O L G I K, .j35 D O L G J K, .j35 D O L I J K, .j35 D O M E F G, .j35 D O M E F I
]
private def sp65 : List (OrigSpec) := [
  .j35 D O M E F L, .j35 D O M E G I, .j35 D O M E G L, .j35 D O M E I K, .j35 D O M E J K, .j35 D O M F G I, .j35 D O M F G K, .j35 D O M F I K,
  .j35 D O M G I K, .j35 D O M I J K, .j44 D Q F M E I, .j44 D Q F M G I, .j44 D Q F O E I, .j44 D Q G K E J, .j44 D Q G M E K, .j44 D Q G M F I,
  .j44 D Q G O E G, .j44 D Q G O F I, .j44 D Q I K E J, .j44 D Q I M E J, .j44 D Q I M E K, .j44 D Q I M F G, .j44 D Q I M G J, .j44 D Q I O G J,
  .j44 D Q J M E K, .j44 D Q K M E I, .j44 D Q K M E J, .j44 D Q K M G I, .j44 D Q K M G J, .j44 D Q L M E F, .j44 D Q L M E I, .j44 D Q L M F G
]
private def sp66 : List (OrigSpec) := [
  .j44 D Q L M F I, .j44 D Q L M G I, .j44 D Q L O E I, .j44 D Q L O F G, .j44 D Q L O F I, .j44 D Q L O F J, .j44 D Q L O F L, .j44 D Q L O G I,
  .j44 D Q L O I K, .j44 D Q M O E F, .j44 D Q M O E J, .j44 D Q M O E K, .j35 D Q I F G J, .j35 D Q L E G I, .j35 D Q L F G I, .j35 D Q L F I K,
  .j35 D Q M F G I, .j35 D Q M F I K, .j44 D R G K E J, .j44 D R I K E J, .j44 D R I K G J, .j35 D R L E G I, .j35 D R L F G I, .j44 D S F L L M,
  .j35 D S F E G I, .j35 D S F E I L, .j35 D S F G I L, .j35 D S F G I O, .j35 D S F J K L, .j35 D S F K M O, .j35 D S F L M O, .j35 D S G E I L
]
private def sp67 : List (OrigSpec) := [
  .j35 D S G E I M, .j35 D S G E L M, .j35 D S G F I L, .j35 D S G F I O, .j35 D S G F I Q, .j35 D S G J K L, .j35 D S L F G O, .j35 D S L F I O,
  .j35 D S L F I Q, .j35 D S L G I O, .j35 D S L I J O, .j35 D S L I M O, .j35 D S L K M O, .j35 D S M E L O, .j35 D S M F I O, .j35 D S M F L O,
  .j35 D S M G L O, .j35 D S M I K R, .j44 D T L M I L, .j44 E K F I G J, .j44 E K F J I J, .j44 E K G I F J, .j44 E L F G J K, .j35 E L F F J K,
  .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F I K, .j35 E L G F J K, .j35 E L G G J K, .j35 E L G I J K, .j35 E L I F G K
]
private def sp68 : List (OrigSpec) := [
  .j35 E L I F J K, .j35 E L I G J K, .j35 E L J F J K, .j44 E M F G J K, .j44 E M F I G K, .j44 E M F I J K, .j44 E M F L G K, .j44 E M F L J K,
  .j44 E M G I F J, .j44 E M G I F K, .j44 E M G L F J, .j44 E M G L F K, .j44 E M G L J K, .j44 E M I K F G, .j44 E M I L F G, .j44 E M I L F J,
  .j44 E M I L F K, .j44 E M I L G K, .j44 E M I L J K, .j35 E M I F G K, .j35 E M I F J K, .j35 E M L F G I, .j35 E M L F G J, .j35 E M L F G K,
  .j35 E M L F J K, .j35 E M L G J K, .j35 E M L I J K, .j44 E O F L J K, .j44 E O G L F K, .j44 E O G L J K, .j44 E O G L J M, .j44 E O G L K M
]
private def sp69 : List (OrigSpec) := [
  .j44 E O I L F G, .j44 E O I L F J, .j44 E O I L F K, .j44 E O I L G J, .j44 E O I L G K, .j44 E O I L J K, .j44 E O I L L M, .j44 E O L M F J,
  .j44 E O L M G J, .j44 E O L M I J, .j35 E O L F J K, .j35 E O L I J K, .j35 E O M F J K, .j35 E O M I J K, .j44 E Q F J G K, .j44 E Q F K G J,
  .j44 E Q F O G J, .j44 E Q G K F J, .j44 E Q G L F K, .j44 E Q G M F K, .j44 E Q G O F I, .j44 E Q I K F J, .j44 E Q I L F K, .j44 E Q I L G K,
  .j44 E Q I M F J, .j44 E Q I M F K, .j44 E Q I M G K, .j44 E Q I O F J, .j44 E Q J K F G, .j44 E Q J M F K, .j44 E Q J O F K, .j44 E Q J O G K
]
private def sp70 : List (OrigSpec) := [
  .j44 E Q K M F J, .j44 E Q K M G J, .j44 E Q K M I J, .j44 E Q L M F I, .j44 E Q L M F J, .j44 E Q L M G I, .j44 E Q L M G J, .j44 E Q L M I J,
  .j44 E Q L O F G, .j44 E Q L O F I, .j44 E Q L O G J, .j35 E Q I G J K, .j35 E Q L F G J, .j35 E Q L F J K, .j35 E Q M F G I, .j35 E Q M F J K,
  .j44 E R G Q F J, .j44 E R I K F J, .j44 E R I O F J, .j44 E R I Q F J, .j44 E R L M J Q, .j44 E S F L G R, .j44 E S L M F R, .j44 F L G J J K,
  .j35 F L G I J K, .j35 F L I G J K, .j44 F M G I J K, .j44 F M G L I K, .j44 F M G L J K, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K
]
private def sp71 : List (OrigSpec) := [
  .j35 F M I G J K, .j35 F M L G I K, .j35 F M L G I L, .j35 F M L G J K, .j35 F M L I J K, .j44 F O G I K M, .j44 F O G L J K, .j44 F O G L J M,
  .j44 F O G L K M, .j44 F O G M I K, .j44 F O G M J K, .j44 F O I L G I, .j44 F O I L G J, .j44 F O I L G K, .j44 F O I L G M, .j44 F O I L J K,
  .j44 F O I L J M, .j44 F O I L K M, .j44 F O I L L M, .j44 F O J M G I, .j44 F O L M G I, .j44 F O L M G J, .j44 F O L M G K, .j44 F O L M I J,
  .j44 F O L M I K, .j35 F O L G I K, .j35 F O L G J K, .j35 F O L I J K, .j35 F O M G I K, .j35 F O M G J K, .j35 F O M I J K, .j44 F Q G I I K
]
private def sp72 : List (OrigSpec) := [
  .j44 F Q G L J K, .j44 F Q G M J K, .j44 F Q G O I K, .j44 F Q I K G J, .j44 F Q I M G I, .j44 F Q I M G K, .j44 F Q I M J K, .j44 F Q I O G J,
  .j44 F Q I O G K, .j44 F Q J M G J, .j44 F Q K M G I, .j44 F Q K M G J, .j44 F Q K M I J, .j44 F Q L M G I, .j44 F Q L M G J, .j44 F Q L M G K,
  .j44 F Q L M I J, .j44 F Q L M J K, .j44 F Q L M K M, .j44 F Q L O G I, .j44 F Q L O G J, .j44 F Q L O G K, .j44 F Q L O I J, .j44 F Q L O I K,
  .j35 F Q K J K L, .j35 F Q M G I K, .j35 F Q M I J K, .j44 F R I M K Q, .j44 F R J O M Q, .j44 F R K O I Q, .j44 F R K O J Q, .j44 F R K O M Q
]
private def sp73 : List (OrigSpec) := [
  .j44 F R L M G J, .j44 F R L M J Q, .j35 F R L G J K, .j44 F S G I Q R, .j44 F S G L I L, .j44 F S G L M O, .j44 F S G M L O, .j44 F S I L M O,
  .j44 F S I M K O, .j44 F S I O K R, .j44 F S K M J R, .j44 F S L M K O, .j35 F S G I K O, .j35 F S G I L M, .j35 F S G I M O, .j35 F S G J K L,
  .j35 F S G J K O, .j35 F S G J L M, .j35 F S G J M O, .j35 F S G K M O, .j35 F S G K Q R, .j35 F S G L M O, .j35 F S G L M R, .j35 F S G M Q R,
  .j35 F S I G I L, .j35 F S I G L M, .j35 F S I J K L, .j35 F S I J L M, .j35 F S I J Q R, .j35 F S I L M R, .j35 F S I L Q R, .j35 F S I M Q R
]
private def sp74 : List (OrigSpec) := [
  .j35 F S I O Q R, .j35 F S L G I L, .j35 F S L G I O, .j35 F S L G I Q, .j35 F S L G K O, .j35 F S L G L Q, .j35 F S L G M O, .j35 F S L I J O,
  .j35 F S L I K O, .j35 F S L I K Q, .j35 F S L I L M, .j35 F S L I M O, .j35 F S L I Q R, .j35 F S L J K O, .j35 F S L J M O, .j35 F S L J O R,
  .j35 F S L J Q R, .j35 F S L K M O, .j35 F S L K O R, .j35 F S L K Q R, .j35 F S L L M O, .j35 F S L M Q R, .j35 F S L O Q R, .j35 F S M G I O,
  .j35 F S M G I Q, .j35 F S M G L M, .j35 F S M I L M, .j35 F S M O Q R, .j44 F T G I I L, .j44 F T G L I L, .j44 F T I L K Q, .j44 F T I L L M
]
private def sp75 : List (OrigSpec) := [
  .j44 F T K L G I, .j44 F T K L I L, .j44 F T L M I L, .j44 F T L S G I, .j44 F T R S I L, .j35 F T G J K L, .j35 F T G L M S, .j35 F T I J K L,
  .j35 F T I L M S, .j35 F T L G I L, .j35 F T L I M S, .j35 F T L K M S, .j35 F T L M O S, .j35 F T M L O S, .j35 F T S G I L, .j35 F T S I M R,
  .j35 F T S L M O, .j35 F T S L M R, .j35 F T S L O R, .j35 F T S M Q R, .j44 G M I L J K, .j44 G O I L J K, .j44 G O I L J M, .j44 G O I L K M,
  .j44 G O I L L M, .j44 G O K L J K, .j44 G O L M I K, .j44 G O L M J K, .j44 G Q I L J K, .j44 G Q I M J K, .j44 G Q I O J K, .j44 G Q K O J K
]
private def sp76 : List (OrigSpec) := [
  .j44 G Q L M I K, .j44 G Q L M I L, .j44 G Q L M J K, .j44 G R I L J Q, .j44 G R I L K Q, .j44 G R I L M Q, .j44 G R I M K Q, .j44 G R K O J Q,
  .j44 G R K O M Q, .j44 G R L M K Q, .j44 G R L M O Q, .j44 G S I L J Q, .j44 G S I L L M, .j44 G S I L M O, .j44 G S I M K R, .j44 G S K M J R,
  .j44 G S K O J R, .j44 G S K O Q R, .j44 G S K Q J R, .j44 G S L M I M, .j44 G S L M K O, .j44 G S L M K R, .j44 G S L M Q R, .j35 G S I J K L,
  .j35 G S I J L M, .j35 G S I J Q R, .j35 G S I K Q R, .j35 G S I M Q R, .j35 G S I O Q R, .j35 G S L I K O, .j35 G S L I M O, .j35 G S L I O R
]
private def sp77 : List (OrigSpec) := [
  .j35 G S L J K L, .j35 G S L J K O, .j35 G S L J M O, .j35 G S L J Q R, .j35 G S L K M O, .j35 G S L K O R, .j35 G S L K Q R, .j35 G S L M O R,
  .j35 G S L M Q R, .j35 G S L O Q R, .j35 G S M I L M, .j35 G S M O Q R, .j35 G S O L M O, .j44 G T I L L M, .j44 G T I L O Q, .j44 G T J K I L,
  .j44 G T J K I M, .j44 G T K L I L, .j44 G T L S I L, .j44 G T M R O Q, .j44 G T O S Q R, .j44 G T R S I L, .j35 G T I J K L, .j35 G T I L M S,
  .j35 G T L I M S, .j35 G T L I O S, .j35 G T L J K L, .j35 G T L K M S, .j35 G T L M O S, .j35 G T M J K L, .j35 G T M L M S, .j35 G T M L O S
]
private def sp78 : List (OrigSpec) := [
  .j35 G T S I L S, .j35 G T S I M R, .j35 G T S J K L, .j35 G T S L M O, .j35 G T S L M R, .j35 G T S L O R, .j35 G T S M Q R, .j35 G T S O Q R,
  .j44 I M K L J K, .j44 I O L M J K, .j35 I O L J K L, .j35 I O L J K M, .j44 I Q K O J K, .j44 I Q L M J K, .j44 I Q L O J K, .j44 I Q M O J K,
  .j35 I Q K J K L, .j44 I R K O J Q, .j44 I R K Q M Q, .j44 I R L M J Q, .j44 I R L M K Q, .j44 I R L O J K, .j44 I R L O J Q, .j44 I R L O K Q,
  .j44 I R L O M Q, .j44 I R L O O Q, .j44 I R M O J Q, .j44 I R M O K Q, .j44 I S K M J R, .j44 I S K O J R, .j44 I S L M J R, .j44 I S L M K O
]
private def sp79 : List (OrigSpec) := [
  .j44 I S L M K Q, .j44 I S L M K R, .j44 I S L M Q R, .j44 I S L O K R, .j35 I S L J K L, .j35 I S L J K M, .j35 I S L J K O, .j35 I S L J K Q,
  .j35 I S L J K R, .j35 I S L J M O, .j35 I S L J M R, .j35 I S L J O R, .j35 I S L J Q R, .j35 I S L K M O, .j35 I S L K O R, .j35 I S L K Q R,
  .j35 I S L M Q R, .j35 I S L O Q R, .j35 I S M J K R, .j35 I S M J Q R, .j35 I S M K Q R, .j35 I S M O Q R, .j44 I T L S J K, .j44 I T L S Q R,
  .j44 I T M O Q R, .j44 I T M R O Q, .j44 I T O R J K, .j44 I T O R K Q, .j44 I T O R M Q, .j44 I T O S Q R, .j35 I T L J K L, .j35 I T L J L S
]
private def sp80 : List (OrigSpec) := [
  .j35 I T L J O R, .j35 I T L J Q R, .j35 I T L K M S, .j35 I T L K Q R, .j35 I T L L M S, .j35 I T L M O S, .j35 I T L M Q R, .j35 I T L O Q R,
  .j35 I T L Q R S, .j35 I T O J K L, .j35 I T S J K L, .j35 I T S K Q R, .j35 I T S L M R, .j44 J Q K O K L, .j44 J R K O O Q, .j35 J S L M Q R,
  .j44 J T O S Q R, .j44 J T Q R K L, .j44 K R L O M Q, .j44 K S L M M O, .j44 K S L M Q R, .j44 K S L O Q R, .j44 K S O Q M O, .j35 K S L M O R,
  .j35 K S L M Q R, .j44 K T L S M O, .j44 K T L S O R, .j44 K T L S Q R, .j44 K T M O Q R, .j44 K T M S Q R, .j44 K T O R M Q, .j44 K T O S Q R
]
private def sp81 : List (OrigSpec) := [
  .j35 K T L M O S, .j35 K T L M Q R, .j35 K T L Q R S, .j35 L S M M Q R, .j35 L S M O Q R, .j35 L S Q O Q R, .j35 L S R O Q R, .j35 L T M O Q R,
  .j35 L T S M O R, .j35 L T S M O S, .j35 L T S M Q R, .j35 L T S O Q R, .j44 M T R S O Q, .j44 M T R S Q R, .j35 M T S O Q R, .j35 O T S Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.node (.leaf sp3) (.leaf sp4)))) (.node (.node (.leaf sp5) (.leaf sp6)) (.node (.leaf sp7) (.node (.leaf sp8) (.leaf sp9))))) (.node (.node (.node (.leaf sp10) (.leaf sp11)) (.node (.leaf sp12) (.node (.leaf sp13) (.leaf sp14)))) (.node (.node (.leaf sp15) (.leaf sp16)) (.node (.leaf sp17) (.node (.leaf sp18) (.leaf sp19)))))) (.node (.node (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.node (.leaf sp23) (.leaf sp24)))) (.node (.node (.leaf sp25) (.leaf sp26)) (.node (.leaf sp27) (.node (.leaf sp28) (.leaf sp29))))) (.node (.node (.node (.leaf sp30) (.leaf sp31)) (.node (.leaf sp32) (.node (.leaf sp33) (.leaf sp34)))) (.node (.node (.leaf sp35) (.node (.leaf sp36) (.leaf sp37))) (.node (.leaf sp38) (.node (.leaf sp39) (.leaf sp40))))))) (.node (.node (.node (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.node (.leaf sp44) (.leaf sp45)))) (.node (.node (.leaf sp46) (.leaf sp47)) (.node (.leaf sp48) (.node (.leaf sp49) (.leaf sp50))))) (.node (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.node (.leaf sp54) (.leaf sp55)))) (.node (.node (.leaf sp56) (.leaf sp57)) (.node (.leaf sp58) (.node (.leaf sp59) (.leaf sp60)))))) (.node (.node (.node (.node (.leaf sp61) (.leaf sp62)) (.node (.leaf sp63) (.node (.leaf sp64) (.leaf sp65)))) (.node (.node (.leaf sp66) (.leaf sp67)) (.node (.leaf sp68) (.node (.leaf sp69) (.leaf sp70))))) (.node (.node (.node (.leaf sp71) (.leaf sp72)) (.node (.leaf sp73) (.node (.leaf sp74) (.leaf sp75)))) (.node (.node (.leaf sp76) (.node (.leaf sp77) (.leaf sp78))) (.node (.leaf sp79) (.node (.leaf sp80) (.leaf sp81)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N A B D,P K L T,N I K Q,P G I L,P F G L,P G L T],[k A A A,k A A B,k A A D,k A A K,k D B J,k M A Q,k D M S,k D M T,k D B I,k G Q B,k G R G,k E T A,k F B S,k I I T]), ([P K Q R,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k D B J,k I Q I,k M E A,k A A L,k I Q Q,k D B I,k I I D,k I K M,k M A Q,k I Q R,k I Q S,k M E R,k F L B,k F O J,k E B A,k F E R,k F J S,k F M E,k F R L,k B M B,k B T Q,k G S E,k I L Q,k I O F,k B M A,k B T O,k E I E,k E Q B,k E R J,k F J A,k G B Q,k M E S,k F T E,k F T S,k E D E,k E E E,k I A G,k I B O,k F A B,k F G M,k G L T,k I F J,k D Q D]),
  ([P K L T,P I L T,P G I L,P F G L,P D F L,P F L T,P G J K,P F J K,P E J K],[k A A B,k A A D,k A A K,k G S Q,k I G B,k I J O,k L Q K,k D O B,k E A I,k F T E,k G Q B,k E B R,k E T A,k G T M]), ([P I L T,P G I L,P F G L,P D F L,P G J K,P F J K,P E J K,N M O Q,P O S T,P F I L],[k A A D,k A A E,k A A K,k A A R,k B R I,k B K A,k F R L,k B R G,k B J T,k I B E,k I F A,k I I M,k M F A,k M D S,k F Q Q,k J S D,k K M I,k K T B,k D O B,k E A I,k F T E,k G Q B,k E B R,k E T A,k G T M]),
  ([P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k M E T,k A A L,k I Q Q,k I Q R,k I Q S,k M E R,k F J S,k F M E,k L R Q,k F R L,k D I O,k F F I,k F K K,k F M S,k G J G,k I F A,k I I M,k I L Q,k I O F,k D I M,k E Q B,k F J A,k F L O,k M F B,k K R G,k L B S,k M A Q,k M B E,k M B I,k E B A,k M D S,k F E T,k F K D,k F M J,k F Q Q,k J B J,k J S D,k K M I,k K M J,k D O B,k D R G,k D R K,k J R O,k J R S,k F A L,k F D G,k K F S,k L B O,k E D E,k E M E,k F S I]), ([N M O Q,P O S T,P D E F,P E F G,N G M O],[k A A E,k A A R,k F J G,k F R L,k J R M,k I F A]),
  ([N D L M,N L M O,N G L M,P D E F,N B D F,N I O S,P K R S,N I O Q,N F O Q,P D F I,P G I O],[k A A E,k A A M,k K B E,k K B L,k K B Q,k F Q B,k D T A,k F A K,k L E J,k G F R,k E D Q,k F J M,k K B O,k L K K,k F B G,k J L A]), ([P L M S,P B E G,P E F G,P F G L,N E F J,P D L M,P M S T],[k A T J,k G F K,k G L B,k A T I,k J G J,k I T R,k D Q E]),
  ([P O S T,N E F J,P F G L,P A B D,N F G I,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k M F D,k D B J,k B F B,k E M E,k E T A,k F G G,k E A I,k A A L,k D M K,k M B E,k D M R,k D B I,k B F A,k F S I,k A I Q,k G O T,k G Q A,k G Q B,k D M J,k F I A,k M A S,k E D E,k L O J,k L Q M,k B Q R,k L Q I,k M F E,k M A E,k G J K,k I F E,k I Q O,k F I E,k K D Q,k L R J,k K D T,k L Q J,k B I I,k D I J,k E G R,k B I G,k F R E,k M F F,k M F G,k L S T,k L T A,k M E D,k F B T,k L K K,k F J M,k G Q F,k E G I,k F A L,k J G J,k K G D,k J D I]), ([P M O Q,P D L M,N E F J,P F G L,N J K Q,N F G I,P A B D,N O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k B F I,k D B J,k B F B,k E I O,k E M E,k E T A,k E A I,k A A L,k I F B,k D B I,k B F A,k F I I,k A I D,k A I Q,k G O T,k I E S,k I F E,k F O J,k A I B,k L K L,k G O S,k F R A,k F I R,k L M D,k G A S,k A F M,k J G J,k E E E,k E G I,k G Q F,k G Q I,k K D R,k F J M,k L T T,k F K E,k I B Q,k F I E,k F G M,k G R J,k L T R,k E G R,k F R B,k M F G,k M E Q]),
  ([P D L M,N O S T,N F G I,N E F J,P F G L,P A B D,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A Q,k A A R,k B F M,k D B J,k E I O,k E M E,k E T A,k E A I,k A A J,k I F B,k D B I,k J F O,k A T J,k A I Q,k G O T,k G Q A,k A T I,k L K T,k L L A,k D E M,k M F J,k F I B,k D F R,k F O S,k L M Q,k F I E,k G A R,k G F J,k G T A,k I E T,k J G J,k D Q E,k I T R,k E G R,k G R D,k G R J,k K R E,k F G M,k F I F,k L S L,k M A O,k F R B]), ([P F I Q,P B D L,P A B D,P Q R T,P D F I,P I Q S,N D L M],[k A A Q,k K J I,k K F S,k G B F,k M E K]),
  ([N M O Q,N O S T,P A B D,N D L M,P F G L,P D E F,N F G I,P F J K],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k A A R,k B F M,k G Q L,k B F B,k E M E,k E T A,k F G F,k A A J,k A A L,k B O O,k A T A,k B F A,k F S I,k G Q A,k J R M,k I Q E,k B S K,k E D E,k L O I,k F J G,k F D M,k G O S,k L A T,k D B G,k L O G,k L O A,k B G F,k F R I,k L M S,k D M Q,k M D I,k F R D,k F I Q,k L O D,k F Q F,k F Q Q,k J S J,k K S K,k B R J,k B R R,k L M Q,k I M I,k B R E,k F K D,k J R O,k E G I,k F A B,k F A E,k F A K,k J G J,k L S L,k D E F,k F R B,k M F L,k F A L,k M A G,k M A O,k G B F,k K J G]), ([P I L S,N G L S,P G I L],[k B R E,k B R F]),
  ([N E F J,N D E J,P A B D,P F G L,N I L T,N F G I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k A J J,k B F M,k M F I,k D B J,k B F B,k E M E,k E T A,k E A I,k A A L,k B O O,k D B I,k A T A,k B F A,k F S I,k G D R,k G O T,k G Q A,k G Q B,k B S K,k B B A,k E D E,k E D I,k L O I,k L O J,k M F O,k G O S,k D R M,k L T S,k L T T,k B G F,k F I B,k F I E,k M F K,k J R M,k M F M,k B I F,k L A T,k D B E,k I Q O,k B I G,k K T K,k K B E,k K B G,k K B L,k K B Q,k F R A,k D T A,k E G Q,k F F A,k F A K,k D S B,k G F R,k J R O,k A B D,k F J M,k G D K,k L K K,k E K R,k J F M,k L T R,k F B G,k F R B,k L E I,k M E Q,k L Q I]), ([P M O Q,N D L M,P A B D,P G K L,P D G L,P E J Q,N F G I,N G L M,P E F J,N F O Q,N I L M],[k A A A,k A A D,k A A G,k A A K,k A A M,k M F D,k B F B,k F G G,k F G J,k A A J,k D K I,k A A L,k D K J,k I I R,k I Q F,k I Q K,k I Q O,k E B O,k F I L,k F I A,k L R J,k A L E,k F K J,k K O G,k K O I,k K O J,k B L J,k E K E,k E A O,k E B A,k J E T,k J R S,k K B F,k K B G,k K B J,k K K E,k B E Q,k L K K,k B E O,k D D T,k F E L,k B D I,k D D S,k J S B,k B B S,k F D F,k K B Q,k E E E,k F T O,k F T R,k F T S,k E R E,k L M R,k L O B,k K S A,k F K S,k F K T,k M E Q,k L S M,k L Q L])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P K M O,P L S T,N K M Q,P G I M,P G I O,P G J Q,P A B D,P Q R T,P B F G,P G K L,N G L S,N K L T],[k A A A,k A A B,k A A D,k A A R,k D B J,k L O D,k M D S,k D B I,k B Q E,k E R F,k F I Q,k G M M,k F T O,k J G T,k E E E,k G B F,k K J J,k K J M,k M A O,k K F L,k F I F]), ([P I K M,N G L S,N M O Q,P Q R T,P D G L,P G I K,P A B D,N I K Q,N D L M,P D F I],[k A A D,k A A M,k A A R,k E S R,k J S M,k J S J,k E E E,k F J M,k F J O,k F T S,k L M O,k M D R,k G J G,k L Q M,k J B E,k E R M]),
  ([N G L S,N I K Q,N F G I,P A B D,P G K L,N I L S,P Q R T,N K L T,N M O Q,P D G L,N D L M,P D F I],[k A A D,k A A G,k A A M,k A A Q,k A A R,k F G M,k B F B,k E I O,k F G I,k D D S,k L T S,k M D T,k M F T,k L T M,k F I E,k F I B,k F Q F,k F I M,k L O D,k M F S,k E R F,k M A G,k M E K,k F T O,k F I F,k E E E,k K F T]), ([P G L S,P Q R T,N F G I,N I L S,N D L M,P A B D,P F G L],[k A A D,k A A Q,k D T L,k E M E,k G I A,k A M E,k M A G,k M E K,k A M B,k F I F,k F T R,k K F T,k E E E]),
  ([P Q R T,N I L S,N M O Q,P E F J,N F G I,P A B D,N K L T,N D L M,P F G L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A Q,k A A R,k F G S,k E S R,k M G B,k B F B,k E I O,k E M E,k L T S,k B O O,k B F A,k J F O,k A M E,k F S I,k F I B,k B S K,k G T A,k A M B,k E D E,k L M Q,k M G A,k L R R,k D D M,k L T R,k L T O,k F K K,k F Q Q,k K M I]), ([N G L S,N K M Q,P B F G,N M O Q,P E F J,N E L M,P F J Q,P G I M],[k A A A,k A A K,k A A R,k K Q S,k L M Q,k L R R,k B L B,k K M I,k F Q Q,k G S S,k L O D,k J E R,k F I Q]),
  ([N I L S,N M O Q,P A B D,P E F J,N D L M,P F G L,N F G I,N K L T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k A A R,k E S R,k M G D,k L T D,k B F B,k E I O,k E M E,k F G I,k L T S,k M D I,k B F A,k J F O,k A M E,k L T M,k F I B,k G T A,k A M B,k F K S,k K Q S,k M G E,k F T R,k G B S,k E E E,k D Q T,k I D A,k L R R,k B L B,k K M I,k F Q Q,k D D J,k G S S,k F J M,k J E S]), ([P G I K,N I M O,P E F J,P I J Q,N Q R T,P B F I,N M O Q,N D L M,P D G I],[k A A A,k A A B,k A A G,k A A K,k A A Q,k A A R,k F K D,k J S M,k D B J,k A A J,k B J E,k F Q F,k D B I,k J E S,k G M R,k G S S,k M D G,k M D I,k L S K,k K Q S,k F K S]),
  ([P G I M,N Q R T,N E L M,N L S T,N M O Q,N F G I,P E F J,P B F I,N D L M,P D G I],[k A A A,k A A D,k A A K,k A A Q,k A A R,k F G E,k F G I,k A A J,k I D B,k I D A,k D F R,k L R R,k M G G,k F I E,k F R B,k F G L,k F G M,k I D D,k D D J,k L S L,k F Q Q,k M E I,k K M I,k M A L,k F K L]), ([N K M O,N D I M,P G J M,N B D I,N M O Q,N A D E,N A B F,P G I L,P I L S,P E F J,N E L M,P E F K,N G I M],[k A A R,k F L E,k F Q Q,k K L J,k K M I,k G R F,k D R A,k D R K,k J I L,k I G L,k F K Q]),
  ([N F J K,P K O S,N F G I,P D G I,N J K M],[k A A A,k A A E,k A A G,k A A Q,k F K G,k B I K,k I Q G,k M D I,k F J J,k F G K,k I B M]), ([N Q R T,P I L S,P G I L,P E F J,N F G I,P D G I,N B D I,N M O Q,N A B F,N E L M,P E F K,P E I L,N L S T,N D L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A Q,k A A R,k A L K,k B F B,k F G F,k I A E,k I Q E,k D Q T,k F I K,k M G I,k F I B,k F I D,k I E L,k I I I,k D G B,k E B D,k G O A,k I D E,k G E B,k M G J,k D K L,k I O L,k D K K,k M G K,k I G A,k M D I,k D D O,k B J G,k B Q J,k B F E,k K K E,k F I Q,k G R F,k I G M,k D R L]),
  ([P F J K,N M O Q,P M O T,N L S T,P E F J,N E L M],[k A A B,k K M I,k I G A,k F Q Q,k M D J]), ([N D L M,P E F J,N I L T,N F G I,P E F K,P F G L,P A B D,N K L T,P E J Q,N F O Q],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A Q,k A A R,k F G T,k B F I,k B F B,k E I O,k E M E,k E T A,k F G I,k A A L,k B O O,k B F A,k J F O,k A M E,k F S I,k J S I,k A T J,k B S K,k A M B,k A M Q,k E D E,k B A A,k J S K,k M F R,k E S R,k M G F,k G T A,k D F O,k G A J,k M F O,k F T R,k G B S,k E E E,k M G L,k D M O,k M A T,k M B F,k M E K,k D M M,k F I M,k F I B,k K F T,k L R O,k M E I,k K R F,k I D A,k F I F,k E A O,k F K D,k M A I,k G R F,k M G M,k B I J,k F K K,k B J E,k L S L,k J S M,k F B S]),
  ([N M O Q,N F J K,P G I M,N F G I,P A G L,P E F J,P D L M,P D E L],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B I K,k F G I,k F R L,k A A J,k I F B,k F J M,k D E K,k G F J,k G T A,k I F A,k I E T,k L R O,k A D F,k K R D,k F K K,k D S B,k I D A,k L S K,k L S L,k F K S,k F G M,k M D R,k I B Q]), ([N F J K,P G I M,P E I L,N F G I,P A G L,P E F J,P D L M,P D E L],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A L D,k M G Q,k F K J,k A A L,k G T F,k I E S,k K O O,k L R J,k E B A,k G S I,k M D D,k M E D,k F K K,k L R Q])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P G I K,P D G I,P D L M,P E F I,N L O Q,P F G L,N A E F,P A B D,N A M O,N F G I,N K Q R,N D M O,P K R S],[k A A A,k A A B,k A A D,k A A K,k A A M,k K E I,k I B R,k D B J,k I F Q,k D T L,k E I O,k F J M,k D E B,k D B I,k J E B,k J F O,k F I F,k D A R,k K G G,k D A O,k J D I,k J I A,k D Q T,k E J S,k A B K,k K Q D,k K R J,k J D J,k J D R,k E G R,k I R A,k G R D]), ([N G I K,N L M S,P M S T,P G J Q,P F G L,P G I M,N D M O,P G I O,P K R S,P A B D,P E F J,P F J K,N F G I],[k A A G,k A A I,k A A K,k A A M,k K K E,k E I Q,k F G O,k A A L,k K D T,k J F O,k L S T,k L T B,k M E D,k E A O,k B Q R,k K R K,k J J D,k K J O,k G B I]),
  ([N L M S,N K Q R,P K R S,P A B D,N A M O,P D L M,P F G L,N F G I,P E F J,N D M O,P M S T,P G J Q,P G I O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k M F D,k B F B,k D T L,k E M E,k F G J,k A A L,k D L L,k B F A,k J E B,k A M E,k M E D,k D E J,k A T M,k A M B,k D A R,k L R Q,k B R L,k D A O,k F K K,k G G A,k M G T,k M G S,k E E E,k A E G,k F T Q,k J D F,k B Q R,k L M F,k K E S,k L S Q,k K R S,k F K T]), ([P L M S,P M S T,P E F J,N L M O,P F J K,P D E L,N J O Q,P A B D,P D L M],[k A A B,k G T D,k G F K,k K O G,k J A E,k D T S]),
  ([P Q R T,P M O Q,P D L M,P F G L,N F G I,P E F J,P A B D,N I L T],[k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k M F D,k B F I,k B F B,k D T L,k E I O,k E T A,k F G G,k F G I,k A A L,k M B F,k A D R,k J F O,k A T J,k M A T,k G J K,k I E S,k I F E,k I I R,k I Q F,k M B G,k M E Q,k F I B,k A D Q,k B A A,k D J G,k F I M,k F I E,k M G R,k K O M,k M I B,k D I J,k M D D,k F R E,k M I A]), ([P M O Q,P E F J,N F G I,P A B D,P D L M,P F G L,N I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B F I,k M I D,k D B J,k B F B,k D T L,k E I O,k E M E,k E T A,k F G G,k F G I,k L R K,k A A J,k A A L,k I F B,k D B I,k B F A,k A D R,k A I D,k J F O,k F S I,k A T J,k D J Q,k D M I,k I E S,k I I R,k I Q F,k I Q K,k F O J,k A D Q,k A I B,k E D E,k B A A,k F R S,k F R O,k F I A,k G T E,k M G R,k K O M,k K R O,k F R B,k M D D,k G A S,k G G R,k I A K,k M I B,k A F M,k J G T,k J I B,k D M J,k E E E,k F I R,k E K E,k F R A,k K O G,k G E E,k G T B,k L L J,k L S B,k L S D,k E K F,k F G M,k K O T,k I B Q,k G R O,k F J M,k I R A,k J I A,k D Q T]),
  ([N D E J,N F G I,P F G L,P A B D,N I L T,N K L T],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k A A R,k B F I,k M F Q,k D T L,k E I O,k E M E,k E B F,k E B I,k E B J,k A A L,k A D R,k J F O,k A M E,k B A F,k B A L,k A D Q,k A M Q,k I G G,k M G O,k A R Q,k I F B,k M I E,k I E L,k F R L,k F I B,k G A R,k G F J,k G T A,k M G Q,k I T T,k K R D,k J I B,k D R B]), ([P D L M,P E F J,P F G L,P F J K,N F G I,P A B D,N I L T],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A Q,k A A R,k M I E,k E I O,k I F B,k F R L,k J F O,k G A R,k G F J,k G T A,k J I B,k I T T,k K R D,k D R B]),
  ([N M O Q,P E F J,P F J K,N F G I,P F G L,P A B D,N I L T,N K L T],[k A A B,k A A D,k A A E,k A A Q,k A A R,k B A J,k B F M,k M I G,k M I F,k K K S,k K L A,k E I O,k F R L,k B A G,k M G F,k A L A,k J M I,k J O B,k D F O,k M F O,k G T A,k G A J,k F T R,k G B S,k M G M,k E E E,k M G L,k M B F,k M E K,k F I B,k K F T,k I D A,k F I F,k M A I]), ([P E F J,P F J K,N F G I,P A B D,P F G L,N I L T,N K L T],[k A A B,k A A D,k A A G,k A A K,k A A M,k M F D,k B A J,k B F M,k M I G,k M I F,k M I I,k G Q L,k B F B,k E M E,k F G G,k F G I,k F G J,k A A J,k A A L,k B A G,k B O O,k E A L,k J S I,k I Q F,k I Q K,k I Q M,k I Q O,k J M I,k B S K,k I G G,k F I L,k F I A,k K B I,k K B T,k M G O,k K B R,k B D L,k A K O,k A K E,k J R S,k K K E,k L K K,k D D T,k F E L,k D D S,k J S B,k F D F,k K B Q,k E E E,k F T O,k F T R,k F T S,k E R E,k L M R,k M F O,k K S A,k L T M,k F K T,k F F O,k L S M,k M E Q,k L Q L]),
  ([P F J K,N F G I,P A B D,P F G L,N I L T,N K L T],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A Q,k B F M,k M I F,k M I J,k D B J,k B F B,k E M E,k E T A,k A A L,k B O O,k A J K,k M F I,k D B I,k B F A,k F S I,k B S K,k G O T,k G Q A,k E D E,k G O S,k L O I,k L O J,k M F O,k B G F,k L T T,k M F K,k F I E,k J R M,k M F M,k B I F,k D B E,k I Q O,k B I G,k K T K,k K B E,k K B L,k K B Q,k F F G,k D T A,k F A K,k J L B,k G F R,k L K K,k F J M]), ([P M O Q,P E I L,P D E J,P J K O],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A L,k I F E,k I Q O,k K E D,k K E J,k L R J,k A K O,k G S I,k M D D,k M E D,k F F I,k L R Q]),
  ([P D L M,N F J K,N F G I,P A G L,N M O Q,P D E L,N I L Q],[k A A A,k A A E,k A A G,k A A I,k A A Q,k F R L,k I F B,k D E K,k D E M,k L R O,k F I B,k F A Q,k M G Q]), ([P E F J,N F G I,N I L T,N K L T,P F G L,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k F G T,k B F I,k M I F,k M I J,k B F B,k D T L,k E I O,k E M E,k E T A,k A A L,k D M L,k A J I,k B I K,k F K J,k B F A,k A D R,k J F O,k A M E,k A T J,k A M K,k A T M,k A D Q,k A M B,k A M Q,k B A A,k M I L,k F R L,k D E K,k D L L,k G T A,k D L Q,k I A L,k M I M,k M G F,k D F O,k G A J,k G Q I,k M F O,k E A J,k F T R,k G B S,k E E E,k M G L,k D M O,k M B F,k M D T,k M E K,k D M M,k F I B,k F J K,k L R O,k M E I,k I D A,k J S M,k F K K,k F G M,k L S L]),
  ([N F G I,P F G L,N I L T,N K L T,P A B D],[k A A A,k A A D,k A A G,k A A M,k A A Q,k A A R,k B F I,k B F M,k M I F,k M I K,k M I O,k E T A,k F K J,k A J K,k F A Q,k A T J,k G Q A,k B A A,k M F O,k M I L,k L T S,k L R R,k F I B,k L M Q]), ([P G I L,P I M O,P G J Q,N I M Q,P A B D,P L S T,N G J K,P E G I,P B E G,P D G I],[k A A R,k J G O,k F T K,k G B F,k E E F,k K J L,k K F F])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N E F J,N F J K,N M O Q,N I L S,P F G I,N I L T,P A B D],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k M F D,k B A K,k F A M,k F A Q,k F A R,k F A S,k K K D,k F R L,k L T S,k B A I,k D B M,k I O L,k D B T,k I O Q,k L R Q,k L R R,k L T I,k M A F,k E B A,k E B F,k L T J,k F S B,k L T M,k D L I,k I J G,k M B E,k F O R,k G S L,k F F K,k F O D,k G J I,k I F B,k E Q L,k F D E,k L K O,k D M Q,k D A I,k J B K,k K Q K,k D R L,k J R T,k E G S,k F D Q,k M I R,k L L L,k L L O,k F F Q,k F E D,k K F B,k J I O,k K J L,k G B F]), ([N G I L,P J K M,N I L S,P E F J,N I L T,N M O Q,N G L M],[k A A A,k A A G,k A A I,k A A K,k A A Q,k A A R,k B Q Q,k F O S,k D B M,k F M E,k L R L,k L T S,k F M J,k D E K,k L T J,k D L I,k F S B,k M B E,k L K D,k F K Q,k F O D,k I F B,k I I O,k D M Q,k J R Q,k K M K,k E A F,k E A J,k E B A,k K M F,k G S L,k F I I,k K Q J,k L T G,k F L G]),
  ([P I M O,N B D G,N I L S,N D L M,N F J K,P E F J,P E F K,P E F G,P G J M,P L M O,P G I L,P O Q T,P F G I,N I L T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k A A R,k I F K,k L T D,k F K J,k L T S,k M B E,k M D I,k L T F,k B R Q,k E L B,k D M Q,k F K G,k J F S,k G T A,k K M F,k K M K,k E B A,k G S L,k K Q I,k K Q J,k F L G,k L T G,k F I I,k F K K,k J S O,k M D R,k E E I,k F K S,k B O R,k L T M]), ([N D L M,N F J K,P F G I,N M O Q,N I L S,P G I L,N I L T,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A Q,k A A R,k E S R,k B F L,k M I S,k B I K,k L T D,k B O O,k B I L,k M D I,k B G J,k F J K,k D B K,k L T O,k L T J,k F S B,k F K Q,k F O D,k J R Q,k A E D,k E A F,k E A J,k E D E,k A L J,k F T K,k M J A,k F M J,k L R R,k K M E,k E K A,k G T A,k J F R]),
  ([N F J K,N I L S,P F G I,N M O Q,N I L T,P A B D,P F G L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k M I S,k B I K,k L T D,k F R L,k F K J,k B I L,k M D I,k D E K,k I K D,k L T F,k A T M,k F J K,k F K G,k A S O,k D B K,k M I T,k L T J,k B B I,k B F J,k M J B,k F O D,k B B G,k B I M,k G A R,k G F J,k I F A,k I F B,k J G K,k J A D,k L R O,k B L B,k D T Q,k E K A,k F K K,k A D O,k J F R,k M D R,k G T A,k F K S,k K M F,k K M K,k L T M,k D Q D,k E I D,k I T S]), ([P E F J,P F I L,P F J K,N M O Q,N I L S,P F G I],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A Q,k A A R,k D B J,k G M A,k G Q L,k I G A,k K K G,k F R L,k D B I,k A E A,k E A F,k E A G,k M D I,k I G E,k I F F,k I F Q,k E D R,k F L R,k E D E,k A M Q,k L T O,k F Q Q,k K M I,k G T A,k I I O,k A K R,k J F Q,k J F T,k J L K,k L B T,k E B B,k E J M,k E L T,k I I G]),
  ([P E L M,P D E F,P L M O],[k A A A,k A A B,k A A I,k A A K,k A A R,k K O F,k G T A,k A J R,k A K T,k K K K,k E B A]), ([P D L M,P G I K,P E I J,N E L M,P L M O],[k A A A,k A A B,k A A D,k A A G,k A A Q,k A A R,k D B J,k I F B,k G F J,k D B I,k K R G,k J A F,k D T T]),
  ([P F K M,P B G I,P A B D,P G I K,P D F L,P K M O],[k A A R,k I B D,k L G T,k J F B,k F T D]), ([N L S T,P F I Q,N F K O,N G I Q,N K L S,P O R T,P K Q R],[k M D K,k M D L,k L D O,k F M L]),
  ([N L M Q,N O S T,P I J O,P D E F,P A B D,N K L S,P O R T,P G I K,P K M O,N J K R,P E I Q,N B D I,N D L M,N E L M,P E I J],[k A A A,k A A B,k A A D,k A A G,k A A Q,k A A R,k E G D,k K F O,k E M D,k K R G,k K K K,k M D I,k D K L,k B A E,k B O S,k E F D,k E K O,k F L O,k A J Q,k D K K,k D I M,k M J I,k F B F,k G Q R,k M J J,k G B F,k G R B,k K J K,k L G M,k M B S,k F M L]), ([N F L S,N D F I,N O S T,P A B D,P F K L,N K M Q,P F I J,P F G I,P K M O,P I J O],[k A A D,k A A G,k A A R,k L G G,k L G T,k E O R,k L B K,k L B M,k F T A,k F L O,k E D G,k M B S,k L G M,k F M L]),
  ([N F K M,N L S T,P F I Q,N K L S,P O R T,P K Q R,P D E F,P K O S,P F G I],[k A A G,k A A Q,k M D I,k F B F,k L B K,k G Q R,k M J J]), ([N D E I,N J K Q,P F G I,P A B D,P F K L,N I L S,N K L T,N M O Q,N E F J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k A A R,k M F D,k L T D,k F R L,k A E J,k E A I,k E B A,k E B B,k E B E,k A A J,k D I G,k L T S,k M D I,k A J A,k M J F,k A T L,k B B A,k I I A,k K K K,k B D J,k F L M,k D I B,k E O E,k E B L,k K M K,k B E S,k F R T,k B B K,k F L L,k B F O,k A J Q,k F M O,k F Q Q,k G R A,k I I E,k I K J,k D K L,k I G M,k I I F,k M D G,k M D S,k L E A,k D K K,k D A A,k E L J,k F L R,k F R J,k M J L,k M J G,k F T D,k G D S,k G R B,k M J K,k E D G,k M E K,k F O Q,k M J M,k M J I,k D R E,k E K O,k I S T,k K R A,k G S S]),
  ([N B G I,P F G K,P F L S,P A B D,P D E I,P F K M,N D L M,N F L M,N M O Q,N Q R T,P F G I,N I L S,N I K Q],[k A A A,k A A B,k A A D,k A A G,k A A Q,k A A R,k E K R,k D B J,k A I L,k E K O,k I L L,k K S T,k D B I,k L T M,k E R R,k F E J,k F Q F,k E L I,k A K Q,k G E A,k J L Q,k I B D,k I K A,k G S S,k F T D,k F D R,k K Q T,k J F A,k D R K,k E G R,k G R D]), ([P K M O,P B G I,P A B D,P F K M,P D E I,N I L S],[k A A A,k A A B,k A A G,k A A Q,k A A R,k D B J,k I L L,k L T O,k D B I,k F E J,k F L R,k J L Q,k M J I])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P L M Q,N D L M,P A B D,P F L S,N M O Q,P F K M,P D E I,N I L S,P F G I,N E F I,N J K Q,N L S T],[k A A A,k A A B,k A A G,k A A Q,k A A R,k G S B,k G J I,k I L L,k I L R,k M E K,k D I B,k F R B,k F E F,k L T R,k L T J,k F A B,k E S M,k B F D,k J B F,k M J Q,k E F Q,k M J R,k F Q F,k F Q Q,k J S J,k J O L,k K T D,k F T D,k E D E]), ([P D F L,P J K M,N D F I,P F L S,P A B D,P L M O],[k A A A,k A A R,k F T D,k I B E,k E D E,k K T D]),
  ([N Q R T,N D F L,P G I L,N G I K,N E L M,N L M Q,N I L S,N J Q R,N J K Q],[k A A G,k A A K,k F O F,k F R B,k K R F,k L T R,k E A O,k F B S,k J L L]), ([N K M O,N L M Q,P G I L,N J K Q,N L S T,N I L S,N E L M,N D L M,P A B D,P D G L,N D F I,P F L S,P D E I,N M O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A R,k E S E,k F E S,k E M D,k K F Q,k E S R,k F Q Q,k L T D,k F Q D,k J S Q,k M J T,k A J Q,k E Q B,k G I I,k G O D,k J A G,k J A I,k E E E,k E F D,k J L S,k K F T,k L T M,k M K A,k M A G,k M D L,k E I I,k F D G,k F M S,k J A J,k J I F,k K K J,k D Q I]),
  ([N D L M,P F I Q,P A B D,P D E I,P F K M,N I L S,P G I L,N J K Q,N L S T,N M O Q,P F L S,N G L M,P F G I,P D E F],[k A A A,k A A B,k A A D,k A A G,k A A Q,k A A R,k E S R,k D B J,k I L L,k L T S,k M J F,k D B I,k B K D,k J R O,k M J S,k E R J,k K F S,k M K B,k L T O,k M J R,k F E J,k E K O,k J L Q,k F T D,k I B E,k E D E,k L B S]), ([P K M O,N F L M,N L M Q,N B D F,P A B D,P F K M,P D E I,N I L S],[k A A D,k A A R,k L D A,k M J R,k I B D,k L T O,k E K O,k E R R,k L B S,k A M L,k E D E]),
  ([P D F L,N B D M,N J K Q,N L S T,N E L M,P F L S,N M O Q,P F I Q,P A B D,N L M Q,P F K M,P D E I,N I L S,P F G I],[k A A A,k A A B,k A A G,k A A R,k F G E,k F T D,k K R B,k F K B,k F M I,k L T D,k I B E,k A J F,k B F G,k F B K,k L B O,k M K E,k I K D,k F Q Q,k M K D,k K T D,k M J T,k A G G,k E G I,k I A T,k G B J,k F D G,k F M L,k J G O,k M D L,k D Q I,k F M S,k K M J]), ([P F I Q,N L S T,P A B D,N J K Q,P G I L,N I L S,N M O Q,P D E I,P F L S,P F K M,P F G I,N G L M,P D E F],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A Q,k A A R,k E A A,k E S E,k F O S,k M K D,k D B J,k L T D,k A A L,k A K R,k M J F,k A R I,k A S K,k G F J,k I F B,k K I Q,k D B I,k A R K,k A S J,k I F D,k A B T,k A D I,k A D G,k G B G,k D S B,k M K F,k A J Q,k E Q D,k J L S,k J M A,k B M O,k D S J,k L T M,k M K A,k M A G,k M D L,k E A E,k E L T,k F M S,k I T K,k J G F,k K K J,k G E M,k F T J,k D R K,k L K B,k J L L,k K E L,k F D G]),
  ([N D F L,N L M Q,N E L M,P G I L,N I L S,N J K Q,P A B D,P D G L,N L S T,P L M O,N F I Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A R,k E Q B,k A Q J,k J M A,k F Q D,k G I I,k A M M,k J A G,k J A I,k E O G,k E E E,k E F D,k M A G,k J L S,k L T M,k M K A]), ([P G J Q,P E G I,P G I L,P L M O,P G K M,P F G K,P E F L,P F L S,N B D F,N E F G,N L O Q,N F L O,N E L M,N L M Q],[k A A R,k L D D,k K R F,k E B R,k E G F,k J S G,k G B J,k G K T,k D Q I,k J G O]),
  ([N I J Q,N B D F,P F I L,P F J K,P J K M,N E F J,P L M O,N F I Q,N F I J],[k A A R,k B I R,k E T T,k D S S,k E D K,k J A B,k J S L,k G F J]), ([N Q R T,P E F L,P L M O,P G K M,P G I L,P F L S,N B D F,N E F G,N L O Q,N F L O,N E L M,N L M Q,N G I K,N G I Q,N I L S,N J Q R,N J K Q],[k A A G,k F O F,k F R B,k L T R,k B Q I,k F B S,k E T G,k M K J]),
  ([N L M Q,P J K M,P F I L,N J K Q,P F G I,N F I Q,N L S T,N I L S,P G K M,P G I L,P F L S,P F J K,P I K M,P A B D,N G L M,N M O Q],[k A A A,k A A B,k A A G,k A A K,k A A R,k E R J,k D L J,k F O S,k M J E,k L T D,k D L L,k E A I,k D L K,k G O L,k M J F,k M K I,k F T D,k I B E,k F B K,k K S T,k K T D,k L B O,k G Q T,k M K K,k L T M,k M K L,k M A G,k M D L,k B S G,k F A L,k F M S,k B S F,k K T B,k E T Q,k D S M,k E B R,k J A B,k K F R,k G F J]), ([N K M O,N L S T,P F I L,P F J K,P F L S,P A B D,P F G I,N J K Q,N M O Q,P F K M,P D E I,N I L S,P G I L,N G L M],[k A A A,k A A G,k A A K,k A A Q,k F O L,k F Q F,k F Q Q,k M J E,k F O S,k E A I,k G O L,k M K G,k B J Q,k M K M,k B M S,k G J I,k I F B,k M E K,k K T D,k J R R,k M J S,k F K F,k F R B,k A J B,k A T R,k I J L,k L T R,k F S O,k B J F,k B Q I,k M K K,k E D O,k E T G,k L T M,k J B L,k J S G,k F O F,k D R Q,k L B B]),
  ([N L S T,P F L S,P A B D,P D E I,P F K M,N I L S,P F I L,P F J K,P F G I,N J K Q,N M O Q,P G I L,N G L M],[k A A A,k A A B,k A A G,k A A K,k A A Q,k A A R,k M J E,k M K O,k D B J,k I L L,k L T S,k E A I,k I B D,k L T O,k D B I,k M K G,k D D M,k F E J,k B J F,k J L Q,k E D O,k F T D]), ([N Q R T,N J Q R,N D L M,P G I L,N D F L,N E L M,P I K M,N I L S,N J K Q,P A B D,P L M O,N G L M,P J K M],[k A A D,k A A E,k A A G,k A A Q,k A A R,k E S O,k D D F,k A S F,k J O L,k J Q B,k G I I,k I L R,k J A G,k M K A,k E E E,k J L S])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N G J K,N O S T,P Q R T,N I L S,N J K Q],[k A A A,k A A M,k F M S,k F M R,k M D R,k L T F]), ([N L M Q,P Q R T,N D F S,N D F L,P G I L,N E F L,N I L S,N J K Q,P A B D,P L M O,N B F L,N G L M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A R,k E Q B,k D L I,k E R J,k L K T,k K K K,k K I Q,k G I I,k I L Q,k F E R,k D F E,k E B A,k J A G,k M K S,k J A K,k E E E,k K K J,k K F T,k D R K,k J L L,k F D F,k F D G,k K I L,k M A O]),
  ([P L M Q,N D F L,N J K Q,P J K M,P A B D,P D J M],[k A A G,k A A Q,k G J I,k I L R,k J B F,k J O L,k E F Q]), ([P B D F,N E F L,P A B D,P G I L,N E L M,N J K Q,N G L M,N I L S,N M O Q,P F L S,P L S T,P D E I],[k A A A,k A A B,k A A G,k A A I,k A A Q,k A A R,k A B B,k F G E,k F T D,k B O G,k D B J,k I O K,k G D F,k D E K,k J M A,k B O F,k D B I,k M D I,k J I G,k F T J,k J L Q,k D I B,k K I Q,k F E J,k E L K,k L T O,k L T J,k F Q Q,k E S M,k M L A,k E K L,k E S B,k M K T,k G I I,k M K R,k J A I,k L T M,k E F D]),
  ([N L M Q,N B D F,N J K Q,N I L S,P D E I,P L M O,N E F L],[k A A B,k A A E,k A A G,k A A I,k A A R,k D L I,k F B K,k F Q D,k E S D,k F E R,k I B E,k A M M,k J G B,k J G F,k J L Q,k E D F,k E L T,k E I E,k I K S]), ([P F L S,P F K M,P F G I,N I L S,N M O Q,N J K Q,P A B D,P D E I,P G I L,N G L M,P F I L,P F J K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A Q,k A A R,k B F L,k F O S,k B K J,k M J E,k M K Q,k G S B,k I L L,k L T S,k I L J,k E A I,k F E F,k G R B,k M J F,k L T J,k M L B,k F F K,k M L D,k I F B,k I L R,k E D R,k A M B,k A M Q,k A O R,k G E L,k A O Q,k G B F,k A F Q,k A G E,k J I Q,k E E E,k E F L,k E I K,k K L G,k F Q Q,k I B D,k L T O,k M J R,k A R O,k D R E,k A Q G,k I T B,k I D K,k E L J]),
  ([N I K Q,N J Q R,N J K Q,N I L S,P J K M,N B D F,P G K M,N D L M,N I L T,N E F G,N M O Q,P D E F,N G I K,N F I K],[k A A R,k B Q K,k F A B,k B Q I,k J R O,k E T G,k F K D,k J S G,k M B E,k E B R,k K S S,k L B B,k M K S,k F O F]), ([N B D F,P L M Q,N I L T,N M O Q,P F G I,P A B D,P J K M,N E F G,N J K Q,N I L S,P G K M,P D E F,N F L S,P I K M,N D F J],[k A A A,k A A G,k A A Q,k A A R,k E D K,k I F B,k I L R,k L T S,k L G S,k K S T,k K T D,k E D E,k J S J,k M L F,k L T R,k E L T,k F F I,k F M S,k F R B,k J I T,k K L B,k K T B,k M E K,k I K J,k E B R,k G B F,k D B D,k J S E,k E T O,k F M J,k K J F,k K J L,k M B E,k K F E,k L Q D,k E T Q]),
  ([P I K Q,N O S T,P F G I,N F L S,N G I Q,N D F M,P G I M,N E F I,N J K Q,P K Q S,N I L S],[k A A G,k A A K,k A A M,k L G J,k L T R,k A A L,k F M S,k F R B,k L T T,k K K B,k E A O,k J Q R,k F D F,k F D G,k L G A,k M A O]), ([P L M Q,N F L S,P F G I,N J K Q,N I L S,N M O Q,P D E I,P A B D,P F I L,N I L T,P J K M,N E F G,P G K M,P I K M,P F J K],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B K M,k L R L,k E A F,k G J I,k I F B,k I L R,k L I E,k L T S,k B K L,k L G Q,k F S B,k J S B,k J S L,k K S T,k K T D,k J R R,k E S M,k F E L,k M L G,k M L A,k A B B,k F S O,k J B D,k F T E,k A J B,k E M Q,k E O E,k E Q F,k K E K,k L T M,k J B I,k L G L,k G D G,k L J M,k F E T,k F M J,k D M Q,k F F D,k F R D,k L G B,k M L I,k E I E,k E J M,k F B S,k F E M,k J B G,k L G I,k J J F,k L I B,k M D R,k D Q I,k F O F,k K O R]),
  ([P B D F,N Q R T,P E G I,N I K Q,N M O Q,P I K M,P D E I,N I L S,N F L S,N F I J,P A B D,P D F L,P F I L],[k A A E,k A A G,k A A K,k A A R,k F Q J,k D D L,k A F F,k I T M,k F S O,k F R L,k A E A,k L T O,k L I B,k E M Q,k E O E,k G A R,k G D O,k F L E,k L T M,k L G L,k J J K,k F O F,k F M J,k K O R,k J R S,k E A O]), ([N Q R T,P E G I,P G I L,P G K M,N E F G,N L M Q,N I L S,P F I L,P F J K,P J K M,N E F J,N I K Q,N M O Q,P I K M,P D E I,N F L S,P A B D,N G I Q],[k A A A,k A A E,k A A G,k A A K,k A A R,k B Q I,k F M L,k F R L,k E A F,k E T G,k L G M,k L I D,k M J F,k E Q B,k F B K,k K T D,k M L K,k M K K,k L T M,k F O F,k K R F,k L B Q,k E B R,k E G F,k J S G,k G A R,k G F J,k J G O,k I T Q,k D Q I]),
  ([P D L M,N I K Q,P F I L,N E F G,N F L S,P I K O,P J K M,N E L M,P K Q R,P Q R T,N I L S,N J K Q,P E G I,P G I L,P L M O],[k A A A,k A A K,k A A R,k B B I,k K M K,k G F J,k G K T,k I F A,k B B G,k E B A,k J G O,k M D R,k M K S,k G S F,k K M J,k E I E,k D Q I,k I T S]), ([P D E G,P K Q R,P Q R T,N I L T,N F L S,P F G K,N M O Q,P E G I,N D L M,P G K M],[k A A M,k A A R,k J R S,k J S A,k F M J,k F D S,k M B E,k L G D,k M D R]),
  ([N I K Q,N F L S,P A B D,N I L T,N I L S,N J K Q,N M O Q,P F K M,P F I L,N E F G,P G I L,N L M Q,P F J K,N E F J,P D E I,N G I Q,N G I K],[k A A A,k A A E,k A A G,k A A K,k A A M,k A A Q,k A A R,k B Q I,k F B S,k F M A,k F R L,k E A F,k F L T,k I L L,k L G T,k E T G,k L I B,k L I D,k M J F,k F L R,k F O L,k F Q Q,k E Q B,k K T D,k M L L,k M L M,k J R R,k M L O,k D S T,k E A O,k K M J,k M K S,k G J G,k M B E,k F K D,k J B O,k F A B,k J S J,k E D E,k F T E,k J B D,k L J M,k E Q F]), ([P O S T,N D L M,P A B D,P D F L,N F G J,P F G I,N M O Q,N I L T],[k A A R,k E S R,k M B E,k G J G,k F M J,k J S E,k E B R,k F T E,k J B D,k L J M,k E Q F])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N E G I,N O S T,P Q R T,P F G I,N F L S,N G I Q,N I O Q],[k F D G,k F D F,k M A O,k L G A]), ([N D L M,P F G O,N I L S,P A B D,N G M O,P Q R T,N E F G,N L M Q,P F I L,N F L S,N M O Q,P D E G,P F G I,N F G J,N I L T,N K Q R,P G K M],[k A A G,k A A Q,k A A R,k M F D,k E G D,k E S R,k F Q A,k L T S,k M E O,k D L L,k L I D,k L T T,k D L S,k E Q B,k L B O,k G B E,k M L R,k M L S,k J R S,k K I E,k F M J,k L G L,k E O E,k F S O,k E B R,k K F R,k E T Q,k B S F,k L Q D,k M A G,k K J F,k G B F]),
  ([P F K M,N J K Q,P F G I,N I L S,P A B D,N M O Q,N I L T,P G I L,P D E I,P F G L],[k A A E,k A A G,k A A K,k A A M,k A A Q,k A A R,k B F J,k M J D,k F R L,k A A L,k D M L,k M J E,k D L L,k I K D,k L T T,k E A I,k D L Q,k M L E,k G O L,k M J F,k B O A,k L G E,k L G T,k F O L,k F Q F,k F Q Q,k K S T,k M L J,k D A K,k F B K,k L B O,k D B D,k E T M,k M L Q,k E T O,k L G F,k L T R,k F M S,k F R B,k K M J,k K T B,k E A O,k E G F,k M L T,k G A R,k G F J,k I F A,k I T Q,k M L S,k D Q I,k J G O]), ([P D L M,P G I K,P B G K,P G K L,P L M O],[k A A A,k A A B,k A A D,k A A R,k D B J,k G F J,k G K T,k D B I,k J A A,k J I D,k D R E]),
  ([N B D L,N G J Q,N I L S,P G I K,P G J K],[k A A A,k A A B,k A A D,k A A G,k D B J,k J I E,k D B I,k E L I,k J I D,k L T M,k E K O]), ([P D F I,P Q R T,P B D L,P A B D,N O S T,N I L S,N E F I,P I Q S,N D L M],[k A A G,k A A M,k M F L,k A A L,k F A L,k L T T,k M A G,k M A O,k F A K,k G B F,k K J G]),
  ([N D F I,N F K M,N K L S,P O R T,P D E F,P K O S,P F G I,N J K R,P E F L,N O S T,P A B D,P F K L,P K M O,P I J O],[k A A D,k A A G,k A A Q,k M D I,k E O R,k F B F,k L B K,k F T A,k G Q R,k E D E,k E D G,k L B M,k M J L,k F L O,k G R B,k D I M,k M J J]), ([N J K Q,P G I L,P A B D,N K L T,N M O Q,N I L T,N I L S,P F G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k A A R,k B F J,k M I Q,k D B J,k L T D,k B O O,k F R L,k A A J,k D I G,k L T S,k M J D,k B I O,k D B I,k M D I,k B S K,k D M I,k F L M,k M J E,k B K G,k D I B,k E A I,k M J O,k F B A,k F L L,k G O L,k M M A,k L T J,k L T K,k B K L,k E K I,k E O R,k F B F,k F L E,k L B K,k F R I,k D I E,k F M O,k F T A,k A T G,k B A O,k D K L,k L T O,k M D G,k M D S,k A G T,k D K K,k F J K,k F L R,k F R J,k D M Q,k G Q F,k G T J,k M M B,k M M F,k F M M,k F A J,k E B R,k I A E,k I A O,k L B L,k E T T,k M M D,k L S K,k M M E,k F O F]),
  ([P G I L,N I L S,N M O Q,P A B D,N K L T,N I L T,P F G L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A Q,k A A R,k M I Q,k M M G,k L T D,k F R L,k L T S,k M J D,k D B T,k L R Q,k L R R,k M D I,k L B F,k D D E,k D L I,k I J G,k D I D,k I A O,k L G L,k L T J,k I L R,k E Q L,k L K O,k M J T,k F O D,k F T K,k J O J,k E E F]), ([N D F I,P I M O,P J K M,P D F L,P A B D,P L M O,N I M Q],[k A A R,k M J T,k E O E,k L G L]),
  ([N I L S,N M O Q,P A B D,N I L T,N K L T,P F G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k M I Q,k M M I,k D B J,k L T D,k F R L,k L T S,k M J D,k F M E,k F M I,k L L O,k D B I,k M D I,k D E K,k D L I,k M A R,k E R M,k F J G,k B Q D,k B Q T,k G J I,k I F B,k I I O,k I L R,k M B R,k F L R,k F M J,k J B E,k F L L,k L T O,k L T J,k F O L,k F Q Q,k F O D,k J S L,k K M I,k K S R,k L K D,k E A I,k E E F,k J R M,k J O J,k M M J,k F S O,k I A O,k F A J,k L B F,k B A D,k M L G,k G R B]), ([P L M Q,N G K Q,P E F I,P G K M,N I L M,P I L S,N D I J,P F G J,P A B D,P D G J,P J K M],[k A A A,k A A G,k A A K,k A A Q,k G J I,k I I O,k J B R,k I S M,k E E L,k J Q M,k G A J,k J E K,k E J B,k K M G,k K S Q,k E A F,k G Q I]),
  ([N L M Q,P E F I,P I L S,P F G I,N I L M],[k A A K,k F J R,k F M D,k G Q I,k I F I,k E A F]), ([N D E F,N Q R T,N G J K,P A B D,P I L S,N D I J,P L R S,P D E I,N E I M,N I M Q,P F K M,N I L M,N E L M,P G K M,P F G I],[k A A A,k A A G,k A A K,k E I G,k A E D,k E A F,k E A J,k E B L,k A E B,k K M B,k K L S,k K Q J,k A K S,k G B O,k F L F,k G A J,k A B M,k I O Q,k D Q S,k F I I,k J E K]),
  ([P E F G,P D E F,N D L M,N F J K,P F G I,N G I L,N L S T,P A B D,P I L S,N J M Q,N M O Q,P F G L,N D I J],[k A A I,k J M O,k J K Q,k G A J,k F I K,k J E G,k L K F,k E G K,k F K Q,k J R Q]), ([N I M Q,N G J K,P A B D,P I L S,N D L M,N M O Q,P F G I,N L S T,P F G L,N B D F,P J K M,P I M O,N F I M],[k A A A,k A A G,k A A I,k A A K,k A A Q,k A A R,k F A J,k L B D,k D B M,k J S Q,k D E I,k D F I,k L R L,k A A J,k B R M,k I Q E,k M M M,k F L E,k F O L,k D M G,k I I O,k M E K,k K M K,k E B A,k G S L,k M M O,k G Q I,k B F J,k K S Q,k K S R,k E B S,k E D I,k M M Q,k E G G,k E T B,k E T M,k J S F,k J Q K,k F O D,k G A J,k I B B,k J E I,k F B A])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N F G K,N B D I,N M O Q,N J M Q,N D I J,N D I M,P F G J,N B D F,N E F G],[k A A R,k B G B,k E B S,k E G G,k E D I,k J R I,k J E I,k F O D,k F B A,k I B B]), ([P J M O,N E G K,N D I J,N B D I,N A D F,N J M Q,P D G J,P F J M,P D E J],[k A A R,k G S R,k I B B,k I D I,k E I L,k F D M,k I R S,k J E J,k D Q J]),
  ([N B D I,P B G I,N D I M,N D L M,N M O Q,N F I M,P J K M,N E I J,P I L S,P D E F,P D F I,N B D F,N E F G,N G J K],[k A A A,k A A G,k A A I,k A A Q,k A F I,k E F K,k E T B,k D B M,k J R L,k L R L,k E E F,k D E I,k I Q E,k F O L,k M M S,k J R J,k K S Q,k G E G,k G Q I,k A B R,k A T K,k K L D,k K L E,k F B A,k D R L,k D R O,k M M T,k F F K,k F O D,k J I J,k J R F,k D Q L,k E G S,k I R B]), ([N G I L,N E F G,P D F L,P A B D,P I L S,N D I M,N D L M,N M O Q,N F I M,P J K M,N E I J,P D E F,P D F I,N B D F,N G J K,N I L T],[k A A A,k A A I,k E S F,k E L A,k L R L,k D E I,k M O A,k F O L,k F S B,k G A J,k L O Q,k A M Q,k E T O,k K S Q,k K A L,k E B S]),
  ([N E F G,P D E F,N M O Q,P I L S,P F G I,N D I M,N D L M,P J K M,N E I J,N F I M,P D F I,N B D F,N G J K,P A B D,P F G L,P D F L,N I L T],[k A A A,k A A D,k A A G,k A A I,k A A Q,k A L J,k A M B,k M O B,k D B M,k J R L,k L R L,k A Q J,k B F J,k F T K,k G T L,k I Q E,k F O L,k G A J,k G E G,k G Q I,k E E F,k A B R,k A T K,k K L D,k K L E,k F B A,k D R L,k D R O,k G R F,k M M T,k E G R,k F F K,k I R B,k J I J,k D Q L]), ([P D E F,N G J K,N D L M,P F G I,P A B D,P I L S,N M O Q,P F G L,N D I M,P J K M,N E I J,N F I M,P D F I,N B D F,P D F L,N I L T],[k A A A,k A A G,k A A I,k A A Q,k E S R,k D F O,k M O D,k D B M,k J R L,k D E K,k A S R,k G O L,k I Q E,k G Q I,k M M Q,k K S R]),
  ([N J M O,P E F K,N G M Q,N M O Q,N Q R T,N A I M,N A D E,N F J K,N G J K,N D I M,N B D I,N D L M,P D F G],[k A A G,k A A I,k A A Q,k F K Q,k F O D,k E A B,k B A K,k E F L,k J I L,k J R I,k D E I,k J B B,k I M G,k L T S,k D R A,k E I R,k K L R,k K L I,k A B K,k I R A,k G B O,k J R F,k A G O,k E G S]), ([N G J K,P I M O,P I L S,P A B D,P J K M,N M O Q,N D L M,N B D F,P F G I,P F G L,P D F I,P D F L,N I L T],[k A A A,k A A G,k A A I,k A A K,k A A Q,k A A R,k D F O,k D B M,k J S Q,k D E I,k D F I,k L R L,k A A J,k I A O,k I Q E,k F L E,k F O L,k D M G,k M M R,k G J F,k I E L,k I I I,k M B F,k B D K,k B D Q,k E B D,k M O E,k E B L,k A J F,k E A F,k E A I,k E A J,k M M M,k I F I,k K M B,k K M D,k K L S,k E K S,k E B S,k E D I,k A K S,k G E B,k G S J,k G A J,k L L E,k A F I,k J I M,k M O F,k E E F,k I B B,k L K F,k E K D,k F I K,k J E K,k M M L,k D Q S,k L L D,k I R R,k E K J,k G S R,k K Q O]),
  ([P G J K,P J K M,P F G I,P I L S,N B D F,N F L M,N I L M],[k K T B,k L K D,k E B R,k G T L]), ([P I M O,P J K M,P F G I,P A B D,P I L S,N M O Q,N B D F,P F G L,P D F I,P D F L,N I L T],[k A A E,k A A G,k A A I,k A A Q,k A A R,k F R L,k D E I,k I A O,k I B E,k M O I,k M O G,k A R S,k I F B,k I E L,k M M M,k F A J]),
  ([N M O R,P K Q R,N O S T,P D F I,P I K O,N G J Q,N E F I,N I M O],[k A A A,k A A B,k L S L,k I A E,k F A B,k E T T,k I A I,k L S K,k M D R,k F O F]), ([P J K M,N B D F,P I L S,N M O Q,P F G I,P A B D,P D F I,P F G L,P D F L,N I L T],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A R,k D F O,k M O J,k D B M,k F R L,k A A J,k D F T,k F K D,k F M J,k L R R,k D B L,k D E K,k I B E,k M E J,k D F R,k B J L,k B Q T,k K S T,k M O I,k I F I,k F L T,k B S T,k F M S,k F M T,k E A F,k G Q I,k F A K,k M O K,k I A S,k I E T,k M E I,k J S J,k M A L,k F A B]),
  ([N D I L,P G M O,N K O R,N B D G,P D G K],[k A A I,k A A Q,k K A T,k K B A,k L L I,k E E T]), ([N F G M,N G J Q,P F G J,N D I J,P A B D,P I L S,N K O R,N B D G,P D G K,N M O Q],[k A A G,k A A Q,k F J G,k M O M,k G A J,k E F A,k J E K,k I Q E,k E J G,k B T D]),
  ([N B D I,P B E J,N D I J,N E F G,N A L O,P I K O,P E F J,N I K M],[k J E I,k E F E,k D Q D,k J B T,k I S B]), ([N G J K,N B D F,P A B D,P I L S,N M O Q,N J K M,N I L T,P D F I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B S Q,k E Q Q,k F I G,k F M O,k F M Q,k B O M,k A A J,k F M R,k A A L,k B S O,k F O D,k I L L,k I Q G,k M D I,k D K M,k F L Q,k F L T,k D B R,k I O O,k D J F,k E D M,k G I T,k I E E,k I I B,k I O Q,k I A F,k D J E,k I S M,k E B A,k B S T,k F A A,k E E K,k G S D,k M O O,k B G Q,k K L O,k E A F,k G Q I,k F J S,k K T O,k K T R,k G J J,k F O O,k A O D,k F A M,k M A S,k A J G,k G Q M,k G S O,k L D M,k E I J,k E E B,k M O Q,k G A G,k G A J,k J Q D,k K A R,k F B L])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P B D I,N B D F,P F G L,P G J K,P K M O,P D F L,N M O Q,P A B D,P I L S],[k A A B,k A A G,k A A I,k A A K,k A A M,k A M B,k G A J,k B S L,k A A L,k A M Q,k A Q J,k E S D,k B S K,k K S J,k L K E,k L K G,k I I Q,k E B R,k F K J,k E B M,k J O E,k A K S,k E T F,k K K S,k J M O,k E A I]), ([P D E F,N G K M,P F K L,P E F K,P E F G,P G K L],[k A A G,k A A Q,k G Q O,k G O S,k M D I,k F I Q]),
  ([P E F G,P K M O,P I L S,P L R S,N B D I,P F K L,N B D G,N L S T,N B D F,P G J K,P F G I,N I L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k A S R,k I F I,k J E G,k B S L,k I F L,k D K L,k I F Q,k L K E,k L K G,k B S K,k E B R,k D K K,k E D E,k F K J,k E E K,k B Q A,k A L S,k F L T,k I B D,k I A I,k E G L,k M O T,k E A I,k G G A,k I G A,k K K S,k M D I,k E K I,k F I Q,k F J K,k G O G,k I E G,k I I F,k J F J,k E B B,k D Q R,k G E B,k A B K,k I S S,k G B O,k G S S,k A G Q,k E I M]), ([N F G J,P F G K,P K M O,P G K L,N B D I,P D G K,P F G I,N E F G,N B D F],[k A A A,k A A B,k A A G,k A A Q,k A A R,k E G F,k E B R,k D B J,k A L S,k G T R,k D B I,k I B D,k M D I,k G T J,k F B F,k F L R,k J F G,k I E G]),
  ([P I K M,N K M Q,P K M O,N A D F,P D G K,N B D I,P E G K,P G J K,N E F I],[k A A K,k A A R,k E A G,k I E G,k I I F,k I K R,k A B R,k J F I,k A T Q,k K K B,k F B F,k D Q I,k D R K,k I B D,k A K I,k I T A,k G S S,k E I M]), ([P F G K,P F K L,P D F I,P A B D,P K M O,P L M O,N B D I,P G J K,P I L S,N L S T,P F G I,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k A L J,k B S L,k I A E,k D E K,k D F G,k D F I,k A A J,k I K A,k M D F,k A F J,k B S K,k D M G,k D G G,k E E K,k M Q A,k E A F,k M Q B,k I J M,k K S J,k M D G,k M D I,k M D J,k G E G,k G Q I,k E L J,k F D R,k E G I,k E T T,k M Q D,k D D Q,k E F E,k F L R,k D D O,k A M L,k M M B,k F A J,k I B D,k I A O,k F B F,k L B L,k L S K,k J G M,k F O F,k M A I,k M F L,k F A L]),
  ([P D F L,P F L S,P I L S,P D F I,P A B D,P F G L,N M O Q,N I L T,P F G I],[k A A B,k A A E,k A A I,k A A K,k F T D,k D F O,k A L J,k F R L,k D F I,k A A J,k M O L,k D E K,k D M G,k F Q Q,k M O R,k B S L,k M O S,k B G J,k A F J,k B K G,k M Q A,k M Q E,k E B S,k E T F,k G T L,k L K G]), ([P F L S,P D F I,N M O Q,P F G L,P A B D,N I L T,P I L S,P F G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B I E,k M Q F,k F R L,k A A L,k A M E,k A M M,k A M S,k E S D,k L A A,k G J J,k I I Q,k E D R,k E B M,k F S R,k A J Q,k B F T,k L M L,k E M M,k K T Q,k F E D,k J O G,k E A O,k E A Q,k K K J,k K L F,k F M R,k F O L,k J D D,k K T R,k I O L,k I S L,k E O J]),
  ([N D I L,N F J K,N A I J,P A B D,N M O Q,N F M Q,P E G M,P D E F,P D E L],[k A A A,k A A E,k A A I,k A A K,k A A R,k A K S,k F R L,k D E K,k J Q F,k J Q G,k F B L,k E A Q,k K A R,k K L T,k E E B,k F O L,k I S L,k I O L,k E O J]), ([N G J K,P E G M,P I L S,N M O Q,N I L T,P D F I,P F G I,P F G L,P A B D,P D E F],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A Q,k D F M,k D F O,k M Q G,k F R L,k F M R,k A A L,k B J R,k E Q E,k L F T,k L I E,k D E K,k B J S,k E J T,k A J O,k F M E,k B Q T,k F M D,k K T R,k G J J,k F M J,k I F B,k J D D,k M Q I,k G A J,k A E S,k M O G,k M O R]),
  ([N E F G,P D F I,P I L S,N M O Q,N I L T,P A B D,P F G I,P F G L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k D F M,k D F O,k M Q G,k D B J,k F R L,k E A F,k A A L,k B J R,k L F T,k L J B,k D B I,k D E K,k A J A,k B J S,k F M E,k B S J,k B Q D,k I F D,k E T R,k F L T,k B F T,k K D G,k L M L,k E T M,k K T Q,k F E D,k M Q J,k K S J,k L K D,k L M G,k A T B,k E G F,k F Q Q,k M D I,k A T A,k K T T,k F E J,k E A O,k F B F,k I E G,k J Q G,k J F G,k G A J]), ([N B D I,P D F I,P I L S,P F G I,N M O Q,P A B D,N I L T,P F G L],[k A A B,k A A E,k A A I,k A A K,k A E T,k A L J,k D F O,k E F J,k M Q K,k F R L,k D F I,k A A J,k A F J,k A M M,k D E K,k D M G,k M O L,k F Q Q,k M O R,k B S L,k M Q A,k B S K,k B G L]),
  ([P D F I,P I L S,P A B D,N M O Q,N I L T,P F G I,P F G L],[k A A K,k D F O,k M Q G,k M Q K,k M Q L,k E Q E,k G A J,k J M O,k A E D,k M O L,k F Q Q,k M O R,k M O S]), ([P G I L,P K M O,P A B D,N D G K,N G I K,N D I L,P D E G,P F G I,P I L S],[k A A G,k A A I,k A A Q,k A A R,k J M S,k G G L,k K B D,k F B R,k I Q G,k E G A,k E R F,k I T F,k I K A]),
  ([P K M O,N E G K,P A B D,P G J K,N I L M,N G I K,N D I L,P D E G,P F G I,P I L S],[k A A B,k A A G,k A A I,k A A M,k A A Q,k F D S,k K A T,k M Q O,k E Q J,k L K G,k E E K,k E R F,k F T L,k M D I,k L M G]), ([P B D I,P G J K,P A B D,P F G I,P I L S,N M O Q,P F L S,N D F I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k G A J,k B S L,k D B J,k F R L,k A A L,k A M O,k E S D,k B S K,k D B I,k D E K,k D L I,k I I Q,k I L S,k A R M,k I L R,k E B M,k E R T,k A J Q,k L A J,k K K J,k E A O,k J L O,k F D S,k M Q Q,k B T T,k F Q Q,k B S M,k K L G,k K T B,k L K D,k I M T,k E B F,k G G L,k J O I,k I S E,k F F K,k E F T,k J T B])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N E I L,N D F L,N M O Q,P D J M,P J K M],[k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k F R L,k F E R,k A A L,k D E K,k D L I,k I L S,k K M A,k I L R,k J T B,k E B F,k F F K,k J O I]), ([P L M Q,N D F L,N M O Q,P D J M,P J K M,N E F L,P A B D],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k M L A,k A A L,k I L R,k L R Q,k K L G,k I L S,k E B F,k J T B,k J O I,k F F K]),
  ([N K M O,P G I L,P A B D,N G L M,N M O Q,P I L S,P F G I,N D F I,P F L S,P G J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k F O L,k F O S,k F Q F,k F Q Q,k F S A,k M F O,k I F I,k M Q R,k D F I,k A A J,k B S M,k D D F,k M J T,k E A F,k D M F,k I M T,k J M A,k M J F,k I J E,k A F T,k E B L,k K M J,k K M K,k E F T,k A J Q,k E A O,k E B A,k M Q S,k B A T,k M Q T,k G R F,k K I J,k F B L,k D E M,k D L I,k E Q B,k E R J,k F E B,k L L A,k D T B,k E G R,k F D E,k E Q D,k I L O,k F T R,k I T J,k J G A,k I J G,k F S D,k E E E,k G E M,k F T J,k J L S,k L J S,k L K A,k F B S,k L S G,k F R B,k L K B,k M A I,k K E L,k F D G]), ([N D F L,P K M O,P A B D,N D F I,P F G I,N B D I,P I L S,P G I L,P G J K,P D E L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k A J Q,k D B J,k L R L,k A A J,k A A L,k D K L,k K K J,k K K K,k D B I,k D K K,k E A O,k E B A,k G R F,k J L Q,k F E L,k D D J,k I J B,k I J G,k F B R,k F D E,k G O G,k I K R,k I Q G,k L S I,k A G B,k E D F,k F Q R,k E G A,k J S R,k J T D,k K I O,k I L F,k F T J,k F D F,k L K A,k I J K,k M A M]),
  ([N E F L,N B D F,P E G K,P K M O,N K M Q,P G I K,P E K L],[k A A A,k A A B,k A A D,k A A R,k B A M,k D B J,k F B F,k D B I,k I B D,k K K I,k J F A,k E G R]), ([P G I L,P G J K,P A B D,N D F I,P F G I,N L S T,P I L S,P F L S,N G L M,N M O Q],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k A A R,k A L L,k B F L,k I F I,k F O S,k M Q R,k M R A,k B S L,k A A J,k D M L,k E A F,k M E J,k D K L,k B G J,k D M I,k M J F,k D K K,k D K Q,k B K G,k D K S,k E B L,k M R B,k F T D,k E B R,k E B S,k E D E,k E D F,k I J M,k I J Q,k I J R,k I K A,k I K R,k F F S,k M D G,k M D I,k D I G,k D I B,k E L J,k F D R,k F L R,k F L M,k F L L,k M R D,k I K Q,k G D S,k F R J,k M M F,k G O B,k I B D,k M J I,k J F A,k D R E,k A B O,k I S T,k G B J,k G S S,k A G L,k E I M]),
  ([N B D F,N G I K,P K M O,N D F I],[k A A A,k A A B,k A A G,k A A Q,k A A R,k E D E,k E D F,k I K L,k I K R,k M D I,k F L R]), ([P G J K,P F L S,P A B D,N D F I,N M O Q,P F G I,N L S T,P I L S,N G L M],[k A A B,k A A G,k A A I,k A A K,k A A M,k M Q R,k F O S,k M R E,k B S L,k A A L,k D E K,k E K T,k F M E,k B S K,k L K D,k A F I,k I I Q,k I L S,k B Q A,k F Q Q,k E B M,k L K G,k M R F,k E E K,k F T D,k A J Q,k J S T,k K K J,k F D S,k E A O,k J L O]),
  ([P K M O,P B D F,P A B D,N D F L,N E F I,N D F I,N G J K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B O M,k L R K,k L R L,k A A J,k F M R,k D K L,k F L Q,k B S Q,k F M O,k I O O,k D K K,k I Q G,k M D A,k M D I,k I K O,k E M R,k E M O,k G I E,k I Q E,k I S F,k F O E,k E F O,k M D Q,k J T A,k K I M,k L K A,k F T J]), ([P F L O,N K M O,P L M O,P J K M,N D F L,P A B D,P B D F,N G J K,P I L S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k B M O,k A B B,k J M A,k D F I,k A E A,k A A J,k A A L,k G D G,k G M D,k I L S,k J J G,k K K K,k E S D,k F E R,k L R Q,k E B A,k G A J,k B S T,k F M S,k K I J,k A F S,k E F D,k F T J,k E F Q,k J O L,k I L O,k L J S,k F S D,k M D M,k L K A,k F O F,k L S F]),
  ([P B D F,P F G J,N D F I,N M O Q,P A B D,N G J K,P I L S,P F L S],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k F T D,k B O M,k F R L,k E O A,k A E A,k A E D,k F M R,k F L T,k D L L,k G L S,k M J F,k B M T,k M R I,k E B L,k F T F,k D D K,k D G T,k F O L,k A J Q,k E Q F,k D B K,k M R J,k I Q E,k B M M,k L A L,k E Q B,k K L F,k M Q T,k E A Q,k E S M,k J K L,k I J S,k F D M]), ([N M O Q,P F G L,N I L T,P A B D,N K L T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A M,k A A R,k M I Q,k M M K,k F R L,k A A L,k D F M,k D F O,k M Q M,k I K D,k A L L,k E O I,k B J R,k M R G,k B O L,k E M F,k F M R,k M R K,k D B R,k E D E,k M R F,k D D B,k L A L,k D G T,k I L S,k M J T,k F O B,k L R Q,k J G E,k E L E]),
  ([N D F L,N B D F,N F M O,P G K L,P F G L],[k A A A,k A A B,k A A I,k A A M,k E D S,k J G F,k B J M,k E L S,k B J O,k L A Q,k A M S,k E D E]), ([N L O Q,N G J K,P I L M,P D E I],[k A A A,k A A E,k A A G,k A A I,k F E R,k L R Q,k G S I,k F M S,k M D D]),
  ([N B D I,N E F G,N D I J,P B E J,P I L M,P L M S,P E F J],[k A A I,k J E I,k E F I,k D Q D,k G F F,k I S B]), ([N E F G,P D F K,N I M O,P F K L,P I L M,P L M S,P A B D,N D I J,P B E J,P E F J],[k A A I,k A A K,k A A M,k M R Q,k E A F,k G A I,k J M R,k K A Q,k F B G])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N J K Q,P I L M,P A B D,N D I J,P G K L,N E I L,N I M O,P F K L,P L M S,N B D F,N A I J,N I L T,N G I L,N F I L,N G J K],[k A A I,k A A M,k B S T,k E Q R,k F I I,k F M T,k F M R,k B S S,k I S M,k L I Q,k K O E,k K T R,k E E L,k E D O,k E I K,k F A Q,k M R R,k K K R,k D T M,k F I R,k I S D,k K A T,k G F F]), ([P B D I,N G I L,N I L T,N J O Q,P D E F,P F G L,N I M O,P D F G,P D E J,P I L M,P L M S,P A B D],[k A A I,k G K K,k J M O,k K A J,k K A L,k F F M,k E T O,k L O Q]),
  ([N E F G,N B D I,N D I J,N E G K,N A D I,N F I L,N F G K,N G J K],[k A A G,k A A I,k A A M,k E F B,k E G G,k E T B,k F A F,k A A L,k K T M,k I R I,k I Q F,k D Q J,k F D O,k J E J]), ([N G J K,N B D F,P A B D,N I M O,N I L T,P F G L,P F G I,N L M O,N F M O,N E M O,N D M O,N A M O],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k F L A,k F O I,k F M R,k A A L,k D B R,k J E D,k K E J,k K O O,k L A Q,k L R J,k I Q F,k E B A,k E D E,k D F D,k M R O,k A L J,k I F D,k M E D,k M E G,k G S I,k I A K,k I B S,k K O E,k F D A,k M R S,k E B F,k I O Q,k F L F,k F O Q,k B M J,k D A F,k K O A,k K O D,k K T O,k E A J,k E A Q,k E B S,k M R T,k E F I,k G F F,k M S A,k J E G,k J K Q,k D Q F,k F I L,k I R J,k K D E,k E G S]),
  ([N F G K,N A D I,P E G I,N G K Q,N B E F,P F J K,P I L M,P L M S,P F G I],[k A A B,k A A I,k A A K,k A A M,k E J B,k F I R,k J E E,k G S I,k K K S,k K O D,k D Q E,k E G T,k I R J]), ([P I L M,N B E F,P E F G,P G K L,P F G I,P A B D,P D I L,P F G L,P D F I,P G J K,P D I M,N I L T],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k A S R,k I F G,k A R R,k D F D,k I F L,k D E K,k A E A,k A A J,k A A L,k A S O,k F M E,k L K E,k E B R,k D M I,k I I Q,k M E D,k M E G,k D I I,k F K J,k I E J,k E B M,k G A S,k G F F,k I A A,k I A K,k D I G,k F R B,k J I B,k E J R,k L L J,k E K E,k M S D,k G O S,k J G T,k K K R,k E A I,k D Q R,k G S I,k K O G,k I R F,k G E E]),
  ([N D E I,P L M S,N J K Q,N F I K,P M O Q,P D E L,N I L S,N F G J,P I J O,P F G I],[k A A D,k A A G,k A A K,k A A M,k E B A,k E B B,k J E E,k A A L,k B B A,k D Q R,k E I S,k I Q O,k K O I,k G E E,k G T D,k I R F,k M E Q,k E J M,k F R B,k I I G]), ([N B F G,N E I K,N J K Q,P E F J,N I L S,P M O Q,P F J K,P D E L,N J O Q,P A B D,P L M S,N K O R,N G K O,P D F G,N F G J,N G O Q],[k A A G,k A A M,k A G S,k E I T,k D A D,k E J I,k F O M,k L L G,k I Q O,k E K F,k K B K,k K Q E,k M I B,k L T R,k M E Q,k F O Q]),
  ([P L M S,P F G K,P A B D,N B D I,P I K O,N J K Q,P E F J,N I L S,P M O Q,P F J K,P D E L,P D F G,N F G J,N G O Q,N F I K,P F G I],[k A A A,k A A G,k A A K,k A A M,k D E Q,k D B O,k A A J,k D I G,k A A L,k M S F,k L T Q,k I F E,k I Q O,k K E B,k K E F,k F M B,k M S G,k J F J,k J G S,k K D A,k G A S]), ([P F G K,N B D I,N F G J,P F G I,P A B D,P E F G,N I L M,P M O Q,P D F G],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k M F D,k B G D,k B G I,k A L L,k D B J,k A A J,k A A L,k K S G,k D B I,k G J K,k I F E,k I Q O,k B S K,k G T J,k K E F,k F M B,k G O S,k J L J,k F L T,k D A F,k L K R,k G T L,k E A I,k K E G,k D A E,k L T Q,k M S I,k D A G,k L S R,k M D D,k M E D,k F O R,k L L T,k F J O,k L S T,k E F G,k E J O,k K G I,k J D I,k J G S,k J I B,k D Q R,k E J A,k E J J,k L L S,k K R I,k E K G,k J D R,k K R T,k I R F,k K E B]),
  ([N L M S,P G I L,P F G I,N A M O,P A B D,N F G K,N B D I,N G I O,N G I K,N I L M,P K R S],[k A A E,k A A G,k A A M,k B F D,k L S T,k M D D,k A A L,k B Q M,k E F G,k F J O,k M E D,k B Q L,k K G I,k E J D,k J D I,k J G S]), ([P B F G,P F J K,N B D G,N I O Q,P E F J,N L M O,P G K O,P D E I,P A B D,P L M S,P F G I,P G I L],[k G B R,k J G S,k G A S,k K B G,k K B S,k K Q L,k J F F,k D R B]),
  ([N B D I,P D F G,P A B D,P M O Q,P F G I,P E F G,P F G L,P D F I,P G J K,N I L T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k M F D,k J E G,k A L J,k E F J,k B S L,k D B J,k G T Q,k A A J,k A A L,k A F J,k B S K,k D B I,k G J K,k I F E,k I I R,k I Q K,k I Q O,k G T J,k K E E,k E B O,k E F K,k F L T,k G T G,k M S E,k D B O,k K E G,k K R Q,k F M B,k L R J,k M S J,k I Q F,k G O L,k G T L,k J L I,k D I I,k F K J,k F I R,k E A I,k L T L,k L T T,k D I J,k B S A,k F R E,k M S K,k M S F,k M S L,k E J B,k E J I,k B Q I,k K B K,k L T R,k M I B,k F R B,k M E Q]), ([P G I L,N B F J,N E I O,P I J Q,P F G I,P E F G,P D F G],[k A A G,k A A K,k A A M,k G O L,k I F I,k A A L,k E A I,k L T M,k L T T,k E K F,k K Q L]),
  ([N B F G,P L M S,P D E I,P E F G,N I L T,P O Q T,N L M O,P F G I,P D F G,N A M O,P B E I,N G I Q,N F G J],[k A A I,k A G I,k A G S,k D Q R,k E I T,k A G J,k B O R,k A B M,k J D K,k M S O,k F M B,k L O Q,k G B M,k E J I,k K M S]), ([P I L M,P F J K,P F G L,P E F G,P A D I,P L M S,P D E I],[k A A B,k A A K,k G F F,k G S I,k J M O,k K K S,k E A I])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P L M S,P E F G,P M O Q,N I L T,P A B D,P F G I,P D G I,P B D I,P F G L,P D F G,P G J K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k M F D,k A B I,k I F M,k D B J,k G T Q,k A E I,k A E J,k A A J,k D K I,k A A L,k A B G,k D B I,k D K J,k G J K,k I I R,k I Q O,k G A G,k E B O,k L K L,k E R Q,k E R T,k G T G,k D I I,k F K J,k F Q T,k D B O,k K R Q,k D I G,k M S R,k M S Q,k F I L,k E L O,k E S A,k F M B,k A G D,k G A J,k F T K,k G O L,k G A S,k L T L,k L T Q,k L T T,k E A I,k A L E,k K B G,k K B R,k M S L,k K O G,k K Q L,k E E I,k E E J,k F I R,k B L K,k L L G,k J S G,k F K T,k F K S,k L L R,k M E Q,k M B A]), ([P E F G,N B D F,P A B D,P M O Q,N I L T,P F G L,P F G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k M F D,k A S R,k D B J,k A A J,k A A L,k I F Q,k D B I,k D M I,k G J K,k I F E,k I I R,k I L T,k I Q K,k I Q O,k E D E,k I F F,k M S B,k A L J,k F L T,k I F L,k E B R,k M S M,k A B I,k A E J,k J D G,k M S S,k J D Q,k A R T,k D L T,k M D D,k M E D,k D J L,k E L M,k D F F,k E G E,k E S D,k F M E,k K G A,k F R T,k D B S,k D F E,k G A I,k F T K,k G O L,k G B E,k L S B,k L T A,k E A I,k K I F,k F I M,k K S B,k K F G,k F K T,k E E J,k L S Q,k B O T]),
  ([P B F G,N I Q R,N L O Q,N E F G,N A M O,P A B D,N B D F,N I K R,P F G I,P G J K],[k A A A,k A A B,k A A I,k D B J,k G M Q,k F M E,k D B I,k E B R,k J G S,k G M M,k J D I,k B Q M,k K G B,k B S F,k E T Q]), ([P D F G,N I K R,P A B D,N L O Q,N E F G,N A M O,N I Q R,N D M O,P F G I,P G J K],[k A A A,k A A B,k A A I,k A A M,k A L L,k F S G,k K E E,k D B J,k G T Q,k F J S,k F Q M,k M T A,k D B I,k E G F,k D G F,k G T J,k B S D,k F L T,k B S F,k K E G,k E J J,k F A D,k K G B,k J G K,k J D I]),
  ([N D L O,N I L M,N L M S,N B D F,P F G J,P F J Q,P D F L],[k A A A,k A A D,k A A E,k A A G,k A A M,k A A Q,k M F D,k L T A,k M D D,k A A L,k M E B,k M E D,k L R O,k K G E,k K G F,k D I O,k E D L,k B O D,k D I M,k E E D,k F L O,k A O M,k L D D,k L D F,k B T K,k E D E,k F O G,k K G D,k L S Q,k B K F,k B I S]), ([N I K O,N D F G,N A D F,N E I J,P D E G,N B D L],[k A A A,k A A B,k A A D,k A A M,k D B J,k F E L,k F L T,k D B I,k G R D,k J G R,k E G R,k D Q K,k I R B]),
  ([N I L M,N L M S,N D M O,P G J K,P D F L,N A M O,P A B D,N B D F,N E F G,P F G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k M F D,k D E R,k L T A,k M D D,k E A F,k A A L,k M E B,k L T T,k M E D,k L R O,k D I O,k F K K,k D I M,k F R E,k G Q L,k L S T,k F B D,k M T A,k M T B,k A E O,k E B R,k E E E,k M T D,k J D I,k J I E,k E L I,k L B G,k L D D,k K D R,k J D S,k K D S,k F A D,k A B R,k K K J,k K K K,k D R K,k D R M,k M T E,k K E B,k K E G,k K E I,k E I F,k F B T,k I R G,k J E F,k D Q I]), ([N B D L,P M S T,P A B D,P D F L,P I L M,P K R S,N D F G,N D M O,P D G I,P G J K,P D E F,N A M O,N L O Q,P F G J,N J Q R],[k A A A,k A A B,k A A D,k A A I,k J I E,k F E R,k F M E,k E L I,k L D D,k J D S,k K D S,k A B R,k K K J,k K K K,k D R K,k G R E,k M T E,k E G R,k K E I,k I R B,k F B T,k D Q K,k L T B,k J J B,k K J R,k G B I]),
  ([N L M S,P G J K,N B D F,P D F L,N A M O,P A B D,N D M O,P F G I,N E F G],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k M F D,k M T F,k F R R,k M D D,k E A F,k A A L,k M E D,k E L Q,k E S D,k F J S,k F M E,k L R Q,k A I O,k G A I,k G Q G,k G M O,k G T K,k D I O,k A I M,k A E O,k E B R,k D I M,k F R E,k E E E,k F L O,k M T G,k A G F,k J D I,k G B I,k K G F,k B O D,k E E D,k A O M,k L D D,k L D F,k E L I,k E D E,k J F K,k K G D,k K J T,k F A L,k D E B]), ([N D L M,P F I O,N L M O,P I J O,N B D F,P D F M],[k K B L,k A O K,k E D E,k L A G]),
  ([N I K O,N D F G,P G J K,P D F L,P L M S,P D E F,N L M O,P A B D,N B D F,P D F M],[k A A A,k A A B,k A A D,k A A E,k A A M,k E B Q,k F Q B,k D D T,k F J M,k F L T,k L R M,k D D S,k G Q F,k D I G,k F A K,k F L M,k M T J,k G A S,k J I D,k E L D,k L A D,k G E K,k G Q S,k A B R,k K K I,k K K K,k D R J,k M T E]), ([N D F I,N E G J,N A D F,N B D F,N E I K,N G I K,P K Q R],[k A A G,k D R S,k I K S,k E I E,k F B S,k I R G,k J E F,k D Q I]),
  ([P F L M,P I K O,P L M S,P F I L,N B D F,N G I K,N J K Q,P M O Q,P G J K,P D F L,P D E F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k G E K,k I B I,k G Q S,k A A J,k A A L,k A B R,k B A D,k K K J,k K K K,k D M I,k I F E,k M E Q,k D R M,k I B G,k F R B,k K E B,k M T L,k I A K,k K E G,k L S D,k F A B]), ([N D F G,P D E F,P M O Q,N I L T,N B D F,P A B D,P L M S,P G J K,P D F L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k M F D,k A E R,k E B R,k E B S,k E D B,k A A J,k A A L,k E E E,k K S J,k B G E,k I F E,k I K K,k I L T,k I Q K,k I Q O,k G Q L,k E E A,k L A O,k M T K,k D I I,k D B O,k D D I,k K E I,k D I G,k M T M,k F B B,k L A E,k L A I,k B T F,k E L G,k F D O,k J F D,k J I E,k K K B,k G A S,k G Q I,k K B M,k K B O,k L T L,k L T Q,k E D K,k E D L,k F B G,k B T J,k L D Q,k J R R,k F O G,k F O F,k L E K,k M E Q,k M B A]),
  ([P B D L,P E G I,N I L T,P O Q T,N E F G,N L M O,P D F G,P A B D,P L M S],[k A A G,k A A M,k A A Q,k A I S,k G A S,k A A L,k D M L,k K B K,k D L Q,k E T O,k G B B,k L O Q,k K G O,k G R F,k B S A,k L T T]), ([P E F I,P D F G,N D M O,N E G J,N E F G,P B E F,P L M S,N J K Q,N I L T,P O Q T,N L M O,P F G L,P A B D,P F G I],[k A A E,k A A G,k A A I,k A A M,k M F D,k A S M,k F D J,k I A A,k F O I,k F R L,k F R O,k A A L,k M T Q,k L K L,k M E M,k J G K,k B F J,k F J Q,k F J S,k L O Q,k D F D,k M B D,k I F D,k E T O,k M E G,k D M J,k J J O,k K A L,k F R B,k F R A,k G F F,k I E J,k I R I,k L L J,k D Q I,k E J B,k J G Q,k G T T,k F D S])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N B D F,P M O Q,N I L T,P A B D,P F G I,P F G L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k M S T,k D B J,k A A L,k E A F,k D B I,k G J K,k I F E,k I I R,k I L T,k I Q K,k I Q O,k F O I,k M S B,k M R M,k M T I,k M T O,k A I Q,k A L L,k G T J,k G T Q,k I A A,k K E E,k G R L,k F L T,k E G F,k L K L,k K E G,k D I I,k F Q T,k M T R,k F A B,k F A F,k I A K,k M T M,k F M B,k F B J,k G T L,k L T R,k L T T,k F R B,k F A K,k F D F,k M E Q,k K B L,k M T Q,k G F K,k J G O,k I T Q,k D Q I]), ([N E F I,P D E G,P M O Q,N F L M,P A B D,P F G I,P L M S,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k M F D,k A B B,k D B J,k F A F,k A A J,k A A L,k D B I,k F S O,k G J K,k I Q K,k I Q O,k B J A,k E O D,k E K K,k E Q A,k L A D,k F T A,k B J J,k A F E,k F T D,k F T E,k E O S,k F M B,k L R J,k G A S,k L I A,k L F T,k D I I,k K B F,k D I K,k L T T,k F R E,k B S B,k E O F,k E Q M,k F D F,k B S A,k J D L,k F T K,k G R D,k J R S,k E I B,k F L T,k L A I,k E J M,k J F L,k L T R,k F D S,k F R B,k K B S,k M E Q,k E E M,k L J K,k L L Q]),
  ([N E G J,N F L M,P L M S,P A B D,N I L T,P F G L,P F G I,P M O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k M T S,k D B J,k B B A,k E A O,k A A J,k A A L,k A E A,k F S G,k D B I,k E B A,k M T T,k D M I,k I O J,k I Q O,k A J B,k G L Q,k E M L,k E K K,k E Q A,k F O I,k A E T,k F S O,k F S Q,k F J M,k A F E,k J A R,k B F J,k F J Q,k F J S,k F J T,k B F R,k D B O,k G A S,k D E S,k D F D,k G A I,k G J B,k D M D,k I Q F,k M E G,k J O A,k E S S,k G J E,k F D O,k F D S,k D G E,k K T M,k K T O,k E M F,k E M I,k L K M,k L L F,k F R B]), ([P D F I,P E G J,N L M O,P L M S,P B D F,P A B D,N F L M,N A M O,N I L T,P F G J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k A E T,k F S O,k F S R,k I R L,k E Q A,k A A J,k A A L,k F J Q,k F J S,k K S J,k J A R,k D M I,k D F D,k G A I,k G G K,k I Q J,k G J J,k F M R,k G J B,k M E G,k L B Q,k J D D,k K O E,k K T R,k F O F,k I S L,k E B F,k L D T,k A O E,k E O K,k A J I,k L F L,k I O Q,k F O A,k F O Q,k J M T,k K O Q,k E A Q]),
  ([N F L M,P L M S,P F G I,P M O Q,P A B D,N I L T,P F G L],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A M,k M F D,k M T S,k O A A,k A A J,k D K I,k A A L,k A B B,k A E D,k F S G,k D K J,k G J K,k I I R,k I Q K,k I Q O,k E B O,k E K K,k E Q A,k F L A,k A F E,k F T D,k F T E,k F T A,k G A S,k L I F,k E O Q,k E O S,k A L E,k K B E,k J D M,k L I A,k K O I,k K O S,k E M G,k O A B,k A M T,k E O D,k L G K,k J R O,k L R J,k M T T,k B K Q,k F M R,k M B Q,k A E G,k L G R,k K K B,k F L M,k E E E,k B T J,k A I F,k L A I,k L A G,k F O G,k F L T,k E J K,k E J L,k J S M,k L R T,k L S M,k F O F,k L J L,k M E Q]), ([P Q R T,N E G I,N D F M,P L M S,P F L M,P F G L,P A B D,P M O Q,N I L T],[k A A D,k A A G,k A A M,k A A L,k I L M,k I L T,k M B G,k M E Q,k F D F,k G I J,k I K F,k J T E,k E R I,k E E E,k J A G]),
  ([N I L M,N I M Q,P F G L,P L M S,P M O Q,N I L T,P F G I,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k A A R,k D F S,k M T S,k O A D,k D B J,k A A J,k A A L,k A E A,k B O A,k F T B,k I L R,k D B I,k D M I,k I L M,k I L T,k G M B,k B M T,k F E Q,k F M D,k L R O,k L R J,k K K K,k F T F,k F M R,k F Q T,k E B A,k K K J,k J L Q,k E A O,k F E L,k J L L,k L A M,k F D D,k O A E,k F B S,k I J I,k F R B,k L S D,k L T R,k I K E,k K I J,k M F O,k E R I,k F T J,k F T R,k L J T,k E E E,k M A J,k J T E,k F D F]), ([N E G J,N I M R,N Q R T,N B D G,N I L Q,N G I L,N F M O,N D F M,N D F L,P G K L,N J O Q],[k A A G,k A A I,k A A K,k A A M,k F D B,k F D O,k F R K,k F M E,k E A O,k J T F,k I L S,k J L O,k J Q R,k E E F,k F D S,k L K M,k J S T,k F R B,k E E L,k L L F]),
  ([P F I L,P L M S,P M O Q,P A B D,N I L T,P F G I,P F G L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k M T S,k O A D,k D B J,k A A J,k A A L,k A E A,k F S O,k B J I,k B O A,k F T B,k I L R,k D B I,k D M I,k I L T,k G M B,k I L E,k B M T,k F O J,k K K K,k O A F,k F T F,k E B A,k D E S,k G I F,k I J D,k I K T,k I L A,k G S I,k J L Q,k E Q K,k F M E,k F M F,k F R Q,k M E Q,k F E L,k I R M,k I L S,k D M D,k D G E,k D B O,k I L B,k I Q F,k O A G,k K K J,k F M R,k J T A,k L A L,k I S F,k J K L,k E F Q,k E A Q,k I O Q,k K Q G,k F O Q]), ([P E G J,N D F L,N E F O,N L M O,N Q R T,P L M S,P B D F,P A B D,N F I L,N A M O,N E F L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k B A B,k D B J,k K K J,k E O A,k F J T,k A A J,k F S E,k F M R,k F S R,k I Q B,k J E D,k K O E,k K T R,k L F S,k I S L,k E B F,k K O S,k E O K,k E O M,k A J I,k F O F,k I O Q,k L F L,k L F M,k F O Q,k F O A,k K O Q,k J L M,k E A Q]),
  ([P L M S,P F G I,N I L T,P A B D,P F G L,P M O Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k M T S,k O A D,k O A I,k A A J,k A A L,k A B B,k A E A,k A E D,k B G S,k F T B,k I L R,k B F J,k E O A,k F J S,k F J T,k L A A,k L I R,k D M I,k G J K,k G D E,k G M B,k A M R,k F O J,k F S M,k F S Q,k F S R,k D M D,k D F B,k M E G,k A I D,k K A G,k F J M,k B F R,k L F J,k L F O,k L F Q,k O A J,k D B O,k F O T,k E K M,k E A O,k I Q F,k D G E,k D F L,k J L O,k F D O,k F D S,k K T M,k K T O,k E I R,k E J B,k L K M,k L L F,k F R B]), ([N D F L,P D E I,N D F O,P F G I,P A B D,P B D F,N L M S,N F M O,P D E G],[k A A A,k A A E,k A A G,k A A I,k A A M,k M F D,k F Q E,k M D D,k A A L,k J L Q,k M E D,k F E L,k D F F,k E Q D,k F E R,k F M E,k F Q O,k L R Q,k L A M,k D F E,k J L L,k D I O,k F R B,k F B T,k F D F,k F R E,k L S T,k L T B,k J Q S,k F T F,k F T G,k L I G,k L I L,k L J O,k K E M,k D M Q,k M A O,k F F D,k F D G,k L I I]),
  ([N E G J,N L M O,N E F I,N L M S,P F I M,P F G I,P B D F,P A B D,N D F O,N F M O],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k M F D,k A B B,k F S Q,k B B A,k F Q B,k F R L,k M D D,k E A O,k A A L,k E B A,k G J K,k M E D,k O A L,k D F F,k L R Q,k F T B,k D F E,k D I O,k B J J,k L A D,k E O F,k F R E,k F D F,k J D L,k L S T,k G R D,k E J O,k F L T,k L A I]), ([P F G L,N I L T,P A B D,N K L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k M F D,k M I Q,k M R L,k A A J,k A A L,k M T S,k O A K,k D M I,k G J K,k I L T,k I Q K,k I Q O,k A B B,k A E A,k F L D,k M D D,k M E D,k D L T,k J D E,k A B L,k F T A,k D F F,k F J S,k L R Q,k E O S,k D F E,k F S O,k D I O,k E L T,k F K K,k F M S,k E O D,k E O F,k D I M,k J F T,k G G A,k J D L,k J D T,k F L O,k O A M,k A T A,k K K B,k K K J,k A J Q,k J E A,k F T B,k L D F,k L A I,k L D S,k L E L,k E J L,k F O G,k L S O]),
  ([N L M S,P E G I,P A B D,N F G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k M F D,k K S I,k F Q E,k F R R,k M D D,k A A L,k D L L,k M E D,k F R L,k F E R,k F J D,k F J S,k L R Q,k G J K,k G O K,k I F E,k B B F,k B F G,k D I O,k E L T,k B D F,k J K F,k K E A,k E I O,k F R E,k J F T,k B D E,k A E E,k A L G,k J D R,k E E E,k A L F,k I R A,k J D I,k D Q T,k J I A,k F J M,k K E I,k F G O,k L S T,k L T B,k J J E,k K J O,k G B I]), ([N L M O,N F G I,P A B D,P E G J,N F G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k F I T,k K S I,k B B B,k E I O,k F Q B,k F R L,k F R O,k D E J,k F G R,k A A J,k A A L,k I O G,k O A Q,k F I A,k B B I,k D M I,k I I R,k I G I,k B B J,k G M G,k G R R,k I G R,k I G Q,k E B O,k L R J,k L R O,k B D D,k A E E,k D M J,k M E Q,k E L S,k A L E,k E E E,k F R A,k F R B,k J F T,k G A S,k L S D,k G E E,k F G M,k I R A,k I B Q,k D Q T,k F J M,k J I A])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P G J K,P E G K,N F G K,N M O Q,N E L M,P E G J],[k A A B,k A A G,k A A Q,k A A R,k K M J,k I G J,k F Q Q,k M D I,k I G M,k F I Q]), ([N F G I,P E G J,N I L T,P A B D,N F G L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k A A R,k F G T,k O A R,k B B B,k B F B,k E M E,k F G F,k A A L,k B O O,k B B I,k A T A,k I Q E,k I Q O,k B S K,k B B G,k I G O,k F I K,k B G M,k B I A,k F J A,k B B R,k I G L,k F J G,k I F B,k I I O,k I G T,k F K Q,k G M I,k G R T,k E B L,k J R Q,k A E E,k E A Q,k A K S,k E A J,k E E E,k O A S,k B G F,k B S Q,k F I I,k K M K,k L R R,k E B A,k I D A,k F I B,k G J F,k I E L,k L T S,k M B F,k G A J,k G E B,k M O F]),
  ([N D E G,N J M Q,P E G J,P B F G,N D I J,N M O Q,N Q R T,N F J K,N G J K,N D L M,P D F G,P A B D,P I L S,P D E L,P G K M,P L R S,P F K M,N E I M,N E L M,P F G I,P E F G],[k A A G,k A A I,k A A K,k A A Q,k A A R,k E S R,k A I Q,k A E G,k E A Q,k E A S,k E B D,k D E K,k E A J,k E E F,k I G T,k K L T,k M M O,k A K S,k G E B,k G J F,k I E L,k G A J,k J E K,k M O F,k F I K,k I D I]), ([N M O Q,N G J K,P E G J,P A B D,N I L T,N F G L],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O A T,k B B B,k F R L,k A A J,k F M R,k A A L,k B F G,k B F L,k O A Q,k D E K,k D M I,k E O A,k F J S,k F J T,k K T R,k L A A,k L K I,k B J L,k F J R,k D L S,k G J J,k I F D,k I I Q,k D M D,k B G T,k E J E,k E M J,k E T J,k F K D,k I F B,k I I O,k J D D,k K D O,k E B M,k F J G,k J E E,k F S G,k L L O,k G S L,k E D R,k D F O,k M O R,k I B K,k M E K,k D B M,k I O L,k B I D,k I Q E,k F L E,k F O L,k F J I,k O B A,k A K G,k G S A,k J R T,k A K F,k B B T,k F I K,k I S M,k B T D,k J E K,k E E T,k G A J,k K B A]),
  ([N G J K,P E G J,N I L T,P A B D,N F G L],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k O A T,k O B B,k B B B,k F M R,k A A L,k B F G,k B F L,k O A Q,k D B R,k G J K,k I F E,k I I R,k I Q K,k I Q O,k F J S,k D D B,k I Q F,k J E D,k K E J,k K O O,k F I T,k F J Q,k F L A,k F O I,k I O I,k D J A,k E B A,k L O O,k B G K,k E M K,k E T K,k G S I,k M E G,k F I R,k F S G,k K O B,k K O D,k M R S,k B T I,k F I L,k E A Q,k I O Q,k B T B,k J K Q,k G R R,k F L F,k E A J,k K Q A]), ([P E G J,N F G L,N I L T,P A B D],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O A T,k O B D,k B B B,k A A L,k B F G,k B F L,k B B M,k B S L,k I G J,k K K O,k K K T,k O A Q,k F J S,k L K E,k B S K,k M D I,k I G S,k F K J,k B G M,k E J F,k F I Q,k J E E,k I G M,k G S I,k F J Q,k K S R,k I Q O,k F Q Q]),
  ([P F G I,N M O Q,P A B D,N F G L,N I L T,P G J K],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k B F G,k B F L,k O B E,k B S L,k F R L,k A A L,k F J S,k E Q K,k L K E,k E A O,k B S K,k D E K,k L A A,k L K I,k I F D,k M E F,k F K J,k B G M,k B Q A,k L K D,k B G T,k E M J,k E T J,k B K I,k F I R,k F Q Q,k F J G,k F S G,k B K G,k K D F,k L L O,k D F O,k M Q Q,k F J F,k A Q I,k G A J,k F T R,k M Q A]), ([P K M Q,P G L S,P A B D,N G L O,P I K O,N B D I,N F G I],[k A A D,k A A G,k A A I,k A A Q,k D D G,k I Q G,k M D I,k E F E,k F G K,k J T Q,k I B M,k F T R,k E E E]),
  ([P I L S,P E I L,N G L O,N E I K,P K M O,N J K M,N F K M,N F I K,P A B D,N F G I,P D I L,P D E G],[k A A D,k A A I,k A A M,k A A R,k G A J,k F G R,k F E L,k G R F,k M F O,k E G R,k O B G,k F B F,k F E J,k F K G,k G O G,k I E G,k I M A,k J F G,k K K E,k D Q E,k G B K,k G B O,k K M R,k A G Q,k E I M]), ([N I L S,P K M O,N E I K],[k A A A,k A A B,k A A G,k A A Q,k A A R,k L T D,k L T O,k M D I,k F E J]),
  ([N K M Q,P I L S,P G I L,P A B D,P K M O,N E G I,N J K M,N F K M,N F G K,N F I K],[k A A K,k A A R,k F K G,k E O R,k F B F,k F I Q,k F J K,k I D K,k I M A,k K K E,k E A I,k A J L,k J L A,k G S S,k F T K,k G E Q,k E I M,k J F E,k I T D,k D Q E]), ([N J K M,N E I K,N F G I,N F G K,P D E G,N I L T,P A B D,N F I L,N M O Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k F G T,k E O B,k F Q Q,k F E I,k F J S,k F E L,k A A L,k K T T,k O B J,k B J B,k I O I,k G R F,k M F O,k O B K,k I Q G,k M D I,k O B G,k F B R,k G A J,k G I K,k A Q J,k I R O,k I S I,k E D M,k E F O,k J T O,k J T R,k F B G,k F K J,k B K I,k I G A,k B K G,k E A I,k G Q O]),
  ([N D I L,N F I L,N J M Q,N M O Q,P J K M,P G I L],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A Q J,k B F J,k F R L,k E S D,k L R L,k A A L,k A Q L,k D L I,k F L E,k I I Q,k I O I,k I O G,k E B M,k A K M,k K L L,k K L M,k E A J,k E B F,k J K M,k J O R,k F B A,k F F K,k K T G]), ([N E F J,N E J K,N B D I,P E F G,N E G I,P G I L,P I L S,P A B D,N M O Q,N F I L,N F J K,N J M Q],[k A A A,k A A D,k A A G,k A A I,k A A M,k A A Q,k A A R,k M F O,k E G K,k F A Q,k D J D,k F B A,k E J R,k F J S,k A A L,k L R R,k F B B,k K T S,k A E S,k I O I,k F F K,k E D I,k J T M,k F T R,k E E E,k G E Q,k I D A,k I R D,k F D E,k D Q L,k I E L,k J I J]),
  ([N E F K,P I L S,N D G J,P G I L,N J M Q,N M O Q,N B D I,N D I J,P E F G,N E G I,P A B D,N F I L,N F J K],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k B A I,k F R L,k F J S,k E A J,k E B F,k O B O,k D L I,k J E I,k J K M,k I F B,k D Q F,k G E Q,k J R Q,k I R T,k F K Q,k E I L,k G S R]), ([P I L S,P F K M,P A B D,N D G J,P G I L,N J M Q,N M O Q,N D I J,P E F G,N F I L,N F J K,P D I L,P D E G],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k M F O,k G A J,k G R F,k F R L,k F J S,k A A L,k O B Q,k D E K,k D L I,k I I Q,k K L J,k B J L,k I O G,k E B M,k F K D,k K L L,k I D A,k A K M,k E E E,k F T R])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N F I L,N M O Q,P A B D,P G J K,N F G L,N I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k F A G,k O B E,k O B F,k B S L,k D B J,k F R L,k F J S,k A A L,k B B A,k E A O,k A S S,k F G F,k F G R,k B S K,k D B I,k D E K,k D L I,k I F D,k E B A,k I Q E,k B G M,k B J B,k B J L,k G J I,k I F B,k I O G,k F J M,k F K D,k K D G,k O B L,k I M K,k J S O,k J S Q,k K S M,k O B M,k F L E,k O B R,k F K B,k L E G,k L T J,k L T S,k E Q F,k F K Q,k F I B,k J B D,k I D A,k L M Q,k E D I,k D S B,k J O T,k G F B]), ([N E F K,N D G L,P E J M,N I L M,N F J K,N D G I],[k A A A,k A A D,k A A G,k A A K,k A A Q,k B A I,k E A J,k E B F,k J K M,k J O R,k F A Q,k I O G,k L R O]),
  ([N D G I,N K O S,N J Q R,N F J K,P L M O,P F K M,P E J M,P D E L,P G L S,P A B D],[k A A A,k A A D,k A A G,k A A I,k A A Q,k A A R,k E E E,k D E K,k G T A,k F T R,k A K M,k O B T,k B A K,k K L L,k I O F,k I O G,k K R D,k L R O,k F K S,k F K K,k M D R]), ([N F J K,P D E L,P G L S,N J Q R,P F J M,N M O Q,P G I M,P G I L,P E J M,P D E G,P A B D,N I L S],[k A A A,k A A B,k A A E,k A A M,k A A R,k B K K,k L T D,k F R L,k F K J,k L T F,k O D A,k A Q L,k I D A,k I D L,k L R R,k B L B,k F A Q,k F K K,k F K S,k K L K,k M D L,k G R S]),
  ([P D G I,P F J K,N M O Q,N F G L,P G K M,P G I M,P G I L],[k A A E,k A A M,k A A R,k A Q L,k F R L,k I D A,k I D L,k K S M,k F Q Q,k D D J,k I D K,k E R T,k A Q G]), ([P K Q R,P Q R T,P D E F,P I K O,P L M O,P G L M,N E F I,N K M O,P E F G,N I L S],[k A A G,k A A R,k M D M,k L T R,k I O F,k L R B,k F A B,k M D R,k G Q E,k L E M]),
  ([P F I K,P K O S,P D F G,N F I J,P I K O,P A B D],[k I A I,k L E M,k E D E,k F S K]), ([P F G S,P Q R T,N E F I,N I M O,N D G M,P L M O,P G L M,N F I J,P E F G,P D E F,P A B D,P D F G],[k A A Q,k G Q E,k F S K,k L R B,k L R F,k E D E,k M A I,k K E R,k F A L]),
  ([N G S T,P D F I,N D G O,N E F I,P Q R T,N I M O,P L M O,P G L M],[k A A M,k L R B,k A A L,k M A I,k L R G,k F A L,k K E T]), ([P Q R T,N I M O,P A B D,P B D G,N D G O,N E F I,P L M O,P G L M,N F I J,N D G M,P E F G,P D E F,P D F G,P K Q S,N E I K,N I L S],[k A A G,k A A M,k A A Q,k A A R,k O D G,k O B J,k F E L,k A A L,k I O G,k G I Q,k I O F,k L F E,k O D E,k L T T,k E Q B,k F E M,k F A K,k J A M,k D E G,k E D E,k D E F,k O D I,k G A F,k K J B,k K J D,k M A O,k F A L]),
  ([P B D F,N L M Q,P L M O,P A B D,N A G L,P D F G],[k A A R,k J A M,k F S K,k E Q B,k L F E]), ([P D E L,P G L S,P E F G,P D F G,N I L S,P O Q T,N F G L,P F I L,N M O Q,P D E I,P A B D,P G K M,P G I M,P G I L,N J Q R,P F J M,P E J M,P D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k O D B,k D B J,k K S I,k F R L,k A A J,k I M G,k O D D,k D B I,k D E K,k D L L,k E E E,k D A L,k F T R,k D B F,k G A A,k A K M,k J M G,k G A D,k K K M,k O B J,k E A I,k F Q Q,k J M B,k K S M,k F A J,k G I Q,k I O E,k I O F,k I O G,k D M Q,k L R O,k O D K,k F R D,k E D E,k I A O,k J M K,k O D J,k F A B,k F R B,k L S L]),
  ([N D E L,N I L Q,P D E I],[k A A I,k A A K,k A K R,k E B M,k K A I,k B D S]), ([N I L S,N F G I,P A B D,P G K L,N M O Q,N K L T,P D E I,N F G L,P F I L,P D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k F G S,k B G M,k K S I,k L T D,k E M E,k E T A,k F G F,k F G I,k F R L,k A A J,k L T S,k M D I,k L T J,k L T M,k D E K,k D L L,k F I B,k F I Q,k F F K,k F K Q,k F R I,k D E L,k O D M,k O D L,k D A M,k L E E,k L M Q,k L O D,k B I A,k F J A,k E Q F,k F E T,k L R R,k F Q Q,k F J G,k G J I,k I F B,k J O Q,k K S M,k L O G,k J B D,k B L B,k F K K,k E D E,k F K S,k L S L,k M G A]),
  ([N E F I,P D F I,P Q R T,N D G O,N G S T,P L M O,P G L M,N I M Q],[k A A R,k O D I,k F A J,k I A O]), ([P Q R T,P F I L,P I L S,P L M O,P A B D,P G O S,P D F G,P A E G,N I L T,N K L T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A Q,k A A R,k D F O,k O A O,k D B J,k D E K,k M B F,k M D T,k M E K,k K S I,k O B E,k I O S,k E S B,k F E Q,k F J A,k L R O,k B B A,k E S K,k G G E,k G I Q,k I D L,k E B A,k J A O,k O D K,k A Q I,k G E B,k K I R,k E F Q,k E D E,k E E E,k G A D,k G A F,k L R B,k O D Q,k G Q I,k D R G,k K K M,k F K G,k F K K,k I E O,k M D M])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P G L M,P D G S,P A B D,P I J Q,N Q R T,N E L M,P E F J,P D I L,P L M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k D A J,k B T L,k A A J,k I O G,k I D L,k I G O,k I O D,k I O E,k K R D,k A Q I,k K K M,k F K S,k E E E,k F K G,k L S F,k G A F,k I O L,k L R E,k F S D]), ([P E G L,N B D I,N Q R T,N M O Q,N F G I,P I L S,P E F J,P E F K,P E I L,N L S T,N D L M,N B E F,P A B D,P B E G,P D E L],[k A A D,k A A I,k A A R,k E S R,k A K M,k F G R,k G T A,k M F O,k F T R,k G B K,k E E E,k A B M,k M G L]),
  ([P E F I,N F G I,P A B D,N Q R T,P I L S,P F I L,N M O Q,N L S T,P B E G,N F G L,P D E I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B A D,k B J S,k G L S,k G Q I,k B F K,k A J B,k D B J,k F G F,k F G I,k F R L,k A A J,k B A A,k B J R,k E A I,k E A J,k E A K,k G M E,k A M S,k K J A,k B I O,k D B I,k I Q E,k A K T,k I G F,k A K B,k A M Q,k B K G,k G T A,k G A J,k B L S,k O D S,k F J A,k I F B,k O D T,k K K L,k K K M,k K L K,k K L L,k F J M,k F K J,k B L F,k F K R,k B M F,k F L E,k I O O,k F K S,k D K K,k I O L,k L S F,k G S F,k F K G,k M G K,k O B I,k M D Q,k E E E,k L R E,k G A F]), ([P K M O,N G L M,N D G L,N E F I,P A B D,N F G I,N F G L,P I L S,N E G I,N F G K,N Q R T,P I K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k E M J,k E T J,k D D J,k K S I,k F B O,k D D G,k F A F,k L R L,k E A G,k A A J,k F S E,k D K L,k D S Q,k I Q E,k B J A,k D K K,k D I A,k J M E,k O D F,k F R B,k F A A,k F A B,k I Q G,k L S G,k F B F,k F Q R,k K T E,k K T I,k L F B,k I M I,k F S K,k G F Q,k F A K,k E D E,k L R E,k I A O,k I A S,k F A J,k M A M]),
  ([N G L M,N E F K,N M O Q,P A B D,P F J M,N D G I,N F G L,N E F I,N F G I,P I L S,N E G I,N F G K,N Q R T,P I K O],[k A A D,k A A I,k A A R,k F O S,k E M J,k E E E,k E Q K,k D E K,k M F O,k F T R,k J O T,k O E B,k F Q Q,k K S M,k E D I,k O B T,k F S K,k F F K,k L F A]), ([N D G I,N E F I,N Q R T,P A B D,N M O Q,P F J M,N F G L,N F G I,P I L S,N E G I,N F G K,P F K L,P D E I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k A J F,k D B J,k K S I,k E E E,k E M E,k F R L,k E Q K,k A A J,k D B I,k D E K,k M F O,k F T R,k J M E,k J M G,k F E L,k O E D,k B Q O,k G I Q,k I O E,k I O G,k I M G,k L R O,k O D K,k F A J,k F R B,k E D E,k I A O,k J M K,k L S L,k F A B]),
  ([N K M O,N E F I,N B D I,N M O Q,P D F I,N A B E,P F J M,N A D F,N E F J,N F G L,N G L M],[k A A A,k A A G,k A A Q,k A A R,k F Q F,k F Q Q,k K S L,k K S M,k A T S,k D R T,k F A Q,k B A I,k I B B,k L R R,k D Q L,k F F K,k I A O,k J I J,k F A J,k I E L]), ([P K M Q,P D F I,N E F I],[k A A A,k A A B,k A A G,k A A Q,k D B J,k I Q G,k M D I,k D B I,k F A A,k I A F]),
  ([N M O Q,P G J K,N I L T,N K L T,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k M R L,k B S L,k D B J,k F R L,k A A J,k K S I,k O B E,k O B F,k O B S,k B S K,k D B I,k B B A,k E A O,k E M E,k E T A,k F G F,k F G R,k B G M,k B J A,k E B A,k I Q E,k O D O,k B R F,k D F G,k D F O,k G R F,k B S E,k D T B,k E G R,k O D R,k O E A,k A T K,k D S Q,k E G I,k F B A,k O E E,k A L I,k A Q L,k G E Q,k G E G,k O E G,k A Q J,k I D L,k I R D,k F I Q,k G A J,k O E F,k I D K,k I M K,k A Q G,k I T E,k D I A,k E F F,k F B F,k F R B,k K T I,k L S G,k I D S]), ([P D G I,N Q R T,N L M O,P B E F,P A B D,P F I L,P D F I,N E I J,N F G L,P F J K,P G I M],[k A A D,k A A E,k A A G,k A A K,k A A M,k A A R,k B F G,k B F K,k F I T,k A Q M,k D J J,k F Q B,k F R L,k A A J,k F S E,k E T A,k A Q L,k A R G,k D J Q,k D M I,k I F E,k F R S,k I D O,k I D T,k L A S,k F R B,k M D D,k G A S,k G E T,k I A K,k J G K,k I R D,k L S D,k D Q K,k F A B,k J G R,k K E G,k F E L]),
  ([P K Q R,N G S T,N I M R,N G M O,P D F I,P G L M,N E F I,P A B D,P B D G,N L M O,P G L S],[k A A A,k A A E,k A A G,k A A I,k A A M,k F T Q,k F Q B,k M D D,k F A F,k J M K,k D A L,k I A K,k F A B,k G A A,k L R J,k L S D,k K A B,k F Q T,k L R D,k F A K,k M A J]), ([P J K Q,P F J K,N F G L],[k A A A,k A A G,k A A I,k A A M,k L R Q,k D I I,k A A L,k K T F,k I O I]),
  ([N Q R T,P F J K,N E F I,N L M O,N I M R,N G M O,P D F I,N E I J,N F G L,P A B D,P G I M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A J D,k F I T,k O E L,k I A E,k F Q B,k F A F,k F R B,k E G I,k M D D,k O E J,k D A M,k I A K,k D S B,k E E E,k F E O,k G E T,k O E K,k J M K,k G A F,k F A B,k K I R,k L T R]), ([P K Q R,P M S T,N E F I,P G L M,P D F I,N I L T,P Q R T],[k A A A,k A A B,k A A E,k A A G,k M B B,k D B J,k M D D,k F A B,k D B I,k I D Q,k J M K]),
  ([N I K Q,P G I O,P E F G,P B E F,N A M O,P A B D,N E I J,P D F I,N E F I,P G L M,P M S T,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A M,k A J D,k D E E,k F E M,k F M A,k D B J,k A A L,k D E B,k D B I,k F A L,k J M G,k F T Q,k I D Q,k E E E,k M E D,k G E O,k K G D,k I R D,k J D I,k D Q K,k J G R]), ([P D G L,P E I L,N E I J,P I L M,P E F G,P B E F,P A B D,P M S T,P G L O,P L O S],[k G F A,k K J S,k I R D,k G B I,k D Q K,k J J B])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N L M S,P Q R T,N E F I,P F I O,P D F I,P A B D,P M S T,P D G M,N A M O,P B J K,P A J K,N E I J,N F G L,P I K R,P K R S],[k A A B,k A A D,k A A G,k A A I,k A A M,k I A J,k L S T,k B J O,k L T B,k A A L,k E G J,k B F G,k M E D,k E T A,k F E R,k F J D,k D A T,k O E R,k D A S,k I T L,k J G G,k G F D,k A F R,k G A B,k G A D,k L O L,k G B I,k L Q R,k K E T,k K J Q,k F A L,k M A O]), ([P F J K,P D F I,N E F I,P A B D,N F G L,N I L T,P M O Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k M F D,k A J D,k O E L,k F A G,k I A E,k A A J,k A A L,k G S B,k B F G,k E G I,k E T T,k D M I,k G J K,k I F E,k I O J,k I Q K,k I Q O,k A S Q,k E T A,k F A I,k F I A,k F I T,k I A Q,k O E M,k M A T,k M B G,k M E Q,k D I L,k F A K,k F D F,k O E O,k F R E,k K A B,k E A E,k E L T,k O E Q,k D D R,k K E G,k F A D,k O E S,k I D Q,k L Q Q,k J G G,k G A B]),
  ([P D F I,N E F I,P A B D,N F G L,N I L T,P M O Q],[k A A A,k A A B,k A A G,k A A I,k A A M,k F A G,k O E T,k I A E,k A A L,k F K J,k A T M,k I Q O,k F A Q,k L R J,k L R Q,k I A K,k M E D]), ([N L M S,N F G M,P B D G,P B D F,P A B D,P D E I,P F I M,P I K R],[k A A A,k A A E,k A A G,k A A I,k A A M,k M F D,k M D D,k A A L,k M E D,k F E R,k L R Q,k D I O,k F R E,k L S T,k L T B,k B J J,k J Q T,k F T B,k G A A,k E Q D,k L E F]),
  ([P M S T,P B D F,P A B D,N F G T,P L M S,P G L M],[k A A G,k A A Q,k L J F,k G I S,k I O G,k J A M,k E Q B]), ([N E F I,P M O Q,P A B D,N F G L,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k A A R,k F A G,k O B E,k O F A,k D B J,k K S I,k A A J,k A A L,k B F G,k B B A,k D B I,k E D E,k D M I,k I O J,k I Q K,k I Q O,k A L K,k E M E,k E B A,k E O D,k F I T,k E E E,k F S J,k F S K,k F S L,k I O G,k F T Q,k J M G,k F E L,k K T J,k E M S,k E M T,k O F B,k L E O,k O F D,k L R O,k M E Q,k F R B,k L S D,k G I R,k L F F,k J A M,k E Q A]),
  ([N I L M,P K Q R,N D M O,P A B D,P E F I,N E G L,N F G L,N L M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k F E A,k F E O,k F J Q,k L R J,k F Q B,k B B F,k F K J,k K K L,k K K M,k F J M,k E A I,k G Q I,k J M B,k L T R,k F T Q,k F B S,k E E E,k K E I]), ([P D G L,P I L M,N F G K,P L M S,P E F G,P A B D,P K Q R,P D E G,P G J K,N I M T,P G L M],[k A A D,k A A E,k A A I,k A A K,k A A M,k A A R,k D E Q,k A R J,k F T Q,k G E T,k A A J,k F I R,k D E O,k A R G,k E E E,k D M I,k G A S,k I B S,k I D O,k F D A,k F G R,k L K E,k F R Q,k G R I,k F K J,k D G E,k L L F,k D S E,k K A T,k A G E,k G F F,k J E G,k M S D]),
  ([P F G I,N D F K,P K Q R,N F G Q,P D E F,P E F G,P A B D,P D F G],[k A A G,k G O M,k F S G,k L M K,k E D O,k B G R]), ([P D E F,P K Q R,N I M T,P A B D,P D F I,P I L M,P L M S,N F G Q,P E F G,P D F G,N D G L,P F K L,P E F I],[k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k D E Q,k I A K,k J M E,k A A J,k A A L,k D E O,k F J S,k F B G,k D M I,k G Q K,k I O I,k J T O,k O F I,k F G R,k G I L,k I M D,k I R O,k F R Q,k E D O,k D G E,k L D L]),
  ([N J K Q,N Q R T,P L M S,P G J K,P E F I,P A B D,N F G L,N I L T,N D M O,N L M O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k F R B,k O B E,k F I T,k D G L,k F L A,k F S E,k B B A,k E A O,k F R G,k B G K,k E B A,k G R R,k A J B,k O F F,k D E S,k G S I,k B D T,k F E R,k B D S,k I O I,k E B M,k D T O,k E M K,k E T K,k G T E,k O F G,k B D G,k F E E,k G I D,k O F J,k E A I,k K K M,k F K J,k J T R,k L K E,k E F Q,k G I L,k I S I]), ([N Q R T,P L M S,P A B D,N G M O,P G J K,N F G L,P E F I,N I L T,N D M O,N L M O],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k O B E,k F I T,k O F K,k F S E,k B B A,k E A O,k I O G,k D I I,k I M Q,k L R Q,k O E L,k E B A,k G R R,k L R O,k B S R,k L K E,k F L F,k I O I,k A J B,k I O A,k G I L,k I B S,k B M J,k I R O,k D S B,k K M M,k E D I,k G E T,k E A J,k J T M,k J K M,k F B B]),
  ([P L M S,P M O Q,N I L T,P A B D,P G J K,N F G L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k O B E,k O F E,k A A L,k B B A,k E A O,k I F E,k I O J,k I Q O,k E B A,k F I T,k O F L,k G R R,k M E Q,k G I S,k I D Q,k M B D,k F E O,k F J Q,k L R J,k J A Q,k J M B,k F K J,k D R G,k K K M]), ([P G J K,N I L T,P A B D,N K L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k M F D,k O A O,k O E I,k D B J,k A A L,k O B E,k O F E,k O F M,k D B I,k I F E,k E A O,k F J B,k M D D,k M E D,k O A Q,k F J D,k F J S,k L R Q,k K E A,k D I O,k F K K,k K K L,k F R E,k K K M,k F J M,k E A I,k G Q G,k J M B,k L S T,k F T Q,k F B T,k E E E,k K E I]),
  ([P B D G,P G I L,P D E J,P I M O,P A B D,P E J M,P D G L],[k A A R,k F T K,k F T R,k J O M,k L M Q]), ([N F G I,P E J M,P A B D,P D I L,N E J K,P E F G,P B E F,P G J O,N A L O,P I M O,N G J K,P D G L],[k A A D,k A A G,k A A I,k A A K,k A A Q,k A A R,k G L J,k D E J,k F G R,k E B F,k I I K,k A D T,k O F Q,k F I K,k E E E,k E E F,k I D A,k J B M,k F I B,k I R D,k I E L,k L T S,k D Q L,k G A J,k J I J])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N E F J,P D G L,N I L T,N G J K,P A B D,N I L M,N F G L],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O B D,k F M R,k A A L,k B B O,k F D I,k F D J,k D B R,k L R J,k B B L,k D B M,k L R Q,k O E L,k I Q F,k I D L,k I Q O,k E B F,k I Q E,k G J J,k I D R,k E G K,k F D O,k E T J,k L R R,k F B A,k K T G,k F F K,k J Q I,k O F R,k J E G,k M I S,k G A J]), ([P E F J,N M O Q,P G J M,P I J M,N G J K,P D E F,N D L M],[k A A D,k A A I,k A A R,k J R Q,k J K M,k F K Q,k I D I,k L K F,k L T J,k D S D,k G E Q]),
  ([N I L M,P D E F,N I L T,N G J K,P A B D,N F G L],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k O B D,k F M R,k A A L,k B B O,k F D I,k F D J,k L R J,k B B L,k D B M,k L R O,k L R Q,k I Q O,k E B F,k I Q E,k I F B,k I O G,k I O I,k F D M,k O F T,k F B A,k O F S,k K T G,k J O R,k F F K]), ([P B D F,P I L M,P L M S,P A B D,P D F I,P D F G],[k A A I,k I R O,k F S G,k G I L,k F G R]),
  ([N D G L,N L M O,P L M S,P G J L,P A B D,P D E F,N J O Q,N G L O,P D F J],[k A A D,k E E Q,k J T M,k F B B,k J K M,k J M D,k F T L,k F K M,k L M I]), ([P D E F,N G J K,P A B D,N F G L,N I L T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k O B D,k O G A,k F M R,k A A L,k B B A,k E G S,k F D J,k D E I,k D E K,k D F D,k D B R,k E B A,k I O Q,k L R Q,k O E L,k L R R,k F I T,k D D B,k I Q F,k I F D,k I O I,k M E D,k M E G,k O F E,k F D L,k F D O,k E M K,k E T K,k F L F,k A J B,k B M J,k O G B,k K D D,k E D I,k O G D,k A R J,k F T Q,k A R G,k E E E,k E E F,k G A S,k I B S,k K A S,k F D A,k F G R,k A G E,k G F F,k J E G,k I R J,k D Q F]),
  ([P I L M,N I L Q,P E F K,N K Q R,P L O Q,P D E I,N I L T],[k A A G,k A A M,k D F D,k A A L,k M E D,k M E G,k G S I,k F L F,k K Q F]), ([N G I L,N E G M,P L O Q,P E F K,N K Q R,N I L T,N I L R,P G M O],[k A A M,k A A Q,k A A R,k A A L,k L L E,k L L O,k K Q B,k D F O,k F L F,k M E L]),
  ([P F K Q,P I M O,P D E J,N G J K,P A B D,P G I L,P D G L,P E F K,N E G M,N J M Q],[k A A G,k A A Q,k K Q B,k K Q O,k I E B,k B B Q,k O F Q,k A R B,k E E F]), ([P D G L,N I L T,N G J K,P A B D,N F G L],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k A M D,k O B D,k O G E,k F M R,k A A L,k B B A,k B B O,k D T D,k F D I,k F D J,k F D K,k E A J,k E B A,k B B L,k D B M,k I O L,k I O Q,k L R Q,k L S E,k E B F,k I Q E,k I B J,k M E F,k D M D,k I D T,k F J E,k D F L,k O G F,k L R J,k L R O,k B M Q,k I Q O,k B G T,k F L E,k F S B,k L R R,k F J G,k K L S,k M B E,k G G J,k G S J,k D M Q,k O G G,k O G I,k F L F,k F L G,k M E K,k L T G,k D F O]),
  ([N I L T,N K L T,P A B D],[k A A A,k A A G,k A A I,k A A K,k A A M,k M F D,k O A O,k O F O,k A A L,k O B E,k F M R,k O G E,k O G J,k B B O,k F D J,k F D K,k D B R,k E A J,k B B L,k I O Q,k L R Q,k I Q F,k E B F,k I O I,k J T K,k K Q Q,k B M L,k F L F,k F L I,k M E L,k L T I,k D F O]), ([N I L M,N J M O,P E F J,N E I L,P J K O],[k A A G,k A A M,k F E O,k K L R,k A A L,k F K Q,k I Q O]),
  ([P G I L,P Q R T,P J K Q,P E F J,P J K O,N J M Q,P A B D,P B D G,P I L S],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k F T K,k M F O,k L R Q,k A E G,k A A L,k F T R,k J K O,k I O I,k M E D,k M E L,k B B A,k D E O,k G I M,k L Q S,k E B A,k I S I,k G A F,k G S K,k E F T,k K I S,k J T S,k O G L,k D E I,k I M E,k F E T,k M E Q]), ([N K Q R,N G J K,N D G L,P A B D,P E F K,N F K Q],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k M F D,k F M S,k B M L,k F L F,k B O M,k F M R,k A A L,k D K M,k B K S,k L R Q,k F L I,k F L S,k B L A,k G J J,k I I Q,k I O I,k M E D,k M E L,k D B K,k B A K,k J D D,k K O L,k E E Q,k I Q E,k E B A,k I S M,k E Q S,k E R B,k L T I,k M A A,k G S K,k O G M,k A Q K,k E Q K,k L K F,k E F I,k F T M,k O G L,k G A L,k D E I,k D E K,k E S F,k E R I,k M E Q,k L Q G]),
  ([N G J K,P E F K,N D G L,P A B D,N F K Q],[k A A A,k A A B,k A A G,k A A I,k A A M,k O G O,k F M R,k A A L,k I O Q,k D B R,k B S T,k D G L,k E Q R,k D D B,k B T B,k A Q R,k E E R,k E S L,k I S M,k G J J,k J D D]), ([N J K Q,P I L M,P A B D,P B D G,P G I L,P J K O,N F J K],[k A A D,k A A E,k A A G,k A A I,k A A M,k F K K,k D E K,k A A L,k M D D,k F R L,k G I L,k L O K,k I O J,k I S I,k G A A,k E F Q,k K A F])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P I L M,P J K O,P A B D,N F K Q,N D G L,P E F K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k O G Q,k D B J,k D E K,k A A L,k L K E,k D D A,k F L A,k F R L,k A Q L,k I Q E,k J M E,k I I R,k E E E,k E A I,k K O M,k O G R,k I M Q,k L R Q,k F L F,k M E D,k O G M,k D E Q]), ([P J K Q,N M O Q,N D G L,N F K Q,N I L M,N J M Q],[k A A A,k A A G,k A A Q,k A A R,k D I A,k L R O,k I O Q,k I O L,k I O G,k E O T,k F L E,k J Q A]),
  ([N K Q R,P E F I,N D G L,P J K O,N J K Q],[k A A B,k A A I,k A A K,k E L T,k F K K,k J F T,k K T R,k A K M,k J M B,k K K M,k E A I]), ([P F J K,P E F I,N D G L,N E G L,P J K O],[k A A B,k A A I,k A A K,k K K M,k K T R,k E A I,k J M B]),
  ([P F I L,P K Q R,P L M O,N F J K,N F G L,P A B D,P B D G,N K L T,P E F I,N F G I,P D E I,P G K L,P E F L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k A A R,k B F K,k A B F,k O G K,k A J B,k B A A,k I F Q,k I O Q,k A E E,k A E G,k A A L,k G D J,k L I O,k A M S,k D T Q,k I Q O,k A I L,k F T S,k A M Q,k A D S,k O D O,k A I K,k G A K,k G I G,k K I R,k A F S,k O E A,k G A F,k E F Q,k M D T,k M E K,k F K G,k E R J,k I E O,k L R B,k M D M]), ([P J K O,P E F K,N D G L,N K L T,N F K Q,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O G K,k O G Q,k O G S,k D B R,k D B J,k L R K,k A A J,k A A L,k L K E,k L R J,k D B Q,k D B I,k D J Q,k L K J,k I M O,k A Q L,k I Q O,k B L Q,k D J S,k D S B,k E E E,k E Q G,k A B D,k A E E,k A E G,k I Q E,k G D J,k G M F,k J M F,k O G T,k B B A,k A T D,k E B A,k I F J,k J M G,k A T Q,k O I A,k D K A,k I M F,k O D M,k A K M,k O I B,k B A K,k E O K,k J E O,k J E M,k E G O,k E D O,k A T I,k O I D,k F J R,k F J S,k I O G,k G J J,k I O I,k J Q A,k J T R,k F L E,k E F Q,k I M K,k I S I,k E S G,k J D B,k I Q G,k E K Q]),
  ([P E F K,N F K Q,N K L T,N D G L,P A B D],[k A A B,k A A K,k A A M,k O I E,k E L S,k F K J,k J F T,k B K I,k A K M,k B K G,k K K M,k J M E,k E A I]), ([N M O Q,N G L O,P D J K,N D G L,N K M O],[k A A E,k F Q Q,k F R L,k J Q B,k D A J]),
  ([N F I L,P D J K,P A B D,N D G L,N E F K,P F J K,N F K Q],[k A A B,k A A E,k A A G,k A A I,k A A M,k A A Q,k F B I,k J L G,k E J R,k F J S,k K T R,k F B G,k A A L,k M D D,k F M R,k G J J,k I O I,k J T O,k D S A,k E D O,k A A T,k A E S,k F S R,k F S S,k J B S,k L F K,k L J G,k M D I,k O F O,k E K I,k G A K,k K T T,k O I G,k I Q O,k E R I,k E S A,k L F J,k O G B,k E M K]), ([P I L M,P B D F,P A B D,P L M S,P B D G,P F I L],[k A A D,k A A I,k G I F,k L E O,k I R M,k F S K,k E Q K,k E M E,k I J D]),
  ([P M O Q,P D J K,P A B D,P K Q R,P I L T,P B D G,P F I L,N F K Q,P I K O,P F K O,N E G L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A R,k B K A,k K K Q,k M D D,k A A J,k A A L,k B J T,k E B A,k D M I,k I O J,k I Q O,k F E A,k D A M,k D A L,k G A A,k K A D,k K A E,k E D O,k F T E,k O I J,k E Q A,k E S A,k F E O,k G A K,k E F F,k L S D,k I K E,k L F F,k J L D,k F S K]), ([N D F G,P G J K,P A B D,N D G L,N M O Q,N E G K,P D E G,P F I L,N E I K,P D J K,P I L T,P B D G,P D E K,P E K L],[k A A D,k A A E,k A A I,k A A M,k A A R,k A M A,k A L B,k J L E,k E M E,k F R L,k F E L,k A M S,k D E K,k I K D,k J O S,k F F T,k D K L,k O B J,k D K K,k B J S,k I J B,k B J R,k M Q Q,k M Q R,k A Q K,k M R B]),
  ([P K M O,P D F G,P A B D,N F K Q,N E F K,N E F I,N F I J,P I K O],[k A A G,k A A Q,k A A R,k D K L,k D K K,k O D F,k F A A,k I Q G,k F B F,k I B D,k L F B,k E D O,k F S K]), ([N J K O,P F J K,N K L T,N D G L,N F K Q,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O G K,k O I F,k D B J,k D G K,k J M L,k E A D,k E L S,k E S I,k F F G,k F M R,k B A S,k D S T,k F B E,k F B G,k F B I,k D B I,k I T L,k J F T,k J G G,k G A M,k O I I,k B E D,k J M I,k B S L,k B A R,k M D E,k A K L,k A K M,k A F B,k G F T,k B E B,k E B G,k B S K,k E B K,k K K Q,k B D A,k I I K,k E B A,k E K D,k J M G,k F E L,k O I K,k F R L,k O I L,k D E K,k G T A,k A D A,k A L Q,k J M J,k B D B,k B F A,k F E D,k O I M,k D B G,k G I B,k F F T,k F Q Q,k O I G,k D B F,k J O S,k J Q J,k K L B,k K L E,k K M A,k G G S,k G A D,k G I Q,k I O G,k A Q I,k A S L,k A S R,k I L E,k O D K,k O D O,k E D E,k K I R,k O E E,k G A F,k O D Q]),
  ([N K M O,N M O Q,P K Q R,P D E I,N E F I,P A B D,P F K L,P F I L,N K L T,P D E G,N D G L,P D E K,P F J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A Q,k A A R,k F F T,k F L E,k F O L,k F R L,k B E L,k J O S,k B K J,k B T M,k D E K,k G I Q,k G R Q,k I K D,k I O G,k L K I,k L O M,k B Q S,k B F G,k B G K,k J L E,k K S I,k F E Q,k A Q L,k B B I,k I M G,k O D O,k O D K,k E E E,k K I R,k O E E,k E D E,k G A D,k G A F,k O D Q]), ([N M O Q,P F J K,N D G L,N F K Q,P A B D,N K L T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A R,k O G K,k O I F,k O I O,k D B J,k L D I,k F R L,k B A S,k D S T,k E A J,k F B E,k F B I,k D B R,k K T R,k D B I,k B L Q,k B A R,k M J F,k D B Q,k G F T,k E B K,k E B L,k A K L,k A K M,k K K Q,k E B A,k J M G,k O I Q,k D K L,k O B J,k D K K,k I K O,k L G O,k O I M,k A M A,k E M E,k A M S,k E D T,k B F G,k M R I,k I K D,k L K E,k M R G,k I J F])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P F J K,N F K Q,N D G L,P A B D,N K L T],[k A A A,k A A E,k A A G,k A A I,k A A M,k O I F,k O I O,k O I R,k A A L,k F B I,k K T R,k I L T,k I Q O,k I L G,k M D D,k L A Q,k L R J,k G I F,k I A K,k L I K,k I S F,k E D E,k E F Q,k F T F,k J T J]), ([N F K Q,N D G L,P A B D,N K L T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k O G K,k O I F,k O I S,k J M M,k A A L,k E A J,k E G M,k F B G,k F B I,k F K J,k I O Q,k D B R,k E O K,k F A Q,k D D B,k J E I,k J M D,k G A K,k F K O,k K A Q,k G J J,k E D O,k J D D,k I S L]),
  ([N F I L,N L M O,N F J K,P A B D,N D G L,P F K O,N A I J,P D E I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k F J Q,k E R I,k D B J,k E O A,k F J S,k F J T,k A A J,k F K J,k A A L,k I Q B,k D B R,k I O I,k M E D,k I Q F,k E E Q,k G S I,k I S M,k K O A,k E R A,k E A J,k O G D,k E D I,k F S R,k O G B,k L F J,k E M K]), ([N L M S,N F J K],[k A A A,k A A E,k A A G,k A A I,k A A M,k M D D,k A A L,k F K K,k M E D,k L R Q]),
  ([N J K Q,N F J K,P F K Q],[k B L B,k B K T]), ([P D F J,P J K O,N D G L,P D E F,P I J M,P G J M,N D L O,P L M S,P A B D,P G J L,N G L O],[k A A A,k A A D,k A A G,k A A I,k A A M,k J T M,k D B R,k A A L,k I Q F,k F B B,k O G D,k J K M,k A S K,k I Q O,k A Q L,k O F T,k L K E]),
  ([P L M O,N J M O,N F J K,N D G I,N D G L,N E F K],[k A A G,k A A I,k A A M,k D E K,k A A L,k O B T,k I Q O,k F F K]), ([P D F G,N D G I,P A B D,N D G L,P F K O,N A I J,P D E I,N F J K,N E F K,N G L O,P F J M,P B D F,P A D F,P G L T],[k A A A,k A A M,k O J B,k F S I,k F S K,k F K J,k K T G,k O J F,k L R J,k O J A,k L E O]),
  ([P G J K,N F J K,N D G L,N E F K,N J M Q,P A B D,P B D F,P I L T,P F K O,N A I J,P D E I,N G L O,P F J M,P A D F,N F L O],[k A A A,k A A D,k A A I,k A A M,k B G E,k O J B,k F K J,k B G G,k L K E,k A Q L,k B R I,k B R G,k O J G,k A M A,k E M E,k G G M,k I J D,k I S E,k L R J,k E F T,k O J F,k J T B]), ([P J M O,N G J K,P A B D,P B D F,P G J M,P F J M],[k A A R,k I J S,k L F A,k E M F,k F S K]),
  ([N D F G,N J M O,P J K M,P A B D,P J K Q,P J K O,P L M S,P B D F,N G J K,N D G L],[k A A A,k A A G,k A A I,k A A K,k A A M,k E M F,k A M A,k D B R,k L R Q,k A A L,k G J J,k I I Q,k I L S,k I O I,k I Q F,k J D D,k E B M,k E E Q,k A J Q,k I S M,k K M L,k E R D,k E B F,k K T M,k O I J,k L R J,k B M Q,k I Q O,k J O I,k F F K]), ([N F J K,N D G L,P A B D,P I L T,P F K Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k O J B,k O J D,k B I K,k D B J,k B M J,k F K J,k A A L,k I O Q,k L R Q,k D K M,k G J J,k I F D,k I I Q,k I L S,k I O I,k I Q A,k F J L,k F K I,k J D D,k E B M,k K O L,k E E Q,k D B K,k A K M,k E B A,k I S M,k I Q E,k K M M,k E R A,k E R B,k E A J,k O J E,k D R T,k E D I,k E O O,k O J I,k O J J,k O J K,k F S G,k F G R,k A Q L,k B R I,k O J G,k B R G]),
  ([P L M O,N F G L,P B D F,P F J K,P A B D,P D J K,N K M O,N F G S],[k A A G,k A A M,k A A R,k A A L,k L F E,k I Q O,k F Q Q,k J O L,k K S M,k J A M,k G I Q]), ([P D F G,P B D F,P A B D,P L M S,N D G L,P F J K,P F K Q],[k A A B,k A A G,k A A M,k A A Q,k A A R,k F S I,k F S K,k F S L,k B K I,k A A L,k O E L,k L F D,k L F G,k L E T,k E S J,k F R B,k B M E,k L F B,k O J M,k E R I,k F R F,k O F D,k M E Q]),
  ([P D J K,N J K Q,P L M S,P A B D,P B D F,N L M O,N D G L,N D F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k E R I,k A M A,k D G L,k J L F,k E M E,k F Q B,k F R L,k A E A,k A A J,k A A L,k E Q A,k I K F,k L F J,k L I J,k O A K,k D M I,k I L T,k G M B,k M E Q,k F S R,k F T F,k I K E,k K K K,k F R B,k F R G,k E O A,k E B A,k I K I,k J L Q,k E E R,k F E L,k O I J,k J T I,k E S A,k L S D,k G A K,k E F F]), ([N J K Q,N L M O,P A B D,P L M S,P F J K,P B D F,N D G L,N D F G],[k A A A,k A A E,k A A G,k A A I,k A A M,k O J Q,k F R L,k A A L,k E F Q,k E S I,k I L T,k K T R,k L R J,k L A Q,k G I F,k I S F])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N L M O,P B D F,P A B D,P L M S,N D G L,P F J K,N D F G],[k A A A,k A A G,k A A I,k A A M,k A A Q,k E R I,k O J R,k A A L,k I O G,k D I I,k L R Q,k L R O,k K T R,k I O I,k O I J,k E E Q]), ([P J K Q,N D F L,N M O Q,P D J M,N E F L,P A B D,N I L M,N J M Q],[k A A A,k D I A,k L R O,k M Q T]),
  ([P J K O,P L M O,N D G L,N D F L,N E F L,P A B D,P F G I,N J M O,P F J K],[k A A G,k A A I,k A A M,k A A R,k D G R,k K T R,k A A L,k B F G,k I Q O,k I K D,k E S M,k E R J,k M Q T]), ([P B D F,P L M S,P I L T,N D G L,N J M O,P A B D,P F K Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O J L,k D B J,k F L K,k A E D,k A A L,k B K I,k O J O,k D B I,k I Q E,k A M A,k E M E,k O J S,k D E K,k I L I,k I Q O,k M J F,k E S M,k F F K,k E B L,k A S G,k B E I,k A J Q,k A K L,k A K M,k A Q R,k B E B,k K K K,k O J T,k O K A,k B D A,k E B A,k E Q R,k E S I,k J L Q,k J L F,k F E L,k I K D,k J Q B,k F Q Q,k D K L,k O B J,k D K K,k I J B,k M Q Q,k A M M,k A Q K,k G A J,k M R B]),
  ([P F I L,N G L M,N D G L,P A B D,N F G L,P K M O,P I L S,N F G K,P I K O,P E F G,P D F I,P D E F],[k A A Q,k E R J,k B F G,k B F K,k I A M,k A I T,k G Q I,k M E K,k G R F,k O E B]), ([N G L M,N F G L,N D G L,N B D F,P A B D,P F K O,N F G K,P E F G,P D E F,N E I K,N M O Q,P D J K],[k A A A,k A A B,k A A G,k A A I,k A A M,k J Q B,k K S I,k F E L,k A A L,k F Q Q,k E D E,k O B J,k O K D,k F J S,k K T T,k I O I,k E D M,k J T O]),
  ([N J K O,P D J K,P A B D,P F J M,N K L T,N D G L,N B D F,P L M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O G K,k O I T,k A S E,k D B J,k D E K,k E L S,k F F G,k F K J,k F Q S,k M B O,k B M J,k A Q S,k D B I,k J F T,k J G F,k J G G,k I Q O,k B L R,k B S K,k A K L,k A K M,k G T A,k A M A,k A M B,k I B E,k K K M,k K K Q,k B D B,k J M J,k K K F,k K S I,k B G T,k E A I,k E B A,k F E D,k E D E,k J M G,k D B G,k F T T,k O K E,k D B F,k B Q S,k I O G,k G A D,k A Q M,k B B J,k B F S,k I M G,k F E Q,k F J R,k G Q J,k O D O,k K I R,k O E E,k G A F,k O D Q]), ([N J K Q,P L M O,P A B D,N K L T,N B D F,N D G L,N J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O G K,k O I T,k D I R,k D G M,k F L K,k A A L,k D F J,k B K T,k O J D,k D I T,k B L R,k I Q E,k I Q O,k J M L,k B L G,k E S M,k F O D,k A F D,k A S G,k B T A,k E F Q,k A Q R,k B S K,k O K F,k E Q R,k D G R,k J T R,k K B B,k K T R,k L K E,k J Q B,k B R B,k A Q I,k B Q O,k I G O,k I K D,k I O F,k L O M,k I M I,k E E E,k I M G,k B B I,k E A R,k K K Q,k O I B,k B F G,k B G K,k K S I,k D G J,k G A D,k E B A,k F A J,k F A K,k E D E,k O D O,k I A O,k K J B,k O E E,k G A F,k O D I]),
  ([P J K Q,N B D F,N D G L,P F J K],[k A A A,k A A G,k A A I,k A A M,k O E L,k L R Q,k A A L,k A M B,k I L S,k E D S]), ([P F G L,N B D F,P G K L,N F M O,N D G L],[k M R M,k A M B]),
  ([N D F L,P D F I,N B D F],[k A A I,k A M M,k E D S,k K A M,k B J M]), ([N L O Q,P I L S,P A B D,N F G L,N J K Q,P D F I,P I L T,N L M O,P L M S,N D G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k F I T,k F R L,k D F F,k E S D,k F J S,k F Q M,k D A M,k D F E,k A Q I,k I A K,k I O J,k D A L,k E E E,k L R J,k A E E,k G A A,k F K J,k G M G,k K A B,k K K M,k F A K,k E A I,k G Q I]),
  ([P F I L,P L O Q,N L M O,P F J K,N F G L,P A B D,P D F I,N D G L,P L Q S,P I L S],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k B F G,k B F K,k F I T,k O E L,k I A M,k K J A,k L E D,k F R L,k D E J,k A A J,k A A L,k O A R,k A Q L,k D M I,k I F E,k I O J,k M E D,k M E L,k E A O,k E E E,k I A K,k F R B,k G R R,k G A F,k O F F,k F A I,k O E K,k I A Q]), ([P K Q R,P I L M,N I M O,P D E F,P E F G,P F K Q,N F I M,N F G Q,N D F K,P A B D,P D F G],[k A A E,k A A G,k A A I,k A A K,k A A R,k L D L,k O F I,k L F D,k A A J,k F G R,k F I A,k G Q E,k D M I,k L Q T,k I M D,k F R Q]),
  ([P I L S,P L M S,P A B D,N J K Q,P F K Q,P D F G,N L M O,N F G L,P D F I,N D G L,P D F L,P I L T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k D E O,k O J D,k F I T,k O K L,k F R L,k D E J,k B M J,k A A L,k D M E,k I I Q,k I O I,k M E E,k D M D,k E B M,k E E Q,k E T K,k J T O,k O K M,k I B K,k A K M,k F A F,k F J Q,k B I D,k K K M,k E A I,k G Q K,k O K O,k F R B,k M E Q,k I M E,k L Q G,k E Q K,k F T M]), ([P L M S,N J M O,P A B D,N K L T,N D G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k O G K,k O I T,k A A L,k O J L,k O K B,k O K I,k O K G,k E R I,k F O I,k F R L,k D A M,k I L T,k I O J,k D A L,k O K J,k E B T,k K S I,k E D E,k O K K,k O K Q,k D E Q,k L L M,k L T T,k F J Q,k L R J,k A Q L,k E L S,k E E E,k J F T,k G A A,k A K M,k K A B,k K K M,k F A K,k E A I,k G Q J])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P D F I,N F G L,N E F I,P A B D,N L M S,N D G L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A R,k M F D,k A J D,k O J B,k F Q E,k F R R,k M D D,k A A L,k D L L,k G S B,k O E L,k J M K,k M E D,k F R L,k D I O,k E A E,k E L T,k F R B,k F A D,k D F F,k F E R,k G J K,k F R E,k D F E,k L S T,k F A K,k J Q T,k O E S]), ([N F G L,N E F I,N L M S,P A B D,N D G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k O J B,k O A Q,k O K S,k K S I,k F Q E,k M D D,k F A F,k A A L,k D L L,k O E L,k B B B,k D R R,k E D E,k B F G,k D E J,k F R L,k E L T,k B B A,k A A T,k E M E,k E O D,k I O J,k O F E,k J G G,k E B A,k F S J,k G D B,k J M G,k O F B,k F E L,k E J O,k K T J]),
  ([N L M S,N D G L,P A B D,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k O J B,k F O K,k M D D,k D F K,k A A L,k D L L,k M E D,k F R L,k E R L,k E S D,k F J S,k L R Q,k I L T,k D B B,k A Q I,k E L T,k D B A,k E E E,k J F T,k A E G,k G A E,k A K M,k K K M,k K K Q,k E A I,k E B A,k G Q J,k O K T,k A M B,k B I B,k G G T,k O K J,k A M G,k D T L,k O A L]), ([N L O Q,N G I M,P F G L,N D G L],[k A A I,k A A K,k A A Q,k E R L,k E S D,k A A J,k A Q I,k I K G,k E Q L,k L S I]),
  ([P F G L,P J M O,P A B D,N D G L,P F J K,P I M O,P L M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k A M B,k A A L,k I K D,k A M E,k I Q K,k E E O,k E R J,k E R K,k E M E,k A E R,k I I O,k D L O,k I J G,k E B L,k I K I,k O L B,k A K M,k D A Q,k G J J,k G O J,k I L S,k J T S,k K M Q,k E B G,k J L R,k F F G,k J D A,k J J R,k K T R,k L A L,k O I B,k I S J,k A M S,k E T S,k I Q E,k L T J,k D T R,k E F T,k E R B,k L G Q,k A F S,k O J J,k M Q R]), ([N E F I,P J M O,P A B D,N D G L,P F K Q,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O J L,k O L A,k J M M,k F A F,k L R K,k E A G,k B M J,k A A L,k D M L,k J M L,k B K O,k B L O,k I Q L,k D L Q,k I L K,k F R L,k E R O,k M J F,k D D D,k E B L,k O L D,k A K M,k B F G,k B F K,k B G K,k K S I,k K K Q,k A S Q,k E M E,k F G F,k A Q L,k E B A,k O J O,k L T J,k E D E,k E D J,k I A L,k I A M,k I A O,k O E E,k F A J,k M E K,k D E M]),
  ([P F J M,P E F I,N D G L,P J M O],[k A A I,k A A K,k A A R,k K T S,k I G D,k J M B,k E A I]), ([N D G L,N K L T,P A B D],[k A A A,k A A B,k A A G,k A A Q,k O G K,k O I T,k O L A,k O J L,k O K R,k B K R,k J M L,k O L E,k I F Q,k O L F,k B L F,k B L G,k E D J,k L F R,k I Q E,k F S R,k E M O]),
  ([P B D F,P D F G,P D G L,P A B D,P I L T],[k A A I,k A E Q,k F S G,k F T S,k F G R,k B R G,k B R I]), ([P J M O,P E F J,P A B D,N F G I,N F G L,P E F I,P D G L,P I L T,P B F J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k A S S,k D B J,k B F B,k F G F,k F G G,k F G R,k A A J,k A A L,k D B I,k I E F,k I I E,k I Q E,k L T J,k D D B,k D D D,k A Q J,k I Q D,k E B A,k F I K,k M F O,k D I S,k G A J,k A K R,k I D I,k I G L,k F T R,k I D L,k G T A,k E A O,k E E E,k E E F,k F J A,k G R F,k G E Q,k I B T,k I D A,k E G R,k A B S,k I S A,k M E K,k F D E,k O E A,k I E L,k L S I,k B J B,k F J S,k I D S,k F J M,k I F D,k O B G,k K D L,k K K E,k F K G,k O B Q,k I M K,k M G J]),
  ([N F I L,P G I L,P D G I,N L M Q],[k A A G,k A A I,k A A M,k F J R,k F J S,k A A L,k I B S,k M E D]), ([N F G I,N F J M,P I L T,P A B D,N F G L,P E F I,P D G L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A Q,k I F Q,k F G F,k F G R,k A A L,k B I Q,k I Q E,k B R I,k E K D,k F B A,k B R G,k O L J,k F T S,k F K Q,k E E E,k I O J,k I Q O,k E E S,k F I T,k A R G,k I D M,k O L K,k B J I,k B J K,k L J A,k L R J,k G A T,k F K J,k J I B]),
  ([N J K Q,P G K O,P I L T,P A B D,N B D G,P B E G,N D I J,N G J Q,N G J K],[k A A I,k B S S,k F D J,k E E L,k J E J,k K A T,k G A K]), ([N J M O,P E G I,P F G I,P I L T,P A B D,P D G L,N F G L,N F J M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k B F G,k B F L,k O A Q,k F A T,k F K Q,k L A B,k D B J,k F L K,k A A L,k F J S,k F J T,k B R B,k D B I,k I Q E,k I Q O,k I F D,k I Q A,k D M D,k E J F,k E T K,k B J B,k B L G,k F I T,k F J Q,k F L A,k I D T,k J E E,k F J M,k A R J,k F T Q,k G E T,k I D Q,k B G K,k G S I,k D B O,k A R G,k M E Q,k F I R,k K K S,k I Q F,k G A S,k F K S,k K O D,k F K J,k E A Q,k K D O,k L K E,k A B S,k G R R,k D S D,k E I A,k I D J,k O L M,k I O Q,k F L F,k K Q A,k D R I,k J K Q,k F I J,k F I L,k I D G,k K A S,k F K M,k G F F,k J G L,k I R J,k D Q F]),
  ([P J K Q,P D E L,N I L M,P I L T,P A B D,P B F G,P E F G,N G J M,N M O Q,N D L O,N F G L],[k A A A,k A A G,k A A I,k A A M,k A A Q,k A A R,k F O D,k O E L,k L R O,k I O Q,k L R Q,k D I I,k A A L,k B I K,k I L R,k D K M,k K D O,k G J J,k B G T,k F J L,k J D D,k F J G,k D B K,k I Q E,k L T J,k B T E,k E R B,k F I K,k B T D,k I S M,k J E K,k E E T,k G A J,k K B A]), ([P J K O,N J K Q,N M O Q,P A B D,N F G M,N G I L],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A R,k F J G,k F M E,k L K E,k A A J,k A A L,k L L O,k B S T,k E Q R,k F I I,k I O O,k G J J,k I F D,k B S S,k J D D,k K D O,k I S M,k E E L,k M O O])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N F J M,N F G L,P A B D,P I L T,P D G L,P E F I],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A M D,k O L L,k D F J,k A A L,k A M F,k A S O,k B F G,k B F L,k F S G,k G T O,k O L O,k F J S,k E D J,k B R B,k I Q L,k L K F,k I F D,k I I Q,k D T O,k E J F,k E T K,k D L J,k E B M,k I B F,k I Q J,k B G T,k O L Q,k O L R,k F K J,k F M R,k I B A,k G G O,k M D I,k F I K,k D I B]), ([N G I L,N D L O,P G J K,P F J M,P E F G,N F G K,P B F G,P K M O],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k F G R,k L K E,k L K G,k F K J,k F I Q,k M D I,k I G A,k L M G,k E A I,k G O M]),
  ([P D E F,P G I L,N J K M,P A B D,N F G K,P K M O,N D L O,P D G I,P I L T,P D F G,P E F I],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A Q,k A A R,k A I Q,k A J E,k G Q J,k D B J,k D K L,k G R G,k K T T,k D B I,k D K K,k B J B,k F J M,k G S F,k I B Q,k O B J,k F B R,k O B K,k I Q G]), ([N D L O,N M O Q,P F J K,P I L T,N F G L,P A B D,P E F I,P D G L,P G J K,P E F G,P B F G],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A Q,k A A R,k A M D,k O L S,k B K I,k F R L,k A M F,k B K G,k I D L,k B G K,k K S M,k F Q Q,k O L T,k B R I,k B R G,k F T S,k E E E,k O M A,k E A I,k I G A,k M D I,k F I Q,k I G M,k O D D,k E A Q,k K L I,k G R G]),
  ([N M O Q,P F J K,N F G L,P D G L,P B F G,P A B D,P I L T,P E F I,P G J K,P E F G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k O M B,k B K I,k D F K,k L R K,k A A J,k A A L,k B K G,k G B A,k I F D,k B G K,k A F Q,k F J D,k F J S,k F M E,k E E E,k I D S,k B F G,k L S I,k M D A,k F I B,k F I Q,k O D D]), ([P G I L,P F J K,N F G L,P I L T,P E F I,P A B D,N L M O,P D G I],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k B F L,k F I T,k G E R,k D F K,k A A L,k O A R,k I O G,k E A O,k O L K,k A B S,k G R G,k G Q J,k D T B,k D R G,k K K M,k G G F,k G G G,k M E D,k F J D]),
  ([N J K O,N J K Q,P A B D,P I L T,P D G L,N F G L,P E F I],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k E L S,k F F G,k F K J,k F M R,k F Q S,k J G I,k K K F,k B K I,k O M D,k B K G,k I Q O,k B G K,k F I T,k F I R,k A R J,k F T Q,k A R G,k E E E,k O M E,k F D A,k F G R,k F M B,k O A Q,k J E E,k G A S,k G E T,k I D Q,k G S I,k M E Q,k K K S,k F R B,k E A I,k G O M,k L M K,k D S E,k K A T,k A G E,k G F F,k J E G,k M S D]), ([N G I L,N J K Q,P I L T,P A B D,N F G L,P F J M,P J K O],[k A A A,k A A E,k A A G,k A A I,k A A M,k B F K,k B R D,k F M E,k L K E,k A A L,k K T R,k B R B,k B S T,k E Q R,k F I I,k G J J,k I F D,k B K K,k E J F,k B S S,k J D D,k K D O,k B L M,k I S M,k J E K,k B G K,k E E L,k G A K,k F I R,k K A T]),
  ([N F J K,P J K O,P D G L,N F G L,P F J M,N B D I,N B D G,P G I L,N J K Q],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A Q,k A A R,k O J B,k A M D,k B K K,k B F L,k E K A,k F K K,k B I K,k E E E,k A A J,k A A L,k I L L,k J I I,k J I L,k I B S,k F J K,k I E L,k L R J,k F I B,k I B E,k I D L,k I Q O,k I D A,k B G T,k F J A,k F J G,k I F B,k I E A,k J S M,k L S L,k F G M]), ([N J K Q,N F G L,P I L T,P E F I,P A B D,P D G L],[k A A A,k A A B,k A A D,k A A G,k A A M,k O L S,k O M F,k I F Q,k A A L,k O M G,k A Q J,k B F L,k B R I,k G A K,k A S S,k B E T,k E I O,k B R G,k F I I,k F T S,k E E E,k O M I,k O M D,k O M E,k I Q O]),
  ([P G J K,N M O Q,P E F I,P A B D,P I L S,N L S T,N Q R T,N F G L,P I L T,P G I L,N J M Q,P F K M,P D I L,P J K Q,N E I Q],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k F S F,k B F L,k O E L,k K R L,k L R Q,k E B E,k D I I,k A S S,k E A O,k I F D,k G R F,k K D M,k K D O,k E G R,k O B R,k O E A]), ([P F I L,N A I M,N J M O,N F J K,N M O Q,N Q R T,N G M Q,N G J K,N D I M,N B D I,N D L M,P D F G,P I L T,P D E I,P E F I],[k A A G,k A A K,k A A Q,k E F L,k B A D,k G Q J,k L T S,k B A A,k E A J,k G E B,k M O F]),
  ([N D E F,N A I M,P D E I,P I L T,N J M O,N F J K,N M O Q,N Q R T,N G M Q,N G J K,N D I M,N B D I,N D L M,P D F G,P F J O],[k A A I,k A A K,k E M B,k E A J,k K M T,k M O F,k G E D]), ([P G I L,N F G L,P I L T,P E F I,P A B D,P D G L],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B F L,k B R I,k A Q J,k O L S,k O M J,k A A L,k A S S,k E M E,k F G G,k B R G,k G A K,k I L J,k D I I,k L R Q,k O E L,k O L I,k I Q F,k F T S,k D I A,k I D R,k I F D,k I I Q,k M E D,k B K K,k E D I,k E E E,k K T G,k K O L,k A O G,k G E R,k I B S,k E B A,k A O F,k L R J,k L R O,k A S K,k I Q O,k L R R,k I D A,k F I B,k F I D,k G J F,k I E L,k L T S,k D G B,k J I L,k I B T,k G S M,k E K E,k M E K,k O M K,k D S D,k A R A,k I E B,k O M L,k O M M,k A I Q,k A J G,k J R D,k G R F,k J R G,k O B O]),
  ([N M O Q,P F J M,P I L T,P A B D,N G I L,N F G L,P D G L,P J K Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B F K,k A M D,k O E L,k L R R,k F R L,k E K T,k F G R,k F M E,k F M G,k A A J,k D I I,k A A L,k K T S,k A M F,k B K K,k D E I,k I B E,k I D L,k D L I,k D M G,k L K E,k I F D,k D G S,k E S M,k F S G,k B G T,k E J E,k E T J,k I F B,k I I O,k K D O,k F O L,k E D I,k F J G,k J E E,k J Q L,k L L O,k G S L,k G A K,k A F I,k J E G,k E E F,k E G K,k A R A,k J R Q,k K L R,k I E B,k E A J,k G E B,k G S K,k M E K,k M M O,k G J F,k I E L,k M O F]), ([N F G L,P E F I,P A B D,P D G L,P I L T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k O L S,k O M J,k O M O,k A A L,k D I I,k I O Q,k L R Q,k O E L,k B F K,k F D A,k F G R,k O M Q,k D B R,k L K E,k I D R,k I F D,k M E D,k B K K,k I Q O,k I Q F,k E J F,k E T K,k K D O,k B L M,k F I T,k F J Q,k J E E,k B G K,k A R J,k F T Q,k G E T,k I D Q,k G S I,k F I R,k A R G,k E E F,k M E Q,k K O D,k G A S,k F L F,k E A Q,k B M J,k A B S,k G R R,k K O A,k E I A,k D R I,k J K Q,k F I L,k K A S,k A G E,k G F F,k J E G,k I R J,k D Q F])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N K Q R,N A D I,N E I L,N G J K,N J O Q,P D E F,N D I J,P F G L,N B D L,N F I L,N B D I,N F I M,N I M Q,N Q R T],[k A A G,k A A I,k A A M,k B F I,k B F J,k F A J,k F L F,k F O Q,k F R K,k F E R,k F D A,k I R K,k B M J,k D A F,k L B E,k I F D,k K O A,k K O D,k D R L,k M S A,k J E G,k J K Q,k D Q F,k F I L,k I R J,k K D E,k E G S]), ([N B D I,P D E F,N F J K,P F G L,N F I L,N F I M,P A B D,P M O Q],[k A A A,k A A G,k A A I,k A A M,k A A Q,k O J B,k B F J,k E F I,k E J R,k E O A,k F J S,k F K J,k A A L,k A E S,k A J A,k D B R,k L K E,k I F D,k I Q K,k I Q O,k E D I,k I Q F,k K D O,k E F K,k F J Q,k A J G,k I E L,k A R R,k G F F,k G S I,k I E K,k K D I,k G A S,k M E Q,k O M S,k I O Q,k E I K,k F A Q,k F I I,k M R Q,k J K Q]),
  ([N J K Q,N D F K,P A B D,N A I J,N F J K],[k E O K,k O J D,k I S L,k E D O]), ([P G K Q,N D I L,N J L O,N L M Q,P A B D,P D F I,N A I J,P L M S,P E G J,N D F G,N F I L,N E J O,N J O Q],[k A A I,k A A K,k A A M,k E S B,k K Q R,k D A F,k D E K,k E A Q,k K T O,k J M T,k E B S,k F O A,k F S R,k I S L,k L F L,k E O M]),
  ([P D E F,P M O Q,N F J K,P A B D,P F G L,P I L T,P E F I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k O J B,k A J E,k G Q J,k D B J,k F K J,k A A L,k A J B,k B F J,k F J S,k D B R,k G J K,k I Q O,k L K E,k I Q A,k I Q F,k J E D,k F J Q,k F L A,k D E Q,k G S I,k I Q J,k D E O,k K O E,k G Q K,k E B F,k O M T,k G A I,k J M O,k J M R,k K A J,k E T B,k F B G,k K T M,k K A Q,k B T I,k F D O,k O O A,k B T G,k I O Q,k E T O,k K A L,k O O B,k F O Q,k M E Q,k G J D,k I O T,k F K M,k J M Q,k F B B,k K A O,k E D I,k F S S,k J A R,k L J I,k E Q A]), ([P M S T,N G J K,N J O Q,P D F G,P A B D,P D G L,N L M O,P L M S,P I L M],[k A A A,k A A B,k A A I,k G J D,k I E K,k D B J,k J A S,k I O T,k E E F,k F O A,k K A S,k J O D,k F I L]),
  ([P M O Q,N F J K,P A B D,P D G L,P I L T,P E F I],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k O J B,k O M R,k F K J,k A A L,k O O D,k D B R,k G J K,k I F E,k I I R,k I Q O,k A E D,k E A F,k E A J,k E A L,k I Q F,k J E D,k K E J,k K O O,k F O I,k L R J,k I F M,k I G G,k E B A,k L K L,k G S I,k K K R,k K O A,k E B S,k F I R,k B M I,k O O E,k K O D,k M E Q,k F L F,k I O Q,k B S T,k E Q R,k B S S,k I S M,k E G T,k O L M]), ([P D F G,N G K Q,N F J K,N M O Q,P I L T,P F G J,P A B D,N J K Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k A L Q,k F A Q,k B I K,k B F B,k F R L,k F K J,k A A L,k A L M,k F J M,k G T M,k D E K,k F M E,k O L R,k F M D,k G J J,k G O J,k I F D,k I I Q,k J Q K,k I F B,k J J R,k K D O,k K O L,k G A K,k E B A,k A F S,k J E K,k K D G,k E F Q,k E J B,k J S G,k F O L,k I E O,k F K G,k I Q G,k M D I,k K L O,k A I S,k M O Q,k A K D,k E I J,k G S O]),
  ([N E F G,N J K Q,P A B D,N F J K,P I L T,N M O Q,P F G K,P F G L,P E F I],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k E O K,k F A Q,k B I K,k F R L,k E A F,k A A J,k F K J,k A A L,k F J M,k D E K,k A J E,k A J G,k G Q J,k M J F,k I O O,k B F J,k F J S,k K S Q,k E B L,k O L R,k G J J,k I F D,k F O L,k K T Q,k J D D,k K D G,k K D I,k K D O,k I O L,k F E D,k O O A,k O B J,k E I K,k F F E,k I Q G,k M O Q,k G A J,k K A Q,k M Q I,k L D R]), ([N J K Q,N G J K,N M O Q,P A B D,P I L T,P F G L,P E F I,N F J K],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B S T,k F I I,k B I K,k F R L,k F K J,k A A L,k B S S,k B F B,k F J M,k D E K,k O O G,k E M I,k O O I,k A I R,k I F J,k A I T,k F M D,k F M E,k O L R,k A E D,k I I O,k I F D,k I I Q,k E D D,k K M G,k K O L,k K Q M,k F O L,k E B A,k I I J,k K D G,k F K G,k K L O,k I Q G]),
  ([P E F G,N D F G,N E L M,P G K M,N B L M,P F G M],[k A A K,k K M G,k J J J,k E B S,k A E A]), ([N D F G,P F G M,P A B D,P D F I,N M O Q,P I L T,P G K M,P F K M,N D L M,P E F I,N E L M,N B L M],[k A A I,k A A K,k E S R,k O O K,k D E K,k E A F,k G Q J,k J R R,k E J Q,k K S Q,k K T Q,k A T E,k E B S,k F E D,k E A Q,k A E S,k J Q G,k G A K]),
  ([N E F G,N B D I,N D I J,P I M O,N G J K,P G K M,N D L M,N M O Q,N B D F,N J M Q,P I L T,P E F I,P D F G],[k A A K,k A A R,k E T B,k A I S,k J S G,k E A F,k J S A,k M M S,k G Q J,k G F I,k M S A]), ([P F G J,N F I L,N J M Q,P E F K,N K Q R,N A D E,N F G K,N M O Q,N B D I,N D I J,N D L M,P D F G],[k A A R,k J E K,k A L Q,k J S F,k A I A,k D Q S,k F O D,k E K J,k I B B,k K Q O,k E K D,k G S R,k I R R]),
  ([P B F G,N B D F,P F G L,N M O Q,N G J K,P J K M,P I M O,N D L M,P A B D,N F I M,P I L T,N B D I,P F G M],[k A A G,k A A Q,k A A R,k B F Q,k J I K,k J I R,k I E L,k K J L,k G B F,k D F Q,k M M R]), ([P F G M,N G J K,N M O Q,P I L T,P F G L,P A B D,N F J K,P E F I],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O O J,k B I K,k F R L,k F K J,k A A L,k I O Q,k L R Q,k L R R,k D E K,k D K M,k D L I,k G O J,k I F D,k I I Q,k I F T,k F J L,k F K I,k G O I,k I F B,k I I O,k J J R,k K D O,k K O L,k B F Q,k D B K,k I O L,k E B A,k I Q E,k F L E,k F O L,k A J B,k O O L,k F S G,k J Q K,k J S G,k E D I,k G A K,k O O M,k O O Q,k J R M,k K L Q,k D Q S,k E I R,k E A J,k G E D,k J S F,k O O O,k F O D,k G D B,k I B B,k A I E,k E K D])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P F G J,P E F G,N F G M,N J M Q,N E L Q,N B D I,N D I J],[k K R M,k J E K,k B T D,k E J G]), ([N D I M,P F I L,N F J K,N M O Q,N G J K,N B D I,P D F G,P I L T,P D E I,P E F I,P G J M,P D J M,P L M Q,P E I L,P F K M],[k A A G,k A A K,k A A Q,k A A R,k E F L,k G Q J,k G E D,k I F B,k G J F,k I M G,k L T S,k E A J,k G S K,k K L J,k M E K,k A J T,k A F J,k E E F,k A R A,k I D I,k I E B,k M O F]),
  ([P F I L,N B D I,P L O Q,N K Q R,P I M O,N F J K,N M O Q,N G J K,P A B D,P D F G,P I L T,P E F I,P G J M,P L M Q,P E F L],[k A A A,k A A G,k A A K,k A A Q,k A A R,k G Q J,k B S Q,k B A A,k G O I,k I F B,k I I O,k I M T,k E A J,k I O L,k J J M,k K M K,k F L E,k A F S,k E B A,k E F T,k G S L,k O O T,k I E L,k K J L,k K Q J,k E K J,k F L F,k J I S,k M E K,k G B F]), ([N B D I,N G J K,N F J K,N M O Q,P A B D,P F G L,P I L T,P E F I],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O O J,k O O R,k B I K,k F R L,k F K J,k A A L,k I O Q,k L R Q,k L R R,k F J G,k D E K,k D K M,k D L I,k D M E,k G O J,k I F D,k I I Q,k I F T,k F J L,k F K I,k I F B,k D M D,k J J R,k K D O,k E B M,k K O L,k D B K,k I O L,k A F S,k G T E,k E B A,k I Q E,k F L E,k F O L,k A J B,k E F T,k B G O,k A E T,k E B S,k O O M,k A T J,k O O S,k E I R,k F I K,k A I D,k O Q A,k A I G,k B F I,k B F J,k A G R,k J E G,k L K F,k L L O,k A F I,k E G K,k E E F,k O F T,k O G L,k A R A,k E A J,k G E B,k G S K,k I E B,k M E K,k M M R,k G J F,k I E L,k M O F]),
  ([N G J K,N F J K,P I L T,P A B D,P D G L,P E F I],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O M R,k O O F,k B I K,k A A L,k F R L,k O O J,k O O R,k O Q B,k F J J,k D E K,k I O Q,k L R Q,k F J G,k G A K,k G A G,k D K M,k I I Q,k A Q J,k E R S,k F K I,k E B M,k L L O,k D B K,k I O L,k A K S,k I Q E,k F L E,k K M A,k K L S,k E B F,k E A J,k J Q I,k G Q I,k J M O,k F F K,k E T B,k E T M,k K T S,k B T D,k L B J]), ([N F J K,P E F I,N K L T,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O J B,k O G K,k O L G,k B I K,k I F Q,k F K J,k A A L,k D M L,k D L K,k D F J,k O M R,k O O F,k O Q D,k F J M,k D L Q,k F R L,k B G E,k L K E,k I D L,k B G G,k A Q J,k B F J,k B R I,k G A K,k B A D,k B K A,k G F T,k G Q J,k I F S,k B R G,k B A A,k B K E,k D S M,k D S R,k E A J,k E A L,k F T S,k I F J,k I F O,k I G G,k E E E,k D T L,k E I O,k B O K,k A D R,k G B T,k J F O,k A D Q,k D Q T,k G T A,k M I M,k M G F,k G M T,k M F O,k M G L,k O B G,k D M M,k M E K,k F J K,k M E I,k D E M,k L L A,k J S M,k F I B,k F K K,k F G M,k I D A,k L S L]),
  ([N I L S,P E F J,N M O Q,P F J K,P F I L,P A B D,P F G L,N D L M,N K L T],[k M J E,k M G F]), ([P F I L,P Q R T,N M O Q,P A B D,N D L M,P E F I,P I M T,N K L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A Q,k A A R,k E S R,k O G K,k O L G,k O Q E,k I F Q,k D M L,k D E K,k D L L,k G L T,k G Q J,k O M R,k D L Q,k A E A,k E A I,k I F S,k E D E,k O Q F,k I A M,k M E K,k D E M,k E G D,k F M D,k M M M,k A E K,k L Q A,k F I B,k G M L,k F T R,k M G M,k E E E,k D G A,k I D A]),
  ([P Q R T,P E I L,N M O Q,P A B D,N D L M,P E F I,P I M T,N K L T],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A Q,k A A R,k E S R,k O Q E,k O Q G,k D B J,k A A L,k M D T,k D E K,k F J S,k D B I,k K S R,k M E L,k B J B,k F Q Q,k F J K,k I I F,k L T O,k E B B,k G S K]), ([N F I L,P E I L,P A B D,P G J K,N B D I,P F J K,P E F K,P E F G,N M O Q,P F G L],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k B F I,k B F J,k B K I,k B S L,k F R L,k E J R,k F K A,k A A J,k E K T,k B K G,k B S K,k D E K,k A E S,k D M G,k A F I,k B I T,k K S R,k F Q Q,k L K G,k M O T,k E A I,k I G A,k M D I,k F J K,k I I F,k L T O,k E B B,k M Q A,k G S K]),
  ([P F G I,P I L S,P E F G,P G J K,N L S T,N B D F,N B D I,P F K L,N M O Q,N F L M,P D F I],[k A A I,k A A K,k I F I,k F L J,k A L J,k D F I,k A A J,k D E K,k A F J,k D M G,k L K D,k M Q A,k F Q Q]), ([P E I L,P E F G,N B D I,P E F K,N D L M,P A B D,N M O Q,P G J K,P E F I,N K L T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A R,k E S R,k A T T,k O E I,k O L G,k O Q E,k I F Q,k D E K,k I G E,k O M R,k B K I,k D E T,k O Q J,k B K G,k O Q I,k G L T,k G Q J,k A E A,k E A I,k E D E,k O Q F,k I A M,k O Q K,k B F M,k E I O,k L Q A,k J F O,k F T R,k G B S,k G T A,k E E E,k M G L]),
  ([P E F G,P E F K,N M O Q,N B D I,N D L M,P A B D,P G J K,P E F I,N K L T],[k A A B,k A A I,k A A K,k A A R,k E S R,k O E I,k O L G,k O Q E,k O Q L,k B S L,k D E K,k O M R,k B K I,k K K S,k B S K,k K L S,k B K G,k E A I,k F L E,k G Q A,k M O T,k L O D]), ([P E F K,P G J K,N M O Q,N B D I,N D L M,P E F I,P A B D,N K L T],[k A A B,k A A K,k O E I,k O Q M,k B S L,k A S S,k A T D,k A T G,k E A F,k B S K,k A J E,k A J M,k G Q J,k J R R,k A J B,k A K J,k K S J,k F L E,k A E T,k M Q B]),
  ([P G J K,N M O Q,N B D I,P E F I,N D L M,P A B D,N K L T],[k A A B,k A A I,k A A K,k E S R,k O E I,k O L G,k O Q E,k O Q O,k B S L,k D E K,k O M R,k A T O,k E A J,k B S K,k E B B,k G Q J,k A J B,k B F I,k B F J,k K S J,k K S R,k A E T,k A L J,k F Q Q,k A F J,k K T T,k L K G,k E G L,k E E K,k J E G,k E T F,k M Q B]), ([N G J K,P F J K,P I L T,P E F I],[k A A A,k A A G,k A A I,k A A K,k A A M,k B G F,k B O M,k F M R,k A A L,k B F F,k K T R,k G Q J,k E A F,k E A I,k I F J,k K O K,k F M E,k I I Q])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P L M O,N B D I,P E F I,P A B D,N K L T,N D L O],[k A A G,k A A M,k O G K,k O Q E,k A S K,k A A L,k O Q R,k I Q O,k O Q Q]), ([N D E F,P F G I,P E F I,P A B D,N K L T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k O G K,k O Q E,k I F Q,k A E D,k E A F,k E A I,k A A L,k O Q R,k E D E,k I F J,k K K S,k I F L,k F M E,k I F D,k I I Q,k M E D,k E B M,k A K S,k G A K,k O Q S,k F M B,k B D R,k G S I,k I A K,k B D O,k J E E,k E J R,k G E E,k D Q R,k I R F]),
  ([P E F G,N G K Q,P F J K,P E G I,P I L M,P L M S,P F G I,P G K L,P D E F,N B D I],[k A A I,k G O S,k J E G,k E F I,k M S D,k G F F]), ([N B D I,P F G I,P E F I,P A B D,N K L T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A S O,k O G K,k O L G,k O Q E,k O Q T,k E F I,k A A J,k A A L,k O M R,k O Q R,k A J E,k G Q J,k G Q L,k D M I,k B S L,k A J B,k F J S,k K S J,k K T R,k B S K,k A E T,k I F D,k M E D,k A T A,k D I I,k E B R,k O Q S,k I A A,k D E J,k F J Q,k F R L,k F R O,k E F K,k G F F,k I E J,k I E K,k A R R,k D M J,k M E Q,k G A S,k F R A,k F R B,k L L J,k O R A,k E G F,k E T G,k I R I,k G T T,k D Q I,k F D S,k J G Q]),
  ([P D F G,P I L M,P F G I,P O Q T,N E F G,P F G M,N D I L,P F G L,P L M S],[k A A G,k A A I,k A A K,k A A M,k A A R,k G T K,k A I S,k I A A,k K A L,k A A J,k A A L,k F D A,k E T O,k D M I,k L L K,k L M M,k I A D,k G R K,k L Q B,k M B M]), ([P M S T,P B D F,P A B D,P L M S,N F I T,P I L M],[k A A I,k L J I,k G J D,k D E K,k J A R,k E Q A]),
  ([P I L M,P G K Q,P F G L,N J K Q,P A B D,P L M S,P D F I,N F G J,P F G I,P O Q T,N E F G,N D I L,N G I O],[k A A E,k A A G,k A A I,k A A M,k D E I,k D E K,k A A L,k B R K,k F R L,k E T L,k O R D,k E B R,k F S R,k F S S,k O R E,k M E Q,k F R B,k L M K,k B F T,k B G A]), ([P F G I,P E F I,P A B D,N K L T],[k A A B,k A A G,k A A I,k A A K,k A A M,k O G K,k O L G,k O Q E,k O Q T,k O R B,k A A L,k O M R,k O Q R,k A J E,k G Q J,k G Q L,k G A K,k B S L,k A J B,k B F J,k F J S,k K S J,k K T L,k K T R,k J M O,k B S K,k M E D,k A T A,k D I I,k E S I,k F Q T,k E A O,k J O A,k F D S,k K T O,k E T F,k E T G,k L K G,k O R F,k E S A,k J Q O,k I Q O,k F Q Q]),
  ([N M O Q,P L M S,P A B D,P E F I,N K L T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k O G K,k O L G,k O Q E,k O R G,k F R L,k O M R,k O Q R,k E I O,k F G R,k B F I,k J F O,k A Q J,k B R I,k G Q J,k G T A,k G A K,k B R G,k E A I,k O Q Q,k G B T,k G A R,k I F B,k J I B,k K R D,k D R B]), ([P D L M,P G K Q,P D E L,N G L M,P E F J,N J O Q,P M O Q,P F J K,P L M S,P A B D],[k A A B,k A A G,k A A K,k A A M,k A A Q,k A A R,k A L D,k G A S,k A A J,k A A L,k G T G,k J I B,k D M I,k I E S,k K R R,k E K E,k M I B,k K O G,k M E Q,k G T B,k F R B,k L L J]),
  ([P G K Q,N G L M,P E F J,P F J K,N B D G,P D E L,N J O Q,P M O Q,P L M S,P A B D],[k A A G,k A A K,k A A M,k O R J,k D A F,k A A L,k I I R,k I Q O,k E B O,k K B S,k A L E,k J F F,k K O G,k E K E]), ([N D L M,N G O Q,N F G I,N L M O,P D G K,P D G I],[k A A M,k K B S,k K B Q,k F I R,k B R T,k F I E,k B F E,k D D S,k L A R]),
  ([P L M S,P E F I,P A B D,N K L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k O G K,k O L G,k O Q E,k O R G,k O R I,k D B J,k I F Q,k A A J,k A A L,k O M R,k A S S,k E I O,k F G G,k F G R,k D B I,k D M I,k I F E,k I Q O,k B F I,k I F M,k J F O,k I Q F,k B R I,k L O T,k G Q J,k I F R,k B R G,k E A I,k E A L,k F T S,k G B T,k I G G,k E E E,k O R K,k D Q T,k D R D,k D A E,k E E L,k O R L,k G A S,k J G T,k J I A,k J I B,k F I S,k F J M,k A I I,k K E I,k K O G,k F G M,k G T B,k L S D]), ([P E F I,N K L T,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k M F D,k O G K,k O L G,k O R G,k O R M,k A A L,k O M R,k B F B,k D L L,k F R R,k M D D,k M E D,k B F I,k F R L,k D F F,k L R Q,k G Q J,k L J D,k G J K,k I F E,k I I R,k D F E,k D I O,k E A I,k E A M,k E B O,k F I E,k D I M,k F R E,k K S F,k F I M,k A L E,k M I A]),
  ([N F G I,N G O Q,N E F I,P D G M,N L M S,P A B D,N L M O,P G L T,P D G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k M F D,k A S Q,k O J B,k A L K,k E T A,k F R L,k F R R,k M D D,k D E J,k F A F,k F G R,k E A G,k A A L,k A K A,k I A E,k F A I,k F D D,k G Q B,k G J K,k I F E,k M E D,k G S B,k E G I,k I A R,k F I T,k O E L,k K D Q,k F J D,k O E J,k M A E,k D I O,k E A E,k E L T,k B R A,k F A K,k F R E,k O E Q,k O E S,k L B A,k F A D]), ([N B D F,N L M S,N A M O,P A B D,N D M O,P F G I,N E F G,P F G L,P G K L,N F M O],[k A A A,k A A E,k A A G,k A A I,k A A M,k M R M,k M D D,k A A L,k M T I,k M E D,k F M S,k L R Q])
]
private def rs26 : List (List Lit × List Cid) := [
  ([N L M S,N L M O,P A B D,N E F I,P G K L,P I L T,P D G M,P D G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k F R L,k M D D,k D E J,k D F J,k F A F,k A A L,k F A I,k B K A,k G J K,k I F E,k I L T,k M E D,k B J T,k B K E,k D F F,k E S D,k F M E,k L R Q,k D F E,k G A K,k B R I,k E L T,k F M S,k E F M,k B R G,k J F T,k F T S,k E E E,k A Q O,k I E D,k O R Q,k A S R,k B F G,k O R R,k F T E,k F T I,k A J Q,k O A M,k K K J]), ([P G J K,N I O Q,P L M S,N L M O,P I L T,N K Q R,P F I L,N G I O,N E F L],[k A A B,k A A E,k A A K,k F D F,k F M K,k L K Q,k K K J,k F R L,k F R B,k E A O,k M E Q,k G R G,k I L A,k F M B]),
  ([N G J K,N D F L,N K Q R,P F I L,P L M S,N D F M,N L M O,N B D G],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k F M S,k A M S,k E E F,k F R L,k F M R,k A A L,k L R Q,k D B R,k L R J,k I I R,k I L T,k D M E,k I Q F,k I L A,k K O O,k J T F,k L A Q,k D M D,k M E Q,k E B A,k F D O,k I L B,k F O Q,k G S I,k J K L,k K Q G,k E A Q]), ([P J K Q,P G J K,P F G I,P L M S,N I L Q,N L M Q],[k A A A,k L K M,k L R O,k I J D]),
  ([N D F L,N K Q R,P L M S,P F I L,P F G I,N L M O,P I L T,N B D G,P A B D,P D E F,P D L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k B F G,k E Q A,k G A S,k K I G,k E E E,k F O I,k F R L,k A A L,k I F B,k G Q S,k B M T,k I L T,k K K K,k M R M,k E B A,k F T F,k J T E,k O S A,k O R T,k I E M,k L S J,k L T T,k A R T,k D M D,k E G E,k I L B,k O S B,k F R B,k M E L,k M E Q,k G S K,k I L A,k F E O]), ([N J K Q,N B G J,P F G I,N L M O,P D F L,P L M S,P D L M,P F I L,P I L T,N K Q R],[k A A E,k A A M,k A M Q,k F R B,k F R L,k D I G,k A A L,k E L G,k M E Q,k G F K,k I B I,k I E K,k A D D,k L A E,k F M B,k D R Q,k G T M]),
  ([P J K Q,N B D F,P L M S,P F I L,N L M Q,N F M Q],[k A A A,k L D K,k L R O,k E D E,k I A K]), ([N K Q R,P F G I,N L M O,P L M S,P D L M,P F I L,P I L T,N B D G,P A B D,P D E F],[k A A B,k A A G,k A A Q,k G A S,k O S D,k I F B,k A F F,k A O I,k I B L,k O S F,k F M S,k O S E,k J I E]),
  ([P I L M,N B D F,P D F L,P L M S,P D E F,N L M O,P A B D,P G J K,P F I L,N J K Q,P F G I,P F I M],[k A A E,k I A K,k I J D,k B J J,k F O I,k F R L,k A L L,k A O L,k B Q A,k M T K,k M T M]), ([N B D F,P G J K,P D E F,P L M S,N J K Q,P F I L,P D G I,N L M O,P G J O,P A B D,P I L T,P F G I,N L M Q,P F I M],[k A A E,k A A G,k A A M,k B F G,k F O I,k F R L,k A A L,k I F E,k I L T,k E E A,k M R M,k O S I,k F M B,k G T M,k E B R,k M T K,k L A E,k K E I,k M T M]),
  ([P G I L,P B D F,P A B D,P I L S,P D G I,P I L T,P F G I],[k K I K,k L J Q,k F T J]), ([P G J K,P F G I,N L M O,P I L T,P A B D,N E F I,N B D G,P L M S,P D L M],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k G A S,k E E E,k F O I,k F R L,k D E J,k F A F,k E A G,k A A J,k A A L,k I F B,k J I E,k F A I,k O S G,k D M I,k I L T,k I M Q,k D I G,k E L G,k O S J,k A B B,k A E A,k A F E,k A F F,k G D B,k A B L,k E K K,k K I G,k G G B,k B M T,k K K J,k F T F,k E A O,k J L O,k F D S,k J T G,k E E L,k I K B,k L M K,k B F D,k E J M,k L T R,k M A D,k O S K,k F D A,k F M B,k G R I,k K I I,k I K T,k L L F,k F T J,k F R Q,k L J R]),
  ([P F G I,P L M S,P A B D,N L M O,P I L T,N E F I,N B D G,P D L M],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k O S L,k F R L,k F A F,k E A G,k A A L,k F M R,k O S G,k I L T,k L R J,k I O Q,k L A Q,k G I F,k I A K,k L I K,k I S F,k E D E,k E F Q,k F T F,k J T J]), ([N L M O,P D L M,P A B D,N E F I,P I L T,P D G L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A R F,k F O I,k F R L,k D E J,k F A F,k E A G,k A A L,k O R S,k G A S,k A F Q,k E E E,k O S M,k A L K,k E T A,k F I A,k L I M,k A J A,k I A E,k I A K,k B R G,k G S B,k A T M,k E G I,k L R J,k G Q B,k F A O,k F I T,k O E J,k I D Q,k M E Q]),
  ([N F L M,N B G J,N A D L,N B D G,N M O Q,N K M Q,N L M Q,P F G K,P G J K,P F G J],[k A A E,k A A R,k L B R,k K T B,k L B Q,k F O J,k E E L,k F Q Q,k D R F,k I D K,k J A A,k E L J]), ([N D F L,N J K Q,N B D F,P G I L,P D G I,P F I L],[k A A A,k A A B,k A A G,k O K K,k J G D,k D B J,k J G F,k E D F,k D B I,k E L T,k J L S,k I K S,k E K R])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P G J K,N A D L,N B D G,N M O Q,N K M Q,N L M Q,P F G K,N F L M,P F G J,N B D L],[k A A B,k O S Q,k J I E]), ([P D L M,N E F I,P A B D,P I L T,P D G L],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O S O,k A S I,k F A F,k E A G,k A A J,k A A L,k I F B,k D E K,k G A R,k G F J,k I D L,k I F A,k K I Q,k I E R,k I E T,k I E S,k A R S,k F M D,k L R O,k A F Q,k F J A,k I E L,k B R I,k E E E,k F A J,k B R G,k G Q B,k E T A,k G T M,k L J Q,k F T J,k E B R,k E B S,k O S R,k A D D,k I B E,k L B Q,k O S S,k B O L,k F M O,k F M S,k F L T,k K T D,k D R R,k I A O,k M O K]),
  ([P D F I,P L M O,P K Q R,N E F I,P J K T,N D L M,P I K M,P F I M,P F I O],[k A A A,k A A G,k A A I,k A A K,k A A R,k J S J,k B J O,k A A J,k I A O,k F A B,k I A S,k L S L,k L T R,k M A K,k I A M,k M E I]), ([N B D F,P L M O,P J K M,N D F I,N J K Q,P G I L,P D G I,P F I L],[k A A A,k A A R,k E D E,k O S R,k K T D,k I B E]),
  ([N M O Q,N G L M,N J K Q,P A B D,N L M Q,P I L T,N E F I,N D L M,N G J K],[k A A A,k A A B,k A A D,k A A I,k A A K,k M F D,k F O S,k D L J,k E G D,k E Q R,k F D J,k F I I,k F M S,k B O M,k D G M,k F A F,k E A G,k D F F,k F M E,k A E L,k A Q F,k B B B,k B F B,k D J K,k M J F,k D E M,k D F E,k L O R,k L Q E,k G R G,k L J J,k F L R,k F M O,k F A J,k F A K,k E A T,k K M K,k B J D,k O T A,k A T K,k E B A,k O T B,k F A Q,k F T E,k O S K,k A J Q,k M L E,k K S E]), ([P M O Q,N J K Q,P A B D,P F I L,P L M S,N D L M,P J K O],[k A A A,k A A G,k A A M,k A A L,k I L T,k I Q O,k L A Q,k K D B,k L R J,k E F Q,k G I F,k I S F]),
  ([P B D F,N D F I,P A B D,N G J K,N M O Q,N E F I,N F L M,N J K Q,P F L T],[k A A A,k A A G,k A A M,k A A Q,k B S T,k E Q R,k F T E,k F M R,k B S S,k E Q B,k M R I,k G J I,k D G T,k F O L,k J B R,k J O K,k I S M,k E E L]), ([N D F I,N M O Q,N F L M,P A B D,N G J K,N E F I,N J K Q,P F L T],[k A A A,k A A M,k O T F,k B O M,k F M R,k E D E,k M R F,k K T D,k D G T]),
  ([N J K Q,N G J K,P I L T,P A B D,N E F I,P D G L],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A Q,k A A R,k B S T,k F D J,k F M S,k O S T,k B O M,k F A F,k F M R,k B S S,k M D D,k B K A,k O T E,k B J T,k E S R,k D E K,k I D L,k D E T,k O T D,k I L R,k O T G,k A M S,k O E G,k A M Q,k F L R,k F M O,k G A K,k J S J,k I O L,k J S Q,k F A D,k F O L,k J E J,k D E A,k E G T,k I A T,k K L D,k B K B,k I A O,k D F R,k F M J,k F A K,k L O S,k O T A]), ([N J M O,N A L M,N G J K,P B E F,N D L O,N A D F,N B D I,N E J K,N G I M,N D I M,P D E G,N D L M,N M O Q],[k A A G,k A A K,k A A Q,k E F L,k F F K,k F O D,k E B F,k G J F,k J I J,k J R F,k J O M,k D Q L,k E G S,k A F J,k I R B,k E E F,k J R I,k J B A,k E T B,k I R D]),
  ([P D F I,N G J K,P A B D,P D G L,N E F I,P I L T],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A Q,k A A R,k O E G,k O S T,k O T I,k I A E,k F A F,k F M R,k A A L,k F M O,k L R Q,k A T M,k D S Q,k E G I,k E T S,k A M S,k G E I,k J S K,k I O L,k J S Q,k G J J,k I F D,k I Q E,k A M Q,k A B Q,k L R J,k F B A,k G A K,k A D T,k I Q O,k F O L,k L R R,k I A O,k F A J,k K L D,k K L E,k I E L,k I M G,k D R L,k D R O,k O T J,k M M T,k E E F,k E R B,k F T R,k L O A]), ([N M O Q,N D F I,P F G J,P A B D,N G J K,P F J M,N D F L,P J K M,P L O Q],[k A A A,k A A G,k A A I,k A A K,k A A Q,k A A R,k D L J,k L R L,k I L J,k I I O,k I L R,k F O L,k E B L,k K T D,k A J Q,k K L F,k M Q T,k E A Q,k E S M,k J K L,k I J S,k F D M]),
  ([N G J K,P D G L,P A B D,P I L T,N E F I],[k A A A,k A A G,k A A I,k A A M,k A A Q,k O S T,k O T I,k O T K,k B O M,k F A F,k F M R,k A A L,k I O Q,k L R Q,k B K A,k D K M,k I F D,k I L S,k M E D,k B J T,k F L S,k F M Q,k K D O,k L A L,k D B K,k A M I,k E D E,k I Q E,k F T E,k O L I,k E O O,k A O J,k E M F,k O T L,k I Q O,k L R J,k O S A,k O I J]), ([P B D G,P L M S,N L M O,P A B D,P F I L,P I L T,P B D F,P D G L],[k O I J,k F T S,k F M B,k B R G,k B R I]),
  ([P G I L,N G I O,P A B D,P B D F,P D G I,P I L T,P F G I,P D E G],[k A A G,k A A M,k O S K,k G R G,k A A L,k F D F,k L T T]), ([N D F L,P M O Q,P A B D,P I L T,P D G L,N E F I],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k A L T,k O S T,k O T M,k F A F,k E A G,k A A J,k A A L,k E M E,k A O J,k B S L,k A M S,k D M I,k I F E,k I L T,k I O J,k I Q K,k I Q O,k B S K,k A Q A,k E E A,k E O D,k E Q A,k I L R,k J Q Q,k K K J,k E A O,k O A M,k J L O,k O T O,k F D S,k E E E,k E E S,k J T G,k J T E,k A R G,k E E L,k O T Q,k L L A,k F M B,k I K T,k I L A,k L L J,k M E Q,k F R B])
]
private def rs28 : List (List Lit × List Cid) := [
  ([P M O Q,P I L T,N E F I,P D G L,P A B D],[k A A A,k A A D,k A A G,k A A I,k A A M,k A A Q,k O S T,k O T M,k O T R,k F A F,k A A L,k A M Q,k B K A,k I L T,k I O J,k I Q K,k I Q O,k G A K,k K K A,k B J T,k F A I,k E G B,k E F K,k D F A,k F T E,k I L E,k A R R,k E E A,k D G D,k F M B,k L R J,k A O K,k D L R,k B R I,k D I I,k G B D,k B R G,k D I G,k F T S,k F L M,k E E S,k L A G,k M T J,k A R G,k D S Q,k E D E,k F A K,k F I T,k G E I,k D D S,k L T T,k G F O,k K G R,k E T A,k K K B,k G T L,k F D O,k D R Q,k L A E]), ([P F G I,P D F I,N B D I,N B D F,P A B D,N B D G,N K L T,N F L M,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A Q,k A A R,k A L J,k O K K,k O G K,k O L G,k O R B,k B F L,k K T A,k I A E,k B R I,k D F J,k G E R,k G T M,k F A F,k O E G,k O T K,k O T S,k D E T,k E G I,k L I S,k E B R,k E B S,k E D A,k G E I,k I J M,k K T B,k B G E,k I K J,k F F E,k F Q Q,k D S I,k M F B,k I K A,k D G J,k A R E,k F D R,k M Q D,k D D Q,k E F E,k D D O,k D D S,k A M L,k F A J,k F A K,k I B D,k I A O,k K J G,k F B F,k D G A,k J G M,k M D J,k G B F]),
  ([P D F I,N J K Q,N B D I,N B D F,P A B D,N B D G,N K L T,N F L M,P G I L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A Q,k A A R,k O G K,k O L G,k O R O,k O T T,k I A E,k E E E,k A A J,k B R I,k L O T,k E A G,k F A F,k O E G,k O S T,k O T S,k A S Q,k E T A,k A T M,k D S Q,k E G I,k G E R,k B R G,k G E I,k D I B,k E S R,k G O S,k F A Q,k I R D,k G F O,k F B A,k I D L,k F I Q,k O E F,k O D D,k I D K,k F D E,k I T E,k L S I,k F B F,k I D S,k K T I]), ([N J K Q,P G I L,P A B D,N B D F,N K L T,N B D I,N B D G,N F L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O G K,k O L G,k O R O,k Q A A,k E E E,k D I G,k E A G,k F A F,k O S T,k O T I,k O T S,k E D E,k A L I,k A L K,k F L M,k L I T,k E S R,k I K L,k K T D,k E B S,k I D L,k M D I,k F Q Q,k F F E,k I K A,k M D S,k M R F,k B E D,k F D R,k M J L,k B E B,k M R D,k G R B,k D F Q,k M R E]),
  ([P G I L,N B D I,N B D F,N B D G,P A B D,N K L T,N F L M],[k A A A,k A A D,k A A G,k A A I,k A A M,k A A Q,k A A R,k O G K,k O L G,k O R O,k E D R,k Q A B,k E E E,k A A L,k O S T,k O T M,k O T S,k D I I,k I O Q,k L R Q,k G E R,k E S R,k L R R,k D K M,k I B J,k I D L,k I D A,k D K O,k L A K,k L A L,k L K O,k D I D,k E B R,k A T M,k D S Q,k E D E,k E G I,k E T S,k L T S,k I M K,k A D B,k G T M,k I Q E,k M F O,k E T A,k F B A,k G F M,k I R D,k O E F]), ([P D F L,N B D G,N B D F,P A B D,N K L T],[k A A B,k A A G,k A A I,k A A M,k A A R,k O G K,k O L G,k O R O,k A A L,k F A F,k O S T,k O T M,k O T S,k A M Q,k B S L,k E S R,k G A K,k B S K,k D E K,k I B E,k Q A D,k B Q A,k F M E,k L K D,k F L T,k I F D,k F Q Q,k L K G,k M R F,k E E K,k G E I,k K D K,k O E G,k F A A,k F D R,k M Q D]),
  ([N D F L,N B D F,N D L M],[k A A G,k A A Q,k A F G,k E D R,k E G D,k I L R]), ([N B D F,N K L T,P A B D],[k A A I,k O G K,k O L G,k O R O,k F A F,k O S T,k B K A,k Q A F,k B J T,k A M Q,k Q A E,k A O T,k G A K,k A F Q,k F T S,k A O S,k A F I,k B R G,k J K K]),
  ([P B D G,N M O Q,P G J K,P I L T,P A B D,P D G L],[k A A B,k A A E,k A A G,k A A I,k A A Q,k F T R,k F T S,k B S L,k F R L,k L M S,k B R G,k B S K,k D E K,k M D I,k B R I,k F T O,k L K D,k E R F,k F Q Q,k L K G]), ([N G I L,P G K M,N M O Q,P G J K],[k A A E,k A A I,k F R L,k L K G,k D E K,k F Q Q,k L K D]),
  ([N K M Q,P D G I,N M O Q,P D E I,P F G I,P A B D,N J K Q,N G L M,P F I L,P F J K,P B D F,P I L T,P D E G,P G J K],[k A A B,k A A I,k A A R,k F O S,k B K A,k B K I,k B S L,k D F K,k B J T,k B K G,k B S K,k D L M,k F T E,k F T A,k B O B,k J L O,k E O R,k F T G,k F D R,k E Q F,k Q A J,k B O J,k O S K,k O T Q,k B O I,k M L E,k J S S,k B O E]), ([N K L T,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k O G K,k O L G,k O R O,k Q A G,k D B J,k E A G,k F A F,k O S T,k O T M,k O T S,k O L I,k D B I,k B K A,k F S O,k L I T,k E S R,k Q A I,k E M E,k B J T,k F T A,k D E K,k I D L,k M J F,k E E E,k F T E,k E O S,k E B L,k A O J,k J L T,k A J Q,k E Q F,k A F K,k E E G,k K K J,k K K K,k B O J,k A F A,k I M T,k E A O,k E B A,k B O I,k E F T,k J L Q,k B M K,k O J T,k E K A,k Q A K,k D K G,k M D I,k O B J,k B L T,k D K E,k M R G]),
  ([P K M Q,P B D F,P G J K,N M O Q,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A Q,k Q A L,k D B J,k I M L,k I Q G,k M D I,k G I O,k I G K,k M B K,k D B I,k L M G,k I S K,k E A O,k E O J,k G R K,k L E R,k F B R,k F S K,k I I S,k E M E]), ([N F G I,P I L S,P F J M,P G I L,P L M O,P A B D,P B D F,P G S T],[k A A A,k A A B,k A A D,k A A K,k A A R,k Q A L,k A B B,k F S T,k E I O,k E M E,k A E D,k M A Q,k A E M,k G D A,k F S L,k O L I,k F T K,k L F A,k L J E,k J K T,k O J F]),
  ([P I L S,P B D F,P G J K,N M O Q,P A B D],[k A A B,k A A E,k A A G,k A A K,k A A Q,k A A R,k A B B,k Q A L,k Q A M,k B S L,k F R L,k D G Q,k G I O,k I G K,k L R A,k B S K,k I M S,k D G O,k I S K,k E A O,k E O L,k G R M,k G D D,k F D R,k B S M,k Q A J,k I M T,k E K D,k Q A O,k B F L,k I J F,k L F I,k L F T,k I K D,k F S R,k M R E]), ([P B D F,P G J K,N M O Q,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k M F D,k A B B,k Q A L,k Q A M,k Q A Q,k B S L,k D B J,k F R L,k A E D,k D G Q,k D J O,k G I O,k I G K,k I I D,k M A Q,k L T D,k B S K,k D B I,k D E K,k I M S,k M J F,k D G O,k M A F,k D I F,k D K R,k I S K,k E A O,k E B A,k D K D,k E B L,k D J B,k D I Q,k E O L,k G R M,k G S E,k D L F,k B L E,k G D D,k F D R,k F E J,k O B J,k D L G,k B L D,k B L I,k B L L,k B S M,k Q A J,k D B K,k F Q Q,k L T I,k F T E,k F T G,k F T J,k I M T,k G R G,k L T J,k E K B,k A J Q,k E Q F,k F B Q,k E S M,k L J E,k G D G,k L T M,k M Q S,k M Q T,k O J T,k F S L,k D J I,k E Q B,k J L D,k A I J,k I K D,k M K T])
]
private def rs29 : List (List Lit × List Cid) := [
  ([N G L M,P J K M,P F L T,P G J K,P G I L,N M O Q,P G I M,P M S T,P A B D,P D J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A R,k I M M,k Q A L,k Q A R,k J Q B,k L R I,k D J M,k I G K,k I J O,k L Q K,k M A Q,k D K F,k E A O,k E B R,k F T S,k G R G,k A L T,k E E E,k I B O,k I B T,k I D A,k F B S,k L R R,k L T R,k F F I,k F K K,k K S M,k M F A]), ([N I L S,P G J K,P A B D,N M O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k M F D,k Q A L,k Q A R,k B S L,k D B J,k L T D,k F R L,k L R K,k L T S,k D G Q,k D J O,k I G K,k I I D,k I J O,k M A Q,k B S K,k D B I,k D K D,k M D I,k D E K,k D L L,k D J T,k D I F,k E A O,k E B A,k E B R,k D L F,k D E L,k D L B,k G R M,k G S E,k D L G,k O D M,k F D R,k F E J,k O B J,k L T I,k Q A J,k D B K,k F L E,k F Q Q,k G R G,k G T M,k L T J,k B M G,k L T E,k F B Q,k F D E,k D T L,k E T A,k E S M,k F F K,k F K Q,k B M A,k D K T,k L T M,k G A O,k E F R,k Q A S,k D A M,k G G Q,k I O G,k O D L,k F J R]),
  ([P G L M,P G I L,P G S T,P I L S,P D F I,P A B D,P L M O],[k A A D,k A A G,k A A I,k A A Q,k A A R,k D E K,k I O G,k I D L,k F J R,k A Q L,k K J A,k E E E,k G A F]), ([N L M Q,N E G I,N M O Q,P A B D,P G J K,P E F G,N G L M],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A R,k D L J,k Q A L,k Q A T,k E R J,k F E B,k F J A,k F O S,k L L A,k D T B,k E G R,k F Q D,k F D A,k A A J,k D F F,k L Q K,k M B J,k M F O,k D E M,k D F E,k F T S,k G B L,k G L O,k G G I,k F D E,k F D F,k E E E,k D Q E,k I B O,k I D A,k I D D,k I G B,k F B S,k D G I,k F K K,k M E I,k L S L]),
  ([P F G L,N Q R T,P I L S,N D L M,N M O Q,N B D I,P B E G,P D E L,N L S T,P A B D,N F G I,P G I L,P G L T],[k A A D,k A A K,k B F I,k M F O,k E T A,k A T J,k G L M,k G Q A,k A T I,k B A A,k E A I,k E A J,k O D T]), ([N B D G,P G I L,P G S T,P A B D,P I L S,N M O Q,P B E G,N F G I,P G L T,P L M Q,N G L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A Q,k Q A L,k A E F,k E E O,k E E E,k E T A,k L R K,k I F B,k I I D,k M A Q,k A K K,k A Q J,k A J S,k I B T,k D J Q,k G A J,k D K F,k M E K,k D K B,k Q B D,k D L E,k O M O,k I O Q,k A J F,k A T K,k G Q E,k F A Q,k L E R]),
  ([N L S T,P G I L,P I L S,N F I K,P A B D,N E G I,N F G K,N M O Q,N F I L,N G L M,N D G L,N D G S,P L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k Q A L,k D S F,k F B O,k F J J,k F J S,k M E K,k D K F,k G O E,k A B D,k I Q E,k D J R,k K J E,k G D I,k D K B,k D L E,k I O Q,k D S K,k E F Q,k A B J,k A F S,k I S I,k G D M,k G A J,k G I K,k O B M,k E K Q,k E L R,k I Q G]), ([P G I L,P G J K,P A B D,N M O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k Q A L,k Q A R,k Q A T,k B S L,k D B J,k F R L,k A A L,k I G K,k I I D,k I J O,k I K M,k L Q K,k L R A,k M F O,k B S K,k D B I,k I M S,k E A O,k E B A,k E B R,k E D E,k G R F,k G T L,k G T S,k I A G,k Q B A,k E G R,k F B O,k E T A,k I Q E,k Q B B,k I I O,k Q B E,k E B L,k F T R,k G A F,k A K M,k K I R,k K J A,k F E R,k Q B F,k I O I,k G I M,k I M J,k I S I,k M D I,k E F S,k E F T,k A S D,k J T S,k G A Q,k F F K,k E G A,k J O R,k J T T,k E B F,k F Q Q,k K L M]),
  ([P G J K,N M O Q,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A Q,k Q A L,k Q B G,k B S L,k I G K,k M B K,k F D A,k Q A J,k B S K,k E A O,k G R K,k G R M,k L M G,k F D R,k M D I]), ([P D G L,N G J K,P A B D],[k A A A,k A A B,k Q A L,k M A Q,k O T M,k O Q D,k O Q R]),
  ([N G I L,N M O Q,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k Q A L,k Q B I,k D B J,k F R L,k B R D,k F M E,k A A L,k D G Q,k G J A,k F M R,k Q B J,k I O S,k L K I,k B R B,k I I Q,k D G O,k D S F,k E E O,k E B M,k A B D,k I S M,k A K M,k E Q Q,k E Q T,k K M O,k D B M,k G D L,k E B F,k I Q E,k J O R,k E L F,k F F K,k L K F]), ([N M O Q,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k M F D,k Q A L,k Q B I,k Q B K,k F R L,k L R K,k A A J,k M A Q,k B O L,k F M R,k Q B J,k B O O,k D E K,k D J Q,k D J T,k I O O,k A Q L,k A Q T,k D K B,k D L D,k E Q G,k E Q R,k E Q S,k D L G,k I Q E,k I O Q,k L R O,k L T I,k O G T,k D L E,k O J L,k M E K,k B G F,k I J F,k B F F]),
  ([N G J K,P G I L,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k Q A L,k Q B J,k Q B L,k B O O,k F M R,k A A L,k D J O,k M A Q,k D K I,k A Q T,k I Q O,k O L A,k D K R,k E Q R,k L R J,k I O Q,k I M E,k D L E,k M E Q]), ([P J K Q,P L M S,P G I L,P M O Q,P K Q T,N L M Q],[k A A A,k A A G,k A A M,k L R O,k I O Q,k A A L,k I M E,k D L E,k M E Q]),
  ([P I L M,N E L M,N D G M,N J K Q,P A B D,P G I L,P L M S],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k Q A L,k Q B L,k G I L,k I M E,k A A J,k A A L,k I S I,k D M I,k I O J,k M E Q,k E F Q,k I M D,k M B T,k K A F,k K S D,k F F G,k E B J,k G S Q]), ([N D G L,P G I L,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A Q L,k O L G,k Q B L,k Q B M,k D B J,k A A L,k E E E,k D J O,k I I D,k I K M,k M A Q,k D K I,k L Q O,k L R A,k D B I,k I O J,k I Q L,k I Q O,k E B A,k O L A,k D K R,k G A B,k G A F,k E R I,k F L A,k G S E,k K A A,k I O G,k F E L,k B D S,k Q B O,k K A E,k E B M,k K I T,k Q B Q,k E S A,k F E O,k F J Q,k L R J,k G A K,k G E D,k K I R,k F K J,k E F F,k L T T,k I G B,k L T R,k D R G,k G Q J,k G Q Q,k F A K,k F B I,k K A B,k O K B,k E D E])
]
private def rs30 : List (List Lit × List Cid) := [
  ([P G I L,P A B D],[k A A A,k A A B,k A A K,k Q A L,k Q B L,k Q B R,k M A Q,k O T S,k O M O,k O O F,k B F J,k I G B,k G Q J,k E A I]), ([P D G L,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k Q A L,k Q B J,k Q B L,k Q B S,k A A L,k D G Q,k D J O,k I I D,k M A Q,k M B K,k B S L,k I D F,k I G K,k I J O,k L Q F,k L Q K,k D K I,k B R D,k F D A,k F G R,k F M E,k L K E,k I Q O,k E B A,k O T S,k B S K,k E A O,k F T S,k D K R,k M E D,k D I I,k F K J,k F Q T,k F M B,k A J B,k O M R,k G D T,k G R K,k G R M,k E E I,k D I Q,k I G B,k I F R,k F D S,k L M J,k D R G,k K T O,k D J I,k G O O,k M E Q,k E T G,k I E K,k O R F]),
  ([P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k Q A L,k Q B L,k Q B S,k Q B T,k A A L,k D J O,k G J A,k M A Q,k D K I,k B R D,k E Q K,k I Q O,k O L A,k D K R,k B R B,k E R I,k E E Q,k F T M,k I S M,k L Q F,k L Q G,k E Q R,k M E Q,k I O Q,k D L E]), ([P M S T,P G L M,N G L O,P L M S,P F G I],[k A A K,k Q D A,k I K F,k L Q G,k D M S,k E T K,k G O O]),
  ([N D G L,P I L M,P L M S,P M O Q,N G L O,P F G I,N G I M,N F L O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k Q D A,k D S G,k E R L,k I J D,k D E K,k A A L,k D M S,k D O B,k D O D,k E R I,k E S Q,k F L A,k G J J,k J M I,k J T L,k Q D B,k A R D,k J M E,k F F G,k B E Q,k D T J,k M E Q,k E R G,k J D D,k L A L,k L K E,k A D L,k F G A,k I O Q,k B S T,k E Q R,k F I I,k B S S,k I S G,k I S O,k G I F,k E T G,k K T O]), ([N Q R T,P G K O,P L M S,P I L M,P B D G,N F I J,N E F G,N G J K,N E K Q,N E J Q],[k A A A,k A A G,k A A I,k E T B,k F G A,k F F O,k I O Q,k I J T,k E Q R,k B S S,k J E L,k E T G,k G M S,k K T O]),
  ([N G J K,N J O Q,P L M S,P I L M,P M O Q,P D G L,N F L O,N D L O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k Q D A,k D B J,k D E K,k F M R,k A A L,k D M S,k D M T,k D O B,k D O D,k D O F,k F O I,k K D O,k L A L,k G T I,k D O O,k G K K,k J O A,k K A J,k K A K,k F D S,k B E J,k B E M,k D T J,k K A T,k A D M,k D O M,k G K D,k F I T,k J M O,k E T B,k Q D E,k M E Q,k G J D,k I L A,k I O T,k K T M,k F O A,k F D O,k J A T]), ([N F I L,N E F G,N B D I,P G J O],[k A A I,k Q D A,k F A F,k K T M,k I R E,k D S M]),
  ([N G I L,P L M S,P M O Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k Q D A,k D B J,k B R D,k F D A,k F G R,k F M E,k A A L,k A A S,k D M S,k D M T,k D O A,k D O B,k D B I,k B R B,k I F D,k I L S,k I Q O,k B Q D,k F M B,k F L T,k D E Q,k G S I,k D B O,k D E O,k I Q F,k G R I,k Q D D,k Q D F,k G R L,k L K E,k F D O,k F F G,k F K J,k J L R,k J O B,k G Q L,k G K K,k D Q E,k J E G,k Q D G,k B A A,k I A K,k F B J,k D O I,k G J R]), ([N F G J,N I K Q,N B M O,N B D I,P F J K,N E F G],[k A A A,k A A B,k A A D,k A A M,k Q D A,k D S M,k D B J,k B F A,k E T A,k D O O,k I R E,k D B I,k A M J,k F A B,k A L R,k G E J,k G T J,k A B A,k F L T,k D Q T,k J K I]),
  ([P F G J,P D F L,P L M S,N L M O,P G J O,P G J K],[k A A B,k Q D A,k L A E,k G T Q,k G J R,k D O G]), ([N Q R T,N D I K,N I L S,N J Q R,N J K Q],[k A A G,k A A K,k Q D A,k F F O,k F R B,k D O B,k L T R,k K F A]),
  ([P I K O,P E G K,P G J R,P L M S,P B D L,P M O Q,N J K Q,P I J Q,P B D I],[k A A A,k A A G,k A A K,k A A M,k M F D,k Q D A,k Q D I,k D B O,k A E I,k A A J,k D K I,k A A L,k D M T,k D O B,k D K J,k G O K,k I Q O,k D D K,k J K B,k J K G,k B B E,k G R F,k G R G,k L T L,k L T M,k Q D L,k M E Q,k G L B,k M B A,k J S A,k K B I,k L L R,k B E K,k F F R]), ([P B D F,P G J R,P L M S,P M O Q,P G J Q,P F G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k Q D A,k Q D I,k D B J,k A A L,k D O A,k D O B,k G J L,k I J D,k D B I,k I Q O,k G S B,k L R J,k D I I,k E A D,k F F G,k F K J,k F M R,k D I G,k I T I,k J K R,k J L R,k G J Q,k B T I,k F E G,k G J R,k Q D K,k L A D,k L A F,k L A G,k A L O,k D A F,k F D S,k A M J,k D O L,k D A E,k D O O,k B R T,k B O R,k Q D M,k D D T,k F L T,k D D S,k G J T,k E Q M]),
  ([N E F G,P L M S,P M O Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k A A R,k Q D A,k Q D I,k D B J,k E T A,k A A J,k A A L,k A A S,k D M T,k D O B,k D B I,k I J D,k D M I,k G O K,k I F E,k I Q O,k D Q D,k D Q A,k F Q L,k L R J,k G L G,k D I I,k E A D,k F F G,k F K J,k F M R,k D I G,k I T I,k J L R,k G M A,k G R L,k F B B,k F D O,k Q D K,k E T D,k E T E,k Q D O,k D O G,k D O J,k G T J,k G T L,k K G S,k K B M,k F L T,k B O R,k G L A,k G L B,k L T M,k D M J,k M E Q,k F R A,k F R B,k Q D L,k L S D,k G K J,k Q D J]), ([P D I J,P L M S,P M O Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k Q D A,k Q D I,k Q D Q,k A R L,k D B J,k G F E,k G K G,k A Q E,k A A L,k D M S,k D M T,k B O O,k D B I,k D O R,k A Q F,k G O K,k I F E,k I Q O,k G O L,k G O Q,k I E M,k A D E,k A F J,k K E J,k F G G,k B F A,k F I E,k A B E,k I Q T,k D I I,k E A D,k K B T,k K D T,k D R E,k D S Q,k I T I,k G Q F,k G L B,k F J M,k M E Q,k J K J,k F R B,k F B S,k I E I])
]
private def rs31 : List (List Lit × List Cid) := [
  ([P G I K,P I K O,P E F G,P L M S,N J K Q,N G M O,N L M O,N D M O],[k A A B,k A A D,k A A K,k A A M,k Q D A,k L K K,k K E I,k D M S,k D O B,k D A M,k D O K,k J K M,k D A L,k G K D,k F A Q,k G Q D,k J M I,k K T K,k F F G]), ([P J K O,N F G M,P L M S,P G I L,N G M O,N J K Q,N L M O],[k A A A,k A A D,k A A K,k Q D A,k K T K,k L R J,k D M S,k F A Q,k I B S,k J K M]),
  ([P I K Q,P K Q R,P L M S,P B D I,P G I L,N G M O,N J K Q,N L M O,P E F G,P G I M],[k A A B,k A A G,k A A K,k A A M,k A A R,k Q D A,k I M B,k L T R,k M A D,k A A J,k D M S,k D O B,k B R F,k M F O,k D M I,k B R S,k G Q A,k G Q D,k F I T,k Q D T,k F F G,k J L B,k J M I,k I B S,k I D O,k L S D]), ([N J K Q,N Q R T,P E F G,N L M O,N B M O,P L M S,N G M O,N D M O,P B D I,P G I L,P G I M],[k A A D,k A A E,k A A G,k A A K,k A A M,k Q D A,k F R B,k B O O,k F O I,k F Q B,k A E J,k A A J,k D M S,k D O B,k Q E A,k G O L,k G O Q,k G O S,k F G I,k F G M,k B F A,k F I R,k Q D S,k F E L,k F J M,k J M G,k G Q F,k D S Q,k I Q T,k G K D,k J J T,k F I T,k G F M,k L O E,k L O F,k L R T,k K E O,k F F O]),
  ([N Q R T,P L M S,P B D I,N L M O,P E F G,N B M O,N G M O,N D M O,P G I L,P G I M],[k A A A,k A A G,k A A I,k A A K,k A A M,k Q D A,k Q E B,k F S E,k D O D,k D O F,k D I I,k I O Q,k G T I,k L R J,k F G A,k G K K,k B E M,k K A K]), ([P L M S,P M O Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k M F D,k Q D A,k Q D I,k Q D Q,k Q D R,k A A J,k D K I,k A A L,k A A S,k D M S,k D O B,k B O O,k D O O,k D K J,k G O K,k I F E,k I O J,k I Q K,k I Q O,k G O L,k B S K,k F G G,k F G J,k F I A,k G O S,k I Q F,k Q E D,k F I O,k M E Q,k D M B,k I M E,k D M A,k E L O,k E S A,k L R J,k A G D,k G K M,k F F G,k F K J,k G L B,k L T L,k L T T,k J M I,k G Q L,k K B I,k F I E,k I D Q,k D Q E,k B E K,k D T I,k K B Q,k F I T,k F F R,k I T O,k J L B,k G L O,k G D Q,k L K K,k L Q L,k E R T,k L S M,k J J I]),
  ([N I K O,P G K Q,N L M S,P E F G,N B M O,P G K O],[k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k M F D,k Q D A,k B Q G,k F Q E,k M D D,k D D T,k F E L,k F J M,k F L T,k F Q G,k D M S,k D O A,k D O B,k B O Q,k B Q I,k D E E,k L S A,k I F F,k M E D,k G Q F,k J M G,k G O R,k F Q K,k B R Q,k F G J,k B F A,k D S Q,k I Q T,k J J T,k J K A,k F J D,k G F L,k B Q R,k L M E,k L S Q,k K I A,k F F R]), ([N G L M,N F G I,N L M S,P I K Q,P G I M],[k A A A,k A A G,k A A Q,k M F D,k B Q R,k L M B,k D B S,k M E B,k M A B,k L K S,k L R O,k F G O,k D I L,k L S T,k F R E]),
  ([P E F G,N L M S,N B M O,N A M O,N I M O,P G K L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k M F D,k Q D A,k O J B,k M D D,k A A L,k A A S,k D M S,k D O A,k D O B,k M E D,k G O S,k G Q L,k G S B,k D F F,k F J S,k F M E,k L R Q,k B G B,k F I R,k F I S,k A S T,k D Q E,k D Q K,k D F E,k G O L,k D I O,k E A E,k F F I,k B F A,k Q E F,k D Q I,k F I A,k F I E,k F R E,k I T I,k J M I,k J K G,k J K E,k A F O,k F E M,k Q E G,k G L L,k F J D,k J D O,k J K A,k D R E,k I Q T,k J K J,k D S Q,k F B T,k G L R,k L S T]), ([P E F I,P D G J,P I K O,N I K R,N B M O,N E F G,P G J Q,N I O Q,N D M O],[k A A K,k Q D A,k E A F,k K D R,k L B G,k D S M,k E T E,k I R E,k K I D,k J K B]),
  ([P F I K,P E G I,N B M O,P D F L,P B E G,N L O Q,P I K Q,N D M Q],[k Q D A,k L D G,k K G T,k J J S,k D O I]), ([N I L M,P I K Q,N E F G,N D M O,N B M O,N G I K,N L M S],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A Q,k M F D,k Q D A,k D E R,k L S S,k D B S,k M D D,k D D T,k A A L,k M E B,k A A S,k D M T,k D O B,k D Q A,k L T M,k L T T,k M E D,k L R O,k D Q D,k G L G,k D I L,k F F I,k F M S,k F R E,k J L B,k J L R,k G R L,k L S T,k D Q I,k F D Q,k B Q M,k F B T,k B Q L,k Q E K,k E T I,k F A D,k J K D,k Q E J,k L B G,k L B I,k A Q D,k E T E,k D O O,k L M A,k J K B,k F F R,k K I B]),
  ([P I K Q,N F M Q,N D M O,N B M O,N L M S,N E F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k Q D A,k E T A,k M D D,k D D T,k A A L,k D M T,k D O A,k D O B,k L D J,k M E D,k K E B,k Q E L,k F M E,k L R Q,k G R E,k G T K,k F F I,k B B E,k D O G,k J K R,k J L R,k F D T,k J J S,k L D E]), ([N I K Q,N L O Q,P F G I,N B M O,N K Q R],[k A A A,k A A B,k A A K,k Q D A,k D E E,k F E M,k F M A,k D B J,k D M T,k D O B,k D E B,k B D J,k D B I,k J L R,k G R D,k G T J,k F D G,k D O G,k L D B,k J J S]),
  ([P M O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k Q D A,k Q E E,k A A L,k D O B,k F O K,k M D D,k M E B,k G J K,k G O K,k I F E,k I Q K,k M E D,k D Q A,k Q E I,k L R Q,k G L G,k E T A,k F F I,k Q E O,k J L R,k Q E M,k A Q B,k B M R,k A O O]), ([N E J K,P L S T,N B L M,P I J M,N D M O,P B D I,N K Q R,N F L M,N D L M],[k A A A,k A A G,k A A I,k A A K,k A A Q,k A A R,k M F D,k Q D A,k Q E Q,k F F I,k D K M,k A A S,k D M S,k D O D,k D S L,k E M A,k E S T,k L R Q,k L R R,k F F F,k K G J,k K G L,k D E K,k D L I,k G K O,k I O L,k D Q G,k B E R,k D T K,k G J I,k A D J,k F F T,k F L E,k F G D,k J Q J,k J J K,k G F G,k A D L,k L T G,k L T I,k L T J,k L T S,k F G B,k F K Q,k D M Q,k J B Q,k I L D,k F A R,k L B F])
]
private def rs32 : List (List Lit × List Cid) := [
  ([N K Q R,N E I K,P B D I,N D L M,N B L M,N D M O,P L O Q],[k A A A,k A A B,k A A G,k A A K,k A A Q,k A A R,k Q D A,k Q E Q,k D K M,k A A S,k D O B,k D O D,k D L J,k F E K,k K G K,k K G L,k I L R,k D B K,k D Q M,k F G A,k M E K,k Q E R,k J J L,k J O B,k F Q Q,k G K M,k L T O]), ([P K M O,N J L O,N D I J,P I L S,N D I K,N F I K,N G I K,N E J K],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k Q D A,k Q E Q,k L R L,k A A J,k F F G,k D K L,k A A S,k D M S,k D M T,k D O E,k F F E,k I O O,k D K K,k G T G,k I O D,k I Q G,k G O F,k D Q Q,k F A A,k F B R,k J Q D,k J Q E,k G Q I,k G R F,k A G M,k F E D,k L K E,k K T Q,k F I G,k J E Q,k E T F,k E T M,k K T O,k L L I]),
  ([N E G I,P K Q R,N E J Q,P I M S,P F G I,P I K M,N I M Q,N I K Q],[k A A D,k A A E,k A A K,k A A R,k Q E Q,k F D E,k F B S,k F B Q,k A A J,k F R L,k I J G,k I J J,k I J A,k K S T,k M D O,k I L O,k F F O,k L S K]), ([N G L S,P G M O,P K Q R,P Q R T,P G J K,P D F G,P B D F,P F J K,N D L M,P G K M],[k A A E,k A A G,k A A K,k A A M,k A A R,k Q D A,k Q E Q,k A E Q,k M D D,k L O D,k D O B,k G K F,k D A M,k F Q Q,k J R A,k K S M,k F F G,k G J M,k L M T,k L Q M,k M D R]),
  ([N K M O,P Q R T,P K Q R,N E J Q,N E G I,P F G I,N I M Q,N I K Q,P G I K,N D L M],[k A A K,k A A M,k A A R,k Q D A,k Q E Q,k D O A,k E S R,k F Q F,k J S B,k K S T,k F E L,k I L Q,k I J B,k M D R]), ([P G J K,P E G I,N G I Q,P J Q R,P J K M,P F G I,P B E F,P G K M],[k A A E,k A A G,k A A K,k A A R,k Q D A,k Q E Q,k D M T,k F R L,k Q A J,k G L I,k G R F,k J L L,k L T M,k I B E,k B O R,k K T B,k E T D]),
  ([N G J K,P G K O,P B D F,P I J M,N G K Q,N D I J,N D L M,N J K Q],[k A A I,k A A K,k A A R,k Q D A,k Q E Q,k F D J,k F I I,k A E D,k D M T,k J K Q,k J R T,k E T G,k F O D,k K T O,k I K Q,k L T J,k J K L,k G J O]), ([N D L M,P B D F,P K Q R,P F G I,N I M Q,N I K Q,P J K M,P G K M,P I K M,N Q R T],[k A A A,k A A D,k A A G,k A A K,k A A M,k Q D A,k D B K,k J S Q,k I O Q,k A E A,k D M T,k D O A,k D O B,k J S A,k J S B,k J S D,k F D S,k B D M,k B E G,k F F B,k F F O,k I J L,k B Q I,k Q F F,k Q F E,k F B Q,k Q F A,k M A B]),
  ([P D L M,N I K Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k Q D A,k Q E Q,k D B J,k I F B,k A A S,k D O A,k F R L,k D B I,k D L J,k G S B,k G K T,k F E R,k D Q K,k I T G,k J G R,k D T E]), ([N I K Q,P F G I,P J K M,P G K M,N Q R T,P K Q R,P I K M,P F K M,N K M Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k Q D A,k Q F I,k D D L,k L R S,k D D F,k I O Q,k A A S,k D M S,k D O B,k D O T,k J S Q,k Q F G,k F R S,k J R R,k J S D,k D O G,k G L E,k D Q F,k B E G,k G T J,k J S G,k K G Q,k F F O,k F B S,k B Q I,k Q F E,k E T G,k F I I,k J K Q]),
  ([N G J K,N D L O,P G K O,P I J M,N D I J,N D L M,N J K Q],[k A A K,k Q D A,k B S T,k F I I,k D M S,k B S S,k J K Q,k Q F F,k E T G,k D O G,k K D J]), ([P F G I,N Q R T,P J K M,P G K M,P E K M,P F K M,P K Q R,P I K M,N K M Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k Q D A,k Q E Q,k Q F J,k D B K,k I O Q,k A A J,k D M T,k D O B,k D O D,k F R L,k D B S,k D E D,k I E I,k L S G,k L T R,k G S T,k D E K,k D E A,k A R L,k D O Q,k J Q J,k I J L,k A G E,k G K M,k G K T,k G L D,k J S A,k J S D,k F D S,k B E F,k F F J,k Q F K,k F F O,k J S O,k L K D,k D O L,k G K A,k J O O,k B R O,k I J G,k D F R,k L S K,k E Q M,k M E I,k I J K,k M A L]),
  ([N D L M,N Q R T,N K M O,P K Q R],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k Q D A,k Q E Q,k I O Q,k A A J,k D K G,k A A S,k D M S,k D O B,k D O D,k E S R,k F F T,k F L E,k F O L,k F Q F,k F Q Q,k G S T,k D E K,k J R R,k J S D,k Q F L,k B A Q,k D Q F,k B E F,k D T G,k F F G,k B F B,k E M E,k E T A,k F G I,k F G Q,k F B M,k F F O,k B F A,k F I I,k J R M,k L E B,k L S F,k L T M,k J S O,k F J G,k B R E,k D O L,k G L M,k G K A,k G K F,k J K M,k J O O,k A D K,k F A Q,k I M G,k J R B,k K S M,k K S R,k K T F,k D O J,k I O E,k G F S,k G J O,k F S D,k L S K,k F A J,k D R R,k L R E,k L E Q,k G E F]), ([P D L M,P B I L,P K Q R],[k A A E,k A A G,k A A R,k Q D A,k Q E Q,k Q F I,k F R L,k I E I,k G K T,k D O Q,k A G D]),
  ([P I K Q,P B D G,P A E J,P K Q R,P Q R T,P E K M,P O R T,P J K O,P G I L,P B D I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A R,k Q D A,k Q E Q,k M B B,k M B L,k I O R,k L T R,k D M S,k D O D,k F R L,k B R I,k G K B,k D E K,k B S I,k J K M,k J O O,k J Q J,k A D K,k F A Q,k G K M,k M D L,k M E I,k L E R,k L S L,k G F Q,k I J G,k E T A]), ([N F G I,P G J K,P K Q R,P M O T,P J K M,P Q R T,N D L M,P G K M,P I K M,N I K Q],[k A A D,k A A K,k A A M,k A A R,k Q D A,k Q E Q,k I M R,k F G M,k E M E,k E T A,k D M S,k D O B,k E S R,k J S M,k J R M,k J S D,k J K M,k F J G,k D T G,k F F G,k F A Q,k A D K,k J S L,k D O J,k Q F B,k G F M,k K S M,k I O F,k L R B,k M D R,k G F Q,k L E S])
]
private def rs33 : List (List Lit × List Cid) := [
  ([N D G I,N I K Q,N K M O,P K Q R,P F G I],[k A A G,k A A K,k A A M,k Q D A,k Q E Q,k E Q I,k Q F I,k D K G,k D O A,k D O B,k D O D,k F Q Q,k Q F M,k D D O,k A J T,k G S T,k J S D,k Q F D,k B E F]), ([P G J K,P K Q R,N K M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k Q D A,k Q E Q,k D B J,k I M Q,k A A S,k D M T,k D O B,k D O D,k F F T,k F O L,k F Q F,k F Q Q,k F R L,k F S B,k D B I,k G S T,k Q A J,k D E K,k D Q O,k J J A,k Q F O,k J S D,k J S O,k J S Q,k Q F M,k D T G,k F F G,k D O L,k D O O,k D M M,k M D M,k Q F Q,k Q F R,k Q F S,k G J T,k G K A,k G K B,k F B S,k L T F,k J R S,k M D R,k F M J,k M B E]),
  ([P K Q R,N K M O],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k Q D A,k Q E Q,k Q F T,k I O Q,k A A S,k D M S,k D M T,k D O D,k F F T,k F O L,k F Q F,k F Q Q,k F R L,k B S T,k F D J,k F I I,k G S T,k D B K,k D E K,k B S S,k B B B,k D Q O,k J J A,k Q F O,k J R S,k J S A,k J S Q,k F M J,k F D S,k D O O,k J K Q,k Q F F,k G K O,k E T G,k D O G,k J R J]), ([N I L S,P D M O,P O Q T,N D I M,P J K Q,P I J M],[k A A A,k A A G,k A A K,k A A Q,k A A R,k Q D A,k L T G,k L T S,k D O D,k A S B,k K F D,k A S A,k F G B,k D Q B,k D M Q,k G L F]),
  ([P B D F,P F G J,P D J M,P J K M,P I L S,P D F I,N B L O,P F K O],[k A A E,k A A I,k A A R,k Q D A,k Q E Q,k G J O,k J J Q,k F R L,k D E K,k K S O,k K S R,k F O D,k A O B,k G K R,k D O S]), ([N E F G,P J Q R,P D J M,N D I M,N D L M,P G K M,P J K M,P I L S,P D F I,N B L O,P F K O,N G J K],[k A A G,k A A Q,k A A R,k Q D A,k Q E Q,k E T B,k I E Q,k Q G D,k D O G,k D O J,k J R I,k J R J,k F O D,k D S O,k G K R,k I B B,k I R Q,k F B A]),
  ([P E F G,P F G I,P I J M,N G J K,N D L M,N I L R,P E K Q,P G K L,N D I J],[k A A G,k A A K,k A A Q,k A A R,k Q D A,k Q E Q,k I Q E,k D M S,k D O D,k G O L,k G O S,k J K Q,k J R M,k L L E,k B G F,k F I K,k F J G,k K E Q,k O F T,k G K F,k D S R,k I Q T]), ([N E F G,N G J K,N Q R T,P D J M,P J K M,P I L S,P D F I,N B L O,P F K O,N D I M,N D L M,P G K M,N D I Q],[k Q D A,k E T B,k Q G E,k Q G D,k F O F,k D O G,k K G M]),
  ([N G J K,P I L S,P D G I,N D L M,N I L R,P E K Q,N Q R T,P J K M,P D F I,N B L O,P F K O,N D I M,P G K M,N D I Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A Q,k Q D A,k Q E Q,k D B M,k J R L,k B T M,k L R L,k D M S,k D O D,k E S F,k I Q E,k B M D,k D E I,k K F I,k J R E,k Q G G,k A T F,k J K Q,k Q G F,k B G F,k F I K,k F G Q,k O F T,k G K A,k D S R,k I Q T]), ([N D L M,P J K M,P G K M,P E K M,N K Q R,P O Q T,P I K M,P F K M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k M F D,k Q D A,k Q E Q,k D B K,k J S Q,k L R K,k D L A,k A A L,k D M S,k D O A,k D O B,k D O D,k D O E,k E S R,k D O O,k D J S,k J R R,k J S B,k J S D,k G T G,k D E K,k A E I,k F R T,k F B G,k F F I,k J Q J,k L R O,k L R Q,k L R R,k G K L,k G O I,k G O J,k G K O,k G M K,k Q E S,k B E A,k Q G B,k G K M,k M E K,k F F B,k F G A,k G K Q,k K F D,k I L E,k I M G,k J O F,k J O O,k Q G I,k J R K,k L K D,k D O L,k G K A]),
  ([N K M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A Q,k A A R,k Q D A,k Q E Q,k Q G A,k F F T,k F L E,k F O L,k F Q F,k F Q Q,k F R L,k F S B,k D E K,k Q G J,k G K T,k I F B,k I T I,k L R O,k E A E]), ([P I L S,N K M Q,N M O R,P F J M,P G L S,P D F G,P G I L,P B D G],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A Q,k A A R,k Q D A,k Q G K,k G T L,k G K A,k F R M,k D F I,k D M S,k D O B,k D K L,k I O L,k E T A,k F G I,k A Q F,k D S B,k D K K,k F F E,k G Q A,k A Q E,k G S O,k J L B,k J M I,k D O O,k I M A,k G E S,k G F A,k G F B,k E L L,k E R R,k F J A,k K T G,k A G A,k G K J,k M E K,k F R J,k G K S,k M D K,k K F K,k L R T,k F F O]),
  ([P G K M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A Q,k A A R,k Q D A,k Q G K,k A A J,k I O D,k A A S,k D M S,k D O A,k D O B,k B T S,k D K L,k I D K,k I G M,k I K A,k I O L,k L K G,k L O D,k I O B,k G S B,k B T R,k D K K,k D O M,k B S O,k E S G,k F F E,k F K G,k D Q K,k G K F,k I M T,k A Q Q,k G S O,k J K R,k J M I,k G Q L,k F E F,k A Q E,k I A B,k A R J,k G K E,k D Q E,k F B A,k D O O,k Q G L,k L T J,k L T O,k O B J,k F R J,k B Q F,k E L L,k B B D,k G M J,k M D K,k B F S,k A G A,k F B Q,k E T A,k G K S,k L R T,k G L M,k K F K,k F J A,k F F O,k M E K]), ([N F L S,N E G I,P F G I,P Q R T,N O S T,N I O Q,P I Q S],[k M L S,k L G B]),
  ([N I L S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k A A R,k Q D A,k Q E Q,k Q G K,k Q G M,k D B J,k L T D,k A A L,k A A S,k D M S,k D M T,k D O A,k D O B,k F R L,k D K L,k I O L,k L T O,k O B J,k D B I,k M D I,k L T T,k G S B,k D K K,k G S E,k J L Q,k F D R,k F I Q,k F J K,k F L R,k F M O,k D Q K,k G S F,k M D S,k I B E,k G Q F,k B Q D,k G R D,k G R L,k F Q I,k A G K,k B Q B,k D T B,k F B Q,k D M Q,k G L K,k I S R,k L T M,k E T A,k G K S,k F D Q,k G T J,k K F J,k K F K,k K F M,k D O G,k F F D,k F F O,k D O L,k Q G O,k G J T,k G J S,k M A G,k M E K,k E Q O,k L B O]), ([N E G I,P F G I,P Q R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k A A R,k Q E Q,k Q G K,k Q G M,k Q G Q,k D B J,k D T B,k F D A,k L R K,k D M L,k F R L,k M D B,k D B I,k I J F,k D J Q,k D L Q,k B Q B,k M E K,k I J E,k D J K,k D E M,k F D R,k F D E,k G G D,k J A L,k I J G,k M D J,k G I I,k M A I,k L B O,k F D G])
]
private def rs34 : List (List Lit × List Cid) := [
  ([P E G I,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k Q D A,k Q G K,k Q G Q,k D B J,k A A L,k A A S,k D M T,k D O A,k D O B,k D K L,k I O L,k D B I,k G R F,k G S B,k D K K,k G R D,k F M E,k D Q K,k F L T,k M E L,k G M J,k I O K,k M D I,k F E J,k F F E,k I E G,k J O B,k D O Q,k G K M]), ([P Q R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k Q D A,k Q G K,k Q G M,k Q G Q,k Q G S,k D B J,k D M S,k I O L,k B T L,k B B B,k F D A,k Q G R,k D B I,k F D I,k M F O,k E T A,k B Q B,k G Q A,k G O S,k F J A,k F I Q,k M E K,k M D I,k I M J]),
  ([P K M Q,N E G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k Q D A,k Q G Q,k D B J,k B B B,k F B O,k F D A,k L R K,k A A J,k I I L,k I O M,k I Q G,k M D I,k D M S,k D O B,k D B I,k I Q E,k M F O,k M D A,k F D I,k F B R,k G S O,k I B M,k I I S,k B E E,k D T F,k F F G,k J K M,k E T A,k F F L,k I M O,k A D K,k F A M,k G Q A,k M D Q,k L E R,k K T F,k G F Q,k L R E]), ([N E G I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A R,k Q D A,k Q G K,k Q G M,k Q G T,k Q I A,k D B J,k D T B,k F B Q,k F D A,k A A J,k D M S,k D O A,k D O B,k I O L,k D A B,k F D R,k F I Q,k D B I,k F F E,k F O Q,k B B E,k I S R,k B Q B,k G S O,k G S G,k G K S,k G O S,k M D G,k D D O,k K F K,k E T A,k F D E,k F F O,k I J G,k L S K]),
  ([P F G J,P D F I,P G J K],[k A A B,k Q D A,k Q G Q,k G T Q,k K S J,k D O G,k G J O]), ([N K M Q],[k A A A,k A A B,k A A I,k A A K,k A A R,k Q D A,k Q G K,k Q G M,k Q G Q,k Q G T,k Q I B,k D B J,k A A J,k A A S,k D M S,k D M T,k D O B,k I O L,k E L J,k F D R,k F I Q,k D F I,k D B I,k G R F,k E S G,k F F E,k F K G,k F M O,k D M G,k G R D,k J O B,k G Q L,k B S L,k F L R,k D Q E,k B S K,k I E G,k I K R,k G L K,k D O Q,k J K S,k G K L,k Q I D,k D S M,k E T D,k L L B,k F F O,k K F K,k G K S,k A F L,k I S Q,k D O L,k F B F,k A L O,k I B D,k A O A]),
  ([],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k Q D A,k Q G K,k Q G Q,k Q I B,k Q I E,k D B J,k L R K,k A A J,k D M T,k D O B,k I O L,k M D I,k D B I,k M D A,k G R F,k G S O,k I E E,k I K L,k G R D,k I Q B,k F F G,k D O O,k L K E,k G K I,k F D I,k Q E T,k J K L,k I A F])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.leaf rs7)))) (.node (.node (.node (.leaf rs8) (.leaf rs9)) (.node (.leaf rs10) (.leaf rs11))) (.node (.node (.leaf rs12) (.leaf rs13)) (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16)))))) (.node (.node (.node (.node (.leaf rs17) (.leaf rs18)) (.node (.leaf rs19) (.leaf rs20))) (.node (.node (.leaf rs21) (.leaf rs22)) (.node (.leaf rs23) (.node (.leaf rs24) (.leaf rs25))))) (.node (.node (.node (.leaf rs26) (.leaf rs27)) (.node (.leaf rs28) (.leaf rs29))) (.node (.node (.leaf rs30) (.leaf rs31)) (.node (.leaf rs32) (.node (.leaf rs33) (.leaf rs34))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
  by_contra hnc
  have he0 : EvalCl fn [N I J K] := ⟨N I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [N J K L] := ⟨N J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P G I J] := ⟨P G I J, List.Mem.head _, p2⟩
  have he3 : EvalCl fn [P K L M] := ⟨P K L M, List.Mem.head _, p3⟩
  have he4 : EvalCl fn [N Q R S,N M O Q] := by by_contra hne; exact p4 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 10 11 12 <;> first | rfl | exact absurd ⟨N M O Q, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P I L O] := ⟨P I L O, List.Mem.head _, p6⟩
  have he7 : EvalCl fn [N B D E,N O R S] := by by_contra hne; exact p7 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne)⟩
  have he8 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p8⟩
  have he9 : EvalCl fn [N K O Q,N O Q R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 8 11 12 <;> first | rfl | exact absurd ⟨N K O Q, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [P K O Q] := ⟨P K O Q, List.Mem.head _, p10⟩
  have he11 : EvalCl fn [N M Q R,N J K M] := by by_contra hne; exact p11 ⟨(by cases hv : fn 10 12 13 <;> first | rfl | exact absurd ⟨N M Q R, by simp, hv⟩ hne), (by cases hv : fn 7 8 10 <;> first | rfl | exact absurd ⟨N J K M, by simp, hv⟩ hne)⟩
  have he12 : EvalCl fn [N M Q R] := ⟨N M Q R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 10 12 13 <;> first | rfl | exact absurd hv p12⟩
  have he13 : EvalCl fn [N M O S] := ⟨N M O S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 10 11 14 <;> first | rfl | exact absurd hv p13⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4.main
