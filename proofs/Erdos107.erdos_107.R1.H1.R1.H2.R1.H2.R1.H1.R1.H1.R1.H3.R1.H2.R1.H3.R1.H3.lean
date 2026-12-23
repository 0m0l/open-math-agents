import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.R1.H3`

Verified kernel-checked V16 Trie-LRAT refutation (1651 original clauses, 294
learned clauses, 8680 unit-propagation hints, max 88 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [N K O Q,N O Q R], [N K O Q], [P K O R], [N I L Q,N F G I], [N I L Q], [P J K O]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m2F A B D F, .m3F A B D F, .m1F A B D G, .m2F A B D G, .m3F A B D G, .m1F A B D I, .m2F A B D L,
  .m3F A B D L, .m1T A B E F, .m2F A B E L, .m1T A D E G, .m3F A D E L, .m1T A D F G, .m3F A D F G, .m1F A D F I,
  .m3F A D F I, .m1F A D G I, .m2F A D G L, .m3F A D G M, .m3F A D L M, .m3T A E F K, .m2F A F G I, .m3T A F G K,
  .m3F A F L M, .m3F A G L M, .m3F A I L M, .m1T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G, .m1T B D E I
]
private def sp1 : List (OrigSpec) := [
  .m1T B D E L, .m3T B D E L, .m1F B D F G, .m1T B D F G, .m1F B D F I, .m2T B D F I, .m3F B D F I, .m3T B D F I,
  .m3T B D F J, .m1F B D F K, .m3F B D F L, .m3F B D F M, .m3F B D F Q, .m1F B D G I, .m1T B D G I, .m3F B D G I,
  .m1F B D G K, .m3T B D G K, .m3F B D G L, .m2F B D G Q, .m3F B D G Q, .m1F B D I K, .m1T B D I K, .m3T B D I K,
  .m3F B D I Q, .m1F B D L M, .m3F B D L M, .m1F B D L Q, .m3F B D L Q, .m3T B E F G, .m1F B E F I, .m3T B E F K
]
private def sp2 : List (OrigSpec) := [
  .m1F B E G I, .m3F B E G I, .m1T B E I K, .m3T B E I K, .m2F B E I L, .m2T B F G I, .m3F B F G I, .m1F B F G K,
  .m2T B F I K, .m1F B F K L, .m2F B F L M, .m3F B F L M, .m2F B I L Q, .m3F B I L Q, .m1F D E F G, .m1T D E F G,
  .m2F D E F G, .m3F D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I, .m3F D E F I, .m3T D E F J, .m1F D E F K,
  .m2F D E F L, .m2F D E G I, .m3F D E G I, .m3T D E G I, .m1F D E G K, .m2F D E G L, .m1F D E I K, .m2F D E I L
]
private def sp3 : List (OrigSpec) := [
  .m1F D E L M, .m2F D F G I, .m2T D F G I, .m3F D F G I, .m2F D F G J, .m2T D F G J, .m1F D F G K, .m2F D F G L,
  .m2T D F I J, .m1F D F I K, .m1T D F I K, .m2T D F I K, .m3F D F I K, .m1F D F I L, .m2T D F I L, .m3F D F I L,
  .m3T D F I L, .m1T D F I Q, .m1F D F K L, .m1F D F L M, .m2F D F L M, .m3F D F L M, .m2F D F L O, .m3F D F L O,
  .m1F D F L Q, .m2F D F L Q, .m3F D F L Q, .m3F D F L S, .m2F D F Q S, .m2T D G I J, .m3T D G I J, .m3F D G I K
]
private def sp4 : List (OrigSpec) := [
  .m1F D G I L, .m3F D G I L, .m3T D G I Q, .m2T D G J M, .m3T D G J M, .m1F D G L M, .m2F D G L M, .m3F D G L M,
  .m2F D G L O, .m3F D G L O, .m3F D G L Q, .m2F D I K O, .m2F D I L M, .m3F D I L M, .m2F D I L Q, .m3F D I L Q,
  .m2F D J K L, .m3F D J K L, .m2F D M Q R, .m3F D M Q R, .m1F E F G I, .m1T E F G I, .m2F E F G I, .m2T E F G I,
  .m3F E F G I, .m1F E F G J, .m2T E F G J, .m1F E F G K, .m1T E F G K, .m3T E F G K, .m1T E F G L, .m3F E F G L
]
private def sp5 : List (OrigSpec) := [
  .m2F E F I J, .m2T E F I J, .m1T E F I K, .m1T E F I L, .m2F E F I L, .m2T E F I L, .m1T E F J K, .m2T E F J M,
  .m3T E F J M, .m1F E F K L, .m3F E F K L, .m1F E F L Q, .m1F E G I J, .m2T E G I J, .m3T E G I J, .m1T E G I K,
  .m2F E G I K, .m3F E G I K, .m3T E G I K, .m1T E G I L, .m2F E G I L, .m3F E G I L, .m1F E G I M, .m3T E G I M,
  .m2T E G J M, .m3T E G J M, .m1F E G K L, .m3F E G K L, .m2F E G L M, .m3F E G L M, .m3T E I J L, .m3F E I K L
]
private def sp6 : List (OrigSpec) := [
  .m2F E I L M, .m3F E I L M, .m2F E I L Q, .m3F E I L Q, .m2F E J K L, .m3F E J K L, .m2T E L M O, .m3F E M Q R,
  .m2T F G I J, .m3T F G I J, .m1F F G I K, .m2F F G I K, .m2T F G I K, .m3T F G I K, .m1F F G I L, .m2F F G I L,
  .m3F F G I L, .m1F F G I M, .m2F F G I Q, .m1F F G J K, .m1F F G K O, .m2T F G K R, .m1F F G L M, .m3F F G L Q,
  .m3F F I J K, .m2F F I J L, .m3F F I J M, .m1F F I K L, .m3F F I K L, .m2T F I K O, .m3F F I K R, .m2F F I L M
]
private def sp7 : List (OrigSpec) := [
  .m3F F I L M, .m2T F I L O, .m3T F I L O, .m2F F I L Q, .m3F F I L Q, .m2T F I M O, .m2F F I M Q, .m2F F I O Q,
  .m3F F I O Q, .m2F F J K L, .m3F F J K L, .m1F F K L M, .m2F F K M Q, .m2T F K O R, .m3T F K O R, .m2T F L M O,
  .m3F F L M O, .m3F F L M Q, .m2F F L O Q, .m3F F L O Q, .m2F G I J K, .m1T G I J L, .m1F G I K L, .m2F G I K L,
  .m3F G I K L, .m2F G I L M, .m2T G I L M, .m3F G I L M, .m3T G I L M, .m2T G I L O, .m3T G I L O, .m2F G I L Q
]
private def sp8 : List (OrigSpec) := [
  .m3F G I L Q, .m2T G I M O, .m2F G I M Q, .m2F G I O Q, .m2F G I Q S, .m2F G J K L, .m3F G J K L, .m3T G K L M,
  .m1T G K M O, .m2F G K M Q, .m2T G K M R, .m3T G K M R, .m2F G K O Q, .m2T G K O R, .m1F G L M O, .m2T G L M O,
  .m2F G L M Q, .m2T G L M Q, .m3F G L M Q, .m3T G L M Q, .m3T G L O Q, .m2T G L Q R, .m2T G M Q R, .m2F I J K L,
  .m3F I J K L, .m1T I K L M, .m1T I K L O, .m2T I K L Q, .m1T I K M O, .m2F I K M O, .m1F I K M R, .m2T I K M R
]
private def sp9 : List (OrigSpec) := [
  .m3T I K M R, .m2T I K O R, .m3T I K O R, .m2F I K O S, .m3T I K O S, .m2F I K R S, .m2T I K R S, .m1F I L M O,
  .m2T I L M O, .m3F I L M O, .m1T I L M Q, .m2F I L M Q, .m3T I L M Q, .m2T I L M R, .m2F I L M S, .m2F I L M T,
  .m2T I L M T, .m3F I L M T, .m3T I L M T, .m1T I L O Q, .m3T I L O Q, .m2T I L O R, .m3T I L O R, .m2F I L Q T,
  .m3F I L Q T, .m2F I L S T, .m3T I M O Q, .m3T I M O R, .m2F I M R S, .m1F J K L M, .m1F J K L O, .m1F J K M O
]
private def sp10 : List (OrigSpec) := [
  .m2T J K M O, .m2T J K M R, .m2T J K O R, .m3T J K O R, .m3T J K O S, .m2T J K R S, .m3T J K R S, .m2T J L M T,
  .m3T J L M T, .m1T J M O R, .m3T J M O R, .m2T K L M O, .m3T K L M Q, .m3T K L M T, .m2T K L O Q, .m1T K M O R,
  .m2F K M O R, .m3F K M O R, .m1F K O Q R, .m3F K O Q R, .m1F L M O Q, .m1F L M O R, .m3F L M O R, .m2T L M O T,
  .m2F L M Q R, .m2F L M Q S, .m1F L M Q T, .m1T L M Q T, .m2F L M Q T, .m3F L M Q T, .m1F L M R T, .m1T L O Q S
]
private def sp11 : List (OrigSpec) := [
  .m2F L O Q S, .m2F L O R S, .m2F L O R T, .m3F L O R T, .m2F L O S T, .m3F L Q R S, .m1F L Q S T, .m3F L Q S T,
  .m2F M O R S, .m2T O Q R T, .m2F O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I,
  .k5 A B D E J, .k5 A B D E K, .k5 A B D E M, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D G I, .k5 A B D G J,
  .k5 A B D G K, .k5 A B D I J, .k5 A B D I K, .k5 A B D J M, .k5 A B E F J, .k5 A B E F M, .k5 A B E G J, .k5 A B E I J
]
private def sp12 : List (OrigSpec) := [
  .k5 A B E J M, .k5 A B F G J, .k5 A B F I J, .k5 A B F J M, .k5 A B F K M, .k5 A B G I J, .k5 A B G J M, .k5 A D E F G,
  .k5 A D E F I, .k5 A D E F J, .k5 A D E F K, .k5 A D E G J, .k5 A D E G K, .k5 A D E I K, .k5 A D E J M, .k5 A D F G J,
  .k5 A D F I J, .k5 A D F K M, .k5 A D F K R, .k5 A D G I J, .k5 A D G J R, .k5 A D G K M, .k5 A D G K R, .k5 A D I L O,
  .k5 A E F G J, .k5 A E F I J, .k5 A E F J M, .k5 A E F K M, .k5 A E F L O, .k5 A E F M O, .k5 A E F O R, .k5 A E G I J
]
private def sp13 : List (OrigSpec) := [
  .k5 A E G J M, .k5 A E G J T, .k5 A E G K M, .k5 A E G L O, .k5 A E I K M, .k5 A E I L O, .k5 A E K M R, .k5 A F I L O,
  .k5 A F J O R, .k5 A F K O R, .k5 A G I L O, .k5 A G K M R, .k5 A J K O R, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J,
  .k5 B D E F K, .k5 B D E G I, .k5 B D E G J, .k5 B D E G K, .k5 B D E G M, .k5 B D E I J, .k5 B D E I K, .k5 B D E I M,
  .k5 B D E J M, .k5 B D E K M, .k5 B D E M O, .k5 B D F G I, .k5 B D F G J, .k5 B D F G K, .k5 B D F G L, .k5 B D F G M
]
private def sp14 : List (OrigSpec) := [
  .k5 B D F I J, .k5 B D F I K, .k5 B D F I L, .k5 B D F I M, .k5 B D F I Q, .k5 B D F I R, .k5 B D F J M, .k5 B D F K M,
  .k5 B D F K R, .k5 B D F L M, .k5 B D F L O, .k5 B D F M O, .k5 B D G I J, .k5 B D G I K, .k5 B D G J M, .k5 B D G K M,
  .k5 B D G K O, .k5 B D G K Q, .k5 B D G K R, .k5 B D G L O, .k5 B D G M O, .k5 B D G M Q, .k5 B D I K R, .k5 B D I L O,
  .k5 B D I O R, .k5 B D K M O, .k5 B D K M R, .k5 B D K O R, .k5 B D L M O, .k5 B E F G J, .k5 B E F I J, .k5 B E F I K
]
private def sp15 : List (OrigSpec) := [
  .k5 B E F J M, .k5 B E F J R, .k5 B E F K M, .k5 B E F L O, .k5 B E F M O, .k5 B E G I J, .k5 B E G I K, .k5 B E G J L,
  .k5 B E G J M, .k5 B E G K M, .k5 B E G K R, .k5 B E G L O, .k5 B E G M R, .k5 B E G O R, .k5 B E I J M, .k5 B E I J R,
  .k5 B E I K M, .k5 B E I K R, .k5 B E I L M, .k5 B E I L O, .k5 B E K M R, .k5 B E K O R, .k5 B F G I J, .k5 B F G I K,
  .k5 B F G J M, .k5 B F G K M, .k5 B F I K M, .k5 B F I K R, .k5 B F I L M, .k5 B F I L O, .k5 B F J O R, .k5 B F K M R
]
private def sp16 : List (OrigSpec) := [
  .k5 B F K O R, .k5 B F K R T, .k5 B G I J M, .k5 B G I J R, .k5 B G I L M, .k5 B G I L O, .k5 B G I M S, .k5 B G I R S,
  .k5 B G J M R, .k5 B G J O R, .k5 B G J R S, .k5 B G K M R, .k5 B G K O R, .k5 B I K O R, .k5 B J K O R, .k5 B K L M Q,
  .k5 D E G I J, .k5 D E G I K, .k5 D F G I J, .k5 D F G K M, .k5 D F G K R, .k5 D F G Q R, .k5 D F I K R, .k5 D F I L M,
  .k5 D F I L O, .k5 D F I M O, .k5 D F J M R, .k5 D F K M R, .k5 D F K O R, .k5 D F L M O, .k5 D F L O R, .k5 D F M O R
]
private def sp17 : List (OrigSpec) := [
  .k5 D G I K M, .k5 D G I L M, .k5 D G I L O, .k5 D G J M R, .k5 D G K M O, .k5 D G K M R, .k5 D G K O R, .k5 D G L M O,
  .k5 D G L O R, .k5 D G M O R, .k5 D I K M R, .k5 D I K O R, .k5 D I K R S, .k5 D I L M T, .k5 D I L O R, .k5 D I L O T,
  .k5 D J K M O, .k5 D J K O R, .k5 D K L M Q, .k5 D L M O R, .k5 E F G I J, .k5 E F G J M, .k5 E F G J R, .k5 E F G K M,
  .k5 E F G K R, .k5 E F G L O, .k5 E F G M O, .k5 E F G M R, .k5 E F G O R, .k5 E F G Q R, .k5 E F I J M, .k5 E F I J R
]
private def sp18 : List (OrigSpec) := [
  .k5 E F I K M, .k5 E F I K R, .k5 E F I L M, .k5 E F I L O, .k5 E F I M O, .k5 E F I M R, .k5 E F I M T, .k5 E F I O R,
  .k5 E F I R S, .k5 E F J K O, .k5 E F J M R, .k5 E F J O R, .k5 E F J R S, .k5 E F K M O, .k5 E F K M R, .k5 E F K O R,
  .k5 E F K Q R, .k5 E F L M O, .k5 E F L M R, .k5 E F L O R, .k5 E F L Q R, .k5 E F L Q S, .k5 E G I J M, .k5 E G I J R,
  .k5 E G I K M, .k5 E G I K O, .k5 E G I K R, .k5 E G I K S, .k5 E G I L M, .k5 E G I L O, .k5 E G I L R, .k5 E G I M O
]
private def sp19 : List (OrigSpec) := [
  .k5 E G I M R, .k5 E G I O R, .k5 E G I Q R, .k5 E G I R S, .k5 E G J K O, .k5 E G J L O, .k5 E G J M R, .k5 E G J O R,
  .k5 E G J R S, .k5 E G K M O, .k5 E G K M R, .k5 E G K O R, .k5 E G K Q R, .k5 E G K R S, .k5 E G L M O, .k5 E G L M R,
  .k5 E G L O R, .k5 E G L Q S, .k5 E G M Q R, .k5 E I J O R, .k5 E I K M O, .k5 E I K M R, .k5 E I K O R, .k5 E I L M O,
  .k5 E I L M T, .k5 E I L O Q, .k5 E I L O R, .k5 E I L O S, .k5 E I L O T, .k5 E J K M O, .k5 E J K O R, .k5 E J R S T
]
private def sp20 : List (OrigSpec) := [
  .k5 E K L M O, .k5 E M R S T, .k5 F G I J M, .k5 F G I J R, .k5 F G I K M, .k5 F G I K O, .k5 F G I K R, .k5 F G I L M,
  .k5 F G I L O, .k5 F G I M O, .k5 F G I M R, .k5 F G I O R, .k5 F G I Q R, .k5 F G I R S, .k5 F G J K O, .k5 F G J L O,
  .k5 F G J M R, .k5 F G K M O, .k5 F G K M R, .k5 F G K O R, .k5 F G L M O, .k5 F G L M T, .k5 F G L O R, .k5 F G M O R,
  .k5 F I K M O, .k5 F I K M R, .k5 F I K O R, .k5 F I L M O, .k5 F I L M R, .k5 F I L M T, .k5 F I L O R, .k5 F I L O T
]
private def sp21 : List (OrigSpec) := [
  .k5 F I M O R, .k5 F J K M O, .k5 F J K O R, .k5 F J M O R, .k5 F J R S T, .k5 F K L M O, .k5 F K L M Q, .k5 F K L M R,
  .k5 F K L M T, .k5 F K L Q R, .k5 F L M Q R, .k5 F M R S T, .k5 G I J M R, .k5 G I J M T, .k5 G I J O R, .k5 G I J R S,
  .k5 G I K M O, .k5 G I K M R, .k5 G I K O R, .k5 G I K R S, .k5 G I L M O, .k5 G I L M R, .k5 G I L M T, .k5 G I L O R,
  .k5 G I L O T, .k5 G I R S T, .k5 G J K M O, .k5 G J K O R, .k5 G J R S T, .k5 G K L M O, .k5 G K L M Q, .k5 G K L M R
]
private def sp22 : List (OrigSpec) := [
  .k5 G K L M T, .k5 G K L Q R, .k5 G K L Q S, .k5 G K L Q T, .k5 G K M O R, .k5 G L M O R, .k5 G L M Q R, .k5 G M R S T,
  .k5 I K L M O, .k5 I K L M T, .k5 I K L Q S, .k5 I K M O R, .k5 I K O R T, .k5 I L M O R, .k5 I L O R S, .k5 I L O R T,
  .k5 I M R S T, .k5 J K M O R, .k5 J K M O S, .k5 J K M Q R, .k5 J K M R S, .k5 J K M R T, .k5 J K O R T, .k5 J K O S T,
  .k5 J K R S T, .k5 J L M O R, .k5 J L Q S T, .k5 J M O Q R, .k5 J M O S T, .k5 J M R S T, .k5 J O Q S T, .k5 K L M O R
]
private def sp23 : List (OrigSpec) := [
  .k5 K L M O S, .k5 K L M Q R, .k5 K L M S T, .k5 K L Q R T, .k5 K L Q S T, .k5 K L R S T, .k5 K M O Q R, .k5 K M Q S T,
  .k5 K M R S T, .k5 M O Q S T, .k6 A B D F G I, .k6 A B D F G M, .k6 A B D F G Q, .k6 A B D F G S, .k6 A B D F G T, .k6 A B D F I L,
  .k6 A B D F I M, .k6 A B D F I Q, .k6 A B D F I S, .k6 A B D F I T, .k6 A B D F K L, .k6 A B D F L M, .k6 A B D F L Q, .k6 A B D F M Q,
  .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F O Q, .k6 A B D F Q S, .k6 A B D F Q T, .k6 A B D F S T, .k6 A B D G I L, .k6 A B D G I M
]
private def sp24 : List (OrigSpec) := [
  .k6 A B D G I Q, .k6 A B D G I S, .k6 A B D G I T, .k6 A B D G K L, .k6 A B D G K O, .k6 A B D G L M, .k6 A B D G L Q, .k6 A B D G M Q,
  .k6 A B D G M S, .k6 A B D G M T, .k6 A B D G O Q, .k6 A B D G Q S, .k6 A B D G Q T, .k6 A B D I L M, .k6 A B D I L Q, .k6 A B D I Q S,
  .k6 A B D I Q T, .k6 A B D I R S, .k6 A B D I S T, .k6 A B D K O Q, .k6 A B D L M O, .k6 A B D L M Q, .k6 A B D L M T, .k6 A B D L O Q,
  .k6 A B D L Q S, .k6 A B D L Q T, .k6 A B D M Q R, .k6 A B D M S T, .k6 A B D Q R S, .k6 A B D Q S T, .k6 A B E F L Q, .k6 A B E G K L
]
private def sp25 : List (OrigSpec) := [
  .k6 A B E G L Q, .k6 A B E G M Q, .k6 A B E I L Q, .k6 A B F G L Q, .k6 A B F I L Q, .k6 A B F K O Q, .k6 A B G I L Q, .k6 A B G Q R S,
  .k6 A B I L M Q, .k6 A B I Q S T, .k6 A B M Q R S, .k6 A D E F L Q, .k6 A D E I L Q, .k6 A D E L M Q, .k6 A D E L O Q, .k6 A D E L Q S,
  .k6 A D E L Q T, .k6 A D F G L Q, .k6 A D F I L Q, .k6 A D F K O Q, .k6 A D F L M O, .k6 A D F L M Q, .k6 A D F L O Q, .k6 A D F L Q S,
  .k6 A D F L Q T, .k6 A D F Q S T, .k6 A D G I K L, .k6 A D G I L Q, .k6 A D G L M Q, .k6 A D G L M T, .k6 A D G L O Q, .k6 A D G L Q S
]
private def sp26 : List (OrigSpec) := [
  .k6 A D G L Q T, .k6 A D G M O Q, .k6 A D G Q R S, .k6 A D G Q S T, .k6 A D I L M Q, .k6 A D I L M T, .k6 A D I L Q S, .k6 A D I L Q T,
  .k6 A D L O R S, .k6 A D M Q R S, .k6 A E F G I S, .k6 A E F G I T, .k6 A E F G K L, .k6 A E F G L Q, .k6 A E F G Q S, .k6 A E F L Q T,
  .k6 A E G J K L, .k6 A E G L M Q, .k6 A E G Q S T, .k6 A E I Q S T, .k6 A E L M O Q, .k6 A F G I L Q, .k6 A F G J K L, .k6 A F I J K L,
  .k6 A F I L M Q, .k6 A F I L Q S, .k6 A F I L Q T, .k6 A F M Q R S, .k6 A G I L M Q, .k6 A G I L Q S, .k6 A G I L Q T, .k6 A G L M O Q
]
private def sp27 : List (OrigSpec) := [
  .k6 A G M Q R S, .k6 A I L M Q S, .k6 A I L M Q T, .k6 A I L Q R S, .k6 A I L Q S T, .k6 A I M Q R S, .k6 A L M O R S, .k6 B D F G L Q,
  .k6 B D F I L Q, .k6 B D F J K L, .k6 B D F K O Q, .k6 B D F L M Q, .k6 B D F L O Q, .k6 B D F L Q S, .k6 B D F L Q T, .k6 B D F Q S T,
  .k6 B D G I L Q, .k6 B D G J K L, .k6 B D G K O Q, .k6 B D G L M O, .k6 B D G L M Q, .k6 B D G L O Q, .k6 B D G Q S T, .k6 B D I K O Q,
  .k6 B D I L M Q, .k6 B D I L M T, .k6 B D I L Q S, .k6 B D I L Q T, .k6 B D I L S T, .k6 B D I Q S T, .k6 B D K M O Q, .k6 B D L M O Q
]
private def sp28 : List (OrigSpec) := [
  .k6 B D L O R S, .k6 B D M Q R S, .k6 B E F G K L, .k6 B E F G L Q, .k6 B E F G Q T, .k6 B E F I L M, .k6 B E F I L Q, .k6 B E F J K L,
  .k6 B E F K O Q, .k6 B E G I L Q, .k6 B E G J K L, .k6 B E G K O Q, .k6 B E G L M Q, .k6 B E G L O Q, .k6 B E I J K L, .k6 B E I K M O,
  .k6 B E I K O Q, .k6 B E I L Q R, .k6 B E I L Q S, .k6 B E I L Q T, .k6 B E I Q R S, .k6 B F G I L Q, .k6 B F G J K L, .k6 B F I J K L,
  .k6 B G I L M Q, .k6 B I K M O Q, .k6 D E F G I K, .k6 D E F G I M, .k6 D E F G I Q, .k6 D E F G I R, .k6 D E F G I S, .k6 D E F G I T
]
private def sp29 : List (OrigSpec) := [
  .k6 D E F G J L, .k6 D E F G K L, .k6 D E F G L Q, .k6 D E F G M Q, .k6 D E F G M T, .k6 D E F G Q S, .k6 D E F G Q T, .k6 D E F G S T,
  .k6 D E F I K L, .k6 D E F I L M, .k6 D E F I L Q, .k6 D E F I M Q, .k6 D E F I M S, .k6 D E F I M T, .k6 D E F I Q T, .k6 D E F I S T,
  .k6 D E F J K L, .k6 D E F K L Q, .k6 D E F K O Q, .k6 D E F L M O, .k6 D E F L M Q, .k6 D E F L O Q, .k6 D E F L Q S, .k6 D E F L Q T,
  .k6 D E F L R S, .k6 D E F Q R S, .k6 D E F Q S T, .k6 D E G I K L, .k6 D E G I K Q, .k6 D E G I L Q, .k6 D E G I M Q, .k6 D E G I M T
]
private def sp30 : List (OrigSpec) := [
  .k6 D E G I O Q, .k6 D E G I S T, .k6 D E G J K L, .k6 D E G K L Q, .k6 D E G K O Q, .k6 D E G K O S, .k6 D E G L M Q, .k6 D E G L M T,
  .k6 D E G L O Q, .k6 D E G L Q T, .k6 D E I J K L, .k6 D E I K L Q, .k6 D E I K M O, .k6 D E I K O Q, .k6 D E I L M Q, .k6 D E I L M T,
  .k6 D E I L Q S, .k6 D E I L Q T, .k6 D E I L R S, .k6 D E I M Q R, .k6 D E I Q R S, .k6 D E I Q S T, .k6 D E J K L Q, .k6 D E K M O Q,
  .k6 D E L M O Q, .k6 D E L O R S, .k6 D E M Q R S, .k6 D E M R S T, .k6 D F G I L Q, .k6 D F G J K L, .k6 D F G K L Q, .k6 D F G K O Q
]
private def sp31 : List (OrigSpec) := [
  .k6 D F G L M Q, .k6 D F G L Q S, .k6 D F G L Q T, .k6 D F G L R S, .k6 D F G M Q S, .k6 D F G M Q T, .k6 D F G M R S, .k6 D F I J K L,
  .k6 D F I K L Q, .k6 D F I K M O, .k6 D F I K O Q, .k6 D F I L M Q, .k6 D F I L Q S, .k6 D F I L Q T, .k6 D F I M O Q, .k6 D F I M Q S,
  .k6 D F I O Q T, .k6 D F K M O Q, .k6 D F L M O Q, .k6 D F L M Q T, .k6 D F L O Q T, .k6 D F L O R S, .k6 D F L O S T, .k6 D F M Q R S,
  .k6 D G I K L Q, .k6 D G I K M O, .k6 D G I K O Q, .k6 D G I K R S, .k6 D G I L M Q, .k6 D G I L M T, .k6 D G I L Q S, .k6 D G I L Q T
]
private def sp32 : List (OrigSpec) := [
  .k6 D G I M O Q, .k6 D G I M Q S, .k6 D G J K L Q, .k6 D G K M O Q, .k6 D G L M O Q, .k6 D G L M Q S, .k6 D G L M Q T, .k6 D G L O R S,
  .k6 D G M Q R S, .k6 D I J K L Q, .k6 D I K M O Q, .k6 D I L M O R, .k6 D I L M Q S, .k6 D I L M Q T, .k6 D I L Q R S, .k6 D I L Q S T,
  .k6 D I M Q R S, .k6 D L M O R S, .k6 D L O R S T, .k6 D M Q R S T, .k6 E F G I K L, .k6 E F G I L Q, .k6 E F G J K L, .k6 E F G K M O,
  .k6 E F G Q S T, .k6 E F I J K L, .k6 E F I L M Q, .k6 E F I L Q T, .k6 E F J K L Q, .k6 E G I K O Q, .k6 E G I L M Q, .k6 E G I L Q S
]
private def sp33 : List (OrigSpec) := [
  .k6 E G I L Q T, .k6 E G J K L Q, .k6 E I J K L Q, .k6 E I J K L R, .k6 E I K M Q S, .k6 E I K M Q T, .k6 E I L M Q S, .k6 E I L M Q T,
  .k6 E I L Q R S, .k6 E I L Q S T, .k6 E M Q R S T, .k6 F G I K O Q, .k6 F G I L M Q, .k6 F G I L M T, .k6 F G I L Q S, .k6 F G I L Q T,
  .k6 F G I L R S, .k6 F G I M O Q, .k6 F G I M Q T, .k6 F G I Q S T, .k6 F G J K L Q, .k6 F G K M O Q, .k6 F G L M O Q, .k6 F G L O R S,
  .k6 F G M Q R S, .k6 F I J K L Q, .k6 F I J L M T, .k6 F I K M O Q, .k6 F I K O Q T, .k6 F I L M Q S, .k6 F I L M Q T, .k6 F I L Q R S
]
private def sp34 : List (OrigSpec) := [
  .k6 F I L Q S T, .k6 F I M Q R S, .k6 F I O R S T, .k6 F L O R S T, .k6 F M Q R S T, .k6 G I K M O Q, .k6 G I L M O R, .k6 G I L M Q S,
  .k6 G I L M Q T, .k6 G I L M R S, .k6 G I L Q R S, .k6 G I L Q S T, .k6 G I M Q R S, .k6 G K O Q R S, .k6 G L O R S T, .k6 G M O R S T,
  .k6 G M Q R S T, .k6 I J K L O R, .k6 I J K L Q S, .k6 I J K L Q T, .k6 I K M O R S, .k6 I K O Q R S, .k6 I L M Q R S, .k6 I L M Q S T,
  .k6 I L Q R S T, .k6 I M Q R S T, .k6 K O Q R S T, .k6 L M O R S T, .k6 L M Q R S T, .j44 A G B D E F, .j44 A G D E B F, .j44 A G D F B E
]
private def sp35 : List (OrigSpec) := [
  .j35 A G D B E F, .j44 A I B D E F, .j44 A I B D E G, .j44 A I D E B F, .j44 A I D E B G, .j44 A I D F B E, .j35 A I B B D F, .j35 A I D B E F,
  .j35 A I D B E G, .j35 A I D B F G, .j35 A I F B D G, .j35 A I G B D F, .j44 A K B D E F, .j44 A K B D E G, .j44 A K D E B F, .j44 A K D E B G,
  .j44 A K D F B E, .j44 A K D G B E, .j44 A K D I B E, .j44 A K D I E F, .j44 A K F G B D, .j44 A K F I B E, .j44 A K G I B E, .j44 A L B D G K,
  .j44 A L B D J K, .j44 A L D E J K, .j44 A L D G E F, .j44 A L E G J K, .j35 A L D B F K, .j35 A L D E F K, .j35 A L D F J K, .j35 A L F B D K
]
private def sp36 : List (OrigSpec) := [
  .j35 A L G B D K, .j35 A L I B D F, .j35 A L I B D K, .j35 A M B D I L, .j35 A M D B E F, .j35 A M D B E G, .j35 A M D B F I, .j35 A M D B F K,
  .j35 A M D E F G, .j35 A M D E F I, .j35 A M D F G I, .j35 A M D F I L, .j35 A M D G I L, .j35 A M F B D G, .j35 A M G B D F, .j35 A M I B D F,
  .j35 A M I B D G, .j35 A M L B D F, .j44 B I D E F G, .j44 B I D F E G, .j35 B I D E F G, .j44 B K D E F G, .j44 B K D E G I, .j44 B K D F E G,
  .j44 B K D F E I, .j44 B K D F G I, .j44 B K D F G J, .j44 B K D G E F, .j44 B K D G F J, .j44 B K D I E F, .j44 B K D I E G, .j44 B K D I E J
]
private def sp37 : List (OrigSpec) := [
  .j44 B K D I F G, .j44 B K D I F J, .j44 B K E F G J, .j44 B K E I F J, .j44 B K F I E G, .j44 B L D E E I, .j44 B L D E J K, .j44 B L D F E I,
  .j44 B L D F J K, .j44 B L D G E F, .j44 B L D G J K, .j44 B L E F J K, .j44 B L E G J K, .j44 B L F G J K, .j35 B L D E F K, .j35 B L D E G K,
  .j35 B L D E I K, .j35 B L D E J K, .j35 B L D F G K, .j35 B L D F I K, .j35 B L D F J K, .j35 B L D G I K, .j35 B L D G J K, .j35 B L I E F G,
  .j44 B M D E J K, .j44 B M D L E G, .j44 B M E G J K, .j35 B M D E F I, .j35 B M D E G I, .j35 B M D F I L, .j44 B O D L F K, .j35 B Q D E F L
]
private def sp38 : List (OrigSpec) := [
  .j35 B Q D E G L, .j35 B Q D E I L, .j35 B Q D F G L, .j35 B Q D F I L, .j35 B Q D F K O, .j35 B Q I E G L, .j35 B Q M D I L, .j35 D I F E F G,
  .j35 D I G E F G, .j44 D J G I E G, .j44 D K F G E J, .j44 D K F I E G, .j44 D K F I E J, .j44 D K G I E F, .j44 D K G I E J, .j44 D K G I F J,
  .j35 D K I E F G, .j44 D L F G E I, .j44 D L F G J K, .j35 D L F E G K, .j35 D L F E I K, .j35 D L F E J K, .j35 D L F G I K, .j35 D L G E F K,
  .j35 D L G E I K, .j35 D L G E J K, .j35 D L G F I K, .j35 D L G F J K, .j35 D L I E F G, .j35 D L I E F K, .j35 D L I E G K, .j35 D L I E J K
]
private def sp39 : List (OrigSpec) := [
  .j35 D L I F G K, .j35 D L I G J K, .j44 D M F L I K, .j44 D M F L J K, .j44 D M G I J K, .j44 D M G L I K, .j44 D M G L J K, .j44 D M I L F G,
  .j44 D M I L J K, .j35 D M F E G I, .j35 D M G E F I, .j35 D M G F I L, .j35 D M I E F G, .j35 D M I F G L, .j35 D M L E I K, .j35 D M L E J K,
  .j35 D M L F G K, .j35 D M L G I K, .j44 D O F I K M, .j44 D O F L G K, .j44 D O F L K M, .j44 D O F M G I, .j44 D O G L F K, .j44 D O G M F I,
  .j44 D O I L E G, .j44 D O I L E K, .j44 D O I L F G, .j44 D O I L F I, .j44 D O I L F K, .j44 D O I L G K, .j44 D O I M E F, .j44 D O I M F G
]
private def sp40 : List (OrigSpec) := [
  .j44 D O L M F I, .j44 D O L M G I, .j44 D O L M G K, .j44 D O L M G L, .j35 D O F E F M, .j35 D O F G I M, .j35 D O F I K M, .j35 D O G F I M,
  .j35 D O G F K M, .j35 D O G I K M, .j35 D O L E J M, .j35 D O L E K M, .j35 D O L F I M, .j35 D O L F K M, .j35 D O L G I M, .j35 D O L G K M,
  .j35 D O L I K M, .j44 D Q F I E L, .j44 D Q F L K M, .j44 D Q F M K O, .j44 D Q G M K O, .j44 D Q L M E L, .j44 D Q L M I L, .j35 D Q F E G L,
  .j35 D Q F E I L, .j35 D Q F G I L, .j35 D Q F G K O, .j35 D Q F G L M, .j35 D Q F I L M, .j35 D Q F K M O, .j35 D Q G E F L, .j35 D Q G E I L
]
private def sp41 : List (OrigSpec) := [
  .j35 D Q G F I L, .j35 D Q G F K O, .j35 D Q G F L M, .j35 D Q G I L M, .j35 D Q I E F L, .j35 D Q I E F M, .j35 D Q I E G L, .j35 D Q I F G M,
  .j35 D Q I F L M, .j35 D Q L E I L, .j35 D Q M E F I, .j35 D Q M E G I, .j35 D Q M E I K, .j35 D Q M E I L, .j35 D Q M E J L, .j35 D Q M E K O,
  .j35 D Q M F G L, .j35 D Q M F G O, .j35 D Q M F I L, .j35 D Q M F K O, .j35 D Q M G I L, .j35 D Q M G K O, .j35 D Q M I K O, .j44 D R F O G I,
  .j44 D R G K E M, .j44 D R G O F I, .j44 D R I K E M, .j44 D R K M E J, .j44 D R K M F J, .j44 D R K M I J, .j44 D R K O M Q, .j44 D R L O F I
]
private def sp42 : List (OrigSpec) := [
  .j44 D R L O G I, .j35 D R I E F G, .j35 D R Q E F L, .j35 D S F M Q R, .j35 D S I F G Q, .j35 D S M F G Q, .j35 D S Q E F L, .j35 D S Q E L M,
  .j35 D S Q E L O, .j35 D S Q F G M, .j35 D S Q F I M, .j35 D S Q F I O, .j35 D S Q F K R, .j35 D S Q F L M, .j35 D S Q F L O, .j35 D S Q G L M,
  .j35 D S Q G L O, .j35 D S Q G Q R, .j35 D S Q I K R, .j35 D S Q I L M, .j44 E J G I F G, .j44 E K F G I J, .j44 E K F I G J, .j44 E K G I F J,
  .j44 E K G I I J, .j44 E L F G J K, .j44 E L F J J K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F I K, .j35 E L G F J K, .j35 E L I F G I
]
private def sp43 : List (OrigSpec) := [
  .j35 E L I F G K, .j35 E L I F J K, .j35 E L I G J K, .j44 E M F G J K, .j44 E M F I J K, .j44 E M F L J K, .j44 E M G I J K, .j44 E M I K F J,
  .j44 E M I L F G, .j44 E M I L J K, .j35 E M L F J K, .j35 E M L G J K, .j35 E M L I J K, .j44 E O F L K M, .j44 E O G L J M, .j44 E O I L G I,
  .j44 E O I L J M, .j44 E O I L K M, .j44 E O I M F J, .j44 E O L M F J, .j35 E O L F J M, .j35 E O L F K M, .j35 E O L G K M, .j35 E O L I J M,
  .j35 E O L I K M, .j44 E Q F I I L, .j44 E Q F M K O, .j44 E Q G I I L, .j44 E Q G M K O, .j35 E Q F G I L, .j35 E Q F J K L, .j35 E Q G J K L
]
private def sp44 : List (OrigSpec) := [
  .j35 E Q I J K L, .j35 E Q L I L M, .j35 E Q M F I L, .j35 E Q M F K O, .j35 E Q M G K O, .j35 E Q M I K O, .j44 E R F K G M, .j44 E R G I J M,
  .j44 E R I K F M, .j44 E R I K G M, .j44 E R I K J M, .j44 E R I L J M, .j44 E R K M F J, .j44 E R K M G I, .j44 E R K M G J, .j44 E R K M I J,
  .j44 E R K O J M, .j44 E R L O I J, .j35 F L G I J K, .j35 F L I G J K, .j35 F L I I J K, .j44 F M G L I K, .j44 F M G L J K, .j44 F M I L J K,
  .j35 F M L G J K, .j44 F O G I K M, .j44 F O G L I K, .j44 F O G L J M, .j44 F O G L K M, .j44 F O I L G K, .j44 F O I L G M, .j44 F O I L J M
]
private def sp45 : List (OrigSpec) := [
  .j44 F O I L K M, .j44 F O L M G I, .j44 F O L M G J, .j44 F O L M I J, .j35 F O L G I M, .j35 F O L G J M, .j35 F O L G K M, .j35 F O L I J M,
  .j35 F O L I K M, .j44 F Q G I I L, .j44 F Q G L K M, .j44 F Q G L K O, .j44 F Q G M I L, .j44 F Q G M J O, .j44 F Q G M K O, .j44 F Q I M K O,
  .j44 F Q L M I L, .j44 F Q L M K O, .j35 F Q G I K O, .j35 F Q G I L M, .j35 F Q G J K L, .j35 F Q G K M O, .j35 F Q G L M O, .j35 F Q I G L M,
  .j35 F Q L G I L, .j35 F Q L I K O, .j35 F Q L I L M, .j35 F Q L J K L, .j35 F Q M G I K, .j35 F Q M G I L, .j35 F Q M I K O, .j35 F Q O G I L
]
private def sp46 : List (OrigSpec) := [
  .j35 F Q O I K O, .j44 F R G K J M, .j44 F R G Q J M, .j44 F R K M G J, .j44 F R K M I J, .j44 F R K O G M, .j44 F R K O J M, .j44 F R L O G I,
  .j44 F R L O G J, .j44 F R L O G K, .j44 F R L O I J, .j44 F R L O I K, .j35 F R L G J M, .j35 F R L I J M, .j35 F R Q I J M, .j44 F S G I K R,
  .j44 F S G Q I L, .j44 F S G Q K R, .j44 F S G Q L M, .j44 F S G Q L O, .j44 F S I L K R, .j44 F S I M K R, .j44 F S I Q K R, .j44 F S K O I R,
  .j44 F S K O J R, .j44 F S L Q K R, .j35 F S G I L Q, .j35 F S G I L R, .j35 F S G K M Q, .j35 F S G L O R, .j35 F S G M Q R, .j35 F S I K M Q
]
private def sp47 : List (OrigSpec) := [
  .j35 F S I L M Q, .j35 F S I M Q R, .j35 F S L I K R, .j35 F S L K M R, .j35 F S M I L Q, .j35 F S Q G I L, .j35 F S Q G I M, .j35 F S Q G I O,
  .j35 F S Q G I R, .j35 F S Q G K O, .j35 F S Q G L M, .j35 F S Q I J R, .j35 F S Q I K R, .j35 F S Q I L M, .j35 F S Q I O R, .j35 F S Q K M R,
  .j35 F S Q L M O, .j35 F S Q L M R, .j35 F S Q L O R, .j35 F S Q M O R, .j44 F T L M G J, .j44 F T Q S L M, .j35 F T G I L Q, .j35 F T I G L Q,
  .j35 F T I K M Q, .j35 F T I L M Q, .j35 F T I L Q S, .j35 F T M I Q S, .j35 F T Q G L O, .j35 F T Q G M Q, .j35 F T Q I L M, .j35 F T Q I L Q
]
private def sp48 : List (OrigSpec) := [
  .j35 F T Q I M S, .j35 F T Q I O Q, .j35 F T Q I R S, .j35 F T Q L M O, .j35 F T Q L M S, .j35 F T Q L O R, .j35 F T Q L O S, .j35 F T Q M O S,
  .j35 F T Q O R S, .j35 F T S M Q R, .j44 G M I L J K, .j44 G O I L J M, .j44 G O I L K M, .j35 G O L I K M, .j44 G Q I M K O, .j44 G Q L M I L,
  .j44 G Q L M K O, .j35 G Q I J K L, .j35 G Q M I K O, .j44 G R I K J M, .j44 G R I L J M, .j44 G R K M I K, .j44 G R L O I K, .j35 G R Q I K M,
  .j44 G S I L J R, .j44 G S I M K R, .j44 G S I Q K R, .j44 G S L M K R, .j44 G S L Q K R, .j44 G S M O J R, .j44 G S M Q K R, .j44 G S M Q O R
]
private def sp49 : List (OrigSpec) := [
  .j35 G S I K M Q, .j35 G S I K O Q, .j35 G S I L M Q, .j35 G S I M O R, .j35 G S I M Q R, .j35 G S M I L Q, .j35 G S Q I K R, .j35 G S Q I L M,
  .j35 G S Q I L Q, .j35 G S Q I O R, .j35 G S Q L M O, .j35 G S Q L M R, .j35 G S Q L O R, .j35 G S Q M O R, .j44 G T I Q L M, .j44 G T L M O R,
  .j44 G T L M Q R, .j44 G T L Q O R, .j44 G T M Q O R, .j44 G T M S O R, .j44 G T Q S L M, .j44 G T Q S O R, .j35 G T I K M Q, .j35 G T I L M Q,
  .j35 G T I L Q S, .j35 G T M I L M, .j35 G T M I Q S, .j35 G T Q I L M, .j35 G T Q I L Q, .j35 G T Q I M S, .j35 G T Q L M O, .j35 G T Q L M S
]
private def sp50 : List (OrigSpec) := [
  .j35 G T Q L O S, .j35 G T Q O R S, .j35 G T S I L Q, .j35 I O L J K L, .j35 I O L J K M, .j44 I Q L O K O, .j44 I R K O J M, .j44 I R L O J M,
  .j44 I R L O K M, .j44 I S K O J R, .j44 I S L M K R, .j44 I S L O K R, .j44 I S L O M R, .j44 I S M O J R, .j44 I S M O K R, .j35 I S L K M R,
  .j35 I S M L Q R, .j35 I S Q K M R, .j44 I T L M K R, .j44 I T L M O R, .j44 I T L O R S, .j44 I T M O R S, .j44 I T M S O R, .j44 I T Q S M R,
  .j35 I T M L Q S, .j35 I T Q L M S, .j35 I T S L M Q, .j44 J R K O K L, .j44 K R L Q M O, .j44 K R M O O Q, .j44 K S L Q M O, .j44 K S L Q M R
]
private def sp51 : List (OrigSpec) := [
  .j44 K T L M M O, .j44 K T L M O Q, .j44 K T L Q O Q, .j44 K T L Q O S, .j44 K T L Q R S, .j35 K T L M O R, .j35 L S Q M O R, .j44 L T Q S M R,
  .j44 L T Q S O R, .j35 L T M O R S, .j35 L T Q M O R, .j35 L T Q M O S, .j35 L T Q M R S, .j35 L T Q O R S, .j35 L T S M O R, .j44 M T O Q R S,
  .j44 M T Q S O R, .j44 M T R S O R, .j35 M T Q O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.leaf sp3) (.node (.leaf sp4) (.leaf sp5)))) (.node (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))) (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.leaf sp12))))) (.node (.node (.node (.leaf sp13) (.node (.leaf sp14) (.leaf sp15))) (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18)))) (.node (.node (.leaf sp19) (.node (.leaf sp20) (.leaf sp21))) (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.leaf sp25)))))) (.node (.node (.node (.node (.leaf sp26) (.node (.leaf sp27) (.leaf sp28))) (.node (.leaf sp29) (.node (.leaf sp30) (.leaf sp31)))) (.node (.node (.leaf sp32) (.node (.leaf sp33) (.leaf sp34))) (.node (.node (.leaf sp35) (.leaf sp36)) (.node (.leaf sp37) (.leaf sp38))))) (.node (.node (.node (.leaf sp39) (.node (.leaf sp40) (.leaf sp41))) (.node (.leaf sp42) (.node (.leaf sp43) (.leaf sp44)))) (.node (.node (.leaf sp45) (.node (.leaf sp46) (.leaf sp47))) (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.leaf sp51))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P L Q T,P G I L,P E I L],[k A A D,k A A K,k A A R,k E S A,k F D T,k B Q F,k A O R,k A O Q]), ([P E F G,P B E F,N E I J,P E I K,N E F I,N L O R,P G L Q],[k A A A,k A A B,k A A I,k A A K,k A A R,k E L D,k B D J,k B Q F,k B F E,k D M G,k G M B,k B D I,k B M K,k F S J,k A L K,k E F R,k E K F,k A L J,k F I T,k F I Q,k B K S,k E D I,k F O T]),
  ([P F G I,N E I J,P E I K,P B E G,P G I R,N L O R,P G I K],[k A A A,k A A B,k A A I,k A A K,k A A R,k G R I,k B D J,k D Q I,k B Q F,k B F E,k B D I,k E S O,k F S E,k A K I,k E F G,k E J O,k A K G,k F I S,k B K D,k B K S,k E D I,k F O T]), ([N B D L,N F I J,P F I K,P E F G,P B E G,P G I K,N E I J,P E I K],[k A A A,k A A B,k A A D,k A A K,k A A R,k B D J,k B Q F,k B D I,k B A J,k F O T,k F S J,k B A T,k B K S,k A F B,k B A S,k B R O,k E D T,k E F L,k G I Q,k F I T,k B S R]),
  ([N E F I,N F I J,N E I J,P E I K,P E F G,N L O R,P G L Q],[k B S R,k I K E]), ([N E G J,N I K O,P R S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k B D J,k A O Q,k B Q B,k A A J,k D K G,k D M L,k D Q B,k D R O,k B F E,k B D I,k B Q F,k B J L,k A Q S,k B A J,k E Q M,k E R M,k F S J,k E S A,k B A T,k B T F,k I J D,k I J E,k I J Q,k B A S,k B E E,k B E G,k D J D,k I K F,k A R K,k D F E,k A R J,k I K G,k I K I,k E O J,k B J Q,k E B G,k E D I,k B R O,k G F T]),
  ([N F G I,N F I J,P F I K,P D G I,N L O R,N D E G,N A D E,N I R S],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A R,k D L Q,k B D J,k D A G,k B J R,k B F E,k G F T,k B D I,k F I R,k E D I,k B L B,k F Q D]), ([N F I J,N A D E,N L O R,N I R S,P E F L,P F I K,P G I K,P D G I,N D E G,N J R S],[k A A A,k A A B,k A A I,k A A K,k A A R,k I K K,k B D J,k D Q I,k B J R,k B F E,k B D I,k F D F,k G Q J,k F S G,k B L I,k E A G,k E O J,k E Q F,k B Q T,k D G J,k G R I,k G F S,k D B I,k E D I,k F Q F]),
  ([P D E I,P E F L,N L O R,N I R S,P F I K,P G I K,P D G I,N D E G,N J R S,P E I K],[k A A A,k A A B,k A A D,k A A I,k A A R,k E R L,k D O S,k D K L,k B F E,k E E O,k I K L,k A M T,k G R L,k B L K,k E Q F]), ([N I K O,P R S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k I K J,k B D J,k A A J,k D K G,k D M L,k D Q B,k D R O,k B F E,k D B R,k D Q M,k A O R,k B D I,k B J L,k F O G,k E L L,k E R B,k F E A,k G I M,k B A J,k A D Q,k F D T,k B R O,k I J D,k I J E,k I J Q,k B E E,k B G E,k B E G,k B G F,k D O S,k I K M,k B Q F,k G M A,k E E R,k I K L,k F D K,k G R L,k B L J,k E Q F]),
  ([P J K M,P L M O,P D F L,N E F L],[k A A A,k A A I,k A A M,k A A O,k A A S,k I G E,k B I D,k D K R,k D T G,k G J F,k F A B]), ([P L M O,P D F L,P I K M,P R S T,N K M R,P F I K,N E F L,N L Q T],[k A A M,k I K O,k I K Q,k F F O,k D S E,k I J O,k I J S,k D I B,k F A B]),
  ([P D F L,P G I O,P R S T,P F G I,N I L M,P I K M,N K M R,P F I K,N E F L,N L Q T],[k A A K,k A A R,k I K R,k A A J,k B E O,k D I A,k D R Q,k F A D,k I K B]), ([N J K M,P I K M,P F I K,P R S T,N M O S,N K M R],[k A A M,k I K O,k D S B,k D S E,k F F O,k F F M,k I J S]),
  ([N L O R,P F I J,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I K O,k A S J,k F D K,k F F K,k G M B,k A R J,k B F G,k D K L,k D Q I,k D R R,k D R S,k F I L,k B F E,k D B R,k D F A,k D K R,k D Q M,k G Q R,k G Q T,k B O R,k A R K,k B F F,k B A T,k I K D,k B J L,k F G E,k F E M,k B A S,k I J E,k D T A,k D Q D,k B B T,k F E O,k A S R,k G R M,k E Q F,k G I M,k G I O,k B Q B,k B Q F,k E Q Q,k G D J,k D I G,k D I J,k D J A,k A S L,k I G J,k A S A,k I K S,k F O J,k F S F,k B J T,k E A I,k E A L,k E A O,k I A Q,k I B B,k I B J,k I K B,k D J D,k D D S,k D R Q,k G F I,k I B I,k B R O,k I K T,k E B G,k B F S,k F T G,k D S M,k F F G]), ([P J K M,N J L M,P R S T,P F I L,P L M Q,N F L O,N G I L,N E F L],[k A A K,k A A O,k A A S,k A A J,k D K R,k D Q M,k G J F,k I B L,k A T T,k F F R,k D S K,k I K B])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N L M O,P F I L,P L M Q,P R S T,N G I L,N J L M],[k A A K,k D Q E,k D S K,k A A J,k F F R,k I K B]), ([N D F L,N G K M,N A F I,P D G I,N F L O,P D E G],[k A A B,k A A K,k A A O,k A A S,k D K R,k D Q M,k F S F,k B B G,k B J T,k B B F,k F J L,k F S D,k B R S,k D J M,k G A D]),
  ([P F I J,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I K O,k I L A,k A S J,k B D J,k E I I,k E T I,k F D K,k G M E,k A R J,k A A J,k D O B,k D Q M,k G Q K,k G Q R,k B O R,k A R K,k F G D,k I J K,k I J Q,k A S D,k F G E,k F F L,k E Q I,k F E S,k D T A,k G I M,k G I O,k D E B,k D I Q,k I L B,k I L D,k B Q B,k B Q F,k B E K,k F I M,k E S A,k D S A,k D A B,k G O G,k I L E,k E F J,k E J R,k F J F,k F M D,k B K R]), ([N E F L,P D F L,N I L M,P K M O,P R S T,N F L O],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I L F,k B M O,k B T D,k D I D,k A A J,k F I J,k D K R,k D Q M,k F D B,k F G R,k I J Q,k D I E,k A R F,k B B G,k G I M,k A K L,k E F J,k A R E,k B B F,k A K K,k B L T,k A O K,k E T Q,k D G S,k D G B,k G M D,k G M T,k B L S,k B M A,k G A G,k G A O,k E G I,k E K M,k F J I,k F J A,k B K R,k E D K,k A F B,k F O S,k F Q R,k B R O,k D J M,k B L E,k F A S,k E S S,k D L I,k I B O,k F J K,k D A K]),
  ([N F G K,P B E F,P F G I,P L Q T,P D G K,N G K M],[k A A I,k A A O,k A A R,k D F I,k D M D,k F M E,k G A Q,k E K M]), ([P E G K,P B E G,P A B D,P D E G,P L Q T],[k A A B,k A A O,k A A R,k A A S,k D Q M,k B B G,k B B F,k F O S,k F S R,k E D K,k A L S,k A L R]),
  ([P B E G,P D G K,N E F J,P L Q T,P F G I,P E G I,N G K M,N F I L,P A B D,P D E G],[k A A I,k A A O,k A A R,k I L J,k D J M,k G A Q,k G M Q,k E G I,k I L I,k F J J,k B K O]), ([N B E G,N E G J,P E F I,P L Q T,N F G J,N G K M],[k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k B K R,k B T I,k B T K,k A O Q,k B Q B,k B B F,k B Q F,k E R E,k F S R,k E S A,k D M D,k E G I,k G I T,k F J I,k B S Q]),
  ([P E G K,P D E F,P E F I,N F G J,P L Q T,P B E G,P D E G],[k A A B,k A A K,k A A M,k A A O,k A A R,k A A S,k I L J,k E L M,k B F R,k D K R,k B J T,k D M D,k D L S,k F S S,k B B F,k E K M,k E O A,k F J A,k B M J]), ([N A B D,P A E G,P L Q T,P E G I],[k A A B,k A A K,k A A O,k A A R,k A A S,k F J B,k B J T,k D K R,k E K M,k F S S]),
  ([N E G J,N F K M,P D G I,P L Q T,N G K M,P F G I,P E G I,N F I L,P E F I],[k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k A O O,k B O I,k B Q B,k D J E,k D O B,k B Q F,k A D G,k G M D,k A T L,k E S A,k I L L,k A T K,k G J A,k B O S,k I L M,k B O B,k D J M,k I L O,k G M Q,k I L K,k D D D,k B M F,k D T L,k A D A,k B R I,k E G I,k F S Q,k G A O,k D G S]), ([N F I L,P L Q T,P F G I,P D G I,N G K M,P E G I,P K M O,N I L M],[k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k D A O,k D G B,k G M T,k D B R,k D Q M,k I L Q,k F O G,k G M D,k G J B,k A R D,k E S A,k A R B,k F M B,k E E T,k B L A,k F J D]),
  ([N G I L,P D F L,P K M O,N I L M,P R S T],[k A A I,k A A K,k A A R,k D E A,k D I O,k D L I,k I L F,k D Q I,k I B O,k A A J,k I J Q,k I L R,k A T E,k E T Q,k A T D,k B L T,k E F J]), ([P L Q T,P E F L,P K M O,N I L M,P R S T,P G I L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k I K D,k F I D,k A A J,k B A T,k E I R,k F A S,k F G L,k D K R,k D O B,k A O E,k D K L,k B A S,k B M D,k D O K,k G J A,k D D I,k G M T,k F G R,k E F T,k B O S,k F S K,k F S I,k B J T,k D G S,k F J M,k G A G,k B R I]),
  ([P A B D,P B D G,N L O R,P O S T,P I M O,N F I J,P G L Q,N J K M,P D F L,P G O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k E B G,k E B L,k B D J,k D K L,k D M R,k A D Q,k B F E,k D O B,k D Q M,k D E J,k B D I,k A T E,k E L L,k E L Q,k A T D,k A O Q,k G I R,k E A G,k B Q F,k B O S,k B Q T,k G D S,k E O L,k F S L,k G B I,k E B O,k D F T,k D G F,k I F T,k I G J,k I G O,k D S E]), ([N D G I,N L Q T,P R S T,P I M O,P G L Q,N J K M,P D F L,P G O Q],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I K O,k I L F,k A K R,k B M D,k B R O,k A A J,k B F E,k D K R,k D S G,k A K Q,k I J Q,k B J L,k I M A,k B J T,k B K K,k E S G,k F R R,k F S K,k E K I,k I J E,k E F R,k D E O,k I D G])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N A B D,N L Q T,P K M O,N J K M,P R S T,N G I K,P G I L,N B D G],[k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k B K J,k B J R,k B J T,k A A J,k D K R,k E Q Q,k I J Q,k E S G,k A Q B,k D I J,k I J B,k I G J,k D J L,k D S E,k F B D,k I J S]), ([N F G I,N O Q T,P D G I,N L Q T,P R S T,P I M O,N J K M],[k A A I,k A A K,k A A M,k I K O,k A A J,k F A L,k I J Q,k D L E,k B F G,k I G J,k D S E,k I J O,k I J S,k B E Q,k F A T,k D L L]),
  ([N K L Q,N B D F,N F L O,P G I L,P D G I,N L Q T,P R S T,P I M O,N J K M],[k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I J E,k I K O,k I L F,k A A J,k I J B,k B G D,k D Q M,k B Q T,k I J Q,k I M E,k B G G,k E T L,k D M R,k E S O,k F D F,k B G F,k B Q O,k B O Q,k G R J,k E O L,k D J J,k G I G]), ([P D F L,N J K M,P R S T,N F L O,P K M O,N I L M],[k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I K O,k I L F,k I L G,k I L S,k A A J,k B F D,k D O B,k D Q M,k B D Q,k B A T,k I L T,k B A S,k B B D,k I J Q,k I M B,k B F G,k D M R,k E J T,k F A L,k B F F,k A T E,k I M D,k A T D,k E A G,k B Q T,k I M F,k E F B,k F D O,k F F E,k B O S,k B L S,k E O L,k E S O,k D G I,k I M E,k E T T]),
  ([P D G I,P L Q T,N D F L,N F L O,P K M O,N I L M],[k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k F A S,k D B R,k D Q M,k D I O,k D L I,k I B O,k F O G,k I L R,k A I J,k E I L,k G I M,k I L E,k B Q B]), ([N J K M,N F L O,N I L M,P R S T,N M O R],[k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k D R Q,k D S A,k A A J,k D K R,k A T T,k I M G,k B R K,k D D R,k F S F,k I J Q,k B J T,k I M I,k D E A,k E I R,k F E S,k F J M,k D D B,k D D I,k D T R,k I A G]),
  ([P E F G,P B D G,P L M O,P D G Q,P R S T,P D F L,P J K M,P A D G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I L F,k B E K,k I G E,k A A J,k F I L,k B F D,k B F E,k D B R,k D K R,k D O B,k D Q M,k D T G,k F O G,k G J K,k G M I,k I B L,k E S J,k A T E,k B A T,k I K D,k G J L,k A T D,k B A S,k B B D,k I J Q,k B O S,k E O B,k E O L,k D M G,k G M G,k G J E,k E F R,k F S K,k B J T,k E A G,k E B L,k E B O,k B Q T,k I F R,k I G A,k E T R,k G F K,k I I F,k D G J]), ([N D G I,P D F L,P L M O,P D G Q,P R S T,P J K M],[k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k A A S,k A L B,k I K O,k I K Q,k B M D,k B R O,k D B R,k D K R,k B A S,k I M K,k F O G,k A M R,k D F E,k A I Q,k F E M,k E B G,k F R R,k B J T]),
  ([N F L O,P L M O,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k A T T,k I K O,k I L F,k B E K,k A A J,k F I L,k D B R,k D F A,k D K R,k D O B,k D Q M,k D S G,k F I M,k F O G,k B J L,k I M J,k B F S,k F T D,k F T J,k G J F,k G J K,k G M I,k G M J,k I B L,k D S M,k A T E,k B A T,k I K D,k E S J,k A T D,k B A S,k I J M,k I J Q,k G J L,k G J M,k G J O,k B O S,k B Q B,k B Q F,k E O L,k G D R,k E Q Q,k E R Q,k B M K,k I M L,k G J G,k A O S,k A K T,k F A L,k F A T,k F B E,k D I L,k G M G,k I G R,k E G Q,k D J Q,k D F E,k G R K,k E S O,k B Q O,k F R L,k E A G,k B J T]), ([N A B D,P L M O,P R S T],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k I K O,k I M M,k A A T,k B J Q,k B J S,k B J T,k A A J,k B F D,k B F E,k D K R,k E R L,k F G D,k F I M,k E Q F,k F S F,k B K S,k D K L,k D Q I,k E J O,k F A E,k I K Q,k E M D,k B A T,k B K D,k D S A,k B A S,k B B D,k E S O,k B D Q,k I M B,k I M E]),
  ([P D F L,P D G I,P R S T,N J K M,P K M O,P F L O],[k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I K O,k I L F,k A T A,k A A J,k B F E,k D S G,k B D Q,k A T B,k F A F,k E F G,k F A E,k B J L,k D Q I,k B L T,k F A G,k F A S,k E T L,k I M E,k F D F,k B O Q,k E O L,k D F T,k I G J,k D S E,k I G O,k I J S,k D G F,k E T R]), ([P D G I,N J K M,P F L O,P A B D,P R S T,P K M O],[k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I K O,k I M Q,k A T A,k A A J,k B F D,k D B R,k D Q M,k D S G,k B D Q,k F A L,k F G D,k A T J,k F O G,k F O J,k B J L,k D Q I,k A T I,k A I J,k G D K,k E A L,k G I M,k E A O,k G B F,k B Q B,k I B G,k E Q Q,k D I J,k D I T,k I G J,k I G O,k D S E]),
  ([P F G I,P I M O,N E G I,N O Q T,P R S T,N J K M,N L O R,P G L O,N F Q T,N D G I,P F I L],[k A A D,k A A I,k A A M,k A A R,k I K O,k A R R,k B M D,k B E J,k D E B,k F E M,k I A O,k I M O,k D D T,k I I E,k A B D,k I G J,k E E G,k D S E,k B F O,k I J S,k D B G,k F F A]), ([N J K M,P F L O,P R S T,P A B D,N M O R],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I K O,k I L F,k D S A,k A T A,k A A J,k B F D,k D B R,k D Q M,k D S G,k B D Q,k I M R,k A T B,k F G B,k F G D,k B J L,k B R O,k D E B,k D E R,k D K L,k A D Q,k B A T,k E B R,k E L K,k E L L,k B A S,k B B D,k B S J,k A O Q,k E B G,k I M A,k A L M,k B Q F,k D E J,k A J Q,k F O J,k E D D,k G D J,k A E F,k A E K,k E A O,k I B A,k I M S,k D D B,k D T O,k G Q B,k D A L,k I G J,k D A S,k D S E,k G Q F,k I J S]),
  ([P L M O,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I M M,k I M O,k A A J,k F I L,k B F E,k D B R,k D F A,k D K R,k D O B,k D Q M,k F G D,k F I M,k B A D,k F O G,k D K L,k D Q I,k I M T,k B A B,k B A T,k B F S,k B A S,k D S M,k E S J,k G J L,k G J M,k G J O,k B O S,k B Q B,k B Q F,k E Q F,k E Q Q,k G D J,k G J F,k I K Q,k G J G,k G Q G,k F O J,k D T O,k E A L,k E A O,k D D B,k F S A,k I B D,k I B J,k F F A,k F F G,k I I F,k F T G,k D J D,k E B G,k G F I,k B R O]), ([P F G I,P G I M,P R S T,P G I L],[k A A E,k A A G,k A A K,k A A R,k I O A,k A A J,k G Q Q,k D S S,k F G E,k I K B,k D T A,k F F B,k B E M])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P E I L,P D E I,P R S T,P G I L],[k A A E,k A A G,k A A K,k A A R,k I O A,k I K D,k A A J,k G E Q,k D S S,k F D D,k I K B,k D T A,k B I O,k B I Q]), ([N D G I,P J K M,P R S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O A,k B M D,k B R O,k D E B,k A A J,k D F A,k D O B,k D Q M,k D O F,k D S S,k A D Q,k F T E,k I K B,k E L K,k E L L,k I O B,k A O Q,k D F E,k B Q F,k I O D,k A Q D,k D K I,k D K L,k G J A,k D J R,k F G J,k I J K,k B O S,k D T A,k E F Q,k I F K,k F G T,k F S I,k E O E,k D G S,k G O R]),
  ([N E G L,P D E F,P F G I,N G L O,P R S T,N G I M,P J K M],[k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k B O D,k D J T,k I O A,k I O E,k A A J,k D K R,k D J R,k D K T,k D S S,k I J Q,k G J G,k A Q L,k I K B,k I L O,k D J M,k I B R,k F I K,k D T A,k F B G,k I F I,k B S D,k E B B]), ([N D F L,P L M Q,P M Q T,P D F I,P A B D,P J K M],[k A A B,k A A O,k A A S,k D B R,k D F A,k F O J,k F T D,k E A D,k I A K]),
  ([P L M Q,P F G L,P J K M,P M Q T,P D E F,P I L M,P Q S T],[k A A B,k A A I,k A A K,k A A O,k A A S,k E J B,k F B Q,k F F R,k F I I,k A A J,k D K R,k D Q M,k F S O,k D D J,k F S S,k G M D,k G J D,k B J T,k I O G,k F L A,k B Q O,k E T F,k G A L,k I D S,k D F O]), ([N E I L,P I L M,P L M T,P R S T,P J K M,P F G I,N G L O,P E G I,P I M T],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k I K O,k I O A,k B J O,k A A J,k D O B,k D Q M,k D Q Q,k D S S,k B J M,k G J A,k G J B,k I K B,k B O S,k B Q B,k E Q S,k I O F,k E R I,k D M E,k I O I,k D R G,k I B T,k F D D,k D E G,k D J M,k G F G,k A I O,k F S R,k G E S,k E G F,k E K K,k D A F,k F M R,k F K B,k B K R]),
  ([P L Q T,P J K M,P R S T],[k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I K O,k I O A,k I O E,k A A J,k B F J,k D B R,k D S S,k D S T,k F A S,k F Q J,k I K B,k B J J,k B A R,k D I Q,k D L J,k D Q E,k D Q I,k E S M,k B A Q,k I J K,k B E S,k I O J,k E R S,k F E I,k B Q G,k D T A,k G L F,k A R I]), ([P J K M,P R S T],[k A A E,k A A G,k A A I,k A A K,k A A R,k I O A,k I O E,k I O K,k A A J,k D S S,k I J Q,k I K B,k D Q I,k B I O,k G F E,k B I Q,k F D D,k D T A]),
  ([P G I L,N G M Q,P D E F,N G I K,P I L M,P L M T,P L Q T],[k A A D,k A A M,k A A O,k F A Q,k F E Q,k I F K,k F R Q,k D F E,k D G S,k E O E,k G O R]), ([N L M Q,P R S T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I K O,k D Q R,k D T A,k A A J,k B E O,k D O B,k D Q M,k F D D,k F E L,k F G T,k F I K,k G F G,k G L F,k I D B,k B Q G,k G E Q,k D K L,k G J A,k G J B,k I J K,k I J Q,k B O S,k B Q B,k B F A,k I O M,k B E S,k D I Q,k E Q S,k I B R,k D E G,k D J M,k A I O,k F S R,k G E S,k E G F,k E K K,k D A F,k F M R,k F K B,k B K R]),
  ([P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I K O,k I O A,k I O L,k I O O,k I G D,k A A J,k B I B,k D K R,k D O B,k D Q M,k B E J,k D O F,k D Q Q,k D S S,k F I O,k B G M,k B D O,k F G S,k I K B,k D S D,k B I Q,k F E F,k B I O,k B Q G,k E S A,k D K I,k G J A,k G J B,k F B Q,k F F R,k F G J,k B O S,k B Q B,k F S S,k D D J,k G M D,k D L J,k F S Q,k F S R,k B J T,k D G Q,k D J K,k D J O,k I A J,k I F G,k B B K,k E A D,k E M S,k B Q O,k D F L,k E T F]), ([N F I L,P B D F,N K M O,P K M Q,P A B D,P M O R,P L Q T,P F K M,N E F G,P G K O],[k A A B,k A A I,k A A O,k A A R,k A A S,k I O Q,k D D J,k G M Q,k B G D,k D F A,k D K R,k D S G,k E A B,k E A D,k D F J,k D S J,k A M A,k G I K,k G S S,k A L T,k I A I,k I J T,k I D O,k E J E,k I A L,k F L A,k F L B,k G D B,k B S K]),
  ([P F I L,N D I Q,P D E G,P L Q T,P L M Q,N D G K,N G L O,P D G I,P A B D,P I L M],[k A A E,k A A I,k A A O,k A A R,k A A S,k I O Q,k E I J,k E T M,k F F Q,k B E K,k B G D,k D S G,k F J L,k A K A,k D S S,k D S J,k B S B,k B S D,k I J T,k G D M,k F F T,k D J R,k I D O,k E R K]), ([P B D F,P A B D,N K M O,P K M Q,P D E G,P M O R,P L Q T,P F K M,N F I L,P G K O,P F G I],[k I O R,k D T L,k A G T]),
  ([N D I L,P G M Q,P F G I,P D E F,P L Q T,N G M O,P K M Q,P L M Q,N K M O,P D E G,N G L O,P D G I,P I L M],[k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k B E I,k B E K,k B M I,k B S I,k B I B,k B F J,k B G D,k D B R,k D K R,k D Q M,k D S G,k D O F,k D Q Q,k D S S,k B F I,k D S J,k F S S,k F S Q,k F S R,k B J T,k D G Q,k D G S,k D G T,k D J K,k D J M,k A B G,k E B T,k G A O,k A T O,k G A Q,k E E J,k G E F,k I O S,k A T B,k G M D,k I O T,k A T F,k B Q O,k B R J,k F O J,k B M Q,k B T E,k G E I,k G E J,k D F L,k D I A,k E G L,k E G M,k F Q I,k E G S,k I D T,k G O L,k G S K,k I J T,k I F J]), ([P E F G,N L Q S,P L Q T,N G L O,N A D I,P E G I,N E F J,P F G I,N B D I,N E I L],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A S,k I O Q,k A M K,k F M E,k F I D,k B O S,k B G D,k B Q B,k B K O,k D R B,k D S J,k F J J,k E O A,k B T M,k D M D,k E R K,k E R E,k I D O,k B T L])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N F I L,N E F G,P L Q T,N L Q S,N E G J,N B D I,N A D I],[k A A A,k A A B,k A A I,k A A M,k A A O,k A A R,k A A S,k I O Q,k F I D,k B M I,k B O I,k D G D,k B G D,k D J E,k D K R,k D R B,k A L S,k A B S,k D S J,k G M D,k G I K,k A L R,k B L S,k B M J,k B S Q,k E T B,k F J A,k F J I,k I D O,k E D K,k B K R,k D F J,k F O S,k E S S,k D J M]), ([N B D F,N D F I,P B E I,N E G J,P L Q T,P F L Q,P E G I],[k A A B,k A A O,k A A S,k F M D,k D B R,k B K R,k F O J,k F J F,k E F J]),
  ([P D I L,N E I L,P E G I,P I L M,P L M T,P L M Q,N G L O,N E F J,P F G I,P L Q T],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k E G F,k E K K,k F B O,k G D O,k B E K,k D A D,k D K R,k D Q M,k D S G,k D S S,k G J B,k I J T,k F B S,k I Q B,k I Q D,k A O E,k E T M,k G Q L,k I A R,k D I A,k I Q E,k E A O,k E J M,k B J T,k F S F]), ([N E I L,P K M Q,P F G I,P D E F,P L Q T,N G M O,P L M Q,N K M O,N G L O,P D G I,P I L M,P E G I,P L M T],[k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k B E K,k B I B,k D O B,k D Q M,k D Q Q,k E O T,k G J B,k I Q F,k B Q B,k F S R,k I Q A,k D J O,k B B K]),
  ([P E I J,P D E F,N L M O,P L M Q],[k A A A,k A A B,k A A D,k A A O,k A A S,k G I O,k B G D,k D O B,k E Q E,k B G B,k E O T,k D O R,k A O A,k G O D]), ([P M Q S,P B D F,P A B D,P L M Q,P I L M,N F I S],[k A A I,k E J A,k G S T,k B E K,k F L A,k D D Q]),
  ([P B D F,P L Q S,P A B D,P L M Q,P I L M,P D F I],[k A A I,k A A O,k A A R,k A A S,k D T T,k E A B,k E A D,k B E I,k B E K,k D S G,k I Q J,k D M T,k I J T,k E J E,k I A L,k F L A,k B A A,k D D Q]), ([N E F G,N D I L,P I L M,P L M Q,N F G J,P D F I,P L Q T,P D E G,N F I Q,N F G K,N G M O],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k I O Q,k D F J,k D F L,k F I G,k B E K,k B S I,k B F J,k B G D,k D K R,k D S G,k D S S,k B F I,k D S J,k F S S,k G I K,k I K A,k B J T,k G Q I,k E B T,k D J R,k E R K,k I D O,k I Q K,k B Q O,k E T G,k G A L,k G E I,k B D G,k D F O,k I D R,k D F Q,k I F B,k F I I,k I I L,k I F F,k E D B,k G G E]),
  ([P D E F,P I L M,P L M Q,P F G I,P L Q T,N G M O,N G L O,P D G I,P E G I,P L M T],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k I O Q,k B F A,k B E K,k I G D,k B G D,k D K R,k D O B,k D Q M,k B F I,k D O F,k D Q Q,k I Q I,k B G M,k D S J,k E O T,k B Q F,k E R R,k G J B,k I Q F,k I Q G,k B Q B,k B S I,k F S Q,k F S S,k F S R,k D G S,k B J T,k D J M,k G A O,k E B T,k G A Q,k I O S,k A T B,k D D J,k D G D,k G M D,k G M Q,k A T A,k E O R,k I Q L,k A G T,k E M R,k E M S,k F S O,k D T L,k D M E,k G O M,k B R J,k B R L,k I E B,k G E J,k D T I,k D I A,k I F J,k E Q I,k G S K]), ([P I L M,P F G I,P L Q T,P L M Q,P D G I,P E G I,P L M T,N G I O],[k A A B,k A A I,k A A K,k A A O,k A A S,k B A Q,k B E I,k D B R,k D O B,k D Q M,k B B A,k F O G,k I Q M,k B O Q,k B O R,k B O S,k F D G,k F D L,k G J A,k D A Q,k E R R,k G L A,k F M B,k E E T,k B L A,k F J D]),
  ([P E I L,P B F I,N F G J,P L Q T,P F G I],[k A A B,k A A K,k A A O,k A A R,k A A S,k A R D,k E S A,k D B R,k A R B,k F M B,k F O G,k B L A,k E E T,k F J D]), ([P Q S T,P L Q S,P D E F,P E F G,N G I T],[k A A B,k A A M,k A A O,k A A R,k A A S,k I F J,k F B S,k D O B,k F S O,k A T L,k G O M,k A T K,k D G S,k F S Q]),
  ([N G M O,N G I S,N J K M,P F J O,N F G M,P D E F,P E F G,N G I T,P L M O,P G K O],[k A A G,k A A K,k A A M,k A A O,k A A S,k D M I,k B B J,k A A J,k I E A,k D S G,k I J G,k I Q R,k D S R,k I J T,k G O Q,k I D T,k I E E,k D S D]), ([P E F G,N I L M,P L Q T,N G I L],[k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k D E A,k D I O,k D L I,k D Q E,k A A J,k B G D,k D O B,k D Q M,k A M E,k B G B,k B B G,k F D G,k I B L,k F D M,k B B F,k D A O,k I Q Q,k G I T,k G J A,k G J J,k D M D,k B O S,k D G M,k E M R,k E M S,k I Q S,k I E D,k D S A,k I B O,k I L R]),
  ([P K M O,N I L M,P L Q T,N G I L],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k D E A,k D I O,k D L I,k I Q T,k I B O,k D K R,k D Q M,k B O Q,k I L R,k B B G,k A T E,k E I L,k E T Q,k I A S,k B B F,k A T D,k E Q I,k G I M,k G I O,k B Q B,k B Q F,k E S A,k D A B,k I Q E,k E J R,k F S D,k F S F,k D J M,k B J T,k E A O,k F J L,k G D L,k B R S]), ([P F I L,P B E I,N J K M,P L S T,P M O R,N K M R,N E G J,P L Q T,P E G I,P L M R,P L Q S],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k B I A,k F I B,k B Q B,k A T E,k B F J,k E T O,k F F S,k F F T,k D S G,k A T D,k B F K,k B I J,k D R A,k I J T,k I Q E,k E R A,k D S D,k E J Q,k I D T,k F S D,k D J K])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P B D F,N F I S,P L M R,N J K M,N A L M,N K M O,N F I L,N E F G,P L Q T,P D E G],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k D E T,k D K Q,k D O A,k D Q L,k D S A,k A I B,k D A Q,k A M A,k A T L,k B B G,k A E E,k A L T,k A T K,k B B F,k E K M,k F S Q,k F S R,k F S S,k D G Q,k D J M,k B J T,k F M A,k I O R,k D S D,k B I J,k G T A,k E J D,k G D D,k F L B,k B S M]), ([N E I L,N D L M,P L S T,P L M R,P L Q S,P L Q T,N I L M,N J K M,N A L M,N K M O,N E F G,P E G I],[k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k D A B,k D Q L,k D S A,k B O Q,k A A J,k B G S,k B F J,k D S G,k G J B,k B F K,k B Q B,k I R B,k E R A,k D G B,k G M D,k I E D,k E O S,k B M J,k B S Q,k D F L,k I R D,k B Q O,k F T I,k A L S,k E G G,k E K L,k F B R,k F B S,k A L R,k F J I,k F J A,k B I J,k I J T,k B K R,k E D J,k E T E,k F Q K,k D K B]),
  ([N G I L,P L Q T,P L M Q,P L M T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k B D J,k B A R,k D E B,k D I Q,k D L J,k A A J,k D Q M,k D S G,k B D I,k I Q O,k B A J,k D Q E,k D Q F,k I B L,k I Q T,k I R A,k D O T,k D S A,k E J G,k F D A,k I J G,k I J R,k I R E,k E R T,k F E J,k F E K,k B Q G,k B I J,k I J T,k D S D,k F E E]), ([N L M R,P M O R,P L M Q,P G I L,P L Q T],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k B I G,k I K D,k D O I,k A A J,k B A T,k E I R,k F A S,k F E S,k I F O,k I G B,k B G D,k D K R,k D O B,k D S G,k D K I,k D K L,k B A S,k B M D,k B R O,k D F E,k D S J,k G J A,k F G I,k E F T,k B O S,k I J T,k F S K,k E O G,k E O I,k F S I,k F G M,k B J T,k G Q D,k G S Q,k D G S,k E B O,k D D J,k G E A,k F J M,k B R J,k B R L,k G S K,k G E B,k E Q I,k D I A]),
  ([P M O R,P G I L,P L M Q,P L Q T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k I O Q,k I K D,k I R G,k F I D,k A A J,k B G T,k B A T,k F A S,k F E S,k F G L,k I G B,k D K R,k D O B,k D S G,k B I A,k D T J,k B A S,k B M D,k D F E,k B I J,k D O K,k G J A,k F G K,k E F T,k B O S,k D K I,k G J K,k E O I,k F S I,k I J G,k D S D,k D G Q,k F G M,k G S O,k I J T]), ([P L Q T,P L M T,P L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I R F,k F I D,k B I D,k D K R,k D O B,k B A T,k E I R,k F A S,k F E S,k F G L,k I F O,k I K D,k I R I,k B A S,k B M D,k B R O,k D D B,k D F E,k D O K,k G J A,k D S S,k E F T,k B O S,k B E K,k F S K,k E O G,k F S I,k G J K,k B J T,k B Q J,k D G S,k D S A,k E B O,k G J T,k G E A,k D S M,k G Q F,k B R I,k D T R,k F J M,k I A G,k D D I]),
  ([P L Q S,P G I L,P K M O,N E I L,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k A Q E,k F I B,k B I D,k B A T,k E I Q,k F A R,k F E R,k F G L,k I E J,k D K R,k D O B,k B A S,k B M D,k B R O,k D D B,k D F E,k D O K,k G I R,k E F S,k B O S,k F S K,k E O F,k F S I,k B J T,k B Q J,k D G S,k E B M,k G J T,k G E A,k D S M,k G Q F,k B R I,k D T Q,k F J M,k G S L,k D D I]), ([P A B D,P K M R,N L Q S,N E I L,P F I L,P B D F,P D F G],[k A A B,k A A I,k A A K,k A A O,k A A S,k I O Q,k A O E,k D T O,k D T Q,k D K M,k A A J,k D K R,k D O B,k D I F,k B J A,k G Q E,k E A G,k G S M,k I I S,k F S F,k D S Q,k B Q J,k G L M]),
  ([P D E J,N F G L,P I K O,P A D G,N D F I],[k A A B,k A A I,k A A M,k A A O,k A A S,k I G F,k D K R,k F R O,k F S K,k G M L,k E F R]), ([P E F G,P F I L,N L Q S,N E I L,P K M O,P B D F,P G I L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A O E,k G I S,k B D J,k B I D,k E J J,k A M S,k D D B,k A S K,k B D I,k A J B,k G M B,k A T K,k A Q S,k B M D,k B L T,k A O L,k D K G,k D G S,k I R M,k E F D,k B J T,k B Q J,k D T O,k I R L,k G J T,k D D M,k D S M,k G Q F]),
  ([N D E J,N A F G,P K M O,P B D F,N E G K,P I K M,N I Q S,P F L Q,N E I L,N I L R],[k A A I,k A A K,k A A M,k A A O,k I O Q,k D K L,k B J T,k B Q J,k A A J,k B I D,k E A G,k G J T,k G L M,k D S M,k D S Q,k I I A,k D J L,k F F F,k F K E,k B S L,k G A E,k G D Q,k I A B,k E A M]), ([P F I L,P B D F,P K M O,N E I L,P G I L,N L Q S],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k A O E,k A Q E,k I R O,k B D J,k B A F,k D K K,k D K L,k D K M,k A A J,k B A T,k E J J,k D K R,k D S G,k D I F,k A Q F,k D F E,k B D I,k B B F,k B J A,k I J J,k E I F,k A Q S,k A Q M,k F E T,k F F D,k D K G,k F E M,k D I J,k I R Q,k F R O,k F S F,k G O J,k E J O]),
  ([P D E J,N D I K,N L Q S,N E I K,P K M O,P Q S T,P B D G,P G L Q,N D G I],[k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k I O Q,k B M D,k B F E,k B G D,k D K R,k D S J,k E S G,k F R R,k F S K,k A L L,k E B G,k E F R,k E G D,k B K B,k I B Q,k I E G,k D E L,k G F L,k I I S,k D L A]), ([P B D F,N L Q S,N E I L,P K M O,P G I L],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k A Q E,k I R R,k B D J,k D K L,k B G D,k D B R,k D F A,k D O B,k D S G,k D K A,k A R S,k D A Q,k G M T,k B D I,k B G B,k A T L,k I J J,k F O Q,k F S B,k A E E,k A Q S,k A T K,k A E B,k D K G,k E J T,k E K I,k I R S,k B J T,k B Q J,k D T O,k E A E,k G J T,k G Q E,k D D M,k B G K,k I I S,k D S Q]),
  ([P K M R,P A B D,P G L Q,P I K O,N E G I,N B D F,P M R S,P L O R,P A E I,P A E G,P D E F,N L Q S],[k A A B,k A A D,k A A I,k A A K,k A A O,k A A S,k I I S,k B D L,k A A J,k D K R,k D O B,k D S G,k G K R,k G K S,k G K T,k A T L,k I J J,k A T K,k E I B,k E I D,k E Q L,k E Q A,k I E O,k I I A,k G T S,k D G S,k D I J,k B R I,k F A J,k G A G,k B R O,k E B G]), ([N E F K,P E F G,P L O R,P K M O,N F G L,P M O Q,P A E K,N K M R],[k A A K,k A D F,k D G R,k A A J,k G M O,k G Q F,k I E O,k E G R])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N D E J,P G I L,P K M O,N L Q S,N E I L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k A Q E,k I R T,k B D J,k B A F,k B O F,k D K L,k G K A,k B J T,k B Q J,k B I D,k B G D,k B O O,k D O B,k A Q F,k D K A,k B D I,k B B F,k G J T,k B G B,k F K M,k G I R,k A Q S,k A Q M,k D S M,k B G K,k B O S,k D K G,k D S Q,k I S A,k B O G,k D A E,k D J L,k D K F,k F B D,k F F F,k F G F,k B Q Q,k E S O,k D F E,k E O B,k I S B,k F R Q,k E A R,k E F M,k F M M,k F K A,k B K O]), ([N K M R,N G L O,P K M O,N E F J,P G I L,N B D F,P D E J,N F L O,N E K M,N E G K,N E I K],[k A A D,k A A M,k A A O,k A A R,k A A S,k A I G,k D A E,k D J L,k D K F,k B I D,k B A T,k B G D,k D K R,k G O G,k I B Q,k B A S,k B G A,k B Q Q,k F R R,k D G L,k E S O,k E F M,k E J T,k D F E,k E O B,k G M M,k G M O,k D S M,k D G R,k F B D,k F K A,k F M M,k B K O]),
  ([P E F K,P I K M,P K M O,P D I L,P L O R,N B D G,N E F J,P J M R,N E G K],[k A A B,k A A K,k A A M,k A A O,k A A R,k A O G,k A M O,k B O S,k A A J,k G I L,k E Q B,k A T K,k G R G,k B M L,k B S T,k F I Q,k F K Q,k E B R,k E G J,k F M Q,k G B T]), ([P E F G,P I K M,P K M O,P L O R,P D I L,N E J M,N B D G,N A D G,N E F K,N G L O,P D E F,P G L Q],[k A A B,k A A O,k A A R,k A A S,k B D E,k E O B,k D K R,k G M O,k B M M,k B T B,k F I Q,k F I T,k E B R,k B K T,k F M S,k F Q A,k G B T,k E D I]),
  ([P D G I,N E J M,P L O R,P K M O,P B E G,P D I L,N B D F,P G I L,N G L O,N E F J,P J M R,N E G K,N E G I,P I K O],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k B D Q,k D I G,k B O S,k A A J,k F A L,k I G F,k B A T,k E F M,k E J T,k B G D,k D B R,k D K R,k B E I,k D I J,k B A S,k B G B,k F O J,k I S F,k B G K,k F A F,k I S G,k G O I,k A M F,k D F E,k B Q T,k D G B,k E S O,k E F B,k B K D,k F I S,k E B R,k B K T,k F M S,k F Q A,k G B T,k E D I]), ([P G I L,P K M O,N E I L,N I L M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A S,k I O Q,k A Q E,k I R K,k B D J,k B A F,k D K L,k G K A,k A A J,k B G D,k D B R,k D K R,k D O B,k D S G,k A Q F,k D K A,k I R T,k I S D,k B D I,k B B F,k B G B,k F O O,k G I R,k I J J,k F O J,k E S G,k F S K,k F S S,k A Q S,k A Q M,k F A F,k F B I,k D K G,k I S E,k I I S,k D S Q,k B G K,k G J R,k I S I,k A K R,k B R O,k A K Q,k E B G,k I R S,k B K K,k E K I]),
  ([P E F G,P E M R,P D E M,P B D G,N I Q S,P D E F,P F G I],[k A A M,k A A O,k A A S,k I O Q,k E M L,k E M O,k F R J,k B G D,k D Q B,k A E S,k D S J,k E K I,k I D L,k F R T,k G F J,k D M D,k E K B]), ([P J M R,P D E J,P Q S T,P D E M,P B D G,P D E F,N D I K,N G I L],[k A A B,k A A I,k A A O,k A A R,k A A S,k I O Q,k D B F,k D L J,k B G D,k D K R,k D Q M,k A E Q,k B G A,k B G B,k D S J,k E S G,k F S F,k F S S,k E K A,k B G K,k A L S,k E B R,k E K L,k I B M,k A L R,k E K Q,k I I S,k A L E,k A K J,k D L A,k A L D,k G F L,k I S K,k B K M,k D F F,k A J E,k G M D,k A E J,k E J J,k E J S,k F R O,k G T O]),
  ([N A B D,P B D G,P K M O,N L Q T,N E I L,N G I L],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k B D J,k D B F,k D K O,k I B O,k A A T,k A D R,k B J Q,k B J T,k B K B,k B I D,k D K R,k D O B,k D Q M,k B D I,k A E Q,k E S G,k F S S,k E O T,k E K A,k A Q S,k D R D,k E K L,k B K O,k D K G,k D T E,k I I R,k E K I,k I S L,k D E D,k D S Q,k I B M,k I I S,k D S M,k D S O,k D B M,k D E L,k D J L,k D M B,k B J E,k A E T,k F F M,k E L B,k E K O,k E K R,k F R M,k G F M,k D K S,k I D J,k B M E,k D F G,k E I G,k G M D,k A B Q,k E F B]), ([P B D G,P K M O,N L Q T,N E I L,N G I L],[k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k I O Q,k I S M,k D B F,k D E B,k D L J,k G K A,k I B O,k D K R,k D O B,k D Q M,k A E Q,k E A T,k F J L,k B Q K,k A T L,k G J A,k B B G,k E B R,k I D A,k A T K,k B O S,k B B F,k F S S,k G A K,k F S Q,k E B D,k B Q J,k D G S,k D E F,k D E G,k G L T,k G A O,k D S Q,k I I S,k E I K,k G M Q,k G M T,k D D D,k B R I,k D T L]),
  ([P E F G,P L Q S,P E G I,P F G I,N E F J,N G K M,P D G K,P D E G],[k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k A M K,k B O S,k B F R,k D J F,k B B F,k E O A,k D M D,k E R E,k G A Q,k B T K,k E G G,k E K L,k F J J,k F M E,k B K O]), ([P G K O,P L Q S,P A B D,P E G I,N G K M,P F G K,P K O S,P D G K,P D E G],[k A A I,k A A M,k A A R,k G T K,k E R F,k G M Q,k G D L,k B T K,k E T O,k E A M,k F M D]),
  ([P F I L,P L Q S,P D F L,P A B E,P B E I],[k A A R,k A T E,k E T O,k A T D,k F J F,k E F I]), ([P L Q S,P A B D,N E G J,P B E I,P E G I,N G K M,P D G K,P F G I,N E F J,P L O T,N L Q T],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k B J G,k F I B,k B Q B,k D J E,k B J E,k D R D,k I S Q,k D S I,k D F I,k I S R,k D J M,k F S D,k F S R,k A L S,k E G G,k A L R,k E D J,k F O S,k B K R,k I S S,k D G D,k G M D,k F J I,k B S Q]),
  ([P A B D,P K M R,N G K M,P L O R,P F G I,P M R S,P D G K,N E G J,P B E I,P E G I,N E F J,P L O T,N L Q T],[k A A B,k A A K,k A A O,k A A S,k I S T,k B O S,k B Q B,k A A J,k B F R,k D G K,k D J E,k D K R,k D S G,k I I S,k D J F,k I J J,k F F E,k G K R,k G Q M,k I D A,k B B F,k E Q L,k E M O,k E R D,k I A B,k D F I,k D J M,k E S R,k G A D,k B Q O,k E A G]), ([P F I L,P L Q S,P D F L,P E G I,P B E G],[k A A R,k A T E,k E T O,k A T D,k F M D,k E J Q])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P K M R,P M R S,P F G I,N E F J,N G K M,P D G K,P E G I,N E G J,P L O R,P B E I,P L O T,N L Q T],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k I T A,k F I A,k B Q B,k B G S,k D J E,k D K R,k A A T,k B J T,k B G M,k B K R,k E S G,k F S F,k F S S,k B E K,k I I S,k E K L,k I S Q,k I T B,k D G B,k G M D,k F J A,k B M J]), ([P L Q S,N D I K,P D I L,N E G J,P B E I,P E G I,N G K M,P D G K,P F G I,N E F J,P L O T,N L Q T],[k A A R,k I S T,k E K L,k B K L]),
  ([N F I L,P M O Q,P K M O,N K M R,P D I L,N D I K,N M O S,N E F G,P F G M],[k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k I O Q,k G M R,k G M T,k D Q M,k D G R,k G M D,k B M J,k B S Q,k D F G,k F M Q,k I D Q,k E B R,k D K S,k B J T,k F J O,k G F M,k E K R]), ([N J M R,P K M O,N E G J,N E I K,P B E I,P D G K,N E F J,P L O T,N L Q T,N E K M,P L O R,N G I L],[k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k D J G,k D I Q,k D L J,k I B O,k B O S,k B Q B,k B I D,k B F R,k D S Q,k I B M,k D J F,k I T D,k D S M,k B B F,k B B M,k D A E,k D J L,k D K F,k D M B,k B B L,k E R D,k F S R,k F B L,k F F M,k E O A,k I T E,k F R M,k D F M,k I I R,k I T F,k E F B,k E J J,k E O L,k A O B,k D G R,k F A A,k F J T,k F M I,k B K R]),
  ([P A B D,N D F G,P L O R,N E J M,P K M O,P B E G,N E F I,P F I L,P I K O,P E G I,P D I L,P D F L],[k A A B,k A A I,k A A M,k A A O,k A A R,k A A S,k I G F,k A T E,k E B R,k D K R,k A T D,k E A G,k F M D,k E F B,k E T L,k F I S,k D F T,k B K T,k F M S,k F Q A,k G B T,k E D I]), ([P F I L,P G M R,P I K O,P E G I,P A E G,N B D G,P L O R,N E J M,P K M O,P B E G,N G J M,P D E F],[k A A B,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k B Q J,k A T E,k E O L,k B G D,k D K R,k D Q M,k A T D,k A M E,k D S J,k E S G,k F S F,k F S S,k E G T,k D F F,k A K L,k I T B,k D J G,k E S Q,k D T E,k B G A,k I T I,k I I S,k B K B,k B K D,k F J B,k D L A,k E J J,k E J S,k E K I,k F R O,k G F L,k G T O]),
  ([N M O R,N E I L,N L Q T],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k I O Q,k B D J,k D S S,k D A D,k D K L,k D K O,k B G D,k D K R,k D O B,k D Q M,k B D I,k B E K,k B G B,k G J A,k G J B,k A Q S,k G J K,k B O S,k D K G,k D S A,k G K A,k I S J,k D I O,k D L I,k I B O,k I S O,k B R S,k I T G,k B G A,k B G K,k I T D,k G J T,k I B M,k D R I,k B Q J,k B M T,k B T J,k F S S,k I T J,k G M D,k G M S,k D F F,k B M L,k B S T,k F I Q,k F M E,k E B R]), ([P E F G,P E G I,N L Q S,P D E G,P L M T,N A D I,N L M O,N E F J,N B D I],[k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k A I L,k D Q Q,k B O S,k B F D,k E Q Q,k B G D,k E O A,k E Q T,k D L J,k D Q E,k D S J,k D M D,k B A Q,k F M E,k E R S,k E R E,k B K O,k I Q B,k F J J,k B I M,k B T L,k B T M,k I D O,k E R G,k E O B,k D M E]),
  ([N E F G,P Q S T,P I L M,P D I L,N L Q S,P D F G,N E G J,P L M Q,N L M O,P E F I,N F G J],[k A A B,k A A E,k A A M,k A A O,k A A S,k I O Q,k A L Q,k E G E,k E K J,k B M J,k B S Q,k D Q Q,k B G D,k D K R,k A L O,k F J A,k F J I,k D S J,k G I K,k E D F,k B K R,k E S T,k F O S,k D J R,k D J M,k E S S,k D F J,k I D M,k I D O,k G I D,k F Q T,k E D Q]), ([P D I L,P E F I,P L M T,N E F J,N E G J,P L M Q,P I L M,N F G J,P D F I,P M O R],[k A A D,k A A I,k A A K,k A A O,k A A S,k I R J,k E G E,k E K J,k F B O,k G E D,k F B M,k B Q B,k D S G,k A B T,k I J T,k B L S,k B J I,k I T M,k I T L,k D I Q,k F A O,k I F M,k A K R,k B R O,k A K Q,k E B O,k B K K]),
  ([P G I L,P A B D,P L M Q,P D E F,N D F K,P M O R,P B D I,P D F I,P I L M,P L M T],[k A A B,k A A O,k A A S,k I O Q,k I R I,k E I O,k E M J,k F G G,k F G I,k I F M,k B G D,k D B R,k D S G,k F J M,k A E R,k D S J,k I J T,k B R J,k F O J,k E B O,k B J I,k G E B,k G S K,k D I A,k G D R]), ([P E F G,N L Q S,P D E F,P L M Q,N L M O,P L M T,P F G I,N D I L,P D E G],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k I O Q,k E M O,k F R I,k F S O,k A G T,k D O F,k B S I,k B G D,k D K R,k G A M,k D M E,k F S Q,k D S J,k F S S,k A T A,k I E R,k D G S,k B J T,k G A O,k D T L,k E B T,k B R J,k B R L,k G S K,k G E J,k G E E,k D I A]),
  ([P D F G,P F G M,P I L M,P Q S T,P G K R,N E F G,P G L Q,P L M Q,N D I L],[k A A B,k A A I,k A A K,k A A O,k A A S,k I O Q,k B B T,k B S I,k G A L,k B G D,k D K R,k D S G,k G E I,k D F O,k D S J,k F S S,k G I K,k A F J,k B J T,k E S T,k E B T,k E D Q,k I D M,k G G K,k I I K,k I F D]), ([N L Q S,P D F I,N L M O,P L M Q,P D E G,N F G K,P I L M,N D I L,N G M O,P D E F,P L M T,P F G I,P L O R],[k A A B,k A A I,k A A K,k A A O,k A A S,k I O Q,k I T R,k B S I,k B G D,k D K R,k D O B,k D S G,k D F J,k D F L,k D S J,k F S S,k G I K,k A S D,k I J J,k I D O,k B J T,k A S I,k I T S,k B Q O,k E A A,k A S B,k G Q I,k I D L,k D J R,k E B S,k G E G]),
  ([N E F G,P L Q S,N L Q T,P D F G,N F G O],[k A A B,k A A O,k A A S,k D F O,k D K R,k D S G,k G I K,k I F A,k E T A]), ([N F I L,P M O R,P L M Q,P I L M,P L M T,P L O R,N E F J,N E G J],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k I R J,k B E I,k B E K,k D D J,k D G D,k B O S,k B Q B,k D J E,k D K R,k D S G,k D O F,k D Q Q,k G M D,k I T O,k B S I,k F S Q,k F S R,k F S S,k D G S,k D J M,k B J T,k G A O,k G M Q,k I T Q,k B A R,k D L J,k B B A,k I T T,k B J I,k I Q K,k I J T,k B Q O,k G A L,k J A A,k E M R,k F S O,k I E B,k D M E])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P E F G,P I L M,P L M T,P B E F,P F G Q,N E F I],[k A A I,k E L E,k A M E,k I F M,k D I Q]), ([P B D I,P D E G,N L M O,N L Q S,P L M Q,N G L O,P E G I,N A F I,P D G I,P F Q T,N D F I,P I L M],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k I O Q,k A E I,k E K J,k D Q Q,k B G D,k D K R,k F S R,k D S J,k F S S,k D J M,k B J T,k G A Q,k E A O,k F J L,k B S B,k B S D,k I D O,k G D M,k G D I,k D J R]),
  ([P B D F,P F Q T,P D F Q,P F L M,P L M Q],[k A A B,k A A K,k A A O,k A A S,k E A O,k E J M,k D K R,k B J T,k F S F]), ([N E I L,P L M T,P L M Q],[k A A B,k A A D,k A A I,k A A K,k A A O,k A A S,k I R J,k D A D,k D K L,k A A J,k D B R,k D K R,k D O B,k D Q M,k D S G,k I T K,k G J A,k G J B,k I J L,k B O S,k B Q B,k D K I,k J A B,k A O E,k E I J,k E O K,k E T M,k F F Q,k G Q D,k I A R,k D I A,k F O M,k I J T,k J A D,k B J I,k D F E,k G I K,k F E O,k F F I,k D E B,k D I Q,k J A E,k B S I,k G D O,k J A F,k F M D,k F O J,k B K R,k E F F,k F J F]),
  ([P I L M,P D E F,P L M Q,P L M T],[k A A I,k A A K,k J A G,k B E K,k E R R,k I Q I,k B Q F]), ([P D E G,P A B D,P D F L,P F G I,N I L M,P E I L,P L M Q,N E I J,N L M O,P F G J],[k A A B,k A A D,k A A E,k A A M,k A A O,k A A R,k A A S,k I O Q,k D M M,k D Q E,k D R J,k B G D,k D Q M,k A R R,k B A T,k E Q Q,k E S O,k F E R,k B G B,k D S J,k E R B,k F F E,k A J I,k B A S,k B T F,k D J I,k D T E,k E B G,k G O B,k B R O,k A K F,k E F F,k A K E,k F I S,k E D F,k B K S,k F O T,k F R A,k D K G,k E D Q,k F A L,k G G Q,k D I L,k I G L]),
  ([N L M O,P D E F,N B D F,P L M Q,P F G I,N I L M,P E I L],[k A A B,k A A K,k A A O,k A A R,k A A S,k I O Q,k I Q I,k D M M,k D Q E,k B G D,k D B R,k D Q M,k B Q F,k E O L,k E S O,k F E R,k B G B,k D S J,k F O J,k E E O,k B K D,k B Q O,k D K D,k F F E,k J A J,k D T E,k A I M,k B L M,k G K Q,k G I G,k G I M,k E Q L,k E Q E,k G T O,k G O B,k G O D,k B E A,k D B K,k B Q T,k D G I,k F Q G,k G A T,k E D F]), ([P D F I,P F G J,P K M O,N E F I,P A B D,N I K R,N L Q S,N K L Q,N E I J,P E F L,P F I K],[k A A A,k A A B,k A A M,k A A O,k A A R,k I O Q,k D R L,k I I R,k A O D,k A J O,k E T I,k B G R,k E T L,k G K K,k B S R,k D F R,k D F S,k D K G,k A T D,k I G G,k E D R,k D S Q,k B K S,k I I S,k F O T,k B D S,k E D I,k D G F,k G B Q,k G B O,k G R D,k I G Q,k D Q O]),
  ([P G M R,N F K R,P F G M,P E G M,P D E F],[k A A M,k A A O,k G L G,k G R F,k E Q B]), ([P D F K,N E K M,N K L Q,P F I R,P F I J,N F L O,P D E F,N L Q T,P E G I,N L Q S,P F G M,P E G M,N D Q S,P K M O,N D L O],[k A A D,k A A M,k A A O,k A A S,k I O Q,k I I R,k G B Q,k B G D,k D S J,k G G O,k J A M,k D R I,k I I S,k B G A,k D G R,k G L Q,k D O O,k E Q B,k D Q K,k G O I,k G S I,k D S O,k I J D]),
  ([N K M R,N D F K,N F Q S,N E I J,P F I J,N B D F,N E K M,P E G J,N I K M],[k I O Q,k G L R,k D K F,k D Q O,k F M J,k G T M,k B T S]), ([P B D L,N F Q R,N B D F,N E I J,P E G M,N L Q S,N F Q S,P E G J,P D E F,N L Q T,P E G I,P F G M,P K M O,P A B D,P D E K,P D L Q],[k A A B,k A A G,k A A I,k A A O,k A A R,k A A S,k I O Q,k A F O,k B F E,k B G D,k D O B,k D Q M,k E D O,k E D I,k D S J,k E O T,k F E A,k G I M,k G B M,k A M L,k D T E,k E Q F,k G G B,k G M D,k E D Q,k E O L,k G G G,k G I G,k G O J,k G T B,k J A L,k B Q T,k B R F,k J A O,k B R I,k J A Q,k G T D,k D R I,k D S Q,k G L K,k G R Q,k F M J,k B T R]),
  ([N M R S,N B D L,N E I J,P F I J,N F Q R,N I K R,P E G M],[k A A A,k A A B,k I O Q,k B D J,k D R I,k D S Q,k B D I,k G L K,k G R R,k F O T,k B T R]), ([N D E G,P A B D,N B D F,N L Q S,P D E F,N L Q T,N E I J,N B D I,N M O R,N L Q R,P E L Q,P L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k A G R,k I T K,k B D J,k D B T,k D S S,k B Q B,k B Q E,k B Q F,k B I D,k B F E,k B G D,k D Q M,k B Q O,k B Q S,k B D I,k G E K,k D S J,k F E A,k G I M,k G M D,k D T E,k A O M,k E Q D,k E Q F,k E O L,k E Q K,k E Q L,k G M J,k G I G,k D S A,k G T O,k G O J,k B S G,k J A L,k A I R,k B Q T,k J A R,k F Q G,k J A S,k I I S,k B G A,k D K F,k D B J,k F O T,k G O F,k B T S,k D S M,k G T M,k E S I,k D B L,k G L R]),
  ([P G I K,P A B E,P E G M,P I M Q,P D E G],[k A A A,k A A B,k A A D,k A A R,k B D J,k B D I,k B A J,k E Q M,k B A T,k B T F,k B B B,k E E A]), ([N B E I,P E G M,P F I K,N M O R,P D E G,P L M O,P E L Q,N D F G,P D E F,P Q S T,N K M R,P D F L,P I M Q,N E I J],[k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k B K S,k D A D,k B Q F,k A A J,k B G D,k J B A,k G D J,k D S J,k D Q B,k E R Q,k A G D,k D A A,k D A E,k G T O,k E F K,k E Q L,k F I S,k A O M,k B T F,k I K Q,k E Q Q,k D S A,k D Q I,k G J Q,k F A F])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P B E I,N D F K,P F G I,N B D F,N D F I,P A B D,P Q S T,N E G J,P F I K,P E I L],[k A A M,k A A O,k A A R,k A A S,k I O Q,k F M J,k F O I,k E E B,k F R A,k B G D,k D K G,k B K R,k E D Q,k D S J,k F E M,k F M D,k D I L,k G T B,k G T O,k A K M,k A K O]), ([P B E G,P A B E,P F G K,P L M O,P D F L,N K M R,N M O R,P F L Q,N D F G,N E F G],[k A A B,k A A I,k A A O,k A A R,k A A S,k F I S,k A F Q,k B F E,k D K R,k D Q M,k E F E,k E D R,k E F G,k B B G,k G J F,k B B F,k D S A,k E D S,k G O G,k D J L]),
  ([N B E I,N K M R,N M O R,P D E G,P F G K,P L M O,P D F L,P F L Q,N D F G,N E F G,P F I K,P E L Q,P Q S T,P I M Q,N E I J],[k A A D,k A A I,k A A O,k A A R,k A A S,k A G S,k B K S,k D B R,k J B B,k J B E,k B T F,k B T O,k F Q L,k E Q Q,k B B L,k D S A,k B B M,k I B O]), ([P F I J,P M R S,P A B D,N B D F,N M O R,P E I L,P D E G,N E F G,P I M Q,N E I J,P L M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k A Q R,k A S J,k E M I,k E T I,k F F K,k D F E,k B Q F,k A R D,k B F E,k B G D,k D B R,k D Q M,k B D I,k B R E,k A G G,k A J D,k A R L,k E R T,k A R B,k D S J,k F O J,k E R B,k A T D,k A E D,k D T E,k I I S,k B R O,k J B F,k E E B,k F R A,k J B D,k B K R,k E D Q,k A J L,k F M D,k G I B,k D I I,k D I L,k G R E,k F A L,k D K G,k F O T,k E D E,k E D I,k F T R,k G B Q,k D R M]),
  ([P F I K,P D F K,P K M O,N K M R,P A B D,P B E I,P D F I,N E F I,N L Q S,N E I J,P F G J],[k A A A,k A A B,k A A I,k A A O,k A A R,k A A S,k E T K,k B D J,k B F E,k D K R,k D Q M,k B D T,k D K F,k B D I,k A R F,k F F E,k F O T,k A R E,k J A L,k E D I,k A O K,k G B Q,k D G R]), ([N F I K,P F G K,P K M O,N K M R,P D F L,N D Q S,N E G I,N E F I],[k A A I,k A A O,k A A S,k I O Q,k A R M,k D G A,k B G D,k A Q B,k D S J,k D J L,k I G M,k G O G,k G G R]),
  ([N E G I,N K M R,P K M O,P A B D,P B E I,P D F I,N L Q S,N E I J,P B D Q,N B D F,P F G I],[k A A B,k A A I,k A A O,k A A R,k A A S,k A M G,k D I Q,k D B R,k D Q M,k E S O,k F O J,k B Q O,k B Q Q,k F F E,k D T E,k E D Q,k J B J,k A J O,k J B I]), ([N K M R,P K M O,N B D I,P B E G,P D E G,P A B D,P B E I,P D F I,N L Q S,N E I J,P B D Q,N B D F,P F G I],[k A A A,k A A B,k A A I,k A A M,k A A O,k A A R,k A A S,k J B K,k B D J,k B I D,k B G D,k D Q M,k E L K,k B D I,k B G A,k E L L,k I B O,k B A J,k D J G,k D J L,k D Q A,k I B M,k F M R,k D S M,k F B L]),
  ([N K M O,P F G I,N B D F,N I L M,P L M O,N M O R],[k A A B,k A A M,k A A O,k A A R,k A A S,k D S A,k I I Q,k D B R,k D Q M,k D T G,k F O J,k I B L,k F A B,k E S O,k G M J,k B Q O]), ([P G I L,P B E I,N K M R,P K M O,N B D F,P E I L,N E F G,P L M O,N L Q T,P L M Q],[k A A A,k A A B,k A A D,k A A K,k A A R,k I O Q,k B I A,k E L R,k D F E,k B O Q,k F O F,k A R D,k B E M,k E M A,k E M B,k F R A,k D T J,k E S O,k A I S,k A R B,k B K D,k E B R,k J A T,k E Q Q,k J B G,k J B K,k B Q T]),
  ([P A B D,N A B E,P K M O,N K M R,P D F I,P B E I,N L Q S,P B D Q,N B D F,P F G I,P D E F,N L Q T,N M O R,N L Q R,P E L Q,P L M Q,P D I L],[k A A A,k A A B,k A A O,k A A R,k A A S,k E L R,k E B R,k D Q M,k J A T,k E R B,k J B L,k B K R]), ([P B E I,N K M R,N L Q T,P K M O,N B D F,P L M Q,P E I L,N E F G,P L M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k B I A,k F O I,k J B O,k B D J,k D F E,k B O Q,k F O F,k A A J,k A R D,k E E B,k E M A,k E M B,k F R A,k B G D,k D O B,k D Q M,k D Q I,k D Q J,k I B O,k B D I,k A I S,k A R B,k B G A,k E O T,k B B G,k F A F,k B O M,k D E F,k B A J,k B B F,k D Q A,k E L S,k G O J,k B R A,k J B Q,k B J R,k B K A,k F K I,k E R B,k E K T,k I T G,k G B M]),
  ([N G I L,P D E G,N B E I,P K M O,N K M R,P D E I],[k A A A,k A A B,k A A I,k A A M,k A A O,k A A S,k B D J,k D B F,k I B O,k B I D,k D Q M,k B D I,k A F T,k D E F,k E R B,k B A J,k A I O,k B T J,k D Q A,k I B M,k E R O,k D S M,k A G D,k E S I,k D A E]), ([N E I J,N K M R,P L M O,N E F G,N B D F,P K M O,N L Q T,P L M Q,P E I L],[k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k I O Q,k B I A,k J B R,k D F E,k B O Q,k B Q F,k A R D,k B E M,k F E J,k D K R,k D T J,k A D S,k B K S,k E R T,k A R B,k G I K,k A A T,k J A T,k J B G,k J B S,k B Q T,k A R S,k E Q Q,k E S O,k E F B,k B T F,k F I S]),
  ([N E K M,N B E F,N K O S,P D E F,N K M R,P E I J],[k A A B,k A A D,k A A M,k A A O,k A A S,k D A E,k G L S,k D O B,k A F S,k D O S,k E O T,k E Q B,k B T A,k G S J]), ([N D E K,N A D E,P B G K,P G I K],[k A A D,k A A K,k F J S,k F M G,k B L F])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N K M R,P K M O,N L Q T,N B D F,N E F G,P L M O,P L M Q,P E I L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k J B T,k B O Q,k B I D,k B F E,k B G D,k D O B,k A O Q,k E R L,k F E B,k G I F,k G I O,k B G A,k E O T,k A O R,k A I D,k E Q F,k D O O,k A O A,k B R A,k B R E,k B R F,k G O G,k G O I,k G O J,k A T D,k D B M,k D S M,k D Q A,k E E M,k E Q G,k J D B,k I I R,k E S I,k D S O,k G L Q,k G L S,k I J D,k D Q K,k D B D,k J D A,k G S I,k F M K,k E L J,k F A A,k D G R]), ([P E I J,P D E F,N B D F,P K M R,N L Q R],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k E R L,k F E B,k F E D,k G I O,k A O Q,k B G D,k D O B,k D Q M,k A I D,k A I F,k B J S,k B Q I,k D T F,k A O R,k D S J,k E O T,k B Q T,k B R D,k B R E,k E Q J,k A M I,k A Q G,k A M L,k A T D,k A S A,k E E M,k E Q G,k D T E,k I I S,k D R I,k D S Q,k G R F,k J A M,k G R O,k G R Q,k E Q B,k D B B,k F J E,k B L G,k F M L,k F O B,k G G O,k F Q S,k E D Q]),
  ([P G I K,P D G I,N L Q S,P K M R,P D E G],[k A A A,k A A B,k A A D,k A A M,k A A O,k I O Q,k B D J,k F A L,k B D I,k E Q M,k F A J,k D I G,k I I S,k I G G,k D S Q]), ([P K L Q,N E F G,P K M O,N B D F],[k A A B,k A A D,k A A I,k A A O,k A A R,k A A S,k D F E,k D Q M,k B B G,k F F E,k B B F,k B Q O,k E S O,k E S R,k I B O,k D F I]),
  ([N G I L,N E G J,P K M O,N B D F,N E F G,P G M R,N I L R,P J M R],[k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k J D G,k D I R,k I D E,k D Q I,k B O Q,k B Q B,k D J E,k B D M,k A Q K,k B M T,k B T J,k D F F,k E Q O,k A Q J,k E M G,k G M D,k D Q B,k A E D,k I T J]), ([P D E G,P K M O,N B D F,P D I L,N L Q S,P K M R,N E F G,N I L R],[k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k I O Q,k A I B,k J D G,k D F E,k A A J,k B G T,k B G D,k D B R,k D K R,k D O B,k D Q M,k I I S,k B G B,k F O J,k G I K,k E O T,k E R B,k D R I,k D R T,k D S Q,k A J I,k B F M,k B G K,k J D I,k E M F,k E Q Q,k E S O,k A E D,k B T F,k D I G,k B Q O,k B R O,k I G G,k I G I,k J D F,k F A F,k F B I,k A Q B,k G O E,k G O F,k I S I,k A Q I,k A Q J]),
  ([N E F G,N B D F,P L M Q,P L M T],[k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k I O Q,k I R J,k J A G,k D F E,k B O Q,k D B R,k D S G,k I I M,k A R D,k F E J,k J A I,k F O G,k D T F,k A R B,k J A K,k A I S,k I J L,k J B M,k J D D,k J D E,k B Q F,k E R T,k E S B,k J D J,k B J R,k E B R,k J A T]), ([P F G I,P Q S T,P E I L,P G M R,N D E G,P I K O,P J M O,P E F G],[k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k A I A,k B J R,k B Q E,k A A J,k F D F,k B G D,k D B R,k D O B,k D Q M,k B O S,k D Q I,k I B M,k D S J,k F O G,k F D G,k A I S,k E S K,k D A J,k E B R,k G K E,k F M B,k E E O,k E R Q,k F I R,k G L K,k B L D,k F O A,k F O D,k G I B,k F R A,k E D Q]),
  ([N D E G,N L Q S,P E I L,N G I K,P E F G,P K M R,P K M O],[k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k I O Q,k A I A,k B J R,k B Q B,k A A J,k D Q B,k B F E,k B G D,k D B R,k D O B,k D Q M,k B O S,k B G B,k F O G,k F E A,k A I S,k D T E,k I I S,k E B R,k D R I,k D S Q,k B G K,k J D L,k D A G,k D L B,k D L E,k I G I,k E S K,k G K E,k G K I,k B Q F,k E E O,k F I R,k B L D,k F O A,k F Q E,k G B T,k E D I]), ([P F J M,N G Q R,P E F G,P Q S T,N F G L,P J M R,P L O R],[k A A K,k A A O,k A A S,k G R B,k A A J,k B G D,k F D J,k B G B,k I E O,k B G K,k G M M]),
  ([P B D Q,P A B D,N B D F,P K M O,P D I L,P J M R,P L O R,N E G I,N G I K,P E F G,P Q S T,N F G L,P D G Q,P F M R,P G I L],[k A A B,k A A G,k A A K,k A A O,k A A S,k A Q B,k B T G,k D I K,k E D Q,k A A J,k D O B,k G I A,k G I I,k J D O,k A O J,k B R G,k A O I,k F R S,k F S M,k I S I,k F B I]), ([N B D Q,P L O R,P E F G,P K M O,P D I L,P I K M,P G L Q,P G I L,N E F J,P J M R,N E G K,P B E G,P D G Q],[k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k F Q T,k A F E,k B O S,k A A J,k D B R,k B R O,k I S F,k F I E,k F O L,k E F M,k B G L,k F B I,k G J R,k I S G]),
  ([N F G I,P D G Q,P K M O,P D I L,N G I K,P E F G,N B D F,P K M R,P E I Q,N L Q S,P D E G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k A R Q,k D L E,k D L F,k D L J,k A A J,k B G D,k B O O,k D K R,k D O B,k D S G,k D M D,k I G J,k B A T,k E Q Q,k B G B,k E R E,k I J J,k B A S,k B T F,k G I I,k G I J,k B O S,k B Q F,k E O B,k E S F,k I I A,k D O M,k D S Q,k B G K,k J D R,k J D Q,k B J T,k F K J,k F R R,k F S K,k E K T,k F B I,k G B L,k I S I]), ([N A B D,P F G I,P E F G,N I Q S,N I L R,P K M R,N L Q S],[k A A B,k A A G,k A A K,k A A O,k A A S,k I O Q,k B J F,k B J Q,k B J T,k B K B,k B G D,k D K R,k D O B,k E M O,k D S J,k E S G,k E O T,k I D L,k D R A,k I I S,k E O A,k D L A,k D S Q,k I S K,k G R A,k F I Q,k B M L]),
  ([N G J M,N E I K,P Q S T,P A B D,N B E F,P K M R,N L Q S,P E I L,P E G I,N B D G,N E G J],[k A A B,k A A O,k A A R,k A A S,k I O Q,k B R R,k A Q K,k B T J,k B G D,k D J E,k D K R,k A Q J,k A G A,k D S J,k F B B,k F T A,k E E B,k F R A,k I I S,k E B R,k B K Q,k B K T,k E D Q,k D O M,k F M S,k G L J,k G I B]), ([N L Q S,N G I K,N L Q T,P E I L,P E F G,P K M O,P K M R,N B D F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k J D M,k I G D,k B G T,k D Q B,k A R D,k D B R,k D Q M,k D S G,k I I M,k A G T,k B G M,k F O G,k E R B,k D T F,k B E K,k A I S,k A O Q,k B Q F,k E R Q,k E S B,k G D S,k J D S,k A M J,k E S O,k A M G,k D B E,k D Q I,k D Q J,k I B O,k I J J,k E S F,k J D T,k E B R,k A E Q,k F M E,k B R S,k J E A,k I B M,k I D E,k D O D,k D S Q,k I I A,k B T T,k G J I,k I T A])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N G I K,P K M R,P E I L,N L Q T,P E F G,P K M O,N B D F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k J E B,k I G D,k A R D,k D B R,k D Q M,k E R T,k B G M,k A R B,k F O G,k F D G,k B Q F,k B E K,k E E S,k A R J,k G I J,k B Q T,k F D S,k E T O,k D L I,k D A O,k F M B,k F J D,k B L A]), ([P L Q S,P G I L,P E I L],[k A A D,k A A K,k A A R,k E R T,k F D S,k B Q F,k A O R,k A O Q]),
  ([P E I J,P I J M,P G I K,P K M R,N L Q S],[k A A A,k A A B,k A A D,k A A M,k A A O,k I O Q,k F E B,k A O Q,k I I S,k A O R,k D S Q,k F D Q,k I G G]), ([P E G I,P K M R,N L Q S,P I J M,P G I K],[k A A A,k A A B,k A A K,k A A M,k A A O,k I O Q,k A Q A,k J E F,k B D J,k F D Q,k A O T,k B Q F,k B D I,k I G G,k E R M,k D S Q,k I I S]),
  ([P M R S,P K M R,N B D F,P G L Q,N E G I,N L Q S,N I K M,P D F I,P D E I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k I I S,k B D J,k B M S,k D K R,k D O B,k B D I,k E S G,k F D O,k E R M,k E T J,k B J T,k B O S,k B O E,k D K G,k D F T,k I S A,k E O L,k D M R]), ([P K M R,P K M O,N B D F,P E I L,N L Q T,P E F G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k J E D,k B D J,k B G D,k D K R,k D Q M,k D S G,k B D I,k D S J,k F D G,k B A J,k F D E,k A R J,k B A T,k J E E,k D L B,k B Q T,k B A S,k J E F,k J E G,k B Q F,k B Q A,k E E O,k G D S,k J D F,k A K R,k B M D,k B R O,k A K Q,k E G B,k I D I,k J E I,k D S Q,k I G G,k I G I,k E R Q,k I J J,k E G D,k I E G,k G L L,k B L R,k F S K,k I R S,k E B G,k E K I,k B K K]),
  ([P G I K,P D G L,P K M O,P I K M,P I K O],[k A A D,k A A I,k A A M,k F A K,k I B Q,k I G F,k B M D,k E F R]), ([N A B D,P G K M,P K M O,P E F G,P G I L,P I K M,P I K O],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k B A F,k A A T,k B J Q,k B J T,k F I F,k D K R,k D O B,k E M T,k F S K,k E O T,k A R J,k J E K,k B K O,k F R R,k E J T,k B K J,k F I Q,k F B D,k B M K,k B M L,k D S M,k E L G,k G M S]),
  ([N L O R,P D G L,P L M O,P M R T,N L Q S,P A B D,P E I L,N E I J,P E F G,N A D G,P L O S,P D E G,P D E F,N F G L],[k A A A,k A A B,k A A I,k A A R,k B I S,k B I T,k D M G,k G M B,k D M R,k E R J,k G G T,k E O L,k B S R,k F I T,k B K S,k F R A,k E D Q,k D T K,k I J I,k F B E,k D J S]), ([P D G I,N E F J,N K M R,P K M O,P G K M,N B D F,N F G L,N L Q S,P A B D,P E I L,N E I J,P E F G,P L O S,P D E G,P G I L],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k B I A,k B Q R,k A L A,k E A R,k I G E,k B O S,k A A J,k B I D,k E F M,k B G D,k D S S,k D S F,k A B R,k B G A,k J E M,k D G L,k F B I,k G M M,k G M O,k D S M,k B M A,k D G R,k F B D,k A I I,k F M M,k E S I,k B K O,k D A E,k F K A]),
  ([N G I K,P A B D,N L Q S,P K M O,P I M O,N K M R,P G K M,N B D F,P E I L,P E F G,N E G I],[k A A A,k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k I O Q,k F D I,k D D A,k D I L,k D I M,k G I J,k D I Q,k I G E,k A A J,k B F D,k G K M,k B G D,k D O B,k A R O,k B Q F,k F D F,k D S F,k B A S,k B B D,k D S J,k G I I,k B R A,k G D S,k I G M,k B O S,k E O B,k J E O,k B R O,k F R Q,k A F E,k E B L,k E B M,k E B O,k D G R,k G B I,k G B J,k G M K,k G M O,k G M T,k B R J,k I E K,k I F T,k E O L,k G R S,k D S I,k D G F,k D G I,k B B E,k B E D,k I I I,k G G M,k E D Q]), ([P I K O,N E G I,N L Q S,N K M R,N B D F,P E I L,P E F G,P K M O],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k B D Q,k A O R,k D I Q,k B F D,k G K M,k B G D,k D B R,k A O Q,k B B D,k D S J,k F O G,k B Q F,k A I S,k E R Q,k G D S,k A O S,k D K F,k D J L,k J E L,k E B R,k J E Q,k F A K,k B R O,k E B L,k E B M,k G B K,k I E G,k B S G]),
  ([P A B D,P B E G,P E F G,N K M R,N M O S,P I J R,P K M O,P G I M,P G I K,P D E K,P B D L,P G L Q,P D G L],[k A A A,k A A B,k A A D,k A A I,k A A R,k I O Q,k E B G,k B A E,k B F E,k B R O,k B B G,k E D I,k A K S,k B B F,k G B M,k G B R,k G B S,k I G Q,k D J L,k D M B,k D O E,k E D S,k E L B,k G L O,k B K O]), ([N E G I,N L Q S,N K M R,P I M Q,P E F G,P K M O,N B D F,P E I L],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k J E R,k B D J,k A O R,k B T F,k D I I,k G I E,k A A J,k G K M,k D O B,k B E B,k D E M,k D I K,k D K G,k D M L,k B D I,k A O Q,k A R J,k B A S,k B D S,k B Q F,k B Q T,k I K G,k D I T,k A I R,k E R M,k F S J,k A J K,k I I R,k J E S,k B J Q,k B K F,k E O J,k E O T,k B M K,k D G F,k I K I,k E K T,k G B O,k G B Q,k B F L,k I G Q,k D G R,k D G O,k F J O,k G F O,k E K R]),
  ([N A B D,P E G I,N K M R,P K M O,P E F G],[k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k A A T,k B J Q,k B J R,k D O B,k D Q M,k E Q Q,k E O T,k B B G,k I B O,k B K O,k B B F,k D M B,k E L B]), ([N G I L,N B D I,P K M O,P E I L,N K M R,P D F G,P E F G],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k B D J,k D Q I,k I B O,k A A J,k B I D,k B G D,k D B R,k D Q M,k B D I,k D J L,k D M B,k B G A,k F O G,k B B G,k E S Q,k B A J,k A M M,k E S K,k B B F,k D L T,k D Q A,k G K F,k E G O,k I B M,k G K J,k D A S,k D S M,k B Q G,k E M K,k F B L,k E E O,k F M T,k B L A,k A B K,k F J R,k E E B,k E S I,k A G B,k D A E])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N G I K,P A B D,N F I J,P Q S T,N D E G,P K M O,N K M R,N F G I],[k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k I O Q,k A R Q,k D A I,k D L G,k B Q D,k A A J,k B F E,k B G D,k D B R,k D M B,k D S J,k F O G,k G K G,k I G M,k E E R,k E S K,k G G J,k F I R,k D M R,k E D Q,k B L B,k F R D]), ([P G K M,P F I K,N F I J,N D E G,P B F G,P A B D,P K M O,P D G K],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k G B S,k B D J,k B Q D,k B F E,k D B R,k B D I,k G K G,k E D I,k F O G,k F Q D,k E E R,k B L B,k F I R]),
  ([N L Q S,N K M R,P K M O,P E I L,P E F G,P I M Q,N B D F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k I O Q,k J E T,k B F E,k B G D,k D B R,k D Q M,k A M E,k J F A,k D S J,k F O G,k B B G,k F D G,k F D K,k A I S,k B B F,k B Q O,k E B R,k J F B,k E L K,k E Q Q,k E S O,k A D Q,k A G R,k B Q B,k D A G,k D L D,k B R O,k B O S,k F E A,k D T E,k I I R,k J F D,k A K S,k F A K,k F A M,k D M K,k B D S,k J F E,k D L L,k D M B,k F M F,k F Q B,k E D I,k G B M,k G B R,k G L O,k I G Q,k D O E]), ([P K M O,P E F G,P E I L,P I M Q,N B D F,N L Q T],[k A A B,k A A K,k A A O,k A A R,k A A S,k J E J,k D Q M,k J F F,k F D G,k E M B,k J E E,k B Q O,k A D S,k J F B]),
  ([P I L M,P F G I,N F G J,P L M Q,P E F I,P L M T],[k A A B,k A A I,k A A K,k A A O,k A A S,k F D L,k J A G,k D B R,k D A Q,k A R A,k E R R,k F O G,k A Q T,k F M B,k E E Q,k B L A,k F J D]), ([N G I L,N B D F,P L M Q,P L M T],[k A A B,k A A I,k A A O,k A A R,k A A S,k I R F,k J A G,k J D K,k D I Q,k D L J,k B E M,k D Q M,k D S G,k A M E,k J F G,k F D G,k J F I,k D Q E,k I J L,k J B M]),
  ([N G K M,P A B D,P L M Q,N F G I,N L Q T,N K M O],[k A A A,k A A B,k A A D,k A A I,k A A O,k A A S,k D E E,k D M A,k D R E,k B D J,k D A G,k D L J,k B G S,k D S G,k A R Q,k B D I,k I J L,k I D F,k B A I,k B E A,k E B D,k F Q B,k D L M,k B R O,k E D F,k G B A]), ([P F G K,P A B D,P L M Q,P B F G,P G K M,P D F G],[k A A E,k F T T,k B B I,k E D F,k F Q B]),
  ([P D G K,P G I K,N D L M,N K M O,N L Q T,P G K O,P A B D],[k A A D,k A A O,k A A S,k G B B,k E B E,k D S G,k B R O,k I J L,k G A A,k D R M]), ([P G I K,N D L M,P E I L,P D F I,P G L Q,P A B D,N K M O,N L Q T,P G K O],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k I O Q,k J F M,k B A E,k B D J,k B G S,k A R D,k B G D,k D B R,k D O B,k A K S,k B D I,k D T J,k A R B,k D S J,k F O G,k B R O,k A I S,k G D F,k A D Q,k E B G,k E B R,k E L L,k A I Q,k F S L,k A O Q,k G I R,k D M J,k B Q F,k B O S,k E R R,k G D S,k E B M,k I E G,k B S G,k D G A,k F T F,k E O L,k I E M,k D M O]),
  ([N F I L,N I L M,N L Q T,N K M O],[k A A O,k A A S,k D M M,k D O B,k D S G,k G M I,k I J L,k D S A]), ([P L M O,N G Q T,P L O S,N K M O,N G Q S,N F G L,N D G M,N L Q T],[k A A O,k A A S,k B F T,k D O B,k D S G,k I J L,k D E K,k D S A,k G M G,k B B R,k I E L,k I F T,k D S O]),
  ([N D G I,P B D Q,P A B D,P D F I,N D L M,N K M O,N L Q T,P I K R,P E I L,P L M Q,N G I K,P D F L,P G I L],[k A A A,k A A I,k A A K,k A A O,k A A R,k A A S,k I O Q,k B R Q,k J E E,k B A T,k B E M,k B G D,k D O B,k D S G,k A D Q,k B A S,k B B B,k D S J,k E L K,k E B G,k E B I,k I G M,k G I I,k G I J,k A J I,k B O S,k B Q F,k E R R,k G D S,k I G L,k J F Q,k E B M,k E B O,k B I K,k E O L,k J F R,k B E J,k D E I,k D F D,k G A T,k D G E,k I F S,k I J T,k D G I,k E D Q,k I I G,k G G L]), ([N L M O,P L M S,P G L Q,P E F G,P D G L,P A B D,P B D Q,N B D G,N M Q S,P G K O,N D L M],[k A A K,k A A O,k A A S,k B S O,k D F D,k G B B,k G B D,k B G D,k D O B,k D S G,k A E A,k B B S,k B G B,k F M O,k I J T,k B S E,k D A R,k E D Q,k A L G,k G G I,k D M E,k G K D,k E O B,k B O S]),
  ([P B D L,P A B D,N K M O,P E F G,P G K O,P G I L,P L M T,P D F I,P L M Q,P D F L,N F G I],[k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k A B J,k E D G,k I R J,k J A G,k A D T,k A E A,k A A J,k F G Q,k B A T,k B G D,k D O B,k A B I,k J E E,k A B L,k A G E,k A I S,k D T G,k B A S,k D S J,k A G Q,k E B R,k J F O,k A G O,k D L G,k A F M,k J F S,k A E S,k A K T,k F A O,k A D B,k I G L,k B I K,k J F T,k E I E,k E I S,k I J G,k D S A,k G J L,k G M G,k B O S,k E O B]), ([P L M O,P A B D,N L Q T,N K M O,P D F I,P E F G,P G M Q,P G L Q],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k B D J,k E T I,k B E K,k B I D,k B G D,k D B R,k D O B,k D S G,k B D I,k J F Q,k D T G,k D S J,k F O G,k I J L,k A J S,k G D T,k E S J,k D S A,k G J L,k I K Q,k B O S,k E O B,k E O D,k E O L,k G M G,k D M I,k B M K,k B S R,k F B E,k F K L,k F O K,k F S L,k E G A,k E B M,k E B O,k D G A,k J F R,k I G M])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P B D G,P A B D,P D F I,P L M T,N K M O,P L M Q,N L M O,P G M Q,P G L Q],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k I O Q,k J A G,k E B I,k E B G,k D R J,k D S S,k B E J,k A D Q,k A A J,k B G D,k D O B,k D Q M,k D S G,k D E I,k F S L,k D S J,k E L L,k E L O,k A O Q,k G I R,k B Q F,k B O S,k E R R,k G D S,k D M M,k A F E,k E B M,k E B O,k E O L,k I E Q,k I F E,k D G A,k D G E,k G A I,k E D Q,k I G L,k D G I,k G G L,k I F S,k I I G]), ([N E F J,P G L M,P D F I,P D G L,N I L M,P A B D,P Q S T,N B D L,P E I L,P E F G,N A D G,P F I L],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k A M K,k B D J,k E T I,k B O S,k B G D,k A O Q,k B D I,k E O L,k D S J,k B S R,k F I T,k B K S,k F O T,k F R A,k D K G,k E D Q,k E T L,k G G S,k D G A,k I G L]),
  ([P G L M,N I L M,N F G I,P D G L,P D G I,P A B D,P F I L,N B D L,P L M Q,P L M T,N L M O,P D F I,P E F G,N A D G],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k F B F,k J A G,k D R Q,k E T I,k D A G,k D R J,k B G D,k D B R,k D O B,k D S G,k B G B,k D S J,k F O G,k F Q E,k I J T,k D A R,k J G E,k G I R,k G K D,k E R G,k E E Q,k F I R,k B L B,k F Q D,k F R D,k D M L,k E D Q,k F A L,k G G I,k D L G,k I G L]), ([P A B D,P E F G,P L M Q,P L M T,P D F I,N K M O,P G I L,P D F L,P D F G],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k I R J,k B D J,k E T I,k B A T,k B E M,k E S O,k B G D,k D B R,k D O B,k D S G,k B D I,k B A S,k B B B,k D A G,k J F K,k B G B,k D S J,k F O G,k J G B,k J F L,k B E J,k D S S,k J G D,k D M D,k D L K,k B R O,k F O L,k J G A,k E F M,k F A O,k F B A,k F Q E,k D M M,k I J T,k D A R,k J G F,k D M E,k E E D,k E O B,k F R B,k B L B,k B O S,k E D Q,k F Q D,k G K D,k D M L,k G G I,k F A L,k I G L,k D L G]),
  ([N B D F,P L M T,P L M Q],[k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k I R J,k J A G,k J D K,k J F J,k A A J,k B E M,k D B R,k D K R,k D O B,k D Q M,k B A T,k F D F,k J E E,k J F G,k F O J,k F D G,k B A S,k B Q M,k A R J,k B Q T,k J G G,k A A T,k B J Q,k B J T,k E O B,k E O T,k J A I,k F S K,k B K O,k J F Q,k E L G,k B M K,k F I Q,k E K E,k D M E,k G M G,k I J G,k D S A]), ([P E F G,N G L M,N L Q S,N M O R,N L Q T,N D F I,N A B D,P B D F,N I Q R,N E F I],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k A M E,k A M J,k B J T,k B I D,k B F E,k D K R,k D O B,k D I G,k D I I,k D J B,k G I E,k A J B,k D D B,k E S G,k F R O,k F S K,k E J K,k B A S,k A R J,k B K G,k B M D,k E J I,k A J J,k E K F,k G M F,k I R M,k B K K,k D R M,k D B Q,k I G G,k I I R,k A F F,k D D L,k D S Q,k G M M,k I I S,k D S M,k D S O,k E K R,k I J D,k G F M,k I G K,k D K S]),
  ([N I K O,P B D I,P K M O,P I M Q,N F L O,P F G I,N I K R,N L Q S,P D E G,P D E J],[k A A A,k A A B,k A A D,k A A O,k A A S,k I O Q,k B D J,k D B Q,k D Q B,k D K R,k B D I,k A F F,k E S G,k E Q M,k I I R,k D I G,k D I I,k I G G,k D S Q,k I I S,k B D S,k D I T,k G O E,k B F L,k I G Q,k E K R,k D K S,k G F M]), ([P B D I,N I K M,N I K R,P D E M,N L Q S,P F G I,P K M O,P I M Q,N F L O,P D E G,P D E J],[k A A B,k A A M,k A A O,k A A S,k I O Q,k J G K,k D K R,k E K I,k E S G,k D E L,k G F L,k I I S,k D L A]),
  ([N G I K,N B D I,N A B D,N I K R,N L Q S,N I K M],[k A A A,k A A B,k A A K,k A A O,k A A S,k I O Q,k B K K,k D I L,k D Q A,k B J R,k D Q M,k F B K,k F J B,k E R B,k I I S,k B M T,k D S Q,k I D D]), ([P K M O,P F G I,N F L O,N L Q S,N I K R,N D F J,N A B D,P I M Q,P F I K],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A R L,k G O J,k B D J,k B J R,k B J T,k B K B,k B I D,k G O G,k B D I,k J G L,k B K K,k J G M,k A J J,k A K Q,k E Q M,k A K R,k B M S,k D I G,k D I I,k J D F,k G O I,k D J L,k G F Q,k D S M,k F J Q,k E K R]),
  ([N K M O,P L M O,P B D L,P D E J,N M O R],[k A A M,k A A O,k A A S,k D S A,k I I Q,k D K R,k D T G,k F T S,k E K S]), ([P L M O,N L Q S,P L M Q,N L Q T,N D F I,N A B D,P B D F,N I Q R,N E F I,N I K R],[k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k D D G,k B J T,k A A J,k B E M,k B F E,k B O O,k D K R,k D O B,k I J G,k F K J,k F S F,k F S K,k E J K,k J G Q,k E J O,k J G O,k A J B,k D F E,k B K G,k J G J,k E K D]),
  ([N A B D,N D F I,P L M Q,N I L M,N L Q T,P B D F,N E F I,P E I L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k I O Q,k A A T,k B J R,k B J S,k B J T,k A R D,k B G D,k D K R,k D O B,k D Q M,k E R L,k E R T,k G D J,k E S E,k B G B,k D S J,k E S G,k F R O,k F S F,k F S K,k E J K,k E R B,k D K D,k D T E,k E J M,k B K R,k D J I,k E J S,k G T O,k B E A,k J G R,k D Q E,k G O B,k G O D,k B A T,k E L K,k A J F,k B L T,k B A S,k D J A,k B K I,k G O A,k E K E,k D D B,k D M E,k E F A]), ([N I K R,P I K M,P L M Q,P B D F,P A B D,P E I L,N D F L,N I L M,N D F I],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k B D R,k B D K,k D D G,k D B R,k D Q M,k D R T,k F O G,k A I J,k A I S,k G I M,k G I O,k E B R,k B Q F,k B S G,k F S E,k G D J,k F T B,k D A A,k D K G,k E A M,k E E B,k G Q B,k I A A,k B K R,k D T O,k D Q F,k D D B,k E L K,k F E M,k D I L]),
  ([P L M O,N E G I,P F G I,N F Q S,P I K R,N D F L,N K M O,N L Q T],[k A A M,k A A O,k A A S,k I O Q,k B I D,k B G D,k D F A,k D K R,k D S G,k D T G,k D S J,k I J L,k D S A,k F T D,k G J G,k G T T,k F F A,k I G R]), ([N E G I,P F G I,N D F M,N F Q S,P A B D,N F Q T,P L M S,N G L M,P I K R,N D F L,N K M O,N L Q T,P E I L],[k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k J I A,k A A J,k G K M,k D S G,k B E J,k D D Q,k D E I,k D R F,k B A S,k D I S,k I B E,k I A D,k E B G,k G T G,k B R O,k I I G,k G A F,k D J A])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N G I L,N K M O,N L Q T,N I L M],[k A A O,k A A S,k D Q E,k D Q M,k D S G,k I B L,k I J L,k D S A]), ([P L M O,N K M O,P A B D,N D F L,P B D F,N E G I,N F Q S,P I K R,N L Q T],[k A A D,k A A M,k A A O,k A A S,k J I A,k B I D,k D F A,k D S G,k D D B,k D T G,k I J L,k D T O,k D S A,k G Q G,k F T D]),
  ([N F G I,P F L M,P L M S,P Q S T,P D G Q,P B D F,P A B D],[k A A D,k D A G,k D D B,k A E B,k D T O,k E B M,k G S B]), ([N K M O,P F I L,P L M T,P L M Q],[k A A A,k A A B,k A A K,k A A O,k A A R,k A A S,k I O Q,k I R J,k J A G,k J G I,k B D J,k A T E,k B E M,k B G D,k D B R,k D Q M,k A D M,k A D O,k E J J,k B D I,k A T D,k A T G,k D S J,k F O G,k E L G,k J A I,k J G S,k J I D,k E A G,k E A I,k A I J,k G I M,k G I O,k B Q B,k B Q F,k E Q Q,k F S E,k G D J,k G D S,k D K E,k E A M,k E A O,k J G T,k I G L,k J I E,k D D Q,k I A F,k J I F,k A R R,k J I B,k G T L]),
  ([N E G I,P I K S,P F G I,N F Q S,N F Q T,P L O S,N D F L,P K M O,N D F I,N B D K,P I K M],[k A A B,k A A I,k A A K,k A A O,k A A S,k I O Q,k D I Q,k A A J,k B G D,k D K R,k G T F,k D S J,k F S F,k B E F,k B Q J,k G T J,k G L I,k D S Q,k I G S,k B S L,k G A B,k G A E,k G T R,k I B G,k D J A,k D S I,k G T I,k B E D]), ([P E G I,N D F L,N F Q T,N B D I,P K M O],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k D B R,k D Q M,k D S G,k F O G,k B B G,k A I J,k B B F,k G I M,k G I O,k B Q B,k B Q F,k E Q Q,k F S D,k A I K,k D Q I,k I B O,k D J M,k A E S,k I B F,k B R S,k G A D]),
  ([P F G I,N B D I,N F Q S,N F Q T,N D F L,P K M O,N D F I,N D F O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A S,k I O Q,k J I J,k B D J,k B G D,k A O R,k B D I,k D S J,k A O Q,k B Q F,k F S E,k D K G,k F E M,k D I J,k D I L,k D I M,k G B G,k I G M,k A F I,k J I I]), ([P F I L,P L M T,P L M Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k I R J,k J A G,k J G I,k J I G,k B D J,k I G D,k A T E,k B E M,k B F D,k B G D,k D B R,k D K R,k D S G,k A D M,k A D O,k E J J,k A S K,k B D I,k B G M,k A T D,k A T G,k A T I,k D S J,k F O G,k E L G,k J A I,k A T K,k I J L,k A I S,k J G S,k A B B,k E A E,k E A G,k E A I,k E A L,k E B R,k E E E,k D D O,k A I J,k F S F,k D D S,k E E F,k G I O,k B Q J,k G B E,k B Q F,k A O I,k F S E,k G D J,k G D S,k D K G,k A E O,k E A M,k E A O,k A F D,k J I K,k A G F,k A J B,k D D B,k B L F,k B R O,k D T O,k E E I,k E B M,k G Q B,k G R B,k G R T,k A G J,k D A L,k D A M,k D S Q,k A F G,k I G M,k I G S,k G S D,k B S L,k G A E]),
  ([N F G I,P K M O,N D I K,P D E J,P B D G,N E I K,N L Q S,P Q S T,N I Q R],[k A A I,k A A R,k D L O,k D L J,k B A S,k E J T,k I R S]), ([P L M T,P L M Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k I R J,k J A G,k J G I,k J I L,k B D J,k A A J,k D B R,k D K R,k D O B,k D Q M,k D S G,k A R D,k A D M,k A D O,k A O F,k D A Q,k D D J,k D M R,k D M S,k B D I,k F O G,k E J K,k G M D,k E L I,k J A I,k A E E,k A F R,k A S O,k A I J,k A I S,k A J F,k A M L,k J F Q,k E M B,k E M E,k D M L,k A E L,k E B R,k I J J,k E K I,k E L T,k E K T,k B J T,k B K A,k B K B,k B K I,k E S G,k G B M,k J I M,k A J A,k E J T,k I B O,k I S L,k D S Q,k I T G,k I I S,k D E F]),
  ([N A B D,N D F I,N I L M,P L M Q,N E F I,P E I L],[k B K E,k J I O,k J G S,k B I L]), ([N B D F,N L Q S,P K M O,N E F G,P L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A O,k A A S,k I O Q,k J D G,k J D K,k B J F,k I G D,k I G E,k D S G,k B I L,k I I T,k I I O,k B G M,k B F Q,k B I I,k I T K,k B G J,k B J D,k J D D,k B G I,k I I S,k D O Q,k D S Q,k I G I]),
  ([P K M O,P F G I,P L M Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k J I O,k I G D,k D B R,k D S G,k B G Q,k B I L,k I I T,k B G M,k F O G,k I J F,k B I I,k B E K,k I T K,k D E S,k D M S,k D Q J,k F D F,k F E R,k G Q J,k G Q S,k B O Q,k J I R,k E O L,k E J J,k J G S,k E A G,k E A L,k E B R,k A I J,k G I O,k B Q F,k G D J,k E A M,k E A O,k J I K]), ([P E I L,P B D F,P F G I,P L M Q,P A B D],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A R,k A A S,k I O Q,k J I O,k J I S,k D T L,k A R D,k B E M,k B G D,k D B R,k D F A,k D Q M,k B I L,k D R K,k A R B,k D S J,k F O G,k F S B,k A I S,k E B R,k A E G,k G D A,k A T D,k A T G,k E A G,k E A I,k A I J,k G I M,k G I O,k B Q B,k B Q F,k E R R,k F S E,k G D J,k D Q G,k D K E,k E A M,k E A O,k E Q Q,k J G T,k I G L,k G T L,k J I B]),
  ([P D F Q,P F I M,N G I M,N B D G,N D F L,P G K O,P I L M,P F I L,P L O R,P A B D,P B D F],[k A A E,k A A K,k A A O,k A A S,k I O Q,k E A M,k E A O,k A A J,k B G D,k G T Q,k I A B,k D S J,k D T B,k G A D,k I A T,k B S B,k I D K]), ([N D F I,P D E G,N L M R,P L M Q,N G I M,P I L M,P L O R,P A B D,P B D F,P D G I,P M O R],[k A A E,k A A I,k A A M,k A A O,k A A S,k I O Q,k J I O,k B A M,k B I F,k D Q S,k B E I,k D D J,k B G D,k D S G,k B I L,k B A R,k D D K,k E I J,k F F Q,k G Q L,k D S J,k B A Q,k F J L,k I J T,k E A G,k B S D,k B J I,k F S D,k D J M,k J J A,k G D L,k G D M,k B S B,k D J R,k I D O,k G D I])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P B D F,P A B D,P L M Q,P F G I],[k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k A B B,k J I O,k D T L,k J I T,k B E M,k B G D,k D F A,k D Q M,k D S G,k A B A,k B I L,k D Q T,k I J A,k D K J,k D K L,k D K O,k D S J,k F S B,k G J B,k I T K,k B J K,k B E K,k F E O,k B J B,k B Q B,k D E B,k D I Q,k B I R,k E Q R,k J J B,k A B T,k D T S,k E A A,k F J G,k I Q K,k E G E,k G Q I,k I J J,k F S R,k G A J,k D J R,k I E S,k I E T,k D J M,k B T Q,k D D F,k G M Q,k A S B,k D D E,k I D L,k I D O,k E E K,k F R F]), ([P G K R,P F G L,P Q S T,P D F G,P L M Q,N L Q S,N E G J,P E F I,N F G J,N G M O,P D E F,P I L M],[k A A I,k A A O,k A A S,k I O Q,k B E K,k B G D,k D S J,k I D O,k E O B,k D F L,k I T M,k I T S]),
  ([N D I L,N G K R,P F G L,P D E F,P D F G],[k A A I,k A A O,k F S O,k G A L,k B B Q,k D F O]), ([P F G L,N E I L,P F G I,P I L M,N L Q S,P L M Q,P E F I,N F G J,P A B D],[k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k F E O,k J A G,k A M G,k J J D,k B E I,k B E K,k D K L,k D L R,k D O B,k D S G,k B A R,k D Q T,k B Q O,k G J B,k G J A,k I J J,k B B A,k B Q B,k B O S,k J J E,k J J F,k E B Q,k E G E,k I T M,k E O A,k F M E,k D M D,k B K O,k E R E,k F J J,k B T L]),
  ([P D I L,N E F J,P B E G,P E F G,P F G I,P L M Q,P I L M,P A B D],[k A M J,k E G E,k E K J,k A M G,k F M E,k F J J,k B K O]), ([N E I L,P E F I,P A B D,N L Q S,P F G I,P I L M,P L M Q,N F G J],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k I O Q,k A M G,k J A G,k J J D,k J J G,k B E K,k B G D,k D B R,k D K R,k D L R,k D O B,k G J S,k D O J,k D M F,k D S J,k F O J,k G I K,k G J B,k G J A,k B A Q,k B Q B,k B O S,k E R G,k E M O,k E M Q,k B T M,k D Q K,k J J I,k B S I,k F S Q,k E D A,k D G S,k G G A,k G A O,k B R J,k A S F,k G S K,k I D L,k E B S,k G E E,k G E J,k D I A]),
  ([N F I L,N L Q S,P I L M,P F G I,P A B D,P L M Q],[k A A B,k A A I,k A A K,k A A O,k A A S,k D A Q,k D G D,k D B R,k D Q M,k F O G,k G M D,k J J J,k A R A,k E R R,k A Q T,k F M B,k E E Q,k B L A,k F J D]), ([P F I L,P I L M,P L M Q,N B D F,P E G I],[k A A B,k A A I,k A A K,k A A O,k A A S,k A S T,k E T M,k F D L,k B E K,k D B R,k D Q M,k A S S,k F M D,k B O R,k F O J,k E Q E,k I Q I,k E F F,k G I M,k B Q F,k B K R,k E R R,k F J F,k D A D]),
  ([P I L M,P A B D,P F G I,P L M Q],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k F E O,k J I O,k J J D,k B E K,k D O B,k D Q M,k D S G,k D I Q,k B I L,k D S S,k J J L,k G M D,k J J K,k B Q O,k B J I,k I J T,k F B O,k F E G,k G A L,k G J A,k J A A,k B O S,k E M R,k F S O,k I E B,k D M E]), ([P A B D,P F G I,P L M Q],[k A A K,k A A R,k J I O,k J I S,k J J D,k J J M,k A A J,k D K J,k D Q G,k F D F,k F E R,k B O Q,k J A K,k I J G,k J B M]),
  ([N I L M,P F G I,P L M Q],[k A A K,k A A R,k J I O,k J J O,k D K J,k D M Q,k D Q G,k B J Q,k E S O,k E O L,k B K D,k J I Q,k E J J]), ([P B D F,P G J T,P D G J,P D F L,P L M Q],[k A A B,k A A O,k A A S,k E J M,k J I O,k D O B,k I A E,k E J K,k A J F]),
  ([P F G I,P L M Q],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k J I O,k J J O,k J J Q,k D K R,k D O B,k D Q M,k D S G,k B I L,k A A T,k B J Q,k B J R,k B J T,k B E K,k F E O,k E O T,k E R B,k F S F,k F S S,k D S S,k D B F,k D I Q,k B K O,k E K J,k F B O,k A E Q,k F J B,k F M E,k I J T,k B K I,k B O A,k B J I,k J J R,k B K D,k J J L,k E S Q,k D G D,k I T M]), ([P D G Q,N F I M,N B D F,N D G L,P F K O,P L O R,P G I L,P I L M,P B D G,P Q S T,P A D G],[k A A B,k A A E,k A A K,k A A O,k A A S,k I O Q,k B A M,k E K G,k A A J,k B G D,k D K R,k I E I,k I E O,k D S J,k F S K,k D T B,k G A G,k B J T,k B R J,k E B O,k G S F,k I F Q]),
  ([P I L M,N B D F,P L M Q],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k J G I,k J J S,k B E I,k B E K,k B E M,k B G D,k D B R,k D O B,k D S G,k B I L,k D O J,k A R K,k D L J,k D L K,k D S S,k D S J,k F O J,k A R J,k F A O,k F D R,k F G I,k B A K,k B Q T,k B M D,k B R O,k B M S,k I J T,k E T M,k E F O,k E I A,k B J I,k D G D,k D M R,k G I R,k B O S,k E O M,k F S I,k D G S,k J J T,k G E A,k G E B,k B R J,k D I A,k G S K,k G D R]), ([N B D G,P A B D,N I L M,P G L M,N E F J,P D F I,N B D L,P E I L,P E F G,P Q S T,P F I L,P G I L],[k A A D,k A A R,k B R O,k A L A,k E F M,k J G E])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P A B D,P F I O,P D F I,N I L M,P G L M,N E F J,P L M Q,N M Q S,N K M O],[k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k B A L,k B D B,k J I O,k J J O,k A T B,k A A J,k D S G,k B A O,k B B T,k B I L,k D K J,k D F E,k G D T,k J G B,k D R Q,k G A T,k I J T,k E D F,k J K B,k E B I,k E B M,k G A I,k I E Q]), ([P D E F,P D F I,P L M Q,N I L M,N K M O],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k J I O,k J J S,k E T I,k B E L,k D K R,k D O B,k D S G,k B F B,k D M Q,k D F E,k E O T,k I I D,k B E T,k E O L,k G O K,k B M K,k D G G,k D G I,k B A S,k E T S,k E G Q,k D M F,k J K D,k B J T,k F I Q,k F S K,k E K E]),
  ([P G L M,N I L M,P A B D,P Q S T,N B D L,N A D E,P L M Q,P E G L],[k A A B,k A A D,k A A E,k A A M,k A A O,k A A R,k A A S,k I O Q,k J I O,k J J O,k A Q Q,k E I A,k E R G,k B G D,k B O O,k D M Q,k D R K,k A R K,k D A G,k A Q O,k A B M,k D S J,k F K K,k A R J,k F I R,k B M D,k B L B,k F Q D,k F R D,k D M L,k E D Q,k F A L,k G G I,k D L G,k I G L]), ([N B D F,P L M Q],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k J G I,k J J S,k J K A,k B E M,k B G D,k D B R,k D O B,k D S G,k B I L,k D R K,k A R K,k D A G,k D F E,k D L J,k D K J,k B G B,k D S J,k F O G,k I I D,k A R J,k B A T,k J E E,k J F G,k D L M,k B Q T,k B A S,k B B B,k J K E,k B J Q,k B O S,k J G B,k F D O,k G I R,k D T E,k A I Q,k E B G,k B R O,k G B A,k E D F,k F Q E,k D A R,k G K D,k E E Q,k J K F,k D M E,k E E D,k F R B,k B L B,k E D Q,k F Q D,k G G I,k D M L,k I G L,k F A L,k D L G]),
  ([N I L M,N D F K,N L M T,N F G Q,N D I K,P B D G,P A B D,P D E I],[k A A O,k A A R,k A A S,k I O Q,k D E Q,k D K J,k B E O,k B G D,k E B R,k G D S,k J K G,k D S J,k A F I,k B S G,k E B M,k A E K,k I I B,k G S A,k D B A]), ([P L M Q],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k J I O,k J J S,k J K G,k D K R,k D O B,k D O J,k D R K,k A R K,k D A G,k D D B,k D L J,k A D M,k A D O,k A R J,k A E B,k B A T,k E L I,k E J T,k B A S,k A O A,k B M D,k E J I,k B Q F,k D M F,k E F O,k F S I,k F S J,k F S K,k D G S,k D K G,k B J T,k E J L,k D T O,k G Q B,k A J M,k J K I,k E I O,k G Q D,k F J M,k D D J]),
  ([P G I L,P E F I,P A B D,P L O R,P B D G,P D F I],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k J K J,k A B F,k B A T,k B G D,k D B R,k D O B,k B E O,k B G O,k D O G,k D T A,k I B S,k A B E,k D S J,k F O G,k B A M,k E B F,k F G O,k A I Q,k G I R,k B O S,k F S I,k D G S,k G O S,k D T T,k F T L,k A D D,k E B J,k E B K,k E G K,k I E F,k G E L,k G F D,k D T E,k B R J,k I F L,k G S G]), ([P D G I,P B D G,P A B D],[k A A E,k A A G,k A A M,k A A O,k A A R,k J K J,k E A S,k E B A,k B E O,k D F B,k D Q R,k D T A,k E B D,k I E E,k D E G,k I B R,k E J F,k A D L,k F L T,k F L B,k G D E,k B S M]),
  ([N D G M,P D F I,P F I M,P D E F],[k A A I,k A A R,k J K J,k F T L,k B E O,k D G D,k F T M]), ([P D F I,P B D G,P A B D],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k J K J,k A B F,k J K L,k A D R,k D B R,k D O B,k B E O,k D O G,k D T A,k A B E,k D E B,k F R K,k F O G,k B A M,k I B S,k A O Q,k F G O,k E B F,k B Q F,k A I Q,k G I R,k B O S,k F S I,k D G S,k G O S,k J K M,k A D D,k E G K,k G E Q,k G F B,k D K L,k D G D,k J K K]),
  ([P D G M,P B D G,P A B D],[k A A D,k A A E,k A A G,k A A I,k A A R,k J K J,k E B I,k F L Q,k J K L,k J K O,k D T A,k D E B,k D D J,k E I M,k G O O,k G Q Q,k A R K,k D D B,k A R J,k D T M,k B Q T]), ([P D F G,P B D F,P A B D,P G L M,P Q R T,P F K O],[k A A E,k A A G,k A A M,k A A O,k J K J,k D T M,k D T Q,k D F B,k D T A,k G O R,k G S R,k E I T,k A D K,k F L R,k F K T,k G D D,k B S M]),
  ([P F G I,N D G M,P A B D,P F L M,P G I L],[k A A E,k A A G,k A A M,k A A O,k A A R,k J K J,k A R T,k G Q Q,k D F B,k D T A,k A S G,k E I M,k F F J,k A D J,k G D E,k F K S,k B S M]), ([P B D G,P A B D],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k J K J,k J K L,k J K O,k J K Q,k A D R,k B G O,k D O G,k D E B,k D D J,k F R K,k F G L,k I B S,k G O T,k A O Q,k D T D,k A L I,k J K S,k B Q F,k A R K,k D D B,k A I E,k A R J,k F S I,k B Q T,k D G S,k J K R]),
  ([N D G M,N B D G],[k A A B,k A A O,k A A S,k J K J,k B S F,k D B R,k B D A,k F O L,k B D D,k A L I]), ([N B D F,N D F I,P I K O],[k A A B,k A A E,k A A G,k A A M,k A A O,k A A R,k A A S,k J K J,k B R A,k B R B,k D B R,k D T A,k G Q R,k G O T,k F O J,k F A I,k A K F])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N D F L,P E G K],[k A A B,k A A E,k A A K,k A A O,k A A S,k J K J,k D B R,k D Q M,k D Q R,k F O G,k F S D,k A I J,k B Q B,k G I M]), ([N D F I,P D F L,P A B D,P I K O],[k A A R,k J K J,k A J T,k J L B,k G O T,k E A F]),
  ([P B D F,P D F L,P A B D],[k A A E,k A A M,k A A O,k J K J,k E A F,k D O G,k G Q A,k E A E,k D D O]), ([P B E F,P D L M,P A B D,P I K O,P E F K,N B D I],[k A A E,k A A M,k J K J,k F M Q,k D O G,k D T A,k G F G,k F O R,k E D L,k A F L]),
  ([N F L M,P F G K,P A B D,P D E I,P I K O,N B D F],[k A A B,k A A E,k A A G,k A A M,k A A O,k A A R,k A A S,k J K J,k D Q M,k B E O,k D O G,k D O L,k D Q R,k G O T,k G Q A,k G M D,k D A T,k D G S,k B Q O,k F S T,k E B Q,k G D G,k J L G,k B S Q,k G I T,k G E Q,k E D L,k E G K,k A F L,k A D E,k F Q B,k F K O,k B L A]), ([N F K O,P F G K,P A B D,P D L M,P I K O,N B D F,N E M Q,N F I K],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k J K J,k G L F,k D A T,k D G S,k D Q M,k B E O,k D B S,k D O G,k D Q R,k D T A,k B Q G,k A O B,k A G K,k J L I,k G L B,k A G M,k A T M,k G M D,k A G L,k B Q O,k F S T,k E B Q,k J L G,k B S Q,k G I T,k G E Q,k E D L,k E G K,k A F K,k F L I,k F Q B,k B L A]),
  ([N B E F,N E M Q,N E F G,N F I J],[k A A B,k A A O,k A A R,k A A S,k B S Q,k B S R,k D Q M,k G L B,k G M D]), ([N F I L,P F K O,P F G O,P F G K,N E F G,N B D F],[k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A R,k A A S,k J K J,k D G D,k G M Q,k D Q M,k B E O,k D T A,k D E G,k G M D,k B E I,k B M J,k B Q O,k A J G,k G A S,k G F D,k F B T,k E G K,k G O S,k F L K]),
  ([N G L M,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k J K J,k A A J,k B F E,k D B R,k D Q M,k B E O,k D Q R,k D R G,k I B S,k I B T,k B I E,k F O G,k B A G,k D Q I,k D J M,k D M D,k D Q B,k E S K,k J L D,k A R G,k F A F,k J L E,k J L F,k B Q L,k A T S,k E T I,k E T L,k E S L,k B R M,k G L F,k F A I,k B Q G,k J L I,k A K E,k J L J,k A S E,k G L D,k A M M,k J L K,k J L L,k E L F,k G F B,k G I G,k E D L,k E G K,k A F L,k F L M,k F O S,k B K R,k F K F,k F L E,k D A F,k G K L]), ([P A B E,P B E F,N F M Q,N A D M,N F I K,N A F I],[k A A M,k A A O,k F L E,k F K F,k G K L,k D A F]),
  ([P F G I,N B D F,P A B D,P F I L],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k J K J,k J K T,k J L M,k D B R,k D Q M,k B E O,k B G O,k D T A,k G O T,k J L A,k F O G,k F O J,k A S T,k B D M,k A L G,k A K F,k F G A,k A I T,k F A I,k E S L,k G Q O,k G Q Q,k G L B,k D Q B,k D I Q,k G Q R,k J L B,k B S S,k G I G,k G F B,k E D L,k E G K,k F Q Q,k F L M,k J L O,k B K R,k F O E,k F Q O,k D J M,k I B R]), ([N F G I,P F G M,N E F I,P D G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A R,k J K J,k A J B,k D F E,k D G D,k D T A,k E T I,k G F B,k B M K,k E G K,k F L J]),
  ([P D M Q,P Q R T,P B D F,P A B D],[k A A E,k A A G,k A A M,k A A O,k J K J,k D T A,k E D L,k G F R,k G G D,k A E M,k E A Q,k G D D,k I B K]), ([P F I L,P A B D],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k J K J,k J K T,k J L M,k A T E,k F F S,k B G D,k D B R,k B E O,k B G O,k D T A,k G O T,k B R O,k J L A,k D S J,k F O G,k A S T,k D T D,k A L G,k F B J,k F G A,k A I T,k G O O,k E S L,k G L B,k J L R,k J L Q,k E A F,k J L S,k J L D,k G F E,k B Q D,k D J M,k D I Q,k G F F,k I B R,k G E M,k B S B,k F T K,k I D L,k E A J,k E A K,k G T E,k I A M,k D T E]),
  ([P B D F,P A B D],[k A A E,k A A G,k A A I,k A A M,k A A O,k J K J,k J K T,k J L F,k J L T,k D F B,k D T A,k J L D,k A J R,k D D J,k A K B,k D J M,k D T T,k E A B,k D D O,k G A Q,k G T A,k G O S,k A F A,k E J F,k B S M,k F L S,k G D D]), ([N D I M,P D E F,N G M Q,N G L O,P G L M,P D F G],[k A A E,k A A M,k A A O,k A A R,k J K J,k F T Q,k B E O,k D O G,k D F K,k A L Q,k F T O,k F S Q,k G O R,k D G S])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P F K O,N D M Q,P A B D],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k J K J,k J K T,k J L M,k J L T,k J M A,k A A J,k G F D,k B G D,k D B R,k D Q M,k D S G,k I I M,k D T A,k B R O,k J L A,k D G D,k D M R,k B R J,k D S J,k F O G,k F O L,k G M D,k D T F,k G F E,k A L G,k F B J,k G S E,k F B I,k B Q O,k D L J,k A I T,k A J G,k E S L,k B R T,k B S A,k B S B,k G L D,k B B O,k B O T,k G F A,k J M B,k F B T,k G O S,k I B R,k E O O,k E O Q,k E M M,k B E R,k I G T,k B S Q,k D F K,k D F O,k D T B,k F Q M,k E T D,k G E T,k E D M,k B D F,k I D O,k D F Q,k I I J,k G G F,k I F F]), ([N D M Q,P A B D],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k J K J,k J K T,k J L M,k J L T,k J M A,k J M D,k A A J,k D B R,k D O B,k D Q M,k D O G,k D T A,k B R O,k J L A,k D M R,k D G S,k F O G,k F O L,k G M D,k A S M,k G F E,k A L G,k F B J,k F B I,k B Q O,k D M L,k D L J,k A I T,k E S L,k G L F,k J L J,k B Q G,k A M Q,k D M D,k G E Q,k G J A,k B O S,k E M M,k J M B,k I B R,k F B T]),
  ([P G I L,N B E F,N A D M,N G I K,N G M Q,P D E G],[k A A D,k A A M,k A A O,k A A R,k A A S,k J K J,k E Q Q,k D O B,k B E O,k B T F,k G I I,k F L O,k B K O,k F K G,k F L F,k D A F,k G K O]), ([N F K O,P A B D],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k J K J,k J K T,k J L M,k J L T,k J M A,k J M E,k A T R,k B O K,k D G S,k B G D,k D B R,k D O B,k B E O,k D O G,k D T A,k B R O,k J L A,k A T Q,k B G B,k F O G,k B E I,k A S M,k E D L,k E G K,k A L G,k F B J,k D M L,k A D E,k A F L,k A I T,k F A L,k A B O,k F K Q,k F K R,k F O R,k E S L,k B M R,k B O J,k G L F,k J L J,k B L Q,k A D I,k D M D,k G L E,k B L O,k J M F,k D L J,k F L L,k I B R,k E S D,k F B T,k G K B,k G A R,k B L K]),
  ([P A B D],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k J K J,k J K T,k J L M,k J L T,k J M A,k J M E,k J M G,k A A J,k D B R,k D Q M,k D T A,k B R O,k J L A,k A T B,k D A Q,k D G D,k D M R,k F O G,k F O L,k G M D,k A M D,k E D L,k E G K,k A L G,k F B J,k A S Q,k F B I,k B Q O,k A M B,k A D E,k A I T,k F A L,k E D O,k A B O,k E S L,k F R E,k G L D,k B L L,k A G R,k J M B,k F B T,k G O S,k F L G,k F L K,k F Q M,k B L A,k B M J,k J M F,k A G I,k D L J,k D B O,k E M M,k I B R]), ([],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k I O Q,k J K J,k J M I,k B G D,k B O O,k D K R,k D O B,k D Q M,k B E O,k B G O,k D Q R,k D T A,k A A T,k B J Q,k B J R,k B J S,k B J T,k D S J,k F K J,k A R F,k B D M,k E O T,k F S F,k F S K,k F S S,k B K O,k A L S,k G D G,k A F L,k A K D,k A L F,k E L A,k F A I,k F B J,k G E O,k G E R,k D K G,k G F G,k G Q R,k I D B,k B K L,k F R O,k F R R,k E K L,k F R G,k G F B,k G F E,k D S L,k E E L,k B O I,k D G D,k G M D,k B O L,k D I Q,k E K Q,k F L D,k G E L,k G E M,k A B S,k A D A,k G S G,k I D L,k B M B,k B M G,k G F D,k G F F,k D G S,k D M D,k F K D,k E L B,k B M J])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))))) (.node (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.node (.leaf rs12) (.leaf rs13)))) (.node (.node (.leaf rs14) (.leaf rs15)) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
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
  have he10 : EvalCl fn [N K O Q] := ⟨N K O Q, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 11 12 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [P K O R] := ⟨P K O R, List.Mem.head _, p11⟩
  have he12 : EvalCl fn [N I L Q,N F G I] := by by_contra hne; exact p12 ⟨(by cases hv : fn 6 9 12 <;> first | rfl | exact absurd ⟨N I L Q, by simp, hv⟩ hne), (by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨N F G I, by simp, hv⟩ hne)⟩
  have he13 : EvalCl fn [N I L Q] := ⟨N I L Q, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 6 9 12 <;> first | rfl | exact absurd hv p13⟩
  have he14 : EvalCl fn [P J K O] := ⟨P J K O, List.Mem.head _, p14⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3.main
