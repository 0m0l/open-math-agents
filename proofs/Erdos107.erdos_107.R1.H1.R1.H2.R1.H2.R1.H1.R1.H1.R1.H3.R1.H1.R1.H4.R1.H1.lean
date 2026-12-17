import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2061 original clauses, 416
learned clauses, 13151 unit-propagation hints, max 90 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [P B D E], [P O R S], [N I L Q,N E F G], [N I L Q], [N E F G], [P F G I]]

private def sp0 : List (OrigSpec) := [
  .m2T A B D E, .m3T A B D E, .m1F A B D F, .m3F A B D F, .m1F A B D G, .m1T A B D G, .m2F A B D G, .m3F A B D G,
  .m3T A B D G, .m2F A B D J, .m3F A B D J, .m3T A B D J, .m1F A B D Q, .m1T A B D Q, .m2F A B D Q, .m3F A B D Q,
  .m1T A B E F, .m3T A B E F, .m1T A B E G, .m2F A B E G, .m1T A B G I, .m3F A B G Q, .m3F A B L M, .m2F A D E F,
  .m2T A D E F, .m3T A D E F, .m2F A D E G, .m3F A D E G, .m3F A D E Q, .m1F A D F G, .m3F A D F I, .m3T A D F J
]
private def sp1 : List (OrigSpec) := [
  .m1F A D F Q, .m3F A D F Q, .m1T A D G J, .m3T A D G J, .m3F A D G M, .m1F A D G Q, .m3F A D G Q, .m1T A D I J,
  .m3T A D I J, .m1F A D I Q, .m3F A D I Q, .m3F A D J Q, .m3F A D K Q, .m1F A D L Q, .m3F A D L Q, .m1F A E F I,
  .m3T A E F I, .m1T A E F J, .m3T A E F J, .m2T A E I J, .m3T A E I J, .m2T A F G J, .m1T A F I J, .m3T A F I J,
  .m3F A F L Q, .m1T A G I J, .m2T A G I J, .m3T A G I J, .m3F A G I L, .m3F A G I M, .m3F A G I Q, .m3F A G L Q
]
private def sp2 : List (OrigSpec) := [
  .m2F A I L Q, .m3F A I L Q, .m1T B D E F, .m2F B D E F, .m2T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G,
  .m3T B D E I, .m1T B D E J, .m3T B D E J, .m1F B D F G, .m1F B D F I, .m1T B D F J, .m2T B D F J, .m3T B D F J,
  .m1F B D F K, .m3F B D F K, .m3F B D F L, .m3T B D G I, .m2F B D G J, .m3F B D G J, .m3F B D G M, .m3F B D G Q,
  .m1T B D I J, .m3T B D I J, .m3F B D I K, .m1F B D I L, .m3F B D I L, .m3F B D I Q, .m3F B D L M, .m3F B D L Q
]
private def sp3 : List (OrigSpec) := [
  .m2T B D Q R, .m3F B E F G, .m3T B E F I, .m2F B E F J, .m3T B E F J, .m1T B E G I, .m3T B E G I, .m3F B E G J,
  .m3F B E G L, .m3T B E I J, .m3F B E L Q, .m3T B F I J, .m1T B G I J, .m2T B G I J, .m3T B G I J, .m3F B G I L,
  .m3F B G L Q, .m3F B G M Q, .m2T B G Q R, .m3T B G Q R, .m1F D E F G, .m3F D E F G, .m2F D E F I, .m2T D E F I,
  .m3F D E F I, .m1F D E F J, .m3F D E F J, .m1F D E F K, .m2F D E F M, .m1F D E G I, .m2F D E G I, .m2T D E G I
]
private def sp4 : List (OrigSpec) := [
  .m3T D E G K, .m2F D E G L, .m3F D E G L, .m1F D E G M, .m2F D E G Q, .m3T D E I K, .m1F D E I L, .m2F D E I L,
  .m3F D E I L, .m2F D E I M, .m2F D E I Q, .m3F D E I Q, .m2T D E J K, .m1F D E J M, .m2F D E L M, .m3F D E L M,
  .m3F D E L Q, .m1F D F G I, .m2T D F G I, .m1F D F G J, .m1F D F G K, .m1F D F G L, .m2F D F G L, .m2F D F G M,
  .m2T D F I J, .m3T D F I J, .m1T D F I K, .m3F D F I K, .m2F D F I L, .m3F D F I L, .m1F D F J K, .m2F D F J K
]
private def sp5 : List (OrigSpec) := [
  .m3F D F J K, .m1F D F J M, .m2T D F J M, .m3F D F J M, .m3T D F J M, .m2T D F J O, .m3T D F J O, .m3F D F L Q,
  .m2T D G I J, .m3T D G I J, .m1F D G I K, .m3F D G I K, .m1F D G I L, .m1T D G I L, .m2F D G I L, .m2T D G I L,
  .m3F D G I L, .m1F D G I M, .m3F D G I M, .m2F D G I Q, .m2F D G J K, .m3F D G J K, .m1F D G K L, .m3F D G K L,
  .m3F D G K M, .m2F D G L M, .m3F D G L M, .m1F D G L Q, .m3F D G L Q, .m3T D G L Q, .m3F D G M Q, .m1T D G Q R
]
private def sp6 : List (OrigSpec) := [
  .m2T D G Q R, .m3F D G Q R, .m2F D I J K, .m3F D I J K, .m2F D I J M, .m3F D I L M, .m2T D I L O, .m3T D I L O,
  .m1F D I L Q, .m2F D I L Q, .m3F D I L Q, .m3T D I M Q, .m2F D I O Q, .m3F D I O Q, .m2T D I Q R, .m3T D I Q R,
  .m2F D J K L, .m3T D J K M, .m2F D J K Q, .m2T D J L O, .m3T D K L O, .m3T D L M Q, .m1F E F G I, .m1F E F G J,
  .m3F E F G J, .m3F E F G K, .m3F E F G M, .m2F E F G Q, .m3F E F G Q, .m1T E F I J, .m2T E F I J, .m3T E F I J
]
private def sp7 : List (OrigSpec) := [
  .m1F E F I K, .m1T E F I K, .m2F E F I L, .m1T E F I M, .m1F E F J K, .m1T E F J K, .m2F E F J K, .m2T E F J K,
  .m3F E F J K, .m3T E F J K, .m2T E F J M, .m3T E F J M, .m2T E F J O, .m3F E F K L, .m1T E F K M, .m3T E F K M,
  .m1T E F K O, .m2T E F K O, .m3T E F K O, .m2T E G I J, .m3T E G I J, .m1F E G I L, .m1T E G I L, .m2F E G I L,
  .m3T E G I L, .m1T E G I O, .m2F E G J K, .m3F E G K L, .m2F E G L M, .m3F E G L M, .m1T E G L O, .m2F E I J K
]
private def sp8 : List (OrigSpec) := [
  .m3F E I J K, .m3F E I K L, .m2F E I L M, .m3F E I L M, .m2T E I L O, .m3T E I L O, .m2F E I L Q, .m3F E I L Q,
  .m2T E I M O, .m3F E I O Q, .m2T E I Q R, .m3T E I Q R, .m2F E J K L, .m3T E J K M, .m1T E J K O, .m3T E J K O,
  .m2T E J L O, .m1T E K M O, .m3T E K M O, .m2T E L Q R, .m3T E L Q R, .m2T F G I J, .m3T F G I J, .m1T F G I K,
  .m1T F G I L, .m1T F G I M, .m1T F G I O, .m2T F G I O, .m3T F G I O, .m1T F G I Q, .m3T F G I Q, .m1F F G J K
]
private def sp9 : List (OrigSpec) := [
  .m1T F G J K, .m2T F G J K, .m2T F G K M, .m2T F G K O, .m3F F G K Q, .m3T F G L M, .m1F F G L Q, .m3F F G L Q,
  .m3T F G L Q, .m2T F G M O, .m2F F I J K, .m3F F I J K, .m2F F I J L, .m2F F I J M, .m1T F I J R, .m1F F I K L,
  .m3F F I K L, .m2T F I K M, .m1T F I K O, .m2F F I K Q, .m3T F I L M, .m2T F I L O, .m3T F I L O, .m2F F I L Q,
  .m3F F I L Q, .m3F F I M O, .m1T F I M R, .m3T F I M R, .m2T F I Q R, .m3T F I Q R, .m2F F J K L, .m3F F J K L
]
private def sp10 : List (OrigSpec) := [
  .m1T F J K M, .m2F F J K M, .m2T F J K M, .m3F F J K M, .m3T F J K M, .m1F F J K O, .m1T F J K O, .m2T F J K O,
  .m3F F J K O, .m3T F J K O, .m1F F J K R, .m2T F J K R, .m3T F J K R, .m3T F J L M, .m2F F J L Q, .m3T F J M O,
  .m1T F J M R, .m3T F J M R, .m2T F K L O, .m2F F K L Q, .m3F F K M R, .m3F F L M O, .m3T F M O R, .m1T G I J L,
  .m1T G I J O, .m2F G I K L, .m2F G I K Q, .m1F G I L M, .m2F G I L M, .m2T G I L M, .m3F G I L M, .m3T G I L O
]
private def sp11 : List (OrigSpec) := [
  .m1F G I L Q, .m2F G I L Q, .m3F G I L Q, .m1F G I L R, .m2F G I L R, .m3F G I L R, .m3F G I L T, .m1T G I M O,
  .m2F G I M Q, .m2F G I M T, .m2F G I O Q, .m1F G I O R, .m2F G I Q R, .m2F G I Q T, .m2F G J K L, .m2T G J K M,
  .m3T G J K M, .m2T G J M O, .m1F G K L M, .m2T G K L O, .m3T G K L O, .m3F G K M O, .m2F G L M Q, .m3T G L M Q,
  .m1F G L M R, .m1F G L O R, .m3F G L O R, .m2F G L R S, .m3F G L R S, .m1F G M O Q, .m3F G M O R, .m3F G M Q R
]
private def sp12 : List (OrigSpec) := [
  .m2F G Q R S, .m3F G Q R T, .m2F G Q S T, .m2F I J K L, .m3F I J K L, .m2F I J K M, .m3F I J K M, .m2F I J K O,
  .m3F I J K O, .m2F I J L M, .m2F I J L O, .m2F I J M O, .m2F I J Q R, .m2T I K L M, .m1T I K L O, .m1F I K L Q,
  .m2T I K L Q, .m2T I K M O, .m2F I K M R, .m2F I K O R, .m3F I K O R, .m2F I K O S, .m2T I K O S, .m3F I K O S,
  .m2F I K R S, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1T I L M Q, .m2F I L M Q, .m3T I L M Q, .m1T I L M R
]
private def sp13 : List (OrigSpec) := [
  .m3F I L M R, .m1T I L O Q, .m3T I L O Q, .m1F I L Q R, .m2F I L Q R, .m3F I L Q R, .m2F I L Q T, .m3F I L Q T,
  .m2F I L R T, .m2T I M O S, .m3T I M O S, .m1F J K L M, .m1F J K L Q, .m2F J K L Q, .m3F J K L Q, .m1F J K L R,
  .m1F J K M O, .m1T J K M O, .m2F J K M O, .m2F J K M Q, .m3F J K M R, .m3F J K M S, .m3F J K O R, .m1T J K Q R,
  .m2T J K R S, .m3T J K R S, .m1F J L M O, .m2T J L M O, .m2F J L M Q, .m3F J L M R, .m3T J L Q R, .m3T J O Q R
]
private def sp14 : List (OrigSpec) := [
  .m2T K L M O, .m3T K L M O, .m1T K L M Q, .m3T K L M Q, .m3T K L M R, .m2T K L Q R, .m3T K L Q R, .m2T K L Q S,
  .m3T K L Q S, .m2T K L R S, .m3T K L R S, .m2F K M O R, .m2T K M O R, .m1F K M O S, .m2T K M O S, .m1T K M Q S,
  .m2T K M R S, .m3T K M R S, .m1T K O Q R, .m3T K O Q R, .m1T K O Q S, .m2T K O R S, .m3T K O R S, .m2T K O R T,
  .m2F K O S T, .m3F K O S T, .m3T K O S T, .m3F K Q R S, .m1F L M O Q, .m1F L M O R, .m2T L M O R, .m1T L M Q R
]
private def sp15 : List (OrigSpec) := [
  .m2F L M Q R, .m2F L M Q T, .m3F L M Q T, .m2F L M R S, .m3F L M R S, .m3F L O R T, .m2F L O S T, .m2F L Q R T,
  .m3T M O Q R, .m3T M O Q S, .m2T M O R S, .m3T M O R S, .m2F M O R T, .m3F M O R T, .m3T M O R T, .m2F M O S T,
  .m2T M O S T, .m3F M O S T, .m3T M O S T, .m2F M Q R S, .m3F M R S T, .m2F O Q R S, .m3F O Q R S, .m2F O Q R T,
  .m1T O R S T, .m2F O R S T, .m2T O R S T, .m3T O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F, .k5 A B D E G
]
private def sp16 : List (OrigSpec) := [
  .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L, .k5 A B D E M, .k5 A B D E O, .k5 A B D F J, .k5 A B D F K,
  .k5 A B D F M, .k5 A B D G I, .k5 A B D G J, .k5 A B D G K, .k5 A B D G M, .k5 A B D I J, .k5 A B D I K, .k5 A B D I M,
  .k5 A B D J K, .k5 A B D J M, .k5 A B D J O, .k5 A B D L O, .k5 A B E F J, .k5 A B E F K, .k5 A B E F M, .k5 A B E F O,
  .k5 A B E G K, .k5 A B E I J, .k5 A B E I K, .k5 A B E J K, .k5 A B E J M, .k5 A B E J O, .k5 A B E K O, .k5 A B F I J
]
private def sp17 : List (OrigSpec) := [
  .k5 A B F J K, .k5 A B F J M, .k5 A B F J O, .k5 A B F K M, .k5 A B F K O, .k5 A B G I J, .k5 A B G J M, .k5 A B I L O,
  .k5 A B J K O, .k5 A D E F J, .k5 A D E F K, .k5 A D E F M, .k5 A D E G I, .k5 A D E G J, .k5 A D E G K, .k5 A D E G M,
  .k5 A D E I J, .k5 A D E I K, .k5 A D E J K, .k5 A D E J M, .k5 A D E M O, .k5 A D F I J, .k5 A D F J K, .k5 A D F J M,
  .k5 A D F J O, .k5 A D F J S, .k5 A D F K M, .k5 A D F K O, .k5 A D F M O, .k5 A D G I J, .k5 A D G J M, .k5 A D G K M
]
private def sp18 : List (OrigSpec) := [
  .k5 A D G L M, .k5 A D I L O, .k5 A D J K O, .k5 A D J M O, .k5 A D J O S, .k5 A D K O S, .k5 A E F I J, .k5 A E F J K,
  .k5 A E F J M, .k5 A E F J O, .k5 A E F K M, .k5 A E F K O, .k5 A E G I J, .k5 A E I L O, .k5 A E J K M, .k5 A E J K O,
  .k5 A E J K R, .k5 A E J L M, .k5 A E J L O, .k5 A F G I J, .k5 A F I L O, .k5 A F J K M, .k5 A F J K O, .k5 A F J M O,
  .k5 A G I J M, .k5 A G I J O, .k5 A G I J Q, .k5 A G I K M, .k5 A G I K S, .k5 A G I L M, .k5 A G I L O, .k5 A G J K M
]
private def sp19 : List (OrigSpec) := [
  .k5 A G J K O, .k5 A G J M O, .k5 A G J O S, .k5 A J K M O, .k5 A J K R S, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K,
  .k5 B D E F L, .k5 B D E F M, .k5 B D E F O, .k5 B D E G I, .k5 B D E G J, .k5 B D E G K, .k5 B D E I J, .k5 B D E J K,
  .k5 B D E J M, .k5 B D E J O, .k5 B D E K O, .k5 B D E L O, .k5 B D E Q R, .k5 B D F I J, .k5 B D F I K, .k5 B D F J K,
  .k5 B D F J M, .k5 B D F J O, .k5 B D F K M, .k5 B D F K O, .k5 B D F L M, .k5 B D F L O, .k5 B D F M O, .k5 B D F Q R
]
private def sp20 : List (OrigSpec) := [
  .k5 B D G I J, .k5 B D G I K, .k5 B D G J K, .k5 B D G K M, .k5 B D G L M, .k5 B D I L O, .k5 B D J K M, .k5 B D J K O,
  .k5 B D J L M, .k5 B D J L O, .k5 B D J M O, .k5 B D J O S, .k5 B D J Q R, .k5 B D K M O, .k5 B D K O S, .k5 B D L Q R,
  .k5 B D O R S, .k5 B E F I J, .k5 B E F J K, .k5 B E F J M, .k5 B E F J O, .k5 B E F K M, .k5 B E F K O, .k5 B E G I J,
  .k5 B E I L O, .k5 B E J K M, .k5 B E J K O, .k5 B E J K R, .k5 B E J L M, .k5 B E J M O, .k5 B E J R S, .k5 B E K M O
]
private def sp21 : List (OrigSpec) := [
  .k5 B E M O S, .k5 B F G I J, .k5 B F I L M, .k5 B F J K M, .k5 B F J K O, .k5 B F J L O, .k5 B F J M O, .k5 B F K M O,
  .k5 B F L Q T, .k5 B F M O S, .k5 B G I J M, .k5 B G I K M, .k5 B G I K O, .k5 B G I L O, .k5 B G J K O, .k5 B G J K R,
  .k5 B G J O S, .k5 B G K M O, .k5 B G L Q R, .k5 B G M R S, .k5 B I K R S, .k5 B J K M O, .k5 B J K O S, .k5 B J K R S,
  .k5 D E F J M, .k5 D E F M O, .k5 D F G I J, .k5 D F G L O, .k5 D F I K M, .k5 D F I K O, .k5 D F I L M, .k5 D F I L O
]
private def sp22 : List (OrigSpec) := [
  .k5 D F J K M, .k5 D F J K O, .k5 D F J M O, .k5 D F J M S, .k5 D F K M O, .k5 D F K O S, .k5 D F K R S, .k5 D G I J M,
  .k5 D G I J O, .k5 D G I K M, .k5 D G I K R, .k5 D G I L O, .k5 D G I M O, .k5 D G K O S, .k5 D G L M O, .k5 D G L M R,
  .k5 D G L Q R, .k5 D G L Q T, .k5 D G M O S, .k5 D G M R S, .k5 D G O R S, .k5 D I K M O, .k5 D I K R S, .k5 D I L M O,
  .k5 D J K M O, .k5 D J K O S, .k5 D J K Q R, .k5 D J K R S, .k5 D J M O T, .k5 D K L Q R, .k5 D K L Q T, .k5 D K O R S
]
private def sp23 : List (OrigSpec) := [
  .k5 E F I K M, .k5 E F I K O, .k5 E F I L M, .k5 E F I L O, .k5 E F I L R, .k5 E F I M O, .k5 E F I M S, .k5 E F I O S,
  .k5 E F J K M, .k5 E F J K O, .k5 E F J K R, .k5 E F J K S, .k5 E F J L M, .k5 E F J L O, .k5 E F J M O, .k5 E F J M R,
  .k5 E F J M S, .k5 E F J O S, .k5 E F J Q R, .k5 E F J R S, .k5 E F K L M, .k5 E F K L Q, .k5 E F K M O, .k5 E F K M S,
  .k5 E F K O S, .k5 E F K Q R, .k5 E F K R S, .k5 E F L M O, .k5 E F L Q R, .k5 E F M O S, .k5 E F M R S, .k5 E F O R S
]
private def sp24 : List (OrigSpec) := [
  .k5 E G I K M, .k5 E G I K O, .k5 E G I L O, .k5 E G I M O, .k5 E G J K M, .k5 E G J K O, .k5 E G K M O, .k5 E G L M O,
  .k5 E G L M Q, .k5 E G L Q T, .k5 E G O R S, .k5 E I K L M, .k5 E I K L T, .k5 E I K M O, .k5 E I K O S, .k5 E I K R S,
  .k5 E I L M O, .k5 E I L M R, .k5 E I L O Q, .k5 E I L O S, .k5 E I M O S, .k5 E I O R S, .k5 E J K M O, .k5 E J K M S,
  .k5 E J K O S, .k5 E J K Q R, .k5 E J K R S, .k5 E J K R T, .k5 E J L M O, .k5 E J M O S, .k5 E J M O T, .k5 E J M Q R
]
private def sp25 : List (OrigSpec) := [
  .k5 E J M R S, .k5 E J M S T, .k5 E J O R S, .k5 E J O S T, .k5 E K L M O, .k5 E K L R T, .k5 E K M O T, .k5 E K M Q R,
  .k5 E K M R S, .k5 E K O Q R, .k5 E K O R S, .k5 E M O R S, .k5 E M O S T, .k5 E O R S T, .k5 F G I J M, .k5 F G I J O,
  .k5 F G I J Q, .k5 F G I J R, .k5 F G I K M, .k5 F G I K O, .k5 F G I K R, .k5 F G I K S, .k5 F G I L M, .k5 F G I L O,
  .k5 F G I M O, .k5 F G I M S, .k5 F G I O S, .k5 F G I Q R, .k5 F G J K M, .k5 F G J K O, .k5 F G J K R, .k5 F G J K S
]
private def sp26 : List (OrigSpec) := [
  .k5 F G J M O, .k5 F G J M R, .k5 F G K L M, .k5 F G K L Q, .k5 F G K M O, .k5 F G K M S, .k5 F G K O S, .k5 F G K R S,
  .k5 F G L M O, .k5 F G L M R, .k5 F G L Q R, .k5 F G L Q T, .k5 F G M O S, .k5 F G M Q R, .k5 F G M R S, .k5 F G O Q S,
  .k5 F G O R S, .k5 F G R S T, .k5 F I K L M, .k5 F I K M O, .k5 F I K O S, .k5 F I K R S, .k5 F I L M O, .k5 F I L M R,
  .k5 F I L O S, .k5 F I L R S, .k5 F I M R S, .k5 F I M R T, .k5 F I O R S, .k5 F I R S T, .k5 F J K M O, .k5 F J K M R
]
private def sp27 : List (OrigSpec) := [
  .k5 F J K M S, .k5 F J K O R, .k5 F J K O S, .k5 F J K O T, .k5 F J K Q R, .k5 F J K R S, .k5 F J K S T, .k5 F J L M O,
  .k5 F J M O Q, .k5 F J M O S, .k5 F J M O T, .k5 F J M Q R, .k5 F J M R S, .k5 F J M S T, .k5 F J O R S, .k5 F J O S T,
  .k5 F K L M O, .k5 F K L M Q, .k5 F K L M R, .k5 F K L Q R, .k5 F K L R T, .k5 F K M O S, .k5 F K M O T, .k5 F K M Q R,
  .k5 F K M R S, .k5 F K M R T, .k5 F K O R S, .k5 F M O R S, .k5 F M O R T, .k5 F O R S T, .k5 G K L M O, .k5 G K L M Q
]
private def sp28 : List (OrigSpec) := [
  .k5 G K L M R, .k5 G K L Q R, .k5 G K M O S, .k5 G K O R S, .k5 G L O R S, .k5 G L R S T, .k5 G M O R S, .k5 I K L M O,
  .k5 I K L M R, .k5 I K M O S, .k5 I K M R S, .k5 I L M Q R, .k5 I L M R S, .k5 I L O R S, .k5 I L R S T, .k5 I M O R S,
  .k5 I M R S T, .k5 J K M O S, .k5 J K M O T, .k5 J K M Q R, .k5 J K M R S, .k5 J K M S T, .k5 J K O Q R, .k5 J K O Q S,
  .k5 J K O R S, .k5 J K O S T, .k5 J K R S T, .k5 J L M Q R, .k5 J L M R S, .k5 J L R S T, .k5 J M O Q S, .k5 J M O R S
]
private def sp29 : List (OrigSpec) := [
  .k5 J M O R T, .k5 J M O S T, .k5 J M R S T, .k5 J O R S T, .k5 K L M O S, .k5 K L M Q R, .k5 K L M Q S, .k5 K L M R S,
  .k5 K L Q R T, .k5 K L Q S T, .k5 K L R S T, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O R S, .k5 K M O R T, .k5 K M Q S T,
  .k5 K M R S T, .k5 K O R S T, .k5 M O R S T, .k6 A B D F G M, .k6 A B D F G Q, .k6 A B D F G S, .k6 A B D F G T, .k6 A B D F I Q,
  .k6 A B D F K L, .k6 A B D F L Q, .k6 A B D G I L, .k6 A B D G J O, .k6 A B D G K L, .k6 A B D G L M, .k6 A B D G L Q, .k6 A B D G L T
]
private def sp30 : List (OrigSpec) := [
  .k6 A B D G M O, .k6 A B D G M Q, .k6 A B D G M S, .k6 A B D G M T, .k6 A B D G O Q, .k6 A B D G Q R, .k6 A B D G Q S, .k6 A B D G Q T,
  .k6 A B D G R S, .k6 A B D G S T, .k6 A B D I L Q, .k6 A B D I M Q, .k6 A B D I M T, .k6 A B D I Q T, .k6 A B D I R T, .k6 A B D J K L,
  .k6 A B D J K Q, .k6 A B D L M Q, .k6 A B D L O Q, .k6 A B D L Q T, .k6 A B D L R S, .k6 A B D M Q R, .k6 A B D Q R S, .k6 A B D Q S T,
  .k6 A B E F G Q, .k6 A B E G L Q, .k6 A B E I L Q, .k6 A B F G L Q, .k6 A B G I L M, .k6 A B G I L Q, .k6 A B G L M Q, .k6 A B G L O Q
]
private def sp31 : List (OrigSpec) := [
  .k6 A B G L R S, .k6 A B G Q R S, .k6 A B G Q S T, .k6 A B L O S T, .k6 A B M Q R S, .k6 A B Q R S T, .k6 A D E F G Q, .k6 A D E I L Q,
  .k6 A D E L M Q, .k6 A D E Q R S, .k6 A D F G L Q, .k6 A D F G M S, .k6 A D F G Q S, .k6 A D F G S T, .k6 A D F I L Q, .k6 A D F K L Q,
  .k6 A D F K M Q, .k6 A D F L Q T, .k6 A D F Q S T, .k6 A D G I L Q, .k6 A D G K L Q, .k6 A D G L M Q, .k6 A D G L O Q, .k6 A D G L O R,
  .k6 A D G L Q S, .k6 A D G L Q T, .k6 A D G L R S, .k6 A D G Q R S, .k6 A D G Q S T, .k6 A D I L M Q, .k6 A D I L Q S, .k6 A D M Q R S
]
private def sp32 : List (OrigSpec) := [
  .k6 A D Q R S T, .k6 A E F G K L, .k6 A E F G L Q, .k6 A E F G M Q, .k6 A E F G M S, .k6 A E F G M T, .k6 A E F G Q S, .k6 A E F G Q T,
  .k6 A E F G S T, .k6 A E F I L Q, .k6 A E F I Q T, .k6 A E F J K L, .k6 A E F K M Q, .k6 A E G L Q T, .k6 A E G O R T, .k6 A E G Q R S,
  .k6 A E I L Q T, .k6 A F G Q R S, .k6 A F I Q R S, .k6 A F J K L Q, .k6 A G I K L Q, .k6 A G I L M Q, .k6 A G I L M R, .k6 A G I L Q T,
  .k6 A G I L R S, .k6 A G I Q R S, .k6 A G J K L Q, .k6 A G L M O Q, .k6 A G L O S T, .k6 A G M Q R S, .k6 A G Q R S T, .k6 A I J K L Q
]
private def sp33 : List (OrigSpec) := [
  .k6 A M Q R S T, .k6 B D F G L Q, .k6 B D F G M Q, .k6 B D F G M S, .k6 B D F G O Q, .k6 B D F G Q S, .k6 B D F G Q T, .k6 B D F I L Q,
  .k6 B D F I M Q, .k6 B D F I Q T, .k6 B D F J K L, .k6 B D G I L M, .k6 B D G I L Q, .k6 B D G K L Q, .k6 B D G L M Q, .k6 B D G L M R,
  .k6 B D G L O Q, .k6 B D G L R S, .k6 B D G Q R S, .k6 B D G R S T, .k6 B D I K L Q, .k6 B D I K M Q, .k6 B D I K O Q, .k6 B D I L M Q,
  .k6 B D I L Q S, .k6 B D I L Q T, .k6 B D I L R S, .k6 B D I Q R S, .k6 B D J K L Q, .k6 B D J K O R, .k6 B D L M O Q, .k6 B D L R S T
]
private def sp34 : List (OrigSpec) := [
  .k6 B D M Q R S, .k6 B D Q R S T, .k6 B E F G L O, .k6 B E F G L Q, .k6 B E F G Q T, .k6 B E F G R S, .k6 B E F I L Q, .k6 B E F J K L,
  .k6 B E G I L Q, .k6 B E G J K L, .k6 B E G L M Q, .k6 B E J K L Q, .k6 B E Q R S T, .k6 B F J K L Q, .k6 B G I L M Q, .k6 B G I L Q T,
  .k6 B G I L R S, .k6 B G I O R T, .k6 B G I Q R S, .k6 B G J K L Q, .k6 B G L M O Q, .k6 B G L M R S, .k6 B G L O R T, .k6 B G M Q R S,
  .k6 B G Q R S T, .k6 B I J K L Q, .k6 B M Q R S T, .k6 D E F G K L, .k6 D E F G L M, .k6 D E F G L Q, .k6 D E F G M Q, .k6 D E F G M T
]
private def sp35 : List (OrigSpec) := [
  .k6 D E F G O Q, .k6 D E F G Q R, .k6 D E F G Q S, .k6 D E F G Q T, .k6 D E F G R S, .k6 D E F G S T, .k6 D E F I K L, .k6 D E F I L Q,
  .k6 D E F I M Q, .k6 D E F I O Q, .k6 D E F I Q R, .k6 D E F I Q T, .k6 D E F J K L, .k6 D E F J K O, .k6 D E F K L Q, .k6 D E F K O R,
  .k6 D E F Q R S, .k6 D E G I L Q, .k6 D E G L M Q, .k6 D E I J K L, .k6 D E I K L Q, .k6 D E I K O Q, .k6 D E I L M Q, .k6 D E I L Q S,
  .k6 D E I L Q T, .k6 D E I L R S, .k6 D E I O R T, .k6 D E I Q R S, .k6 D E J K L Q, .k6 D E K O R T, .k6 D E L M O Q, .k6 D E L M O R
]
private def sp36 : List (OrigSpec) := [
  .k6 D E L O R T, .k6 D E L R S T, .k6 D E M Q R S, .k6 D E Q R S T, .k6 D F I J K L, .k6 D F I K L Q, .k6 D F I K O Q, .k6 D F I L M Q,
  .k6 D F I L Q T, .k6 D F I L R S, .k6 D F I Q R S, .k6 D F J K L Q, .k6 D F J L M Q, .k6 D F J M R T, .k6 D G I K L Q, .k6 D G I K M Q,
  .k6 D G I L M Q, .k6 D G I L M R, .k6 D G I L Q R, .k6 D G I L Q S, .k6 D G I L Q T, .k6 D G I L R S, .k6 D G I L R T, .k6 D G I M Q R,
  .k6 D G I M R S, .k6 D G I M R T, .k6 D G I O R T, .k6 D G I O S T, .k6 D G I Q R S, .k6 D G I Q S T, .k6 D G J K L Q, .k6 D G J K M Q
]
private def sp37 : List (OrigSpec) := [
  .k6 D G J K M R, .k6 D G K L Q T, .k6 D G L M O Q, .k6 D G L M O R, .k6 D G L M R S, .k6 D G L O R T, .k6 D G L O S T, .k6 D G L R S T,
  .k6 D G M Q R S, .k6 D G Q R S T, .k6 D I J O R T, .k6 D I L Q R S, .k6 D I M R S T, .k6 D I Q R S T, .k6 D J K L Q S, .k6 D J K L R S,
  .k6 D L M Q R S, .k6 D M Q R S T, .k6 E F G K O R, .k6 E F G Q R S, .k6 E F I J K L, .k6 E F J K L Q, .k6 E F J K O R, .k6 E F J K O S,
  .k6 E G I L M Q, .k6 E G I L Q T, .k6 E G I L R S, .k6 E G J K L Q, .k6 E G L M O R, .k6 E I J K L Q, .k6 E I J K L R, .k6 E I J M O R
]
private def sp38 : List (OrigSpec) := [
  .k6 E I L Q R S, .k6 E I Q R S T, .k6 E M Q R S T, .k6 F G Q R S T, .k6 F I J K L Q, .k6 F I L M Q S, .k6 F I L M Q T, .k6 F I L Q S T,
  .k6 F I M Q R S, .k6 F I M Q R T, .k6 F I Q R S T, .k6 F J K L Q T, .k6 F J K L S T, .k6 F J K O R T, .k6 F J K O S T, .k6 F L Q R S T,
  .k6 G I L M Q T, .k6 G I L M R S, .k6 G I L M R T, .k6 G I L Q R S, .k6 G I L Q S T, .k6 G I L R S T, .k6 G I M Q R S, .k6 G I M R S T,
  .k6 G I Q R S T, .k6 G J K L Q T, .k6 G K M O S T, .k6 G K Q R S T, .k6 G L M O R T, .k6 G L M O S T, .k6 G L M R S T, .k6 G M Q R S T
]
private def sp39 : List (OrigSpec) := [
  .k6 I J K L Q T, .k6 I J K L R S, .k6 I J K M O Q, .k6 I J K M O R, .k6 I J K M Q T, .k6 I J K O R T, .k6 I J K O S T, .k6 I J K Q R S,
  .k6 I J K R S T, .k6 I J L Q R S, .k6 I J M O R T, .k6 I J M O S T, .k6 I J M Q R S, .k6 I J M R S T, .k6 I J Q R S T, .k6 I K M R S T,
  .k6 I K Q R S T, .k6 I L M R S T, .k6 I L Q R S T, .k6 I M Q R S T, .k6 L M Q R S T, .k6 L O Q R S T, .j44 A G B D E F, .j44 A G D E B F,
  .j35 A G D B E F, .j35 A I G B D F, .j35 A I G B E F, .j44 A J D G B E, .j44 A J D G B F, .j44 A J D G E F, .j44 A J F I B D, .j44 A J G I B D
]
private def sp40 : List (OrigSpec) := [
  .j44 A J G I B E, .j44 A J G I B F, .j44 A J G I D E, .j44 A J G I E F, .j44 A J G I E G, .j44 A K B G E F, .j44 A K D G B E, .j44 A K D G E F,
  .j44 A L B D E G, .j44 A L B G D I, .j44 A L D E J K, .j35 A L B D G K, .j35 A L B F J K, .j35 A L D B E G, .j35 A L D B E K, .j35 A L D B G K,
  .j35 A L D F G K, .j35 A L F B D K, .j35 A L G B D K, .j44 A M D G B F, .j44 A M D I B E, .j44 A M D I E F, .j44 A M D L E F, .j44 A M G I E F,
  .j44 A M I L E F, .j35 A M B B G L, .j35 A M B D F G, .j35 A M B D G L, .j35 A M B D I L, .j35 A M B E F G, .j35 A M D B E G, .j35 A M D G I L
]
private def sp41 : List (OrigSpec) := [
  .j35 A M G B D F, .j35 A M G B D I, .j44 A O G I B D, .j35 A Q B D F G, .j35 A Q B D G L, .j35 A Q B D G M, .j35 A Q B D I L, .j35 A Q B E F G,
  .j35 A Q B E F K, .j35 A Q B E G L, .j35 A Q D B D G, .j35 A Q D B D L, .j35 A Q D B E G, .j35 A Q D B E I, .j35 A Q D B F L, .j35 A Q D B G L,
  .j35 A Q D B G M, .j35 A Q D D F L, .j35 A Q D D G L, .j35 A Q D D I L, .j35 A Q D E F G, .j35 A Q D E G L, .j35 A Q D E I L, .j35 A Q D F G K,
  .j35 A Q D F G L, .j35 A Q D F I L, .j35 A Q D G I L, .j35 A Q G B D F, .j35 A Q G B D I, .j35 A Q G B D L, .j35 A Q G B F L, .j35 A Q G D I L
]
private def sp42 : List (OrigSpec) := [
  .j35 A Q G D I M, .j35 A Q G E F I, .j35 A Q G G I L, .j35 A Q M B D G, .j35 A Q M B D O, .j35 A Q M D F L, .j35 A Q M D G L, .j35 A Q M G I L,
  .j44 A R D Q B D, .j44 A R I Q J K, .j44 B J D G E F, .j44 B J D I E F, .j44 B J G I E F, .j44 B K D E F G, .j44 B K D E F I, .j44 B K D E I J,
  .j44 B K D G E F, .j44 B K D G E I, .j44 B K D G I J, .j44 B K D I E F, .j44 B K D I E J, .j44 B K D I F J, .j44 B K E I F J, .j44 B K G I D J,
  .j44 B K G I E F, .j44 B L D E E G, .j44 B L D E F G, .j44 B L D E F I, .j44 B L D E F J, .j44 B L D E F K, .j44 B L D E I K, .j44 B L D E J K
]
private def sp43 : List (OrigSpec) := [
  .j44 B L D G J K, .j35 B L D D J K, .j35 B L D E F G, .j35 B L D E F K, .j35 B L D E I K, .j35 B L D E J K, .j35 B L D F G K, .j35 B L D F I K,
  .j35 B L D F J K, .j35 B L G D J K, .j35 B L G E F K, .j35 B L G E J K, .j35 B L G I J K, .j44 B M D G F J, .j44 B M D I E J, .j44 B M D I F J,
  .j44 B M D L E J, .j44 B M F L E J, .j44 B M G I J K, .j44 B M G L E J, .j44 B M G L F J, .j35 B M D D J K, .j35 B M D E F G, .j35 B M D E I L,
  .j35 B M D G I L, .j35 B M G D F I, .j35 B M G D I L, .j35 B M G D J L, .j35 B M G E F I, .j35 B M G G I L, .j35 B M L G I L, .j44 B O G L F K
]
private def sp44 : List (OrigSpec) := [
  .j35 B O L D G K, .j35 B Q D E F G, .j35 B Q D E G L, .j35 B Q D E I L, .j35 B Q D F G L, .j35 B Q D F I L, .j35 B Q D G I L, .j35 B Q G D F I,
  .j35 B Q G D I L, .j35 B Q G D J L, .j35 B Q G D J O, .j35 B Q G D L M, .j35 B Q G E K L, .j35 B Q G F I L, .j35 B Q G F J L, .j35 B Q G F K L,
  .j35 B Q M D G L, .j35 B Q M D I L, .j35 B Q M E F G, .j35 B Q M E F K, .j35 B Q M G I L, .j35 B R Q D G K, .j35 B R Q D G L, .j35 B R Q D G M,
  .j35 B R Q D G O, .j35 B R Q D I K, .j35 B R Q D I L, .j35 B R Q D I M, .j35 B R Q D K M, .j35 B R Q D L M, .j35 B R Q E G K, .j35 B R Q E I K
]
private def sp45 : List (OrigSpec) := [
  .j35 B R Q G I O, .j35 B R Q G K O, .j35 B R Q G L O, .j35 B R Q I J K, .j44 D J G I E F, .j44 D J G I E G, .j44 D K F I E J, .j44 D K G I E F,
  .j44 D K G I E J, .j44 D K G I F J, .j44 D L G I J K, .j35 D L E G J K, .j35 D L F E J K, .j35 D L G E F G, .j35 D L G E F I, .j35 D L G E F K,
  .j35 D L G E G K, .j35 D L G E I K, .j35 D L G E J K, .j35 D L G F I K, .j35 D L G F J K, .j35 D L G I J K, .j35 D L I E J K, .j35 D L I F J K,
  .j44 D M F K E J, .j44 D M F L E J, .j44 D M F L E K, .j44 D M F L J K, .j44 D M G I E J, .j44 D M G I E K, .j44 D M G I J K, .j44 D M G K E J
]
private def sp46 : List (OrigSpec) := [
  .j44 D M G K F J, .j44 D M G L E J, .j44 D M G L E K, .j44 D M G L F I, .j44 D M G L F J, .j44 D M G L F K, .j44 D M G L J K, .j44 D M I K F J,
  .j44 D M I L E F, .j44 D M I L E J, .j44 D M I L E K, .j44 D M I L F J, .j44 D M I L J K, .j35 D M E G I L, .j35 D M G E F G, .j35 D M G E F I,
  .j35 D M G E I L, .j35 D M G F I L, .j35 D M G F J L, .j35 D M L E F G, .j35 D M L E F J, .j35 D M L E F K, .j35 D M L E J K, .j35 D M L F G K,
  .j35 D M L G I K, .j35 D M L G J K, .j44 D O F I E J, .j44 D O F I E M, .j44 D O F K E F, .j44 D O F L E J, .j44 D O G I E J, .j44 D O G I E K
]
private def sp47 : List (OrigSpec) := [
  .j44 D O G I E M, .j44 D O G K E F, .j44 D O G K E J, .j44 D O G K E M, .j44 D O G L E J, .j44 D O G L E M, .j44 D O G M E J, .j44 D O G M E K,
  .j44 D O I K E M, .j44 D O I K F M, .j44 D O I L E I, .j44 D O I L E J, .j44 D O I L E K, .j44 D O I L E M, .j44 D O I L F J, .j44 D O I L J K,
  .j44 D O I M E K, .j44 D O J K E I, .j44 D O J K E J, .j44 D O J K E M, .j44 D O J K I J, .j44 D O K M E J, .j44 D O L M G I, .j35 D O G E J M,
  .j35 D O G F I K, .j35 D O L F J M, .j35 D O L G I M, .j44 D Q F I J L, .j44 D Q F M J K, .j44 D Q G I I L, .j44 D Q G I J K, .j44 D Q G M E I
]
private def sp48 : List (OrigSpec) := [
  .j44 D Q G M E L, .j44 D Q G M F J, .j44 D Q G M F K, .j44 D Q G M I L, .j44 D Q G M J K, .j44 D Q I M E L, .j44 D Q I M J L, .j35 D Q E F I L,
  .j35 D Q E G I L, .j35 D Q E G I M, .j35 D Q F E I L, .j35 D Q F J K L, .j35 D Q G E F G, .j35 D Q G E F I, .j35 D Q G E F L, .j35 D Q G E I L,
  .j35 D Q G E I M, .j35 D Q G E I O, .j35 D Q G E J L, .j35 D Q G E J M, .j35 D Q G E K L, .j35 D Q G E L M, .j35 D Q G E M O, .j35 D Q G F I L,
  .j35 D Q G F J L, .j35 D Q G F J M, .j35 D Q G F K L, .j35 D Q G F K M, .j35 D Q G F L M, .j35 D Q G F M O, .j35 D Q G G I L, .j35 D Q G I L M
]
private def sp49 : List (OrigSpec) := [
  .j35 D Q G I M O, .j35 D Q G J K L, .j35 D Q G J K M, .j35 D Q G J L M, .j35 D Q G J M O, .j35 D Q G L M O, .j35 D Q I E J K, .j35 D Q I E J L,
  .j35 D Q I E J M, .j35 D Q I E K O, .j35 D Q I G J L, .j35 D Q I J K L, .j35 D Q I J L M, .j35 D Q L G I L, .j35 D Q M E F G, .j35 D Q M E F I,
  .j35 D Q M E I L, .j35 D Q M E I O, .j35 D Q M F I L, .j35 D Q M G I L, .j35 D Q M G J K, .j44 D R F Q E J, .j44 D R F Q J K, .j44 D R F Q J M,
  .j44 D R F Q J O, .j44 D R F Q K M, .j44 D R F Q K O, .j44 D R G I E O, .j44 D R G K J M, .j44 D R G L E O, .j44 D R G L F K, .j44 D R G L F M
]
private def sp50 : List (OrigSpec) := [
  .j44 D R G L J K, .j44 D R G M F J, .j44 D R G M F K, .j44 D R G M J K, .j44 D R G M J O, .j44 D R G Q F J, .j44 D R G Q F K, .j44 D R G Q J K,
  .j44 D R I K E O, .j44 D R I L E O, .j44 D R I M F J, .j44 D R I M F K, .j44 D R I M J K, .j44 D R I M J O, .j44 D R I Q F J, .j44 D R I Q F K,
  .j44 D R I Q J K, .j44 D R I Q J M, .j44 D R I Q J O, .j44 D R I Q K O, .j44 D R J K E O, .j44 D R J L E O, .j44 D R L M E O, .j44 D R L M F K,
  .j44 D R L M G K, .j44 D R L Q E O, .j44 D R L Q F M, .j35 D R G F I M, .j35 D R G J K L, .j35 D R G J K M, .j35 D R G L M O, .j35 D R L G I M
]
private def sp51 : List (OrigSpec) := [
  .j35 D R L G J K, .j35 D R L I K O, .j35 D R Q E F G, .j35 D R Q E F I, .j35 D R Q E F O, .j35 D R Q E G K, .j35 D R Q E I K, .j35 D R Q E I L,
  .j35 D R Q E I M, .j35 D R Q E I O, .j35 D R Q E J K, .j35 D R Q E J M, .j35 D R Q E K M, .j35 D R Q E K O, .j35 D R Q E L M, .j35 D R Q E L O,
  .j35 D R Q E M O, .j35 D R Q F I K, .j35 D R Q F I L, .j35 D R Q F I M, .j35 D R Q F I O, .j35 D R Q F J K, .j35 D R Q F J M, .j35 D R Q F K M,
  .j35 D R Q F K O, .j35 D R Q F M O, .j35 D R Q G I K, .j35 D R Q G I L, .j35 D R Q G I M, .j35 D R Q G I O, .j35 D R Q G J K, .j35 D R Q G J M
]
private def sp52 : List (OrigSpec) := [
  .j35 D R Q G K L, .j35 D R Q G K M, .j35 D R Q G K O, .j35 D R Q G L M, .j35 D R Q G L O, .j35 D R Q G M O, .j35 D R Q I J K, .j35 D R Q I J M,
  .j35 D R Q I J O, .j35 D R Q I K M, .j35 D R Q I K O, .j35 D R Q I L M, .j35 D R Q I M O, .j35 D R Q J K M, .j35 D R Q J K O, .j35 D R Q L M O,
  .j44 D S G Q Q R, .j35 D S G F L R, .j35 D S G I L R, .j35 D S G J L R, .j35 D S Q E Q R, .j35 D S Q F I R, .j35 D S Q F M R, .j35 D S Q G I R,
  .j35 D S Q G L R, .j35 D S Q G Q R, .j35 D S Q L M R, .j35 D S Q M Q R, .j44 D T G I O R, .j44 E K F J F G, .j44 E K G I F J, .j35 E L G F J K
]
private def sp53 : List (OrigSpec) := [
  .j35 E L G I J K, .j35 E L I F J K, .j44 E M F I J K, .j44 E M G I F J, .j44 E M G I F K, .j44 E M G I J K, .j44 E M G L F J, .j44 E M G L F K,
  .j44 E M G L J K, .j44 E M I L F J, .j44 E M I L F K, .j44 E M I L J K, .j35 E M L F J K, .j35 E M L G J K, .j44 E O F I J K, .j44 E O F I J M,
  .j44 E O F K J M, .j44 E O F M I J, .j44 E O G I F G, .j44 E O G I F J, .j44 E O G I F K, .j44 E O G I F M, .j44 E O G I J M, .j44 E O G K F J,
  .j44 E O G K F M, .j44 E O G L F M, .j44 E O I K F M, .j44 E O I L F G, .j44 E O I L F K, .j44 E O I L F M, .j44 E O I L J K, .j44 E O I L J M
]
private def sp54 : List (OrigSpec) := [
  .j44 E O K M F J, .j44 E O L M F J, .j44 E O L M I J, .j35 E O G F J K, .j35 E O I G J K, .j35 E O K F J M, .j35 E O L F J K, .j35 E O L F J M,
  .j35 E O L I J M, .j44 E Q G I I L, .j44 E Q G M I L, .j44 E Q G M J K, .j35 E Q G F I L, .j35 E Q G F K L, .j35 E Q G J K L, .j35 E Q G J K M,
  .j35 E Q I F J L, .j35 E Q I F K L, .j35 E Q I J K L, .j35 E Q I J M O, .j35 E Q M G I L, .j35 E Q M I J O, .j44 E R F I J O, .j44 E R F L J O,
  .j44 E R G I F O, .j44 E R G Q I L, .j44 E R G Q J K, .j44 E R G Q J M, .j44 E R G Q K M, .j44 E R I K F O, .j44 E R I L F G, .j44 E R I L F O
]
private def sp55 : List (OrigSpec) := [
  .j44 E R I L J O, .j44 E R I Q F O, .j44 E R I Q J K, .j44 E R J L F O, .j44 E R K M F O, .j44 E R L M F O, .j44 E R L Q F O, .j44 E R L Q J O,
  .j35 E R L G K M, .j35 E R Q F J K, .j35 E R Q F J M, .j35 E R Q F J O, .j35 E R Q F K O, .j35 E R Q F L O, .j35 E R Q G I L, .j35 E R Q G J K,
  .j35 E R Q G J M, .j35 E R Q G K M, .j35 E R Q G K O, .j35 E R Q G L M, .j35 E R Q G L O, .j35 E R Q G M O, .j35 E R Q I J K, .j35 E R Q I J M,
  .j35 E R Q I J O, .j35 E R Q I K M, .j35 E R Q I K O, .j35 E R Q K M O, .j44 E S K O F J, .j44 F K G I I J, .j44 F L G K J K, .j35 F L G I J K
]
private def sp56 : List (OrigSpec) := [
  .j44 F M G I J K, .j44 F M G L I K, .j44 F M G L J K, .j44 F M I L J K, .j35 F M J I J K, .j44 F O G I J K, .j44 F O G I J M, .j44 F O G I K M,
  .j44 F O G K J M, .j44 F O G L J K, .j44 F O G L J M, .j44 F O G M J K, .j44 F O I K J M, .j44 F O I L J K, .j44 F O I L J M, .j44 F O I L L M,
  .j35 F O K J K L, .j44 F Q G I I L, .j44 F Q G I J K, .j44 F Q G M I L, .j44 F Q G M J K, .j44 F Q G M J L, .j44 F Q G M K O, .j44 F Q I M J K,
  .j35 F Q G I L M, .j35 F Q G J K L, .j35 F Q G J K M, .j35 F Q G J K O, .j35 F Q G J L M, .j35 F Q G J M O, .j35 F Q G L M O, .j44 F R G I J L
]
private def sp57 : List (OrigSpec) := [
  .j44 F R G I K M, .j44 F R G K K O, .j44 F R G L J K, .j44 F R G L J M, .j44 F R G L J O, .j44 F R G L K M, .j44 F R G L K O, .j44 F R G L M O,
  .j44 F R G M J K, .j44 F R G M J O, .j44 F R G M K O, .j44 F R G Q I K, .j44 F R G Q I O, .j44 F R G Q J K, .j44 F R G Q J M, .j44 F R G Q J O,
  .j44 F R G Q K M, .j44 F R G Q K O, .j44 F R G Q L M, .j44 F R G Q M O, .j44 F R I L J O, .j44 F R I L K O, .j44 F R I L M O, .j44 F R I M J K,
  .j44 F R I Q J K, .j44 F R I Q J M, .j44 F R I Q J O, .j44 F R I Q K M, .j44 F R I Q K O, .j44 F R I Q M O, .j44 F R L Q J O, .j44 F R L Q K O
]
private def sp58 : List (OrigSpec) := [
  .j44 F R L Q M O, .j35 F R G I L M, .j35 F R G J K L, .j35 F R G J K M, .j35 F R G J K O, .j35 F R G J M O, .j35 F R G K M O, .j35 F R G L M O,
  .j35 F R Q I K O, .j35 F R Q J K M, .j44 F S I L K M, .j44 F S I R K O, .j44 F S K O I K, .j44 F S M O I M, .j35 F S G I L R, .j35 F S G I Q R,
  .j35 F S G J L R, .j35 F S G M Q R, .j35 F S Q I K R, .j44 F T G I O R, .j35 F T G I L Q, .j35 F T G I O R, .j35 F T G J M Q, .j35 F T G J O R,
  .j35 F T G J O S, .j35 F T G J R S, .j35 F T G L O S, .j35 F T G M O S, .j35 F T G Q R S, .j44 G O I L K M, .j44 G O I L L M, .j44 G Q K L I L
]
private def sp59 : List (OrigSpec) := [
  .j44 G Q L M I L, .j35 G Q K I L M, .j35 G Q M I L M, .j44 G R L Q K O, .j44 G R M Q I O, .j35 G R L I K M, .j35 G R L I K O, .j35 G R L J M O,
  .j35 G R M I K O, .j35 G R Q I K L, .j35 G R Q I K M, .j35 G R Q I K O, .j35 G R Q I L M, .j35 G R Q I M O, .j35 G R Q J K L, .j35 G R Q J K M,
  .j35 G R Q J K O, .j35 G R Q K M O, .j35 G R Q L M O, .j35 G S M I L R, .j35 G S Q I K R, .j35 G S Q I L R, .j35 G S Q J K R, .j35 G S Q K M R,
  .j35 G S Q L M R, .j35 G S R I L R, .j35 G S R I Q R, .j44 G T O Q I L, .j35 G T L I L Q, .j35 G T L Q R S, .j35 G T M I L M, .j35 G T M I L Q
]
private def sp60 : List (OrigSpec) := [
  .j35 G T M I O R, .j35 G T M I Q R, .j35 G T M J O S, .j35 G T M L O S, .j35 G T M Q R S, .j35 G T Q I K L, .j35 G T Q I L M, .j35 G T Q I L Q,
  .j35 G T Q I L R, .j35 G T Q I L S, .j35 G T Q I O R, .j35 G T Q I O S, .j35 G T Q I R S, .j35 G T Q J K L, .j35 G T Q J K S, .j35 G T Q J O S,
  .j35 G T Q K O R, .j35 G T Q K O S, .j35 G T Q K R S, .j35 G T Q L M R, .j35 G T Q L M S, .j35 G T Q L O R, .j35 G T Q L O S, .j35 G T Q L R S,
  .j35 G T Q M O S, .j35 G T Q M R S, .j35 G T S I L R, .j35 G T S I M R, .j35 G T S I Q R, .j35 G T S L M O, .j35 G T S M Q R, .j44 I O L M J K
]
private def sp61 : List (OrigSpec) := [
  .j35 I O L J K L, .j35 I O L J K M, .j35 I O L J L M, .j35 I Q M J K L, .j35 I Q M J K O, .j44 I R K M J O, .j44 I R L M J K, .j44 I R L M J O,
  .j44 I R L M K O, .j44 I R L O K O, .j44 I R M Q J K, .j35 I R L J K M, .j35 I R L J K O, .j35 I R L J L O, .j35 I R L J M O, .j35 I R L K M O,
  .j35 I R M J K O, .j35 I R Q J K L, .j35 I R Q J K M, .j35 I R Q J K O, .j35 I R Q J M O, .j35 I R Q K M O, .j44 I S K O J M, .j44 I S K R J M,
  .j44 I S K R J O, .j44 I S L M K O, .j44 I S L O J K, .j44 I S L O J M, .j44 I S L R J M, .j44 I S L R J O, .j44 I S L R K M, .j44 I S L R K O
]
private def sp62 : List (OrigSpec) := [
  .j44 I S L R M O, .j44 I S M O J K, .j44 I S M R J K, .j44 I S M R J O, .j44 I S M R K O, .j44 I S O R J K, .j44 I S O R J M, .j44 I S O R K M,
  .j44 I S O R K O, .j35 I S Q J K M, .j35 I S Q J M R, .j44 I T M R K O, .j44 I T M R O S, .j44 I T O R K S, .j44 I T O R M S, .j44 I T R S K O,
  .j44 I T R S M O, .j35 I T L J O R, .j35 I T L J O S, .j35 I T L J R S, .j35 I T L K O R, .j35 I T L K O S, .j35 I T M J O R, .j35 I T M J O S,
  .j35 I T M J R S, .j35 I T Q J O R, .j35 I T Q J O S, .j35 I T Q K O R, .j35 I T Q K O S, .j35 I T Q K R S, .j44 J Q M O K L, .j44 J R L Q K M
]
private def sp63 : List (OrigSpec) := [
  .j44 J R L Q K O, .j44 J R L Q M O, .j44 J T L M R S, .j44 J T L Q O R, .j44 J T L Q O S, .j44 J T L Q R S, .j44 J T M Q O R, .j44 J T M Q O S,
  .j44 J T M Q R S, .j44 J T M R R S, .j44 K R L M M O, .j44 K R L Q M O, .j44 K S L Q M R, .j44 K S L R M O, .j44 K T L M O R, .j44 K T L M O S,
  .j44 K T L M R S, .j44 K T L O O S, .j44 K T L Q M S, .j44 K T L Q O R, .j44 K T L Q O S, .j44 K T L Q R S, .j44 K T L R O S, .j44 K T M Q O R,
  .j44 K T M Q O S, .j44 K T M Q R S, .j44 K T M R O S, .j44 K T M S O S, .j44 K T O R M S, .j44 K T O R R S, .j44 K T R S M O, .j35 K T L M O S
]
private def sp64 : List (OrigSpec) := [
  .j35 K T L M R S, .j35 L S Q M Q R, .j44 L T Q R M O, .j44 L T Q S M O, .j44 L T Q S M R, .j44 L T R S M O, .j35 L T Q M O R, .j35 L T Q M O S,
  .j35 L T Q M R S, .j35 L T Q Q R S, .j44 M T O R R S, .j35 O T R Q R S, .j35 O T S Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.leaf sp15))))) (.node (.node (.node (.node (.leaf sp16) (.leaf sp17)) (.node (.leaf sp18) (.leaf sp19))) (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.leaf sp27))) (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.leaf sp31)))))) (.node (.node (.node (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.leaf sp35))) (.node (.node (.leaf sp36) (.leaf sp37)) (.node (.leaf sp38) (.leaf sp39)))) (.node (.node (.node (.leaf sp40) (.leaf sp41)) (.node (.leaf sp42) (.leaf sp43))) (.node (.node (.leaf sp44) (.leaf sp45)) (.node (.leaf sp46) (.leaf sp47))))) (.node (.node (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.leaf sp51))) (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.leaf sp55)))) (.node (.node (.node (.leaf sp56) (.leaf sp57)) (.node (.leaf sp58) (.leaf sp59))) (.node (.node (.leaf sp60) (.leaf sp61)) (.node (.leaf sp62) (.node (.leaf sp63) (.leaf sp64)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P D E F,P J K Q,N G M Q,N J K O,N D G I,P G M T],[k A A D,k A A O,k G O B,k F I Q,k D T I,k J D B]), ([P J K Q,N J K O,N G M Q,N A G I,P G M T,N D G I],[k A A D,k A A J,k K B M,k D K R,k D A O,k E R A,k G A Q,k I B B,k D L F]),
  ([P K O S,N G M Q,N A G I,N K Q R,N D G L,P F K L,P G M T,N E G L,N D G I,P O S T,N K Q S],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A M,k A A O,k B S B,k F T E,k D K R,k K B O,k E D I,k E J B,k G O T,k I M Q,k D A S,k D J E,k E R A,k F I Q,k G O Q,k J D A,k J D E,k E A I,k D Q Q,k I A T,k G A I,k D K K]), ([N D G M,P D F I,N A G I,N F J K,P F J Q,N G M Q,P E K O],[k A A I,k A A J,k A A M,k I A S,k I B A,k D K F,k G T L,k G A I,k D A T]),
  ([N D E F,P M Q T,N K L Q,N F J K,N M Q R,N E I L],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k E O D,k D J F,k D J I,k E F F,k I Q M,k F R R,k F S A,k E K K,k I O J,k J T K,k E K F,k E I O,k F T B]), ([P M Q T,N D G L,N M Q R,N F J K,P O R T,N D G I,N K L Q,N E I L],[k A A A,k A A D,k A A E,k A A I,k A A J,k A A K,k A A Q,k K B S,k D R F,k E O D,k D R K,k D Q J,k G O B,k F R R,k A T I,k D T G,k E B R,k A T F,k F T B,k J M S,k D J Q,k E E F,k E O M,k F S L,k F T J,k G Q S,k G Q T,k D T O,k E D Q,k D A T,k G R B,k J I E,k D K F,k E Q E]),
  ([N I L M,P F J M,N F J K,P L Q T,P E K M,P M O R,P O R T],[k A A D,k A A J,k A A M,k A A Q,k D Q J,k E F E,k B I T,k F D F,k F M B,k F Q I,k B I S,k D F M,k B A B,k F A I,k B A A,k D J O,k F K G,k E B R,k F S L,k G Q T,k G R B,k D A T,k D K F,k E Q E,k G A I,k J I B,k D Q O]), ([P A B D,P F J M,P O R T,N M Q T,P D E J,N F J K,P L M Q,P I L M,N A G I,P D F I,P B D G,P G Q T],[k A A I,k A A K,k G A I,k E R F,k D K F,k I D Q,k I D I,k G T K,k J T E,k E D T]),
  ([P D E F,P L Q T,P O R T,N M Q T,N F J K,P L M Q],[k A A A,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k E E O,k E F F,k F D F,k F M B,k J L F,k A O I,k D K R,k G O B,k F J A,k A O G,k A T I,k D T G,k D T I,k A T F,k J M S,k F T D,k D J Q,k E O M,k E E J,k F T J,k B B T,k D T O,k K D A,k J D G,k D Q Q,k K D B,k D A T,k D B M,k G T L,k F F F]), ([P L Q T,N M Q R,P O R T,N F J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k F S R,k E O D,k D A K,k E F F,k F T T,k B I T,k F D F,k F M B,k F Q I,k J L F,k B I S,k D F M,k D K R,k B A B,k F A I,k B A A,k D J O,k F K G,k K B T,k K D D,k D A O,k D J F,k D J I,k E R F,k G A Q,k I Q L,k I Q M,k E K J,k E K K,k F T D,k K A F,k J T K,k D L F,k E I O,k I D T]),
  ([N D E F,P B D G,P A B D,P F K L,P I L M,N L Q T,P O R T,N E I L],[k A A E,k A A I,k A A J,k A A K,k A A Q,k A G D,k D J F,k E F F,k I Q L,k D K K,k E K J,k J T O,k K A A,k J L E,k I D J,k E R F]), ([P G Q T,P I L M,P L M Q,P O R T,N M Q T,P A B D,N F J K,P F J M,P D E J,P D E F],[k A A D,k A A I,k A A O,k A A Q,k F J A,k E F F,k J D G,k F D D,k F L R,k D Q Q,k D K R,k K D B]),
  ([P I L M,N J M O,P L M Q,N M Q T,P A B D,N F J K,P O R T,P F K L,N L Q T,P G I M],[k A A D,k A A I,k A A J,k A A K,k A A Q,k B I L,k E E Q,k E F F,k F D D,k F L R,k F Q G,k D F M,k D K R,k B A B,k F A D,k B A A,k D J O,k F K E,k B B D,k K D F,k E D D,k G O B,k G O Q,k D T O,k A T F,k D J Q,k K D G,k J L J,k G D T,k G S O,k D L R,k E D T,k I M L,k J S I,k B J M]), ([P M O R,N M Q T,N L Q T,P R S T,P O R T,N F J K,P L M Q,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A J,k A A K,k A A M,k A A Q,k B T M,k K B E,k B E J,k B D E,k E E O,k E E Q,k E F F,k B T L,k B M J,k E J R,k E L F,k B E K,k F T J,k E F G,k K D I,k E I E,k J M Q,k B G I,k D Q S,k E F M,k E I S,k E I T,k E J O,k A M I,k K A A,k J O F,k J R S,k J S I,k I D F,k F Q K,k K B G,k B J E,k D J L,k B J M,k F J S,k E R F,k D K R,k F L O,k F M I,k E A S,k J R B]),
  ([P K L Q,P D G I,P O R T,P F M O,P E F M,P K M S,P G J K],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A Q,k B L B,k F Q K,k E F F,k B L A,k D J L,k F L O,k F J S,k E E T,k I Q D,k J R F,k F M J]), ([P D G I,P E F K,P O R T,P G J K,N F J M,N L Q T,P K M S,P F M O,P E F M,P J M R,P R S T],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K D K,k I Q M,k E E O,k E F F,k J T T,k K A A,k I B G,k E J M,k E K J,k E M G,k F L A,k J R E,k J A F,k F M J,k D J O,k I Q B,k E T F,k F K J,k F J S,k I R B,k D E M])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N D E F,P F M O,P O R T,P A B D,P G J K,N F J M,N L Q T,P K M S,P J M R,P R S T],[k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A Q,k D J F,k D J I,k E L M,k E F F,k I Q M,k K D L,k B I T,k D K R,k B I S,k A G E,k E Q O,k F G I,k B A A,k D J O,k A L G,k I B Q,k A K S,k E R F,k I Q I,k J M D]), ([N M O R,P A B D,N L Q T,P O R T,P R S T,N F J K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A Q,k B E J,k B T K,k E K K,k E O M,k B M S,k B D E,k D Q J,k E E Q,k E F F,k B E K,k B T J,k J M S,k B G B,k D Q R,k D T G,k E F L,k E I R,k B F T,k E J L,k A S Q,k K D M,k A K B,k A K I,k F J I,k G O B,k F J S,k E I L,k A O R,k F A A,k F M J,k A O O,k I Q A,k I Q D,k E R J,k E J O,k F O J,k G G K,k D D E,k D M D,k I Q B,k E K J,k K A A,k F K L,k F M O,k D M I,k G A K]),
  ([P M Q T,N L Q T,P L M Q],[k B S S,k B S T]), ([P A B D,N L Q T,P R S T,P O R T,N F J K,P L M Q],[k K D O,k K D Q,k K D J]),
  ([P D G I,N L Q T,P O R T,P R S T,N F J K,P L M Q],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D R,k B E J,k B M S,k E F F,k D A O,k D A Q,k B E K,k F A A,k F E L,k F L R,k F J S,k A B D,k D B J,k G A E,k B A B,k D E D,k D G E,k F J F,k F J I,k E I E,k E I L,k K B E,k F G S,k E O M,k J B F,k J M S,k D G J,k E B B,k I Q B,k F M O,k E K J,k K A A]), ([N M Q R,N F J K,P O R T,P R S T],[k A A A,k A A D,k A A E,k A A I,k A A J,k A A K,k K D E,k E O D,k K D R,k K D S,k D A O,k D A T,k A O I,k G O B,k A O G,k D T G,k D T I,k D B M,k J M S,k F T D,k E O M,k E E J,k K B E,k G T L,k J M Q,k F F F]),
  ([N A B D,P E K O,N B M Q,N D I J],[k A A I,k A A J,k A A M,k D B M,k D A T,k G L S,k G T L]), ([P D I L,P D E J,N D G I,P O R T,P I O R,N A M Q,P A B D,N G M Q],[k A A D,k A A I,k A A K,k A A M,k D K R,k D R G,k A R J,k B M S,k I B A,k A R L,k E R A,k G G B,k J K R,k D L R,k G S O,k I M L,k E D T,k B J I,k J S E]),
  ([N L Q T,N I M Q,P O R T,N D G I,P I O R,N A M Q,N G M Q,N B M Q,N D I J,N E I L],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k J O A,k D R G,k D R K,k K A A,k B L J,k G G F,k E E J,k E M G,k K E A,k I Q O,k G A Q,k D J Q,k D L I,k K E B,k D L D,k G T K,k E D T,k J S E,k J T A,k E R L,k I B E]), ([N F J K,P O R T,P R S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D T,k B E J,k B M S,k E E R,k E F F,k F D R,k F I J,k F O S,k F Q T,k F S Q,k G A A,k E G T,k F T O,k G G F,k I F A,k I S B,k B L Q,k A O I,k D K R,k B A B,k F T R,k A O G,k B A A,k E J B,k D J O,k I E R,k I E S,k E D D,k K E D,k J K Q,k K B O,k F T D,k E E J,k E K J,k K E A,k I Q L,k E R A,k D J F,k F I Q,k G O B,k J D A,k D T T,k D Q Q,k K B R]),
  ([P F I L,P L Q T,P A B D],[k A A D,k A A M,k A A Q,k F L G,k J I B,k B D E,k D Q J,k B D D,k E Q E,k D K D]), ([P L Q T,P B D G,P R S T,P A B D,P O R T,P D E I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K E F,k K E E,k F S R,k B O F,k F K G,k F T T,k E F F,k D Q Q,k D T A,k J B M,k B L R,k B O E,k I M S,k E K A,k B I T,k F D F,k J K L,k J K Q,k J L F,k E M G,k F T R,k D J E,k F S G,k G A I,k E Q Q,k E R A,k E R F,k F J K,k G O Q,k G Q B,k J F L,k E A I,k D K G,k D K K,k J B O,k I A T,k E M Q,k F S Q,k J T K,k E O D,k E A E,k G R D,k I D K,k F S L,k K A F,k E B R,k F R R]),
  ([N F I L,N L Q T,P O R T,N D F J,P A B D,P F J K],[k A A B,k A A D,k A A E,k A A I,k A A J,k A A K,k A A O,k A A Q,k J B M,k D Q J,k E F F,k E M G,k J T O,k K A A,k F Q D,k J D I,k D J E,k E Q B,k F J A,k D K G,k J L E,k J B O,k E I E,k E M Q,k K B E]), ([P K O R,N D G L,P O R T,P A B D,P F J K,N L Q T],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K A A,k B L B,k G Q B,k D Q J,k E F F,k F Q D,k F R B,k J D I,k B L A,k K E I,k D J E,k E Q B,k B I I,k F J A,k F J F,k D K D,k A Q F,k J L R,k F L D,k G S S,k D S S,k E A Q,k J S K,k J I A,k B J M]),
  ([N D G I,P A B D,P O R T,P R S T],[k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K E E,k D F M,k D K R,k D R K,k E L M,k B M S,k B D E,k D Q J,k A B B,k A G E,k A G F,k B I T,k B D D,k A D A,k G O D,k B I S,k B J J,k B A A,k E Q O,k E R B,k D J O,k G Q B,k D S B,k K E G,k F B O,k K E I,k K E J,k E K J,k E M G,k B G D,k I R A,k D J E,k F I M,k J B I,k J M D,k E R F,k I B Q,k I B S,k I D F,k I Q O,k E D D,k D K D,k D J Q,k E Q E,k J I D,k J I F,k G S J,k E D T]), ([P J K O,N G L O,P O R T,P F J K],[k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J B I,k J B M,k E L B,k D M S,k J B S,k G I J,k B I S,k F K R,k F I M,k I R E,k D J E])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P D G I,P O R T,P F J K],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B L B,k E L M,k E F F,k B L A,k A O R,k F M B,k F O D,k K E L,k E M G,k K A A,k F L O,k F Q D,k J D I,k E F A,k D J E,k J S B,k J S K,k F J A,k B J E,k B J M]), ([P K L Q,N J K O,P O R T,N E K O,P D E F,P D E J,P F J K],[k A A B,k A A D,k A A K,k A A O,k A A Q,k F J L,k F K L,k J D I,k E E Q,k A T D,k B B O,k F J A,k A T R,k E D T,k E A Q,k J S I,k J I A,k B J M]),
  ([N J K O,P O R T,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D A I,k K E E,k B L B,k D A M,k E L M,k E M G,k F T T,k E F F,k B F Q,k K E M,k B L A,k D A L,k B T D,k B I T,k B F O,k A O I,k D F M,k D K R,k K E K,k B L Q,k F S B,k B T E,k B I S,k A O G,k A G F,k A A S,k D A O,k D A S,k D A T,k D B B,k F T R,k F R L,k D B M,k A D J,k F I M,k F J L,k F K M,k B R F,k D D B,k K E O,k K A A,k F A I,k F B M,k F D F,k F F I,k J K Q,k J L F,k G O T,k G T M,k F G B,k E D G,k E E K,k K B Q,k J T K,k F S Q,k E D E,k E O D,k J A T,k J D J,k F S L,k K A F,k D S F,k F R R]), ([P O R T,P O S T,P R S T],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K E E,k K E Q,k E L M,k E F F,k K E M,k F R M,k F R O,k K E L,k A O I,k K E K,k E E J,k B S D,k F I E,k F O D,k J M D,k A O G,k D A O,k D A S,k D A T,k A J Q,k D B M,k F J A,k G O T,k G T L,k D E D,k E D J,k G L G,k J E M,k E S S]),
  ([N A B D,N F G Q,P F J K,P R S T,N K R S,P E K O,N D G L,N D I J],[k A A B,k A A G,k A A I,k A A J,k A A M,k D B M,k D A S,k D A T,k G O T,k G T L,k E D J,k G L G,k J E M,k F I G]), ([P G Q T,P B D G,P O S T,P F J K,P G L O,P J K O,P D E I,P R S T,N D G L,N D I J,P B E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G G,k F R O,k K E R,k J B M,k F F T,k F G B,k D Q J,k E F F,k B S D,k K B K,k B F G,k J A Q,k J D K,k B F F,k E E I,k K E S,k E R F,k I B Q,k I D F,k E D A,k I Q O,k D K D,k F D L,k D J Q,k E D J,k E Q E,k E Q I,k A F L,k J E M,k J I G,k J I J,k J I L,k G A Q,k F D O,k G S M,k D L K,k G F K,k E D T,k I F G]),
  ([P J K M,P L M O,N G Q R,P F J K,N F G L],[k A A A,k A A I,k A A K,k J A T,k J M S,k J J T,k E O M]), ([N F G Q,N E F K,N O R T,N E F I,N G Q R,P K M R,P F I O,P I K R],[k A A K,k J E R,k J E L,k J E K,k E A F,k D S R,k J R F]),
  ([P D F I,N J K M,N O R T,N E F I,P I M R,N D Q R,P F I O,N D G O,P I K O],[k A A K,k I K A,k I K B,k I A G,k D T E,k D S R,k J R O,k J R F,k E M D]), ([N D G I,P J K O,P R S T,P F J K,P O S T,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k F R O,k K E R,k F J M,k B L G,k B F Q,k B L B,k A O I,k D F M,k D K R,k D R F,k D A M,k D R K,k J B M,k E L M,k B M S,k B M T,k B D E,k D Q J,k J B D,k B S D,k A S F,k B L F,k B F O,k B L A,k A O G,k B I T,k F J F,k B D D,k B A A,k B I S,k B J J,k F S G,k D G E,k D L S,k D J O,k F I M,k F I R,k J Q A,k J B I,k E G R,k F A E,k G O Q,k G O S,k K E T,k E B Q,k B K S,k J L F,k J L K,k J M E,k D T F,k E D A,k J Q K,k I B Q,k I E R,k A E E,k F O S,k F A R,k E O D,k F K E,k J M Q,k B S M,k K F A,k K B G,k B O S,k E M B,k B L T,k K F B,k G E F,k E T D,k G M G,k K F D,k D K D,k E Q B,k D A S,k G O T,k I A F,k E D F,k E D S,k K A L]),
  ([P J K O,P D E F,P O S T,P F J K,P R S T],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k F J M,k K F E,k J B M,k E L M,k B D E,k E F F,k A S F,k F J F,k J B S,k B D D,k A O R,k F A A,k F E L,k B A A,k B I S,k D G E,k D L S,k F I M,k G A E,k G A G,k J B I,k D D I,k F O E,k I L B,k E D A,k E S E,k G L A]), ([P D F I,N F K O,N F G L,N K L Q,N E F J,P K O R,P R S T,P K O Q,P F K L,N E F I,P O S T,N F G K,N J K M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A K F,k B O K,k F L B,k D T A,k E L M,k B L R,k F T T,k E E O,k D G E,k D L S,k B F G,k F L G,k I E T,k B F A,k K A B,k F O S,k E A G,k E G E,k E M A,k E M K,k A S S,k G E G,k G J J,k F B L,k F K D,k E T D,k J Q E,k G M S,k G M T,k D T R,k G B D,k J B J,k E S O,k E M Q,k E G G,k J T K,k K B F,k E K D]),
  ([P D G L,N J K M,N K L Q,P O S T,N E F J,P D E F,N J K O,P R S T,P F K L,N E F I,N F G Q],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k B O K,k D T A,k D A D,k E M G,k B M T,k F T T,k A S G,k D Q J,k E E O,k B F G,k J B S,k E M F,k E K S,k B D D,k A M D,k B F F,k B I S,k F I K,k B E E,k A Q L,k F O I,k J E S,k K F G,k A L S,k A M I,k D F D,k D K D,k D F M,k A M G,k E T S,k G G D,k E Q I,k F A E,k K A B,k F D R,k D B M,k D R D,k E M A,k E M K,k A M J,k E T R,k F A D,k F F E,k E G G,k J Q E,k K B F,k D R A,k E K D,k J B J,k J T K,k E M Q]), ([P A B D,P B D F,P K O R,P R S T,N F G Q,N E F K,N K L Q,P O S T,P F I L],[k A A D,k A A G,k A A M,k A A Q,k E A D,k K E F,k D Q J,k J B S,k E Q G,k D S O,k K A B,k E Q E,k B I S,k D R D,k J I L,k J E S,k F D O,k A F Q,k G F K,k G B T,k I F J,k D L O]),
  ([N A B D,N J K M,P O S T,N K L Q,N J K O,N D G L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k G Q D,k D A S,k D B B,k E F F,k D B M,k G O T,k F S A,k E D E,k E D G,k J T K,k K A B,k E E K,k F F I,k G T M]), ([N J K M,N E F I,N F G Q,N K L Q,P O S T,N J K O,P D E F,P F K L,N E F J,P R S T],[k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k K F I,k D T A,k E M G,k A S G,k E F F,k G O Q,k K F K,k B D D,k A O R,k K E F,k K F J,k D K R,k K A B,k D K D,k E A G,k I D F,k J E S,k E R D])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N E F K,P A B D,P F I L,P K O R,N F G Q,P R S T,N K L Q,P O S T],[k A A D,k A A G,k A A M,k A A Q,k K E F,k K F J,k B D E,k K A B,k B D D,k E A G,k D K D,k J E S,k I D F,k F O I]), ([P A B D,P F K M,P D E F,P R S T,P F K L,P B E F,P F K Q,P F I L,P K O R,N F G Q,N K L Q,P O S T],[k A A E,k A A G,k K F M,k G J A,k G M A,k G S D,k F I J,k E R S,k E O D]),
  ([P D G L,P G L M,P R S T,P B D G],[k A A E,k A A G,k A A I,k A A M,k A A Q,k F E O,k E F F,k E O D,k B I T,k F I J,k B I S,k G L R]), ([N E F I,N F G Q,P O S T,P D E F,P R S T,P F J K],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F F,k B F Q,k F J L,k J D I,k D A M,k D T A,k B D E,k E F F,k E M G,k B F O,k A S F,k B L R,k D A L,k B F G,k B D D,k K F L,k B A A,k F T R,k F R F,k B F A,k B F F,k D G E,k D L S,k B G A,k J D J,k B R G,k B E E,k B F S,k B R F,k J A T,k K F O,k B R Q,k D A S,k G A E,k F E L,k K F Q,k G O T,k D G Q,k E D G,k E D I,k A F B,k B R O,k K A B,k K A G,k F S M,k F B R,k J K Q,k E B R,k K B M,k F R E,k F S Q,k E O D]),
  ([N A B D,N D G L,P R S T,P O S T,N J K O,P F J K,N F I L,N F G Q],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k J D I,k D A O,k D A S,k E F F,k B L R,k K F K,k G O T,k A O R,k F T R,k J B A,k J D J,k E D G,k E D I,k J T Q,k K A G,k J K O,k F R R,k K B M,k E O D,k F S Q]), ([P M Q R,N D G L,P F K L,P O S T,N K Q S,P K O R,P E F I,P D E F,P R S T],[k A A E,k A A G,k A A I,k A A M,k A A Q,k A K G,k G O Q,k B S K,k F D R,k F O S,k F S Q,k G A A,k E F F,k I E Q,k I E R,k B M L,k A O R,k B I T,k G G F,k B A F,k F S G,k J F L,k E A G,k J T Q,k K B Q,k J K O]),
  ([P F K O,P E F I,P D E F,P R S T,P K O R,N F G Q],[k A A G,k A A I,k A A M,k A A Q,k J E S,k E F F,k F O I,k B I T,k I B M,k F S G,k J F L]), ([N D G L,N F G Q,P O S T,P D E F,P R S T,P F J K],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k K F F,k K F R,k B F Q,k G Q B,k J D I,k D A M,k F T T,k E F F,k E M G,k A K G,k F J F,k B F O,k D A L,k A O R,k B I T,k K G A,k A K E,k D I B,k K F S,k G O Q,k F S B,k D K R,k F S G,k A T T,k D G K,k E A G,k B R G,k A T S,k A E Q,k K A B,k B R F,k B O F,k F B R,k F D F,k J L F,k K F T,k B O E,k G A I,k E R F,k E O D,k F B J,k D K G,k D K I,k D K K,k J B O,k J F J,k E M Q,k E D T,k J T K,k B B O,k E A E,k I D K,k E M A,k K A G,k I O K,k F R R]),
  ([P L Q T,P D G L],[k A A D,k A A I,k A A M,k A A Q,k E F F,k B I T,k F M B,k B I S,k D F M,k F A I]), ([N F G Q,P D E F,P O S T,P F J K,P R S T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K F F,k K F R,k K G B,k B F Q,k F J L,k J D I,k F T T,k A K D,k E F F,k E M G,k F J F,k K G D,k B F O,k E K S,k B I T,k F J S,k K G A,k B D G,k E I G,k K A B,k B E Q,k F I K,k B I S,k F S G,k F O E,k E A G,k E I B,k E G E,k A Q L,k F O I,k J J K,k E A R,k G O F,k F A A,k F E L,k I F A,k F O S,k E O D,k F L R,k E I E,k J B A,k K B F,k E L S,k J Q D,k E M Q,k J B J,k D G G,k D M A,k G A E,k G B F,k G I G,k I K T,k G L E,k E S E]),
  ([P A E F,P G K O,P K O R,P R S T,P F G Q,N A D G,P E F K],[k A A G,k A A O,k G B F,k G F B,k I K T,k F A R]), ([N K O S,N I L M,P O S T,P F J K,P D E F,P R S T,N A D G,N F K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K G E,k E A G,k B F Q,k B L B,k F J L,k D F M,k E K J,k F T T,k B D E,k E F E,k B F O,k B L A,k B D D,k F M B,k F J O,k B I I,k F I K,k E G E,k K G F,k D G E,k D G G,k F J F,k E I E,k J B A,k J B O,k K B F,k E M Q,k E L S,k J T K]),
  ([P D G I,N F K O,P F J K,P D E F,P R S T,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k K G E,k B L B,k A K D,k E F F,k F J A,k I E O,k B L A,k F A A,k F J S,k F M B,k F O S,k E O D,k F L R,k K G G,k K A B,k F L O,k E A S,k J S D,k J S L,k B J E,k B J M]), ([P E F I,N E F K,N F K O,N I L R,N G K O,N D G K,P R S T,P O S T,N I L M,P F J K,P D E F],[k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k D G K,k E A G,k A T G,k K G E,k J B R,k F J F,k E E Q,k E F E,k B D M,k E T E,k F B F,k J T S,k B D G,k E I E,k E I I,k F B J,k J L F,k B T E,k J M F,k J S J,k K B F,k J L I,k D T S,k B R O,k J E B,k J G J,k E D T,k A T Q,k G S T,k E A M,k D F A,k J E F,k I O R,k E M Q]),
  ([N M O R,N D F J,P F G Q,N F G L,N G L O,N G K O,N D G K],[k A A J,k A A K,k D Q K,k E E K,k E M Q,k G T A,k J B J,k D B B,k D K G,k E Q B]), ([N M O S,N J K M,P K L Q,N E F I,N D G K,N I Q R,P M O R,N G K O,P F G Q,N F G M],[k A A A,k A A B,k A A D,k A A J,k A A Q,k E L S,k B L B,k F R B,k D Q J,k E E O,k B K D,k J Q D,k B L A,k J Q B,k D S R,k E D M,k F L D,k G Q Q,k D K D,k D A S,k E Q B])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N J K M,N E F I,P G M Q,P B D G,P F G Q,P K O S,N G Q T,N F G L,N E I K,P O S T,N K L T,N D G K,N I Q R,P M O R,N F G M],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A J,k A A M,k A A Q,k J L S,k E B L,k J A Q,k J T Q,k D Q J,k E F F,k J L E,k J L F,k K A B,k K G L,k B T S,k K A Q,k K B F,k B T Q,k E D E,k E G G,k F K L,k J M B,k D A S,k J Q I,k E Q B,k D S S,k D K D,k F L D]), ([P K O S,N F K O,P F J K,P O S T,P R S T,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B S I,k F R O,k K G E,k K G I,k B F Q,k B L B,k F J L,k J B R,k J T Q,k B D E,k D Q J,k E E Q,k E F F,k B S G,k B D M,k B D O,k E T E,k F I S,k F J A,k I B L,k D F M,k D K R,k B F O,k B L A,k A S F,k B D D,k E F M,k F R J,k B I S,k J L E,k J L F,k J L S,k A E E,k B I I,k B A A,k J J O,k J L M,k J L O,k F I M,k B M L,k K A B,k B K A,k F A R,k D E R,k K A E,k B J G,k F A B,k F J O,k F L K,k I I T,k F K B,k J L G,k F I O,k K G K,k K G J,k K G M,k B Q D,k J A T,k J G A,k K A K,k K A J,k J M B,k J M A,k J Q I,k J O F,k D S S,k E D T,k F L D,k G S T,k D K D,k D A S,k E Q B]),
  ([N F K O,P D E F,P F J K,P R S T,P O S T],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K G E,k K G I,k K G O,k B F Q,k F J L,k E K J,k B M T,k F T T,k E E O,k E F F,k B D O,k F I S,k F J A,k D F M,k D K R,k E A G,k B F O,k B I S,k J L F,k G O F,k F J O,k G O Q,k F I M,k J J K,k F A E,k K F Q,k E I B,k J Q E,k E G G,k J A S,k D T R,k K B F,k J B J,k E L I,k E M Q,k J T K]), ([P E I K,N B Q R,P G L R,N D G K,P B E I,P D E I],[k A A A,k A A B,k G G S,k B L B,k G M E,k B L A,k G O S]),
  ([P B D G,N D Q R,P I O R,P J M O,N E F I,P F G Q,P O S T,N K L Q,N J K O,N G I K,P E J K,P G L R,N B Q R],[k A A A,k A A B,k A A D,k A A J,k A A Q,k B O R,k G M E,k D Q J,k J A M,k G O T,k K F K,k D J R,k E Q B,k I O Q,k D K D,k I K B]), ([N E F I,N D G K,P J M O,P F G Q,P O S T,N K L Q,N J K O,N K R S,N K O S,N F G L,P F K O,N E I J,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A O,k A A Q,k D S I,k E D G,k J A Q,k F R A,k D J O,k E M G,k D M S,k D G E,k D L S,k J E E,k G E F,k G F B,k E S G,k E T D,k F A R,k D D I,k I K G,k K G R,k A M O,k E B O,k E B Q,k J J K,k B M A,k K G S,k A G K,k D K R,k D K G,k I K M,k J B E]),
  ([P E F I,P J M O,P R S T,P F G Q,N E F K,P K O R,P E J K,P K M O,N L R S,N K O S,P D E F],[k A A G,k A A I,k A A M,k A A O,k A A Q,k A S R,k A T B,k F R A,k F J F,k E T E,k E F F,k E B O,k E I I,k J B O,k J J K,k A T K,k D G G,k A T J,k G F B,k D F A,k F A R,k G O G,k I K K]), ([N M O R,P F G Q,P O S T,N J K O,P F K O,N E I J,P R S T,P D E F],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D J O,k E M G,k E M Q,k E O M,k B M S,k F J A,k B D E,k B D O,k D Q J,k F J Q,k B D D,k B I S,k B J J,k A S I,k F I M,k F I R,k J D S,k J E E,k B E A,k J L T,k J M F,k J L S,k E D G,k K I A,k D G E,k D L S,k G E F,k G F B,k E S G,k E T D,k F A R,k D D I,k I K T,k K G R,k K G T,k E B Q,k F G K,k F K L,k B M A,k D D L,k D A S,k I O Q,k E Q B,k I K B,k D K D]),
  ([N J K M,P D F I,N D Q R,N E F I,N L R S,P I K R,N K M O,N M R S],[k A A I,k E L S,k E M B,k D T A,k B L T,k I J T,k I K A,k J Q R,k D T D]), ([P D F I,N D Q R,P O S T,N G Q T,P E J K,N E F I,P F J K,N F G L,N L R S,P I K R,N K M O,N M R S,P I O R],[k A A E,k K I D,k I K B,k E O F,k I M T,k J A T,k D T F,k I K A,k J M A,k J R L]),
  ([N D F I,N F I K,P E J K,P F G Q],[k A A D,k A A J,k A A Q,k D K E,k G O E,k D Q J,k D A S,k E Q B]), ([N E F I,P D F I,P F G Q,P O S T,N G Q T,P E J K,P R S T,P F J K,N F G L,N L R S,P I K R,N K M O,N M R S,P I O R],[k A A A,k A A B,k A A G,k A A O,k K I E,k F L B,k F A R,k D G E,k G F B]),
  ([N E I K,P D E F,P F J K,P O S T,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K F F,k K G E,k K G Q,k B A R,k E B K,k B M S,k A K D,k E F F,k E M G,k A S L,k B D M,k B D O,k F I S,k F J A,k I E O,k K I B,k B I I,k F J S,k F J R,k F R J,k B I S,k B J J,k J L F,k F O S,k F I K,k F I M,k F I R,k E O D,k J D S,k J E E,k B E A,k B K E,k J L T,k J M F,k J L S,k F I O,k E B Q,k E B O,k E D G,k J E J,k B M A,k J G G,k J J K,k J M I,k K I F,k E A R,k E O F,k J Q D,k J J L,k K I G,k F J F,k E I E,k J B A,k K B F,k E L S]), ([P D E F,P F J K,P R S T,P O S T],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K F F,k K G E,k K G Q,k K I I,k F J L,k B M S,k B D E,k E M G,k B D O,k E T E,k A S F,k B D D,k F J Q,k B I S,k B J J,k B A A,k A S R,k F I M,k F I R,k D E R,k D G E,k D L S,k J E E,k B E A,k G E F,k G F B,k E S G,k E T D,k F A R,k D D I,k I K T,k K G R]),
  ([P D G K,N D Q R,P O S T,N F G K,P K O R,N K L Q],[k I K T,k E G A,k E G E,k A Q F,k K A B,k K G D]), ([N K O S,N D G K,P F J K,P E F J,P A B D,N E Q R,N J K O,N F G K],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k D R M,k D Q E,k I M Q,k I M S,k E M G,k E F F,k G I Q,k F Q R,k I T T,k A K S,k J J A,k D J M,k E Q O,k F J S,k D K R,k I M O,k A O K])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P L Q T,P E G L],[k A A I,k A A J,k A A M,k A A Q,k K G D,k E F F,k A K S,k F Q I,k A K T,k D J K]), ([P K O R,N D G K,P F J K,P E F J,P A B D,N K O S,P R S T],[k A A B,k A A G,k A A J,k A A M,k A A O,k F Q E,k D R M,k I M S,k D Q E,k F O T,k B B F,k G I Q,k K I L,k B B E,k F L A,k A L R]),
  ([P J K O,P F J K,P R S T,P E F J,P D F I],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k F Q F,k I R E,k I M Q,k J B M,k E L M,k D I A,k B S D,k I B F,k J B S,k F L A,k B I S,k I T I,k J A B,k D Q F,k J B I,k G I Q,k G F G,k I J Q,k F A R]), ([N A D Q,P K O R,N E Q R,N K O S,P E G L,P D E Q],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A Q,k A D L,k B L B,k D I A,k E F F,k B L A,k B I T,k B L Q,k B I S,k B I J,k G F D,k G F F,k D G L,k E G E,k F J S,k I T T,k D E O]),
  ([P F J K,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K E R,k K I J,k B L B,k B M T,k F T T,k B D E,k D I A,k D M S,k D Q J,k E E O,k E F F,k K B K,k A G D,k D A O,k D J E,k D J F,k B L A,k B D D,k F Q D,k I M Q,k I M S,k B I I,k D K D,k K I M,k B B F,k K I Q,k K A B,k B B E,k E M E,k E M G,k D Q E,k K I O,k G I Q,k E Q L,k A L R,k D K R,k F L A,k F A A,k I F A,k I T L,k K I R,k A D M,k F O S,k F A R,k E O D,k K I K,k B D F,k G G M,k G J E,k F L E,k J G L,k I J M,k E R S,k E R T,k J Q E,k B M E,k J A L,k G S F,k E F J,k D F I,k I A E,k I K M,k K B F,k E K T,k J T K,k E L Q,k E M Q,k I A J,k I A I,k E F I,k E J M,k J R O]), ([P K O R,P D G K,N D Q R,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A J,k A A K,k A A M,k A A Q,k I K T,k K I S,k B L B,k B D E,k D Q J,k E E Q,k E F F,k B E J,k B L A,k B D R,k A M B,k B I I,k E G E,k K I K,k I K G,k A Q F,k I K R,k F T E,k B R A,k F A B,k F E M,k F M S,k B E T,k B G E,k K A E,k D T I,k E F M,k D F M,k E I L,k E J O,k A Q B,k F M O,k F Q K,k F L O,k F L R,k F M E,k I K M,k D F O,k G A M,k G G J,k D J L,k E F A,k J O F,k D G K,k A D K,k F J S,k J Q Q,k K B G,k F O F,k J R B,k I K L,k E B A,k I O A,k I O B,k B M J,k E K G,k K B F,k I L M,k E J I,k I Q E,k J J F,k D F A,k E K K,k F K L,k I Q D,k D M I,k D D E,k G A K]),
  ([P D G I,N G M O,N E Q R,N L Q T,P R S T,P O S T,P J K R,P J K O,P I O R,N D Q R],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A Q,k I K M,k E F F,k B D L,k E F J,k I F A,k B E I,k F O S,k E O D,k F L R,k J M Q,k K B F,k B O I,k E G L,k J G M,k B D I]), ([N D G I,P E F J,P D G L],[k A A D,k A A J,k A A M,k A O M,k D K R,k G O B,k I A M,k D A O,k B I S,k E Q O]),
  ([N K M O,P G M O,P D G K,N D Q R,N F G K],[k A A K,k E G B,k E O M,k A Q G,k I L D]), ([P I O R,P E F J,N D Q R,N E Q R,P D G K,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A Q,k K E R,k K I S,k K I T,k J M R,k B D E,k E F F,k D S Q,k E I S,k E K J,k K A M,k B D R,k A S B,k E J D,k A Q E,k J A E,k K G D,k K J B,k D J O,k F A A,k I K M,k K J A,k I J I,k K J D,k J B F,k J M S,k E F L,k I K O,k I R B,k G A M,k D J L,k D G J,k F J S,k I Q B]),
  ([P E F J,P D G K,N E Q R,N D Q R,P R S T,P O S T],[k A A A,k A A B,k A A I,k A A K,k A A Q,k K E R,k K I S,k K I T,k K J E,k J M R,k B E J,k D S Q,k K A M,k J R D,k A S B,k E I D,k E J E,k A Q E,k J R M,k K J B,k E F D,k I K J]), ([P D G K,N D Q R,N E Q R,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k K I S,k K I T,k K J F,k J M R,k D S Q,k E I S,k E L A,k D T G,k D T J,k D T K,k I M M,k A S B,k B K B,k J M S,k J Q J,k J R D,k A Q E,k K J D,k K G D,k K J A,k D F M,k D K R,k G B K,k G K R,k E T A]),
  ([N G L M,N L Q T,P O S T,N G M O,N F G L],[k B E D,k E G G,k E G L,k K B F]), ([P E J O,P D G M,P I L M,P E K O,N D I J,P B D G,P R S T,P L O S,P O S T,P D E J,N D G L],[k A A E,k A A G,k A A I,k G T B,k G T K,k J L A,k E R A,k D B M,k K E A,k F F F,k F I J,k E O D]),
  ([P D G M,N B Q R,N D I J,P R S T,P B D G,N F G M,P G J O,P O S T,N L Q T,N E F J,N D G L,P I L M],[k A A A,k A A D,k A A E,k A A I,k A A J,k A A K,k A A Q,k G M F,k K I S,k B M I,k E E Q,k E G O,k A T I,k D T I,k D T K,k E F G,k B L J,k A T F,k J Q J,k F S F,k D T M,k D J Q,k J O R,k E E J,k K J J,k E D T,k J E I,k D T S,k J K T,k J T B,k E R A,k J D D,k D A T,k D B M,k B K Q,k G T L,k E O D,k F F F]), ([P D I L,P L M Q,P J O R,P G J O,P O S T,P R S T,P A B D,P B D G,P I L M,N D G M,N D Q R],[k A A D,k A A E,k E Q K,k F A M,k I D Q,k I L K,k A O G,k E R F,k E O F,k A E G,k J L Q,k J M I,k D G B,k I G B])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P J O S,P L M Q,P D E J,N L M O,P D J L,P A B D,P B D I,N L Q T,P O S T],[k A A D,k A A Q,k J T B,k E E Q,k J S J,k E R M,k I E F,k I E L,k E D L]), ([P L M Q,P J O R,P R S T,P A B D,N D Q R,N E F J,N L M O,N L Q T,P O S T,P G J O,P B D G,N D G M],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k K I S,k B M J,k B M M,k E E Q,k E F F,k A T I,k D T I,k E F G,k B L J,k B I T,k A T F,k J M Q,k F S G,k D J Q,k F D D,k K J L,k G A Q,k D L D,k D L I,k E R K,k K J M,k D L K,k I G M,k I G T,k F S F,k G F L,k E O F,k F D O,k J J L]),
  ([N D G M,N F G M,P R S T,N D Q R,N E F J,N L M O,N L Q T,P O S T,P G J O,P B D G,N G M O],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K I S,k E E R,k E F F,k A T I,k D T I,k F T O,k B I T,k A T F,k D T T,k F S G,k D J Q,k J Q A,k G T E,k E E J,k E D T,k G T F,k D A T,k K J O,k E O D,k F D R,k F S Q,k G G F,k J D A,k K B R,k D Q Q]), ([N F G M,P G J O,N D I J,P A D G,P A D Q,P B D G,P R S T,P O S T,N L Q T,N E F J,N L M O,N G M O],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k K I S,k F A R,k B M J,k E F F,k D T I,k K J Q,k E F G,k B I T,k J M Q,k F S G,k B I L,k J Q A,k K F Q,k E E J,k K J K,k E T D,k A B L,k G E D,k K E A,k E G M,k F I J]),
  ([P G I O,N L M O,P R S T,N D I J,P B D G,P O S T,P A D G,P A D Q,N L Q T,N E F J,N G M O],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k K I S,k B J F,k B I G,k A T I,k D G F,k D L T,k D T I,k D T K,k K J R,k A T F,k J M Q,k J Q J,k J R D,k F B A,k F B D,k G D M,k D J Q,k B I L,k J J B,k J K T,k J L A,k J L B,k K F Q,k E T B,k D T S,k G T B,k G L T,k E D T,k J E Q]), ([P D G M,P J O R,N E F J,P O S T,P A B D,P R S T,P B D G],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K I S,k A I E,k E Q S,k E R A,k D J E,k E E Q,k E F F,k D T J,k J L B,k B I T,k B J G,k J O J,k E S D,k I E O,k J E Q,k D T S,k J R T,k J S F,k B J E,k B J I]),
  ([N L M O,N L Q T,P R S T,P O S T,N E F J,N G M O,N D G I,P A D Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k K I S,k A O I,k D F M,k D K R,k D R G,k F A R,k D R K,k D J E,k A T I,k D G F,k D T I,k A O G,k B L J,k B I T,k A T F,k J M Q,k K J S,k D T M,k F S G,k D J Q,k J Q A,k G S O,k E E J,k E D T,k G S Q,k D A T,k G G Q,k A B B,k K J T,k E S L,k G R O,k A J L,k K J Q,k D O R,k J R T,k J S J,k J T B,k B J E,k J D D,k B J M,k F S Q,k E R F,k F B F,k E O D,k I B T,k J D L,k E D L]), ([N L Q T,N G M O,P R S T,P O S T,N E F J,N D G I,P A D Q],[k A A G,k A A J,k A A K,k A A O,k K K A,k F A R,k D J E,k E L E,k K B F,k I L Q,k E G L,k G S A]),
  ([N D G M,P L Q T,N E F J,P R S T,P B D G,P O S T,N G M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K G D,k K I M,k K I S,k D R T,k B O F,k E E O,k E E R,k E F F,k I M R,k A T I,k D G F,k D T I,k B O E,k F T K,k F T O,k B I T,k F D F,k J L F,k D J O,k A T F,k D T O,k D T T,k F S G,k F K G,k D J Q,k J Q A,k G T E,k E E J,k E D T,k G T F,k D A T,k E R F,k K E F,k D Q Q,k D T A,k G A I,k K B R,k F B J,k D K F,k F S Q,k J F J,k G R B,k I D I,k E O D,k D T S,k F S M,k J T F,k E B R,k F R R]), ([N G M O,N E F J,P R S T,P O S T,N D G I,P A D Q],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k K I S,k K K B,k A O I,k D K R,k D R K,k D T I,k A O G,k K K D,k B I T,k J K Q,k F S G,k E R A,k J Q A,k D A T,k D B M,k E E J,k F F I,k G T L]),
  ([N A B D,P L Q T,P E K O,N D I J],[k A A I,k A A J,k A A M,k D B M,k D A T,k F F I,k G T L]), ([P D I L,P B E J,P E J M,P M O R,N D Q R,P L Q T,P A B D,P J K O,P L M Q,N D G Q],[k A A M,k K E F,k A Q Q,k I D Q,k A R J,k E I E,k A R I,k I I O,k E S A,k G J R]),
  ([P L Q T,N E F J,P O S T,N D Q R,N M Q R,P F J M,N F J K,P B D G,P E K O,N D I J],[k A A A,k A A E,k A A I,k A A J,k A A K,k A A M,k A A Q,k A T I,k B G B,k D L T,k D T I,k K K F,k E O D,k E F F,k A T F,k J M S,k K E F,k F D F,k J L F,k D J Q,k E O M,k D Q Q,k D T A,k E R F,k G A I,k G A J,k D K F,k D D K,k I D I,k E D Q,k K K G,k G R I,k G T O,k F R R,k D T S,k J T F]), ([N D I L,P A B D,P O S T,P R S T,P G J O,N D Q R,N E F J,P L M Q,N L Q T,P B D G,N D G M],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K I S,k E E O,k E F F,k A T I,k D T G,k B I T,k A T F,k J M S,k F S G,k D J Q,k E O M,k G T K,k J Q B,k E D T,k K J O,k B M K,k K B F,k G R I,k E D M]),
  ([N M O S,P D I L,P R S T,N E J K,P M O R,N B D I,N D G I,N D Q R,N E M O,P J K S],[k A A A,k A A D,k A A G,k A A J,k A A M,k D M R,k J Q S,k D R F,k D J Q,k A R J,k I L L,k F O M,k J Q B,k E D M,k G J O,k G Q L,k D D K,k J J M,k G D B,k F D O,k G F Q]), ([P A B D,N E F J,P R S T,N D G I,P O S T,P A D Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k K I S,k A B L,k K K E,k A O I,k D K R,k D R F,k F A R,k D R K,k B M S,k A T I,k D T G,k D T I,k D T J,k D T K,k E T D,k A O G,k E Q R,k B I T,k A T F,k J M S,k G O A,k B J J,k F S G,k D J Q,k E O M,k B K M,k J Q A,k J Q B,k F S Q,k E E J,k B J S,k D T O,k E O D,k K K I,k K K J,k E R J,k A I G,k D L J,k A L M,k I J R,k K K K,k J M G,k K B F,k E R F,k J M Q,k I D Q])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N E F J,N D G I,P R S T,P O S T,P A D Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k K I S,k K K E,k K K L,k A O I,k F A R,k D R K,k B M S,k D T G,k D T I,k D T K,k D A T,k D B B,k A O G,k B I T,k J M S,k D B M,k B J J,k F S G,k E O M,k B K M,k J Q A,k I J R,k F S Q,k E E J,k E O D,k B B S,k G T L,k K K F,k G Q M,k F F F,k G L G,k J M Q,k F I G,k K B F,k J J M,k J Q S]), ([P M O R,P L M O,P R S T,P D E I,P E F J,N E G L,N I L M,N M O S],[k A A D,k A A G,k A A M,k A A Q,k E E O,k E F E,k B I T,k F S G,k J Q B,k E J I,k I O E,k I O I,k J J T,k I B Q,k F O I]),
  ([N M O R,N E L O,N I Q R,N F J K,P O S T,P A B D,P B D G,P D E I,P E F J,N O R T,P E F M,N E G L,N E G K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A Q,k A B F,k D A J,k E K L,k E M R,k E O O,k D K A,k B M T,k E E O,k A B E,k I Q G,k I Q I,k I Q M,k I R F,k J M S,k E S Q,k A L F,k I B Q,k E I R,k G J L,k E R J,k A E E,k E R F,k A I G,k F A R,k J L S,k J M E,k D L E,k E I T,k J Q K,k I L O,k E J M,k K A L]), ([P L M O,N L Q T,P D E I,P E F J,N E G L,P M O R,N I L M,P R S T,P O S T],[k K K O,k K B F]),
  ([N G Q T,N I L M,P O S T,N F G L,P D E I,P E F J,N E G L,P M O R,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k K I S,k J M R,k E E Q,k E F E,k B I T,k J L F,k F S G,k K K R,k B Q R,k E B F,k J M Q,k E I O,k B G I,k E I T,k J O T,k E J O,k K A J,k J O F,k J M A]), ([N I L M,P M O R,N D G L,N B D J,P O S T,P D E I,P E F J,N E G L,P R S T,P E F K,P A B D,P B D G,N F G L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k K I S,k K K S,k F T T,k E F E,k E R F,k B I T,k I B Q,k F S G,k E B R,k I Q L,k K K O,k K K R,k E K J,k F S M,k F S R,k J Q A,k J T K,k D L F,k E I O,k G R E]),
  ([P L Q T,P I L M,P R S T,P D I L,P A B D,P B D G],[k A A E,k A A G,k A A I,k A A M,k A A Q,k E F F,k J K Q,k J L F,k E R A,k E R F,k I B A,k I D Q,k F S Q,k E O D]), ([N D G Q,N L Q T,N I Q R,N F J K,P O S T,P E F K,P F K L,P D E Q,P D E I],[k A A A,k A A I,k A A K,k A A M,k A L B,k I B Q,k I R M,k I Q L,k K A B,k E K J,k E I T,k J Q A]),
  ([P D I L,P E F K,P D E I,P O S T,P R S T,P A B D,P B D G,P D E Q,N D G L,P E F J,N F G L,P E F M,N B I J,N D Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A L E,k K E R,k K I S,k A O Q,k E L M,k A R J,k E R J,k A K S,k B I F,k I J Q,k F O M,k A I G,k B J O,k B A K,k K K Q,k K K T,k A R D,k B M K,k I L K,k K L A,k E J R,k E O F,k K L B,k F O L,k E R F,k G G A,k J L E,k F D R,k J T Q,k E O D,k E I T,k F K E,k J O R,k I Q L,k E K J]), ([P I L M,P K L Q,P D F K,P A B D,P B D G,P L M T],[k A A E,k A A I,k A A Q,k B M K,k E F F,k E J R,k J L E,k I D J,k E R F]),
  ([N L Q T,P D E I,P E F J,N E G L,P M O R,P R S T,P O S T,N D I L,P D F K,P A B D,P B D G,P K O S],[k A A E,k K A B,k J T Q,k K L E,k D S F,k K K R]), ([N D G I,P A D Q,P R S T,N E Q R,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k K E R,k K I S,k K K M,k B L B,k D F M,k D K R,k F A R,k D R K,k D K B,k E L M,k F T T,k G O B,k K J B,k B L A,k A G F,k B I T,k A G D,k D A O,k D J F,k D J G,k D J I,k B I I,k B L Q,k G O D,k F S G,k A B B,k I T M,k G O R,k F T R,k B A A,k E S M,k D K M,k E J B,k D J O,k A J O,k A M E,k A J M,k K L D,k G T J,k B B B,k D K A,k A K S,k A L F,k K K Q,k I Q L,k D K K,k E K J,k J Q A,k D O O,k E I T,k K L F,k F D F,k F S I,k J K Q,k J L F,k G A Q,k J T K,k K B O,k E R F,k D L F,k E I O,k F S Q,k I D T,k K B S,k K A G]),
  ([N L M O,P I K O,P R S T,P D G I,N D Q R,N F J K],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A Q,k B M J,k E F F,k E F G,k F M B,k I F A,k I K L,k F O S,k E O D,k F L R,k J M Q,k E I S,k E I T,k J O G,k J R B,k K B G]), ([N D G M,P B F M,N A D G,N F J K,P F J M,N B D G],[k G D A,k G J M,k D D R]),
  ([N I O R,P I K S,N F J K,N O R T],[k A A A,k A A K,k J R M,k J R D,k E J E]), ([P M O R,N D Q R,N M O S,N A D G,N F J K,N B D G,N B D J,P G M O,N I Q R],[k A A D,k A A Q,k I L D,k D I A,k E E O,k A D M,k J Q B,k D F E,k D L J,k E J I,k A M S,k K L J,k I K I,k D O I])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P A D Q,N E Q R,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K E R,k K I S,k K L G,k F A R,k E L M,k E F F,k A L T,k K J G,k A O R,k B I T,k F A A,k F E L,k F M B,k A O J,k A O K,k A O O,k F M L,k D F Q,k D B K,k G G T,k A R A,k E F A,k E F D,k E R J,k K L I,k K L K,k A I G,k B S M,k K B F,k I K B,k I K M,k K B G,k E F J,k B O I,k B O J,k B F I,k B D I,k E G L,k K L L,k E K K,k E M Q,k E O M,k J B E,k J B F,k J M S,k E J L,k E K G,k B J Q,k D L E,k D T G,k I T S,k I K Q,k G G K,k D J M,k D M D,k A D K,k F J S,k I Q B,k I Q D,k I Q E,k E K J,k D D E,k D F A,k I L O,k G A K,k E I T,k D M I,k K A B,k F K L]), ([N D Q R,N B D G,P F M O,P R S T,P K M O,P O S T,P D E I,N E Q R],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A Q,k K I S,k K J G,k K L M,k D K R,k J M S,k D K B,k B D E,k E F F,k D B K,k D L A,k A O K,k B G B,k D T G,k E I Q,k E I R,k A D L,k E F L,k F A A,k F M B,k G F J,k F S J,k E E T,k B F T,k I T S,k A Q D,k G A Q,k G B A,k E J I,k J R F,k D E O,k G G J,k D L E,k D G J,k I K M,k F J S,k I Q B,k I Q D,k I Q E,k E K J,k D D E,k D F A,k I L O,k G A K,k E I T,k D M I,k K A B,k F K L]),
  ([N B D G,P J M O,P F M O,P O S T,P R S T,P K M O,P D E I,N E Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K I S,k K L M,k K L O,k B L B,k D K R,k J M S,k D K B,k B D E,k E F F,k F F S,k B L A,k B G B,k D I D,k D O A,k D T G,k A D L,k B D D,k E F L,k A O R,k B I T,k F A A,k F M B,k G F J,k I D O,k G L E,k B F T,k A F F,k B I S,k G A S,k F O I,k D E D,k G G L,k G F I,k D E A,k G E Q,k E I G,k F O E,k G K Q,k E K J,k J J R,k E I T,k K A B,k F L O,k F M O,k F Q K,k D I L,k D E M,k B M D,k F J S,k F M K,k I Q D,k I Q E,k D D E,k D F A,k G A K,k F K L,k D M I]), ([N M O R,N E Q R,P R S T,P O S T],[k A A A,k A A D,k A A I,k A A J,k A A K,k A A M,k A A Q,k K E R,k K I S,k K L M,k D K B,k E K K,k E M Q,k E O M,k E E O,k E F F,k K B J,k A D L,k J M S,k B G B,k D T G,k E J L,k J A F,k D E R,k K L Q,k F E L,k D F M,k G O B,k A E E,k D E K,k I B Q,k I Q M]),
  ([P F M O,N E I L,P O S T,P R S T,N D G Q,N E Q R],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K E R,k K I S,k K L M,k K L R,k I Q M,k D K B,k D A D,k F T T,k I Q K,k D Q J,k E E O,k E F F,k K B K,k D J I,k A D L,k J F R,k B E I,k E G Q,k B I T,k I D O,k B T G,k I B L,k B K M,k F S G,k G O B,k I D M,k F S Q,k J F M,k J Q B,k A T I,k D T G,k D T I,k E O D,k I B M,k D T O,k A T F,k F S T,k J Q A,k D T A,k A O A,k D E T,k E E J,k J D G,k D F E,k D K F,k B B T,k E B R,k G E S,k J D O,k G Q I,k G Q J,k E D M,k D A T,k J I K,k E Q E]), ([P L Q T,P M O S,P B D G,P R S T,P O S T,N A G I,P F J M,N E F J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k K G D,k K I M,k K E R,k K I S,k D A M,k D I O,k B O F,k G Q D,k I M R,k D T I,k B T F,k D A F,k A O R,k B I T,k J K Q,k D J O,k B O G,k J K K,k D F M,k K K M,k F S G,k F K G,k A E E,k J Q A,k E E J,k K K F,k E R A,k K E F,k K K D,k D Q Q,k B K M,k G A I,k F S Q,k D K F,k E O D,k K K I,k G R B,k A R O,k F S M,k E R O,k E B R,k D L D,k I D Q]),
  ([P D Q R,P I L M,P R S T,P B D G,N D G Q],[k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k F A R,k F F S,k I L R,k E F F,k B K R,k B I T,k F E K,k F F A,k F S G,k A O I,k A Q R,k A R O,k A O G,k J L B,k A R Q,k A E J,k A I M,k D F S,k D B M,k I D Q,k E R A,k E O D,k I B A,k F S Q]), ([N G M Q,N B Q R,P B D G,N F G M,P R S T,P O S T,N L Q T,N E F J,N D G L,P I L M,N A G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k E G M,k K E R,k K I S,k G Q D,k A F K,k D I I,k D I J,k J D A,k G A A,k K B K,k D T I,k B L J,k F T O,k D Q Q,k J O B,k D T M,k D T T,k E E I,k J D D,k K B R,k J T B,k K J K,k D I T]),
  ([P A B D,N L Q T,N L M O,P O S T,P R S T,N E F J,P B D G,N A D Q,N F G M],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k K I S,k G E J,k E E Q,k E F F,k A T I,k D T I,k B L J,k B I T,k G F J,k A T F,k J M Q,k B I S,k A F K,k G A Q,k D J Q,k K M A,k A Q L,k D L I,k G G G,k A I R,k K M B,k A Q O,k F S Q,k E O D,k I D Q,k D L D,k K K J,k K J M,k D I T]), ([N E F M,P B D G,P O S T,P R S T,N A D Q,N J M O,N F M O],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K I S,k D Q I,k E A M,k A S J,k E E Q,k E F F,k I O S,k B I T,k F E L,k G F J,k D J O,k F S G,k A O I,k D F M,k G O B,k A O G,k A E E,k D T I,k D T O,k I B Q,k J Q A,k K L T,k E E J,k K B F,k E B R,k K M D,k D A T,k D B M,k K E A,k G T L,k F I J,k F F F,k E O D]),
  ([N A B D,P I L M,N D G Q,P R S T,P E K O,N D I J],[k A A E,k A A G,k A A I,k A A J,k D B M,k K E A,k D A T,k F I J,k G T L,k E O D,k F F F]), ([P I L M,N L Q T,P R S T,P O S T,P B D G,N A D Q,P E F M,P D E Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K I S,k A D L,k B M I,k B M K,k A G F,k B M S,k E F F,k E F G,k E J R,k B I T,k F E K,k B I L,k F S G,k A O I,k D F M,k G O D,k K F Q,k A O G,k A E E,k B A A,k D E R,k I B Q,k I B S,k K L B,k E D A,k B B G,k A T F,k D E J,k D F B,k D E T,k G O B,k A K L,k D T I,k J Q A,k E E J,k K M F,k K M D,k A M F,k K J J,k K J T,k E D T]),
  ([N L Q T,P E F M,N A D Q,P O S T,P M O R,P R S T,P B D G,P D E Q],[k A A D,k A A G,k A A I,k A A J,k A A M,k A A Q,k K E R,k K I S,k A D L,k K M G,k A G E,k A G F,k E F F,k K B K,k B M L,k B I T,k F E L,k F G G,k B T G,k B I S,k D F M,k G O D,k D G L,k A E E,k B A A,k G F D,k D E R,k I B Q,k I B R,k E B R,k K B F,k K K R,k E D B,k D E I,k D G F,k I D R,k G R G,k G D D,k G F A]), ([N E F J,N D L M,P E F M,N A D Q,N I L M,N F J K],[k A A M,k D G F,k G D E,k G D G,k A E M,k A F S,k A F R]),
  ([N I L M,P B D G,P O S T,P R S T,P M O R,P E F M,N A D Q],[k A A D,k A A G,k A A J,k A A M,k A A Q,k K E R,k K I S,k A G E,k A G F,k D I A,k E F E,k K B K,k B I T,k F E L,k F G G,k G F J,k B T G,k B I S,k D F M,k G O D,k D G L,k G F G,k A E E,k G E T,k B A A,k G F D,k D J O,k I B Q,k E B R,k I E D,k K M J,k G O B,k D A O,k D J F,k G A Q,k K K T]), ([N D E F,P J K M,P R S T,P O S T,N A D Q,P L Q T,P I L M,P B D G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K I S,k K G D,k K I M,k F S R,k D A O,k D J F,k E E R,k E F F,k I M R,k B L R,k G E J,k K L A,k F T O,k A O R,k B I T,k F D F,k J K Q,k D J O,k F T R,k D F S,k F S G,k G A Q,k F K G,k E J B,k A E J,k D L L,k I Q L,k A E K,k A R T,k E K J,k A E L,k I I A,k J Q A,k D G D,k D F T,k K B O,k I D T,k F S Q,k K A G,k K B S])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P B D G,N E Q R,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k K I S,k K L M,k K L R,k A G F,k D K B,k F T T,k E E O,k E F F,k A D L,k B I T,k F E L,k G F J,k F S G,k D F M,k G O D,k J Q B,k A E E,k B A A,k D E R,k I B Q,k K L S,k K M E,k K M I,k K M K,k F S R,k B M K,k J T K,k E O B,k E I O,k K M L,k G O B,k A T K,k K L T]), ([N E F J,P M O R,N G Q R,N L Q T,P O S T,N A D Q,N I L M,N F J K],[k A A A,k A A M,k A A O,k A A Q,k D G F,k D T I,k D T K,k E F E,k G F B,k J M Q,k G F J,k J F A,k K B F,k E A M,k J Q S,k G D F,k J J M]),
  ([P L M O,N A D Q,P E F J,P M O R,N E Q R,N J M O,P O S T,N L Q T,N G Q R],[k A A D,k A A I,k A A J,k A A M,k A A Q,k K B F,k J J T,k D K B,k D I A,k E F F,k E J I,k A D L,k B I T,k I O E,k B I S,k G F D,k G F G,k D G L,k K J I,k F J S,k J A D,k D E Q]), ([N E Q R,P O S T,P R S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k K I S,k K L M,k K L R,k K M M,k E E O,k E F F,k D K R,k B I T,k G F J,k F M B,k I D O,k I F A,k F M L,k A F K,k F O I,k F O S,k J Q B,k A F J,k E O D,k F L R,k K M O,k K M Q,k E I E,k J M Q,k G F I,k D I E,k A F E]),
  ([P E Q R,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A Q,k F G L,k F L A,k F T T,k E F F,k B D A,k B I T,k I B G,k B D B,k F S G,k D K R,k A J J,k B B J,k A G E,k B B K,k A J G,k A L K,k I M R,k D J O]), ([P J K R,P E F K,N E I L,N K M Q,P R S T,P J K Q,N D G I,N A D Q,P D J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k I A O,k G O J,k D F M,k I Q L,k F S G,k G F J,k A E E,k E K J,k I G R,k I G F,k J Q A,k A E J,k J L B,k D F S,k K B O,k F S Q,k E K F,k E O D,k I O J,k I D Q]),
  ([P E F J,N D G I,P R S T,N E I L,N A D Q,N E G L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k B L B,k I M Q,k D F M,k G O B,k D R K,k F T T,k B L A,k A E E,k D A O,k D J F,k D J I,k B I T,k G F J,k B L Q,k I Q L,k I Q M,k F S G,k G A Q,k F T R,k E K J,k E K K,k E J B,k J Q A,k D L F,k I D S,k J T K,k E I O,k I D T,k K M T,k E J D,k K A D,k K A I,k J K Q,k K B S,k K B O,k F S Q]), ([N A B D,N J K M,P L Q T,N D G L,N D I J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k D B M,k F S R,k D A S,k D B B,k E F F,k F F I,k G O T,k F S A,k G T M,k E D E,k E E K,k J T K]),
  ([P K M Q,P K O R,N D G Q,P R S T,N E F K,P D E F,N A G I,P L Q T,N D G L,N D I J,P F J K],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k F R K,k G Q B,k F T T,k I B L,k J D J,k K O B,k K E F,k D Q Q,k D T A,k G A I,k K G A,k D K G,k D K K,k J B O,k I D K,k E M Q,k E A E,k J T K]), ([P A B D,N K M Q,N A D Q,N E F K,P R S T,P L M Q,N D G Q,P K O R,P D E F,P F J K,P J K M,P L Q T],[k A A G,k A A I,k A A M,k A A O,k A A Q,k K E F,k I B L,k E F F,k D Q Q,k D T A,k J B A,k B I T,k F D F,k K G A,k F R R,k I D Q,k F S G,k G A I,k K A I,k D F S,k D K K,k E A J,k A E J,k I G Q]),
  ([N J K O,P L Q T,P R S T,N D G L,N A D Q,N D I J,N D G Q,N M Q R,N E F J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D T I,k F S R,k E O D,k D J E,k E M G,k B O F,k F T T,k E F F,k G Q B,k I B L,k B O E,k E K A,k B I T,k F D F,k G O Q,k F S G,k K O D,k E E F,k E M A,k K O E,k D A S,k D A T,k D B E,k D B M,k G O T,k F F I,k G R J,k F R R,k J D G,k K A I,k D Q Q,k E D J,k F E I,k J F G]), ([P I L M,P D F J,N E F J,N A D Q,N J M Q,P R S T,P L M Q,N D G Q],[k A A G,k A A I,k A A M,k A A Q,k I D Q,k E F F,k D F S,k B I T,k F R R,k A E J,k F S G,k J T G,k I G O,k E A A]),
  ([P L Q T,N M Q R,N D G Q,N E I L,N E F J,N A D Q,P R S T,N D I J],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K G D,k E O D,k E B T,k E E O,k E F F,k K O F,k G A D,k B I T,k F D F,k I Q O,k F S G,k D J Q,k J Q A,k E E J,k K K F,k K E F,k D Q Q,k D T A,k J B M,k G A I,k D L T,k D T G,k D K F,k G A J,k J M S,k D D K,k E O K,k E O M,k J Q B,k D T O,k I D I,k E D Q,k K O G,k E B R,k G R I,k I E D,k A R J,k G J R,k A R I,k E S A]), ([P J K M,N M R S,P A B D,N A G Q,N I Q R,N E F J,N A D Q,N I L M,N D G Q,N E I L,N F I L],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k E B R,k I O K,k D Q O,k D S T,k J B A,k B L E,k J M S,k D J E,k D A D,k E F E,k D L T,k E O M,k I B M,k E O L,k F S A,k G F J,k J Q B,k J F M,k I E D,k G A I,k G A J,k D T O,k K M J,k D K O,k D D K,k J F I,k E A O,k E D R,k I I J,k G J R,k G E K]),
  ([N I L M,N F I L,N D G L,N E F J,P A B D,N A G Q,N A D Q,N D G Q,N E I L,N L Q T,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k D Q O,k D S T,k E I E,k E I F,k D R S,k B L B,k K B I,k D J E,k E F E,k K B G,k J M T,k I B M,k B I R,k G F J,k D T L,k F S G,k G A I,k G A Q,k B F O,k K O J,k G O Q,k D L E,k D T G,k E M B,k I D S,k G Q B,k J F K,k D K G,k E A E,k J B O,k J T K,k E M Q]), ([N F I L,P A B D,N E F J,N L Q T,N A D Q,N D G Q,P L M Q,N D G L,P R S T,N A G Q,N E I L],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A Q,k D R S,k K O K,k B F E,k D Q Q,k D T A,k D J E,k E E R,k E F F,k B M K,k I D Q,k B F D,k I B M,k F T O,k B I R,k F D D,k J I S,k E J R,k D F S,k D T T,k F S G,k G A I,k F S K,k G O Q,k A E J,k B F M,k D K M,k E A I,k B F L,k I D L,k D K Q,k E A K,k A D S,k I B O,k B G O,k B I A,k J T D,k K A D,k E A A,k E A J,k I G O,k I G Q,k D F E,k D F K,k J B M,k J F L,k E M G])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N E J K,P F J K,N D F Q,N F Q R,N B F L,N B D J,N F G Q,P L M O,N M R S,N J R S,N K R S],[k A A A,k A A G,k A A I,k A A J,k A A K,k E D J,k D J Q,k D A D,k I F E,k I F D,k D A E,k D L E,k D M O,k B G A,k J M S,k E O K,k J D M,k J D O,k D L J,k G J S,k I F F,k E D R]), ([P F J K,N B D K,N E I L,N D F Q,N D G L,N I L M,N B F L,N B D J,N F G Q,N F G T,P R S T,N E F K,N L Q T],[k A A B,k A A G,k A A I,k A A J,k A A K,k E B R,k E B S,k D O G,k J D I,k J I L,k K B I,k K B G,k A O F,k K A D,k E A J,k B G J,k J I I,k K O M,k G O L,k I O K,k D J R,k E M B,k I Q Q,k I F I,k E M Q,k D L M,k J T K]),
  ([P A B D,N L Q T,N E I L,N D G L,P R S T,N E F J,N A D Q,P L M Q,N D G Q,N A G Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M S,k K O L,k B L B,k K B I,k E B T,k D J E,k A S G,k D Q J,k E E O,k E E R,k D K B,k A S T,k B F G,k G F I,k I D F,k B E L,k G A D,k I B L,k B D D,k F T O,k A D L,k E A L,k F R J,k B F O,k J D G,k J D L,k A F F,k D F D,k D K D,k G A O,k A T M,k E B R,k E B S,k A A T,k A D R,k A D S,k G E S,k E Q E,k D L G,k D L L,k K B G,k G E O,k A F G,k J I L,k A R R,k A E K,k G B S,k K O O,k A T F,k D I D,k D E T,k J M S,k E O K,k E O M,k J D O,k J Q B,k G Q I,k D G A,k E D R,k I F F]), ([N F J K,N A B D,N E I L,N D G L,N D G Q,P R S T,N D I J,N E F J],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K E E,k D B M,k D T G,k D T I,k D A T,k D B B,k E F F,k K B K,k J M S,k B I T,k E O K,k E O M,k F S G,k I D E,k J Q A,k E E J,k B B S,k G T L,k K M F,k G Q T,k G L G,k E B R,k F I G,k J J T]),
  ([N M Q R,N D G Q,N A D Q,P R S T,N E I L,N D G L,N D I J,N E F J,N A G Q],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O I,k E O D,k D J E,k F T T,k E F F,k K O Q,k I B L,k B I T,k D A S,k D A T,k D B B,k D B M,k K O R,k F S G,k G O T,k J D I,k K A D,k E D J,k J E M,k J F G,k F I G,k I B M,k G L G,k D T A,k D F S,k G T M,k J D G,k A E I,k E E K,k G R J,k G G I,k J T K,k E E F,k D J A,k J D J]), ([N A B D,P F J K,N F G Q,N K L Q,P R S T,N G M Q,N A G I,N D G I,P G J K,N D G L,N B M Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k K I S,k G Q D,k D I O,k D A O,k D A S,k B L R,k K B L,k K E A,k B I T,k G O T,k F T R,k E E I,k B J G,k E D I,k J D K,k B M L,k K B M,k J K O,k J L B,k J T R,k J E M,k E D J]),
  ([N E J K,P F J K,N F G Q,N K L Q,P R S T,P D E F,N G M Q],[k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k B L R,k E F F,k F T R,k B I T,k E D I,k B J G,k J D B,k B M L,k F I Q,k J K O,k J L B,k J T R,k J E M,k E D J]), ([P B D F,P A B D,N G M Q,N A G I],[k A A D,k A A I,k A A M,k A A Q,k G A I,k D Q J,k D Q Q,k E Q A,k J D A]),
  ([P F J K,N E F K,N D G Q,N K L Q,P R S T,P B D G,N G M Q,P D E F,N A G I,N D G L,N B M Q,N F G K],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A T G,k B D Q,k B D S,k D I O,k B L R,k I B L,k A S F,k B D D,k A O R,k B I T,k F T R,k K Q A,k B A A,k K O T,k B J G,k E A I,k D J O,k K Q B,k B M L,k I B Q,k D K D,k I Q O,k I D F,k E M G,k D T A,k K G A,k D K K,k I A T,k E R A,k J K O,k J L B,k J T R,k I G E,k E A J]), ([P B D G,N A D Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K M S,k B L B,k A G E,k A G F,k D A D,k B D E,k D I A,k E E Q,k E E R,k E F F,k D K B,k B L A,k D A E,k B D D,k B L J,k F T O,k B I T,k F E L,k F G G,k G F J,k A D L,k B L Q,k B I S,k A O I,k D F M,k G O D,k D G L,k B I J,k A O G,k A E D,k A E E,k G E T,k B A A,k G F D,k G F F,k D E R,k I B Q,k K O A,k D E I,k D T M,k D T T,k K O S,k B F O,k F I J,k F S Q,k G A A,k G O Q,k J O A,k K Q D,k D T I,k K O R,k J O B,k K Q B,k E E I,k D K D,k D K F,k K B R,k I D G,k E R A,k J K Q,k J L B,k J T D,k I G D,k E A A]),
  ([N E F J,N F G Q,P L M O,N A D Q,N B D L,N G L M,N M R T,P R S T,N E J K,N F J K],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k D A B,k K Q E,k D G F,k D L T,k D T G,k F T T,k E E O,k E F F,k D K R,k G A E,k G I T,k J M S,k B I T,k F A A,k I D O,k E G J,k E O M,k F M L,k G A G,k F O I,k J Q B,k D D K,k D T O,k J E O,k E D R,k G J R,k G K A,k I L Q,k G E Q,k E S E,k D E D,k G L E]), ([P A B E,N J M O,N G Q R,P J M R,N A D Q,P B E G],[k A A D,k A A I,k A A M,k A A Q,k G E L,k E F F,k I S K,k G F J,k D M M,k G A R]),
  ([P B D Q,P A B D,N A D Q],[k A B Q,k A B O]), ([N A B E,N B E I,P A B G,N A G I],[k A A D,k D D I,k A B T,k B A A,k G B B]),
  ([P E I J,N F J K,N L Q T,P R S T],[k A A A,k A A B,k K M S,k F Q M,k J A E,k K A D,k E J D]), ([N D E G,N G L M,N I Q R,N E Q R,N M R S,N B G L,N A G J,N F J K,P J K R,N A D E],[k A A A,k A A D,k A A I,k A A K,k A A Q,k D E L,k D E M,k D M S,k E E O,k E F F,k I T Q,k G A F,k I T O,k D I Q,k D D R,k J M S,k G K B,k E O M,k E J L,k J O O,k I T R,k D I S])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N G L M,N A E J,N G Q R,P A B E,N A D Q,N I Q R,N M R S,P J K R,P E F J,N E Q R,N B G L,N F J K],[k A A A,k A A D,k A A I,k A A J,k A A K,k A A M,k A A Q,k J A E,k D K B,k E E O,k E F F,k E F K,k A F A,k A D L,k G F J,k B I S,k A F I,k K Q L,k F J S,k D G L,k D M F,k G F D,k G E L,k I O E,k I S J,k E J L,k D G O,k K Q G,k J M S,k J Q B,k E O M]), ([P E I L,P J K R,P A B E,P R S T,N A D Q,P E F J,N B G L,N F J K],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k K M S,k K Q E,k B B F,k F Q R,k G F E,k E F F,k J A E,k D K R,k F Q S,k D O T,k A J Q,k A F B,k A S M,k D J O,k A O R,k F M B,k I D O,k I F A,k D E D,k F O I,k F O S,k E O D,k B K E,k F K E,k G E R,k J O E,k K B G,k D Q A,k K Q M,k B K G,k J A A,k F O F,k B A D,k D M F,k G E L,k I R L,k I S I,k E I I]),
  ([P J K R,P A B E,N A D Q,N B G I,P E F J,P R S T,N F J K],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k K Q E,k D E D,k D O J,k D O M,k D K R,k B I T,k G F J,k F M B,k I D O,k I F A,k B I S,k F M L,k G A R,k F O I,k F O S,k G E Q,k E O D,k K Q O,k F L R,k D M G,k E B S,k I O I,k A J D,k G E M,k K B G,k I S T,k E J L,k D M I,k K Q G,k J M S,k J Q B,k E O M]), ([P A B E,N F J K,P R S T,N A D Q,N B G I,P E F J],[k A A B,k A A D,k A A I,k A A J,k A A M,k K M S,k K Q E,k K Q Q,k A J O,k D O M,k D K B,k D K R,k E J D,k D O Q,k G F J,k A D L,k F M B,k G A R,k K A D,k D M K,k F Q K,k I R O,k D E M,k G E L,k F J S,k D M F]),
  ([N F J K,P E F J,N B D Q,N A D Q,P R S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k K Q E,k B E J,k F T T,k E F F,k D K R,k E G T,k B I T,k G F J,k G L E,k F M B,k I F A,k F M L,k D E D,k G G L,k K Q R,k F O S,k D D D,k D D E,k K Q J,k E O D,k G L A,k F L R,k I Q M,k E B S,k I O J,k E K K,k K B G,k E K G,k J O T,k E I O,k J Q D,k J T K,k D I K,k F L O]), ([P E F J,N B D Q,P R S T,N A D Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K M S,k K Q E,k K Q S,k F T T,k B D E,k D I A,k D M S,k D Q J,k E F F,k D K B,k D K R,k F Q D,k I M Q,k I T I,k B D D,k B I T,k G L E,k A D L,k A L S,k F M B,k I E M,k I F A,k E K S,k B I S,k D E D,k K I Q,k K A D,k A E O,k A I Q,k F O S,k G F D,k E M G,k D J B,k G B Q,k G B R,k G J G,k E O D,k D G L,k G B J,k F L R,k F J S,k I T O,k D E O,k G A F,k I T T,k D D Q,k D D S,k G L D,k J B G,k E I F,k E I I,k J B A,k E M Q,k K B G,k F K S,k J T K,k E M B,k D O S,k I T G]),
  ([P A B E,P M O R,N M R S,N G Q R,N A D L,N I L M,P F J K,N J K R,N A D Q,P B E G,N A D G],[k A A B,k A A D,k A A J,k A A M,k A A O,k A A Q,k E L L,k G B M,k G E L,k B O Q,k D F M,k G A G,k B D E,k E F E,k I M Q,k B Q M,k B D D,k F L T,k A J B,k D J E,k D L S,k D M K,k D M L,k F J F,k I R O,k B B L,k J B A,k J T K,k G B O,k E M B,k D M Q,k I S L]), ([P M O R,N J K R,N M R S,P F J K,N I L M,N B D L,N B D Q,N E F J,N A D L,N G Q R,N A D Q,N A D G],[k A A B,k A A D,k A A J,k A A M,k A A O,k A A Q,k B F Q,k D F M,k D J E,k A S F,k E F E,k B F O,k A K D,k B A A,k B I T,k F L T,k F J S,k B I S,k D M F,k F I M,k K R A,k D D B,k D D I,k G J A,k G K S,k G L A,k J D I,k E B R,k J T K,k K F A,k E A E,k E M B,k J E R]),
  ([N A B E,N J K R,N B G L,N L Q T,P R S T,P F J K,P J M O,N B D Q,N E F J],[k A A B,k A A D,k A A I,k A A M,k A A O,k D D B,k A S F,k G K S,k B A A,k J D I,k D D I,k K A D,k G L A,k E D J,k I Q Q,k G J K,k D D L]), ([N J K R,N M R S,P R S T,P F J K,N B D Q,N A D Q,N B D L],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K Q E,k K Q T,k E O F,k F T T,k B D E,k E F F,k D K R,k D J E,k D L Q,k B D D,k B I T,k G L E,k F A A,k F L S,k F M B,k I D O,k A E O,k B I S,k D E D,k F O I,k G E Q,k K R B,k E M Q,k K R D,k G A G,k D L S,k D M A,k F J F,k J B O]),
  ([P F G Q,N E F J,N A D Q,N B D Q],[k A A D,k A A I,k A A J,k A A M,k A A O,k A A Q,k D J E,k A S L,k G K S,k E F F,k A K D,k A S K,k D D B,k F J S,k G E L,k D M F]), ([P F J K,N M R S,P R S T,N B D Q,N A D Q,N B D L],[k A A D,k A A G,k A A I,k A A M,k A A Q,k K Q E,k K Q T,k K R E,k E F F,k D K R,k K R F,k I D O,k J E M,k F O I]),
  ([N A B E,N B D L,N A D Q,P R S T,N B D Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K Q E,k K Q T,k D A D,k D I A,k E E O,k E E Q,k E F F,k D K R,k A S F,k D D B,k K R F,k D A E,k B L J,k B I T,k G L E,k A O R,k F A A,k F M B,k I F A,k B A A,k D T M,k B I S,k F M L,k D E D,k A D M,k F O S,k D D I,k B F O,k G E Q,k E O D,k G L A,k G J A,k F L R,k E B R,k E B S,k K B G,k K R G,k A T F,k D F E,k D T G,k D D K,k J M S,k E O K,k E O M,k F M T,k J Q B,k G K A,k K Q F,k D T O,k E D R,k F L M]), ([P A B D,N A D Q,P R S T],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K Q I,k K Q E,k B D E,k E F F,k K Q T,k D K R,k B D D,k D J E,k F A A,k F M B,k I E M,k I F A,k A I Q,k F O S,k K R I,k E O D,k G A G,k F L R,k D L S,k D L T,k F J F,k K R G,k E I F,k K B G]),
  ([P F J K,N F G K,P D G K,N D Q R,N F I L,N M R S,N A E F,N I L M,P D F J,N E G L],[k A A B,k A A G,k A A I,k A A K,k A A M,k J B A,k F L K,k G Q F,k I M Q,k J A O,k E M B,k F O K,k D G G,k B A K,k I K S,k J B O,k E B E,k E M Q,k J T K]), ([N A D Q,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K Q E,k K R J,k B L B,k B D E,k D Q J,k E E O,k E F F,k D K R,k A B G,k A B M,k D A O,k D A Q,k D B J,k D B K,k G A E,k B L A,k B D D,k B I T,k G F J,k F M B,k I F A,k D E D,k F J S,k A M A,k B I I,k D G E,k B I S,k A D B,k A F K,k F O S,k G L E,k D G L,k F I K,k F J F,k D E F,k E O D,k F F S,k G E I,k B M M,k F G O,k I K K,k F J G,k E I F,k E I I,k K B G,k E I J,k K R K,k I K L,k D G F,k I O A,k E J L,k I K Q,k I L F,k D E E,k D I S,k D B M,k J O O,k A I K,k E O M,k F F Q,k J M S,k D I Q,k F I A,k I I R,k K A D,k E J D])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P B E F,N D G J,P E F J],[k A A D,k A A I,k A A J,k A A M,k A A Q,k G G J,k G G L,k E F F,k E S M,k F E L,k A B F,k G O B,k D A O]), ([N A B D,N D G J,P E F J],[k A A D,k A A I,k A A J,k A A M,k A A Q,k D B J,k D A O,k E F F,k G O B,k F E L]),
  ([P D G I,P J K R,N D Q R,N J K M,N B E F,P F M O,N E G I,P J M O,P I O R],[k A A D,k A A I,k A A J,k A A M,k I K M,k B A B,k E A T,k I Q D,k I Q E,k E B B,k F A A,k D D E,k D J R,k I K O,k I J J,k G A K,k D M I]), ([P J K R,N F I L,P R S T,P G O R,P D E I,P E F J,P J M O,P I O R],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K M S,k K R L,k B D E,k E E O,k E F F,k F A R,k B I T,k I J I,k F S G,k B B B,k J Q B,k D K A,k E K K,k E O M,k J M S,k E F L,k I K O,k I T Q,k K R M,k K R O,k D J L,k F J S,k K R Q,k D K R,k G O B,k K J B,k D J I,k A K S,k I Q M,k I Q I,k I B Q,k I J F,k B K I,k E R F,k E I I,k J M F]),
  ([N D G I,P K R S,P R S T,P D E I,P G O R,P F M O,P E F J],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A K O,k K J B,k B L B,k A O I,k D K R,k G O B,k B S D,k B L A,k K R O,k D J I,k G O S,k I Q D,k I Q M,k I Q J,k B J K,k I B Q,k B M F,k E R F,k B M G,k J L L]), ([P K R S,P J M O,P E F J,P R S T,P I O R,P D E I,P G O R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K R L,k F T G,k B S D,k B D E,k E E O,k E F F,k F A R,k B S E,k E F O,k B I T,k B Q E,k F S G,k B O R,k J Q B,k E K K,k K R S,k F A A,k F E L,k F M B,k I K M,k K A D,k F M O,k F Q K,k G G J,k D J L,k A D K,k F J S,k I Q D,k I Q E,k D D E,k D F A,k G A K,k F K L,k D M I]),
  ([P J M O,N M R S,P E F J,N F J K,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K E E,k K M S,k K R L,k B E J,k B D E,k E E O,k E F F,k K M R,k F A R,k B E K,k B I T,k F S G,k J Q B,k B T O,k E K K,k E O M,k B T R,k J M S,k B G B,k D Q R,k E F L,k E J L,k E J M,k A M I,k I L F,k J A F,k J R E,k D J O,k I K B,k B D J,k E G R,k K R T,k E J D,k I K O,k I T Q,k K R R,k K R M,k K R O,k D J L,k A M M,k I D F,k I J T,k F J S,k A M L,k J Q L,k K R Q,k E R J,k D K R,k K J B,k A I I,k E R F,k D L E,k J M F,k I F R]), ([N J K M,P J K R,P A B D,P R S T,P B D G,N D G L,P M O R,P M O S,N F J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k A B F,k E I O,k B E J,k F T T,k E F F,k E G T,k J T K,k B I T,k E S M,k F S G,k J O S,k J Q D,k J T M,k D O K,k F D B,k G A Q,k D L E,k I D S,k I F R,k E R F,k J M F]),
  ([P D G Q,P F K M,P R S T,P M O R,P L M R,P E F K,P E F J,N D G L,P B D G,P A B D],[k A A D,k A A G,k A A I,k A A J,k A A M,k A A Q,k K M S,k K R L,k A Q M,k E R D,k E R F,k A G F,k F T T,k E E Q,k E F F,k K M M,k F A R,k B S Q,k A O R,k J J L,k J L F,k B K E,k G O D,k I O J,k K B G,k E Q S,k B A A,k D S A,k D J O,k A L G,k I J F,k A K S,k I J O,k I O F,k B K G,k J J T,k J M F,k I Q S,k J Q M,k E J Q]), ([P J K R,P A B D,P R S T,P E F K,P E F J,N D G L,P B D G,N M R S,N F J K],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K M S,k K S A,k E O F,k D A A,k E F F,k J A E,k K M M,k E M Q,k E O E,k B I T,k D J O,k E M S,k F S G,k K S B,k J O T,k E K G,k K S D,k I B Q,k I O J,k I Q L,k F D D,k I D Q,k J J L,k E K J,k G A Q,k D L D,k F D O,k J Q A,k G F L,k D L F,k I G R]),
  ([N D G I,N M R S,P R S T,N F J K,P E F J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K J B,k K S A,k B E J,k A O I,k D F M,k D K R,k G O B,k D R K,k F T T,k E M Q,k B D F,k E G T,k K R O,k D J F,k B I T,k E F T,k A B B,k K S E,k F S G,k A Q F,k E S M,k B G L,k E J D,k B G K,k B R R,k B R S,k B I B,k B Q B,k B F R,k E I O,k E J L,k J Q D,k J T K,k D O K,k F D B,k G A Q,k D L E,k D L J,k I D S,k I F L,k E R F,k J L T]), ([P K M O,P D G I,N I Q R,P M O R],[k A A A,k A A B,k A A I,k A A M,k A A Q,k J Q D,k B L B,k E F F,k E E T,k B L A,k F L T,k F L O,k J T K]),
  ([N D G J,N G L R,N J M O,N M R S,N B E F,P E F J,P F K M,P D G I,N D Q R,N O S T,N G I O,P J K M,N E L M],[k A A D,k A A I,k A A J,k A A M,k A A Q,k K R O,k E E Q,k E F F,k E Q J,k F A A,k D K T,k I O M,k D J L,k A D K,k F J S,k I Q A,k E J Q,k J R A,k I K L,k I O A,k I O B,k I O D,k E J L,k D D D,k D E T,k G A K,k I J K,k D M M]), ([N D G J,N B E F,N G I O,P R S T,P J K M,N E L M,N J M O,N M R S,P E F J,P D G I],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A M,k A A Q,k K M S,k K R L,k K R O,k E E Q,k E F F,k K M R,k F A R,k A O R,k E Q J,k I K K,k D K T,k J O K,k I O M,k E K G,k D J L,k K S I,k F J S,k F O F,k I Q A,k J Q M,k E J Q]),
  ([N B D I,N M R S,P E F J,N F J K,P R S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K E E,k K R L,k K S A,k K S F,k B E J,k E O F,k D A M,k D L D,k B D E,k D M S,k E F F,k F A R,k E M Q,k D A L,k A R J,k E F R,k B I T,k F L S,k F M B,k F O M,k F M M,k K Q K,k K S G,k D J O,k E I O,k A L E,k J R I,k I J O,k B R R,k E I D,k E J D,k I K J,k I L E,k E F A,k E F D,k G G K,k K L I,k K L K,k I L Q,k I K M,k K S J,k G S I,k I K Q,k E F Q,k E J L,k J Q T,k I O I,k I K L,k E T F,k E F G,k I O A,k I L L,k F J S,k G J Q,k G A F,k D D R]), ([N M R S,P E F J,N F J K,P R S T],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R L,k K S A,k K S F,k K S K,k E O F,k D A D,k B D E,k E F F,k F A R,k E M O,k E F R,k A O R,k B I T,k F E L,k A O O,k I L A,k B I S,k A I L,k E R J,k D A O,k D B J,k F I M,k I K Q,k E G G,k E J L,k F F O,k G S B])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P D G I,P M R S,P R S T,N F J K],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k K R L,k E L M,k E E Q,k E F F,k F A R,k F M B,k I F A,k K B G,k F O S,k B S M,k E O D,k K L I,k F L R,k B L F,k J O F,k B G I,k E J O]), ([P L M R,P J K M,P A B D,N D G L,P E F K,P D E I,P M R S,P R S T],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A Q,k B T B,k F S O,k K B G,k E F F,k B T A,k G R E,k F K G,k F D F,k F S D,k I Q L,k G A Q,k E K J,k D L F,k J O L]),
  ([P J K O,N L M O,P D E I,P E F K,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k J M Q,k E F F,k B I T,k F S G,k J Q A,k E K J,k I Q L,k F K E,k I E R,k E O D,k F O S]), ([P E I L,P I L M,P R S T,P D E I],[k A A E,k A A G,k A A M,k F K E,k I E R,k E O D,k F O S]),
  ([N L M Q,N J K O,P R S T,N F J K,P A B D,N D G I],[k A A D,k A A E,k A A G,k A A I,k A A M,k D K R,k B R A,k E O D,k D R K,k B M O,k B L R,k F D R,k F S Q,k F T R,k G G A,k G G F,k E J B,k G A Q,k K B O,k D L F,k J K O,k J L B,k J T R,k I G F,k E J D]), ([P K R S,P J K M,P A B D,P B D G,P D J K,P I L M,N M Q T,P R S T],[k A A E,k A A I,k A A Q,k K A I,k J T R,k E F F,k I D T,k J L E,k E R F]),
  ([P J K M,P A B D,P M R S,P R S T,N F J K,P E F K,N D G L],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K S M,k E L M,k F T T,k E E Q,k E F F,k D K R,k D R R,k A G F,k G O D,k B A A,k D J O,k K S O,k B S M,k D R Q,k K S Q,k B I K,k B G I,k K S S,k F S F,k E J O,k B K E,k B M M,k J O F,k E Q S,k F D D,k F R R,k G A Q,k D L F,k K S T,k E J D,k I G A,k I G L,k J M I,k E R K,k E R F,k D L D,k I D Q]), ([P E F J,N F J K,P R S T],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A M,k A A Q,k K E E,k K S L,k F T T,k B D E,k E E O,k K B J,k K S M,k F T M,k A O I,k G O B,k K J B,k E F S,k K R O,k D J F,k K T A,k B J R,k E I O,k J T J,k J T K,k K B G,k F S I]),
  ([P M R S,P L M R,N F J K,N D G L,P A B D,P R S T],[k A A D,k A A I,k A A M,k A A Q,k F S O,k F T S,k K B G,k K T B,k E E O,k E F F,k K E F,k F T M,k F D F,k D Q O,k D T Q,k G A I,k G R B,k D K F]), ([N A G I,P E F I,P R S T,N I L M,N D G L,N F J K,P A B D,P D F I],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k K R L,k D I M,k K T B,k G A I,k D I G,k F A R,k B I T,k A T I,k D L T,k D T G,k D T I,k D T J,k D K F,k F S G,k A T F,k G A J,k J M S,k J M Q,k J O E,k D D K,k E O M,k K T D,k I L Q,k J Q B,k D T O,k G R B,k G R K,k I K E,k J J T,k A R J,k E D R,k F D O,k A R I,k G J R,k G F M]),
  ([P A G I,N M R S,P A B D,N F J K,N D G L,P R S T,P L M O],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K E E,k K S L,k D Q J,k E E O,k E F F,k K B K,k A T I,k D T G,k A F L,k B I T,k G F T,k A T F,k J M S,k F D I,k F D O,k D J Q,k E O K,k E O M,k F D K,k J Q B,k G Q S,k D T O,k E D R,k G R B,k J E O,k D K F,k E Q B]), ([P B D F,P D J M,P R S T,P A B D,P F J M,N M R S,N F L M,P D E J,N A G I],[k A A D,k A A G,k A A I,k A A M,k A A Q,k G A I,k D Q J,k D Q Q,k E Q B,k E Q E,k B F G,k J I L,k B F F,k E Q I,k G Q I,k E D R,k I F F,k J E O,k G F K,k F D O]),
  ([N I L M,N D G L,P R S T,N F J K,P A B D],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R L,k K T B,k B E J,k E E O,k E F E,k F A R,k A T I,k D J E,k D T G,k D T I,k D T J,k B E K,k A O R,k B I T,k A T F,k I I T,k J M S,k J M Q,k J O E,k D K R,k F S G,k D J Q,k E O M,k K T D,k J G F,k J Q B,k K T F,k D T O,k G A Q,k D L J,k K T G,k D K D,k D K F,k K T E,k G R B,k D S T,k J J T,k I D F,k E R D]), ([P L M R,P I L M,P A B D,P R S T,N F J K],[k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K R J,k K T B,k B M I,k E E Q,k E F F,k F A R,k D J E,k B L K,k B I T,k F D E,k F R T,k J J L,k I L K,k I I T,k F S G,k G A Q,k F D O,k D L D,k J F S,k D L J,k G F L,k D Q Q,k I G S,k G A I,k J T I,k D K F,k E A A,k I G O]),
  ([P G Q R,P D F J,P A B D,N E F J,P R S T,P I L M,P B D G,P F J M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A Q,k E R D,k F D O,k J K M,k J L B,k B M I,k E E Q,k E E R,k E F F,k I D I,k E Q Q,k E R A,k E F G,k B L J,k F T O,k G Q B,k D T M,k D T T,k D T J,k K T J,k G R T,k I A S,k E O F,k F S Q,k F S F,k E M K,k J O J,k F R R,k I D Q,k J T G,k D F S,k E A A,k G F R,k I G J]), ([N D G Q,P D F J,P R S T,P A B D,P B D G,P I L M,N E F J,P F J M],[k A A D,k A A E,k A A G,k A A I,k A A Q,k I D I,k K T K,k E E R,k E E S,k E F F,k I G D,k F T O,k E A A,k D T T,k J S A,k J S G,k J T G,k B J E,k F R R,k B J I,k E O D,k E R A,k F S Q,k I A S])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P D F J,P B D G,P R S T,N E F J,P A B D,P I L M,P M R S,P F J M],[k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k K T L,k E E Q,k E F F,k E R F,k G G A,k B L J,k B I T,k J L E,k J M I,k F D R,k D T M,k B I S,k E O D,k B K E,k F L L,k E Q S,k J S T,k I F S,k E A A]), ([P L M Q,P B D F,P A B D,P I L M],[k A A D,k A A I,k A A Q,k D Q J,k E F F,k E Q B,k F D D,k J D G,k G A I,k D Q Q]),
  ([N D G L,P A B D,P R S T,N F J K],[k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k K T B,k K T I,k E E Q,k E F F,k B M I,k K T J,k A O R,k B L K,k E O F,k D K R,k D T O,k K T M,k D K F,k K T O,k E O D,k F D R,k F S Q,k G G F,k K Q B]), ([P A B D,N F J K,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R J,k K T B,k K T Q,k D M S,k E E O,k E F F,k F A R,k A S F,k A T I,k D L T,k D T G,k D T K,k A O O,k B I T,k D J L,k A T F,k J M S,k E R J,k B I S,k F S G,k F J S,k E O M,k E Q O,k J Q B,k A G K,k D K R,k D T O,k D K F,k F A A,k K S M,k I K E,k G A G,k J Q T,k E D R,k D D K,k I K L,k G J O,k E B A,k I L L]),
  ([N F J K,P R S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R L,k K T B,k K T R,k E F F,k F A R,k D G F,k D T G,k D T I,k D T J,k D T K,k D A T,k D B B,k B I T,k G A E,k J M S,k I L E,k B I S,k F S G,k F E L,k E O M,k D B M,k J Q A,k D F M,k I J R,k E E J,k B B S,k G T L,k K E A,k K K F,k G Q M,k G L G,k F I J,k F I G,k E O D,k J J M,k F F F,k G T R,k J M Q,k J O E,k J J T,k K B G,k G Q T,k J Q T,k G E B,k G M K,k E T D]), ([P F J M,P K M R,N O S T,P D E J,N B Q R,N K R S,P B D I,N G Q R,P D F J,N I K M,N D G K,N F G L,N G L O],[k A A D,k A A K,k A A Q,k G R F,k G Q R,k J B J,k E E Q,k A I J,k G M I,k E M Q,k G M L,k J Q G,k J J S,k E E A,k I A D]),
  ([P D F J,N M R S,P B D I,N E F J,P D E J,N F G L,P D E M,P B D G,N F G K,P R S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k K M S,k K Q E,k K T S,k E O F,k B M T,k F T T,k E E O,k E F F,k K M M,k F A R,k F E J,k F L K,k G Q B,k G Q F,k E G J,k F E L,k I K D,k F E Q,k F E R,k K G D,k E R J,k G L G,k D F M,k G O I,k J A T,k J B I,k K A D,k D B G,k F I G,k G E B,k E M B,k E M G,k B Q I,k E G F,k E T D,k J J J,k J J K,k B Q G,k G M D,k G M J,k E A A,k K T T,k B G R,k D T O,k D T R,k J O O,k J Q F,k B I E,k G M I,k G T I]), ([P D G L,P E M O,P B D I,P D E M,P J M S,P R S T,P B D J,P G I O,N F G L,P A D G],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k K G D,k K T S,k B I Q,k E L M,k E E O,k E G K,k F A A,k F A F,k J R E,k G E B,k A I A,k J B I,k E T D,k E M G,k I A A,k G M E,k G M R,k F F L,k G I F,k K A D,k J J E,k J Q F,k G T G,k G M I]),
  ([N B Q R,P E M O,P D E M,P B D F,P A E F,P G L R,P R S T,P B D J,P J M S,P G L O,P B D I],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K T S,k G T M,k E L M,k E E O,k G L G,k G M J,k G M T,k J R E,k F I G,k J Q L,k G J I,k J M F,k I A A,k F B F,k J B M,k J E L,k F E F,k G S K]), ([N F J M,N D F J,P B D I,N D G I,N A B D,P R S T],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A O B,k D F F,k D K G,k D Q T,k D R A,k K R L,k D F M,k D R F,k D R K,k A G G,k D A O,k D B B,k D Q J,k A M T,k F A R,k J R E,k B I T,k A K O,k A D F,k D B S,k I J I,k B I S,k F S G,k B A I,k E T J,k J Q B,k E B J,k E E K,k G S R,k G T M,k L A B,k G L G,k G T D,k F I G,k B K I,k L A D,k E T D,k G E A,k G E E,k J E L,k A D O,k G S K]),
  ([P F G Q,N E J K,P F J K,P B D F,N E F J,N A B Q],[k A A D,k A A I,k A A J,k A A M,k A A O,k A F T,k A S G,k G E F,k B D D,k A E T,k D G E,k D G Q,k F G E,k J B M]), ([P B Q R,N G Q R,P R S T,P B D F,N E F J,P D E J,P A D G],[k A A B,k A A D,k A A G,k A A I,k A A M,k A A Q,k A J T,k K T S,k E T D,k E F F,k A K A,k B I T,k A D D,k B I S,k D E D,k G E B,k F G Q,k G O T,k L A F,k J D I,k J E M,k K A D,k E D J]),
  ([N F G Q,N B Q R,P D E J,P B D I,P B E I,N M R S,P B D G,P R S T,P B D F,N I L M,N D G O,N G Q R,P F J M],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k K M S,k K T S,k E L L,k J E O,k F T T,k E E Q,k E F E,k K M M,k J D I,k J E M,k J E T,k E D R,k B I T,k F E L,k G Q I,k G R I,k I A F,k B I S,k A G T,k F F I,k E M Q,k B E F,k G M M,k K A D,k J T K,k E D J,k G O G,k G O T,k G S E,k G M E,k E M B,k J E D,k J J D,k D O F,k D S D,k A G R,k G M I,k G M L,k J Q G,k I A D,k E E A]), ([P D G L,N B Q R,P B E I,P D E J,P B D G,P R S T,P B D F,N F G L,N M R S,P F J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k K G D,k G M E,k K F Q,k K M S,k K T S,k J A Q,k E L M,k F T T,k E E Q,k E F F,k E G K,k J E A,k K M M,k F E J,k J A T,k B K J,k F E L,k E Q O,k E D R,k A M G,k E M B,k J B J,k B B M,k D B M,k J E D,k E M Q,k F K L,k G O G,k G Q G,k J T K,k K A D,k J J D,k A G S,k D S D,k G M L,k G M I,k I A D,k J Q G,k E E A]),
  ([N L M O,N L R S,N O S T,N D Q R,P D E I,N E J K,N I L M],[k A A A,k A A D,k A A Q,k E B R,k J M Q,k E E Q,k I J F,k B B Q,k J Q M,k E E A]), ([N L R S,N B Q R,P B D I,P D E M,N O S T,N K L R,N E J K,P F J K,N G Q R,N F G L,N D Q R,P D E I,N I L M],[k A A D,k A A I,k A A Q,k L A K,k E E O,k K F A,k B B M,k E D E,k J T M,k B T T,k E E L,k B T R,k G T M,k E D S,k G M J,k J Q L])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N G Q R,N M R S,P D E J,P F J M,P R S T,P B D I,P D E M,P D E I,N I L M,P B E I,P B D G,P B D F,P D E F],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K M S,k K R L,k K T S,k B M L,k B M S,k D Q J,k E F E,k K M M,k F A R,k F J L,k B I T,k F E L,k I I T,k B I S,k B J G,k B J J,k D F M,k J F T,k F D S,k F D T,k F E B,k L A G,k E G O,k E G R,k L A J,k G M G,k G O T,k L A I,k L A L,k F E E,k J M F,k B K G,k J E A,k G Q S,k E D R]), ([P G Q R,P B D I,P D E K,N I L M,P D E M,P D E J,N M Q R,P A D G,P R S T],[k A A B,k A A G,k A A I,k A A K,k A A M,k K T S,k F I G,k F R A,k F T T,k G L G,k J D I,k G Q E,k G R J,k G T M,k E E F,k E E K,k J D J,k J T K,k E D E]),
  ([N F G Q,P M R S,P D E I,N G Q R,N F G L,P R S T,N E J K,N I L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k K T S,k F K A,k B T J,k F T T,k J D I,k J E M,k B T K,k D G R,k E D J,k J T K,k A F B,k K A D,k E D E,k F B R,k K F A,k E B R]), ([N D G L,N E J K,P R S T,N G Q R,N I L M,P B D G,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M S,k K R L,k K T S,k B A Q,k G Q D,k A A S,k D A O,k D A R,k D A S,k D B A,k D B B,k E L M,k D Q J,k E E Q,k E F E,k K M M,k F A R,k G Q B,k D B M,k D D J,k F J L,k G O M,k A K S,k A O R,k I I T,k I J Q,k D B E,k D F M,k L A E,k J F T,k B A O,k L A G,k L A M,k E B J,k L A L,k L A Q,k F E E,k J L F,k J M F,k K B G,k B K I,k J O F,k G T B,k E D T]),
  ([N E J K,P B D G,P R S T,N A B D,N G Q R,N I L M],[k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k A A Q,k K T S,k L A R,k A A S,k D A O,k D A S,k D B B,k E F E,k A T E,k K F Q,k K G D,k F J L,k B I T,k F E L,k A S I,k D D D,k B I S,k A O I,k D F M,k F G A,k A O G,k G E B,k E G I,k J A T,k D B M,k E T D,k K B G,k B B M,k G M E,k L A A,k E D R,k L A E,k J E A]), ([P B D G,N I L M,N A B D,P R S T,N M Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k A A Q,k K T S,k E L K,k B L B,k A A S,k D A O,k D A R,k D A S,k D A T,k D B B,k E F E,k B L A,k F J L,k F K A,k B I T,k F E L,k B I I,k D D B,k D D I,k B I S,k A O I,k D F M,k F I K,k F G A,k A O G,k D B M,k L A O,k L A S,k G O T,k F A D,k F A I,k G E B,k E G I,k E T D,k K B G,k L A A,k D B E,k L A E,k L A J]),
  ([N I L M,N M Q R,N A B D,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R L,k K T S,k L A T,k B L B,k A A S,k D A O,k D A Q,k F T T,k B D E,k D Q J,k E F E,k F A R,k D B I,k D B J,k D B K,k G A E,k B L A,k F J L,k B D D,k F M B,k A M A,k B I I,k D D B,k D G G,k D G E,k F L K,k F I K,k F G E,k K A D,k E I F,k J B A,k J B O,k E G F,k K B G,k E M Q,k I J D,k E M B,k J T K,k I K S,k E B E]), ([N M R S,P B D F,N E J K,P R S T,P I L M,N F G R],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k K T S,k E O F,k A G D,k D M S,k E F F,k J F T,k B M R,k J F S,k A G K,k B I T,k J J L,k F S D,k D T A,k F S G,k F E T,k B R J,k I B M,k B R I,k J F G,k E D J]),
  ([P G Q R,N L Q T,N E J K,P B D F,P R S T,P L M Q,P I L M,P B E K],[k A A B,k A A G,k A A I,k A A M,k A A Q,k K T S,k F I G,k F R A,k E F F,k J D G,k J D I,k B I T,k D Q Q,k K A D,k F S G,k G L F,k E D J,k J F G]), ([P K R S,N L Q T,P I L M,P A E F,P R S T],[k A A B,k A A E,k A A I,k A A O,k A A Q,k K A D,k K T S,k J T R,k E F F,k J D I,k J L E,k F B F]),
  ([N L Q T,N E J K,P D E F,P R S T,P I L M,P A E F,P B D F,P L M Q,P B E K],[k A A E,k A A I,k A A O,k A A Q,k K T S,k L B E,k L B D,k E F F,k E D J,k J I T,k J J L,k J E M,k F B A,k E O F,k F B F,k J E G,k J M I]), ([P L M Q,N A B D,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R L,k K T S,k G A B,k J M R,k A A S,k D A O,k D A S,k D A T,k B M M,k E F F,k F A R,k L B A,k F J L,k I I T,k B I O,k B M K,k F L R,k F R R,k B I L,k B Q R,k A O I,k D B I,k A O G,k F E O,k D B M,k G O T,k G Q B,k F F F,k E D E,k D B E,k G T L,k L B B,k D D O,k E E J,k F S F,k J G B,k D G Q,k A E T,k L B F,k J L F,k F B F,k J D G,k J D J,k D Q Q,k K A I,k F E G,k E D J,k J F F]),
  ([N A B D,P R S T],[k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K T S,k L B G,k D A O,k E F F,k B R A,k E K Q,k E O D,k B I T,k F I K,k F D R,k F I J,k F O S,k F S Q,k B I S,k B D S,k G G F,k I E O,k I F A,k D B I,k K O T,k G L R]), ([P M Q R,P D E F,N K L Q,P R S T,N F G K],[k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k K T S,k L B I,k F D R,k F I J,k F O S,k F S Q,k G A B,k E F F,k E J S,k B I T,k G G F,k I F A,k B I S,k D F M,k D K R,k G G E,k G G A,k G O Q,k K Q D]),
  ([P M R S,P L M Q,P I L M,P D F K,P F K R,P R S T],[k A A D,k A A I,k A A M,k A A Q,k L B G,k B M I,k B M M,k E F F,k E F G,k F L R,k J I T,k F S F,k D K R,k I G K,k E Q S,k E R K,k I F T,k D L D,k J M I,k I D Q,k E R F]), ([P D E F,P E J K,P I L M,N K R S,N F G Q,P R S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R L,k K T S,k L B I,k B M I,k B M K,k B D E,k E F F,k F A R,k B F Q,k F J L,k J D I,k E F G,k E J R,k E K O,k B D D,k B I T,k B I L,k F I K,k A S O,k F S G,k L B J,k D J O,k E O D,k K S R,k F L R,k J D G,k J D L,k K T O,k I Q O,k D F M,k D T A,k E M G,k F A D,k K G A,k G O Q,k D K K,k E A J,k I G Q,k L B K,k E M L,k I L K,k J J L,k D L D,k F D O,k G F L])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N D E F,P I L M,P R S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k K M S,k K T S,k D J E,k E F F,k F Q D,k I M Q,k I M S,k I T I,k K I M,k B B A,k K S R,k K A D,k B A T,k D J O,k D Q F,k B A A,k G I Q,k B A B,k A L Q,k F Q G,k I S B,k E O D,k F K T]), ([P K R S,P B D G,P R S T,P K O R,N A G I,N D G L,N D I J,P I L M,N M Q T,N K L Q],[k A A E,k A A I,k K T S,k L B I,k L B M,k K A I,k K A D,k J T R,k B M K,k D I O,k E J R,k J L E,k G O Q,k E R F,k K O D]),
  ([P I L M,N F G Q,P R S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K T S,k L B M,k B M I,k B M K,k E F F,k J D I,k E F G,k E J R,k E K O,k B I T,k B I L,k F I K,k F S G,k L B J,k E O D,k F D D,k F L R,k F R R,k J D G,k A O I,k D F M,k D K R,k D T A,k J B M,k A O G,k F A D,k E M G,k G O Q,k K G A,k L B O,k D G K,k L B L,k E D J,k J E M,k J F G,k F D O,k G F S]), ([N D G Q,N B D F,N E F K,N F G Q,P R S T,P K O R,P D E F,P F J M],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K T S,k L B Q,k F T T,k A S I,k B D E,k J D I,k B D D,k L B J,k D K D,k I D F,k D S T,k J B A,k J B O,k K G A,k E M A,k E M Q,k D K K,k J T K,k I D K,k E A E]),
  ([N B D F,N K R S,N D G L,P R S T,P D E F,N F G Q,P K O R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M S,k K R L,k K T S,k L B I,k L B Q,k B L B,k F T T,k G O M,k E F F,k K M R,k F A R,k B F Q,k F J L,k G Q B,k J D I,k B L A,k J A Q,k A O R,k I I T,k B F O,k D K G,k A S O,k D K D,k D K R,k J G B,k G O Q,k D J O,k G Q A,k E M I,k E A J,k L B R,k E R D,k E R F,k J E M,k J E S,k E D J,k D G K,k D K K,k G O T,k I F O,k D J R,k J M F,k I O R,k E M Q,k J T K,k E A E,k G R D,k J J T,k E B R,k E I E,k I J F,k F B I,k J Q Q,k D S S]), ([P F I L,N K M R,P E J K,N L Q T,P R S T,N G Q R,N F G Q,P D E L,P K O R,P B D F,N F I K,P D E F],[k A A B,k A A M,k K T S,k L B I,k L B Q,k B F G,k F E F,k J D I,k J E M,k B F F,k D Q M,k K A D,k E Q I,k J O G,k D S K,k J E T,k K B G,k G Q K,k E M B]),
  ([P D G Q,N F K O,N F G Q,P K O R,P D E F,P R S T,N D G L,N K R S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T S,k L B I,k L B Q,k L B S,k B L B,k F O I,k F T T,k G O M,k D M S,k E F F,k B F Q,k F J L,k J D I,k B L A,k J E M,k J A Q,k A G K,k B F O,k D Q F,k E D J,k A S O,k E R F,k E Q G,k G O Q,k G I Q,k G O T,k D J O,k J L F,k D J R,k G O S,k I O R,k E B Q,k E M Q,k J E K,k J T K,k D R B,k J E R,k L B T,k E I F,k J B A,k K B G,k E M B]), ([N F I L,N F K O,N E F K,N K L Q,N D G L,N K R S,P L M R,P R S T,P B D F,N I L M],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k A T T,k E A D,k K T S,k L B I,k D M T,k D Q O,k F T T,k D Q J,k E F E,k A T S,k E Q G,k A G L,k E Q F,k G A I,k E Q B,k B I T,k D J T,k E R J,k F D F,k G F T,k F D I,k G R J,k K B G,k F D O,k J F G,k E E G,k E D J,k J E R,k G O T,k D R B,k D J R,k J T K,k I O R,k E M Q]),
  ([N D E J,N E I L,N D G L,N F G Q,P R S T,N E F K,N L Q T,P F L Q,P B D F,P K M R,N F K O],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A Q,k K T S,k L B I,k L B Q,k D R S,k E A B,k F R Q,k A G J,k D J R,k D Q J,k J D I,k A B A,k E Q G,k I O R,k E Q E,k D S M,k E M Q,k J T K,k D R B,k J E R,k F D O,k A F Q,k G F K,k G F O,k G B T,k K O O]), ([N F K O,N K R S,N F G Q,P R S T,N D G L,P K O R,P D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K T S,k L B I,k L B Q,k L B S,k L D A,k J M R,k F T T,k G O M,k D Q J,k E F F,k B F Q,k F J L,k J D I,k A B A,k B G T,k J A Q,k E Q E,k B I T,k B F O,k A S O,k J I L,k E Q G,k G O Q,k D J O,k D R E,k G S L,k I B Q,k B G J,k A T S,k E B R,k E B S,k J I I,k D J T,k B I D,k L D B,k A S T,k J I B,k E A L,k K B G,k E Q I,k G Q J,k E E G,k L D D,k G O L,k E D J,k J E M,k F D O,k A F O,k G F K,k G F O,k G A Q,k K O M]),
  ([N K R S,P K O R,N F G Q,P R S T,N D G L,P D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K T S,k L B I,k L B Q,k L B S,k L D E,k F T T,k G O M,k D Q J,k E F F,k F J L,k J D I,k A B A,k F J Q,k J E S,k K G A,k D R R,k J F Q,k J A Q,k E Q E,k B I T,k D S M,k F D O,k D S T,k A S O,k A F O,k A F Q,k G F K,k G F O,k J I B,k D J O,k G A Q,k G B T,k I B J,k K O O]), ([P K O R,N D G L,P D E F,P R S T,N F G Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A Q,k K T S,k L B I,k L B Q,k L D F,k G Q D,k E F F,k B F Q,k J D I,k B M L,k A O R,k B F O,k K A D,k G A A,k D K R,k G O Q,k F D F,k J L F,k K E F,k E R F,k J B A,k K O D,k E M A]),
  ([N G Q R,N E F I,N O R T,N E F K,N F G Q,P I K R,P J K O,N M R S,N K R T,P F J K,P L M O],[k A A I,k A A M,k J E M,k D T A,k E D K,k B F G,k I O O,k B F F,k K F B,k B E E,k E M B,k K F A]), ([N D G L,P D E F,P R S T,N F G Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M S,k K T S,k L B I,k L B Q,k L D G,k B L B,k E L M,k F T T,k G O M,k D Q J,k E F F,k K M R,k B F Q,k F J L,k J D I,k B S E,k E M G,k B L A,k D R R,k J A Q,k A O R,k B I T,k D A G,k B F O,k D S M,k B S D,k B S J,k J B M,k J M Q,k A S O,k D F M,k D K R,k G O Q,k B S F,k B F G,k F J F,k K E F,k B S M,k D J O,k A B B,k B F F,k K B G,k G O S,k E B Q,k L D I,k E R D,k E S S,k F D O,k I B Q,k I D F,k G L M,k A F O,k A F Q,k D K D,k D D Q,k G A Q,k G B T,k E Q E,k G F K,k G F O,k K O O]),
  ([P K M R,N E F K,P D G I,N B D I,P E J K,N K R S,N A B E,N E F J,N F K O,N D Q R,N G L O,N I Q R,N F G Q,N G Q R],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A T F,k D D D,k J E R,k E E O,k E F F,k J D I,k A I S,k E A E,k E A F,k F M B,k F G G,k K S G,k J T T,k E M Q,k I O R,k D D L,k E D S,k G I B,k J Q F,k I L I,k I K J,k E A R]), ([P L M R,N K M R,N F G L,P R S T,P D G L],[k A A G,k K R L,k K T S,k K G D,k F A R,k K B G,k I L A,k E M B,k J A T])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N E F K,N A B E,P D G L,P R S T,N E F J,N F G Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k D D D,k K G D,k K R L,k K T S,k L B I,k L B Q,k B L B,k E L M,k A S F,k D M S,k E F F,k A I S,k F A R,k J D I,k B M O,k B L A,k B A A,k A O O,k B I T,k F G G,k I L B,k K A D,k D D I,k E R J,k B I S,k F S G,k E A J,k A Q L,k B E F,k E Q O,k F O I,k J B I,k A G K,k D K R,k J E M,k E M G,k E D J,k J E S,k D K K,k L D K,k L D L,k I I F,k J O G,k E R S,k E A S,k G J B,k I K J,k E B Q]), ([N E F I,P D G L,P R S T,N E F J,N F G Q],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G D,k K R L,k K T S,k L B I,k L B Q,k D T A,k D J D,k E L M,k F T T,k A S E,k A S F,k A S G,k E E O,k E F F,k F A R,k B F Q,k J D I,k A B L,k B M O,k B F G,k J B S,k D M F,k B A A,k B D D,k I L B,k B F O,k E K S,k K A D,k E T D,k B F F,k B I S,k D G E,k D L S,k F I K,k B E E,k E Q O,k E G F,k J B I,k D K R,k G M O,k E M G,k F A A,k G A G,k D D I,k L D M,k A S S,k G B F,k G J A,k G M Q,k I K T,k E R S,k J Q F,k I I G,k D T R,k L D L,k J B G,k I K S,k E M Q,k E B E,k J T K]),
  ([N B E F,N A D G,P K M R,N D Q R,N E K M,N F G K,N K L Q,N F G L,N G L O,N E F J],[k A A D,k A A I,k A A K,k A A M,k A A Q,k D D B,k D M A,k D F M,k E F F,k J B J,k F L T,k E M Q,k J T K,k D M Q,k E G B,k G B E,k I K S]), ([P D E F,N F G Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K R L,k K T S,k L B I,k L B Q,k L D J,k B L B,k E L M,k F T T,k A K D,k D M S,k E F F,k F A R,k F J L,k J D I,k K G D,k B L A,k A O O,k B I T,k F J S,k I L B,k L D O,k E K S,k K A D,k E R J,k B I S,k F S G,k F J E,k F J F,k F I K,k A Q L,k B E F,k E Q O,k E I D,k E I F,k J B M,k F O I,k A G K,k D K R,k L D L,k E M G,k J E M,k F A A,k I K J,k J E R,k J E S,k E D J,k E A R,k D K J,k I L I,k A K K,k I J L,k L D Q,k G A G,k G I A,k L D K]),
  ([N G I K,N A B E,N F G K,P K M R,N E Q R,N E L O,N K L Q,N B D I,N D Q R,P F J K,P E F J],[k A A B,k A A I,k A A K,k A A M,k A A Q,k I M O,k F B K,k E E T,k E F F,k A B R,k I L I,k F G G,k I T O,k G I D,k D D G,k D D S,k I T S,k I R F,k E G B,k E M Q,k J O Q]), ([N A B E,P K M R,P K O R,N D Q R,N K L Q,N I Q R,N F G K,N K R S,P E F J,N E Q R,N B D I,P F J K,N B E F],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k B D Q,k I T I,k A B S,k I M Q,k I M S,k A A R,k E L M,k E E O,k B D D,k D J B,k K I M,k F Q R,k D D Q,k G B J,k A K S,k I J Q,k K J B,k L D S,k A O K,k I K J,k I K S,k E I D,k J Q F,k E G B,k E G D,k G G O,k J T K,k J T T,k I J M,k E M Q,k E J M,k I R D]),
  ([P K M R,N K R S,N D Q R,P F J K,P E F J,N I Q R,N F G K,N E Q R,P K O R,N K L Q,N B D I,N B E F],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I T I,k L D T,k I M Q,k I M S,k E L M,k D M S,k E E O,k E F F,k E F K,k D Q F,k K I M,k E S J,k F Q R,k B I S,k G I Q,k E S I,k I J Q,k D M F,k F J S,k D J M,k I T S,k E G B,k E G D,k J T K,k J T T,k E M Q,k I R F,k I R G,k E J M,k D J O,k J Q F,k E T F,k I J E,k G A F,k G I E,k D D S]), ([N F G Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K M S,k K R L,k K T S,k L B I,k L B Q,k L D R,k B L B,k B D E,k D M S,k E F F,k F A R,k J D I,k B M O,k A G D,k D J E,k B L A,k B D D,k B I T,k B L R,k A G B,k I M Q,k I M S,k I T I,k D K D,k B I S,k F S G,k B I J,k K I M,k K I Q,k B E F,k B E B,k K A D,k E M G,k D Q F,k G I Q,k A K S,k A L F,k K J B,k E R J,k L E A,k L D L,k E G I,k J O G,k A Q J,k B A M,k F J T,k E F A,k A Q I,k B A L,k I K J,k E R S,k E T G,k E I D,k G A F,k G J F,k D D Q]),
  ([N D L M,P G I K,N L Q T,P R S T,P D G I,N K M R,P G K R],[k A O K,k G S G,k I I G,k E L J,k K B G]), ([N I K R,P G K R,P R S T,N K M R,P E F J],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k K M S,k K R L,k K T S,k L B I,k L E B,k B L B,k B D E,k D M S,k D Q J,k E E Q,k E F B,k K M R,k F A R,k F J L,k F Q D,k I M Q,k B L A,k B D D,k E Q B,k L B M,k K I M,k D K D,k B M O,k K A D,k K I Q,k D Q B,k D S E,k E I D,k J Q G,k E M G,k G I O,k G Q A,k E J Q,k B R L,k K J B,k A O J,k L E D,k I K T,k E R S,k I L Q,k I Q F,k G J F,k I Q S,k I J D,k D D Q,k E T G,k G A F]),
  ([P L M R,P E F J,N K M R,P R S T],[k A A B,k A A G,k A A J,k K M S,k K R L,k K T B,k F A R,k F Q D,k I M Q,k I T I,k K I M,k K A D,k K B G,k D Q F,k E M B,k G I Q,k I O L,k I J O]), ([P E F J,N K M R,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K M S,k K R L,k K T B,k L B I,k L E F,k E L M,k D M S,k E E Q,k F A R,k F J L,k F Q D,k I M Q,k I T I,k E K R,k B S M,k L B M,k K I M,k B M O,k J M Q,k J O F,k K A D,k E M G,k E J O,k D Q F,k J O G,k I Q S,k G I Q,k E F A,k A K S,k A L Q,k K J B,k A L O,k I K J,k E R S,k L E E,k G J E,k E G F]),
  ([P D G I,N K M R,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R L,k K T S,k L B I,k L E B,k L E G,k B L B,k E L M,k A L T,k E F F,k F A R,k B D O,k A S F,k D J E,k B L A,k F L B,k A O R,k F M B,k I F A,k B I S,k B A A,k D J L,k I L B,k F O S,k F I M,k F J S,k E O D,k J B I,k L D L,k F L R,k E M G,k E G I,k E I F,k J O G,k A Q J,k F J F,k E A S,k A Q I,k D L S,k F L O,k I K J,k E R S,k E S G,k K A D,k D D I,k E B Q,k G J B]), ([N L M R,P G I K,N E F K,N D G M,P D E F,N F I K,P R S T],[k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k K T S,k L B I,k L D R,k E O F,k E L M,k G R O,k D Q J,k E F F,k F J A,k B S M,k B S O,k E Q B,k J L F,k J M I,k B K O,k J B K,k E M G,k J E J,k J J G,k D G K,k D K K,k D S S,k I F T,k F B I,k E A J,k E I E,k L B E]),
  ([P L M R,N K M R,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K M S,k K R L,k K T S,k L B I,k L E B,k L E F,k L E I,k B L B,k F T T,k B D E,k D Q J,k E F F,k K M R,k F A R,k B D O,k F Q A,k D J E,k D K R,k B L A,k B S Q,k B D D,k E Q B,k B I S,k J J L,k F J A,k D K D,k B K E,k E Q O,k F I M,k J L F,k E Q S,k G Q A,k K B G,k D S A,k E M B,k J A T,k J B A,k K F A,k B K G,k F J F,k I J T,k J M Q,k J M F,k D S S,k E M I,k J Q Q]), ([N K M R,P R S T],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T S,k L B I,k L E B,k L E G,k L E I,k L E K,k E L M,k B D E,k D Q J,k E F F,k B D O,k D J E,k D F M,k D K R,k E J T,k E L G,k E O F,k B S O,k B D D,k E Q B,k B I S,k F J A,k I E O,k A B B,k D K D,k E Q O,k J L F,k J M I,k F O S,k E S M,k G O Q,k G Q A,k B K O,k E O D,k B K E,k E Q S,k F I O,k L E J,k J B K,k D O L,k E M G,k J E J,k J O G,k D G K,k D K K,k L B E,k I F T,k E A J])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P E F I,N D G L,P R S T,P K O S,N E F K,P I K M,P F J M,P D E F],[k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k K R L,k L B I,k L E B,k L E L,k G O O,k D Q J,k F A R,k B D M,k F J A,k J B O,k E Q B,k I J A,k F J J,k E M Q,k J Q D,k E A E,k I K F,k J D R,k D K K,k J L L,k J G K]), ([N D G I,N D I K,P R S T,P I K O,P K O S,P D E F,N G I K],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K M S,k K R L,k K T S,k L B I,k L E B,k L E L,k D K S,k D R I,k D R J,k G O F,k D R K,k B M S,k D Q J,k J A M,k F A R,k G O I,k B D O,k E T E,k F I S,k F J A,k F T Q,k J A I,k B L T,k E Q B,k B I S,k B J J,k E O F,k D E S,k D K D,k D K G,k E Q O,k F I M,k E R B,k J J L,k I J G,k L E M,k D S B,k A T A,k D S T,k E A O,k E T O,k I J T,k J Q Q,k J M F,k B K I,k I F Q,k J B J,k D F L,k E M Q,k J E F]),
  ([N E F I,N J K R,N L Q T,P R S T,N D I K,N E G I,N G I O,N F G L,P D G I,N F K M,N E I K],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K T S,k L B I,k L E B,k A S S,k D T A,k E A T,k I O T,k A L T,k B D M,k D M D,k E A E,k A O R,k B D K,k E T O,k F L J,k E S G,k A O O,k K S G,k E R J,k E M Q,k I O Q,k J B E,k D D L,k D F F,k G I B,k F L K,k E D J,k K A D]), ([P J M O,N B E J,P F G Q,N E F J,N E G I,N G I O,N F I L],[k A A I,k A A O,k I Q E,k J B O,k D D L,k D M A,k E S G]),
  ([P I K O,P K O S,P R S T,N L Q T,P D E F,P K O R],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K M S,k K R L,k K T S,k L B I,k L E B,k L E L,k B M B,k B L O,k J O I,k J R G,k A K D,k D I A,k E F F,k J A J,k F A R,k B F Q,k F J L,k B D M,k B D O,k F I S,k B I I,k F J S,k I L J,k B F O,k B I S,k J J K,k F I K,k F I M,k E A R,k L E O,k A O R,k F A A,k I K K,k I K M,k A O O,k I L B,k A D M,k J Q Q,k E R J,k F O F,k J D T,k J E D,k D F J,k L E Q,k A K K,k F J F,k F J K,k I J L,k J S M,k E D J,k G I B,k L E R,k E M Q,k J O Q,k E A E,k F J O,k G I A,k L D Q]), ([N F I L,P M O R,N M R S,P R S T,P D E F,P M O S,N I K M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k K M S,k K T S,k L B I,k L E B,k B L B,k B L M,k D I B,k F T T,k B D G,k D Q J,k E E T,k E F F,k B F Q,k B D M,k F I S,k F J A,k B L A,k B F B,k B E G,k E Q B,k B F O,k F B T,k B E R,k J J I,k B E S,k E I A,k D K J,k J A K,k J T K,k J T M,k K S G,k E T Q,k F J O,k F S D,k J M F,k D K R,k A T O,k J F E,k E Q O,k E A O,k D F L,k I F Q]),
  ([N J M O,N I K O,P D E F,N M R S,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K M S,k K R L,k L B I,k L D R,k L E L,k B L B,k E M Q,k F T T,k B D E,k D Q J,k E F A,k E F F,k K M R,k F A R,k B D O,k F I S,k B L A,k B D D,k E Q B,k E M S,k B I S,k J J J,k B I I,k D K D,k L E T,k F I K,k F J F,k D L S,k D S R,k A M K,k F L D,k G Q A,k I K F,k J T K,k E Q O,k E A E,k E G B,k G G R,k I K S]), ([P D G I,P J M O,N F G L,N E F J,N L Q T,P R S T,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A Q,k K R L,k B L B,k E L M,k E E O,k E F F,k F A R,k B L A,k A O R,k I K J,k F L O,k I L B,k K A D,k J B J,k J Q F,k D T R]),
  ([N I K O,P D E F,P R S T,N L Q T],[k A A A,k A A B,k A A D,k A A M,k A A O,k A A Q,k K T S,k L B I,k L D R,k L E L,k B L B,k B D E,k D Q J,k E F A,k F J L,k B D O,k F J A,k B L A,k B D D,k E Q B,k B I S,k J L D,k D K D,k F I M,k K A R,k L F A,k L F B,k D K R,k E Q O,k G Q A,k G Q B,k J B L,k D K G]), ([P J M O,N F I K,P R S T,P D E F,P F J M],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K M S,k K R L,k K T S,k L B I,k L E B,k L E L,k B E K,k J B O,k E L M,k B D F,k D Q J,k K M R,k F A R,k B D O,k F I S,k F J A,k F J F,k B D S,k E Q B,k D A G,k I I T,k B I S,k D S R,k J J Q,k D K D,k J G D,k F I M,k I J T,k B T O,k J B J,k B T R,k B K J,k E M D,k J M F,k J Q O]),
  ([N J M O,P D E F,N L Q T,P R S T],[k A A G,k A A K,k A A O,k K M S,k K R L,k K T S,k L E L,k L F D,k E M Q,k K M R,k F A R,k B R K,k I I T,k L E S,k J G B,k E M I]), ([N D G L,P D E F,P R S T,P J M O],[k A A A,k A A B,k A A D,k A A O,k A A Q,k K T S,k L B I,k L D J,k B L B,k G O M,k D Q J,k G Q B,k B L A,k J A Q,k E Q B,k D K D,k D K G,k G Q A,k L F E]),
  ([P D E F,N L Q T,P R S T],[k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K M S,k K R L,k K T S,k L D R,k L F D,k L F F,k E L M,k K M R,k F A R,k B D O,k L F G,k B I S,k I L B,k F I M,k J B I,k E M G,k E M I,k L E S]), ([N L Q T,P R S T],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k K M S,k K R L,k K T S,k L B I,k L E B,k L E L,k L F I,k K B I,k B D E,k D M S,k E E O,k E E Q,k K M R,k F A R,k B D M,k A G D,k D J E,k B D D,k F R J,k A G B,k F Q D,k I M S,k I T I,k D K D,k K A D,k K I Q,k D Q F,k E M G,k E M I,k G I Q,k A L F,k E R J,k L E A,k B D F,k G G M,k I J S,k I J L,k I J M,k J Q F,k J Q G,k E J Q,k I Q R,k B R M,k J T K,k J T T,k E M Q,k E J M,k I R D]),
  ([P R S T],[k A A B,k A A I,k A A J,k A A M,k A A O,k A A Q,k K T S,k L E B,k L F J,k E F F,k K I M,k J L F,k I M Q,k F J A,k D J E]), ([N D E F,P L R S,P G S T,P B D G,N A G I,N E J L],[k A A D,k A A I,k A A J,k A A K,k L F K,k D I I,k D A O,k D J J,k E K M,k B L J,k E R I,k G A Q,k I T A,k D L I,k I M A])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P L R S,P B E K,P I Q R,P I L R,P A E F,P J L R,P F J L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k J G R,k F S S,k E F F,k J D Q,k F B G,k B I T,k F G R,k F S A,k B J L,k J M J,k J M L,k D E D,k E E D,k E O G,k E S S,k G L L]), ([N A B D,N E F J,N F G R,P L M O,P I Q R,P I L R,P A E F,N A B E,P J L Q,N F J M,N D J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k D B S,k B L B,k B O L,k B M K,k D A T,k D B D,k D A D,k E E O,k E F F,k E E M,k E O S,k E O T,k F T I,k J M T,k F T F,k D A E,k A R B,k B I T,k B J D,k I I I,k D T L,k B R T,k B T G,k D B Q,k F G T,k B J L,k F F K,k D E D,k A R G,k I E I,k E S S,k G R J,k D D O,k G L I,k G L O,k I I D,k L F M,k E O J,k K B D,k J F T,k E E E,k D O A,k F S T]),
  ([P D E F,P J L Q,P I Q R,P L M O,P I L R,N A B E,N F J M,N D J M,P A E J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k B L B,k D Q J,k E F F,k J M T,k B I T,k B J D,k F D I,k F M L,k J K J,k B J L,k D F M,k G O B,k F J B,k F A K,k A E T,k D T L,k L F O,k I D G,k G A Q,k D K G,k D L G,k E Q D,k G A I,k J G Q,k I A K]), ([N L R S,N B D J,N F K M,N D G R,P L M O],[k A A A,k A A B,k A A K,k L F K,k E O J,k E O T,k K B D,k I I L,k E K E,k D L E,k F T A]),
  ([P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k D A D,k D I A,k E E O,k E E Q,k E F F,k E O T,k D A E,k B L J,k B L K,k B I T,k F S A,k F Q Q,k J O O,k J Q B,k B T G,k B Q J,k B Q K,k B M I,k J S S,k D J O,k B J D,k F D I,k F G T,k F M L,k J K J,k F K K,k B J L,k D E D,k D F M,k D K R,k B B F,k I S A,k F B S,k E S S,k F A K,k D J R,k J D M,k I E B,k G A T,k I B T,k D G S,k D M L,k G A R,k L F Q,k A D I,k D A O,k D E J,k A D G,k E R G,k G A Q,k I O J,k A B R,k L F R,k D E A,k F S S,k L F L,k J M J,k J M L,k E K B,k E O G,k G L Q]), ([P E J K,N F J K,N E G Q,P K M Q,N E I Q],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k L F K,k I R Q,k I R O,k E F F,k E O T,k E I O,k F S A,k J T K]),
  ([P I Q R,P J M Q,N B D J,P A B D,P L M O,P L R S,P D F J,N D E F,P Q R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k F S S,k B M K,k D J E,k D J F,k B O A,k E E O,k E F F,k E O S,k E O T,k F T L,k B I T,k B J D,k F D G,k F M D,k F Q J,k F S A,k J M L,k B J L,k D F M,k D K R,k K J B,k B A B,k D G L,k B R D,k F A K,k E R I,k L F L,k G Q B,k B A A,k F B Q,k I L T,k E J B,k D J O,k F K I,k F K K,k I O J,k E K F,k L F T,k D J Q,k I B T,k B O M,k J S R,k J T K,k D L F,k E D E,k G R L]), ([P I L R,N K M R,P A B D,P E F K,N I L M,P D J K,P J K M,P L R S,P D E I],[k A A D,k A A Q,k B M Q,k G R L,k F K I,k E F E,k I L T,k I O J,k F M D,k E K I,k D K R,k G Q O,k E R I,k J M K]),
  ([N E J K,N K M O,P D J K,P L M O,N F I M,P D F M,P A B D,P M O T,P E F O,P E F K,P L R S,N I Q R,P E F J],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k L F K,k E D E,k A L L,k B A Q,k B M K,k E O M,k B D E,k E F F,k E K M,k E O S,k J O T,k A L D,k B A R,k J Q A,k E O R,k I T B,k L G B,k D M J,k E F M,k I S Q,k A J I,k B A J,k F K F,k I B Q,k G L A,k A K R,k K B A,k F J S,k E S F,k I S G,k I M E,k I M I,k B F J,k J J T,k E I M,k G Q T,k I M F,k K J B]), ([N D G I,P J K M,P L M O,P D J K,P E I L,P E F J,N B D I],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k L F K,k K J B,k A O I,k D K R,k E O T,k G R E,k K R O,k F Q L,k J J T,k I M R,k E R D,k D J O,k I B Q]),
  ([N E G I,P Q S T,P A B D,P D G I,P I R S,P E G L,P E F O],[k A A D,k A A K,k A A M,k L F K,k B A E,k D M F,k E K M,k I R I,k I S G,k B I S,k I M F,k G K T,k E S F]), ([P J K M,P E I L,P L M O,P A B D,P E F O,N F J M,P E J K,P D J K,P F K L,P E F J,N I Q R],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k L F S,k B L E,k J B B,k J O T,k B M K,k B D E,k E F F,k E F K,k E O S,k B G Q,k D O E,k E J G,k E J J,k E O R,k G R L,k J Q A,k E R J,k B G F,k E F M,k L G E,k A O L,k F A A,k F M A,k F M T,k K B A,k I O G,k F M M,k J R J,k B G S,k B E O,k E I M,k L G F,k F J S,k D J L,k I O M,k F K O,k G I M,k G O K,k D E B,k G A L]),
  ([N J K M,N K L Q,P B F J,P E L Q,P L R S,P A B D,P E F J,P D F J,N M Q R],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k L F K,k E M A,k E E Q,k E F F,k E O A,k E O S,k E O T,k F S A,k J T K,k E I O,k G J G,k G Q B,k G Q F,k E S B,k K J B,k E R J,k F M A,k G I D,k I I S,k B L S,k E F A,k E F G,k F L Q,k I I Q,k J O D,k E L R,k J T L]), ([N K L Q,P L M O,P A B D,P E F O,N F J M,P D J K,P E F J,N I Q R,P L R S,P D F M,P E F K],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k L F K,k L F S,k A O B,k B M K,k E L M,k E E O,k E F F,k E K M,k E O T,k D O E,k E J J,k B S M,k B E M,k F S A,k B S R,k E K A,k I T E,k J T K,k L G I,k L G D,k I O K,k L G G]),
  ([P D G I,N F J K,P E F O,P A B D,P D J K,P L M O,N F I M,P D F M,P M O T,P E F K,P L R S,N I Q R,P E F J,P K L Q],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k L F S,k B E J,k F O O,k F Q M,k B D E,k E F F,k E K M,k E O S,k E O T,k J S O,k E G T,k K B A,k D J O,k A O R,k F M D,k J Q A,k K S G,k F L O,k F M T,k I S Q,k E F M,k E J A,k E I O,k L G D,k E F A,k E T F,k F Q K,k I O G,k J R Q,k D E M,k L G F,k F J S]), ([P L M O,N F J M,P A B D,P L R S,N B D J,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k L F S,k D Q G,k B L B,k D J F,k D J J,k E L M,k E E O,k E F F,k E K M,k E O S,k E O T,k D I F,k D L J,k D Q T,k E J J,k B L A,k B S M,k B E M,k F S A,k A M T,k B S R,k K A T,k E J K,k L G A,k J Q A,k D L F,k L G J,k F D A,k F O O,k F Q M,k I D S,k L G K,k K B A,k D J O,k D F M,k K J B,k F K B,k A B B,k F A K,k F A L,k I S M,k E S M,k J J T,k J K D,k G R E,k E I O,k J O Q,k K A O,k D O K,k J K B])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P K L Q,P M R S,P E F O,P G L M,P D E I,P L R S,P B D G,P A B D,P D J K],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A Q,k L F K,k I D S,k B R A,k E E Q,k E F F,k E K M,k E O A,k E R E,k J K D,k J K G,k I S Q,k J O F,k F K E]), ([P E I L,P M R S,P G L M,P D E I,P A B D,P B D G,N K L Q],[k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k L F K,k F K F,k I B Q,k I E R,k E E Q,k E O A,k E O I,k A I F,k E R E,k E S F,k J K G,k I M K,k J O F,k E O D,k F K E]),
  ([N I Q R,P D J K,P A B D,P B D G,P D E I,P E F O,N L M O,P G L M,P L R S,P J K M],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k J O T,k B M J,k E F F,k E K M,k E O R,k E F G,k F S A,k I S S,k L G M,k A L K,k E O G,k L G O,k A L J,k B B D,k E B R,k I S Q,k B B B,k F R S,k J K A,k J K D,k D K A,k I T D,k E Q T,k E R E,k I A Q,k I D D,k E O D,k F D M,k F S E,k J M O,k A R K,k E R I,k G D S,k I L T,k D L D]), ([P D J K,P B D G,P L R S,P E F O,P A B D,P J K M,P J K Q,N L M O,P E F K,P B F J,P E F I,P D E I,P G L M],[k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k L G Q,k E J R,k B M J,k B M S,k E F F,k E K M,k B O A,k F K K,k E F G,k B I T,k F S A,k F K I,k J K A,k J K D,k J K I,k B B I,k I R S,k I T E,k E B R,k E Q T,k E R E,k E R G,k B B B,k E O G,k I B B,k I I M,k D K A,k J M L,k E O R,k E R I,k F R S,k I L T,k I T D,k D L D,k I D D,k E O D,k F D M,k F S E,k G D S,k I B D]),
  ([N D G I,N L M O,P A B D,P E F J,N B D J,P L R S,P E F O,P E F K,P B F J,P E F I,P D F J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k L F K,k K J B,k F S S,k D K R,k D R G,k B Q S,k B M J,k D R K,k D A D,k E O S,k D R O,k G Q B,k A G F,k B L J,k B Q R,k D R L,k F S A,k D A E,k G O D,k D L I,k E I O,k B R D,k B S A,k B A A,k E J B,k D J O,k L G R,k D L F,k J O B,k J O L,k J Q A,k J S R,k F S E,k J K D,k F K K,k E O D,k E R E,k I R R,k I E A,k E J F]), ([P I L M,N E I J,P E I L,P D G M,P D E M,P D G I],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k D J O,k E F F,k F K E,k I E R,k E O D,k F A Q,k F F R,k F K T,k F O G,k G K F,k I S B,k I R J,k D D I,k D M F,k G D O]),
  ([N I L M,P G L M,P B F I,P D G L,P A B D,N L M O],[k A A D,k A A G,k A A K,k A A M,k A A Q,k L F K,k E I E,k E E Q,k E O A,k G L D,k J O F,k E S E,k I L A]), ([P I L M,P E I L,P D G M,P D G I],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k L F K,k D A D,k E E Q,k E F F,k E O A,k D A E,k F L R,k G R M,k B Q Q,k E O D,k L G T,k F K T,k I S D]),
  ([N F J M,N D E F,P A B D,N B D J,P L R S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k L F S,k D Q G,k L G L,k D J D,k D J F,k D J J,k B D E,k E E O,k E E Q,k E F F,k E K M,k E O A,k E O S,k D O E,k D Q T,k B M J,k F Q B,k B E M,k F S A,k L G S,k E F G,k A J K,k I T E,k A O R,k F M A,k F M D,k A O T,k I S Q,k J O L,k L I B,k E F M,k B M L,k E I E,k J O F,k L I A,k F M F,k G I K,k G L D,k E B F,k E S E,k I J O,k I K L,k I Q T,k B F K,k E I K,k D J O,k E I M,k K B B,k E T F,k L G F,k F J S,k D E M,k F Q K,k I O M,k L G I]), ([P E G J,P B F J,P E L Q,P L R S,P A B D,P E F J,P D F J,N M Q R,N E L M,P G J K],[k A A B,k I O M,k F Q K,k L G I]),
  ([N J K M,P B F J,P E F J,P E L Q,P L R S,P A B D,P D F J,N M Q R,N K M O],[k A A B,k L G I,k E I O,k F G M]), ([P I K O,N E G I,P A B D,P E G L,P L M R,P D G I,P E F O,P K O T,N I M R],[k A A M,k L F K,k B A G,k J R K,k J R Q,k F M A,k L G F,k K B B]),
  ([N L M O,P D G I,P L M R,P A B D,P E G L,P E F O,P E F J,P L R S,N B D F,N G L M],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k E G G,k B Q S,k E L F,k B M J,k A L T,k B D E,k D M S,k E E O,k E F F,k E K M,k B D G,k B Q R,k E F G,k G I J,k B I T,k F L S,k F L T,k F M A,k E T O,k B I S,k J M Q,k B S R,k I T E,k E S K,k G L B,k E F M,k E S E,k I J O,k I K L,k I Q S,k E L R,k D D T,k D F G,k L I E,k L I F,k D J L,k B L D,k I O L,k F J S,k E J A,k L I G,k E A S,k F L O,k G S G,k E O I,k I M J,k E S F]), ([N E G I,P J K M,P E G L,P L M R,P D G I,P E F O,P L M O,P E F J,P A B D,P F J M],[k A A A,k A A D,k A A G,k A A K,k A A M,k L F K,k B A E,k A K Q,k I O A,k B L E,k D M F,k E O S,k E O T,k B B F,k I R I,k A L G,k B L D,k F K K,k B I S,k F K Q,k J O T,k J Q A,k G K T,k I O L,k E O R,k E S E,k E J A,k F M G,k I L Q,k L I G,k G S G,k E A S]),
  ([P J K M,P L M O,P F J L,N G L M,P L M R,P D G I,P E F O,P E F J,P A B D,P F J M],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k L F S,k I O E,k D A D,k B D E,k D M S,k E F F,k E O S,k L I J,k E M O,k B I T,k F J S,k F M L,k D J L,k J Q A,k E F M,k I O M,k F K O,k G I J,k G I L,k J A T,k D O B]), ([N E Q R,N B F J,P E I L,N D E G,P E F J],[k A A D,k A A J,k A A K,k A A M,k A A Q,k L F K,k D M S,k E E Q,k E O A,k I T K,k J A G,k D D T,k D J O,k G A F,k E T F])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N B F J,N D E G,P A B D,P Q S T,N I L R,P D E Q,P E I L,P E F J],[k A A D,k A A G,k A A K,k A A M,k A A Q,k L F K,k L I L,k B D E,k D M S,k E O A,k E T I,k I M B,k B D D,k G A F,k E S F,k D D Q,k D D T,k G L D,k J F B]), ([N D E G,N E L M,P L R S,P A B D,P E F J,N M Q R,P E L Q,P G J K,N B D J,P Q S T,N I L R,P D E Q,P E I L],[k A A J,k L I M,k D J L,k A G O,k L I E]),
  ([P D G I,N G L M,P E F J,P F J M,P L R S,N B D J,P E I L,P F J L,P A B D,P L M R,P E F O,N B D F],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k L F S,k I O E,k D A D,k B B F,k F Q R,k B D E,k E E Q,k E F F,k E O A,k E O T,k L I I,k E M O,k B B E,k B S R,k E F R,k B I T,k F M A,k F M D,k I B G,k L I K,k B I S,k F M L,k B G B,k B J R,k E M A,k K S G,k F Q D,k D Q D,k E O I,k G I Q,k F K O,k L I O,k F J S,k D M F,k I M O,k I O A,k G K T,k F L Q,k E S E,k J O D,k I K L,k J T L,k E L R]), ([N G L M,P E I L,P F J M,P L R S,N B D J,P E F J,P F J L,P A B D,P L M R,P E F O,N B D F],[k A A D,k A A J,k I O E,k L I Q,k D K R,k K J B,k A G E,k A K S,k G I I]),
  ([N D G I,P D E L,P G L M,P E I L,P A B D,P E F J,N B D J,P L R S,P E F O,P E F K,P B F J,P E F I],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k L F K,k K J B,k A G O,k D K R,k E O T,k A K S,k L G S,k I M R,k J J T,k D J O,k E R D,k I B Q]), ([P B F J,N I L M,P G L M,P A B D,P E I L,P E F J,N B D J,P L R S,P E F O,P E F K,P E F I,P F J L],[k A A A,k A A B,k A A G,k A A J,k A A K,k L F S,k F Q B,k G I L,k D A D,k A J K,k A L F,k L I S,k E M O,k A O L,k F M T,k L I A]),
  ([P D G L,P G L M,P E F J,P F J M,N B F J,N I L M,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k L F K,k K J B,k B I M,k B M L,k B M O,k B D E,k D M S,k E E Q,k E O A,k E O T,k I B I,k B D D,k J O F,k F O A,k F O B,k J M Q,k L I A,k E M T,k D O B,k D D Q,k I T J,k I M Q,k E T I,k F J T,k G A F]), ([N I L M,P E F J,P L R S,P A B D,P F J M,N B D J,P E F O,P E F K,P E F I,N B D F],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k A A Q,k L F K,k I O I,k B M O,k E E O,k E E Q,k E F E,k E O A,k E O S,k B L I,k J O F,k B G M,k L I R,k L I T,k A J A,k L J A,k A O R,k D K R,k A G E,k A J F,k F G J,k B A A,k I M Q,k D J O,k D O B,k F K I,k J O L]),
  ([P E I L,P A D G,P D E I,P I L M],[k A A E,k A A G,k A A M,k F K E,k G R R,k I E R,k E O D,k A E B,k F A Q]), ([N D G I,P E F J,P A B D,N B D J,P L R S,P E F O,P E F K,P E F I,N B D F,P I L M],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k L F K,k D F M,k D K R,k D R G,k B M K,k D R K,k E K M,k E O S,k A G F,k B L J,k F S A,k G O D,k B A A,k D J O,k L J D,k I M S,k I S Q,k D K F,k J K D,k L G S,k E R E,k D O B,k D O D,k J S R,k I D G]),
  ([N D E F,P A B D,P L R S,N B D J],[k A A I,k A A J,k A A K,k A A Q,k L F K,k L I D,k A G D,k D J D,k D J E,k D J F,k D J J,k E F F,k E K M,k L J B,k B I O,k L J E,k A O T,k F M D,k L I B,k I S Q]), ([P I L M,P D G I,N E I J,P E I L,P D E M],[k B B A,k L I B,k A L I,k A O S]),
  ([P A B E,N G L M,N E I J,N J K O,P J K M,P E I L,P B E G],[k A A I,k A A M,k A A Q,k E S J,k E F F,k A J I,k B I T,k D M J,k B I S,k I O G,k E S I]), ([P E F J,P E I L,P A B D,P D E F,N J K O,P D J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L F K,k L F S,k A K J,k F J L,k G O B,k D A D,k B B F,k A K D,k B D E,k E E Q,k E F F,k E K M,k E O A,k E O T,k A L M,k E M O,k A K M,k B D D,k A O R,k F J S,k F K A,k F K K,k A S Q,k A O O,k D M F,k L J G,k K S G,k F J F,k E R J,k E I O,k E I E,k F M T,k L J I,k D D I,k G L A,k E S E,k I J B,k I L G,k D D F,k G G K]),
  ([P G L M,N A D G,P E I L,P D E F,P A B D,N I L M,P D G L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L F K,k D F M,k A K D,k F I L,k E E Q,k E O A,k E O T,k A K M,k J A Q,k J O F,k F O A,k F K A,k I L A,k E I E,k E S E,k F J F,k G L A,k D L S,k D D I,k G A G]), ([N B E F,N I L R,P D E F,N E F J],[k A A D,k A A K,k A A M,k A A O,k L F K,k D M B,k A S G,k E O A,k B D D,k J F B,k D L S,k F J F])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P D G L,P K M Q,P F J K,P F J M,P L R S,P D E F,P A B D,P E I L,P L M O,N J K M,P B E F],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k F G F,k B B F,k A I S,k D I A,k E E Q,k E F F,k E K M,k E O A,k E O S,k E O T,k A S F,k A O O,k B I T,k F G G,k B A A,k E R J,k B I S,k D J O,k E Q O,k F G A,k F K F,k F K K,k D K R,k F A A,k K S G,k A D M,k G A G,k E D E,k E L T,k D D I,k K B A,k G L A,k E S E,k E S F,k I J B,k I M G,k J E A,k J E B,k E M T,k A T L,k D F G,k D D M,k F L K,k G I B,k J T L,k I L J,k J O D,k E A S,k F L Q]), ([N K M O,N G L M,N D G L,P D E F,N G Q R,N I L R,P A B D,P B D Q,N L Q S,N J K M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k D R O,k E D E,k E I O,k E L T,k E S E,k G O M,k D Q J,k E K M,k E O A,k G O T,k F J L,k K B A,k J A Q,k I J B,k D J S,k L J L,k E S F,k A T L,k J E Q,k J F B,k E Q B,k F G E,k D K D,k I S E,k G R A,k I M D,k D T D,k J R R]),
  ([N G L M,P F J K,P A B D,P D E F,P F J M,P L R S,P E I L,P B E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k B F Q,k B L B,k F G F,k F Q R,k B D E,k D Q J,k E F F,k E O A,k E O T,k B F O,k B L A,k A S F,k B D D,k B I T,k J I R,k B A A,k B I S,k D J O,k F G A,k F K F,k F K I,k I B Q,k E G G,k J A T,k K A S,k E M A,k L J M,k D F R,k D L B,k G O Q,k G Q B,k F A K,k A I F,k E S E,k L J O,k I I T,k J O Q,k J T K,k J G E,k J D I,k D G J,k E Q B,k D K D,k D K I,k F L D,k J F B,k D S R,k F B I]), ([P K M O,P F J K,P G K M],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k L F K,k J I M,k D I A,k E O T,k F S A,k J J S,k J T K,k F B S,k J D I]),
  ([N D G L,N K M O,P F J M,P D E F,P G L M,P A B D,P E I L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k E O M,k F I L,k D Q J,k E E Q,k E F F,k E O A,k J A Q,k A O R,k B I K,k D F M,k D K R,k G O B,k A S O,k D J O,k I B Q,k L J D,k A I F,k E R D,k E R E,k J O F,k E S E,k J J M,k J J T,k J K G,k I I T,k E I E,k E L R,k E M T,k E G S,k F J F,k J E O,k E R G,k D T D,k E Q B,k I I K,k D K D]), ([P E I L,P D E F,P A B D,P L R S,P D J M],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k L F S,k B L B,k A K D,k E F F,k E O S,k B L A,k F J S,k B I I,k B A B,k B A A,k D J O,k F K I,k J O L,k L J J,k D T I,k D T O,k L J L,k L J Q,k B J T,k L J R,k L J S,k A Q J,k E Q M,k A L A,k D K R,k F A A,k L G T,k L J K]),
  ([P G L M,P B E F,N K Q R,P B E J,P A B D,N E I L,P D G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L F K,k A Q J,k E Q M,k E F F,k E O S,k E O T,k A Q I,k D K R,k B I T,k F O A,k I F A,k F M L,k E B R,k J Q A,k F L R,k E O D,k E S D,k F O G,k A I O,k G K E,k G K G,k G J D,k G G L,k E D I,k D T I,k J D B]), ([N J K M,P B E J,P A B D,P L R S,N B D I,P D G I,P I K M,N K M O,N M Q R],[k A A B,k A A K,k A A Q,k L F K,k E D E,k E M A,k E O S,k G I B,k G J D,k F L Q,k E S B,k E F A,k I I S]),
  ([P B E F,P D G L,N F G L,P L R S,N K M O,N E I L,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L F K,k K G D,k B L B,k F S S,k E E Q,k E F F,k E O A,k E O S,k E G K,k B L A,k A O O,k F S A,k E Q O,k B A S,k E R J,k B R D,k D K R,k E B M,k F A A,k F M A,k F M D,k G A G,k I S R,k J O L,k D D M,k L K A,k B K F,k K A S,k L K B,k J A T,k D T I,k G G K,k G G L,k I L G,k G L E,k E S E]), ([N G L M,P J K M,P A B E,N A D G,N J K O,N L Q S,P E F K,N E G L],[k A A D,k A A G,k A A Q,k E B G,k I O F,k I O G,k B D E,k K A S,k D M J,k E F M,k E K F,k G A K,k F M Q]),
  ([P D G L,N K M O,N E I L,P A B D,P D E F,P L R S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L F K,k L F S,k K G D,k F S S,k D M G,k D A D,k A K D,k E F F,k E K M,k E O S,k E M O,k B A F,k F J S,k F S A,k E B I,k A J E,k B R D,k E Q O,k F I M,k D K R,k L K D,k F A A,k F M A,k F M D,k I F A,k A I T,k I S Q,k J O L,k L J L,k F J F,k D D F,k F J L,k J F D,k E I O,k E J B,k D M E,k L K E,k A Q J,k F M T,k E B R,k F L R,k E O D,k F A Q,k F O G,k G D O,k G D Q,k I R K,k G A R,k D M J]), ([P E J O,P M Q R,P A B D,P B D G,P L R S,N I M Q,N E I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k J O A,k B B D,k E F F,k E O A,k B B B,k F S A,k I S R,k D K A,k E O G,k I T F,k J K A,k I B D,k E Q T,k I A R,k F D M,k J M O,k G D S,k E R I,k D L D,k I L T]),
  ([P I L R,P M Q R,P D E F,P L R S,P F I M,P D J K,P J K Q,P A B D,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A Q,k L F S,k E R R,k F R G,k E F F,k D L J,k J O A,k F S A,k J K A,k L J T,k E O G,k E Q T,k D G M,k G R Q,k I B B,k A E R,k D T A,k J M O,k J G O,k F B G]), ([N D G M,P D J K,P A B D,P J K Q,P M Q R,P D E F,P Q R T,P F I M],[k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k I B B,k F R I,k G R Q,k B D E,k F D M,k J M O,k B M L,k D T A,k B D D,k F J D,k G R S,k J G S,k D K D,k I A L,k G D R]),
  ([P M Q R,P G I M,P L R S,N D G L,N B D J,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k L F S,k L J F,k F S S,k F S E,k D A D,k B D E,k D Q J,k E F F,k E O A,k E O S,k D L J,k J O A,k D A E,k B D D,k A O R,k F S A,k L J T,k B S A,k D F M,k D K R,k G O B,k B R D,k E O G,k J O B,k L K G,k D L F,k D T I,k D J S,k G Q B,k G O T,k E D I,k J D F,k L K I,k L K J,k A E B,k E Q S,k F A Q,k J D B,k E Q A,k D K D,k D K I,k I E T,k J F B]), ([N F I L,N D F J,P L M Q,P A B D,P J K M,P F J K,N I L R],[k A A K,k L F K,k J B A,k E O A,k K T O,k J F B,k D K I])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P I L M,P F I L,P L M Q,P A B D],[k A A D,k A A Q,k F L F,k K T O,k B D E,k D K D,k B D D]), ([N I L R,P G L M,P A B D,N E I L,P L M Q,N K M O,N D G L,N E F J,N B D J],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k E O M,k B O D,k A S G,k I S O,k E F F,k E O A,k E O S,k B D D,k E G S,k A O R,k I S R,k J O L,k D K R,k D J S,k D L F,k D T I,k E R G,k G O T,k G Q B,k E D E,k L K L,k A S T,k L K M,k E A L,k E B R,k J G F,k J J T,k G Q K,k A Q S,k E Q I,k I D F,k D K D]),
  ([P F I L,P I L R,P L R S,P A B D,N D G R],[k A A D,k A A Q,k F L I,k J G O,k B D E,k D Q J,k B D D,k E Q D,k D K D]), ([P F J K,P L M O,P A B D,N D G Q,P D E F,N D G L,P G L M,P L R S,N K M O,N B D F,N F I L,N I L M],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k L F K,k J B A,k G Q B,k J B Q,k J I O,k E O A,k D Q D,k E D E,k E L T,k D K I,k D K L,k F S A,k G I R,k G O T,k J M M,k J F O,k D J S,k E R I,k I B O,k I L S,k I S F]),
  ([N F J K,N D G Q,N B D F,N E F J],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k L F K,k D K F,k D T I,k E E Q,k E F F,k E O S,k B L J,k F S A,k D T M,k J S R,k I D G]), ([P G L M,N K M O,P L R S,P A B D,N B D J],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k L F K,k L F S,k L J F,k E F F,k E O A,k D L J,k B I K,k F S A,k L J T,k L K F,k A O R,k L K K,k D K R,k G O B,k E O D,k L K O,k F D G,k J K D,k J K I,k E R E,k E R G,k L K Q,k B F E,k D Q Q,k B F D,k G A I,k D K M,k L K S,k I D L,k G Q B,k D K I,k J F O,k I B O,k E A K,k B M K,k L K R]),
  ([N B D F,N F I L,P L R S,P D E F,N D G L,N K M O,P A B D,N G L M],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k L F S,k D L B,k D R O,k D T A,k G O M,k E F F,k E O A,k J B Q,k A O R,k B I T,k F S A,k D K L,k G O B,k D T O,k G R B,k D K F,k D K I,k J A T,k J F B,k J F O,k E D E,k E L T,k J K D,k G O T,k K A T,k E R E,k D J S,k I B M,k I B O,k J F J,k I S F,k J M L,k I L S,k E R I]), ([P A G I,N K M O,N D G L,N G L M,N B D J,N E I L,P L R S],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A Q,k L F K,k E F F,k E O A,k E O S,k F D G,k I S R,k J O L,k D J S,k D L F,k G O T,k G R E,k E D E]),
  ([N F I L,N A G I,P A B D,P L R S,P D E F,N D G L,N K M O,N G L M],[k A A I,k L L A,k D Q Q,k G A I]), ([N I L R,N K M O,N D G L,N G L M,N B D J,N E I L],[k A A A,k A A B,k A A J,k A A K,k L F K,k E O A,k E O S,k I S R,k J O L,k D J S,k D L F,k G O T,k G R E,k E D E]),
  ([N K M O,P A B D,P L R S,N B D J],[k A A I,k A A Q,k L F S,k L J F,k L K T,k E F F,k D L J,k L J T,k L K F,k D L B,k L L B,k L L E,k L L D,k J K I,k L K Q,k E R G]), ([N D G L,P D E F,P A B D,P K M O,P L R S,P D G Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L F K,k A Q M,k B L B,k J M R,k J M S,k B M T,k G O M,k D Q J,k E F F,k E O A,k E O T,k B L A,k B Q R,k B O K,k J A Q,k A O R,k F S A,k B S L,k D F M,k D K R,k G O B,k J T K,k B K E,k F A K,k E R E,k D T G,k D T L,k F I O,k J J S,k J K D,k F L K,k J D I,k B F O,k B D T,k J O Q,k E Q B,k F J O,k D K D,k D K I,k D G J,k F L D,k J F B,k D S R,k F B I]),
  ([P A B D,P L R S,N B D J],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k L F K,k L F S,k L J F,k L L F,k E F F,k E O T,k B O T,k B I T,k F S A,k D L F,k B I S,k J T K,k I D S,k L L G,k E Q O,k D K R,k F M L,k K S G]), ([P K M O,P D G L,P L R S,P D J O,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k J M S,k D A O,k B D E,k E F F,k E O A,k E O T,k E F L,k B I T,k F S A,k B I S,k J T K,k F I M,k F M O,k D B J,k K R O,k F E S,k D T G,k J E B,k F L K,k A O D,k A O E]),
  ([P M Q R,P A D G,P D G L,N F G L,P B M Q],[k A A G,k A A I,k A A M,k A A Q,k E T B,k E F F,k G D K,k F S A,k E G I,k B S R]), ([P B D G,P D G L,P L R S,N B D J],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k L F S,k F E S,k A I D,k L L I,k E E Q,k E F F,k E E M,k E O A,k E O S,k A O G,k A A S,k D B D,k D B T,k K R O,k A O O,k B I T,k F E L,k D B M,k D D B,k D T O,k B I S,k D F M,k F F G,k F F J,k G L S,k A Q L,k F G A,k J O L,k J E A,k J E B,k L L K,k D T I,k E M T,k A O D,k E O D,k J D T,k A O E,k F A D,k E M J,k F L K,k G O I,k J A T,k E O I,k J T L,k E M A,k F A L,k J O D,k J K B,k F F D,k I G G])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N G L M,P E F K,N A B D,N K M Q,P M R S,P D L M,P D G M],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D A O,k D A Q,k B T J,k D A D,k E F F,k B T I,k B I T,k F J S,k J I R,k B I S,k D G L,k F O R,k F I M,k E K F,k E G G,k I O F,k F F O,k G B G]), ([P D G L,P L R S,N B D J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k L F S,k L L I,k L L L,k D A D,k B D E,k E F F,k E O A,k E O S,k D A O,k D A Q,k D B T,k A B G,k D B I,k D B J,k D B L,k G A E,k E M O,k B D D,k F J S,k L L J,k D E D,k F M D,k I F A,k D G E,k B A B,k A J Q,k J O L,k F J F,k E B D,k J F B,k J F D,k D G I,k D G K,k F J L,k E I O,k F M Q,k F M R,k G S I,k E O R,k L L M,k F I B,k E I E,k F G O,k G K G,k E O D,k F F R]),
  ([P J K O,P B D I,P D J K],[k A A A,k A A G,k A A I,k A A K,k A A M,k L F K,k G T Q,k E O S,k A R J,k J Q A,k F F K]), ([P I Q R,P G I M,P B D F,P L R S,P D J O,N A B D,P M R S,P J K Q,P F J K,P D J K,P J K M,P B D I,P G I R],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k L L Q,k B J L,k F F K,k A F T,k D A S,k D B D,k B M S,k B O A,k D Q J,k E F F,k J B T,k E E M,k A R J,k I E K,k F G F,k I E E,k A R M,k F G R,k F S A,k J K A,k G R L,k D G Q,k A R E,k D E D,k E O G,k F E A,k F R S,k A E T,k D D A,k E S S,k J M L,k J D B,k I I E,k F B G,k A J S,k G L K,k J G O,k E O D,k D Q Q,k F S E,k G K I,k J D F]),
  ([P F J O,P G M Q,P A E F,P Q R T,P L R S,P I L R,P D L M,P B D L,P D E F,P A D G,N I Q R],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k L F K,k E F F,k E O A,k F G R,k J K D,k J F J,k D E D,k F B E,k J E Q,k E S S,k F A K,k G L K,k I B M,k E O D,k D T A,k J M O,k J G O,k F B G]), ([N F J O,N D F J,P D J O],[k A O E,k A O D]),
  ([P I L R,N I Q R,N E J K,P A E F,P F J O,P L R S,P A D G,P D J K,N A B D,P F J K,P B D I],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k L F K,k B O B,k F F J,k F O Q,k D A O,k D B D,k E F F,k E E M,k E O A,k E O T,k A R F,k G Q F,k B R D,k F G R,k J K A,k J K D,k I I I,k J F J,k A R E,k D B E,k E D I,k D E D,k F B B,k F B E,k D D A,k J D B,k J D I,k J E Q,k E O G,k J T K,k E S S,k L L S,k E D E,k G L F,k A S D,k G R L,k D Q Q,k J D G]), ([P J K M,P L M R,P F J O,P D E F,P B G Q,P F J K,N F G R,P D J K,N D G L],[k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k L F K,k J G A,k G R E,k E F F,k E O A,k E O R,k F I D,k J K G,k A J Q,k F I T,k D E D,k J E Q,k E S S]),
  ([N J K M,N E F I,P B D F,P D E O,P B D I,P D J K,N I L R,N E J K],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A Q,k L F K,k L F S,k D T B,k B B M,k E D E,k B A Q,k J M R,k B O D,k B D E,k E E M,k E O T,k F E F,k E D O,k E B K,k B Q R,k B D D,k I G I,k J O Q,k J T K,k K A O,k D F D,k F F G,k D Q L,k F F B,k I B K,k K B A,k I G G,k E T T,k J G T]), ([N I L R,P F J O,P B D I,P D E F,N F G R,P D J K,N D G L,P B D F,P D E O,N E J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k L F K,k L L Q,k A G A,k G O M,k D Q J,k E E Q,k E E M,k E O A,k B G I,k J A Q,k I G I,k J F B,k G L G,k G L S,k F E F,k F G E,k D F D,k L M D,k L M B,k J O F,k F F F,k G K J,k E O D,k E T B,k F I F,k G D J,k J D A]),
  ([P L R S,N B D J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k L L I,k L L O,k F S S,k E F F,k E E M,k E O T,k A A S,k A B K,k D A O,k D A S,k D B D,k D B R,k D B T,k G Q D,k A O R,k F S A,k G O T,k I F M,k D B M,k D F M,k G O B,k I F K,k B R D,k B K L,k L L Q,k D D B,k E D I,k B K K,k D E G,k D G Q,k D T I,k F G D,k A E T,k G Q B,k D B E,k L L T,k L M E,k F G R,k J K D,k L M A,k F B E,k J D I,k J T K,k E D E,k G J T,k J G A,k L L R,k E O R]), ([N B D J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k L F K,k L F S,k L M F,k E E Q,k E F F,k E L D,k E M M,k E O J,k B L J,k B I T,k F S A,k B J A,k B R B,k F Q O,k J O S,k D L I,k B Q O,k B R E,k B S Q,k D J O,k B J L,k F M L,k B Q L,k F K K,k D F M,k I R T,k F A K,k D J Q,k I E A,k I B T,k I D A,k E D L,k E D O,k K B D]),
  ([P K L Q,N K M O,P I Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k L F S,k L M G,k B O O,k F I I,k B Q T,k B O A,k E E Q,k E F F,k E E M,k A G I,k A G J,k B O M,k A I G,k B Q A,k B L J,k B I F,k B I T,k B J D,k F F K,k F D I,k F G T,k B J L,k A Q A,k A R J,k I E F,k I E G,k I E J,k G A Q,k G A R,k D E D,k D G T,k E D O,k D A T,k D B D,k K R O,k E S S,k G T L,k I D B,k A E T,k D T M,k G L I,k D D O,k E E B,k I I D,k K B D,k L F M]), ([P J K M,P I Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k L M G,k J M S,k D A D,k B O A,k E E Q,k E F F,k E E M,k E O A,k E O S,k A G I,k L M I,k D A E,k B L J,k B I T,k B J D,k F S A,k B Q Q,k F D I,k F G T,k F M L,k B J B,k B J L,k B R E,k E O G,k G A Q,k D E D,k A O I,k B R D,k E O J,k J K S,k J M L,k D A O,k D B D,k E S S,k K R O,k E S R,k F J D,k G L J,k A J B,k D T M,k G J I,k J G O,k A S A,k J G R,k D S J,k D T A,k D D A,k I I D,k G L I,k J S Q,k J S R,k E O R,k D T I,k K B M,k J A R,k J B A,k A J S,k F R S,k G K K,k G K L,k I I E,k J D F,k G L K,k F S E,k E M K]),
  ([P I Q R],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k L F K,k L M G,k L M J,k B O A,k D I A,k E F F,k E O T,k B I T,k B J D,k F S A,k B I S,k F D I,k F G T,k F M L,k B J L,k G A Q,k D E D,k A O I,k F B S,k E S S,k K R O,k A J R,k D T G,k G J I,k J D I,k D S G,k J T K]), ([P K M O,N K R S,N D J K],[k A A A,k A A I,k L F K,k L F S,k J M S,k K A O,k A R S,k D S L])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P F J K,P K L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k L M G,k L M K,k F D A,k F D Q,k F G M,k F Q D,k J D I,k B R A,k B D E,k D Q J,k E F F,k E E M,k E O S,k F F L,k E F K,k J O S,k A G M,k D J E,k A S L,k A F D,k J Q A,k B I S,k E O J,k E Q B,k F E D,k F J R,k D F T,k D I R,k F D S,k D B D,k J K D,k A E F,k I I B,k I G I,k J K E,k F A M,k L M L,k J O E,k D S G,k J A T,k J G I,k J K G,k E O R]), ([P K L Q],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k L M G,k L M K,k L M M,k F I I,k F Q M,k B D E,k E F F,k E K M,k E O S,k F F L,k J O S,k A I G,k D J O,k J Q A,k E O J,k D F T,k D T I,k E F M,k G T S,k F D J,k F M O,k B B B,k A D T,k K R O,k D K A,k F A A,k E R J,k G A Q,k G O B,k A L F,k F D G,k D J J,k I S Q]),
  ([N D J K,N I L R,P E F J],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k L M G,k A Q T,k B L B,k E L M,k B D E,k E F F,k E K M,k E O S,k A G J,k A R A,k J O M,k J O L,k A I I,k D F T,k E F M,k G T T,k A Q B,k B B R,k A Q D,k D K A,k A E A,k K R O,k F A A,k E R J,k G O B,k A L F,k D J J,k I S Q]), ([P D J K,P J K M,P J K Q,P E F J],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F K,k L F S,k L M G,k D A D,k B D E,k E F F,k E O S,k E R Q,k G I S,k G K D,k E M O,k B D D,k F F M,k D A O,k K R O,k A S Q,k E F M,k A I B,k F J F,k G S I,k I F B,k A J O,k F F O,k F F R,k E I E,k E O D,k F G O]),
  ([N F J K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k L F K,k L M G,k L M K,k L M O,k B D E,k E F F,k E O S,k E O T,k J O S,k F S A,k J Q A,k E O J,k B R D,k J T K,k D T I,k E F M,k E J B,k E I O,k L M R,k A Q B,k L M Q,k A Q D,k F D G,k K R O,k G A Q]), ([P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k L F K,k L F S,k L M G,k L M K,k L M O,k L M S,k D A D,k D Q J,k E E Q,k E F F,k E O S,k E O T,k A B J,k E R Q,k G A Q,k E F K,k J O S,k E M O,k F S A,k J Q A,k A B I,k A M Q,k A F L,k B I S,k B R D,k J T K,k I A B,k A M R,k D S J,k D S G,k A I I,k A D Q,k A G Q,k J A R,k E R J,k E T J,k E Q A,k A F M,k J A T,k J D B,k F D K,k F D M,k D S F,k E O D,k F D D]),
  ([P I L M,P D I L,P A D I,P B D I],[k A A E,k A A G,k A A M,k F A M,k G D L,k G L S,k E O D,k E T B]), ([P D I L,P A D I,P M R S,P G L M,P B D I],[k A A D,k A A K,k A A M,k A A Q,k L F K,k L M O,k L O A,k F A O,k G L G,k E E Q,k E O A,k E O I,k J O F,k F I D,k J K G,k G B I,k E S T]),
  ([N D J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k L M K,k L M O,k L M S,k L M T,k A Q T,k D Q J,k E E S,k E F F,k E E M,k E O S,k E O T,k E F K,k J O S,k A M Q,k D A O,k D A T,k D B D,k A R A,k D B O,k B L L,k F S A,k J Q A,k B I S,k E O J,k A M R,k D B F,k I I B,k E O G,k J T K,k D F T,k F I M,k B Q F,k J F G,k D S G,k A D Q,k A E G,k J A T,k J O T,k E O R,k L O B,k I G I,k F G R,k J K A,k J K D,k D E D,k E T K,k E T L,k J D B,k J D J,k J E M,k B K S,k E S S,k G L F,k D Q Q,k J G O,k E T M,k B K T,k J M O,k E O Q,k E E F,k E O D,k G R J,k F R D]), ([N D I L],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A Q,k L F K,k L M G,k L M K,k L M T,k L O D,k E F F,k E E M,k J O S,k D B D,k G J I,k A O O,k E O J,k I G I,k I F M,k F G R,k E S R,k D E D]),
  ([P I L R],[k A A A,k A A B,k A A D,k A A I,k A A Q,k L F K,k L M G,k L M K,k L O D,k E F F,k J O S,k G J I,k B J D,k E O J,k B J B,k F G R,k E S R,k D E D]), ([P I L M,P B G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k L M G,k L M K,k L M S,k L O D,k L O E,k B M I,k E F F,k E O S,k A G J,k J O S,k F O K,k E F G,k F G O,k G K G,k G K M,k G K O,k G M B,k F F M,k B R D,k B I L,k E O D,k E T B,k F F R,k F I F,k A D E,k I F A,k G B L,k D F M,k G D K,k G O T,k D G Q,k E D I,k A E S,k J D B,k G D M]),
  ([P J K M,P L M R],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k L F K,k L M G,k L M K,k L M S,k L M T,k L O D,k E F K,k J O T,k D A O,k G J I,k B I S,k E O R,k F I M,k F I D,k J A T]), ([N A E F],[k A A B,k A A D,k A A J,k A A K,k A A M,k A A Q,k L F K,k L M S,k L M T,k L O F,k B D E,k E O A,k D A O,k B D D,k F J L,k D G E,k D G I,k F J F,k J F B]),
  ([N I L M],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F K,k L F S,k L M G,k L M K,k L M O,k L M S,k L M T,k L O E,k L O F,k L O J,k E E Q,k E F E,k E E M,k E O A,k E O T,k A G J,k E F K,k D B D,k A R J,k F O K,k E L O,k F B K,k G A E,k J I Q,k J O F,k B I S,k A R I,k J T K,k D T O,k F E L,k F A S,k B S R,k L O I,k F A T,k A O I,k D F M,k E G B,k E D E,k E M A,k A O G,k G O G,k G O T,k A I I,k A Q K,k F A G,k F A J,k E O I,k J D T,k J E A,k F A L,k E M J,k E M T,k J K B,k J K F,k I G G,k J O D,k F F D]), ([],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k L M G,k L O D,k L O E,k L O K,k E F F,k G J I,k L O G,k B I O,k A J O,k D E D,k B I L,k A J M,k E S O,k G D I,k A I G,k E O D,k G L S,k E T B])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))) (.node (.node (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15))) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))) (.node (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21))) (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.leaf rs25)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have he10 : EvalCl fn [N I L Q] := ⟨N I L Q, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 6 9 12 <;> first | rfl | exact absurd hv p9⟩
  have he11 : EvalCl fn [N E F G] := ⟨N E F G, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 3 4 5 <;> first | rfl | exact absurd hv p10⟩
  have he12 : EvalCl fn [P F G I] := ⟨P F G I, List.Mem.head _, p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1.main
