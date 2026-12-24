import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3`

Verified kernel-checked V16 Trie-LRAT refutation (1465 original clauses, 261
learned clauses, 8880 unit-propagation hints, max 90 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [P B D E], [P O R S], [N I L Q,N E F G], [P I L Q], [N E F J], [N F J K]]

private def sp0 : List (OrigSpec) := [
  .m2T A B D E, .m2T A B D F, .m3F A B D K, .m2F A B D L, .m3F A B D L, .m1T A B E F, .m3T A B E F, .m1F A B F G,
  .m1F A B F I, .m3T A B F J, .m2F A B G K, .m1T A D E F, .m2F A D E G, .m3F A D E L, .m2F A D G L, .m2F A D I L,
  .m3F A D L M, .m3F A D L Q, .m3F A D M Q, .m3F A E G L, .m3T A J K O, .m1T B D E F, .m3T B D E F, .m1T B D E G,
  .m3T B D E G, .m3T B D E I, .m1T B D E J, .m3T B D E L, .m1T B D F I, .m2T B D F J, .m1F B D G I, .m3F B D G L
]
private def sp1 : List (OrigSpec) := [
  .m2F B D I L, .m3F B D I L, .m3F B D L M, .m3F B D L Q, .m1T B E F I, .m1F B E G I, .m1T B E G I, .m2F B E G I,
  .m3F B E G I, .m3F B E G J, .m3F B E G L, .m2F B E I J, .m3T B E I K, .m1F B E I L, .m3F B E I L, .m3F B E I Q,
  .m3T B E I Q, .m3F B E L Q, .m1F B F G I, .m2F B F G I, .m2T B F G I, .m3F B F G I, .m3T B F G I, .m1F B F G J,
  .m2T B F G J, .m3F B F G J, .m3T B F G J, .m3T B F G K, .m3T B F G O, .m2T B F I J, .m3T B F I J, .m3T B F I K
]
private def sp2 : List (OrigSpec) := [
  .m3F B F J K, .m3T B F J M, .m3T B F J O, .m3T B F J R, .m2T B F O R, .m3T B J K M, .m3T B J K O, .m3F B L M Q,
  .m1T D E F I, .m1F D E G I, .m2F D E G I, .m3F D E G I, .m3F D E G J, .m2F D E G K, .m2F D E G L, .m3F D E G L,
  .m2F D E G Q, .m1F D E I J, .m1F D E I K, .m2F D E I K, .m3F D E I K, .m2F D E I L, .m3F D E I L, .m2F D E I M,
  .m3F D E I M, .m2F D E I Q, .m2F D E J K, .m3F D E J K, .m1F D E J Q, .m3F D E K M, .m2F D E K Q, .m3F D E K Q
]
private def sp3 : List (OrigSpec) := [
  .m1F D E L M, .m2F D E L M, .m3F D E L M, .m2F D E L O, .m3F D E L O, .m1F D E L Q, .m2F D E L Q, .m3F D E L Q,
  .m3F D E L R, .m1F D E M Q, .m2F D E Q R, .m2F D F G I, .m2T D F G I, .m3T D F G I, .m3T D F G J, .m2F D F G K,
  .m2T D F G K, .m3T D F G K, .m3T D F I J, .m2F D F J K, .m3F D F J K, .m3T D G I J, .m1F D G I K, .m2F D G I K,
  .m3F D G I K, .m1F D G I L, .m1F D G I M, .m2F D G I Q, .m3F D G I Q, .m2T D G J O, .m3T D G J O, .m1F D G J Q
]
private def sp4 : List (OrigSpec) := [
  .m3F D G K Q, .m2F D G O Q, .m3F D I K M, .m2T D I L Q, .m3F D I Q R, .m1F D L M Q, .m3F D L M Q, .m3F D L O Q,
  .m3F D L Q R, .m3F D L R S, .m3F D M O Q, .m1F E F G I, .m2F E F G I, .m3F E F G I, .m1T E F I J, .m3T E F I J,
  .m2F E F J K, .m3F E F J K, .m2T E G I J, .m3T E G I J, .m1F E G I K, .m2F E G I K, .m3F E G I K, .m2T E G I O,
  .m1F E G I Q, .m1F E G J K, .m2T E G Q R, .m1F E I J K, .m2F E I J K, .m3F E I J K, .m2T E I J M, .m2T E I J O
]
private def sp5 : List (OrigSpec) := [
  .m3T E I K O, .m2F E I K Q, .m3F E I K Q, .m3F E I L M, .m2T E I M O, .m2F E I M Q, .m2T E I Q R, .m1F E J L M,
  .m2T E K M O, .m1F E L M Q, .m2T E L M Q, .m3F E L M Q, .m1F E L M R, .m2F E L O Q, .m3F E L O Q, .m3F E L O R,
  .m1F E L Q R, .m1T E L Q R, .m2F E L Q R, .m2T E L Q R, .m3F E L Q R, .m1F E M O Q, .m3F E M O Q, .m2F E M Q R,
  .m3F E M Q R, .m2T F G I J, .m3T F G I J, .m1T F G I K, .m2T F G I K, .m3T F G I K, .m1F F G I L, .m1T F G I L
]
private def sp6 : List (OrigSpec) := [
  .m2T F G J K, .m3T F G J K, .m1T F G J O, .m2T F G J O, .m3T F G J O, .m3T F G K M, .m3F F I J K, .m2T F I J O,
  .m1F F I K L, .m1T F I K O, .m2F F J K L, .m3F F J K L, .m1F F J K O, .m3F F J L M, .m1F F J M O, .m3T F J M O,
  .m3T F J O Q, .m3T F O Q R, .m1T G I J K, .m2F G I J K, .m1T G I J L, .m1T G I J O, .m2T G I J O, .m3T G I J O,
  .m2T G I J Q, .m1F G I K L, .m2F G I K L, .m3F G I K L, .m2T G I K M, .m3T G I K M, .m3T G I K O, .m1F G I K Q
]
private def sp7 : List (OrigSpec) := [
  .m1T G I L M, .m2F G I L T, .m2T G I L T, .m3F G I L T, .m3T G I L T, .m2F G J K L, .m3F G J K L, .m3T G J K M,
  .m3T G J K O, .m1T G J L M, .m1T G J O Q, .m3T G K L M, .m2F G K M Q, .m2F G K O Q, .m3F G L M T, .m3F G L Q R,
  .m2T G M O S, .m3T G O Q R, .m2F G O Q T, .m3F G O Q T, .m2F I J K L, .m3F I J K L, .m2T I J K M, .m1F I J K O,
  .m1F I J K Q, .m1F I J K R, .m2F I J L M, .m2F I J L Q, .m2T I J M O, .m3F I J M O, .m1F I J O R, .m3T I K L M
]
private def sp8 : List (OrigSpec) := [
  .m1T I K L Q, .m2F I K L Q, .m1F I K M O, .m2T I K M O, .m2F I K M Q, .m3F I K M Q, .m2F I K O Q, .m3F I K O Q,
  .m1F I K O R, .m2T I K Q R, .m2F I K R S, .m2T I K R S, .m3F I K R S, .m1F I L M O, .m2T I L M O, .m2T I L M Q,
  .m3F I L M Q, .m3F I L M R, .m3F I L M T, .m1T I L O T, .m2T I L Q R, .m3T I L Q R, .m1F I M O R, .m3T I M O R,
  .m3T I M O S, .m2T I M R S, .m3T I O Q R, .m3T I O Q T, .m1T J K M O, .m2T J K M O, .m3F J K O Q, .m2T J K Q R
]
private def sp9 : List (OrigSpec) := [
  .m3T J K Q R, .m2T J L Q R, .m1F J M O R, .m2T J M O R, .m3F J M O R, .m3F J M O S, .m1T J M Q R, .m3T J M Q R,
  .m1T J M R S, .m3T J O Q R, .m2T J O R S, .m1T K L M Q, .m2F K L M Q, .m2T K L M Q, .m3T K L M Q, .m2T K L O Q,
  .m2T K L O S, .m2T K L Q R, .m2T K L R S, .m1F K M O Q, .m1T K M O Q, .m2F K M O Q, .m3T K M O Q, .m1F K M O R,
  .m2T K M O S, .m1T K M Q R, .m2T K M Q R, .m1T K M Q S, .m1T K O Q R, .m3T K O Q R, .m3T K O Q S, .m2F K O Q T
]
private def sp10 : List (OrigSpec) := [
  .m3F K O Q T, .m2T K O R S, .m2F K O R T, .m3F K O R T, .m1F L M O Q, .m2T L M O Q, .m1F L M O R, .m1F L M O S,
  .m2F L M Q R, .m2F L M R S, .m1T L O Q R, .m2T L O Q S, .m1T L O R S, .m1F L Q R S, .m2F L Q R S, .m3F L Q R S,
  .m1T M O Q R, .m2F M O Q R, .m3T M O Q R, .m3T M O Q S, .m2F M O Q T, .m3F M O Q T, .m2T M O R S, .m3T M O R S,
  .m2F M O R T, .m1F M O S T, .m2F M Q R S, .m3F M Q R S, .m2F M R S T, .m3F M R S T, .m2F O Q R S, .m3F O Q R S
]
private def sp11 : List (OrigSpec) := [
  .m1T O R S T, .m3T O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F, .k5 A B D E I, .k5 A B D I J, .k5 A B E G J,
  .k5 A B E I J, .k5 A B F G J, .k5 A B F G O, .k5 A B F G R, .k5 A B F I J, .k5 A B F J M, .k5 A B F J O, .k5 A B F J R,
  .k5 A B F J S, .k5 A B F K O, .k5 A B F L O, .k5 A B G I J, .k5 A B G K O, .k5 A B J K O, .k5 A D E F I, .k5 A D E F M,
  .k5 A D E F O, .k5 A D E G I, .k5 A D E G J, .k5 A D E G K, .k5 A D E I J, .k5 A D E I K, .k5 A D E J O, .k5 A D E L M
]
private def sp12 : List (OrigSpec) := [
  .k5 A D E L O, .k5 A D E M Q, .k5 A D F G J, .k5 A D F G M, .k5 A D F G O, .k5 A D F I J, .k5 A D F J M, .k5 A D F J O,
  .k5 A D F J R, .k5 A D F K O, .k5 A D G I J, .k5 A D I M O, .k5 A E G I J, .k5 A F G I J, .k5 A F G J M, .k5 A F G L O,
  .k5 A F I K O, .k5 A F J R S, .k5 A J K M R, .k5 A J K R S, .k5 A J O R S, .k5 B D E F I, .k5 B D E F M, .k5 B D E F O,
  .k5 B D E G J, .k5 B D E G K, .k5 B D E G M, .k5 B D E G O, .k5 B D E I J, .k5 B D E I K, .k5 B D E I M, .k5 B D E I O
]
private def sp13 : List (OrigSpec) := [
  .k5 B D E J M, .k5 B D E J O, .k5 B D E J Q, .k5 B D E J R, .k5 B D E K M, .k5 B D E K O, .k5 B D E L M, .k5 B D E L O,
  .k5 B D E L Q, .k5 B D E M O, .k5 B D E M Q, .k5 B D E Q R, .k5 B D F G J, .k5 B D F G M, .k5 B D F G O, .k5 B D F I J,
  .k5 B D F J M, .k5 B D F J O, .k5 B D F J R, .k5 B D F K M, .k5 B D F K O, .k5 B D G I J, .k5 B D G J M, .k5 B D G J O,
  .k5 B D G K M, .k5 B D G K O, .k5 B D I J M, .k5 B D I J O, .k5 B D I K M, .k5 B D I K O, .k5 B D I L O, .k5 B D I M O
]
private def sp14 : List (OrigSpec) := [
  .k5 B D J M O, .k5 B D J O S, .k5 B D J Q R, .k5 B D L M Q, .k5 B D L Q R, .k5 B D L Q S, .k5 B E G I J, .k5 B E G I K,
  .k5 B E G J M, .k5 B E G J O, .k5 B E G J Q, .k5 B E I J M, .k5 B E I J O, .k5 B E I K M, .k5 B E I K O, .k5 B E I L O,
  .k5 B E I M O, .k5 B E I M Q, .k5 B E K M O, .k5 B E L M O, .k5 B E Q R T, .k5 B F G I J, .k5 B F G I K, .k5 B F G J M,
  .k5 B F G J O, .k5 B F G J R, .k5 B F G K O, .k5 B F G M O, .k5 B F G Q R, .k5 B F I J M, .k5 B F I J O, .k5 B F I J Q
]
private def sp15 : List (OrigSpec) := [
  .k5 B F I K M, .k5 B F I K O, .k5 B F I K R, .k5 B F I L O, .k5 B F I M Q, .k5 B F I Q R, .k5 B F J M O, .k5 B F J M R,
  .k5 B F J O R, .k5 B F J O S, .k5 B F J O T, .k5 B F J Q R, .k5 B F J R S, .k5 B F K M O, .k5 B F K M R, .k5 B F M R S,
  .k5 B F O R S, .k5 B G I K M, .k5 B G I K O, .k5 B G I L O, .k5 B G J K M, .k5 B G J K O, .k5 B G J L O, .k5 B G J M O,
  .k5 B G K M O, .k5 B G K O S, .k5 B G M O S, .k5 B I J M O, .k5 B I K M O, .k5 B I L M O, .k5 B I L M Q, .k5 B I L Q R
]
private def sp16 : List (OrigSpec) := [
  .k5 B J K M O, .k5 B J K M R, .k5 B J K Q R, .k5 B J K R S, .k5 B J M R S, .k5 B J O R S, .k5 D F J M O, .k5 D G I J M,
  .k5 D G I J O, .k5 D G I K M, .k5 D G I K O, .k5 D G I L M, .k5 D G I L O, .k5 D G J K O, .k5 D G J O Q, .k5 D G K M O,
  .k5 D G K O S, .k5 D G K Q R, .k5 D G K R S, .k5 D I K M O, .k5 D I K Q R, .k5 D J K Q R, .k5 D L M Q R, .k5 E G I J M,
  .k5 E G I J O, .k5 E G I K O, .k5 E G I M O, .k5 E G I R S, .k5 E G J R S, .k5 E I J M O, .k5 E I J Q R, .k5 E I K L M
]
private def sp17 : List (OrigSpec) := [
  .k5 E I K M O, .k5 E I K M R, .k5 E I K O S, .k5 E I K Q R, .k5 E L O Q S, .k5 E L O Q T, .k5 E L O R S, .k5 E M R S T,
  .k5 F G I J M, .k5 F G I J O, .k5 F G I J Q, .k5 F G I J R, .k5 F G I K M, .k5 F G I K O, .k5 F G I K R, .k5 F G I L M,
  .k5 F G I L O, .k5 F G I L R, .k5 F G I M O, .k5 F G I M Q, .k5 F G I Q R, .k5 F G I R S, .k5 F G J K R, .k5 F G J M O,
  .k5 F G J O S, .k5 F G J Q R, .k5 F G J R S, .k5 F G K M O, .k5 F G K M R, .k5 F G K O S, .k5 F G K Q R, .k5 F G K R S
]
private def sp18 : List (OrigSpec) := [
  .k5 F G L M Q, .k5 F G L O S, .k5 F G M O S, .k5 F G M O T, .k5 F G M Q R, .k5 F G O R S, .k5 F G O S T, .k5 F I K L M,
  .k5 F I K M O, .k5 F I K M R, .k5 F I K O S, .k5 F I K Q R, .k5 F I K R S, .k5 F I L Q R, .k5 F I M Q R, .k5 F I O R S,
  .k5 F J M O S, .k5 F J M O T, .k5 F J M Q R, .k5 F J M R S, .k5 F J O Q R, .k5 F J O Q S, .k5 F J O R S, .k5 F K L M Q,
  .k5 F K M O S, .k5 F K M R S, .k5 F K O Q S, .k5 F M O Q S, .k5 F M O Q T, .k5 F M O R S, .k5 F O R S T, .k5 G I J M O
]
private def sp19 : List (OrigSpec) := [
  .k5 G I K L M, .k5 G I K M O, .k5 G I K M Q, .k5 G I K O S, .k5 G I K Q R, .k5 G I K R S, .k5 G I L M O, .k5 G I L M Q,
  .k5 G I L Q R, .k5 G I L R S, .k5 G I M O T, .k5 G I M Q R, .k5 G I M R S, .k5 G I O Q R, .k5 G I O Q S, .k5 G I O R S,
  .k5 G I R S T, .k5 G J K M O, .k5 G J K M Q, .k5 G J K M R, .k5 G J K Q R, .k5 G J K R S, .k5 G J M Q R, .k5 G J M R S,
  .k5 G J O R S, .k5 G K L M O, .k5 G K L M Q, .k5 G K L Q R, .k5 G K M Q R, .k5 G K O Q S, .k5 G K O R S, .k5 G K O S T
]
private def sp20 : List (OrigSpec) := [
  .k5 G L M Q R, .k5 G L O Q S, .k5 G L O R S, .k5 G M O Q T, .k5 G M O R S, .k5 G O R S T, .k5 I K L M O, .k5 I K L M Q,
  .k5 I K M Q R, .k5 I K M R S, .k5 I K O Q S, .k5 I K O R S, .k5 I L M Q R, .k5 I L O Q R, .k5 I L O Q S, .k5 I L O Q T,
  .k5 I L O R S, .k5 I L O S T, .k5 I L Q S T, .k5 I L R S T, .k5 I M O Q T, .k5 I O R S T, .k5 J K M O S, .k5 J K M Q R,
  .k5 J K M R S, .k5 J K O Q R, .k5 J K O Q S, .k5 J K O Q T, .k5 J K O R S, .k5 J K Q R T, .k5 J K R S T, .k5 J M O Q R
]
private def sp21 : List (OrigSpec) := [
  .k5 J M O Q S, .k5 J M O Q T, .k5 J M O R S, .k5 J M Q R T, .k5 J M R S T, .k5 J O R S T, .k5 K L M Q R, .k5 K L M S T,
  .k5 K L R S T, .k5 K M O Q R, .k5 K M O R S, .k5 K O R S T, .k5 M O R S T, .k6 A B D G I K, .k6 A B D G I L, .k6 A B D G K L,
  .k6 A B D G L Q, .k6 A B D G L S, .k6 A B D G L T, .k6 A B D I K L, .k6 A B D I L M, .k6 A B D I L S, .k6 A B D I L T, .k6 A B D I R S,
  .k6 A B D J K L, .k6 A B D L M Q, .k6 A B D L M S, .k6 A B D L M T, .k6 A B D L O Q, .k6 A B D L Q R, .k6 A B D L Q S, .k6 A B D L Q T
]
private def sp22 : List (OrigSpec) := [
  .k6 A B D L R S, .k6 A B D L R T, .k6 A B D L S T, .k6 A B D M S T, .k6 A B D Q R S, .k6 A B D Q S T, .k6 A B E G I K, .k6 A B E G I L,
  .k6 A B E G K L, .k6 A B E G L Q, .k6 A B E G L S, .k6 A B E G Q T, .k6 A B E I K L, .k6 A B E I L M, .k6 A B E I L S, .k6 A B E I L T,
  .k6 A B E I R S, .k6 A B E J K L, .k6 A B E K Q T, .k6 A B E L M Q, .k6 A B E L M S, .k6 A B E L M T, .k6 A B E L O Q, .k6 A B E L Q S,
  .k6 A B E L Q T, .k6 A B E L R S, .k6 A B E Q R S, .k6 A B F G I K, .k6 A B F G I L, .k6 A B F G K L, .k6 A B F I K L, .k6 A B F I K Q
]
private def sp23 : List (OrigSpec) := [
  .k6 A B F I L M, .k6 A B F J K L, .k6 A B G I K L, .k6 A B G K M Q, .k6 A B L Q R S, .k6 A D E F J K, .k6 A D E G I L, .k6 A D E I K L,
  .k6 A D E I K Q, .k6 A D E I L M, .k6 A D E I L S, .k6 A D E I L T, .k6 A D E I M O, .k6 A D E I O Q, .k6 A D E I O R, .k6 A D E J K L,
  .k6 A D E K M Q, .k6 A D E L M Q, .k6 A D E L M S, .k6 A D E L M T, .k6 A D E L O Q, .k6 A D E L O R, .k6 A D E L Q S, .k6 A D E L Q T,
  .k6 A D E L R S, .k6 A D E L R T, .k6 A D E L S T, .k6 A D E M S T, .k6 A D E Q R S, .k6 A D G L M T, .k6 A D I J K L, .k6 A D L M Q T
]
private def sp24 : List (OrigSpec) := [
  .k6 A D L Q R S, .k6 A D L Q S T, .k6 A D M Q R S, .k6 A D Q R S T, .k6 A E F J K L, .k6 A E G K M Q, .k6 A E G K Q T, .k6 A E G L M T,
  .k6 A E G L R S, .k6 A E L Q R S, .k6 A F G I L T, .k6 A G L Q R S, .k6 A I L R S T, .k6 A L M O R T, .k6 A L M Q R S, .k6 A L Q R S T,
  .k6 A M Q R S T, .k6 B D L Q R S, .k6 B D Q R S T, .k6 B E F J K L, .k6 B E G I K L, .k6 B E G J K L, .k6 B E L M Q T, .k6 B F G I K L,
  .k6 B F G I L M, .k6 B F G I L T, .k6 B F G J K L, .k6 B F J K L R, .k6 B F J K L S, .k6 B F J K M Q, .k6 B F K O R T, .k6 B L Q R S T
]
private def sp25 : List (OrigSpec) := [
  .k6 D E F J K L, .k6 D E G I K L, .k6 D E G I L M, .k6 D E G I L S, .k6 D E G I L T, .k6 D E G J K L, .k6 D E G L M T, .k6 D E G L S T,
  .k6 D E I J K L, .k6 D E I K M Q, .k6 D E I K Q T, .k6 D E I K R S, .k6 D E I L M S, .k6 D E I L M T, .k6 D E I L R S, .k6 D E I L R T,
  .k6 D E I L S T, .k6 D E I M R S, .k6 D E I Q R S, .k6 D E K M Q T, .k6 D E K M R T, .k6 D E K O R T, .k6 D E L M O Q, .k6 D E L M Q T,
  .k6 D E L M R S, .k6 D E L O Q T, .k6 D E L O R T, .k6 D E L O S T, .k6 D E L Q R S, .k6 D E L R S T, .k6 D E M Q R S, .k6 D E Q R S T
]
private def sp26 : List (OrigSpec) := [
  .k6 D F G I K L, .k6 D F G I L M, .k6 D F G I L S, .k6 D F G I L T, .k6 D F G J K L, .k6 D F G L M T, .k6 D F I J K L, .k6 D F I K M Q,
  .k6 D F I L M T, .k6 D F J O S T, .k6 D F K M Q T, .k6 D F K M R T, .k6 D G I K M Q, .k6 D G I K Q T, .k6 D G I K R S, .k6 D G I L M T,
  .k6 D G K M Q T, .k6 D G K O R T, .k6 D G L Q R S, .k6 D G L R S T, .k6 D G Q R S T, .k6 D I J K L R, .k6 D I J K L S, .k6 D I J Q R S,
  .k6 D I K M Q T, .k6 D I K M R T, .k6 D I K O Q T, .k6 D I K O R T, .k6 D I K Q R S, .k6 D I L R S T, .k6 D I M Q R S, .k6 D J K M Q T
]
private def sp27 : List (OrigSpec) := [
  .k6 D L M O R T, .k6 D L M O S T, .k6 D L M Q R S, .k6 D L Q R S T, .k6 D M Q R S T, .k6 E F G I K L, .k6 E F G I L M, .k6 E F G I L S,
  .k6 E F G I L T, .k6 E F G J K L, .k6 E F G K O R, .k6 E F G L M T, .k6 E F G L Q T, .k6 E F I J K L, .k6 E F I K M Q, .k6 E F I K Q T,
  .k6 E F I K R T, .k6 E F I M O R, .k6 E F I M R S, .k6 E F J K L R, .k6 E F J K L S, .k6 E F J K L T, .k6 E F J K M O, .k6 E F J K M Q,
  .k6 E F J K O Q, .k6 E F J K O R, .k6 E F J K O S, .k6 E F J K Q S, .k6 E F J K Q T, .k6 E F J K R S, .k6 E F J L O R, .k6 E F J M O Q
]
private def sp28 : List (OrigSpec) := [
  .k6 E F J O R T, .k6 E F J O S T, .k6 E F K M Q T, .k6 E F K O Q T, .k6 E F M O S T, .k6 E G I K M Q, .k6 E G J O Q T, .k6 E G K M Q T,
  .k6 E G K O R T, .k6 E G L O R T, .k6 E G Q R S T, .k6 E I J K L Q, .k6 E I J K L S, .k6 E I J M O Q, .k6 E I J O R T, .k6 E I J R S T,
  .k6 E I K M O Q, .k6 E I K M Q T, .k6 E I K M R T, .k6 E I K O R T, .k6 E I K Q R S, .k6 E I K R S T, .k6 E I L R S T, .k6 E L M O Q T,
  .k6 E L M Q R S, .k6 E L Q R S T, .k6 E M Q R S T, .k6 F G I K R S, .k6 G I K O R T, .k6 G I K Q R S, .k6 G J M O S T, .k6 G K Q R S T
]
private def sp29 : List (OrigSpec) := [
  .k6 G L Q R S T, .k6 I J K L Q T, .k6 I J K O Q T, .k6 I J K O R T, .k6 I J Q R S T, .k6 I K Q R S T, .k6 K M Q R S T, .k6 K O Q R S T,
  .k6 L M Q R S T, .k6 M O Q R S T, .j44 A G D E B F, .j44 A I D E B F, .j44 A I D E F G, .j44 A J D F B G, .j44 A K D E B F, .j44 A L D E J K,
  .j35 A L B F G K, .j35 A L D B E G, .j35 A L D B E I, .j35 A L D B F I, .j35 A L D B F K, .j35 A L E B F G, .j35 A L E D F I, .j44 A M D E J K,
  .j44 A M I K F J, .j35 A M D F G L, .j35 A M L B D I, .j35 A M L B D K, .j35 A M L B F I, .j35 A M L B G I, .j35 A M L D E I, .j35 A M L D E K
]
private def sp30 : List (OrigSpec) := [
  .j35 A Q D E L O, .j35 A Q D F G L, .j35 A Q L B D G, .j35 A Q L B D I, .j35 A Q L B D K, .j35 A Q L B D O, .j35 A Q L B E K, .j35 A Q L B I K,
  .j35 A Q L B K O, .j35 A Q L B L O, .j35 A Q L D E I, .j35 A Q L D E K, .j35 A Q L D G K, .j35 A Q L D G M, .j35 A Q L G K O, .j35 A Q L I K O,
  .j35 A Q M B D I, .j35 A Q M B D K, .j35 A Q M B D L, .j35 A Q M B E I, .j35 A Q M D E L, .j44 B I D E F G, .j44 B J D I F G, .j44 B J G I E F,
  .j44 B K D E F G, .j44 B K D E F I, .j44 B K D E F J, .j44 B K D E G I, .j44 B K D G F J, .j44 B K D I E G, .j44 B K D I F G, .j44 B K D I F J
]
private def sp31 : List (OrigSpec) := [
  .j44 B K E I F J, .j44 B L D E E G, .j44 B L D E F I, .j44 B L D E G I, .j44 B L D E G J, .j44 B L D E G K, .j44 B L D E J K, .j35 B L D E G K,
  .j35 B L D E I K, .j35 B L D F G I, .j35 B L D F G K, .j35 B L D F I K, .j35 B L D F J K, .j35 B L D G J K, .j35 B L D I J K, .j44 B M D E F I,
  .j44 B M D G F J, .j44 B M D I F J, .j44 B M D K F G, .j44 B M D K F I, .j44 B M D K F J, .j44 B M D L J K, .j44 B M G K F J, .j35 B M L F J K,
  .j44 B O D E F J, .j44 B O D I F J, .j44 B O D J E G, .j44 B O D K F J, .j35 B O D F J M, .j35 B O K F J M, .j35 B O L F J M, .j44 B Q D L G K
]
private def sp32 : List (OrigSpec) := [
  .j44 B Q D L G M, .j35 B Q D E G L, .j35 B Q D E L O, .j35 B Q D F I O, .j35 B Q D F L M, .j35 B Q L E I K, .j35 B Q L E I M, .j35 B Q L F G I,
  .j35 B Q L F G K, .j35 B Q L F G O, .j35 B Q L F I K, .j35 B Q L F K M, .j44 B T O R I L, .j44 D J G I E F, .j44 D J G I E G, .j44 D K G I F J,
  .j35 D L E F G I, .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G I K, .j35 D L E I J K, .j35 D L I F J K, .j44 D M G K E I, .j44 D M G K F J,
  .j44 D M I K F J, .j44 D M I K G J, .j35 D M L E G I, .j35 D M L E G K, .j35 D M L E I K, .j35 D M L F G I, .j35 D M L F G J, .j35 D M L F G K
]
private def sp33 : List (OrigSpec) := [
  .j35 D M L F I K, .j35 D M L F J K, .j44 D O G K F J, .j44 D O G M F J, .j44 D O I K F J, .j44 D O K M F J, .j44 D O L M F J, .j35 D O K E F J,
  .j35 D O K F J M, .j35 D O L F G J, .j35 D O L F J M, .j44 D Q I M E J, .j44 D Q I M E K, .j44 D Q L M E J, .j44 D Q L M E K, .j44 D Q L M G J,
  .j35 D Q E E L M, .j35 D Q E G K M, .j35 D Q I E K M, .j35 D Q I G J M, .j35 D Q I G K M, .j35 D Q L E F J, .j35 D Q L E G I, .j35 D Q L E G K,
  .j35 D Q L E G L, .j35 D Q L E G M, .j35 D Q L E I K, .j35 D Q L E I M, .j35 D Q L E I O, .j35 D Q L E J K, .j35 D Q L E K M, .j35 D Q L E L M
]
private def sp34 : List (OrigSpec) := [
  .j35 D Q L E L O, .j35 D Q L E M O, .j35 D Q L F G I, .j35 D Q L F G K, .j35 D Q L F I K, .j35 D Q L F J K, .j35 D Q L F J M, .j35 D Q L F K M,
  .j35 D Q L G I K, .j35 D Q L G I M, .j35 D Q L G I O, .j35 D Q L G J M, .j35 D Q L G K M, .j35 D Q L G K O, .j35 D Q L G M O, .j35 D Q L I J O,
  .j35 D Q L I K M, .j35 D Q L I K O, .j35 D Q L I M O, .j35 D Q L K M O, .j35 D Q M E G K, .j35 D Q M E I K, .j35 D Q M E L O, .j35 D Q M F I K,
  .j35 D Q M G I K, .j35 D Q M G K O, .j44 D R G Q E G, .j44 D R G Q J M, .j44 D R G Q J O, .j44 D R G Q K O, .j44 D R I K G J, .j44 D R I Q E I
]
private def sp35 : List (OrigSpec) := [
  .j44 D R I Q E K, .j44 D R I Q G J, .j44 D R I Q G K, .j44 D R K Q G I, .j44 D R L M G J, .j44 D R L Q E O, .j44 D R L Q G J, .j44 D R L Q I O,
  .j44 D R L Q K O, .j35 D R I G J M, .j35 D R L E I J, .j35 D R L F G I, .j35 D R L F J K, .j35 D R L F J M, .j35 D R L G J M, .j35 D R L I J M,
  .j35 D R L I K M, .j35 D R L I K O, .j35 D R Q E I K, .j35 D R Q E K M, .j35 D R Q E L O, .j35 D R Q F I K, .j35 D R Q G I K, .j35 D S L E I M,
  .j35 D S L G I R, .j35 D S L G K R, .j35 D S L I J R, .j35 D S L I K O, .j35 D S L I K R, .j35 D S L I M R, .j35 D S M I K R, .j35 D S Q E K R
]
private def sp36 : List (OrigSpec) := [
  .j35 D S Q M Q R, .j44 E K F I F J, .j44 E K G I F J, .j35 E L F F J K, .j35 E L G F J K, .j35 E L I F J K, .j35 E L J F J K, .j44 E M G I F J,
  .j44 E M G K F J, .j44 E M I J F G, .j44 E M I K F J, .j44 E M I K G J, .j35 E M I F J K, .j35 E M L F G I, .j35 E M L F G J, .j35 E M L F G K,
  .j35 E M L F I K, .j35 E M L F J K, .j35 E M L G I K, .j35 E M L I J K, .j44 E O G J F M, .j44 E O G K F J, .j44 E O G K F M, .j44 E O G L F J,
  .j44 E O G M F J, .j44 E O I J F M, .j44 E O I K F G, .j44 E O I K F J, .j44 E O I K F K, .j44 E O I K F M, .j44 E O I K J M, .j44 E O I L F J
]
private def sp37 : List (OrigSpec) := [
  .j44 E O I M F J, .j44 E O K M F G, .j44 E O K M F J, .j44 E O L M F J, .j35 E O L F G I, .j35 E O L F G J, .j35 E O L F G M, .j35 E O L F I K,
  .j35 E O L F J K, .j35 E O L F J M, .j35 E O L G J M, .j35 E O L I J M, .j35 E O M F J K, .j44 E Q G K F O, .j44 E Q I J F O, .j44 E Q I K F O,
  .j44 E Q I M F J, .j44 E Q I M F O, .j44 E Q K M F O, .j44 E Q L M F G, .j44 E Q L M F I, .j44 E Q L M F J, .j44 E Q L M F O, .j44 E Q L M G J,
  .j44 E Q L M I K, .j35 E Q I F G I, .j35 E Q I F J K, .j35 E Q I F K M, .j35 E Q L F G I, .j35 E Q L F G J, .j35 E Q L F G K, .j35 E Q L F G O
]
private def sp38 : List (OrigSpec) := [
  .j35 E Q L F I K, .j35 E Q L F J K, .j35 E Q L F J M, .j35 E Q L F J O, .j35 E Q L F K M, .j35 E Q L F K O, .j35 E Q L F M O, .j35 E Q L G I K,
  .j35 E Q L G I M, .j35 E Q L G J M, .j35 E Q L G J O, .j35 E Q L G K M, .j35 E Q L G K O, .j35 E Q L G L M, .j35 E Q L G M O, .j35 E Q L I J M,
  .j35 E Q L I J O, .j35 E Q L I K M, .j35 E Q L I K O, .j35 E Q L J M O, .j35 E Q L K M O, .j35 E Q M F I K, .j35 E Q M F I O, .j35 E Q M F J K,
  .j44 E R G I F O, .j44 E R G K F O, .j44 E R G Q F J, .j44 E R G Q F O, .j44 E R I J F O, .j44 E R I K F O, .j44 E R I K G O, .j44 E R I M F O
]
private def sp39 : List (OrigSpec) := [
  .j44 E R I Q F J, .j44 E R I Q F O, .j44 E R I Q G K, .j44 E R I Q J M, .j44 E R I Q K M, .j44 E R J Q F O, .j44 E R K M F O, .j44 E R K Q F J,
  .j44 E R K Q F O, .j44 E R K Q I J, .j44 E R K Q I O, .j44 E R L M G J, .j44 E R L Q F G, .j44 E R L Q F J, .j44 E R L Q F M, .j44 E R L Q F O,
  .j44 E R L Q G J, .j44 E R L Q G O, .j44 E R L Q I J, .j44 E R L Q I O, .j44 E R L Q J O, .j44 E R L Q K O, .j44 E R L Q L O, .j44 E R M Q F O,
  .j35 E R I F J M, .j35 E R K F G O, .j35 E R L F J K, .j35 E R L F J M, .j35 E R L F J O, .j35 E R L F K M, .j35 E R L F K O, .j35 E R L G I L
]
private def sp40 : List (OrigSpec) := [
  .j35 E R L I J O, .j35 E R L I K O, .j35 E R L J M O, .j35 E R M I J O, .j35 E R M L M O, .j35 E R Q F G I, .j35 E R Q F G O, .j35 E R Q F I K,
  .j35 E R Q F I L, .j35 E R Q F J K, .j35 E R Q F J M, .j35 E R Q F J O, .j35 E R Q F L O, .j35 E R Q G I K, .j35 E R Q G J M, .j35 E R Q G K M,
  .j35 E R Q G K O, .j35 E R Q G L O, .j35 E R Q I J O, .j35 E R Q I K O, .j35 E R Q J M O, .j35 E R Q L M O, .j44 E S K R G M, .j44 E S L Q J R,
  .j44 E S L Q Q R, .j44 E S M O F J, .j44 E S O R I K, .j35 E S L I K R, .j35 E S L J Q R, .j35 E S M I K R, .j44 E T Q R J O, .j44 F O G L J K
]
private def sp41 : List (OrigSpec) := [
  .j44 F O L M J K, .j44 F Q G L J O, .j44 F Q I K J O, .j44 F Q I L J K, .j44 F Q I L J O, .j44 F R I M J K, .j44 F T O R G I, .j44 G L I K J K,
  .j44 G M I L J K, .j44 G O I J J M, .j44 G O I K J M, .j44 G O I L J M, .j44 G O L M J K, .j44 G Q I K J O, .j44 G Q I K M O, .j44 G Q I L J K,
  .j44 G Q I L J M, .j44 G Q I L J O, .j44 G Q I L K M, .j44 G Q I L K O, .j44 G Q I M J O, .j44 G Q J K M O, .j44 G Q L M J O, .j44 G Q L M K O,
  .j35 G Q L I K M, .j35 G Q L I K O, .j35 G Q L K M O, .j44 G R I K J O, .j44 G R I L J M, .j44 G R I L J O, .j44 G R I M J O, .j44 G R I Q J M
]
private def sp42 : List (OrigSpec) := [
  .j44 G R I Q J O, .j44 G R I Q K O, .j44 G R K M J O, .j44 G R K Q J M, .j44 G R K Q J O, .j44 G R L Q I K, .j44 G R L Q J O, .j44 G R L Q K O,
  .j35 G R L I K O, .j44 G S I L K R, .j35 G S L I K R, .j35 G S L K M R, .j35 G S L K Q R, .j44 G T I L O R, .j35 G T I J R S, .j35 G T L I K Q,
  .j35 G T L K M Q, .j35 G T L K O Q, .j35 G T L M O S, .j35 G T L Q R S, .j44 I O L M J K, .j35 I O L J K M, .j44 I Q K M J O, .j44 I Q L M J K,
  .j44 I Q L M J O, .j44 I Q L M K O, .j35 I Q K J M O, .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J K O, .j35 I Q L J M O, .j35 I Q L K M O
]
private def sp43 : List (OrigSpec) := [
  .j44 I R K M J O, .j44 I R K Q J M, .j44 I R K Q J O, .j44 I R K Q M O, .j44 I R L M J O, .j44 I R L M K Q, .j44 I R L Q J K, .j44 I R L Q J L,
  .j44 I R L Q J M, .j44 I R L Q J O, .j44 I R L Q K M, .j44 I R L Q K O, .j44 I R M Q J O, .j44 I R O Q J M, .j35 I R L J M O, .j35 I R L K M O,
  .j44 I S L M K R, .j44 I S L M Q R, .j44 I S L Q K R, .j44 I S M Q J O, .j35 I S L J Q R, .j35 I S L K M R, .j35 I S L K Q R, .j35 I S L M Q R,
  .j44 I T L S J O, .j44 I T O R R S, .j44 I T R S M O, .j35 I T L J K L, .j35 I T L J O R, .j35 I T L J O S, .j35 I T L J R S, .j35 I T L K M Q
]
private def sp44 : List (OrigSpec) := [
  .j35 I T L K M R, .j35 I T L K O Q, .j35 I T L K O R, .j35 I T L K O S, .j35 I T L K Q S, .j35 I T L K R S, .j35 I T L M O S, .j35 I T L M R S,
  .j35 I T L Q R S, .j44 J R K Q M O, .j44 J R L Q M O, .j44 J T K Q O S, .j44 J T L M O S, .j44 J T L M R S, .j44 J T L Q R S, .j44 J T M Q O R,
  .j44 J T M Q O S, .j44 J T M Q R S, .j44 J T O R R S, .j44 J T R S M O, .j44 K R L Q M O, .j44 K S L M Q R, .j35 K S L M Q R, .j44 K T L M O Q,
  .j44 K T L M O R, .j44 K T L M O S, .j44 K T L M R S, .j44 K T L Q O R, .j44 K T L Q O S, .j44 K T L Q R S, .j44 K T L S M O, .j44 K T L S Q R
]
private def sp45 : List (OrigSpec) := [
  .j44 K T M Q O R, .j44 K T M Q O S, .j44 K T M Q R S, .j44 K T O Q R S, .j44 K T O R R S, .j44 K T R S M O, .j35 K T L M O Q, .j35 K T L M O R,
  .j35 K T L M O S, .j35 K T L M R S, .j35 K T L Q R S, .j35 L T M Q R S, .j35 L T Q M O S, .j35 L T Q M R S, .j35 L T R Q R S, .j35 L T S M Q R,
  .j35 L T S Q R S, .j44 M S O R Q R, .j44 M T O Q Q R, .j44 M T O Q R S, .j44 M T O R R S, .j35 M T S Q R S, .j44 O T R S Q R, .j35 O T R Q R S,
  .j35 O T S Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.node (.leaf sp3) (.leaf sp4)))) (.node (.node (.leaf sp5) (.node (.leaf sp6) (.leaf sp7))) (.node (.leaf sp8) (.node (.leaf sp9) (.leaf sp10))))) (.node (.node (.node (.leaf sp11) (.node (.leaf sp12) (.leaf sp13))) (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16)))) (.node (.node (.leaf sp17) (.node (.leaf sp18) (.leaf sp19))) (.node (.leaf sp20) (.node (.leaf sp21) (.leaf sp22)))))) (.node (.node (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.node (.leaf sp26) (.leaf sp27)))) (.node (.node (.leaf sp28) (.node (.leaf sp29) (.leaf sp30))) (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33))))) (.node (.node (.node (.leaf sp34) (.node (.leaf sp35) (.leaf sp36))) (.node (.leaf sp37) (.node (.leaf sp38) (.leaf sp39)))) (.node (.node (.leaf sp40) (.node (.leaf sp41) (.leaf sp42))) (.node (.leaf sp43) (.node (.leaf sp44) (.leaf sp45))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N G J O,N D G J,P L M T,N B D J,N L M Q,P G J Q],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k A K O,k B Q F,k D B O,k A S D,k B I O,k E D R,k F L D,k A K M,k A D F,k D L O,k B J B,k F A J,k B G B,k A M F,k B M Q,k E E M,k D J E,k G I G,k D O O,k D B G]), ([N D G I,P G J O,N K Q R,N L M Q,P K O Q,N A M Q,P D G L,P L M T],[k A A D,k A A E,k A A G,k A A J,k A A K,k A A O,k B L J,k B Q D,k B E O,k D K J,k B I O,k F B M,k E A M,k A D G,k A D Q,k B E M,k B I Q,k B J B,k G F E,k G F F,k B F A,k D O Q,k D Q K,k D I B,k D B Q,k F M D,k F D K]),
  ([N G I K,N I K O,N A D E,N F G J,P E I K,P K Q T,N B D L,P G I L,N K Q R],[k A A D,k A A O,k D E M,k D J B,k A Q I,k E T I,k E E J,k A L Q,k B J I,k E J Q,k E O K,k B S S]), ([P G I K,P E G I,N B D L,N K Q R,N A D E,P D G I,P K Q T],[k A A A,k A A B,k A A D,k A A M,k E G M,k B A D,k A A L,k D G K,k B A B,k A L K,k E D S,k E J D,k E T K,k E J M,k B S D,k B J L,k E O J]),
  ([N F G I,N G I K,N L M Q,P D G I,P L M T,P K O Q,P F G L],[k D E M,k A J L,k A Q Q,k G I I,k E G G]), ([P G I L,N G I K,N F G J,N A D E,P K Q T,N B D L,N K Q R,P F J O,P K O Q,N L M Q,P D G I,P L M T],[k A A O,k E G Q,k G I I,k F M K,k G Q K]),
  ([N G L M,N A D E,N F G J,P L M T,P K Q T,N B D L,N K Q R,P F J O,P K O Q,N L M Q,P D G I],[k A A B,k A A D,k A A E,k A A I,k A A J,k A A O,k A A Q,k D F R,k G F F,k A Q I,k B E O,k D K J,k F M Q,k E B B,k F M D,k B E Q,k A B K,k E T F,k B G B,k B L D,k B R E,k G Q L,k G Q M,k G Q O,k D J E,k E E M,k E G G,k E S D,k B T A,k B J I,k E O K]), ([P F J O,P D G I,N F G J,P K Q T,N K Q R,P K O Q,N L M Q,P L M T,N G L O,P D E L,P D E M],[k A A B,k A A D,k A A E,k A A I,k A A J,k A A O,k A A Q,k B E O,k F M F,k F M Q,k E D A,k E D R,k B E Q,k A D D,k B J B,k B G B,k B O L,k F O A,k A I S,k E A A,k D Q K,k G Q Q,k E B F,k E G D,k B L L,k B L Q,k G Q L,k G Q O,k D E R,k D J E,k E O L,k E E M]),
  ([P G J O,N L M Q,P O Q T,N F G J,N K Q R,P K O Q,N G L O,P D E L,P D E M,N A M Q],[k A A B,k A A E,k A A G,k A A J,k A A K,k A A O,k A A Q,k B F R,k G M F,k B I O,k F L B,k B F Q,k B I Q,k A G O,k G Q J,k G Q R,k D I B,k E L E,k G F E,k B M G,k E E E]), ([P M Q R,P M O Q,P O Q T,N G L O,P R S T],[k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k E B R,k E M J,k E O G,k E O I,k A A L,k E B B,k E D R,k E K D,k A Q E,k B O J,k F S F,k B J B,k B M F,k G O J,k F O L,k B D R,k D A T,k D D D,k D K B,k D M I,k B D Q,k E T E,k D Q G,k E J I,k G M F,k B Q T,k D F I,k G Q S,k A R B,k A T J,k B S G,k G Q I,k A R A,k B A A,k A K Q,k F E Q,k A T T,k E I B,k D Q K,k E T L,k A F T,k B J O,k B T K,k B T R,k A B D,k F Q D,k F S K,k E A A,k D R K,k E O J,k B R I,k E E D]),
  ([P I K M,N F J O,P K M Q,P B F K,P R S T,N K M R,P D I L,P D J K,P M Q T],[k A A B,k A A J,k A A K,k A A O,k A A Q,k E I G,k E L S,k G K Q,k E D R,k F L D,k B M M,k B J B,k B M F,k D T K,k D Q E,k E S Q,k A F T,k B J O,k B T R,k E O O,k F T E,k E F A]), ([N F J O,P K M Q,N K M O,N K M R,P R S T,P D I L,P D J K,P M Q T],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k A A O,k A A Q,k E I Q,k B A D,k D I E,k A A L,k A L S,k E D A,k D J S,k B A B,k E K T,k A D D,k E J I,k B T M,k B O L,k G R A,k D I S,k G I R,k E F R,k D E I]),
  ([P G I K,N D E K,N K M O,P K M Q,P M Q T,P D G I],[k A A A,k A A B,k A A D,k A A J,k A A M,k A K G,k B A D,k A A L,k E G R,k B A B,k D F K,k E J D,k E S G,k B S D]), ([P K O Q,P D G I,N K M O,P M Q T,N K M R,P R S T,N M Q R,P O Q T],[k A A B,k A A E,k A A J,k A A M,k A A O,k A A Q,k B F J,k B F R,k D O E,k A A L,k A L S,k E D A,k F L D,k B F Q,k E L A,k A D D,k E K L,k B Q B,k D A T,k D D D,k D K B,k E T E,k E J I,k A I D,k E F F,k F L S,k D M F,k E G J,k G R B,k B T M,k F M T,k E F A,k G R D,k D I S,k F K T,k E L S,k G K Q,k B M M,k D T K,k E O O,k B J I,k E S G,k D F K,k E L F,k G E T,k B K K,k E E B]),
  ([N K O Q,P M O Q,P O Q T,N M Q R],[k A A A,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k B F D,k D O E,k B I O,k D M F,k B B R,k D M J,k F L S,k G I B,k E M F]), ([P M R S,P M S T,P O Q T,N G L O,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B A D,k B I E,k B I O,k E D R,k E K D,k F L B,k B A B,k B I I,k B I A,k B J B,k G O G,k G O I,k B I B,k G Q T,k D O E,k G R F,k B B R,k G R E,k B Q D,k D B K,k A D F,k A S J,k A E J,k E S S,k D O Q,k E D E,k A G O,k D B Q,k F L S,k D O T,k D M F,k G G R])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N D G I,P K O Q,N K Q R,P O Q T],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A O,k A A Q,k B F R,k E M T,k B A D,k A K D,k B L J,k B Q D,k D B G,k D B L,k F B M,k F L B,k B F Q,k B A B,k D B M,k A D F,k A D G,k B J B,k A S J,k E D D,k E S S,k A B L,k D O Q,k A L T,k A G O,k D B S,k B M L,k D O T,k E B E,k A G J,k G G S,k F K T,k F M D,k G G Q,k D I E,k G I T]), ([P G I K,P K O Q,P R S T,P O Q T,P O R T,N M R S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k B F R,k B A D,k B I J,k E O F,k A A L,k E K D,k B F Q,k B A B,k B I K,k D L M,k G O J,k E J D,k G R I,k D E G,k D E I,k E G M,k F D A,k G I S,k G I T,k E F I,k D I A,k D I E,k F O I,k D M Q,k B I D,k G O E,k B I B,k B I G,k F M T,k G R E,k B F I,k E F B,k G R D]),
  ([N K M O,P M R T,P K M R,P K M Q,N F G J,P M Q T,N G I K,P F J O],[k A A I,k A A J,k A A M,k A A O,k A A Q,k D I S,k F M Q,k F M T,k A L S,k F K T,k E L S,k G K Q,k E F A,k E K T,k B M M,k B T M,k D T K,k E O O,k B J I,k E S G,k D F K,k E L F,k G E T,k B K K,k E E B]), ([P G I L,N A D E,P A B F,P E G I,P I L T,P D F G],[k A A D,k E E B,k E G A,k E O J,k B S D]),
  ([P D E I,P A B F,P G J K,P J M O,P E G I,P K O Q,P O Q T,P F M O,P I K Q],[k A A B,k A A I,k A A J,k A A M,k A A O,k A A Q,k B F R,k A A L,k E B B,k E D A,k E D R,k F L D,k B F Q,k E J I,k A B D,k A D D,k B M E,k E E J,k B O L,k F M M,k G K S,k D R Q,k D T K,k A E G,k G R L,k G E K,k B R G,k B S F,k E E D,k E O J]), ([P D E I,N F J M,P K O Q,P O Q T,P D I L,P F M O,P G J K,P J M O,P E G I,P I K Q],[k A A B,k A A J,k A A O,k A A Q,k B F R,k G R M,k E D R,k B F Q,k B J M,k B J B,k B M E,k E E J,k F M M,k E I J,k G K S,k E S Q,k D Q E]),
  ([N M O Q,N E L O,P D G I,P K O Q,P O Q T,P D I L,P G J K,P E G I,P I K Q],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k B I O,k A A L,k D I K,k D M R,k E J I,k F O I,k G R O,k A G I,k B M L,k B M G,k F O K,k F O J,k D E G,k B S F,k E S D]), ([P K O Q,N M R S,P R S T,P O R T,P O Q T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B F R,k G R J,k B I J,k E O F,k A A L,k A L S,k E B B,k E D A,k E D R,k E K D,k F L D,k B F Q,k F K T,k B I K,k D L M,k E L A,k A D D,k B J B,k B M D,k B M F,k G O J,k E K L,k B Q B,k D J B,k G R I,k D A T,k D K B,k E J Q,k E T E,k E J I,k A I D,k E F I,k G R Q,k B I D,k G O E,k B I B,k B I G,k D G G,k G R E,k B F I,k E G K,k E I I,k E L T,k G K R,k G R K,k B T M,k B M M,k D Q E,k D T K,k E S Q,k A F T,k B J O,k B T R,k A B D,k E O O,k F T G,k E F A,k D R T,k B R T]),
  ([N M R S,P O Q T,P R S T,P O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R R,k B I O,k B F O,k D L O,k D M J,k B F S,k F O G,k A O O,k E F I,k E M I,k E T E,k G J E,k D B A]), ([P O Q T,P O R T,P O S T,P R S T],[k A A B,k A A I,k A A K,k A A O,k A A Q,k G R S,k D L R,k F L B,k B I M,k E L I,k B I L,k G R G]),
  ([N K O Q,P O R T,P R S T,N O Q T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D M K,k G O A,k D L Q,k D L R,k F O G,k A O O,k E F J,k E M I,k E T E,k G J E,k D B A]), ([P E L O,P K O R,P R S T,P O R T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A O,k A A Q,k E O A,k D L R,k E D A,k E F J,k A D D,k E T E,k F B T,k A G E,k B O S,k D B D,k E K R]),
  ([P A B F,N K M O,P R S T,P O S T,N I K O,P D E L,N A D E,N D E G,N D E I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k B K I,k E O J,k E O K,k B A D,k A A L,k E K D,k B S D,k B S S,k B T A,k B A B,k A L K,k G O J,k A Q O,k E J D,k D I S,k D J A,k D J B,k E J O,k F L R,k G M I,k F S D,k G M S,k E J K,k E M J,k E F F,k D K R]), ([N K M R,N D E I,N I K O,P R S T,P O R T,N B D L,P O S T,N A D E],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B K L,k B A D,k E T O,k D L K,k A A L,k E D R,k E K D,k E T L,k A L T,k B A B,k A E K,k B F F,k G M G,k G S B,k B K E,k G O J,k A M A,k A E I,k B K R,k E J M,k A G K,k A D F,k G S D,k B Q D,k B J L,k B J O,k E T K,k E K R,k D G G,k D G K,k D K G,k F O D,k B J I,k E S D,k D E M,k D E R,k E G L,k F I G,k F L T,k E G Q,k G M R,k E J B,k E F F,k D L L]),
  ([N A B F,N I K M,P O R T,N E L O,N B D L],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A Q,k B A D,k E D R,k E K D,k E T L,k B A B,k B M D,k B J M,k E J M,k F O I,k B J L,k D M T,k E T K,k G O F,k D G G]), ([N D E I,N A D E,P O R T,P R S T,P O S T,P M O Q,N B D L,N L Q R],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k B K L,k B K M,k G R T,k G I K,k E D R,k A L T,k G S A,k B K E,k A M A,k E K G,k E J M,k A G K,k D M L,k E M A,k G S B,k G S E,k B K R,k G J J,k G S F,k E O K,k G S D,k B S M,k G M B,k E L M,k D M T])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P G I K,P A B F,N A D E,P E G I],[k A A A,k A A B,k A A D,k A A M,k B A D,k A A L,k B A B,k E D S,k E J D,k E O J,k B S D]), ([P A B F,P D E I,P R S T,P O R T,P D E L,P M O Q,P K R T,N I K O,P E L Q,P L Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k E A F,k E E G,k E M S,k E F L,k D L K,k A A L,k E B B,k E K A,k F L B,k D A Q,k D G M,k D J G,k G M G,k A B D,k B E S,k D S G,k A E J,k A E M,k B R E,k B R K,k B R O,k G S I,k G I O,k A M B,k D E M,k D J B,k D M T,k E L G,k A Q O,k D S L,k F I D,k G M B,k E J K,k B S J,k E J B,k D I S,k D K R,k E E I,k D K L,k G M R,k F L Q,k E F F]),
  ([P E L Q,N L Q R,P O R T,P M O Q,P O S T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R T,k B A D,k D G M,k G I K,k E D A,k E D R,k E K A,k G S A,k B A B,k A D D,k B J B,k B M D,k B E S,k E K G,k E J M,k D M L,k B O Q,k B G A,k G J K,k G M G,k G M K,k G S B,k B F T,k E G G,k B O F,k A J F,k E A F,k A J E,k D Q Q,k E T L,k G S G,k G S J,k B J L,k B J M,k B J O,k G S F,k E T K,k E K Q,k F M K,k D G K,k D M T,k E E I,k F D L,k F I D,k G M R,k E I R,k E J B,k F O A,k D L L,k E F F]), ([P I K M,N D L Q,P R S T,P G J M,P O R T,P G J Q,N D L M,N L Q R,N I K O,N E L Q,N F K O],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D J G,k A A L,k F T M,k E D A,k E D R,k F Q M,k A D D,k B J B,k A Q I,k B O T,k B O Q,k F D S,k F D R,k A R I,k D G Q,k G A A,k B M Q,k F D L,k F M J,k F M K,k D G D,k D I E,k F T S,k G J I,k B M K,k A S F,k D B G,k D D G,k A S E,k D O O,k E E B,k B Q F,k F E Q,k F G K,k E O G,k G L Q,k D M F,k G K Q]),
  ([P B F J,P M O R,P O R T,N L Q R,P R S T,N E L Q,P K O R],[k A A A,k A A B,k A A D,k A A E,k A A J,k A A K,k A A M,k A A O,k A A Q,k E O A,k B A D,k G M G,k G I K,k G J K,k A A L,k F T M,k A F R,k D S S,k E D A,k E D K,k E D R,k E T L,k F Q S,k B A B,k G J F,k G M B,k G M K,k F T L,k E D O,k A D D,k B E S,k B J B,k B M D,k B D S,k B D M,k B J K,k B O T,k D K B,k D Q K,k D Q Q,k E J M,k E D J,k F J G,k A J T,k D F F,k D F I,k G S L,k D G G,k D I S,k F G B,k E D F,k D E I,k G I T,k D I E,k F A K,k F E D,k F E E,k E Q K,k E B M]), ([N L Q R,P M O Q,P R S T,P O R T,P O S T],[k A A B,k A A J,k A A K,k A A O,k A A Q,k G R T,k G S K,k E D A,k E D R,k G S A,k F T M,k A D D,k B M E,k B M F,k E K G,k B O T,k F R E,k F T Q,k D M L,k D I M,k B T R,k G S M,k A F T,k B T L,k E G I,k B E J]),
  ([P K M Q,P G K M,P E K M,N D L Q,P D I K,N E L Q],[k A A D,k A A J,k F F O,k F G L,k F R K,k A G T,k A K E,k B M I,k B M L,k F B O,k A L T]), ([P A B F,N I K M,P D E L,P R S T,P L M T,N D L Q,N E L Q,N K M O,N I Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k A A Q,k D D A,k D G G,k D I S,k B A D,k A A L,k D S S,k E B B,k E D R,k E K D,k F L B,k A R T,k B A B,k A B D,k B M D,k G O J,k A T E,k D S O,k E J D,k F Q R,k A T D,k B T D,k B S D,k D E I,k D S M,k G I T,k D F K,k B T G,k F M T,k G S Q,k D L G,k E O G,k F Q B,k D S D,k E A A,k A E J,k G S I,k B R E]),
  ([N I K M,N B F J,N D L Q,P L M T,P O R T,N E L O,N E L Q,N K M O,P R S T,P K R T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k A A Q,k D G G,k D I S,k B A D,k B O F,k A A L,k E D R,k E K D,k B A B,k B J B,k B M D,k G O J,k E J D,k E J M,k E J R,k F Q R,k D E I,k B B I,k G I T,k G S R,k B T G,k B J L,k B J Q,k G S F,k F M T,k E S I,k F T F,k D Q K,k F F O,k F E O,k D L G,k E O G]), ([P E I K,N A D E,P R S T,P O R T,N K M R,P O S T,N B D L,N D L Q,P I K Q],[k A A G,k G R T,k B R B,k F F J,k G S A,k E M I,k G S E,k F R T]),
  ([P D L M,P F J O,P R S T,P O R T,N K M R,P O S T,N D L Q,P I K Q,P F J Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k G R T,k A L E,k E K R,k F F D,k F M Q,k D L Q,k G S A,k F Q D,k D B D,k B J B,k B G D,k E K G,k G S O,k A G E,k G O K,k E T E,k D Q K,k E A A,k G S T,k B K M,k F M K,k E E M,k G I I]), ([N B D L,N D L M,P R S T,N K M Q,P B J K],[k A A G,k B R A,k F A D,k E O G,k D M F]),
  ([P L M Q,N K M Q,N E L Q,P R S T],[k A A G,k A A O,k A A Q,k A O K,k E O G,k F L S,k D M F]), ([P I K Q,N L M Q,N B F J,P R S T,P O R T,N K M R,P O S T,N D L Q],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A O,k A A Q,k G R T,k B A G,k D O E,k B J A,k E O D,k A L S,k E B B,k E D R,k F L D,k E O B,k E M J,k G O T,k A L R,k B J B,k B T K,k B O J,k F S F,k G S O,k F Q D,k D A T,k G O K,k A I S,k E T E,k D Q K,k G T A,k E A A,k A R R,k B J O,k G S T,k A B D,k A M K,k B K M,k D S D,k E E M,k A E O,k G I G,k B R L]),
  ([N K M Q,N B F J,P O R T,P O S T,P R S T,N D L Q,N E L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R T,k G T D,k B O G,k A A L,k E D A,k E D R,k E K D,k F L B,k F Q S,k D L Q,k G S A,k A O J,k D I F,k D K J,k D L F,k A D D,k B J B,k B M D,k G O J,k A G O,k B G D,k B D O,k B O J,k E J M,k B D R,k B F I,k G S O,k D M L,k B O Q,k B D Q,k G T E,k G O K,k B T K,k D D B,k D G K,k D J B,k F Q D,k A R G,k E J D,k A I S,k E A A,k E G G,k B S D,k D E I,k D Q K,k G I G,k A D Q,k E T J,k E T K,k A R R,k B Q D,k D F O,k B J L,k A K E,k E O J,k E G S,k F F F,k F M D]), ([P A B F,P I L T,N E I K,P K M Q,N D L Q,N K M O,P B F K],[k A A B,k A A J,k A A O,k A A Q,k B M M,k E B B,k F L D,k A B D,k D T K,k D R Q,k E O O,k A E L,k F F O,k B R T])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N A B F,P E G I,P K M Q,N E L Q,N K M O,P K O R,P O R T,N D L Q,N E I K,N B F J,N F G J],[k A A B,k A A J,k A A M,k A A O,k A A Q,k B J O,k B J I,k B M M,k F L D,k F M K,k F M T,k G K T,k F F O,k D T K,k E S G,k D F K,k F R K,k G E T,k B K K,k E E B]), ([N B F J,N D L Q,P O R T,N K M O,N E L Q,N G L Q,P O S T,P R S T,N J M O],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R T,k G T F,k B T E,k B O G,k D L R,k A A L,k A L S,k F Q S,k D M S,k G S A,k E K F,k F Q T,k E F J,k F R B,k G S O,k B D O,k D J S,k B T M,k G O K,k D M L,k E J I,k B G A,k B F T,k G S S,k F R S,k G F G,k F K T,k G T I,k G T G,k G K Q,k G K T,k G L Q,k F M K,k B T G]),
  ([P K M Q,P I K M,N D L Q,P O R T,P G J M,P D I L,N K M O,P D F J,P B F J,N G L Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B D,k F G R,k B F B,k B F E,k G F G,k B I R,k B I S,k A A L,k E D R,k E S J,k E S Q,k B B E,k F B Q,k G S O,k B J B,k F F O,k F G J,k E B Q,k D Q E,k F M S,k F M T,k E R A,k G K Q,k D G D,k D I E,k G G M,k G K L,k G L Q,k D O O,k A S E,k F F A,k B Q F]), ([N L M Q,P G J Q,N B D J,P L M T,N E L M,N D L M],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k F Q F,k F E Q,k B I O,k F L B,k B M G,k G Q I,k B I Q,k D L O,k E E E,k B G B,k G F E,k F O A,k D I B]),
  ([P M O Q,P O R T,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R T,k G S O,k B A D,k A A L,k E D R,k E K D,k F L D,k G S A,k E D Q,k E J A,k E M I,k E M R,k G O K,k B A B,k B J B,k B M D,k B M E,k G O J,k E K G,k B O G,k F Q S,k E J M,k F R E,k D M L,k A I D,k B D R,k D D D,k D K B,k D I M,k B D Q,k D Q G,k E J I,k G L I,k G O F,k D F I,k D F F,k G T J,k A D M,k A F J,k A F O,k E S J,k E T L,k E F D,k D Q K,k A O G,k B O I,k A I S,k G T L,k G T D,k F F O,k G T K,k F M T,k D G G,k D I S,k D I E,k F B J,k E D F,k G I T,k D E I]), ([N I J O,P B F G,P F M O],[k A A A,k A A B,k A A D,k A A J,k A A O,k A A Q,k D E I,k E D R,k E S D,k B M E,k E E G,k F M I]),
  ([P B F J,P J O R,P K O R,P O R T,N D L Q,P D I L,P F M O,N K Q R,N F G J],[k A A B,k A A J,k A A O,k A A Q,k A F J,k E D R,k G T O,k B J B,k B M E,k E L O,k G I T,k G K L,k B M L,k D Q E,k F F J,k E S Q,k F M M,k E I K]), ([P I J O,P J O R,P D F G,P K O Q,P F M O,N D L Q,P R S T,P J M O,P O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k E L O,k G K L,k E O F,k G I M,k G J I,k E K R,k E D R,k E K D,k F L D,k B M L,k B E I,k D M L,k E M I,k A R O,k B M E,k G O J,k A I E,k D T K,k F Q S,k G I T,k A I D,k D K B,k F F J,k E G B,k F M M,k G T Q,k E M L,k B J M,k F K T,k G R L,k G E K,k G E S,k B S F,k F M B,k E O J,k E E D]),
  ([N I J O,N F G J,P F M O,P J M O],[k A A D,k G T O,k G E I,k B S F]), ([N B F G,N F G J,P O R T,P J M O,P K O R],[k A A A,k A A B,k A A D,k A A I,k A A M,k B S F,k B A D,k B S D,k A A L,k G E K,k B A B,k E J G,k E J D,k G K T,k G E J]),
  ([P G I L,P I L T,P D F G,P F J O,P K O R,P O R T,N D L Q,P I O Q,P F M O,P J M R,N K Q R,P J M O,N E L O],[k A A B,k A A D,k A A I,k A A J,k A A O,k A A Q,k A T A,k E G A,k B O F,k F M Q,k F O I,k E D R,k F L B,k A S S,k D E G,k A I D,k B J B,k A G O,k F O K,k G I S,k D Q E,k D O T,k B M L,k B Q D,k D T K,k F F J,k F G G,k F M K,k F K T,k E I K,k G R L,k E S Q,k B J M]), ([P I L T,N D L Q,N K Q R,P O R T,P F M O,P K O Q,P D F G,P F J O,P J M R,P J M O,N E L O,N O Q T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D E D,k B A D,k B D A,k B O F,k G I M,k E K R,k F M Q,k F O I,k E D R,k A L F,k B A B,k B D K,k D M L,k D K G,k A I D,k B J B,k I A A,k A T G,k F E I,k D Q E,k A S K,k D E R,k G E K,k G F A,k G T T,k D J B,k F M D,k E S D,k D T K,k F F J,k F M K,k E I K,k E S M,k E S Q,k B R G,k B J M,k E E D,k E O J]),
  ([N G I L,N D L Q,P E I K,P B F G,N K Q R,P G K L],[k A A I,k A A J,k A S I,k D E R,k D J B,k E S D,k F F J]), ([N I K Q,P J M R,N K Q R],[k A A A,k A A B,k A A D,k A A M,k D J B,k G I S,k B A D,k A A L,k D E G,k B A B,k E J D]),
  ([N F G I,P D F G,P O R T,P F M O,P J M R,P J M O,P K O Q,P R S T,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D E Q,k D E G,k D E I,k D E J,k E O F,k G I M,k E K D,k G J G,k E O B,k G J M,k D M L,k G O J,k E J A,k E M I,k B E E,k G S B,k G I S,k G T R,k F R Q,k D I E,k B M L,k I A A,k F F J,k G K T,k F M K]), ([N D L Q,N G J M,P F G I,N K Q R,P I K Q,P E I K,P D F J],[k A A B,k A A J,k A A M,k A A Q,k F F J,k A A L,k F G D,k E S D,k D K B,k B S F,k E J I])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N I K O,P L Q T,N M R S,P O R T,N E L O,P R S T,P F G I,P J M O,P F M O,P I M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B A T,k B A D,k B O F,k A A L,k F O I,k E D A,k E D R,k E K D,k B A B,k A L M,k D I A,k A D D,k B J B,k B M E,k G O J,k E J D,k E J M,k B O R,k F M M,k I A E,k G E J,k I A G,k D Q Q,k E J A,k E T G,k E T L,k G S F,k G J G,k A F S,k B R K,k B S M,k B T Q,k E E G,k F T O,k E O K,k E A F]), ([P O R T,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R T,k G T M,k G I K,k A A L,k E D A,k E K D,k G S A,k D I L,k D L A,k D M B,k D M S,k G Q A,k A D D,k G O J,k E K G,k B B M,k D M L,k G M K,k G S B,k F O E,k F O I,k B O M,k D I A,k I A F,k I A I,k B A F,k G J K,k G K T,k E J A,k G T R,k I A B,k D I E]),
  ([P I L T,N D I K,P G J K,P F M O,N F J M,P J O Q,P J M O,P D E I,P F G I,P D I L],[k A A B,k A A I,k A A J,k A A M,k A A O,k A A Q,k A A L,k E D R,k F L D,k E J G,k E J I,k B J B,k B M E,k D T K,k G E K,k G E S,k D Q E,k B S F,k F M B,k E S Q,k E E D,k B J M,k E O J]), ([N F J O,P F M O,P R S T,P O S T,P J M O,P F G I,N D L Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A R O,k B I O,k D I E,k A A L,k A R L,k E D A,k E D R,k E K D,k D I D,k B D T,k D I J,k A D D,k B M E,k G O J,k B O R,k I A E,k F B T,k F D D,k F G D,k D K B,k E J I,k A J O,k G T S,k F F T,k G J I,k E F L,k F R R,k B M L,k F F J,k F M M,k F G S,k I A K,k G K M,k G L G,k D F G,k G F R]),
  ([P D E I,N I L T,P R S T,N D L Q,P F G I,P O S T,P J M O,P F M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A J,k I A L,k B A D,k G K K,k G L G,k B I O,k A A L,k E D A,k E D R,k F L D,k G Q F,k E K S,k B A B,k G O J,k D L O,k A D D,k B J B,k B M E,k A I E,k B E J,k E J D,k E L B,k F F R,k D J B,k B I E,k F O G,k F O I,k F F J,k D M I,k D M L,k B O R,k D I A,k F M K,k F G D,k F G S,k G J K,k G L A,k D K B,k E B Q,k E F L,k A T E,k E J I,k F Q L,k A T D,k D F J,k G F Q,k G F S,k B S F,k D B R,k D F M,k D O Q,k E S O,k B Q E,k E R A,k F I S]), ([P E L O,N D L Q,P R S T],[k A A G,k A A I,k A A J,k A A K,k B I O,k D L O,k A O O,k F F R,k E M I,k A D K,k B R B]),
  ([P G J M,N G I Q,P F G I,P R S T,P J M R,P J M O],[k A A G,k A A I,k A A M,k G F Q,k G E K,k A A L,k G L G,k E J G]), ([P J M O,N D L Q,P F G I,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k B A D,k B I O,k A A L,k E D A,k E D R,k E K D,k F L D,k B O F,k F O G,k F O I,k B A B,k A D D,k B J B,k G O J,k A I D,k B D M,k D M J,k E J D,k B O R,k G O G,k D J B,k F G D,k B I E,k D K B,k G L I,k D I A,k E J I,k D I M,k A J O,k I A L,k F F T,k I A Q,k B L O,k B S F,k I A G,k E S D,k F M K,k I A M,k F G S,k D Q E,k D T K,k E B J,k E S O,k E S Q,k G F A,k D F O,k B J M,k F M D,k E O J,k F F F]),
  ([P E L Q,P D E L,N D L Q],[k A J F,k A J E]), ([P I L T,N E I K,N D L Q,P M O Q,P R S T,P G J M,P F G I],[k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k I A O,k E O I,k B M M,k A A L,k A L S,k E B B,k E D R,k E K D,k F L D,k B O F,k F O G,k E J G,k B J B,k G O J,k D T K,k A I D,k I A S,k D M I,k D A A,k D J G,k G E R,k A B K,k D Q E,k F Q S,k F R D,k G F A,k G O K,k A D O,k D K B,k B L I,k E E M,k B Q I,k E J I,k D J F,k E O G,k G T D,k D G T,k F G F,k F G L,k F L J,k F G R,k G I Q,k B T M,k D F K,k G T G,k E S O,k B J I]),
  ([N G I L,N J M Q,P B F G,P O S T,N K M O,P D E I,N D L Q,P I K M,N I L T,P R S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k A T B,k I A J,k G K K,k D J G,k A S T,k G Q F,k G O J,k E M I,k G O K,k F Q S,k A T O,k B B T,k D K B,k A S R,k D J F,k E D J,k G E G,k E O G,k G T D,k D M E,k D J K,k G K Q,k G L E,k F F K,k G L R,k F M R,k D F G,k D I B,k G E S]), ([P K M Q,N J M Q,N G I Q,N F G J,N I L T,P O S T,N I Q R,P D E I,N D L Q,N K M O,P I K M,P I K Q],[k A A A,k A A K,k A A M,k A A O,k G K Q,k B B B,k G I L,k G L R,k F F K,k D M E,k D F G,k G L E,k G F R,k F M R,k D I E]),
  ([P F J M,P B F G,P R S T,N D L Q,P F G I,P O S T,N E I K],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I A R,k B M M,k B I O,k A A L,k F L J,k E D R,k E K D,k B O F,k F O G,k D M R,k B J B,k G O J,k I A S,k D M J,k G I Q,k D E A,k F Q L,k F Q S,k F Q T,k B A G,k D D D,k D K B,k E O B,k D Q G,k E D J,k D F F,k D F I,k I A T,k G L G,k I B A,k I B B,k E D G,k E T I,k G T D,k A O J,k G I I,k B O J,k D D T,k G M I,k D Q K,k A I S,k G T L]), ([N F J M,N E I O,N D L Q,P R S T,P G J Q,P O S T,P D G I,N G I Q,N I L T,N J M O],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k A R Q,k B T E,k D B E,k D G R,k G L G,k A A L,k A R K,k E D R,k B O F,k D I E,k E T L,k A K B,k G L E,k A R M,k B J B,k I A S,k G F R,k A K A,k A O B,k F Q M,k D Q G,k B O I,k D F F,k D F G,k G L L,k D Q K,k A I S,k G T L,k E O G,k D G T,k F G K,k G E R,k B Q F,k D O O]),
  ([N E I K,N D L Q,P O S T,P R S T,P F G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A J,k I A O,k I A R,k B M M,k B I O,k A A L,k E D R,k E K D,k G Q F,k B O F,k F O G,k D M R,k F O B,k A G G,k G O J,k I A S,k D M I,k D M L,k D J M,k A J K,k D E A,k F Q L,k F Q S,k F F L,k B A G,k D K B,k E O B,k E J I,k D F F,k D F I,k I A T,k G L G,k I B E,k F L J,k F Q T,k I B D,k G I Q,k A F J,k B S G,k I B B,k G F R,k G T D,k B T G,k F M K,k G I I,k G J K,k B B T,k G O K]), ([N D L Q,P F G I,P O S T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A J,k I A O,k I A R,k I B F,k B A D,k B I O,k A A L,k E K D,k G Q F,k B O F,k F O G,k B A B,k D M R,k A L M,k F O B,k G O J,k I A S,k D M I,k E J D,k A L L,k D J Q,k F Q S,k F R T,k D J B,k D K B,k D J A,k A M T,k F F J,k F Q R,k E J I,k G M I,k A M G,k A M S,k A D I,k B M Q,k E S D,k B L R,k B S S,k E L J,k B Q M,k G A A,k B J I,k B S L,k E B Q,k A B G,k E O K,k E R F,k E A A,k E R K,k F Q A,k B O B,k G T D,k F S B,k F G R,k D A L])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N E L Q,P F G I,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A J,k I B G,k B A D,k D L R,k G I K,k A A L,k E D R,k E K D,k F Q S,k E J A,k B A B,k A L M,k B J B,k B M F,k G O J,k D J G,k F T M,k G A E,k E J D,k F T Q,k D K B,k F O G,k D J B,k G E E,k E J I,k D M L,k F Q R,k G J K,k D G J,k G M L,k D Q Q,k E T I,k E T L,k B S I,k B T L,k G G O]), ([N I K O,P A B F,P K M Q,N G I K,N L Q R,P E L Q,P D E L,P O S T,P G J M],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k D D I,k D J A,k G E J,k D A Q,k G I K,k A A L,k E B B,k D M T,k G M L,k A L K,k A B D,k G M B,k E A F,k D S G,k D I S,k A E M,k E J O,k B R O,k B S S,k E E I,k E O K]),
  ([N B F G,P D E L,P R S T,P D L Q,P K M Q,N G I K,P E L Q,P O S T,N F G J],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A J D,k I A J,k B J I,k B S F,k A Q I,k E F L,k D L R,k G I L,k E F Q,k A L Q,k D G M,k I B J,k G J K,k D M L,k G O B,k B D L,k F O G,k D J D,k E M O,k F K B,k G B F,k B I E,k E B A,k D M G,k A B S,k G J J,k E Q A,k B S R]), ([N F G J,P K M Q,P F G I,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I B G,k I B I,k B A D,k D L R,k G I K,k A A L,k E D A,k E D R,k E J A,k B A B,k A D D,k B J B,k D J G,k E J D,k B O L,k F B R,k I B K,k E T I,k A E A,k D Q Q,k D R B,k G M L,k F K B,k D J A,k F O G,k G J K,k D M L]),
  ([P K M Q,P F G I,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I B G,k I B I,k I B L,k B A D,k G I K,k G I L,k A A L,k E D R,k E K B,k E K D,k E J A,k B A B,k A L M,k E J I,k B J B,k B M E,k D J G,k G J E,k E J M,k A T F,k D A B,k D J S,k D K A,k A S B,k E J G,k D K D,k G M B,k G O I,k E T B,k B E T,k B F S,k G M M,k D I M,k D K F,k E F M,k G L A,k D Q Q,k E A F,k G J G,k G A K,k F M M,k E T L,k B S M,k E T G,k B J M,k B R K,k E O K,k E E G]), ([N G J K,P M Q T,P D E L,N I L M,N K M O,N K Q R],[k A A A,k A A O,k A A Q,k D J S,k D K B,k F L S,k G I F,k E F F]),
  ([N I K O,P F G I,P O S T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I B G,k I B I,k I B M,k B A D,k B J A,k B I O,k D L K,k G I K,k A A L,k E B B,k E D R,k E K D,k E J A,k B A B,k B I T,k D L J,k E K I,k A L M,k B J B,k G O J,k D G M,k D J G,k E J D,k B F A,k A Q O,k E J E,k E J G,k B T T,k D J A,k D J B,k E T A,k G M I,k G M L,k G M S,k G L B,k E J K,k D Q Q,k E A F,k E J L,k I B O,k B F K,k E T I,k E T L,k E J I,k B F G,k B J I,k B S G,k A B D,k G G E,k D S G,k B T G,k D B D,k F M K,k A G E,k G T B,k A I R,k E I S,k B S A,k E F F,k D K R,k E F O,k E J B,k F S D,k F I D,k B S S,k E O K]), ([P F G I,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A J,k I B G,k I B I,k I B M,k I B Q,k B I O,k A A L,k G Q F,k E J A,k D L O,k D J G,k G J E,k G J K,k A O M,k E J E,k D M L,k G O B,k F O L,k G I B,k D B A,k A Q D,k E T E,k E M J,k D M F,k E K E,k F L S,k D O I,k E F E]),
  ([P J K O,P D E L,N K M Q,P R S T,P A F G,N G L O],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A Q,k B I O,k D K T,k E K J,k F O G,k G D Q,k B I Q,k D K S,k B F S,k F K B,k I A O,k F I E,k E B A,k E J A,k E J B,k A B T,k G J E,k D M F,k E Q I,k D K D,k E K E,k F L S,k G E L,k D O I,k E F E]), ([P L M Q,P E L M,N E Q R,N I K O,N K M Q,P O S T,P R S T,P D E L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A O,k A A Q,k A O K,k B E L,k I B Q,k A I T,k D T S,k E F F,k B A D,k D L K,k E B B,k E D R,k F L B,k E F L,k A Q J,k B S D,k D E M,k A I S,k G M S,k B A B,k B J B,k D K K,k A Q I,k D G J,k D Q I,k E T J,k E T K,k D F M,k B J L,k G G F,k A B D,k G S I,k D R I,k B R E]),
  ([P M Q R,P K O Q,P F J O,P B F G,P G I K,N I K O,P G K L,P E L Q,P D E L,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k A A Q,k I A S,k A S A,k B A D,k E B R,k E F L,k E J B,k E D R,k E K A,k F L B,k A L A,k E D J,k B A B,k E S B,k B J B,k B E S,k A G O,k A Q I,k E R R,k E R T,k B Q M,k A D Q,k E T J,k B Q D,k D F O,k A K E,k F I G,k F I I,k D G K,k F M D,k E T K,k F I B,k B J L,k E O J]), ([P D E L,P E L Q,P O S T,P R S T,N K M Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A J F,k I A J,k I B R,k B E K,k E F L,k D L R,k F L B,k E F Q,k G Q F,k B L M,k B S D,k D E I,k D K K,k G B S,k G J I,k I B S,k D I E,k D M I,k D M L,k G J K,k D E M,k I D A,k D M F,k D O E,k F L S,k I B T]),
  ([P E L Q,N K M Q,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I B R,k I D B,k E M I,k D E I,k E T E,k G J E,k G J I,k D B A,k D B D,k B F S,k A G E,k E K J]), ([P D L Q,N E L Q,P R S T,N O R T,P I J O,N A M Q],[k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k E J A,k E D R,k F T M,k G J I,k B J B,k G L T,k E R T,k B T L,k E T L]),
  ([N L Q R,N D L Q,P R S T,P O S T,P M S T,N E L Q,N D M O,N L M O],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B R B,k I A O,k I A J,k I B G,k D K I,k D L E,k F T M,k E D A,k E D R,k E K A,k F L B,k F O G,k A Q J,k D E I,k D E K,k A D D,k B J B,k B E S,k D M L,k G J I,k F T T,k B O T,k F J G,k G J K,k D I E,k G L T,k B M L,k D E M,k F E B,k F E E,k F M K,k B T L,k D F J,k D Q A,k A L E,k D Q K,k D T F,k F A K,k F T R,k F A I,k D O E,k G M I,k B K J,k F J F,k E B R,k E D S,k F F G,k G K I,k E R S,k G G F,k D D K,k D B R,k F J A,k D O Q,k B Q D]), ([N D L M,P D E M,N L M Q,P G J Q,N B D J,P L M T],[k A I S,k G T L])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N K M Q,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k I A J,k I B R,k I D D,k B A D,k B I O,k E D R,k E K D,k F L B,k F L D,k G Q F,k A Q J,k B S D,k D E I,k D E J,k D E R,k B O G,k F Q S,k G T D,k B A B,k D L O,k B J B,k G O J,k A Q I,k E O B,k A G O,k A I D,k A O J,k D K J,k D O E,k A O O,k B G B,k B G D,k D D D,k D F I,k B O J,k E B R,k E J B,k G Q D,k F O G,k D Q G,k I D E,k A L J,k D M I,k I D F,k G O K,k I D G,k D Q K,k A D Q,k A D S,k E T J,k E T L,k B Q D,k D F O,k B T K,k E G Q,k F Q D,k G I G,k G I I,k E A A,k A R R,k B Q M,k D E M,k A K E,k F G G,k F G M,k D G K,k F M D,k E T K,k F F F,k B J L,k E O J]), ([N B D L,P G I K,N D L Q,P O S T,P I J M,N K Q R,P K M Q,N E L Q,N M Q R,P B F G,P G K L],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A O,k A A Q,k B R D,k E T J,k B O G,k B I O,k E K D,k E T L,k F L B,k D F O,k B G K,k B I Q,k A G O,k A T L,k F A Q,k E F K,k A D Q,k F A R,k B Q D,k A K G,k F G G,k F G L,k G I S,k D A G,k B T F,k G O G,k F L G,k F O I,k D A J,k F F F,k D M Q,k B M J,k F R O]),
  ([N F G K,N G M O,P O S T,N G K M,N F K M],[k A A B,k A A O,k A A Q,k A R D,k D F K,k E K D,k D F T,k G O G]), ([P D G I,N B F J,N D L Q,P K M Q,P O S T,N F K M,N M Q R,N F G I,N K Q R,N E L O,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A O,k A A Q,k A J L,k A K G,k F G G,k A S A,k B A D,k B S D,k D E I,k B I O,k E D R,k E K D,k E G E,k A K F,k F G L,k I A E,k A T E,k B A B,k G I T,k B I Q,k B J B,k B T F,k A T D,k B T G,k D Q A,k F O I,k D M Q,k D M T,k G J A,k B Q Q,k D E T,k A K J,k F G I,k F G O,k D G O,k I D K,k D S M,k E S G,k B J L,k B J R,k F F O,k E T Q,k F M T,k F F S,k G O G,k G D I]),
  ([N B F J,P G I K,P R S T,N A L Q,P D G L,N D L Q,N F K M,N E L O,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A O,k A A Q,k I A J,k I B G,k I D I,k A S A,k B O F,k E D R,k E K D,k F L D,k B S D,k D E G,k D E K,k E O E,k A T E,k I A S,k B J B,k B M F,k G O J,k A I D,k A T D,k I D L,k I D J,k B Q D,k A D R,k A D G,k D O T,k E Q T,k G I A,k F I J,k A M J,k B O K,k A G R,k F S J,k F S K,k A G A,k B T L,k A G B,k G K O,k F B L]), ([P F J O,N E G K,N G L Q,P B F J,N A L Q,P K O Q,P I J M,N K Q R,N G L T,P O S T,N D L Q,P D E I,N E K M,N D K O,N D G M,P D F J,N I K O],[k A A G,k A A J,k A A K,k A A O,k F A K,k F E A,k B I O,k F E F,k F M D,k F M K,k F M T,k G G T,k B I Q,k B J B,k E R O,k F F J,k B I E,k A A T,k G I S,k A B J,k E R G,k D I A,k F A E,k F A M,k G F J,k D M Q]),
  ([N D G I,P G K Q,P O S T,N G L Q,P B F J,N A L Q,P K O Q,N D L Q,N I K O,P K O R,P R S T,P D G L,N J K Q],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A O,k A A Q,k D B J,k I D I,k B L J,k B Q D,k D B F,k D B G,k E M Q,k F B M,k E S J,k A R T,k A T L,k E R L,k A D F,k D D D,k B J B,k F F O,k E R M,k A G M,k E D D,k D O T,k D Q G,k E Q T,k A L T,k G I A,k A D M,k B M L,k F I M,k I D O,k D I E,k F I L,k G I T,k B Q S,k G G Q,k G L K]), ([N F G K,N I K O,N E L O,P R S T,P O S T,N F K M,N G L Q,N A L Q,N D L Q,P D G L,N J K Q],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A O,k A A Q,k I A J,k I B Q,k I D I,k B I O,k D L K,k E D R,k E K D,k G Q F,k D E G,k D E M,k D L J,k B J B,k G O J,k I D M,k D F O,k A S Q,k A T M,k I D Q,k A K G,k A K L,k D O M,k F G G,k F G L,k A K S,k G I S,k D F L,k I D K,k E R D,k G O I,k D I A,k E T R,k F A L,k F G O,k D M Q]),
  ([N I K O,N A L Q,N D L Q,P O S T,N E L Q,P R S T,N G L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k I A J,k I A O,k I B G,k I D I,k B A D,k B O G,k B I O,k D L K,k A L S,k E D A,k E D R,k E K D,k F L B,k F Q S,k G Q F,k A Q J,k B L M,k D E G,k D E I,k D E M,k D E R,k B A B,k D E B,k F R B,k A D D,k B J B,k G O J,k A G O,k A Q I,k A S J,k B Q A,k I D M,k I D R,k B O Q,k E S J,k A J Q,k A Q K,k E O R,k F F O,k A K F,k D O Q,k F G B,k E R I,k D Q A,k B Q D,k G I S,k G I T,k D I E,k F M T,k B F F,k G O G,k G O I,k D I A,k E T S,k F A O,k D M Q,k F G T,k F I A,k B D G,k F A B,k B D I,k E R B,k D F D,k F J A]), ([P B F J,N F G K,P I K O,P O S T,N D L Q,P K O Q,P D I L,N B D G],[k A A B,k A A J,k A A O,k A A Q,k F G S,k E D R,k E S L,k E S Q,k B J B,k F G M,k D Q E,k D F M,k G L A]),
  ([P D G K,N B F J,N E L O,P B F G,P G I L,P E G I,P D E I,P I K M,P I K O,P O S T,N F G K,P K M Q,N D L Q],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A J R,k F G L,k B I O,k F L D,k F O G,k A J S,k D F K,k B I Q,k D M J,k G I Q,k F G M,k D M Q,k D F M,k F O I,k G L A,k B J M,k D T K,k G R L]), ([P L Q R,N D L Q,P R S T,N E L Q,P O S T],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k I A O,k I B G,k I D I,k E B Q,k E M R,k B O G,k B I O,k E D R,k F L D,k F O G,k B S D,k D E R,k I D S,k B J B,k B M D,k A I D,k D M J,k F O F,k F R T,k G F I,k A Q K,k B M M,k D E L,k F K T,k A G J,k D O O,k I D T,k I E A,k B Q G,k F R K,k B M I,k E E B,k F F E,k G L G,k D F B]),
  ([N D L Q,N E L Q,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B G,k I D I,k I E B,k G I K,k E D A,k E K D,k F O G,k D E G,k D E I,k F T M,k A D D,k D M L,k G J G,k G J I,k B O T,k F J G,k G A D,k D I E,k B O D,k F F O,k F M T,k B F F,k G M B,k G O I,k D M T,k D I A,k F E G]), ([N E L Q,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A J,k I B I,k I D I,k I E D,k B I O,k D L R,k G I K,k A L S,k E D A,k E D R,k D E G,k D E I,k E J A,k D L O,k B E M,k F R B,k A D D,k B J B,k F T M,k G J G,k G J I,k A O K,k B O T,k D I E,k G L T,k F O A,k B T L,k B G E,k E T L,k D Q L,k D Q Q,k G O L,k G O M,k D I G,k D I A,k G M B,k F E J,k D M T]),
  ([P B F J,P D L Q,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I B R,k I D I,k E J A,k B I O,k D L R,k G I K,k A L S,k E D R,k E S J,k E T L,k D E G,k D E I,k E D M,k D L O,k B E M,k A L R,k B J B,k G J G,k G J I,k A I J,k D Q I,k D Q L,k D Q Q,k D I E,k D Q G,k A D M,k F E E,k B G E,k G O L,k G O M,k D M E,k D I A,k G M B,k F E J,k D M T]), ([N D E K,P D E L,P O S T,P R S T,N K M O,P K O R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k A A Q,k I B R,k I D I,k I E E,k G I K,k A L S,k E S J,k A Q J,k B S D,k D E I,k A J F,k E F L,k A L R,k A Q I,k E S G,k E F Q,k G J I,k G J K,k A I K,k D F K,k B T G,k D E M,k F M K,k E S K,k A I B,k B K A,k B M L,k D T A,k A L T,k A G L,k A M A,k A M I,k E L D,k G B R,k D G G,k D A I,k E S I,k G M L,k B J L,k E A F,k E O J])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P A B F,P K O R,N L Q R,P F J O,P K M Q,N K M O,P G I K,N A D E,P B F G,P G K L],[k A A B,k A A D,k A A O,k A A Q,k G S I,k D S M,k E B B,k F L B,k B L L,k B R E,k D F K,k A B D,k E B D,k D R I,k F M D,k G G F]), ([P B D L,P M O S,P F J O,P O S T,P D E M,P D L Q,P L M Q],[k A A B,k A A J,k A A O,k A A Q,k E D R,k B J B,k D Q I,k D Q Q,k A I S,k G O L,k F O A]),
  ([N E L O,P D L Q,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I B R,k I D I,k I E F,k B A D,k E J A,k B O F,k G I K,k F L B,k F O G,k A Q J,k B S D,k D E G,k D E I,k E K F,k B A B,k B E M,k D K K,k A G O,k D M L,k A Q I,k G J G,k G J I,k G J K,k B T F,k B T G,k D E M,k F O I,k D M T,k G M B,k D M E,k F M T,k I E G,k A I M,k D T R,k I E J,k I E I,k A D Q,k B J L,k B Q D,k E T K,k E G L,k D G G]), ([P B F I,P E L O,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I A J,k I B R,k I D I,k B A D,k B I O,k D L R,k E D R,k E K B,k F L B,k E J A,k B L M,k D E G,k E K F,k B A B,k D L O,k A O Q,k B J B,k D G M,k G J G,k E S T,k A J B,k A J D,k E F K,k E F M,k F K B,k A J A,k E F Q,k B E R,k B E T,k E B A,k D Q L,k G B S,k E T K,k D F S,k D G J,k D G L,k E Q S,k G J K,k G G D,k D M L,k D E L,k B D L,k G J J,k B E B,k D M G,k G Q B]),
  ([N M R S,P E L O,P A B F,N B G I,N J K M,N L Q R,N J M R],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D M G,k D B B,k B I O,k E S F,k F L B,k G J J,k A G D,k D L O,k A B E,k B T S,k E T E,k D S E,k E A B,k A E J,k G S I,k B R E]), ([P E L O,P O S T,P R S T],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A J,k I A O,k I B R,k I D I,k I E L,k B I O,k E B B,k E K D,k F L B,k E J A,k A Q J,k D E G,k D E I,k E K F,k A F B,k D L O,k A Q I,k G J G,k G J I,k B J L,k G L T,k A B D,k I E M,k B E G,k D S E,k B I E,k G O I,k A E J,k B E D,k D A S,k B R E,k B D L,k E T E,k D M L,k E A B,k G J K,k G S I,k B T T]),
  ([P O S T,P R S T],[k A A J,k I E E,k I E O,k B O F,k I E K,k I A S]), ([P F I K,N J K M,P R S T,P I K Q,P I K M],[k A A B,k A A G,k A A J,k A A O,k A A Q,k E D R,k B M D,k E J O,k F S D,k D M F,k E M J]),
  ([N J K M,P I K M,P I K Q,P R S T,P A B F,N A D E,N I K O,N L Q R,N G I O,N B F G,N K M O],[k A A B,k A A G,k A A M,k A A O,k A A Q,k I E R,k D J S,k A A L,k D S S,k B S S,k E J I,k E O K,k B S G,k A S E,k G J I,k B T G,k F M K,k E E I,k F I D,k D M F,k E J B]), ([P E I K,P A D L,P R S T,N G I K,P D L M,N K M Q,P D E I],[k A A B,k A A E,k A A G,k A A O,k A A Q,k A B R,k E K D,k G O J,k D J B,k F F J,k F I D,k A B S,k E A T,k E B A,k D O E,k F J T,k E A Q,k D J D,k G M T]),
  ([N E I K,P E L M,P A B E,N I Q R,P R S T,P B I L,N B F G,N I K O],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B R O,k A A L,k E D R,k F L D,k A E M,k F M J,k B M F,k D R M,k D S A,k A F L,k D L L,k B T R,k E B R,k F S S,k E S A]), ([N D M Q,P E I K,P A B F,N A D E,P I K Q,N I K O],[k A A A,k A A B,k A A O,k A A Q,k F I D,k E B B,k E D R,k E O K,k A B K,k B K E,k B S S,k E J M,k F I F,k B L D]),
  ([P J K M,N G I K,P R S T,P A B F,N A D E,P F I L,N I K O,P D E L,N I Q R,P B I L,N B F G],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A O,k A A Q,k D D I,k G I L,k A A L,k E B B,k E K D,k F L S,k A L K,k A B D,k G O J,k A I T,k I F A,k D J B,k A I S,k I F B,k A J I,k E J B,k E F Q,k D O E,k E F F,k G M T,k D J D,k G B F,k B S S,k E O K,k E Q A,k I E T]), ([P B F I,P E I K,N O S T,N L Q R,P Q S T,N G I K,P I K Q,N E L O,P K M Q,P A B F,N A D E],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A Q,k D S Q,k E O K,k D I R,k B A S,k D S S,k E B B,k E E G,k E E I,k A B D,k D G G,k D R L,k G M B,k B R K,k D M T,k G J G,k F O I,k B T F]),
  ([P E I K,N G I K,N E L O,N L Q R,P A B F,N A D E,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k B K R,k I E Q,k B J A,k B D D,k D A Q,k D G M,k D J G,k G I K,k D S S,k E B B,k E D R,k E K A,k F O G,k B I T,k B D B,k A B K,k B K E,k B E S,k D M L,k E J M,k D J B,k G J K,k B L D,k D E M,k I F B,k D S L,k E J B,k I F D,k D M F,k I F E,k B S M,k B S S,k G J G,k E G F,k B T F,k D I S,k F O I,k G M B,k D M T]), ([N G I K,P A B F,P R S T,N A D E,N L Q R,N E L O],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k B K R,k I F F,k B D D,k D A Q,k D G M,k D J G,k G I K,k E D R,k E K A,k F O G,k B D B,k B K F,k B E S,k D M L,k D E A,k G J K,k A S O,k D E M,k F M M,k D S L,k D I M,k I F D,k G M B,k D D R,k I E S])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P A B F,N L Q R,N A D E,P R S T,N E L O],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k I F G,k G I K,k D S S,k E B B,k F L B,k F O G,k G S I,k D K K,k A B D,k D M L,k B R E,k D D G,k D R G,k D R I,k G J I,k G G F,k B T G,k F M D]), ([P K M Q,P I K M,P G I K,P D G L],[k A A B,k A A D,k A A J,k A A O,k A A Q,k E G L,k G F G,k E D R,k B Q D,k B J B,k D O R]),
  ([N K M Q,N M Q R,P G I K,P R S T,P B F I,P D E L,P A J K,N A D E],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A O,k A A Q,k D L G,k D M F,k D O E,k E D R,k F L B,k B A Q,k E Q F,k F L S,k G T D,k B J B,k A G O,k A I S,k E F F,k F E R,k E F L,k D Q I,k G M T,k E F Q,k A D Q,k E T K,k B Q D,k D G L,k F K E,k G B M,k G G D,k D R B,k B R E,k F A S]), ([N F I K,N I K M,N J M R,P R S T,N L Q R,N E L O],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k D G G,k D G I,k G I K,k E K D,k G M B,k G O I,k D M T,k D I A,k F O I]),
  ([N M O R,N J M R,N E L O,P R S T],[k A A K,k A A O,k B I F,k D M T,k B I E,k F O I,k D I A]), ([P K M Q,P G I K,P B F I,N L Q R,N E L O,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B A D,k E O E,k B O F,k D E E,k G I K,k A A L,k E D R,k F L B,k B A B,k D O E,k B J B,k A G O,k E J D,k I F J,k D E G,k D E I,k G J G,k G J I,k I F L,k I F M,k D I E,k E S I,k E T K,k G M B,k A B B,k D Q I,k F M T,k A B A,k A I M,k F F O,k A I S,k A B S,k D Q Q,k F O A,k E B A,k B G E,k F K A,k G O M,k D L I]),
  ([P G I K,P E I K,N L Q R,P R S T,N A D E,N E L O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E Q,k B K R,k I F I,k A S A,k B A D,k B I O,k D E E,k G I K,k A A L,k E B B,k E D R,k E K A,k F L B,k F O G,k B I R,k B A B,k D K K,k E J I,k A B K,k B J B,k B E S,k D M J,k D M L,k E J D,k A Q I,k B J I,k G J K,k D E I,k B J L,k G J I,k I F O,k B M B,k D I E,k G L T,k A D B,k D F J,k I F K,k B G G,k E B R,k E M J,k I D A,k B G E,k B K S,k F T M,k F T R,k I D E,k F O A,k B J Q,k B L G,k B K J,k B R B,k F J G,k A I S,k F A G,k E D S,k F F G,k F A K,k D Q K,k F J D,k G G F,k E R S,k G M J,k G D J,k F D T,k B B K,k D O Q,k D D K,k B Q D,k F J A]), ([N D L Q,P I O R,N L Q R,P E I K,P I K Q,P D E L],[k A A J,k F F J,k I A S,k B M Q,k G A A]),
  ([P B D L,N K M Q,N J K R,N A D E,P R S T,P D L Q],[k A A B,k A A E,k A A G,k A A J,k A A O,k A A Q,k B E K,k E D R,k B J B,k D Q Q,k E R T,k G M M,k E B R,k B M A,k D M F,k D O E,k E Q F,k F L S,k D Q I,k A I S]), ([N B D L,N E Q R,N E L O,N A B F,P F G I,P G I L],[k A A B,k A A K,k A A M,k A A O,k A A Q,k E T I,k A A L,k E T L,k B J I,k B J O,k F O D,k G B K,k D K G]),
  ([P E I K,N L Q R,N E L O,P R S T,N A D E],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B K R,k I F I,k I F Q,k D J G,k G I K,k G J E,k A A L,k E D R,k E K A,k F O G,k B J B,k B E S,k D M L,k D J B,k G J K,k A S O,k D E M,k D J Q,k I F R,k A J D,k E F Q,k I F T,k A E A,k D Q Q,k D R B,k G M M,k D J D,k D K D,k F J T,k E J I,k E S D,k B J I]), ([P D L Q,P D G J,P R S T,N K M R,P B D L,N J K R,N J L Q,N A D E],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k I F S,k G I K,k A A L,k E D R,k E K F,k B E M,k B J B,k D K A,k D M G,k D Q I,k D Q Q,k E J I,k G L O,k G O M,k D F J,k F J B]),
  ([N L Q R,N A D E,P R S T,N E L O],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k A A O,k A A Q,k I F I,k I G A,k B A D,k D J G,k G I K,k G J E,k A A L,k A L S,k E B B,k E D R,k E K A,k F O G,k A M M,k G J F,k A L R,k A B K,k B J B,k B K F,k B E S,k D M L,k B D S,k G J K,k D D O,k A M R,k F M J,k F M K,k F M L,k F M M,k B A K,k B J J,k B J O,k D I E,k B L I,k D I M,k E T L,k G J I,k A K A,k G L J,k G M B,k A M Q,k A S F,k D B G,k D E I,k D Q G,k D D M,k D D R,k B K O,k A S E,k D O O,k E D G,k E D I,k B Q T,k G J J,k B Q F,k B A J,k A I L,k I G B,k A J E,k F F M,k F J E,k D K B,k E D J,k D F F,k D F I,k D F J,k F G K,k G L M,k G L S,k D Q K,k G K Q,k F E Q,k G T D]), ([N I K R,N I L T,P K M Q,P R S T,N D L Q,N E I K,N M Q R,N B D G,N J K Q,N G I K,P I O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B G,k G K K,k A A L,k E D R,k F M K,k G O J,k F M J,k B M E,k D I E,k D K B,k D G D,k F M M,k G F K,k E J I,k F S O,k D I M,k B Q F,k B M K,k G L I,k E E D,k D F F,k F G K,k D G T,k F L J,k F G R,k G K Q,k F I O,k G L S,k D D L]),
  ([N I K O,N I Q R,N D L Q,N E I K,N M Q R,N A L Q,P K M Q,P G J R,N B D G,N K Q R,N J K Q,N G I Q],[k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k D K B,k A A L,k F M K,k E D R,k E J I,k D I E,k B J B,k B M E,k G F R,k F M M,k B Q F,k D I M,k F I S,k G L I,k E R A,k D F F,k B Q M,k F G K,k F G R,k D G T,k F L J]), ([N F J O,N I Q R,P G J R,N A L Q,N B D G,N D I K,N G I Q,N A B F],[k A A B,k A A J,k A A K,k A A O,k A A Q,k B J O,k D I E,k E D R,k E S Q,k G F R,k B J B,k B Q F,k E R A,k F I S])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N B D I,N G K M,P R S T,N I L R,N E L R,N E L O,N A B F,P B F G,N D I K],[k A A G,k A A M,k A A O,k A A Q,k I E Q,k B Q L,k E S O,k E S Q,k G Q G,k D F K,k B J M,k G I Q,k F O I,k D M Q]), ([P G I L,N A B F,N E L O,P R S T,P K M Q,N D L Q,N G I Q,N A L Q,N E L R,N I L R,N E I M,N D L S,N M Q R,N J K Q,P F G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B A D,k B M O,k B I O,k A A L,k E D R,k E K D,k F O G,k B A B,k E J G,k F O B,k A G G,k B J B,k G O J,k D M J,k D M L,k E J D,k G L G,k D J Q,k A J K,k D K B,k D J B,k G F S,k D O O,k E J I,k F F J,k B Q I,k B J I,k I G E,k F G L,k B A I,k G L D,k G K O,k D F J,k I G F,k F G S,k I G G,k I G I,k F M R,k E R A,k B D E,k F I S,k F I T,k G L F,k B Q E,k D F Q,k G F Q,k E S G,k D I A,k I F M,k F E T,k F L J,k F M T,k G J Q]),
  ([P F J O,N E I K,N I L R,N E L O,P R S T,N G I Q,P G K L,N J K M,P D E I,N A L Q,N F G J,N E L R,N A B F,N G K M,P I O R,N D L S,N G K O,N E I M],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E Q,k B J I,k B O F,k B I O,k D K O,k F M D,k F M K,k F M Q,k F M R,k G A L,k A L S,k E D R,k B I R,k D K Q,k G Q G,k D K M,k B B G,k G J K,k A I D,k A O A,k B D E,k G A O,k B J B,k G L T,k F K K,k E R Q,k A Q B,k E D Q,k E J A,k G I I,k B J S,k D F J,k I G I,k F Q S,k E O G,k G T D,k D Q E,k E R A,k F B K,k G L D,k G L F,k G L G,k D I I,k D F B,k F I Q,k F I S,k I G J,k A O E,k B O K,k A I I,k F S R,k F S T,k F T B,k B L S,k D B T,k F M T,k D O Q,k B Q E,k G E K,k A R Q,k D M Q,k E Q G,k G I Q]), ([P M O R,N F J O,N A L Q,N G I Q,N A B F,P R S T,P K M Q,N D L Q,N M Q R,P F G I,N G I L,N J K Q],[k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B J O,k B G R,k G E T,k A A L,k E D A,k E D R,k E K D,k A D D,k B J B,k G O J,k B O S,k D K B,k G L I,k A T E,k E J I,k A T D,k A F J,k D F F,k I A D,k G E R,k I A T,k D G T,k G L G,k F D F,k F L J,k D O Q,k F G R,k G K Q,k I G G,k G L S,k D F J]),
  ([N A B F,P F G I,N A L Q,P R S T,N I L R,N E L R,N E L O,N D L S,N G I Q,P K M Q,N D L Q,N M Q R,N J K Q,N J K M,P I M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I B R,k B A D,k B O F,k B I O,k A A L,k E D A,k E D R,k E K D,k F L D,k F O G,k G Q G,k B A B,k F O B,k A D D,k B J B,k B M E,k G O J,k A I D,k D M J,k E J D,k D J Q,k A A S,k D K B,k D J B,k A T E,k E J I,k A T D,k B J I,k E S D,k F F J,k F F K,k I G J,k D J I,k G E T,k G F A,k A L I,k I G K,k A Q T,k B J O,k B L F,k D I B,k D I E,k I G L,k D G E,k E S J,k G E S,k B E A,k B I F,k D I M,k D M T,k F J M,k A T R,k F M B,k F M M,k E E D,k B B G,k F G S,k B M J,k E S Q,k I A K,k E R A,k G L D,k G L G,k G D E,k F I R]), ([N M O R,P A B F,N A D E,P F G I,P R S T,N E L O],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k B K R,k I F I,k I F M,k B I O,k D I M,k D L B,k D M T,k A A L,k E B B,k E D R,k E K D,k F O G,k E F L,k E J A,k F O E,k A B K,k B K F,k G O J,k D M J,k F Q L,k F Q S,k B L A,k I A Q,k D K B,k A T E,k E G B,k A T D,k B S F,k D S L,k D S M,k E O J,k G F A,k D F O,k F M E,k F F F]),
  ([P I K M,N I L T,P K M Q,N D L Q,N A D E,P A B F,N F K M,N J M Q,P R S T,P M O R,N I L R,N A L Q],[k A A B,k A A G,k A A O,k A A Q,k B B D,k G K Q,k G J Q,k D S S,k E B B,k E O D,k G L S,k B T M,k A B D,k B T L,k E O O,k F T F,k F F O,k E R E,k B R T]), ([N I K M,P A B F,N A D E,N D L Q,P I K Q,P F J M],[k A A A,k A A B,k A A O,k A A Q,k F L J,k E B B,k E D R,k F F J,k A B K,k B K E,k E O K,k E J M,k B S R,k B L D,k F G B]),
  ([P F G I,P K M Q,P R S T,N A D E,N E L O,N D L S,N M Q R,N J K M,N D L M],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k B K R,k I G D,k D D E,k B A D,k A A L,k A L S,k E K D,k F L D,k B G Q,k E B Q,k E F L,k E J A,k B A B,k G O J,k A I D,k B G O,k A O K,k F Q L,k F Q S,k F R B,k E J D,k E F M,k E I M,k F L M,k D K B,k D J B,k D J K,k E J I,k I G M,k D S S,k I G O,k A F G,k B G R,k G L I,k B T E,k D A F,k F Q T,k I G R,k F R S,k I G Q,k I A T]), ([P I K M,P M O R,P K O R,N D L Q,P K M Q,N E L Q,N F G I,P R S T,N I L R,P D G L],[k A A G,k A A J,k A A O,k A A Q,k D E S,k G J Q,k I F J,k A Q M,k F K T,k D F K,k F R K,k B M I,k E E B,k F F E,k G L G,k D F B]),
  ([N E I K,P D J M,P R S T,N A L Q,P D G L,N D L Q,P G I K,N I K M],[k A A B,k A A D,k A A G,k A A J,k A A O,k A A Q,k D D S,k F L J,k E D R,k E K D,k B J B,k G O I,k G O J,k D I A,k D E A,k F G G,k B Q D,k D O T,k E Q T,k G I A,k F I K]), ([P I K Q,P E I K,N D L Q,N E L Q,P G I K],[k A A D,k A A J,k F F J,k F R F,k B M L,k A M A,k A L T]),
  ([P E I J,P M O R,N A L Q,N D L R,P I J O,P K M Q,N D L Q,P F I K,N M Q R,N E L Q,P G I M,N A D E,P G I K,P I J R,N K Q R],[k A A A,k A A B,k A A D,k A A J,k A A M,k A A O,k B G R,k B G S,k F R R,k F J J,k F T I,k A S A,k A L T,k A A L,k D I B,k B J D,k A M A,k E J I,k F R G,k G S I,k A Q I,k D G O,k B J L,k E S I,k A I Q,k F F O,k A I O,k F M T,k E R B,k F I A,k F A A]), ([P M O R,N M Q R,N D L Q,N A D E,N A L Q,N F G I,P R S T,N G L R,N D L R,P K O R,P K M Q,N D L S,N E L Q,P D G L,N I L R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G R,k I A O,k D E S,k I G T,k B A D,k A Q J,k B S D,k D E G,k D E I,k D E K,k E D R,k E K D,k F Q S,k I G D,k A S B,k D E L,k B A B,k A Q I,k G I O,k B J B,k G O J,k A T Q,k A T D,k D D D,k D Q G,k B Q R,k I I A,k I I B,k D D B,k D G K,k G I T,k G J A,k D Q A,k D I E,k D E T,k B Q Q,k F M R,k I I D,k B K L,k A G T,k F F K,k F K F,k F F O,k D G O,k F M T,k B F F,k F I A,k G F J,k G O I,k F D E,k B D I,k D O Q,k D F D,k B Q D,k A K J,k F J A,k F G O,k E R B,k F M G,k E T T,k F A A,k D G B,k B J L,k F F I,k E O J]),
  ([P A B F,N F G I,P R S T,P E G I,N D L Q,N A D E,P D F G],[k A A D,k A A G,k A A I,k B S D,k D E R,k E O J,k G R L,k F F E,k G L G,k D F B]), ([P L M Q,N D L S,N A D E,P R S T,N E L O,N D L R,N D L M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B K R,k I G D,k E O G,k B I O,k B B R,k E B B,k E D R,k E K D,k F L B,k F L D,k F O G,k A L G,k B G Q,k E B Q,k E F L,k E M R,k A B K,k B J B,k B K E,k B K F,k G O J,k A G O,k A I D,k D M J,k D M L,k F F Q,k B G O,k G T D,k E J M,k F L S,k E I A,k E I M,k B L D,k I G S,k A J M,k D E G,k D E Q,k I I E,k D I M,k D M T,k I F M,k F O I,k F O K,k G I S,k B L E,k B K L,k F G B,k F F J,k A Q K,k F M M,k D F O,k F G S,k G F I,k F B Q,k F K T,k D O O,k I I F,k B J M,k E S L,k E S Q,k A K R,k D Q E,k E R A,k G L G,k A K K,k D F B])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P B D L,N A D E,P R S T,N E L O],[k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B K R,k I G D,k A A L,k E D R,k E K D,k E F L,k G O K,k G O O,k G O R,k B J B,k G O J,k F Q S,k D Q K,k D Q S,k D Q T,k B D R,k D D D,k D K B,k I I G,k B D Q,k D Q G,k E J I,k A O J,k D F I,k B K S,k I D G]), ([N E I K,P B F G,N B D L,P K O R,N D L Q,P M O R,N E L Q,P R S T,N I L R,P D G L,P K O Q,P L M T,P F J O,P F J M],[k A A I,k A A J,k A A M,k A A O,k B M M,k B O G,k F L J,k F M K,k F M Q,k G J Q,k F G S,k A I D,k E E M,k A D S,k G I I,k E S O,k G T D,k D F K,k I G T,k G E T,k E T I]),
  ([N A B F,N D L Q,N E L Q,N B D L,P R S T,N I L R,P L M T,N E L O,N E L R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B A D,k B O F,k B I O,k A A L,k E D R,k E K D,k E T L,k F L B,k F O G,k F Q S,k B A B,k B M D,k G O J,k B J M,k B J O,k A G O,k D M J,k D M L,k E J M,k D K B,k F O I,k A D Q,k B J L,k E J I,k D M T,k B Q D,k E T K,k B J I,k D G K,k I I J,k F G G,k F F J,k F R T,k E S D,k D E M]), ([P F J M,N G K M,P A B F,N B D L,P G K L,N K Q R,N A D E,N D L Q,N I K M],[k A A D,k A A O,k I G R,k F L G,k D J B,k E T F,k G S I,k B R E]),
  ([P K M Q,N I K O,N A D E,P R S T,N E L O],[k A A B,k A A D,k A A G,k A A O,k A A Q,k B K R,k I G D,k I I I,k E K D,k F L B,k F L D,k B G Q,k E F L,k E J A,k G O K,k E T L,k G O J,k A G O,k A I D,k B G O,k F Q S,k A D Q,k A D S,k E F M,k E I M,k D K B,k B Q D,k B Q M,k I I K,k A T E,k A K E,k F G R,k A T D,k F G L,k I I L,k B T E,k B T F,k G L I,k I A E,k I G O,k F G G,k D E L]), ([P E I K,N A D E,P R S T,N E L O],[k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k B K R,k I G A,k I I I,k B I O,k E B B,k E K D,k F L B,k F L D,k F O G,k B G Q,k E F L,k E J A,k G O K,k E T L,k G O J,k A I D,k D M J,k B G O,k F Q S,k F R T,k E F M,k E I M,k B D R,k D A T,k I I M,k I I K,k B D Q,k G T B,k G T D,k A B D,k B T K,k A L D,k F Q D,k I F B,k D S D,k D J B,k A E J,k G S I,k B R E]),
  ([N L M Q,N B D L,P F G I,P A B E,N E I K,P R S T,N I Q R,N I L M,P K O Q,P F J Q],[k A A O,k D A O,k D J F,k G I I,k F Q D,k E T I,k I F A]), ([N A D E,N E L O,P R S T],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k B K R,k I E Q,k I G D,k I I I,k I I O,k B I O,k A A L,k A L S,k E B B,k E K D,k F L B,k F L D,k F O G,k G Q G,k B G Q,k E B Q,k E F L,k E J A,k G O K,k G O O,k E T L,k B K M,k A B K,k G O J,k A G O,k D M J,k B G O,k F Q S,k E E M,k E E Q,k D E A,k A D Q,k F R D,k E F M,k B D R,k D K B,k B Q D,k B L I,k I I K,k B D Q,k E J I,k E T M,k F G G,k A B D,k B T K,k B K T,k F K T,k I I F,k I G O,k B G T,k G L I,k B T E,k D A F,k F L J,k F Q T,k I A T,k G L G,k I I Q,k G T D,k F G F,k I G Q]),
  ([P D E I,N B F J,P R S T,N E L Q,P A D E,P I O R,P I O Q],[k A A B,k A A G,k A A J,k A A O,k A A Q,k D T O,k A L S,k F L D,k A L R,k D T K,k D T Q,k G L G,k B M S,k A M Q,k B A O,k G K O,k B T L,k F S R,k F T M,k E R J,k E B Q]), ([P A B F,N D L Q,P R S T,N E L M,N E L O,P K M Q,P I K Q,P F G I],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E Q,k I I R,k E O D,k B O E,k A A L,k D S S,k G Q G,k I A S,k A L M,k F O B,k F Q S,k A L L,k F Q R,k D J M,k D J Q,k D K B,k I I S,k E J I,k A G K,k B M M,k B M Q,k E S D,k B M G,k F R S,k I F R,k F T J,k B S F,k D G G,k E B Q,k F O J,k E R K,k D M Q,k B O B,k F S B]),
  ([P L Q R,N A B F,P R S T,N E L O,P F G I,N D L Q,N M Q R,N J K M,P I M Q,P B D L],[k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k I I R,k D M F,k B G Q,k E B Q,k E M I,k G O O,k G O R,k A D K,k A A L,k E D R,k F L D,k B G O,k F Q S,k E A I,k F Q L,k B J B,k E M E,k D Q T,k I G M]), ([N D L Q,P F G I,N E L O,P R S T,N M Q R,N E L M,P I K Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I B G,k I I R,k E O D,k B O E,k B A R,k A A L,k A L S,k F L S,k F O G,k G Q G,k I A S,k F L M,k F O B,k A L R,k D M F,k D M L,k F Q S,k D J K,k D J M,k D J Q,k D T Q,k I I T,k D K B,k B M S,k E J I,k B J I,k E S D,k D T F,k I I S,k E T L,k I J A,k G A B,k G J K,k D I E,k F M K]),
  ([N E L Q,N L Q S,P E J R,N K Q R,N L Q R,P E G J],[k A A B,k A A M,k A A O,k A A Q,k G D F,k F T R,k A A L,k F Q S,k D F J,k D K B,k E J I]), ([P F G I,N E L M,N E L O,P R S T,N M Q R,P I K Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k I I R,k I J B,k B A G,k B J A,k E O D,k B O E,k B A R,k B A S,k A A L,k A L S,k E D A,k F L S,k E J A,k B A K,k B I T,k A B M,k A J D,k A L M,k E J D,k F L M,k A L R,k A D D,k D J G,k G J E,k A B S,k E A S,k E A L,k A L L,k E J M,k D T Q,k E B A,k D T E,k B O Q,k B M R,k B O A,k B M G,k I J D,k E A F,k G L O,k G M M,k D J D,k D K D,k F K D,k E J I,k D F J,k F T K,k G O M,k D J L,k D M G,k G J J,k D G G,k I F L,k G M B,k G B O,k G J G,k B D F,k B S F,k A M O,k E S D,k D T L]),
  ([P E L Q,N E L M,P R S T,P K M Q,N E L O,N F G I],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I I R,k B A D,k B S D,k D E G,k D E I,k E M I,k B O E,k D E E,k G I K,k A L S,k F L B,k F O G,k B A B,k G J G,k G J I,k A J F,k E A F,k A L R,k A G O,k D M L,k I F M,k D I E,k E A L,k G J K,k G M B,k F O A,k D E M,k F M K,k F M T,k B G E,k I F J,k D T F,k D T R,k G O M,k B M L,k E S G,k D L I,k A L T,k D F K,k A M I,k G B Q]), ([N L Q R,P K M Q,N F I K,P R S T,N E L O,N F G I],[k A A B,k A A D,k A A J,k A A K,k A A M,k A A O,k A A Q,k D E G,k B O F,k F L B,k F O G,k G J G,k A G O,k D M L,k I F L,k G J K,k I F J,k D E M])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P I K M,N A L Q,P R S T,N E L O,P K M Q,N F G I,N E L Q,N D L Q,N I L R],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k I I R,k F R S,k B O F,k A L S,k F L B,k F L D,k F O G,k B M M,k A L R,k A G O,k D M L,k D T K,k E R J,k D T Q,k I G T,k G L G,k B M R,k I F M,k F T A]), ([P L M Q,P I K Q,P R S T,N E L O],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k I I R,k E O G,k B O F,k B I O,k A L S,k E D R,k F L B,k F L D,k F O G,k A A R,k A B M,k D T S,k A L R,k B M D,k A G O,k A I D,k D M J,k F L S,k I J E,k D R S,k D T Q,k A B O,k A B Q,k D M F,k A D J,k B M R,k I J F,k F Q R,k I J G,k B G Q,k E A R,k E B K,k E B Q,k B G O,k E B L,k I J I,k D E L,k G F I,k I I B,k F M O,k I I A,k B Q R]),
  ([N E I K,P I J O,N L M Q,P K O Q,P A D E],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k B M M,k B I O,k F L D,k B I Q,k D T I,k G I G,k G I I,k D I B,k F M K]), ([P E I K,P I O R,P R S T,P D E L,P A D E,N L M Q,P I K Q],[k A A E,k A A G,k A A J,k D T G,k F Q G,k D O E,k B M Q,k E A A,k E B R,k G O K,k E S B,k G A A]),
  ([P I K Q,N E L O,P R S T],[k A A B,k A A E,k A A G,k A A J,k A A K,k A A O,k A A Q,k I I R,k I J J,k B O F,k B I O,k A L S,k E D R,k F O G,k D O E,k A L R,k B M D,k D M J,k E M J,k D T Q,k B B E,k B M S,k F S E,k D G Q,k I J L,k B M M,k I J K,k D T M,k A M Q]), ([N L M Q,P E I J,P R S T,P D E L,P A D E,P G I K,P K O Q,N I K O,P F J O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k A A O,k E L K,k D L F,k D O E,k A A L,k B E Q,k E B R,k E J D,k B G B,k E S B,k D E K,k F O A,k F T T,k E A A,k G O K]),
  ([N E L O,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E Q,k I I R,k I J M,k B A D,k B O F,k B I O,k A A L,k A L S,k E D R,k E K D,k F O G,k G Q G,k B A B,k A L R,k B M D,k G O J,k D M J,k D E A,k D G K,k D J B,k I A E,k B B F,k D T F,k A R T,k E J D,k I F M,k B M L,k E J I,k B S D,k D E I,k D E K,k B G T,k A L T,k G I T,k E L Q,k F T I,k A M I,k D I E,k D F J,k I J O,k D T S,k E O G,k F L R,k D L G,k I J F,k F R K,k F T R,k E B Q,k E R K,k B O B,k E S G,k F S B,k D F K]), ([N D E L,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B A D,k B O G,k E T E,k E D A,k E D R,k F L D,k B A B,k E M I,k A D D,k B M D,k A I E,k D G M,k G J E,k E J M,k B M M,k E S T,k D B A,k B O Q,k E M D,k F B S,k B S T]),
  ([P J K M,P L M O,N E Q R],[k A A A,k A A I,k A A K,k A A O,k A A Q,k G I D,k F L S,k D O J,k G D D]), ([N A B F,N L R S,N E Q R,P L O S,N I L M,N L Q R,N B E L,N B D L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G L,k B A D,k B D D,k D J G,k G J E,k A A L,k E D R,k E K B,k F L A,k F L B,k B G J,k B A B,k D M A,k B J B,k B M D,k B E T,k G B L,k A E J,k I J Q,k I J R,k E J M,k D K D,k B J T,k B R E,k F I E,k F K B,k B J L,k E J I,k E J B,k D R B,k E T K,k B J I,k D L L,k D G L,k E T I,k F B B,k G B M,k D E L,k D E M,k G J J,k G J K,k D M L,k G D R,k B G F,k I J S,k B G I,k D M G]),
  ([P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E Q,k I J Q,k I J R,k B I O,k D L R,k E D R,k E K B,k F L B,k D L S,k I A O,k A J B,k D L O,k A O Q,k E A D,k F K B,k B J B,k B M D,k A J D,k E J A,k A J A,k F I E,k E F M,k E B A,k E B T,k E F Q,k D G M,k D Q L,k E J B,k B E T,k A B S,k E Q R,k F A T,k D O E,k A D A,k B B R,k B L L,k I J T,k E Q A,k G S I,k D J D,k G B F,k B S R,k B S S,k G J J,k G J K,k D M L,k G I B,k B G F,k I J S,k B G I,k D M G]), ([P F G I,N I M R,N F G J,N E L M,N B F I],[k A A K,k A A M,k I K A,k A F D,k A A L,k D O D,k B S G,k F L M,k G F O]),
  ([N I M Q,N D L M,P E G I,N A D E,P A B F,N F G J,N E L M,N B F I,P M R S,P D E I],[k A A A,k A A B,k A A D,k A A K,k A A O,k I K A,k B T B,k E E G,k D O L,k A L O,k E J S,k E J T,k I K B,k B S D,k D E T,k E O J,k F D J]), ([P L M O,P M Q R,N E Q R,P E G I,N A D E,P A B F,N F G J,N B F I],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k I K A,k A Q F,k A Q I,k B I O,k G O S,k E D A,k F L D,k D O D,k A Q G,k D E F,k B S O,k D L O,k G B B,k A E B,k G B A,k B G B,k B K L,k E I T,k I K D,k A O D,k G K F,k A E R,k E E R,k B S B,k G O Q]),
  ([N F G I,P M Q R,P I J O,P E G I,N A D E,P A B F,N I M Q],[k A A D,k A A G,k A A I,k A A K,k I K A,k D F A,k B S D,k D E R,k B I O,k D O D,k E O J,k B I Q,k E D T,k F D J,k B E I,k E I T,k G I G]), ([N J K M,P I K O,N B F I,P E G I,N A D E,P A B F,N E Q R,N K M R,N K M O,N K M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k B L T,k D K A,k D M G,k D M F,k B A F,k B I O,k A A L,k E B B,k E D A,k D O D,k E O Q,k B I Q,k E J I,k A B K,k A D D,k A E B,k G B T,k G J I,k B E I,k I K E,k B K T,k A D L,k B K L,k E F L,k B B O,k B Q Q,k B R R,k E I O,k E E S,k I K F,k A F D,k I K B,k B S G,k A O K,k G E S,k G I G,k E F S])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N B F I,N A D E,P E G I,P A B F,N E Q R,N F I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k I K A,k A F Q,k B S R,k B S S,k B T A,k B I O,k A A L,k A L S,k E B B,k E D R,k F K S,k F L D,k D I O,k D L D,k D O D,k D O K,k D O L,k B A F,k B I Q,k A B K,k B K G,k G B G,k G B E,k G D A,k G J K,k B E I,k G J Q,k B L B,k B K M,k A O T,k B T M,k A Q B,k G A M,k F Q S,k F R B,k I K G,k F L S,k A O I,k A O K,k G A F,k B B Q,k G I G,k I K F,k E E L,k A F D,k E F S,k G M D,k G E S,k D K B,k B S G,k E G B]), ([P K Q R,N L M R,P I K Q,P D E I],[k A A B,k A A E,k A A G,k A A O,k A A Q,k G J D,k G M D,k F L D,k E E L]),
  ([P I L M,N K Q R,P A B F,N A D E,P E G I,P B F I,P F G I],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k I K A,k D S R,k A F A,k B I O,k A A L,k E B B,k F L D,k D O D,k G E A,k B I Q,k E J E,k A B D,k D K B,k B E I,k D R M,k E J I,k G E S,k A E D,k B S G,k B R I,k E O J,k E E D]), ([P E L M,P F G I,P A B F,N A D E,P E G I,P B F I,P I K R,N E Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k I K A,k E O K,k B I O,k D S S,k E B B,k E D R,k F L D,k F L E,k G B I,k D I O,k D O D,k D O L,k E E G,k B I Q,k A B D,k B K G,k A I E,k A O F,k D M O,k G D D,k A R S,k G D B,k E E K,k B T E,k F O Q,k G B J,k D O B,k E F G,k I K J,k I K K,k D A M,k G J B,k G J R,k B R L,k D S B,k A E M]),
  ([P B E I,N B F G,N E L M,N G I M,P M R S,N I L R,N A D E,P A B F,P I K Q,N K Q R,P L Q S],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k I K A,k B I E,k B I O,k B A R,k A A L,k A L S,k D S S,k E B B,k E D R,k F L D,k F L S,k D I O,k D L D,k D O D,k D O K,k D O L,k B I A,k B I Q,k A B D,k A B K,k B K G,k A E O,k B F L,k A T S,k B E I,k D R L,k D R O,k E O T,k D S F,k F Q Q,k F Q S,k F R D,k F T Q,k B L B,k D K B,k G L I,k B L I,k E A R,k E G B,k B T E,k B S G,k F L J,k G F B,k G G B,k G I Q,k G K F,k F G A,k D M F,k A F K,k F G F,k B T M]), ([N B F G,P M R S,N K Q R,P D E L,N I L R,N E I K,N E I J,N E L M,P F G I,N A D E,P A B F,P L Q S],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k I K A,k D E A,k B K L,k B I E,k B I O,k A A L,k A L S,k E B B,k F L S,k D L D,k D O D,k B I A,k B I Q,k F L M,k A B K,k A T S,k B E I,k I K M,k B R L,k B R M,k G J I,k G I Q,k E F L,k D J S,k F Q L,k F Q Q,k E J I,k B L B,k B S G,k G E S,k G F B,k G F R,k G G B,k E F T,k E E T,k F Q O,k G K F,k A F K,k D M F,k B T M,k F Q K]),
  ([P B F G,P F G I,P E G I,P K R S,P A B F,N A D E],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k I K A,k A F D,k D S L,k E O J,k B F S,k B I O,k D L R,k A R K,k D S S,k E B B,k E D R,k F L D,k D I O,k D O D,k A F A,k E K J,k B I Q,k E K O,k A F F,k A B D,k B K G,k B E I,k D A D,k D A E,k G E S,k E E D,k A T D,k B R I,k A E D,k D R G,k D R O,k F S I,k G G I]), ([P B E I,N B F G,N E Q R,N I L R,N E I K,N E I J,N E L M,P F G I,N A D E,P A B F,P L Q S],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k I K A,k B I O,k A A L,k D S S,k E B B,k E D R,k F L D,k D I O,k D O L,k B I Q,k F L M,k G B D,k A B D,k B K G,k A E O,k A R S,k D J R,k D R O,k D S F,k F O Q,k D R R,k F Q S,k G K E,k G L I,k I K M,k B T E,k D O B,k G A G]),
  ([P F G I,N A D E,P A B F,N E Q R,P E G I,P B F I,P I K R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k I K A,k E O K,k I K L,k B I O,k A A L,k D S S,k E B B,k E D R,k E K A,k F L D,k G B I,k D I O,k D L D,k D O D,k D O L,k E E G,k B K Q,k F L S,k B I Q,k A B K,k B K G,k D O G,k D M O,k G B E,k A R S,k B E I,k B G T,k E E O,k E E K,k G J T,k I K Q,k B L B,k F O Q,k I K R,k B R K,k B R M,k G I O,k G I Q,k B T E,k D J S,k G B J,k E G B,k D O B,k B S G,k I K O,k G E S,k G K E,k E F T]), ([P K M Q,P L Q R,N A D E,P A B F,N K M R,N E L Q],[k A A B,k A A G,k A A K,k A A O,k A A Q,k I K A,k A L S,k A R K,k E D R,k D I O,k F R B,k A R J,k B K G,k B T O,k F T E,k E O O,k E Q B,k F F O,k E A R]),
  ([N A D E,P I K R,N E Q R,N G I K,P A B F,N F I K],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k I K A,k B I O,k D S S,k F K T,k F L B,k F L D,k D O D,k D O L,k B I Q,k I K I,k G B K,k B E I,k B G T,k E O K,k I K S,k B T J,k A I E,k A F E,k A Q K,k D E G,k D E I,k D E L,k D E R,k E O J,k G I O,k G J I,k G I Q,k E D T,k E E A,k B T E,k E F L,k D F K,k G I G,k G K G,k G B J,k A O K,k E E F,k D O B,k F L S,k G G K,k I K T,k D M F,k G K F,k I K F]), ([N F G I,P A D E,N E L Q,N E Q R,N G I K],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k A O S,k A Q M,k D E L,k D E M,k D E I,k D E R,k B O G,k B I O,k D T D,k F K T,k F L D,k D I O,k D O D,k D O K,k D O L,k A B M,k B I Q,k A D E,k B M F,k D T E,k G A Q,k G A L,k G A R,k G J I,k G A S,k A R S,k B F M,k B M I,k G J Q,k B O S,k B M L,k E A R,k I J K,k D F K,k D T J,k A L E,k F R K,k F D S,k D M F,k E B O,k G K F,k E Q O,k F O S]),
  ([N E L M,N K M Q,P A D E,P I K R,P K R S,P D E L,P Q R T],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k I K A,k A L S,k D T D,k F L D,k F L S,k D I O,k G Q E,k A L R,k B M F,k D M F,k A R S,k D T Q,k F O T,k F Q E,k B M T,k E B O,k G O Q,k E Q Q,k E A J,k E S J,k G D K,k G D L,k B M M,k B T K,k D T J,k E Q O,k G K F,k F O R]), ([P E L M,P I K R,P K R S,P A D E,P D E L],[k A A B,k A A E,k A A J,k A A O,k A A Q,k A I T,k D T T,k F L D,k D O F,k G J R,k E A K,k D T I,k G D M,k B M M]),
  ([N D E I,N E L Q,N F G J,P F G I],[k A A D,k A A G,k A A J,k A A K,k I K A,k B M L,k E S D,k B I O,k D O D,k A L T,k B S G,k B I Q,k F R J,k B E I]), ([N B F G,N D L M,P D F G,N K M R,P B F K,N F G J],[k A A K,k I K A,k A F K,k B S G,k D O D,k F D Q,k G F T])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P I K R,N F I K,N E Q R,N G I K,P A B F],[k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I L A,k D G F,k B I O,k A A L,k A L S,k D S S,k E D A,k E D R,k E K A,k E K B,k F L B,k F L D,k G B I,k D I O,k D L D,k D O D,k D O L,k B I Q,k A L R,k A D D,k B M F,k D O G,k D M O,k G B E,k G B K,k A R S,k B G T,k D T Q,k G J T,k B O O,k B O S,k B T J,k B M R,k B M S,k F B T,k G D B,k G D O,k A B M,k E A E,k E A G,k I L E,k B T E,k F T Q,k I L B,k F Q E,k I L D,k F Q T,k G A K,k E A R,k F R M,k F R B,k G M E,k D O B,k A L E,k D K E,k A T I,k F D O,k A T D,k I L F,k D T F,k D T J,k F L J,k G I Q,k G K D,k B T M,k I L G,k D S L,k D S M,k G E T,k D F K]), ([P B F G,P E I K,P F G I,P E G I,P K R S,P A B F],[k A A E,k A A J,k D S K,k I K Q,k E S D,k D I R,k D T F]),
  ([P D E I,P F G J,N E Q R,N B F J,N B E I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k I K A,k E E G,k B R Q,k B I O,k A A L,k E K B,k D O D,k D O L,k B R K,k B R L,k A I E,k B I Q,k E J I,k G J I,k B E I,k B G T,k E F L,k G I O,k F Q S,k B T E,k D K B,k F Q T,k G M D,k E E L,k G I G,k A O K,k F L O,k F L S,k D K E,k D J T,k G M E]), ([N E L M,P E I J,P I J M,P D E L,P F G J],[k A A A,k A A B,k A A G,k A A K,k A A M,k I K A,k F M A,k E L K,k E L L,k A A L,k D O L,k E J I,k F L O,k D J S,k D J T,k G M B,k G M E,k E F L,k D K E,k F R Q]),
  ([N F I K,N E Q R,P A B F,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I L I,k A R E,k D G F,k A A L,k A L S,k D S S,k E B B,k E D A,k E D R,k E K A,k F K T,k D I O,k D L D,k D O D,k D O L,k B S T,k D E O,k D G L,k A L R,k A F M,k A B D,k A D D,k B M F,k D O G,k G B E,k G B K,k G F K,k F S M,k B O O,k B O S,k D R L,k I L J,k F B T,k B S G,k E G B,k I L K,k B M L,k E O K,k D T Q,k E A G,k B M R,k G A T,k D A K,k I L L,k A O L,k D T S,k D T T,k D O E,k G M D,k A Q G,k D K B,k F S F]), ([N E Q R,N G I K,P A B F],[k A A A,k A A B,k A A E,k A A J,k A A K,k A A O,k A A Q,k I K A,k I L M,k D I R,k D S S,k E D A,k E D R,k D O D,k A Q L,k D S O,k B M D,k A Q M,k A E B,k E J M,k G B F,k A F D,k B S O,k G F K,k G B T,k B S G,k B M L,k I L K]),
  ([P I J O,N G J K,P D E I,N L M R],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k I K A,k F L D,k D O D,k A I E,k G J B,k G J I,k E E L,k E F L,k G M D,k F Q S,k D K B]), ([P B E I,P E L M,P A B E,N B E Q],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k I K A,k A E Q,k E D R,k F L D,k D I O,k B M F,k A E O,k D R M,k F S S,k D S B,k G J S]),
  ([P E L M,P D E I,P E G I,P A B F,N B E Q],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k E E G,k B I O,k A A L,k E B B,k E D A,k E D R,k E K A,k F L D,k D I O,k D L D,k D O D,k B I Q,k A B D,k A D D,k B M F,k D O G,k A I E,k A T S,k B E I,k I L R,k E E O,k B R L,k G J I,k E F L,k A O I,k A O K,k F Q Q,k G A F,k B B Q,k G I G,k B O O,k B B S,k D T I,k E E L,k I L Q,k I K F,k G M D,k E G B,k E F S,k I K K,k G E S,k A F D,k B S G]), ([N B F G,N B F I,N I L R,N E L Q,N G I K,N E L M,N F G J],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k B S E,k A F J,k B J I,k B S G,k A Q I,k B O E,k B I O,k A A L,k F K T,k D O D,k D O L,k I L F,k I L O,k B S M,k B S Q,k B I Q,k F Q L,k G F M,k E E G,k G D G,k G J O,k B E I,k G F R,k E J F,k B T E,k F R J,k G E M,k E E T,k G K B,k F Q T,k B M G,k G K E,k A M T,k B E E,k D T E,k D O B,k I K O]),
  ([P D E G,P M Q R,P I J O,P E G I,N F G I,P A B F],[k A A G,k A A I,k D E R,k D T E,k E E A,k I K F,k G K F]), ([N B F I,P I J O,P A B F,P D E I,N G I K,P G K L,N F G J],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I L O,k B I O,k A L S,k E B B,k E D A,k E D R,k E K A,k F K T,k F L D,k D I O,k D O D,k D O L,k B I Q,k A B D,k A E B,k B M F,k D O G,k A I E,k G J I,k A R S,k B G T,k D S J,k E E O,k E F L,k I L S,k F L S,k F Q E,k I L T,k A E T,k A F D,k D S M,k B T S,k A Q L,k G I Q,k A F Q,k B T M,k F R B,k D M F,k E B O,k I M A,k E O J,k D T J,k E Q O,k G K F,k B R S]),
  ([P M Q R,N F G I,P A B F,P I M Q,P I J O,P E G I,P D E I],[k A A B,k A A D,k A A G,k A A O,k A A Q,k I M A,k B S D,k G K F,k F L D,k E O J,k D T J]), ([N F G I,P I M Q,N J M Q,P A B F,P I J O,P D E I,N G I K],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k A Q M,k D E L,k I L O,k D E R,k B I O,k E B B,k F K T,k F L D,k D O D,k D O L,k B I Q,k A B D,k I M D,k A I E,k G J I,k B G T,k D S J,k B E F,k E F L,k G I Q,k I L S,k D O B,k D F K,k F L S,k D M F,k F R K,k B M I,k D T E,k E E A,k I K T,k G K D]),
  ([P D E G,P F G I,P A B F,P L Q S,N J M Q,P D E I,N G I Q,N G I K,N B E G,P G J K],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k I K A,k I L O,k B R F,k E E D,k E E G,k B G O,k B I O,k F L B,k F L D,k D O D,k B J F,k B R I,k B R J,k B I Q,k A G Q,k E E O,k D S J,k G F R,k A S G,k B E I,k G F M,k I L S,k E E T,k G E M,k D S L,k D T E,k E E A,k A M T,k G K B,k G K E,k B E E,k I K O,k D O B]), ([P I M Q,P F J M,P D E I,P G J M,P A B F,N G I K,N B E G,P G J K,P I J O],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I L O,k B R F,k A T E,k G E F,k A D F,k B I O,k A A L,k E B B,k E K A,k F L D,k D O D,k D O K,k D O L,k A T D,k B I Q,k E J I,k A B D,k D O G,k A I E,k G J I,k B E I,k B F M,k B G T,k D S J,k B G M,k E F L,k I L S,k F Q T,k F L S,k I M E,k F Q L,k I M F,k B M G,k B M I,k F R J,k F R L,k B S G,k B Q I,k D S M,k E O J,k D T F,k D T J,k E A L,k F L J,k G K F,k G I Q,k D M F,k D F K,k F E S])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N B E I,P G J K,P D E I,N G I K,P A B F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I L O,k A T E,k E E G,k B R Q,k B I O,k A A L,k D S S,k E D A,k E D R,k F K T,k D I O,k D O D,k D O L,k A T D,k B J G,k B R K,k B R L,k A I E,k B I Q,k E J I,k A D D,k B M F,k A E G,k D S J,k G J I,k A R S,k B E I,k B G T,k A F G,k I M B,k B O L,k I L S,k E F L,k G I O,k F Q E,k F R A,k B T E,k D A F,k B T I,k I M G,k B R S,k G J L,k G K A,k E B O,k E I T,k B I J,k E Q L,k E Q O,k E E S,k I K F,k G E D,k F D M,k D M O,k G F B,k I K Q,k B S G]), ([N D E G,P F G I,N E L M,P I K R,P D E L,P K R S,N K M O,P A B F,P Q R T,P G K L,N F G J,N E L Q],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k I K A,k E M K,k I L F,k A D G,k B M G,k B M I,k B M K,k B F S,k B I O,k E B B,k E K M,k F L D,k D L D,k D O D,k G Q E,k B F O,k A B D,k D F E,k F T S,k B E I,k F R L,k I M I,k F R J,k B Q I,k E O T,k B S G,k E A R,k D S M,k E O J,k D F K,k I L D,k F G L]),
  ([P B E G,P K R S,N I L S,P A B E,P E G I,P G K L],[k A A B,k A A J,k A A K,k A A O,k A A Q,k I K A,k D R F,k D R G,k E D R,k D I O,k G G I,k B M F,k F S I]), ([P F G I,P G J K,P D E I,N G I K,P A B F],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I L O,k I M I,k A T E,k G E F,k B I O,k A A L,k D S S,k E B B,k E D A,k E D R,k E K A,k F K T,k F L D,k D I O,k D O D,k D O L,k A T D,k B I Q,k E J I,k A B D,k A D D,k B M F,k D O G,k A E O,k A I E,k A R S,k B G T,k D R L,k D R O,k D S J,k E O T,k D S I,k F O Q,k F S M,k A E Q,k A E S,k I L R,k A Q A,k G A J,k G A L,k G K E,k F Q I,k F Q J,k G D G,k E A R,k D M O,k B O S,k D M M,k G L I,k I M K,k B T E,k F G E,k F L J,k I M F,k G I Q,k I M J]),
  ([P G J K,P D E I,P A B F,N G I K],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k I K A,k I M I,k I M L,k B I O,k D S S,k E B B,k F K T,k F L D,k D O D,k D O L,k A Q J,k B L M,k D E G,k D E I,k D E R,k B I Q,k A B D,k A E F,k A F G,k A B F,k B E I,k B G T,k D R F,k D R M,k G I O,k G I G,k B T E,k D A F,k I M G,k D F A,k G J L,k E Q M,k E B O]), ([P D E I,N G I K,P A B F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k I K A,k I L O,k I M M,k E E G,k B I O,k G I K,k A A L,k D S S,k E B B,k E K B,k F K T,k F L D,k D O L,k A Q R,k B I Q,k A B D,k A I E,k A Q S,k B G T,k D S J,k A F I,k I L S,k F L O,k F L S,k D J S,k D J T,k G M B,k G M E,k E F L,k D K E,k F Q S,k F Q T,k G F D,k B T E,k B S K,k G I O,k F L I]),
  ([N E L Q,N D E I,P A B F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k B M L,k B M M,k B O G,k B I O,k A A L,k D S S,k E D A,k E D R,k F Q S,k D L D,k D O D,k D O L,k A M L,k B I Q,k A D D,k B M D,k A T S,k B E I,k B G T,k E J M,k F Q Q,k F R R,k A F M,k B O O,k B S O,k D E I,k E O K,k I L F,k D T Q,k E G B,k B M R,k D K B,k F S A,k G M D,k D A K,k D T T,k I L L]), ([P D E L,N D E I,P A B F,P E L R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I M Q,k E D R,k E K A,k D O D,k E F L,k B M D,k D O G,k G J I,k E J M,k E A G,k B S O,k E O K]),
  ([N G K L,P E L M,N K Q S,N K M Q,N G L Q],[k A A E,k A A G,k A T K,k D K J,k D K L,k E M G]), ([N G J K,N B G K,N D F J,N A D F],[k A A K,k A A M,k A A O,k A A Q,k I K A,k A A L,k A Q R,k D O K,k E J J,k E K I,k B K B,k D A D,k E O M]),
  ([N G I K,P A B F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I L O,k I M O,k D I R,k B I O,k A A L,k E D A,k E D R,k F K T,k D O D,k D O L,k A D I,k B M M,k I M Q,k B I Q,k A D D,k B M D,k A G K,k B Q O,k A O R,k B E I,k B G T,k E J M,k A D G,k I M R,k B O Q,k B Q D,k B O E,k E T E,k F B T,k F D B,k F B S,k A K I,k B O S,k B Q K,k G D T,k G E B,k G J I,k E M B,k E S T,k E B I,k E G T,k D A T,k B S R,k E Q E,k G D S,k E K K,k E L R,k E Q D,k D A R,k B S D,k E K F,k I M S,k E T D,k I M T,k E J I,k G E Q,k B K T,k F B R]), ([N D E L,P G I K],[k A A A,k A A B,k A A D,k A A J,k A A O,k A A Q,k B A D,k F L B,k B A B,k A G Q,k F D A,k A D G,k B Q D]),
  ([P B E G,P G I K,P D E I,P A B E],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k D R E,k A S A,k B I O,k E D R,k E K A,k F L B,k D I O,k D O D,k D D G,k A T E,k B I Q,k B M F,k D O G,k A E J,k D R J,k E O S,k G J I,k A T D,k A R S,k D S I,k E A R,k D R G,k G A J,k F O M,k D M O,k G G L,k G G J,k G I T,k F S M,k F F J]), ([P A B F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k I K A,k I O A,k B A D,k B I O,k A A L,k E B B,k F L B,k D O D,k D O K,k I O B,k B A B,k B I Q,k A B D,k A G O,k E J D,k B F M,k B L M,k D E I,k A B F,k G J I,k D S T,k E F L,k E G T,k I M Q,k G F I,k I O D,k A E E,k B R E,k B R O,k G S I,k D T F]),
  ([P E G I,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I O E,k A M E,k I O B,k A S A,k B A D,k B I O,k A A L,k E D R,k E K B,k D O D,k D O L,k A M D,k B A B,k B I Q,k E J I,k B J B,k E D B,k E D S,k E J D,k B E I,k B G T,k A D F,k B M G,k D E G,k D E I,k B Q D,k G I O,k G J I,k A K G,k D F F,k E F L,k A K F,k F R A,k F R F,k F R I,k F R R,k D Q A,k B J O,k G I T,k B M L,k E T L,k G M D,k D Q M,k D Q J,k F D L,k G I E,k G M E,k D G T,k G J L,k E T S,k F G I,k F G T,k D E T]), ([P D G I,P I M Q,N J M O,N I K O,N E G I,P B D L,N D L Q],[k A A B,k A A J,k A A K,k A A O,k A A Q,k I K A,k F G I,k E D R,k E K B,k D I O,k D D J,k F L F,k B J B,k B M F,k B B A,k D G S,k F S G,k G K J,k G M O,k F K G,k D Q T])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P E I K,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I O B,k I O F,k A S A,k B A D,k B I O,k E D R,k E K A,k E K B,k F L B,k D I O,k D O D,k D O K,k D O L,k A M A,k B L L,k B R E,k D D F,k D D G,k A T E,k B A B,k B I Q,k B J B,k B M F,k D O G,k A G O,k A L T,k G J I,k A T D,k A R S,k B E I,k B G T,k E B G,k B M L,k G I O,k G G G,k A I B,k I O D,k B J G,k E T G,k D Q M,k F F J,k G I T,k G M D,k D Q J,k F D L,k G I E,k G M E,k G J L,k I O G,k B Q D,k D O Q,k D O S,k A G M,k G G L,k F O M]), ([P G I K],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I O B,k I O F,k I O I,k B I O,k E D R,k F L B,k D I O,k D O D,k B L L,k D D G,k B I Q,k B J B,k B M F,k A G O,k A D A,k G J I,k A R S,k F S M,k E B I,k F O Q,k F Q S,k E M M,k B D R,k D M O,k E G O,k G G J,k B Q D,k D O S]),
  ([N F G I,P I K Q,P D E L,P I J O,P I R S,P B F J,N I L R,P D G I],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I O J,k D E S,k B I O,k E D R,k E S J,k E T L,k F L D,k D I O,k D M A,k D O D,k D O K,k D O L,k A Q M,k D E L,k D E M,k B I Q,k B J B,k B M F,k A I D,k G J I,k G J Q,k B E I,k A B B,k D O O,k D Q R,k D Q M,k D F K,k D T B,k E S L,k F J S,k F G L,k E S Q,k D Q B,k D Q D,k G I G,k G K E,k A G F,k F T G,k F A F,k D M F,k E B O,k G K F,k E Q J,k F E L]), ([P B D I,P M Q R,P I J O,P D I M,P D I L],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k I K A,k B I O,k E D R,k D O D,k B I Q,k B J B,k B E I,k D Q B,k E Q J,k G I G,k E B O]),
  ([N I M Q,P I K Q,N J K Q,P I K R,P K R S,P B F J,P I J O,P D I L,P D E I],[k A A B,k A A E,k A A G,k A A J,k A A K,k A A O,k A A Q,k I K A,k B I O,k E D R,k E S J,k E T L,k D I O,k D O D,k B I Q,k B J B,k B M F,k G J L,k A R S,k F O S,k A I G,k A I F,k I O L,k E S Q,k E I L,k F K L,k F K O,k D M M,k F T G,k D Q T,k G O Q,k F E O,k A D T,k D Q J,k D R A,k D O F]), ([P M Q R,P I M Q,P D I L,P I J O,P B F J],[k A A B,k A A G,k A A J,k A A O,k A A Q,k I O J,k E I O,k G K F,k E D L,k E D R,k G M E,k B J B,k D I T,k D Q D,k A K T,k E S Q]),
  ([N B D I,N E I K,P K M R,P K R S,N D I J,P B F J],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k B J E,k B Q J,k B I O,k E D K,k E D L,k E D R,k E S Q,k E T L,k D I O,k D O L,k B I Q,k D O G,k B M F,k B G T,k D Q R,k F S M,k G I O,k F J R,k F K L,k D D R,k F L J,k D Q T,k D G S,k G M O]), ([N I K M,N K Q R,N G I Q,P B F J,P G J M,N J M O,N M Q R,N D I K,N E I K,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I O J,k D D A,k F D I,k F L K,k F D G,k D M T,k G I K,k E D L,k E D R,k E T L,k D I O,k D O D,k A S M,k D B I,k B M G,k D G S,k D G T,k G M B,k B J B,k B M F,k A S L,k G M O,k G O D,k G E R,k E B S,k D Q T,k D O O,k B Q F,k B Q G,k G G B,k F K I,k F F F,k F S I]),
  ([N E I K,N E L Q,P I J O],[k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I O E,k I O J,k D D Q,k B M M,k B O G,k B I O,k A A L,k E D A,k E D R,k E K A,k F L D,k F Q S,k D I O,k D L D,k D O D,k D O L,k F K T,k B I Q,k A D D,k B J B,k B M F,k D O G,k A I D,k G J I,k A G J,k A R S,k A T S,k B E I,k B G T,k A A S,k F S M,k E E O,k F O Q,k F Q Q,k F R A,k B J J,k B J O,k B L F,k E S J,k E S R,k E T L,k A B B,k D Q M,k D Q R,k D T B,k F G Q,k F J L,k D M O,k B B L,k I O M,k B B J,k F B E,k I O O,k I O K,k F L L,k F B F,k D M F,k F F O,k F T E,k I O Q,k D Q A,k D Q D,k D Q F,k G K E,k D K B,k G L I,k E D J,k D F F,k I O R,k G I Q,k G K D,k D O B,k G F L,k G F Q,k G G A,k D O O,k A L B,k F B G,k E S L,k D F K,k F F B]), ([N E L Q,P I J O],[k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I O E,k I O J,k I O S,k B I O,k A A L,k E D A,k E D R,k E K A,k E K B,k D I O,k D L D,k D O D,k D O K,k D O L,k D I R,k B I Q,k A D D,k B J B,k B M F,k D O G,k G J I,k A T S,k B E I,k B F M,k B G T,k A A S,k F Q Q,k F R A,k F R R,k F R T,k B J J,k B L B,k B J O,k B M L,k B T T,k D E M,k E S J,k E T L,k A I A,k D Q M,k D Q R,k D Q A,k F F J,k F G Q,k A D O,k D J B,k G E M,k B Q J,k E S E,k G M D,k B Q F,k G I J,k D Q J,k D F F,k F D L,k F D M,k F G K,k F J O,k D I T,k D O B,k G M E,k D G T,k D J K,k D O A,k E T S,k F F K,k G M Q,k F S Q,k D Q T,k F K M]),
  ([N D E L],[k A A B,k A A J,k A A K,k A A O,k A A Q,k I K A,k I O E,k A D K,k E T E,k D O K,k E T L,k E K I,k A B I,k B K D]), ([P F J O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I O E,k I Q A,k B I O,k E D R,k D M D,k D O D,k B I Q,k B J B,k B M D,k G A L,k G B K,k B D J,k B E I,k E J M,k A J G,k F R A,k B J L,k A J J,k E F L,k D R B,k G J I,k F B A,k A R F]),
  ([P E L Q,P F G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I O E,k I O J,k I Q A,k I Q B,k G I K,k A A L,k E D R,k E K A,k D I O,k D L D,k D O L,k E F L,k I A S,k B J O,k B J B,k B M F,k B E S,k D J G,k G J E,k G M B,k E S J,k E T L,k D J B,k E J E,k D M O,k D I S,k A E A,k D Q O,k D L T,k G J T,k D R D,k F S M,k F K Q,k G A I,k B J J,k E S D,k F D L,k F I D,k D Q I,k F K R,k D L L]), ([P I K M,P K M R,N I L R,N G J O,P B F G,N J K M,P K M Q,N B L Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I O E,k I Q A,k I Q B,k B A E,k B I O,k G J J,k E D A,k E D R,k F L D,k D L D,k D M A,k D O L,k B J O,k B I Q,k E F L,k A D D,k B J B,k A I D,k G J O,k G J Q,k E T L,k A T S,k I O T,k A A S,k D J S,k D Q M,k D Q R,k F B I,k B A F,k D B G,k D E I,k E D J,k F G R,k B L B,k D F F,k B Q M,k F J K,k D Q D,k D J R,k G K D,k D Q F,k D O B,k F J I,k G F L,k B Q F,k D O O]),
  ([N D I K,N I K M,N G I Q,P B F G,N M Q R,N J K Q],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k I K A,k I O E,k I Q A,k I Q B,k B Q L,k B I O,k E D A,k E D R,k F L D,k D I O,k D O L,k B J O,k B I Q,k A D D,k B J B,k B M F,k A I D,k E S J,k A R S,k B O S,k D Q D,k A I A,k F O Q,k G K E,k D K B,k G L I,k E D J,k I O R,k D F F]), ([N J M O,P I M R,P K M O,N G I M,P D I J,N I J O],[k A A A,k A A B,k A A D,k A A J,k A A O,k A A Q,k I K A,k I O E,k I Q B,k B A L,k E A O,k E I D,k E I E,k D I Q,k E D R,k B J O,k D J J,k B L K,k D O G,k B J B,k E T L,k G M O,k D Q R,k D Q T,k F J Q,k F K M,k D O B])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N M Q R,N I J O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I O E,k I O J,k I Q B,k A S F,k D E I,k D O E,k B I O,k A A L,k E D R,k E K A,k E K B,k F L D,k D I O,k D L D,k D O L,k D I R,k B J O,k A S E,k I Q D,k B I Q,k B J B,k B M F,k D O G,k B G R,k E S J,k E T L,k A O K,k F Q L,k F Q S,k A T S,k F T Q,k A B B,k F L M,k F L S,k F Q Q,k D Q M,k D T B,k D J K,k D M F,k B J J,k F F O,k E S D,k F T E,k E E G,k E E O,k F F K,k F S L,k I Q E,k F S Q,k D I S,k I Q F,k D Q A,k B Q K,k I Q G,k B A M,k G L I,k F L I,k E I L,k G E O,k D G A,k G M A,k G M O,k F K J,k D Q T]), ([P K Q R,P D I K,P I K M,P D E I],[k A A B,k A A E,k A A G,k A A J,k A A K,k A A O,k A A Q,k I K A,k I O E,k I Q B,k E I L,k G M D,k B I O,k E D R,k D I O,k B J O,k B I Q,k B J B,k B M F,k E T L,k A R S,k D Q J,k F O Q,k F D L]),
  ([P D I K,P M Q R,N D L Q,P D E I,N J K Q],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A O,k A A Q,k I K A,k I O E,k I O J,k I Q A,k I Q B,k E E G,k B I O,k E D A,k E D R,k E K A,k E K B,k D I O,k D I R,k I A S,k B J O,k B I Q,k A D D,k B J B,k B M F,k D O G,k G M E,k I O T,k E T L,k A R S,k B O S,k D Q A,k F T Q,k D I T,k B R L,k A B B,k D Q R,k F O O,k B Q K,k I Q J,k D T B,k F J L,k A G S,k E I F,k D J B,k D M M,k D M O,k F T D,k F B D,k F S M,k F K L,k F K O,k D Q T,k G O Q,k F E M,k A D T,k D Q J,k D R A,k D O F]), ([N I J O],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I K A,k I O E,k I Q A,k I Q B,k I Q I,k B A F,k A S F,k D E I,k B I O,k A A L,k E D A,k E D R,k E K A,k F L D,k D I O,k D L D,k B J O,k I Q D,k B I Q,k D J O,k A D D,k B J B,k B M F,k D O G,k A I D,k E S J,k E T L,k F Q S,k A R S,k A T S,k B O S,k F T Q,k D Q R,k F Q Q,k D Q M,k F J L,k B J J,k D M O,k E S D,k E E G,k F F L,k I Q K,k F O O,k A M Q,k A I A,k B Q M,k B M S,k F S M,k D Q B,k D Q D,k G J R,k G K B,k G K F,k D Q J,k F T D,k F E K,k F E M,k E Q J,k E B O]),
  ([],[k A A G,k A A K,k A A M,k I K A,k I Q A,k I Q L,k D O D,k I O T,k G J I,k E F L])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.leaf rs7)))) (.node (.node (.node (.leaf rs8) (.leaf rs9)) (.node (.leaf rs10) (.leaf rs11))) (.node (.node (.leaf rs12) (.leaf rs13)) (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have he12 : EvalCl fn [N F J K] := ⟨N F J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 7 8 <;> first | rfl | exact absurd hv p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3.main
