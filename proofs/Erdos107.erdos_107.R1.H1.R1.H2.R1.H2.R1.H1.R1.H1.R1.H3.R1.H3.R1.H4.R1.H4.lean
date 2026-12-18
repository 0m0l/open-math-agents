import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H4.R1.H4`

Verified kernel-checked V16 Trie-LRAT refutation (2445 original clauses, 494
learned clauses, 15891 unit-propagation hints, max 83 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [N O R S,N R S T], [N O R S], [N K O R], [N I L S,N D F G], [N I L S], [N M O R]]

private def sp0 : List (OrigSpec) := [
  .m3F A B D E, .m1F A B D F, .m3F A B D F, .m3T A B D F, .m3T A B D G, .m2T A B E F, .m3F A B E F, .m1F A B E G,
  .m2T A B E G, .m1F A B E I, .m1F A B F I, .m3F A B G I, .m1T A D E F, .m3T A D E F, .m3T A D E G, .m1T A D E I,
  .m2F A D E I, .m1F A D F I, .m3T A D F K, .m1F A E F G, .m1F A E F I, .m3F A E F I, .m3T A E F J, .m1F A E G I,
  .m3F A E G I, .m1F A E G J, .m1T A F G J, .m3T A F G J, .m1T A F I J, .m3F A I J K, .m3F A I K L, .m3F A I L M
]
private def sp1 : List (OrigSpec) := [
  .m1F B D E F, .m3F B D E F, .m1F B D E G, .m3F B D E G, .m1F B D E I, .m3F B D E I, .m1F B D E J, .m3F B D E J,
  .m1F B D E L, .m1F B D F G, .m1T B D F G, .m2F B D F G, .m3F B D F G, .m3T B D F G, .m1F B D F I, .m3F B D F I,
  .m3T B D F J, .m1F B D F L, .m1F B D G I, .m3F B D G I, .m1F B D G J, .m1T B D I J, .m3T B D I J, .m1T B D I K,
  .m2T B E F G, .m3T B E F G, .m1F B E F I, .m3T B E F I, .m1F B E F J, .m1F B E G I, .m1T B E G I, .m3F B E G L
]
private def sp2 : List (OrigSpec) := [
  .m3T B F G M, .m3T B F I K, .m3F B F I L, .m3F B F L M, .m3F B G I L, .m3F B I J K, .m3F B I J L, .m3F B I L M,
  .m1F D E F G, .m1T D E F G, .m2F D E F G, .m2T D E F G, .m3F D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I,
  .m2F D E F I, .m2T D E F I, .m3F D E F I, .m3T D E F I, .m1F D E F J, .m1T D E F J, .m2T D E F J, .m3T D E F J,
  .m1T D E F K, .m1T D E F L, .m3F D E F L, .m2T D E F O, .m3T D E F O, .m1F D E G I, .m1T D E G I, .m2F D E G I
]
private def sp3 : List (OrigSpec) := [
  .m2T D E G I, .m3F D E G I, .m1T D E G J, .m2T D E G J, .m3T D E G J, .m1F D E G K, .m2T D E G K, .m3F D E G K,
  .m3T D E G K, .m1F D E G L, .m2F D E G L, .m3F D E G L, .m2T D E G M, .m2T D E G O, .m1T D E I J, .m2T D E I J,
  .m3T D E I J, .m1T D E I K, .m2T D E I K, .m3T D E I K, .m2F D E I L, .m3F D E I Q, .m3F D E J L, .m2T D E J O,
  .m3T D E J O, .m1F D E K L, .m1T D E K M, .m3T D E L O, .m1F D F G I, .m1T D F G I, .m3F D F G I, .m3T D F G I
]
private def sp4 : List (OrigSpec) := [
  .m1F D F G J, .m1T D F G J, .m2T D F G J, .m3T D F G J, .m2F D F G K, .m3F D F G K, .m3T D F G K, .m2F D F G L,
  .m2T D F G O, .m3T D F G O, .m1T D F I J, .m2T D F I J, .m3T D F I J, .m1T D F I K, .m3T D F I K, .m2F D F I L,
  .m3F D F I L, .m2F D F J L, .m2T D F J O, .m3T D F J O, .m1F D F K L, .m2F D F K L, .m1F D G I J, .m2T D G I J,
  .m3T D G I J, .m3T D G I K, .m2F D G I L, .m2F D G I S, .m3F D G I S, .m2T D G J O, .m3T D G J O, .m1F D G K L
]
private def sp5 : List (OrigSpec) := [
  .m2F D G K L, .m1T D G K M, .m3F D I J K, .m1F D I K L, .m2T D I K O, .m2F D I K S, .m1F D J K L, .m1T D J K O,
  .m3T D J K O, .m3T D K L S, .m1F E F G I, .m2F E F G I, .m2T E F G I, .m3F E F G I, .m3T E F G I, .m1F E F G J,
  .m2T E F G J, .m3F E F G J, .m3T E F G J, .m1F E F G K, .m3F E F G K, .m1T E F G L, .m2F E F G L, .m3F E F G L,
  .m3F E F G S, .m1T E F I J, .m2T E F I J, .m3T E F I J, .m1F E F I K, .m1T E F I K, .m2F E F I K, .m3F E F I K
]
private def sp6 : List (OrigSpec) := [
  .m1F E F I L, .m1T E F I L, .m2F E F I L, .m2T E F I L, .m3F E F I L, .m1F E F I M, .m2F E F I S, .m1F E F J K,
  .m2T E F J K, .m2F E F J L, .m3F E F J L, .m2T E F J O, .m3T E F J O, .m1F E F K L, .m2T E F K O, .m3T E F K O,
  .m1F E F L M, .m2F E F L M, .m3F E F L M, .m2F E F L Q, .m3F E F L Q, .m1F E F L S, .m2F E F L S, .m3F E F L S,
  .m1F E F S T, .m2T E G I J, .m3T E G I J, .m1F E G I K, .m1T E G I K, .m3F E G I K, .m1F E G I L, .m1T E G I L
]
private def sp7 : List (OrigSpec) := [
  .m2F E G I L, .m2T E G I L, .m3F E G I L, .m1F E G I M, .m2F E G I S, .m3F E G I S, .m2T E G J K, .m3F E G J K,
  .m3T E G J K, .m1F E G J L, .m2F E G J L, .m3F E G J S, .m2F E G K L, .m2F E G K S, .m2F E G L M, .m2F E G L S,
  .m3F E G L S, .m2F E I J K, .m3F E I J K, .m1T E I J L, .m2F E I J L, .m1F E I K L, .m3F E I K L, .m2T E I K M,
  .m2F E I L M, .m2T E I L M, .m3F E I L M, .m3T E I L M, .m2T E I L O, .m3T E I L O, .m2F E I L Q, .m2T E I L Q
]
private def sp8 : List (OrigSpec) := [
  .m3F E I L Q, .m2F E I L S, .m3F E I L S, .m2F E I M S, .m2F E I Q S, .m3F E I Q S, .m2F E J K L, .m3F E J K L,
  .m1T E J K M, .m3F E J K M, .m2T E J K O, .m3T E J K O, .m2F E J L M, .m3F E J L M, .m2T E K L M, .m3F E L M Q,
  .m2F E L M R, .m3F E L M R, .m2F E L Q S, .m2F E L S T, .m3F E L S T, .m2T F G I J, .m3T F G I J, .m1F F G I K,
  .m2T F G I K, .m1F F G I L, .m1T F G I L, .m2F F G I L, .m2T F G I L, .m1F F G I O, .m3F F G I O, .m2F F G I S
]
private def sp9 : List (OrigSpec) := [
  .m3F F G I S, .m1F F G J K, .m2F F G J K, .m3F F G J K, .m3T F G J K, .m2F F G J L, .m1F F G J M, .m2T F G J M,
  .m2T F G J O, .m3F F G J O, .m3T F G J O, .m2F F G J S, .m3F F G J S, .m1F F G K L, .m2F F G K L, .m3F F G K L,
  .m1T F G K O, .m2T F G K O, .m3T F G K O, .m3F F G L M, .m2F F G L S, .m2F F I J K, .m3F F I J K, .m1T F I J L,
  .m2F F I J L, .m2T F I J O, .m1F F I K L, .m2F F I K L, .m3F F I K L, .m1T F I K M, .m2F F I K M, .m3T F I K M
]
private def sp10 : List (OrigSpec) := [
  .m2T F I K O, .m3T F I K O, .m2F F I K S, .m1F F I L M, .m2F F I L M, .m2T F I L M, .m3F F I L M, .m3T F I L M,
  .m2T F I L O, .m3T F I L O, .m1T F I L Q, .m2F F I L Q, .m3F F I L Q, .m2F F I L S, .m3F F I L S, .m2T F I M O,
  .m3F F I M Q, .m2F F I M S, .m2F F I S T, .m1F F J K L, .m2F F J K L, .m3F F J K L, .m1T F J K M, .m2F F J K M,
  .m3F F J K M, .m1T F J K O, .m2T F J K O, .m3T F J K O, .m2F F J L M, .m2T F J M O, .m3T F J M O, .m2T F K L M
]
private def sp11 : List (OrigSpec) := [
  .m2T F K L O, .m2T F K M O, .m3T F K M Q, .m3T F K M S, .m2T F L M O, .m3F F L M Q, .m2F F L M R, .m3F F L M R,
  .m2F F L M S, .m2F F L Q S, .m3F F L Q S, .m3F F M Q R, .m1T G I J K, .m2F G I J K, .m1T G I J L, .m1T G I J M,
  .m1T G I J O, .m2T G I J O, .m3T G I J O, .m1T G I J S, .m1F G I K L, .m3F G I K L, .m2T G I K M, .m3F G I K M,
  .m3T G I K M, .m2T G I K O, .m1T G I K S, .m2F G I K S, .m2F G I L M, .m2T G I L M, .m3F G I L M, .m3T G I L M
]
private def sp12 : List (OrigSpec) := [
  .m1F G I L O, .m2T G I L O, .m3T G I L O, .m2F G I L Q, .m2T G I L Q, .m3F G I L Q, .m1F G I L S, .m1T G I L S,
  .m2F G I L S, .m3F G I L S, .m2T G I M O, .m3F G I M Q, .m2F G I M S, .m3F G I M S, .m2F G I Q S, .m3F G I Q S,
  .m1F G J K L, .m2F G J K L, .m3F G J K L, .m1T G J K M, .m2T G J K M, .m3T G J K M, .m1T G J K O, .m2T G J K O,
  .m3T G J K O, .m3T G J K Q, .m2F G J K S, .m3T G J K S, .m2F G J L M, .m2T G J L M, .m2T G J L O, .m3T G J L S
]
private def sp13 : List (OrigSpec) := [
  .m1T G J M O, .m2T G J M O, .m2T G K L M, .m3T G K L M, .m1F G K L O, .m2T G K L O, .m1F G K L S, .m3T G K L S,
  .m2T G K M O, .m3F G K M O, .m2F G K M S, .m3F G K M S, .m3T G K M S, .m3F G K O Q, .m3F G L M Q, .m1T G L M S,
  .m2F G L M S, .m3F G L M S, .m2F G L Q S, .m3T G M Q S, .m2F I J K L, .m3F I J K L, .m1F I J K M, .m2F I J K M,
  .m2T I J K M, .m3F I J K M, .m1F I J K O, .m1F I J L M, .m2F I J L M, .m2F I J M O, .m2T I K L M, .m3T I K L M
]
private def sp14 : List (OrigSpec) := [
  .m1F I K L Q, .m1F I K L S, .m1F I K M O, .m2T I K M O, .m3F I K M O, .m3T I K M O, .m2F I K M Q, .m3F I K M Q,
  .m2F I K M R, .m3F I K M R, .m3T I K M R, .m2T I K O Q, .m3F I K O Q, .m2F I K O R, .m3F I K O R, .m1F I K Q R,
  .m2F I K Q R, .m3T I K Q S, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1F I L M Q, .m3F I L M Q, .m1T I L M S,
  .m2F I L M S, .m1T I L O S, .m3T I L O S, .m2F I L Q S, .m3T I L Q S, .m2F I L S T, .m3F I L S T, .m3F I M Q R
]
private def sp15 : List (OrigSpec) := [
  .m3T I M Q S, .m3T I O Q R, .m1F J K L M, .m1F J K L O, .m1F J K L Q, .m2F J K L S, .m3F J K L S, .m2F J K L T,
  .m3F J K L T, .m1F J K M O, .m2T J K M O, .m3F J K M O, .m2T J K M Q, .m3T J K M Q, .m2T J K O Q, .m3T J K O Q,
  .m3F J L M O, .m1T J L M Q, .m2F J L M Q, .m3T J L M Q, .m2T J L M R, .m3T J L M R, .m2F J L M S, .m3F J L M S,
  .m3F J L Q R, .m1T J M O Q, .m3F J M Q R, .m3T J O Q R, .m2T K L M O, .m3T K L M O, .m1T K L M Q, .m2F K L M Q
]
private def sp16 : List (OrigSpec) := [
  .m2T K L M Q, .m3T K L M Q, .m3T K L M R, .m1T K L M S, .m2T K L O Q, .m2T K L O R, .m2T K L Q R, .m2T K M O Q,
  .m3F K M O Q, .m3T K M O Q, .m1F K M O R, .m2T K M Q R, .m2T K M R T, .m1T K O Q R, .m2F K O Q R, .m3T K O Q R,
  .m2F K O R S, .m3F K O R S, .m2T K Q R T, .m3T K Q R T, .m1F L M O Q, .m1T L M O Q, .m3F L M O Q, .m2F L M O R,
  .m3F L M O T, .m1F L M Q R, .m2F L M Q R, .m3F L M Q R, .m1F L M Q S, .m1T L M Q S, .m2F L M Q S, .m3T L M Q T
]
private def sp17 : List (OrigSpec) := [
  .m2F L M R T, .m1F L M S T, .m2F L M S T, .m2T L M S T, .m2F L O R S, .m2F L Q S T, .m3F L Q S T, .m2T L R S T,
  .m1T M O Q R, .m2F M O Q R, .m3T M O Q R, .m2F M O R S, .m3F M O R S, .m2F M O R T, .m2F M Q R S, .m3F M Q R S,
  .m2F M Q R T, .m2T M Q R T, .m3T M Q R T, .m2F M Q S T, .m3F M Q S T, .m3T M R S T, .m2F O Q R T, .m2T O Q R T,
  .m3T O Q R T, .m3F O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F K
]
private def sp18 : List (OrigSpec) := [
  .k5 A B D F M, .k5 A B D F O, .k5 A B D G I, .k5 A B D G J, .k5 A B D G K, .k5 A B D G M, .k5 A B D G O, .k5 A B D I J,
  .k5 A B D I O, .k5 A B D J M, .k5 A B D J O, .k5 A B D L M, .k5 A B E F G, .k5 A B E F J, .k5 A B E G J, .k5 A B E I J,
  .k5 A B E J O, .k5 A B F G J, .k5 A B F G K, .k5 A B F I J, .k5 A B F I K, .k5 A B F J O, .k5 A B F M O, .k5 A B G I J,
  .k5 A B G J O, .k5 A D E F G, .k5 A D E F I, .k5 A D E F J, .k5 A D E F O, .k5 A D E G J, .k5 A D E G O, .k5 A D E I J
]
private def sp19 : List (OrigSpec) := [
  .k5 A D E I K, .k5 A D E I O, .k5 A D E J O, .k5 A D E K M, .k5 A D E K O, .k5 A D E L M, .k5 A D E L O, .k5 A D F G J,
  .k5 A D F G O, .k5 A D F I J, .k5 A D F J M, .k5 A D F J O, .k5 A D F K O, .k5 A D F L M, .k5 A D G I J, .k5 A D G J O,
  .k5 A D G K O, .k5 A D G O R, .k5 A D I J O, .k5 A D I K O, .k5 A D I L O, .k5 A D J M O, .k5 A D K M O, .k5 A E F G J,
  .k5 A E F G K, .k5 A E F G M, .k5 A E F G O, .k5 A E F I J, .k5 A E F J M, .k5 A E F J O, .k5 A E F K O, .k5 A E G I J
]
private def sp20 : List (OrigSpec) := [
  .k5 A E G J O, .k5 A E G K O, .k5 A E G M O, .k5 A E I J M, .k5 A E I J O, .k5 A E I L O, .k5 A E J K O, .k5 A E J M O,
  .k5 A E L M O, .k5 A F G I J, .k5 A F G J O, .k5 A F G K M, .k5 A F G K O, .k5 A F G M O, .k5 A F I K M, .k5 A F I L O,
  .k5 A F J K O, .k5 A F J M O, .k5 A G I J O, .k5 A G I L M, .k5 A G I L O, .k5 A G J K M, .k5 A G J M O, .k5 A G J O Q,
  .k5 A I K M O, .k5 A J K M O, .k5 B D F G J, .k5 B D F G K, .k5 B D F G O, .k5 B D F I J, .k5 B D F I K, .k5 B D F J M
]
private def sp21 : List (OrigSpec) := [
  .k5 B D F J O, .k5 B D F L M, .k5 B D F L O, .k5 B D G I J, .k5 B D G J M, .k5 B D G J O, .k5 B D G K O, .k5 B D G L M,
  .k5 B D G L O, .k5 B D G M O, .k5 B D I J O, .k5 B D I K O, .k5 B D I L O, .k5 B D J K M, .k5 B D J K O, .k5 B D J M O,
  .k5 B D J O R, .k5 B D K M O, .k5 B E F G J, .k5 B E F G K, .k5 B E F G O, .k5 B E F J K, .k5 B E F J O, .k5 B E F L M,
  .k5 B E F M O, .k5 B E F O R, .k5 B E G I J, .k5 B E G J O, .k5 B E G K O, .k5 B E I L M, .k5 B E I L O, .k5 B E I L Q
]
private def sp22 : List (OrigSpec) := [
  .k5 B E J K O, .k5 B E L M O, .k5 B E L M Q, .k5 B F G I J, .k5 B F G J O, .k5 B F G K O, .k5 B F I K M, .k5 B F I K O,
  .k5 B F I L O, .k5 B F J K O, .k5 B F K M O, .k5 B F L M O, .k5 B G I L M, .k5 B G I L O, .k5 B G J L O, .k5 B G J M O,
  .k5 D E F G I, .k5 D E F G J, .k5 D E F G K, .k5 D E F G L, .k5 D E F G O, .k5 D E F I J, .k5 D E F I K, .k5 D E F I M,
  .k5 D E F I O, .k5 D E F I S, .k5 D E F J K, .k5 D E F J M, .k5 D E F J O, .k5 D E F K M, .k5 D E F K O, .k5 D E F L M
]
private def sp23 : List (OrigSpec) := [
  .k5 D E F L O, .k5 D E F M O, .k5 D E G I J, .k5 D E G I K, .k5 D E G J M, .k5 D E G J O, .k5 D E G K M, .k5 D E G K O,
  .k5 D E G L M, .k5 D E G L O, .k5 D E G L Q, .k5 D E G M O, .k5 D E G O R, .k5 D E I J M, .k5 D E I J O, .k5 D E I K M,
  .k5 D E I K O, .k5 D E I L M, .k5 D E I L O, .k5 D E I L Q, .k5 D E I M O, .k5 D E I O Q, .k5 D E J K M, .k5 D E J K O,
  .k5 D E J L M, .k5 D E J L O, .k5 D E J M O, .k5 D E J O R, .k5 D E K M O, .k5 D E K O Q, .k5 D E L M O, .k5 D E L M Q
]
private def sp24 : List (OrigSpec) := [
  .k5 D E L Q R, .k5 D E M O Q, .k5 D F G I J, .k5 D F G J O, .k5 D F G K M, .k5 D F G K O, .k5 D F G L M, .k5 D F G L O,
  .k5 D F G L Q, .k5 D F G M O, .k5 D F G O Q, .k5 D F I J M, .k5 D F I J O, .k5 D F I K M, .k5 D F I K O, .k5 D F I K R,
  .k5 D F I L M, .k5 D F I L O, .k5 D F I M O, .k5 D F I O Q, .k5 D F J K M, .k5 D F J K O, .k5 D F J L O, .k5 D F J M O,
  .k5 D F J O R, .k5 D F K M O, .k5 D F K O Q, .k5 D F K O T, .k5 D F K Q R, .k5 D F L M O, .k5 D F M O Q, .k5 D F M Q R
]
private def sp25 : List (OrigSpec) := [
  .k5 D F O Q R, .k5 D G I J O, .k5 D G I K M, .k5 D G I K O, .k5 D G I L M, .k5 D G I L O, .k5 D G I L Q, .k5 D G I M O,
  .k5 D G I O Q, .k5 D G J K M, .k5 D G J K O, .k5 D G J M O, .k5 D G J O Q, .k5 D G K L M, .k5 D G K M O, .k5 D G K O Q,
  .k5 D G K Q R, .k5 D G L M O, .k5 D G M O Q, .k5 D G M Q R, .k5 D I K L M, .k5 D I K M O, .k5 D I K O Q, .k5 D I K Q R,
  .k5 D I L M O, .k5 D J K M O, .k5 D J K M Q, .k5 D J K O Q, .k5 D J K Q R, .k5 D J O R T, .k5 D K L M O, .k5 D K L M Q
]
private def sp26 : List (OrigSpec) := [
  .k5 D K L M R, .k5 D L M Q R, .k5 E F G I J, .k5 E F G J L, .k5 E F G J O, .k5 E F G K O, .k5 E F G K Q, .k5 E F G L M,
  .k5 E F G L O, .k5 E F I J M, .k5 E F I J O, .k5 E F I K M, .k5 E F I K O, .k5 E F I L M, .k5 E F I L O, .k5 E F I L Q,
  .k5 E F I M O, .k5 E F J K O, .k5 E F J L O, .k5 E F J O R, .k5 E F K M O, .k5 E F K O Q, .k5 E F L M O, .k5 E F L M Q,
  .k5 E F L M R, .k5 E F L M T, .k5 E F L Q R, .k5 E F L Q S, .k5 E F L S T, .k5 E G I J M, .k5 E G I J O, .k5 E G I K M
]
private def sp27 : List (OrigSpec) := [
  .k5 E G I K O, .k5 E G I L M, .k5 E G I L O, .k5 E G I L Q, .k5 E G J K M, .k5 E G J K O, .k5 E G J M O, .k5 E G K M O,
  .k5 E G K O Q, .k5 E G K Q R, .k5 E G L M O, .k5 E G L M Q, .k5 E G L Q R, .k5 E I K M O, .k5 E I K M Q, .k5 E I L M O,
  .k5 E I L M Q, .k5 E I L M T, .k5 E I L O Q, .k5 E I L O R, .k5 E I L Q R, .k5 E I L Q T, .k5 E J K M O, .k5 E J K M Q,
  .k5 E J K O Q, .k5 E J K Q R, .k5 E J L M O, .k5 E J M O Q, .k5 E K L M O, .k5 E K L M Q, .k5 E K L M R, .k5 E K M O Q
]
private def sp28 : List (OrigSpec) := [
  .k5 E K M Q R, .k5 E K M S T, .k5 E K O Q R, .k5 E L M O Q, .k5 E L M Q R, .k5 E L M Q S, .k5 E L M Q T, .k5 F G I J M,
  .k5 F G I J O, .k5 F G I K M, .k5 F G I K O, .k5 F G I L M, .k5 F G I L O, .k5 F G I L Q, .k5 F G I M O, .k5 F G I O Q,
  .k5 F G J K M, .k5 F G J K O, .k5 F G J L O, .k5 F G J O Q, .k5 F G J O R, .k5 F G K L M, .k5 F G K M O, .k5 F G K O Q,
  .k5 F G K Q R, .k5 F G L M O, .k5 F G L M Q, .k5 F G M O Q, .k5 F G M O T, .k5 F G M Q R, .k5 F G O Q R, .k5 F G O R T
]
private def sp29 : List (OrigSpec) := [
  .k5 F I J M O, .k5 F I J O Q, .k5 F I K L M, .k5 F I K M O, .k5 F I K O Q, .k5 F I K Q R, .k5 F I L M O, .k5 F I L M Q,
  .k5 F I L M R, .k5 F I L Q R, .k5 F I L Q T, .k5 F I M O Q, .k5 F I M Q R, .k5 F I M R T, .k5 F I O R T, .k5 F I Q R T,
  .k5 F J K M O, .k5 F J K M Q, .k5 F J K M T, .k5 F J K O Q, .k5 F J K O T, .k5 F J K Q R, .k5 F J K R T, .k5 F J L M O,
  .k5 F J L M Q, .k5 F J M O Q, .k5 F J M O T, .k5 F J M Q R, .k5 F J O Q R, .k5 F J O Q T, .k5 F J O R T, .k5 F K L M O
]
private def sp30 : List (OrigSpec) := [
  .k5 F K L M Q, .k5 F K L M R, .k5 F K L Q R, .k5 F K L S T, .k5 F K M Q R, .k5 F K M R T, .k5 F K M S T, .k5 F K Q R T,
  .k5 F K Q S T, .k5 F M O Q T, .k5 F M Q S T, .k5 F O Q R T, .k5 G I J M O, .k5 G I J O Q, .k5 G I J O R, .k5 G I K L M,
  .k5 G I K M O, .k5 G I K M Q, .k5 G I K O Q, .k5 G I K Q R, .k5 G I L M O, .k5 G I L M Q, .k5 G I L M R, .k5 G I L M T,
  .k5 G I L O Q, .k5 G I L O R, .k5 G I L O S, .k5 G I L Q R, .k5 G I M O Q, .k5 G I M Q R, .k5 G I M R T, .k5 G I O R T
]
private def sp31 : List (OrigSpec) := [
  .k5 G I Q R T, .k5 G J K M O, .k5 G J K M Q, .k5 G J K O Q, .k5 G J K O T, .k5 G J K Q R, .k5 G J L M O, .k5 G J L M Q,
  .k5 G J L M R, .k5 G J M O Q, .k5 G J M O T, .k5 G J M Q R, .k5 G J O Q R, .k5 G J O Q T, .k5 G J O R T, .k5 G J Q R T,
  .k5 G K L M O, .k5 G K L M Q, .k5 G K L M R, .k5 G K L Q R, .k5 G K L R T, .k5 G K M Q R, .k5 G K M R T, .k5 G K Q R T,
  .k5 G K Q S T, .k5 G L M Q R, .k5 G L M Q T, .k5 G L Q R T, .k5 G M O Q T, .k5 G O Q R T, .k5 G O Q S T, .k5 I K L M O
]
private def sp32 : List (OrigSpec) := [
  .k5 I K L M Q, .k5 I K M O Q, .k5 I L M R T, .k5 I M Q R T, .k5 J K M O Q, .k5 J K M O S, .k5 J K M O T, .k5 J K M Q R,
  .k5 J K M Q S, .k5 J K M R T, .k5 J K M S T, .k5 J K O Q R, .k5 J K O Q T, .k5 J K Q R T, .k5 J K Q S T, .k5 J L M O Q,
  .k5 J L M Q R, .k5 J L M R T, .k5 J L Q R T, .k5 J M O Q T, .k5 J M Q R T, .k5 J M Q S T, .k5 J O Q R T, .k5 J O Q S T,
  .k5 K L M O Q, .k5 K L M O S, .k5 K L M O T, .k5 K L M Q R, .k5 K L M Q S, .k5 K L M Q T, .k5 K L M R T, .k5 K L M S T
]
private def sp33 : List (OrigSpec) := [
  .k5 K L Q R T, .k5 K L Q S T, .k5 K M O Q R, .k5 K M Q R T, .k5 K M Q S T, .k5 M O Q R T, .k6 A B D E F G, .k6 A B D E F I,
  .k6 A B D E F J, .k6 A B D E F L, .k6 A B D E F S, .k6 A B D E F T, .k6 A B D E G I, .k6 A B D E G L, .k6 A B D E G Q, .k6 A B D E G S,
  .k6 A B D E G T, .k6 A B D E I L, .k6 A B D E I Q, .k6 A B D E I S, .k6 A B D E I T, .k6 A B D E J L, .k6 A B D E K L, .k6 A B D E K S,
  .k6 A B D E L M, .k6 A B D E L Q, .k6 A B D E L S, .k6 A B D E M S, .k6 A B D E Q S, .k6 A B D E S T, .k6 A B D F G I, .k6 A B D F I L
]
private def sp34 : List (OrigSpec) := [
  .k6 A B D F I O, .k6 A B D F I S, .k6 A B D F J S, .k6 A B D F K L, .k6 A B D F L S, .k6 A B D F M S, .k6 A B D G I S, .k6 A B D G J S,
  .k6 A B D G K L, .k6 A B D G L S, .k6 A B D I L M, .k6 A B D I L S, .k6 A B D I M S, .k6 A B D J L S, .k6 A B D L M S, .k6 A B E F L S,
  .k6 A B E F S T, .k6 A B E G L S, .k6 A B E G M S, .k6 A B E G Q S, .k6 A B E G S T, .k6 A B E I L S, .k6 A B E I M S, .k6 A B E I S T,
  .k6 A B E L M Q, .k6 A B E L M S, .k6 A B E L Q S, .k6 A B E L S T, .k6 A B F I L M, .k6 A B F I L S, .k6 A B F K L S, .k6 A B F L M Q
]
private def sp35 : List (OrigSpec) := [
  .k6 A B F L M S, .k6 A B F L Q S, .k6 A B F L S T, .k6 A B G I L S, .k6 A B G I M S, .k6 A B G K L S, .k6 A B G L M S, .k6 A B G L Q S,
  .k6 A B G L S T, .k6 A B I J K L, .k6 A B I K L S, .k6 A B I L M Q, .k6 A B I L M S, .k6 A B I L Q S, .k6 A B I L S T, .k6 A D E F G I,
  .k6 A D E F G J, .k6 A D E F G Q, .k6 A D E F G S, .k6 A D E F G T, .k6 A D E F I S, .k6 A D E F I T, .k6 A D E F L S, .k6 A D E F M S,
  .k6 A D E F Q S, .k6 A D E F S T, .k6 A D E G I S, .k6 A D E G I T, .k6 A D E G K L, .k6 A D E G L S, .k6 A D E G M S, .k6 A D E G Q S
]
private def sp36 : List (OrigSpec) := [
  .k6 A D E G S T, .k6 A D E I L M, .k6 A D E I L S, .k6 A D E I M S, .k6 A D E I Q S, .k6 A D E I Q T, .k6 A D E I S T, .k6 A D E J M S,
  .k6 A D E L M S, .k6 A D E L Q S, .k6 A D E L S T, .k6 A D E Q S T, .k6 A D F G K L, .k6 A D F G L S, .k6 A D F I L S, .k6 A D F I M S,
  .k6 A D F J K L, .k6 A D F L Q S, .k6 A D G I L S, .k6 A D G I M S, .k6 A D I L M S, .k6 A D I L Q S, .k6 A E F I L S, .k6 A E F I M S,
  .k6 A E F K L S, .k6 A E F K L T, .k6 A E F K M Q, .k6 A E F L M Q, .k6 A E F L M S, .k6 A E F L Q S, .k6 A E F L S T, .k6 A E F M R S
]
private def sp37 : List (OrigSpec) := [
  .k6 A E G I K L, .k6 A E G I L S, .k6 A E G L M S, .k6 A E I K L S, .k6 A E I K M Q, .k6 A E I L M Q, .k6 A E I L M S, .k6 A E I L Q S,
  .k6 A E I L S T, .k6 A E J K L S, .k6 A E L M R S, .k6 A E L Q R S, .k6 A E L Q R T, .k6 A F G I L S, .k6 A F G I M S, .k6 A F G I S T,
  .k6 A F G J L S, .k6 A F G J L T, .k6 A F G L M S, .k6 A F I K L S, .k6 A F I L M S, .k6 A F I L Q S, .k6 A F I L S T, .k6 A F I Q S T,
  .k6 A F J K L S, .k6 A F K M Q S, .k6 A G I L M Q, .k6 A G I L M S, .k6 A G I L Q S, .k6 A G I L S T, .k6 A G I Q R S, .k6 A G J L M S
]
private def sp38 : List (OrigSpec) := [
  .k6 A G L Q R S, .k6 A I J K L S, .k6 A I J K M Q, .k6 A I J L M S, .k6 A I K O R S, .k6 A I L M Q S, .k6 A I L M R S, .k6 A I L M S T,
  .k6 A I L Q R S, .k6 A I M Q R S, .k6 A L M O R S, .k6 B D E F G I, .k6 B D E F G L, .k6 B D E F G S, .k6 B D E F G T, .k6 B D E F I K,
  .k6 B D E F I L, .k6 B D E F I M, .k6 B D E F I Q, .k6 B D E F I S, .k6 B D E F I T, .k6 B D E F J K, .k6 B D E F J L, .k6 B D E F K L,
  .k6 B D E F K M, .k6 B D E F L M, .k6 B D E F L Q, .k6 B D E F L S, .k6 B D E F L T, .k6 B D E F M S, .k6 B D E F Q S, .k6 B D E F Q T
]
private def sp39 : List (OrigSpec) := [
  .k6 B D E F S T, .k6 B D E G I Q, .k6 B D E G I S, .k6 B D E G I T, .k6 B D E G J L, .k6 B D E G J S, .k6 B D E G K L, .k6 B D E G L S,
  .k6 B D E G M S, .k6 B D E G Q S, .k6 B D E G S T, .k6 B D E I K S, .k6 B D E I L M, .k6 B D E I L Q, .k6 B D E I L S, .k6 B D E I M S,
  .k6 B D E I O S, .k6 B D E I Q S, .k6 B D E I S T, .k6 B D E J K L, .k6 B D E J L M, .k6 B D E J L S, .k6 B D E J L T, .k6 B D E J M S,
  .k6 B D E K L S, .k6 B D E K L T, .k6 B D E L M Q, .k6 B D E L M R, .k6 B D E L M S, .k6 B D E L Q S, .k6 B D E L S T, .k6 B D E M R S
]
private def sp40 : List (OrigSpec) := [
  .k6 B D F G I Q, .k6 B D F G I S, .k6 B D F G I T, .k6 B D F G J S, .k6 B D F G K L, .k6 B D F G L S, .k6 B D F G S T, .k6 B D F I K L,
  .k6 B D F I L M, .k6 B D F I L S, .k6 B D F I M S, .k6 B D F I Q S, .k6 B D F I S T, .k6 B D F J K L, .k6 B D F J L S, .k6 B D F J L T,
  .k6 B D F J M S, .k6 B D F K L Q, .k6 B D F K L S, .k6 B D F K L T, .k6 B D F K M Q, .k6 B D F K M S, .k6 B D F K Q S, .k6 B D F L M S,
  .k6 B D F L Q S, .k6 B D F L S T, .k6 B D G I L M, .k6 B D G I L S, .k6 B D G I M S, .k6 B D G I Q S, .k6 B D G I Q T, .k6 B D G I S T
]
private def sp41 : List (OrigSpec) := [
  .k6 B D G J K L, .k6 B D G K L Q, .k6 B D G K L S, .k6 B D G K M S, .k6 B D G L M S, .k6 B D G L Q S, .k6 B D G L S T, .k6 B D G O R S,
  .k6 B D I J K L, .k6 B D I K L S, .k6 B D I K M Q, .k6 B D I K M S, .k6 B D I L M Q, .k6 B D I L M S, .k6 B D I L Q S, .k6 B D I L R S,
  .k6 B D I L S T, .k6 B D I O R S, .k6 B D I Q R S, .k6 B D J K L S, .k6 B D J K M S, .k6 B D J L M S, .k6 B D K M Q S, .k6 B D L M R S,
  .k6 B D L Q R S, .k6 B E F G K L, .k6 B E F I L S, .k6 B E F K L S, .k6 B E F L M Q, .k6 B E F L M S, .k6 B E F L Q S, .k6 B E F L S T
]
private def sp42 : List (OrigSpec) := [
  .k6 B E G I K L, .k6 B E G I L S, .k6 B E G J K L, .k6 B E G K M S, .k6 B E G L M S, .k6 B E I K L S, .k6 B E I K M S, .k6 B E I L M Q,
  .k6 B E I L M S, .k6 B E I L Q S, .k6 B E I L S T, .k6 B E I O R S, .k6 B E J K L S, .k6 B E J K M Q, .k6 B E J K M S, .k6 B E J L M S,
  .k6 B E K M Q S, .k6 B E L M Q S, .k6 B E L M R S, .k6 B E L O R S, .k6 B E L Q R S, .k6 B F G I K L, .k6 B F G I L S, .k6 B F G J K L,
  .k6 B F G J L S, .k6 B F I K L S, .k6 B F I K M Q, .k6 B F I L M Q, .k6 B F I L M S, .k6 B F I L M T, .k6 B F I L Q S, .k6 B F I L S T
]
private def sp43 : List (OrigSpec) := [
  .k6 B F J K L S, .k6 B F J K M Q, .k6 B F K M Q S, .k6 B F L M O Q, .k6 B F L M Q S, .k6 B F L M R S, .k6 B F L Q R S, .k6 B F M Q R S,
  .k6 B G I K L S, .k6 B G I L M S, .k6 B G I L Q S, .k6 B G I L S T, .k6 B G J K M Q, .k6 B G J L M S, .k6 B G K M Q S, .k6 B G L Q R S,
  .k6 B I J K L S, .k6 B I J K M Q, .k6 B I J K M S, .k6 B I J K Q S, .k6 B I J L M S, .k6 B I K M Q S, .k6 B I K O R S, .k6 B I L M Q S,
  .k6 B I L M R S, .k6 B I L M S T, .k6 B I L Q R S, .k6 B I M Q R S, .k6 B L M O R S, .k6 D E F I L M, .k6 D E F L M Q, .k6 D E F L Q S
]
private def sp44 : List (OrigSpec) := [
  .k6 D E J K L S, .k6 D E J K Q S, .k6 D F G I K L, .k6 D F G I K M, .k6 D F G I L S, .k6 D F G I Q S, .k6 D F G I S T, .k6 D F G J K L,
  .k6 D F G J L S, .k6 D F G K L S, .k6 D F G K L T, .k6 D F I K L S, .k6 D F I L M S, .k6 D F I L Q S, .k6 D F I L S T, .k6 D F J K L S,
  .k6 D F K O R S, .k6 D F L Q R S, .k6 D F M O R S, .k6 D F O Q R S, .k6 D G I K L S, .k6 D G I L M S, .k6 D G I L S T, .k6 D G J K L Q,
  .k6 D G J K L S, .k6 D G K O R S, .k6 D G K Q R S, .k6 D I J K L S, .k6 D I J K L T, .k6 D I J K M Q, .k6 D I K O R S, .k6 D I L M R S
]
private def sp45 : List (OrigSpec) := [
  .k6 D J K L Q S, .k6 D J M O R S, .k6 D K M O R S, .k6 D L M O R S, .k6 E F G I K L, .k6 E F G I L M, .k6 E F G I L S, .k6 E F G I M S,
  .k6 E F G I O S, .k6 E F G I S T, .k6 E F G J K L, .k6 E F G K L Q, .k6 E F G K L R, .k6 E F G K L S, .k6 E F G K L T, .k6 E F G K M Q,
  .k6 E F G K M S, .k6 E F G L M S, .k6 E F G L Q S, .k6 E F G L S T, .k6 E F G M R S, .k6 E F G Q R S, .k6 E F I J K L, .k6 E F I J K M,
  .k6 E F I K L Q, .k6 E F I K L S, .k6 E F I K M Q, .k6 E F I K M S, .k6 E F I K O R, .k6 E F I K Q S, .k6 E F I L M Q, .k6 E F I L M S
]
private def sp46 : List (OrigSpec) := [
  .k6 E F I L Q S, .k6 E F I L R S, .k6 E F I L S T, .k6 E F I M Q S, .k6 E F I M R S, .k6 E F I O R S, .k6 E F I Q R S, .k6 E F I Q S T,
  .k6 E F J K L Q, .k6 E F J K L R, .k6 E F J K L S, .k6 E F J K L T, .k6 E F J K M Q, .k6 E F J K M S, .k6 E F J K Q S, .k6 E F J L M S,
  .k6 E F J L Q S, .k6 E F J O R S, .k6 E F K M Q S, .k6 E F K M Q T, .k6 E F K M R S, .k6 E F K O R S, .k6 E F K Q R S, .k6 E F L M O Q,
  .k6 E F L M O R, .k6 E F L M Q S, .k6 E F L M R S, .k6 E F L M S T, .k6 E F L O R S, .k6 E F L Q R S, .k6 E F L Q R T, .k6 E F L Q S T
]
private def sp47 : List (OrigSpec) := [
  .k6 E F M Q R S, .k6 E G I K L S, .k6 E G I K M Q, .k6 E G I K M S, .k6 E G I K Q S, .k6 E G I L M Q, .k6 E G I L M S, .k6 E G I L Q S,
  .k6 E G I L S T, .k6 E G I M Q S, .k6 E G I M R S, .k6 E G I O R S, .k6 E G I Q R S, .k6 E G I Q S T, .k6 E G J K L Q, .k6 E G J K L S,
  .k6 E G J K L T, .k6 E G J K M Q, .k6 E G J K M S, .k6 E G K L Q S, .k6 E G K M Q S, .k6 E G K M Q T, .k6 E G K O R S, .k6 E G K Q R S,
  .k6 E G L M Q S, .k6 E G L M R S, .k6 E G L M S T, .k6 E G L O R S, .k6 E G L Q R S, .k6 E I J K L S, .k6 E I J K M Q, .k6 E I J K M S
]
private def sp48 : List (OrigSpec) := [
  .k6 E I J K Q S, .k6 E I J L M S, .k6 E I J O R S, .k6 E I J Q R S, .k6 E I K L Q S, .k6 E I K L S T, .k6 E I K M Q S, .k6 E I K M R S,
  .k6 E I K O Q S, .k6 E I K O R S, .k6 E I K Q R S, .k6 E I L M Q R, .k6 E I L M Q S, .k6 E I L M Q T, .k6 E I L M R S, .k6 E I L M S T,
  .k6 E I L Q R S, .k6 E I M O R S, .k6 E I M Q R S, .k6 E I O Q R S, .k6 E J K L Q S, .k6 E J K L R S, .k6 E J K L S T, .k6 E J M Q R S,
  .k6 E K M O R S, .k6 E K O Q R S, .k6 E K O R S T, .k6 E L M O R S, .k6 E L M Q R S, .k6 E L M R S T, .k6 E M O Q R S, .k6 F G I K L S
]
private def sp49 : List (OrigSpec) := [
  .k6 F G I K M S, .k6 F G I L M S, .k6 F G I L M T, .k6 F G I L Q S, .k6 F G I L S T, .k6 F G I M R S, .k6 F G J K L S, .k6 F G J K M Q,
  .k6 F G J K M S, .k6 F G J O R S, .k6 F G K L Q S, .k6 F G K L R S, .k6 F G K M Q S, .k6 F G K O R S, .k6 F G L M Q S, .k6 F G L M R S,
  .k6 F G L Q R S, .k6 F G M O R S, .k6 F G M Q R S, .k6 F I J K L Q, .k6 F I J K L S, .k6 F I J K L T, .k6 F I J K M Q, .k6 F I J K M S,
  .k6 F I J K Q S, .k6 F I J L M S, .k6 F I J O R S, .k6 F I K M Q S, .k6 F I K O R S, .k6 F I K Q R S, .k6 F I L M Q S, .k6 F I L M R S
]
private def sp50 : List (OrigSpec) := [
  .k6 F I L M R T, .k6 F I L M S T, .k6 F I L Q R S, .k6 F I L Q R T, .k6 F I M O R S, .k6 F I M Q R S, .k6 F J K L Q S, .k6 F J K L R T,
  .k6 F J M O R S, .k6 F K M O R S, .k6 F K M Q R S, .k6 F K O R S T, .k6 F L M O R S, .k6 F L M Q R S, .k6 F M O Q R S, .k6 G I K M Q S,
  .k6 G I K O R S, .k6 G I K Q R S, .k6 G I L M Q S, .k6 G I L M Q T, .k6 G I L M R S, .k6 G I L M S T, .k6 G I L Q R S, .k6 G I L Q S T,
  .k6 G I M O R S, .k6 G I M Q R S, .k6 G I O Q R S, .k6 G J K L Q S, .k6 G J K L R S, .k6 G J K L S T, .k6 G J M O R S, .k6 G K M O R S
]
private def sp51 : List (OrigSpec) := [
  .k6 G K M Q R S, .k6 G K O R S T, .k6 G L M O R S, .k6 G L M Q R S, .k6 G M O Q R S, .k6 I J K L O Q, .k6 I J K L Q S, .k6 I J K L R S,
  .k6 I J K L R T, .k6 I J K L S T, .k6 I J K M Q R, .k6 I J K M Q S, .k6 I J K M Q T, .k6 I J K M R S, .k6 I J K Q R S, .k6 I J L M Q S,
  .k6 I J L M Q T, .k6 I J L M R S, .k6 I J L M S T, .k6 I J L Q R S, .k6 I J M O R S, .k6 I J M Q R S, .k6 I J O Q R S, .k6 I K M O R S,
  .k6 I K M Q R S, .k6 I K O Q R S, .k6 I K O R S T, .k6 I L M Q R S, .k6 I L M Q R T, .k6 I L M Q S T, .k6 I L M R S T, .k6 J L M O R S
]
private def sp52 : List (OrigSpec) := [
  .k6 K M O Q R S, .k6 K M O R S T, .k6 L M O Q R S, .k6 L M O R S T, .k6 M O Q R S T, .j44 A G B D E F, .j44 A G B E D F, .j44 A G B F D E,
  .j44 A G E F B D, .j35 A G B D E F, .j35 A G E B D F, .j35 A G F B D E, .j44 A I B D E F, .j44 A I B D F G, .j44 A I B E D F, .j44 A I B E D G,
  .j44 A I B F D E, .j44 A I B F D G, .j44 A I E F B D, .j35 A I B B D E, .j35 A I B D E F, .j35 A I B D E G, .j35 A I E B D F, .j35 A I E B D G,
  .j35 A I F B D E, .j35 A I F B D G, .j35 A I G B D E, .j35 A I G B E F, .j44 A J B D F G, .j44 A J B E D F, .j44 A J B F D E, .j44 A J B G D E
]
private def sp53 : List (OrigSpec) := [
  .j44 A J B I D E, .j44 A J B I D F, .j44 A J B I F G, .j44 A J E F B D, .j44 A J E F D G, .j44 A J E G B D, .j44 A J E I B D, .j44 A J E I D G,
  .j44 A J E I F G, .j44 A J F I D E, .j35 A J E B D F, .j35 A J F B D E, .j35 A J I B D E, .j35 A J I B D G, .j44 A K B D F G, .j44 A K B E D F,
  .j44 A K B E D G, .j44 A K B F D E, .j44 A K B G D E, .j44 A K B I D E, .j44 A K E F B D, .j44 A K E G B D, .j44 A K F G G J, .j35 A K F B D G,
  .j44 A L B D I K, .j44 A L D E J K, .j35 A L E B D K, .j35 A L E G J K, .j35 A L G D J K, .j35 A L I B D E, .j35 A L I B D F, .j35 A L I D F J
]
private def sp54 : List (OrigSpec) := [
  .j35 A L I D G J, .j35 A L I F G J, .j35 A M L E I K, .j35 A M L E J K, .j35 A M L F J K, .j35 A M L I J K, .j44 A S E G G I, .j44 B I E F D G,
  .j35 B I D D E F, .j35 B I E D F G, .j35 B I F D E G, .j35 B I G D E F, .j44 B J E F D G, .j44 B J E G D E, .j44 B J E G D F, .j44 B J E I D F,
  .j44 B J E I D G, .j44 B J E I F G, .j44 B J F I D E, .j44 B J F I D G, .j44 B J G I D E, .j44 B J G I D F, .j35 B J G D E F, .j35 B J I D E F,
  .j35 B J I D E G, .j35 B J I D F G, .j44 B K E F D G, .j44 B K E F D I, .j44 B K E G D F, .j44 B K E I D F, .j44 B K E I D G, .j44 B K E I D J
]
private def sp55 : List (OrigSpec) := [
  .j44 B K E I G J, .j44 B K F G D E, .j44 B K F I D G, .j44 B K F I D J, .j44 B K F I G J, .j44 B K G I D F, .j44 B K G I D J, .j44 B L E G F J,
  .j35 B L E D F I, .j35 B L E D F J, .j35 B L E D F K, .j35 B L E D G J, .j35 B L E D G K, .j35 B L E D I K, .j35 B L E D J K, .j35 B L E F G J,
  .j35 B L E F G K, .j35 B L E F J K, .j35 B L E G J K, .j35 B L F D E J, .j35 B L F D E K, .j35 B L F D G J, .j35 B L F D G K, .j35 B L F D I K,
  .j35 B L F E G K, .j35 B L F I J K, .j35 B L G D E K, .j35 B L G D F K, .j35 B L G D I K, .j35 B L G D J K, .j35 B L G E F K, .j35 B L G E J K
]
private def sp56 : List (OrigSpec) := [
  .j35 B L I D E F, .j35 B L I D E G, .j35 B L I D E J, .j35 B L I D E K, .j35 B L I D F G, .j35 B L I D F J, .j35 B L I D F K, .j35 B L I D G J,
  .j35 B L I D G K, .j35 B L I D J K, .j35 B L I E F K, .j35 B L I E G K, .j35 B L I F G J, .j35 B L I I J K, .j44 B M E I D G, .j44 B M E J D F,
  .j44 B M F K D G, .j44 B M G K D F, .j44 B M I J D F, .j44 B M I K D E, .j44 B M I K D F, .j44 B M I L D E, .j44 B M I L D F, .j44 B M I L E F,
  .j35 B M I D F J, .j35 B M L D E J, .j35 B M L D E K, .j35 B M L D F J, .j35 B M L D F K, .j35 B M L D I K, .j35 B M L D J K, .j35 B M L E I K
]
private def sp57 : List (OrigSpec) := [
  .j35 B M L E J K, .j35 B M L F J K, .j35 B M L G J K, .j35 B M L I J K, .j44 B O I L D E, .j44 B O I L D F, .j44 B S G I I L, .j44 D J E I F G,
  .j44 D K E F G I, .j44 D K E F G J, .j44 D K E G F J, .j44 D K E I F G, .j44 D K E I F J, .j44 D K E I G J, .j44 D K E I I J, .j44 D K F I G J,
  .j44 D L E F G I, .j44 D L E F G J, .j44 D L E F G K, .j44 D L E F J K, .j44 D L E G F J, .j44 D L E G J K, .j35 D L E F G J, .j35 D L E F G K,
  .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G I K, .j35 D L E G J K, .j35 D L E I J K, .j35 D L F G J K, .j35 D L F I J K, .j35 D L G F J K
]
private def sp58 : List (OrigSpec) := [
  .j35 D L I E G K, .j35 D L I F G J, .j35 D L I F J K, .j35 D L I G J K, .j44 D M E I F G, .j44 D M E I G J, .j44 D M E J F G, .j44 D M E K F G,
  .j44 D M E K F J, .j44 D M E K G J, .j44 D M E L F G, .j44 D M E L F I, .j44 D M E L F J, .j44 D M E L F K, .j44 D M E L G I, .j44 D M E L G K,
  .j44 D M E L I K, .j44 D M E L J K, .j44 D M F I G K, .j44 D M G I F J, .j44 D M G I F K, .j44 D M I K F G, .j44 D M I L F G, .j44 D M I L F J,
  .j44 D M J K F G, .j35 D M L F J K, .j35 D M L G J K, .j35 D M L I J K, .j44 D O E K F J, .j44 D O E M G I, .j44 D O F K G J, .j44 D O G K F J
]
private def sp59 : List (OrigSpec) := [
  .j44 D O I K F J, .j44 D O I L E F, .j44 D O I L F J, .j44 D O K M F J, .j44 D O L M G J, .j44 D Q E F J O, .j44 D Q E K G O, .j44 D Q E L G M,
  .j44 D Q E L J M, .j44 D Q E L K M, .j44 D Q E M G K, .j44 D Q E M I K, .j44 D Q E M J K, .j44 D Q F G J O, .j44 D Q F I G O, .j44 D Q F I J M,
  .j44 D Q F I J O, .j44 D Q F K G O, .j44 D Q F L G O, .j44 D Q F L K M, .j44 D Q F M I K, .j44 D Q F M J O, .j44 D Q G I F O, .j44 D Q G I J O,
  .j44 D Q G K F O, .j44 D Q G L F O, .j44 D Q I J G O, .j44 D Q I K F O, .j44 D Q I K G O, .j44 D Q I L F O, .j44 D Q I L G O, .j44 D Q I M G K
]
private def sp60 : List (OrigSpec) := [
  .j44 D Q J K F O, .j44 D Q J K G O, .j44 D Q J L F O, .j44 D Q J L G O, .j35 D Q E F G O, .j35 D Q E F I M, .j35 D Q E F L M, .j35 D Q E G K M,
  .j35 D Q E I K M, .j35 D Q E I L M, .j35 D Q E J K L, .j35 D Q E J K M, .j35 D Q I F G K, .j35 D Q L F J K, .j35 D Q L F J O, .j44 D S F G G I,
  .j35 D S E F G I, .j35 D S E F G L, .j35 D S E F I L, .j35 D S E F L M, .j35 D S E G I L, .j35 D S E G K L, .j35 D S E G K M, .j35 D S E G L M,
  .j35 D S E I L M, .j35 D S E J K L, .j35 D S E J K M, .j35 D S E J K Q, .j35 D S E K M Q, .j44 D T F I E F, .j35 E K I F G J, .j44 E L F G J K
]
private def sp61 : List (OrigSpec) := [
  .j44 E L F I J K, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F I K, .j35 E L G F J K, .j35 E L G G I K, .j35 E L I F G J,
  .j35 E L I F G K, .j35 E L I F J K, .j35 E L I G J K, .j35 E L I I J K, .j44 E M F L G I, .j44 E M F L G K, .j44 E M F L I K, .j44 E M F L J K,
  .j44 E M G L F I, .j44 E M G L F J, .j44 E M G L F K, .j44 E M G L I K, .j44 E M G L J K, .j44 E M I K F G, .j44 E M I L F G, .j44 E M I L F J,
  .j44 E M I L F K, .j44 E M I L G K, .j44 E M I L J K, .j35 E M L F G K, .j35 E M L F I K, .j35 E M L F J K, .j35 E M L G I K, .j35 E M L G J K
]
private def sp62 : List (OrigSpec) := [
  .j35 E M L I J K, .j44 E O F K G J, .j44 E O F M G I, .j44 E O I L F G, .j44 E O I L F J, .j44 E O L M F I, .j44 E O L M F J, .j44 E O L M G I,
  .j44 E O L M I J, .j44 E Q F I I L, .j44 E Q F I K M, .j44 E Q F L G M, .j44 E Q F L G O, .j44 E Q F L I M, .j44 E Q F L J M, .j44 E Q F L J O,
  .j44 E Q F L K M, .j44 E Q F M G K, .j44 E Q F M G O, .j44 E Q F M I K, .j44 E Q F M J K, .j44 E Q G K F O, .j44 E Q G L F M, .j44 E Q G L F O,
  .j44 E Q G L I K, .j44 E Q G L J M, .j44 E Q G L J O, .j44 E Q G L K M, .j44 E Q G L L M, .j44 E Q G M F K, .j44 E Q G M I K, .j44 E Q G M J K
]
private def sp63 : List (OrigSpec) := [
  .j44 E Q I L F M, .j44 E Q I L F O, .j44 E Q I L G I, .j44 E Q I L G M, .j44 E Q I L G O, .j44 E Q I L J K, .j44 E Q I L J M, .j44 E Q I L J O,
  .j44 E Q I L K M, .j44 E Q I M F K, .j44 E Q I M F O, .j44 E Q I M G K, .j44 E Q I M J K, .j44 E Q I M J O, .j44 E Q J K F O, .j44 E Q J L F M,
  .j44 E Q J L F O, .j44 E Q J L G M, .j44 E Q J M G K, .j44 E Q J M G O, .j44 E Q L M G K, .j44 E Q L M G O, .j44 E Q L M I K, .j44 E Q L M J K,
  .j44 E Q L M J O, .j35 E Q F G I M, .j35 E Q F G K L, .j35 E Q F G K M, .j35 E Q F G L M, .j35 E Q F I K M, .j35 E Q F I L M, .j35 E Q F J K L
]
private def sp64 : List (OrigSpec) := [
  .j35 E Q F J K M, .j35 E Q G F I L, .j35 E Q G F I M, .j35 E Q G F K M, .j35 E Q G F L M, .j35 E Q G I K M, .j35 E Q G I L M, .j35 E Q G J K M,
  .j35 E Q G J L M, .j35 E Q I F G M, .j35 E Q I F K L, .j35 E Q I F K M, .j35 E Q I G K M, .j35 E Q I G L M, .j35 E Q I J K M, .j35 E Q L F I K,
  .j35 E Q L F I M, .j35 E Q L F J K, .j35 E Q L F K M, .j35 E Q L F L M, .j35 E Q L G I K, .j35 E Q L G I M, .j35 E Q L G J K, .j35 E Q L G K M,
  .j35 E Q L I K M, .j35 E Q L I L M, .j35 E Q L J K M, .j44 E R I L M O, .j44 E R I M K O, .j44 E R L M J O, .j44 E S F I I L, .j44 E S G I I L
]
private def sp65 : List (OrigSpec) := [
  .j35 E S F G I L, .j35 E S F G I M, .j35 E S F G K L, .j35 E S F G K M, .j35 E S F G K Q, .j35 E S F G L M, .j35 E S F G L Q, .j35 E S F I K L,
  .j35 E S F I L M, .j35 E S F I L Q, .j35 E S F I L R, .j35 E S F J K L, .j35 E S F J K M, .j35 E S F J K Q, .j35 E S F K M Q, .j35 E S F K O R,
  .j35 E S F L Q R, .j35 E S G F I L, .j35 E S G F K M, .j35 E S G I L M, .j35 E S G I L Q, .j35 E S G J K L, .j35 E S G J K M, .j35 E S G K M Q,
  .j35 E S G K O R, .j35 E S I F G I, .j35 E S I F I L, .j35 E S I F K L, .j35 E S I F K M, .j35 E S I F K Q, .j35 E S I F L M, .j35 E S I G I L
]
private def sp66 : List (OrigSpec) := [
  .j35 E S I G K L, .j35 E S I G K M, .j35 E S I G K Q, .j35 E S I G L M, .j35 E S I J K L, .j35 E S I J K M, .j35 E S I J K Q, .j35 E S I J L M,
  .j35 E S I K O R, .j35 E S I K Q R, .j35 E S I L M Q, .j35 E S I M O R, .j35 E S L F I L, .j35 E S L G I L, .j35 E S L I L M, .j35 E S L I L Q,
  .j35 E S L K O R, .j35 E S M F L M, .j35 E S M I L M, .j35 E S Q F G I, .j35 E S Q F I L, .j35 E S Q I L M, .j35 E T F G L S, .j35 E T F I L S,
  .j35 E T G I L S, .j35 E T I J K L, .j35 E T I L M S, .j35 E T S F L M, .j35 E T S F M R, .j35 E T S I L M, .j35 E T S I L R, .j35 E T S I L S
]
private def sp67 : List (OrigSpec) := [
  .j35 E T S I M R, .j35 E T S I Q R, .j35 E T S L M Q, .j35 E T S L M R, .j35 E T S L Q R, .j35 E T S M Q R, .j44 F L G I J K, .j35 F L G I J K,
  .j35 F L I G J K, .j35 F L J G J K, .j44 F M G L I K, .j44 F M G L J K, .j44 F M I K G J, .j44 F M I L G K, .j44 F M I L I K, .j44 F M I L J K,
  .j35 F M L G I K, .j35 F M L G J K, .j35 F M L I J K, .j44 F O I K G J, .j44 F O I L G J, .j44 F O J K I J, .j44 F O J M I J, .j44 F O K M G J,
  .j44 F O K M I J, .j44 F O L M G J, .j44 F O L M I J, .j44 F Q G I J O, .j44 F Q G L J M, .j44 F Q G L J O, .j44 F Q G L K M, .j44 F Q G L M O
]
private def sp68 : List (OrigSpec) := [
  .j44 F Q G M J O, .j44 F Q G M K O, .j44 F Q I K G O, .j44 F Q I K J O, .j44 F Q I L G O, .j44 F Q I L J M, .j44 F Q I L J O, .j44 F Q I L K M,
  .j44 F Q I L K O, .j44 F Q I L M O, .j44 F Q I M G K, .j44 F Q I M G O, .j44 F Q I M J K, .j44 F Q I M J O, .j44 F Q I M K O, .j44 F Q J K G O,
  .j44 F Q J L G O, .j44 F Q J L M O, .j44 F Q J M G K, .j44 F Q J M G O, .j44 F Q J M K O, .j44 F Q J M M O, .j44 F Q K L G M, .j44 F Q K M G O,
  .j44 F Q K M I O, .j44 F Q L M G K, .j44 F Q L M G O, .j44 F Q L M I O, .j44 F Q L M J O, .j44 F Q L M K O, .j35 F Q G J K L, .j35 F Q I G K L
]
private def sp69 : List (OrigSpec) := [
  .j35 F Q I G K M, .j35 F Q I J K M, .j35 F Q L G I M, .j35 F Q L G J K, .j35 F Q L G J M, .j35 F Q L G J O, .j35 F Q L G K M, .j35 F Q L I J K,
  .j35 F Q L I J M, .j35 F Q L I J O, .j35 F Q L I K M, .j35 F Q L I L M, .j35 F Q L J K M, .j35 F Q M G J O, .j35 F Q M I J K, .j35 F Q M I J O,
  .j44 F R I L M O, .j44 F R I M K O, .j44 F R I Q K O, .j44 F R J L M O, .j44 F R K L M O, .j44 F R K Q I O, .j44 F R L M I O, .j44 F R L M J O,
  .j44 F R L M K O, .j44 F R L Q J O, .j44 F R L Q K O, .j44 F S G I I L, .j44 F S K L O R, .j35 F S G I K L, .j35 F S G I L M, .j35 F S G I L Q
]
private def sp70 : List (OrigSpec) := [
  .j35 F S G J K L, .j35 F S G J L M, .j35 F S G K M Q, .j35 F S G K M R, .j35 F S G K O R, .j35 F S G L M Q, .j35 F S G L M R, .j35 F S G L Q R,
  .j35 F S G M Q R, .j35 F S I G K L, .j35 F S I G K M, .j35 F S I G K Q, .j35 F S I G L M, .j35 F S I G O R, .j35 F S I J K L, .j35 F S I J K M,
  .j35 F S I J K Q, .j35 F S I J L M, .j35 F S I J O Q, .j35 F S I J O R, .j35 F S I K M R, .j35 F S I K O R, .j35 F S I L M Q, .j35 F S I M Q R,
  .j35 F S L G I L, .j35 F S L I L M, .j35 F S M I L M, .j35 F S Q G I L, .j35 F S Q I L M, .j35 F S Q L M R, .j44 F T K M L S, .j44 F T M S L M
]
private def sp71 : List (OrigSpec) := [
  .j35 F T G I L S, .j35 F T I G I S, .j35 F T I G K L, .j35 F T I L M S, .j35 F T L I L M, .j35 F T L I L S, .j35 F T Q I L S, .j35 F T S I K L,
  .j35 F T S I L M, .j35 F T S I L R, .j35 F T S I L S, .j35 F T S I M R, .j35 F T S I Q R, .j35 F T S L M Q, .j35 F T S L M R, .j35 F T S L Q R,
  .j35 F T S M Q R, .j44 G M I L J K, .j44 G O J K L M, .j44 G Q I K J O, .j44 G Q I L J K, .j44 G Q I L J M, .j44 G Q I L J O, .j44 G Q I L K M,
  .j44 G Q I L K O, .j44 G Q I L M O, .j44 G Q I M J K, .j44 G Q I M J O, .j44 G Q I M K O, .j44 G Q J L M O, .j44 G Q K M J O, .j44 G Q L M J K
]
private def sp72 : List (OrigSpec) := [
  .j44 G Q L M J O, .j35 G Q I J K L, .j35 G Q I J K M, .j35 G Q I J L M, .j44 G R I L M O, .j44 G R I M K O, .j44 G R I Q K O, .j44 G R J L M O,
  .j44 G R L M J O, .j44 G R L M K O, .j44 G R L Q J K, .j44 G R L Q K O, .j44 G R M Q K O, .j44 G S K L O R, .j35 G S I J K L, .j35 G S I J K M,
  .j35 G S I J K Q, .j35 G S I J K R, .j35 G S I J L M, .j35 G S I J O R, .j35 G S I K O R, .j35 G S I K Q R, .j35 G S I L M Q, .j35 G S I L M R,
  .j35 G S I L Q R, .j35 G S I M O R, .j35 G S I M Q R, .j35 G S M I L M, .j35 G S Q I K L, .j35 G S Q I L M, .j35 G S Q J L M, .j35 G S Q L M R
]
private def sp73 : List (OrigSpec) := [
  .j44 G T I S L M, .j44 G T K M L S, .j44 G T M R K O, .j44 G T M R O Q, .j44 G T Q R M O, .j35 G T I J K L, .j35 G T I L M S, .j35 G T S I K M,
  .j35 G T S I K S, .j35 G T S I L M, .j35 G T S I L R, .j35 G T S I M R, .j35 G T S I Q R, .j35 G T S K O R, .j35 G T S L M Q, .j35 G T S L M R,
  .j35 G T S L Q R, .j35 G T S M Q R, .j35 I O K J K M, .j35 I O L J K L, .j35 I O L J K M, .j44 I Q K M J O, .j44 I Q L M J K, .j44 I Q L M J O,
  .j44 I Q L M K O, .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q M J K L, .j44 I R K M J O, .j44 I R K Q J O, .j44 I R L M J O, .j44 I R L M K O
]
private def sp74 : List (OrigSpec) := [
  .j44 I R L M O Q, .j44 I R L Q J K, .j44 I R L Q J O, .j44 I R L Q K O, .j44 I R M Q J O, .j44 I R M Q K O, .j35 I S K J K L, .j35 I S M J K Q,
  .j35 I S Q J K L, .j35 I S Q J K M, .j35 I S Q J L M, .j35 I S Q J O R, .j35 I S Q K O R, .j35 I S Q L M R, .j44 I T M R K O, .j44 I T M R O Q,
  .j44 I T M S L S, .j44 I T Q R K O, .j44 I T Q R M O, .j35 I T Q L M S, .j35 I T S J K L, .j35 I T S J K M, .j35 I T S J K S, .j35 I T S J L M,
  .j35 I T S J L R, .j35 I T S J M Q, .j35 I T S K Q R, .j35 I T S L M Q, .j35 I T S L M R, .j35 I T S L M S, .j35 I T S L Q R, .j35 I T S M Q R
]
private def sp75 : List (OrigSpec) := [
  .j44 J S K M O R, .j44 J T M S L M, .j44 K R L M M O, .j44 K R L M O Q, .j44 K R L Q M O, .j44 K S L M O R, .j44 K S L M Q R, .j44 K S L Q O R,
  .j44 K S M O O R, .j44 K S M Q O R, .j44 K S M R O R, .j35 K S L M O R, .j35 K S L M Q R, .j35 K S L O Q R, .j35 K S M O Q R, .j44 K T L M O R,
  .j44 K T L M Q R, .j44 K T L R O Q, .j44 K T L S M Q, .j44 K T L S O R, .j44 K T L S Q R, .j44 K T M Q O R, .j44 K T M R O Q, .j44 K T M S O R,
  .j44 K T M S Q R, .j44 K T Q R M O, .j44 K T Q S O R, .j35 K T L M Q R, .j35 K T L O R S, .j35 K T S M Q R, .j35 L S Q M O R, .j35 L S R M O R
]
private def sp76 : List (OrigSpec) := [
  .j44 L T Q R M O, .j44 L T Q S M R, .j44 L T Q S O R, .j44 L T R S Q R, .j35 L T S M O R, .j35 L T S M Q R, .j35 L T S O Q R, .j35 L T S O R S,
  .j35 M S R O Q R, .j44 M T Q S O R, .j35 M T Q O R S, .j35 M T S O Q R, .j35 M T S O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.node (.leaf sp12) (.leaf sp13)))) (.node (.node (.leaf sp14) (.leaf sp15)) (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18)))))) (.node (.node (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.leaf sp22))) (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.node (.leaf sp26) (.leaf sp27))))) (.node (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32)))) (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.node (.leaf sp36) (.leaf sp37))))))) (.node (.node (.node (.node (.node (.leaf sp38) (.leaf sp39)) (.node (.leaf sp40) (.leaf sp41))) (.node (.node (.leaf sp42) (.leaf sp43)) (.node (.leaf sp44) (.node (.leaf sp45) (.leaf sp46))))) (.node (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.node (.leaf sp50) (.leaf sp51)))) (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.node (.leaf sp55) (.leaf sp56)))))) (.node (.node (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.node (.leaf sp60) (.leaf sp61)))) (.node (.node (.leaf sp62) (.leaf sp63)) (.node (.leaf sp64) (.node (.leaf sp65) (.leaf sp66))))) (.node (.node (.node (.leaf sp67) (.leaf sp68)) (.node (.leaf sp69) (.node (.leaf sp70) (.leaf sp71)))) (.node (.node (.leaf sp72) (.leaf sp73)) (.node (.leaf sp74) (.node (.leaf sp75) (.leaf sp76)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P L M R,P R S T],[k A A K,k A A O,k A A S,k A A T,k D D J,k D E Q,k I L E,k L L J,k D E O,k I D R,k I K S,k E A S,k E J T,k G A S,k B B D,k B B B]), ([N I L M,N F I J,N D I J,P L S T,N L M O],[k A A K,k A A S,k E F K,k E J T,k E O I,k G F A,k K I J,k G R D,k D G J,k D S G,k F E O]),
  ([P E F G,P I L M,P Q S T,N O Q R,P M S T,P M Q T,N E K O,N D E K,N G L O,N G K O,N A B D,P K L T,N K M O,P G K L,P G J L],[k A A B,k A A E,k A A I,k A A L,k A A O,k A A Q,k D J F,k G O S,k B T K,k L J G,k D L Q,k E B G,k E M I,k B T J,k I I G,k F Q B,k E J D,k E L Q,k E M B,k I A A,k L E G,k F K O,k G B D,k D T G,k D T J,k D T L,k D F S,k I A G,k I A M,k J I Q,k L J L,k E Q Q,k I K R,k L B A]), ([P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k L L R,k B Q G,k D F O,k L F E,k D F L,k I D M,k I G O,k I J B,k I K M,k L J G,k L K Q,k I L B,k I L E,k L L M,k L L Q,k E K S,k E R B,k F A D,k D F M,k L J T,k B J A,k B O G,k B T K,k G M Q,k I F G,k F D K,k I K D,k G A L,k D E D,k B T J,k I L F,k E K M,k E Q J,k E T I,k D J F,k L L S,k G A I,k I B T,k I G B,k E A J,k E A D,k B F M,k E G S,k K I L,k F F F,k L L T,k E G G,k G L M,k K T D,k D F Q,k F K G,k G B T,k G D E,k D S B,k D S S,k D T A,k E D G,k E D L,k K K E,k F M L,k G S O,k G R O,k G S E,k E T Q,k D K R,k L J L,k K M Q,k I K R]),
  ([P D E F,P M S T,N L M O,N B I L,P A D E,P E F I],[k A A E,k A A K,k A A O,k A A Q,k F K G,k J B A,k L J G,k E I I,k K T E]), ([P Q S T,N O Q R,N E F G,P I S T,N A B D,N E K O,P I L M,P M Q S],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k D F F,k I K R,k B Q G,k B S F,k L J G,k D F E,k E K R,k G K L,k I B T,k I G B,k I K D,k J B E,k B G L,k E G S,k E Q J,k D J F,k B G K,k L M B,k A G R,k D S B,k D T A,k A G O,k K K F,k G S O,k D F Q,k E T Q,k J B G,k K M Q,k E D G,k D S Q,k J O L]),
  ([P M S T,N D E F,N Q S T,P F G O,N O Q R,P B D F,P I S T,P A D E,P F G J,P I L M],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A Q,k B Q G,k B S F,k L J G,k E Q T,k F R J,k G K L,k I B T,k I G B,k I K D,k J B I,k E A D,k E D B,k K J K,k K K F,k E Q J,k E T I,k F L I,k G B Q,k E E M,k E T Q,k J B G,k K R R,k K S G,k I R A,k E D G,k D S S,k D K B,k J O L,k D S Q,k K S D,k K S E,k F A S,k E T S,k J K B,k L K M,k K F R]), ([N F I L,P F J O,N M S T,N K M O,P B D F,P I S T,P F G J],[k A A B,k A A I,k A A L,k A A O,k A A Q,k K J K,k E D B,k K K F,k B I O,k E T B,k G B Q,k K R T,k K S E,k L K J,k E T S]),
  ([N G J K,N D I K,N O Q R,P E I K,N M S T,N A B D,P D G I,N E F I,P M Q R,P F L S,P L S T,P E L M,N D E F,P G J L,N K M O],[k A A A,k A A E,k A A G,k A A L,k D S G,k E T B,k F D T,k E E M,k I F J,k K K D,k J F B,k A S A,k G F R,k G T A,k I R J,k K O S,k D G I,k E T G,k I B M,k L K K,k J K Q,k F A R]), ([P F I L,N M S T,P D G I,N A B D,N O Q R,P L S T,N D E F,P I L M,P B G I,P B D F,P M Q S],[k A A A,k A A B,k A A E,k A A I,k A A O,k A A Q,k A A S,k A A T,k B G I,k G B K,k I F S,k B Q G,k I J L,k F D T,k B S D,k B S F,k G R D,k K T M,k B G F,k A G T,k E F T,k F D O,k L J O,k K S L,k D S G,k D S I,k G D J,k E A D,k E A F,k I F L,k I F Q,k A I L,k J F S,k G G K,k K E K,k B A K,k E T I,k E A A,k D G J,k A F R,k G E R,k A O E,k L M G,k J F O,k D G E,k I R J,k F I A,k G F R,k D G S,k J O D]),
  ([P E I L,P F J L,N M S T,P E F J,N F I S,P B D F,N G J K,N O Q R,N Q S T,P L S T,N F I M,P F G O,P F G K,N E F G,P B F I,P I L M,P M Q S],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A S,k A A T,k B A M,k I B Q,k I J L,k F D T,k G G M,k B A K,k F D O,k L J O,k A F M,k I D D,k E T B,k D G Q,k K L M,k K L O,k F I L,k F A K,k F A R,k I T L,k E D G,k G R R,k G R S,k L K K,k E T G]), ([P J K Q,N A B I,P A D E,N E I S,P K Q S],[k A A A,k A A L,k K G I,k G K E,k E A J,k I O A]),
  ([P F J L,P A D E,N M S T,N G J K,N O Q R,N Q S T,P F G O,P F G K,P I L M,P M Q S,P L S T,P B D F,P E F L,P E F J,N F I S,N F I M,N E F G,P B F I],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A S,k A A T,k L M J,k I J L,k F D T,k B S S,k D L G,k E A D,k J O L,k L J O,k B S R,k D R L,k E D G,k E Q A,k F L I,k J B G,k K F S,k F J Q,k G K J,k A B L,k K M L,k K M M,k D G Q,k F A K,k F A R,k A F Q,k L M K,k E Q G,k L K K,k G G S,k G K D,k E A J,k I O A]), ([N D E F,N O Q R,P I L M,N Q S T,P M Q S,P L S T,N E F G,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k A G R,k D I L,k D S A,k D S B,k D S D,k D S E,k D S F,k B Q G,k I J L,k B S F,k B T E,k L J G,k B S S,k A G O,k I E F,k B Q O,k L J O,k E Q T,k B S K,k D E B,k B S R,k D F Q,k D R R,k E E G,k L M E,k L M I,k B G L,k D R K,k E D B,k K J K,k L M F,k B G K,k G B M,k G B Q,k B I M,k D S Q,k D T A,k K R Q,k D S S,k L M L,k E D I,k E Q J,k G K F,k I B B,k I J T,k L J B,k I R T,k F A L,k G D A,k G G K,k I K G,k E A D,k K M D,k K M E,k F L I,k F A K,k F A R,k K G J,k K F R,k E A L,k I O A,k F J Q,k J B I,k E D L,k E D Q,k K F Q,k L K K]),
  ([N F I S,P A D E,N E K Q,P D G J,N O Q R,N M S T,P K Q R,P J K M,P D E F,P I L M,N A B D],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A S,k F D T,k B S F,k B T E,k B G S,k E K Q,k E G S,k I M F,k F J L,k F J Q,k I S J,k J B E,k E I B,k E I D,k K R T,k K S B,k L K K,k E T I,k F A R,k J B J,k J J I,k D G I]), ([P B D G,N B F L,P D G J,N L M O,N B F I],[k A A A,k A A B,k A A E,k A A O,k A A Q,k J A G,k I S E,k B Q G,k L J G,k E T I,k I F L])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P A D E,P K Q R,N M S T,P J K M,N O Q R,N A B D,P D G J,P L S T,P D E I,P D E F,P I L M],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A S,k F D T,k B S F,k B S S,k E K Q,k B S R,k F L I,k K G L,k L M O,k A R I,k B G R,k F K F,k A S J,k E G S,k E I I,k F Q F,k G I Q,k I M A,k F J A,k J A F,k L M Q,k D G I,k J J I,k F A R,k L K K,k I F J,k K E Q,k I O L,k E A J]), ([N B F I,P K Q R,N M S T,N O Q R,N E I L,N I L Q,P J K M,N A D E,P D E J,P E G I],[k A A A,k A A K,k I R M,k I S D,k D I S,k I F J,k J T F,k L K K,k F A R]),
  ([P D E G,P E G J,N L M O],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k B Q G,k F T F,k I S K,k L J G,k E T I,k G K F]), ([P J K Q,N I M Q,P I L M,P D E J,P D E F,P K Q S],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k G L B,k G K E,k I F K,k L G J,k L J G,k D L I,k I S J,k I S D,k A D I,k E I B,k G I Q,k K L Q,k E G S,k F M J]),
  ([N A D E,N G J K,P D E F,N M S T,N O Q R,P E G I,P I L M,N Q S T,P M Q S,P L S T,N E K O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k A A T,k L M A,k D J F,k I J L,k F D T,k B S F,k A E B,k B M K,k E J G,k B S S,k D E J,k L J O,k E F S,k E K Q,k E T Q,k L M T,k B S R,k I J K,k E T B,k A K L,k J B E,k A J K,k D I S,k G A Q,k G A S,k A G J,k G K J,k K G S,k E L F,k K A F,k K A G,k K A K,k G K O,k F A K,k F A R,k D J D,k G A E,k L O A,k E K L,k D B I,k L K K,k G K M,k G K D,k L M S,k I S J,k G I Q,k E I B,k E D B,k K R T,k G B Q]), ([N F I L,N G J K,N Q S T,N M S T,P M Q S,P D E F,P I L M,N O Q R,N A B D,P L S T,P A D E],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A T,k D E E,k I J L,k F D T,k B S F,k E D B,k E G S,k B M K,k B T E,k E E M,k E J G,k E M B,k L J O,k A G S,k F K F,k I M F,k B M J,k B M S,k L M T,k F K A,k E T B,k F J L,k F J Q,k D T J,k E G K,k L M R,k I S J,k J B A,k K R Q,k E T G,k E I B,k E I I,k K S A,k K S I,k K S T,k F A K,k F A L,k F K J,k K S J,k J S B]),
  ([N G J K,N M S T,P D E F,N Q S T,P I L M,N O Q R,N A B D,P L S T,P M Q S,P E G I,N E K O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A S,k A A T,k D E E,k L O B,k I J L,k F D T,k B S F,k B M K,k E E M,k E J G,k L I A,k L O D,k L J O,k B M J,k L M T,k B G I,k I F S,k K T K,k E T B,k D T J,k F D O,k F K L,k I G G,k K E K,k E A D,k F L E,k L M R,k J T O,k E T G,k F A K,k J T Q,k L O A,k E A J]), ([P F I L,N K Q R,P L S T,N Q S T,N A B D,P G J K,P K O Q,P I L M,P E G I,P D E F,P M Q S],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k B G I,k I F S,k A E B,k L J G,k G I T,k K T G,k K T M,k B G F,k F A B,k F D O,k B S K,k I R M,k F S Q,k F T A,k G D J,k I G G,k J O D,k K E B,k K E K,k J F R,k D I R,k L A M,k L A Q,k E A D,k D G E,k F B S,k D T J,k I M A,k K E F,k F J A,k E F A,k J A I]),
  ([N G K Q,P E F I,P D E F,N E G J,P L S T,P G K L,P B D G,N K Q R],[k A A K,k A A S,k E F A,k E J L,k J B K,k F T I,k F J S,k D I R,k I M F]), ([N K Q R,P G J K,P M Q S,P I L M,P D E F,N Q S T,P L S T,N E F G,N A B D,P K O Q],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k B M D,k E G D,k B S F,k A E B,k L J G,k B S S,k B M B,k I E F,k B S R,k B L D,k E J D,k B L B,k L O F,k E G K,k D R K,k E D B,k E G S,k K J K,k A E S,k G B Q,k F S F,k A Q D,k G E R,k K R Q,k K T B,k A Q A,k J G E,k L D F,k D G E,k E G G,k L O G,k K R O,k F B S,k L A T,k G K J,k K S I,k J B A,k E I I]),
  ([P G K Q,P K Q R,P I S T,N A B D,P D G I],[k A A G,k G M M,k L D G,k D G F,k G D T]), ([N F I L,P B D G,P L S T,P D E F,P F G K,N M S T,P K Q R,N O Q R,P I L M,N E F G,P G J K],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A T,k B E D,k B M D,k I I R,k K J K,k F D T,k B S F,k E G S,k D E Q,k F S G,k B M B,k L J O,k E G F,k E Q T,k F S E,k D E O,k A Q A,k B E T,k F S J,k K R Q,k E I F,k K S F,k D B O,k I K O,k L B A,k F D I,k L K K,k K R M,k E E S,k E J J,k J B K,k F T I,k F J Q,k D I R,k I M F]),
  ([P B D G,N M S T,P K Q R,P L S T,N O Q R,P I L M,P G J K,N G K O,P D E F,P M Q S,P F G K,N E F G],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A T,k L M A,k D E E,k B E D,k L O K,k B M D,k I I R,k E G D,k F D T,k D E J,k B G I,k G I R,k K T F,k K T K,k B M B,k L J O,k I E D,k I G J,k B G F,k F S Q,k F T A,k E J D,k D B I,k J O D,k K E K,k I R M,k I G D,k E A D,k D I R,k D T G,k D T J,k I M A,k L A I,k F J A,k F D I,k J A I,k L K K,k E E S,k K E E]), ([N M S T,N O Q R,P L S T,N A B D,P I L M,P M Q S,N E F G,N E K O],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A S,k D E E,k E L D,k E G D,k F D T,k B S F,k B S S,k I E D,k F A A,k B S R,k B L D,k E E G,k E J D,k L M D,k B L B,k L M M,k E G K,k A E B,k L O E,k B M A,k L O I,k B E G,k L O J,k F S I,k B O R,k E G I,k E I B,k L O L,k G B R,k D G E,k A L D,k J F R,k K J K,k G D L,k K S L]),
  ([N O Q R,N E K O,P I L M,P L S T,N A B D,P M Q S,N E F G],[k A A E,k A A I,k A A K,k A A O,k A A Q,k L O M,k B S F,k L J G,k E K Q,k G K L,k I G B,k L I R,k J B E,k E G S,k L M D,k D J F,k L M M,k L M B]), ([N E K O,P M Q S,P L S T,N E F G,N A B D,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k L O O,k B Q G,k I J L,k E G D,k B S F,k L J G,k B S S,k D B S,k B Q F,k L J R,k I E F,k E F S,k E K Q,k F A A,k B S R,k E A R,k E T E,k B K G,k E E G,k A K L,k J B E,k E S D,k L O J,k G A S,k F J Q,k G K I,k E G I,k K G S,k I Q E,k I E R,k J O M,k E J K,k D I R,k F T I])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N K O Q,N G K O,N A B D,N D E L,N B E I,N G I K],[k A A B,k A A L,k A A O,k A A Q,k E E T,k E S D,k E T E,k I B L,k J F O,k I S S,k D G E]), ([P D E F,P E F T,P I S T,N D E I,P E F S],[k A A K,k A G S,k F T A,k J M R,k B I D]),
  ([P M Q S,P L S T,P I L M,N A B D,N E F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k L O Q,k B Q G,k E G D,k L J G,k B S S,k K E T,k K G K,k K I A,k B Q F,k I E F,k D E B,k B S R,k B D F,k G A S,k B K G,k G A D,k B D E,k E A D,k A S K,k G G K,k I B Q,k I B T,k L O S,k D D T,k D S D,k D F E,k I E R,k L M M,k L O R,k I D L]), ([P G J K,P E F L,P D G I,N A B D,P L S T,P B D F,P I L M,P F G J],[k A A B,k A A E,k A A O,k A A Q,k A A S,k K J K,k L J G,k G R D,k K S L,k G D L,k G F T,k J F R,k I R J,k D G E]),
  ([P B I L,P A E I,P J K M,N D E F,N E F G,N F I L,P B D F,P K M Q,P I L M,P L S T],[k A A A,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A S,k D I L,k D S B,k G K B,k D L T,k L F F,k L J G,k B S S,k F J S,k G K L,k B S R,k A B L,k A B M,k I O A,k L M F,k D G Q,k E A J,k D I G,k G G R,k A F Q]), ([P D E I,N G J K,N D E F,P B D F,N F I L,P I L M,P K M Q,N E F G,P L S T,P A D I],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k A G T,k D I L,k D S B,k A D A,k B Q G,k I J L,k B S F,k L J G,k B S S,k L J O,k E Q T,k B S R,k E T B,k F L I,k G B Q,k L Q B,k K S G,k J B I,k D S S,k E D L,k F M M,k K B O,k B B G,k F L G,k B S O,k L G M,k L I E,k L J J,k E Q J,k L M F,k J B G,k D K R,k E D G,k G R K]),
  ([N G J K,N D E F,P I L M,P L S T,N E F G,N A B D],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k A G R,k D S B,k L O T,k I J L,k L J G,k B S S,k A G O,k F D Q,k L J L,k L J O,k B S R,k D F Q,k E T B,k G M R,k I A S,k I F I,k D G J,k D S G,k G E Q,k G Q S,k D K F,k D L T,k L Q D,k E A D,k F O G,k G G J,k I B T,k A D F,k I R T,k L M F,k E D G,k D K R,k G R Q]), ([N D E F,P L S T,N A B D,P I L M,N E F G],[k A A A,k A A B,k A A I,k A A O,k A A Q,k A A S,k A A T,k A G R,k D S A,k D S B,k L O T,k L Q E,k I J L,k A G O,k I E F,k L J L,k L J O,k D F Q,k E E G,k I E J,k L Q A,k E F L,k J F E]),
  ([P G J K,P F G J,N M Q S,P D E F,P E G I,N F J O,P I L M,P L S T,P D G I,N A B D,N G L O],[k A A B,k A A K,k A A O,k A A S,k K J K,k K J L,k A E B,k G I T,k F S I,k L Q A,k I R M,k E I E,k J O D,k I E L,k D T G]), ([P J K M,N F J O,P D E F,P I L M,P L M T,P K M Q],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k G K B,k I F I,k L J G,k I S J,k E I B,k G J B,k K O B,k D I G,k F S D,k E G S,k F I Q,k K S Q,k I S D,k F S S,k E A J,k K B A]),
  ([N F J O,P L S T,N E F G,P I L M,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k L O T,k L Q F,k I J L,k E G D,k B S F,k L J G,k B S S,k L J L,k A E B,k L J O,k I E F,k E Q T,k D E B,k B S R,k B L D,k E E G,k E J D,k F S J,k L Q I,k B L B,k E K I,k E Q A,k E T B,k A R J,k G B R,k L Q G,k E I E,k A L D,k E G F,k D G E,k L D E,k G D T]), ([P F I L,P B D G,P K M Q,P L S T,N G K O,P D E F,N F I J,P E G I,P I L M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k B G I,k I J L,k B S F,k L J G,k G I T,k K T I,k B G F,k L J O,k F A A,k D I E,k I R M,k F S T,k F J A,k D T J,k J A I,k K A O,k E E S]),
  ([N F G J,P L S T,P I L M,N E F G,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A Q D,k D Q D,k D S B,k E G E,k L O T,k I J L,k B D G,k E G D,k B S S,k A Q A,k E I B,k A E A,k B M B,k F D Q,k L J L,k L J O,k I E F,k B S R,k G B R,k E E G,k E J D,k A L D,k D G E,k G D T,k L D F,k E G G,k L Q K,k E G S,k F S D,k K O A,k E E S,k E J J,k J B K,k F T I,k F J O,k D I R,k I M F]), ([N F I L,P K M Q,P F J K,N K M O,P D E F,P F G J],[k A A B,k A A I,k A A K,k K J K,k E G S,k E T B,k F S D,k K O B]),
  ([P J K M,N B F I,P K M Q,N E I Q],[k A A A,k A A K,k A A L,k K B S,k I F I,k E A J,k I S D]), ([P L S T,N A B D,P I L M,N E F G],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L O T,k L Q F,k L Q J,k L Q L,k I J L,k E G D,k B S F,k L J G,k B S S,k F D Q,k L J L,k A E B,k B I O,k L J O,k I E F,k F A A,k B S R,k B E B,k L Q M,k E J D,k I E R,k B G I,k G I O,k K O O,k K S L,k K S Q,k B G F,k I R M,k F S M,k G D L,k F S S,k D T J,k K A S,k K A M,k K A O,k E A D,k L J J,k E E S,k G A D,k B S O,k B B G,k L Q O,k E T B,k J F R,k J O D,k D G E,k D I R,k J A I,k I M A,k F I T])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P K M Q,P B D G,N D E G,P A D E,N E F Q,P E G L,P I L M,P F I L,N K L Q],[k A A E,k A A I,k A A O,k A A Q,k A A T,k B G I,k D B A,k B Q S,k B S F,k D E Q,k B G F,k G I O,k K A Q,k K A S,k I K J,k F A A,k D E O,k E A D,k I F T,k I M A,k L B L,k F I T,k D T J,k J A I,k K A O,k E E S]), ([N A B F,N E I J,P I L M,N B F I,P A D E,P B E F],[k A A E,k A A I,k A A O,k A A Q,k I M A,k A B I,k L J G,k E A D,k D G T,k G G K]),
  ([N F S T,N D G K,N E F M,P M Q R,N J O Q,N D E G,N G I M,P M R T,P I L M,P F I L],[k A A E,k A A Q,k B G I,k I G A,k K T K,k K T O,k L B G,k D T J,k E E T,k L J E,k F D I,k L A A,k L K A,k J S B,k E F A]), ([P F I L,N J K M,P I L M,P D G I,N A B D,N G L O,P E G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k B G I,k B T D,k B Q S,k B S F,k L J G,k D E Q,k B G F,k I K J,k F A A,k B S K,k G I Q,k G L Q,k G Q T,k I G B,k K S M,k K S Q,k D E O,k E F L,k E K I,k E T B,k I R M,k D F R,k F B M,k I F T,k D T L,k G D J,k F D B,k J F R,k D G E,k G D Q,k I R J,k G F R,k J F E,k J O D,k J O E,k F S R,k F S S,k D I R,k D T G,k K A T,k L Q S,k L Q R,k F J A,k F B J,k J A I,k I G G,k E E S,k L A O,k L Q T,k F K L,k K E E,k K E G,k D T J,k L B L]),
  ([N B I L,P F G K,N J K M,N L M O,P D E F,P E F I,N K M O,N E K O,P B D G],[k A A E,k A A K,k A A O,k A A Q,k F A A,k F S E,k F S F,k J B A,k L J G,k J B K,k E I I,k E E S,k K T E,k K R M,k F B M]), ([P F G K,N E G J,P E F I,P D E F,N J K M,P I L M,N E K O,P B D G],[k A A E,k A A I,k A A K,k A A O,k A A Q,k A A T,k B Q S,k B S F,k F S E,k L J G,k I K J,k F A A,k L R B,k F J Q,k G K L,k I M F,k F B M,k D I R,k K R M,k F T I,k E J J]),
  ([N J K M,N A B D,N E F G,P I L M],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A T,k E G D,k B Q S,k L J G,k I K J,k I E B,k E K I,k E T B,k B L D,k E E G,k E J D,k G A E,k B L B,k L R A,k E G S,k K J K,k A Q D,k D K J,k D S B,k A I I,k A Q A,k I L Q,k F S E,k A L D,k G E R,k K S G,k D G E,k J J B,k A R S,k L R D,k E G G,k L D F,k B D T,k B E A]), ([P G K O,P D E F,P I L M,P F G I,N A B D],[k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B S D,k B M J,k G M L,k I A I,k L D F,k L J G,k D E Q,k B M K,k D G F,k B E A,k B S K,k I E B,k D E O,k A T J,k B D T,k B L D,k E E G,k E J D,k F S E,k B L B,k G D Q,k F T D,k E G S,k E I A,k L B G,k D I R,k D T L,k I F T,k F D S,k L B L,k K T O,k K E G,k F K L]),
  ([N D G K,N D E G,P D E F,N L S T,P I L M,P F I L,P F I M,P B D G,P D G I,N G K O],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k G K R,k B G F,k D K A,k D T J,k E E T,k B Q S,k E E R,k B S F,k L J G,k D E Q,k I R J,k F S L,k A B S,k I K J,k B S K,k G I Q,k I G B,k K S M,k K S Q,k D E O,k E E S,k F M E,k I M B,k F K J,k F K K,k I F T,k F J A,k K A O,k F D S,k L J E,k J A K,k L M Q,k L J L,k E E M,k I F S,k J O D,k F D O,k F D R,k D G S,k D Q O,k I G G,k D F E,k L A M,k L A O,k F B S,k F D I,k L Q T,k F I A,k K E D,k K E F,k L K F,k E F A]), ([N E F I,P B D G,P I L M,P J K M,N G I K,N L S T,P D E F,P D G I,N G K O,P E G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A T,k A F E,k G D M,k I R J,k B S D,k B S F,k E G S,k L J G,k D E Q,k E S L,k E I A,k E F S,k F A A,k G E R,k G I Q,k K S L,k D E O,k B G F,k A O E,k I R M,k F S O,k I F T,k L R G,k J O E,k G E D,k I T D,k I T Q,k J A I,k I F Q,k G I E,k A G E,k F J A,k E F I,k D I E,k L Q S,k L J E,k I F I,k D I R,k D I S,k D J I,k L J L,k J O D,k G A Q,k G J F,k E L F,k K A G,k G J J,k F A R,k K O S,k L K F,k E T G]),
  ([P K M Q,P F G J,P J K M,P D E F,N K M O,N F I L],[k A A A,k A A K,k A A L,k L Q M,k G K B,k E I B,k I S J]), ([P B I L,P E G K,P D E F,N L S T,N K L S,P I L M,P J K M,N D F G,N D E G,N E L O,P E F I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A T,k E R E,k A G J,k A I D,k G K R,k L F F,k F S E,k I A I,k L J G,k L K E,k D E Q,k F S J,k F T Q,k K S G,k E B G,k F J Q,k G K L,k D E O,k E I G,k I M F,k G K K,k L J R,k D I R,k D I S,k D J I,k J O M,k J R B,k G A Q,k B E F,k E T S,k L R J,k K D R,k L J L,k D J D,k G K J,k G A E,k E L F,k E L I,k K A F,k K A G,k G K O,k D F E,k F A R,k F A K,k L K F,k L O A,k E K L]),
  ([N D E G,N G L M,N L S T,P B D G,P D E F,P F G K,P I L M,P J K M,N E L O,P E F I,N G K O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A G K,k A I D,k D T J,k B Q G,k B S F,k L F F,k F S D,k F S E,k I R K,k B T E,k L J G,k E K Q,k E Q T,k F A A,k K S G,k G E R,k F S J,k K M T,k K R L,k J J B,k E I G,k L J J,k L R K,k A R S,k L J R,k B S O,k A G I,k J B A,k J B E,k J B K,k J B O,k G A B,k I S J,k E I I,k E I Q,k D J F,k E E S,k E I D,k B J K,k K B Q,k K S B,k F K J,k L J L,k E T I,k K S I,k J B J,k F A L,k E E M,k K S J,k J O D,k J S B,k D Q O,k E F A,k L B A,k L K F,k F D I]), ([P B D G,P D E F,P I L M,N E F G,N L S T,P J K M,N G K O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k E G G,k E G D,k B S F,k L F F,k A E B,k L J G,k B S L,k E Q T,k F A A,k I E B,k B E R,k F S J,k G B F,k B K F,k E E G,k E J D,k L R I,k A I D,k F S A,k F S B,k F S D,k F S E,k G A A,k K R L,k K R Q,k K S G,k B A Q,k E F B,k E J M,k E I G,k L R L,k L J R,k A J L,k F T I,k J B B,k L M T,k G A Q,k E J J,k A G J,k E J G,k K O A,k K J K,k L J L,k E B E,k G K J,k E L F,k L B A,k G K O,k F D I,k K L M,k L K F,k E J L]),
  ([N E G J,P D G J,N B E G],[k A A K,k A J E,k I R R]), ([P G J K,P D G J,P J K M,P E G J],[k A A B,k A A E,k A A K,k A A O,k A A Q,k J Q T,k J F O,k L J G,k G A Q])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P E F I,P M Q R,N L S T,P E G K,P D E F,P D G O,P I L M,P J K M,N D E G,N G J K,P F G K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A I D,k A G K,k B Q G,k I K O,k B S F,k A E B,k F E J,k F S E,k F S F,k I R K,k B M K,k E T E,k L J G,k B S L,k E K R,k F A B,k F D R,k K S G,k K S J,k G E R,k G A A,k K R L,k J J B,k B A Q,k L J R,k L K E,k A R S,k L R K,k E T S,k A G I,k J B A,k J B E,k J E F,k J E G,k K S E,k I S J,k E I I,k E I Q,k D J F,k A J R,k A M D,k E I B,k K T E,k B J K,k D G M,k D F E,k F K J,k J B L,k J S B,k J S D,k F A K,k F A R,k K S A,k L K F,k E F Q]), ([P K Q S,P Q R T,P M Q R,P D E F,P J K Q,N E F M,P I L M,N I M Q],[k A A K,k A A L,k L O A,k E A J,k J S F,k K E R,k L A A,k F T A]),
  ([P Q R T,P J K Q,P D E F,P M Q R,N I M Q,P E G K,N E F M,N Q S T,P I L M],[k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k L R S,k L J G,k F A K,k B S K,k J S B,k J T O,k L A A,k F T T,k F T A,k E A D,k K E K]), ([N Q R T,N D I L,P D G O,P F I L,N O Q R,N K L Q],[k A A G,k F A R,k F E A,k J K S,k I G D]),
  ([P M Q R,N K L Q,P I L M,P E G K,N L S T,N G J K,P D G O,P D E F,N A B D,P J K M,N D E G,P F G K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k L R R,k D E T,k I K O,k B S D,k A E B,k E T E,k L J G,k E G S,k D E S,k F A B,k F D R,k E I A,k I G B,k K S M,k I F T,k B G F,k I G G,k D F E,k F S R,k L J E,k G D J,k J F S,k D G J,k G E R,k L S A,k L R T,k E T G,k L K A,k L K F,k K T K,k K E D,k F T A]), ([N K M Q,P D E F,P I L M,P E G K,N L S T,N G J K,P D G O,N A B D,P J K M,N D E G,P F G K],[k A A E,k A A I,k A A K,k A A O,k A A Q,k D A S,k B S F,k L J L,k L S B,k F D O,k G K J,k I F S,k J B A,k E G S,k E I I,k F S E,k K S I]),
  ([P D E F,N A B D,P I L M,N E F G],[k A A A,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k L Q Q,k L R E,k E G D,k L J G,k B T O,k L R F,k E G G,k L R M,k A E D,k A E E,k D G E,k D G I,k D Q Q,k L R O,k L R Q,k B E F,k L S D,k I F I,k L R J,k G I Q,k K S Q,k I S D,k F S S,k E A J,k K B A]), ([P F I L,N G J K,N L S T,N A B D,P D G I,P I L M,N D E F,P J K M,P B D F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A T,k B G I,k G B K,k B Q G,k B S D,k B S F,k E E M,k E T E,k L J G,k D E Q,k B G F,k A G T,k G Q T,k D E O,k G D J,k E A D,k E A F,k D S G,k I F T,k J F S,k B A K,k I F E,k I F F,k I F I,k I F L,k L J E,k D G J,k L J L,k E T I,k G E R,k I B Q,k J F B,k F D A,k A S A,k G F R,k G T A,k I R J,k K O S,k D G I,k E T G,k L S A,k L K F]),
  ([P K Q R,P M Q R,N D E F,N L M O,P J O Q,P Q R T,P B D F,P D F I,P F G K,N L S T],[k A A A,k A A B,k A A E,k A A L,k L K F,k B Q G,k F A A,k F A T,k L K A,k B T I,k K R L,k G B J,k B T G,k G B Q,k L I J,k L I M,k E Q J,k K L E,k G B S,k D S Q,k E D G,k G R M]), ([P K Q S,N I M Q,P B D F,P A D E,N K Q R,P I L M,P E F K,P J K Q,P D F J],[k A A A,k A A E,k A A I,k A A L,k A A O,k A A Q,k G K E,k I B A,k L G J,k B S F,k L J G,k I R T,k E Q T,k G G K,k E A D,k F L E,k J T L,k J T Q,k E D Q,k E A J,k J B I,k I O A,k F J Q]),
  ([P Q S T,P L Q S,N L S T],[k D E I,k D E G]), ([N I M Q,N K Q R,P A D E,P B D F,P I L M,P J K Q,N D E F,N Q S T,N F I M,P K O Q,P F G K],[k A A L,k K L Q,k K L S,k K L M,k E D G,k D S S,k F A K,k L S I]),
  ([P M Q R,P Q R T,P E F L,N D E F,P B D F,P I L M,P D F I,P F G K,P A D E,N L S T,N G J K,P J O Q],[k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k I K Q,k B S D,k B S F,k E T E,k L J G,k E R A,k L S G,k B S K,k D D R,k E T G,k G B M,k L S J,k L S K,k G K O,k I D D,k L I T,k A G J,k E A F,k G B Q,k J B I,k F L I,k K S G,k E D Q,k K F S,k D S S,k K M L,k K F R,k F A K]), ([P J L M,P F K M,P E F K,P D E I,P L M Q],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k B Q G,k L J G,k I J T,k L G M,k L J L,k G A B,k K B O]),
  ([N D F K,P D E I,P D F J,P I L M,P L M Q,P B D F,P E F K,P J K M],[k A A A,k A A I,k A A O,k A A Q,k B S F,k L F F,k G S G,k E D L,k D J Q,k L S M,k E Q J,k I Q T,k J B G,k F R G,k F J O,k L J L,k I O B,k G K B]), ([P D E I,P D F J,P J K M,P I L M,P L M Q,P B D F,P A D E,P E F K],[k A A A,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A S,k L S O,k B S F,k E Q T,k G D B,k J B I,k L J J,k F J O,k G K J,k B S O,k L J L,k F L F,k G K B,k K B S,k I O A,k E A J])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P D F J,P E F K,P B D F,P I L M,P L M Q,P A D E,P J K M],[k A A A,k A A I,k A A O,k A A Q,k L S Q,k E A D,k G G J,k I B Q,k I R T,k L J L,k I A S]), ([N D E I,N F K O,P D F I,N G J O,P J K M,P F J K,P F K M,P B D F,N Q S T,P I L M,P L M Q],[k A A A,k A A I,k A A O,k A A T,k E A D,k F O G,k I B Q,k F E F,k L L L,k I A S,k K O B,k E T S,k D L F,k G B O,k L G O]),
  ([N M Q S,P I J O,P D F I,N F K O,N G J O,P J K M,P F J K,P F K M,P B D F,N Q S T],[k A A O,k A A T,k F E F,k L L L,k K O B,k E T S,k G B O,k L G O]), ([P J O R,P F J O,P Q R T,P B D F,P D F I,P I L Q,N F L Q],[k A A O,k K Q L,k K S E,k L I S,k G B Q]),
  ([P E F K,N Q S T,P B D F,N F I L,P I L M,P L M Q,N L S T,N G J O,P Q R T,P J K M,P F G J,N D E F,P A D E],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A Q,k B S I,k L S R,k B G L,k B S F,k E D B,k L F F,k B T L,k G S G,k L J G,k E D G,k B G K,k E D J,k D T A,k B I J,k L S S,k F L B,k J O L,k D S Q,k B F L,k L S T,k D D S,k G S D,k G S L,k E D R,k G D K,k L T A,k E T S,k L J T,k L K G,k D E D,k L I O,k L M F]), ([P F K O,P L M Q,P E F L,N L M O,P B D F,P J K M,P F G K,P I L Q,P Q R T,P D F I,N F I O],[k A A E,k A A L,k A A O,k A A Q,k B G A,k F A A,k B I M,k K S G,k L G Q,k B I O,k G B Q,k G B O,k L I S,k K M T,k K O B,k K Q M,k L J J,k L J L,k G D K,k G S L,k E D R]),
  ([P Q R T,N F I L,N D E F,P J K M,P B D F,P I L M,N L S T,P F G J,P A D E,P F G K,N G J K,P L O Q],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A S,k L L I,k B G L,k B S F,k D L T,k E D B,k K K F,k B T L,k L J G,k B G K,k E T Q,k B S K,k D T A,k G B M,k L S L,k E O Q,k F D O,k B S G,k L T D,k D S S,k L S R,k L T B,k E D G,k E D J,k I K R,k B I J,k L J L,k F M M,k G R Q,k K O B,k D K R,k F Q J,k B F L,k L G K,k L G O,k L K E,k E T S]), ([N M Q S,P D F I,P B D F,P F G K,P I L M,N K M R,N Q R T],[k A A E,k A A G,k A A O,k A A Q,k D E T,k L J L,k L J M,k D F D,k D F B,k F A I,k F D S,k K O A,k L G R,k G B O]),
  ([N F L M,N I S T,N K M R,P I L M,P K O Q,N G J O,P J O R,P F J O,N L M Q],[k K Q J,k K M Q,k L I Q,k E T R,k L K I]), ([P F J O,P J O R,N Q R T,N A B D,P K O Q,P D G J,P E F L,P B D F,N K M R,P I L M,N G J O,N F L Q,N L M Q,P D F I],[k A A E,k A A O,k A A Q,k G S B,k K S E,k L J G,k L J M,k G B Q,k L T G,k G D J,k G F R,k G S M,k I R Q,k L J E,k D G I,k F A R,k J K D]),
  ([P E F J,P F J K,P F G O,N F I L,P K O Q,P L Q R,P J K M,N Q R T],[k A A B,k A A G,k G R R,k J O L,k L J S,k I D A,k F A R,k K L F]), ([P F J O,P K O Q,P I L M,P F G J,P B D F,N F I L,N Q R T,N L S T,N G J O,N A B D,P D G J,P E F L,N K M R,N F L Q,N L M Q],[k A A E,k A A I,k A A Q,k B S F,k E D B,k D B M,k F D M,k L T I,k E T S,k D E R,k D F J,k L J T,k D F K,k D E D,k L J E,k L M F,k L I Q]),
  ([P O Q R,P J K S,P D F J,P B D F,N L M O,P K O Q],[k A A A,k A A B,k A A E,k A A G,k B Q G,k F D K,k L J E,k L J R,k L L K,k B T G,k I K B,k G B S,k E Q J]), ([P G O Q,P D F J,P B D F,P M Q R,P F G O,N J M Q,N F I M],[k A A G,k K M E,k K L O,k J D K,k G K O]),
  ([N G J K,P B D F,P F G O,P J K M,N D E F,P I L M,P F G J,N L S T,N A B D,P F G K,P A D E,P L O Q,P D G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k L S F,k B Q L,k B S F,k B M K,k E E M,k E J G,k E T E,k I E R,k L J G,k D E Q,k B G L,k E D B,k L T E,k F A A,k L M T,k B S K,k D E O,k B G K,k D T J,k G B M,k I J R,k D T A,k L T F,k D D S,k I J O,k I A E,k F E E,k F E A,k I K G,k I K O,k G S R,k L T K,k D S Q,k L T J,k E D G,k L T M,k F A R,k L J R,k L T L,k B T I]), ([N A B D,N E F G,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A O,k A A Q,k L Q Q,k L R E,k L S E,k E G D,k L J G,k A G R,k D I L,k D S B,k D S D,k D S F,k I E B,k A G O,k B L D,k D M F,k E E G,k E S K,k D F Q,k L T O,k I E I,k K J K,k K K B,k L K E,k G B K,k G Q T,k G D J,k E S T,k A G T,k D S I,k J F R,k J F S,k E A D,k I F Q,k D G E,k D G J,k F O I,k I R J,k G F B,k A D J,k G F R,k A O F,k J F E,k J O D,k A O J,k D L A,k E F R,k I E L])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N D F I,P B D F,N E F G,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A T,k L T Q,k B Q G,k E G D,k B S D,k B S F,k E D B,k L J G,k D E Q,k A B D,k E D D,k F A A,k F Q F,k G Q T,k I E B,k K S L,k K S M,k D E O,k B G F,k I M K,k B K F,k E E G,k F G F,k F G G,k I F T,k F J A,k E A D,k E A F,k I M L,k J F S,k J A L,k K E K,k K I G,k B A K,k F E M,k F F Q,k D S D,k D S G,k D S I,k I E R,k I F L,k I F Q,k D O I,k E S D,k J F D,k L J E,k A S A,k F M Q,k I M D,k A F G,k D O M,k D O O,k D O Q,k I F M,k J L L,k J M K,k D Q A,k F D A,k F F R,k G T A,k K I O,k J K F,k J K G,k E S E,k F D I,k L K A]), ([P B D F,N E F G,P I L M],[k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k L T Q,k L T R,k B Q S,k B S F,k L J G,k A B A,k F F T,k F G A,k F G B,k I M I,k I K J,k E Q T,k F A A,k B S K,k E G S,k B G K,k K S G,k F O I,k F G E,k F E J,k D Q S,k E A D,k E D L,k E D M,k D S D,k D S F,k D S S,k D T A,k F I I,k F F D,k F F E,k K R L,k K B O,k K F Q,k K F S,k L J R,k L J L,k D R O,k E D R,k A F B,k I Q S,k F G S,k A D T,k F R G,k F R J,k E G B,k K M M,k F R L,k F A R,k J T L,k L K K,k E D Q]),
  ([P D E J,P A B D,N L M O],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k B Q G,k F F G,k I O Q,k L J G,k E K M,k F R E]), ([P J K Q,N E I T,N G K Q,P E J K,N E I S,N L M Q],[k A A E,k A A O,k A A Q,k K G I,k K A J,k F D R,k L J G,k F A K,k K I M,k D F E]),
  ([P D E I,N G K Q,P I L M,P Q R T,N G J K,P A B D,N L M Q],[k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k B Q S,k B S F,k F F E,k F F F,k L J G,k I K J,k L T T,k E T B,k E A J,k K G G,k M A A,k E T G,k L K K,k F R J,k K I M,k I Q R,k E A S]), ([P K Q R,N A E I,P A B D,P J K M,P E I L,P Q R T,N K L S,N M S T],[k A A A,k A A K,k A A L,k A A S,k L K F,k L K K,k K I T,k I A T,k F F R,k I O I,k J M M,k D O S]),
  ([N G K Q,N L M Q,P A B D,N G J K,N K L S,P I L M,P Q R T],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k M A B,k F D O,k F D R,k L J G,k L J O,k E A D,k E T B,k F O I,k I B T,k K I D,k D F E,k M A D,k F F O,k F A K,k E T G,k I B A,k I O I,k D O S,k J J Q,k J M O,k K J G,k F F R]), ([N L M Q,N K L S,P D G K,P A B D,P D F L,P E F L,P F G K,N G J K,P Q R T,P I L M],[k A A E,k A A K,k A A O,k A A Q,k M A E,k F D O,k L J G,k K M L,k J M E,k K I B,k F F R,k F F O,k K J G,k J J M]),
  ([P E I L,P L M Q,P J K M,P I L M,P A B D],[k A A A,k A A E,k A A K,k A A L,k A A O,k A A Q,k F O G,k I B Q,k L J G,k L J L,k K I G,k I A S,k F F Q,k I O I,k J L O,k D O S]), ([P L M Q,P J K M,P I L M,P A B D],[k A A I,k A A K,k A A L,k A A O,k A A Q,k M A G,k B S F,k E A D,k L T T,k F F D,k F F E,k E A J,k K B S,k L J L,k F R G,k K G M,k I Q R,k E A S]),
  ([N E I S,N G J K,P D G K,P A B D,P D F L,P E F L,P F G K,P F G O,P I L M],[k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A T,k B Q S,k B S F,k E T E,k L J G,k I K J,k L T T,k K F S,k E T B,k E A J,k M A I,k K G F,k K M M,k L J R,k M A F,k F A R]), ([N Q R T,N F I L,P F G O,P E I L,N O Q R,N K L Q],[k A A G,k F A R,k F E A,k K L F,k I D A]),
  ([N F I L,P A B D,P I L M,P D G K,P D F L,P E F L,P F G K,P F G O,P F G J],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K J K,k B Q S,k B S F,k L J G,k D E Q,k E T E,k M A J,k I K J,k F A A,k B S K,k D E O,k F F E,k E T B,k B B E,k E A D,k M A I,k F F O,k F O I,k I B S,k D B B,k F D O,k L J E,k M A K,k M A F,k I A R,k J M G,k I O I,k F F R,k D O S,k K I R,k K J G,k L K A,k J J Q,k E T G]), ([N E F G,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A T,k L T Q,k L T S,k B Q G,k E G D,k B S F,k L J G,k D E Q,k A E A,k A E B,k F A A,k I E B,k D E O,k A F L,k D Q D,k D Q E,k D Q F,k B K F,k E S L,k A F K,k I E R,k A E M,k D O I,k J F D,k G S Q,k B J F,k D O D,k D Q K,k M A L,k A L T,k A R D,k B G I,k G L Q,k I F T,k F M F,k J M K,k K G S,k K I D,k K I G,k B G F,k D M R,k D M S,k F D S,k F F R,k F F M,k F F O,k F F Q,k I F L,k I F Q,k K I O,k K I Q,k J F Q,k J L I,k D K E,k E S D,k D K D,k F D A,k L J E,k B J O,k K O T,k F D I,k K J G,k L K A,k J J O,k E S E]),
  ([P F G O,N B D F,P I L M,P A B D,N F I L,P E F L,P D G K,N D E L,N F K O],[k A A E,k A A I,k B F A,k B G L,k B S F,k B G K,k F A A,k D O D,k J F J,k M A L,k D M M]), ([P K Q R,P E I L,P I L M,P A B D,P D G K,P G K M,P Q R T],[k A A E,k A A G,k A A K,k L K A,k L J I,k K I R,k I B T,k F F R,k L K K,k J M I])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P E I L,P Q R T,P A B D,P I L M,P M Q R],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k B A M,k M A M,k I B O,k B Q S,k B S F,k L J G,k B A K,k I D D,k F A B,k I K J,k F D K,k B S K,k F O I,k I B T,k K F E,k K I D,k F F K,k L L O,k F E T,k F F O,k D B T,k D T D,k A D K,k A O M,k G T I,k A R A,k G Q T,k E E G,k E L Q,k E D B,k I M J,k G O J,k I M I,k L A Q,k D L B,k D O I,k A Q E,k G S G,k M A O,k D M Q,k J F J,k E M I,k M A Q,k E M K,k J J M,k J K T,k K J G,k F G Q,k F F R,k D O Q,k J M K]), ([P M S T,N E I T,P A B D,P I L M],[k A A E,k A A I,k A A K,k A A O,k A A Q,k B S F,k L J G,k F R J,k K I M,k I Q R,k E A S]),
  ([P Q R T,N L M Q,P I L M,P A B D],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k M A M,k B Q S,k F A B,k F D O,k F D R,k B S F,k B T E,k L J G,k I K J,k M A R,k L T T,k E A D,k J O K,k E A L,k F F E,k F F F,k I M M,k E M I,k K G J,k M A S,k F Q O,k E T I,k D F E,k B L D,k E J D,k E L Q,k J O J,k B L B,k F E Q,k K F L,k E M B,k D T L,k L D F,k K G E,k D T J,k L A T,k K G B,k F B S,k L K K,k K G D,k E M K]), ([N E I L,N B D G,N L M Q,P E G L,P I L M,N G K O,P A B D],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k M A M,k M A T,k F A B,k B S F,k D Q S,k E A D,k A E D,k B T E,k L J G,k J O K,k L T T,k A E F,k F F E,k I M E,k D Q Q,k D R G,k E M J,k E A L,k F G M,k K G E,k F J Q,k K G A,k K G J,k L J R,k E T I,k F D I,k J B Q,k L B A,k E M B,k D O G,k J G E]),
  ([P D G K,N L M Q,P A B D,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k M A M,k M A T,k B Q G,k D B B,k E K R,k F A B,k F D Q,k B S F,k A B A,k G M L,k L J G,k F E I,k F E A,k F F I,k F G K,k D E S,k B O F,k J F D,k A J G,k A J I,k D O E,k D T D,k D T L,k A Q E,k G M G,k A O M,k M B A,k G S G,k G Q T,k B A M,k F O I,k I B S,k I D A,k K G S,k E D B,k B A K,k F F M,k I M I,k F I L,k M A O,k D M Q,k J F J,k D L Q,k D R G,k E M J,k L J E,k F D I,k L A I,k D O G,k J F O,k E M B,k I O K,k I T T,k I B B,k E T I]), ([P E I L,N D G K,P A B D,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k B A M,k M A M,k L J G,k B S M,k D E Q,k B S K,k F O I,k K F E,k D E F,k D E O,k F E T,k I J J,k I B S,k D T D,k D B G,k F D S,k A S S,k G T I,k I A O,k E E G,k E L Q,k I M J,k G O J,k D O I,k D O K,k L B G,k L B L,k K J A,k J M J,k F F R]),
  ([N L M Q,P A B D,P I L M],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k M A M,k M A T,k M B B,k E K R,k B S F,k B T E,k L J G,k M B D,k F F I,k L T T,k E A D,k E A J,k E A L,k F F E,k I M M,k K G F,k K G J,k K G K,k F Q O,k E T I,k E A R,k B L D,k E J D,k J O J,k L J R,k B L B,k F E Q,k E M B,k F D I,k D T L,k J O M,k K G E,k D T G,k L B A]), ([N E I L,P A B D,P I L M],[k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A T,k M A M,k M B E,k B Q S,k B S F,k E A D,k I K O,k M A I,k I K J,k F A A,k F F D,k F F E,k I M M,k F B J,k J O K,k F Q M,k E M I,k E J D,k E L Q,k K B Q,k F E Q,k K F L,k D T J,k L D F]),
  ([P A B D,P I L M],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A T,k M A M,k M B E,k M B F,k B Q S,k B S F,k L J G,k I K O,k M A I,k F O G,k K B I,k K D L,k M B D,k I K J,k F A A,k K I G,k F B J,k F E S,k F F L,k E T B,k F F Q,k D T D,k G O M,k J L J,k A O M,k E M I,k G Q S,k J F J,k E D B,k D M M,k I M I]), ([N F G J,P D G K,P G K L,P E L M,N A B D,N B E I,P D F I,N D F G],[k A A E,k A A O,k A A Q,k A L E,k D J J,k L J G,k A L D,k I L S,k D G E,k F I L,k I T Q]),
  ([P L M Q,P J K M,N F I Q,P B D F,P I L M,P E F K,P E I L],[k A A A,k A A L,k A A O,k A A Q,k G G J,k I B Q,k L J L,k I A S,k K O B,k I R T,k E D G]), ([N D F J,P D G K,N O Q R,N A B D,P G K L,N M S T,P E L M,N G J K,N B E I,P D F I,N F J O,P E F J,P J K M,P K Q S],[k A A B,k A A E,k A A L,k A A S,k D F S,k A M E,k D J O,k F D T,k E D G,k E T E,k G B L,k I L S,k G R L,k G R R,k G R S,k F I L,k E T G,k I T Q,k D B I,k L K K,k D G I,k L T J,k A L K]),
  ([P D G K,P F G K,P E I L,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k B A M,k M A M,k M B G,k B Q G,k B Q S,k B S F,k G M L,k L J G,k D E Q,k B A K,k A Q F,k B Q F,k I K J,k E Q T,k F A A,k B S K,k G G K,k I B T,k D E O,k G A Q,k B E R,k G O O,k I B S,k J F J,k G Q B,k L J J,k D F Q,k E B D,k B S O,k A O R,k G O F,k G Q T,k L O R,k E D B,k L J E,k G B M,k G B O,k M B I,k A Q B,k G O M,k K K F,k E T B,k E T Q,k M B J,k F A L,k F A M,k I D D,k D F E,k K L M,k K L R,k F A K,k M B K,k G B R,k I R T,k I A T,k I B A,k I B B,k E Q G,k E Q J,k L K K,k I T L,k M A K,k F I L,k D J K,k I L S]), ([P F G K,P E I L,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k B A M,k M A M,k M B G,k M B L,k B Q G,k B Q S,k B S F,k I E R,k L J G,k B A K,k A Q F,k A L F,k D G F,k E E R,k I K J,k D K A,k E E T,k B S K,k F O I,k G G K,k I B T,k G S G,k A L G,k B E T,k G O Q,k G O R,k E E S,k D J Q,k E B D,k G Q B,k L J R,k G O T,k G Q A,k A O R,k G O G,k L J L,k G Q T,k E E G,k I B Q,k E D B,k I L T,k F A L,k F L T,k F I L,k I D D,k J A A,k K L M,k E F A,k D B I,k L K K,k I D A,k F D I,k L A I,k D R F,k G O M,k E E M,k I O J,k I T O,k I B B,k E T I]),
  ([N G J K,P B D G,N D E L,N F G K,N B E I,N L M O],[k A A A,k A A B,k A A E,k A A L,k A A O,k A A Q,k B Q G,k B M K,k E E M,k E M B,k L J G,k B M J,k I S A,k E B G,k I B B,k J F I,k E T I]), ([P E I J,N I M Q,P G J K,N O Q R,N K M O,P B D J,N A B D,P E L M,N M S T,N B E I,P D F G,P A D G,P B D G,P J O R],[k A A B,k A A D,k A A E,k A A O,k A A S,k A S L,k F D T,k I B D,k B S K,k E E B,k E L K,k F M E,k I L T,k I R L,k L A M,k F I L,k D G B,k I T S,k E F L,k E F Q,k J L A,k I A D,k E R O,k L K K])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P K Q R,P Q R T,P E G S,P A D E,N D E I,N G J O,P G J K,P J K M,P I L M,N M S T],[k A A E,k A A I,k L K K,k F D T,k L K A,k E A D,k I A D,k F O I,k D L A,k D T G,k A D J,k F L A,k D M F,k L E L]), ([P Q R T,P M Q R,P E J K,P A B E,P E G S,P I L M,P A B G,P G J K,N I M Q,N D J K,P A D E,N D E I,N G J O,N M S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A S,k I K Q,k L F O,k F D T,k D B A,k B S K,k E F M,k M B R,k E F Q,k L A M,k B L R,k F J F,k B L Q,k D R R,k G T I,k D Q M,k F I D,k F I F,k J S T,k L F B]),
  ([N L M Q,P E F J,P I L M,P F J L,P D F G,P E I L,N O Q R,N G J O,P B D G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k M B E,k A R M,k B A M,k M B M,k B Q S,k D B B,k F D O,k B S F,k F T Q,k L J G,k A R L,k B A K,k I K J,k L J J,k I D D,k F O I,k G G K,k G R T,k I B T,k K F E,k G A Q,k G S A,k E T I,k A K I,k J F Q,k M B O,k J F I,k E A J,k D G J,k G E A,k E M F,k G E R,k A M S,k D J T,k D K F,k A M R,k A B T,k D G M,k M B Q,k D G T,k F I L,k I T S,k J A D,k D I K,k M B S,k E R O,k F D D,k I D A,k J K R,k D G B,k I R L,k I R T,k E L Q,k E D G,k G T I,k J O G,k D Q M,k A F T]), ([P J K M,P J O R,P E I L,P A D E,P E G Q,N D E I,N G J O,P K M Q,P G J K],[k A A A,k A A O,k A A S,k I A B,k I A S,k D T G,k D T S,k A J B,k F K T,k L G O,k K D T,k B L S]),
  ([N G J O,P D F I,P E I L,P I L M,P D F G,P B D G,N J L M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k B A M,k M B G,k M B M,k B Q S,k B S F,k F T Q,k B M J,k L J G,k D E Q,k B A K,k I K J,k E Q J,k E T I,k A G S,k B F D,k E M J,k F O I,k G G K,k D E O,k G A Q,k B E K,k I B S,k J F I,k J F Q,k M B O,k D S Q,k L J E,k E M F,k D G J,k G E A,k M B T,k G E R,k A M S,k I B Q,k K B I,k D K F,k A M R,k L J L,k A B T,k D G M,k M D A,k E F L,k E Q A,k I T S,k J F L,k F I K,k D J O,k I L S]), ([N J K M,P D F I,P E I L,P I L M,P D F G],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k B A M,k M B G,k M B M,k B T D,k B Q S,k B S D,k B S F,k F T Q,k L J G,k D E Q,k B A K,k I K J,k E Q T,k A I B,k B S K,k F O I,k G G K,k G L Q,k I B T,k K F E,k D E O,k G A Q,k D M L,k E M I,k E Q A,k A D G,k F B M,k I B S,k I Q L,k J F L,k B O O,k F D B,k D F S,k B O M,k G B M,k I R L,k B D M,k E L Q,k E L S,k E M L,k G J L,k G T I,k L D R,k D I J,k D K T,k D T D,k F J I,k F O D,k F K S,k F K T,k F L A,k J A O,k J O G,k K B I,k L E L,k L E O,k D K R,k F D A,k K Q B,k B S T,k D K S,k E D M,k K L R,k L J E,k F D I,k L F B,k L K A,k J S R,k E D Q]),
  ([P B D F,P M Q R,P Q R T,P I L M,P A D E,P E G S,N D E F,N I M Q,P K O Q,P D F I,N B E I,P D F G],[k A A D,k A A E,k A A I,k A A O,k A A Q,k A A S,k I K Q,k G B K,k I R L,k B S F,k D Q S,k L J G,k E R A,k D L T,k B D M,k E L Q,k B S K,k F O I,k E M L,k G J L,k G T I,k L D O,k G B M,k A D F,k D I J,k D T D,k K L S,k F J I,k F K S,k F L A,k D K S,k J A O,k L E L,k L F B,k L K A,k J S R,k E D Q]), ([N L M Q,P Q R T,P E J K,P I L M,P A D E,P E G S,P B D G,P G J O,N O Q R,N D E F,P D F I,N B E I,P D F G,P E I M],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k M A T,k A E O,k B A K,k F D O,k B M K,k F B O,k L J G,k I D D,k G I J,k B S K,k F L K,k M D E,k D F S,k J F L,k B I O,k D M A,k E Q Q,k A D O,k L A O,k B L R,k F O S,k B L Q,k E L Q,k G T I,k D T D,k F K S,k F L A,k L E L,k L F B,k L K A,k J S T,k E Q G]),
  ([N E G I,P E G Q,P I L M,P A B E],[k A A D,k A A E,k A A I,k A A O,k A A Q,k D Q M,k E J D,k L J G,k F I E,k L D R]), ([P L M Q,P J K M,P B D G,P I L M,P D F G,P E I L],[k A A A,k A A E,k A A I,k A A K,k A A O,k A A Q,k M A I,k B A M,k F O G,k G G J,k I B Q,k K B I,k M B M,k B Q S,k B S F,k L J G,k B A K,k L J L,k I B T,k G A M,k G M R,k I A S,k M B O,k D G J,k D G T,k D L F,k L B D,k G E M,k M D G,k G T G,k E E G,k E L Q,k G D R,k G B A,k L G L,k L G O,k L G Q,k D F S,k L K J,k J J A,k E Q S]),
  ([N B D F,P G J O,P I L M,P B D G,P E I L,P D F I,P D F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k M B G,k B A M,k M D D,k B Q G,k A E B,k B M K,k L J G,k D E Q,k D F S,k D G B,k B A K,k M D I,k B A F,k G E A,k F O I,k G G K,k K F E,k D E O,k G A Q,k D B B,k A M J,k I B S,k A K I,k J F L,k D G J,k E A J,k E Q E,k G E R,k L J E,k D K F,k A B T,k M D F,k E R O,k F E A,k J K R,k I D A]), ([P D F I,N J L M,P D F G,P B D G,P E I L,P I L M],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B A M,k M D B,k M D D,k B S D,k B S F,k F T Q,k L J G,k D E Q,k M D J,k M D I,k E Q T,k A G S,k A I B,k B S K,k F O I,k G G K,k G L Q,k K F E,k D E O,k A E T,k F D A,k G B M,k A D G,k I R L,k I B S,k G E R,k I D D,k B D M,k E L Q,k E L S,k F D B,k D K F,k E M L,k G J L,k G T I,k A B T,k D I J,k I S G,k D K T,k D T D,k F J I,k E D G,k F O D,k F L A,k J A O,k J O G,k L E O,k D K R,k K Q B,k K L R,k E D M,k L J E,k M D E,k F D I]),
  ([P F I L,N F I J,P I L M],[k A A E,k A A K,k A A O,k A A Q,k M A M,k L J G,k G Q T,k K Q S,k D S G,k F R R]), ([P B D F,N Q R T,N L M R,N I M Q,P D F G,N D E F,P J L M,N I M O,P D F I,N B E L,P F K L,N B E I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k I T K,k I T M,k I R L,k B Q G,k L F O,k F D S,k D Q S,k B T E,k L J G,k D L T,k E O K,k E L Q,k E L S,k F E A,k B S K,k I B B,k F O I,k K F E,k G T I,k I D A,k G B M,k D G T,k I R T,k A D F,k D Q M,k E D I,k F I F,k G R T,k L E O,k D K R,k K Q B,k K L I,k E D M,k F D I,k L J E]),
  ([N Q R T,P D F G,P B D G,P E I L,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A T,k B A M,k M B G,k M B M,k B Q G,k B S D,k B S F,k L J G,k D E Q,k B A K,k E M G,k E Q T,k F O I,k G G K,k D E O,k G A Q,k I B S,k J F Q,k M B O,k F D S,k D G J,k B E E,k B M A,k D F B,k G E R,k B D G,k D F D,k I B R,k M D L,k I D D,k D B B,k A R E,k E D B,k F E A,k A I M,k M D K,k I D A,k F Q T,k I B B,k D G T,k D L F,k F I L,k M D M,k D G B,k M D J,k J K R,k D M J,k E R O,k I K I]), ([P D F G,P B D G,P I L M,P E I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k M B G,k B A M,k M B M,k M D O,k B Q G,k B S F,k F T Q,k L J G,k B A K,k E M G,k B A F,k F D K,k F O I,k G G K,k I B T,k K F E,k G A Q,k L L O,k A K I,k J F Q,k M B O,k E A J,k D G J,k B E E,k B M A,k G E A,k G E R,k B D G,k D K F,k M D L,k A B T,k A R E,k E D B,k A I M,k M D D,k M D K,k M D I,k G J R,k I B B,k F D O,k M D F,k D G T,k I D D,k A M S,k D I K,k F I L,k A M R,k M B S,k D G M,k I T S])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N D F G,N L M R,P E F G,N F G K],[k A A D,k A A E,k A A I,k A A O,k A A Q,k A A S,k E B G,k E B D,k L J G,k B S L,k L B L,k G O K,k G Q B,k B L B,k E B J]), ([P E I L,P I L M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k B A M,k M A M,k M B G,k M B M,k B Q G,k B S F,k L J G,k D E Q,k B A K,k G G K,k D E O,k G A Q,k I B S,k M D R,k M D Q,k A E Q,k D G E,k A B E,k J F O,k D I D,k E M B,k I S B,k J F I,k I B B,k E T I]),
  ([N B D G,N L M R,P I L M,P D F G],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M A M,k M B G,k M D S,k A E Q,k B Q G,k E G A,k E R B,k F A D,k B S F,k A E D,k B T E,k L J G,k L J D,k A B F,k D G E,k D G F,k D G I,k I L G,k D Q S,k E A D,k J R E,k D F T,k B Q O,k J O K,k B S K,k A B K,k L R O,k G M L,k A E F,k G M A,k E M I,k F T T,k J O M,k D L B,k D L Q,k E M J,k G E R,k D K S,k E M B,k L J E,k I M Q,k J G B,k E M S,k E T I,k D A J,k G F G,k L G M,k D A I,k A O I,k J L E,k G A B,k J L B,k I K E,k K B M,k K B Q,k I J S,k F E A,k L J L,k E M K,k I J T,k J T O,k F D O,k I K G,k L I T,k K A D,k G A D,k G A J,k K G J,k E A L]), ([N G J K,P I M Q,P Q R T,P G K M,P J L M,P D E I,N F G K,P I J M,N L M O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k B Q Q,k B Q G,k B O E,k F D L,k B M K,k B T E,k E J G,k E M B,k L J G,k D E O,k B M J,k L M T,k D A J,k G K F,k I K D,k L G M,k I K B,k D L Q,k E B G,k D T J,k D A I,k G A B,k I O D,k M D T,k K B Q,k F J Q,k L J L,k J B K,k I J T,k D K A,k F D O,k A B S,k I K G,k L I T,k F L I,k K G B,k K G J,k L K K,k E A L,k E F A,k F L J,k K A D]),
  ([P D G I,P I M Q,P Q R T,P J L M,P G J L,P B D G],[k A A A,k A A B,k A A E,k A A O,k A A Q,k B Q G,k L J G,k L D D,k L G M,k G D T,k G D R,k L I T,k L B E,k F D O]), ([P I M Q,P Q R T,P I L M,P J L M,P B D G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D S,k B Q G,k B T D,k B S D,k B S F,k B T E,k L J G,k E A D,k B Q O,k B T O,k F A A,k J O K,k E M I,k M E A,k B M A,k L D S,k M E B,k A I S,k E E G,k E E J,k F T L,k G J L,k I I L,k I S F,k F D O,k E A L,k K B K]),
  ([P E J L,N I M Q,P D K L,P K O Q,P D F I,P E F G,P J L M,N A B D,P F K L,P Q R T,P D E I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k B B R,k B Q G,k B T D,k G A F,k L J G,k B S L,k B B Q,k E A J,k B S K,k K G J,k G A A,k G A Q,k F T T,k G A D,k B A Q,k J T Q,k L I J,k D J I,k L K A,k E Q G,k B I E,k B I K,k J F L,k K R B,k B I Q,k D F S,k F K D,k G B M,k G D J,k K L S,k A M F,k D S S,k E D Q,k J T L]), ([N K Q R,N G K O,N L M O,N I M Q,N G I M,N E I M,N F J K,N F G K],[k A A L,k E Q G,k E M K,k L A M,k J T O,k E J G,k D T J,k L M T]),
  ([P Q R T,P J L M,P D F G,P B D G,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k M A M,k M B G,k M D Q,k M E D,k B Q G,k B T D,k B S F,k B T E,k L J G,k D Q S,k E A D,k B T O,k E F S,k E Q T,k F A A,k F D K,k B S K,k G K F,k I F L,k I K D,k A E F,k J O K,k F T T,k M D L,k L L O,k G E R,k E M I,k E D B,k D B T,k M E E,k E A L,k I S F,k G J L,k E E G,k E L Q,k G D Q,k F R O,k L A Q,k A I G,k D L Q,k J G D,k M E F,k L K A,k L K K,k L I J,k F O T,k G A D,k L B T,k K G B,k E J G,k D T J,k I S K]), ([N E J L,N J K Q,P D F G,P J L M,P I L M,N L M R],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k M B G,k M D T,k B B J,k B Q G,k B T F,k B T E,k L J G,k M E G,k D R A,k E A J,k E K K,k G K F,k A E I,k I S F,k L J E,k G F G,k G J L,k E R O,k E L Q,k J L D,k D G B,k G B B,k I S L,k L D D,k E M D]),
  ([P K O Q,P G I S,P I L M,N I M Q,P D F G,P E F I,P D F I,P E L M,N B E J,N Q R T,N L M R],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k M B G,k M D S,k L J E,k L J G,k B A R,k E A D,k E R O,k F D I,k B S K,k G A Q,k B A Q,k F T T,k A K O,k J T M,k J T R,k A I O,k D I A,k D G B,k G B B,k G B M,k E L Q,k K L R,k A T A,k F Q O,k G J L,k I M O,k I S G,k D Q I,k E D G,k J O G]), ([P G I S,P E L M,P J L M,P I L M,N I M Q,P D F G,N B E J,N L M R],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k M B G,k M D S,k M D T,k B Q G,k E G A,k E R B,k F D S,k B S D,k L J G,k E A D,k M E G,k B S K,k G A Q,k I F L,k F T T,k A K L,k M D L,k E D B,k E G S,k M E J,k E A R,k E Q E,k K D Q,k B I E,k J F L,k K R B,k D F S,k G B B,k G B I,k E L S,k L E O]),
  ([N G I S,P J L M,N A B D,N Q R T,P D F G,P B D G,N L M R,N F G K],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A Q,k B Q G,k B T D,k F D S,k B T E,k L D F,k L J G,k D F B,k E M J,k G K F,k L D D,k I J Q,k L J E,k D R S,k E M D,k D A S,k E R O,k A F F,k I S L,k F E A,k G F G,k D G B,k I K E,k J L D]), ([P D F O,P F O Q,P L Q R,P B D G,P J O Q,N L M Q,P G I S,N D G O,N A B D,P J L M,N D I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k J K R,k B Q G,k B T D,k L J G,k I I I,k I K E,k B T L,k B L D,k E J D,k J L D,k B L B,k F T D,k G F G,k D T L,k A F F,k I A Q,k D R T,k J K L,k B M Q,k G E F]),
  ([N O Q R,P L Q R,P I L M,P D F G,P G I S,P B D G,N L M Q,P J L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k M A M,k M B G,k M D S,k M E G,k B Q G,k L J G,k D Q S,k J R E,k D F K,k E R O,k F D I,k I F L,k A E F,k D F J,k M D L,k G E R,k E M T,k E G S,k G E J,k M E M,k D G B,k G B B,k E L Q,k A T A,k G J L,k I I I,k I R O,k I S G,k K L I,k E D G,k D S Q,k J O G]), ([P J L M,N L M R,P D F G,P I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k M A M,k M B G,k M D S,k M D T,k B Q G,k B T D,k F A D,k F D S,k B S D,k L J G,k D Q S,k M E G,k J O K,k A E F,k D F B,k M E L,k G E R,k D F D,k I J Q,k I K A,k D A S,k F E A,k M E O,k D B S,k L J E,k I J S,k E K K,k E Q E,k M E I,k B B L,k J G D,k G G T,k B B Q,k D F S,k M E K,k G B B,k I I L,k E L S])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P B D F,N Q R T,N L M R,P I L M,P D F G,P G I S],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k M D S,k A E Q,k M E Q,k G B B,k E K S,k F D S,k B S D,k L J G,k E A D,k B D I,k E L Q,k D F B,k E L S,k B S K,k B D G,k A T A,k G D M,k G J L,k I I E,k B K Q,k F T T,k M D L,k A I S,k D I J,k I S G,k D A E,k E G S,k F J I,k E D G,k F D D,k I R O,k J A M,k J O G,k I I I,k D I O,k D S Q,k K L I,k F D I,k L J E,k E A R,k K D Q,k K F K,k L E O,k F L A]), ([N Q R T,P G I S,N L M R,P I L M,P D F G],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k M A M,k M B G,k M D S,k M D T,k M E Q,k M E R,k F D S,k L J G,k D Q S,k D A G,k E T K,k D F S,k D G B,k D F B,k A E F,k D A F,k J O J,k D F D,k G E R,k E M B,k D A M,k D D O,k J G D,k J J D,k J O M,k D A B,k E Q E,k F D D,k L J E,k E Q Q,k E R O,k J K R,k I I I,k B L D,k E J D,k B L B,k F T D,k D T G,k D T L,k L B A,k I A Q,k G E F,k J K L]),
  ([P E I Q,P A D E,N F J O,P E Q S,P I J O,P D E I],[k A A I,k A A O,k A A S,k A K G,k F L F,k F L D,k F L O,k B S O,k L G O,k E K E,k E Q S,k L L D]), ([N G I L,N F J O,N L M R,P J K M,P I L M,P Q R T,P J O Q,N E G J,N D G J,P G I S,P B D G],[k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k M A M,k M D S,k F A D,k B L D,k E E G,k E J D,k E L Q,k L J G,k E A D,k J O K,k B L B,k G D T,k F T D,k K I E,k B S K,k M D R,k A J D,k D I R,k D T G,k D T L,k G D Q,k M E G,k E A J,k B K B,k L A O,k M E T,k L I T,k K B S,k F D A,k K B R,k L I O,k L B K,k L K G,k E Q S]),
  ([P D F J,P Q R T,P I L M,N L M R,N E G J,N D G J,P G I S,P B D G],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M B G,k M D S,k A L B,k A M J,k B S F,k L J G,k L J D,k E A D,k M E G,k D G J,k B S K,k E Q J,k G E R,k F T T,k J G D,k J J D,k D R L,k E Q A,k E Q E,k L J E,k E Q Q,k M F A,k A M M,k A T A,k B K S,k G J L,k I I G,k L D R,k E F B,k I T J,k J F F,k D I J,k I S F,k F T L,k F J I,k E A J,k J A T,k K B J,k L J L,k I I D,k F D A,k I I L,k J T Q,k J T R,k E Q G,k D I A,k L K A,k L K K,k L E L,k K F I,k F I F]), ([P L M Q,N D E F,P F K M,N L M R,P E F L,P I L M,P G I L],[k A A D,k A A E,k A A K,k A A O,k A A Q,k G T G,k I I D,k L J G,k D T D,k L J L,k L D R,k F T L,k K B E,k K B F,k D S S,k K Q K]),
  ([P G I S,N L M R,P I L M,P D F G],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M A M,k M B G,k M D S,k M D T,k M E Q,k M E S,k E R B,k B S D,k B S F,k L J G,k B L K,k L J D,k D Q S,k E A D,k E T K,k F B T,k B S K,k J O J,k F T T,k B D G,k E M B,k M D L,k G E A,k J O M,k B G L,k E D B,k E G S,k M F B,k B G K,k D F S,k E D G,k G B B,k G B G,k G B M,k J O L,k E L Q,k E L S,k E M L,k G J L,k I I G,k A F S,k D I J,k I R O,k L L O,k F J I,k D T A,k D B T,k J A O,k E D L,k M F D,k F D A,k I I L,k K L S,k D S S,k J A S,k J T L,k D G R,k E D Q,k L K A,k L K K,k L E L,k K F D,k F I F]), ([N D F J,N F K Q,N G I S,P Q R T,P D E G,P I L M],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M A M,k M B G,k M D S,k B Q S,k B S F,k E D G,k L D F,k L J G,k B L L,k D F S,k D Q S,k J R E,k I K J,k E Q T,k J O L,k E J D,k E L Q,k B F B,k F T E,k F R O,k D I O,k D S S,k I M G,k F J Q,k J B B,k J B I,k J B M,k E J M,k E D L,k E D Q,k D G R,k L E I,k L K A,k L K K,k L E A,k K F Q,k F I J]),
  ([N G L M,P D E G,P G J K,N G I S,P Q R T,P I L M,N L M Q],[k A A B,k A A E,k A A K,k A A O,k A A Q,k A A T,k M A M,k M D S,k E J O,k E M M,k L A T,k L B S,k L J G,k A S T,k J B B,k F R Q,k L J O,k F J Q,k G K L,k I M G,k D I O,k J O L,k E Q A,k E Q G,k L B T,k L K K]), ([P D E G,P Q R T,P G J K,N G I S,P I L M,N L M Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M A M,k M D S,k M F G,k L B S,k F D O,k F D R,k A E E,k L D F,k L J G,k B L L,k J R E,k L J O,k L D M,k B Q B,k G E F,k E J D,k E L Q,k B F B,k B Q A,k F T E,k F R O,k F T K,k L E I,k D S S,k D F E,k J S R,k E R K,k M F F,k L D A,k J F T,k E Q A,k E Q G,k L B T,k L K K]),
  ([P D F J,N M S T,N G I S,P G J K,N K M O,N J O R,N D I L],[k A A B,k A A I,k A A Q,k J G D,k J J D,k E Q A,k E Q S,k L B T,k L K J]), ([P K M S,P B D F,P Q R T,P D F G,N G I S,P E G K,P I L M,P M Q R,N E G J],[k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k A E Q,k M D S,k I K Q,k A T K,k B Q S,k B S F,k L J G,k D L G,k E A D,k F A B,k M F I,k I K J,k B S K,k G B F,k D I R,k F T T,k E M I,k G E E,k G G E,k K G B,k D G S,k F L I,k A B L,k L I T,k F J Q,k J T O,k J B F,k E F A,k E M L,k L K A,k L E A]),
  ([N M S T,P E G L,P D F G,P I L M,P M Q R,P Q R T,P E G K,N G I S,P G J K,N J O R],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k A A T,k M A M,k M B G,k M D S,k I K Q,k L B S,k F D T,k B S F,k D Q S,k E A D,k J O M,k F A B,k M F I,k L J O,k B S K,k A E F,k J O K,k D I R,k F T T,k G E R,k M F J,k D F S,k M F K,k L K K,k E M K,k J T O,k G K O,k L I T,k A G J,k F L I,k J B F,k K G E,k E M L]), ([P Q R T,N L M Q,P D F G,P I L M,N G I S,P G J K],[k A A B,k A A E,k A A G,k A A I,k A A O,k A A Q,k M A M,k M A T,k M D S,k M F I,k L B S,k F A B,k F D O,k B S F,k L D F,k L J G,k J O M,k J O K,k B O F,k D T J,k A J F,k D T G,k E M J,k D T L,k A J E,k L D E,k L J R,k D G E,k M F L,k G K L,k I A M,k J B K,k E M L,k L B A,k J B F,k E Q Q,k D F S,k J I T]),
  ([P D F J,P F O Q,P F J L,P I L M,N G I S,N Q R T,N E G J,N J K R,N O R T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k M A M,k M B G,k M D S,k B S F,k L J G,k B L L,k D Q S,k F A A,k E J D,k E L Q,k A E F,k F R O,k G E R,k J G D,k J J D,k E Q I,k E Q S,k D D D,k L D E,k D D E,k D T G,k L D G,k F T I,k J S G,k A I Q,k D I Q,k A I O,k I M G,k D G B,k F J Q,k J B G]), ([N L M Q,N G I S,P I L M,P D F G,N J L M],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k M A M,k M D S,k D A E,k E Q K,k E T J,k F A B,k D D B,k L D F,k L J G,k B L L,k J R E,k J O J,k J O K,k D D A,k E L Q,k E M B,k D L Q,k E M J,k F R O,k J O M,k L B S,k L D B,k M F M,k L J R,k F D D,k D F K,k E R O,k F D I,k L D K,k D F J,k M F O,k E D G,k J O L,k D S Q,k B E K,k K K R,k L B A,k F Q D])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P G L M,P B D F,P I L M,P A D E,P L Q S,P L M Q,N G I S],[k A A E,k A A I,k A A O,k A A Q,k A A S,k A A T,k L T S,k M D S,k L D I,k B O D,k B S F,k L D F,k B L L,k B S O,k E A D,k J R E,k L J L,k I I T,k E Q T,k E J D,k E L Q,k F L F,k B F B,k F J T,k K B Q,k D S S,k D T J,k K B O,k I M G,k E D L,k F J O,k J B I]), ([N D F J,P L M Q,P I L M,P D F G,N G I S,P G J K],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M A M,k M B G,k M D S,k B M D,k L B S,k B S F,k E D G,k L D F,k B L L,k D F S,k E A D,k B M B,k L J O,k J O L,k E J D,k E L Q,k G B F,k F R O,k G B A,k E M I,k D I O,k L B B,k L J J,k B S O,k M F R,k F L F,k E M L,k J B F,k F J O,k G K J,k I M G,k L J L,k D T J,k K B Q]),
  ([P B I L,P G J K,N G I S,P D F J,P I L M,P L M Q],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M D S,k F J O,k G K J,k L B S,k L J G,k J E I,k D Q S,k L J L,k L J O,k G K L,k A B O,k A E F,k G E Q,k J G D,k M F J,k E Q A,k L D E,k G J Q,k D I K]), ([P G I Q,N G I S,P G J K,P D F J,P I L M,P B D G],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k B L T,k M D S,k L B S,k L J G,k B L L,k B S O,k D Q S,k J O M,k L J O,k E E G,k E J D,k D D R,k A E F,k G D S,k F T B,k G E Q,k L I E,k D T G,k M F J,k L D E]),
  ([N L M R,P D F G,P I L M],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k M A M,k M D S,k M D T,k M E Q,k M F E,k D B D,k B S F,k L J D,k D Q S,k E T K,k M F Q,k A E F,k J O J,k D D L,k G E Q,k E M B,k D B I,k J O M,k M F S,k J G D,k J J D,k M F T,k M G A,k E Q A,k E Q G,k L B D,k L D A,k L J L,k I K R,k L D I,k L K M,k E J M,k E Q S,k J B B,k L B K,k D T G]), ([N G I S,N F J O,N F J K,P I L M,P D F G],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k M A M,k M D S,k M G B,k B Q G,k B Q S,k B S F,k L D F,k D E Q,k E A D,k I K J,k F A A,k D E O,k E Q A,k J O K,k F R I,k G K K,k I K B,k L D J,k L G R,k I J R,k D L Q,k E K M,k E T I,k M F Q,k E J M,k G A B,k J B D,k I R B,k I K O,k J B B,k E A J,k E M B,k D B O,k K B S,k J O M,k E Q G,k L J L,k D T G,k L D A,k I K R,k L D E,k L K M,k E Q S]),
  ([P D F J,P D F G,P I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k M A M,k M B G,k M D S,k M G B,k B Q G,k B Q S,k B S F,k D E Q,k E A D,k I K J,k E Q T,k D E O,k G K K,k G M T,k I I F,k I K B,k L G R,k J G D,k J J D,k B L D,k E J D,k E L Q,k E K M,k E T I,k G A B,k E Q A,k E Q E,k B I M,k M G D,k B L B,k F R O,k J B D,k J G B,k I J R,k F T D,k G L I,k D S S,k E A J,k E M B,k D T L,k L I G,k L I Q,k K B M,k K B S,k J G E,k J O M,k I A L,k D B Q,k L K I,k L J J,k D G E,k D T G,k E F B,k E Q I,k E Q R,k G E G,k L A I,k L B A,k L B M,k I K O,k L I S,k F E E]), ([P D F G,P I L M],[k A A I,k A A O,k A A T,k M B G,k M G B,k M G E,k B S F,k D E Q,k D F S,k D E O,k G K K,k I I F,k J B F,k E L Q,k E M L,k G B B,k L D J]),
  ([P I L M],[k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A T,k M A M,k M B G,k M D S,k M G F,k B S D,k B S F,k D E Q,k E A D,k J R E,k A G M,k E B D,k F A A,k D E O,k A L L,k D J K,k E B M,k A G Q,k A I S,k B D R,k B D S,k J O K,k A L K,k A B R,k B G K,k B L M,k A L I,k E B G,k M D R,k D G I,k D T A,k E B L,k L D F,k L G R,k G S M,k G Q F,k G D T,k F L F,k L I Q,k K B L,k L E D,k L E E,k L B Q,k E D O,k F B Q,k I K O,k K M R]), ([P E F L,P G J O,N L M O,N E F G,P L M R,P F L S],[k A A E,k A A K,k A A O,k F D L,k F S O,k D E O,k D S B,k G S M,k K K L]),
  ([P F G J,N G I K,N L M Q,N B F L,P E F S,N E F L,N L S T,P G J K,P G J O,P F J K],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k M G G,k B E E,k I E I,k J O D,k J O E,k F A B,k I E L,k E K A,k E S G,k I E R,k L K E,k B A E,k E F R,k J A E,k A O K,k A J E,k J F E,k F E M,k D G E,k G D O,k J A I,k E E E,k E E T,k L F K]), ([P G J O,P F J K,N L M Q,P F G I,P L M R,P G J K,P E G I,N L M O],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k M G G,k F A T,k F D K,k F D L,k F D R,k B S E,k E J T,k E S F,k D E O,k A S S,k G G B,k G O I,k G T K,k K E A,k K S K,k I A L,k M G I,k L B A,k E I I,k J O B,k J O D,k B J J,k G J G,k D G S,k L R O,k B J I,k M G J,k D K J,k D Q D,k D S B,k F M T,k F I A,k F E M,k K T S,k D G E,k D F A,k G D O,k F D I,k E E E,k E E J,k I G S,k I K L,k G T M,k J R D,k F B Q,k E E K,k L G T]),
  ([N D G I,N G J O,N L M Q],[k A A D,k M G G,k A M K,k E E B,k E E Q,k L F J]), ([N K O Q,N D E F,P I O R,N F L M,N L M O,N D F I,N I K Q,N J K Q],[k A A D,k A A O,k B R O,k B T S,k E D E,k E R R,k G R G,k K K M,k D S G]),
  ([N G J O,P L M R,N L M O,N D F G,P G J K,N L M Q,N D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k M G G,k E B E,k M G L,k D T G,k B K A,k D T D,k E B D,k F D L,k E J T,k E O I,k E S F,k L F I,k I E I,k J O D,k D E O,k F T S,k F M D,k G M I,k K G R,k K S K,k G S M,k D J T,k L K E,k F S O,k J E R,k J F O,k E S T,k E T S,k F F M,k G A O,k D F Q,k K A I,k G B L,k M G M,k L J R,k B T B,k D A O,k K M O,k L F J,k D S K,k E B Q,k G Q I]), ([P L M R,N D E G,P G J K,N L M O,N D F G,N L M Q],[k A A D,k A A L,k A A S,k M G G,k M G O,k D T D,k E B D,k E S F,k M G K,k F O R,k B E D,k D M A,k I Q I,k A D M])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N E F L,N D E J,P G I L,N I K O,P G J K,P E G I],[k A A A,k A A B,k A A K,k A A S,k B Q G,k J O D,k K E A,k B Q F,k A J E,k J O B,k E E E,k G D O,k J F A,k D G E,k F E M]), ([P G J O,P D E S,P E F L,N L M R,P D I L,P M Q R,P E M S,N B D G,P D G I,P G J K,P E F M,P F G J,N L M O],[k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k M G G,k K K L,k I E I,k F A T,k G T A,k L J G,k E S F,k L F T,k A S B,k K O R,k G M I,k G A Q,k J F M,k J F O,k E S D,k D G E,k L J E,k F F O,k F F R,k F G O,k F D I,k D O O,k K J G,k L K F,k J J O,k E S E]),
  ([P D G I,N L M R,N L M Q,N D F G,P G J K,P E F L,N L M O],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k M G G,k E B D,k D B D,k F D O,k L J G,k B S J,k E F K,k E J T,k E O I,k E S F,k D B G,k B B D,k F M D,k G D O,k G M I,k G O I,k J M F,k K S K,k G S Q,k B B B,k B B E,k F S O,k B J F,k D I L,k D S B,k D T B,k I E I,k M G S,k L K E,k B K A,k D J T,k E T S,k E S T,k J F O,k L F S,k F F M,k F L K,k D F Q,k A S B,k G B L,k K Q I,k E B Q,k D S K,k G Q I]), ([N D E G,P G J K,N L M Q,N D F G,N L M O],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k M G G,k M G Q,k D T D,k E B D,k D B B,k F A A,k F A T,k L J G,k E J T,k E S F,k L F I,k D B D,k L F T,k L J J,k F T S,k G O I,k G T K,k K S K,k D B G,k E A A,k L S J,k A S O,k B A B,k F B S,k I A I,k G A E,k M G R,k F S O,k G S Q,k M G T,k D S B,k B J F,k A M K,k D O E,k E E B,k E E E,k M G L,k I E I,k D T B,k A M J,k L F J,k G T F,k K K L,k A S B,k F M Q,k G F R,k I L K,k D G Q,k D G J,k F I L,k I T Q,k I T R,k E E T,k E F J,k L J E,k L K F,k F D I]),
  ([P D E G,N L M O,N L M Q,P G M S,P G L S,N D F G],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k M G G,k L M T,k A G M,k E B D,k F A T,k F D L,k F D O,k A E E,k F T J,k F T K,k L J G,k E J T,k E O I,k E S F,k A S L,k E J G,k D E O,k A Q G,k E J M,k A S S,k F T S,k B D L,k F O R,k G D O,k G I I,k I E F,k G E A,k E I I,k E I S,k D I T,k B F E,k I E T,k I L O,k A M J,k L F J,k I L J,k I F D,k L F T,k D G J,k F J A,k E A A,k E E E,k J A J,k J S S,k I D T,k E F I,k E F J,k L J E,k L K F,k F D I]), ([N E F L,P K O Q,N K M R,N G J O,N L M Q,P E F S,N L M O],[k A A A,k A A B,k A A E,k A A K,k A A S,k M G G,k E I J,k M G L,k J O E,k E J T,k E S F,k F T S,k J F A,k D T S,k F T A,k L F J,k E T Q,k E T R,k L J E,k L K I,k K T S]),
  ([N J O Q,P L M R,N L M O,P D E S,P E L S,N D F G,P F I L,N I K Q,P E F I,P K O Q,N K M R,N G J O],[k A A E,k A A G,k A A K,k A A S,k B R Q,k E T Q,k E T R,k F A T,k L J R,k L K I,k G Q L,k E B S,k G B L,k D F Q,k F F M,k F F R,k E A S,k K J E]), ([P L M R,P K Q R,P K O Q,N L M Q,N L M O,N D F G,N G J O,P J K M,P E F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A S,k M G G,k M G L,k E B D,k F D L,k E J T,k E O I,k E S F,k L F K,k D E O,k B B D,k F T S,k G M I,k G O I,k J M F,k K S K,k G S M,k I J R,k B B B,k E A A,k F S O,k K K D,k I B M,k D S F,k D S G,k K M M,k M I E,k L F J,k D T S,k I A R,k L J R,k L K F,k F A R]),
  ([N L M O,N D F G,N L M Q,P G M S,P G L S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k M G G,k M I B,k E B D,k D A R,k F D L,k L J G,k E F K,k E J T,k E S F,k L F I,k D T D,k M I A,k D A Q,k D E O,k F T S,k G O I,k I E F,k K S K,k K E A,k B M K,k B M L,k E T E,k E T G,k E T B,k M G L,k I J R,k G D O,k M I D,k F S O,k M I F,k D I L,k L J E,k E T Q,k L F J,k D T S,k I A R,k J R A,k L K F,k F L K,k E T T,k F A R,k J F Q,k I B E,k D O M,k J K M,k F G O,k D G I]), ([N D F G,N L M Q,P G M S,P G L S],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k M I G,k E B D,k D B B,k E S G,k D D F,k D D I,k I G Q,k G O I,k K S K,k D B F,k E I J,k E T E,k F S O,k D S B,k I E I,k K K B,k L J O,k F B F]),
  ([P L M O,P D F G,P G L S,N L M Q],[k A A B,k A A E,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k D D F,k D D I,k D B B,k G O E,k I D O,k I J D,k E K A,k D B F,k E A T,k E M M,k B B D,k E Q E,k G B G,k B B B,k F F M,k D F S,k G L T,k J I L,k L J O,k F B F]), ([N I O Q,P M R T,P L M R,N L M O,P G L S,P E G S,N E I J,N E L M,P I O R,N F G I,N D E I],[k A A D,k A A O,k E L T,k D I T,k G T O,k D T D,k F K R,k F L A,k E J M,k L E T]),
  ([P M R T,P D E L,P E G S,P L M R,P B D G,N L M O,P G L S,P D F G,N A B D,N D E I,N K O Q,N E I J,N E L M,P I O R,N F G I],[k A A G,k A A L,k A A Q,k D I T,k E L E,k M I K,k E Q E,k F B O,k D B R,k B R O,k I J F,k I B M,k J E Q,k D F S,k G B G,k E M L,k A T S,k L E T,k D T O,k F L A]), ([P I O Q,N M R T,P F I L,N D E I,N I M O,P E F I,N K O Q,N A B D],[k A A G,k A A L,k A A O,k A A Q,k A A S,k A A T,k B R O,k E Q E,k F B Q,k D B R,k D E Q,k L G T,k I B M,k D E O,k J E Q,k G R F,k D F S,k E D D,k G B L]),
  ([N E L M,P L M R,N A B D,P E F I,N K O Q,P G L S,P D F G,N O R T,N L M Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k M G G,k D R D,k E A T,k E L G,k M I J,k G Q I,k B T T,k E K K,k E Q E,k E T E,k E K A,k E O J,k E S G,k A E K,k D E S,k B S E,k J R G,k B T S,k G A E,k G L J,k F T S,k K F B,k G L F,k G F J,k E O S,k E O B,k E M E,k J R K,k J J F,k D G E,k G D O,k M I L,k M I M,k E A G,k E D E,k E E K,k G G O,k G B L,k G T O,k D G T,k D F S,k D Q M,k A I I,k F I B,k J O G]), ([N L M R,P E F I,P D F G,P G K L,N L M O,P G L S,N K O Q,N F G I,N D E I],[k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k M G G,k F A T,k F B O,k L J G,k L F T,k L G A,k E A A,k E O F,k E L T,k J O F,k F T J,k D T D,k A S O,k J R J,k I A I,k G A Q,k E M J,k J F J])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N A B D,N B E L,N I O Q,N K O Q,P F I L,P E F I,N D F J,N D I J],[k A A A,k A A B,k A A O,k A A Q,k A A S,k D F S,k D G J,k B Q G,k G B L,k B Q F,k E D E,k I T R,k G R G,k E F I,k B R R,k B R S]), ([P E L M,N I O Q,N L M O,P G L S,P L M R,N K O Q,P F I L,P E F I,P G I O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A S,k B D B,k F D K,k F D L,k G A O,k E F O,k E Q E,k F B O,k K F B,k B D A,k D E O,k J F Q,k J F L,k I D S,k G A T,k G I D,k J I R,k M I R,k D O E,k F E T,k F G L,k J F G,k E F B,k I A L]),
  ([N I O Q,P E F I,N K O Q,P G L S,P D F G,N L M Q],[k A A D,k A A E,k A A K,k A A Q,k A A S,k M G G,k M I J,k F A B,k E K A,k E O J,k E S G,k F T S,k K F B,k K G Q,k G L F,k E L T,k M I Q,k M I S,k E A S,k J R J,k F F M,k D T D,k M I O,k F T I,k F T M,k E J K,k L E R]), ([N A B D,P L M R,N L M O,P G L S,P D F G,P F I L,N D E I,N I M O,P E F I,N K O Q,P I O Q],[k A A G,k A A L,k A A Q,k A A S,k L M A,k M G G,k B R O,k M I M,k E Q E,k F B O,k D B R,k K F B,k E S F,k D F G,k I D E,k I I M,k I B M,k D J B,k B L A,k J E Q,k D F S,k G B G,k E M L,k I A L,k L E T,k D T L,k F L A]),
  ([P E F L,N K O Q,P D F G,P G L S,N L M Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A S,k M G G,k M I J,k F A B,k F D Q,k E T E,k F B Q,k E K A,k E O J,k E S G,k B S E,k D E S,k G L J,k B B D,k F T S,k B G S,k G L F,k B D G,k B B B,k B G R,k E L S,k F S O,k D S G,k K F B,k M I Q,k M I T,k G S M,k M J A,k E D R,k F E T,k F F M,k F G F,k D T D,k E A S,k D M R,k G T M,k J M D,k L G T,k F F R,k K J E]), ([N K O Q,P D F G,P G L S,N L M Q],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k M G G,k M J B,k E K R,k E F O,k E K A,k E S G,k J O E,k A R R,k J F E,k F T S,k G L F,k E I G,k D I T,k E G D,k K R F,k F K D]),
  ([N E F I,N J O Q,P K O Q,P E F G,P F I L,P M Q R,N L M O,N D E I,N F I J,N I K O],[k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k M G G,k A I B,k A Q O,k D S G,k E A A,k E G Q,k F A T,k L J G,k B G S,k B S J,k A L Q,k A Q M,k F E I,k F R Q,k F R R,k F R S,k B I B,k A L O,k D I T,k E M L,k K Q R,k K R K,k K T A,k F S R,k D G J,k I L L,k L J R,k J S E,k F J I,k F D I,k J A Q,k L K F,k E F J]), ([N D F J,P Q R T,P D F G,P E F I,P K Q S,N L M O,N I K O,N F I J,P G L S,P F I L,N A B D],[k A A E,k A A O,k A A Q,k A A S,k A L A,k A L O,k D F S,k F A T,k L J G,k G R D,k D G E,k D G J,k G B G,k G B L,k E M L,k D J L,k E B S,k G E F,k G Q L,k G Q R,k J O F,k L K F,k A J M,k G G F,k E F J,k E A S,k I L I,k I T R,k F I L]),
  ([N O Q R,N A B D,N D E J,P D F G,P E F I,P K Q S,N I K O,N F I J,P G L S,P F I L,N L M O,N J O Q],[k A A B,k A A E,k A A K,k A A L,k A A O,k A A Q,k E Q Q,k F D I,k L J G,k B I O,k M J F,k A I I,k J F L,k J R I,k G A Q]), ([N A B D,N J O Q,P K O Q,N L M O,P F I L,P E I K,P G L S,P E F I,P G I K,P L O Q,P D F G,P K Q S,N I K O,N F I J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A S,k B A B,k I J G,k E K Q,k F A T,k F D L,k K F B,k G A E,k D A Q,k D E O,k M J G,k I D L,k L J E,k L J R,k G A K,k G Q L,k G T B,k D J F,k E B S,k E O E,k D T D,k G B L,k I B J,k F K R,k F L A,k D F S,k E J M,k J I Q,k L E T,k E Q R,k L K I]),
  ([N L M Q,P G L S,P G M S],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k M G G,k M I I,k D B B,k F B A,k F D O,k E K A,k E O J,k E S G,k L F I,k M I J,k M J D,k L J J,k B B D,k F T S,k G L F,k D B F,k L F K,k B B B,k B D I,k E G D,k E L K,k E A A,k E L M,k B D G,k L F J,k M J E,k G R D,k K F B,k L S J,k F B S,k M J I,k F E T,k F F M,k D T D,k F O A,k G T B,k G T F,k I L M,k L J R,k D M R,k F D I,k J F K,k L K F,k E O G]), ([P G I K,P I K M,P L M Q,P G L S,P A B D,P E G I,N L M O,N D E L],[k A A D,k A A E,k A A O,k A A Q,k G T D,k B Q T,k L J L,k J F M,k J O I,k D O E,k I A K,k F G L,k E F B]),
  ([P D F G,N D E Q,P L M Q,P G L S,P A B D,P E G I,N L M O,N D E L,N F I J],[k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k M G G,k E A S,k D A R,k F A T,k F D L,k B S E,k E O I,k E S F,k I D Q,k D A Q,k D E O,k F O B,k G L F,k I L M,k E L S,k D M R,k G T M,k J F K,k J M D,k E O E,k F F R,k M J K,k E L M,k L F T,k L G G,k K J E,k J L G,k E O R]), ([P I K O,N I L Q,N M Q R,N A D G,P E L Q,N E S T,N E F G,N L M O,P E F L],[k A A A,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k M G G,k B A T,k E G D,k D A R,k I B L,k L G E,k L G Q,k E S F,k L F T,k D A Q,k K J F,k G A B,k K S K,k F E E,k M G I,k L F M,k D J T,k E T B,k J E R]),
  ([P A B D,N L M O,P L M Q,P G L S,P E F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k M G G,k G Q I,k D A R,k F A T,k E F K,k E J T,k E O I,k E S F,k D A Q,k F G O,k A R A,k F M I,k G R D,k K F B,k K G Q,k K I F,k F E T,k F F M,k F F Q,k D T D,k E A S,k J F Q,k M J L,k B B T,k I D Q,k A F I,k D O M,k E B D,k D O S,k G O I,k J L M,k D K J,k I L K,k L J J,k D O E,k G R A,k L S J,k F M D,k J F M,k J M F,k E S A,k F F R,k K J D,k M J M,k D O O,k J L K,k F E E,k F E F,k L K G,k K J F,k G S L,k L G D,k K K L,k E T S]), ([P E L M,P I J O,P F G J,N L M O,P F I M,P E F I,P L M Q,P F I K,P B D I,P A B E],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A Q,k A A T,k M G G,k A Q T,k F I K,k G E K,k G Q I,k B B S,k E K Q,k F A T,k I D Q,k L L S,k I D K,k A R R,k G Q K,k G Q L,k I T R,k L J J,k L K E,k E F G,k L S J,k G Q M,k F E F,k G R E,k G S L,k L G F,k K K L,k E T S])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N D F G,N I K O,N L M O,P L M Q,N A B D,P E F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k M G G,k D F Q,k G Q I,k E B D,k F A T,k F D L,k B S E,k E J T,k E O I,k E S F,k D E O,k F T S,k F M I,k G B L,k G F M,k G R D,k G O I,k E A A,k E A F,k A L Q,k E B Q,k E B S,k E D D,k D G Q,k D K J,k D K M,k A Q Q,k A R G,k A L O,k G Q K,k G Q L,k D G J,k L J J,k L K E,k M J Q,k A S B,k D R B,k J Q Q,k J R G,k K K L,k F I M,k E D E,k E T S,k K B T,k K D A,k L F Q,k B R O,k L F R,k L G F,k G S F,k L J R,k L K F,k L J Q,k F A R,k K M J]), ([P M Q R,N I K O,P E F I,P G L S,N L M O,P L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A S,k M G G,k D D G,k D D O,k M J O,k G Q I,k F A T,k I D Q,k I J E,k E J T,k E O I,k E S F,k D D M,k M J R,k B R B,k D L K,k E J M,k F T S,k G L F,k F O O,k F T J,k E A A,k E L K,k E L M,k D T D,k G T B,k J Q S,k J R J,k K D F,k L J Q,k E L T,k B S B,k L F G,k B R O,k M J I]),
  ([N E L M,N O R T,N L M O,P L M Q,P B D L,N A B D,N M Q R,P G L S,P D F G,P E G I,P L Q S,P E G M],[k A A D,k A A I,k A A K,k A A S,k M G G,k E A S,k A T S,k B S E,k E J T,k E S F,k G A R,k E M L,k F T S,k G L F,k G B G,k E L K,k E L S,k D F S,k J R K,k K D G,k A K A,k L G F,k A I I,k E Q S,k J R I]), ([N I K M,P D F G,N L M O,P L M Q,N M Q R,P G L S,P E F I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k M G G,k M J O,k G Q I,k D A R,k F A T,k B S E,k E J T,k E O I,k D A Q,k F T S,k G R D,k D M K,k E F G,k E O E,k E S A,k E A F,k I Q K,k G Q K,k G Q L,k J O F,k L J J,k L K E,k F T J,k D T D,k A T E,k G G A,k M J T,k G A M,k J F K,k J F Q,k D J L,k D G J,k I L I,k I T R,k F I K]),
  ([P E G I,P E L M,P G L S,P D F G,N M Q R,N L M O,P L M Q,N A B D,N L S T,P I K M,P G I K,P E I K],[k A A D,k A A E,k A A K,k A A O,k A A Q,k A S R,k B K J,k G L E,k G T D,k G T E,k B Q T,k F A A,k G A M,k I A I,k E L K,k L J L,k D B E,k J O I,k J F M,k G I B,k G T L,k L K E,k I A K,k D G D,k L G F,k E M L,k I T Q,k E Q S,k G B G,k J I T,k D F S]), ([P L M R,P G L Q,N M Q R,P E F K,P F I L,P E F I,N F J K,P D E G,N K M T,N K M R,P G L M],[k A A A,k A A K,k A A O,k A A Q,k A A S,k E Q D,k L J M,k K F B,k L D T,k F T M,k F T L,k L E T,k K B B,k D B Q,k L F M,k E Q I,k F E E,k L G B,k L F A]),
  ([P E L M,N I K O,P E F I,P L M Q,N L M O,P G L S],[k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k M G G,k M J O,k M J S,k F A T,k F D L,k G A M,k B A L,k B S J,k E O I,k E S F,k M J R,k D E O,k F T T,k G R D,k K F B,k G L F,k M K A,k E A A,k E L K,k E L M,k A Q Q,k I B J,k M K B,k G S G,k A S M,k D T D,k A S L,k A J L,k A J O,k F T M,k D I T,k E F B,k J O F,k J S Q,k L E J,k L E S,k E B S,k G B L,k D F S,k J F L,k B I L,k M K D,k L F S,k E Q S,k L K E,k L K G,k L D Q,k K B G,k F K T]), ([N I K O,N L M O,P E F I,P L M Q,P G L S],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k M G G,k M J O,k M J S,k M K E,k F A T,k F D L,k E J T,k E O I,k E S F,k M J R,k J R G,k D E O,k F T S,k F M I,k G R D,k K F B,k G L F,k M K A,k B G A,k E A A,k E L K,k E L M,k J Q Q,k D K S,k B A B,k I B J,k J R K,k J Q S,k E B S,k G A E,k D B O,k D I T,k D T D,k G B L,k E O G,k F K R,k F L A,k D F S,k E J M,k J S K,k L E J,k A I I,k L E S,k J O G,k J R I,k M K D,k L F S,k E Q S,k L K E,k L K G,k L D Q,k K B G,k F K T]),
  ([P D E G,N M Q R,N A B D,P I K O,P E F I,N L M O,P G Q S,P G L S],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k M G G,k D A R,k F D O,k B S E,k F T J,k F T L,k G M S,k I B L,k L G G,k E J T,k E O I,k D A Q,k E J M,k A O D,k K B D,k F T S,k K B B,k K F B,k B O S,k E D D,k A J S,k L G E,k F T M,k G B L,k E A J,k L F A,k D F S,k F E E,k J E Q,k K B J,k E Q A]), ([N B D F,P K M Q,P I K O,P E G I,P F G L,P I M Q,N K M O,N I M O,N D E I,P G I L,N A B D],[k A A A,k A A L,k A A O,k A A Q,k A A S,k M G G,k B D O,k D F Q,k D F S,k F R F,k I B L,k L G Q,k L J K,k L F T,k G L F,k A D R,k J E Q,k D E O,k E L S,k D M A,k E Q A,k E Q F,k B L O,k G T M,k A D Q,k L F M,k G T R,k L G S,k F Q G,k L L B]),
  ([N L Q S,N I M R,P I K O,P E G J,N Q S T],[k A A B,k A A L,k A A Q,k M G G,k F E B,k L F T,k G T S,k L L B,k E T F,k L G S]), ([P K M Q,N D E G,P E F I,P I K O,N L M O,P I M Q,P G L S,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k M G G,k B Q M,k G Q I,k D T D,k D A R,k F D L,k B S E,k G M S,k L G Q,k E J T,k E O I,k E S F,k L F T,k D A Q,k D E O,k B Q R,k A O D,k A R A,k A S S,k F T S,k B G S,k F M I,k G F M,k F O B,k G S M,k I A L,k B G R,k E D R,k E M L,k M K I,k G B G,k G B L,k E B D,k A L M,k D J L,k E D D,k G O I,k E D G,k B I A,k G R E,k G R F,k K D A,k D G Q,k D K J,k M G I,k G R J,k D L A,k F D G,k M K J,k F I M,k F M B,k D R B,k K O F,k K O Q,k F O M,k D M I,k E T B,k I Q O]),
  ([N M Q R,N A B D,P E F I,P I K O,N L M O,P G L S,P G Q S],[k A A D,k A A I,k A A O,k A A Q,k A A S,k M G G,k M K G,k B S E,k L G G,k E O I,k E S F,k D T D,k M K K,k L J L,k G R E,k G T L,k E D D,k E L S,k G B L,k G L F,k D F Q]), ([N B D F,P G I L,P E G I,N Q R T,N A B D,P I K O,N I L R,N D E I],[k A A D,k A A G,k A A L,k A A O,k A A Q,k A A S,k D F Q,k D F S,k D G B,k I B L,k G L F,k J E Q,k B D I,k E Q E,k E Q F,k E M B,k I K L,k L I B,k J E R,k E R O,k G T Q,k D G E,k J K I,k G D O]),
  ([P G J K,N A B D,N E I K,N B E I,N G J O,N K M O,P F G J,N F L M,N D E I],[k K K B,k J E R,k E F L,k A M S,k I S T,k A M R,k D G M]), ([N L M O,P E F I,P G I S],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k M G G,k D A R,k F D L,k L J G,k B L K,k B S M,k E J T,k E O I,k E S F,k D A Q,k D E O,k B Q A,k D E F,k A R A,k F T S,k B G S,k F M I,k G F M,k G R D,k M J J,k G R B,k B G R,k M J O,k M K F,k I B L,k L F T,k L G Q,k B A D,k D J A,k G S M,k B L S,k M K L,k I J E,k L L G,k E J M,k E M L,k F K R,k D T D,k M K M,k G B G,k G B L,k E B D,k G O I,k D G Q,k D K J,k M G I,k F I G,k M K O,k E E M,k E T E,k E T F,k I S A,k I K L,k L I B,k D G I,k F A R,k G R I,k J J S])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N Q R T,P D G O,N D F I,P E F I,N O Q R,P K O T,P I K O],[k A A G,k F A R,k L I B,k J J S,k G R I]), ([N D F I,P Q R T,P E F I,P D G J,P I K O,N E L M,P J K M,P L M Q,N A B D,P L Q S],[k A A A,k A A I,k A A L,k A A O,k A A Q,k A A S,k G Q J,k E D B,k G Q Q,k A L Q,k F M I,k G R A,k G R D,k J E T,k E D G,k L F M,k L L G,k B M K,k J Q R,k L J L,k F A G,k L G G,k B M J,k I O F,k G R E,k D K A,k J I D]),
  ([P Q R T,P J K M,P E I L,P L Q S,P L M Q,P B D F,P G L S,P F G K,P F I S,P E F I,P D G J,P I K O,N E L M,N A B D],[k A A A,k A A L,k A A S,k M G G,k M K S,k J R A,k G B L,k G B Q,k K J R,k K J T,k L I G,k E D G,k L E B,k I R T,k L L G,k G G L,k F A G,k L F M]), ([N F I L,P E I L,N B E J,P B D F,N E I J,N D F G,N O Q R,N Q R T,N K L Q,P J K M],[k A A L,k A A S,k M G G,k M A K,k K J T,k D J K,k E D G,k I M R,k I R T,k F I G]),
  ([N D E I,P I K O,N A B D,P E F I,N E L M,P B D F,N D F G,P L Q S,P L M Q,P G L S,P F I S,N B L M,N G J K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k I J I,k E A D,k B M K,k E E M,k E T E,k E T F,k G M S,k I B L,k B M J,k I K L,k A O D,k B A D,k D T T,k E B G,k A J S,k I K J,k E A J,k E T B,k J E A,k M K T,k F A R,k L I B,k M L A,k G R I,k G B L,k G F M,k A L M,k J J S,k E D G,k D G I,k J Q R,k I R Q]), ([P J K M,P G O Q,N D E F,N I S T,N E I L,N B L M,P B D F,N Q R T,N D F G,N G K M,N G J O,N F I L],[k A A A,k A A I,k A A L,k A A O,k A A T,k M G G,k B Q L,k L F F,k B M J,k D E Q,k K J T,k B O K,k D E O,k D S M,k E B L,k I J R,k J Q J,k J Q I,k F A I,k D S F,k D F B,k K M E,k L I L]),
  ([N F J L,N J L Q,N E I L,N D F G,P M O Q,N D E F,P F G L,P G O Q],[k M G G,k B E G,k K M A,k L A R,k D S F,k E B L,k J Q I]), ([N Q R T,N E I L,N D E F,N A B D,P B D F,N D F G,P J K S,N G J K,N I S T,N B L M,N G K M,N F I L,N O Q R,N K L Q],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A T,k B M E,k F A R,k F E G,k F E A,k B Q G,k B O D,k B M K,k E E M,k I K E,k E B I,k M L D,k M L E,k E T B,k B I F,k I G L,k L J O,k D S R,k B T G,k G D D,k F M K,k G F O,k G B S,k E D F,k G R M,k D K Q,k I R Q,k I G K,k D G I,k E T M,k J K B,k L K L,k G S I]),
  ([N J K M,N E I L,N D E F,N F I L,P M O Q,P Q R T,N I S T,N B I K,P B D F,N K L Q,N G J K],[k A A A,k A A B,k A A O,k A A T,k E T B,k E T D,k L I F,k I K J,k L J F,k L K O,k J D F,k L I S,k E D T,k K L L,k J T A,k D T B]), ([P I K O,N A B D,P L Q S,P L M Q,N D F G,P G L S,N G J K,P B D F,P J K S,N B L M,P E F L,P E G K,P E I S,P E F I,N E L M,P F I S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k D D Q,k M L B,k I J I,k F S E,k B M K,k E T E,k G K I,k B Q A,k A I A,k F T S,k G A D,k I K L,k A G G,k G B L,k J Q L,k D E M,k M L F,k M L G,k B T L,k B T O,k J Q M,k K J T,k L I G,k B O B,k E A J,k B I O,k L E B,k E B L,k B I M,k L L G,k J Q I,k D S S,k F A G,k D I L,k J Q K,k I J O,k L F M,k I O A,k E D L,k B Q E,k F J R,k K M I,k J B I]),
  ([P J K M,N A B D,P L M Q,P B D F,N D F G,P J K S,N G J K,N I K O,P G L S,P L M O,P G K S,P F I S,P E F I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k B Q L,k L F D,k F S E,k B M K,k B T L,k L A D,k G K Q,k I D O,k L K S,k B S J,k B Q J,k B R E,k B M J,k B O B,k B O T,k J E E,k J R A,k I J I,k J Q Q,k E B G,k E B L,k B G B,k E B S,k B G A,k G B L,k G B M,k G B Q,k D S S,k K J R,k K J T,k E O O,k L I G,k B O Q,k E D G,k I L D,k L E B,k I R T,k G G I,k E A A,k F T S,k J Q I,k J Q K,k J Q M,k M L F,k D I L,k E D L,k E A J,k L L G,k I O A,k E R F,k I J O,k L F M,k B Q E,k F J R,k K M I,k J B I]), ([P Q R T,N J K M,N D E F,N F I L,N I S T,P B D F,N K L Q,N G J K,N I K O,N D F G,P L M Q,N K S T],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A S,k A A T,k B M G,k E T B,k E T D,k B J R,k B T D,k B R F,k L J F,k L J O,k L K R,k E R T,k B M R,k L I S,k G K A,k I A R,k D E K,k E T O,k E B I,k K L L,k K L G,k B D O,k D T B,k D S O,k L A L,k G R M,k E B L,k E D F,k I R T,k G G G,k D T T,k J Q G,k F T S,k D I L,k J T A,k J T I,k M L G,k E D T,k F J M,k J B T,k I O A,k G G Q,k E A I]),
  ([N M O Q,P K L S,N D E F,P F G K,P K O Q,N I S T,P J L S,P B D F,N G J M],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A T,k D B J,k E T L,k B Q G,k G K A,k F D K,k D E K,k B T L,k I G K,k I K F,k L K T,k I G M,k D S O,k J D D,k I J J,k D S R,k G R M,k E D S,k E D F,k K Q F,k G B S,k F M K,k K Q E,k L I K,k F A F,k L K B,k G O R,k F A Q,k D K L,k I F B]), ([N A B D,N D F G,P B D F,P J K S,N G J K,P L M O,P L M Q,P F I S,P E F I,P G L S,P G K S,P E G K,P E I S],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B J R,k F S E,k E E M,k E T E,k I A I,k G K Q,k I D O,k I G Q,k L K S,k E R T,k E B G,k D S T,k I J I,k M L I,k M L J,k B M G,k E T B,k B M F,k B R F,k L J O,k B T G,k G Q L,k I A R,k E B R,k G B L,k G B Q,k L I I,k M L L,k M L K,k I L A,k M L F,k F T S,k M A K,k D T T,k A L L,k G G G,k A L K,k I S A,k D G I]),
  ([P K M O,N D F I,P E F I],[k A A A,k A A B,k A A O,k A A T,k B Q G,k I K J,k L J O,k B Q F,k E B R,k G Q L]), ([N G J K,P B D F,P E F I,P G I S],[k A A A,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k M K Q,k B J R,k B K E,k B M K,k E J G,k E M B,k L J G,k B L K,k I D O,k B K M,k B M O,k B M J,k A T O,k F T G,k B E Q,k G B E,k B Q A,k A T F,k A T T,k D T J,k B D T,k B E O,k M I I,k M L M,k F F M,k F G B,k F G D,k E D A,k M L O,k E D G,k F M I,k E T B,k J I B,k J Q R,k D O S,k I O E])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P F I L,P J K M,P B D F,N G L M,P G L S,P G I L,N F G J,P E F I],[k A A A,k A A D,k A A K,k A A L,k A A S,k G Q J,k F S A,k G B L,k D S B,k A L Q,k D J L,k G O I,k E D G,k E B D,k K J O,k F L R]), ([P J K M,N J M O,P B D F,P G L S,P L M O,P L M Q,P E F I,P G J K],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k G K Q,k I D O,k I G Q,k I J D,k L K S,k L A B,k J E D,k J Q T,k K K B,k M L R,k K J T,k B I O,k E D G,k E I B,k B I M,k I R S,k I S G,k J D O,k I S I,k G G B,k A G F,k F J E,k G J M,k G J O,k E Q L,k D S S,k D T D,k E O L,k L F M,k I L D,k F T J,k G J T,k J Q D,k J Q F,k E R F,k E A J,k L L G,k I M T,k E R O,k D I Q,k J S J]),
  ([N F J O,P D F G,P D J K,P B D F,N F G I,N E L M,P I K M,P G L S,P F J K,P F J M,N D E F],[k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k A E Q,k D S Q,k G B R,k K J I,k J O G,k J O L,k J Q R,k A M E,k D J O,k E D K,k G D O,k F T J,k A M D,k L J A,k D T D,k F O B,k G G B,k G T E,k I L M,k I L I,k E E E,k D G M,k F I G,k I B L,k I S T]), ([P E F J,P G K M,N K M O,P B D F,N J K M,P L M Q,N O Q R,P L Q S,N F I L,P F J O,P G I L,P G L S],[k A A B,k A A D,k A A K,k A A L,k A A S,k E K I,k E Q A,k B T M,k A R J,k J O G,k B I S,k F T J,k D T D,k G G B,k G T J,k G T K,k K L G,k K L I,k L S J,k F D I,k F D G,k L L G,k F B J,k G S D,k I A F,k E D L,k I S Q]),
  ([N D E G,N E G J,N J K M,P B D F,P L M Q,N D E F,N O Q R,N K M O,P L Q S,N F I L,P F J O,N F G I,N E L M,N G L M],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A S,k D T K,k B Q G,k D L L,k D R E,k D T D,k E L Q,k B T M,k F B O,k B Q F,k A E L,k A T A,k F O B,k G G B,k G T J,k G T K,k B I S,k B F Q,k G D O,k A D E,k D G S,k K L I,k K L K,k L S J,k K L G,k E O E,k F I G,k F D I,k D K S,k F D J,k F D G,k J Q S,k L L G,k E E E,k F B J,k I B K,k G S D,k I S R,k E D L]), ([N I L Q,P K M Q,N E G L,N K M O,P A D E,P G I L,P B D F,P F K L,P G K M,N Q S T,N F I L,P F J M],[k A A G,k A A S,k B F M,k E O L,k K L J,k K L G,k E O E,k E D L,k F D G,k J A O,k G J S,k I G T,k G J T,k I T G,k J S O,k F J E,k E A Q,k I Q D]),
  ([P K M Q,P Q R T,P B D F,P D F G,N D E F,N E G Q,N K M O,P F K L,P L Q S,N F G L,P G I L,N E G L,P A D E,P G K M,N Q S T,N F I L,P F J M],[k A A D,k A A I,k A A O,k A A Q,k A A S,k A A T,k M G G,k M M D,k E D B,k B S O,k E O I,k B L G,k G J M,k G B O,k I J D,k B L E,k D I J,k F J J,k J A O,k E D L,k J Q D,k D S S,k K Q D,k K R F,k L E Q,k G B I]), ([P Q R T,N Q S T,N G L M,N E G L,P B D F,N D E F,P G L S,N F I L,P K O Q,P G I L,P L M R,P L M Q,N J K M,P D F G,N E G Q,P L Q S,P A D E,P G K M,N K M O],[k A A B,k A A D,k A A G,k A A L,k A A S,k B D O,k E Q A,k B T M,k B I G,k G B R,k B I F,k E D J,k M M E,k F B J,k D D M,k L L G,k I I I,k G J O,k K L K,k D I J,k D S S,k F J K,k J Q D,k J A O,k E D L]),
  ([N Q R T,P F J O,N F I L,P G I L,N O Q R,N K L Q],[k A A G,k F D I,k F E A,k K L I,k I I I]), ([P D F G,N D E F,P B D F,N G L M,N K M O,N F I L,P L Q S,P L M R,N J K M,N O Q R,N E L M,P E F G,P G K L,P G I S],[k A A A,k A A B,k A A D,k A A L,k A A S,k M G G,k E F L,k E Q A,k G B F,k G B B,k B Q G,k I J I,k B T M,k F B O,k B L K,k E O J,k B I G,k G B R,k E M I,k E L O,k B Q F,k B Q D,k B I F,k E D J,k B F Q,k E O E,k M L T,k M M A,k M M G,k A O T,k D I O,k M M B,k F K R,k F K T,k M M F,k I I J,k L S J,k K L K,k G J O,k D S S,k D I J,k J Q D,k F J K,k E D L,k J A O]),
  ([N I L Q,P K M Q,N K M O,P A D F,N D I K,P B D F,P I K M,P G K L,P E F G,N Q S T,N F I L,P F J M,N G I L],[k A A K,k A A S,k K L J,k K L G,k E L R,k L A J,k E D L,k F D G,k F R O,k E M I,k I B I,k A B R,k J O K,k I S R,k F L D,k F I G,k A K B,k I O T,k E A Q,k G I A]), ([P Q R T,P B D G,P L Q S,P G K L,P A D F,N K M O,N F I L,P E F G,N D F G,N G L Q,N I S T,N D I K,P B D F,N J K M,P L M Q,N L S T],[k A A B,k A A I,k A A L,k A A Q,k E B K,k E F G,k E Q A,k L L G,k L S J,k D L T,k E D B,k B T M,k B D O,k F M A,k F B J,k A D B,k E D J,k M M J,k F M G,k L I S,k L B O,k E B G,k G O T,k J O K,k E E S,k A K F,k G G L,k I T Q,k E B A,k I L S,k F I M]),
  ([N D E F,N F I L,P L Q S,P G K L,N K M O,N O Q R,N D I K,P B D F,N J K M,P G I S,N F G J,N G L M,P L M R,N E L M],[k A A B,k A A G,k A A I,k A A S,k M G G,k E F L,k E Q A,k F B I,k D S B,k E D B,k B L K,k E O J,k G B R,k M M I,k A L D,k A K R,k A K T,k D J J,k E B E,k E B I,k J L T,k G O I,k G O L,k G Q D,k G Q E,k B D T,k F G B,k D G E,k M M K,k F A O,k F D I,k L A I,k G K M,k I D A,k J B L,k J Q I,k D G M,k E B L,k J J R,k L E F,k G Q G]), ([N F I L,N K M O,P G I S,P E F I,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k M K Q,k M L Q,k B Q G,k D R K,k B T M,k B L K,k E O J,k E O K,k G K Q,k I D O,k I J D,k L K S,k B M D,k K J K,k B Q F,k A E S,k M L S,k I I O,k B M B,k B F Q,k E K I,k E Q A,k F B F,k E O E,k G A E,k B I G,k I L D,k J D R,k B I F,k M M L,k F S E,k F S J,k I R O,k B D T,k K S G,k E I F,k B E A,k A R T,k A O S,k E L O,k F J E,k G J M,k G J O,k I L L,k K L J,k D J D,k F B J,k A R O,k L L G,k M M G]),
  ([N K M Q,N F G I,N D F I,P J O Q,P D J K,P E F I,P L Q R,N Q R T,P B D F,N D E F,N E L M,P E G S,P G L S,P F J K,P F J M,N J K M],[k A A B,k A A D,k A A G,k A A K,k M G G,k F E E,k B T R,k E B D,k E L K,k F B R,k G B G,k L F G,k L F J,k J Q Q,k M L T,k I J E,k E B T,k K K R,k B S A,k G J T,k I A Q,k G R I,k J A R,k D T K,k J K A,k F E T,k D G M]), ([N F G I,N Q R T,N D F I,P E F I,N G L M,P L Q R,P J O Q,P B D F,N D E F,N E L M,P E G S,P G L S,N J K M,N K M O,P G K L],[k A A B,k A A D,k A A G,k A A L,k E F L,k E Q A,k F B I,k E B D,k B T M,k G B R,k G B F,k G B G,k E D J,k E M I,k M M O,k I J A,k F D F,k K K Q,k F R A,k I A Q,k I Q Q,k J Q A,k D K G,k E D D,k J J T,k L I D,k G R I])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P K M Q,N B E I,N D F I,P E F I,P G J K,N K M O,N F L Q,P F G I,P F G J,N Q R T,N L S T],[k A A B,k A A G,k A A L,k A A O,k A A Q,k I E I,k B T M,k L J K,k L J Q,k L K D,k D E O,k F B E,k F D F,k D F B,k K O D,k K O F,k E S S,k D R T,k G R F,k I T A,k E D D,k I B L,k B R E]), ([N Q R T,P G I L,N K M O,N F L M,N A E F,N D F I,N E L M,P E F I,N L S T,P E I L,N B E F,P G J K,N G L M,P B D F,N D E F,P E G S,P G L S,N J K M,P E F L,N O Q R,N K L Q],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A S,k A I A,k B L I,k F B I,k F D I,k F E A,k B M D,k G Q I,k M K Q,k G S R,k B M B,k E B Q,k D D K,k M M Q,k D E D,k G O I,k F B M,k D G Q,k D K J,k F I G,k K O G,k M M R,k L F G,k G Q O,k E B S,k J E T,k I B L,k D O G,k M K O,k I L K]),
  ([N G J O,P D G K,P G I L,P G J K,N D F I,P F G I,P K Q S,P E F I,N K Q R,N O R T],[k A A A,k A A B,k A A S,k A O O,k E T S,k G Q I,k E B Q,k L F R,k G Q R,k G T F,k J E T,k A M L,k D J T,k F M D]), ([N F L Q,P F G I,P K M Q,N A E F,P B D F,P F L S,N B E F,P G J K,N D E F,N Q S T,P G I L,N D F I,N K M O,P E F I,N K Q R,N O R T],[k A A O,k A A S,k A A T,k G O I,k D K J,k D K K,k D K L,k K O E,k K O I,k I F B,k F B S,k E E S,k M M T,k B O A,k K K J,k K O F,k F D G,k G S D,k I S M,k J E L,k D G E,k F G F,k I Q F,k J K E,k D Q B]),
  ([P F G I,P K M Q,N D I J,N K M O,N E L M,P E F I,N D F I,P L Q S,N I L Q,N D E F,P E F L,P B D F,N A E F,P F L S,N B E F,P G J K,P G I L,N O R T,P Q R T,N L S T],[k A A A,k A A B,k A A D,k A A G,k A A Q,k A A S,k L S J,k B Q G,k G Q I,k G O I,k B Q F,k D J L,k D G Q,k D K J,k I E I,k L K F,k M O A,k A S F,k F M B,k G S R,k A S E,k A I L,k L G E,k F I M,k E B S,k G Q M,k E F G,k E S A,k I T R,k J F M,k D G J,k D O E,k I L K]), ([P A B D,P G I L,P B D F,P D F G,P E G S],[k A A D,k A A K,k A A S,k I L M,k F E T,k F O B,k D T D]),
  ([P F I K,P K M Q,P L Q S,P A D F,P D F G,P G I L,P B D I,N K M O,P G L S,N F G K,N E L M,P E F I],[k A A A,k A A B,k A A D,k A A K,k B D K,k E M I,k A Q T,k G Q M,k B Q G,k F R T,k A Q S,k E F G,k B Q F,k A B R,k I T R,k J O F,k F K R,k D T D,k A S O,k G G A,k K D J,k I L I,k F I M]), ([P G I L,P E G S,N I L Q,N K M O,N D F I,P L Q S,P G L S,N E L M,P E F I,P B D F,N D E F,P E F L,N A E F,P F L S,N B E F,P G J K,N O R T,N L S T,N J K M,P L M Q,N F L M,P E I L,N G L M,N O Q R],[k A A A,k A A B,k A A D,k A A G,k A A Q,k E Q A,k B M D,k G Q I,k I I O,k G B R,k B M B,k D J L,k M M S,k A L O,k A B Q,k L L G,k F B J,k M O B,k E B D,k F L Q,k F L R,k M O D,k D G J,k M O E,k A L S,k E B S,k E D L,k L G E,k K K S,k I A Q,k L F A,k D T K,k F L A]),
  ([P K M Q,P B D G,N B E F,N K M O,P M Q S,P F K M,N I L Q,N G I L],[k G S D,k L A J,k I S M,k E E S]), ([N A B D,N B E F,P E I L,P G J K,N E I K,N K M O,N F L M,N D E I,N D F G,N I L Q,N G I L,N O Q R,P L M Q,N L S T,N J K M,P M Q S,P F K M,N D G J],[k A A B,k A A S,k D G E,k M O G,k F B J,k L L G,k F D I,k L A I,k E B E,k G O M,k M K O,k D G Q,k F I G]),
  ([N K M O,P B D F,P G I S,P E F I],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k M K Q,k M L Q,k M M M,k G Q I,k B T M,k L J G,k B L K,k I D O,k I G Q,k I J D,k L K S,k B M D,k A R F,k B G S,k F M I,k F S A,k G B L,k G F M,k G R D,k K F B,k K G Q,k B Q A,k G R A,k B M B,k A R D,k B G R,k A G T,k D J L,k L L F,k L S J,k M J J,k M L S,k F B F,k F B I,k I L D,k D D K,k D B T,k M O F,k D E D,k B D Q,k B K F,k E E F,k E S O,k L A K,k F B M,k F L R,k E S A,k G S R,k G Q O,k A L S,k E B S,k J E T,k E D L,k I B L,k E E O,k L A G,k F D G,k M O I,k F F M,k F G F,k F G I,k D O G,k D O I,k L A I,k J G T,k F D I,k L L G,k F A G,k G S D,k J K E,k I Q F,k D Q B]), ([P F G I,P B D F,P G I S,P E F I],[k A A B,k A A K,k A A O,k A A T,k B E A,k G B B,k M L Q,k M O J,k B D T,k B M D,k I I T,k L J O,k F S E,k B M B,k E B F,k I E I,k G O R,k D S B]),
  ([P Q R T,N D E F,N E G L,N F G L,N D F M,P L Q R,N G S T,P L M Q,N L S T,P K O Q,N K S T],[k A A T,k L F A,k L L G,k D E K,k E D T,k K K T,k J S I,k D T B]), ([P B D F,P E F I,P G I S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k M K Q,k M L Q,k M O J,k M O K,k B Q G,k B L K,k L K S,k L K T,k B M D,k B T O,k I I T,k I K J,k L J O,k M L O,k E B D,k E L J,k E L O,k B Q F,k I I O,k I I Q,k B M B,k E L L,k I I R,k L G I,k G B L,k G B G,k M I J,k I K F,k G B J,k L J F,k G J K,k G T B,k I I A,k I I I,k D I J,k I R O,k I S F,k I S G,k D T D,k E O F,k F J G,k E A I,k E D F,k F T J,k J D B,k K F G,k G R M,k F T M,k D S Q,k L E K,k K L I,k M O L,k F D I,k I L A,k E D S,k F D E,k K Q A,k L K B,k L E M]),
  ([N F G I,N G I M,P K L S,N B D F,N E K M,N M O Q,N I K M],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A T,k E L L,k B Q G,k E L J,k B Q F,k I K F,k G M F,k G T B,k E K O,k E Q L,k D T D,k B B K,k J I E,k K F G,k D F S,k F E T]), ([N M O Q,P G I L,N B D F,N I K M,P E F I,P K L S,N E K M],[k A A A,k A A B,k A A K,k A A O,k A A S,k A A T,k F B B,k B Q G,k I A R,k I G L,k M L O,k B Q F,k G L O,k B F R,k E O O,k I I K,k M O O,k A O O,k G L F,k K F T,k D F Q,k D M M,k F F E,k K J Q,k D T R,k E T L,k I K F])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P F G I,P G O Q,N Q R T,P K M O,N B D F,P G I L,P E F I],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k A A T,k A O O,k M L O,k B Q G,k G L F,k I K J,k L J O,k K F T,k B Q F,k D F Q,k D M M,k D M Q,k I A R,k G L O,k F F E,k K J Q,k K L D,k D T R,k D T T,k I K F,k I B M,k E T M,k L K L]), ([P G I L,P K M O,N Q R T,N B D F,P E F I,P L M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A T,k B Q G,k L F F,k I D K,k I K J,k I K T,k L J O,k B Q F,k G M O,k M O Q,k I L A,k E R O,k F A R,k M O R,k E L J,k E L L,k I K F,k G J K,k G T B,k I S F,k D T D,k E A I,k E A K,k K F G,k B B I,k F E T,k G A K,k D F S,k D G B,k D G J,k J G K,k G E L,k E Q M,k J K O,k L K L,k I I B]),
  ([N F G J,P D G K,P K L S,N A B D],[k A A B,k A A L,k B T E,k E M B,k E M D,k G M K,k B M B,k D G E,k G E D]), ([N J M O,N A B D,N D I O,P D F G,P D F O,P E G K,N Q R T,P K M O,P L M O,N F J M],[k A A A,k A A B,k A A G,k A A O,k A A T,k D G K,k D M B,k E Q L,k E Q M,k B Q G,k I K J,k L J O,k I L A,k L K L,k B Q F,k F Q K,k E R O,k F A R,k I A J,k I J S,k G E L,k J K K,k J L A,k K L T,k J I G,k M O T,k G F E,k B E L,k I M Q,k B O B,k D L R]),
  ([P M O Q,N D J K,N Q R T,P K M O,P D F O,N F G M,N G J L,P L M O],[k A A A,k A A B,k A A G,k A A O,k A A T,k B Q G,k I L A,k L K S,k E R O,k I J I,k J L A,k F E A,k I J S,k I K E,k L K L,k L A R,k E M Q]), ([N A B D,P K M O,N Q R T,P L M O,N D E G,P G I S,P F G I,P I O R,N B D F],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A T,k A B E,k D F Q,k D F S,k D G A,k D G B,k B Q G,k L F F,k I G L,k I I T,k I K J,k L J O,k L K T,k G L I,k G M D,k B Q F,k D T I,k B T I,k G L T,k G M O,k I J J,k D I I,k B T G,k B I I,k E Q E,k D G J,k G E L,k G F B,k J I G,k M Q A,k A G A,k G O B,k I I S,k D G L,k D T F,k G F E,k G T T,k E M A,k G I K,k M Q B,k E M O,k E R L,k L B J,k L K B,k L I K]),
  ([N M O Q,N G I L,N E K M,N D E K,P E I L,N E S T,N B D F,P K O Q,N I K M,N F I K,N J M O],[k A A B,k A A E,k A A K,k A A O,k A A S,k A A T,k B F T,k E K O,k E T L,k F D E,k F D K,k F T S,k E O O,k B B K,k K J Q,k L K T,k I D B,k D M M,k I D G,k J G F,k L K B,k E M O,k K I S,k L B F]), ([P K M O,N Q R T,P G I S,P E F I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A T,k M G G,k M K Q,k M L O,k M O M,k B Q G,k B K E,k L F F,k I D K,k I K J,k L J O,k L K S,k M O S,k B Q F,k B T I,k I A R,k I J L,k I J I,k B L D,k D M E,k E E F,k E J B,k E L O,k G L O,k B M M,k L L F,k F E A,k A T G,k F T D,k E S T,k A T F,k A T R,k M Q D,k F F E,k F F J,k F G I,k D T R,k D T T,k E A B,k I K F,k F O E,k I B L,k I D A,k A D J,k I O I,k E O F,k D O R,k J M L,k F F R,k M Q E,k I L A,k F A R,k F D I,k L A I,k D L A,k D O G,k G T T,k J G L,k E M A,k E T M,k J E J,k L K L,k D M Q,k I B M,k K L D]),
  ([N D F G,N G J O,P D F L,N K M O,N O Q R,N Q R T,N K L Q,N E L M,P E I S,P E L S,N B D F],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k A E R,k D F Q,k D M Q,k D O G,k F F E,k F F M,k E A B,k E A S,k J F O,k M A K,k G K Q,k E T B,k A L T,k J E E,k J I B,k F G O,k D O S,k A F G]), ([P F G J,N O Q R,P G I S,N Q R T,P E F I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k E R O,k F D I,k M K Q,k M O M,k M Q F,k B Q G,k B D I,k B L K,k I D O,k I G Q,k L K S,k B T M,k B Q F,k A O O,k B E A,k D O B,k B S O,k I J I,k B R B,k A T G,k F T D,k B D T,k F E A,k A T F,k A T T,k B G D,k G M B,k K O G,k B M J,k B O B,k M Q G,k D T J,k A G O,k G L G,k G L J,k A Q E,k E T A,k E T B,k J R A,k J E J,k A E G,k F F E,k F T S,k G F D,k D G B,k J Q I,k J Q K,k J Q L,k D L R,k B J E,k E M I,k I M Q,k J L Q,k G F F,k F A J,k J L A,k I J S]),
  ([N E F O,P D F O,N D E F],[k A I O,k A I Q]), ([N E I L,P E F O,P L Q R,N K M O,P F O Q,P G J K,P E F J],[k A A B,k A A G,k M G G,k J T B,k J O L,k I I I,k E Q A,k L A B]),
  ([P J K M,N A B D,N Q R T,N B D F,N D E I,N E L M,P G L S,N G L M,P D I L,P G J K,N D L M,P I J M],[k A A A,k A A D,k A A I,k A A L,k A A O,k A A S,k M G G,k J I M,k B Q J,k J I O,k J R A,k B S M,k L A B,k D G E,k A J S,k D G J,k D I T,k D E F,k G D O,k E A J,k G E T,k J Q F,k F K R,k D T D,k J Q S,k M K M,k E E E]), ([N F G I,N K L S,N Q R T,P J O Q,N E L Q,P E G I,N E L M,N I M O,N I K O],[k A A D,k A A G,k E L S,k E L M,k E L K,k K D G,k J Q S,k F B E,k L F G,k L J Q]),
  ([N A B D,N F G J,N B L M,N K M O,P J O Q,N Q R T,N E L M,P F O Q,P G L S,P L Q S,N B D F,N G L M,N D L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A B E,k D F S,k D G B,k D G O,k B Q G,k I J I,k B D G,k A E B,k B T M,k E M B,k D I B,k G M E,k B Q F,k F E A,k M Q J,k E O A,k D F K,k G F K,k D F J,k J L S,k A R Q,k D I G,k E Q S,k M Q K,k F T S,k I D A,k J K R,k M Q L,k E Q A,k L J A,k G J A,k J A B,k J E Q,k J L R,k J O G,k G I F,k I B L,k F B R,k F T J,k B R E,k I B M,k D T D,k J K O,k M Q M,k G I G,k E S A,k L A E,k G E O,k D L M,k I L R]), ([P J K M,P E G I,P A B D,N E L M,N D E L,P G J K],[k A A L,k A A S,k M G G,k J I B,k J Q T,k L A B,k D O S,k F O B,k I O G])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P E G I,N D E Q,N Q R T,P J O Q,P G L S,P A B D,P E F G,P D F L,N F I M,N F G O,N B D F,N K M O,N E L M,P G J K,P L Q R,P E I L],[k A A B,k A A D,k A A G,k A A K,k A A S,k D M Q,k A S S,k I D A,k B B D,k I A Q,k B B B,k F F M,k M Q Q,k E Q A,k F B I,k J F L,k D O A,k B E K,k K K R,k L A I,k A L J,k G L F,k F G L,k K K O,k D O E,k G T Q,k J G S,k L I D,k E L S]), ([P E I L,P J O Q,N K M O,P E F I,N G L M,P A B D,P G L S,N Q R T,P E F G,P D F L,N B D F,N E L M,P G J K,P L Q R,P G O Q,P D F G,P I Q S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A S,k B Q G,k G Q I,k I D A,k A B A,k F F B,k B B D,k B A F,k B Q F,k D M R,k B B B,k B B F,k F F G,k F F M,k F F Q,k E A J,k J F K,k J G O,k J L F,k E O E,k M Q R,k D Q M,k D T D,k F I B,k F E T,k J Q E,k J Q F,k K F B,k E Q A,k K L I,k J E Q,k D O A]),
  ([N O Q R,N Q R T,P G I S,P E F I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k E R O,k F A R,k F D I,k M K Q,k M O M,k M Q F,k M Q I,k B L K,k G K Q,k G O E,k I D O,k I G Q,k I J D,k L K S,k A E A,k D M M,k E M B,k D O B,k B S O,k I J I,k M Q O,k D Q D,k D Q J,k F E A,k A B A,k G M B,k M Q S,k A R D,k D Q R,k E A B,k B G M,k A E F,k F F E,k I M M,k E O T,k F G O,k A T F,k K F L,k F Q S,k B A A,k I R I,k E L O,k K K O,k A B J,k A M M,k D O A,k F J E,k J F T,k I S F,k E Q A,k E A J,k J Q F]), ([N Q R T,P E F I,P G I S],[k A A G,k A A K,k A A L,k A A O,k A A Q,k A A T,k M K Q,k M O M,k M Q F,k M Q T,k G K Q,k G O E,k I D O,k I L D,k D B L,k E K T,k F B F,k D B J,k J D M,k E F O,k E Q E,k E A R,k J I B,k J I L,k K I A,k D F S,k F F M]),
  ([P A B D,P J K M,P L M Q,P Q R T,N E L M,P L Q S,P G J S,P G L S,N G L M,N A I J],[k A A A,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A S,k M G G,k J R A,k I O Q,k E A J,k J Q F,k J Q M,k B A A,k F E R,k A T T,k D T D,k F F M,k J I B,k M Q Q,k D O S,k A T I,k E E M,k I O I,k I A I,k F G J,k F O J,k F O K,k D O I,k L F M,k L L G,k J G T,k F A G]), ([N G J K,P J K M,P Q R T,N K L Q,P E F K,P G I S,P D F G,N E I J],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k B Q G,k B K E,k L F F,k B M K,k B T L,k E J G,k E M B,k L J G,k B L K,k D E Q,k B M J,k B O B,k F T G,k B D I,k B E Q,k J E J,k B Q A,k D E O,k A G O,k D T J,k D T O,k G L F,k G L I,k B F F,k F T S,k M J J,k I J R,k E S J,k L I G,k J O J,k J Q I,k J Q K,k J Q L,k J Q M,k B M T,k E R G,k K S S,k E M I,k E A J,k D E A,k L L G,k J O K,k G A G,k L I K,k E M R,k F A E,k K A B,k D A K]),
  ([N E I L,P J K M,P Q R T,P L M Q,P G I L,P L Q S,P E F K],[k A A A,k A A D,k A A K,k A A L,k A A S,k M G G,k J Q K,k J Q M,k E A J,k I S F,k G J M,k G J O,k L F M,k L L G,k E R F]), ([P J K M,P Q R T,P L M O,P G I S,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k B Q L,k B K E,k A E A,k L J G,k B L K,k F R M,k G O E,k I D O,k I J D,k L K S,k B Q J,k B Q A,k I R G,k J I O,k J R A,k I J I,k M J J,k M R B,k A B E,k D F Q,k D F T,k A B G,k G M A,k D K S,k M R D,k J I M,k L A B,k D G E,k M R E,k G D O,k F T S,k A J S,k D I T,k E A J,k J Q F,k F K R,k D T D,k G T J,k G T K,k J Q S,k L F M,k L L G,k E E E,k L J L,k E R F,k L G G,k J I F,k G T L]),
  ([P F J K,N F G I,P K M Q,N O R T,N E L Q,P E G I,N A B D,P D F J,P Q R T,N L S T,N Q S T,N D E G,N D E I,P E F J],[k A A B,k A A D,k A A O,k A A Q,k A A S,k A A T,k M G G,k J E M,k J E Q,k K D B,k G L T,k D L L,k E L K,k B S J,k K D J,k I B L,k F B S,k L J O,k L K F,k E L M,k B R E,k E M I,k G T F,k E L S,k I O S,k L F R,k K D G,k E Q S,k B T A,k J J E,k G F I]), ([N F G I,P E G I,N J K M,P K M Q,N O R T,N E L Q,N A B D,P D F J,P Q R T,N L S T,N Q S T,N D E G,N D E I,P E F J],[k A A A,k A A B,k A A O,k A A T,k M R G,k B Q G,k E Q A,k B Q F,k I K J,k L J O,k E L L,k G T B]),
  ([N F J K,N D E G,P G J K,N G I L,N I L Q,N O Q R,N J K M],[k A A B,k A A L,k A A O,k A A T,k E Q A,k B I O,k L J O,k E Q Q,k G T T,k L A I,k D T G]), ([P E G I,N E L Q,P K M Q,P D F J,N D E I,P G J K,N I L Q,N O Q R,N J K M,P D F G,N O R T,N A B D,P Q R T,N L S T,N Q S T,P E F J,P G I S],[k A A A,k A A B,k A A O,k A A S,k A A T,k A J B,k B Q G,k M R I,k B Q F,k G L F,k G L D,k M R J,k G L T,k J E Q,k L J O,k K D K,k E S A]),
  ([N E G I,N M Q R,P Q R T,N K L Q,N J K M,P E J K,P E F J,N G L M,P G L S],[k A A B,k A A D,k A A K,k A A O,k A A T,k D T D,k E I R,k G A E,k F T J,k I K F,k J O G,k J Q B,k E A M,k E Q A,k E Q O,k L J F,k L J O,k J S L,k K F G,k L F A,k F T M]), ([N F J K,P E G I,P D F G,P G J K,N D E G,N I L Q,N O Q R,N J K M],[k A A A,k A A E,k A A O,k A A S,k A A T,k E Q A,k M R J,k B F G,k I K J,k L J O,k G L F,k E O D,k E L L,k G T B]),
  ([N M Q R,N I L Q,N D E I,P G J K,P D F J,N J K M,P D F G,N A B D,P Q R T,P G I S,P L M O,P E L S,P E J K],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A S,k A A T,k F B J,k L F L,k G A E,k B L K,k B S Q,k D E L,k I J D,k A I I,k M R L,k A J B,k M R M,k G L T,k J F L,k G A R,k G A S,k L K E,k L S J,k M R K]), ([P L S T,P D F J,N J K M,P E L S],[k A A A,k A A B,k A A K,k A A O,k A A T,k I J L,k G A S,k L J O,k J F L,k E Q A])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N A B D,P E J K,P G J K,P Q R T,P G I S,P L M O,P E I L,N B D F],[k A A B,k A A G,k A A K,k A A O,k A A S,k A A T,k D F Q,k D F S,k M R F,k B B D,k B L K,k F T S,k L K S,k B B B,k M I J,k I D F,k M R Q,k L L G,k M R O,k B B A,k I D A,k B A S,k L J F,k G A R,k E Q A,k J F L]), ([P I L Q,P E G I,P Q R T,N K M O,P A B D,P G I S,N B D F,P G J K,P L Q S,N E L M,P E I L,P D F I],[k A A B,k A A K,k A A Q,k A A S,k M G G,k G T J,k B B A,k K G T,k G L R,k B M D,k B S O,k E E F,k E L O,k F F M,k K J K,k B M B,k F G I,k D M M,k G L G,k J F J,k J M A,k E M I,k F F R,k J G T,k K J B,k D O I,k L B I]),
  ([P E L Q,N G L Q,P F J M,N Q S T,P K M Q,P G L S,P D F G,N K M O,P A B D,P D K L,P Q R T,P L Q R],[k A A K,k F O Q,k K J F,k I Q M,k F F R,k D Q B,k J M B,k J M Q,k K K Q,k F D G]), ([P D F G,P E G L,N K M O,P K M Q,N D E L,P F J M,N Q S T,P G L S,P D K L,P Q R T,P A B D,N I L Q,N G I K,P E G I,P G K L],[k A A G,k A A Q,k A A S,k J F J,k E M I,k L A J,k F O B,k G L F,k E L M,k L G E,k I A Q,k M R T,k J J L,k K D J,k D Q B,k I Q G]),
  ([P E G I,N K M O,P K M Q,P Q R T,P A B D,P D F L,P D F I,P G J K,N B D F,P F J M,N Q S T,P D K L,P G I S,P L Q S,N E L M,P E I L],[k A A A,k A A B,k A A K,k A A Q,k A A S,k A S S,k M R S,k B M D,k B Q G,k B B D,k B L K,k B M B,k B Q F,k B B B,k F F M,k J F K,k J F O,k E O E,k G T D,k M S A,k A E R,k D M M,k D O G,k K J K,k K K E,k K K J,k F L S,k J M D,k L G E,k J G R,k F F R,k A D D,k K J F,k D K I,k J J L]), ([N K M O,N Q S T,P F J M,P K M Q,P E I L,P E F I,P A B D,P G J K,P D K L,P G I S],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A S,k A A T,k D B L,k A R A,k M K Q,k M O J,k M R A,k B Q G,k G Q I,k G S J,k I D O,k L K S,k B A F,k D M R,k D O B,k B B I,k M S B,k F F I,k D T D,k E A Q,k F E T,k K F B,k K F F,k K F J,k K L G,k F D G]),
  ([N L S T,P D J K,P G I S,P E J K,P E I L,P G J M,P F J M,P E F I,P G J K,P D K L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k A A T,k M K Q,k M O M,k M R A,k B B J,k B M D,k B Q G,k G Q I,k L J G,k B B D,k B L K,k I G K,k L K S,k L L F,k M R F,k M R R,k B B I,k B M B,k B Q F,k D M R,k B B B,k B Q A,k G O A,k L S J,k D F I,k F F I,k F F M,k M J J,k F D E,k J F K,k L L G,k F B J,k M S D,k I D K,k I I T,k I K J,k L J F,k L J O,k K J Q,k I D A,k J M L,k K F G,k D M M,k F F R,k F E T,k G L L,k J G J,k K J F,k D T D,k D L O,k E M R,k G T B,k J J J,k E E D,k E L L,k F G I,k F O R,k D O L,k L A L]), ([P L S T,P A B D,N B D F,P G I S,P G J K,P E I L,P D F I],[k A A B,k A A D,k A A K,k A A S,k M G G,k B S S,k G L S,k K I K,k B S R,k K J K,k F F A,k D M M,k D T D,k G L I,k G T K,k E L O]),
  ([P F J K,N F G M,P E J K,P E I L,P E F I,P G J K,P G I S],[k A A A,k A A B,k A A K,k A A S,k A A T,k A R A,k M K Q,k M O M,k M R A,k B I G,k G Q I,k B B D,k G S K,k M R F,k M R R,k B I F,k D M R,k B B B,k D O B,k M S F,k F F M,k A M G,k J F L,k A F A,k D M T,k D O R,k B E J,k M S E]), ([P D F G,P E G I,P G J K,P E I L,P E J K,P E F I,P G I S],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k A A T,k M K Q,k M O M,k M R A,k G Q I,k F T D,k B B D,k B L K,k I D O,k L K S,k M R F,k M R R,k D M R,k B B B,k M I J,k I D F,k M S F,k F F M,k L L G,k J G M,k D E L,k M S G,k E Q A,k M R M,k L J F,k I D A]),
  ([N D F G,P E J K,P G I S,P E I L,P E F I,P G J K],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k A A T,k A R A,k M K Q,k M O M,k M R A,k B M D,k G Q I,k E B D,k L J G,k B B D,k B L K,k G S K,k I D O,k I J D,k L K S,k A E R,k D F Q,k D M M,k D M O,k M R F,k B M B,k D M R,k A O O,k B B B,k B Q A,k D O B,k D O J,k I E I,k K J K,k B E D,k M S F,k F F M,k M I I,k A O A,k L J O,k F L S,k L S J,k J F L,k L L G,k D J M,k F B J,k M S B]), ([P E J K,P G J K,P E F I,P E I L,P G I S],[k A A A,k A A B,k A A K,k A A O,k A A S,k A A T,k M K Q,k M O M,k M R A,k M S J,k G Q I,k B B D,k B L K,k I D O,k I J D,k L K S,k A E A,k M R F,k M R R,k M S I,k D M R,k B B B,k M I J,k I D F,k M S F,k F F M,k L L G,k J G M,k M R L,k M S G,k D Q G]),
  ([N E J K,N D E I],[k A A A,k A A L,k B A B,k E A J,k J E S,k A J S]), ([P E I L,P E F I,P G I S],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A S,k A A T,k M K Q,k M O M,k M R A,k B Q G,k L J G,k B B D,k B L K,k F T S,k L K S,k M R F,k B Q F,k B B B,k B Q A,k M S L,k I J I,k M J J,k M S K,k B M G,k E M A,k E T B,k I K J,k L J F,k L J O,k D T T,k I A R,k I D I,k F O E,k D T R,k J E J,k L L G,k I K F,k D F Q,k E T O,k F F M,k I O I,k D O R,k D O T,k J M L,k J J K,k F F R,k K J F]),
  ([N G J K,P E J L,N B D F,P Q R T,P G I S,N K L Q,N E I L,N D E J,N J K M],[k A A B,k A A I,k A A K,k A A O,k A A T,k M G G,k D M G,k E A I,k E J F,k E T B,k B B I,k E A D,k E K A,k A T L,k I D K,k L J F,k L J O,k A T A,k F O L,k G A K,k I D I,k K G F,k A D L,k L L G,k F F E,k G A D,k D E K,k D F Q,k L I S,k J G J,k L A L,k E M R,k D L D,k J T E]), ([N A B D,N O Q R,N K L Q,P G I S,P D F G,P Q R T,N J K M,N E I L,P E J K,N M Q R,N G L M,N B D F],[k A A B,k A A I,k A A K,k A A S,k A A T,k D F S,k B B J,k E A D,k G A E,k B L K,k A I I,k M S O,k J O L,k M R L,k E Q A,k A T G,k F T D,k L J F,k A T F,k M R M,k G A D,k L I S])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N L S T,P E J K,P L Q S,N E I L,P G I S,P E F G,P D F G,P Q R T,N J K M,N G L M,N B D F],[k A A B,k A A I,k A A K,k A A O,k A A T,k M G G,k B B J,k I D F,k E A D,k E K D,k E K A,k B B I,k L L I,k L L G,k F B J,k M S Q,k F F E,k F F I,k I M M,k K F L,k K G F,k E L O,k L J O,k F Q Q,k E A Q,k J T K]), ([P E J K,N B D F,P G I S,N J K M,P L Q S,N E I L,P Q R T,N G L M,N F I L],[k A A B,k A A I,k A A K,k A A O,k A A S,k A A T,k M G G,k B B J,k I D F,k D Q S,k E A D,k A E A,k G A E,k A E F,k M S O,k K J K,k D M M,k D Q D,k M S R,k B S S,k G F A,k I D I,k B S R,k L J O,k G L I,k E Q A,k E L O,k J G D,k F Q R,k D F S,k I M M]),
  ([P E F I,P G I S],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A S,k A A T,k M G G,k M K Q,k M O M,k M R A,k M S M,k B Q G,k I G Q,k I J D,k L K S,k A E A,k M R F,k D Q R,k E K A,k B Q F,k I J I,k D Q J,k A E F,k A R D,k M S S,k E A I,k E K I,k I S F,k I K J,k L J F,k L J O,k F R B,k G E L,k G J K,k I J L,k I O Q,k E I T,k E L L,k L L G,k D F Q,k F T D,k D E K,k G L F,k G L I,k J I G,k L I S,k E M R,k L A L,k J T E,k D T O]), ([P D F G,N E J K,P F J K,P D E F,N G L M,P G L S,P B D F,N D F I],[k A A B,k A A K,k A A O,k A A T,k G B G,k E G J,k K J O,k F R R,k E K I,k K R A,k L J O]),
  ([P K M O,P D E J,N E F I],[k A A A,k A A B,k A A K,k A A O,k A A T,k B Q G,k I K J,k L J O,k B Q F,k E G O,k I F F,k G I L,k I S D]), ([N E J K,P L M O,P G I S,N E F J,P D E F,P B D F],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k M S L,k M S T,k B K E,k B B O,k E A J,k E I B,k B L K,k G K Q,k I G Q,k I J D,k L K S,k F T S,k E G R,k B B M,k M T B,k J D L,k A R B,k E K A,k E K B,k G B L,k B T M,k E K I,k M T A,k E K O,k J E B,k K K D,k E B D,k I L D,k I S D,k A G D,k F I R,k G I S,k G I T,k I M S,k E K F,k L F M,k D E D,k D J F,k G J I,k J D M,k E L A,k E L B,k L L G,k F A R,k J R Q,k D I S,k F T D,k F T G,k E J B,k E J G,k G I I,k I E K,k D I B]),
  ([N E J O,P D J O,N D E J],[k A K J,k A K K]), ([N Q R T,P E J O,N E I L,P F I L,N O Q R],[k A A B,k A A G,k A A L,k A A O,k A A T,k M G G,k F D I,k B B O,k E J T,k J T J,k L K S,k I G D,k I D F,k F E A]),
  ([P K L S,P F G I,N E F I,N E I L,P L M Q,N K M O,P E J K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A T,k M G G,k A R B,k B B J,k G L A,k I D I,k I F F,k J O A,k K E O,k K G F,k L G K,k E A D,k E J T,k J Q M,k B B I,k D S G,k F F E,k I G Q,k L K S,k E F L,k E T B,k F B F,k G A K,k F T A,k G F E,k G M K,k I E I,k L B S,k I L D,k E A Q,k D G M,k D G E,k M O T,k M T E,k E E S,k M T F,k J O R,k L L G,k F B J,k J R M,k J T K,k K T Q,k I E E,k E E F,k E J B,k G D R,k F T D,k L B I,k D T J]), ([P I L Q,P Q R T,P D E F,P L Q S,N F L M,N E F L,N K M O,P G K L,P D E I,N D G J,N E G J,N G L M,P F I L,P F G I],[k A A K,k A A Q,k A A S,k M G G,k B G Q,k F Q G,k G I S,k I G E,k I E E,k B S O,k B G O,k I M K,k E E F,k E J B,k D G E,k I R M,k G D R,k D I R,k D T K,k I M A,k F J B,k J A I,k E E S,k J O R,k D T J,k L B I,k L B O,k K T Q,k K E I,k F K L]),
  ([P E G I,P Q R T,N K M O,N E I L,N I L Q,P G I S],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k D Q T,k E A E,k E K F,k J T D,k A T G,k M S T,k B Q G,k J O O,k F T D,k L J G,k B L K,k E J T,k E K A,k A I T,k B L F,k A T F,k A F O,k A I E,k A O Q,k A R B,k E G R,k B Q F,k A Q L,k B Q A,k I G Q,k A M Q,k D T M,k F F E,k A E A,k B A I,k B R B,k A M O,k A T A,k M T D,k A Q R,k E J R,k B K O,k A O G,k G A E,k J O T,k M T G,k E I F,k E T B,k F B F,k A O L,k B O J,k J O D,k I L D,k L A L,k A J E,k D I R,k D B T,k D T O,k D G E,k L A K,k J T E,k D T J,k B Q E,k J O R,k E E S,k A M T,k J A I,k G E I,k G J I,k L L G,k F A G,k G J D,k I F O,k J S A,k I T D,k E A Q,k F I R,k I Q B]), ([P Q R T,P F G I,N E I L,N K M O,P G I S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k M S T,k B Q G,k J O O,k D Q S,k E A D,k B T M,k E J T,k E K A,k A R B,k E G R,k B Q F,k A Q L,k A F O,k A I E,k I G Q,k I J D,k L K S,k B D L,k B A I,k B R B,k A E A,k B K O,k M T D,k G A E,k J O T,k M T G,k E A M,k E T B,k B O J,k J O D,k A J E,k M T I,k E K F,k E K G,k J T I,k M T J,k I F A,k A S Q,k A S T,k E J B,k E J J,k G I I,k I E F,k D E G,k L L G,k F D G,k F B J,k I E Q,k J S O,k I T B,k E A Q]),
  ([N E G I,N D J O,P D J K,P F I L,P A D E,P F G I,N G I K],[k A A I,k A A K,k A A O,k A A Q,k A A S,k D T E,k E J A,k E J D,k I F Q,k F O R,k G I I,k I L O,k I L J,k D G M,k F I R,k I T E]), ([P F G I,N K M O,P G I S,N E I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A T,k M G G,k M S T,k M T K,k B Q G,k J O O,k D Q S,k E A D,k E J T,k A R B,k E G R,k B Q F,k A Q L,k A F O,k A I E,k I G Q,k I J D,k L K S,k B A I,k A E A,k I J I,k E J R,k M T D,k F E A,k K K A,k G A E,k J O T,k I G D,k E F L,k E T B,k F B F,k J O D,k I L D,k F D I,k M T F,k D J D,k M T E,k M T L,k F K M,k D T G,k D T K,k L A I,k A T A]),
  ([N K M O,N E I L,P G I S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k M S T,k M T M,k B Q G,k J O O,k D Q S,k E A D,k B T M,k E J T,k E K A,k A R B,k E G R,k E G D,k E L O,k B Q F,k A Q L,k A F O,k A I E,k I J D,k L K S,k A Q J,k B A I,k E I B,k A E A,k F E I,k F R R,k F R S,k A Q R,k E J R,k K J O,k G B L,k M T D,k K Q T,k K T A,k E I F,k K J M,k E F L,k F B F,k G A E,k L S J,k E B S,k I L D,k E A M,k I I A,k J T I,k F D G,k K R D,k F B J,k L L G,k M T F,k D J D,k M T E,k I L L,k D G M,k F J E,k I T I]), ([N O Q R,N I K Q,N F I J,N E F L,N A B D,N D E G,N D I K,N B F I,N G I L,N I L Q,N Q R T],[k A A B,k A A K,k A A L,k A A O,k A A T,k M G G,k F A R,k F D I,k I S D,k E S F,k J K Q,k L A I,k E A J,k I G Q,k D G I,k D T G,k J O T,k I S E,k J O D,k E E L])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N M O Q,N F S T,P F I L,N E I L,P K O Q,N D E M,N J M O],[k A A A,k A A B,k A A E,k A A O,k A A T,k E B B,k F D E,k F D K,k K D O,k L K T,k K T L,k I J J,k L K B]), ([N Q R T,P F I K,N F I J,N E F L,N A B D,N D E G,N D I K,N B F I,N G I L,N I L Q,N O Q R,N J K Q],[k A A G,k M T Q,k F B R,k I F R]),
  ([N E I L,P G I S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k M G G,k M S T,k M T O,k B Q G,k D Q S,k E A D,k B T E,k E J T,k A R B,k E G R,k B T O,k G O D,k I D K,k I G L,k I K J,k L J O,k M T B,k B Q F,k A E F,k A I E,k I J D,k L K S,k E G O,k I F F,k E A I,k E A L,k B A I,k B F O,k G E L,k I J I,k F Q E,k G I L,k I F Q,k K Q R,k E G L,k F O L,k K E O,k B B I,k E J S,k L J F,k I M K,k D I E,k E F I,k F R R,k I K F,k F T A,k G A K,k I G D,k F I S,k E G D,k D L J,k K T J,k A K M,k D J E,k J T G,k I D T,k J T I,k M T R,k E I T,k I L A,k F K M,k D T K,k A T A,k L A L,k M T S,k D T O,k L K O,k J T E,k E T O,k E F E,k J G L,k J D A,k D G E]), ([P E I K,N E F L,N D E I,N A B D,P E G M,P Q R T,P L Q R,P L M Q,N G I K,N F L M],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A T,k M S L,k D S T,k J O S,k J O E,k E R T,k G A E,k B K K,k E S A,k D I T,k D T R,k L J O,k I K F,k G G G,k I B G,k K E J,k E A M,k L L G,k F K L,k E S R,k K T T,k J R O,k J R R,k J R S,k E F E,k E T O,k J B S,k J G G,k D G E]),
  ([N E F L,N B F I,N A B D,N D E I,P E G M,P Q R T,P L Q R,P L M Q,N G I K,N F L M,P E G K],[k A A O,k A A Q,k A A T,k M S L,k O A A,k J O R,k J O T,k D T T,k E A A,k I K J,k I F Q,k E E S,k E T B,k I T D,k J E R,k D G E]), ([P E F L,N A B D,N E F I,P D G I,P B D F,P L M Q,P Q R T,N G I K,N F L M,P L Q R],[k A A A,k A A B,k A A K,k A A O,k A A S,k A A T,k A R B,k G S S,k B B D,k F T S,k K D S,k B B B,k A J A,k B G R,k A O M,k F S O,k D I L,k D S G,k D S I,k I F F,k K K D,k L J O,k E S A,k E T B,k K O M,k F B J,k L L G,k F L M,k G F T,k J F O,k I R J,k D G E]),
  ([N K M O,N E F L,P L M Q,P Q R T,P F I L,N A B D,N D E I,N G I L,N I L Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k M S L,k E E I,k E S O,k B Q G,k J O E,k E S F,k G A E,k A I R,k B Q F,k G K Q,k I G Q,k A J T,k B K G,k J O T,k D G J,k E S A,k F B F,k J D R,k I L D,k L A L,k A K B,k D B T,k D T O,k E A Q,k L A K,k D T J,k J O R,k O A B,k A G D,k G I T,k G J I,k L L G,k J S A,k F A G]), ([N A B D,N I L Q,N D E I,P Q R T,P L M Q,N G I L,N E F I],[k A A A,k A A B,k A A O,k A A T,k M G G,k M S L,k E E I,k E S O,k A I B,k E G T,k B Q G,k E S F,k A I R,k D F R,k B Q F,k I G Q,k B K G,k O A D,k O A E,k I K J,k L J O,k D T T,k I D I,k O A A,k L L G,k D T O,k D E K,k L A L]),
  ([N E F L,N B D G,P G M S,P Q R T,N G I L,P G L S,P L Q R,P E I L,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k A A T,k L M A,k M G G,k M J J,k A T B,k B Q G,k F F B,k B B D,k L L E,k E S F,k B A F,k M S L,k B B B,k I G Q,k B B I,k F F M,k D S T,k J O T,k F F I,k F E M,k F E O,k K E M,k K E O,k K F A,k K I I,k L B F,k L J O,k L L G,k D O L,k E A Q,k F B J,k J J J,k K E S,k B Q E]), ([N I L Q,P Q R T,N G I L,P G I S],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k E E I,k E J E,k E L R,k E S O,k B L J,k M S T,k M T T,k B Q G,k L J G,k E S F,k E S G,k A T G,k B E A,k A O M,k F T S,k B Q F,k B Q A,k I D O,k A T T,k B F F,k O A F,k B K G,k F F M,k F G I,k O A G,k A I M,k G S R,k D S D,k D S G,k D S I,k I E R,k I F F,k I F Q,k D O I,k L J O,k J G T,k E S A,k J I A,k K O M,k D O O,k F A G,k I M D,k L L G,k F M S]),
  ([P A B D,N D I K,N E F I,P F L Q,P L Q S,N F L M,P E F S],[k A A K,k A A O,k A A Q,k F E M,k D S I,k D S T,k I F Q,k F M R,k D O O,k I M D]), ([P E F L,N D E L,N K M O,N A B D,N F L M,N E F I,P D G I,P L Q S,P F L Q],[k A A A,k A A B,k A I M,k G F S,k D S G,k I R J,k K K D,k D G E,k E T B,k J F O]),
  ([P Q R T,N G I L,P G I S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k M S T,k M T T,k O A I,k B Q G,k D M F,k E E G,k E S F,k F T S,k B B A,k I D A,k J R L,k B Q F,k I D O,k I G Q,k L K S,k M S L,k B A S,k B G O,k B K G,k B S O,k F O J,k G G L,k I J I,k K E L,k G A R,k A D J,k L J F,k D J G,k E S A,k J I A,k O A J,k O A K,k D S T,k J O S,k J O T,k F K L,k E T B,k K T Q,k J E R,k D G E,k G D R,k I S S,k L B I,k E E S,k D L B,k J O R]), ([N K M O,N E F L,N I L Q,N D E G,N Q R T,N G I L,N J K M],[k A A B,k A A G,k M G G,k E T B,k F B F,k E S F,k J O D,k I L D,k D T G,k F D I,k L A I]),
  ([P G J K,N F S T,P F I L,N G I L,N J M O,N D K M,P K L S,N A B D,N Q R T,N E F L,N D E G,N D I K,P F I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A O,k A A Q,k A A T,k M G G,k B M D,k I E I,k I F F,k L B S,k E F F,k B L D,k E L Q,k E S M,k I F Q,k E S F,k B M B,k M O T,k M T T,k G I L,k B D J,k D E F,k B K L,k E F I,k I G Q,k L K S,k A O B,k I E O,k D T J,k I E M,k J O R,k F E A,k E E S,k I D A,k L A F,k M T S,k I L A,k E F D,k F D E,k L B F,k L K B,k K T L]), ([N E F L,N A B D,N Q R T,N G I L,N E F I,N D E I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A T,k M G G,k A I B,k M S L,k B Q G,k J O E,k E A D,k E E G,k E G S,k E S F,k G A E,k B Q F,k D I T,k D T R,k A I R,k I G Q,k L K S,k A J T,k I K F,k D S T,k J O T,k I D F,k D G J,k F E A,k I D A,k O A M,k G O D,k I I T,k I K J,k L J O,k D T T,k E B R,k G E L,k I F F,k K E O,k G I L,k F K L,k O A O,k B M E,k E T L,k E T M,k I L A,k L K L,k M T Q,k I B M])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P B D G,N B E I,P D G I,N G J O,P E F L,P G J K,N E F I],[k A A B,k A A S,k A R B,k I R J,k G E A,k K D S,k D J T,k B G R,k I L T,k F G T]), ([N A B D,N G I L,N E F I,N Q R T,N D E I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k A I B,k M S L,k O A Q,k B Q G,k E A D,k E E G,k E J D,k E S F,k D F R,k B Q F,k K D S,k A O M,k G K Q,k G S K,k L K S,k B K G,k B G R,k I D F,k F S O,k F E A,k D S B,k D S G,k D S I,k D S J,k G S R,k I F F,k K K D,k I F Q,k K O J,k L J O,k E A A,k E S D,k F B R,k E S A,k E T B,k L J R,k B F S,k J D T,k F A R,k F D I,k J D Q,k K O G,k O A R,k D G E,k D G I,k J E L,k J K B,k G S I]),
  ([N D E F,N G I L,N B D G,N Q R T,N D E L,N E F I],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A T,k M G G,k D S G,k D S J,k B K T,k E S F,k B D G,k I F E,k I F F,k I G F,k I G Q,k F E A,k L J O,k E S Q,k D S T,k K K D,k I L D,k G S R,k E T B,k F D I,k J F O,k K O G,k D O G]), ([N G I L,P G I S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A S,k A A T,k M G G,k M S T,k M T T,k O A L,k E E G,k E J D,k E S F,k B B D,k F T S,k F T D,k I G Q,k L K S,k B B B,k M S L,k O A S,k I J I,k F F M,k F G I,k F E A,k O A T,k I D A,k A I M,k F E M,k J O T,k K E O,k O A M,k L J O]),
  ([P K M O,N D E I,P L M Q,P G I L,N E F I,P E K L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M S L,k A I B,k M T B,k B Q G,k E A D,k L F E,k G O D,k I D K,k I G L,k I I T,k I K J,k L J O,k B Q F,k K D S,k D A Q,k B I T,k D T T,k E B R,k G A K,k G M O,k I A R,k I F F,k K E O,k B G R,k L K S,k I B L,k K Q R,k A K M,k D J E,k D T R,k D S G,k I B F,k I K F,k F E M,k F K D,k F K I,k L J F,k D G J,k E G D,k G E L,k I D T,k E E D,k E I T,k G D O,k M G R,k D G G,k D G I,k B M E,k A J Q,k E T L,k E T M,k O A A,k I L A,k L K L,k F A R,k I B M,k J K Q]), ([P A B D,P D E F,P G I L],[k A A D,k A A K,k A A S,k F E I,k F E M,k E G D,k K E A,k F O R,k D T D,k I L O]),
  ([P F G I,N F L M,P I J O,P J O Q,P D J K,P F I L,P A D E,N E G I,P F K M,N D E J,N Q R T,N E G L,P E J M,P L Q R],[k A A G,k A A I,k A A L,k A A S,k B D L,k E J D,k E A J,k A Q I,k I F A,k I E F,k E I L,k J O T,k J S L,k J S M,k D E D,k F D F,k M T E,k F B M,k I G M,k M T L,k L F G,k I E A]), ([N F L M,N E F S,P D J K,N J K M,N E F L,P G I L,P F I L,P F K M,N D E I,N Q R T,N E G L,P E J M,P M O Q,P M O T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A S,k A A T,k D S T,k E I I,k M S L,k A T D,k J O E,k D E Q,k O B D,k I L D,k L L A,k G A E,k E I S,k D I T,k D E O,k F D I,k O B E,k E G D,k A Q K,k I L L,k K R E,k K R J,k F J E,k J R T,k E A O,k M T E,k L F Q,k D G M,k J O S,k I T I,k E A A,k I I A]),
  ([N E F S,P D J K,P L M Q,N Q R T,N J K M,N E F L,P G I L,P F I L,P F K M,N D E I,P E J M,P M O Q,P M O T,P G L S],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A S,k A A T,k M G G,k M S L,k J O E,k K E A,k D E Q,k D I T,k D T D,k D E O,k F K R,k O B F,k I G Q,k I G R,k E J M,k D F D,k D F B,k F B D,k I E T,k K R I,k J M T,k A Q K]), ([P F L M,P D E F,N K M O,P B D I,N J K M,N D G I,N Q R T,P L M Q,N F S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A T,k M G G,k F B G,k K T R,k B Q G,k I G Q,k D E O,k D F B,k B Q F,k B S E,k F B D,k F B L,k E E J,k G J G,k K R I,k J A J,k F R R,k E F G,k E G D,k B R L,k I E G,k B R K]),
  ([N E G I,P F G I,P I J O,N F L M,P D J K,P F I L,P A D E,P J O Q,P F K M,N D E J,N Q R T,P G L S,P E J M,P L Q R],[k A A D,k O B E,k D T D,k F K R]), ([P F G I,P J O Q,P D J K,P E I L,N Q R T,P M O T,P G I L,P G J K,N E F L,N F L M,P F I L,P F K M,P G L S,P E J M],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k D S T,k E I I,k J O D,k J O E,k F T S,k O B D,k L L A,k A K A,k D I T,k D T S,k A J E,k O B J,k D G E,k G G B,k J O Q,k M G R,k G D O,k D G S,k I B L,k E E J,k F I G,k L I D,k I S T,k G T Q,k D G M,k J K J]),
  ([N J K M,N E F L,N E F I,P G I L,P E I L,N Q R T,P G L S,P L M Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A S,k A A T,k A R E,k B Q G,k J O E,k F T S,k D E Q,k B A F,k A K A,k D I T,k D T R,k D T S,k D E O,k B B I,k A J T,k I K F,k A R R,k O B B,k E A M,k E F L,k E I F,k E T B,k F B F,k F B I,k J F E,k J O D,k O B G,k O B D,k A J E,k F K L,k D G J,k D G E,k G D O,k O B I,k E I I,k I L D,k L L A,k F D I,k O B K,k E G D,k F K D,k I L L,k K R E,k K R J,k F J E,k J R T,k E A O,k M T E,k L F Q,k D G M,k J O S,k I T I,k E A A,k I I A]), ([N E F L,N Q R T,N E F I,P L M Q,P G I L,P E I L,P G L S],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k A A T,k M G G,k O B L,k J O E,k F T S,k D E Q,k D I T,k M S L,k D E O,k J O T,k I G R,k D F D,k F E E,k D F B,k I F I,k K B A,k F B D,k D S G,k K S R,k F K K]),
  ([N I J O,P B D F,P K M S,P F I O,N K M Q,N D E F,P G J K,N Q R T,N A B D,N K L S,N L S T,P G I L,N J K Q],[k A A D,k A A G,k A A Q,k A A S,k F B R,k B K D,k E E B,k E R R,k L K E,k B K B,k F M D,k G D O,k B T S,k E S T,k D J T,k D G I,k L J R,k J E L,k B T B,k F A R,k G S I,k K M K,k J K B,k G D G]), ([P I J O,P M O Q,N Q R T,P F I J,N F L M,N F L Q],[k A A G,k K K M,k K O L,k I L D,k F D I])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N Q R T,P G I L,P L M Q,N E F I,P E I L,P G L S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A S,k A A T,k O B M,k B Q G,k B B D,k F T S,k K D S,k D E Q,k B A F,k B B B,k A I B,k B G R,k D E O,k B B I,k F S O,k O B B,k D S G,k D S K,k B T M,k B D G,k I F E,k I F F,k E R Q,k B D I,k F E A,k A K S,k I E F,k D D L,k G S R,k G S M,k K O J,k K O K,k K K D,k F D F,k E T B,k F B F,k I D Q,k L J Q,k O B Q,k B K D,k E E B,k E R R,k E R S,k B K B,k F M D,k B T S,k L J A,k D J T,k L J R,k J F O,k J F R,k F F M,k M Q G,k O B O]), ([N I J O,N F L M,P E L S,N E F I,P Q R T,P L M Q,N K M O,P G I L,N D E I],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k E G M,k A I B,k D T S,k B K D,k D M D,k E E B,k E L K,k I F E,k I F F,k K K D,k A S L,k J O E,k B K B,k F Q R,k A K Q,k F M D,k K S K,k L J J,k E T B,k L K E,k L K F,k L L G,k D J T,k F S O,k L S J,k E S T,k F B J,k J F O,k D S K,k J E L,k F F M,k G A R,k K Q G,k D F Q,k K D D,k K D I,k E D L,k F B S,k G D I]),
  ([P D G J,N D F K,P G J K,P G J O,N D E F],[k A A O,k A A Q,k J I S,k J E L,k G S G]), ([P J O Q,P B E L,N E F I,P E F L,N D E F,P D J O,P I J O],[k A A A,k A A B,k A A D,k A A O,k A A Q,k D S G,k J J G,k B D G,k I F E,k K O L,k B D I,k L J J,k A S E,k A O R,k G F S,k F I M,k D G Q]),
  ([N A B D,P K M Q,N K M O,P E G K,N E F I,N D E F,P I J O,N F L M,P G I L,N D F G],[k A A A,k A A B,k A A D,k A A L,k A A O,k A A Q,k A A S,k D S G,k D S I,k D S L,k D S T,k A G L,k D F Q,k B Q G,k E B D,k B T M,k I F E,k I F F,k I F I,k I F M,k K K K,k I F Q,k B G R,k D T D,k B Q F,k I E F,k L J J,k E T B,k G D F,k L K E,k L S J,k A I K,k E F R,k E T S,k E A Q,k O B T,k A M J,k D G E,k D G J,k G D O,k D J S,k E E E,k G T D,k E F G,k I T R,k O D A,k D A L,k F D G,k G I A,k G S D,k I A F,k I S O,k E E S,k F G T,k I Q A]), ([P M Q S,N D E F,P A B D,N K M O,P F K M,P K M Q,P E G K,P F I K],[k A A D,k F Q L,k G S D,k I A F,k I F O,k E E S,k E S A,k I Q J,k J E K,k D O E]),
  ([N D E F,N F L M,N E F I,N K M O,P E L S,P I J O,P G I L,P L M Q,P Q R T,P G L S,N D F I],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k D S T,k D I M,k D S G,k D S I,k B Q G,k B T M,k A S G,k B D G,k I F E,k I F F,k I F M,k K J J,k K K D,k K K G,k K K K,k K K M,k B Q F,k K K I,k B D I,k L J J,k A Q I,k B E B,k I D O,k B E I,k A K S,k A O R,k I E F,k F K R,k I E R,k I F B,k L K E,k L L G,k L S J,k D T J,k E T S,k F B J,k B O A,k O D B,k F F M,k O D D,k F D G,k K O F,k F M R,k O A J,k I L K,k J I A,k D O E,k E S A,k J F M]), ([P F L Q,P B G L,P A D E,P G I L,P D E F,P L Q S,P D E G,N E G L,P B F L],[k A A D,k A A G,k A A S,k F J B,k G J I,k I L J,k E J Q,k G I I,k F J J,k E G D,k I L L]),
  ([N I K M,P K M Q,P G L S,P F K M,N K M O,N E F L,P G I L,P D E F,P L Q S,P G K S,N D E I],[k A A A,k A A B,k A A D,k A A G,k A A K,k B R G,k E F G,k E O E,k E S A,k O B D,k M S L,k B Q G,k J O E,k B J S,k B J Q,k G A E,k B Q F,k D I T,k B M B,k A J T,k M G R,k D G J,k D T D,k J A J,k J A Q,k F K Q,k F K R,k E J J,k O D F,k E I M,k K O I,k G J T,k B D J,k K K S,k E G D,k A Q J]), ([P B F L,P I K O,P L Q S,P F I L,P F L Q],[k A A G,k A A O,k A A Q,k F J B,k G J I,k I F Q,k L G E,k D I F,k G I S]),
  ([P I L Q,P D E F,P F I L,P L Q S,P G I L],[k A A D,k A A K,k K Q T,k I E E,k F R R,k E G D]), ([N B F L,P F L Q,P Q R T,P G I L,P D E F,P L M Q,N I L Q,N D E I,N E F L,N F L M,N K M O,P E K L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A S,k A A T,k O B D,k M S L,k D R O,k B Q G,k J O E,k J A F,k B L L,k G A E,k J O T,k I J D,k B Q F,k D I T,k E A Q,k B L K,k A J T,k D G J,k J A J,k E F G,k J O S,k E A A,k L G E,k K R J,k K T T,k F K D,k F K L,k E G D,k E G J,k K E A,k I E F,k I F A,k D T D,k L L G,k F K R,k F B J,k J S O]),
  ([P F L Q,P D E F,N K M O,P G I L,P G L S,P G K S,N D E I,N F L M,P F I L,P Q R T,P L M Q,P E K L],[k A A G,k A A K,k A A O,k A A T,k M S L,k F S M,k A R R,k E I I,k E I K,k J O T,k E I F,k L K S,k O D J,k O D K,k G J I,k O D I,k D D M,k E A A,k F B J,k J O S,k O D G]), ([P K M Q,N E F L,N K M O,N D E I,N F L M,N F L Q,P G L S,P F K M,P G I L,P D E F,P G K S],[k E I O,k J S A,k O D G,k E A Q,k J O S,k A K E]),
  ([N F L M,P G I L,P E I L,P L M Q,P G L S,P G K S,N E F I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A S,k O B R,k B Q G,k E G S,k B B D,k F T S,k K D S,k B A F,k B Q F,k B B B,k A I B,k M S L,k B G R,k B B I,k B F O,k O B B,k O B S,k O D E,k F S J,k F S O,k O D L,k E I F,k J O E,k J O T,k O D M,k D I T,k F B J,k L L G,k I E F,k K T A,k E G D,k F K E]), ([N K M Q,N E F L,P G I L,P I J O,P Q R T,P L M Q,P F L M,P D E F,P G L S,P E J K],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k D A T,k B J G,k B L I,k J O E,k G A E,k L J L,k I G Q,k L J J,k M T T,k K R G,k E O I,k F T S,k F R R,k O D J,k D I T,k J M T,k I E S,k E J M,k F K R,k D T D,k K E A,k F K L,k K T R,k K T T,k L K G,k L G D,k L G E,k E T S,k M G R,k B M K])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P L Q S,P D E F,P G I L,P Q R T,P F L Q,P F L M,P F I L,N D E I,P K M Q,N K M O,P G L S,P G K S],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k O B D,k B J M,k G K T,k B G E,k O D J,k M S L,k B I T,k A E B,k L J K,k I G Q,k B J L,k J O E,k I G F,k L F M,k O D G,k G D K,k D E O,k F S S,k D I T,k E T B,k B R J,k K A R,k J F R,k B R I,k E A A,k D G E,k L F T,k G D O,k K R I,k E E J,k F K D,k K A L,k J M T,k D T D,k I E T,k F K R,k E J M]), ([P D E F,P G I L,P Q R T,P F L M,P F I L,N D E I,N K M O,P G L S,P G K S,P L M Q],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k M S L,k B J G,k G K S,k B I T,k J O E,k F S K,k D I T,k D T S,k A R K,k O D Q,k O D R,k L J J,k K A T,k K M S,k F K K,k F K B,k K S O,k E G D]),
  ([P I K M,P K M Q,N I K O,P D I L,P E Q S,N D G J,P G I L,P E G I],[k A A K,k A A S,k G T D,k E E E,k G D O,k D G E,k F F Q,k F G O,k J L K,k D O O]), ([P K M Q,N K M O,P E Q S,P G I L,N E F I,P L M Q,P F L M,N D E F],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A T,k M G G,k A I E,k D I M,k D S G,k D S I,k B Q G,k I G Q,k A I B,k B D G,k I F E,k I F I,k I F Q,k B Q F,k E F K,k B D I,k L J J,k E F L,k E T B,k A K S,k A O R,k J F E,k A G L,k A S D,k F M O,k G F Q,k K D E,k D T D,k A S B,k D G Q,k F L L,k F I K,k J F O,k J F Q,k O D T,k E F G,k E S A,k I T R,k J F M,k D G J,k D O E,k I L K]),
  ([P G I S],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k M G G,k M S T,k M T T,k O B A,k B Q G,k L J G,k B L K,k E G R,k B B D,k F T S,k B J S,k B A F,k B Q F,k B Q A,k B B B,k A I B,k B M B,k B B I,k M J J,k B O I,k O B B,k O B R,k O D O,k O D S,k D S G,k D S I,k B D G,k I F E,k I F Q,k B D I,k L J J,k A K S,k I E F,k B D D,k A G L,k L S J,k O E A,k D T D,k F E F,k G S L,k J F A,k J O B,k E E E]), ([N L Q R,P F G K,N D E F,N K M Q],[k A A A,k A A E,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k D A S,k B L L,k L J J,k E S F,k E S I,k E S O,k I G Q,k D D M,k F A G,k F B J,k K J R,k K K D,k G R A,k D S G]),
  ([P D F I,P E L S,P I K M,N I K O,P F I L,N D F G],[k A A K,k A A O,k A A S,k A A T,k M G G,k O E B,k A M A,k G B L,k B L L,k A L T,k D F Q,k E S F,k F F M,k F G O,k I D O,k D O O,k J I A]), ([N A B D,N I L Q,N D E I,N E F I],[k A A S,k M G G,k O E B,k B L L,k E S G,k O A S,k O A F]),
  ([P F I L,N D F G,N I K O,N K M Q,N D E F,P L Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k A A T,k M G G,k O E B,k B Q G,k I G D,k B G S,k B L L,k B Q F,k B G R,k E E F,k E S F,k E S G,k B K G,k F R M,k I D O,k I G Q,k E S B,k D S T,k A R D,k A S J,k F T S,k A S I,k E A A,k O E E,k I R D,k E B S,k J Q Q,k D S G,k O E F,k K K D,k F F M,k I M J,k F B J,k J I A,k O A T,k D O O,k L L G,k I M D,k F M S]), ([P A B D,P J K M,P I K M,N I K O],[k A A A,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k O E B,k B L L,k E S F,k F R M,k I D O,k I R G,k J R A,k I O Q,k E A J,k J Q M,k B B D,k F F B,k B B B,k E A A,k F F M,k I R D,k J I B,k I O I,k D O S]),
  ([N E F G,N I K O,N D E F,N K M Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k O E B,k A G R,k D I L,k D S B,k D S D,k D S F,k B Q G,k B L L,k A G O,k O E D,k B Q F,k E S F,k E S G,k I K E,k O E G,k B K G,k G K Q,k I D O,k B G J,k B G L,k K J K,k K J R,k E S B,k E S D,k B G A,k E T D,k F A G,k B Q I,k B R D,k B R F,k D B J,k D S S,k J E E,k J R A,k K J T,k O E I,k I K G,k B G T,k I L D,k E D G,k D F Q,k D T B,k I R T,k L T M,k J D T,k F A R,k E A A,k L L G,k F L D,k I J L,k J Q K,k J Q M,k E D L,k E A J,k I O A,k F J S,k J B D,k J B I,k J D J,k J E G,k K Q Q,k E E A,k D Q L,k K A A]), ([P J K M,N K L S,N E I L,P E F G,N K M O,P G O Q,N J M Q],[k A A A,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k E J T,k J Q M,k B L L,k L D F,k G K Q,k E A J,k L A B,k J E E,k J D L,k E J G,k K A E,k I S K,k D T J,k D T Q,k J Q L,k L B R,k E M I,k J O K]),
  ([P L S T,N E I L,N K M O,P D F K,P E F G,N D E F,N A B D,P G O Q,N J M Q,P B D I],[k A A A,k A A B,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k I J L,k G F A,k J Q I,k B L L,k L D F,k L D L,k O E K,k E J B,k E B L,k E Q A,k E T B,k B I G,k J G D,k J O L,k B M D,k B I F,k D F S,k D I O,k B M B,k J B I,k G B F,k F J S,k E M I,k I M G,k J Q L,k D T J]), ([P D E I,N A B D,N D E F,N K M Q,N I K O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k O E J,k B Q G,k A E G,k F T S,k B L L,k L D F,k L D L,k B Q F,k E J T,k E K A,k E K B,k J Q I,k J R E,k B A I,k E B L,k E M O,k B F B,k E J S,k D B K,k I L D,k D S S,k B Q I,k E M S,k J Q K,k B J D,k E D L,k E R F,k I K G,k L D M,k O E L,k D E D,k L L G,k E R I,k E R J,k E R O,k F D I,k I J S,k K L A,k D S Q,k J O L,k E Q A,k G K D,k J Q M,k L A B,k J T S,k E M B,k M Q J,k I S L,k D G B]),
  ([P J K M,N B E I,N A B D,P E F G,N D E I],[k A A A,k A A L,k A A O,k A A S,k A A T,k M G G,k O E B,k B L L,k E S F,k L A B,k I D O,k E J G,k E M B,k J R A,k A O T,k J E J,k J Q R,k D F Q,k E D G,k I R T]), ([P B D F,P E L S,P M Q R,P G K L,N O Q R,N K M O,P D F I,N B E I,N I L Q,P E F G,N A B D,N F G J,P F J K],[k A A B,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k G B R,k G B L,k B L L,k L D F,k A L D,k E O I,k E O J,k E L O,k D G E,k I D O,k I R L,k D J J,k E B E,k E B G,k I L S,k L A I,k J Q O,k F D I,k E E S,k L L G,k I T Q,k F I O])
]
private def rs26 : List (List Lit × List Cid) := [
  ([N A B D,N I K O,N K M Q,N D E F],[k A A A,k A A B,k A A G,k A A O,k A A S,k A A T,k M G G,k O E B,k O E J,k O E M,k B Q G,k B L L,k E A A,k E A B,k B Q F,k E J B,k E L O,k E S F,k E S G,k E S I,k E S J,k B B D,k B K G,k A O M,k G K Q,k I D O,k B B B,k E S B,k E S D,k B R F,k J D T,k J Q Q,k D B J,k O E O,k E B S,k I L D,k B T R,k E Q A,k E T B,k F B J,k B M D,k G O M,k D D M,k B M B,k I D A,k O E Q,k D F S,k D G B,k M R Q,k D E D,k L L G,k F B M,k E R O,k F B R,k F D I,k I B M,k L A I,k J K O,k D L M,k G E O,k I L R]), ([N E I L,P E F G,N K M O,P G K L,P E G K],[k M G G,k J O K,k J Q L,k E M I]),
  ([N I K O,N D E F,N K M Q],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k O E J,k O E R,k B Q G,k B L L,k L D F,k B Q F,k E E F,k E J B,k E S F,k B K G,k A O M,k F E Q,k F R M,k I D O,k E S B,k D T J,k B R F,k J Q Q,k O E I,k E B S,k E T B,k B M D,k G O M,k B M B,k O E S,k B B D,k F F B,k B B B,k E A A,k F F M,k I R D,k I M I,k I M J,k D M M,k D O I,k J F J,k J G T,k E M I]), ([N B D F,P E I L,P A B D,P M Q R,N O Q R,N K M O,P G K L,N D F J,N F G J],[k A A G,k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k D O A,k D M M,k B B D,k B L L,k L D F,k L D M,k B B B,k E E F,k E S F,k E S G,k F F M,k I D O,k J F J,k J G M,k E M I,k K L A,k J G T,k F D I,k D O I,k L L G,k I M J,k F O K]),
  ([P E F G,P A B D,P E F I,P M Q R,N O Q R,N K M O,N E I K,P F J K,P G J K],[k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k M G G,k O E B,k J M S,k B M D,k B L L,k L D F,k B M B,k E J B,k E L O,k E S G,k E S I,k F E Q,k D D M,k D T J,k O E S,k F F B,k I D A,k J E Q,k O F A,k F F S,k E B E,k L A I,k F D I,k L L G,k F O K,k G R D,k I M I,k E D A]), ([P A B D,N O Q R,N E I K,P G J K,P M Q R,P E F I,N D E F,N K M O,P F J K],[k A A B,k A A G,k A A K,k A A S,k M G G,k O E B,k E J R,k O F B,k B L L,k I K K,k D S B,k D S D,k E S G,k K J K,k O E D,k A R F,k F M I,k G R D,k K F M,k G S R,k I L K,k L L G,k F F E,k F D I,k J E R,k K O G,k D O G]),
  ([P F G J,P E I L,N F I K,N E I K,N A B D,N K M O,N I L Q,N J K M,P M Q S,P E F I],[k A A B,k A A G,k A A K,k A A S,k M G G,k O E B,k E T B,k F B F,k A R A,k F T S,k B L L,k G L J,k K J K,k A K E,k J E R,k E S F,k E S G,k D F Q,k G F M,k G R D,k A K D,k G S J,k I L D,k G B L,k M O I,k A L R,k E D L]), ([N G J O,P E I L,N D F J,P B D F,P G J K,N F G J],[k A A B,k A A K,k A A S,k M G G,k O E B,k B E M,k E B E,k F T S,k B L L,k K D T,k B E K,k E L O,k A J B,k D J O,k I R L,k D T G,k F I G,k G G D,k I L I]),
  ([P E I L,P M Q R,N K M O,N D E F,N F I K,N E I K,N J K M,P M Q S],[k A A B,k A A G,k A A K,k A A S,k M G G,k O E B,k D S I,k E Q A,k E T B,k F B F,k B B D,k F T S,k B L L,k B M D,k B B B,k J E Q,k E S F,k E S G,k E S I,k B M B,k I L D,k D D M,k O F D,k I D A,k D F S,k O F E,k D S B,k O F F,k L A I,k F D I,k L L G,k G G M,k G R D,k O E Q,k E D A]), ([N J K M,N D E F,N K M Q],[k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k B T R,k E F M,k E Q B,k E T D,k F B J,k F B K,k O E T,k B L L,k B T Q,k J F E,k L B S,k L D M,k I B L,k I F Q,k E S F,k E S G,k L J O,k D S I,k F B F,k O F G,k I L D,k A R D,k D Q R,k J O L,k D B T,k O F D,k K J K,k A E F,k D S Q,k D S B,k J Q I,k J R E,k K L A,k K L B,k E M S,k F D I,k D S S,k L L G,k J Q K,k O E L,k E D L]),
  ([P E F G,N K L S,P J K M,N E I L,N K M O,N O Q R,N J M Q],[k A A I,k O E K,k J R E,k E M S]), ([P L S T,N J M Q,N D E F,N O Q R,N A B D,N B I J,P J K M,N E I L,N K M O],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A S,k M G G,k F E D,k I J L,k D Q S,k F B O,k E K A,k J Q M,k O F J,k A E F,k D A D,k E A J,k A G R,k D I L,k G F A,k A I G,k A G O,k I O A,k J I J,k D F Q,k F J S,k K M F,k K M G,k J B D,k J E G,k D S S,k D T B,k E E A,k J Q K,k J D J,k K A A,k E D L,k D Q L,k J B I,k K Q Q]),
  ([N E I L,N D E F,N K M Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k O E T,k O F I,k E J T,k E K A,k B L L,k L D F,k L D L,k F R F,k G K I,k B Q L,k B T O,k J Q M,k G K Q,k L A B,k A D R,k A G G,k D R A,k E A J,k E K K,k E J G,k E M B,k A E I,k A I J,k I O Q,k I K L,k I S K,k J D S,k J Q J,k J R F,k D T J,k B I M,k J Q L,k D S S,k F A G,k J Q K,k I K G,k B J D,k O F K,k L L G,k E R J,k E R O,k F A R,k I J S,k K M E,k J L A,k D S F,k D G B,k J Q I,k I S L,k E B L]), ([N A B D,P M Q R,N E I J,N O Q R,P E I L,P J K M,P D F I,P E F G],[k A A A,k A A E,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k O E B,k I J M,k F T S,k B L L,k D A S,k M S L,k O E O,k E S F,k E S G,k L A B,k G G M,k G K Q,k E M B,k L L G,k J E A,k J E J,k D F Q,k G B L,k M L A]),
  ([P E F G,P E I L,N E I J,N O Q R,P J K M,N A I J,N F I J,N K M Q],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k D A S,k L F F,k B B D,k F T S,k B L L,k L D F,k B B B,k A K A,k M S L,k E S F,k E S G,k L A B,k A J T,k F R M,k I D O,k I G Q,k B M I,k E J G,k E M B,k I R E,k A O T,k J E J,k J Q R,k E B G,k E D G,k J Q O,k A L M,k F A G,k O F M,k F F M,k I O M,k J I B,k D O B,k D O S,k M Q G,k I O I,k L L G,k F O K]), ([P A B D,P Q R T,P E I L,N K M Q,N E I J,P J K M,N A I J],[k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k B B D,k B L L,k L D F,k B B B,k E S F,k E S G,k L A B,k F F M,k I D O,k E E M,k J I B,k I O R,k D O S,k D O I,k I O I,k J G T,k F O K,k F A G,k L L G])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P Q R T,P E I L,P J K M,P I K O,P E F I,N K M Q],[k A A A,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k D A S,k F R F,k I B L,k F T S,k B L L,k L D F,k L J J,k A D R,k B A D,k E S F,k E S G,k L A B,k O F Q,k I D O,k E E M,k E M B,k M K S,k J E J,k D F Q,k E B G,k G B L,k K J R,k K J T,k F A G,k E D G,k L L G,k I R T,k G G M]), ([N A B D,P E F I,P K O T,N O Q R,N Q R T,P I K O,P F I L,N B D G,N D F G],[k A A S,k D G I,k D F Q,k M K R,k G B L]),
  ([N D E F,N K M Q],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k O E T,k O F I,k O F L,k D A S,k B L L,k F R F,k I B L,k I F Q,k B B D,k F T S,k E S F,k L A B,k A D R,k B A D,k B F I,k D S I,k B B B,k M S L,k I D O,k E E M,k E M B,k E T E,k E T F,k O F R,k B B L,k J E J,k I K L,k F E A,k F E E,k F A R,k O F O,k I D A,k I D J,k D S F,k K L F,k K M E,k F M I,k G F M,k D G Q,k F I G,k I S A,k O F S,k F F M,k J G Q,k J I B,k E D G,k D O S,k J Q R,k I O E]), ([P A B D,N Q R T,N K M O,P D E F],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A T,k M G G,k O B D,k F E J,k F E K,k F E L,k E J B,k E S F,k E G R,k E I B,k F E Q,k F R M,k I G Q,k L K S,k I G I,k F E A,k I G D,k O A M,k I R F,k J O T,k I O O,k E A J]),
  ([P J K M,N Q R T,N K M Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k O E B,k O F T,k D A S,k L F F,k B L L,k F E A,k O G A,k E S F,k L A B,k G K Q,k I G Q,k E J G,k E T E,k J E E,k K K D,k D B J,k I S J,k I S K,k I L D,k E I B,k F A R,k J E B,k K J T,k B G S,k F S A,k I G D,k B G R,k O A S,k F S O,k F T S,k J O T,k J T F,k E A J,k D I S,k I S D,k I M S,k F I R]), ([P F I L,N D E J,N K M O,N Q R T,N J K M,P D E F],[k A A B,k A A G,k A A K,k A A S,k M G G,k O E B,k E T B,k F B F,k F B I,k O G A,k A E B,k F S A,k B G S,k B L L,k K Q O,k G B L,k B G R,k E J B,k E S F,k O A S,k A K S,k F S O,k I L D,k L L A,k F T S,k F D I,k I G D,k M T F,k L A I,k O A M,k D J D,k E B E,k I R M,k G I J,k F I R,k I L J]),
  ([N Q R T,N K M Q],[k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k O F T,k O G B,k B L L,k L D F,k A E B,k E K J,k E T D,k E L O,k E S F,k G A E,k B M D,k L B S,k F R O,k B M B,k L J O,k E G G,k F B F,k O G D,k G B F,k I L D,k K J K,k K J R,k F D I,k E B E,k L A S]), ([N F I L,P L S T,P D E F,N K M O,N D F J,N E F J,P G J K],[k A A B,k A A I,k A A K,k A A O,k A A Q,k A A S,k M G G,k O E B,k B M D,k K J K,k E G S,k B L L,k L D F,k B M B,k A L D,k A Q A,k F E J,k E L O,k D G E,k F R O,k E G G,k K J R,k E E S,k E J J,k J B K,k F T I,k F J S,k D I R,k I M F]),
  ([N A B D,P L S T,P F L S,P G K L,P D G K,N B F I,P A D E,N D G J,P Q R T,N E F I,N I L Q],[k D G E,k O E F,k J A I,k I M A,k F J D]), ([N J K M,N K M Q],[k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k E K J,k E Q B,k E T D,k F B J,k O F I,k O G E,k B L L,k L D F,k G A E,k B M D,k L B S,k A E B,k F S G,k E J B,k E S F,k E S G,k E S I,k A I F,k B M B,k L J O,k I G Q,k L L G,k D D M,k O G F,k B G S,k F Q I,k F S A,k G I T,k I G D,k K T G,k B G R,k I R M,k F S Q,k G D L,k D T J,k J O D,k J F R,k J O R,k D I R,k E E S,k O G G,k F E O,k I M K,k K I J,k E A B]),
  ([N K M Q],[k A A A,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k O F T,k O G E,k O G I,k B L L,k L D F,k E S F,k E S G,k L A B,k G K Q,k I G Q,k E J G,k J E E,k K K D,k I S J,k I S K,k E I B,k D T J,k K J T,k B G S,k B G R,k F S O,k J O R,k J O T,k F A G,k E A J,k L L G,k I S D,k G I T]), ([P J K M,P F I L],[k A A A,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k O E B,k O G J,k B L L,k I F I,k L F M,k E S F,k B G Q,k I G Q,k L K S,k B G O,k G I S,k G R A,k I S D,k D K O,k E A J,k F M R,k J O T]),
  ([N G J K,N E F L,P Q R T,P D E F,N E F I,N J K M],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A S,k A A T,k M G G,k O E B,k B M G,k E T B,k E G S,k L F E,k A E B,k B L L,k L J O,k M T B,k D A Q,k G B L,k E S G,k I F F,k I J L,k E A I,k L K S,k E B O,k L L G,k F O L,k K E O,k I D F,k I K F,k E T O,k F T A,k L J F,k D L J,k K T T,k J R S]), ([P B D G,P A B F,P I K M,P G K L,P D G K,N B F I],[k A A O,k A A Q,k O G J,k G E B,k J A I,k I T D,k L J J,k K O M,k F J B]),
  ([P A B D,N Q S T,P D E F,P F I L,P Q R T],[k A A B,k A A K,k A A O,k A A S,k A A T,k M G G,k O E B,k O G J,k O B D,k O G K,k A E B,k F E J,k F E L,k F E M,k B G S,k K Q O,k B K T,k E J B,k E S F,k O G L,k B G R,k B K R,k F E Q,k I G Q,k L K S,k B M D,k J O D,k L B S,k F G F,k D T K,k B M B,k D T F,k L J O,k J F R,k A T Q,k F F I,k E A Q,k K E S,k F D G,k L A G,k K E L,k M T I,k E A B]), ([N B F I,P B D G,P G K L,N K M O,N E F L,N E G J],[k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k B L L,k L D F,k B K F,k E J B,k E S F,k E S A,k I R M,k I G Q,k D I R,k D T J,k J O S,k J O R,k E E S,k I T D,k O G M,k I F Q,k I M A,k E A A])
]
private def rs28 : List (List Lit × List Cid) := [
  ([N Q S T,P D E F,P F I L,P Q R T],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k O E B,k O G J,k O G K,k O G O,k B Q G,k A E B,k F S A,k B G S,k B L L,k B F K,k B Q F,k G B L,k B G R,k E S F,k B I F,k B K G,k F S O,k L K S,k F S J,k O G L,k B M D,k J O D,k L B S,k B M B,k L J O,k B T M,k E I F,k E K I,k E S A,k E J I,k G A E,k A J E,k D G E,k O G Q,k A G D,k F I R,k G I M,k G I S,k E B S,k L A G,k L A J,k O D I,k F D G,k E J J,k J S A,k G J D,k F T I,k E A Q,k D I R,k I Q B]), ([P D E F,P F I L,P Q R T],[k A A B,k A A K,k A A O,k A A S,k A A T,k M G G,k O E B,k O G K,k O G R,k A E B,k F S A,k B G S,k B L L,k B G R,k E S F,k F S O,k L K S,k O G L,k L S J,k B M D,k J O D,k L B S,k F Q I,k G D L,k G I T,k B M B,k L J O,k J F R,k O G Q,k D G E,k F E O,k I M K,k K I J,k E A B]),
  ([P Q S T,P I K M,N D E F,P F I L],[k A A B,k A A O,k A A S,k A A T,k M G G,k O E B,k O G J,k O G K,k I K J,k B L L,k E F L,k E S F,k J F E,k L K S,k G S T,k L S J,k K O M,k G R D,k D S I]), ([N E F I,N K M O,P E F S,N D E I,N D E F],[k A A A,k A A B,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k O G J,k D I M,k D S G,k D S I,k B Q G,k B L L,k I F E,k I F I,k I F Q,k B Q F,k E E F,k E S F,k L J J,k E F L,k E A A,k B K G,k I D O,k I G Q,k J F E,k E S A,k K D K,k K O M,k F L L,k J I A,k O A K,k O A J]),
  ([N K M O,N B D G,N B F I,P F I L,P Q R T],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k O G J,k O G K,k O G S,k B Q G,k B T M,k B G S,k B L L,k E F L,k E T B,k B Q F,k B G R,k E S F,k J F E,k B K G,k L K S,k A R D,k A S J,k E S A,k F T S,k A S I,k O G T,k O I A,k F M I,k G Q M,k G R A,k A G B,k D R J,k I T F,k E S O,k D R M,k I B L,k D R T,k J E R,k L A G,k D G E,k F D G,k F F M,k G S D,k I Q F,k D Q B,k J J L,k J M Q,k K J F,k F F R]), ([P K M O,N B F I,N D E F],[k A A A,k A A B,k A A O,k A A T,k B Q G,k I K J,k L J O,k B Q F,k D R I,k I F F,k G Q L,k D S G]),
  ([N B F I,P F I L,P Q R T],[k A A A,k A A B,k A A K,k A A O,k A A S,k A A T,k M G G,k O E B,k O G J,k O G K,k O G S,k B Q G,k B G S,k B L L,k O I D,k B Q F,k B G R,k E S F,k E F L,k O I B,k B K G,k L K S,k J F E,k E S A,k A R D,k A S J,k F T S,k O I A,k G Q M,k G R A,k I T D,k L A J,k E E S]), ([P B D G,P I K M,N J K M,N F I K,N I L Q,P E F I,N Q S T,P E I L,N B E F],[k A A B,k A A G,k A A K,k A A O,k A A S,k A A T,k M G G,k O E B,k O G J,k B Q K,k F T S,k I K J,k B L L,k I K F,k E T B,k D R Q,k E S O,k L A J,k B M D,k G E A,k A F D,k E E S,k E M I,k B M B,k E E O,k G E M,k I S M,k F G K,k I T Q,k L A G,k A K B,k G I F,k F D G,k E A Q,k K D D,k K D K,k G I A,k E D L,k I S S,k J E O,k O F E,k F I G,k D J J,k I O T]),
  ([P D G J,P I K M,N D E I,P G J K],[k A A B,k A A K,k A A O,k A A Q,k O G J,k J E R,k G M J,k J F O,k K D K,k L J J,k G A R]), ([P I K M,N F I K,P F I L,P Q R T],[k A A A,k A A K,k A A O,k A A S,k A A T,k M G G,k O E B,k O G J,k O G K,k O G S,k O I E,k B F I,k I K J,k B L L,k D S I,k O G T,k A G D,k F I R,k D B L,k E T B,k E S F,k A R F,k G F M,k K G Q,k G J E,k L K S,k A R D,k G I S,k F T S,k E S O,k O I F,k O I G,k D G E,k D O F,k A B B,k F F M,k L A G,k D J L,k D J R,k F D G,k J M D,k A L T,k G K G,k F F R,k F G O,k K J F,k A F J,k J J L,k D Q B]),
  ([N F I K,P F I L,P Q R T],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k O G K,k O G S,k O I E,k O I I,k B F I,k B L L,k L D F,k D S I,k G I T,k D L S,k E B R,k E O E,k B F J,k E S F,k E S G,k A R F,k K G Q,k A M A,k G B L,k J M D,k B O L,k L J O,k L K S,k L L G,k A R D,k A M B,k B T I,k I A R,k L B S,k F Q G,k F T S,k B T G,k B M E,k E M A,k E S O,k D T R,k E T O,k J E J,k I K F,k D F Q,k F F M,k F F R,k F G R,k K J F,k D O T,k J J K]), ([P F I L,P Q R T],[k A A A,k A A B,k A A O,k A A S,k A A T,k O E B,k O G J,k O I E,k O I J,k B Q G,k B L L,k G I M,k B Q F,k B K G,k G I L,k E S A,k L J O]),
  ([N D E I,N I K M,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k O E B,k D T T,k O I K,k B Q G,k E A D,k B S J,k E O I,k E O J,k B Q F,k B B D,k B L R,k L K S,k B F Q,k B B B,k B K I,k I B F,k E O E,k B T O,k L J F,k L J O,k I D A,k F O E,k G G G,k I A R,k I B G,k L B S,k D L E,k L L G,k B M E,k E M A,k I K F,k E T O,k J E J,k K L G,k E D J,k I R T,k D F Q,k F F M,k I O I,k D O R,k D O T,k J M L,k J J K,k F F R,k K J F]), ([P A B D,P K L S,P D E I],[k A A A,k A A B,k A A K,k A A L,k F R B,k F F E,k I O Q,k K G F,k E A J]),
  ([P D E F,P K L S,P E F I],[k A A A,k A A B,k A A K,k A A L,k G K A,k F S E,k I S J,k K R S,k E I B]), ([P E J K,N I K M,P Q R T],[k A A B,k A A K,k A A O,k A A S,k A A T,k M G G,k O E B,k O I K,k O I L,k B B J,k G A E,k B S J,k L D L,k E G R,k E O I,k E O J,k F T S,k B B I,k B L R,k L K S,k B A G,k B K I,k I D F,k E J R,k L J F,k L J O,k G A K,k G G Q,k I D I,k K G F,k L B S,k O I M,k O I O,k L L G,k G A D,k A T I,k B M E,k D E K,k L I S,k A J J,k E T O,k K L L,k D T O,k J T I,k D T B,k J T E,k J T A,k E M R,k E D T,k J G I,k J B T,k D F Q])
]
private def rs29 : List (List Lit × List Cid) := [
  ([N I K M,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A T,k M G G,k O E B,k O I K,k O I L,k O I Q,k B Q G,k L D L,k B G J,k E G R,k E O I,k E O J,k A E G,k B A B,k E A J,k B Q F,k B G G,k L K S,k E J R,k I J I,k B T O,k L J O,k L J F,k B T I,k G E L,k G K A,k I J L,k L B S,k O I M,k O I O,k I K E,k B T G,k L L G,k E J F,k D S T,k G A G,k D E K,k I S K,k A R L,k D T O,k K M B,k K A B,k D T B,k E M R,k J T T,k J I G,k J Q G,k E D T,k D F Q,k D I L,k J D F,k I O A,k F J M]), ([P D E I,P E F K,N K M O,P K L S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k O G J,k O I M,k B Q G,k B T I,k G K A,k I J L,k L G I,k G S G,k F T S,k L B S,k L D F,k B T G,k F T O,k B J B,k E J T,k J Q K,k E J G,k E T B,k A Q R,k L K S,k E D L,k I S K,k I J O,k J Q M,k O I O,k I J I,k L S J,k D T J,k E A J,k D T B,k E R M,k J Q L,k G A G,k E M I,k J T T,k I K E,k E R D,k F A E,k G D D,k G L L,k D F Q]),
  ([P K L S,N K M O,N F I L],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A T,k M G G,k O E B,k O G J,k I A R,k E G S,k E O I,k L B S,k O I O,k I D O,k L K S,k E M B,k E T B,k K J T,k L F M,k B I O,k E D G,k B I M,k D S S,k O I S,k D I T,k E A B,k J E J,k M S L,k F O J,k G G L,k K D M,k I R T,k F L L,k D F Q,k J I B,k I O I,k D O S]), ([P J K M,P E I L,P A B D],[k A A A,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k O G J,k O G K,k B B D,k I A S,k L F M,k E O I,k B B B,k I D O,k L K S,k F F M,k F O J,k J I B,k I O I,k D O S]),
  ([N A E I,N D E L,N K M O,P G K L,N F G J,P A B D,P D F I],[k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k I M I,k B L L,k L D F,k D M M,k E E F,k E S F,k J F J,k I M J,k I D O,k E M I,k D O I,k J G T]), ([N D E I,P A B D,N F I L,P I K M],[k A A B,k A A I,k A A K,k A A O,k A A S,k A A T,k M G G,k O E B,k O G J,k E A D,k E D B,k I K J,k E O I,k B L L,k B B D,k O J A,k L K S,k B B B,k E Q A,k E T B,k F F M,k B I G,k B M D,k K J K,k B I F,k B M B,k O J B,k F O F,k F O J,k K L J,k L A J,k E D L,k E M I,k F G E,k J E O,k D M M]),
  ([P J K M,P A B D,N E I Q],[k A A A,k A A K,k A A L,k O G J,k F R D,k K B S,k I O Q,k E A J]), ([P A B D,N F I L,P I K M],[k A A B,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k O J D,k E G S,k I K J,k B L L,k L D F,k F F B,k F F D,k F E J,k E J B,k O J E,k F E Q,k E T B,k D T J,k B M D,k K J K,k B M B,k D S B,k O E S]),
  ([P F G K,N E G J,N K M O,N F I L,P F K L,P G K L,P B D G,N F G J,N E I L],[k A A I,k A A K,k A A O,k A A T,k M G G,k O G J,k J O K,k E G S,k E J T,k K J R,k D S B,k L K S,k E E S,k E J J,k F S J,k J B K,k F T I,k E I F,k D I R,k K L J,k I M F,k F J R]), ([N E I L,N D E J,N F I L,N A B D,N K M O,P F J K,P G J K],[k A A B,k A A K,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k O G J,k B I G,k B M D,k J O L,k J O M,k K J K,k E J T,k B L L,k L D F,k B I F,k B M B,k A I I,k A J E,k L K S,k E J B,k E L O,k D F S,k D G E,k O J G,k B F D,k E G G,k E M I,k B F B,k F R O,k O E S,k L A J,k D I O,k D S S,k D T J,k J Q K,k I M G,k E D L,k F J R,k J B I]),
  ([N F G K,P F J K,N A B D,P E I L,P B D I,N K M O],[k A A B,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k O G J,k E M I,k B L L,k L D F,k E L O,k E S F,k L A J,k E B G,k L K S,k G E S,k G G L,k J G D,k I R L,k D F S]), ([P I L Q,P B E L,P D F I,N F G J,P G K L,P F G K,P E I L,P B D I],[k A A K,k A A O,k A A S,k A A T,k M G G,k O E B,k B B A,k B L L,k B A S,k E S F,k L K S,k F I M,k G A R,k G G L,k J F J,k I L S,k D J J]),
  ([N J K M,P I K M,N F I L],[k A A B,k A A G,k A A I,k A A K,k A A O,k A A S,k A A T,k M G G,k O E B,k O G J,k O J F,k E D B,k E G S,k I K J,k K J S,k B L L,k E K I,k E Q A,k E T B,k E E F,k G A E,k B M D,k K J K,k O J I,k B M B,k F T S,k A G S,k O I G,k D S B,k A M I,k D G E,k D G J,k O J J,k G F L,k G O T,k E E S,k I T Q,k O J K,k E O L,k E O M,k O I F,k G I F,k D E G,k K D K,k G G M,k I S S]), ([P E I L,N A B D,P D F J,N E I J,P F G J,P I L Q],[k A A K,k A A O,k A A S,k A A T,k M G G,k O E B,k F T R,k B L L,k J E J,k E S F,k D F Q,k L K S,k I R T,k G G L]),
  ([P G K L,P I L Q,P D F K,P D E J,N B I J,N D E F,N A B D,N K M O,N E I L,P E G K,N D I L],[k A A O,k A A T,k M G G,k O E S,k J G A,k E F K,k D I L,k D S E,k A G O,k L K S,k I O A,k B E S,k D F Q,k F J R,k J B I]), ([P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M G G,k O E B,k O G J,k O I K,k O I R,k B Q G,k B L L,k L D F,k L D L,k E O I,k B Q I,k I K J,k I K K,k O J F,k O J L,k L K S,k I K F,k G K B,k G M R,k I A S,k K J T,k L A B,k L F M,k I J I,k D G J,k B I O,k E D G,k E I B,k E J G,k E M B,k G E S,k B I M,k B I R,k I S J,k I S K,k O J M,k D S S,k D T B,k D T J,k D T O,k J Q M,k J Q K,k E A J,k E D L,k O J O,k F A E,k G K M,k I K E,k J B D,k J T T,k K A B,k E D T,k E M R,k J D I,k J I I,k D F Q])
]
private def rs30 : List (List Lit × List Cid) := [
  ([P I K M,N B I L,N E I L,N F I L],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A T,k M G G,k O G J,k O J Q,k O J L,k J B R,k D E Q,k I J Q,k K J T,k D E O,k D F B,k B I O,k E I B,k I J R,k B I M,k I S J,k E R G,k D S S,k J Q K]), ([N D F G,P F G K,P K L S,N D E F,N G J M,N D E M,N F J L,N E I L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A T,k M G G,k O E B,k O J Q,k B I G,k B Q G,k B T I,k E A D,k E J T,k L D L,k E Q E,k B F K,k B T G,k O I M,k L K S,k E B L,k O I T,k D F Q,k I J I,k J Q I,k F E A,k D I L,k D S F,k I K E,k K M A,k F A R,k I L A,k E B B,k M L L,k K G O,k F L I]),
  ([P D F G,N D J K,P K M O,N G J L,N A B D,N B I J],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A O,k A A T,k M G G,k O E B,k O J Q,k B M D,k B J S,k L F F,k L D L,k E M B,k E S F,k J I K,k I S L,k E M O,k D G B,k M Q B]), ([P D E J,N D E F,N G J M,N E I L,P K M O,N B I L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A T,k M G G,k O E B,k J B R,k B J T,k E A D,k L F F,k A E J,k J B D,k I G L,k I I T,k L J O,k J D G,k B K R,k J B L,k B I T,k L B S,k O I M,k D S T,k E J F,k A R L,k I S K,k D T K,k A T M,k O J T,k E B F,k O J S]),
  ([N D F G,P K L S,N I S T,N E I L,N G K M,N F I L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A T,k M G G,k O E B,k O J Q,k E B F,k O I T,k B T I,k E A D,k E G S,k E J T,k L B S,k B T G,k O I M,k O I O,k G K Q,k L K S,k B M E,k E T E,k D F Q,k I J I,k M L L,k M L F,k I L A]), ([P I L Q,N E I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k O E B,k O J Q,k B Q G,k E A D,k B T E,k D E Q,k B A O,k B S J,k E J T,k L D L,k B Q F,k D E O,k B L R,k D A A,k L K S,k B R A,k B S O,k I J I,k B L T,k F E A,k E T A,k F R K,k G K M,k I G D,k B R T,k A D S,k A G I,k E G R,k O J R,k B A J,k B K I,k B R M,k D M K,k I J R,k L J O,k B T I,k L B S,k O I M,k O I O,k B T G,k B M E,k E M A,k O K A,k E A I,k E A K,k K G F,k B B I,k G A D,k G A K,k O K B,k G L K,k J G J,k O J T,k D L R,k G F E,k I M Q]),
  ([P D F G,N A B D,N D I K,N I K M],[k A A A,k A A B,k A A L,k A A O,k A A T,k O E B,k E F G,k J I G,k L D L,k B T O,k L J O,k D L R,k B T I,k G K A,k L B S,k B T G,k E M A,k F Q A,k I M Q,k O J T,k G F E]), ([N D E F,N E I L],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A S,k A A T,k M G G,k O E B,k O G J,k O K D,k B Q G,k D Q S,k E A D,k E J T,k B L L,k L D L,k L F M,k B Q F,k A E F,k I G Q,k L A J,k B A I,k D S T,k A R D,k K L J,k O J L,k D S R,k E J R,k L J O,k G E L,k G K A,k L B S,k O I M,k B M E,k O K E,k E B F,k E B L,k O K B,k J Q G,k G A D,k D I L,k K F O,k K G F,k B I F,k E A I,k O J S,k I O A,k J D E,k F J M]),
  ([P K M O,N A B D,N E I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A S,k A A T,k O E B,k O J Q,k O K D,k O K F,k B Q G,k D Q S,k L F F,k I I T,k I K J,k L J O,k B L L,k B Q F,k A E F,k G K A,k I F F,k L B S,k O I O,k G E L,k B M E,k E J F,k A R B,k E G L,k E G O,k M T B,k I S K,k I K F,k G I L,k E A I,k E T L,k J T G,k I L A,k M T S]), ([N K M O,N J K M,P D E F],[k A A A,k A A B,k A A K,k A A S,k O E B,k O J Q,k E K I,k B Q G,k B L L,k G A E,k B Q F,k O G D,k B K G,k O J L,k E S A]),
  ([N E I L],[k A A A,k A A I,k A A O,k A A T,k O G J,k O K D,k O K F,k E A D,k L F M,k O K I,k L J O,k O K G,k O I M]), ([P D E F],[k A A B,k A A K,k A A O,k A A S,k A A T,k O E B,k O J Q,k O K J,k B L L,k F T S,k A I D,k M S L,k O A S,k F E M,k O G A,k K E O,k L J O]),
  ([P K M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A S,k A A T,k O E B,k O J Q,k O K J,k O K K,k B Q G,k L F F,k I I T,k I K J,k L J O,k F T S,k O I D,k B Q F,k I A R,k L B S,k D T T,k G I L,k D T R,k B M E,k E E L,k E M A,k F O E,k G G G,k E B R,k I K F,k J E J,k I S A,k E T L,k E T M,k I L A,k L K L,k F A R,k I B M,k K L D,k A L L,k D M Q,k A L K,k I M I,k D G I]), ([],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A S,k A A T,k M G G,k O E B,k O G J,k O J Q,k O K J,k O K L,k B Q G,k B L L,k F T S,k B T M,k B Q F,k E S F,k M S L,k B K G,k L K S,k E S A,k I D F,k I K K,k F E A,k F D F,k I D A,k L A G,k L F M,k E E O,k E T B,k O I G])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.node (.leaf rs7) (.leaf rs8)) (.node (.leaf rs9) (.leaf rs10))) (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.leaf rs14))))) (.node (.node (.node (.node (.leaf rs15) (.leaf rs16)) (.node (.leaf rs17) (.leaf rs18))) (.node (.node (.leaf rs19) (.leaf rs20)) (.node (.leaf rs21) (.leaf rs22)))) (.node (.node (.node (.leaf rs23) (.leaf rs24)) (.node (.leaf rs25) (.leaf rs26))) (.node (.node (.leaf rs27) (.leaf rs28)) (.node (.leaf rs29) (.leaf rs30)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have he12 : EvalCl fn [N K O R] := ⟨N K O R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 11 13 <;> first | rfl | exact absurd hv p12⟩
  have he13 : EvalCl fn [N I L S,N D F G] := by by_contra hne; exact p13 ⟨(by cases hv : fn 6 9 14 <;> first | rfl | exact absurd ⟨N I L S, by simp, hv⟩ hne), (by cases hv : fn 2 4 5 <;> first | rfl | exact absurd ⟨N D F G, by simp, hv⟩ hne)⟩
  have he14 : EvalCl fn [N I L S] := ⟨N I L S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 6 9 14 <;> first | rfl | exact absurd hv p14⟩
  have he15 : EvalCl fn [N M O R] := ⟨N M O R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 10 11 13 <;> first | rfl | exact absurd hv p15⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4.main
