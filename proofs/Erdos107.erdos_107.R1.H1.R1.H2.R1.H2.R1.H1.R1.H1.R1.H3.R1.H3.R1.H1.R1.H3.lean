import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3`

Verified kernel-checked V16 Trie-LRAT refutation (2465 original clauses, 552
learned clauses, 15085 unit-propagation hints, max 90 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [P O R S], [P R S T], [N J K M,N M Q R], [N J K M], [P M Q R]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D E, .m1T A B D E, .m2F A B D E, .m3F A B D E, .m3T A B D F, .m1F A B D I, .m1T A B D I, .m1F A B D J,
  .m3T A B D J, .m3T A B D L, .m2T A B E F, .m3F A B E F, .m3T A B E F, .m1F A B E G, .m1F A B E I, .m1T A B E I,
  .m3F A B E I, .m2T A B E J, .m3T A B E J, .m1F A B E L, .m1T A B E L, .m3F A B E L, .m3T A B E L, .m1T A B F I,
  .m1T A B F J, .m3T A B F J, .m1T A B F L, .m3F A B F L, .m3T A B F L, .m1F A B G I, .m1T A B G I, .m1T A B G J
]
private def sp1 : List (OrigSpec) := [
  .m3T A B G J, .m1F A B G L, .m3F A B G L, .m3T A B I J, .m3F A B I L, .m1F A B J L, .m3F A B J L, .m2F A D E F,
  .m3F A D E F, .m3T A D E F, .m3T A D E G, .m2F A D E I, .m3T A D E I, .m1F A D E J, .m1T A D E J, .m3T A D E J,
  .m2F A D E L, .m3F A D E L, .m2T A D E M, .m3T A D F G, .m3T A D F I, .m2F A D F J, .m3T A D F J, .m2F A D G I,
  .m1T A D G J, .m2F A D G J, .m3T A D G J, .m1T A D I J, .m3T A D I J, .m1F A D J M, .m1F A E F I, .m3F A E F I
]
private def sp2 : List (OrigSpec) := [
  .m3F A E F L, .m1F A E G I, .m1T A E G J, .m3T A E G J, .m3F A E G L, .m3T A E I J, .m2F A E I L, .m3F A E I L,
  .m3F A E J L, .m1F A E J M, .m1T A F G J, .m3T A F G J, .m2T A F I J, .m3T A F I J, .m3T A G I J, .m1F A G I L,
  .m3F A G I L, .m2F A G J L, .m3T A G L T, .m1F B D E F, .m2F B D E F, .m2T B D E F, .m3F B D E F, .m1F B D E G,
  .m3F B D E G, .m1F B D E I, .m2F B D E I, .m2T B D E I, .m3F B D E I, .m1F B D E J, .m3F B D E J, .m1F B D E L
]
private def sp3 : List (OrigSpec) := [
  .m2F B D E L, .m3F B D E L, .m1F B D E M, .m3F B D E M, .m1F B D F G, .m2F B D F G, .m3T B D F G, .m3T B D F I,
  .m1F B D F J, .m1T B D F J, .m2F B D F J, .m3F B D F J, .m3T B D F J, .m3T B D F K, .m1F B D G J, .m1T B D G J,
  .m3T B D G J, .m3T B D G K, .m1T B D I J, .m1F B D I L, .m2F B D I L, .m1F B D I M, .m2T B D J K, .m2F B D J L,
  .m1F B D J M, .m2F B D L M, .m3F B D L M, .m1F B E F I, .m2F B E F I, .m3F B E F I, .m3T B E F I, .m3F B E F J
]
private def sp4 : List (OrigSpec) := [
  .m2F B E F L, .m3F B E F L, .m3F B E F M, .m3F B E G M, .m3F B E G Q, .m3F B E I J, .m1F B E I L, .m2F B E I L,
  .m3F B E I L, .m3F B E I M, .m1F B E I Q, .m3F B E I Q, .m3F B E J L, .m1T B E L M, .m2F B E L M, .m2T B E L M,
  .m3F B E L M, .m3T B E L M, .m1T B E L Q, .m3F B E L Q, .m3F B F G I, .m3T B F G L, .m3F B F G M, .m3T B F G O,
  .m1F B F I L, .m2F B F I L, .m3F B F I L, .m1T B F I M, .m3F B F I M, .m1T B F L M, .m2F B F L M, .m2T B F L M
]
private def sp5 : List (OrigSpec) := [
  .m3F B F L M, .m3T B F L M, .m2T B F L O, .m1T B G I J, .m1F B G I L, .m2F B G I L, .m3F B G I L, .m3F B G I M,
  .m3F B G I O, .m2F B G J K, .m2T B G J K, .m2F B G L M, .m2T B G L M, .m3T B G L M, .m1T B I J L, .m2F B I J L,
  .m3F B I J L, .m2F B I J M, .m1T B I L M, .m2F B I L M, .m2T B I L M, .m3F B I L M, .m3T B I L M, .m3F B I L Q,
  .m3F B I M Q, .m3F B J K L, .m3T B J L M, .m3F B L M O, .m3F B L M Q, .m1F D E F G, .m1T D E F G, .m2F D E F G
]
private def sp6 : List (OrigSpec) := [
  .m2T D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I, .m2F D E F I, .m2T D E F I, .m3F D E F I, .m3T D E F I,
  .m1T D E F J, .m2T D E F J, .m3T D E F J, .m2T D E F K, .m1F D E F L, .m1T D E F L, .m2F D E F L, .m3F D E F L,
  .m3T D E F L, .m2T D E F O, .m3T D E F O, .m2F D E F Q, .m3F D E F Q, .m1F D E G I, .m1T D E G I, .m2F D E G I,
  .m3F D E G I, .m3T D E G I, .m1F D E G J, .m1T D E G J, .m2T D E G J, .m3F D E G J, .m3T D E G J, .m2T D E G K
]
private def sp7 : List (OrigSpec) := [
  .m1T D E G L, .m3F D E G L, .m2T D E G O, .m3T D E G O, .m1T D E I J, .m2T D E I J, .m3T D E I J, .m1T D E I K,
  .m1F D E I L, .m2F D E I L, .m2T D E I L, .m3F D E I L, .m3T D E I L, .m1T D E I M, .m1F D E I O, .m3F D E I O,
  .m3F D E I Q, .m2F D E J K, .m3T D E J K, .m1F D E J L, .m3F D E J L, .m3T D E J L, .m1F D E J M, .m1T D E J O,
  .m2T D E J O, .m1T D E K O, .m3F D E L M, .m3T D E L M, .m1F D E L Q, .m2F D E L Q, .m3F D E L Q, .m1F D F G I
]
private def sp8 : List (OrigSpec) := [
  .m1T D F G I, .m2F D F G I, .m3F D F G I, .m1T D F G J, .m2T D F G J, .m3F D F G J, .m3T D F G J, .m1T D F G K,
  .m3T D F G K, .m3F D F G L, .m2T D F G O, .m3T D F G O, .m1T D F I J, .m2F D F I J, .m3T D F I J, .m3F D F I L,
  .m3F D F I M, .m3F D F I Q, .m1T D F J K, .m2F D F J K, .m2T D F J K, .m3F D F J K, .m3T D F J K, .m2F D F J L,
  .m3F D F J L, .m1F D F J M, .m2F D F J M, .m1F D F J O, .m2T D F J O, .m1F D F J Q, .m3T D F K O, .m2F D F L M
]
private def sp9 : List (OrigSpec) := [
  .m1F D F L Q, .m1T D G I J, .m2T D G I J, .m3T D G I J, .m2F D G I L, .m1T D G I M, .m2F D G I M, .m2F D G J K,
  .m2T D G J K, .m3F D G J K, .m3T D G J K, .m3F D G J M, .m1T D G J O, .m2T D G J O, .m3F D G J O, .m1T D G K O,
  .m2F D I J K, .m3F D I J K, .m2T D I J O, .m3T D I J O, .m1T D I J Q, .m3F D I K M, .m1T D I L M, .m2F D I L M,
  .m3F D I L M, .m3T D I L M, .m2T D I L O, .m3T D I L O, .m1F D J K L, .m3F D J K M, .m2T D J K O, .m3T D J K O
]
private def sp10 : List (OrigSpec) := [
  .m2F D J L M, .m3T D J L M, .m2T D J L O, .m2T D J M O, .m2T D J O T, .m1T D K L M, .m3T D K L M, .m3T D L M O,
  .m3T D M Q R, .m1F E F G I, .m2F E F G I, .m1F E F G J, .m3F E F G J, .m1T E F G L, .m3F E F G L, .m2F E F G M,
  .m3T E F G M, .m1T E F I J, .m3F E F I J, .m3T E F I J, .m2F E F I K, .m3F E F I K, .m1F E F I L, .m1T E F I L,
  .m2F E F I L, .m2T E F I L, .m3F E F I L, .m1T E F I M, .m2F E F I M, .m2T E F I M, .m3T E F I M, .m2T E F J K
]
private def sp11 : List (OrigSpec) := [
  .m2T E F J L, .m2T E F J O, .m3F E F K L, .m2F E F L M, .m2T E F L M, .m3F E F L M, .m1F E F L Q, .m2T E G I J,
  .m3T E G I J, .m1F E G I L, .m2F E G I L, .m2T E G I L, .m3F E G I L, .m2T E G J K, .m3F E G J K, .m3F E G J L,
  .m1T E G L S, .m3F E G Q R, .m2F E I J K, .m3F E I J K, .m1T E I J L, .m2F E I J L, .m2T E I J M, .m2T E I J O,
  .m3T E I J O, .m3F E I K M, .m1F E I L M, .m1T E I L M, .m2F E I L M, .m2T E I L M, .m3F E I L M, .m3T E I L M
]
private def sp12 : List (OrigSpec) := [
  .m1F E I L O, .m2T E I L O, .m3T E I L O, .m2F E I L Q, .m2T E I L Q, .m3F E I L Q, .m2F E I L R, .m3F E I L R,
  .m2F E I L T, .m3F E I L T, .m2T E I M O, .m2F E I M Q, .m3F E I M Q, .m2F E I Q R, .m3F E I Q R, .m1F E I S T,
  .m3F E J K L, .m3F E J K M, .m2T E J K O, .m3T E J K O, .m3F E J K Q, .m1T E J L M, .m2F E J L M, .m2T E J M O,
  .m2F E J M Q, .m1T E K L M, .m3T E K L M, .m1F E L M Q, .m2F E L M Q, .m3F E L M Q, .m3F E L M R, .m2F E L Q R
]
private def sp13 : List (OrigSpec) := [
  .m3F E L Q R, .m3T E M Q R, .m2F E Q S T, .m3F E Q S T, .m1T F G I J, .m2T F G I J, .m3T F G I J, .m1T F G I K,
  .m1F F G I L, .m2F F G I L, .m3F F G I L, .m1T F G I M, .m3T F G I M, .m1T F G I R, .m1F F G J K, .m2T F G J K,
  .m3F F G J L, .m2F F G J M, .m2T F G J O, .m3T F G J O, .m1F F G K M, .m3F F G K M, .m1T F G K O, .m2T F G K O,
  .m1T F G L M, .m3T F G L M, .m2F F G L Q, .m3F F G M Q, .m3F F G Q R, .m2F F I J K, .m1T F I J L, .m2F F I J L
]
private def sp14 : List (OrigSpec) := [
  .m1F F I J M, .m2T F I J O, .m3T F I J O, .m3F F I K M, .m2T F I K O, .m3T F I K R, .m1F F I L M, .m2F F I L M,
  .m2T F I L M, .m3F F I L M, .m3T F I L M, .m2T F I L O, .m3T F I L O, .m2F F I L Q, .m3F F I L Q, .m1T F I L R,
  .m2F F I L T, .m3F F I L T, .m2T F I M O, .m3T F I M O, .m1F F I M Q, .m2F F I M Q, .m3F F I M Q, .m1T F I M R,
  .m3F F J K L, .m2T F J K O, .m3T F J K O, .m1T F J L M, .m2T F J L O, .m2T F J M O, .m2T F K L M, .m3T F K L M
]
private def sp15 : List (OrigSpec) := [
  .m3T F K M R, .m2T F L M O, .m3F F L M O, .m1F F L M Q, .m3F F L M Q, .m2T F L M R, .m3T F L M R, .m2F F L S T,
  .m3F F L S T, .m3T F M Q R, .m3T F O Q R, .m3F F Q R T, .m2F F Q S T, .m3F F Q S T, .m1T G I J K, .m1T G I J L,
  .m1T G I J M, .m3T G I J M, .m1T G I J O, .m2T G I J O, .m3T G I J O, .m1T G I J R, .m3F G I K L, .m3F G I K M,
  .m2T G I K O, .m1F G I L M, .m1T G I L M, .m2F G I L M, .m3F G I L M, .m3T G I L M, .m2T G I L O, .m3T G I L O
]
private def sp16 : List (OrigSpec) := [
  .m2F G I L Q, .m3F G I L Q, .m3T G I L R, .m2F G I L S, .m3F G I L S, .m2F G I L T, .m3F G I L T, .m2T G I M O,
  .m2F G I M Q, .m3F G I M Q, .m1T G I M R, .m2F G I Q S, .m3F G I Q S, .m1F G J K L, .m1F G J K M, .m2F G J K M,
  .m3F G J K M, .m2T G J K O, .m3T G J K O, .m3T G J K R, .m1T G J K T, .m1T G J L M, .m3T G J L M, .m1T G J L O,
  .m2T G J L O, .m2T G J M O, .m2T G J M Q, .m1T G J M R, .m3T G J M R, .m2T G J O T, .m1T G K L M, .m3T G K L M
]
private def sp17 : List (OrigSpec) := [
  .m3T G K L R, .m2T G K M O, .m1T G K M R, .m3T G K M R, .m3T G K M T, .m3T G K Q R, .m2T G L M O, .m3F G L M O,
  .m3F G L M R, .m2F G L Q R, .m2F G L S T, .m3F G L S T, .m2T G M Q R, .m3T G M Q R, .m1T G O Q R, .m3T G O Q R,
  .m2F G Q S T, .m3F G Q S T, .m3F I J K L, .m2F I J K M, .m3F I J K M, .m2F I J K R, .m3F I J K R, .m2F I J L M,
  .m2F I J L Q, .m1F I J M Q, .m2F I J M Q, .m3F I J M Q, .m2T I K L R, .m2T I K M O, .m2T I K M R, .m3F I K O R
]
private def sp18 : List (OrigSpec) := [
  .m2F I K Q R, .m1F I K R S, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1F I L M Q, .m2F I L M Q, .m2T I L M Q,
  .m3F I L M Q, .m1F I L M R, .m2F I L M R, .m2T I L M R, .m3F I L M R, .m3T I L M R, .m2F I L M S, .m1F I L M T,
  .m3F I L Q R, .m1F I L Q S, .m2F I L Q S, .m3F I L Q S, .m1F I L Q T, .m3F I L Q T, .m2F I L R S, .m3F I L R S,
  .m1F I L R T, .m1T I L R T, .m3F I L R T, .m3F I L S T, .m1F I M O R, .m2T I M Q R, .m3T I M Q R, .m2F I M Q S
]
private def sp19 : List (OrigSpec) := [
  .m3F I M Q S, .m2F I M R S, .m3F I M R S, .m3F I M R T, .m3T I O Q R, .m3F I Q R S, .m2F I Q R T, .m3F I Q R T,
  .m2F I Q S T, .m3F I Q S T, .m3T I R S T, .m1F J K L O, .m1F J K M O, .m3F J K M O, .m1F J K M Q, .m2F J K M Q,
  .m3F J K M Q, .m3T J K O Q, .m1F J K R S, .m2F J L M R, .m3F J L M R, .m3T J O Q R, .m3T J O R S, .m1T K L M Q,
  .m1T K L M R, .m2F K L M R, .m3T K L M R, .m2T K L Q T, .m2T K L R T, .m2T K M O Q, .m2T K M O T, .m3T K M O T
]
private def sp20 : List (OrigSpec) := [
  .m1T K M Q R, .m2T K M Q R, .m3T K M Q R, .m3T K M R T, .m3T K M S T, .m2T K R S T, .m1F L M O R, .m2T L M Q R,
  .m3T L M Q R, .m2F L M Q S, .m2F L M R T, .m1F L Q R S, .m3F L Q R S, .m3F L Q R T, .m2F L Q S T, .m2T L Q S T,
  .m3F L Q S T, .m1T M O Q R, .m1T M O Q S, .m3T M O Q S, .m2T M O R S, .m1F M O R T, .m2F M Q R S, .m2T M Q S T,
  .m3T M Q S T, .m2F O Q R S, .m3F O Q R S, .m2T O R S T, .m3T O R S T, .m1F Q R S T, .k5 A B D F G, .k5 A B D F I
]
private def sp21 : List (OrigSpec) := [
  .k5 A B D F J, .k5 A B D F K, .k5 A B D F L, .k5 A B D F M, .k5 A B D F O, .k5 A B D F Q, .k5 A B D G I, .k5 A B D G J,
  .k5 A B D G K, .k5 A B D G M, .k5 A B D G O, .k5 A B D I J, .k5 A B D I K, .k5 A B D J K, .k5 A B D J O, .k5 A B D K O,
  .k5 A B D L O, .k5 A B D M O, .k5 A B D O T, .k5 A B E F G, .k5 A B E F I, .k5 A B E F J, .k5 A B E F M, .k5 A B E F O,
  .k5 A B E G J, .k5 A B E G K, .k5 A B E I J, .k5 A B E I L, .k5 A B E J K, .k5 A B E J O, .k5 A B E L O, .k5 A B F G J
]
private def sp22 : List (OrigSpec) := [
  .k5 A B F G K, .k5 A B F G O, .k5 A B F I J, .k5 A B F J O, .k5 A B F K O, .k5 A B G I J, .k5 A B G J O, .k5 A B G K O,
  .k5 A B I J O, .k5 A B I L O, .k5 A B I M O, .k5 A B J K O, .k5 A B L M O, .k5 A B L M R, .k5 A B L M S, .k5 A D E F G,
  .k5 A D E F I, .k5 A D E F J, .k5 A D E F K, .k5 A D E F L, .k5 A D E F O, .k5 A D E G J, .k5 A D E G K, .k5 A D E G O,
  .k5 A D E I J, .k5 A D E I O, .k5 A D E J K, .k5 A D E J O, .k5 A D E K O, .k5 A D E L M, .k5 A D E L O, .k5 A D E M O
]
private def sp23 : List (OrigSpec) := [
  .k5 A D F G J, .k5 A D F G K, .k5 A D F G O, .k5 A D F I J, .k5 A D F J O, .k5 A D F K O, .k5 A D F L O, .k5 A D F M O,
  .k5 A D G I J, .k5 A D G J O, .k5 A D G K O, .k5 A D G O T, .k5 A D I M O, .k5 A D J K O, .k5 A E F G J, .k5 A E F G O,
  .k5 A E F I J, .k5 A E F J K, .k5 A E F J O, .k5 A E F K O, .k5 A E F M O, .k5 A E G I J, .k5 A E G J O, .k5 A E G K O,
  .k5 A E I L M, .k5 A E I L O, .k5 A E J K O, .k5 A E J O T, .k5 A E L M O, .k5 A F G I J, .k5 A F G J O, .k5 A F G K O
]
private def sp24 : List (OrigSpec) := [
  .k5 A F G L O, .k5 A F G M O, .k5 A F I L O, .k5 A F J K O, .k5 A G I J O, .k5 A G I L O, .k5 A G J K O, .k5 A G L M O,
  .k5 A J K Q R, .k5 A J M Q R, .k5 B D F G J, .k5 B D F G O, .k5 B D F I J, .k5 B D F J O, .k5 B D F K O, .k5 B D F L O,
  .k5 B D F M O, .k5 B D G I J, .k5 B D G J O, .k5 B D G K O, .k5 B D G L O, .k5 B D I J O, .k5 B D I L O, .k5 B D J K O,
  .k5 B E F G O, .k5 B E F I J, .k5 B E F K O, .k5 B E G I J, .k5 B E G J O, .k5 B E G L O, .k5 B E I L O, .k5 B E I M O
]
private def sp25 : List (OrigSpec) := [
  .k5 B E J K O, .k5 B E M Q R, .k5 B F G I J, .k5 B F G J O, .k5 B F G K O, .k5 B F G L O, .k5 B F G M O, .k5 B F I K O,
  .k5 B F J K O, .k5 B F L M O, .k5 B F M Q R, .k5 B G J K O, .k5 B I L M O, .k5 B I L M R, .k5 B I L M T, .k5 B I L O R,
  .k5 B I M Q R, .k5 B J K Q R, .k5 B J M Q R, .k5 B L M Q R, .k5 B L M R S, .k5 B L M R T, .k5 D E F G J, .k5 D E F G M,
  .k5 D E F G O, .k5 D E F I J, .k5 D E F I L, .k5 D E F I M, .k5 D E F J K, .k5 D E F J O, .k5 D E F K O, .k5 D E F L O
]
private def sp26 : List (OrigSpec) := [
  .k5 D E F M O, .k5 D E G I J, .k5 D E G I M, .k5 D E G J K, .k5 D E G J O, .k5 D E G K O, .k5 D E G L O, .k5 D E G M O,
  .k5 D E I J M, .k5 D E I J O, .k5 D E I J Q, .k5 D E I K O, .k5 D E I L M, .k5 D E I L O, .k5 D E I M O, .k5 D E I M R,
  .k5 D E I M S, .k5 D E J K O, .k5 D E J L O, .k5 D E J M O, .k5 D E J O T, .k5 D E L M O, .k5 D E M Q R, .k5 D F G I J,
  .k5 D F G J O, .k5 D F G K O, .k5 D F G L O, .k5 D F G M O, .k5 D F I J O, .k5 D F I K O, .k5 D F I L O, .k5 D F I M O
]
private def sp27 : List (OrigSpec) := [
  .k5 D F I M R, .k5 D F I Q R, .k5 D F J K O, .k5 D F J M O, .k5 D F J O T, .k5 D F K M O, .k5 D F L M O, .k5 D G I J O,
  .k5 D G I J T, .k5 D G I K O, .k5 D G I L M, .k5 D G I L O, .k5 D G I L R, .k5 D G I M O, .k5 D G I M S, .k5 D G J K O,
  .k5 D G L M O, .k5 D G M Q R, .k5 D G O R S, .k5 D I K S T, .k5 D I L M O, .k5 D I M Q R, .k5 D J K O Q, .k5 D J K O R,
  .k5 D J K O T, .k5 D J K Q R, .k5 D J K Q T, .k5 D J K R T, .k5 D J K S T, .k5 D J L M O, .k5 D J L M R, .k5 D J M O T
]
private def sp28 : List (OrigSpec) := [
  .k5 D J M Q R, .k5 D J O Q S, .k5 D J O S T, .k5 D K L M O, .k5 D K L Q S, .k5 D K M Q R, .k5 D K M R T, .k5 D K R S T,
  .k5 D L M Q R, .k5 D M R S T, .k5 D O R S T, .k5 E F G I J, .k5 E F G J O, .k5 E F G K O, .k5 E F G L O, .k5 E F I J O,
  .k5 E F I K O, .k5 E F I K R, .k5 E F I L M, .k5 E F I L O, .k5 E F I L Q, .k5 E F I L R, .k5 E F I M O, .k5 E F I Q T,
  .k5 E F J K O, .k5 E F J L O, .k5 E F J M O, .k5 E F L M O, .k5 E F L M R, .k5 E F M Q R, .k5 E G I J O, .k5 E G I K O
]
private def sp29 : List (OrigSpec) := [
  .k5 E G I L M, .k5 E G I L O, .k5 E G I M O, .k5 E G I Q R, .k5 E G J K O, .k5 E G J L O, .k5 E G L M O, .k5 E G L S T,
  .k5 E I L M O, .k5 E I L M R, .k5 E I M Q R, .k5 E J K O T, .k5 E J L M O, .k5 E J L M R, .k5 E J M O T, .k5 E J M Q R,
  .k5 E K L M R, .k5 E K M Q R, .k5 E L M Q R, .k5 E L M S T, .k5 E M R S T, .k5 E O R S T, .k5 F G I J M, .k5 F G I J O,
  .k5 F G I K O, .k5 F G I K R, .k5 F G I K S, .k5 F G I L M, .k5 F G I L O, .k5 F G I L Q, .k5 F G I L R, .k5 F G I M O
]
private def sp30 : List (OrigSpec) := [
  .k5 F G J K O, .k5 F G J L O, .k5 F G J O T, .k5 F G K M O, .k5 F G K R T, .k5 F G L M O, .k5 F G M Q R, .k5 F G O R S,
  .k5 F G R S T, .k5 F I K R T, .k5 F I L M O, .k5 F I L M R, .k5 F I L M S, .k5 F I L Q R, .k5 F I L S T, .k5 F I M Q R,
  .k5 F I M R T, .k5 F I R S T, .k5 F J K O T, .k5 F J K Q R, .k5 F J K R T, .k5 F J L M O, .k5 F J M O T, .k5 F J M Q R,
  .k5 F K L M O, .k5 F K L M R, .k5 F K M O T, .k5 F K M Q R, .k5 F K M R T, .k5 F K M S T, .k5 F K O R S, .k5 F K R S T
]
private def sp31 : List (OrigSpec) := [
  .k5 F L M Q R, .k5 F L R S T, .k5 F M Q S T, .k5 F M R S T, .k5 F O Q S T, .k5 F O R S T, .k5 G I K O T, .k5 G I L M O,
  .k5 G I L M R, .k5 G I L O R, .k5 G I L Q R, .k5 G I L Q T, .k5 G I L S T, .k5 G I M O T, .k5 G I M Q R, .k5 G I M R T,
  .k5 G I Q S T, .k5 G I R S T, .k5 G J K O R, .k5 G J K O T, .k5 G J K Q R, .k5 G J L M O, .k5 G J L M R, .k5 G J M O T,
  .k5 G J M Q R, .k5 G J R S T, .k5 G K L M O, .k5 G K L M R, .k5 G K L Q R, .k5 G K M Q R, .k5 G K M R T, .k5 G K R S T
]
private def sp32 : List (OrigSpec) := [
  .k5 G L Q S T, .k5 G M Q S T, .k5 G M R S T, .k5 G O Q S T, .k5 G O R S T, .k5 I L M Q R, .k5 I L O R S, .k5 I L R S T,
  .k5 I M Q S T, .k5 I M R S T, .k5 I O R S T, .k5 J K O Q S, .k5 J K O R S, .k5 J K R S T, .k5 J L M R T, .k5 J L Q S T,
  .k5 J M Q R T, .k5 J M Q S T, .k5 J O Q S T, .k5 J O R S T, .k5 K L M Q R, .k5 K L M R S, .k5 K L M R T, .k5 K L M S T,
  .k5 K L Q S T, .k5 K L R S T, .k5 K M O Q S, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 M O Q S T, .k5 M O R S T
]
private def sp33 : List (OrigSpec) := [
  .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E F L, .k6 A B D E F Q, .k6 A B D E F S, .k6 A B D E G I, .k6 A B D E G L, .k6 A B D E G Q,
  .k6 A B D E G S, .k6 A B D E I L, .k6 A B D E I M, .k6 A B D E I Q, .k6 A B D E I S, .k6 A B D E J K, .k6 A B D E J L, .k6 A B D E L M,
  .k6 A B D E L Q, .k6 A B D E L S, .k6 A B D E L T, .k6 A B D E M Q, .k6 A B D E O R, .k6 A B D E Q R, .k6 A B D E Q S, .k6 A B D E S T,
  .k6 A B D F I L, .k6 A B D F L Q, .k6 A B D G I L, .k6 A B D I L Q, .k6 A B D I M Q, .k6 A B D J K L, .k6 A B D J L Q, .k6 A B D J M Q
]
private def sp34 : List (OrigSpec) := [
  .k6 A B D L M Q, .k6 A B E F G Q, .k6 A B E F I L, .k6 A B E F Q T, .k6 A B E F R S, .k6 A B E F S T, .k6 A B E G I L, .k6 A B E G I S,
  .k6 A B E G L Q, .k6 A B E G L S, .k6 A B E G L T, .k6 A B E G Q S, .k6 A B E G S T, .k6 A B E I L M, .k6 A B E I L Q, .k6 A B E I L S,
  .k6 A B E I L T, .k6 A B E I M Q, .k6 A B E I S T, .k6 A B E L M Q, .k6 A B E L M R, .k6 A B E L Q R, .k6 A B E L Q S, .k6 A B E L R S,
  .k6 A B E L S T, .k6 A B E M Q S, .k6 A B E M R S, .k6 A B E Q R S, .k6 A B E Q S T, .k6 A B F G I L, .k6 A B F I L Q, .k6 A B F I L S
]
private def sp35 : List (OrigSpec) := [
  .k6 A B F I L T, .k6 A B F I M Q, .k6 A B F L M Q, .k6 A B F L S T, .k6 A B F M Q S, .k6 A B F Q R S, .k6 A B F Q S T, .k6 A B G I L Q,
  .k6 A B G I L S, .k6 A B G I L T, .k6 A B G I M Q, .k6 A B G L S T, .k6 A B G Q R S, .k6 A B G Q S T, .k6 A B I J K L, .k6 A B I L M Q,
  .k6 A B I L M R, .k6 A B I L Q S, .k6 A B I L R S, .k6 A B I M O Q, .k6 A B I M Q S, .k6 A B I M R S, .k6 A B I Q R S, .k6 A B I Q S T,
  .k6 A B L M O R, .k6 A B L M Q S, .k6 A B L M R S, .k6 A B L Q R S, .k6 A B L Q S T, .k6 A D E F G I, .k6 A D E F G Q, .k6 A D E F G S
]
private def sp36 : List (OrigSpec) := [
  .k6 A D E F I L, .k6 A D E F I Q, .k6 A D E F L S, .k6 A D E F L T, .k6 A D E F M Q, .k6 A D E F Q R, .k6 A D E F Q S, .k6 A D E F Q T,
  .k6 A D E F S T, .k6 A D E G I L, .k6 A D E G L Q, .k6 A D E G L S, .k6 A D E G L T, .k6 A D E G M Q, .k6 A D E G Q S, .k6 A D E G Q T,
  .k6 A D E G R S, .k6 A D E G S T, .k6 A D E I L Q, .k6 A D E I L R, .k6 A D E I L T, .k6 A D E I M Q, .k6 A D E I Q R, .k6 A D E I Q S,
  .k6 A D E I S T, .k6 A D E L M O, .k6 A D E L M Q, .k6 A D E L M R, .k6 A D E L Q S, .k6 A D E L R S, .k6 A D E L S T, .k6 A D E M Q S
]
private def sp37 : List (OrigSpec) := [
  .k6 A D E Q R S, .k6 A D E Q S T, .k6 A D F G L Q, .k6 A D F G L T, .k6 A D F G Q S, .k6 A D F I L S, .k6 A D F I L T, .k6 A D F L M Q,
  .k6 A D F L Q S, .k6 A D F Q R S, .k6 A D G I L S, .k6 A D G I S T, .k6 A D G J L Q, .k6 A D G K M Q, .k6 A D G L M Q, .k6 A D G L Q S,
  .k6 A D G L S T, .k6 A D I L M R, .k6 A D I L Q S, .k6 A D I L R S, .k6 A D I M Q S, .k6 A D L M R S, .k6 A D L Q R S, .k6 A D M Q S T,
  .k6 A E F G I L, .k6 A E F I L Q, .k6 A E F I L S, .k6 A E F I L T, .k6 A E F I M Q, .k6 A E F L M Q, .k6 A E F Q R S, .k6 A E F Q S T
]
private def sp38 : List (OrigSpec) := [
  .k6 A E G I L Q, .k6 A E G I L S, .k6 A E G I L T, .k6 A E G I M Q, .k6 A E G I R S, .k6 A E G L M Q, .k6 A E G M O R, .k6 A E G Q S T,
  .k6 A E I L M Q, .k6 A E I L Q S, .k6 A E I M Q S, .k6 A E I M R S, .k6 A E I Q R S, .k6 A E I Q S T, .k6 A E J K M Q, .k6 A E J M Q S,
  .k6 A E L M O Q, .k6 A E L M Q S, .k6 A E L M R S, .k6 A E L Q R S, .k6 A F G I L Q, .k6 A F G L Q S, .k6 A F I J K L, .k6 A F I L M Q,
  .k6 A F I M Q S, .k6 A F J M Q S, .k6 A F L M O Q, .k6 A F L M O R, .k6 A F L M Q S, .k6 A F L M R S, .k6 A F L Q R S, .k6 A G I L M Q
]
private def sp39 : List (OrigSpec) := [
  .k6 A G I L Q S, .k6 A G I Q R S, .k6 A G J M Q S, .k6 A G L M R S, .k6 A G L Q R S, .k6 A G L Q S T, .k6 A I J K M Q, .k6 A I J K M R,
  .k6 A I J L M Q, .k6 A I L M Q S, .k6 A I L M R S, .k6 A L M Q S T, .k6 B D E F G I, .k6 B D E F G L, .k6 B D E F G Q, .k6 B D E F G S,
  .k6 B D E F I L, .k6 B D E F I Q, .k6 B D E F I S, .k6 B D E F J L, .k6 B D E F J Q, .k6 B D E F K M, .k6 B D E F L M, .k6 B D E F L Q,
  .k6 B D E F L S, .k6 B D E F Q R, .k6 B D E F Q S, .k6 B D E F R S, .k6 B D E F S T, .k6 B D E G I L, .k6 B D E G I M, .k6 B D E G I Q
]
private def sp40 : List (OrigSpec) := [
  .k6 B D E G J L, .k6 B D E G K M, .k6 B D E G L M, .k6 B D E G L Q, .k6 B D E G M Q, .k6 B D E G Q S, .k6 B D E G R S, .k6 B D E G S T,
  .k6 B D E I J K, .k6 B D E I K L, .k6 B D E I L M, .k6 B D E I L Q, .k6 B D E I L R, .k6 B D E I L S, .k6 B D E I L T, .k6 B D E I M Q,
  .k6 B D E I Q S, .k6 B D E I R S, .k6 B D E I S T, .k6 B D E J K L, .k6 B D E J L Q, .k6 B D E J M Q, .k6 B D E K M Q, .k6 B D E L M O,
  .k6 B D E L M Q, .k6 B D E L M R, .k6 B D E L Q S, .k6 B D E L R S, .k6 B D E L S T, .k6 B D E M Q S, .k6 B D E Q R S, .k6 B D E Q S T
]
private def sp41 : List (OrigSpec) := [
  .k6 B D F G I L, .k6 B D F G I Q, .k6 B D F G L Q, .k6 B D F G L T, .k6 B D F I K L, .k6 B D F I L Q, .k6 B D F I L S, .k6 B D F I L T,
  .k6 B D F I M Q, .k6 B D F I M S, .k6 B D F I Q S, .k6 B D F J K L, .k6 B D F J K Q, .k6 B D F J M Q, .k6 B D F L M Q, .k6 B D F L Q S,
  .k6 B D F L S T, .k6 B D F M Q S, .k6 B D F Q R S, .k6 B D F Q S T, .k6 B D G I L Q, .k6 B D G I L S, .k6 B D G I L T, .k6 B D G I M Q,
  .k6 B D G I Q S, .k6 B D G I S T, .k6 B D G J K L, .k6 B D G L M Q, .k6 B D G L S T, .k6 B D I J K L, .k6 B D I K M Q, .k6 B D I L M Q
]
private def sp42 : List (OrigSpec) := [
  .k6 B D I L Q S, .k6 B D I L R S, .k6 B D I M Q S, .k6 B D I Q R S, .k6 B D J K M Q, .k6 B D J L M Q, .k6 B D L M O Q, .k6 B D L M O R,
  .k6 B D L M Q S, .k6 B D L M R S, .k6 B D L Q R S, .k6 B D M Q S T, .k6 B E F G I L, .k6 B E F I L Q, .k6 B E F I L S, .k6 B E F I L T,
  .k6 B E F I M Q, .k6 B E F J K L, .k6 B E F J M Q, .k6 B E F L M Q, .k6 B E F Q R S, .k6 B E F Q S T, .k6 B E G I L Q, .k6 B E G I L T,
  .k6 B E G I M Q, .k6 B E G I R S, .k6 B E G L M Q, .k6 B E G L R S, .k6 B E G M Q S, .k6 B E I J K L, .k6 B E I K L Q, .k6 B E I K M Q
]
private def sp43 : List (OrigSpec) := [
  .k6 B E I L M Q, .k6 B E I L M R, .k6 B E I L Q S, .k6 B E I L R S, .k6 B E I M O Q, .k6 B E I M Q S, .k6 B E I M R S, .k6 B E I Q R S,
  .k6 B E I Q S T, .k6 B E J K M Q, .k6 B E J L M Q, .k6 B E J M Q S, .k6 B E L M O Q, .k6 B E L M O R, .k6 B E L M O S, .k6 B E L M Q S,
  .k6 B E L M R S, .k6 B E L Q R S, .k6 B E L Q S T, .k6 B F G I L Q, .k6 B F G I L S, .k6 B F G I M Q, .k6 B F I J K L, .k6 B F I K M Q,
  .k6 B F I L M Q, .k6 B F I L Q S, .k6 B F I L R S, .k6 B F I M Q S, .k6 B F I M R S, .k6 B F I Q R S, .k6 B F J K M Q, .k6 B F J M Q S
]
private def sp44 : List (OrigSpec) := [
  .k6 B F L M O Q, .k6 B F L M O R, .k6 B F L M Q S, .k6 B F L M R S, .k6 B F L Q R S, .k6 B G I K M Q, .k6 B G I L M Q, .k6 B G I L Q S,
  .k6 B G I M O Q, .k6 B G I M Q S, .k6 B G I M R S, .k6 B G I Q R S, .k6 B G J K M Q, .k6 B G J M Q S, .k6 B G L M O Q, .k6 B G L M O R,
  .k6 B G L M R S, .k6 B G L Q R S, .k6 B G L Q S T, .k6 B I J K L R, .k6 B I J K M Q, .k6 B I J K M R, .k6 B I J L M Q, .k6 B I J M Q S,
  .k6 B I J Q R S, .k6 B I L M Q S, .k6 B I L M R S, .k6 B I L Q R S, .k6 B I M Q S T, .k6 B J K M Q S, .k6 B J L M Q S, .k6 B L M Q S T
]
private def sp45 : List (OrigSpec) := [
  .k6 D E F I L M, .k6 D E F I M Q, .k6 D E F Q S T, .k6 D E I J K L, .k6 D E L M R S, .k6 D E L Q R S, .k6 D F G I L Q, .k6 D F G I L R,
  .k6 D F G I L S, .k6 D F G I Q S, .k6 D F G J K L, .k6 D F G J L Q, .k6 D F G J M Q, .k6 D F G L M Q, .k6 D F G M R S, .k6 D F I J K L,
  .k6 D F I L M Q, .k6 D F I L Q S, .k6 D F I L Q T, .k6 D F J K L Q, .k6 D F L M R S, .k6 D G I K L Q, .k6 D G I K M Q, .k6 D G I Q S T,
  .k6 D G J K L Q, .k6 D I J K M Q, .k6 D I L M Q S, .k6 D J K M Q S, .k6 D J K M R S, .k6 E F G I L Q, .k6 E F G I L S, .k6 E F G I L T
]
private def sp46 : List (OrigSpec) := [
  .k6 E F G I M Q, .k6 E F G I O R, .k6 E F G I S T, .k6 E F G J K L, .k6 E F G J O Q, .k6 E F G L M Q, .k6 E F G M Q S, .k6 E F I J K L,
  .k6 E F I K M Q, .k6 E F I L M Q, .k6 E F I L M R, .k6 E F I L Q S, .k6 E F I L Q T, .k6 E F I L R S, .k6 E F I M O R, .k6 E F I M Q S,
  .k6 E F I M R S, .k6 E F I Q R S, .k6 E F I Q S T, .k6 E F J K M Q, .k6 E F J M Q S, .k6 E F L M O Q, .k6 E F L M O R, .k6 E F L M Q S,
  .k6 E F L M R S, .k6 E F L Q R S, .k6 E G I K L Q, .k6 E G I K M Q, .k6 E G I L M Q, .k6 E G I L Q S, .k6 E G I L R S, .k6 E G I M O Q
]
private def sp47 : List (OrigSpec) := [
  .k6 E G I M Q S, .k6 E G I M R S, .k6 E G I Q R S, .k6 E G I Q S T, .k6 E G J K M Q, .k6 E G J M Q S, .k6 E G L M O Q, .k6 E G L M Q S,
  .k6 E G L M R S, .k6 E I J K L Q, .k6 E I J K L R, .k6 E I J K M Q, .k6 E I J K M R, .k6 E I J L M Q, .k6 E I J L R S, .k6 E I J M Q S,
  .k6 E I J M R S, .k6 E I J Q R S, .k6 E I L M Q S, .k6 E I L M Q T, .k6 E I L M R S, .k6 E I L Q R S, .k6 E I M Q S T, .k6 E J K M Q S,
  .k6 E J K M Q T, .k6 E J K M R S, .k6 E J K Q R S, .k6 E J L M Q S, .k6 E J L M R S, .k6 E L M Q S T, .k6 F G I L M Q, .k6 F G I L Q S
]
private def sp48 : List (OrigSpec) := [
  .k6 F G I M Q S, .k6 F G J K L Q, .k6 F G J K M Q, .k6 F G L M O R, .k6 F G L M Q S, .k6 F G L M R S, .k6 F G L Q R S, .k6 F I J K L Q,
  .k6 F I J K L R, .k6 F I J K M Q, .k6 F I J K M R, .k6 F I J L M O, .k6 F I J L M Q, .k6 F I J M Q S, .k6 F I L M Q S, .k6 F I L M Q T,
  .k6 F I L M R S, .k6 F I M Q S T, .k6 G I L M Q S, .k6 G I L M R S, .k6 G J K M Q S, .k6 G J K M R S, .k6 I J K L Q S, .k6 I J K L R S,
  .k6 I J K M Q S, .k6 I J K M Q T, .k6 I J K M R S, .k6 I J K Q R S, .k6 I J L M Q S, .k6 I J L M R S, .k6 I J L Q R S, .k6 I J M Q S T
]
private def sp49 : List (OrigSpec) := [
  .k6 I L M Q S T, .j35 A F B B D E, .j35 A G B D E F, .j44 A I B E D F, .j44 A I B E D G, .j44 A I B E F G, .j44 A I B F D E, .j44 A I B F E G,
  .j44 A I D E F G, .j44 A I E F B D, .j44 A I E F D G, .j35 A I B B D E, .j35 A I B D E F, .j35 A I B D E G, .j35 A I B E F G, .j35 A I E B D E,
  .j35 A I E B D F, .j35 A I E B D G, .j35 A I E B F G, .j35 A I E D F G, .j35 A I F B D E, .j35 A I F B D G, .j35 A I F D E G, .j35 A I G B D E,
  .j35 A I G D E F, .j44 A J B D F G, .j44 A J B E D F, .j44 A J B E D G, .j44 A J B F D E, .j44 A J B F D G, .j44 A J B G D E, .j44 A J B G D F
]
private def sp50 : List (OrigSpec) := [
  .j44 A J B I D E, .j44 A J B I D F, .j44 A J B I D G, .j44 A J B I F G, .j44 A J D E F G, .j44 A J D F B G, .j44 A J D F E G, .j44 A J D G B F,
  .j44 A J D G E F, .j44 A J E F B D, .j44 A J E F D G, .j44 A J E G B D, .j44 A J E G D F, .j44 A J E I B D, .j44 A J E I B F, .j44 A J E I D F,
  .j44 A J F G B D, .j44 A J F G D E, .j44 A J F I B D, .j44 A J F I D G, .j44 A J G I B D, .j44 A J G I D E, .j44 A J G I D F, .j35 A J E B D F,
  .j35 A J E B D G, .j35 A J I B D E, .j35 A J I D E F, .j35 A J I D E G, .j35 A J I D F G, .j44 A L B D B E, .j44 A L B D F G, .j44 A L B D G J
]
private def sp51 : List (OrigSpec) := [
  .j44 A L B E D F, .j44 A L B E D G, .j44 A L B E D J, .j44 A L B E F G, .j44 A L B E F I, .j44 A L B E F J, .j44 A L B E G I, .j44 A L B E G J,
  .j44 A L B F D E, .j44 A L B F D I, .j44 A L B F D J, .j44 A L B F G J, .j44 A L B G D E, .j44 A L D E G J, .j35 A L B B F I, .j35 A L B D E F,
  .j35 A L B D E G, .j35 A L B D E I, .j35 A L B D E J, .j35 A L B D F I, .j35 A L B D F J, .j35 A L B D G I, .j35 A L B D G J, .j35 A L B D J K,
  .j35 A L B E F I, .j35 A L B E G I, .j35 A L B F G I, .j35 A L B F G J, .j35 A L B G J K, .j35 A L B I J K, .j35 A L E B D F, .j35 A L E B D G
]
private def sp52 : List (OrigSpec) := [
  .j35 A L E B D I, .j35 A L E B D J, .j35 A L E B F I, .j35 A L E B G I, .j35 A L E D F G, .j35 A L E D F I, .j35 A L E D G I, .j35 A L E F G I,
  .j35 A L E F J K, .j35 A L E G J K, .j35 A L F B D E, .j35 A L F B D J, .j35 A L F B E I, .j35 A L F B G I, .j35 A L F D E I, .j35 A L F D G I,
  .j35 A L F E G I, .j35 A L F E J K, .j35 A L G B D E, .j35 A L G B E I, .j35 A L I B D E, .j35 A L I D E F, .j35 A L I D E G, .j44 A M B G D J,
  .j44 A M B L D E, .j44 A M B L D J, .j44 A M B L F G, .j44 A M B L F J, .j44 A M B L J K, .j44 A M D E G J, .j44 A M D F B J, .j44 A M D F E J
]
private def sp53 : List (OrigSpec) := [
  .j44 A M D F G J, .j44 A M D L G J, .j44 A M E F D J, .j44 A M F G B J, .j44 A M F I G J, .j44 A M G I D J, .j35 A M L B D E, .j35 A M L B D J,
  .j35 A T G B E S, .j44 B I E F D G, .j35 B I E D F G, .j35 B I F D E G, .j35 B I G D E F, .j44 B J D I F G, .j44 B J E F D G, .j44 B J E G D F,
  .j44 B J E I D F, .j44 B J E I D G, .j44 B J E I F G, .j44 B J F G D E, .j44 B J F I D E, .j44 B J F I D G, .j44 B J G I D E, .j44 B J G I D F,
  .j35 B J E D F G, .j35 B J F D E G, .j35 B J G D E F, .j35 B J I D E F, .j35 B J I D E G, .j35 B J I D F G, .j44 B L E F D K, .j44 B L E F J K
]
private def sp54 : List (OrigSpec) := [
  .j44 B L E G F I, .j35 B L D D E I, .j35 B L E D E I, .j35 B L E D F G, .j35 B L E D F I, .j35 B L E D F J, .j35 B L E D G I, .j35 B L E D G J,
  .j35 B L E D I K, .j35 B L E D J K, .j35 B L E F G I, .j35 B L E F G J, .j35 B L E G J K, .j35 B L E I J K, .j35 B L F D E G, .j35 B L F D E I,
  .j35 B L F D E J, .j35 B L F D E K, .j35 B L F D G I, .j35 B L F D G J, .j35 B L F D G K, .j35 B L F E G I, .j35 B L F E J K, .j35 B L F I J K,
  .j35 B L G D E F, .j35 B L G D E I, .j35 B L G D F I, .j35 B L G E F I, .j35 B L I D E F, .j35 B L I D E G, .j35 B L I D E J, .j35 B L I D E K
]
private def sp55 : List (OrigSpec) := [
  .j35 B L I D F G, .j35 B L I D F J, .j35 B L I D F K, .j35 B L I D G J, .j35 B L I D G K, .j35 B L I D J K, .j35 B L I E F K, .j35 B L I E J K,
  .j35 B L I F G J, .j35 B L I F G K, .j35 B L I G J K, .j35 B L I I J K, .j44 B M D F G K, .j44 B M D F J K, .j44 B M D G F J, .j44 B M D I F J,
  .j44 B M D I F K, .j44 B M D I G J, .j44 B M D I G K, .j44 B M E F G J, .j44 B M E G D J, .j44 B M E G D K, .j44 B M E I D J, .j44 B M E I D K,
  .j44 B M E L D J, .j44 B M E L D K, .j44 B M E L F J, .j44 B M E L J K, .j44 B M F G D K, .j44 B M F G J K, .j44 B M F I D J, .j44 B M F I D K
]
private def sp56 : List (OrigSpec) := [
  .j44 B M F I J K, .j44 B M F L J K, .j44 B M G I D J, .j44 B M G I D K, .j44 B M G I J K, .j44 B M I L D K, .j44 B M I L J K, .j35 B M E D E I,
  .j35 B M E D J K, .j35 B M F D G K, .j35 B M I E J K, .j35 B M I F J K, .j35 B M L D E F, .j35 B M L D E G, .j35 B M L D E I, .j35 B M L D E J,
  .j35 B M L D E K, .j35 B M L D E L, .j35 B M L D F G, .j35 B M L D F I, .j35 B M L D F J, .j35 B M L D F K, .j35 B M L D G I, .j35 B M L D G J,
  .j35 B M L D G K, .j35 B M L D I K, .j35 B M L D J K, .j35 B M L E F K, .j35 B M L E I L, .j35 B M L E J K, .j35 B M L F G K, .j35 B M L F J K
]
private def sp57 : List (OrigSpec) := [
  .j35 B M L G J K, .j35 B M L I J K, .j44 B O E L D G, .j44 B O E M D F, .j44 B O I J D G, .j44 B O I L D E, .j44 B O I L D F, .j44 B O I L D G,
  .j44 B O I L D I, .j44 B O I L G I, .j44 B O I L G J, .j44 B O I L L M, .j44 B O I M D E, .j44 B O J K L M, .j44 B Q E F D K, .j44 B Q E L J K,
  .j44 B Q G L I M, .j44 B Q I L D E, .j44 B Q I L D M, .j35 B Q E D F L, .j35 B Q E D G I, .j35 B Q E D I L, .j35 B Q E D I M, .j35 B Q E D I O,
  .j35 B Q E D J M, .j35 B Q E D L M, .j35 B Q E F I L, .j35 B Q E F I M, .j35 B Q E F M O, .j35 B Q E G I M, .j35 B Q E G K O, .j35 B Q E I M O
]
private def sp58 : List (OrigSpec) := [
  .j35 B Q E J K M, .j35 B Q E L M O, .j35 B Q F D E L, .j35 B Q F D I L, .j35 B Q F D I M, .j35 B Q F D L M, .j35 B Q F E I M, .j35 B Q F I L M,
  .j35 B Q F L M O, .j35 B Q G D E L, .j35 B Q G D I L, .j35 B Q G D I M, .j35 B Q G D L M, .j35 B Q G E I M, .j35 B Q G I L M, .j35 B Q G I M O,
  .j35 B Q G L M O, .j35 B Q I D E L, .j35 B Q I D E M, .j35 B Q I D F K, .j35 B Q I D F M, .j35 B Q I D F O, .j35 B Q I D G M, .j35 B Q I D I M,
  .j35 B Q I D J M, .j35 B Q I D K L, .j35 B Q I D L M, .j35 B Q I E F M, .j35 B Q I E G M, .j35 B Q L D E F, .j35 B Q L D F M, .j35 B Q L D G M
]
private def sp59 : List (OrigSpec) := [
  .j35 B Q L D I M, .j35 B Q L D J M, .j35 B Q L E F M, .j35 B Q L E F O, .j35 B Q L F G J, .j44 B R G L L M, .j44 B R I L F G, .j44 B R I L L M,
  .j44 B R L M D K, .j44 B R L M D O, .j44 B R L M F I, .j44 B R L M G O, .j35 B S E L M R, .j35 B S Q L M R, .j44 B T F L Q S, .j44 B T I L D J,
  .j44 B T I Q E I, .j44 D J E I E F, .j44 D J E I F G, .j44 D J F I E G, .j44 D J G I E F, .j44 D J G I F G, .j44 D L E F G I, .j44 D L E F G J,
  .j44 D L E F G K, .j44 D L E F J K, .j44 D L E G J K, .j44 D L E I J K, .j35 D L E E G I, .j35 D L E F G I, .j35 D L E F G J, .j35 D L E F G K
]
private def sp60 : List (OrigSpec) := [
  .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G J K, .j35 D L E I J K, .j35 D L F I J K, .j35 D L I E J K, .j35 D L I F G J, .j35 D L I F G K,
  .j35 D L I F J K, .j35 D L I G J K, .j44 D M E F G J, .j44 D M E F G K, .j44 D M E F J K, .j44 D M E G F J, .j44 D M E G F K, .j44 D M E G J K,
  .j44 D M E I F J, .j44 D M E I F K, .j44 D M E I G J, .j44 D M E I G K, .j44 D M E I J K, .j44 D M E L E J, .j44 D M E L F G, .j44 D M E L F J,
  .j44 D M E L F K, .j44 D M E L G J, .j44 D M E L G K, .j44 D M E L J K, .j44 D M F I E J, .j44 D M F I E K, .j44 D M F I G J, .j44 D M F I G K
]
private def sp61 : List (OrigSpec) := [
  .j44 D M F I J K, .j44 D M F L E K, .j44 D M F L G K, .j44 D M F L J K, .j44 D M G I F J, .j44 D M G I F K, .j44 D M G I J K, .j44 D M G L F K,
  .j44 D M G L J K, .j44 D M I L E K, .j44 D M I L F G, .j44 D M I L F J, .j44 D M I L F K, .j44 D M I L G J, .j44 D M I L G K, .j44 D M I L J K,
  .j44 D M J L F K, .j35 D M E F G J, .j35 D M E F G K, .j35 D M E F J K, .j35 D M E G J K, .j35 D M E I J K, .j35 D M I F G J, .j35 D M I G J K,
  .j35 D M L E I L, .j35 D M L F G J, .j35 D M L F G K, .j35 D M L F J K, .j35 D M L G J K, .j35 D M L I J K, .j44 D O E L F G, .j44 D O I L F G
]
private def sp62 : List (OrigSpec) := [
  .j44 D O I L F I, .j44 D O I L G I, .j44 D O J K F G, .j44 D O J K F I, .j44 D O J K F J, .j44 D O J K F K, .j44 D O J K F M, .j44 D O J K G J,
  .j44 D O J K G K, .j44 D O J K G M, .j44 D O J K L M, .j35 D O E F G I, .j44 D Q E F G K, .j44 D Q E I F O, .j44 D Q E I G O, .j44 D Q E L F M,
  .j44 D Q E L F O, .j44 D Q F I E F, .j44 D Q F I G O, .j44 D Q F L G O, .j44 D Q G I J O, .j44 D Q I L J K, .j44 D Q J K G O, .j44 D Q K L G O,
  .j35 D Q E F G L, .j35 D Q E F I L, .j35 D Q E F I M, .j35 D Q E F J M, .j35 D Q E F K M, .j35 D Q E F L M, .j35 D Q E G I L, .j35 D Q E G I M
]
private def sp63 : List (OrigSpec) := [
  .j35 D Q E G L M, .j35 D Q E I L M, .j35 D Q E I M O, .j35 D Q E J K L, .j35 D Q E J K M, .j35 D Q E L M O, .j35 D Q I F G M, .j35 D Q I J K M,
  .j35 D Q L F I M, .j35 D Q L G I M, .j44 D R E I F O, .j44 D R E M J O, .j44 D R E Q G K, .j44 D R E Q G O, .j44 D R E Q J O, .j44 D R F I G K,
  .j44 D R F I G O, .j44 D R F I J O, .j44 D R F L G O, .j44 D R F M G K, .j44 D R F M G O, .j44 D R F M J O, .j44 D R F Q G O, .j44 D R G I F K,
  .j44 D R G I F O, .j44 D R G K F O, .j44 D R G L F O, .j44 D R G M F K, .j44 D R G M F O, .j44 D R G M J O, .j44 D R I J F O, .j44 D R I K F O
]
private def sp64 : List (OrigSpec) := [
  .j44 D R I K G O, .j44 D R I L F O, .j44 D R I L G O, .j44 D R I M F K, .j44 D R I M F O, .j44 D R I M G K, .j44 D R I M G O, .j44 D R I M J O,
  .j44 D R I Q G O, .j44 D R J K F O, .j44 D R J K G O, .j44 D R J L F O, .j44 D R J M F O, .j44 D R J M G K, .j44 D R J M G O, .j44 D R J Q G O,
  .j44 D R K L F M, .j44 D R K M F O, .j44 D R K Q G O, .j44 D R L M F O, .j44 D R L M G O, .j44 D R L M J O, .j44 D R L Q G K, .j44 D R L Q J O,
  .j44 D R M Q F O, .j44 D R M Q G O, .j44 D R M Q J O, .j35 D S E F I L, .j35 D S E F M Q, .j35 D S E G I R, .j35 D S E G M Q, .j35 D S E I M Q
]
private def sp65 : List (OrigSpec) := [
  .j35 D S E I M R, .j35 D S E J M R, .j44 D T J K I L, .j44 E L F G J K, .j44 E L F I J K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F I K,
  .j35 E L G F J K, .j35 E L G I J K, .j35 E L I F G J, .j35 E L I F G K, .j35 E L I F J K, .j35 E L I G J K, .j35 E L I I J K, .j35 E L J F G K,
  .j44 E M F G I L, .j44 E M F I G K, .j44 E M F I J K, .j44 E M F L G J, .j44 E M F L G K, .j44 E M F L I K, .j44 E M F L J K, .j44 E M G I F J,
  .j44 E M G I F K, .j44 E M G I J K, .j44 E M G L F K, .j44 E M G L I K, .j44 E M G L J K, .j44 E M I L F G, .j44 E M I L F K, .j44 E M I L G J
]
private def sp66 : List (OrigSpec) := [
  .j44 E M I L G K, .j44 E M I L J K, .j44 E M J L G K, .j35 E M F G J K, .j35 E M F I J K, .j35 E M G F I K, .j35 E M G F I L, .j35 E M G F J K,
  .j35 E M I F G J, .j35 E M I F G K, .j35 E M I F J K, .j35 E M I G J K, .j35 E M L F G I, .j35 E M L F G J, .j35 E M L F G K, .j35 E M L F I K,
  .j35 E M L F I L, .j35 E M L F J K, .j35 E M L G I K, .j35 E M L G J K, .j35 E M L I J K, .j44 E O I L F G, .j44 E O I L F I, .j44 E O I L F J,
  .j44 E O I L F L, .j44 E O I L G I, .j44 E O I L G J, .j44 E O I L L M, .j44 E O I M F I, .j44 E O J K F J, .j44 E O J K G J, .j44 E O L M F I
]
private def sp67 : List (OrigSpec) := [
  .j44 E Q F I J K, .j44 E Q F L I K, .j44 E Q F L L M, .j44 E Q G L F O, .j44 E Q G L J K, .j44 E Q G L K O, .j44 E Q G L L M, .j44 E Q I L G I,
  .j44 E Q J L F M, .j35 E Q F G I L, .j35 E Q F G I M, .j35 E Q F G K O, .j35 E Q F G L M, .j35 E Q F I J K, .j35 E Q F I L M, .j35 E Q F I M O,
  .j35 E Q F J K M, .j35 E Q F L M O, .j35 E Q G F I L, .j35 E Q G F I M, .j35 E Q G F L M, .j35 E Q G I L M, .j35 E Q G I M O, .j35 E Q G J K M,
  .j35 E Q I F G M, .j35 E Q I F K M, .j35 E Q I F L M, .j35 E Q I G K M, .j35 E Q I G L M, .j35 E Q I J K M, .j35 E Q I J L M, .j35 E Q L F G M
]
private def sp68 : List (OrigSpec) := [
  .j35 E Q L F G O, .j35 E Q L F I M, .j35 E Q L F K O, .j35 E Q L F M O, .j35 E Q L G I M, .j35 E Q L G K M, .j35 E Q L G K O, .j35 E Q L G M O,
  .j35 E Q L I J O, .j35 E Q L I L M, .j35 E Q L I M O, .j35 E Q L J K M, .j44 E R F Q G K, .j44 E R F Q J K, .j44 E R F Q J O, .j44 E R G L F O,
  .j44 E R I L F O, .j44 E R I L G O, .j44 E R I L K O, .j44 E R I M F O, .j44 E R I M G O, .j44 E R I M J K, .j44 E R I M J O, .j44 E R I M K O,
  .j44 E R I Q J O, .j44 E R J M F K, .j44 E R J M F O, .j44 E R J M G K, .j44 E R J M G O, .j44 E R K M F O, .j44 E R L M F O, .j44 E R L M G O
]
private def sp69 : List (OrigSpec) := [
  .j44 E R L M J O, .j44 E R L M K O, .j44 E R L Q F K, .j44 E R L Q F O, .j44 E R L Q J O, .j44 E R M Q F O, .j44 E R M Q I O, .j44 E R M Q J O,
  .j35 E R F J K M, .j35 E R F L M O, .j35 E R G J K M, .j35 E R L G M O, .j35 E R Q F K L, .j35 E R Q F L M, .j35 E R Q G I K, .j35 E R Q I J O,
  .j35 E R Q I L M, .j35 E R Q I M O, .j35 E R Q J K M, .j35 E R Q L M O, .j44 E S I L M Q, .j35 E S F G M Q, .j35 E S F I L R, .j35 E S F I M Q,
  .j35 E S F I M R, .j35 E S F J M Q, .j35 E S F L M Q, .j35 E S F L M R, .j35 E S G I L Q, .j35 E S G I M Q, .j35 E S G I M R, .j35 E S G J M Q
]
private def sp70 : List (OrigSpec) := [
  .j35 E S G L M R, .j35 E S I F M Q, .j35 E S I F M R, .j35 E S I G M Q, .j35 E S I G M R, .j35 E S I L M Q, .j35 E S I L M R, .j35 E S L F M Q,
  .j35 E S L F M R, .j35 E S L G M Q, .j35 E S L G M R, .j35 E S L I M Q, .j35 E S L I M R, .j35 E S L J M Q, .j35 E S L J M R, .j35 E S Q F I R,
  .j35 E S Q F L R, .j35 E S Q G I K, .j35 E S Q G I R, .j35 E S Q G L R, .j35 E S Q I J K, .j35 E S Q I L M, .j35 E S Q I L Q, .j35 E S Q I L R,
  .j35 E S Q I M Q, .j35 E S Q I M R, .j35 E S Q L M R, .j44 E T F I I L, .j35 E T L M Q S, .j35 E T S I M O, .j35 E T S L M O, .j35 E T S L Q R
]
private def sp71 : List (OrigSpec) := [
  .j35 F L G I J K, .j35 F L I G J K, .j44 F M G I J K, .j44 F M G L J K, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K, .j44 F M J L G K,
  .j35 F M G I J K, .j35 F M I G J K, .j35 F M L G J K, .j35 F M L I J K, .j44 F O I L G J, .j44 F O I L L M, .j44 F Q G I M O, .j44 F Q I L G O,
  .j44 F Q I L K O, .j44 F Q K L G M, .j35 F Q G I L M, .j35 F Q G J K M, .j35 F Q I G L M, .j35 F Q I J K M, .j35 F Q I J L M, .j35 F Q L G I L,
  .j35 F Q L G I M, .j35 F Q L G J K, .j35 F Q L G K O, .j35 F Q L I M O, .j35 F Q L J K M, .j44 F R G I K O, .j44 F R I K G O, .j44 F R I K J O
]
private def sp72 : List (OrigSpec) := [
  .j44 F R I K K O, .j44 F R I K L O, .j44 F R I L G K, .j44 F R I L G O, .j44 F R I L J O, .j44 F R I L K O, .j44 F R I M G O, .j44 F R I M J O,
  .j44 F R I M K O, .j44 F R I M L O, .j44 F R I Q G O, .j44 F R I Q J O, .j44 F R J K G O, .j44 F R J L G O, .j44 F R J M G O, .j44 F R J Q G O,
  .j44 F R K M G O, .j44 F R K Q G M, .j44 F R L M G O, .j44 F R L M J O, .j44 F R L M K O, .j44 F R L Q G K, .j44 F R L Q G O, .j44 F R L Q J O,
  .j44 F R M Q G O, .j44 F R M Q J O, .j44 F R M Q L M, .j35 F R L I J O, .j35 F R Q I J K, .j35 F R Q I J O, .j35 F R Q I L M, .j35 F R Q I M O
]
private def sp73 : List (OrigSpec) := [
  .j35 F R Q J K L, .j35 F R Q J K M, .j35 F R Q L M O, .j35 F S G I M Q, .j35 F S G L M R, .j35 F S I L M Q, .j35 F S I L M R, .j35 F S L I M Q,
  .j35 F S L I M R, .j35 F S Q G M R, .j35 F S Q I L M, .j35 F S Q I L R, .j35 F S Q I M Q, .j35 F S Q J K R, .j35 F S Q J M R, .j35 F S Q L M R,
  .j35 F S R I M Q, .j35 F S R I Q R, .j44 F T I L J O, .j44 F T I L K O, .j44 F T R S I L, .j44 F T R S Q R, .j35 F T Q G I L, .j35 F T S L M O,
  .j35 F T S L M R, .j35 F T S L Q R, .j44 G M I L J K, .j44 G O I L K M, .j44 G O J K L M, .j44 G Q I L K O, .j44 G Q I L L M, .j35 G Q I J K M
]
private def sp74 : List (OrigSpec) := [
  .j35 G Q I J L M, .j35 G Q L I K M, .j35 G Q L I M O, .j35 G Q L J K M, .j44 G R I K J O, .j44 G R I L J O, .j44 G R I L K O, .j44 G R I L L O,
  .j44 G R I M J O, .j44 G R I M K O, .j44 G R I Q J K, .j44 G R I Q J O, .j44 G R L M J O, .j44 G R L Q J K, .j44 G R L Q J O, .j44 G R M Q J K,
  .j44 G R M Q J O, .j35 G R L I M O, .j35 G R Q L M O, .j44 G S I M J O, .j44 G S I Q L R, .j35 G S I L M Q, .j35 G S I L M R, .j35 G S L I M Q,
  .j35 G S L I M R, .j35 G S L J M Q, .j35 G S Q I L M, .j35 G S Q I L R, .j35 G S Q I M R, .j35 G S Q J K M, .j35 G S Q L M R, .j44 G T I L K O
]
private def sp75 : List (OrigSpec) := [
  .j44 G T Q S K R, .j44 G T R S I L, .j35 G T Q L Q S, .j35 G T S L M R, .j35 G T S L Q R, .j44 I M K L J K, .j44 I Q L M J K, .j35 I Q L J K M,
  .j35 I Q M J K M, .j44 I R K Q J O, .j44 I R L M J K, .j44 I R L M J O, .j44 I R L M K O, .j44 I R L Q J K, .j44 I R L Q J O, .j44 I R L Q K O,
  .j44 I R M Q J K, .j44 I R M Q J O, .j44 I R M Q K O, .j35 I R K J K L, .j35 I R K J K M, .j35 I R L J K M, .j35 I R Q J K L, .j35 I R Q J K M,
  .j35 I R Q J L M, .j44 I S L Q J O, .j44 I S L Q J R, .j44 I S L Q M R, .j44 I S M Q K R, .j44 I S O R M Q, .j35 I S L J K M, .j35 I S L J K R
]
private def sp76 : List (OrigSpec) := [
  .j35 I S L J M Q, .j35 I S L J M R, .j35 I S Q J K R, .j35 I S Q J L M, .j35 I S Q J L R, .j35 I S Q J M R, .j35 I S Q L M Q, .j35 I S Q L M R,
  .j44 I T L S J O, .j44 I T L S K O, .j44 I T L S K R, .j44 I T L S Q R, .j44 I T M R K O, .j44 I T Q S J O, .j44 I T Q S K O, .j44 I T Q S K R,
  .j44 I T Q S L Q, .j44 I T Q S M R, .j44 I T R S J K, .j44 I T R S K O, .j35 I T L J K L, .j35 I T L J K M, .j35 I T L J K R, .j35 I T L L Q R,
  .j35 I T L L Q S, .j35 I T L M Q S, .j35 I T S L Q R, .j44 J R M Q K M, .j44 K S M Q Q R, .j44 L T Q S M O, .j44 L T Q S M R, .j44 L T R S M O
]
private def sp77 : List (OrigSpec) := [
  .j44 O T R S Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.node (.leaf sp12) (.leaf sp13)))) (.node (.node (.leaf sp14) (.leaf sp15)) (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18)))))) (.node (.node (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.node (.leaf sp27) (.leaf sp28))))) (.node (.node (.node (.leaf sp29) (.leaf sp30)) (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33)))) (.node (.node (.leaf sp34) (.leaf sp35)) (.node (.leaf sp36) (.node (.leaf sp37) (.leaf sp38))))))) (.node (.node (.node (.node (.node (.leaf sp39) (.leaf sp40)) (.node (.leaf sp41) (.leaf sp42))) (.node (.node (.leaf sp43) (.leaf sp44)) (.node (.leaf sp45) (.node (.leaf sp46) (.leaf sp47))))) (.node (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.node (.leaf sp51) (.leaf sp52)))) (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.node (.leaf sp56) (.leaf sp57)))))) (.node (.node (.node (.node (.leaf sp58) (.leaf sp59)) (.node (.leaf sp60) (.node (.leaf sp61) (.leaf sp62)))) (.node (.node (.leaf sp63) (.leaf sp64)) (.node (.leaf sp65) (.node (.leaf sp66) (.leaf sp67))))) (.node (.node (.node (.leaf sp68) (.leaf sp69)) (.node (.leaf sp70) (.node (.leaf sp71) (.leaf sp72)))) (.node (.node (.leaf sp73) (.leaf sp74)) (.node (.leaf sp75) (.node (.leaf sp76) (.leaf sp77)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P D M Q,P M Q S,P Q S T],[k A A A,k A A E,k A A K,k A A L,k A A R,k A A S,k F Q I,k G G M,k D F E,k F D E,k A J B,k A J D,k I D S,k I A Q,k I D T,k E E A,k A F B,k J Q F,k E B K,k K S O,k A F Q,k A G K,k D T Q,k E A L,k J M M,k K G A,k F F B,k D O M,k A K F,k E E T,k I A G,k L M K,k J M E,k G B R]), ([P D J K,P M Q S,P Q S T],[k A A E,k A A K,k A A M,k A A O,k A A R,k A A S,k L O A,k F D D,k F D E,k K D L,k F T M,k G M S,k I A Q,k J D L,k J M M,k D O R,k F F B,k I O G,k K S O,k E I G]),
  ([N I M Q,N B L M,P B D G],[k A A D,k A A M,k A A O,k A A S,k F D D,k E T R,k L K A,k J D G,k E J I]), ([P M Q S,P Q S T],[k A A A,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k L O A,k L O B,k E T F,k F B E,k D F E,k F D E,k E D I,k K D J,k K D K,k I D S,k F T M,k G M S,k I A Q,k I D T,k E K T,k E O S,k E S I,k I O I,k J B S,k D O E,k D O L,k E I A,k J D E,k L O D,k K G A,k E J B,k I A G,k I D A,k L M K,k K I A,k K T G,k J A G,k K F B,k F G T,k G G S,k D Q F]),
  ([N G I L,N D G K,N A B E,N B E J,N I L Q,N I L M],[k A A G,k A A L,k A A M,k A A R,k D M K,k L F L,k F B M,k E J S,k L F Q,k I F M,k D T L]), ([P G I L,N E I M,N A B E,N D I J,P E G I,P I L T,P B D G],[k A A L,k A A R,k G I I,k G F G,k D Q J,k B E A,k K G M,k E J S]),
  ([P F J K,P E F I,N A B E,P I L T,N E L M,N I L M],[k A A R,k K I A,k K T G,k D Q F,k G G S]), ([P D F J,N D F G,P B D F,N B L M,N D G O,N B E I],[k A A A,k A A B,k A A L,k A A R,k A A S,k B B D,k I O T,k D F B,k E F D,k B E R,k G T M,k K I E,k G T Q,k D D A,k F A Q,k A L R,k E I K,k A L T,k K T I,k I R F]),
  ([P D G J,P D G I,P B D G,N B L M,N B E I,N D G O,N D F J],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k I Q A,k B E R,k B B E,k D F B,k E J B,k F D S,k E F D,k G T M,k K G E,k K I E,k D D A,k B O R,k J D S,k D M A,k G T Q,k F A Q,k A L R,k J D J,k A L B,k A L T,k D T L,k I O K,k I R I,k I F Q,k G R I,k F A F,k I Q F,k D G E,k F R T,k K T F,k I L B]), ([P E F I,N L M R,P F G L,N D F G,P G J K,P I L M,N A E I],[k A A B,k A A E,k A A M,k A A O,k A A S,k A F S,k F D D,k F D E,k G R K,k K T A,k D T R,k E I J,k G R F,k L G O]),
  ([P E F Q,N E F I,P L M O,P B D K,P F Q R,N D E Q],[k A A A,k A A G,k A A M,k A A O,k A A R,k A A S,k A S E,k G I E,k F D S,k E F K,k D M A,k I B K,k K T M,k J T F,k E L F,k G S F,k B G F,k I Q R]), ([N E F Q,N B E I,P B D K,P E J K,P I M O],[k A A M,k A A O,k A A R,k A A S,k F D S,k K J T,k D M A,k E L F,k K J S,k J A I]),
  ([N E F I,P I M O,P B D K,P E F Q,N D E Q,P E J K],[k A A I,k A A M,k A A O,k A A R,k D G D,k F D S,k K F B,k L O M,k L D S]), ([N K M Q,P D F J,N B G J,N F K O,P G I L,P I L T,N D G I,N G I M,P B D K],[k A A S,k E L F,k E S M,k J B D,k J O F,k F J K,k D T F,k I F S]),
  ([P G I L,N D E F,N G I M,N A B D,P E G I,P Q S T,P I L T,N D J K,N B L M,P E F I,P B D G],[k A A A,k A A D,k A A G,k A A L,k A A M,k A A O,k A A R,k F R B,k G I I,k G F G,k B F S,k E T F,k F D S,k B E D,k E J Q,k B F R,k E J S,k G R R,k D O S,k J D T,k K T K,k E F G,k G Q S,k K T B,k B S L,k E J B,k B S K,k L O R,k G T E,k L F S,k I G O,k I O S,k G T B,k G T D,k D T F,k D O E,k L K I,k J O F,k K B K,k B S T,k L L B,k E S S]), ([P G J K,P K M Q,P Q S T,N G I L,P B D G,N D E G,P E I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A R,k A A S,k E B F,k E J M,k F D D,k G T E,k G T M,k L F L,k L F S,k F D E,k E G E,k F T A,k J F E,k G I T,k L G F,k L K G,k D Q L,k F D K,k F I O,k K S I])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P K M Q,P E F I,N B L M,P I L T,N G I L,N A B D,P Q S T,P E I L,P B D G,N D E G,P E J K],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k L O T,k G B R,k F B E,k F D S,k D F E,k D J T,k G J K,k G T M,k K K Q,k L J I,k E F D,k E J S,k E Q T,k D M A,k D J S,k I Q A,k J K B,k A L J,k F G R,k G I T,k G J I,k G J J,k A J G,k E T I,k L K I,k G J O,k F D Q,k L O I,k L L F,k E J B,k G E Q,k I F L,k L B R,k D T B]), ([N G J K,N D G O,N B L M,P F G I,N A B D,P B D J,P B D G,P M R S,P D G I,P E I L,P I L T,N B E J,N D G K],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k D F B,k D D B,k E J S,k E T F,k F D S,k D F E,k E F D,k D D A,k J D I,k D T L,k F A J,k I F M,k F G T,k I Q A,k L O K,k G T Q,k G T T,k K I E,k F I D,k I R I,k F A F,k K Q D,k F I M,k J F J,k K B O,k D O E,k I O L,k L O J]),
  ([P E F I,P B D G,P E I L,N B L M,N A B D,P I L T,P Q S T,N G I M,N D J K],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D O Q,k B E T,k G B R,k B F S,k E T F,k D J O,k E F D,k B F A,k A R G,k B F R,k B G D,k A T E,k D Q A,k E I A,k A K K,k J D Q,k K F K,k A S J,k L O S,k D A S,k E J M,k E Q O,k L Q A,k D A R,k D L B,k F A Q,k F D Q,k J D J,k B E S,k L Q B,k L F L,k F R J,k G I T,k I A E,k K D D,k D O E,k I O L,k E I L,k L O L]), ([N G I L,P L R S,P G J K,N D E G,P A D G,P Q S T,P E I L,P B D G,N E F I],[k A A B,k A A E,k A A I,k A A M,k A A O,k A A R,k A A S,k E B F,k E J M,k E M D,k F D D,k L F L,k F D E,k I E L,k B R K,k F R J,k K J R,k B R I,k A G A,k F Q S,k F Q Q,k L E M,k K E F,k L G F,k E A G]),
  ([P E F Q,N D F Q,P B D K,N E F I,P I M O,P E J K],[k A S D,k L O Q]), ([P G I L,P B D G,P I L T,N D I J,P E I L,P B D K,N E F I,P B D F,N G I M],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k G F G,k E M D,k G B R,k F D S,k E J Q,k J O G,k G E I,k A T E,k D M A,k D T Q,k B B O,k E I A,k A F G,k K F B,k K F K,k L D S,k F O K,k L Q F,k K J S,k L O O,k L O G,k F G T]),
  ([N E F Q,P F G I,N B L M,N D K O,N A B D,P B D J,P B D G,P E I L,P I L T,N G I L,P E J K],[k A A I,k A A O,k A A R,k A A S,k E J M,k J D Q,k K J T,k E F D,k D L B,k F A Q,k K J R,k F D Q,k J D J,k L F L,k B E S,k L Q B]), ([P B E I,P F L T,P A D E,P E J K,N E F I,N F Q R,N G I L,N D E I,P E I L,N B E J],[k A A E,k A A M,k A A O,k A A R,k A A S,k A L F,k F D D,k F D S,k F D E,k E G K,k G I T,k L D Q,k E T I,k E F K,k L E B,k F L D,k K F G]),
  ([P D G J,N F Q R,P B D G,N B F I,N B L M,N D F J,P D G I,N B E I],[k A A A,k A A M,k A A O,k A A R,k I Q F,k L O K,k F D D,k J E A,k L D Q,k J E E]), ([P B D G,N G I M,P E I L,N B L M,N A B D,P I L T,P Q S T,N D J K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k D O Q,k L Q D,k B E T,k G B R,k B F S,k D T Q,k K S M,k B F A,k D O O,k A R F,k B F R,k B R T,k A F O,k A T E,k A J I,k B B O,k D O S,k A E O,k E I A,k E J B,k L Q G,k J D Q,k K F K,k K T B,k E J M,k A S J,k L Q I,k I O K,k G I E,k L D T,k L Q J,k F D K,k A K M,k L Q K,k A F L,k E J S,k L Q E]),
  ([N F Q R,P F L T,P E J K,P A D E,P L M R,N E F I,P A D F,P Q S T,P J K R,P D G O,P F J K],[k A A A,k A A O,k A A R,k K L Q,k L D O,k L E A,k D T T,k E F K,k F D Q,k F Q S,k F L D,k L E S,k K F G]), ([N E F I,P E F Q,P L M R,P B D K,P Q S T,P J K R,P D G O,P A D I,N A B D,N D I J,P I L T,P E I L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k K S M,k D M Q,k G B R,k F B E,k B R T,k L M T,k A E O,k A R F,k A T E,k D E S,k A F E,k B B O,k E I A,k E J B,k L Q M,k F L F,k G I E,k E F K,k I B I,k I B L,k K T M,k J S I,k F D Q,k I Q R,k G S J]),
  ([P I L M,P F J K,N D F Q,N K Q R,P E F I,P E I L,P L M R],[k A A I,k A A O,k A A R,k G R L,k I A E,k E I R,k F D Q,k B D A,k D K T,k L A F]), ([P F J K,P F Q R,P B D I,P I M Q,P D G O,P E F I,N B L M,P A D J,P D G K,P J K R,P Q S T,P I L T,N G I L,N K Q R,P E I L,P L M R,P B D J],[k A A A,k A A G,k A A M,k A A O,k A A R,k A A S,k B I G,k D M Q,k F B E,k F D S,k D F E,k J D S,k L M T,k D M A,k A J K,k A J L,k D E S,k G F B,k A F G,k L Q Q,k E T I,k K T G,k G S F,k F O G,k J S B,k G S A,k G S B,k L K I,k L L B,k F D Q,k F A S,k L L F,k D E D,k K B Q,k J M S,k J O B,k I M K,k G R T,k B D T,k K B F,k K D G,k J I T,k F K M]),
  ([N D F Q,P D F J,N B E I,P I J Q,P D G O,N A B D],[k A A G,k A A M,k A A O,k B D Q,k D O F,k F B E,k I O T,k K B S,k I A A]), ([N B D F,P D G O,P Q S T,P B D J,P A D J,N D L M,P F G J,N D E I,N A B D,P B D K],[k A A A,k A A B,k A A M,k A A O,k A A R,k A A S,k D M R,k D O A,k D O E,k D F B,k E T F,k D F E,k E L J,k J K B,k J Q K,k K D D,k G T M,k G T O,k G T Q,k K I E,k F A J,k E S M,k F D Q,k J O T,k G J T,k G T T,k K S L,k I J B,k K B O,k F I O,k J F J])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P D F J,N G M R,P Q S T,P B D F,P J K R,P E I Q,P F G K,N I L M,P I L T,N D I J],[k A A A,k A A O,k A A R,k A A S,k B B O,k G E I,k K T F,k D E B,k F A Q,k F A S,k G T M,k L L B,k I O T,k G J J]), ([P M R S,P E F I,P Q S T,N B L M,P B D I,P I M Q,P D G K,P D G O,P A D J,P I L T,P B D F,N F Q S,P J K R,P F G K,N D I J,N G I M,P F G M,P E I L,P L M R],[k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k A F O,k L E K,k I A E,k G B R,k F B E,k D J O,k D B L,k D E O,k A E O,k F A A,k D E R,k J R R,k L R A,k A F G,k E J B,k E J D,k K T G,k L E Q,k L E R,k F O G,k F A S,k K B R,k J T T,k D E B,k I M K,k K R S,k J M S,k F O A,k G R T,k K L A,k J T O,k K B F,k B A R,k J F G,k J M L,k F I M,k F S B,k A D E]),
  ([P D F Q,P B D F,P Q S T,N B L M,P B D I,P I M Q,P D G K,P D G O,P A D J,P I L T,P J K R,P F G K,N D I J,N G I M,P F G M,P E I L,P L M R,P B D K,N A B D],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k G F D,k A F O,k D M Q,k G F B,k G B R,k F B E,k L M T,k A T E,k D E S,k E I A,k J R R,k K L Q,k L Q O,k L R B,k F D Q,k G T O,k L E A,k L K I,k E J B,k G J I,k I O T]), ([P D F J,P E I Q,N D F Q,P I J Q,P D G O,N A B D,N D I J],[k A A G,k A A M,k A A O,k B D Q,k L Q S,k F B E,k B F E,k G J I,k K B J]),
  ([P B E I,P L M R,P F Q R,P D G O,P I M Q,N B L M,P A D J,P B D K,P Q S T,P J K R,N A B D,N D I J,P I L T,P E I L,P D G K,P F J K],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A R,k A F O,k D O M,k A L J,k F G T,k G J A,k D F G,k D M Q,k G B R,k F B E,k D F E,k K T G,k D F F,k L M T,k A E O,k D F D,k B S A,k D E S,k J D K,k B R T,k J R R,k A T I,k G J I,k G J J,k A S S,k D F T,k L K I,k L L B,k F D Q,k F A S,k G J T,k L L F,k D E D,k D E F,k L O I,k K B Q,k J M D,k L Q O,k I M K,k J G G,k J R O,k F J F,k F L D,k A D L,k K F E,k F S Q]), ([N E F Q,P D G O,P I M Q,P B D I,P F Q R,N D E I,P A D E,P F S T,N B E I,P B D K,P E J K,P J K Q],[k A A A,k A A G,k A A M,k A A O,k A A R,k L O O,k K J Q,k I A L,k F B E,k K J T,k E D S,k D Q L,k K D B,k D K T,k J E R,k F D Q,k A B M,k F G F,k F J F,k K Q J,k J G E,k K B G]),
  ([N G I M,P E I L,P Q S T,P I L T,N A B D,N B L M,P I M Q,N D J K],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D O Q,k L Q L,k B E T,k D M Q,k G B R,k B F S,k D T Q,k F B E,k D F E,k D J O,k A J S,k D O G,k D O J,k D O K,k D O L,k B F A,k D O O,k L M T,k B F R,k D F K,k B G D,k J D T,k J R J,k J R K,k K B L,k A F O,k A T E,k D E S,k D O S,k D Q A,k E Q T,k A E O,k E I A,k J R R,k J S G,k A K K,k B O G,k I A L,k K D E,k L Q T,k A J E,k E E E,k E E G,k L R D,k K A G,k L R E,k B T M,k A F G,k E J B,k B T O,k L R F,k L R G,k A S D,k G I E,k L Q O,k J T Q,k L Q Q,k L Q R,k K T G,k G Q S,k J S R,k F O G,k D Q D,k L J I,k F I M,k D K T,k F A Q,k J F G,k F D Q,k J M S,k K B G,k G R T]), ([P D G O,P E F I,P I L T,N D E I,P Q S T,N D L M,N A B D,P G I M,P I M Q,N D J K],[k A A A,k A A D,k A A G,k A A L,k A A M,k A A O,k A A R,k D B K,k D O Q,k B T T,k B F S,k D T Q,k F B E,k J Q Q,k B E O,k B F R,k K B L,k A F O,k A F K,k B E A,k B E M,k J Q O,k B E S,k D O S,k A E O,k I O A,k G Q I,k J S S,k J T K,k B E G,k E Q T,k L L B,k F O A,k F Q G,k B F G,k B F I,k L Q T,k F A S,k L J Q,k K E B,k K T E,k L M B,k G E F,k K R S,k J T S]),
  ([P F I L,P M R S,P B D K,P E F I,P I M Q,P Q S T,P F J K,P E I L,N B E I,P B D F,P G I L,P I L T,P G J K,P I J O],[k A A A,k A A B,k A A D,k A A E,k A A M,k A A O,k A A R,k A A S,k B I L,k L O E,k D B G,k F Q M,k G E I,k G R I,k D M E,k F D D,k F D E,k D B F,k D T D,k D M B,k G R K,k L J M,k G S J,k K T L,k D T R,k G Q S,k E I I,k F O D,k K T D,k G T J,k L I R,k B J K,k F O E,k E A F,k L A D,k F R I,k E L F,k K K D,k J A I,k E I S,k K K G]), ([P K M R,P F J K,P E F I],[k A A A,k A A G,k A A R,k A A S,k L K I,k D L B,k G S A,k L A F]),
  ([P F J K,N B E I,P Q S T,P G I L,P E I L,N B L M,P B D F,P I M Q,P B D K,P E F I,P G I M,P I L T,P G J K,P I J O],[k A A B,k A A D,k A A E,k A A I,k A A M,k A A O,k A A R,k A A S,k L R L,k F D D,k E F D,k D K J,k F D Q,k F D K,k L R K,k B O K,k E B B,k K T G,k K T D,k F R J,k G S O,k K K F,k A F R,k E A F,k F R F,k F R I,k K E J,k L I M,k E A B,k L B E]), ([N B E I,P B D F,N B L M,P G I M,P I M Q,P Q S T,P G I L,P E I L,P B D K,P E F I,P I L T,P G J K,P I J O],[k A A A,k A A D,k A A L,k A A R,k A A S,k L R M,k J D T,k B S L,k E J B,k B S K,k I O T,k I Q I,k G T M,k F J K,k E S M,k I F S,k J D F,k D T F]),
  ([N F J K,P B D F,P G I L,P G J K,P E J K,P B E L,N B L M,N I L M,P G I M,P I L T,N A B E,N D I J],[k A A A,k A A D,k A A L,k A A M,k A A O,k A A R,k A A S,k D B G,k B S L,k E E J,k E J B,k F D S,k J D Q,k D B F,k B S K,k A J J,k B B O,k I Q I,k D M A,k A D B,k I F L,k J D L,k G E I,k A O I,k A D A,k D T F,k D T Q,k E R L,k A O M,k J D F,k A E R,k G J O,k K F O,k E S M,k K I D,k F L O,k L J I,k D Q J,k E G A,k G I G]), ([P B D F,P E F I,P I L T,P G I L,P G J K,N B L M,P G I M,N D I J,P I J O,P E I L,P I M Q,P Q S T,P B D K],[k A A K,k A A L,k L R O,k G B R,k A L J,k F G T,k J D O,k A T E,k E I A,k L R Q,k L O I,k A L R,k A L T]),
  ([P B E I,N K M R,P A D J,P L M R,N B L M,P E J K,P A D E,P I M Q,P D F K,P G I L,P I L T,P Q S T,P D F O,P G J K,P J K R,P E I L],[k A A A,k A A D,k A A G,k A A M,k A A O,k A A R,k D B G,k A L J,k F G T,k F M E,k D M Q,k E T F,k F D Q,k D F E,k D B F,k L M T,k G J T,k B T L,k K I D,k J R Q,k D Q J,k G J J,k G I I,k L L B,k L L F,k E G A,k E S S,k K B O,k F L O,k B S T,k K F O,k J M A,k A O M,k L I R,k J G Q,k I M I,k F J Q]), ([N E G I,P A B E,P E I M,P D F O,P A D E,P B D I,P I M Q,P Q S T,P L M R,P E J K,P G L T,P M R S],[k A A D,k A A M,k A A O,k A A R,k E A F,k E D M,k E T F,k A B Q,k F G L,k K F O,k L I R,k D F A,k F J Q,k D E T,k J G M,k F G O,k K B E,k K Q R])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N E L M,P M R S,P G I R,P G I M,P I M Q,P D F O,P A D E,P B D I,P L M R,P E J K,P G L T,P Q S T,P I L T,P E L T,P L R S,N B E I,P B D K,P D K M],[k A A A,k A A M,k A A O,k A A R,k A I L,k J A I,k J A K,k E T F,k K I E,k J T L,k D Q L,k F I I,k L R T,k B L G,k K L E,k D I K,k A M D,k D J L,k F I O,k K S B]), ([P A B E,P M R S,P B D I,P I M Q,P G I M,P D F O,P E Q S,P Q S T,P E I M,P A D E,P L M R,P E J K,P G L T],[k A A M,k A A O,k F I O,k L R T,k E T F,k J F G,k G T A,k K B E]),
  ([N K M R,P D F O,P A D J,P B D I,P I M Q,P G I M,P Q S T,P A D E,P L M R,P E J K,P G I R,P I L T,P B D K,N B L M,P D F K,P G I L,P G J K,P J K R,P E I L],[k A A A,k A A B,k A A M,k A A O,k D K K,k D B G,k B L K,k L R S,k D F B,k E T F,k F D Q,k F D K,k D B F,k B L J,k K D A,k J A I,k L S A,k G J T,k K S L,k L S B,k D Q L,k I J B,k G T R,k K B M]), ([P E F I,P E I L,P Q S T,P I L T,N B L M,P I M Q,N D J K,N A B D],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k L R I,k B E T,k G B R,k B F S,k D T Q,k E T F,k D J O,k B T T,k D B K,k B F A,k D O O,k B F R,k B G D,k A F O,k A T E,k D O S,k D Q A,k A E O,k E I A,k A K K,k L R J,k D O L,k G F I,k J D I,k E J I,k E J M,k E J S,k L J A,k L R R,k A J Q,k D O E,k K A J,k K B K,k K D D,k L S D,k K O L,k L K I,k F L T,k G T B,k E G A]),
  ([P K M R,N A B E,P E J K],[k A A A,k A A G,k A A R,k A A S,k G T O,k L K I,k D L B,k D Q L,k K K Q,k G J I]), ([N F G L,P M R S,P L M R,P E J K,P F L T,P A D E,N E F I],[k A A A,k A A B,k A A R,k K E D,k K S T,k E F K,k F K S,k F L D,k L E E,k K F G]),
  ([N A B E,P L M R,N E F I,P Q S T,P A D E,P G I M,P I M Q,P E J K,P B D F,P I L T,P E I L],[k A A A,k A A D,k A A O,k A A R,k D Q E,k L S F,k K S M,k F D Q,k B R T,k I A E,k L S G,k D A Q,k I B F,k D B G,k K F O,k D B F,k F L O,k G E D,k E G A,k E I I,k K J L,k L F G,k G I F,k F L I,k L E S,k E F K,k K T M]), ([P M R S,P L M R,P B D K,N E F I,P A B E,P A D E,P G I M,P I M Q,P B D F,P I L T,P E J K,P E I L],[k A A A,k A A D,k A A E,k A A R,k A A S,k I A E,k K S M,k D A Q,k B R T,k D B G,k L S G,k D B F,k I B F,k G E D,k K F O,k E I I,k F G L,k L F G,k E D M,k K J L,k F G D,k E D K,k I B K,k K T M,k E L F,k G S J,k B G G,k I Q R]),
  ([P K M R,P F R S,N E F I,P E J K],[k A A A,k A A R,k L S F,k I B L,k K O J,k E D K,k F G E]), ([P L M R,N E F I,P B D K,P A D E,P G I M,P I M Q,P B D F,P I L T,P E J K,P E I L,P Q S T],[k A A B,k A A O,k L S I,k K E E,k L S J,k L F E,k F D Q,k L S K]),
  ([P E I L,P I L T,N A B D,P I M Q,N B L M,P Q S T,N D J K],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k L R I,k L S E,k B E T,k G B R,k B F S,k D T Q,k F B G,k F B E,k F D D,k D J O,k E F D,k E M D,k B F A,k D O O,k A R F,k B F R,k B G D,k A F O,k A T E,k A J I,k D O S,k D Q A,k A E O,k E I A,k A K K,k L S L,k D L G,k K D E,k D G D,k D O L,k G F I,k E J I,k E J M,k L J M,k A Q D,k F R J,k I A R,k L A B,k D R L,k B O G,k E L M,k A B S,k B O F,k F G A,k E D K]), ([P G J O,P B E F,P Q S T,P E G L,P F I L,N L M R,N G I L],[k A A E,k A A M,k A A O,k A A S,k D K L,k F D D,k F D E,k F D K,k L G F,k L G O,k L E M,k K J O,k G I F]),
  ([N E F I,P A D E,N B I L,N E I L,P Q S T,N L M R,P B D G],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A S,k B I I,k E E Q,k D F B,k F A M,k E D R,k E G Q,k E M D,k F D E,k D G E,k I T E,k A K R,k A R I,k A M K,k F S I,k L A B,k F K R,k E L M,k I A R,k D A S,k E O A,k D A R,k I F G,k E G G,k L S O,k D D A,k E G E,k D T L,k K E F,k E J S,k I I D,k I S D,k I B O,k F A F]), ([P D E F,P E J K,N L M R,P B D G,N B I L,P I L M,P E F I,P A D E],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k G M T,k A E J,k F L A,k I F J,k B L T,k D G E,k I O O,k I S O,k F D D,k F D E,k J E K,k B I T,k E M M,k F S S,k D A R,k L A G,k F O I,k E Q O,k F A F,k F K Q,k I T D,k E L R,k E J S,k B B K,k L A E,k K T A,k L G O,k E I J]),
  ([P G J O,P F G I,N D E F,N L M R,N B I L,P B D F,P E F L,N E I L,N G L O,N F I R],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k E E Q,k B I J,k D D I,k E G Q,k E S A,k F D D,k F D E,k D G E,k K T O,k G D A,k L G O,k E F G,k G R F,k E I L,k G E A,k L F T,k L G M,k E S F,k B L R,k I T A,k K K L,k K K O,k E J B,k L D D,k K E J,k E F Q]), ([P E F G,P F G I,P B D F,N L M R,N E I L,N D E F,N B I L,N B I J,N G J O],[k A A B,k A A E,k A A I,k A A L,k A A S,k E O K,k F A M,k K I F,k D D A,k D J M,k F D E,k D G E,k K E M,k B Q B,k E I K,k E F Q,k G E A,k I Q Q,k K E O,k E R A,k E J B,k L F T,k I T A,k E S F])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N E F G,P E F L,P K R S,P B D G,P Q S T,N E I L,N F I L,N L M R,N D E F],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A M,k A A O,k A A S,k D R S,k E F G,k E F J,k E G Q,k F B E,k F D E,k K T A,k L D B,k E J S,k G I D,k K K L,k I O R,k F M I,k K E O,k L L B,k L B O]), ([N G J O,N D E F,N E I L,P B D F,N L M R,N B I L,N B I J,P E F G],[k A A B,k A A D,k A A E,k A A I,k A A L,k A A S,k E O K,k L S T,k K I F,k F D E,k E Q O,k B Q B,k B J L,k G L G,k E F Q,k I Q I,k K E J,k E J B]),
  ([P G I L,P E F L,P Q S T,N L M R,N F I L,N D E F,N E I L,P B D F],[k A A B,k A A D,k A A E,k A A I,k A A L,k A A M,k A A O,k A A S,k E R M,k B J L,k D K L,k E G Q,k F D D,k F D E,k B J O,k F D K,k G L G,k A S K,k I Q I,k E J B,k K E J,k D S A,k E F Q,k L B E,k L D D,k L I M,k K K E,k F L R]), ([P E J K,N L M R,P B D F,N E I L,P Q S T,P K R S,P B D G,N B L M,P A D J],[k A A A,k A A B,k A A I,k A A K,k A A R,k A A S,k E O K,k E D R,k G D D,k J E A,k E F D,k A Q D,k A E S,k A Q F,k L S Q,k A K O,k G R K,k K I G,k L S R,k J J L,k B R M,k E F S,k L T A,k L T D,k L T B,k D A S,k E Q O,k D A R,k L S S]),
  ([N D E F,P B D F,N E I L,N L M R,N B I L,N B I J,P F G I,N G L O,N F I R,P K R S,P B D G,P Q S T,N F I L,N F L O],[k E F S,k L S S,k L T A,k L S T]), ([N L M R,N E I L,P Q S T,N B L M,P A D J,N A B D,P B D K,N D L M],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k E O K,k J J J,k D F B,k E O T,k E D R,k D J M,k E T F,k F B E,k J E A,k E F D,k A Q D,k D G E,k E L I,k K D D,k J J M,k K D E,k A Q F,k D O E,k D O L,k I S S,k L T E,k B M D,k E I A,k B M B,k I Q G,k I S R,k D S O,k A O J,k G L G,k E O O,k L S Q,k D A R,k E Q O,k F T J,k A K O,k G R K,k K I G,k J J L,k B R M,k L T F,k F L A,k I I L,k L A G,k E M K]),
  ([P E F I,P D E F,P L M R,P F J K],[k A A I,k A A K,k A A O,k A A R,k L R L,k F T T,k G A B,k F D Q,k K T G,k L E G,k D G E,k G M L,k E M M,k I S O]), ([P K M R,N B F I,N E F R],[k A A A,k A A K,k A A L,k A A R,k I B L,k K O J,k I Q E,k E I A]),
  ([N B I L,P F I L,N E I L,P L M R,P B D K,N E F R],[k A A A,k A A K,k A A L,k A A O,k A A R,k A A S,k A M K,k A M L,k L T J,k F D Q,k I B T,k J B F,k K G A,k E L F,k E I A,k I B K,k I Q E]), ([P D E G,P A D E,P D E J,P I L T,N B L M,N I L M,N B F I,N B F J],[k A A D,k A A K,k A A L,k A A R,k I O M,k I Q G,k I Q K,k E M T,k E O E,k F J K,k J D T,k I F R]),
  ([N B F I,N I L M,P I L T,N B L M,N D J K,N B F J,N E I L],[k A A A,k A A K,k A A L,k A A R,k A A S,k B F S,k K G A,k B F R,k B M D,k E I A,k B M B,k I Q E,k I B K,k E Q A,k F A Q,k J B T,k K F T,k D S O,k A S S,k L T L,k B E S,k A S M,k E G F,k B E R,k D D A]), ([N K M R,P F I L,N E I L,P L M R,P I L T,N B L M,N D J K,N E F L,P F J K,P B I L],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D K K,k F B E,k F D Q,k F D S,k J D S,k F D K,k G M L,k D M A,k E O J,k K G A,k L T M,k B M D,k E I A,k F I T,k G K L,k B M B,k I Q G,k I F O,k K M A,k A O E,k D S O,k D S I,k G L R,k J B T,k I Q K,k K T D,k E Q A,k E O E,k B G R,k L J I,k I B B,k L F L,k E L M,k D Q S,k G K D]),
  ([P D E F,N E I L,P L M R,P I L T,N B L M,N D J K,P B D K],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k J E A,k I Q M,k E M J,k L T I,k B I I,k E M D,k L F E,k G A M,k L T K,k L T O,k D L B,k L K I,k L T J,k L A F,k G K Q]), ([P K M R,P B I L,N D E F,N B I J,P A E I],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k D J O,k I D L,k L K I,k D L B,k F B B,k F R O,k L J I,k D E Q,k K K Q,k A Q I,k E I A,k F K G,k I Q G,k I F T,k G L M,k D R S,k L F S,k K K J,k D D B,k E Q T,k D D K,k I G D,k E B A]),
  ([N A D E,N K M R,N B L M,N E K O,N D E F],[k A A K,k A A M,k A A O,k D S O,k D S E,k E T F,k J B T,k K M Q]), ([N G J O,P B G I,P I L T,N I L M,N B L M,P B D F,N F G M],[k A A A,k A A L,k A A R,k D J O,k J E A,k D D K,k E I M,k I Q Q,k E Q T,k J D T,k L F L,k D R G,k F J K])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P B I L,P I L T,N B L M,N A B D,N D J K,P Q S T,N E I L],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k E A K,k E G Q,k B F S,k D T Q,k E T F,k F B E,k F D D,k D J O,k J E A,k B F R,k B G D,k D O S,k D Q A,k A K K,k L T G,k L T Q,k A R D,k L T R,k J R D,k D K J,k F D Q,k B R M,k F D K,k G M L,k E F S,k K G A,k B I J,k B M D,k E I A,k K T G,k B M B,k I Q G,k B S L,k L T S,k B S K,k I F T,k E F R,k F K B,k K F R,k K L T,k L B D,k E S M,k A S B,k E F J,k L J I,k A S A,k K F Q,k D O E,k L T T,k D D B,k L G F,k G L O,k F J I,k I F R]), ([N I L M,P G J K,N B I L,N E I L],[k A A D,k A A K,k A A L,k A A R,k K G A,k L F L,k E I A,k A O F,k I Q G,k A O G]),
  ([P G J O,P M R S,N A B D,N B I L,P L M R,P Q S T,N E I L,N D E F,N D J K],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k D O Q,k D F B,k D R K,k E A K,k E G Q,k J E L,k D D B,k D T Q,k J R I,k E T F,k F D D,k D L J,k I D Q,k A R D,k A J S,k M A B,k A F L,k L G T,k D G B,k D G E,k F T L,k G O T,k I D D,k L L I,k E O O,k K T A,k D A S,k E J M,k D J K,k F K I,k F R Q,k I S R,k E F G,k D B I,k D J J,k J I G,k A E S,k K K J,k F O M,k G D B,k E I M,k L I G,k E O G,k E R F,k I M G,k I S T,k E G I,k D O E,k K R E,k K A O]), ([P G J K,P E J K,P L M R,P M R S,N B I L,P D G I,P I S T,N G J O,P B D J,N E I L,N B L M],[k A A B,k A A I,k A A K,k M A B,k I T L,k K E Q,k D G E,k A J S,k E G E,k G F K,k I S Q,k L I G,k E O G]),
  ([P I L M,P M R S,N A B D,N E I L,N D I L,N B I L,P L M R,N D E F,N G J O,P B D J,N B L M,P Q S T,N F I O],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k I D D,k L L I,k D F B,k D G B,k D G E,k D R K,k E G Q,k F B E,k E J M,k D J K,k I D Q,k B S B,k F K I,k D J J,k E O O,k F A F,k E F T,k G D B,k I S R,k K R B,k E I A,k M A E,k E J S,k E Q T,k I T D,k J L G,k K E L,k D O L,k D M R,k E F J,k K A E,k L D J,k J I E]), ([N K M R,N E I L,P I L T,N B L M,N A B D,P Q S T,N D J K],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k D O Q,k M A A,k E G Q,k B F S,k D J M,k D T Q,k E T F,k F B E,k F D Q,k D J O,k B F R,k B G B,k B G D,k D O S,k D O T,k D Q A,k A K E,k A K K,k L T G,k L T Q,k A R D,k M A D,k J Q T,k B R M,k M A F,k E F S,k J B F,k K G A,k B I J,k K D A,k E I A,k K T G,k D O E,k I Q G,k B S L,k L T T,k B S K,k K F Q,k E F R,k E F J,k K F R,k L B T]),
  ([P F G M,N B I Q,P D F K,N A B D,P G M R,N K Q R,N D I Q],[k A A S,k L D A,k D E Q,k J I D,k J T G,k D M R]), ([P I L T,N D J K,P Q S T,N B L M,N A B D,P I M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k D O Q,k L S M,k B E T,k D F B,k B F S,k D J O,k D J Q,k E A K,k E G Q,k M A A,k M A G,k D O O,k B F R,k D R K,k D L B,k F T I,k I D L,k L K I,k L M M,k D O S,k D J T,k E F E,k E Q E,k E T D,k F B B,k F K G,k F R O,k G G D,k I D M,k L T Q,k B O A,k B T K,k J I J,k K K Q,k A R I,k J I B,k E K S,k B M D,k E I A,k L R L,k B M I,k I Q G,k I S R,k B S L,k D S S,k G L M,k B S K,k B S Q,k L F S,k E F R,k E F T,k D D B,k E O E,k E Q T,k K K K,k K J J,k D D A,k D D K,k I I M,k E J F,k I D R,k E G F,k M A I,k K K M,k E E G,k E I M,k E R D,k I I O,k I T K,k D T I,k F A L,k F A O,k L M S,k J I K,k I D I,k K B T]),
  ([P D F O,N B I L,P B D K,P Q S T,N I L T,N D I L,N D L M],[k A A A,k A A G,k A A M,k A A O,k A A R,k D M Q,k E T F,k K B A,k K D D,k D I J,k D J G,k D J I,k D J K,k L K I,k F D Q,k K D A,k L L I,k J B F]), ([N G J O,P I L Q,P B D F,N I L M,N B L M,N B I L,N F G M,P L M O],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A R,k I T M,k D A B,k D D A,k D J O,k J B G,k D A R,k D D K,k D E I,k E I M,k I Q Q,k I S T,k E Q T,k K T D,k A O K,k L F L,k E J B,k D R I,k I Q I,k F J I]),
  ([N I L M,P M R S,P L M R,P E F G,P Q S T,P B D F,N B I L,N I L T,N B L M,N F G M,N D J T,N A B D,P B D K,N D I L],[k A A A,k A A D,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k E E O,k E E R,k J B F,k D M Q,k F D D,k F D S,k I D L,k J B G,k E L F,k E L G,k D R M,k L J I,k D L L,k L M I,k M A L,k D I L,k J E L,k L G R,k L G F,k A D T,k G Q Q,k F J I,k E E B,k E I I,k I Q I,k J J G,k G E B,k E J B,k K T D,k L A D,k L I B,k B Q O]), ([P M R S,P L M R,N B I L,N A B D,N D E F,N B L M,P Q S T,N D J K,N I L T,N F G M],[k A A B,k A A L,k A A S,k A Q B,k D O Q,k E F I,k B F S,k D J M,k E E T,k J J S,k B F R,k B G B,k D O S,k D O T,k A K E,k G G K,k M A K,k D O E,k M A M,k D G F,k L L I,k D I E,k D J K]),
  ([N M R S,N B I L,P Q R T,P B D M,N I L T],[k A A A,k A A O,k A A R,k A A S,k E L K,k F D Q,k B G J,k L K I,k J F B,k D J I,k D I E]), ([P D F G,P E F J,P A D F,P I L M,N L M O,N A E I,N B I L,P B D F],[k A A B,k A A D,k A A E,k A A I,k A A L,k A A S,k I F D,k I S T,k F D E,k E Q O,k E R F,k F S S,k G S O,k I I G,k E A F,k E J B,k F R F,k K E J]),
  ([N B I L,N D E F,N D J K,N I L T,N F G M,P Q S T,N A B D,N B L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k D O Q,k A Q B,k D M Q,k E E S,k B F S,k D J M,k D T Q,k E K I,k E K J,k E L L,k F B E,k D J O,k D J Q,k K T J,k E F D,k J J S,k E E T,k B F R,k B G B,k B G D,k E F K,k D O S,k D O T,k D Q A,k A K E,k A K K,k M A Q,k M A K,k M A O,k D O E,k D L G,k E E Q,k E F F,k E S K,k J J K,k K D E,k L T G,k D G S,k G R K,k I T B,k D Q B,k D O L,k F R J,k D J D,k E I R,k L F D,k E J F,k B G E,k A F S,k D T F,k B Q E,k L F B,k E A B,k M A R,k B A T,k E I K,k G F I,k L G K]), ([N D F G,P E F G,N F G M,P B D K,N B L M,P Q S T,N D J K,N I L T,P E F I],[k A A A,k A A D,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k A Q S,k E I M,k E I I,k B F S,k E K J,k D M K,k F B L,k F D D,k F D S,k D J O,k D J Q,k E G A,k E L A,k G R A,k D M A,k D D K,k D E A,k D A R,k D A D,k G R E,k L I S,k D E G,k B B G,k G G O,k G Q Q,k E J B,k L J I,k L J R,k E L F,k J A O,k I R L,k G J O,k G K A,k K I A,k K L I,k D Q F,k J A F,k F G G])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P G L Q,P D E G,P B D K,P L Q R,P E F I,P I M Q,N E F J,P A D E,P D K M,P A E G,P Q S T,P F I L,P B D F,P L Q S],[k A A M,k A A O,k A A S,k B I L,k F T F,k G M B,k L J B,k F D S,k B I J,k I S L,k I S M,k F L S,k D M A,k D Q F,k K K D,k I M D,k E I S,k J A I,k K K G]), ([N E G I,P F J O,P E F I,P I M Q,P G I M,P M R S,P E J K,P J K Q,P B D K,P L Q R,N E F J,P A D E,P D K M,P Q S T,P F I L,P B D F,P L Q S],[k A A D,k A A G,k A A M,k A A O,k E A F,k E G A,k F D D,k M B A,k K J E,k A G E,k F L M,k F S D,k L I J,k K L A,k L B I]),
  ([P E G I,P F J K,P B D F,P D F G,P L Q R,P L M R,P M R S,P I M Q,P G I L],[k A A G,k A A R,k B J O,k G D T,k G T J,k K T B,k K T D,k K L E,k I R D,k G K A]), ([P F J K,P L Q R,P I M Q,P M R S,P J K Q,P B D K,P E F I,P D K M,P Q S T,P B D F,P L Q S,N D E F,N B L M,P D F G,P G I L,P A D J,N I L M,N D L M],[k A A D,k A A L,k A A R,k A A S,k G E O,k J D B,k G D T,k K T G,k D L I,k A F G,k A R J,k E R G,k K T B,k M B D,k A E K,k E I A,k E G A,k F L Q,k K G I,k E F Q,k M B B]),
  ([P B D F,N I L Q,P G I L,P G J K,P M R S,P I M Q,N D E F,P J K Q,P B D K,P E F I,P Q S T,P D F G,P A D J,N D L M,N B L M,P J O S],[k A A A,k A A D,k A A L,k A A M,k A A R,k A A S,k D G F,k L O E,k G D T,k D K G,k D M E,k J D T,k J E A,k J Q O,k L J I,k E Q I,k D M B,k E L F,k E S M,k L J M,k L J R,k L K K,k J D F,k M B E,k B S L,k E J B,k B S K,k I Q I,k D T F,k E F R,k A E K,k I F S,k I G A,k F J L,k I L D,k E Q S,k K F J,k F S B,k F K D,k F L K,k K I D,k A S M,k I O S,k E I A,k F G G,k J B L,k I F L]), ([P E G I,P D F O,P L Q S,P Q S T,P L S T,P B D G,P G I L,P M R S,P G M R,P F J M,P D F J,P D F K,P F K M,P I M R,P A D E],[k A A G,k A A M,k A A O,k G T A,k F L K,k D M Q,k E T F,k J O E,k J L Q,k L M T,k I R G,k K R L,k B T L,k G K B,k F M R,k J R T]),
  ([N I L Q,P G I L,P Q S T,P B D G,P M R S,P G M Q,P I M Q,N B L M,N D J K,N A B D,P G J K,N D E F,P E F I,P D F G],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D G F,k D O Q,k M A J,k B E T,k D M Q,k B F S,k D T Q,k D M O,k E T F,k D F E,k D J O,k I D F,k L J I,k D O O,k B F R,k D M M,k B G D,k D K J,k D L A,k E Q A,k E S M,k D O S,k E L B,k D Q A,k F D K,k E K K,k J B T,k A K K,k B A K,k M B F,k A B E,k A I D,k A J K,k A J O,k A J Q,k D O E,k A B L,k J D S,k A R M,k A S A,k K B K,k E A A,k K F R,k L J Q,k D L M,k D L Q,k D L R,k D I M,k L K S,k L L A,k E S S,k K B O,k K M L,k I M K,k J B S,k F K M,k A E S,k J I S,k J I T,k J J A,k K A M,k K B D,k E S I,k M B G,k E G A,k K F I,k G L L,k L I J,k D R F,k D E M,k F J M,k D E L,k I S K,k F M A,k J L T,k K Q R]), ([N B D F,N E G L,P I L Q,P M R S,N B L M,P Q S T,P G I L,N I Q S,N D E F,N D J K,N A B D],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k B J O,k A I F,k A B E,k D O A,k D O D,k D O E,k B E T,k B F S,k D T Q,k E T F,k D F E,k I D L,k E F D,k E G A,k A B L,k J R F,k J R G,k D O O,k B F R,k K B K,k L L F,k D G G,k J B Q,k E A D,k E A E,k D O S,k L L B,k K B O,k M A J,k B G S,k E L I,k E S S,k M A S,k J J J,k B S T,k G M L,k K F L,k J O O,k A O M,k L I R,k J G L,k I M I,k F J Q]),
  ([P F J K,P L M R,P Q S T,P D E G,P M R S,P E F I,P I L Q,N F G L,N I L M],[k A A K,k A A R,k K T D,k K T G,k L I R,k K K B,k G B F]), ([N I L M,N E G L,N D E F,N B G J,N B L M,P M R S,P G I L,P I L Q,P B D F,P Q S T,P D E G,P E F I,N F G L,P I J O],[k A A A,k A A D,k A A L,k A A M,k A A O,k A A R,k F D D,k I D L,k L J M,k M B K,k E J B,k I Q I,k A O G,k F J I,k G L T,k K F O,k B M D,k E I A,k B M B,k I F R,k L T S]),
  ([P I L M,P B I L,N B L M],[k A Q F,k A Q D]), ([P D E G,P G I L,N I L M,N B L M,P M R S,N D E F,N B G J,P B D F,P Q S T,P I L Q,P E F I,N F G L,P I J O],[k A A K,k D B A,k M B L,k D A T,k G B D]),
  ([P B D F,P M R S,N B L M,N I L M,N D E F,P Q S T,P E F I,P D F G,P G M Q,P I M Q,N D J K,N A B D],[k A A A,k A A D,k A A L,k A A M,k A A O,k A A R,k A A S,k B F S,k D T Q,k D M O,k F D D,k D J O,k I D L,k J E A,k B F R,k D M M,k B G D,k D L A,k I Q Q,k D O S,k E L B,k D Q A,k E K K,k E Q T,k A K K,k J D T,k L F L,k G D T,k M B F,k E Q I,k D B A,k L J M,k D A T,k G E B,k M B O,k E G A,k B J O,k G I G,k G T J,k K T D,k B S L,k E J B,k B S K,k I O S,k I Q I,k G T E,k F J I,k E S M,k I F S,k J D F,k D T F]), ([P E Q S,P F K M,P M R S,P L M R,P D F K,P A B L,P E L Q,P B E Q,P Q S T],[k A A K,k F I O,k G D S,k A D E,k B A R,k F S B,k J M J]),
  ([P I L Q,P E G I,P K O T,P D F O,N B L M,P E F G,P B D J,P J K R,P J K S,N I L M,P B D K,P D F G,P L M R,P M R S,P I K S,P D F K,P Q S T,P B D I,P E F K,P A D J,N I L T],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k D I E,k L M J,k E T F,k D F E,k I D L,k J D L,k D J K,k D L O,k B D B,k L L B,k L L F,k A F F,k E S S,k K B O,k B S T,k K O B,k I M K,k J O O,k K F R,k J F F,k G B M,k M B R,k K S A,k K S E,k J K B,k A G M,k E Q T,k B E I,k L F L,k A K A,k F S E,k G F E,k E Q J,k K A I,k L M D,k K S B]), ([N I L Q,P M R S,P Q S T,P I M Q,N B L M,N D J K,N A B D,N D E F,N F G M],[k A A A,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k D G F,k D O Q,k M A J,k E F I,k D M Q,k B F S,k D T Q,k E T F,k D F E,k K T J,k L J I,k E R G,k B F R,k E F K,k E L F,k D O S,k J A O,k M A T,k M B Q,k D O E,k K B K,k L J Q,k D L Q,k D L R,k D I M,k L L A,k K B O,k I M K,k F K M,k J J A,k D D L,k J J E,k E Q T,k B E I,k L F L,k A K A,k M B I])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P M R S,N D E F,P Q S T,N B L M,N D J K,N A B D,P I M Q,N F G M],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D O Q,k M A J,k E F I,k M B T,k B E T,k D M Q,k B F S,k D T Q,k E K J,k E T F,k D F E,k D J O,k K T J,k E R G,k M A S,k D I E,k D O O,k B F R,k B G D,k E F K,k M B M,k D J I,k D J K,k D O S,k D Q A,k L L F,k M A T,k A K K,k M B Q,k A B E,k A I D,k A J Q,k D O E,k A B L,k J R F,k K B K,k K D D,k E A D,k L L B,k L M G,k E S S,k D L F,k K M K,k E K D,k E K O,k J B S,k M B S,k A E S,k E G A,k E M T,k E O D,k M B J,k D A T,k F L L]), ([P K M R,N I L T,P Q R T],[k A A A,k A A R,k L K F,k L K I,k D I J,k D J I,k D J G]),
  ([N D E F,P E F I,N B L M,P Q S T,P I L Q,N E G L,N D J K,N A B D,N I L M,P G I L,P D F G,P I M Q],[k A A G,k A A O,k D B A,k M A J,k D M Q,k D B J,k D I E,k M D B,k D J K,k F D Q,k M B J,k M B Q]), ([P E F I,N E G I,P Q S T,P I L Q,N D J K,N A B D,N I L M,P G I L,P I M Q,N B L M],[k A A D,k A A K,k A A L,k A A M,k A A O,k A A R,k B G L,k D B A,k B J J,k E G A,k E M R,k F D D,k E I I,k D A T,k E O E,k L J M,k G B D,k J D T,k M D D,k I Q L,k L T I,k E M J]),
  ([P D F G,P L M R,P F L Q,N B L M,P Q S T,N D J K,N A B D,P I M Q,P F J K,P G I L,P I L Q],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k M A J,k B D D,k D B A,k G O G,k D M Q,k D O A,k D A T,k E L M,k K T B,k M D B,k J D B,k G E B,k F D Q,k K T D,k M D A,k A O M,k F T S,k G A I,k A O I,k L E E,k I Q G,k K F G,k E I A]), ([N E G I,P G I L,P I L Q,N B L M,P Q S T,N D J K,N A B D,P I M Q,N I L M],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D B A,k M A J,k M D E,k B J J,k E G A,k E M R,k D M Q,k F D D,k D A T,k D I E,k E M B,k B J I,k E O E,k M D B,k L J M,k G B D,k E M I,k B I A,k J D T,k F D Q,k B R Q,k E M J,k M D F,k E I I,k B O J,k G K D,k I B F,k K F O,k B M D,k E I A,k B M B,k I Q D,k I Q G,k I B B,k F J I,k E Q A,k I F R,k J B T,k D S O]),
  ([P D E F,P F L Q,P M R S,N D E I,P E J K,P E F Q,P Q S T,N I L M,N B L M],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k G O B,k G A I,k F D D,k K E G,k K F G,k E G K,k L E S,k L J M]), ([N L M R,P G I L,P I L Q,N A B D,N I L M,N D L M],[k A A D,k A A M,k A A O,k F B E,k F D D,k K D E,k L J M,k D O L,k E J I,k G F E]),
  ([P G J K,P F G J,P E F Q,P Q S T,N L Q T,P L M R,P M R S,P B D K],[k A A B,k A A R,k D L T,k I B A,k K T L,k E L E,k G S J,k L E S,k I Q R,k G I F]), ([N D F G,N D E F,P K O T,P L M R,P M R S,P Q S T,N A B D,P I L Q,P G I L,N D I J,P E F Q,N L Q T,P B D K,P F I L],[k A A A,k A A D,k A A L,k A A M,k A A O,k A A R,k D M R,k B T S,k E I I,k F B E,k D F E,k G E F,k G Q Q,k D F D,k D R S,k E F G,k M D K,k E J S,k B E A,k J K I,k G F E,k J S R,k G S J,k D O L,k F O A,k K T M,k J T T,k K S L,k E F K,k K G S,k K R S,k E I Q,k L M D]),
  ([N D E F,P G I L,P I L Q,N B L M,N I L M,P Q S T,N A B D,P I M Q,N D J K],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k D B A,k D O Q,k M A J,k M D G,k B E T,k D M Q,k B F S,k D T Q,k E K J,k E T F,k D J O,k D A T,k D B J,k D I F,k B J O,k G A Q,k K J K,k B F A,k D O O,k M D B,k B F R,k B G D,k B J L,k A F O,k F D Q,k D O S,k D Q A,k G B M,k M D A,k A K K,k A E O,k A T E,k B Q M,k M D J,k E I A,k B Q L,k G T J,k B Q K,k B O K,k M D L,k A Q T,k G E B,k G O G,k J S J,k M D F,k A J Q,k D O E,k F M T,k B I S,k K A S,k K B K,k K O R,k L M G,k E Q L,k D L F,k M B S,k E K O]), ([P G I L,N I L M,P Q S T,N B L M,P I L Q,N A B D,P I M Q,N D J K],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k M A J,k M D G,k M D M,k B E T,k D M Q,k B J O,k G A Q,k K J K,k B F A,k M D B,k B J L,k A Q Q,k F D Q,k G B M,k E I I,k A T E,k L A I,k E I A,k M D I]),
  ([N F L M,N B F J,N D E G,P F I L,P I L Q,N J M R,N B L M,N E F L],[k A A A,k A A K,k A A L,k A A M,k A A O,k A A R,k F B E,k K F G,k K T M,k E I A,k I Q E,k J B S,k F I R,k K M O,k I F O,k D S I]), ([P D E J,N B F L,P E G K,N J L M,N B F I],[k A A A,k A A K,k A A R,k A A S,k I Q E,k I R T,k I B K,k K G B,k F A Q]),
  ([N D G O,N B E J,P D G J,P I L Q,P E I L,N G K O,N D F J,N B L M,P D G I,P G K M,N A B D],[k D O L,k J D J,k L O K,k D T L,k F G R,k I F M]), ([P D E F,P B D F,P A D I,P I L Q,P I M Q,P B D I,P B D K,P J K Q,P D G J,N G K O,N B L M,P D G I,N A B D,P L R S,N I L M,P A D J,P L M O,P M O T,P L M R,P M R S,N D E G,N J M R,N D L M,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k E G F,k D K D,k L O E,k D M E,k F B E,k F D S,k J E A,k D K E,k D M B,k I Q M,k E M J,k G E M,k J D S,k K T G,k A F G,k B R R,k A E I,k B R Q,k G A I,k M D Q,k A M R,k B R G,k G K T,k L E B,k L F I,k A M O,k F Q R,k G A O,k M D R,k E I A,k I S G,k K G A,k K J T,k K Q G,k F A Q,k M D S,k K B B,k I J K,k J G D,k F J F])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P F L M,P D G K,N L Q R,N D E F,P E J K,P B E L,P L M O,P L M R,P M R S],[k A A A,k A A B,k A A I,k G S J,k K T Q,k J K J,k B I L,k F A O,k E F K,k I B I]), ([P B E F,P J O T,N I L T,N D E F,P E F I,P I L Q,N B E J],[k G G Q,k A K S,k L F B,k E F Q]),
  ([N D G O,N A B E,N D F G,N B E J,N I L T,N D E F,P E F I,P I L Q,N I Q S,N G J K,N K M R,N B L M,P D G K,N A B D],[k A A A,k A A L,k A A M,k A A O,k A A R,k A A S,k B E L,k D O L,k E K B,k L M F,k I F M,k J D J,k D T M,k D E D,k D E E,k F A Q,k F A S,k D D E,k L L B,k D D Q,k M E B,k D Q F,k G S D,k E J B,k L B O,k I F L,k D T B]), ([P B E I,P E J K,N K M R,N I Q S,N D J K,N D F G,N I L T,N D E F,N G J K,N B L M,N A B D,N L Q R,P I L Q,P L M O,P L M R,N G K O,P E I L],[k A A A,k A A L,k A A M,k A A O,k A A R,k D K K,k E I K,k A L J,k F G R,k E J S,k F B E,k F D Q,k J D Q,k F D K,k G J T,k I F M,k G J D,k D T L,k M E A,k K T M,k E F K,k M E D,k K B L,k L L B,k F A S,k D E D,k L B B,k K G R,k G G Q,k D Q D]),
  ([P D G O,P E F I,P Q S T,P E L Q,N G I L,P B D F,P I L Q,P F G K,N I L M,N F L M,N L Q R,N K M R,N B L M,N I Q S,N D J K],[k A A A,k A A E,k A A L,k A A M,k A A O,k A A R,k A A S,k E T I,k B E T,k D K J,k B F S,k D T Q,k F B E,k F D Q,k F D S,k D F E,k B F A,k F D K,k B F R,k K B L,k D M A,k L L F,k A F O,k B E S,k L L B,k K B R,k F A S,k I M K,k D E D,k L D F,k J O B,k J O R,k K T F,k J F D,k F Q D,k G E F,k G G Q,k D B B,k J T S,k F A A,k K R S,k F I O,k A D E,k D Q D,k F R T,k K G R]), ([N D G O,N B E I,N B L M,P D G J,P D G I,N D F G,N A B D],[k D M R,k D O L,k L O J,k L O K]),
  ([P E J K,N D E F,P Q S T,N G I L,P I L Q,N I L M,N B L M,N D J K,N D F G,N A B D,N I L T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k E J L,k E T I,k E T J,k D M R,k D I E,k L M J,k D M Q,k B F S,k E K J,k F B E,k F D S,k K G A,k L F L,k D J K,k D L O,k D J I,k M D B,k B F R,k L I S,k D M A,k B L F,k E J S,k L K G,k E I K,k M E E,k B L D,k M E G,k B E S,k K B L,k L L B,k F A S,k D D T,k J K J,k G S F,k K T M,k M E F,k E F K]), ([N D F G,N I L M,N B L M,P I L Q,P Q S T,N D J K,N A B D,P I M Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k D M R,k M A J,k M D O,k B E T,k D M Q,k B F S,k D T Q,k E K J,k F B E,k D F E,k D J Q,k J E A,k D I E,k D I F,k L M E,k L M F,k E J L,k E T I,k E T J,k L F L,k B F A,k D O O,k M D B,k B F R,k L I S,k D J K,k D K M,k D K R,k J R L,k E J S,k E O E,k A F O,k F D Q,k D O S,k D E A,k E K L,k L M S,k I Q O,k L L F,k E I M,k M D T,k M E I,k E I A,k A R J,k A T E,k J D E,k G B M,k L B R,k K F Q,k E F J]),
  ([N I L M,P I L Q,N B L M,P Q S T,N D J K,N A B D,P I M Q],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k D O Q,k M A J,k M D O,k M E J,k B E T,k D M Q,k B F S,k D T Q,k E K J,k E T F,k D F E,k J E A,k D I E,k E M T,k E T I,k E T J,k L F L,k J R B,k D O O,k M D B,k B F R,k L I S,k D J K,k J R L,k E O E,k E Q T,k F D Q,k D O S,k B Q I,k I Q O,k I Q Q,k J Q K,k L L F,k A Q Q,k A Q T,k A J Q,k D O E,k D D O,k E F R,k K A S,k K B K,k D A F,k F A K,k F A A,k D K B,k D G A,k M B S]), ([P D F G,P I L M,N D E I,P Q S T,N B L M,N D J K,N A B D,P I M Q,P B D F,N B E M],[k A A I,k A A K,k A A S,k M B M,k M A J,k J D B,k E G Q,k E F D,k M A S,k K E T,k A R B,k F T R,k E I R,k L A B]),
  ([P I L Q,N D J K,N B L M,N A B D,P Q S T,P I M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M A J,k M E K,k B E T,k D M Q,k B F S,k D T Q,k E K I,k F B G,k E T F,k F B E,k D J O,k E F D,k D I E,k L M E,k D G E,k M B M,k D O O,k M D B,k B F R,k B G D,k D J K,k F A L,k G F S,k D K J,k F D Q,k D O S,k D Q A,k F D K,k L L I,k A K K,k J J J,k K D D,k K D E,k L T G,k E L I,k D O E,k D O L,k A L I,k A T K,k F R J,k G B L,k G I T,k L L B,k I T E,k A L Q,k E K M,k M E L,k D K O,k E I I,k L O J,k D I L,k I A R,k B J M,k E J M,k L G G,k L G I,k A T A,k L O K,k D T L,k E I L,k E J S,k L O L,k L Q E]), ([N I J O,N E G J,P G I L],[k A A D,k A A K,k D A E,k E M R,k D A D,k G A Q,k E G E]),
  ([P D G I,P A B F,P F I M,P M R S,P L S T,P G J O,P B D G,P G I L,P I M Q],[k A A M,k A A O,k I S B,k G F I,k F D D,k F J D,k L G J,k L E J]), ([P G I M,N D E I,N I L M,P M R S,P E J K,P Q S T,P D E F,N B L M,P E G I,P I M Q,P F G I],[k K J L,k L A J,k M D I]),
  ([P A B E,P E I L,P B D K,P E J K,P L Q R,P B E F,P Q S T,P F I M,P M R S,P G J O,N I L M,P D E F,N B L M,P E G I,P I M Q,P F G I,P B D G,P G I L],[k A A G,k A A K,k A A M,k A B M,k L O E,k D L O,k G A Q,k D M E,k D L T,k D M B,k D L R,k M E Q,k A S G,k M E R,k E J Q,k L A M,k F S R,k M D I,k I L O,k L O O]), ([N D E G,P L Q R,P M R S,P I M Q,P B D K,P B E F,P Q S T,N I L M,P D E F,N B L M,P F G I,P B D G,N E F I,N D G J],[k A A D,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k A S M,k E G A,k J B O,k E J S,k F D D,k D L I,k E I A,k K G D,k L F L,k K F B,k K G A,k D S F,k E G E,k M E S,k D Q J,k G I J,k I S F,k L G J,k G L D,k L E J,k K F G,k F L B])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N G I M,P G J K,P J K Q,P L Q R,P G I L,P F G I,N B G J,N B F J,N D E K,N E G I,P D K M,P B D K],[k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k E O B,k J B D,k F D S,k K F K,k D G D,k D M A,k B M D,k E I A,k B M B,k D S O,k I F O,k I F R,k F I Q,k I L Q,k I Q D,k F S L,k K T L]), ([N D G J,P B E F,P J K Q,P F G I,P B D K,P M R S,P I M Q,P Q S T,P D E F,N B L M,N E F I,N I L Q,N A B D],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D G F,k E M E,k D O I,k J B O,k D K A,k E J S,k F D D,k J E A,k L J I,k B O J,k J D T,k K G D,k L F L,k I Q M,k E L F,k E Q A,k M E O,k E M J,k J B T,k L J M,k L J R,k J D S,k I B F,k I B G,k M E T,k G A Q,k M F A,k L A J,k G L E,k I R R,k K F O,k K J F,k E I A,k D S O,k I Q G,k I F R,k F J L]),
  ([P G I M,P D G I,N D J K,N A B D,N I L Q,P I M Q,N B L M],[k A A A,k A A G,k A A K,k A A M,k A A O,k G F I,k J S S,k J T K,k B E T,k F B E,k D O L,k J F A,k D O O,k K B L,k A K D,k L J Q,k G G L]), ([N I J O,P E I L,N B L M,N E F I,N E I J],[k A A A,k A A K,k A A R,k E L S,k E G K,k K T M,k I R S,k A M R,k A M T]),
  ([P B D G,P D G I,N I L Q,N B L M,P E G K,P L M R,P M R S,P D G J,P F I M,P I M Q,N B F J,N G K O,N E I J],[k A A A,k A A B,k A A K,k A A L,k A A R,k A A S,k D G F,k D G I,k I Q A,k D F B,k L J I,k I D Q,k F A Q,k J D J,k K F T,k K G B,k D T L,k I F Q,k F J A,k I Q F,k K T M,k F J B,k F S Q,k I R T,k I L O,k E I A,k I F M,k I S G]), ([P D E F,P F G I,P I M Q,N B L M,N D J K,N A B D,N E F I,P Q S T,P B D F],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D O Q,k L O E,k M A J,k M E M,k A I E,k B E T,k D M Q,k J B O,k B F S,k D T Q,k F B E,k F D D,k D F E,k D J O,k J E A,k D G F,k L J I,k B F A,k D O O,k M D B,k K G E,k B F R,k B G D,k I Q M,k E Q A,k F A Q,k L M O,k F D Q,k D O S,k D Q A,k E M J,k J B T,k E K K,k A K K,k J D S,k B A K,k M F B,k B E A,k J Q O,k J R I,k E O E,k D D A,k I Q K,k E G F,k K F A,k K F T,k M F E,k L J M,k L J R,k M F F,k D L Q,k A K A,k D O L,k D L R,k A T B,k K B L,k D I M,k L K S,k L L A,k F A S,k K B R,k K M O,k I M K,k J B S,k F K M,k A E S,k J I Q,k J I T,k J J A,k K L O,k K B F,k F A J,k B T M,k L E J,k B T O,k F L B,k F L J,k K F D,k K Q J,k F S Q,k J M B,k I L R]),
  ([N B D G,P F L M,P M R S,N D L M,P G K L,N D E F,N A B D,P B D K],[k A A M,k A A O,k D O J,k D O L,k F B E,k J K J,k K D E,k G S J]), ([P D G I,N A F L,N B L M,N D G O,N D F J,P E I L,P B D G,N I L Q,P J K Q,N B E J,N I L M,N B F L],[k A A A,k A A L,k A A R,k A A S,k A M Q,k I S B,k L J I,k L F L,k F A Q,k E J S,k J B K,k L O K,k L O F,k I L O]),
  ([P I J O,P E I L,P B D K,P E J K,P E G I,N D I J,N B L M,N D G O,P B D G,N I L Q,P J K Q,P I M Q,P M R S,P F I J],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k D G F,k B B Q,k F D D,k I B K,k J D Q,k K T M,k L D Q,k L J M,k E L F,k F S Q,k G L D,k G S J,k B G G,k M F J,k I Q R,k B E A,k E J L,k G I E,k E J S,k I S F,k K J L,k K E F,k E J Q,k D Q J,k L O O,k I L O]), ([N D F G,N E F I,N B L M,P I M Q,N A B D,N D J K,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k A A S,k D M R,k L O E,k M A J,k M E M,k B E T,k E I I,k D M Q,k B F S,k D J O,k E F D,k D G F,k L J I,k B F A,k M F G,k M D B,k B F R,k B G D,k F A Q,k L M O,k A Q R,k A R I,k E F K,k F D Q,k D O S,k D Q A,k D D S,k E K K,k E G A,k A T E,k E G O,k K T M,k A K K,k E I A,k A M R,k M F I,k J B K,k B E S,k M F K,k E G K,k E J I,k K E G,k I O K,k G I D]),
  ([N F I J,N E F I,P I M Q,N D J K,N A B D,N B L M,P Q S T],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k B I D,k E D K,k E F K,k E L S,k M A J,k M E M,k D M Q,k F D D,k E M J,k A I D,k D G F,k M D B,k M F G,k L J M,k F D Q,k E L M,k K T B,k F T Q,k F T S,k K T D,k L E E,k A O M,k G L T,k A O I,k I S J,k I Q G,k K F G,k E I A]), ([N E F I,N D J K,P I M Q,N A B D,N B L M,P Q S T],[k A A A,k A A B,k A A D,k M F L,k M F M,k B O F,k G O S,k J K F,k B A S]),
  ([P F G I,P L Q R,P E F I,P G I M,P I M Q,N I L Q],[k A A G,k B G L,k D B K,k L A J,k K J I,k G S K,k B I G]), ([P G I M,P B D G,P I M Q,N B L M,N D J K,N A B D,P Q S T],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k D B K,k G F I,k M A J,k M E M,k M F O,k D M Q,k F D D,k D B J,k B E D,k E J I,k E J M,k D G F,k M D B,k E J S,k L J R,k L J M,k F D Q,k J D T,k M F Q,k E I I,k M B I,k I Q L,k L T I,k E M J]),
  ([P D E F,N I L M,P E F I,N B I J],[k A A K,k A A L,k A A R,k F T T,k I Q M,k K T G,k E M J]), ([P D G J,P B D G,P F I L,N E F J,P E F I,P A D G,N B E J],[k I O R,k I F M,k F G B])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P L Q R,P G I L,P F I L,P D K M,P B D K,P Q S T,P M R S,P E F I,P F G M,N G I M,N D F G,N D E F,P G J K,P J K Q,P L R S],[k A A G,k A A M,k A A O,k A A S,k B I L,k B O O,k F D D,k G S K,k L A K,k E F G,k E I J,k L G J,k L G T,k G R T,k K K S,k J A S,k F S D,k G K A,k I L B,k I R L,k D Q S]), ([N I J O,P F J O,N F I J],[k B R A,k B R B]),
  ([P G J K,P L Q R,P D K M,P B D K,P Q S T,P M R S,P E F I,P F G M,N G I M,N D F G,N D E F,P F I L,P J K Q,P L R S,N I L M],[k A A R,k M G A,k L F L]), ([P B D G,N G K O,P F I L,N E F J,P E F I,P D G J,N B E J,N B L M,P G K M],[k M F T,k J D J,k D T L]),
  ([N E F J,N G I M,P B D F,P I M Q,N B L M,N D J K,N A B D,N B E J,P Q S T,P F I L],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D O Q,k L O E,k M A J,k M E M,k M F O,k B E T,k D M Q,k B F S,k D T Q,k E K G,k E M J,k F B E,k F D D,k D F E,k D G F,k L J I,k B I B,k B I L,k F T T,k D O O,k M D B,k B F R,k E L F,k F A Q,k L M O,k E F Q,k D K J,k F D Q,k D O S,k E K K,k L D K,k M G B,k F D K,k M B T,k L J R,k J D B,k D L Q,k G S K,k A Q R,k M G D,k D L R,k B O S,k E G D,k E J S,k D I M,k L A L,k B G M,k L L A,k M G E,k A K A,k D O L,k J L M,k K B L,k K B R,k L K S,k I M K,k F A S,k F K M,k J I R,k J I T,k J J A,k J J B,k K A D,k K B F,k F A J,k D Q D,k K R J,k G R T,k F I J,k J M R,k I R E]), ([N G I M,P F J K,P Q S T,N B L M,N A B D,P I M Q,N D J K],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k L O E,k B D D,k M E M,k M F O,k B E T,k D M Q,k B F S,k D T Q,k F B E,k F D D,k J E A,k B D F,k D O A,k D G F,k L J I,k G R I,k L R L,k B F A,k D O O,k L M T,k B F R,k A F G,k K T G,k M F S,k E L F,k F A Q,k L M O,k D K J,k F D Q,k D E S,k D O S,k B I L,k A R J,k E K K,k F D K,k M B T,k E I A,k J D B,k J D Q,k M G F,k K G L,k K I A,k A L R,k A L K,k A L T,k I R E,k E I O,k L J M,k L J R,k B M R,k G S K,k M G D,k B M S,k E J S,k B E A,k M E G,k B E S,k J S D,k J M S,k I I T,k G R T,k F I M,k K B G,k J F G]),
  ([P G I M,N D J K,N B L M,P I M Q,N A B D,P Q S T],[k M E M,k M F R,k M F D,k D O G]), ([N J M Q,P F G J,N D L M,N A B D,N B L M,P D F J],[k A A S,k E S I,k F A J,k J D E,k J Q K,k D M R]),
  ([N D F G,N G K O,N D E F,P M R S,P D F I,P D F J,N F K O,N I L M,N J L M,N B L M,P F K M,P G K M,N A B D],[k A A A,k A A M,k A A O,k A A R,k A A S,k E I K,k E F R,k D M R,k F B E,k D F E,k J D R,k K T F,k J D M,k J D D,k J D E,k J D F,k G E G,k E R S,k B D R,k L L A,k L B R,k B B L,k D R A,k E D J,k L O J,k A B O,k K G K,k F I A]), ([N G J K,N I L T,P B D J,P Q S T,N I L Q,N D I J,N B L M,P F G M,N A B D,N D L M,N D E F,P D F J,N F K O,N I L M],[k A A A,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k B B O,k D M Q,k D D B,k E Q T,k E T F,k D F E,k J E A,k L J I,k M D B,k D D A,k M G J,k D F I,k E S M,k F A Q,k F D Q,k M G K,k G O O,k G O R,k I Q Q,k J Q L,k D D M,k D O E,k E A S,k F A K,k K A R,k I M L,k L K L,k D L T,k F K O,k D L R,k J J A,k D I M,k K B O,k L L A]),
  ([N D J K,N A B D,P Q S T,P I M Q,N B L M],[k A A A,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k D O Q,k M A J,k M E M,k M F O,k M G I,k B E T,k D M Q,k B F S,k E T F,k D J O,k J E A,k D G F,k L J I,k M G G,k B F A,k M D B,k B F R,k B G D,k M F S,k F A Q,k B S L,k E J B,k F D Q,k D O S,k D Q A,k B S K,k M B T,k A K K,k M G L,k B E I,k D B R,k J Q O,k L F L,k A K A,k B Q A,k B B D,k J D E,k M B I,k D O E,k L G S,k K B K]), ([P F G I,P F G M,P D F G,N I L Q,N D E G,P G I L,P G J K,P B F G],[k A A E,k A A K,k A A M,k A A O,k A A R,k A A S,k A Q T,k G O I,k J K Q,k F D D,k F D E,k F B I,k G D J,k G D M,k K I D,k E G E,k M E O,k L G T,k L J R,k K K S,k B M T]),
  ([P F G M,N I L Q,P I M Q,P D F I,N A B D,P D F G,P G I L,P G J K,P B F G,N B L M,P E F M],[k A A D,k A A G,k A A K,k A A M,k A A O,k A M G,k B G S,k F D D,k A M R,k J B Q,k B Q J,k M G O,k B O M,k E A Q,k E Q I,k J T J,k I I R,k L J R,k G G L]), ([P G I M,P B D I,P Q S T,P I M Q,P D G L,P D J O,P L Q R,N D L Q,P E G I,P M R S],[k A A D,k A A G,k A A M,k A A O,k J T K,k K L E,k G T A,k F D D,k D T J,k B A Q,k G K A,k K B I,k J T R,k I J A,k J F G,k F I M]),
  ([P B D L,N D E G,P L Q R,P D J O,P E I L,P M R S,P F K M,P D F K,P G M Q,P G J K,P L M R,P G I L,N F G I,P D J K,P Q S T,P I M Q,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k J L R,k G G K,k L O B,k J K L,k E G A,k D L O,k G G L,k D M E,k E T F,k J Q O,k J Q Q,k G T J,k D L T,k D M B,k D O I,k D O M,k J O I,k D L R,k M G R,k E Q S,k J O F,k K T B,k D G D,k I R G,k B D G,k G J O,k G K A,k B D M,k J M J,k K I D,k K L L,k G D O,k D S F,k J M A,k K R L,k I K A,k K A O,k F K M,k J I S]), ([N D E G,P L Q R,P G J K,N A B D,P D J O,P E I L,P M R S,P F K M,P D F K,P G M Q,P L M R,P G I L,N F G I,P D J K,P Q S T,P I M Q,P B J K],[k A A A,k A A B,k A A K,k A A R,k I A E,k M G S,k J B G,k A J A,k A K D,k J L D,k D O M])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N D E L,P L Q R,P Q R T,P D E G,P L M R,P M R S,N E I J,P D J K,P D I L],[k A A R,k A A S,k A T A,k A T J,k J M M,k D L J,k D S J,k K Q T,k K J G,k F M A,k L J E]), ([P G L M,P B D I,P D J O,P I M Q,P M R S,N E L S,P D J K,P E I L,P L Q R,P G I M,P L M R,N B L M],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k D E J,k G L T,k G T J,k A O M,k F D D,k D E K,k I S K,k B J T,k A O I,k J M E,k D R F,k K Q R,k F J O,k K B I,k J G M]),
  ([N F G I,P G M Q,P Q S T,P M R S,N B L M,N A B D,P G J K,P D F K,P I M Q,N I L Q,N I L M],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M G M,k E Q Q,k E Q I,k D M Q,k E T F,k F D D,k L J I,k J D L,k J O S,k L J M,k L J R,k E Q A,k E S M,k A B J,k A I Q,k A I R,k D O R,k D L Q,k J B T,k J D F,k D R M,k E D T,k D L R,k A R M,k A I D,k D O E,k K G A,k M G T,k A I J,k A S L,k A S Q,k G A Q,k B E B,k B J I,k E A F,k K F J,k D O M,k M I A,k G F I,k G D O,k D T J,k M I B,k J O I,k K F L,k F O T,k A G E,k L I J,k K B E,k J I T,k F K M,k A D D,k I J T,k D Q I,k D S J,k K M D,k G B S]), ([N I L Q,N I L M,P Q S T,N A B D,P G J K,P D F G,P E F I,N B L M,P D F K,P I M Q,P M R S,P D F I,P B F G,P E F M],[k A A A,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k D G I,k M G M,k D M Q,k E T F,k F D D,k F D S,k I D F,k L F L,k L J I,k J D L,k D K J,k M G Q,k E S M,k A I R,k F D K,k E R G,k J D F,k M I D,k D O E,k B G L,k J K Q,k G A Q,k G D J,k G D M,k J L R,k K I D,k K O M,k A S O,k D S F,k M E O,k E B A,k D O I,k L J R,k I K L,k D L Q,k F K M,k D L R,k J I S,k F M R,k K A O,k K R L]),
  ([P E G I,P K O T,N F G I,N E Q S,P G I R,N E L M],[k A A D,k A A O,k A A R,k K S B,k E Q G,k L M D,k D F D,k E Q J,k K I B]), ([P D E L,P L M R,P Q S T,P M R S,P E J K,P G L Q,N F G I,P D J O,N B L M,N A B D,N D E J,N D E I,P E I M,P G J K,P E F J,P E L Q,P D L Q],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k G O E,k B A R,k E Q I,k G O F,k E Q O,k J G K,k E T F,k F D D,k K I A,k K I D,k K I E,k G D S,k L J R,k B S L,k E S B,k A S O,k D S J,k B D O,k D O I,k G F E,k K A J,k M I F,k E G A,k F L L,k K F O,k G L T,k L I R,k I J O,k F J Q]),
  ([N E I L,P E F G,P F G K,P E J K],[k A A E,k A A I,k A A R,k K E M,k K G A,k F A L,k D G E]), ([N E L M,P E I L,P F G J,P D F G,P F G K,P E F G],[k A A A,k A A K,k A A R,k A A S,k K G R,k K I E,k F A Q,k J K B,k L J I,k G B M]),
  ([N G J K,P D F G,N B L M,N A B D,N B D J],[k A A A,k A A B,k A A K,k A A L,k A A R,k A A S,k A I Q,k A I R,k D D B,k D J M,k E J S,k E Q T,k E F D,k E D T,k D D A,k D D J,k A S L,k I F K,k A Q T,k E A S,k E A T,k M I I,k G O Q,k M I J,k A L R,k B K L,k G D J,k J B I,k J K S,k J K B,k D D R,k G T M,k F A Q]), ([P E I J,P A D G,P B D I,P I M Q,N B E L,P Q S T,P D J O,P D J K,P G I M,P L M R,P I J O,P I J T],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k K E K,k B J I,k F D D,k G T O,k B J J,k K O S,k F D Q,k G T A,k G T J,k K B I,k J O J,k J F G,k I J A,k F I M]),
  ([P E G I,P A B E,P I M Q,P D J O,P B D I,P Q S T,P G I M,P E L M,P L M R,P G I Q],[k A A A,k A A G,k A A M,k A A O,k A A R,k G T B,k F D D,k L K I,k F D Q,k G T A,k K S L,k K B I,k F I O,k J F G]), ([P M R S,P D I L,P B D I,P I J O,P A B E,P Q S T,P L M R,P D E G,N E I J,P D J K,P E L M],[k A A G,k A A M,k A A O,k G O E,k K S L,k D M Q,k F D D,k F I O,k M I A,k J F F,k L J R]),
  ([P K M R,P B D I,P D J K],[k A A A,k A A G,k A A R,k A A S,k L K I,k D L B,k G G D,k J T I]), ([P L M R,P B D I,P Q S T,P D J K,P E L M,P I M Q,P D J O,N B E I,N B E L,P B D G,P G J K,P E I L],[k A A D,k A A G,k A A M,k A A O,k A A R,k M I Q,k D M Q,k F D D,k F D Q,k L M T,k I A E,k D K F,k J O S,k L F L,k I R G,k D T J,k E J I,k E J J,k J O G,k J S E,k M I L,k D Q L,k M I M,k M I O,k E G A]),
  ([N L M R,N A B D,N B L M,P D J O],[k A A M,k A A O,k D R Q,k F D D,k A B K,k K D F,k A K K,k A K L]), ([P G J K,P E I L,P Q S T,P D J K,P L M R,P I M Q,P D J O,P B D I,P E L M,N A B D],[k A A B,k A A K,k A A O,k M I Q,k G D K,k F D Q,k J L B,k G J T,k D O I,k A L J,k M I R])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P E I L,N B E Q,N B L M,P Q S T,P I M Q,P B D I,P E L M,N A B D],[k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k J F G,k A L R,k B K L,k M G M,k D M Q,k D M K,k F B L,k F D D,k A L T,k J B J,k M I Q,k L M T,k F B M,k A B J,k D O R,k F D Q,k D J E,k D R M,k K B I,k M I S,k J F I,k J F T,k K Q J,k I A E,k M I T,k B F B,k F A Q,k J O S,k A O L,k B E J,k M I K,k D D S,k J F F,k J F R,k D M R,k L J R,k E I K,k D L Q,k K T F,k D L R,k I R E,k J M S,k L E J,k B T J,k G E T,k B T I,k J O B,k G A O,k G S J,k J K J]), ([P A B E,P E L M,N B L M,P I M Q,P B D I,P Q S T,N A B D],[k A A I,k A A O,k A A R,k A L R,k M G M,k J B J,k M I Q,k D O R,k F D Q,k M I S,k K R G,k K S L,k B O D,k F I O,k B O B,k M J A,k B L S,k E D R,k A L L,k F I B,k J J T,k D J J]),
  ([P E L M,N E I J,N B L M,P I M Q,P Q S T,N A B D],[k A A A,k A A B,k A A I,k A A K,k A L R,k J D A,k A L T,k J L D,k D O M,k M J B,k A D G,k D Q L,k D R O,k A L J,k K I M]), ([N G J K,N A B E,P D J K,P E F I,N B L M,P F K M,N B I Q,N A B D,N E I L],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k K I G,k D D B,k E E M,k E Q T,k D M K,k E T F,k F B E,k J D L,k D D A,k D M L,k A I Q,k A J R,k D O R,k I F K,k M I K,k B T L,k D Q O,k D O L,k M I S,k E A S,k D M R,k K G A,k M I I,k A J J,k J I F,k D G B,k D Q D,k E E J,k B B L,k B S B,k L T I,k L D J,k E F T,k J I M]),
  ([N A B E,N B L Q,P D J K,P M R S,P I S T,N B I Q,N A B D,N E I L,N B L M,P F K M],[k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k D Q M,k J K M,k B L B,k F D D,k J D L,k A I K,k J B R,k A I Q,k D O R,k E O L,k D Q O,k D Q Q,k M I S,k A Q J,k J I I,k K G A,k K O I,k A Q F,k B F J,k D G B,k D G E,k F T L,k I B T,k I D D,k J I B,k B L L,k E M D,k D A S,k E J M,k D S S,k M J E,k D B I,k J L K,k K E Q,k D O I,k D Q J,k G F K,k J E I,k L I G,k B E Q,k E O G,k L G T,k I M G,k J I O,k E G I]), ([P B D G,N E I S,P M R S,P D J K,P D J O,N B I L,N B L Q,P E J K,P L M R,P I S T,P D G I,N B I Q],[k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k G F K,k J E I,k F D D,k L I G,k B E Q,k K F O,k L G T,k I S Q,k J I G,k J L S,k K A Q,k K R E]),
  ([N E I L,N D L M,N B L M,N A B D,P D J K,P D E L,P Q S T,P B D I],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k A T O,k M I Q,k B L B,k E A K,k F B E,k F D D,k J D L,k E F D,k F D Q,k A I Q,k D O R,k E D T,k K D F,k K G A,k A Q D,k D G B,k D G E,k G F S,k G M L,k I B T,k I D D,k L L I,k B L L,k D R L,k J E O,k D R O,k B R O,k E M D,k E J M,k D J K,k F R Q,k F K I,k B A J,k B S B,k D J J,k K K Q,k J I A,k K O I,k G D B,k E S M,k K O E,k J I B,k F K M,k J T M,k M J F,k M J G,k F I L,k D O I,k D O L,k J L K,k M I K,k D M R,k A J J,k J E D,k E E J,k B B L,k L T I,k L D J,k E F T,k J I E,k K R B,k K A E]), ([P L Q R,P A B L,P E F M,P D J O,P D E L,P B D F,P F M Q,P Q S T,P M R S],[k A A G,k A A K,k A A M,k A A O,k D L O,k F K M,k F D D,k D L T,k J I R,k D L R,k K A F,k G D O,k K R J]),
  ([N L Q R,P E F I,P K O T,N F I K,P D J O,P Q S T,P B D F,P F I L,P D E L,P I J O],[k A A K,k A A M,k A A O,k F D D,k K D I,k L J R,k B A O,k G E F,k G D S,k E I Q,k K A A,k L M D,k K R S]), ([N D E F,P B D F,P D J K,P E I L,P I M Q,P Q S T,P D J O,P M R S,P B E L,P K O T,P F I L,N E L M,N E F J,N E F G],[k A A A,k A A E,k A A G,k A A M,k A A O,k A A R,k A A S,k D S A,k E F Q,k E F J,k D M Q,k F B E,k D F E,k G Q O,k J L O,k J M M,k L D J,k D F D,k D K J,k B J D,k F D K,k K T M,k F M Q,k E F K,k M G B,k K G S,k M J K,k B M T,k D L Q,k M J J,k K L A,k D L R,k I K A,k L B G,k F M R,k J M E,k K R O]),
  ([N D E I,N A B L,P D E L,P L Q R,P E J K,P J K Q,P D E F,P Q S T,P B E I,P I M Q,N E I J,P D J K],[k A A O,k A A R,k A A S,k A I M,k D S J,k J M E,k D L I,k M I Q,k I J S,k J G G,k F D Q,k K F G,k G L D,k L E S,k I J J,k F J G]), ([N A B L,P L Q R,P F I M,P L M R,P E I L,P I M Q,P D E L,P M R S,P J K Q,P D E F,P Q S T,N E I J,P D J K,N B E J,P B E L],[k A A A,k A A K,k A A L,k A A M,k A A O,k A A R,k A D F,k E D T,k F D D,k D Q L,k D Q Q,k M J M,k G B S,k I R S,k K M G,k A D M,k G L D,k G K O,k K T M,k D R B]),
  ([P L Q R,P B D F,P D J K,P E I L,P L M R,P D G K,P F I M,P D J O,P I M Q,P B D I,P D E L,P J K Q,P D E F,P Q S T,N E I J,N B E J,P B E L],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k M I Q,k D L O,k I A F,k F D D,k F D Q,k D L T,k L J I,k M J O,k D L R,k E Q A,k F A Q,k F K L,k F K M,k G D O,k J B T,k J I T,k A S S,k K B I,k K R O,k L E J,k J M D,k G A J,k I R S,k K F E,k G L D]), ([N B D G,N E I J,P Q S T,P I M Q,N B L M,N A B D],[k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D O I,k D O J,k M G M,k M J D,k F D D,k J D L,k J M M,k A I Q,k A I R,k D O R,k A J A,k E D T,k A S O,k A T F,k M I S,k A I T,k K I D,k D O M,k F A D,k M I K,k M I Q,k D M R,k D L A,k F D Q,k A J J,k F A E,k G G K,k E E J,k M J I,k K I A,k A T K,k I A E,k B G M,k K T G,k M J L,k F T T,k K F B,k K I T,k M F E,k M J Q,k L J R,k B R Q,k G B M,k J G D,k G A I,k D S J,k K F G,k G L D,k L E S,k I J J,k F J G]),
  ([P F L M,P A D E,P D E L,P B F Q,P Q S T,P L M R,P M R S],[k G L D,k L E S,k I J J,k F J G]), ([P D E F,P I L Q,P E F Q,P E F L,N D E I],[k A A K,k A R B,k G A I,k J S A,k B R Q])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N L Q R,P B D G,P Q S T,N A B D,P D E L,N B L M,N E I J,P D J K,P E I L,P I J O],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k A T K,k A J A,k F D D,k J D L,k E F D,k A K E,k L J R,k A I Q,k A I R,k A J R,k D O R,k M B M,k B L F,k G B M,k E D T,k A T F,k E E M,k K D I,k M I S,k B L D,k D S J,k J M E,k D O M,k L F L,k J G B,k M I Q,k D B A,k G F E,k F D Q,k D A T,k D T J,k M J S,k K F G,k K T L,k K T M,k B J G,k M J T,k E F G,k E F K,k G Q Q,k E I I,k M I G,k A R K,k E F O,k D M T,k G E B,k K T D,k M B K,k F O R,k A S T]), ([N I M R,P E F I,N A B D,N I L Q,P Q S T,N B L M,N I L M,P I M Q,P M R S,P E F M,P B D G,N F G O,N F I M],[k A A L,k A A M,k A A O,k A A R,k M G M,k E I T,k F B O,k F D D,k J D L,k L B J,k L B I,k A J R,k D O R,k E E M,k B D O,k B B M,k B D R,k A J F,k M I E]),
  ([P I M R,P B D G,P L Q R,P D J O,P E I L,P M R S,N E L S,N E G J,P D J K,P G I L,P E J K,P L S T,P L M R],[k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k K R O,k F D D,k J M E,k I S K,k G L T,k J O J,k G F O,k L I J,k K F K,k G A Q,k D S F,k E G E,k J L S,k I K A,k L G T,k K R L,k F K M,k K A Q,k J I S]), ([N E I J,N A B D,P Q S T,N B L M,P I M Q],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M G M,k M J D,k M J R,k D M Q,k F B E,k F D D,k J D L,k J M M,k L M T,k A I Q,k A I R,k A J R,k D O R,k A J A,k D E S,k E D T,k A T F,k E E M,k M I S,k A I T,k D O M,k K I D,k M I Q,k D K J,k D L A,k F D Q,k F D K,k G G K,k G D M,k M J I,k A T K,k I A E,k G G A,k L F L,k M E O,k M K A,k B M T,k D G T,k D L Q,k D L R,k G D O,k M K D,k K B I,k J G E,k J I T,k F K M,k A D F,k I M O,k D Q L,k D Q Q,k E B J,k K M G,k G B S,k D S J,k M J M,k M J S,k J L O,k K T L,k K T M,k E F G,k E F K,k K K T,k K L A,k M K B]),
  ([N A B D,N B L M,P Q S T,P I M Q],[k A A A,k A A B,k A A K,k A A O,k A A R,k A A S,k M G M,k M K E,k E F D,k J D L,k G T M,k G T O,k K E G,k K E R,k K I E,k D O R,k F A Q,k F D Q,k A L R,k G D J,k M I S,k A L T,k J L D,k G S J,k I A E,k D O M,k J O D,k K T M,k M I T,k M J B,k M I K,k I I T,k D M R,k D T A,k D T D,k K T F,k I R E]), ([P E L M,N D F G,N G K O,N I L M,P M R S,P D J M,P A B D,P I M Q,P D J K,P Q S T,N F I J,P B G J,P D F L,P L M R],[k A A K,k A A M,k A A O,k A A R,k A A S,k E I K,k F S B,k K S L,k F B E,k J O S,k I K R,k B O D,k F F G,k I K T,k E B M,k E B O,k B O B,k J T E,k J S L,k F F I,k F A Q,k L B G,k K E A,k K T F,k K D T,k L B R,k I L F,k J A A,k J A B,k F A J,k D R I,k J S M,k I G F]),
  ([N D F G,P E I M,N D E F,P M R S,P I M Q,P E J K,P A B D,P D J K,N G K O,N I L M,P D J M,P Q S T,N F I J,P B G J,P D F L,P L M R],[k A A K,k A A M,k A A O,k A A R,k A A S,k E I K,k E F K,k M K G,k A B D,k F B E,k J M M,k F I A,k F E T,k F F A,k A K Q,k K L A,k K L M,k K R O,k F A Q,k L B G,k K G R,k E D J]), ([P E I L,N D E F,N G K O,P A B D,N D E M,P L M R,P M R S,P F G J,P I M Q,P E J K,P D J K,P D J M,P Q S T,N F I J,P B G J,P D F L],[k A A A,k A A K,k A A R,k A A S,k I A E,k F E K,k J Q F,k J O S,k J M E,k M K I,k J K B,k G T M,k K I E,k F A Q,k F S B,k J Q B,k I K T,k E E E,k I O Q]),
  ([N E I L,P D J K,P A B D,P L M R,P M R S,P E J K],[k A A B,k A A I,k A A K,k A A R,k J K M,k K G A,k F E O,k D G E,k F T L,k K R G,k I M E,k E I F]), ([N E L M,P D J O,P A B D,P I M Q,P M R S,P L M R],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k A B D,k B F S,k E Q F,k F B E,k F D D,k K I E,k F F Q,k J M M,k F F E,k A I Q,k F E T,k F F A,k I L L,k I M B,k B A J,k E D T,k F S Q,k F T D,k K O I,k M K K,k K F G,k K T M,k K F O,k F F D,k F E K,k F E B,k F E G,k J T M,k J M E,k E F K,k E G A,k J L S,k F I L,k K R O,k K L A,k K L E,k A L D,k L B G,k L B I,k L G J,k B D O,k E D O,k B B M,k K I D,k J K B,k E Q T]),
  ([N G J K,N D E M,P A B D,P L M R,P M R S,N D E F,P I M Q,P E J K,P D J K,P D J M,P Q S T],[k A A A,k A A B,k A A L,k A A R,k M K K,k J K K,k D D B,k E E M,k E Q T,k G S J,k D D A,k J O D,k K T M,k M K J]), ([P I M R,N F G J,P M R S,P G I L,P A B D,P D I L,P D J K,P L M R,N D G J,P Q S T,P E I M,P E F I],[k A A D,k A A K,k A A L,k A A M,k A A R,k A A S,k D J B,k F R M,k K Q R,k K R O,k K S K,k G R T,k F B O,k D J A,k F E J,k F F A,k B O D,k F F G,k J M T,k E G A,k J M M,k B O B,k J T E,k I E T,k G T A,k F S B,k F F I,k E S M,k E B L,k J O G,k I K T,k K D T,k J K Q,k I L G,k K D Q,k I T T,k K T B,k L A Q,k E E J,k D R E,k I G I]),
  ([P E L M,N I M O,P I M Q,P D J K,P A B D,P L M R,P M R S,P G I L,N F G J,P Q S T,P D F L],[k A A B,k A A D,k A A K,k A A R,k F S B,k G O E,k K Q T,k K S L,k I K R,k F E J,k F F G,k E B L,k J K L,k J K Q,k G T J,k E Q S,k J O J,k J S S,k I K S,k E D A]), ([N D E F,P G J K,P A B D,P E J K,P M R S,P L M R,P I M Q,P D J K,P Q S T],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k M K K,k J K K,k F B L,k F D D,k F E K,k I A E,k G S J,k J M E,k J O S,k L F L,k J O D,k K T L,k K T M,k B L O,k E F K,k B L M,k F F D,k J Q E,k M K O,k D I O,k M K Q,k J M M,k K I D,k F E T,k I M B,k F T D,k K F O,k F E G,k E G A,k E G E,k K L E,k L G J]),
  ([P D E F,P D J K,P A B D,P L M R,P M R S,P E J K],[k A A K,k A A R,k F E B,k F E E,k K F G,k K Q M,k F S Q,k J M M,k I L L]), ([P D J K,P M R S,P L M R,P I M Q,P Q S T,N B L M],[k A A K,k A A L,k A A R,k M K F,k B F Q,k J D L,k A I Q,k E D T,k M K K,k M K S,k F E K,k M K R,k J M E,k M K M,k B L O,k F F D,k B L M])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N D F G,P A E G,P B D J,P A B D,P G I L,P E F G,N F G M,N D G J],[k A A D,k A A L,k A A M,k A A O,k A A R,k E I M,k B B D,k E I I,k F D S,k E J B,k F Q J,k F R G,k I G K,k K G I]), ([P F G I,P D F G,N D G I],[k B B B,k B B A]),
  ([P G J K,N G I M,P B D J,P A B D,N E L S,P M R S,N E L Q,P F K M,P J O S,N D E F,N D E G,N F L M,N E L M,N I L M,N D E M,N B L M],[k A A K,k A A L,k A A M,k A A R,k A A S,k E G B,k A B D,k D K G,k F B O,k J D T,k J Q E,k K I D,k K T L,k L F L,k A J S,k E G E,k I G M,k E F G,k F G G,k F F L,k L G T,k L I D,k J O F,k K K S,k D J A,k M L A,k F R E,k M L B,k K T B,k L A Q,k E J B,k E B R,k I O S]), ([P D E L,N D E I,N E L M,N B L M,P M R S,N D E F,N I L M,P B D J,P A B D,P J O S,N D E G,P I M Q,P L M R,P E J K],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k A R Q,k F F Q,k E G A,k A B D,k F E T,k F F A,k F B E,k B M A,k J E A,k K I E,k G Q E,k E K G,k K L E,k K L M,k K R R,k A K B,k I G Q,k K T M,k E S M,k F A Q,k F F O,k E F K,k A T Q,k K L A,k M L D,k B J Q,k E J S,k E Q T,k K L G,k J K B,k E I K,k K G R,k K T F,k E F J,k F G B,k L B G,k L B R,k F R M,k J L T,k J M D,k E J B,k E D D,k K G L,k I O R]),
  ([P F J K,P E F I,P I M Q,N G K O,P A B D,P B D J,P D G J,N E L M,N I L M,N B L M],[k A A A,k A A K,k A A R,k A A S,k A B D,k J D S,k K I A,k K T G,k A J K,k I G K,k F G B,k F F J,k F Q K,k F Q O,k I O R,k L J I,k E D D,k F A Q,k J M S]), ([N G K M,N F J K,N D F G,P A E I,P Q S T,P A B D,P E J K,N K M R],[k A A A,k A A L,k A A M,k A A O,k A A R,k A A S,k D E D,k E J B,k F B E,k F A Q,k F A S,k F R R,k K K Q,k I I I,k F R Q,k E B M,k L L B,k L B O]),
  ([N F J K,N G K O,P A B D,N D F G,N I L M,N E L M,N D E L,P A E I,P Q S T,P E J K,N K M R,N D I J],[k A A L,k E I K,k M L G,k B S L,k E J B,k J M L,k K T F,k B S K,k B B O,k B B I,k F F J,k E B R]), ([N G J K,N D F G,N D E L,N D E F,P I M Q,P B D J,N I L M,N B L M,N E L M,P Q S T,P E J K,N K M R,N D I J],[k A A A,k A A B,k A A L,k A A R,k A A S,k M K F,k D D B,k E J S,k K I E,k D D A,k B E A,k I G Q,k M L I,k M L F,k E F K,k F S G,k I B K,k I F F,k F A Q,k E D D,k J M L]),
  ([N D F G,P E G I,P L M R,P M R S,N E L M,N D E F,N I L M,N D E M,N D E L,P I M Q,N B L M,P Q S T,P E J K],[k A A A,k A A B,k A A D,k A A L,k A A M,k A A R,k E I F,k L O E,k M K F,k M K T,k J L D,k E I I,k D M E,k I A K,k E D I,k D M B,k M L J,k J L B,k K I D,k L F L,k B B D,k I G M,k E J B,k I L T,k K I A,k F S L,k I G K,k K T L,k F Q J,k E F G]), ([P E I L,N E L M,P I M Q,P M R S,P L M R,N D E F,N B L M,P Q S T,P E J K],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k I A E,k M K F,k M K T,k D M O,k F D D,k J E A,k K I E,k A B D,k F E K,k M K L,k E D I,k E K G,k D M M,k E G K,k A K B,k I G Q,k I I E,k E L B,k F F O,k A G I,k A T Q,k A G G,k A G S,k F T D,k K F O,k F E G,k E G A,k M L E,k M L K,k J K B,k E Q T,k K I D,k L F L,k I G M,k F G G,k J K Q,k F Q T,k F R D,k L J I,k L J R,k K T B,k E S M,k F S D,k B I S,k E J B,k J M J,k K L B,k I O S,k E B R]),
  ([N E L M,P E J K,P M R S,P L M R,P I M Q,N D E F,N B L M,P Q S T],[k A A I,k A A K,k A A R,k M K F,k M L L,k K G A,k D G E,k F T L,k E I F,k I M E]), ([N F J K,N D F K,P A B D,N A E J],[k A A L,k B S L,k E J B,k B S K,k I I I,k E B R]),
  ([P G J K,N A E L,P B D J,P A B D,P F G I,N F L M,N I L M],[k A A R,k K T L,k L F L,k I G T,k I L I]), ([P E J K,N D E F,P M R S,P I M Q,P L M R,N B L M,P Q S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k A A S,k L O E,k M K F,k M K T,k M L M,k B L T,k D M E,k J E A,k D T Q,k E D I,k F S B,k K Q T,k K R G,k I A O,k D M B,k A K B,k A G J,k I L A,k F E J,k F E O,k I K T,k E K Q,k E G A,k E G Q,k D G E,k A G I,k B J K,k I G Q,k G T G,k G T M,k K E G,k E S M,k F A Q,k G S F,k J O O,k J O R,k M L O,k B D F,k K T D,k A F G,k I L E,k E I I,k M L Q,k D D B,k E J S,k D D A,k I I J,k E D D]),
  ([N D E F,P M R S,P I M Q,P L M R,N B L M,P Q S T],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A R,k A A S,k M K F,k M K T,k M L R,k D F B,k B K B,k E I A,k I D Q,k B K D,k A R J,k F E R,k I I K,k J R E,k B K E,k E O O,k F T G,k B S K,k D G E,k E S M,k E F R,k K F R]), ([N G J K,N E G K,N B I J],[k A A K,k A A L,k D D B,k E O E,k D D A,k I Q O,k E G F])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P D E J,P A B F,P F G I,N I L M,N B I J,P L M R,P M R S,P A B D,N D I J],[k A A A,k A A B,k A A K,k A A R,k A A S,k A T E,k I I K,k F E K,k F E L,k I F E,k F T G,k E O L,k F S G,k F A Q,k I Q E,k K F T,k F J A,k M L T,k K T K,k L F L,k I Q D,k F I Q]), ([P G J K,P B D J,P A B D,N A F L,P E G I,N E L M,N I L M],[k A A R,k K I D,k L F L,k I G M,k I L T]),
  ([P M R S,P L M R,P I M Q,N B L M,P Q S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A R,k A A S,k M K F,k M K T,k M L S,k J E A,k B E T,k E D I,k E K G,k F D T,k F E A,k F E B,k F E D,k F E E,k I E A,k B F A,k E L M,k E M D,k K Q M,k B O J,k I B T,k I B F,k M M A,k E I A,k K F G,k K F O,k K J T,k F S Q,k F E G,k F A Q,k I L L,k I M A,k E G A,k J M L,k M M B,k B J Q,k E J S,k K J M,k I I J,k E D D]), ([P K M R,P A B D,P Q S T],[k A A A,k A A G,k A A K,k A A L,k A A R,k A A S,k F T I,k G T O,k L K I,k D L B,k I I K,k E I A,k K K Q,k K Q B,k F R O,k F F F,k I G Q,k J T E,k E D I]),
  ([P F L M,N I J O,P A B D,P B D I,P E F L,N D L M,N I L M],[k A A A,k A A B,k A A S,k B D S,k B R J,k E L J,k B B T,k F Q Q,k E I O,k I E K,k G R I]), ([N I L M,P E J K,N L M R,P J R S,P Q S T,P I M Q,P F G I,P J K Q,P A B D],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k E E Q,k E O K,k E R M,k E T J,k L J G,k F B E,k F D D,k F E K,k L J M,k E G K,k K E G,k K I E,k F E S,k J K Q,k J L D,k E D F,k A K D,k F F T,k M M F,k K T M,k L D B,k E I O,k E B M,k F F J]),
  ([N A E I,N D E L,P F G J,N L M R,N F G O,P A B D,P D F I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A S,k I E T,k D F B,k I E S,k F B G,k F D E,k E B M,k D L G,k J K B,k J K R,k G T Q,k F A F]), ([N E I L,P E F G,N L M R,P A B D,P F G J,P E J L],[k A A E,k A A I,k A A K,k A A S,k K E L,k E G Q,k F D E,k F A G,k F E M,k K K R]),
  ([N F L M,P I L M,P F G J,N L M R,P A B D,P E J L,P E J K],[k A A I,k A A K,k A A M,k A A O,k A A S,k B R I,k E M O,k D G B,k F B E,k E S T,k F E B,k E I S,k L D B,k E F J,k M M J,k F R J,k K L K,k M M I,k F E T]), ([P D E I,P I L M,P D G J,N L M R,P A B D,P F L M,P E J L],[k A A E,k A A I,k A A K,k A A S,k D G E,k F E M,k I F E,k F D E,k F S I,k K K L,k K K R,k E M D,k F A F,k F E A,k J K I]),
  ([N F I L,P E I L,P Q S T,P F L M,P F G J,N L M R,N D E L,P A B D,N A E I],[k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k D K L,k B R O,k E I R,k F B E,k F D E,k F D K,k B R M,k I E T,k M M I,k E B S,k L B D,k J S Q,k K S I,k F F G]), ([P D E J,N L M R,P A B D],[k A A A,k A A B,k A A E,k A A K,k A A S,k D F B,k F E R,k I I K,k F D E,k E O Q,k F T J]),
  ([P E F L,P F I J,P I L M,P Q S T,N D I J,P A B D,N E F I,P F L M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k I B J,k F D D,k F D E,k F D K,k F Q Q,k I E K,k E D F,k E D G,k L D M,k J T A,k K R T,k F F G]), ([N E F L,N A E I,P A B D,N D E F],[k A A A,k A A B,k A A L,k J K K,k K E G,k E D I,k I G Q]),
  ([N E F I,P I L M,P Q S T,N D I J,P A B D,P E F L,P F L M,N D E F],[k M M Q,k E F K]), ([P I L M,P E I L,P Q S T,P F L M,N L M R,N D E L,P A B D,P A B F],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k J L D,k F D D,k F D E,k F R J,k K J R,k K K F,k F E D,k F E I,k M M R,k E G A,k F Q Q,k M M S,k G S O,k G R K,k D A S,k E Q O,k M M M,k D A R,k I F B,k D T R,k E E D,k E E F,k L G O,k G R F])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N D E I,P F L M,P A B D,N L M R,P Q S T,N D E L,P A B F],[k A A A,k A A B,k A A E,k A A I,k A A M,k A A O,k A A S,k J L D,k E G Q,k F D D,k F D E,k M M T,k E E Q,k L J M,k E D F,k E G K,k A K D,k K E G,k F F T,k M M F]), ([P F L M,N D E L,P Q S T,P I M Q,N B L M],[k A A I,k A A K,k A A M,k A A O,k A A S,k A M R,k M K F,k F B G,k E F D,k A M T,k M M E,k F D Q,k M M D,k D L G,k D R Q,k A D O,k M O A,k A T J,k F E M,k I F E,k E K E,k K K L,k F S I,k B R O,k E M D,k B R M,k F E A,k E F S]),
  ([P D E I,P I L M,P A B D,N L M R,P G J K,P I M Q],[k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k F E K,k F E M,k I F I,k F D D,k F D E,k K E Q,k F S S,k D A S,k E O A,k D A R,k F E F,k E G E,k E G G,k L G O,k K K O]), ([P I L M,N D E L,N L M R,P I M Q,P A B D,P Q S T,N F L M],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k M M O,k B T G,k D J M,k F D D,k E S T,k E I A,k E T A,k E I B,k M M K,k E Q T,k J L B,k M O D,k E G Q,k F R J,k K K F,k F E I,k E G A,k G S O,k D A S,k E J M,k D A R,k I F A,k E D B,k E D E,k L G F,k L G O,k K S I,k J S T,k F F G]),
  ([N D E L,N B L M,P Q S T,P I M Q],[k A A A,k A A D,k A A I,k A A M,k A A O,k A A R,k M K F,k M O B,k F B G,k F B E,k F D D,k M M E,k K T M,k F D Q,k M M D,k D L G,k L D B,k M O E,k E R L,k E T I,k L J M,k E I O,k E Q I,k F F J,k J K Q,k E B M]), ([N D E I,N L M R,N E L Q,N E I J],[k A A E,k A A I,k A A M,k A A O,k A A S,k E G K,k E G Q,k F D D,k F D E,k L J M,k K L K]),
  ([N B L M,P I M Q,P Q S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k M K F,k M O F,k F B G,k M M E,k F E S,k F E T,k F D Q,k K I E,k M M D,k D L G,k M M O,k M O G,k B A F,k E I A,k F E K,k E O J,k M O D,k E J S,k E Q T,k M M L,k M M K]), ([P A B D,N L M R,N F G O,P E F L,P I L M,P D E I,P I M Q],[k A A B,k A A K,k A A L,k M M O,k M O D,k F E B,k F E K,k D J M,k E Q T,k E F J,k E I B,k M M J]),
  ([N E L M,P E J K,P E F I,N L M R,P I L M,N A B D,N F G O,N E I L,P F G J,N D E G,P E J M],[k A A B,k A A L,k A A M,k A A S,k K G T,k B M G,k E R I,k E Q B,k K T A,k F A G,k K M S,k E J S,k K E L,k A T D,k D S I,k E F J,k A T B,k I E O,k D O L,k F J S,k I T D]), ([N D E J,P F G J,P B E I,P Q S T,N A B D,N G K O,N L M R,N E I L,N F G O,P E F L,P I L M,P D G J],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k B I I,k A S L,k D F B,k D K L,k F A M,k B L B,k D G E,k E G Q,k D J M,k E I A,k E T F,k F D E,k F D K,k B L A,k E I B,k B M A,k M O K,k G D J,k A R S,k D S R,k E F J,k K E L,k K E M,k F A F,k E A S,k E I K,k G J L,k K K R,k I F K,k I Q J,k F M I,k G G F,k D O E,k L L E,k K B M]),
  ([N D E L,P F G J,P B D L,N L M R,N A B D,P Q S T,N G K O,P D E J,P G K L,N F G O,P E F L,N E L O],[k A A A,k A A B,k A A E,k A A M,k A A O,k A A S,k B A D,k B A E,k A R S,k D S R,k D F B,k D K L,k E T F,k F D E,k E K R,k E F J,k F D K,k G M G,k K E S,k I F T,k E I K,k I Q Q,k D O E,k K B M,k K D D,k L L E,k J I L,k F K I]), ([N D E F,P F G J,N A B D,N G K O,N L M R,N E F O,N E I L,P G K L,N F G O],[k A A A,k A A B,k A A E,k A A I,k A A S,k A S B,k E O K,k E F J,k D F B,k F D E,k A S A,k D G E,k K E L,k K E M,k D O E,k F A F,k E I K,k G M G,k I Q Q]),
  ([N G J K,N L M R,N D I L,P I L M,P E F L,N A B D,N E I L,N F G O,P Q S T,N E L O,P B E I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k B I I,k D F B,k F A M,k B F M,k D G E,k D D B,k E J S,k E O E,k E Q T,k E R I,k E T F,k F D E,k B F L,k D D A,k D O T,k M O L,k M O M,k G D J,k K M R,k K M S,k M O O,k I S O,k F J S,k I E O,k D S I,k G A T,k I Q O,k F A F,k G M G]), ([P D E F,N L M R,P E F L,N F G J,N E G J,P A E I,P I L M,N F K O,P E F I],[k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k I O O,k I S O,k F D D,k F D E,k F J S,k G L G,k I E O,k E Q O,k D S F,k F T O,k B G Q,k E L O,k G B B,k L G O]),
  ([N E F O,N A B I,N E G J,N L M R,P Q S T,N D E F,P E F L,N E I L,N A B E],[k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k D S E,k B I J,k D Q I,k D Q J,k F D D,k F D E,k A I D,k L T D,k D A S,k E O A,k D A R,k I E Q,k E G E,k E G G,k L G O,k G I L]), ([N G I L,P B E G,N L M R,N E G J,P A D E,N A B I],[k A A E,k A A I,k A A M,k A A O,k A A S,k D A S,k E O A,k F D D,k F D E,k D A R,k I E Q,k E G E,k E G G,k L G O,k G I L])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N A B I,N L M R,P I L M,P Q S T,N E G J,N E L O,N E I L,N D E F,P E F L,P A E I],[k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k A B R,k D K L,k D R K,k E T F,k F D E,k D Q J,k M O S,k F D K,k J G R,k K L T,k K M R,k G D J,k D S R,k M O T,k G L G,k L I M,k D R F,k F J Q]), ([P G I L,N L M R,P Q S T,N D I L,N A B D,P A B I,N D E F,P E F L,N E I L,P I L M],[k A A E,k A A I,k A A M,k A A O,k A A S,k B I J,k D K L,k B F M,k E T F,k F D E,k L T D,k F D K,k B F L,k F S S,k D O E,k D O T,k A D R,k K B A,k K D D,k L I M,k J G O,k F J Q]),
  ([P D E G,P E F O,N A B D,P B D L,P D F J,N B I L,P A B I,P Q S T,P G J L,N L M R,P E G I],[k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k E E Q,k D K L,k G A S,k I S Q,k E T F,k F D E,k D G E,k F D K,k K L S,k L F T,k L I E,k E S F,k F K I,k I T A,k J I L,k D O E,k K D D]), ([N D E G,P B E G,N L M R,N E G J,N G L O],[k A A E,k A A M,k A A O,k A A S,k E G E,k E G G,k F D D,k F D E,k L G O,k G I L]),
  ([P D E G,P D F J,N B I L,N A B D,N L M R,P G J L,P B D L,P A B I,P Q S T,P E G I],[k A A E,k A A I,k A A K,k A A S,k E E Q,k M Q D,k G A S,k J E F,k F D E,k D G E,k A S A,k L F T,k D O E,k E S F,k I T A]), ([N L M R,N F L M,P D E I,P I L M,P Q S T,P I M Q],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k B T G,k E M O,k B R I,k F A M,k D G B,k A I O,k G B L,k F B O,k E T F,k F B E,k F D D,k E S T,k B T F,k E T A,k B R K,k E M G,k A I L,k B L B,k E A K,k L D E,k L D B,k L D D,k G F S,k B S I,k B L A,k M O J,k B F M,k M O Q,k B F L,k D B Q,k J L K,k K E Q,k K T A,k D O T,k D O I,k M O R,k E F Q,k M Q A,k K E O,k F J S,k M Q B,k E J B,k D A S,k E O A,k E Q O,k D A R,k M Q F,k E G E,k E G G,k M Q E,k L G O,k L S S,k D Q J,k G F M,k K K O,k D O E,k A L M,k K A L,k F I O,k K S D]),
  ([P M R S,P G M Q,P D F O,P D E I,P E G M,P B D G,P Q S T,P A B I,P I L M,P L M R],[k A A K,k A A M,k A A O,k L L I,k E T F,k D J K,k F K I,k D J J,k J I G,k G D B,k K A O,k K R E]), ([N E G J,P D F O,P A G I,P D E I,P E G M,P Q S T,P A B I,P I L M,P L M R,N A B D,N D E G],[k A A A,k A A L,k A A M,k A A O,k A A R,k A A S,k A S R,k D S F,k E G E,k F D D,k A S O,k E I A,k L G T,k D O I,k M Q I,k F D Q,k D L B,k L K I,k K K Q,k F M G]),
  ([N A B D,P A B I,P L M R,N E I M,P Q S T,P D E I,P I L M,N D E G,N B D F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k A B G,k B K R,k F J T,k A S G,k A S K,k A B E,k D M R,k D O E,k D F B,k F J R,k D G B,k D G E,k D J Q,k A E M,k F Q A,k A F I,k K I K,k F A L,k J Q S,k D B I,k J L I,k D R A,k E G I,k E R D,k M Q J,k K E Q,k E Q T,k M L T,k I T J,k F A F,k I D Q,k L K J,k F D Q,k F R O,k D L B,k K K M]), ([P A B D,P L M R,P I L M,P D E I,P Q S T],[k A A I,k A A K,k A A O,k M M E,k D G E,k F E O,k F D Q,k F T L,k K R G,k I M E,k E I F]),
  ([P F J K,N B I Q,P E F M,N A B E,N A B F,N E I M,N B I M],[k A A M,k A A O,k A A R,k A A S,k F D D,k J B M,k K G L,k D R D,k D Q F,k L D K,k J I M]), ([P M R S,P A B I,N E I M,P Q S T,P D E I,P I L M,P L M R,P E F M,P B F L,P B L M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k B K R,k D G O,k F J T,k I D D,k L L I,k M Q L,k F K L,k D F B,k D G B,k D G E,k F D D,k B L B,k D G L,k E Q O,k D J K,k F K I,k A D M,k I D Q,k E S J,k B L L,k F K F,k D J J,k E O O,k E S F,k G D B,k I S R,k K R G,k E I A,k E A O,k I T I,k A D D,k D Q Q,k M Q M,k K O I,k B I S,k E J B,k J I B,k I T G,k I T A,k D S S,k D Q D,k M Q K,k G R B,k I J T,k L I G,k E O G]),
  ([P A B I,P L M R,N E I M,P Q S T,P D E I,P I L M,P B F L,P B L M,N F M O,P E F L],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B K R,k F J T,k M Q L,k D G B,k D G E,k D J Q,k B I I,k B L B,k E A K,k I S O,k E S J,k B L L,k E F T,k M Q O,k E Q E,k E T D,k F D Q,k B O A,k B T K,k D L B,k F T I,k L K I,k L R L,k F K G,k F R O,k B S L,k J I B,k J I M,k K K Q,k B S K,k D S S,k E I A,k E D L,k I I F,k K K K,k F T A,k E J F,k L F S,k I T B,k E O E,k M Q K,k I I M]), ([N F L M,P I L M,P Q S T,P D E I,P I M Q],[k A A A,k A A I,k A A K,k A A L,k A A O,k A A R,k B R I,k M O I,k M Q G,k D G B,k D G E,k G B L,k G B S,k B S D,k E M G,k E E K,k E M M,k E A K,k B S B,k M Q Q,k D R K,k G M L,k F D Q,k G M F,k L R L,k L T R,k E M J,k I Q M]),
  ([P B I L,P L M R,P A E I,P I L M,P E F J],[k A A A,k A A K,k A A O,k A A R,k G M L,k F D Q,k G M F,k I Q M,k L T R]), ([P L M R,N F L O,P F L M,P D E I,P E F J,P A E I,P I L M],[k A A A,k A A B,k A A G,k A A K,k A A S,k M Q S,k D L J,k I T M,k I Q M,k E F S,k K K L,k K O Q,k A T T,k G D R])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P D E G,N B I L,N L M R,N A B D,P D F J,P G K L,P B D L,P Q S T,P E G I],[k A A A,k A A B,k A A I,k A A K,k A A L,k I T M,k D R K,k D J M,k I Q O,k M Q F,k E O F]), ([P G J K,N G L R,N A B D,N L M R,N B I L,N G L O,P E F L,P F G I,N E I L,N D E F,N F I R,N D E G,N E I M,N D I L],[k A A B,k A A E,k A A M,k A A O,k A A S,k J L K,k K E Q,k E T F,k F D D,k F D E,k D O I,k E G E,k L G O,k L S S,k G F M,k D O E,k K A L]),
  ([N B I L,N A B D,P D F J,N J M R,N F I M,N D I L,P I L M,N L M R,P E F L,N E I L,P Q S T,N E L O,P B E I,N D E F,N F I R,N E I M,N E Q S],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k D F B,k D K L,k F A M,k B F M,k D G E,k D R K,k E A K,k E G Q,k K I J,k F B E,k E O L,k F D E,k F D K,k B F L,k M Q B,k B T A,k M Q G,k D O T,k D A S,k E O A,k E Q O,k E F T,k K K L,k D A R,k M R A,k B J D,k F R Q,k E G G,k G D J,k L L E,k K S D,k M R B,k M O Q,k J Q R,k L B Q,k D M R,k I T A]), ([N D E F,N L M R,P I L M,P Q S T,N E I M,P D F J,N F I L,P D E I,P F L M,N F M O,N F L O],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k B K R,k E F T,k E F S,k D K L,k F D F,k A I O,k D F E,k F D E,k B L B,k E A K,k E D R,k B I O,k B J D,k F D K,k G F S,k G I D,k K K L,k B L A,k A T T,k F E M,k F R Q,k G D S,k L L F,k K R T,k B R S,k M R D,k A L G,k F J S,k F I D,k M Q A,k D Q D,k K E Q,k K I F,k M O Q]),
  ([N F J K,P I L M,P Q S T,N E I M,P D E I,P F L M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A R,k A A S,k B K R,k D F B,k G O D,k D G E,k B S L,k D J M,k E J B,k E M J,k D J O,k F D E,k E A K,k B S O,k B I A,k B S Q,k M Q T,k G R K,k M R E,k G A D,k I Q M,k E S F,k G M G]), ([N A D E,N D E G,N L M R,N E L O],[k A A E,k A A K,k A A M,k A A O,k A A S,k D S I,k D S R,k F B E,k F D E,k K M S,k G D J]),
  ([P B I J,P E G J,P D E I,N A B I,P D E F,N L M R,P I L M,P F L M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A S,k D F B,k I S I,k D G E,k G B L,k F D E,k B L B,k F J B,k G M G,k B L A,k F A F,k G A T,k M R G,k I E G,k I E O,k G K J,k E M D]), ([N G J K,P B F Q,P Q S T,P F L M,P D E I,P I L M,N A B I,P D E F,N L M R],[k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k D K L,k F A M,k A I O,k G B L,k I E M,k D D B,k E J S,k E O E,k F B E,k F D E,k F D K,k B L B,k D D A,k M R I,k G F S,k B L A,k I G B,k I Q O,k D T L,k M R G,k I E O,k E M D,k G K J,k I E G,k F J B,k F J G,k I S E,k L E M,k D O L,k K B B]),
  ([P A D E,N A B I,P I L M,N L M R,P D E F,N E G J,P B E G],[k A A D,k A A E,k A A I,k A A S,k I E O,k M O T,k F D E,k E M D,k I A R,k L A B,k E L M,k F K R]), ([P B I L,P D E F,N L M R,P I L M,P F L M,N E I M,P Q S T,P D E I],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k B K R,k E O T,k G A G,k F B O,k F D D,k F D E,k B L B,k E A K,k F J S,k J G I,k B L A,k A B R,k M R J,k K E F,k D Q J,k M R K,k D S R,k G D J,k K M T,k K O A,k D S M,k D S O,k G D D,k I Q G,k I S A,k E A L,k G L G,k F J B,k A G D,k D A S,k E O A,k E Q O,k D A R,k I E I,k F T O,k G K J,k E L R,k E M D,k K T A,k G A A,k E L O,k L A E,k L G O]),
  ([N A D E,N D E K,N L M R,N E L O],[k A A E,k A A K,k A A L,k A A M,k A A S,k D S O,k D S R,k F B O,k F D E,k K O A,k G D J]), ([P E F I,N D F O,N L M R,N B I L,P D E F,P I L M,P A D E,P F J L,N D L O],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k F L A,k I E O,k D G E,k F E A,k F B E,k F D E,k D O T,k L A G,k E O O,k I S R,k E I A,k L S R,k D O L,k B B L,k K D E,k L B L,k J I L,k F K G]),
  ([P D E F,N L M R,P Q S T,P D E I,P I L M,P F L M,N E I M],[k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k B K R,k M R F,k M R L,k D K L,k E O T,k A I G,k A I O,k F B E,k F D E,k B L B,k B S J,k D R K,k F D K,k I S S,k J E G,k J E J,k G F S,k B L A,k B F L,k M R M,k M R O,k E M D,k L S Q,k F S I,k A D I,k I F E,k D O L,k D O T,k K B B,k K D E,k L E M,k J G F,k F J G]), ([N L M R,P I L M,P Q S T,P F L M,P D E I,N E I M],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k B K R,k M R F,k M R Q,k D K L,k A I O,k F B E,k F D D,k F D E,k E A K,k E D R,k K E O,k A R D,k A R I,k F D K,k G F S,k E F Q,k G O T,k K I G,k J L J,k L B E,k B R M,k D I I,k E F S,k D I G,k G I D,k K K L,k D Q F,k A L M,k F E M,k A B R,k F I O,k D M T,k F J S,k M Q B,k K R S,k K R T,k G E R,k D A S,k E Q O,k K A B,k D A R,k D O L,k L S S,k I O R,k B Q B,k E J S,k B Q D,k K T A]),
  ([P E F I,P F L M,P L M R,P F J K,N E I M,N I M O],[k A A I,k A A O,k L R L,k L T I,k K I O,k F D Q,k B R M,k G S J,k E F S]), ([P I L M,P D E I,P Q S T,P I M Q],[k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k M Q R,k D M Q,k D G B,k G B S,k F D E,k M R F,k M R R,k M R S,k A R I,k E M D,k G K J,k I B T,k L D R,k F D Q,k L F F,k L T J,k G A M])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P K M R,P F I Q,P D E F],[k A A A,k A A G,k A A K,k A A R,k L K I,k G K Q,k L F A,k L T J,k G A M]), ([P F L M,P L M R,N I L M,P D E I,P F I L,N E L M,P B L M,P D E F],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A R,k A A S,k B R J,k A Q E,k L D L,k A Q G,k B S E,k M S A,k F D Q,k F K L,k G L D,k A E E,k A M J,k I R S,k I S I,k K G A,k B M D,k E I A,k B M B,k I F T,k I Q E,k D S O,k I B K,k I S A,k E Q A,k B M K]),
  ([P G J K,P D E K,P B F I,P M R S,P F I L,N A B L,P I M Q,N E F G,P D E J,P B D F,N F L M,N I L M],[k A A A,k A A D,k A A M,k A A O,k A A R,k A A S,k I J R,k E L M,k F D D,k K T L,k L F L,k D Q S,k E L O,k G D T,k G K D,k G K F,k D S T,k L J I,k L G J,k I K D,k E Q A,k G K O,k J M Q]), ([N E I L,N A D E,P F J K,P F I L,N A B L,P B F I,P M R S,P I M Q,P B D F,N F L M,P D E F,P L M R,P B I L,N I L M,N I L R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k B I J,k E O J,k G E M,k G K G,k D M E,k D M K,k F B O,k F B E,k K G A,k D M D,k K M B,k K M A,k D S L,k D S O,k D S I,k I Q G,k A O E,k G L R,k K T D,k B G R,k M S D,k D D B,k E O E,k D D A,k I Q K,k J K D,k G K R,k I K D,k F A Q,k I G G,k G B A,k E A I]),
  ([P D F I,N G K O,N D F J,P E G J,N E F I,P G K M,N A B L,P B D F,P I M Q],[k A A I,k G E J,k E M D,k K F A,k I K D,k E A I,k I G G]), ([N G J K,N F L S,P M R S,N E I M,N A D E,P E K M,P D E K,N F I J,N D F J,N E F I,P G K M,N A B L,P B D F,P I M Q],[k A A E,k A A K,k A A L,k A A M,k A A O,k B M L,k D D B,k E O E,k F B E,k I S A,k D D A,k A D M,k M S F,k D R B,k J K D,k J M Q,k D S I,k G K O,k K M E]),
  ([P D E K,N G I M,N A D E,P B F I,P M R S,N A B L,P I M Q,N E F G,P B D F,N F L M,N I L M,N E I M,P E K M,N D F J,N E F I,P G K M,P L S T],[k A A A,k A A B,k A A K,k A A R,k J O A,k B I M,k E M B,k G K G,k G E T,k M S G,k K G D,k L F L,k M S D,k D S F,k B A B,k G A Q,k K F K]), ([P E K O,P B F I,N E F I,P M R S,N E I M],[k A A L,k A A M,k A A R,k B M B,k F B O,k B M D,k K M I,k K F B,k G K O]),
  ([N A D E,P G K M,P M R S,N E F I,P I M Q,P Q S T,P L M R,P D E I,N I L R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D R T,k M O I,k M R T,k E M F,k G O D,k D M Q,k G B S,k F D D,k A I G,k F K L,k J J I,k B I A,k B K Q,k E M J,k M S B,k G E M,k A M S,k K T M,k A O A,k E L S,k A D M,k D R B,k M S E,k M S J,k G B M,k I S K,k D S O,k L J I,k L J R,k G L T,k E Q A,k D L Q,k G L E,k K T D,k D L R,k F T Q,k E L M,k M S I,k L A J]), ([P G J K,P M R S,P D E I,N E F I,P I M Q,P Q S T,P L M R,N I L R],[k A A D,k A A K,k A A L,k A A R,k A R I,k M O I,k M R T,k E M F,k G B S,k D B T,k F K L,k J J I,k L F L,k B K Q,k D B S,k A E E,k M S B,k M S K,k K T L,k I J S,k K F G,k E I A,k I I A,k I I F,k I K L,k A D Q,k E L M,k I E B]),
  ([P A D E,N A B I,N I L M,N G K O,P E G J,P D E I,N A B L],[k A A A,k A A B,k A A L,k A A R,k A A S,k I K A,k I K Q,k K G A,k I I M,k E I A,k E G F,k I F T,k K F T,k G M E,k F A Q]), ([N K M R,P L M R,N E F I,P I M Q,P Q S T,P D E I],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k D K K,k M O I,k A R I,k M R T,k G O D,k E M D,k G B S,k F D Q,k F D K,k A I G,k A Q E,k B I A,k B K Q,k F K L,k A Q G,k E M J,k M S B,k A E E,k A M S,k K T M,k A O A,k A D M,k D R B,k G K L,k M S L,k D D B,k E O E,k D D A,k M S M,k M S E,k M S K,k G B M,k F A Q,k L J I]),
  ([P K M R,P F J K,P D E F],[k A A R,k A A S,k M S A,k D L B,k L A F]), ([N E F I,P D E I,P I M Q,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k A R I,k M R T,k G O D,k G B S,k F B E,k F D D,k F D E,k B I A,k B K Q,k E M J,k M S Q,k M S O,k E O K,k E T J,k K M S,k L J M,k I R S,k E L S,k E M R,k G K G,k K T M,k G A Q,k F J B,k D S I,k I E G]),
  ([P E I L,P A D E,P E F I,N I L M,P Q S T,P B L M,P D E I,N E I M],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k F M B,k F M D,k I K A,k B K L,k F E K,k F B O,k E T F,k F B E,k F D D,k F D S,k F B F,k L J I,k L K F,k F K J,k A Q O,k F A Q,k F D Q,k D G D,k E R L,k E T I,k K I S,k F K M,k F K O,k F K L,k F K T,k B S B,k L J R,k L J S,k L K M,k K M R,k E F T,k D A E,k E Q I,k A S B,k B I O,k D A J,k A S A,k L B G,k D O E,k E F J,k G D T,k K G K,k E I K]), ([P A D E,N I L M,P E F I,P B L M,P Q S T,P D E I,N E I M],[k A A A,k A A B,k A A L,k A A M,k A A O,k A A R,k A A S,k A Q E,k M S S,k F D S,k A Q G,k E O J,k K G A,k F K J,k E A L,k E I A,k A E E,k A E Q,k I E O,k I F T,k I K I,k A R J,k G M E,k J R E,k E S M,k B S K,k K F R,k E F R])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N D E F,N E I L,N I L M,P B I L,N A D E],[k A A A,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k E A J,k D S B,k D S E,k E T F,k K G A,k K F R,k B M D,k E S M,k B M B,k G M E,k D S O,k L T R,k G D G,k K M Q]), ([N G I L,N F G K,N A B I,P A E F,N I L R],[k A A L,k A A M,k E Q R,k F B O,k I E R,k L G G,k E L Q]),
  ([N E I L,P B D I,N I L M,P E F I,N A D E,P B L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k B K S,k E O J,k E O K,k K I G,k F B E,k F D S,k D F E,k K G A,k E O L,k A Q M,k J E M,k B R M,k F K J,k B M D,k D F K,k M T A,k A O B,k A E E,k B M B,k A I G,k F T T,k L T I,k M F S,k D S O,k B S L,k E M J,k G M D,k G M E,k G M J,k B S K,k G A E,k J K E,k F D K,k E Q A,k E S M,k F A Q,k L B S,k J O K,k G A F,k K T F,k A M I,k G G A,k E A D,k A J E,k M T B,k B J L,k B T S,k I K F,k B J S,k I G J,k E O E,k G F L]), ([P D E F,P G I L,P B D L,P B L M,N I L R,N I L M,P F K M,P E F I],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A O,k A A R,k M F S,k B T S,k A I G,k F T T,k G A F,k F B O,k F D S,k I S I,k B O K,k E R L,k K T G,k L B F,k A M F,k B O T,k F K J,k E M J,k E A D,k A J E,k E Q T,k J K E,k G F L,k I K F,k I G J]),
  ([P G I L,N E I M,N A D E,P D E I,P B L M,N I L M,P E F I],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k A Q E,k B K Q,k B T S,k A I O,k D M K,k E T F,k A Q G,k D S Q,k M T D,k F B M,k A K D,k G B M,k G B O,k I S K,k L J I,k L K F,k E S M,k F A Q,k F D Q,k M T E,k D R S,k D S B,k D S E,k K G K,k K M D,k K M R,k L K M,k F K L,k G D L,k A E B,k D R F,k G L L,k K F J,k G A Q,k D S F,k D S G,k K G M,k K L G,k E Q T,k E A S,k I K M]), ([N D E F,P F G J,N A D E,N G K O,N J M R,N E I M,P G K M],[k A A K,k A A M,k A A O,k A A S,k D R S,k D S E,k E T F,k K G J,k K G K,k K M L,k F A J,k E A S,k G D F,k I G E]),
  ([P D E I,P I M Q,P Q S T],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M O I,k M R T,k M S R,k A I O,k G B S,k D M K,k D F E,k M S T,k F B M,k M T D,k M T F,k G B M,k G B O,k G B Q,k E Q M,k L F L,k L F Q,k L J I,k L K F,k E Q T,k F A Q,k F D Q,k L L A,k M T G,k F T O,k F T T,k E L Q,k K T F]), ([P E I J,P D E F],[k A A A,k A A B,k A A E,k A A K,k A A R,k A A S,k K E G,k K I E,k F D E,k A R S,k G D J]),
  ([N I L M,N G I L,P D E F,P A D E,P Q S T,P M R S,P B L M,P E J K,P I J O],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k E T I,k E T J,k L O E,k D M E,k F D S,k L F L,k J E M,k F K L,k D M B,k D D B,k E J S,k A E E,k I J S,k J G J,k D D A,k K F G,k G K T,k L E B,k M J S,k I S I,k F L F,k I G B,k K J T,k K K A,k D T L,k F A Q,k J M L]), ([N G I L,P F I L,P I J O,N D I J,P D E F,P Q S T,P E I L,P A D E,P B L M,P E J K],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M T J,k B J M,k F K T,k E B F,k A I G,k F B E,k F D D,k F D E,k B I A,k K F B,k A I E,k L K A,k E M J,k B S G,k M S Q,k B S F,k D K J,k F D Q,k F L E,k F D K,k M T K,k B R I,k F R J,k G I T,k I A E,k K J R,k B J F,k A G A,k L S O,k F E D,k F L G,k E A G,k D O M,k L E M,k K E F,k G F S,k E J S,k K B B,k I Q A,k D O L]),
  ([P I L M,P D E F,P G I L,P F I L],[k A A D,k A A E,k A A K,k A A S,k F D E,k I A R,k L A B,k E L M,k F T R]), ([P D E F,P I M Q,P Q S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k M T J,k M O I,k M T I,k D M K,k F D D,k D F E,k A R B,k A R G,k A T G,k D S J,k E G K,k E G Q,k J K A,k F B M,k E I R,k A T F,k E I A,k E M J,k M T L,k M S Q,k B T S,k M T M,k F D Q,k A Q E,k D F I,k L J M,k A Q A,k F K L,k J J Q,k A Q L,k I J S,k A E G,k K F G,k D R M,k G L D,k L E S,k I S G,k J J R,k B T Q,k F L G,k L S G,k B T O,k K J T,k I B F,k F L J,k F A Q,k K F O,k K Q M,k I J T,k J A M,k E G A,k A D F,k I S F,k D Q L,k D Q Q,k D Q J,k D Q K,k K L R,k K E F,k K J M,k E B G,k E J S,k I J M,k I F M,k F J F,k D T L,k J G G,k J M D]),
  ([N E L M,N E I J,P M R S,P E F I,P I M Q,P E I M,N D E F,N A B L,P F G K,P G K M,P B J K],[k A A M,k A A O,k A A R,k K G R,k F B E,k J A M,k E F J,k A D F,k D Q D,k D Q L,k G G T,k G J G,k L B G]), ([N E I J,P E I M,P M R S,P F I L,P B I M,P B F I,P I M Q,P Q S T,P A G J,P G J L,P E F I,P L M R,P F G K,P G K M,P B J K,P F G J],[k A A K,k A A L,k A A M,k A A O,k A A R,k A M L,k G M O,k M O I,k M T I,k M T O,k D M E,k F B E,k A M K,k G L D,k F K L,k J K B,k D M B,k K T L,k A D M,k A E E,k M T Q,k D D B,k E J S,k G J T,k K S L,k D D A,k I K G,k I J I,k I R M,k B O D,k D T L,k F I O,k D R A,k B O B,k J F M,k J F S,k J M S,k L B G,k I R E,k D M R,k A B F,k F F I,k D T O,k K D T]),
  ([P G K M,P L M R,N G K O,P M R S,P I M Q,P Q S T,P B G J,N I L M,P F I L,P G I L,P A G J,P F G J,N F L M,P D G K],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k L O E,k M M D,k M T I,k M T O,k J O B,k A G R,k B O G,k B T S,k D M E,k F B E,k D F E,k K T M,k D L J,k A M S,k A Q E,k F K L,k J M D,k A G T,k D M B,k E F K,k A O A,k I K L,k A I A,k A D M,k E A S,k A E F,k D R B,k D R M,k M T R,k G T T,k K I E,k G D J,k G J T,k K S L,k J K Q,k I J G,k I R L,k F I O,k D R A,k J F M,k J F O,k L B R,k J M S,k I K D,k I R E,k D T I,k D M R,k B D L,k A B I,k M K G,k D T Q]), ([P L M R,P M R S,P Q S T,P F I L,P G I L,N G K O,P I M Q,P B G J,N I L M,P A G J,P F G J,P D G J],[k A A A,k A A D,k A A L,k A A R,k A A S,k M M D,k M T I,k M T O,k A G R,k B E D,k B O G,k B T S,k F K L,k A G T,k J K G,k I K F,k A I A,k G S J,k D T L,k A E F,k K T M,k M T S,k D R M,k E F K,k F A Q,k G T M,k L J I,k D S J,k G G Q,k G Q Q,k J S R,k D Q D,k F O A,k A D F,k K S L,k J A M])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P D F I,N D F G,N B E I,N I M R,P E L M,P B D F,P I M Q,P F I L],[k A A E,k A A M,k A A O,k A A S,k G E J,k I R E,k F B E,k F D E,k L B G,k F I D,k D T B,k I E D]), ([P M R S,N G J K,P F I L,P G I L,N I L M,P Q S T,P I M Q],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M T I,k M T O,k B T S,k D D B,k E B G,k E E M,k E J S,k E O E,k E Q T,k F A B,k F B E,k F D D,k I D L,k F B F,k D D A,k B E D,k J K I,k B J J,k B O G,k D L A,k M T T,k F A E,k D G Q,k L J L,k L J M,k L J O,k D G M,k D D D,k E G K,k E G M,k F A K,k G I Q,k K I E,k B K B,k G D J,k M M G,k J K Q,k J L D,k D M R,k B F D,k O A A,k B F B,k E I O,k D O R,k G R I,k K T M,k B G K,k G I D,k D Q D,k I O K,k F I D,k D O L,k I R K,k K B L]),
  ([N G J K,P F I L,P G I L,N I L M,P Q S T,P I M Q],[k A A A,k A A D,k A A G,k A A L,k A A O,k A A R,k A A S,k O A B,k E B G,k F D Q,k A G R,k D L B,k L K I,k L J I,k F T A,k D B A]), ([P K M R,P F I L,N D E F],[k A A A,k A A G,k A A R,k A A S,k I B L,k L K I,k D L B,k E F K,k L J I,k G S A,k B R R]),
  ([P K M Q,P E L M,P Q S T,P M R S,P B L M,N I L M,N D E I],[k A A A,k A A L,k A A M,k A A O,k A A R,k A Q E,k F D D,k G M E,k G T M,k A Q G,k E G K,k A O R,k L J M,k F K L,k G J T,k K S L,k A E G,k A L G,k D R M,k D Q L,k J F T,k F I O]), ([P L M R,P A B E,P Q S T,P I M Q,P G I L,N F I J,P B I M,P F I L,P G J K,P B I L,P E L M,P E F L],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k A A S,k M O I,k M T O,k F I E,k D M Q,k F D D,k F D S,k O A E,k I R Q,k D M A,k F D Q,k F K L,k G S J,k J J O,k K Q T,k K S L,k A E E,k A M S,k K T L,k B O D,k F I O,k D R J,k A O A,k B O B,k J F S,k J G A,k A D M,k I O J,k D Q S,k D R B,k I R L,k J F L,k E Q S,k L J R,k J F Q,k D L Q,k D R F,k D L R,k A E A,k A I B,k E B I,k D E L,k G T J,k F G O,k I Q T]),
  ([P A B E,P E L M,N I L M,P Q S T,P I M Q,N F I J,P F I L,P G I L,P E F L],[k A A B,k A A D,k A A K,k A A M,k A A O,k A A S,k M O I,k O A D,k A B B,k F D D,k F B F,k A Q E,k F I D,k F M L,k A Q G,k J L B,k O A G,k L J M,k D A E,k E J I,k D A D,k I R G,k E D B]), ([N B E L,N D E L,P M R S,P G I L,N I L M,P G J K,N A B E,P F J L,P E F L,P E I L],[k A A B,k A A D,k A A L,k A A M,k A A O,k A A R,k I J G,k I J F,k A L A,k F D D,k E B E,k E B D,k A B O,k D Q D,k D Q F,k L J M,k G R D,k K E J,k D Q S,k G T J,k I R L,k K T D,k E A Q,k I J D]),
  ([P E L M,N F I J,P F I L,P G I L,P I M Q,N I L R,N I L M,P E F L,P Q S T],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k A A S,k B Q R,k B I J,k M T I,k O A D,k O A I,k F D D,k L K F,k F B F,k F D Q,k G D J,k J L B,k O A J,k G J T,k L J M,k D A E,k E G K,k E J I,k D A D,k G I Q,k D T K,k I E E]), ([N D E L,N I Q S,P D F O,N K M R,N E L M,P D F K],[k A A A,k A A M,k A A O,k A A R,k J M J,k E T F,k J M M,k B S T,k K B K,k E S S,k L L B]),
  ([N D J K,P D E L,P A D E,P Q S T,P L M R,P E J K,P B E G,P I M Q,P B E I,P D F K,N K M R,P G I L,N D G J,P D F O,P G J K],[k A A A,k A A D,k A A G,k A A L,k A A M,k A A O,k B A A,k M O I,k M T I,k D M Q,k D T Q,k E T F,k F D Q,k A R M,k L M T,k A F L,k K B K,k F K L,k B T L,k I K F,k J R Q,k G J J,k L L B,k E S S,k B S T,k J M A,k J O F,k J G Q,k G I J,k E G A,k I J T,k K F L,k G L T,k L I R,k I J O,k F J Q]), ([N B D F,P L M R,P A D E,P Q S T,P I M Q,N K M R,P G I L,P G J K,N E L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M O I,k M T I,k D M Q,k A I D,k E T F,k F D Q,k F D S,k K I D,k K I E,k A L S,k L M T,k F K L,k D M A,k A T G,k A M A,k B T L,k I K O,k A S O,k E I A,k A D F,k A A T,k D Q F,k D Q J,k D Q L,k D O A,k D O E,k K I A,k J R Q,k E B D,k G J J,k A G L,k O A L,k I K L,k O A M,k J M E,k G J E,k J G Q,k E Q S,k G I J,k E G A,k I J T,k K F O,k G L T,k L I R,k I J O,k F J Q]),
  ([P G L M,P B G Q,P Q S T,P A D E,P D E L,P L M R,P M R S],[k G L T,k L I R,k I J O,k F J Q]), ([P E I M,P D E L,P I M Q,N E G J,P A D E,P E J K,P Q S T,P B E G,P L M R,P M R S,P B E I],[k A A D,k A A M,k A A O,k A A R,k M O I,k G J G,k J G Q,k F D D,k F K L,k O A Q,k K F O,k I J T,k E G A,k E G E,k G I J,k L G J]),
  ([N F G I,N D F K,N A B L,P F J L,N G I R,N G I M],[k A A L,k A A M,k A A R,k F B O,k K T B,k L A Q,k E J B,k D T F,k I K E]), ([P D E L,N E L M,N F G J,P E F G,P G I L,P F J L,P L R S,P A D E,P Q S T,P L M R,P M R S,P B I M,P G K M,P I M Q,N E G J],[k A A A,k A A B,k A A D,k A A L,k A A M,k A A O,k A A R,k A A S,k A F A,k L O E,k M M D,k M T I,k B J I,k E O E,k D M E,k F D S,k A E T,k F Q F,k F K L,k A T G,k D M B,k J Q Q,k A D D,k I K O,k E I A,k D Q J,k D Q L,k O A R,k E G R,k E G T,k J M E,k J G S,k D J A,k D T Q,k O A Q,k A F J,k K F O,k I K F,k G I M,k I J T,k L I A,k E G A,k G I G,k G I K,k L J I,k E S M,k J M A,k O A S,k B B A,k G G O,k B B O,k D Q F,k E J B,k K G L])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P F G I,N E L M,N A B E,N F G J,P E F G,P G I L,N D E L],[k A A L,k A A R,k G G O,k J K Q,k D Q F,k B B G,k K I A,k E J B]), ([N D E G,N A B L,P F J L,N F G I,N D E I,P B E G,P B E I,P M R S,N D G I,P J O S,P G I L,P I M Q,N E G J],[k A A A,k A A D,k A A R,k A A S,k E G A,k G I G,k G I J,k L J I,k E J R,k E S M,k D J A,k J O F,k G I K,k O A S]),
  ([P E F I,P F I L,P G I L,P I M Q,P A D E,P Q S T,N I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k B I L,k F K T,k M O I,k M T I,k O A D,k D F B,k G R I,k D M O,k F D D,k F D S,k O A E,k A Q E,k D B T,k B Q S,k D M M,k D M A,k D K J,k F D Q,k A Q G,k D B S,k F D K,k G R Q,k O A K,k A L S,k K I D,k K I E,k A M A,k M E O,k A T G,k A K T,k L J M,k E I A,k F K L,k G L D,k A D F,k I K J,k I K O,k K T L,k D Q J,k D Q L,k D T R,k O A T,k E I F,k J M M,k O B A,k J G T,k B F S,k D T Q,k E L B,k A F J,k I K F,k O B B,k A T A,k K F O,k G L R,k L I B,k A O E,k F J O,k D R F]), ([P I J O,P B J K,P M R S,N A B L,P Q S T,P G I L,P E G I,P G J K,P F I J,N I L M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k I K K,k I K O,k F D D,k J B G,k K T M,k A G B,k L D Q,k L J M,k L K A,k A E E,k E A L,k G L D,k G S J,k M T O,k I S F,k I Q S,k K E F,k J K G,k J K K,k G I E,k D Q J,k A K G,k K J L,k A B T,k E J Q,k L O O]),
  ([N A B L,N D G J,P G I L,P M R S,P Q S T,P E G I,P G J K,P F I J,N I L M,P B J L],[k A A D,k A A L,k A E G,k D R M,k O B E,k D A E,k E J I,k D A D,k I K F,k D T K]), ([N D G J,N E F I,N D E F,P G I L,N I L M,P B L M,P M R S,P Q S T,P G J K],[k A A A,k A A B,k A A D,k A A M,k A A O,k A A R,k A A S,k A R I,k E F K,k A Q E,k D F B,k F D D,k F B F,k B O F,k K T M,k A Q G,k G O L,k A O S,k A Q R,k E G A,k O B F,k F K L,k L J M,k D A E,k E G K,k E J I,k D A D,k K E G,k D T K,k F Q Q,k I E L]),
  ([P F I L,P A D E,N I L M,P Q S T,P I M Q,P G I L],[k A A A,k A A B,k A A O,k A A R,k A A S,k M O I,k M T O,k O A D,k O B D,k F B F,k O A E,k D B T,k E F K,k F D Q,k K T M,k O B G,k J L B,k J L L,k F M L,k B J D]), ([P D G J,P L M O,P G J K],[k A A B,k A A K,k A A M,k A A O,k A A R,k J L B,k F D S,k J Q O,k A J A,k G G I]),
  ([P D E L,P M R S,P D F J,P G I L,N A B L,P I M Q,P A D E,P Q S T,P L M R,N F K O,P G J K,P B G Q],[k A A A,k A A D,k A A L,k A A R,k A A S,k M T I,k F M M,k O A Q,k I D F,k K I D,k K I E,k O A O,k A T G,k I O S,k I O T,k E I A,k K F O,k O A R,k I J T,k E G A,k G I G,k I K K,k L J I,k I G O,k E S M,k D T F,k J M A]), ([N E L M,P E G I,P G I L,N D E L,N F K O,P D F J,N A E G,P A D E,P Q S T,P I M Q,P L M R,P G J K,N K M R],[k A A A,k A A R,k A A S,k O A O,k K I D,k I G O,k I O S,k D T F,k G I G,k J M J,k L J I,k E S M]),
  ([N G L M,P M R S,P Q S T,P G I L,N I L M,P A D E,P I M Q],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k L O E,k M O I,k M T I,k O B I,k D F B,k B T S,k D M E,k F D S,k I D L,k A O O,k E G O,k B O K,k E R L,k E R M,k K T G,k D M B,k A O Q,k B K F,k B O T,k F K J,k B S L,k E J B,k J G A,k J G T,k E Q T,k A E B,k I K B,k B S K,k O B J,k E I A,k O B K,k K F O,k A T A,k E G A,k I K K,k O B L,k G J O,k K Q D,k O A F,k I R O,k F I M,k E S M,k I F S,k A A T,k D T F,k D O I,k J O I,k I R G,k I J A,k D T J]), ([P M R S,P A D E,P G I L,N I L M,P Q S T,P I M Q],[k A A D,k A A G,k A A M,k A A O,k L O E,k M O I,k O B I,k O B M,k D M E,k F D S,k A Q E,k E R L,k D M B,k A Q G,k G L S,k L I B,k J G T,k A O E,k F J O,k D R F]),
  ([P A D E,P G I L,N I L M,P Q S T,P I M Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k M O I,k M T I,k O B I,k O B O,k D F B,k F D S,k E G O,k E R L,k F D Q,k D M A,k B K F,k F K J,k L K F,k L K I,k J G A,k I K B,k B L I,k E I A,k B L Q,k L S F,k F I M]), ([P G I L,N I L M,P I M Q,P Q S T],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M T I,k M T O,k O B Q,k B T S,k F D S,k F B F,k A B B,k D R T,k D S D,k D S J,k D M A,k A B D,k G R I,k B J I,k G T L,k K I E,k B J J,k G A T,k F D K,k G D J,k A E L,k G S R,k I J Q,k D T J,k O A K,k E B G,k E R L,k J L B,k G J O,k D O I,k I R G]),
  ([N A D E,N I L M,P L M O,N G K O,N D E I,P F G I,N D E F],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A R,k A A S,k D S J,k I E J,k A E K,k D R T,k A B B,k F D S,k G T M,k K I E,k E A S,k G R I,k A B D,k F A Q,k G D I,k G J Q,k D T D,k D D S,k K T F,k J K S,k I R E,k D M R]), ([P E L M,N D L M,P L M O,N A B E,N I L M,N G K O,P F G J,P D G J,P Q S T,P M R S,P B L M,N D E I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k A A S,k O B J,k L O E,k O A F,k B E D,k B O G,k J E M,k A B D,k G D I,k D M E,k L F O,k F A Q,k D M B,k G J R,k D D R,k A L G,k D Q L,k I E E,k I E F,k K E G,k D T L,k E A S,k G S F,k J K S,k K T F,k J O B,k K T M,k D M R,k I I T,k I R E,k D T D])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P G K M,P F I L,N A B L,P D G J,N D E F,P L M O,P M R S,N A B I,N A B E,N G K O,N E L M,P F G K,N D E L],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A R,k B Q F,k K G R,k J M L,k D F B,k D M E,k D M K,k J M G,k D Q D,k D T L,k B Q S,k D M D,k A F D,k I G B,k I K E,k I S I,k E J B,k G K T,k G I A,k K T M,k I G L,k E F K,k I K J]), ([P F I L,N E L M,N A B E,P B D F,N D E F,N A B L,P D G J,P L M O,P M R S,N A B I,N G K O,P F G K,N D E L],[k A A A,k A A B,k A A L,k A A R,k A A S,k O D A,k J L D,k F A Q,k I B K,k L J I,k E F K,k G E F,k G G Q,k B B O,k D Q F,k E J B,k G S D]),
  ([N D E L,N A B E,P E J K,N I L M,N D E F,P D G J,P L M O,N G K O,P L R S,N D E I,P F G J,P Q S T,P B L M,P L M R],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k L S F,k E G O,k J L D,k J E M,k A B D,k F B E,k F D S,k F D Q,k D O M,k D M A,k F K J,k A K D,k A E E,k G G G,k O B T,k K I E,k D Q L,k J K B,k G J D,k D M R,k E I K,k O D B,k K T F,k K T G,k L B D,k F A Q,k E J B,k D T B,k G J K,k I F L]), ([N F I L,N A B E,P E J K,N D F G,N I L R,N I L M,P F G K],[k A A L,k A A M,k A A O,k A A R,k A A S,k K T F,k F B E,k K T G,k F A Q,k L B D,k E J B,k G J K,k D T B,k I F L]),
  ([P I L Q,N E L M,N A B E,N F I J,P E F I,P F I L,P B D F],[k A A L,k A A R,k G G Q,k G E F,k D Q F,k B B R,k K I A,k E J B]), ([N A B E,N I L M,P Q S T,P I M Q],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M O I,k M T I,k M T O,k O B R,k D F B,k A B D,k F B E,k F D S,k D J O,k E G O,k E Q M,k E T I,k E T J,k L F L,k D M A,k B K F,k F K J,k J E Q,k D D B,k E J S,k E Q T,k J G J,k D D A,k O B S,k I K B,k E I A,k E I D,k L S F,k D K J,k F D Q,k F D K,k O D D,k F M K,k M J S,k K I E,k K T M,k D Q L,k J K B,k E F K,k G J D,k D M R,k E I K,k O D E,k I K J,k O D F,k E T M,k L J I,k D L R,k F A Q,k F M R,k K G R,k M T Q,k K R R,k D Q D,k D T S,k J M B,k J M D,k L B R,k F A J,k D T L,k G I B,k I G L]),
  ([N I L M,P I M Q,P Q S T],[k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k M O I,k O B R,k O D G,k F D S,k E T I,k D M A,k F K J,k J E Q,k J G A,k A D F,k F I M,k J A M,k K Q D]), ([P D G J,N D F L,P Q S T,P L R S,N L M R,P A B E,P I L M,N E F I,P F L M,N D E F,N B E L,N D E L],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A M,k A A O,k A A S,k E F K,k D F B,k J L B,k J L D,k D G E,k F B E,k F D E,k E B G,k I B O,k F A F,k I R I,k J K I,k M M Q,k D O L,k I I S,k K A B,k K D E,k K R T,k J F K,k F I O]),
  ([P B D G,N D G J,N L M R,P F I L,N G I L,P Q S T,N E F I,P E I L,P L R S,N D E G],[k A A I,k A A L,k B J M,k E J M,k E J S,k I O K,k L Q E,k L S O,k D T K]), ([P B D F,P F I L,N D E I,P Q S T,P A B E,P I L M,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A O,k A A S,k B R K,k O A E,k D F B,k D G B,k E G Q,k F D E,k B R I,k D K J,k F D Q,k B Q S,k E G R,k F R J,k G R K,k G E R,k F D K,k I A E,k B K O,k E F K,k A R Q,k B D J,k J L E,k F I D,k B O F,k O D J,k B B F,k B O G,k A Q R,k I A R,k O D K,k D O I,k M M Q,k M M R]),
  ([P F I L,P A B E,P I L M,P Q S T,N D E I,N D E F],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A S,k B R K,k O D L,k D G B,k E G Q,k A B B,k F D E,k B R I,k E G R,k F R J,k G O T,k G R K,k B K O,k D M S,k E B O,k F M L,k M M R,k J L D,k M M Q]), ([P A B D,N F I L,P Q S T,P I M Q],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k M M E,k M T I,k O D I,k B R O,k E I R,k F D D,k F D E,k D K J,k F D Q,k E G Q,k B R M,k F D K,k F R J,k I A E,k K K F,k K L K,k I E T,k F E I,k F E T,k E B S,k E G A,k M O E,k G S O,k J S Q,k M M M,k E J M,k F F G,k E Q T,k I F A,k K S I,k J L B,k L G F,k E D B]),
  ([N B D F,P F L M,P E J K,P Q S T,N D I L,P E I L,N A B D,N F L O],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k A T K,k D M T,k D O B,k D O E,k B T B,k E T F,k F D E,k J L A,k E S J,k K B A,k J S Q,k B I S,k G D R,k G D S,k K O O,k K S I,k F D K]), ([P K L R,P A D F,N A E I,P E F I],[k A A A,k A A B,k A A E,k A A L,k G T L,k D K J,k I G S,k L R L,k E J B]),
  ([P K M R,P A D F,N A E I,P E F I],[k A A A,k A A L,k A A R,k L R L,k G T O,k E J B,k I G S]), ([P D F J,P B D F,N B E L,N L M O,N B E I],[k A A A,k A A B,k A A E,k A A S,k I R F,k I O T,k D F B,k F D E,k E S F,k G T Q])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P D G O,P L R S,P Q S T,P B D L,P E F L,P A B E,N L M R,N D F L],[k A A E,k A A M,k A A O,k A A S,k F B E,k F D E,k K A B,k K D E,k K R T,k J F K,k F I O]), ([P E I J,N L M R,P E F I,P I L M,N A E I,P A D F,P B D G,N B E L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A S,k D F B,k B J I,k D G E,k F D E,k B J J,k G T Q,k G S O,k F A F,k D A S,k E Q O,k I R I,k D A R,k I F D,k E J S,k E I L,k L O L]),
  ([N G I L,N L M R,P E F I,P I L M,P G J K,N A E I,P A D F],[k A A I,k D A S,k E Q O,k D A R,k I F D,k E I L,k L O L]), ([P F L M,N F I L,N D E F,P Q S T,P I L M,N A B D,P A B E,P E I L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A M,k A A O,k A A S,k E F L,k A B A,k B I K,k B K R,k F G Q,k D F B,k B R O,k D G E,k F D D,k F D E,k B K O,k B K F,k B R M,k F Q Q,k F R J,k K K E,k F I D,k F M L,k A L O,k J L D,k E D T,k D O M,k G F S,k B F M,k O D Q,k B F L,k G E R,k O D T,k D O T,k D T G,k E J B,k O D R,k O D S,k F D K,k F D Q,k G S J,k O E A,k D O L,k O E B,k I Q A,k E J S,k O E D,k B E E,k G S O,k E J T,k E A F,k F R F,k F R I,k K E J,k L I M,k E A B,k L B E]),
  ([P G I L,P A D F,P A B E,P E F J,P I L M],[k A A B,k A A D,k A A E,k A A L,k A A S,k D A O,k F D E,k D A M,k F S S,k G S O,k I I G,k E A F,k E J B,k F R F,k K E J]), ([P A D F,N L M R,P E F I,P I L M,N A E I,N B E I,N B E L,N A B D,N F G O,P A B E,P E F J],[k A A I,k A A L,k O E F,k E Q O,k O E D,k I F D,k E J S,k B B M,k B B L,k D O L,k I Q A,k O E B]),
  ([N L M R,P A B E,P Q S T,P E I L,N A B D,P E F I,P I L M,N A E F,N F L M],[k A A A,k A A B,k A A I,k A A M,k A A O,k A A S,k A B A,k B K R,k F G Q,k B T G,k D G E,k E T F,k F B E,k F D D,k E S T,k B K O,k E T A,k L D B,k L D D,k F R J,k F I D,k F M L,k E A B,k J L D,k O E G,k D O M,k D T E,k G F S,k O D T,k B F M,k D O E,k B F L,k K B A,k K D D,k D O T,k K S I,k J F K,k F I O]), ([P A B E,P I M Q,P Q S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k M T I,k M T O,k O D I,k F D E,k E G Q,k O D M,k F G Q,k F R J,k K K F,k E B B,k E F L,k O D O,k A F R,k O E E,k O E I,k I A E,k K O T,k F D Q,k F I M,k D L B,k G T O,k L K I,k L R L,k A L E,k E J B,k E D M,k I O T,k G T B,k D M R,k L F S,k J K B,k E Q T]),
  ([P E F I,N L M R,N D E L,N B E I,N A B E,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k A K Q,k D Q L,k D F B,k D G E,k A B D,k F B E,k F D D,k F D E,k D Q D,k B J I,k G R K,k G T Q,k B J J,k B R O,k E I R,k F A F,k G S O,k B R M,k I E D,k D A S,k E Q O,k D T G,k D A R,k I E F,k E A T,k G R F,k L G O,k E A R,k J K R,k D M R,k D T B,k G E R,k L D B]), ([P I M Q,P Q S T],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k M T I,k O D I,k O E J,k F D E,k E G Q,k B K R,k F R J,k G I T,k B K O,k A B S,k D Q L,k G D J,k D R K,k G T O,k K E G,k K G E,k F D Q,k G M L,k O E K,k B I R,k D Q E,k B R I,k G I D]),
  ([N E I J,N L M R,N B F I,N D E G,P F L M,P E I L,N I J O],[k A A E,k A A K,k A A S,k B K J,k E G K,k F D E,k B K T,k I R S,k M R G,k F J B,k I E G]), ([P E I J,N E F I,N I K R,N I J O],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k A A S,k E L S,k K E G,k E J I,k E M R,k F B E,k K I E,k L J F,k F D E,k K T M,k B G K,k G D J,k F Q Q,k G I D,k J L D,k D Q D,k I O K,k E D F,k F I D,k I E K,k I R J,k D O L,k K A T]),
  ([N E F I,P M R S,P E I L,N D E G,N I J O,N I K R],[k A A A,k A A B,k A A K,k A A R,k E L S,k O E O,k G K G,k K T M,k E G K,k O E M,k I R S,k G L D]), ([P E I J,P F I L,P D F I,N I K R,P F G I,P G I L],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A R,k A A S,k G I Q,k F B E,k K I E,k L J F,k F D E,k G D J,k J K Q,k J K T,k L A R,k D T B,k E B M,k I E D,k I R E,k F I D]),
  ([P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k L O E,k O E L,k F B O,k F B E,k F D D,k L J F,k F D E,k D I R,k E K F,k E O L,k E R S,k E T R,k L J T,k L K B,k L K A,k D G G,k F B K,k F B Q,k E M R,k E Q I,k D G J,k L K O,k G A R,k B F K,k B K S,k B R L,k D A Q,k O E Q,k F T T,k G R I,k B R B,k E I O,k B R E,k O E R,k E F R,k E G K,k A T J,k G B K,k G D J,k B I E,k K G O,k L A R,k E F J]), ([P F G I,N F L M,P G I L,P E F I,N I K R,N E L M],[k A A A,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k B O L,k B G L,k F B E,k F D D,k D F E,k B O K,k G A Q,k D F D,k F T T,k K G S,k K I B,k L A R,k L G E,k E F J,k E G E,k G Q Q,k G Q R,k K I D,k L J I,k E Q T,k F D O,k K G Q,k L K T,k F A J])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N A B D,N B L M,N I K R,N B D F,N D I J],[k A A A,k A A M,k A A O,k A A R,k D O E,k D O M,k E T F,k D F E,k K A S,k D F D,k J D K]), ([P A B E,P L M R,P D E G,P D E L,N I K R,N D I J,P D F J,P I M Q,P G I M,P A E G],[k A A A,k A A D,k A A K,k A A L,k A A O,k A A R,k A B Q,k A J A,k L K E,k F J L,k A I T,k F D Q,k I Q G,k I Q I,k A D F,k E I A,k F K L,k O F A,k F E G,k I M B,k K F O,k F T D]),
  ([P D F O,P B D I,P I M Q,N I K R],[k A A A,k A A M,k A A O,k A A R,k O E S,k E T F,k D F E,k K A S,k D F D,k B F F,k G F R,k G G B,k F D O]), ([P F I L,P G I M,N I K R,N D I J,P D E G,P D E L,P A E G,P I J O,P E F I,N E G M],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k K G G,k D A A,k F T T,k F B O,k F D D,k D F D,k D F S,k L J M,k L K A,k K G F,k E I Q,k L A S,k E F Q,k K G I,k E J B,k O F B,k A B D,k D O M,k O F D,k D O E,k G E F,k I Q I,k L J I,k G L K,k F D O]),
  ([P K M Q,P B D F,P D E G,N F J O,P E F I,P G I K],[k A A A,k A A D,k A A K,k A A L,k A A R,k D F E,k D F D,k G L F,k I O O,k I Q I,k E F Q,k E J B,k G S D]), ([P B D F,N F I L,P G I M,P I M Q,P G I L,P D E G,N F J O,P E F I,P G I K],[k A A D,k A A E,k A A L,k A A R,k A A S,k O E S,k O F F,k F D E,k F D O,k G L K,k I D B,k I Q I,k K T G,k E J B]),
  ([P M Q S,N B E F,N I K R,N E I J,P G M Q,P D E G,P D E L,N D I J,P D F J,P G I M,P A E G,P I J O,P G I L],[k A A A,k A A E,k A A M,k A A O,k A A R,k A A S,k E T F,k F D D,k L K E,k F D E,k L K A,k D F R,k I D B,k L J M,k O F B,k D Q I,k D Q L,k K M D,k G J F]), ([N F G I,P G I L,N I K R,N E I J,P D E L,P E F I],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k E Q K,k E Q G,k E Q I,k F D D,k F D S,k F D E,k B T R,k D F D,k L K A,k G D J,k D A I,k K G S,k K I B,k D B K,k B R F,k L A S,k E A F,k E D M,k E G A,k D B J,k B O Q,k A I I,k G B E,k E R J,k G F L,k G B G,k B E B,k O F E,k O F G,k A I D,k E B Q,k O F I,k D M J,k F D O,k D M I,k G L F,k L G A,k E Q D,k I Q G,k G B D,k E I A,k K F O,k K K I,k B K A,k G B F,k L I B,k L I L,k E R L]),
  ([P G I L,P E F I,N I K R,N E I J,P D E L],[k A A E,k A A K,k A A S,k O F J,k F D E,k B O L,k G D J,k B O K,k O E T,k B I L,k B J D,k B J F]), ([P F I L,P D F I,N E I J,N E L M,P B F I,N I M O,N G I L,N F G O,P E F I],[k A A A,k A A K,k A A L,k A A R,k A A S,k O E S,k B I L,k K G T,k F T T,k D F E,k B I J,k D A Q,k E T I,k L F L,k E F J,k E T Q,k D D B,k E Q T,k L M Q,k D D A,k K G Q,k G K K,k F A J,k L J I,k F A Q,k F D O,k K G R,k L K T,k E I K,k G B Q,k J K B]),
  ([N I L M,P M Q S,N F K O,N E I J,N E L M,N G K O,N F I L,N G I L],[k A A A,k A A K,k A A L,k A A R,k A A S,k E Q M,k D F E,k I D J,k L F L,k E S M,k F A Q,k E Q T,k K T F,k K T E,k E I K,k E L Q,k F A J,k J K B,k F T O,k L K T,k E F R,k G B Q,k K F R]), ([P M Q S,N F G O,P E F I,P D E L,N I L R,N F K O,N E I J,N F I L,N G I L],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k E Q R,k D F B,k A J A,k E S R,k E T F,k F D D,k I D J,k F D E,k L G G,k L G F,k E Q A,k G D J,k G G J,k I D O,k B M L,k O F M,k B F I,k B K O,k D G E,k D G K,k D G O,k F T K,k G M K,k I A B,k B G I,k E S F,k K B E,k K M I,k I M E,k A O T,k I S S,k D O E,k D S O,k M R O,k E F J,k L S T]),
  ([P I L M,N D E F,P F G I,N G K O,N F G O,P K M Q,P E F L,P I M Q,N I M R,N I L R,N E L M],[k A A E,k A A L,k A A M,k A A O,k A A R,k E F J,k D G O,k B K O,k E T F,k F A M,k B K R,k E G S,k K M D,k K E M,k M O J,k A S B,k E I K,k M O O,k A S A,k E Q T,k D O E,k L F S,k G E A]), ([N D E F,P K M Q,P D E L,N G I L,N F G O,P I M Q,N I M R,N I L R],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k A R T,k E F J,k E Q R,k F B O,k F B L,k D J Q,k G M E,k L J I,k F D E,k G Q T,k L G G,k D I O,k D G T,k G D J,k E T Q,k O F Q,k E T I,k L F L,k L M Q,k M L T,k G D L,k I D G,k B L D,k K L F,k F A O,k B L F,k E R D,k K E M]),
  ([P E F I,P D E L,N E I J,N I K R],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O F K,k L K D,k F B O,k F B E,k D F E,k D J Q,k L K E,k F D E,k D F O,k D F S,k D F D,k D F R,k G D J,k D F Q,k K G S,k E E I,k E I Q,k L A R,k L A T,k O F L,k O F O,k F B J,k F D O,k G M E,k O F R,k G A A,k I Q M,k L A F,k E M J]), ([P K M Q,P D E F,P M R S,N E F I,P F I K],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k O E S,k B Q Q,k E M D,k F D D,k D F E,k I B K,k I D K,k L A O,k D F D,k E L S,k D M I,k G A I,k G K I,k F D I,k I Q E,k E I A,k K F G,k K J T,k G A L,k L E L,k L E S,k L J M])
]
private def rs26 : List (List Lit × List Cid) := [
  ([N G I L,P M Q S,N I M R,P D E F,P G K M,N I L M,P F I M,N I L R],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k D A Q,k E M T,k E T I,k L F M,k D M K,k F B O,k F B L,k F D S,k E T R,k E T S,k F D L,k L G G,k D I O,k G K M,k L E I,k D M F,k I O M,k G A J,k E G F,k K F E,k K F T,k G K T,k L F I,k I R S,k G A O,k E G R,k K Q I]), ([P I M Q,P M Q S,N I K R,P D E L,P G K M,P G I L,P D E F,P F I M,P F I Q],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A S,k G O A,k L E D,k L E I,k M S A,k D M G,k F B O,k L K Q,k F D D,k F D E,k F T S,k G A J,k D F R,k I D B,k E L M,k D I O,k I A T,k E O B,k E T S,k L G K,k B J O,k G A Q,k B J L,k E G F,k O E Q,k K F E,k L J M,k G L B,k L F J,k I R S,k G A O,k E G R,k K Q I]),
  ([P D E F,N E F I,N I K R,P D E L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k O E S,k E M A,k L K D,k E M D,k A I G,k F D D,k D F E,k L J F,k L K E,k F D E,k D F O,k D F D,k G E E,k D F R,k F D Q,k G D J,k B R D,k D I Q,k O F T,k E J A,k F A Q,k F D O,k I B R,k O G A,k O G B,k E O L,k L K A,k B K M,k E M R,k O E Q,k G A Q]), ([P D E L,N I K R,N E I J],[k A A A,k A A E,k A A K,k A A R,k A A S,k O F S,k F D E,k O G D,k G D J,k A R T,k E F K,k K T M,k B J D,k B J F]),
  ([P D E G,P E F I,N D E L,N D E F,P M Q S,N I K R,P G I L],[k A A A,k A A D,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k A T A,k J K O,k F B O,k F D D,k D J Q,k I D J,k L J F,k L K E,k F D E,k E M R,k D F S,k E S M,k K E I,k D F R,k I D B,k L K A,k D F Q,k L A T,k L J M,k G R S,k E F R,k E R T,k K F L,k K F R,k L J D,k A T M,k G B I,k E G R,k K Q Q]), ([N F L M,P G I L,N I K R,P M Q S,N E I J,N D E F],[k A A A,k A A D,k A A L,k A A M,k A A O,k A A R,k A A S,k O G E,k F B O,k F B E,k F D D,k D J Q,k K T M,k L K E,k D F S,k E F K,k D F R,k D F Q,k O G F,k E G A,k B J O,k B J L,k A T M,k E G K,k E G R,k L K A,k G J F,k G R S,k G S T,k E I S,k L B G,k E Q S,k B O L,k J K Q,k O E T,k B O K,k E B M,k O A A]),
  ([P G I L,P M Q S,N D E F,N I K R,N E I J],[k A A D,k A A E,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k O G G,k F B G,k F B O,k F D D,k D J Q,k F D E,k B S R,k D F S,k G S I,k B S S,k D F Q,k E F S,k J K G,k B J B,k L B A,k E J I,k E J Q,k B I F,k L K A,k E F K,k I A T,k B O F,k B O G]), ([N E F I,P M Q S,N E I J,P K O T,N G I L,N I M R,N D E F],[k A A A,k A A B,k A A E,k A A L,k A A R,k A A S,k E F K,k E F L,k D F E,k F D E,k K S T,k K T M,k I B Q,k I B R,k I B E,k G S I,k F A J,k L F L,k D D F,k E J S,k J K I]),
  ([N I L M,P D F I,N I M R,P I M Q,P E F G,P M Q S,N F G O,N G K O,N E I J,N D E L,P E F K,N G I L],[k A A A,k A A L,k A A M,k A A R,k A A S,k L K Q,k I D J,k L F L,k D I O,k E S M,k E J S,k E Q T,k K F R,k A T M,k E G R,k J K B,k F R L,k G J F,k B B M,k E B M,k I Q A,k B B L,k I E T,k D O L]), ([P I M Q,P M Q S,N D E F,N I L R,N I M R,N E I J,N D E L,N G I L,P E F I],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A M,k A A O,k A A S,k E Q R,k G R S,k D F B,k E T K,k F B O,k E T F,k F B E,k F D D,k F D E,k E I T,k L B K,k L B J,k L G G,k L B G,k L G F,k E F S,k E F R,k E F J,k O G K,k D G O,k G M K,k G Q L,k I A B,k A O T,k K B A,k E G Q,k L S T,k M O J,k D O E]),
  ([P M Q S,N D E F,N E I J,N I K R],[k A A A,k A A B,k A A E,k A A L,k A A M,k A A R,k A A S,k O G E,k O G I,k L K D,k F B O,k L J F,k L K E,k F D E,k D F O,k D F S,k D A G,k D F R,k E T G,k O G J,k O G L,k D G G,k E T R,k L F R,k D A L]), ([N E I L,N I L M,P E G K,P E F G,P G K L],[k A A L,k A A R,k K F T,k K E M,k D J Q,k E R D]),
  ([N I L M,P M O T,N E I J,P D F J,P I L Q,N D E L,P E F G,N L Q R,N B I J,N F G O,N G I L],[k A A A,k A A B,k A A L,k A A R,k O E S,k E T I,k L F L,k L M Q,k E Q T,k M L T,k I D G,k F A O,k O G O,k A T M,k F R K,k J K B,k I G S,k D T B]), ([P E I L,N G J O,P K M Q,N F G O,N E I J,P D F J,P D G I,P I L M,N D E L],[k A A B,k A A E,k A A L,k A A R,k A A S,k A T M,k J L A,k F D E,k A S F,k E E J,k F R J,k G I T,k E G E,k I G R,k G T E,k D R A,k E Q T,k I Q B]),
  ([N G I L,P K M Q,N F G O,N D E F,N I L R,P E F L,P I M Q,N D E L,N E I J,P D F J,N I M O],[k A A A,k A A E,k A A I,k A A L,k A A M,k A A O,k A A R,k E F J,k E J O,k E Q R,k F B O,k E T F,k F D D,k G M E,k L J I,k G Q T,k L G G,k L G F,k D G T,k E T Q,k O G Q,k D G E,k D G O,k O G R,k F A L,k A T L,k E G Q,k K L T,k K E M,k K B A,k M O J,k E I K,k D O E,k M O O,k G E A,k E Q T,k L F S]), ([N D E F,N I K R,N E I J],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k O E S,k O G E,k O G M,k L K D,k F B G,k F B O,k E T F,k F B E,k F D D,k D F E,k D J Q,k F B J,k F D O,k D F O,k D F S,k D F D,k I B K,k L J I,k D F Q,k E F K,k G R J,k E R K,k L A R,k L A S,k L B A,k E F J,k E F Q,k E F S,k G S D,k E J B,k O G S,k G Q Q,k B O I,k E Q J,k E R D,k G L F,k G Q G,k G S M,k I Q G,k I Q I,k D T J,k E G A,k E I A,k F O Q,k K K I,k F E I,k G B F,k D O E,k L I T,k K A K])
]
private def rs27 : List (List Lit × List Cid) := [
  ([N E I L,N I L M,N I M O,P G I L,N D E L,N I K O,N I L R],[k A A A,k A A D,k A A K,k A A L,k A A R,k A A S,k O E S,k B K S,k B J L,k D F E,k K G A,k E O L,k B J O,k D F D,k E I A,k E M S,k E O B,k I Q G,k G L F,k G L K,k F D O]), ([N I L M,P G I L,P D E F,N I K O,N E I J,N D E L,N I M R,N I L R],[k A A A,k A A D,k A A E,k A A M,k A A O,k A A R,k A A S,k O E S,k A R S,k F B K,k F B L,k F D D,k D F E,k L K F,k D I O,k D F D,k D L A,k O I A,k A T M,k B I G,k D S J,k E G K,k E G M,k E G R,k E L T,k L J K,k L J M,k L K A,k K F F,k O F T,k K J A,k L E E,k D K I,k F D M,k F D O,k F K S,k F D J,k K Q I,k E L M,k F L J,k I A S,k L F K,k L J R]),
  ([P G I L,P D E F,N I K O,N E I J,N D E L,N I M R,N I L R],[k A A E,k A A I,k A A K,k A A S,k O I B,k F D E,k M T M,k G L G,k E M D,k I O O]), ([P K M Q,P M R S,P D E F,N I K O],[k A A A,k A A K,k A A L,k A A R,k G M E,k I Q M,k E M J,k L A F,k G A A,k E L T,k O F T]),
  ([P I L M,P D E F,P M Q S,N E F L],[k A A E,k A A I,k A A K,k A A S,k D G E,k F D E,k E M M,k I B R,k L E F,k E M D,k G A B]), ([N I K R,N E I J],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O G E,k O G T,k L K D,k F B O,k D J Q,k L K E,k A R O,k A R S,k D F O,k D F S,k D F R,k F D Q,k D F Q,k O I D,k O I E,k E Q O,k L G G,k F A Q,k F D O,k F T O,k O I F,k E L Q,k O G A,k K T F,k E I S,k B B S]),
  ([P F I M,P D G J,P M Q S,N G K O,N D E L,P G K M,P L M O,P D E F,P I M Q],[k A A A,k A A K,k A A M,k A A O,k A A R,k A A S,k F S J,k L E T,k F D S,k D F E,k G A M,k K O K,k J M K,k J M L,k F A J,k D T L,k I B Q,k I I D]), ([N G I L,N D E L,P G K M,P F J M,P M Q S,N E F I,P D E F,N I L M],[k A A L,k A A R,k A A S,k A R O,k D A Q,k E M B,k E T I,k L F L,k E T R,k B B S,k D D B,k E J S,k E O E,k D D A,k O I I,k B Q T,k K F A,k J K D,k E G F]),
  ([N F I M,N D E L,P F J M,P M Q S,N D F L,N I L M,N E F I],[k A A A,k A A B,k A A K,k A A L,k A A R,k A A S,k B Q T,k B R J,k B I R,k E M B,k J L D,k K F B,k B J E,k E I A,k B A M,k D S Q,k A T E,k I Q E,k J M F,k E I G,k A T M,k E O S,k K Q E,k G K S,k F I S,k I F O]), ([N F I J,P L M O,P G I L,P D K M,P D E F,P Q R T,P L Q S,N D E L,P G K M,P M Q S,P F I M,N E F I],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k A R S,k E L S,k D M K,k F D D,k F D R,k L K A,k B S G,k F S J,k G K M,k L E D,k L E O,k B S F,k A G Q,k D R B,k I Q E,k F T S,k G A L,k A G O,k F J E,k E I A,k E L M,k K K A,k K F G,k I A S,k I A T,k D S Q,k J M L,k J M M,k A M T,k B T D,k L J R,k K F K,k B F S,k D T Q,k E D I,k L F K,k I S F,k B F R,k A F M,k I I B,k F L J,k F Q E,k D O J,k D O S,k I S B,k J A F,k B E F,k K Q F,k E K A]),
  ([P L M O,P G I L,P M R S,N I L M,N K Q R,N D E L,P D E F,P L Q S,P M Q S,P D K M,P Q R T,P G K M,P F I M,N E F I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k A R S,k O I L,k D F B,k J L D,k D M E,k D M K,k F D D,k F D S,k D F E,k B O F,k K S T,k K T M,k I B M,k D M D,k I B Q,k B O G,k I B D,k F S M,k G L A,k L E B,k E K T,k F A J,k I A S,k G A K,k B G A,k K K A,k B A D,k J M K,k J M M,k E I A,k E J S,k B F S,k D T Q,k E D I,k E K K,k K F O,k K G A,k K E F,k B E O,k B F R,k I J L,k A J T,k I L M,k A T A,k M E O,k F J F,k D O S,k E G A,k L K A,k J G J,k M F K]), ([N D E L,P L Q S,P Q R T,N E I J,P D E F,P M Q S,N I L M,P D K M,P G K M,N E F I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k A R O,k A R S,k B I A,k J L D,k D M G,k F D D,k D J O,k F B F,k I D L,k E M L,k D L A,k O I J,k O I K,k O I M,k E I F,k E K E,k K J B,k K Q L,k A T J,k F E E,k G A O,k E G K,k D O M,k L F K,k G F T,k L J R]),
  ([N I J O,P M Q S,N I L M,N E F I,N E I J],[k A A A,k A A B,k A A D,k A A K,k A A R,k A A S,k E L S,k E G K,k D A E,k E M R,k D F E,k F B F,k G K G,k K T M,k D A D,k I B Q,k I O M,k G L B,k F A J,k E G E,k I R S,k K F S]), ([N E I L,P F L M,N B F G,P F I L,N I L M,N E L M,P L M R,P M Q S,P D E F,P G K M],[k A A A,k A A K,k A A L,k A A R,k A A S,k B R G,k B K S,k E G O,k D F E,k K G A,k E O L,k M S B,k E I A,k G K M,k J B S,k I Q E,k E O S,k I B Q]),
  ([P F L M,N E F L,N I L M,P G K M,P M Q S,P D E F,P Q R T,N G I M,P I J O,P L Q S,P D E L,N B F G,P F I L],[k A A A,k A A B,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M T J,k A I G,k G D L,k F D D,k D J O,k E T R,k F B F,k L J M,k B M Q,k B T E,k F S O,k G E R,k G L B,k O I R,k I L L,k J L E,k A T K,k B K E,k I R S,k D O M,k I R T,k D S J,k G F T,k E I A,k E I D,k L J R,k K F K,k L F K,k F L J,k K Q I,k K Q K,k J M E,k E K T,k F A J,k D O Q,k J M B,k J A G,k E J S,k I L O,k K E F,k L F L,k D Q J,k I S F]), ([P F I M,P G K M,N I L M,P M Q S,P D E F,P Q R T,P I J O,P L Q S,P D E L,P F I L],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k F D D,k L K A,k G K M,k L E D,k L E I,k F T S,k G A J,k E L M,k A M E,k I A T,k O I S,k K F G,k K T M,k E I A,k I Q E])
]
private def rs28 : List (List Lit × List Cid) := [
  ([P E J M,P M Q S,P F I L,N F I M,P D E J,N D F M,P A E J],[k A A E,k A A K,k A A S,k J M O,k I M S,k J B S,k F D E,k I K D,k F K K]), ([N K M Q,N I L M,N E F I,P D E F,N E I J],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A R,k A A S,k O E S,k E M B,k B I A,k D K I,k A I G,k D M K,k D F E,k D J O,k E L F,k F A Q,k F D M,k F D O,k E M J,k F D J,k F D R,k E M L,k O I Q,k O I O,k O I T,k B I R,k B Q T,k E M G,k K F A,k K F B,k E M Q,k E A L,k E I A,k G F A,k I Q E,k I Q G,k O J A,k G L J,k E O S,k K T B,k G M I,k L K T,k M L T,k F I S,k K T K,k L F L,k D Q S,k G K E]),
  ([N E J M,N I L M,P F I L,P I L Q,N F I J,N D I J],[k A A K,k A A L,k A A R,k O E S,k B M A,k D J O,k E I A,k E O R,k A T E,k I Q E,k G B M,k G K K,k E O J,k L M Q]), ([N I L M,P D E F,N E F I,N E I J],[k A A A,k A A K,k A A L,k A A M,k A A O,k A A R,k E M B,k B I A,k O J B,k F D D,k E M J,k D J T,k G Q K,k I B K,k L J I,k L A O,k M S Q,k D J S,k E L S,k O J D,k G A I,k F D Q,k L J M,k G D F,k E I A,k K F G,k K J T,k L E S,k G A L]),
  ([P D E F,N E F I],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A R,k A A S,k O E S,k M T J,k E M D,k F D E,k O J E,k G K J,k I B R,k I B S,k F D O,k D M I,k I B K,k F D I,k I Q E,k L E L,k E I A,k G A L,k K J T]), ([N E F I,N E I J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O J F,k B I A,k D F B,k E M D,k D M K,k F D D,k D F E,k F D E,k A R I,k E F K,k A R L,k O A E,k F D R,k E G K,k E G Q,k B O F,k I B I,k I B K,k I B O,k K S T,k K T M,k A T F,k E I A,k D L A,k F D Q,k L D Q,k L K A,k B G O,k B O G,k F D J,k F A Q,k F D O,k A R A,k D D S,k F S O,k G L B,k G S I,k I A B,k I A T,k I B E,k I B Q,k E G A,k J K J,k J K K,k E K T,k F A J,k B F S,k D T Q,k E D I,k E K K,k B G A,k D D F,k B F R,k I O F,k I J L,k I L M,k J K I,k B E S,k F J F,k D O J,k D O S,k A F L,k E J S,k L F L,k F S T,k I L S,k M F K,k E J Q,k J G J,k D G D]),
  ([P F G I,N G I M,N E I J,P M R S,N A B L,N F G J,P G I L,P B F G,P E F G],[k A A L,k A A M,k A A O,k A A R,k D A K,k I K L,k I R L,k G G O,k F D D,k A G M,k E A R,k A D F,k E B D,k L G O,k D Q F,k G J T,k K I A]), ([N G I M,N D E I,P F J M,N E I J,P B I M,P M R S,N A B L,N F G J,P G I L,P B F G,P E F G],[k A A G,k A A L,k A A M,k A A O,k A A R,k O J I,k D M E,k D M K,k F D S,k E Q S,k K T B,k D M D,k E J B,k J F S,k J L T,k G J E,k K Q A,k D Q L,k F I M]),
  ([N D E I,N F G J,P M Q S,P I M Q,P L Q R,P B L M,P L M R,P F J M,N E I J,P M R S,P B I M,P G I L,P B F G,P E F G],[k A A A,k A A D,k A A G,k A A M,k A A R,k A A S,k D S J,k F K L,k D M E,k D M K,k I D J,k O J J,k D M D,k F D M,k G L K,k G S T,k D R F,k E G A,k A E B,k J E T,k J J F,k L J E,k D E K,k F M A,k F J O,k K Q Q,k J G S,k E G R]), ([P G J K,P I M Q,P B L M,P E I L,N I L M,P M Q S,P L Q R,P L M R,P F J M,N E I J,P M R S,N D E F,N F L M],[k A A K,k A A R,k A Q E,k O J G,k F K L,k A M S,k K T L,k L F L,k A O A,k E F G,k A D M,k D Q S,k O J K,k G B S,k I K A,k M T F]),
  ([P E L M,P G I L,P D F M,N A D F,P F I L,P D F I,P F G I,P M Q S,P L Q R],[k A A A,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k D M G,k F B E,k I D J,k D L I,k F D E,k F D M,k G D K,k G J T,k B M Q,k J K Q,k I R E,k K S S,k D T B,k D M R,k L D J,k F F I,k K D O]), ([N E L M,P D G J,P E I L,N A B L,P G J M,N D E F,N E I J,P M R S,P F G K,P G K M,P I M Q,P B J K],[k O J G,k K G R,k M T Q,k D R S,k J M B,k I K A]),
  ([P I J O,P B L M,P F I L,P M Q S,P E I L,P G J M,N E I J,P B J K,P F J M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O J G,k A Q K,k D M G,k D M K,k F D D,k D B S,k G M Q,k F D E,k B I G,k F T T,k G R I,k F D R,k L K A,k D K I,k F K K,k G M R,k G R K,k G S I,k G R S,k F D J,k D D G,k L J M,k G R M,k L J R,k O J L,k D D B,k E B G,k E J S,k E Q T,k D D A,k I O E,k J M R,k B O E,k I K M,k I K D,k E A S,k I M T,k O J O,k B M R,k G J S,k O J M,k B M S,k I J E,k E T I,k F I M,k J G A]), ([P B L M,P G J M,N E I J,P F I L,P M Q S,N D E J,P F J M,P B J L],[k A A E,k A A L,k A A S,k O J G,k F D E,k B I L,k F K K,k B I J,k A E G,k D R M,k O J Q,k B K J,k E G K,k B K I,k I K A,k D S M]),
  ([P D E I,P F J K,N D E F,N B L M,N A B L,P E I L],[k A A K,k A A R,k I K A,k J B R,k D S A,k K G L]), ([N A B L,N B L M,P F I L,N E I J,P M Q S,P E I L,P D J M,P F J M,P B J L],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D R O,k D R R,k O J G,k I M K,k I M M,k A E G,k D M G,k F D D,k F D S,k I D J,k I M O,k D L K,k B I G,k F T T,k D T Q,k E B D,k D R M,k I D L,k F D M,k G R M,k G S G,k J D S,k O J S,k D L A,k J B A,k D S J,k E G K,k J M E,k E B J,k A D M,k I M J,k L J R,k L K A,k D R D,k J Q D,k G J F,k G R S,k L D K,k D Q L,k J M T,k A D F,k I R E,k J E S,k D M T,k I T Q,k K S S,k K D O,k F F I])
]
private def rs29 : List (List Lit × List Cid) := [
  ([P D F M,P E S T,N D F J,P M Q S,P F M Q],[k A A K,k G F A,k K D O,k D M T,k F F I]), ([N B E L,P F J K,P G I L,P M Q S,P I M Q,N F L M,N B L Q,P E I M,N F I M,P G J M,P F I L,P B J K,N B F J,P L Q R],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k A M B,k D M G,k D M K,k F D D,k G M Q,k J A M,k J A T,k D L I,k E S T,k F D R,k F D M,k F S B,k G D K,k B M Q,k I L B,k J L A,k K S S,k D R D,k L D K,k O K A,k I T Q,k I R E,k E I S,k J M R,k K K G,k E J S,k A L E,k K T K,k E D M,k D Q S,k G S S,k I R L,k K T B]),
  ([P B D F,P F J O,N L S T,P Q R T,P I Q S,P D F I,P F I L],[k A A M,k A A O,k G E L,k G E G,k F D D,k L L M,k L B M]), ([P F J K,P G I L,P F I L,N F I M,N D E F,P E I M,P A B E,P L Q R,P M Q S,P B J K,P I M Q,N F L M,N B L Q,P G J M,N B L M],[k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k O E S,k E F M,k B I Q,k B L O,k D I T,k F R L,k K R M,k A B B,k D M K,k F D D,k G M Q,k J D S,k E F D,k B L M,k D I S,k A F S,k F D R,k F D M,k O K B,k F M S,k F I D,k F I F,k F I J,k J Q D,k K I A,k K L D,k K L L,k E A B,k E I S,k L D K,k O K D,k D M T,k E B T,k F F A,k J R S]),
  ([P G I M,P J K Q,P E J K,P L Q R,P A B E,P E G S,P M Q S,P I M Q],[k A A D,k A A R,k A A S,k G S T,k L I I,k I A I,k E D M,k F D M,k F G K,k F G O,k K J E,k L J E]), ([P B E L,P G I L,P I J O,N B L M,N J M Q,P D F J,N G I M,P E I M,P M Q S,P A B E,P L Q R],[k A A G,k A A K,k A A L,k A A M,k A A R,k A A S,k O E S,k F I F,k D M G,k A I S,k D M K,k D L I,k E S I,k E T R,k F B T,k F D B,k F D R,k F I E,k G G K,k J D E,k D I T,k K R M,k K L J,k K L L,k J M I,k J Q M,k D I S,k F I J,k O I G,k E Q S,k F F A,k D M R,k M G J,k G O J,k G O K,k E Q T,k L L L,k L L M,k E S E,k L G L]),
  ([P G I L,P B J K,P M Q S,P F I L,P I J O,N B L M,N J M Q,P E I M,P E J K,N E I J,N D I J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O J G,k A Q K,k J B R,k F D D,k G M Q,k E F D,k E K T,k E S I,k F A J,k F B T,k L M M,k B I L,k F T T,k G R I,k D S J,k E G Q,k L K A,k D K I,k D L A,k G S I,k O J T,k B L O,k F R L,k G J F,k G R S,k K Q Q,k F D J,k B L M,k D Q L,k G R M,k F M S,k L J R,k F K M,k O K E,k E E J,k E J B,k E S D,k B B O,k B D K,k I G S,k O K F,k J O E,k O K G,k I R G,k J A L,k J E S,k I T R,k B A L,k O J M,k K S S,k B O E,k B O M,k E Q T,k E R G,k J L B,k K D R,k D O I,k F F I]), ([N B E L,N D F G,P L Q R,P M Q S,P B J K,P J K Q,P F I L,P D F I],[k A A K,k A A M,k A A O,k A A R,k A A S,k J E S,k I R E,k F B E,k G M Q,k D M R,k E B M,k I T Q,k F D M,k L D J,k K S S,k K D O,k F F I]),
  ([P B J K,P E I M,P M Q S,P I J O,N B L M,N J M Q,P F I L,P E J K,N E I J,N D I J],[k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O J G,k O K I,k J B R,k F D D,k G M Q,k E F D,k F A J,k L M M,k L K A,k D K I,k G R K,k D L A,k B L O,k G J F,k G R S,k K R M,k F D J,k L F L,k B L M,k D Q L,k G R M,k E J S,k E Q T,k F A E,k F I K,k E T L,k J M R,k J K B,k O K J,k A L T,k F I J,k J M K,k E T O,k F F A,k G E G,k D M R]), ([N A B D,N B D F,P I J O,N B L M,N J M Q,P B E L,N G I M,P E I M,P M Q S,P A B E,P L Q R,N I L M],[k A A G,k A A L,k A A R,k A A S,k D M R,k D M T,k I I Q,k D M G,k D L I,k F A J,k O K G,k G G K,k L F L,k J Q K,k E Q T]),
  ([P A B D,N E L M,N A E I,N E I J,P E L S],[k A A K,k A A L,k A A R,k I G Q,k F F A,k E D I,k J M M]), ([P B E L,N G I M,P F I L,N E I J,N B L M,N J M Q,P I J O,P E I M,P M Q S],[k A A A,k A A E,k A A G,k A A M,k A A O,k A A R,k A A S,k O E S,k O J G,k D M K,k F D D,k I D J,k E F D,k E T R,k F B T,k F D R,k D K I,k G J S,k G R K,k D I T,k F R L,k G J F,k G R S,k K R M,k F D J,k D I S,k D Q L,k O K M,k G R M,k F I G,k F I J,k L J R,k K L L,k O K L,k E I S,k I O T,k G E G,k O K D,k L L J,k E J E]),
  ([N A B D,N B E L,N B L M,N I L M,N G I M,N J M Q,P A B J,P F I L,P M Q S,N F I M],[k A A B,k A A L,k A A R,k A A S,k A B J,k E F B,k E F D,k E K T,k A K J,k J A J,k J A R,k J B B,k A K K,k F S A,k I L B,k A D J,k I L J,k E J B,k M G J,k E Q T,k I L K,k L F L,k A D S,k I L D]), ([P E I M,P I J O,P F I L,N E I J,N B L M,N J M Q,P M Q S,P E J K,N D I J],[k A A A,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O J G,k O K K,k F D D,k I A I,k J D Q,k J E A,k E F B,k E F D,k E S I,k F B T,k L M M,k D R M,k L K A,k D K I,k G R K,k D L A,k A D B,k A E D,k B L O,k F R L,k G R S,k K Q Q,k K R M,k F D J,k E F A,k F K E,k B L M,k G R M,k L J R,k O K F,k O K O,k O K Q,k I G Q,k O K M,k E D I,k B M M,k F S A,k J M T,k J O S,k K S S,k I L F,k I K T,k F F I,k I M R,k K D S,k K D O,k I T S,k E E L,k A D K,k A M M,k I L B]),
  ([P F G I,P B E L,P F M Q,P M Q S,P K O T,P I K O,N E F J,P A D J,P D J M,P E F G,P G I L],[k F Q J,k G G O,k G Q R,k I O B,k D Q F,k L L K,k K R I,k F I J]), ([N D E I,N B L M,P M Q S,N E I J,P F I L,N J M Q,P E J K,N D I J],[k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k E G J,k E G K,k O J G,k E G Q,k D M K,k F D D,k I A I,k E F D,k E K T,k E S I,k F A J,k D F D,k O K R,k A R G,k F D R,k L K A,k D K I,k G R K,k B K K,k B K L,k E G R,k J L T,k J M B,k J M E,k G R S,k F D J,k E G M,k E J B,k E J S,k D T Q,k E D I,k E K J,k G R M,k K G L,k K T K,k L F L,k J A G,k J A J,k L J R,k E F Q,k E F G,k L D K,k O K S,k K T B,k L G B,k F T E,k G M A,k I M D,k I S M,k D Q F])
]
private def rs30 : List (List Lit × List Cid) := [
  ([P G I M,P L S T,P B G L,P M Q S,P I M Q],[k A A D,k G L K,k L I I,k D R F,k F J M]), ([N E F M,N A B E,N F L M,N I L Q,N B E J,N D E F,N I L M,N G I Q,P G K M,P G J M],[k A A G,k A A L,k A A M,k A A R,k O E S,k D Q G,k E F T,k J L M,k J L L,k D M K,k L O F,k E J S,k F D R,k K T L,k K T R,k E F G,k G G O]),
  ([N A B E,P F J M,P D F I,N A B D,N I L Q,N B L M,N E I M,N I L M,P G J M,N D E F,P M Q S,N F L M,P E J K,P B G L,P D E L,N I L S,P A B L,N E I Q],[k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k B L E,k D M K,k F B E,k F D D,k D B S,k I A I,k J D Q,k E O L,k E T E,k F D M,k A D B,k D Q Q,k D R M,k K M J,k K O E,k L L M,k F K M,k G D O,k O L A,k J B E,k K F K,k G L M,k O L B,k K R I,k L D J,k L D K,k E F J,k B J A,k E F Q,k K G J,k J J D,k K G L,k E Q T,k A B O,k E J B,k K G M,k L F L,k D Q S,k B B G,k D Q J,k G A Q,k M G Q,k J L Q,k E R G,k G I O]), ([N E G M,N D E G,P D J M,N B E G],[k A A L,k A A R,k J A E,k J L S,k E D I]),
  ([P G J K,P E G M,P A B E,N I L S,P M Q S,P B E L,P D G I,N D E G,N A B D,N E I M,N D I M],[k A A M,k A A O,k A A R,k A A S,k F D D,k I D E,k J Q I,k K G M,k E K F,k F D M,k D O I,k E G E,k D I T,k L G T,k D I S,k K R K,k G F J,k F I J,k L G M,k L L M]), ([N G J K,N I L S,P B E L,P A B E,P M Q S,P D F I,N A B D,N D E F,P G J M,N D I M,N E I M,N B E F],[k A A A,k A A L,k A A M,k A A O,k A A R,k A A S,k E E M,k E Q T,k F B E,k I D J,k E K F,k J A D,k J Q G,k K G J,k F D M,k D I T,k D M R,k E D J,k D I S,k L D J,k G E L,k K R I,k L B L,k F I J,k L L M]),
  ([N L S T,N E I Q,N D E J,P I J O,N I L S,P Q R T],[k A A M,k A A O,k L L J,k L L M,k F D D,k E I E,k K M J]), ([N J M Q,P M Q S,N D E J,P F I L,N E I J],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A R,k A A S,k O E S,k A T F,k O J G,k D F B,k E I A,k I D J,k E F B,k E K T,k E S I,k F A J,k F B T,k F D E,k B I L,k F T T,k D K I,k G R K,k I D O,k B I J,k G S I,k F D J,k A Q L,k G R M,k O J R,k O J T,k O K T,k A I O,k A R D,k A T M,k F E K,k G B Q,k I R B,k I S K,k J B R,k E O L,k D I T,k G G B,k D I S,k G B T,k O L D,k A B A,k F G B,k O L G,k K G M,k L F L,k M E O,k O L I,k O L A,k K F K,k A S I,k F G G,k F L K,k O L E,k O L F]),
  ([N G I M,N D G J,P G I L,P F I L,P E I L,N E G J,N D I J,P J M Q,P M Q S,N F G I,P E J K],[k A A D,k A A K,k A A L,k A A R,k A A S,k E Q S,k E Q G,k D J O,k I A I,k K F K,k K T B,k L K T,k E S M,k B S L,k E B D,k E J B,k F R A,k G B Q,k B S K,k F S K,k B B O,k I G O,k E S G,k K D M,k D T F,k J M A,k J O F,k K S Q,k G F F,k F F I,k D O I]), ([P G J K,P L Q R,P E J K,P E G S,P A D E,P M Q S,P I M Q,P F I L,N D I J,P J M Q,N D E F,N D E M,N F L M,N I L M],[k A A A,k A A D,k A A G,k A A M,k A A R,k A A S,k O E S,k D M K,k D B T,k D F E,k D J R,k I A I,k J Q E,k K G A,k K T L,k K T M,k L F L,k E T E,k G T F,k L I K,k L K T,k F D M,k E F G,k E F K,k G Q R,k G G R,k O L K,k G S T,k O K F,k E G A,k D Q I,k F L M,k F M A,k K J D,k L J E]),
  ([P G I L,P F G I,P F I L,P M Q S,N E I J,P E L S,N D F G,P I M Q,P I L S,N D E I,N G K O,P D G I,P B G I],[k A A A,k A A E,k A A M,k A A O,k A A R,k A A S,k O E S,k O J G,k E G K,k F O L,k F J J,k F D D,k I D J,k G R S,k D T L,k D R I,k D K I,k F A Q,k F D J,k J M D,k J M S,k G L I,k F R L,k F O F,k G E G,k L J R,k D M R,k I T O,k O K M,k O J M]), ([P A B D,P L M O,P M O T,P F I L,P I L S,P G K M,N F I M,N G K O,P D G J,N A E J,P E L S],[k A A K,k I I J,k F F A,k E D D,k J M L,k J M S,k K S R,k K D M,k F F I]),
  ([P M Q S,P F I L,N E I J,N D E J],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O J G,k A T F,k O L J,k E I A,k F D D,k D F E,k D J O,k I D J,k F D E,k B I L,k F T T,k G R I,k D J R,k B M A,k D F M,k G M I,k L K T,k D K I,k F A Q,k G R K,k B I J,k G S I,k B M E,k F R S,k K Q S,k K R Q,k D F L,k G G R,k F D J,k G B Q,k B M J,k G R S,k G R M,k D S J,k E G K,k G D Q,k L J R,k O L L,k D D B,k E B G,k E E M,k E J S,k E Q T,k D D A,k F T B,k A O D,k B E A,k B O E,k J K B,k F A I,k O L M,k E T I,k O L O,k D M R,k G E G,k B B O,k J M S,k E J D,k D O J,k G S E,k I O R]), ([N G I L,N K M T,N L Q S,N I L M],[k A A L,k A A R,k O E S,k E T I,k L F L,k L M Q,k F A D,k D K R]),
  ([N G J K,P I L S,N F I K,P F I L,N M R T,N A B D,N D E I,N E I J,P J L Q,P G J L],[k A A L,k A A O,k E G L,k O J G,k D D B,k E J S,k E Q T,k F A D,k D F J,k A R G,k D D A,k F O O,k G O M,k O A E,k D T L,k D M R,k F A R,k F D Q,k G E F,k E I Q,k J M S,k L L O,k G R T]), ([N D F I,P D F G,P M R S,P L M R,P K M Q,P G L Q,N F I J],[k A A L,k A A R,k B B R,k D T D,k E J B,k F O B,k L A D,k K T D,k F O E,k L I R])
]
private def rs31 : List (List Lit × List Cid) := [
  ([N I K O,P G L S,P M R S,P E J K,P L M R,N E I J,P K M Q,N D G I,N D E I],[k A A D,k A A R,k E J K,k E G J,k E G M,k K K I,k B T R,k D F D,k L G D,k G I S,k G S M,k D Q L,k E D M,k F G J,k F G M,k K F M,k L I R]), ([P I L S,N A B D,N E I J,P K M Q,P E J K,P F I L],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O J G,k F D D,k D F E,k I B K,k K K I,k L J I,k F D E,k B I L,k F Q L,k F T T,k D F D,k G R M,k G R K,k B I J,k O A E,k G R J,k F A T,k F B S,k F D J,k G B M,k F D Q,k D S J,k E G K,k L J M,k L M R,k D L D,k E S O,k O L R,k B T S,k D B E,k O L S,k D B D,k G Q J,k I B A,k D O I,k D T R,k G F E,k G Q Q,k O M A,k E I I,k O L T,k G E F,k D M T,k D O A,k G Q D,k J O F,k E S B,k L L O,k G T A,k L I O,k E G A,k F L R]),
  ([P D F I,N A B D,P E J K,P K M Q,P I M Q,N E I J,P F I L],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O J G,k O M B,k F D D,k I A J,k L J F,k L J I,k F D E,k B I L,k F T T,k L K R,k D M I,k D I D,k G E F,k G Q B,k G O T,k B I J,k O A E,k D L E,k F A T,k F D J,k D M R,k D M T,k D L S,k G B M,k F D Q,k O L R,k G Q D,k E G K,k G O G,k E S B,k L J M,k L L K,k E G M,k E Q J,k G I R,k G Q F,k G S L,k D Q L,k O M A,k E D M,k E O I,k F G J]), ([N A B D,P K M Q,P E J K,P I M Q,N E I J,P F I L],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O J G,k O M B,k O M D,k F D D,k D F E,k I A J,k I B K,k L J I,k F D E,k F T T,k L K R,k D F D,k D M I,k E I O,k D I D,k F Q K,k G R O,k G R K,k O A E,k G R J,k D L E,k F A T,k F D J,k D L S,k L J M,k F D Q,k E I Q,k O L R,k O L T,k L L K,k E I I,k F A D,k G Q Q,k I B A,k D T R]),
  ([N D F I,N A E F,P A B D,N F L M,P K M Q,P F L Q,N F I J],[k A A L,k A A R,k B B R,k E B O,k E J B,k F F K,k G S D,k J O D,k I G K,k E D I]), ([P F I L,N D E J,N E I J],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O J G,k O L Q,k D F B,k E I A,k F D D,k F D E,k B I L,k F T T,k G R I,k F B J,k F D O,k B Q S,k G R K,k B I J,k O A E,k K L M,k L J I,k O M E,k F D Q,k B R R,k F Q K,k G B M,k G R M,k F E T,k B R Q,k E G K,k F B S,k L J M,k G S J,k O M F,k B B S,k J S K,k B D I,k F F G,k F F R,k K S L,k E D I,k J M M]),
  ([N I L S,P I L Q,N F I L],[k O E S,k D I A,k E R R,k L L T,k D L S]), ([N L Q S,P K O T,N K M R,P L M O,P L M R],[k A A L,k A A R,k O E S,k D J Q,k L M Q,k D K R,k D K S]),
  ([P L Q S,P K M Q,P A B D,N E I J,P E I L],[k A A A,k A A K,k A A L,k A A R,k L J I,k F R K,k K S G,k I G Q,k F F G,k E D I,k J T E]), ([P D J K,P L M R,P E J K,P A B D,N D E L,P K L Q],[k A A B,k A A K,k A A O,k A A R,k J T D,k J M M,k F F F,k F F G,k K Q B,k K S L,k F D Q]),
  ([P B D J,N L Q S,P E I L,P I L Q,P A B D,P J M Q,N E I J,N B I J],[k A A E,k A A L,k A A R,k A A S,k O E S,k F F S,k I G Q,k A K B,k D J O,k F D E,k F F M,k E K S,k F R J,k L M Q,k E K E]), ([P K M Q,P A B D,P E J K,N E I J],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A R,k O E S,k F E Q,k D J T,k G M E,k I A J,k K K Q,k K L M,k L J I,k O M G,k D J S,k D M I,k F E M,k F E T,k F D I,k E G Q,k O M K,k F D J,k O M M,k E D I,k J T D,k O M L,k F F G,k E R M,k K S F]),
  ([P I L Q,N I L M,P L Q S,N D E I,N E I J,N F G O,P A B D,P D F J],[k A A D,k A A K,k A A L,k A A R,k E G O,k F R K,k K Q O,k I G S,k F E J,k D T B,k E G A,k J K B,k G S Q,k E Q T,k L F L]), ([N B D J,N F K O,P A B D,P A F J,P E J K,P L Q R,P J K Q,P I M Q,N E I J,P B F J,N D E I,N F G O],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A R,k A A S,k O E S,k O M O,k A J J,k A T G,k E G Q,k A B D,k D K A,k E D I,k F D E,k E S M,k F D O,k E B M,k O M G,k I A F,k D K Q,k J M E,k I A B,k J K B,k J S F,k F R L,k K Q Q,k K R M,k K S J,k E R L,k E Q T,k I G R,k O K F,k F F A,k O K M,k F F G,k L F L,k D R E,k F R T,k J K Q,k I K T,k E Q S,k I T T,k J T B]),
  ([N D E I,P A B D,P E J M,N E I J,P E J K,N F I L],[k A A E,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k E G K,k O M O,k E G Q,k F D D,k F D E,k D K I,k D L B,k E S M,k F A Q,k F D O,k L K A,k F D J,k D L A,k I A B,k K T F,k K T G,k B S L,k E B D,k E E J,k E J B,k E S D,k B S K,k B Q G,k O M Q,k E R Q,k O M R,k I G Q,k F R L,k J L T,k J M A,k E S I,k M L O,k F R S]), ([P A B D,P E J K,P E J M,N E I J,N F I L],[k A A E,k A A I,k A A K,k A A R,k A A S,k O E S,k O M O,k O M S,k F D E,k F D O,k F E K,k F E O,k K G A,k K R F,k D G E,k F T K,k E I F,k I M E])
]
private def rs32 : List (List Lit × List Cid) := [
  ([P D F J,N F G J,P E J K,P M Q S,P D E I,P F G I,P I L Q,N E L Q,N D J K,N D E O,N A B D,N B I L,P F J L],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k B B G,k I T A,k G B M,k G D D,k D T Q,k E Q T,k E T F,k I A I,k F D E,k J R M,k M L B,k D O E,k K G A,k A E S,k B E I,k F D M,k A S A,k K B K,k D G B,k D G E,k F T K,k B E K,k K O D,k L G S,k D B I,k A F L,k L M L,k F M J,k F O M,k K R D,k L I F,k E G I,k E O G,k I M G]), ([P E F L,N E L M,P I L Q,P M Q S,P D E I,N A B D,P E J K,P F G I,N D J K,N D E O,N B I L,P F J L,N E I L,P G J L,N F G O,N F M O,P D E L],[k A A B,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k A R R,k G D D,k I S O,k D T Q,k F D D,k I A I,k E F J,k E F T,k A E S,k D K I,k F D M,k K E L,k F D J,k F M O,k O O A,k A F G,k E J B,k F O J,k K E O,k E F Q,k L D I,k L D K,k L M L,k K R A,k F M J]),
  ([N E L M,N F G O,P M Q S,P D E I,N A B D,P E J K,N D J K,N D E O,N E I L,P I L M,N F M O],[k A A I,k A A R,k A A S,k D G E,k B M A,k E Q B,k E I F,k B M G,k D G J,k G M K,k I D B,k E S F,k F A F,k E Q O,k O O B,k A R T,k O I F]), ([N E F L,P M Q S,P I L M,N F L O],[k O I F,k E F S]),
  ([N D F J,N L Q R,N D E F,P L Q S,P D F L,N E I M,N A B D],[k A A L,k A A M,k A A O,k A A R,k D M T,k E J B,k F D D,k G E S,k K G L,k L D I,k E F Q]), ([N F G O,N D L M,N D J K,N A B D,N D E F,P D F L,P D E I,N E I L,P M Q S,P E J K,N D E O,P I L M,N F M O],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k E F J,k A T S,k B F I,k O O D,k B L T,k D G E,k E A K,k G D D,k D T Q,k E T F,k I A I,k E L J,k B L A,k E K F,k A E S,k D K I,k F D M,k D G J,k F S A,k G J S,k I A M,k I D B,k K R F,k F R L,k F D J,k D Q R,k E S F,k F A F,k D A S,k E O A,k F M J,k K E L,k D A R,k L M L,k E Q T,k O O F,k I L K,k I R F,k A F J,k D O E,k K B K,k L G Q,k F O S,k E J T,k G T I,k L I F,k E D Q,k F G I]),
  ([P M Q S,N D J K,N A B D,N D I L,P D E I,N E I L,P E J K,N D E O,P I L M,N F M O,N F L O],[k A A B,k A A E,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k A T R,k O O E,k J L F,k D G E,k D T Q,k F B E,k I A I,k F D E,k B F L,k A E S,k D K I,k F D M,k D G J,k F T K,k G S I,k D O T,k F D J,k I M F,k E J G,k G G J,k E F T,k O O G,k J Q S,k L D J,k D M R,k K R A,k G E S,k F M J,k L D G,k L M L]), ([N D J K,P I L M,P I K R,P D E I,N A B D,N D I L,N E I L,N F M O,N F L O,N D E J],[k A A A,k A A B,k A A E,k A A L,k A A O,k A A R,k A A S,k O E S,k D F B,k B F S,k D T Q,k E I A,k F D E,k B A I,k A E S,k D G J,k O O I,k D G G,k D M J,k F D O,k F M F,k D M I,k K K Q,k F D I,k F M G,k F M I,k L K I,k L L D,k L L S,k F D Q,k E K M,k L L I,k K M F,k F B R,k L M A]),
  ([P K M Q,N D I O,N D E J,P I L M,P M R S,N A B D,P D E I,P D J K],[k A A A,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k O E S,k E I A,k F D D,k G G E,k L J J,k F R R,k K K Q,k D O R,k G B S,k G B T,k B F B,k L L I,k L L Q,k F D G,k E A M,k L M A,k K M G]), ([N L Q R,P M R S,N A B D,P I L M,N D L M,P D E I,P M Q S,P F K M,P L Q S,P D J K,N D E F,P D F L],[k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k B F I,k J Q J,k D G E,k F D D,k B F Q,k E L J,k B F J,k E K F,k B L B,k B F T,k G M K,k I D B,k G B S,k B L A,k F A F,k I T F,k J E F,k D A S,k E O A,k O O F,k D O R,k D A R,k A J M,k J L J,k B A J,k D M R,k E B D,k K O E,k J L G,k G D L,k A G M,k E Q T,k E I F,k J L B,k G J S,k D O I,k D Q R,k J E B,k B E Q,k L G R,k F S F,k E R F,k G T I,k L I F,k E D Q,k F G I]),
  ([P I L M,P D E I,N A B D,N D E J,P B D I,P I K R,N F I O],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k O E S,k B R M,k D G B,k D G E,k G B L,k F B E,k F D D,k F D E,k B S B,k E L D,k B L B,k D G J,k G F S,k B L L,k B F M,k O O J,k B F L,k B F O,k M I Q,k D O T,k F D Q,k A K I,k O O K,k D K I,k E S M,k F D M,k F D O,k F D J,k F T K,k G G J,k G M K,k G M R,k I D B,k O O E,k I T F,k J E F,k F A F,k D A S,k E Q O,k G S I,k I S O,k D O R,k D B I,k E J G,k E F T,k B A J,k O O L,k K O I,k L M L,k G D Q,k G D B,k D S S,k K R A,k L D J,k E F J,k G R B,k K E L,k L I F,k E Q T,k E O G,k K E Q,k I M G,k E G E,k E G I,k L G T,k K R D]), ([P D E I,N D E J,N E I J],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k A A S,k O E S,k O I G,k O J G,k O M G,k A I O,k E I A,k D M K,k D F E,k B R O,k B M A,k F B D,k F B M,k O M T,k O O M,k B R L,k K G A,k K T G,k B R J,k E R S,k A T M,k G B M,k G B O,k G B Q,k I S K,k B I S,k E J B,k K T S,k K T T,k L J I,k E R R,k E S M,k F D O,k G D O,k L K T,k O F O,k O L A,k E S I,k B O K,k K F J,k B Q J,k G A Q,k E R G,k J L Q,k K R K]),
  ([P D J K,P M Q S,N A B D,N I L M,P E J K,N F I L,N D E I,N E I J,P B D I],[k A A L,k A A R,k A A S,k B R L,k E R O,k M I Q,k G Q M,k J M E,k J O S,k K T G,k E R S,k D L K,k D L A,k E S M,k F A Q,k B D E,k G G B,k G J F,k K Q Q,k K R M,k G F T,k E S D,k K T F,k A T Q,k D Q L,k E R Q,k B B J,k O K F,k J K B,k J O F,k E Q T,k J Q E,k L F L,k D O I,k G F F,k I R G,k E R R,k F I J]), ([P E I M,N G I M,N A B D,P B D I,N D J K,N D E I,N E I J,N F I L,N I L M,P M Q S],[k A A A,k A A L,k A A R,k A A S,k B F S,k I D J,k K T G,k E T R,k B F R,k E S M,k F A Q,k B S L,k E E J,k E J B,k F R L,k G J F,k K R M,k D O S,k K T F,k B S K,k I G R,k I G S,k D Q L,k D Q T,k D T F,k I Q B,k J O F,k E Q T,k B E I,k L F L,k A K A,k G F F,k I R G,k E R R,k F I J]),
  ([N E I M,P M Q S,P D F J,P E J M,N F K O,P B D K,N D E I],[k A A A,k A A I,k A A R,k A A S,k B K G,k J L T,k E G Q,k I D J,k E S I,k E L F,k E S M,k G J M,k L K T,k J A I,k J M A,k F G S,k D T F,k I F L]), ([P M Q S,N I L M,P B D I,N F I L,P E J K,N E I J,N D E I,P E J M],[k A A A,k A A B,k A A G,k A A L,k A A R,k A A S,k B R L,k E R O,k O M S,k G F Q,k D M G,k I A I,k K T G,k E R S,k D L K,k O O Q,k I A K,k E S M,k B S L,k E J B,k B F S,k D T Q,k D L A,k B S K,k B F R,k A F O,k E K K,k D O S,k O O S,k F R L,k G J F,k K Q Q,k O O R,k I G S,k D Q L,k D T F,k O K F,k J O O,k E R Q,k F Q B])
]
private def rs33 : List (List Lit × List Cid) := [
  ([P F K M,P D F K,P K O T,P L M R,P E J K,P B D I,N I L M,P L M O,P K M Q],[k A A A,k A A G,k A A K,k A A R,k J O O,k J S O,k L J I,k G D R,k G F T,k K Q B,k O M J]), ([N A B E,P I L Q,P E I L,P L M O,P K O T,P L M R,N E I J,P E J K],[k D Q L,k L S F,k G J B,k O M J]),
  ([N I L M,N D E I,N E I J,P E J K,P B D I,N F I L,P E J M],[k A A A,k A A D,k A A L,k A A R,k O E S,k E G O,k E R L,k E R M,k O M S,k O O T,k D J Q,k K T G,k D M J,k F D O,k E J B,k E S B,k D M I,k K K I,k L J I,k O Q B,k F G R,k I O T,k D M R,k D O A,k J K B,k O Q A,k E Q T,k E S L,k E S Q,k L F L,k L M Q,k L I Q,k G S Q,k F G M,k E D M]), ([P D F G,P I Q S,P I L M,N D E I,N E I J],[k A A D,k A A E,k A A I,k A A L,k A A R,k A A S,k O E S,k J K B,k E G Q,k F D E,k E Q T,k G I T,k I A B,k K K F,k D Q L,k F D O,k L F S,k D B O,k G O K,k D B M,k E Q O,k F G M,k G S O,k E D M]),
  ([P I Q S,P D F I,N E I J,N A B D,P I L M,N D E I],[k A A E,k A A I,k A A L,k A A R,k A A S,k O E S,k O Q E,k E G Q,k F D E,k D M R,k G I T,k I A B,k G E L,k I O T,k F D O,k E J B,k L A F]), ([P B D F,N I M R,N J O T,P D F I,P I M S,N E I J,N B E I],[k A A M,k A A O,k G E K,k I O T,k F D D,k E J E,k L B I]),
  ([N D E J,N E I J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k A T F,k O M G,k O O O,k D F B,k E I A,k F D D,k L J F,k F D E,k E I R,k E G K,k E G Q,k B M A,k L K A,k O M S,k D O M,k O Q D,k D G E,k D G F,k G I T,k I A D,k K K F,k O Q F,k O M I,k D Q L,k D M I,k D J F,k L L Q,k D I B,k F D I,k L K I,k F B S,k F D J,k D G R,k L L D,k F D Q,k F A F,k I A E,k F B R,k L M A,k O Q G,k A B E,k D M R,k D M T,k G O M,k G Q D,k D Q S,k E R B,k E S B,k L G J,k L L R,k G K F,k E Q J,k E Q O,k G S L,k L I L,k E D M,k F G M]), ([N I Q S,N F G K,P D E J,P I K R,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k O E S,k D J F,k G D D,k I Q G,k D F E,k F D E,k E T T,k L L S,k L K I,k E O M,k G L G,k L L G,k E R E,k F D Q,k L L R,k D A S,k E O A,k F D A,k L L F,k D A J,k G A S,k G D F,k E G F,k K M M]),
  ([P M Q S,P I L M,P D E J],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A S,k D F B,k D G E,k F D E,k G M K,k I D O,k I S R,k E O O]), ([P D F G,P I L M,P D E J,P I K R,P D E I],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A R,k A A S,k O E S,k O Q K,k D G E,k A I O,k I Q G,k D J Q,k F D E,k F D O,k F A L,k G F S,k G L G,k G M E,k J L I,k E Q O,k E R D,k O Q J,k G B T,k G O K,k K K M,k L F S,k M L T]),
  ([P I Q S,P B D F,P I L M,P D E J,P F G M,P D F I,P D E I],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A R,k A A S,k O E S,k O Q K,k G E L,k D G E,k G B T,k D J Q,k F D E,k F B A,k F D O,k E S J,k K K J,k G M E,k L A F,k B S L,k E M J,k B S K,k I Q M,k D R S,k E F R,k I F T,k K K K,k F J S,k E J F,k I T B]), ([P I L M,P D E J,P D F I,P D E I,P I K R,P B F I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A R,k A A S,k O E S,k O Q K,k O Q L,k D F B,k D G B,k D G E,k A I O,k F D E,k D M J,k F D O,k B A T,k D G J,k G F S,k G K J,k D M I,k F T G,k J R A,k O M I,k F D I,k I I K,k D B I,k D M R,k E I M,k O Q M,k D I B,k L L D,k F B S,k E O O,k G D E]),
  ([N D F G,P I L Q,P L Q S,P D E J,N B I J,N D E F,P G M Q,N I L M,N E I L,N A B D],[k A A A,k A A B,k A A I,k A A L,k A A R,k A Q R,k A R L,k D M R,k I D G,k D J O,k D J Q,k A S R,k K I I,k K I L,k B S K,k D D K,k E F R,k E I M,k K F R,k K F Q,k L A A,k E J F,k D R S,k I T B,k I F T,k F K A]), ([P K M Q,P D E J,N I L M,P D E I,P E F I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A R,k O E S,k D F B,k A I R,k I Q G,k D J O,k D J T,k F T G,k G M E,k I D J,k L J I,k G G E,k D J S,k I I K,k M F S,k E T B,k F B A,k G B M,k D T Q,k G D F,k A R J,k E O J,k A F M,k E O R,k J R E,k L M Q,k B S Q,k F Q B,k G L I,k I D G,k O Q Q,k E F T,k L F L,k J O L,k M L T,k B G T,k O G O,k F A O,k G M M,k I D R,k I S R,k K J J]),
  ([P E I L,P D F G,N I L M,P D E I,P E F I,P D E J],[k A A A,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O Q R,k G B O,k G B Q,k I R A,k E T F,k D F E,k F B F,k E S M,k F D O,k G G J,k L K T,k E K T,k E O S,k F A J,k B A G,k J B S,k J Q K,k G D Q,k F K K,k E Q T,k K O F,k I K A,k L F L,k D S E,k M T E]), ([P G J K,N E F K,P E F I,N I L M,P M Q S,N E I L,P D E J,N E G K],[k A A D,k A A K,k A A L,k A A R,k A A S,k B K S,k B J R,k I Q G,k D B T,k L F L,k E O L,k A S R,k G L K,k G A Q,k B G L,k K T B,k B S L,k E M J,k B S K,k K F I,k E F R,k E S I,k I Q L,k G L Q])
]
private def rs34 : List (List Lit × List Cid) := [
  ([P D F G,N I L M,P E F I,P D E J,P D E I],[k A A A,k A A L,k A A R,k A A S,k O E S,k O Q R,k O Q S,k D F E,k E S M,k F A Q,k F D O,k K F R,k K F T,k O Q T,k E O E,k M L T,k K F S,k G M I,k F A J]), ([P B I J,N I L M,P E F I,P D E J,P M Q S],[k A A A,k A A B,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k I R Q,k I S I,k E T F,k D F E,k J E A,k F B F,k G M I,k F K K,k G J S,k G L B,k E K T,k E O S,k E S I,k B A G,k B M F,k B S M,k G D Q,k I K B,k K O F,k D S E,k F T T,k G A D,k K T G,k E M J]),
  ([N E I J],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A O,k A A R,k A A S,k O E S,k O I G,k O J G,k O Q I,k D F E,k F D E,k G R I,k A T G,k G D D,k I Q E,k A R E,k E A L,k O Q O,k A G F,k D F I,k O Q R,k O R A,k D L B,k E S M,k F A Q,k F D O,k F D Q,k O R B,k M F S,k A Q R,k A R J,k A R L,k A S R,k K I Q,k K I R,k B S K,k D D A,k E F R,k E I K,k K F R,k A G I,k F E K,k F S A,k M G K,k K G R,k F K K,k D R S,k I K A]), ([N A D E,N D F G],[k A A A,k A A B,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O R D,k F B L,k D F E,k G B J,k G T M,k M T J,k D S K,k F D O,k A E K,k D R S,k K O G,k G T S,k D S T,k G D Q,k F A J,k G R D,k I M Q,k E B G]),
  ([P G J K,N D F G],[k A A A,k A A B,k A A D,k A A E,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O R D,k E I I,k F D D,k D B T,k F D E,k B J I,k G T M,k K E G,k K E R,k K I E,k F D O,k F S A,k G J S,k G S I,k G T F,k I A B,k A F T,k K T L,k E F B,k L F L,k D T R,k E I J,k I L I,k I R L,k L G T,k G R G,k I O D,k J A Q,k D R M]), ([N D F I,P D G J],[k A A A,k A A B,k A A E,k A A M,k A A O,k A A R,k A A S,k O E S,k O R D,k F D D,k D F E,k F D E,k G T M,k K E G,k K I E,k F D O,k F S A,k G S I,k G T S,k A F T,k K T M,k F A J,k D T T,k E I O,k J M R,k L K A,k G R S]),
  ([N D F G],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O R D,k O R E,k O R F,k F B E,k F D D,k D F E,k F D E,k G T K,k G T M,k K E R,k K I E,k D D B,k E B G,k E J S,k F D J,k F A Q,k F D M,k F D O,k B M Q,k F M L,k D D A,k O R G,k F S A,k G J S,k G T S,k I A B,k J L D,k E I K,k F A J,k K T F,k J O Q,k G Q A,k I L F,k I R E,k D T B,k I M T,k D M R,k L D J,k I K T,k K D O,k E D F,k F F I,k L J R,k K S S]), ([],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O E S,k O R D,k O R I,k D M K,k F D D,k D F E,k F D E,k B J I,k G T M,k G T O,k K E G,k K E R,k K I E,k F D R,k B J J,k F D O,k F D Q,k B M Q,k G D J,k F S A,k G J S,k G S I,k G T S,k I A B,k B M O,k E S I,k F A J,k G D Q,k B S M,k J Q A,k E Q T,k J L B,k L F L,k J K Q,k O A J,k E Q I,k A B B,k K O S,k L K A,k F M T,k G S T,k E Q S,k K T B,k J T B,k E E J,k E J B,k I T S,k J O E,k J O M,k I R G,k I K T,k D O I])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.leaf rs7)))) (.node (.node (.node (.leaf rs8) (.leaf rs9)) (.node (.leaf rs10) (.leaf rs11))) (.node (.node (.leaf rs12) (.leaf rs13)) (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16)))))) (.node (.node (.node (.node (.leaf rs17) (.leaf rs18)) (.node (.leaf rs19) (.leaf rs20))) (.node (.node (.leaf rs21) (.leaf rs22)) (.node (.leaf rs23) (.node (.leaf rs24) (.leaf rs25))))) (.node (.node (.node (.leaf rs26) (.leaf rs27)) (.node (.leaf rs28) (.leaf rs29))) (.node (.node (.leaf rs30) (.leaf rs31)) (.node (.leaf rs32) (.node (.leaf rs33) (.leaf rs34))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have he8 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [P J K O] := ⟨P J K O, List.Mem.head _, p9⟩
  have he10 : EvalCl fn [P O R S] := ⟨P O R S, List.Mem.head _, p10.1⟩
  have he11 : EvalCl fn [P R S T] := ⟨P R S T, List.Mem.head _, p10.2⟩
  have he12 : EvalCl fn [N J K M,N M Q R] := by by_contra hne; exact p11 ⟨(by cases hv : fn 7 8 10 <;> first | rfl | exact absurd ⟨N J K M, by simp, hv⟩ hne), (by cases hv : fn 10 12 13 <;> first | rfl | exact absurd ⟨N M Q R, by simp, hv⟩ hne)⟩
  have he13 : EvalCl fn [N J K M] := ⟨N J K M, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 7 8 10 <;> first | rfl | exact absurd hv p12⟩
  have he14 : EvalCl fn [P M Q R] := ⟨P M Q R, List.Mem.head _, p13⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3.main
