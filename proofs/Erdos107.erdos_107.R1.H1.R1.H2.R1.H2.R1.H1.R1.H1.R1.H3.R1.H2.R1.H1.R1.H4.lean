import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H4`

Verified kernel-checked V16 Trie-LRAT refutation (1962 original clauses, 405
learned clauses, 12368 unit-propagation hints, max 85 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [P K O Q], [P O Q R], [N G J K,N M O R], [N G J K], [N D G I]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D E, .m1T A B D E, .m2T A B D E, .m3T A B D E, .m1F A B D F, .m1T A B D F, .m3F A B D F, .m3T A B D F,
  .m1T A B D G, .m1F A B D L, .m2F A B D L, .m3F A B D L, .m3F A B D M, .m1F A B E F, .m1T A B E F, .m2T A B E F,
  .m3T A B E F, .m1F A B E G, .m1F A B F G, .m1T A B F G, .m3T A B F G, .m3F A B F I, .m3T A B F J, .m3F A B F L,
  .m1F A B G L, .m3F A B L O, .m3T A D E F, .m1F A D E G, .m3F A D E G, .m3F A D E L, .m1F A D F G, .m3F A D F G
]
private def sp1 : List (OrigSpec) := [
  .m2F A D F L, .m3F A D F L, .m3T A D F L, .m3F A D G I, .m1T A D G J, .m3T A D G J, .m3F A D G L, .m2T A D L O,
  .m3F A D L O, .m3T A D L O, .m1F A E F G, .m2F A E F G, .m3T A E F G, .m3T A E F J, .m3F A E F L, .m3T A E G J,
  .m1T A F G J, .m2F A F G L, .m3F A F G L, .m3F A L M O, .m1T B D E F, .m3T B D E F, .m1T B D E G, .m1T B D E L,
  .m3T B D E L, .m1F B D F G, .m2T B D F G, .m3F B D F G, .m2F B D F I, .m2F B D F L, .m3F B D F L, .m3T B D F L
]
private def sp2 : List (OrigSpec) := [
  .m3F B D F M, .m1T B D F Q, .m2F B D F Q, .m3F B D F Q, .m1T B D G I, .m1T B D G J, .m3T B D G J, .m3F B D G L,
  .m1T B D G M, .m2T B D G M, .m3T B D G M, .m3F B D I L, .m3F B D J L, .m3F B D L M, .m2F B D L O, .m3F B D L O,
  .m3F B D L Q, .m3F B D M Q, .m1F B E F G, .m1T B E F G, .m2F B E F G, .m2T B E F G, .m3F B E F G, .m2T B E F J,
  .m3T B E F J, .m1T B E G J, .m3T B E G J, .m3F B E G L, .m1T B E G M, .m3T B E G M, .m1F B E I L, .m2F B F G I
]
private def sp3 : List (OrigSpec) := [
  .m1T B F G J, .m3T B F G J, .m3F B F G L, .m1T B F I J, .m2T B F I K, .m1F B F J M, .m2T B G I J, .m3F B G I L,
  .m3F B G I M, .m3F B I J K, .m3T B J K R, .m3F B L M O, .m3F B L M Q, .m2F D E F G, .m3T D E F G, .m2F D E F L,
  .m3F D E F L, .m1T D E F O, .m1F D E G I, .m2T D E G I, .m3F D E G K, .m1F D E G L, .m3F D E G L, .m1F D E G O,
  .m3F D E G O, .m1F D E I L, .m3F D E I L, .m1F D E J M, .m1F D E K O, .m2F D E L O, .m3F D E L O, .m1F D F G I
]
private def sp4 : List (OrigSpec) := [
  .m2T D F G I, .m2T D F G J, .m3T D F G J, .m1F D F G L, .m1F D F G O, .m3F D F G O, .m2T D F I J, .m3T D F I J,
  .m1F D F I L, .m3F D F I M, .m3F D F I O, .m1F D F J M, .m3F D F J O, .m1T D F L M, .m1F D F L O, .m2F D F L O,
  .m3F D F L O, .m2F D F L Q, .m2F D F L S, .m3F D F L S, .m3T D F L T, .m3F D F M O, .m1F D G I J, .m1F D G I L,
  .m2F D G I L, .m3F D G I L, .m2F D G I M, .m3F D G I M, .m3F D G I O, .m1F D G K O, .m3F D G L M, .m2F D G L O
]
private def sp5 : List (OrigSpec) := [
  .m2F D G M O, .m2F D I J L, .m2T D I L O, .m3T D I L O, .m3T D J M O, .m1F D L M O, .m2F D L M O, .m3F D L M O,
  .m2F D L O Q, .m3F D L O Q, .m3F D L Q R, .m2F D L Q S, .m3F D L Q S, .m1F D M O Q, .m1T E F G I, .m2F E F G I,
  .m2T E F G I, .m3F E F G I, .m1T E F G J, .m2F E F G J, .m2T E F G J, .m3F E F G J, .m3T E F G J, .m1F E F G L,
  .m2F E F G L, .m3F E F G L, .m3T E F G L, .m1T E F G M, .m3F E F G O, .m1T E F I J, .m2F E F I J, .m3T E F I J
]
private def sp6 : List (OrigSpec) := [
  .m2F E F I L, .m3F E F I L, .m1T E F I M, .m1T E F I O, .m2F E F I O, .m2T E F J K, .m3T E F J K, .m3F E F J L,
  .m1F E F J M, .m2F E F L O, .m1F E G I J, .m2T E G I J, .m3T E G I J, .m1F E G I L, .m2F E G I L, .m3F E G I L,
  .m1T E G I M, .m3T E G I M, .m1F E G I O, .m2T E G I O, .m3T E G I O, .m2F E G J K, .m2T E G K M, .m1T E G L M,
  .m3T E G L M, .m2F E G L O, .m2T E G O R, .m2F E I J K, .m3T E I J L, .m1T E I J R, .m2T E I K R, .m3T E I L M
]
private def sp7 : List (OrigSpec) := [
  .m1F E I L O, .m2T E I L O, .m3T E I L O, .m3F E I M O, .m3T E I M O, .m3F E I M R, .m1T E J K M, .m2T E J K M,
  .m3T E J K M, .m1T E J K R, .m3T E J K R, .m1T E J L M, .m3T E J L O, .m3T E J M O, .m3T E J O R, .m3T E K L O,
  .m3F E L M O, .m3F E L O Q, .m2F E L Q S, .m2T F G I J, .m3T F G I J, .m1F F G I K, .m1T F G I L, .m2F F G I L,
  .m3F F G I L, .m1F F G I M, .m3T F G I M, .m2F F G I O, .m2T F G I O, .m3F F G I O, .m3T F G I O, .m2F F G J K
]
private def sp8 : List (OrigSpec) := [
  .m3F F G J K, .m1F F G K O, .m1T F G L M, .m3T F G L M, .m2T F G L O, .m2F F G L Q, .m2F F G M O, .m2F F I J K,
  .m1T F I J L, .m2F F I J L, .m3T F I J L, .m1T F I J O, .m1T F I J R, .m3T F I K R, .m1T F I L M, .m2F F I L M,
  .m3F F I L M, .m1F F I L O, .m1T F I L O, .m2T F I L O, .m3T F I L O, .m2F F I L Q, .m3F F I L Q, .m2F F I L S,
  .m3F F I L S, .m2F F I L T, .m1T F I M O, .m3F F I M O, .m2F F I O Q, .m3F F I O Q, .m3F F I O T, .m2T F J K M
]
private def sp9 : List (OrigSpec) := [
  .m3F F J K M, .m3T F J K M, .m1F F J K O, .m3T F J K O, .m2T F J K R, .m3T F J K R, .m1T F J L M, .m3T F J L M,
  .m3T F J L O, .m1F F J M O, .m1T F J M O, .m3T F J M O, .m1T F J M R, .m3T F K L O, .m2F F K M O, .m3T F K M O,
  .m2F F L M O, .m3F F L M O, .m2F F L O Q, .m3F F L O Q, .m2T F L O R, .m3T F L O R, .m2F F L Q S, .m3F F L Q S,
  .m2F F L S T, .m2F F M O Q, .m2F F Q S T, .m3F F Q S T, .m2T G I J M, .m3T G I J O, .m2T G I J R, .m1T G I K M
]
private def sp10 : List (OrigSpec) := [
  .m2T G I K M, .m3F G I K M, .m3T G I K M, .m1F G I K O, .m2T G I K R, .m3T G I K R, .m3T G I L M, .m1T G I L O,
  .m2T G I L O, .m3T G I L O, .m1F G I L Q, .m2F G I L Q, .m3F G I L Q, .m2F G I L S, .m3F G I L S, .m2F G I L T,
  .m3F G I L T, .m1F G I M O, .m1T G I M O, .m2F G I M O, .m2T G I M O, .m3T G I M O, .m2T G I M R, .m3F G I O Q,
  .m2T G I O R, .m3T G I O R, .m1T G I O S, .m3F G I O T, .m3F G I Q S, .m2T G I R S, .m1F G J K M, .m2F G J K M
]
private def sp11 : List (OrigSpec) := [
  .m3F G J K M, .m1F G J K O, .m3F G J K O, .m2F G J M O, .m3T G J M R, .m3T G K L O, .m1T G K M O, .m2F G K M O,
  .m3T G K M O, .m2F G L M O, .m2T G L M O, .m3F G L M O, .m1F G L M Q, .m3F G L M Q, .m1T G L M T, .m3F G L O Q,
  .m2T G L O R, .m3F G L Q R, .m2T G O Q R, .m2F I J K L, .m3F I J K L, .m1F I J K M, .m2F I J K M, .m2T I J K M,
  .m3F I J K M, .m1F I J K O, .m2F I J K R, .m2F I J L O, .m2F I J M O, .m2F I J M R, .m2F I J O Q, .m2F I J O R
]
private def sp12 : List (OrigSpec) := [
  .m3T I K L M, .m1T I K M O, .m2F I K M O, .m3T I K M O, .m1F I K M R, .m3T I K M R, .m2T I K O Q, .m1F I L M O,
  .m2T I L M O, .m3F I L M O, .m2F I L M Q, .m3F I L M Q, .m1T I L O Q, .m2T I L O Q, .m3T I L O Q, .m1T I L O R,
  .m2T I L O R, .m3T I L O R, .m1T I L O T, .m3T I L O T, .m2T I L Q R, .m1T I L Q S, .m1F I L R S, .m1F I M O Q,
  .m2F I M O Q, .m3F I M O Q, .m2F I M O R, .m2T I M O R, .m3T I M O R, .m2F I M O S, .m2T I M Q R, .m2T I O Q R
]
private def sp13 : List (OrigSpec) := [
  .m2F I O Q S, .m2F I O R S, .m2F I Q S T, .m1T J K M O, .m2F J K M O, .m3T J K M O, .m3T J K M Q, .m1F J K M R,
  .m1T J K M R, .m3T J K M R, .m2T J K R S, .m2F J L M O, .m3F J L M O, .m2F J M O R, .m3F J M O R, .m2F K L M O,
  .m1T K L M R, .m2F K L O Q, .m1T K L O R, .m2F K M O Q, .m3F K M O Q, .m1T K M O R, .m2F K M O R, .m1T K M Q R,
  .m3T K M Q R, .m2T K O Q R, .m3T K O Q R, .m3T K O Q T, .m1F L M O Q, .m3F L M O Q, .m1F L O Q R, .m2T L O Q R
]
private def sp14 : List (OrigSpec) := [
  .m3T L O Q R, .m2F L O Q S, .m2T L O Q S, .m3F L O Q S, .m2F L O Q T, .m3F L O Q T, .m2F L O R S, .m3F L O R T,
  .m2F L O S T, .m3F L Q R S, .m2F L Q S T, .m3F L Q S T, .m2T L R S T, .m1F M O Q R, .m2T M O Q R, .m2F M O Q S,
  .m3F M O Q S, .m2F M O R S, .m2T M O R T, .m2F M Q S T, .m3F M Q S T, .m2F O R S T, .m3F O R S T, .m2F Q R S T,
  .m3F Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L, .k5 A B D E M, .k5 A B D F G
]
private def sp15 : List (OrigSpec) := [
  .k5 A B D F J, .k5 A B D F M, .k5 A B D G J, .k5 A B D I J, .k5 A B D L O, .k5 A B E F J, .k5 A B E F K, .k5 A B E F M,
  .k5 A B E G J, .k5 A B E I J, .k5 A B E J K, .k5 A B E K M, .k5 A B F G I, .k5 A B F G J, .k5 A B F I J, .k5 A B F J K,
  .k5 A B F J M, .k5 A B F K M, .k5 A B F K R, .k5 A B G I J, .k5 A B G I O, .k5 A B J K M, .k5 A B J K R, .k5 A D E F J,
  .k5 A D E F K, .k5 A D E F M, .k5 A D E G J, .k5 A D E J K, .k5 A D E J R, .k5 A D E K M, .k5 A D E O R, .k5 A D F G J
]
private def sp16 : List (OrigSpec) := [
  .k5 A D F I J, .k5 A D F J K, .k5 A D G J M, .k5 A D G L O, .k5 A D G M O, .k5 A D J K M, .k5 A D J K R, .k5 A D J M R,
  .k5 A D J O R, .k5 A D L O R, .k5 A E F G J, .k5 A E F I J, .k5 A E F J K, .k5 A E F K M, .k5 A E F M O, .k5 A E G I J,
  .k5 A E G K M, .k5 A E J K M, .k5 A E J K R, .k5 A E J O R, .k5 A F G I J, .k5 A F G I O, .k5 A F G L M, .k5 A F I K R,
  .k5 A F J K R, .k5 A G I K M, .k5 A J K M R, .k5 A J K R S, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K
]
private def sp17 : List (OrigSpec) := [
  .k5 B D E G I, .k5 B D E G J, .k5 B D E G K, .k5 B D E G L, .k5 B D E G M, .k5 B D E I J, .k5 B D E I K, .k5 B D E J K,
  .k5 B D E J M, .k5 B D E J O, .k5 B D E K M, .k5 B D E L M, .k5 B D E L O, .k5 B D E L S, .k5 B D F G J, .k5 B D F I J,
  .k5 B D F I M, .k5 B D F J K, .k5 B D F L M, .k5 B D F O R, .k5 B D G J M, .k5 B D G J R, .k5 B D G K M, .k5 B D G K R,
  .k5 B D I J R, .k5 B D J K M, .k5 B D J K R, .k5 B D J M O, .k5 B D J O R, .k5 B D L O R, .k5 B D L Q R, .k5 B E F G J
]
private def sp18 : List (OrigSpec) := [
  .k5 B E F I J, .k5 B E F I K, .k5 B E F J K, .k5 B E F K M, .k5 B E F K R, .k5 B E F M O, .k5 B E G I J, .k5 B E G I O,
  .k5 B E G J M, .k5 B E G J R, .k5 B E G K M, .k5 B E G K R, .k5 B E I K M, .k5 B E I K R, .k5 B E I O R, .k5 B E J K M,
  .k5 B E J K R, .k5 B E J M O, .k5 B E J M R, .k5 B E J O R, .k5 B E M O R, .k5 B F G I J, .k5 B F G I K, .k5 B F G I O,
  .k5 B F G J M, .k5 B F G J R, .k5 B F G K M, .k5 B F G K R, .k5 B F G O R, .k5 B F G Q R, .k5 B F I K M, .k5 B F I K R
]
private def sp19 : List (OrigSpec) := [
  .k5 B F I L O, .k5 B F I O R, .k5 B F J K M, .k5 B F J K R, .k5 B F J M O, .k5 B F J M R, .k5 B F J O R, .k5 B F J Q R,
  .k5 B F M O R, .k5 B G I J M, .k5 B G I J O, .k5 B G I K M, .k5 B G I K R, .k5 B G I L O, .k5 B G I M O, .k5 B G I O R,
  .k5 B G K R S, .k5 B I L O R, .k5 B J K M R, .k5 B J K R S, .k5 B J K R T, .k5 B J M O R, .k5 B J R S T, .k5 D E F G J,
  .k5 D E G I J, .k5 D E J K R, .k5 D F G I J, .k5 D F G J M, .k5 D F I M R, .k5 D F I O R, .k5 D F J K M, .k5 D F J K R
]
private def sp20 : List (OrigSpec) := [
  .k5 D F L O R, .k5 D F M O R, .k5 D F O Q R, .k5 D I L O R, .k5 D J K R S, .k5 D J M O R, .k5 D K O Q R, .k5 D L O Q R,
  .k5 D L O Q S, .k5 D M O Q R, .k5 E F G I J, .k5 E F G I M, .k5 E F G I O, .k5 E F G J M, .k5 E F G J R, .k5 E F G K M,
  .k5 E F G K R, .k5 E F G L M, .k5 E F G L O, .k5 E F G M R, .k5 E F G O R, .k5 E F G Q R, .k5 E F G R S, .k5 E F I J R,
  .k5 E F I K M, .k5 E F I K R, .k5 E F I L O, .k5 E F I L Q, .k5 E F I M O, .k5 E F I O R, .k5 E F I R S, .k5 E F J K M
]
private def sp21 : List (OrigSpec) := [
  .k5 E F J K O, .k5 E F J K R, .k5 E F J L O, .k5 E F J M O, .k5 E F J M R, .k5 E F J O R, .k5 E F L O R, .k5 E F L Q R,
  .k5 E F M O R, .k5 E F O Q R, .k5 E G I J M, .k5 E G I J O, .k5 E G I J Q, .k5 E G I J R, .k5 E G I K M, .k5 E G I K R,
  .k5 E G I L O, .k5 E G I L Q, .k5 E G I M O, .k5 E G I M Q, .k5 E G I M R, .k5 E G I M S, .k5 E G I O Q, .k5 E G I O R,
  .k5 E G I O S, .k5 E G I Q R, .k5 E G I Q T, .k5 E G I R S, .k5 E G J M R, .k5 E G J R S, .k5 E G K M R, .k5 E G K Q R
]
private def sp22 : List (OrigSpec) := [
  .k5 E G K R S, .k5 E G L O R, .k5 E G L Q R, .k5 E G M O R, .k5 E G M R T, .k5 E G O Q R, .k5 E I K L M, .k5 E I K M R,
  .k5 E I K R S, .k5 E I L M O, .k5 E I L O R, .k5 E I M O R, .k5 E I M R T, .k5 E I O Q R, .k5 E J K M Q, .k5 E J K M R,
  .k5 E J K M T, .k5 E J K O Q, .k5 E J K Q R, .k5 E J K R S, .k5 E J K R T, .k5 E J L O R, .k5 E J M O R, .k5 E J M Q R,
  .k5 E J M R S, .k5 E J M R T, .k5 E J O Q R, .k5 E J O R T, .k5 E J R S T, .k5 E K M Q R, .k5 E K O Q R, .k5 E K R S T
]
private def sp23 : List (OrigSpec) := [
  .k5 E L O Q R, .k5 E L O R S, .k5 E M O Q R, .k5 E M R S T, .k5 F G I J M, .k5 F G I J O, .k5 F G I J R, .k5 F G I K M,
  .k5 F G I K R, .k5 F G I L O, .k5 F G I L Q, .k5 F G I M R, .k5 F G I O R, .k5 F G I Q R, .k5 F G I R S, .k5 F G L M O,
  .k5 F G L M R, .k5 F G L O R, .k5 F G L Q R, .k5 F G M O R, .k5 F G O Q R, .k5 F I K M R, .k5 F I K Q R, .k5 F I K R S,
  .k5 F I L M O, .k5 F I L O R, .k5 F I L O S, .k5 F I L Q R, .k5 F I L Q T, .k5 F I M O R, .k5 F I M Q R, .k5 F I O Q R
]
private def sp24 : List (OrigSpec) := [
  .k5 F I R S T, .k5 F J K M R, .k5 F J K M T, .k5 F J K O Q, .k5 F J K Q R, .k5 F J K R S, .k5 F J K R T, .k5 F J M O R,
  .k5 F J M Q R, .k5 F J M R S, .k5 F J M R T, .k5 F J O Q R, .k5 F J R S T, .k5 F K M O R, .k5 F K O Q R, .k5 F K O Q S,
  .k5 F K R S T, .k5 F M O Q R, .k5 F M R S T, .k5 G I K M R, .k5 G I K R S, .k5 G I L O R, .k5 G I M O R, .k5 G I M Q R,
  .k5 G I O Q R, .k5 G K M O R, .k5 G K M R S, .k5 G K O Q R, .k5 G K O Q S, .k5 G L O Q R, .k5 G M O Q R, .k5 I K M Q R
]
private def sp25 : List (OrigSpec) := [
  .k5 I K O Q R, .k5 I K O Q S, .k5 I K R S T, .k5 I L O Q R, .k5 I L O Q S, .k5 I L O R S, .k5 I L O R T, .k5 I M O Q R,
  .k5 I M O Q S, .k5 J K M O R, .k5 J K M Q R, .k5 J K M R S, .k5 J K M R T, .k5 J K M S T, .k5 J K O Q R, .k5 J K O Q S,
  .k5 J K R S T, .k5 J M O Q R, .k5 J M O R T, .k5 J M R S T, .k5 K L M O R, .k5 K L M O S, .k5 K L M Q R, .k5 K L M S T,
  .k5 K L Q S T, .k5 K L R S T, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O S T, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R T
]
private def sp26 : List (OrigSpec) := [
  .k5 K O Q S T, .k5 M O Q S T, .k6 A B D F I L, .k6 A B D F L M, .k6 A B D F L O, .k6 A B D F L Q, .k6 A B D F L S, .k6 A B D F L T,
  .k6 A B D F M Q, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F O Q, .k6 A B D F O S, .k6 A B D F O T, .k6 A B D F Q S, .k6 A B D F Q T,
  .k6 A B D F S T, .k6 A B D G I L, .k6 A B D G I M, .k6 A B D G I O, .k6 A B D I L M, .k6 A B D I L Q, .k6 A B D I L S, .k6 A B D I L T,
  .k6 A B D I O Q, .k6 A B D L M O, .k6 A B D L O Q, .k6 A B D L Q R, .k6 A B D L Q S, .k6 A B D L Q T, .k6 A B D L R S, .k6 A B D L R T
]
private def sp27 : List (OrigSpec) := [
  .k6 A B D L S T, .k6 A B D M O Q, .k6 A B D M O R, .k6 A B D M Q R, .k6 A B D M S T, .k6 A B D Q S T, .k6 A B E F G L, .k6 A B E F G M,
  .k6 A B E F I L, .k6 A B E F J L, .k6 A B E F L Q, .k6 A B E F L S, .k6 A B E F L T, .k6 A B E F O Q, .k6 A B E G I L, .k6 A B E G L M,
  .k6 A B E G L Q, .k6 A B E G O Q, .k6 A B E I O Q, .k6 A B E L O Q, .k6 A B F G I L, .k6 A B F G J K, .k6 A B F G L M, .k6 A B F G L Q,
  .k6 A B F G L S, .k6 A B F I L M, .k6 A B F I L Q, .k6 A B F L O Q, .k6 A B F L Q S, .k6 A B F L S T, .k6 A B F Q S T, .k6 A B G I K L
]
private def sp28 : List (OrigSpec) := [
  .k6 A B G I L M, .k6 A B G I L Q, .k6 A B G I L S, .k6 A B G I O Q, .k6 A B G J K L, .k6 A B G M O Q, .k6 A B I Q R S, .k6 A B L M O Q,
  .k6 A B L O Q S, .k6 A B L O Q T, .k6 A B L O R S, .k6 A B L Q R S, .k6 A B L Q S T, .k6 A B M O R S, .k6 A B O R S T, .k6 A B Q R S T,
  .k6 A D E G I L, .k6 A D E I L M, .k6 A D E I L Q, .k6 A D E L O Q, .k6 A D E Q R S, .k6 A D E Q S T, .k6 A D F G I L, .k6 A D F I L M,
  .k6 A D F I L Q, .k6 A D F I O Q, .k6 A D F L O Q, .k6 A D F L S T, .k6 A D F M S T, .k6 A D F O Q T, .k6 A D F Q S T, .k6 A D G I K L
]
private def sp29 : List (OrigSpec) := [
  .k6 A D G I K O, .k6 A D G I L M, .k6 A D G I L Q, .k6 A D G I L R, .k6 A D G I L S, .k6 A D G I L T, .k6 A D G I M O, .k6 A D G I O Q,
  .k6 A D G I O R, .k6 A D G I Q S, .k6 A D G J K L, .k6 A D G M O Q, .k6 A D G O R S, .k6 A D I O R S, .k6 A D L M O Q, .k6 A D L O Q S,
  .k6 A D L O Q T, .k6 A D L O R S, .k6 A D L Q R S, .k6 A D L Q S T, .k6 A D M O R S, .k6 A D M Q R S, .k6 A D O R S T, .k6 A D Q R S T,
  .k6 A E F G I L, .k6 A E F I O Q, .k6 A E F L S T, .k6 A E G L M T, .k6 A E G L S T, .k6 A E L O R S, .k6 A F G I L T, .k6 A F G J K L
]
private def sp30 : List (OrigSpec) := [
  .k6 A F I O R S, .k6 A F L M O Q, .k6 A F L O Q S, .k6 A F L O R S, .k6 A F L Q R S, .k6 A F L Q S T, .k6 A L M O Q S, .k6 A L M O Q T,
  .k6 A L M O R S, .k6 A L O Q S T, .k6 A L Q R S T, .k6 A M Q R S T, .k6 B D F G I L, .k6 B D F I O Q, .k6 B D F L O Q, .k6 B D F M O Q,
  .k6 B D F Q S T, .k6 B D G I K L, .k6 B D G I K O, .k6 B D G I L M, .k6 B D G I L Q, .k6 B D G I L S, .k6 B D G I L T, .k6 B D G I O Q,
  .k6 B D G I Q S, .k6 B D G I S T, .k6 B D G J K L, .k6 B D G L Q S, .k6 B D G L S T, .k6 B D G M O Q, .k6 B D I K M O, .k6 B D I M O Q
]
private def sp31 : List (OrigSpec) := [
  .k6 B D I O R S, .k6 B D I Q R S, .k6 B D L M O Q, .k6 B D L O Q S, .k6 B D L O Q T, .k6 B D L O R S, .k6 B D L Q R S, .k6 B D L Q S T,
  .k6 B D M O R S, .k6 B D M Q R S, .k6 B D O R S T, .k6 B E F G I L, .k6 B E F G L M, .k6 B E F G O Q, .k6 B E F I K L, .k6 B E F J K L,
  .k6 B E F J M O, .k6 B E G I L M, .k6 B E G I L Q, .k6 B E G I L S, .k6 B E G I L T, .k6 B E G J K L, .k6 B E G M O Q, .k6 B E L O R S,
  .k6 B F G I L M, .k6 B F G I L Q, .k6 B F G I L S, .k6 B F G I O Q, .k6 B F G J K L, .k6 B F G O R S, .k6 B F I O R S, .k6 B F I Q R S
]
private def sp32 : List (OrigSpec) := [
  .k6 B F L M O Q, .k6 B F L O R S, .k6 B F L Q S T, .k6 B G I K M O, .k6 B G I K R S, .k6 B G I L S T, .k6 B G I M O Q, .k6 B G L M O Q,
  .k6 B G L Q R S, .k6 B L M O Q S, .k6 B L M O R S, .k6 D E F G I L, .k6 D E F G L M, .k6 D E F G L Q, .k6 D E F G L S, .k6 D E F G L T,
  .k6 D E F G M T, .k6 D E F I K O, .k6 D E F I L M, .k6 D E F I L Q, .k6 D E F I M Q, .k6 D E F I O Q, .k6 D E F J K L, .k6 D E F L O Q,
  .k6 D E F L Q T, .k6 D E F L S T, .k6 D E F M R S, .k6 D E G I K L, .k6 D E G I K O, .k6 D E G I K R, .k6 D E G I L M, .k6 D E G I L Q
]
private def sp33 : List (OrigSpec) := [
  .k6 D E G I L R, .k6 D E G I L S, .k6 D E G I L T, .k6 D E G I M O, .k6 D E G I O Q, .k6 D E G I O R, .k6 D E G I Q S, .k6 D E G I R S,
  .k6 D E G J K L, .k6 D E G K M O, .k6 D E G L O Q, .k6 D E G L R S, .k6 D E G M O Q, .k6 D E I J K L, .k6 D E I K M O, .k6 D E I L Q S,
  .k6 D E I L S T, .k6 D E I M O Q, .k6 D E I M R S, .k6 D E I O Q T, .k6 D E I O R S, .k6 D E J M O Q, .k6 D E L M O Q, .k6 D E L O Q S,
  .k6 D E L O Q T, .k6 D E L O R S, .k6 D E L Q R S, .k6 D E L Q S T, .k6 D E M O R S, .k6 D E O R S T, .k6 D F G I K L, .k6 D F G I K M
]
private def sp34 : List (OrigSpec) := [
  .k6 D F G I L M, .k6 D F G I L Q, .k6 D F G I L S, .k6 D F G I L T, .k6 D F G I M O, .k6 D F G I M R, .k6 D F G I O Q, .k6 D F G I Q S,
  .k6 D F G I R S, .k6 D F G J K L, .k6 D F G K M O, .k6 D F G M O Q, .k6 D F G O Q S, .k6 D F G O R T, .k6 D F G O S T, .k6 D F I J K L,
  .k6 D F I K M O, .k6 D F I L S T, .k6 D F I M O Q, .k6 D F I O R S, .k6 D F I Q S T, .k6 D F J M Q S, .k6 D F L M O Q, .k6 D F L O Q S,
  .k6 D F L O Q T, .k6 D F L O R S, .k6 D F L O S T, .k6 D F L Q R S, .k6 D F L Q S T, .k6 D F M O R S, .k6 D F M Q R S, .k6 D F O R S T
]
private def sp35 : List (OrigSpec) := [
  .k6 D G I K M O, .k6 D G I K Q S, .k6 D G I K R S, .k6 D G I L M Q, .k6 D G I L M S, .k6 D G I L M T, .k6 D G I L Q S, .k6 D G I L Q T,
  .k6 D G I L R S, .k6 D G I L R T, .k6 D G I L S T, .k6 D G I M O Q, .k6 D G I M Q S, .k6 D G I M R S, .k6 D G I M S T, .k6 D G I O Q S,
  .k6 D G I O Q T, .k6 D G I O R S, .k6 D G I Q S T, .k6 D G J K L Q, .k6 D G J K M O, .k6 D G J K Q S, .k6 D G J M O Q, .k6 D G L M O Q,
  .k6 D G L O Q S, .k6 D G L O Q T, .k6 D G L O R S, .k6 D G L Q R S, .k6 D G L Q S T, .k6 D G M O Q S, .k6 D G M O Q T, .k6 D G M O R S
]
private def sp36 : List (OrigSpec) := [
  .k6 D G M Q R S, .k6 D G O R S T, .k6 D I M O Q S, .k6 D I M O R S, .k6 D I O Q S T, .k6 D I O R S T, .k6 D L M O Q S, .k6 D L M O Q T,
  .k6 D L M O R S, .k6 D L M Q S T, .k6 D L O Q S T, .k6 D L O R S T, .k6 D L Q R S T, .k6 D M O R S T, .k6 D M Q R S T, .k6 E F G I K L,
  .k6 E F G I L Q, .k6 E F G I L T, .k6 E F G J K L, .k6 E F J K L Q, .k6 E F J M O Q, .k6 E F L M O Q, .k6 E F L O Q T, .k6 E F L O R S,
  .k6 E G J K L Q, .k6 E G J K M O, .k6 E G J M O Q, .k6 E G L O Q T, .k6 E G L O R S, .k6 E G M O Q S, .k6 E G M O R S, .k6 E I K R S T
]
private def sp37 : List (OrigSpec) := [
  .k6 E L M O Q T, .k6 E L M O R S, .k6 E L O Q S T, .k6 E L O R S T, .k6 E M O R S T, .k6 F G J K M O, .k6 F G J M O Q, .k6 F G L O Q T,
  .k6 F G L O R S, .k6 F G L Q S T, .k6 F I O R S T, .k6 F J M O Q T, .k6 F L M O Q S, .k6 F L M O Q T, .k6 F L M O R S, .k6 F L M Q S T,
  .k6 F L O Q S T, .k6 F L O R S T, .k6 F L Q R S T, .k6 F M O R S T, .k6 G J M O Q T, .k6 G J O R S T, .k6 I J K L O R, .k6 I J L O Q S,
  .k6 I J M O Q S, .k6 I J M O R S, .k6 I J O Q S T, .k6 I J O R S T, .k6 L M O Q S T, .k6 L M O R S T, .j44 A G B D B F, .j44 A G B D E F
]
private def sp38 : List (OrigSpec) := [
  .j44 A G D E B F, .j44 A G D F B E, .j35 A G D B E F, .j44 A I B D E F, .j44 A I D E B F, .j44 A I D F B E, .j44 A J B D E F, .j44 A J B G E F,
  .j44 A J D E B F, .j44 A J D F B E, .j44 A J D G B E, .j44 A J D G B F, .j44 A J D G E F, .j44 A J E G B F, .j44 A J F G B E, .j44 A J F I B E,
  .j44 A J G I B E, .j44 A J G I B F, .j44 A K F G G J, .j44 A L B D D F, .j44 A L B D E G, .j44 A L B D F G, .j44 A L B D F I, .j44 A L B D G I,
  .j44 A L B D J K, .j44 A L D F B D, .j44 A L D F B G, .j44 A L D F E G, .j44 A L D F J K, .j35 A L B B F G, .j35 A L B D F I, .j35 A L B D G I
]
private def sp39 : List (OrigSpec) := [
  .j35 A L B E F G, .j35 A L B E F I, .j35 A L B E G I, .j35 A L D B E F, .j35 A L D B E G, .j35 A L D B E I, .j35 A L D B F G, .j35 A L D B F I,
  .j35 A L D B F J, .j35 A L D B F K, .j35 A L D B G I, .j35 A L D D G I, .j35 A L D E G I, .j35 A L D F G I, .j35 A L D G J K, .j35 A L E D G I,
  .j35 A L F B D I, .j35 A L F B E G, .j35 A L F D G I, .j44 A M B D E F, .j44 A M B G E F, .j44 A M B L E F, .j44 A M D E B F, .j44 A M D E B J,
  .j44 A M D F B E, .j44 A M D G B E, .j44 A M D G B F, .j44 A M D G E F, .j44 A M D G E J, .j44 A M D L B E, .j44 A M D L B F, .j44 A M D L B J
]
private def sp40 : List (OrigSpec) := [
  .j44 A M D L E J, .j44 A M D L F J, .j44 A M D L J K, .j44 A M E G B F, .j44 A M E G J K, .j44 A M F G B E, .j35 A M D B E G, .j35 A M D B F G,
  .j35 A M D B F J, .j35 A M D B G L, .j35 A M D E G L, .j35 A M D G I L, .j35 A M L B D F, .j35 A M L B D I, .j35 A M L B E G, .j35 A M L B F G,
  .j35 A M L B G I, .j35 A M L D G I, .j44 A O B D J K, .j44 A O D L J K, .j35 A O B E F I, .j35 A O D B E F, .j35 A O D B F I, .j35 A O L B D F,
  .j35 A O L B F J, .j35 A O L D G I, .j35 A O L G J K, .j35 A O L J K M, .j35 A Q B D L O, .j35 A Q D E F O, .j35 A Q L D F O, .j35 A Q M D F O
]
private def sp41 : List (OrigSpec) := [
  .j44 B J D G E F, .j44 B J G I E F, .j44 B L D E F G, .j44 B L D E F J, .j44 B L D E F K, .j44 B L D E G I, .j44 B L D E J K, .j44 B L D F E G,
  .j44 B L D F E I, .j44 B L D F E J, .j44 B L D F E K, .j44 B L D F G I, .j44 B L D F J K, .j44 B L D G F I, .j44 B L E F J K, .j35 B L D D F I,
  .j35 B L D D G I, .j35 B L D E F G, .j35 B L D E F I, .j35 B L D E F K, .j35 B L D E G I, .j35 B L D E G K, .j35 B L D E I K, .j35 B L D E J K,
  .j35 B L D F G I, .j35 B L D F I K, .j35 B L D F J K, .j35 B L D G I K, .j35 B L D G J K, .j35 B L D I J K, .j35 B L F D G I, .j35 B L F E G I
]
private def sp42 : List (OrigSpec) := [
  .j44 B M D F E J, .j44 B M D G E F, .j44 B M D G E J, .j44 B M D G F J, .j44 B M D G J K, .j44 B M D I E J, .j44 B M D I F J, .j44 B M D I J K,
  .j44 B M D L E G, .j44 B M D L E I, .j44 B M D L E J, .j44 B M D L F I, .j44 B M D L F J, .j44 B M D L F K, .j44 B M D L J K, .j44 B M E G F J,
  .j44 B M E I F J, .j44 B M E L J K, .j44 B M F I E J, .j44 B M F L J K, .j44 B M G I E J, .j44 B M G I F J, .j44 B M G L E J, .j35 B M D E F G,
  .j35 B M D E G L, .j35 B M D F I L, .j35 B M D G I K, .j35 B M D G I L, .j35 B M L D G I, .j35 B M L E F G, .j35 B M L F G I, .j35 B M L F I K
]
private def sp43 : List (OrigSpec) := [
  .j35 B M L F J K, .j35 B M L G J K, .j44 B O D E G K, .j44 B O D E J K, .j44 B O D G E J, .j44 B O D G E K, .j44 B O D G F K, .j44 B O D G J K,
  .j44 B O D I E J, .j44 B O D I E K, .j44 B O D I F J, .j44 B O D I F K, .j44 B O D L E J, .j44 B O D L E K, .j44 B O D L F I, .j44 B O D L F K,
  .j44 B O D L J K, .j44 B O D M F I, .j44 B O D M F J, .j44 B O E G F K, .j44 B O E I F K, .j44 B O F G E J, .j44 B O F G E K, .j44 B O F I E J,
  .j44 B O F I E K, .j44 B O F L E J, .j44 B O F L E K, .j44 B O F M E J, .j44 B O G I E J, .j44 B O G I E K, .j44 B O G I F K, .j44 B O G I L M
]
private def sp44 : List (OrigSpec) := [
  .j44 B O G L E J, .j44 B O G L F J, .j35 B O D E G I, .j35 B O D F G I, .j35 B O L D F J, .j35 B O L D G I, .j35 B O L F G K, .j35 B O M F J K,
  .j44 B Q D L E M, .j44 B Q F G D F, .j35 B Q D E I L, .j35 B Q D E I M, .j35 B Q D E I O, .j35 B Q D F I L, .j35 B Q D F I M, .j35 B Q D F I O,
  .j35 B Q D G I L, .j35 B Q D G I O, .j35 B Q D G M O, .j35 B Q F D L O, .j35 B Q I D G O, .j35 B Q L D G I, .j35 B Q L D G O, .j35 B Q L D J O,
  .j35 B Q L D M O, .j35 B Q L E G O, .j35 B Q L F G O, .j35 B Q L F M O, .j35 B R O D I K, .j35 B R Q D I K, .j44 D K F I G J, .j44 D L F G J K
]
private def sp45 : List (OrigSpec) := [
  .j35 D L E E G I, .j35 D L E F G I, .j35 D L E G I K, .j35 D L E G J K, .j35 D L F E G I, .j35 D L F E J K, .j35 D L F F G I, .j35 D L F G I K,
  .j35 D L F G J K, .j35 D L G G J K, .j35 D L I E G I, .j44 D M F G E J, .j44 D M F G E K, .j44 D M F I E G, .j44 D M F I E J, .j44 D M F I G K,
  .j44 D M F I J K, .j44 D M F L E I, .j44 D M F L E J, .j44 D M F L G I, .j44 D M F L J K, .j44 D M I K E J, .j35 D M E G I K, .j35 D M E G I L,
  .j35 D M F E I L, .j35 D M F G I L, .j35 D M F G J K, .j35 D M I E F J, .j35 D M I F G K, .j35 D M I G J K, .j35 D M L E F G, .j35 D M L E F I
]
private def sp46 : List (OrigSpec) := [
  .j35 D M L E F J, .j35 D M L E F K, .j35 D M L E G I, .j35 D M L E J K, .j35 D M L F G I, .j35 D M L F G K, .j35 D M L F J K, .j35 D M L G I K,
  .j35 D M L G I L, .j35 D M L G J K, .j44 D O F G E J, .j44 D O F G E K, .j44 D O F I E G, .j44 D O F I E J, .j44 D O F I E K, .j44 D O F I J M,
  .j44 D O F L E I, .j44 D O F L E J, .j44 D O F L E K, .j44 D O F L G I, .j44 D O F L J K, .j44 D O F M E I, .j44 D O F M E J, .j44 D O F M G I,
  .j44 D O G L E K, .j44 D O I L E I, .j44 D O I L E J, .j44 D O I L G I, .j35 D O E E G I, .j35 D O F E G I, .j35 D O F E G K, .j35 D O F G I K
]
private def sp47 : List (OrigSpec) := [
  .j35 D O F G I M, .j35 D O F G L M, .j35 D O G E J K, .j35 D O G E K M, .j35 D O I E J K, .j35 D O I F J K, .j35 D O I G J K, .j35 D O L E F G,
  .j35 D O L E F I, .j35 D O L E F J, .j35 D O L E F K, .j35 D O L E G I, .j35 D O L E G K, .j35 D O L E G M, .j35 D O L E I K, .j35 D O L E I M,
  .j35 D O L E J K, .j35 D O L E J M, .j35 D O L E K M, .j35 D O L F G I, .j35 D O L F G K, .j35 D O L F G M, .j35 D O L F J K, .j35 D O L G I K,
  .j35 D O L G I M, .j35 D O L G J K, .j35 D O L G L M, .j35 D O L I J K, .j35 D O L J K M, .j35 D O M G I K, .j35 D O M G J K, .j44 D Q F I G O
]
private def sp48 : List (OrigSpec) := [
  .j44 D Q F L J K, .j44 D Q F L J M, .j44 D Q F L J O, .j44 D Q F L L O, .j44 D Q F L M O, .j44 D Q F M J O, .j35 D Q E G I L, .j35 D Q E G M O,
  .j35 D Q F E I L, .j35 D Q F G I L, .j35 D Q F G I O, .j35 D Q F G M O, .j35 D Q F L M O, .j35 D Q I F M O, .j35 D Q L E G I, .j35 D Q L E G M,
  .j35 D Q L E G O, .j35 D Q L E I O, .j35 D Q L E J M, .j35 D Q L E J O, .j35 D Q L E L O, .j35 D Q L E M O, .j35 D Q L F G M, .j35 D Q L F G O,
  .j35 D Q L F I O, .j35 D Q L F J O, .j35 D Q L F M O, .j35 D Q L G I K, .j35 D Q L G I L, .j35 D Q L G I M, .j35 D Q L G I O, .j35 D Q L G M O
]
private def sp49 : List (OrigSpec) := [
  .j35 D Q L I M O, .j35 D Q M E J O, .j35 D Q M G I L, .j35 D Q M G I O, .j35 D Q M G L O, .j44 D R F O G I, .j44 D R F O G K, .j44 D R G O E M,
  .j44 D R I K E J, .j44 D R I O F G, .j44 D R J M L O, .j44 D R J O E M, .j44 D R L O E G, .j44 D R L O E I, .j44 D R L O F G, .j44 D R L O F I,
  .j44 D R L O G I, .j44 D R L O G K, .j44 D R L Q G K, .j44 D R M O E K, .j35 D R L E F J, .j35 D R L E G I, .j35 D R L I M O, .j35 D R O E I K,
  .j35 D R O F I K, .j35 D R O G I K, .j35 D R Q F I K, .j44 D S F L L O, .j35 D S F G I L, .j35 D S F G I Q, .j35 D S F G O Q, .j35 D S F I O R
]
private def sp50 : List (OrigSpec) := [
  .j35 D S F L O R, .j35 D S L E G I, .j35 D S L E I O, .j35 D S L F G Q, .j35 D S L F I O, .j35 D S L G I Q, .j35 D S L G K Q, .j35 D S L G O Q,
  .j35 D S L G O R, .j35 D S L I O R, .j35 D S M G I Q, .j35 D S M G O Q, .j35 D S M I O R, .j35 D S M L Q R, .j35 D S Q E L O, .j35 D S Q F L O,
  .j35 D S Q G I L, .j35 D S Q G I O, .j35 D S Q G I R, .j35 D S Q G L O, .j35 D S Q G M O, .j35 D S Q I M R, .j35 D S Q I O R, .j35 D S Q L M O,
  .j35 D S Q L O R, .j35 D S Q L Q R, .j35 D S Q M Q R, .j35 D T F L Q S, .j44 E K G I F J, .j44 E K G I I J, .j44 E L G I J K, .j35 E L F G J K
]
private def sp51 : List (OrigSpec) := [
  .j35 E L F I J K, .j35 E L G F I K, .j35 E L G F J K, .j35 E L I F J K, .j35 E L I G J K, .j44 E M F G J K, .j44 E M F I J K, .j44 E M F L G I,
  .j44 E M F L J K, .j44 E M G I F J, .j44 E M G I F K, .j44 E M G I J K, .j44 E M G K F J, .j44 E M G L F J, .j44 E M G L J K, .j44 E M I K F J,
  .j44 E M I K G J, .j35 E M I F J K, .j35 E M L F G K, .j35 E M L F J K, .j35 E M L G I K, .j35 E M L G J K, .j44 E O F G J K, .j44 E O F G K M,
  .j44 E O F I J K, .j44 E O F L G I, .j44 E O F L G K, .j44 E O F L J K, .j44 E O F L K M, .j44 E O G I F J, .j44 E O G I F K, .j44 E O G I J K
]
private def sp52 : List (OrigSpec) := [
  .j44 E O G I K M, .j44 E O G L F I, .j44 E O G L F J, .j44 E O G L F K, .j44 E O G L J K, .j44 E O G L K M, .j44 E O G M F J, .j44 E O G M F K,
  .j44 E O I L J K, .j35 E O G F J K, .j35 E O I F J K, .j35 E O L F G I, .j35 E O L F G K, .j35 E O L F I K, .j35 E O L F J K, .j35 E O L F J M,
  .j35 E O L F K M, .j35 E O L F L M, .j35 E O L G I K, .j35 E O L G I M, .j35 E O L G J K, .j35 E O L I J K, .j35 E O L J K M, .j35 E O M F J K,
  .j35 E O M G J K, .j44 E Q F L M O, .j44 E Q G I F I, .j44 E Q G L F J, .j44 E Q G L I M, .j44 E Q G L J M, .j44 E Q G L J O, .j44 E Q G L M O
]
private def sp53 : List (OrigSpec) := [
  .j44 E Q G M J O, .j35 E Q L F M O, .j44 E R F O I K, .j44 E R G I F J, .j44 E R G I F M, .j44 E R G K F J, .j44 E R G O F M, .j44 E R G O I K,
  .j44 E R G O J M, .j44 E R G O K M, .j44 E R I K G J, .j44 E R I O F M, .j44 E R J K G I, .j44 E R J O F M, .j44 E R L O G I, .j44 E R L O I K,
  .j44 E R M O F K, .j35 E R O F I K, .j35 E R O G I K, .j35 E R Q I K M, .j44 E S M Q J R, .j35 E S Q L M R, .j44 F K G I I J, .j35 F L G G J K,
  .j35 F L G I J K, .j35 F L I G J K, .j44 F M G I J K, .j44 F M G L J K, .j35 F M L G I L, .j35 F M L G J K, .j35 F M L I J K, .j44 F O G I I J
]
private def sp54 : List (OrigSpec) := [
  .j44 F O G I J K, .j44 F O G I J M, .j44 F O G I K M, .j44 F O G L J K, .j44 F O G L J M, .j44 F O G L K M, .j44 F O G M J K, .j44 F O I L J K,
  .j44 F O I L K M, .j44 F O I M J K, .j44 F O L M G I, .j44 F O L M J K, .j35 F O I G J K, .j35 F O L G I K, .j35 F O L G I M, .j35 F O L G J K,
  .j35 F O L G K M, .j35 F O L I J K, .j35 F O L I K M, .j35 F O M G I K, .j35 F O M G J K, .j35 F O M I J K, .j44 F Q G I M O, .j44 F Q G L I O,
  .j44 F Q G L J O, .j44 F Q G L M O, .j44 F Q G M J O, .j44 F Q I L J O, .j35 F Q I G M O, .j35 F Q L G I O, .j35 F Q L G J K, .j35 F Q L G M O
]
private def sp55 : List (OrigSpec) := [
  .j35 F Q L I M O, .j35 F Q M G I L, .j35 F Q M G I O, .j44 F R G O I K, .j44 F R I K G J, .j44 F R I K J M, .j44 F R I L K M, .j44 F R J K G J,
  .j44 F R J O K M, .j44 F R L O G I, .j44 F R L O I K, .j44 F R M Q G I, .j44 F R O Q G I, .j44 F R O Q G K, .j44 F R O Q I K, .j35 F R O G I K,
  .j35 F S L G I L, .j35 F S L G K R, .j35 F S L G O Q, .j35 F S L G O R, .j35 F S L I O Q, .j35 F S L I O R, .j35 F S L M O Q, .j35 F S L M O R,
  .j35 F S M G O Q, .j35 F S M I O R, .j35 F S M L O Q, .j35 F S M L Q R, .j35 F S O L O Q, .j35 F S Q G I O, .j35 F S Q I K R, .j35 F S Q I M R
]
private def sp56 : List (OrigSpec) := [
  .j35 F S Q I O R, .j35 F S Q L M O, .j35 F S Q L O R, .j35 F T L G I L, .j35 F T L I O Q, .j35 F T L I Q S, .j35 F T L M O Q, .j35 F T L M Q S,
  .j35 F T L O Q S, .j35 F T L O R S, .j35 F T M G I L, .j35 F T M L O Q, .j35 F T M L Q S, .j35 F T M O R S, .j35 F T O G I L, .j35 F T Q L M O,
  .j35 F T Q L O S, .j35 F T Q O R S, .j35 F T S I O R, .j35 F T S L O Q, .j35 F T S L Q R, .j35 F T S L Q S, .j44 G M I L J K, .j44 G O I L J K,
  .j44 G O I M J K, .j44 G O L M J K, .j35 G O I J K M, .j35 G O L J K M, .j44 G Q I L M O, .j44 G Q I M J K, .j35 G Q I J M O, .j35 G Q L J M O
]
private def sp57 : List (OrigSpec) := [
  .j44 G R I K J M, .j44 G R I O J K, .j44 G R I O J M, .j44 G R I O K M, .j44 G R I Q J K, .j44 G R I Q J M, .j44 G R L O J K, .j44 G R L O J M,
  .j44 G R L Q J K, .j44 G R M O I M, .j44 G R M O J K, .j44 G R M Q J K, .j44 G R O Q I K, .j44 G R O Q J M, .j44 G R O Q K M, .j35 G R I J K M,
  .j44 G S I M K R, .j44 G S I O J R, .j44 G S I O K R, .j44 G S I O M R, .j44 G S I Q J R, .j44 G S I Q K R, .j44 G S L Q K R, .j44 G S M Q J R,
  .j44 G S M Q K R, .j44 G S O Q K R, .j35 G S I J K R, .j35 G S I J M R, .j35 G S L J K R, .j35 G S L J O R, .j35 G S Q J M R, .j44 G T L O Q S
]
private def sp58 : List (OrigSpec) := [
  .j44 G T L S O Q, .j44 G T O Q R S, .j44 G T Q S M R, .j44 I M K L J K, .j44 I O L M J K, .j35 I O L J K L, .j35 I O L J K M, .j44 I Q L O M O,
  .j35 I Q L J K L, .j35 I Q L J M O, .j35 I Q L K M O, .j44 I R L O J K, .j44 I R L O J M, .j44 I R L O K M, .j44 I R L Q J K, .j44 I R L Q J M,
  .j44 I R L Q K M, .j44 I R L Q M O, .j44 I R M O J K, .j44 I R M Q J K, .j44 I R O Q J K, .j44 I R O Q J M, .j44 I R O Q K M, .j35 I R L J K M,
  .j44 I S L O J K, .j44 I S L O K R, .j44 I S L O M R, .j44 I S L O O Q, .j44 I S L Q J R, .j44 I S L Q K M, .j44 I S L Q K R, .j44 I S L Q M O
]
private def sp59 : List (OrigSpec) := [
  .j44 I S L Q M R, .j44 I S L Q O R, .j44 I S M O J R, .j44 I S M O K R, .j44 I S M Q J R, .j44 I S M Q K R, .j44 I S M Q O R, .j44 I S O Q J R,
  .j44 I S O Q K R, .j44 I S O Q M R, .j35 I S L J K L, .j35 I S L J K Q, .j35 I S L J K R, .j35 I S L J M R, .j35 I S L J O Q, .j35 I S L J O R,
  .j35 I S L J Q R, .j35 I S L K M R, .j35 I S L K Q R, .j35 I S L M O Q, .j35 I S L M O R, .j35 I S M J O Q, .j35 I S M J O R, .j35 I S Q J M R,
  .j35 I S Q J O R, .j35 I S Q K M R, .j35 I S Q M O R, .j44 I T L Q K M, .j44 I T L Q M S, .j44 I T L Q R S, .j44 I T L S K M, .j44 I T L S M R
]
private def sp60 : List (OrigSpec) := [
  .j44 I T L S O R, .j44 I T L S Q R, .j44 I T M O R S, .j44 I T O Q K R, .j44 I T O Q M R, .j44 I T O Q R S, .j44 I T O S K R, .j44 I T O S M R,
  .j44 I T Q S K R, .j44 I T Q S M R, .j44 I T R S K M, .j35 I T L J K L, .j35 I T L J M O, .j35 I T L K R S, .j35 I T L M O Q, .j35 I T L M Q S,
  .j35 I T L M R S, .j35 I T L O Q S, .j35 I T L O R S, .j35 I T L Q R S, .j44 J R M O K L, .j44 K R O Q M O, .j44 K S L Q M R, .j44 K S O Q M R,
  .j44 K S O Q Q R, .j44 K T L M R S, .j44 K T L S M R, .j44 K T O Q R S, .j44 K T Q S M R, .j35 K T L M O Q, .j35 K T O M R S, .j35 L S Q M O Q
]
private def sp61 : List (OrigSpec) := [
  .j35 L S Q M O R, .j35 L S R M O R, .j35 L T M O Q S, .j35 L T M O R S, .j35 L T Q M O S, .j35 L T Q O Q S, .j35 L T Q O R S, .j35 L T S M O Q,
  .j35 L T S M Q R, .j44 M T O Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.node (.leaf sp15) (.leaf sp16)) (.node (.leaf sp17) (.leaf sp18))) (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.leaf sp22)))) (.node (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.leaf sp26))) (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.leaf sp30)))))) (.node (.node (.node (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33))) (.node (.node (.leaf sp34) (.leaf sp35)) (.node (.leaf sp36) (.leaf sp37)))) (.node (.node (.node (.leaf sp38) (.leaf sp39)) (.node (.leaf sp40) (.leaf sp41))) (.node (.node (.leaf sp42) (.leaf sp43)) (.node (.leaf sp44) (.leaf sp45))))) (.node (.node (.node (.node (.leaf sp46) (.leaf sp47)) (.node (.leaf sp48) (.leaf sp49))) (.node (.node (.leaf sp50) (.leaf sp51)) (.node (.leaf sp52) (.leaf sp53)))) (.node (.node (.node (.leaf sp54) (.leaf sp55)) (.node (.leaf sp56) (.leaf sp57))) (.node (.node (.leaf sp58) (.leaf sp59)) (.node (.leaf sp60) (.leaf sp61))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N I O Q,P I L T,N F G J,P A B D,P D F L,N E L O,N G L O,N J K M,P I K M],[k A A D,k A A I,k A A K,k A A L,k A A M,k B M A,k E A R,k E D I,k E E Q,k J I F,k B D Q,k B G G,k B I L,k E A T,k B D J,k B G R,k I L Q,k I R B,k E G G,k D D Q,k D E Q,k F B R,k F G B,k D L K]), ([P I L T,N E G I,P O Q S,P Q S T,N G L O],[k A A A,k A A D,k A A I,k A A L,k A A M,k A A Q,k A A R,k D O L,k D O S,k E D O,k E D S,k E E Q,k F Q K,k A M J,k E O E,k E S F,k E R J,k F L K,k F O A,k F O S,k J O A,k D S K,k A M I,k G D K,k I A G,k I A J,k I R R,k F J E,k A E D,k D O Q,k B T A,k J G D,k E I G,k F Q M,k E F K,k J D L,k D B E,k G S D,k J O K,k F J R,k F L D,k I K R,k G J I,k D G R]),
  ([N E G I,P O Q S,P R S T,N G L O],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A R,k B S I,k D O S,k E D O,k E D S,k E E Q,k B S G,k E R J,k F L K,k J O A,k J O L,k I A G,k F J E,k J L T,k D O Q,k D O R,k J G D,k J I D,k J I F,k J L O,k F Q M,k D D L,k E E G,k E F K,k I A I,k G D L,k D Q D,k E E L,k J L S]), ([P O Q S,N G L O,P R S T],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k J O M,k B S I,k E D O,k E E Q,k B S G,k J D G,k F L K,k F O A,k I M D,k D D T,k F E A,k G T L,k J L T,k E D I]),
  ([N J K M,N F G I,P E G I,N E L O,N O Q S,N I O Q,N K M R],[k A A D,k A A L,k E E L,k D T E,k E E R,k J J J,k B O B,k D T L,k B K M,k I M B]), ([N E L O,N K M R,P E G I,N I O Q,P O Q T,N I L T,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k D R O,k D S S,k E D I,k E D S,k E E Q,k J I D,k A S A,k B G J,k I M A,k I M D,k A S J,k D D T,k J O O,k F D Q,k G O D,k G T L,k J G D,k F I I,k E O S,k E T D,k I K J,k I R R,k F T M,k G F D,k A E R,k B T I,k D D A,k F T B,k D F R,k I L L,k D T I,k J O Q,k J J I,k I M F,k D D L,k E F K,k G B A,k F L G]),
  ([N D E L,N J K R,P R S T],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k B K D,k D E M,k G E F,k E E Q,k B K B,k A S T,k D K B,k J D G,k G O A,k A T A,k G E E,k A K K,k D J M,k D E F,k F M R]), ([N I O Q,P E G I,P O Q T,N I L T,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k E D I,k E D S,k E E B,k E E Q,k J I D,k B G J,k J O S,k F F I,k I M A,k I M D,k J O R,k D D T,k J I F,k G O D,k G T L,k D T G,k F I I,k E O S,k E T D,k I L L,k I K J,k I R R,k G F D,k D F R,k B T I,k F T B]),
  ([P D L O,N E G J,P E G I,P B E I,P O Q T],[k A A I,k A A L,k A A M,k A A Q,k E E B,k E E Q,k E O S,k E T D,k J D G,k A R R,k G F D,k A R Q,k B T I,k F T E]), ([N G J M,P F G I,N F G J,N D G J],[k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k D L O,k D F D,k E E Q,k J D G,k E G T,k F B L,k B S J]),
  ([P K M R,P I O Q,P O Q T,N I O R,P D F L,N D L O,P J M O,N O Q S],[k A A I,k A A K,k A A L,k A A Q,k A A R,k D L I,k E D M,k E E R,k J M G,k F J S,k F I I,k I A J,k J D G,k D J R,k D T M,k J E B,k I R R,k G E E,k B A I,k J Q B,k F F I,k B A G,k J E A,k D S I,k E B J,k G T T,k I L R,k B S L,k D D Q,k F B L,k D L R,k I A D,k D E Q,k E G A,k E G G,k D K O,k J B D]), ([P E G I,N I L T,P O Q T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k J O T,k B S I,k A A J,k E E B,k E E Q,k F J S,k B S G,k J M A,k J D G,k J L T,k B I J,k D J R,k D T M,k G E E,k B A I,k F F I,k B A G,k I M D,k I M E,k D D T,k D E E,k E L S,k F D Q,k G O D,k F F B,k J G D,k F I I,k D G Q,k F Q O,k I R R,k J Q A,k A O G,k G R A,k E D F,k J L Q,k E D Q,k E E T,k E F K,k J Q D,k J D K,k D R R,k E A T,k E E L,k G T S,k I L K,k J L S,k B S L,k D A G,k B I F,k F B L,k D M B,k I A E,k D E Q,k E G A,k E G G,k D K O,k J B D]),
  ([N J K M,N F L O,P F G I,N E G I,N I L T,P R S T,N K M R],[k A A D,k A A L,k A A M,k E E L,k D O L,k E E Q,k J L S,k B O B,k D Q D,k B K M,k I R Q]), ([P D F L,P B D F,P A B D,P O Q T,P F G I,N I L T,P R S T,N K M R],[k A A A,k A A I,k A A K,k A A L,k A A M,k E G B,k E G D,k E G G,k J Q E,k A A J,k E E Q,k D O S,k J Q F,k I Q M,k J G F,k J G D,k E F K,k F Q O,k E R G,k J B F,k G B M,k D K T]),
  ([P J K M,P L M O,P O Q T,N D F L,P D J K],[k A A A,k A A I,k A A M,k G Q D,k J G F,k F O O,k E F K]), ([N J K M,N D L O,N E G I,N I L T,P R S T,N K M R],[k A A D,k A A L,k A A M,k A A R,k E E L,k D O L,k E E Q,k J L S,k B O B,k D Q D,k B K M,k I A I])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N D F L,P A B D,P O Q T,P J K M,P D J K,P B E G,P E G L,P D E I,P E I O],[k A A A,k A A I,k A A L,k A A M,k J Q I,k G E G,k G R S,k A T A,k E E B,k E E Q,k J B L,k J G D,k E G K,k G Q I]), ([N L M O,N F G J,P G I Q,P A B D,P D F L,N D L Q,P F G L,P D E F,P F J K,P E I O,P D E I],[k A A A,k A A D,k A A I,k A A L,k A A M,k A A Q,k E E Q,k I R L,k J D G,k J D J,k J G D,k E G B,k F B M,k D E Q,k D L K,k F F S]),
  ([N D L O,N I L T,P O Q T,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k J Q E,k J M B,k A A J,k D L G,k E D S,k E E Q,k A K B,k D G F,k D O S,k D Q J,k J M A,k B R E,k I A G,k A M J,k D Q G,k B R D,k D O Q,k D O R,k F K J,k F J S,k J L O,k D R O,k E A R,k J I D,k J I F,k D D L,k D K B,k D L D,k D S B,k E B E,k J Q J,k G D B,k G J S,k G T S,k I L D,k I I M,k I R B,k I A M,k I J L,k B S L,k D D Q,k E F K,k A M L,k A B J,k E I O,k J Q K,k G T I,k F K Q,k E L J,k F I I,k I R F,k I R R,k I R T,k J Q L,k D F S,k A J L,k A O G,k G I O,k D L K,k G R D,k J Q G,k D E Q]), ([P M O Q,P L M O,P B E I,P E I O,N B D L,P O Q T,N I L T],[k F L G,k J L Q,k G G J,k A T D]),
  ([P E F J,N J K M,N J M R,N O Q S,N E L O,P J M O],[k A A L,k I L R,k E E R,k E B J,k I L Q,k J M G,k E A T]), ([P G I K,P F G I,P O Q T],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A R,k B K D,k E D S,k E E B,k B K B,k I R O,k G O G,k F I I]),
  ([N M O Q,N I L T,P O Q T,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k J Q E,k J Q M,k B S I,k A A J,k E E B,k E E G,k E E T,k E F K,k D B R,k D D S,k D G F,k D O K,k D O S,k B S G,k F L L,k J M A,k E O S,k E T D,k J G F,k A M J,k F L K,k J G M,k D Q G,k A K E,k F K J,k F J S,k F F I,k D Q T,k D T T,k J Q Q,k F T D,k B T E,k G E T,k D L K,k J Q R,k D O Q,k J G O,k E E L,k J Q F,k J J J,k A R J,k F I I,k D Q D,k D O J,k F S L,k G S S,k E M O]), ([N I L T,P O Q T,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k J Q E,k J Q M,k J Q S,k J L L,k A A J,k E D S,k E E B,k E E Q,k A K B,k D B R,k D G F,k D O S,k J M O,k F L L,k J M A,k E O S,k E T D,k F E O,k A M J,k B O E,k J G L,k D Q G,k F T L,k F T Q,k F K J,k F J S,k A E D,k D Q T,k D T T,k D R O,k D B F,k F S D,k F T D,k J Q K,k B T J,k A D T,k F I I,k J Q O,k I R R,k E F D,k J D J,k J G D,k D A R,k F L O,k E Q L,k F F S,k I A O,k J M J,k D L K,k E B E,k E T M,k I I M,k B T E]),
  ([N L M O,P E F G,P G L T,N A D G,N G L O,P R S T,N I L Q],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k E F D,k A A J,k E D S,k E E Q,k F L O,k F O D,k J D G,k J D J,k J G D,k I A O,k I M I,k F J E,k D D T,k J M J,k J O B,k A D M,k F D Q,k D T T,k J E F,k F B M,k E B E,k D A G,k I I M]), ([N E F J,P E F G,N A D G,N B D G,P O Q T,N M O R,P J K M,N G L M,N D L M,P G L T],[k A A A,k A A I,k A A K,k A A M,k A A Q,k B J Q,k J G F,k D D Q,k B I S,k E B O,k E F K,k F B R,k F B S,k G Q T,k F Q D,k I Q L,k E A B,k D S F,k A R E,k D G A,k F K Q,k F R A,k G G A,k B T K]),
  ([N F G I,P J K M,P O Q T,P R S T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k J Q T,k B K I,k D L K,k D T J,k J G F,k A A J,k E B Q,k E E B,k B I S,k B M B,k B K F,k A M J,k B G S,k E O E,k E S F,k E F K,k B R D,k F K J,k B G R,k F Q D,k F J G,k J O O,k J R A,k B J L,k F L G,k F M S,k F Q O,k G R G,k I K E,k E B G,k J R B,k D T I,k D D T,k G Q S,k I K B,k F E A,k D D R,k I J J,k I K Q,k F J L,k F J S,k J I A,k J J I,k E B E]), ([P F G I,P D F L,N F G J,P I L T],[k A A I,k A A L,k A A M,k A A Q,k A A R,k E E Q,k J D G,k E S F,k F G B,k J B B,k A L A,k D E Q,k A K T,k E G G,k B T A]),
  ([N E F J,P E F G,P G L T,N G L O,N J K M],[k A A K,k A A L,k A A M,k D M R,k D D Q,k E E Q,k F B R,k I R B]), ([P F J K,P B F G,P O Q T,P E F J],[k A A B,k A A I,k A A K,k A A L,k A A M,k I J A,k E E B,k E E Q,k F M L,k I L Q,k I R B,k F F I,k G E A]),
  ([N F G I,P O Q T,P R S T],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k J Q T,k J R D,k D I E,k D K K,k D L K,k D T D,k D T J,k A A J,k E B Q,k E E B,k E E Q,k A M J,k B G S,k E O E,k E S F,k B O B,k A L B,k A M I,k F K J,k B G R,k J O O,k J R F,k J R G,k B D T,k D J A,k E A T,k B D R,k J M G,k E B J,k J G M,k J I E,k F L L,k I A J,k J Q D,k B T A,k F R L,k F L E,k E I G,k B T T,k G J L]), ([N F J K,P F G I,P R S T,P I L T,N I L Q,N E F J],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k A R F,k D M S,k D M T,k A A J,k B A R,k A R E,k B J A,k J D G,k J G L,k J G Q,k B A S,k D E G,k F Q E,k E O E,k E Q Q,k F O T,k F Q A,k J R E,k F S A,k G R T,k A E D,k D S K,k D B I,k I B A])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N F L O,N M O R,P O Q T,N D F L,P F J K,N A D J,N E F L,P L M O],[k A A K,k A A L,k A A M,k B E T,k D S Q,k E E Q,k G S A,k G S D,k I K L,k D E K,k D B E,k D E G,k I K M,k B D S,k G Q A,k E F K,k D S F,k F O L]), ([N F G J,N D F L,P O Q T,P R S T],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k J Q T,k J R I,k A A J,k E D S,k E E B,k E E Q,k G O I,k B M B,k J Q R,k B K J,k J D G,k B R D,k A M J,k B A I,k E O E,k E S F,k F G B,k F L T,k J B K,k J B Q,k F J G,k F K J,k B A G,k A E E,k B T A,k D E Q,k A Q F,k J O O,k E G K,k E G O,k A Q D,k J R J,k G Q J,k D D T,k J G D,k A K E,k F E A,k F Q O,k A J R,k D O Q,k J R K,k B B T,k F O T,k F O K,k J E F,k J G O,k D Q G,k D B F,k F J S,k J Q I,k B O B,k E E L,k B K M,k J J J,k G S S,k D Q D]),
  ([N D F L,P O Q T,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k J Q T,k J R I,k J R L,k B S I,k A A J,k E D S,k E E B,k E E Q,k G O I,k J Q R,k I Q G,k B S G,k B K J,k I R M,k I R R,k I S D,k J D G,k F O G,k F O K,k B F B,k F M F,k F O S,k F O T,k F Q B,k E O E,k B F A,k I I R,k D Q T,k J E F,k E F D,k A E E,k D D T,k D B F,k F E A,k J Q I,k D B R,k D O Q,k D Q G,k B O B,k F S L,k J G O,k F J S,k B K M,k E M O,k E E L,k G S S,k J J J,k D Q D]), ([P O Q T,P R S T],[k A A I,k A A L,k A A M,k A A Q,k J Q T,k J R I,k J R M,k E E B,k E E Q,k J R E,k F I I,k I R R]),
  ([N E G I,N I K M,N K R S,N E I J,P F G I,N F O R,N D F G,N A D F,N B D L],[k A A A,k A A B,k A A D,k D O Q,k B K D,k D G F,k I T R,k B K B,k F Q T,k D R I,k B T J,k G F F]), ([N I K M,P D L O,P R S T,N A D F,P E I L,N F O R,P F O Q,P B E F,N E G J,N B D L,N E I J,P F G I,N D F G,N E F I],[k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k J R O,k A S M,k D M I,k D D T,k A A J,k E E Q,k J M L,k B K B,k J D G,k J R Q,k F D L,k G F D,k E D D,k B T I,k E J O,k I O A,k D G M,k F R E,k F T E,k I F I,k A E I,k E Q F]),
  ([N J K M,P G J M,P R S T,P F G J,N K M R],[k A A L,k A A M,k J R O,k E E L,k E E Q,k J O J,k B O B,k F O F]), ([P D F L,P F G J,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k J R O,k B A D,k A A J,k E E B,k E E Q,k F G J,k F M A,k I Q J,k J M L,k B S F,k I R R,k I S D,k D D M,k B S E,k A L S,k B F B,k E M K,k E R Q,k F I J,k F Q B,k F D G,k F I K,k A L R,k F I R,k B F A,k B S R,k D R K,k J G L,k E F D,k A Q T,k I I R,k I I S,k J I I,k E I K,k D K B,k D S B,k B O K,k G E Q,k D Q O,k J R R,k B K E,k J G O,k J G M,k B J D,k J R S,k F O E,k I J I,k E F K,k F I F]),
  ([N F Q T,N E G I,N D F O,N I M O,P R S T,P L M O,P F L M],[k A A K,k A A R,k J B R,k A A J,k J L A,k J B T,k D Q L,k I E E]), ([P F G J,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k J R O,k J R T,k B K D,k A A J,k E E B,k E E Q,k F M A,k J M L,k G O I,k B K B,k I R M,k I R R,k I S D,k J D G,k D D M,k G O G,k F O K,k B F B,k F O T,k F Q B,k A M J,k F D G,k B F A,k J G L,k E F D,k I I R,k I I S,k D D L,k D K B,k D S B,k D D T,k F S M,k G E M,k G O E,k G O D,k B S L,k D G F,k D O Q,k D Q G,k A B D,k E G L,k E G T,k J G O,k E K L,k G S T,k D F D,k J R S,k F O E,k G I B,k I J L,k I J Q,k E F K,k G S S,k E Q T,k D R L,k J S A,k F T T,k E G R,k B T J,k I B K,k I B M,k J L E,k G G J,k D Q L,k E I K,k I E S]),
  ([P F L O,N D F L,P J K M,P R S T,P L M O,N D F O,N E G I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k J R M,k J S B,k B E S,k A R M,k D G F,k B D B,k D O S,k J G F,k A A J,k E E B,k J M L,k B A B,k A R L,k A L K,k A M J,k E F K,k F O K,k F O T,k F Q B,k D E R,k G S T,k D Q G,k J G L,k D L D,k D S B,k G Q D,k G O E,k I J L,k I J Q,k E Q T,k B S L,k F J L,k F T T,k D R L,k J S A,k B T J,k E G R,k I B K,k I B M,k J L E,k G G J,k D Q L,k E I K,k I E S]), ([N D F L,N D F O,P L M O,P J K M,P R S T,N E G I],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A R,k J S D,k B K I,k D O S,k J G F,k A A J,k E E Q,k B E T,k D K S,k G S B,k E F K,k F Q O,k J O F,k I K R,k F J G,k D E G,k J G J,k G Q A,k D S F]),
  ([N E J K,P E J M,P R S T,N D F O,N E G I,P F J M,P M O Q,N M O R,N I L Q],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A Q,k A A R,k A T I,k J R O,k D O T,k D O L,k E F D,k D E G,k A A J,k J M L,k J S E,k F Q L,k D S B,k J E K,k J G Q,k J I A,k J I D,k F I L,k F L M,k F J L,k I S R,k I D Q,k I J J,k G O L,k D Q G,k D O E,k J M A,k A L M,k E O E,k F G B,k A D R,k I Q K,k D A T]), ([P L Q T,N D F O,N E G I,P R S T,P D F L,P M O Q,N M O R,P I J M],[k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A R,k J R O,k J S B,k A L Q,k A L S,k B R O,k D K I,k E F D,k D O S,k A A J,k B Q B,k E E Q,k A O G,k B E T,k F J G,k E E K,k J G J,k D S F,k E B G,k J S F,k G R B,k I J I,k I K R,k B S L,k A M M,k A K G,k A L D,k A J T,k D E Q,k D K K,k F D I,k E G G,k I S O,k J B J,k J L E,k I E E,k D Q L]),
  ([N D F O,N E G I,P R S T,P L M O,P J K M],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A R,k J R O,k J S E,k B K I,k J G F,k A A J,k J M L,k A L Q,k A L S,k E F K,k F Q O,k A O G,k J S G,k J O F,k B F E,k E A J,k I E S,k J G L,k B F D,k D Q L,k D S B,k D F B,k J K O,k G R B,k B D F,k B S L,k B D E,k E G E]), ([P I L Q,P A B D,P G I M,P D F O,N F G J,P F G L,P D E F,P F I L,P G I Q,N I L M],[k A A D,k A A I,k B D F,k B G L,k B G F,k B L M,k F B O,k B D M,k D L K,k E G L,k F F T,k D E Q])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N B D L,P E F G,P E G L,P L M O,N E F J,P B J K,P J K M,P F G L,P B E G],[k A A A,k A A I,k A A M,k G G Q,k G E T,k J G F,k B T E,k E F K,k F T D,k E O Q]), ([P I O Q,P D F I,N I L Q,P R S T,P F I M,P A B D,P L M O,P E G L,N E F J,P B J K,P J K M,P F G L,P B E G,P G I O,P D F G],[k A A D,k A A K,k A A R,k B L O,k F G F,k D D Q,k A A J,k I D Q,k D L K,k J S K,k E I J,k E I K,k E I O,k G Q R,k J K O,k J O F,k D M Q,k I E R]),
  ([P B D L,P G I R,P M O Q,P A B D,P D E F,P R S T,P D G M,P D F G,P G I O,P L M O],[k A A D,k A A I,k A A K,k A A M,k A A R,k E I J,k A A J,k E E B,k F Q O,k E I K,k I A B,k I E S,k D L K,k J O F,k G Q Q,k E I O,k E A B,k I D R]), ([N B D F,P A B D,P L M O,P J K M,P R S T,N E G I,P E J K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k J R O,k J S B,k J S I,k I J L,k I I Q,k D G F,k D K I,k B L J,k J G F,k A A J,k E E B,k E E Q,k J M L,k B A B,k D E Q,k A M L,k A M J,k E F K,k F Q O,k I K R,k D E R,k A K E,k A L B,k F J L,k F K G,k F J T,k F F F,k F I F,k E A O,k J I A,k I J Q,k B M R,k I J I,k B B Q,k D K B,k E B E,k D Q J,k I K B,k I Q L,k D D Q,k F D G,k J S J,k J S L,k J L E,k D Q L,k J S M,k G J S,k J S K,k F L L,k D L K,k I T J]),
  ([P A B D,P E J K,N E G I,P L M O,P J K M,P R S T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k I J L,k J R O,k J S I,k J S O,k J G F,k A A J,k E E B,k E E Q,k E I A,k E G L,k E F K,k F Q O,k I K R,k A F J,k B F A,k B F J,k B R O,k D I E,k I S O,k I T L,k J L E,k D Q L]), ([P E J K,N E G I,P J K M,P L M O,P R S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A R,k J S Q,k I I Q,k D B R,k J G F,k B S L,k A M J,k E F K,k G R B,k F K G,k E T A,k I J Q,k F S D]),
  ([N E G I,P L M O,P J K M,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k J R O,k J S R,k B K I,k D O S,k J G F,k A A J,k J M L,k D E G,k E F K,k F Q O,k D S B,k J E K,k J G L,k J I D,k J O F,k F J G,k J G J,k J G Q,k D L E,k D S F,k F L M,k A K L,k I D Q,k I D R,k I D E,k D Q G,k D I D,k J M A,k E O E,k E S F,k G A J,k G G A,k B T K]), ([N E J K,P E G I,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k J R O,k A A J,k D R T,k A S E,k J M L,k J D G,k D E A,k D S B,k F E A,k J I D,k J M A,k F E D,k J D T]),
  ([P L O R,P A B D,P R S T,P J K M,N G I O,P L M O],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k J R O,k J S B,k J S S,k B L J,k J G F,k A A J,k E D I,k E E Q,k J M L,k J S T,k J D F,k E F K,k F L L,k F O B,k F O T,k F Q O,k J O F,k E G T,k A O G,k I M D,k I M E,k I K L,k D D T,k D E E,k E L S,k F E A,k G R A,k J M A,k E D F,k B I J,k D T M,k J D T,k F E T,k B I I,k B A I,k D K B,k E B E,k B A G,k G G D,k G G Q,k I J T,k E I O,k D A G,k I D R,k I D S,k F B L,k F D I,k D R B,k G G G,k D M D,k I S S,k E I I,k G O O,k E G A,k D E Q,k I D G,k I E J,k J F T,k D M F]), ([P D F G,P B D L,P A B D,P F G O,P I M O,N I L Q,P R S T,N E F G,N L O R,P M O Q,P F G M],[k A A I,k J R O,k F G L,k E E F,k J G G,k B I B,k B S E,k E I K,k F G Q,k I E Q,k B I K,k D M F,k B I O,k J F T,k J K O,k I D G,k E I O]),
  ([P B D L,P A B D,P J K M,P R S T,N E F G,N L O R,P L M O],[k A A A,k A A I,k A A K,k A A L,k A A M,k J R O,k J S B,k E I J,k J S S,k E A J,k E D E,k E E E,k J G F,k J G L,k E E Q,k J M L,k A Q F,k J S T,k F Q O,k E F K,k D L D,k A Q D,k I J E,k I K F,k D D T,k F D R,k G O D,k G R A,k E D F,k J T B,k D E Q,k E G A,k E G E,k G O S,k I S S]), ([P A B D,N G I O,P J K M,P R S T,P L M O],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k J R O,k J S B,k J S S,k J T A,k J G F,k J M L,k J S T,k B L T,k E D E,k J G L,k E F K,k B L S,k D K B,k E B E,k J O S,k D T M,k F F F,k I K B,k I K E,k D D Q,k D D T,k F B L,k G O D,k D F R,k J T D,k F I F,k G F D,k G G Q,k I J I,k B T I,k E O Q,k F T B]),
  ([N A B D,P E G I,P L M O,P E J K,P J K M],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A Q,k B L J,k J G F,k A B B,k B S K,k B S L,k J D F,k E F K,k F E I,k G R B,k B T I,k E T A,k G F D]), ([P D L M,N B E G,P L M O,P R S T,P J K M],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k A O G,k J R O,k J S B,k J S S,k B L J,k J G F,k A A J,k E E B,k J M L,k J S T,k J D F,k E F K,k F L L,k J T F,k E O Q,k J G L,k J T E,k F T M,k D D L,k D K B,k E B E,k J O S,k G B D,k A D O,k F F F,k G G T,k I K B,k I K E,k D A G,k B T I,k D A K,k E K B,k F E D,k F E M,k G O D,k I O Q,k J L E,k B I A,k F I F,k D T Q,k I J G,k F B L,k F T B,k D F R]),
  ([P J K R,P E G I,P G I O,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k J G L,k A A J,k E E Q,k J I D,k F O B,k F E D,k I M D,k D D T]), ([P L M O,P J K M,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k J R O,k J S S,k B L J,k J G F,k E E B,k J M L,k J S T,k J D F,k E F K,k J T F,k J T E,k J T I,k D K B,k J O S,k F F F,k I K E,k D D T,k G T L,k E I K,k G F D,k G G Q,k J T G])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N L M O,P R S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k J R O,k J S B,k E F D,k A A J,k E D S,k E E B,k E E Q,k J M L,k F L O,k F O D,k J D G,k J D J,k J G D,k I A O,k I A Q,k I M I,k A M J,k E M T,k E S B,k F J B,k F J E,k G Q J,k D D T,k B T A,k E F F,k J O B,k A D M,k F D Q,k E R L,k F L Q,k B L T,k J G L,k I E D,k B L S,k E B E,k D T T,k D Q G,k I I M,k I E B,k D A G,k J L E,k F B M,k D Q L,k D L K,k F F S,k I T M,k D A R,k D E Q,k G D R,k E G K,k I E E,k J B O]), ([N A B E,N I K M,N G O R,N B D L,P F I L,P E F G,P G I K,P F J M,N K R S,N E I J],[k A A A,k A A B,k A A M,k B T J,k B K D,k B K B,k G F F,k D R I,k I J R,k J E M,k B T E,k E T O,k G F A,k I T B,k D M I]),
  ([P I K R,P A B E,P E I L,N I K M,N G O R,P R S T,P B E G,P G I K],[k A A K,k A A L,k A A M,k A A R,k A A J,k E D S,k J E M,k I F J,k I A G,k E J T,k E Q F,k I O G,k A E I,k D G M,k F T E]), ([N L O R,P A B D,N G O R,P R S T,P F I L,P E I L,N E G I],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A M,k A A R,k J R O,k J S B,k J T K,k B K D,k A R M,k D G F,k D O K,k E E E,k E D S,k E E B,k J M L,k B A B,k J S S,k B K B,k A R L,k J G M,k F Q O,k B R Q,k E E K,k B Q B,k J O J,k E B J,k E E L,k J G O,k D O Q,k E M R,k G O G,k I A G,k E I K,k A F Q,k D E Q,k F F Q,k D L K,k J T L,k F R A,k J T M,k D F S,k E A G,k I I T,k I L O,k A I L,k E K B]),
  ([P A B D,P B J K,N E G I,P G I O,P R S T,P F I L,P E I L],[k A A K,k A A L,k A A M,k A A R,k J R O,k J T K,k A A J,k E D S,k E E Q,k A M M,k J S S,k F Q O,k F K T,k B R Q,k J T O,k E E K,k F L L,k J O F,k B Q B,k G J S,k I A G,k J O J,k E I O,k D O Q,k E E L,k I D Q,k J I F]), ([N J K R,P G I O,P R S T,N E G I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k J R O,k J S B,k J T K,k B K D,k A A J,k E E Q,k J M L,k B A B,k J S S,k B K B,k F Q O,k D D L,k D K B,k D S B,k E B E,k B R Q,k I L I,k I R G,k E E K,k J T Q,k B Q B,k A B B,k B S J,k B S L,k F S I,k G D A,k J O J,k F D F,k G T S,k E T K,k E E L,k B T E,k E T E,k J G O,k D O Q,k E R T,k I F J,k B T A,k E A G,k A K T,k E T Q,k A L A,k D B L,k F F Q,k F Q R,k D L K]),
  ([P G I O,N E G I,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A R,k J T R,k B G J,k A A J,k J G L,k J I D,k J O F,k I D Q,k F J G,k F L M,k J G Q]), ([N E G I,P R S T],[k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k J T K,k J T S,k D O S,k A A J,k D S Q,k E E Q,k J S S,k D Q G,k A M J,k I K R,k B O E,k F L E,k J M A,k A M I,k D G R,k I K S,k G T F,k E O E,k E S F,k F R K,k B T A,k B T L,k E I G,k G J J]),
  ([P L O R,P A B D,P R S T,N G I O],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k J R O,k J S B,k J T K,k J T T,k B G I,k A A J,k E D L,k E E Q,k J M L,k J T A,k J S T,k J O O,k F L L,k F O B,k F O T,k F Q O,k J O F,k J D G,k B O B,k I A J,k D E M,k I M D,k I K L,k B R Q,k E G T,k D D T,k A J R,k E E K,k D F D,k E L S,k F E A,k G T M,k B Q B,k J M A,k D Q S,k J O J,k D T M,k J D T,k J E A,k E E L,k D K B,k J Q Q,k J E B,k G J S,k D A G,k D F F,k E I O,k F B L,k I F A,k D L R,k E R K,k I A D,k I T O,k D A R,k D E Q,k G D Q,k E G G,k I E F,k J B J]), ([N D L O,N L O R,N K R S,P D G K],[k A A K,k A A L,k A A M,k A A Q,k I E T,k E D L,k E E Q,k D J S,k D Q S,k G J A,k G T M,k A K O,k D D T,k I M D]),
  ([N E L O,P D F I,P I K R,P R S T,P D L O,N B D L,P A B E,P F G K,N L O R],[k A A I,k A A L,k A A M,k J R O,k J S B,k J T K,k D S T,k I O R,k D R K,k E A J,k E D L,k E E Q,k J T J,k F Q O,k G E R,k I L M,k B O E,k B R Q,k D E Q,k D F R,k E E K,k F G K,k E J I,k B Q B,k J O J,k E D K,k J G O,k D G M,k D M I,k F T E,k I F I,k A E I,k E Q F]), ([P D E G,P A B F,P I K R,P D L O,P R S T,P I O Q,N B D L,P F G K,N L O R,P E G K],[k A A B,k A A D,k A A I,k A A L,k A A M,k A A Q,k A A R,k J R O,k J S B,k J T K,k J T T,k A K D,k D R K,k E A J,k E D E,k E E E,k D L F,k E D L,k E E Q,k F E I,k A K A,k B A B,k J T J,k G F D,k G O D,k F Q O,k A K M,k G S Q,k B O E,k B T I,k A F Q,k B R Q,k F F O,k F I R,k F E J,k D E R,k E E K,k K A D,k B Q B,k A S S,k J O J,k E K A,k E D K,k J G O,k D G M,k I F G,k I O A,k E Q F,k A E I,k G D E,k F T G,k D F S,k D I Q,k I O T]),
  ([P A B D,N G I O,P R S T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k J R O,k J S B,k J T K,k J T T,k K A A,k A A J,k E D I,k E D L,k E E B,k E E Q,k J M L,k B A B,k J T E,k B L T,k E A J,k E D E,k J G L,k F Q O,k B G B,k B L S,k E G T,k D K B,k J O S,k B R Q,k E D D,k D T M,k G J B,k E E K,k F F O,k B Q B,k J O J,k E E L,k J E B,k J G O,k D F F,k K A B,k E I K,k G F D,k G F I,k D G K,k B T O,k D I I,k D I K,k K A E,k D D T,k A Q D,k I J S,k I M D,k A Q R,k E M B,k I O T,k D I Q,k F R D,k F T G,k I F G,k A E I,k E Q F]), ([N B D I,P I K R,N F I J,N D O R,N I K M,N A B D,P A E F],[k B T B,k F R B,k A L F,k D M I,k A L G,k I F I]),
  ([N G I O,P R S T],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k J R O,k J S B,k J T K,k J T T,k K A F,k A A J,k E D L,k E E B,k E E Q,k J M L,k B A B,k J T J,k J S T,k A B B,k B S J,k B S K,k B S L,k F Q O,k B G B,k J D G,k F E I,k G O E,k G T D,k G T S,k B R Q,k E D D,k B T I,k F L E,k F L L,k E E K,k G F D,k D T M,k E A J,k B Q B,k A G R,k F B L,k J O J,k A G Q,k E T K,k D B K,k D L O,k E E L,k J E A,k J G O,k D S I,k K A G,k G Q E,k G M M,k G M O,k E L Q,k E L R,k A D J,k G D M,k F S T,k A D T,k D M I,k D A S,k I F I]), ([N E F I,P I K R,N I K M,P R S T,N L O R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k D M I,k J S B,k J T T,k K A I,k D R K,k E D E,k E E E,k D D O,k E E B,k B B G,k I T K,k I T Q,k B A B,k F D F,k D B L,k A Q D,k D D T,k G O D,k G S O,k G T L,k E M K,k F I R,k D A S,k I F I,k I F K,k E Q F,k E T K,k E Q G,k A E I,k G L A,k G D O,k B T I,k I O A,k F T E,k D G M])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P D O R,P F G I,P B F I,P R S T],[k A A K,k J S B,k K A I,k A A J,k B A O,k E Q F,k E T K,k B A L,k G L B,k G D F,k B T O]), ([P A B E,P B E L,P F G I,N F G J,P G I O,P E F I,P F I L],[k A A I,k A A M,k E J I,k E E B,k D F R,k E K B,k I L L]),
  ([P D E G,P I K R,N I K M,P R S T,N L O R],[k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k B L E,k J R O,k J S B,k J T T,k K A I,k K A J,k D J T,k D R K,k E A J,k E D E,k E E E,k E E B,k F E I,k A K A,k B Q L,k F D O,k F E D,k G S M,k G T L,k A R O,k J M Q,k D T G,k E A R,k F F O,k F E K,k I O T,k D I Q,k K A K,k I F G,k D G M,k A I Q,k K A L,k B T I,k G F D,k E I K,k B S J,k B S L,k F B L,k D B K,k D L O,k F R B,k G D D,k J E G,k E L Q,k D S I,k G M M,k G Q E]), ([P I K R,N L O R,P R S T,N I K M],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k J R O,k J S B,k J T T,k K A J,k K A M,k E D E,k E E E,k J G L,k E E B,k E E Q,k J M L,k B S K,k D D T,k J O S,k D K B,k I M D,k G J B,k E M B,k A K O,k F F O,k E I K,k I O T,k I Q A,k D I Q,k D T G,k G F I,k K A K,k B T O,k D I I,k F R D,k I J S,k I F G]),
  ([N I K R,N F G J,P D E L,P E G I,N K R S],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k E A G,k E D D,k B K D,k B A B,k E D S,k E E B,k B K B,k F D M,k I A G,k I M A,k B S K,k D D T,k E M B,k E I K,k A Q D,k G F J,k A Q F,k B T Q,k F L R,k F Q S,k D I E]), ([P I K M,P R S T],[k A A I,k A A K,k A A L,k A A M,k A A Q,k J R O,k J T K,k J T T,k K A I,k A A J,k E E Q,k J T J,k J T I,k F Q O,k J O S,k B R Q,k E E K,k B Q B,k J O J,k E E L,k J G O,k J I F,k F F J,k F E D,k I M D,k D D T]),
  ([P R S T],[k A A K,k A A L,k A A M,k A A Q,k J R O,k J S B,k J T T,k K A I,k K A R,k A A J,k E E Q,k J M L,k J T I,k J O S,k K A Q,k K A O,k F F J,k F L L,k I M D,k G T L,k D D T]), ([P J K M,P O Q S,P L M O,P B J K,N B D L],[k A A A,k A A I,k A A M,k G G Q,k J G F,k F L F,k E F K]),
  ([P G I O,P L O R,N E L O,N E G J,P E G I],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k B F O,k B G J,k D D T,k A A J,k B Q S,k E D S,k E E Q,k F D Q,k F E D,k F E E,k G O D,k G T L,k F D M,k J G D,k J I D,k B M R,k F I J,k E O T,k E T E,k E E S,k I K J,k I R R,k G F D,k B T I,k F T B,k D F R,k I L L,k D T G,k D T I,k D T O,k J I F,k J J I,k F E F,k F L K,k J L I,k D K D,k K A T,k B O B,k E E M,k B K M,k J L J,k F E B,k D T L]), ([N A D L,N F K M,N E I O,P B F J,N E G J,P A B E,P E G I],[k A A I,k A A L,k A A M,k A A Q,k E B Q,k E E Q,k J D G,k A R R,k F T M,k A R Q,k F R O,k F T E,k B T T,k G K D]),
  ([N F G I,N B D L,P L O R,N E G J,P E G I,N J K M,N G I O],[k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k A R K,k D T M,k D T J,k D D T,k A A J,k E B Q,k E E Q,k G F M,k D E E,k G F D,k E L S,k B O E,k I Q S,k F F D,k A I J,k B T I,k I R A,k D J A,k D G R,k K B B,k E O T,k G J R,k G T S,k B T T,k F R I]), ([N B D L,P I K M,N J K M,P L O R,N E L O,N E G J,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B A,k D D T,k A A J,k E E Q,k G F M,k E D I,k K B D,k J D G,k B A I,k E L S,k F D R,k G F D,k G F I,k G O D,k B A G,k A I J,k B T I,k A I S,k A F Q,k F I J,k D G R,k D J A,k I R R,k I R T,k I K L,k I L Q,k D E R,k D A G,k F B L,k D F R,k E J I,k F T B,k I K I,k E O T,k I D I,k G J S,k E Q A,k D K A,k J G S]),
  ([N E F G,P G K R,P B D L,P D E G,N G I O,P F G I,N B E G,P E J K,P E F L,P A B E,N F G J],[k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k A I E,k D G G,k A Q K,k D F R,k A B B,k A A J,k E D I,k E E Q,k E J K,k E J L,k E J M,k I K F,k J D G,k J A B,k B A G,k B K A,k E J I,k D I O,k I K I,k B B E,k B D O,k J A D,k J A E,k E F S,k J D T,k J B E,k E E S,k J F E,k J F F,k I B Q,k E I M]), ([P A B E,P F G I,P I K M,N J K M,N E L O,P B D L,N G I O,N D L O,N F L O,N E G J,P E G I],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k J G E,k A B B,k D D T,k B Q K,k E B Q,k E D L,k E E Q,k B Q A,k G T M,k B O E,k I R R,k J D G,k E F J,k E J Q,k E L S,k F D R,k E I Q,k A I K,k D G K,k D G L,k D G R,k G T S,k I K L,k K B F,k F B L,k D A G,k D A I,k I L Q,k I L S,k D J A,k E A T,k F R I,k J E Q,k J G S,k B T T,k A O K,k G K B,k I B S]),
  ([P E F G,P G J M,P D E G,P B D L,N I L S,P I K M,N I L Q,N J K M,N E L O,N A B E,P F G I],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k A A J,k E B Q,k E E Q,k F E I,k B O B,k B O E,k J D G,k B T I,k E Q I,k E T L,k F B L,k A B Q,k B T E,k B T F,k B T G,k B S J,k I L Q,k I L R,k I L S,k A B L,k E G T,k E A T,k E B A,k B T T,k J G S,k J J T,k J K Q,k G J F,k E L L,k E B J,k E D A,k E I S,k J E O,k I G I,k G M J,k I O F]), ([P E J K,P B F G,N E G O,P J M R,N E F G,N D L O],[k A A K,k A A L,k A A M,k A A J,k E E Q,k G T S,k I K F,k D E I,k F A O,k I O I])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P B F G,P L S T,P B D L,N D F J,P F G I,N E F G,P G O Q,P L Q R,P E G I,N A B E,N E G J,N J K M,N E G O,P J M R,N D L O],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K B J,k A B A,k A A J,k D S Q,k E E Q,k A T I,k D B T,k J D G,k A T G,k A E R,k B T L,k D A O,k F T A,k E L L,k G M K,k D M D,k G R L,k E R M,k B S S,k E G T,k E I S,k G J E,k I G I]), ([N E K M,P G O Q,P E M R,N D G J,P F I L,P I Q R,N F G J,N F L S,N D L Q,N F I O,N B F G,N A B E],[k A A G,k A A K,k A A L,k A A M,k B T O,k B T L,k D E K,k A A J,k D S Q,k G K F,k G K I,k G R Q,k I D G,k J A B,k A D E,k D E Q,k E L F,k E G A,k B S Q,k B T A,k I E G,k G M D]),
  ([P K M R,N D L Q,N F G J,N E F G,N A B E,P B D L,P F G I,P E G I,N E G J,N J K M,N D L O,N G I O,P I K M],[k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k A Q F,k D L O,k B T I,k D D T,k A A J,k B Q K,k E E Q,k E F R,k D M R,k I B Q,k B Q E,k I A J,k J D G,k I A F,k I R G,k B G M,k F A B,k G F R,k J G S,k J J T,k D T B,k E F B,k J E A,k J E E,k J E O,k J K T,k I B S,k K B K,k B T O,k E K O,k J A E,k K B L,k I K G,k I O J,k J A B]), ([P G O R,P O R T,N F G J,N I L S,P D F L,P F G O,N G I R],[k A A K,k F G O,k B I I,k A A J,k D A R,k J K S,k J A B,k E M L]),
  ([P G O Q,P I Q S,P F G O,P D G O,P A B D,P D F L,P F I L,N F G J,N D L Q],[k A A L,k I D G,k D E Q,k E G A,k E G F,k E G G,k I A R,k J A A,k J B E,k E F S]), ([P D F G,P A B D,P B D L,P F G Q,P M R T,N I L S,N Q S T,N G I R,N E F G,N D L O,P G M O],[k I A E,k D M B,k B I F,k J G A,k J K R,k I G B,k E I S]),
  ([N D L Q,N E F G,P B D L,N D L O,P E G I,N F L O,N J K M,N A B E,P F G I,N E G J,N G I O,P I K M],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k A Q A,k B T I,k B K G,k J G E,k D D T,k B Q K,k E D I,k E D L,k E E Q,k D M R,k I B Q,k B Q A,k B I T,k G T M,k B O B,k B O E,k I R R,k J D G,k I R G,k E F J,k B J B,k K B M,k F A B,k F A D,k G O D,k B O J,k D K A,k D Q Q,k D R R,k E E M,k J L M,k E E S,k I R S,k G T S,k I K F,k B S A,k D L S,k B S L,k J F E,k E G T,k E I Q,k G J G,k I F E,k K B Q,k K B O,k D R E,k J F J,k B K A,k J L T,k D M E,k K B R,k D E Q,k E G A,k E G F,k G R M,k J A D]), ([P F G I,P B D L,P E G I,N F L O,N D L O,N J K M,P I K M,N E G J,N G I O,N E L O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k K B G,k D D T,k E D L,k E E Q,k B T I,k B I T,k G T M,k B O B,k B O E,k I A J,k I R R,k J D G,k B J B,k J Q B,k F A A,k F A B,k B G T,k K B I,k K B S,k E T F,k J G Q,k J G S,k E E S,k D Q Q,k D R R,k I R S,k G T S,k D L S,k B S L,k J E S,k E I M,k E I O,k J I O,k J K M,k E E O]),
  ([P A B D,P B F J,N A D E,N D L Q,N F K M,N E G O,P F M R,N J O R,N D L O,P E F J,P B D L,P L S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k E I S,k A A J,k E B Q,k E E Q,k B E R,k I A J,k J D G,k J G F,k E G T,k G D S,k D G B,k G T K,k D A J,k I O F,k I O O,k I G I,k G J D,k G J F,k D G R,k B T T,k G T A,k F R I]), ([P I K M,N J K M,P E G I,N E G J,N E L O,P L O R],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k K B A,k K B E,k D D T,k A A J,k E B Q,k E D S,k E E Q,k E T E,k B K J,k B O E,k J D G,k E L S,k F D R,k F D T,k G O D,k J J R,k F I J,k K B T,k B A Q,k D D D,k I Q S,k I R A,k E A D,k D J A,k D M R,k E A T,k E B A,k J G S,k J J T,k J K Q,k E T F,k D T B,k E D A,k I B S,k K D A,k B S J,k B S Q,k G T J,k G T K,k I E L,k E B L,k D B O,k A E K,k F R F,k F T A,k G M G,k E L L]),
  ([N F L S,P G O Q,N D G J,N B F G,P F I L,N F G J,N D L Q,N E K M,N A B E,N G I Q,P G J M,N G I O,P K M R,P F G O],[k A A K,k A A L,k K A S,k J A A,k A A J,k J M G,k D T B,k E F B,k J E A,k J E E,k J A E,k K B L]), ([N L S T,N G I Q,P G J M,N E J M,N I L S,P K M R],[k A A A,k A A B,k A A L,k A A M,k J J K,k E F R,k J M K,k J K T,k D S J,k J E E]),
  ([N J M R,N K Q S,P I O Q,P K M R,N I L T,N E J M],[k A A L,k D S I,k D S J,k J M G,k J M M,k J L T]), ([N A B D,P K M R,N G I O,P E G I,P D E G,P L O R,N G K M,P K M O,P J M O,P F G I,P A G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k A B B,k B S J,k B S L,k B S M,k A A J,k B Q K,k E B Q,k E D I,k E D L,k E E Q,k F E I,k B Q J,k B G B,k J D G,k B T I,k B F R,k B A I,k F B L,k F D R,k F D T,k F E A,k F S G,k G O D,k G F R,k B A G,k D L R,k E T E,k F I J,k B A T,k G T M,k G T S,k G T T,k I A A,k I A D,k I A J,k I R R,k D B S,k D S A,k B T A,k D K L,k F T A,k F T M,k J J L,k B F M,k E L K,k K D F,k G L F,k J E O,k J G R,k B T O,k E L L,k E Q A,k G M E,k K D D,k K D E,k E K O]),
  ([P F L S,P L S T,N E L O,N F L O,N G K M,P F G I,P E G I,P A B D,P D F L],[k A A I,k A A K,k A A L,k A A M,k A A Q,k A M B,k E D L,k E E Q,k A M A,k I M D,k J D G,k E I S,k D D T,k G F D,k G F I,k D G K,k D I K,k I K K,k I L M,k F D J,k A J Q]), ([N B D L,N G K M,N E L O,P L O R,N E G J,P F G I,P E G I],[k A A I,k A A K,k A A L,k A A M,k A A Q,k D D T,k A A J,k E D L,k E E Q,k J D G,k G F D,k G F I,k G O D,k B T I,k D G K,k D I K,k F I J,k G T M,k I L M,k I K K,k I R R,k E O T,k D F R,k F T B])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P F I O,N F L S,P G J M,P K M R,N G I O],[k A A K,k A A L,k A A M,k K A S,k A A J,k E D I,k J A E,k J A D,k J E A,k J M G,k E F B]), ([N J M R,N K Q S,P I O Q,P K M R,N I L T,N E L O,N J K M,P E F J],[k A A L,k A A M,k K A S,k E E Q,k E F B,k B O B,k J M G,k I L R,k J L T,k E B K,k J M M]),
  ([P L S T,P B D L,P D E G,P K M R,N E L O,N J K M,P F G I,N G K M,N D L O,P A B D,N G I O,N F L O,P E G I],[k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k E I S,k A A J,k B Q K,k D L F,k D S Q,k E D I,k E D L,k E E Q,k B R M,k I F T,k B Q J,k B G B,k B J F,k G T M,k I A J,k I R R,k J D G,k E I R,k B F R,k G T O,k D G K,k D Q R,k J Q B,k B A I,k E G T,k E L S,k F D R,k F E A,k G O D,k A S F,k E J Q,k B F M,k B A G,k D F F,k K D I,k D A O,k A M O,k I G F,k K D K,k I G I,k G R Q,k E G A,k D E Q,k I A D,k D L R,k E T L,k B T E,k B T G,k K D L,k J E O,k J F L,k J G R,k E D A,k A O K,k I O F,k I B S]), ([P J M R,P B D L,P D E G,P E G I,N I Q R,P G J M,P I J M],[k A A G,k A A I,k A A L,k A A M,k A A Q,k J E E,k E E Q,k I B Q,k J D G,k E T F,k F D R,k J G R]),
  ([N J K M,P L O R,N E L O,P E G I,N E G J],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k A R K,k K B A,k K D B,k D D T,k A A J,k B Q S,k D L F,k E D L,k E D S,k E E Q,k E F R,k D E E,k E D I,k B G B,k B K T,k B L B,k B O B,k J D G,k B G A,k D D J,k D T G,k E D B,k B J G,k F D R,k F D T,k G O D,k B F S,k B A I,k J J K,k F I J,k K D G,k K D J,k B A G,k I R R,k E G T,k E I K,k D F F,k G T M,k G T O,k G T R,k I A J,k K D M,k A M O,k D G K,k A S F,k D F D,k J K T,k J M K,k E J Q,k B F M,k D R D,k D R M,k K D O,k D S J,k E B K,k E F B,k A T F,k I J M,k J F B,k J I S,k J M G,k B T E,k E I M,k B M S,k E T L,k D L R,k I K F,k I A D,k K B Q,k D E Q,k D R E,k E G A,k E G F,k G R M,k J A D]), ([N L S T,P I M O,N I L Q,N K M O,P Q S T,P L O T],[k B R K,k B R I,k B R L,k E F M,k J I R]),
  ([P F G K,P A B D,P I M O,P G K M,P M O Q,P D F L,P F I O,P I O Q,N F G J,N F L S,P K R S,N D L M],[k A A I,k A A L,k A A M,k A A Q,k A A R,k I T T,k G R E,k E E Q,k D A R,k D E Q,k J D G,k E M J,k E G E,k E G T,k I S S,k D F G,k G O R]), ([P A B D,N E F G,P J K M,P D F L,P Q S T,P F I O,N I L Q,N G I O,P I M O,N G I K,N F G J,N F L S,N D L M,N D G J,P L S T,P B D L],[k A A A,k A A I,k A A K,k A A M,k A A Q,k A A R,k K A S,k D L M,k D B K,k D L O,k E I S,k B L G,k J G F,k A A J,k E D I,k B I R,k J D F,k E F K,k J A E,k E Q J,k E G T,k J D T,k A G F,k E E S,k D F K,k K D S,k B A E,k D L S,k D M J,k J F A,k J I Q,k I G D,k B F G,k G O S,k I S S]),
  ([N E F G,P F I O,P Q S T,P I M O,N I L Q,P E J M,P D F L,P L M O,P J K M,P E G I,N G I O,N G I K,N F G J,N F L S,P L S T,P B D L,N D L O],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A Q,k K A S,k A Q F,k D K G,k A O G,k B A B,k J G F,k A A J,k E D I,k G T I,k G R J,k E F K,k J A E,k D M G,k K D T,k J D T,k B S L,k J T F,k D M T,k A T K,k G R F,k D S M,k B S S,k J I M,k E R O,k B F G,k G O Q,k I S S]), ([P F I O,N F L S,P D E I,P L S T,P B D L,N E L O,N A D E,P Q S T,P I M O,N I L Q,P E J M,P D F L,P L M O,P J K M,P E G I,N G I K,N F G J,N G I O,N D L O],[k A A I,k A A K,k A A Q,k A A R,k K A S,k B A M,k A O G,k G T R,k K E A,k B L G,k A A J,k G R J,k A Q M,k G T G,k J D F,k J A E,k A R D,k B S J,k D A G,k J D T,k E G T,k E I S,k I J T,k D F E,k I G A,k B E E,k J E T,k E B M]),
  ([N J K R,N F J K,P M O Q,P E F G,P D E L,P Q S T,P A D L,N M Q S,P G J R,N I L Q,P I J R,P F J M,N B D G,N M O R],[k K A S,k B E E,k D J B,k D K R,k I T G,k E B M,k G G B,k A L A,k J F G,k J I M,k E Q B,k I D F,k I D R,k E A B]), ([P E F J,P E F G,P F J M,N B D G,N M O R,P M O Q,P B D L,P D E L,N I L Q,N I L S,N A D E,P Q S T,P A D L,N M Q S,P G J R,P I J R,N D L M,N E L O],[k A A A,k A A B,k A A K,k A A L,k A A M,k A A Q,k K A S,k F M D,k G Q S,k E E Q,k D L E,k J M D,k A D K,k B S J,k D A I,k I L Q,k E F J,k D A T,k K E D,k E I Q,k A L L,k J E K,k J G Q,k J J M,k A O K,k E B S,k I D K,k I D R,k I O S,k D J I,k G G B,k I D E,k B T R,k G A F]),
  ([P E F G,N B D G,P E J M,P M O Q,P E G I,P A D L,P Q S T,N I L Q,N M O R,N G I O,N D L M,N D L O,P F J M,P B D L,P D E L,N I L S,N A D E,N M Q S,P I J R,N E L O],[k A A A,k A A I,k A A L,k A A M,k A A Q,k K A S,k B R O,k B Q B,k E E Q,k B Q I,k E D R,k E E K,k I A J,k I M D,k J D G,k E F Q,k B K E,k A G F,k B T A,k D F E,k D A K,k J G J,k K E E,k A J O,k G R A,k D F L,k D A G,k A F L,k F B L,k G Q Q,k D T L,k I Q K,k E A B,k J I S,k D E T,k D G A,k E I M,k A L L,k I D R,k I D K,k G F T,k D O I]), ([P J K R,N D L Q,N M O R,P E G I,P J K M,N E F G,N B D G,P D E G],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A Q,k I B Q,k J G F,k E E Q,k B I S,k J E K,k E F K,k J D G,k I D R,k J D Q,k B G K,k E L S,k G O D,k A G K,k D L E,k D S F,k J E I,k A G J,k G G A,k F I L,k I S R,k I J E,k B T K,k D A L,k E J Q,k A K L,k A I M,k I D E,k D I D]),
  ([N D L Q,N E F G,N M O R,P D E G,N M Q S,N O Q S,N D L O,N F G J,P A B D,P J K M,N F I M,P E G I],[k A A A,k A A I,k A A L,k A A M,k A A Q,k A A R,k K A S,k D L O,k E A O,k G T L,k I B Q,k J G F,k E E R,k B I R,k B G I,k E F K,k I A J,k J D G,k D M A,k I D S,k J D Q,k E G T,k B A G,k D S F,k A G F,k K E G,k D F K,k E E S,k G O S,k E G A,k D E Q,k G Q M,k D L S,k J F I,k I B R,k I D F,k D R B,k I J E,k I D R,k D G S,k G G A]), ([P A B D,N F I O,N F G J,N G I O,N D L O,P B D L,P D E G,P J K M,P E G I,N E L O,P L S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k A B L,k E I S,k B K I,k B G I,k J G F,k A F I,k A A J,k B Q K,k E A R,k E D L,k E E Q,k B R M,k A B K,k I F T,k E F K,k B Q E,k B J I,k I A J,k J D G,k E I R,k E F Q,k B G Q,k E G T,k E L S,k F D Q,k F D R,k F E A,k I F E,k D F E,k J G D,k J G J,k B F Q,k A O G,k B J L,k G R A,k J D I,k B D L,k B M G,k J K B,k J K D,k E F S,k D S F,k E B G,k J L R,k K E F,k D L T,k K E I,k B A G,k A O K,k A O M,k J G Q,k J I S,k E E S,k D K M,k J I Q,k E G A,k B G D,k D E Q,k D L S,k G R E])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P D L Q,P G J R,N I L Q,N E J K,P E G I,P B D L,P Q S T],[k A A A,k A A G,k K A S,k E T G,k E T F,k J G Q,k A T K,k I O M,k D S M,k B F Q,k J I M]), ([N J K R,N D L Q,P M O Q,P E J M,P D E G,N M O R,P D F I,P F G I,N G I Q,P G J R,N M Q S,N A B D,N D L O,N E J K,N E F J],[k A A I,k A A L,k A A Q,k K A S,k A T K,k D K J,k D M T,k B Q B,k D R T,k D S M,k E F O,k I A F,k J D G,k J F D,k J F G,k B S S,k F I D,k I B R,k E R M,k D R B,k G O L,k I S M]),
  ([N E F G,N A B D,P M O Q,P E J M,P D E G,P D F I,N M Q S,N D L O,N E J K,N E F J,P E G I,P B D L,N F G J],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A Q D,k D L Q,k D L K,k A B B,k B S L,k A A J,k B Q B,k D R T,k B T I,k E F O,k I A L,k J D G,k B T B,k E T T,k F A A,k F A B,k A F M,k J G D,k K E K,k A O G,k I B Q,k G R A,k J D I,k J K D,k K E L,k J E D,k J E K,k E S T,k F A R,k F A F,k I S M,k A Q L,k G O L,k D O I,k E R M,k I B O,k B S T]), ([N F I O,P B D L,P D E G,P E G I,N G I O,N D L O,N F G J,P J K M,N E L O,P L S T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k K E J,k B K I,k B G I,k J G F,k A A J,k B Q K,k D S Q,k E B Q,k E E Q,k A B B,k B S J,k B S L,k B S M,k E F K,k B Q E,k B Q J,k I A J,k I A L,k J D G,k G T K,k G T S,k G R Q,k G S I,k E F Q,k B T A,k B T B,k F D Q,k F D R,k F D T,k F E A,k B T F,k D S A,k E S M,k J G D,k J G J,k A O G,k G R A,k J D I,k J D O,k E S R,k J K B,k J K D,k E F S,k D S F,k E B G,k J L R,k G Q L,k K E M,k E T L,k D D D,k D T L,k I Q K,k J I S,k D B M,k D M T,k E T G,k A E K,k J F M,k J G Q,k I B Q,k F T A,k D S R,k I S F,k E L L,k I F B,k D O I,k G M I,k G A B]),
  ([P B D L,N G I O,P D E I,N E L O,P J K M,P E G I,P D E G,P L O R],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k B K I,k J G B,k J G F,k A A J,k E D I,k E E Q,k F D L,k E F K,k E T E,k J D G,k E L S,k F D Q,k F D R,k F D T,k G O D,k J G D,k J G J,k F I J,k A O G,k I R R,k I R T,k G R A,k J D I,k J K B,k J K D,k E F S,k D S F,k E F A,k B R G,k K D R,k K E O,k B A M,k K E B,k B A Q,k A M B,k E M L,k A M A,k D A S,k E I S,k I D I,k B S J,k J T F,k F B L,k K E K,k D L Q]), ([N D L O,N M O R,P D E G,P A B D,N F G J,P J K M,P E G I,N G I O,N E L O,P D F I,N J K R,N B D L],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A M,k A A Q,k K A S,k B K I,k E F D,k J G F,k B R Q,k E E Q,k G F M,k A O G,k E F K,k G J S,k I A L,k J D G,k G R A,k A J K,k D A F,k E L S,k F D R,k F D T,k F E A,k G F D,k G O K,k E D F,k E D G,k D K F,k J G J,k A I J,k A G L,k J K B,k D K E,k D G S,k D F I,k E F S,k G A G,k G A R,k G R B,k J I M,k J L R,k D A M,k E Q B,k I Q D,k I D E,k G L I,k D I D]),
  ([N E F J,P E F G,N G I O,N J K R],[k A A I,k A A K,k A A L,k A A M,k A A Q,k D M T,k D D Q,k E E Q,k I Q S,k J D G,k F B L]), ([N M O R,N J K R,P D E I,N G I O,N E L O,P A B E,P E F L,P L O R,P D E G,P J K M,P E G I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k B O G,k K E Q,k B K I,k E F D,k J G F,k A B B,k D E M,k A A J,k E E Q,k E F B,k A T S,k I L T,k E F K,k A J R,k J D G,k I Q O,k I Q Q,k A F Q,k A R R,k F D R,k D E R,k A R Q,k J G J,k K E R,k E B G,k E O T,k F T B,k F T E,k F T Q,k D F R,k K E S,k I K B,k D D I,k D J B,k A E S,k G G S,k F T O,k F F A,k D T M,k B M L]),
  ([P M O R,P D E G,P E G I],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A J,k E E Q,k J D G,k F D Q,k F D T,k J G D,k J K D,k F L I,k J D I,k G R A]), ([N B D L,N G I O,N J K R,P E F L,P E G I,N E G J,P B F G],[k A A I,k A A K,k A A L,k A A M,k A A Q,k A R K,k D D T,k A A J,k E E Q,k D E E,k K F A,k J D G,k F D S,k G F D,k G F I,k G M S,k B T I,k D T M,k B L S,k F F J,k K B D,k K E T]),
  ([P J K M,P B D L,N J K R,P E F G,N G I R,P E F J,P E G I,P D E G,N F J K],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K F A,k D D I,k B K I,k J G F,k A F I,k E B B,k B R Q,k E F D,k E F K,k J D G,k E T A,k F D R,k F D T,k F E A,k G R A,k G R J,k J G J,k E D F,k E D G,k E B G,k J K B,k G A T,k G Q S,k E F S,k B S J,k J L R,k E G T,k D F E,k B F Q,k K E D]), ([P A B D,N J K M,P E G I,N E G J,P E F J,N K Q S,P I O Q,P K M R,P B D L,P J R S,N G I R],[k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k A F I,k D D T,k E E B,k E E Q,k F E D,k E I K,k J D G,k B G I,k I A J,k E G T,k F D R,k F E A,k D F D,k D F E,k B F Q,k J I M,k E I M,k I D D,k K D L,k K D Q,k J E G]),
  ([N G I O,N F J K,N E G J,P E F J,P E G I,N J K R],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k A Q A,k A Q B,k B E E,k D J B,k D D T,k A A J,k E B B,k B Q K,k E D I,k E D L,k B A B,k E B M,k A I T,k J D G,k B Q J,k B G B,k B B M,k A R R,k F D T,k E B D,k E A S,k A Q G,k J J L,k F E G,k K F B,k A F G,k K F D,k E A T,k K F E,k B S J,k F B L,k D T G,k J G O,k F A G,k K D B]), ([P F G I,P D L O,P E F G,P B F G],[k A A I,k A A K,k A A L,k A A M,k A A Q,k E E B,k E E Q,k J D G,k F B L,k G F I,k B S J,k E I K]),
  ([N F J K,N J K R,N E G J,P E F J,P E G I],[k A A D,k A A I,k A A K,k A A L,k A A M,k K A S,k B E E,k D J B,k E B F,k A Q A,k A Q B,k K F F,k D D T,k E D S,k E E B,k E B M,k A I T,k F E D,k F E E,k G T L,k F D M,k B M R,k K F G,k D T F,k D T I,k D T O,k J J G,k F E F,k F L K,k J L I]), ([N J K R,P E F J,P E G I,N E G J],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k A Q A,k A R K,k K F I,k D D T,k A A J,k E D L,k E D S,k E E B,k E E Q,k E E S,k D E E,k F D F,k F M B,k I J A,k K F A,k F D M,k I L J,k I L Q,k J D G,k B S J,k A K F,k E F D,k A K I,k A T T,k F D R,k F F G,k F F J,k A K O,k E F S,k D J T,k E I K,k F F L,k G F D,k J I Q,k B T I,k D G I,k B G E,k D T I,k E K B,k J D S,k B G D,k G F I,k A I Q,k E F B,k D I L,k D G O,k J M F,k E D B,k F E Q,k B J I,k E F K,k I K A,k F F F])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P E F J,N E G J,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k A R K,k K F J,k J G E,k D D T,k A A J,k B Q K,k E E Q,k D E E,k J G L,k J I D,k K F A,k B Q A,k J D G,k F E D,k J E K,k E F J,k A R R,k E L S,k F D R,k G M S,k F E L,k J G Q,k F F J,k B J T,k F F K,k I L Q,k K D Q,k B I S,k J D K,k K E Q,k E F K,k G F D,k F E M,k J D R,k A I O,k D S F,k E B G,k D I D,k A R I,k G G R,k I M T,k B T R,k D J I,k G A F,k G B B,k I D E,k F T M,k E Q A]), ([N F G I,N G I O,N B E G,N E F J],[k A A L,k A A M,k D I G,k E E Q,k A I A,k I Q S,k D G A]),
  ([P J K R,N B D G,P E G I,N B E G,N E G J],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k B T I,k K F K,k J G L,k D D T,k A A J,k E E Q,k J I D,k D D Q,k K F A,k J D G,k F E D,k J E K,k F D R,k G M S,k G O D,k K F L,k J G Q,k F F J,k F I J,k F B L,k F I L,k K D Q,k I R R,k J D K,k K E G,k D F R,k E F K,k E Q A,k F E M,k F T B,k A I O,k I M J,k D I D]), ([P J K M,N E F G,P D E G,P E J K,P A B E,P F I L,N B D L,P E G I],[k A A A,k A A E,k A A I,k A A L,k A A M,k A A Q,k K F A,k J G F,k E E Q,k E F D,k E F K,k J D G,k G O D,k A F Q,k F I F,k I J I,k I Q O,k I Q Q,k D F R,k D E R,k E J I,k F T B,k I J F,k E O Q,k F I A,k G R A,k E D F]),
  ([P L O R,N J K M,P E G I,N E G J],[k A A I,k A A K,k A R K,k K D Q,k A A J,k D E E,k A S T,k F F J,k G S J,k A K J]), ([P F I K,P B E I,P D F L,P A B E,P K M O,P I K M],[k A A I,k A A M,k F G S,k I S A,k E E B,k F R E,k E M K]),
  ([P A D L,N E F G,P F I L,P A B E,P G J R,P D F L,P K M O,P D E I,N I L Q,P K R S,N G I K,P D L Q,P M R S,P D L O],[k A A I,k A A L,k A A M,k E E B,k E O R,k E F S,k J M G,k E Q B,k E D B,k J I Q,k F E Q,k D G O,k K F R,k D M J,k I T D,k E J I,k D F R]), ([N E F L,N B E I,P D E I,P K M O,N I L Q,P K R S,N G I K,P D F L,P M R S,N L O R],[k A A I,k A A L,k A A M,k D O F,k B Q R,k E E B,k D O G,k F I G,k E F S,k J M G,k F I M,k E D B,k J I Q,k F E Q,k D G O]),
  ([N E F G,N B D L,P E G I,N E G J],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k A R K,k D L K,k D D M,k D D T,k E D S,k E E B,k E E Q,k G F M,k D E E,k F D M,k J D G,k A R R,k B A I,k F D R,k G E S,k G F D,k G O D,k A R Q,k F E K,k B A G,k A I J,k B T I,k D G I,k D G J,k K F M,k D G S,k E E S,k K F O,k B O E,k K F Q,k B Q Q,k D F O,k J E G,k D F Q,k E F B,k K F S,k F T E,k K F T,k F D G,k F T B,k I R R,k D F R]), ([N B D L,N E G J,P E G I],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K F K,k K G A,k D D T,k E D S,k E E B,k E E Q,k D D Q,k K F A,k B K J,k F D M,k J D G,k E F D,k F B L,k G E S,k G F D,k D T G,k D T I,k K F L,k K F M,k F E D,k F E E,k G T L,k E E S,k J I F,k B M R,k J J I,k D T O,k F L K,k F E F,k J L I,k D K D,k K A T,k B O B,k E E M,k B K M,k J L J,k F E B,k D T L]),
  ([N J K M,N F G I,P E G I,N E G J],[k A A A,k A A I,k A A K,k A A L,k A A M,k K A S,k K F K,k K F Q,k K G B,k D D T,k E D S,k E E B,k E E Q,k D M R,k J G L,k F D M,k I Q S,k E E S,k D T I,k F E D,k G T L,k J J I,k E T B]), ([N F G I,N E G J,P E G I],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A O S,k A R K,k K F K,k K G B,k K G D,k D L K,k D T J,k D D T,k A A J,k E E B,k E E Q,k D E E,k D D Q,k J G F,k A R R,k F D Q,k K F A,k E F K,k A Q G,k F E K,k J G D,k B R Q,k E T A,k G Q R,k G R A,k E A Q,k I Q K,k B M I,k D B M,k D M T,k F E D,k A E Q,k J E F,k E Q O,k K E Q]),
  ([P L O R,P J K M,P B D L,P D E I,P E G I,P D E G],[k A A K,k A F G,k A A J,k E T E,k F A G,k G T L,k K E Q]), ([P L Q S,N D L O,P B D L,N E L O,P J K M,P E G I,P D E I,P D E G,P D E F],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A M,k A A Q,k G T L,k K F A,k K G F,k B K I,k J G B,k J G F,k F E I,k E F D,k B Q R,k D B J,k D R K,k E D E,k J G L,k F D L,k E F K,k K F K,k A O G,k F E R,k F D T,k G O D,k K E S,k G R A,k J G J,k A D S,k F I F,k E D F,k D S F,k I Q O,k J K B,k D B K,k E F S,k B R L,k E R E,k B R K,k D O G,k K E O,k E Q K,k K E A]),
  ([N D L O,N E L O,P J K M,P E G I,N E F G,P B D L,P F I L,P D E I,P D E G,P D E F],[k A A A,k A A E,k A A I,k A A M,k A A Q,k A A R,k K A S,k K F A,k K G F,k K G G,k B K I,k J G F,k E F D,k E D E,k I E O,k I E S,k J G L,k J G M,k E D J,k E F K,k A O G,k F D R,k G O D,k E E S,k E F B,k G R A,k F I F,k J I Q,k J I S,k E D F,k I Q O,k A S Q,k B G D,k D L Q,k D L S,k B F Q,k G R E,k J I M,k D E Q,k D S M,k A T J,k J T F,k E G A,k E G E,k D K M,k I S S]), ([P D L O,P J K M,P L M O,P E G I,N I L Q,P B D L,P G J R,P Q S T],[k A A I,k A A M,k E E B,k A O J,k E I K,k K E K,k J T F])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P J K M,N E F G,P E G I,P B D L,P F I L,P D E I,P D E G,P D E F],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K F A,k K G F,k J G F,k A F I,k E F D,k E D E,k E F K,k F D R,k F D T,k G O D,k E T A,k F I F,k G R A,k I Q O,k E D F,k D L Q,k J K B,k E F S,k K G J,k K G I,k A K O,k A K Q]), ([P F L O,N D L O,P D F L],[k A L R,k A L S]),
  ([P D E J,P I O Q,N I L S,N J M R,N I L T,P K M R,P J M O,N D L O],[k A A A,k A A G,k A A L,k A A M,k G T T,k B L F,k E E Q,k K D F,k J K A,k G T S,k J J L,k D S A]), ([N D L O,N E G J,P E G I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k A R K,k K F K,k K G B,k K G E,k J G E,k D D T,k B Q K,k E D L,k E D S,k E E Q,k D E E,k D D Q,k G T L,k K F A,k B Q A,k J D G,k G T Q,k B G I,k E D I,k E F D,k E F J,k A R R,k B A I,k E L S,k F B L,k F D S,k F D T,k F E A,k G O D,k A O G,k F E L,k B A G,k K G L,k G R A,k K G K,k I R R,k B O B,k K F Q,k D L O,k B J S,k B L S,k I E M,k J E G,k A S K,k E F B,k D A Q,k A K O,k K B T,k B F S,k D R G,k D L R,k J M G,k K G M,k I A D,k B S L,k D E Q,k E G A,k E G F,k D K O,k J A D]),
  ([N F G J,P K M O,N A B D,N G I K,N O Q S,N I L Q,N L Q S,N G L O,N L O R,N E F G],[k A A A,k A A B,k A A D,k A A I,k A A K,k K A S,k D B K,k D L O,k D L Q,k J G I,k B A B,k J G L,k B S L,k J E G,k E E S,k E F B,k J I Q,k J M F,k B G E,k E D B,k B F Q,k J I M,k D S M,k I E I,k E S Q,k B T B,k F R B,k A L F,k D M J,k A L G,k F G S]), ([N E G J,P E G I],[k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k A R K,k K F K,k K G B,k K G E,k K G O,k D D T,k A A J,k E D S,k E E B,k E E Q,k D E E,k D D Q,k E T E,k F D M,k A O J,k E I K,k E T B,k J D G,k E A J,k E F S,k A R R,k F B L,k F D R,k G O D,k E T G,k F E K,k K G K,k B O E,k K G Q,k F G J,k I R R,k B S R,k E R Q]),
  ([P F G J,P E F L],[k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k E E B,k E E Q,k F M A,k I R R,k D D M,k F D G]), ([P F G I,P M O Q,P E L M,P D F G,P E F G],[k A A A,k A A I,k A A L,k A A M,k A A Q,k E E Q,k J D G,k F F S,k G M T,k J G D,k F F F]),
  ([P D E L,P L Q S,P E L O],[k A A I,k A A L,k A A M,k E E B,k A T T,k F F G,k F F L,k E F S]), ([N F G I,N G I K,P E L O,N I L Q,N L O R],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A R,k K A S,k D I F,k D T I,k D T K,k J G L,k B Q R,k E E B,k A M J,k E E S,k J I Q,k K I A,k G E A,k D T T,k E A A,k F K I,k F K M,k E F S]),
  ([N K M O,P F G K,P E F G,P F G I,P D F G],[k A A L,k A A M,k E D L,k E F K,k B J I,k K G T,k I K A]), ([N G I K,N L O R,P E G J,N I L Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k J G I,k E D E,k J G L,k E E B,k E E Q,k F A E,k I I R,k E E S,k I M D,k K G S,k K I B,k A Q D,k B A B,k A Q F,k A I F,k A F D,k D E Q,k D E R,k G M T,k A K Q,k E M B,k K I A,k A K O,k J I Q,k K F G,k B G E,k B T O,k D I I,k D I J,k B G D,k J D S,k I O K,k D I L,k E F B,k K I D,k J M F,k E D B,k F E Q,k F G S,k F R D,k D I R]),
  ([N L O R,N I L Q,P E G I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K G R,k B K D,k J G I,k E E E,k E D S,k E E B,k E E Q,k F E I,k I I R,k K I E,k B K B,k I M D,k I M I,k B S K,k K G S,k I A G,k G O A,k A Q D,k B A B,k E I K,k E M B,k K I A,k A Q F,k G F L,k F L R,k D J J,k D I E,k J G M,k F Q S,k E F B,k B T Q,k J M F,k G F J,k E A E,k F I S,k G Q F,k I K D,k E F K,k F F M,k F F F,k E F D]), ([N L M O,P E M O],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k E F D,k A A J,k E E Q,k F F M,k J D G,k J G D,k G Q G]),
  ([P M O Q,P G M O,N A D G,N F J K,N D E L,P L Q S,P E G J],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A R,k D E O,k A A J,k E B B,k B A R,k F E I,k G O B,k I I R,k B A A,k I M I,k J D G,k B A S,k D E D,k D B A,k A J S,k K I G,k A M J,k F M O,k F M Q,k F M K,k A F E,k F M E,k E F S,k E B G,k D E Q,k F K M,k B E F,k G M T,k G E B,k D I E,k B T R,k G E A,k F Q S,k I S J,k E M E,k D J I,k I B G,k G A K]), ([P L Q S,N D E L,P E G I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K G R,k B K D,k J G E,k D E L,k D E M,k A A J,k E B Q,k E E Q,k G O B,k I I R,k B K B,k B E O,k I M I,k J D G,k A J S,k K G S,k G O A,k G E D,k K I G,k A M J,k F J F,k A F E,k F M T,k K I E,k D E Q,k E Q O,k F K K,k F M G,k G M T,k F T R,k B E T,k D I E,k G E A,k B B A,k I R B,k E A B,k K I I,k E F K,k F M J,k I R E,k D J A,k B T T,k F R L])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N I L Q,N L Q S,P I K R],[k A A A,k A A G,k K A S,k J I Q,k B R J,k E E S,k J G Q]), ([P K M O,N B F K,N F G L,N D E G,P B F G,P D E Q,P I K M,P E I K,N B J K],[k A A A,k A A G,k A A I,k A A K,k J G F,k D E B,k A A J,k D K A,k I Q B,k J G O,k E M D,k F M M,k F Q S,k I R E,k B T T]),
  ([N D E L,P E G I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K G R,k K I J,k B K D,k J G E,k D E L,k G E F,k A A J,k B Q K,k E B Q,k E E Q,k G O B,k F A E,k F E I,k F M I,k I I R,k I J D,k B K B,k B E O,k I M I,k J D G,k A F F,k E F I,k A J S,k K G S,k A K K,k G O A,k G E D,k K I G,k A M J,k G E E,k D F D,k A F E,k D E F,k F M T,k D J L,k D J M,k D E Q,k K I K,k A L B,k G M T,k I B F,k D I E,k G E A,k K I L,k B O E,k B Q E,k E F K,k E F Q,k F I F,k F K G,k F M K,k D T S,k I Q L,k E B G,k I Q E,k B E F,k E M E,k G E B,k F Q S,k B T R]), ([P E G I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K G R,k K I M,k B K D,k A A J,k E E B,k E E Q,k F E I,k F M I,k I I R,k B K B,k I M D,k I M I,k J D G,k B S K,k K G S,k A K Q,k E M B,k F F G,k F F J,k K I A,k K I G,k A Q D,k B A B,k A K O,k E F S,k E A J,k J G L,k K I F,k A Q F,k E I K,k E E S,k F L S,k D I E,k D T D,k F Q S,k J G M,k B T Q,k E F B,k G F J,k G L O,k J M F,k E J E,k E A E,k I G Q,k J I J,k D T I,k F I S,k I K D,k E F K,k F F F]),
  ([N I K R,P L M O,N A D E,P Q S T,P I M Q,P B F I,N M O R,P M O Q,P I K M],[k A A D,k A A E,k A A R,k K A S,k K I O,k B L D,k B K S,k D O O,k D O R,k D Q D,k G O G,k G R G,k F J L,k F I F,k E T A,k E A O,k G F J,k B B Q,k G L Q,k B B O,k D D G,k D M J,k E A S,k F S F,k F D D,k E J E,k D A G,k I I A,k I I G,k I O B,k J J A,k E B M]), ([P G I K,N M O R,P M O Q,P I K M,P I K R],[k A A A,k A A R,k K A S,k B F T,k F J A,k F J L,k E E S,k J I A]),
  ([P E F J,N E F K,N A D G,N B D G,N J M R,P M O Q,P G J M,P D E J,N M O R,N G I M],[k K I O,k I J J,k E B G,k F F E,k F K F,k D I A,k G D S,k F R K,k B T F]), ([N G I M,N M O R,P I L Q,P M O Q,P G J M,P M R S,N A B F,P F K M,P J K M,N F G I],[k A A I,k A A K,k A A L,k A A R,k K I O,k B F M,k D L L,k D T L,k I Q K,k B L Q,k D T J,k I J K,k I J L,k B T R,k B O T,k A M J,k B G M,k E O A,k E S D,k F J F,k D E G,k A M I,k E F I,k F K A,k J K G,k K I S,k D B M,k D O D,k F Q R,k G I E,k E I E,k G L S,k G G F,k E J E,k I I E]),
  ([N E F J,N G L M,P J K M,P G L Q,P E F G,N J K R],[k A A K,k D M T,k D D Q,k I Q L,k F B O]), ([P L M O,N F I J,P J K M,P M O Q,P M R S,P I L Q,P G J M,N A B F,P F K M,N F G I,P I K M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A R,k K A S,k K I O,k B Q O,k B T Q,k D K K,k D L K,k B L Q,k D T J,k A A J,k A K B,k D B R,k B L K,k B O T,k A M J,k B G M,k E O A,k F J F,k F J G,k F E O,k A L B,k F K G,k B G L,k A D L,k E F I,k J M S,k F I F,k K I Q,k K I T,k K I R,k F J L,k F J O,k E A O,k J I A,k B M L,k B B Q,k G L Q,k E E S,k K J A,k D Q G,k J J B,k A Q O,k I I M,k J O D,k F D B,k E B F,k B S J,k J L F,k E J E,k I G T]),
  ([P B F G,P I L Q,P J K M,P M O Q,P M R S,N A B F,P G J M,P F K M,P I K M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k B L Q,k A A J,k E B Q,k E E Q,k F A M,k D B R,k D G F,k D O L,k D O S,k B O T,k B A B,k A M J,k B G M,k F A J,k F J F,k I E A,k B T Q,k K J B,k E F I,k J D J,k J G D,k F K A,k A M Q,k F J B,k J K I,k E F F,k E Q E,k E T J,k F K S,k G B K,k G B L,k G I J,k G I L,k E A J,k I R G,k D A B,k F K K,k B T R,k G B J,k I L B,k G K T,k D O E,k E B L,k G D T,k B T F,k F R S,k G B F,k D I B,k I M S]), ([N L M O,P F M O],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A R,k K I O,k E F D,k A A J,k E E Q,k D O S,k F I O,k J G D,k G Q J]),
  ([P I L Q,P M O Q,N A B F,P J K M,P M R S,P G J M,P F K M,P I K M],[k A A B,k A A D,k A A I,k A A L,k A A M,k A A Q,k A A R,k K I O,k K J D,k E E Q,k D O S,k A D D,k B T O,k E S D,k D A B,k I Q O,k I S D,k K J E,k F I F,k G E L,k G O I,k A B F,k B T A]), ([P F G I,P D F G,N M O R,P A B D,N I L Q,N A B F,P M O Q,N F I J,P L M O,N F L M,P I K M,P B F G],[k A A A,k A A I,k A A R,k K I O,k F F R,k J G K,k B K E,k A O R,k D O S,k D O R,k E E J,k J G J,k D B L,k E G T,k G F I,k K I K,k D S F,k A B O,k E I J,k E I M,k G R D,k A R T,k I J L,k D R B,k B T K,k I D R,k G G A]),
  ([N G I M,P B G I,P M O Q,N M O R,P A B D,N I L Q,N E F J,N A B F,P J K M,N F G I],[k A A A,k A A G,k A A L,k A A R,k B A K,k D L L,k D T K,k I Q K,k B K I,k E A B,k A J G,k E G T,k B T R,k D B M,k D G A,k D M T,k J G J,k J G Q,k D O B,k F B I,k G G B,k F K O,k I D R,k E F S,k E I L,k E Q A,k I I J,k G E T,k F T K,k E J E,k I S J,k G M A,k D O I,k G A D]), ([P G M O,P K R S,N I M O,P D G M,P B G I,P I K M,P A B D,P M O Q,P B G M,P D G O],[k A A L,k K I O,k F K O,k G M A,k A M S,k E F S,k E I T,k E J E,k G I K,k I I D,k D O R,k J J B])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P B G I,N M O R,P L M O,P M O Q,N E F J,P I K M,P A B D,P J K M,P M R S,N I L Q,N A B F],[k A A A,k A A D,k A A I,k A A K,k A A Q,k A A R,k K A S,k K I O,k A B D,k A B F,k D D Q,k D G F,k D O S,k A J G,k G E L,k F B G,k F I F,k I Q O,k I Q Q,k B T O,k D A R,k K J G,k D L K,k K J I,k A J I,k A M L,k F B F,k J I A,k D M T,k E E S,k K E S,k I Q L,k A M M,k A Q J,k K J J,k A Q I,k E A B,k G Q Q,k E I J,k E O Q,k G E T,k F T D,k B T E]), ([N G M O,P E F G,N E F J,P L M O,P M O Q,N F L M,N M O R],[k A A D,k A A K,k K I O,k B J J,k D R B,k E A B,k D D Q,k D G F,k B J L,k B B A,k G Q Q,k A S I,k E O Q,k E T A,k F T D,k G E T,k B T E]),
  ([N F J K,N M O R,P M O Q,P F J M,N B G I,N E F J,N A B F],[k A A A,k A A R,k D M T,k B T R,k J I A,k G I E,k F J L]), ([N M O R,P A B D,N I L Q,P J K M,P L M O,N E F J,P M O Q,N A B F,P I K M,P M R S],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A Q,k A A R,k K A S,k K I O,k K J K,k B K E,k D D Q,k D G F,k D O S,k D A B,k J G J,k A M J,k E G T,k A D B,k A D D,k D O B,k F K G,k E Q R,k A F K,k K J M,k B A B,k A L B,k I Q L,k B T Q,k F I F,k A F A,k A I R,k A E T,k D L K,k I Q K,k A D I,k A Q J,k K J L,k A M L,k F J L,k E L G,k A Q I,k E L E,k I D R,k E A O,k J I A,k G I R,k G I S,k A G I,k E E S,k A D F,k D A F,k J S K,k A G O,k E I M,k G Q R,k J I Q,k D M J]),
  ([N D G M,P D F G,P J K M,P M O R,N A B F,P F J M,N B D G],[k A A B,k A A I,k A A K,k A A Q,k A A R,k K I O,k G G B,k A A J,k F G J,k A M L,k D O S,k B T R,k B T O,k D Q A,k I Q K,k J K D,k F A K]), ([P F G I,P M O R,N B L M,P B F G],[k A A I,k A A K,k K I O,k G I Q,k A A J,k D O S,k D Q A,k F A K,k J K D]),
  ([P I M O,P B F J,P F J M,P A B D,P M O R,N D L R],[k A A I,k A A K,k A A R,k K I O,k I F F,k A A J,k D O S,k G G F,k J K D,k A M J,k E I F,k A M I]), ([P A B D,N E F J,N A B F,P J K M,P L M O,N I L Q,P M O Q,P I K M,P M R S],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k A B D,k B Q O,k K J O,k B K E,k D D Q,k A A J,k E E Q,k E F R,k D O L,k D O S,k J G J,k E R I,k F B K,k F L I,k F O Q,k J M S,k J M T,k E G T,k D O B,k I Q O,k B T O,k D A R,k K J R,k K J Q,k D L K,k F K R,k G Q Q,k I R F,k B T R,k D M T,k G G M,k J I D,k E I M,k E I Q,k I D Q,k K J S,k D Q G,k D Q A,k A M K,k I D O,k G B O,k J I B,k J O I,k E I S,k F J K,k I G J,k J J R,k G J K,k D O E]),
  ([P M O R,P G I M,N A B D,P J K M,P L M O],[k A A K,k A A Q,k A A R,k A A J,k F B K,k F L I,k G I M,k G R J,k B T A]), ([N F G I,P D G M,P M O Q,N A B D,N E F J,P L M O,N M O R,P J K M,P F G L,N A B F],[k A A D,k A A Q,k B T M,k D D D,k D L K,k A J A,k F S E,k F A S,k E T A,k K J L,k G R J,k E S O,k B T A]),
  ([P G M O,P F G O,P M O Q,N A B D,P J K M,P D G M,P F G M],[k A A Q,k B B F,k E S O,k F G L,k B T A,k B S R,k G Q K,k E R R]), ([N I M O,N A B D,P M O Q,N A B F,P I K M,P J K M,P L M O,N E F J,P M R S],[k A A A,k A A D,k A A I,k A A K,k A A Q,k A A R,k K A S,k K I O,k B S L,k B S O,k D B R,k D O O,k D O S,k D Q A,k F F F,k A M J,k A M L,k F J O,k K K A,k F K G,k B M L,k E A O,k J I A,k D Q G,k D M T,k I Q L,k K K B,k B A J,k B A O,k K K D,k D R B,k A S G,k F S D,k E T A,k G R B,k G R J,k A T K,k B T A,k D S M,k E S G,k G I M,k J J G,k F B J]),
  ([P M O R,N A B D,P J K M,P I M O,P L M O],[k A A I,k A A K,k A A Q,k A A R,k K I O,k A A J,k D O S,k F L B,k J K D,k G Q O,k E S E,k B T A]), ([N B D G,N E F J,N A B D,P J K M,N G I M,N A B F,P L M O,P M O Q],[k A A B,k A A D,k A A I,k A A Q,k K I O,k B T A,k D O S,k G O I,k G R J,k F I F,k E T A,k I Q O,k B T O,k G F I,k D L K,k I Q K,k F Q R,k D B M]),
  ([P E F M,N B L M,P M O Q,P D M O,P A E F,P L Q R,N A B D],[k A A G,k G A E,k G A B,k E L L,k G M I]), ([P F M O,P L Q R,P E F G,P A E F,P M O Q,P B F M,N G L Q],[k A A G,k G M L,k I S J,k E L L,k F S S])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N F G I,N A B D,P M O Q,P L M O,N D G M,N M O R,N G L Q,N G L S,N I L Q,N E F J,N A B F,N G I O,P J K M,N G I M],[k A A A,k A A K,k A A Q,k A A R,k K A S,k D T K,k D L M,k I Q K,k B K I,k B S M,k K E S,k B T R,k D B M,k J G J,k J E I,k J F M,k D K E,k D S R,k A J E,k I F B,k K K J,k D O I,k G A L,k K K I,k F S R,k E L G]), ([N E F J,P L M O,N A B F,N K M O],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k B Q K,k E B Q,k E D L,k E D S,k E E Q,k E F K,k A K B,k D O K,k D O S,k B Q E,k B E R,k B J I,k B L B,k B O E,k A M J,k E F Q,k B I Q,k K J F,k J G J,k K J T,k B S L,k K K E,k B M J,k F E T,k F J L,k K K F,k B M I,k A R S,k D Q D,k K K G,k D S F,k E F A,k D R B,k J I S,k A G G,k E S E,k E S G,k G F Q,k E S O,k E S L,k J K B,k D Q G,k E F S,k J K S,k E T G,k F B A,k E S M,k I S R,k K K K,k G O L,k A O R,k E R M,k A R A,k B S T,k D O I,k I D K]),
  ([P M O R,N A B D,P J K M,P L M O],[k K I O,k K K A,k K K F,k D Q A]), ([N A B D,P L M O,P M O Q,P E F J,N J M O,P J K M],[k A A D,k A A I,k A A K,k A A R,k K I O,k K K M,k B S J,k D B R,k D O S,k E B G,k A M J,k G Q S,k F K G,k E T A,k I J O,k F S D]),
  ([P B D L,P G I Q,P A B D,P K R T,P L M O,P M O Q,P K R S,P G I O,P I K M,P L Q S],[k A A R,k K I O,k E I J,k E I M,k G R G,k I D Q,k D O R,k J J I,k J L B,k F Q M,k J O G,k J L I,k E I S,k I G E]), ([N M O R,N F J K,P L M O,P M O Q,P B F I,P A B D,P I K M,N I L Q,P M R S,P E F J],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A R,k K A S,k K I O,k B Q O,k B R O,k B K E,k A K B,k D G F,k D O O,k D O S,k J G J,k F E O,k A M J,k E B G,k F K G,k I J J,k I J O,k F J L,k F J O,k D R L,k E A O,k J I A,k B M L,k B M Q,k B E E,k E B E,k E B F,k D Q G,k D Q J,k E B M,k J I M,k J J A,k K K Q,k G G L,k E O Q,k F L F,k I I G,k F T D,k E F S,k B T J,k E J E,k F L J,k G L L,k J J D]),
  ([P G I O,P J O Q,N B E F,N E G M,P M O R,N D L M,P L Q S,N F G I,P I O Q],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k D T F,k B G J,k A A J,k E B Q,k E E Q,k J M E,k E O G,k F J R,k I D Q,k D G F,k A M J,k F J T,k B O E,k E F S,k B K R,k B M K,k G R J,k E Q B,k F K M,k D Q D,k A M L,k F K R,k I L G,k B T F,k F R K,k F T D,k D I B,k I M Q]), ([P E J O,P A B E,P L Q R,P J O Q,P D E J],[k A A D,k A A G,k A A I,k A A R,k K I O,k I D B,k G S K,k D G F,k E Q A,k A M G,k F T D,k F K L,k I M Q]),
  ([N A D L,N F J M,P L M Q,N G L Q,N E J O,N J M O,P A B E,N D G J],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k K I O,k A A J,k E F R,k D G F,k D O L,k D O S,k F T D,k F T L,k F R K,k D G T,k D I B,k I M O,k J J R,k E B I,k F J K,k J O I]), ([P G I M,N E J O,P L M Q,P J K R,P A B E,N D G J,N D L Q,N A L M],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k K I O,k A A J,k E F R,k G B T,k I D O,k D O L,k D O S,k F R K,k J I B,k D I B,k J O I,k J J R,k F J K]),
  ([N B D L,N D G J,N J M O,P L M Q,P M O R,N A L M,N I L Q,P M R S,N B E F,N D L M,P L Q S,N F G I,N A B F,N F M O,P B F J,P F K M,P B F I],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A R,k K I O,k D T K,k D G E,k G G M,k G G O,k G G L,k A A J,k E B Q,k E E Q,k E F R,k D G F,k A M J,k B E K,k D A A,k B D K,k G G I,k E B L,k E A R,k K K S,k I K Q,k I K R,k B T F,k D D R,k D E G,k F D K,k B E M,k B E D,k J G Q,k F K L,k K K T,k K L A,k E Q A,k K L B,k D Q A,k J K D,k E O D,k F J K,k F R K,k J O I,k D G T,k E B I,k I D A]), ([N E J O,N D G J,N J M O,P L M Q,P M O R,N D L Q,N A L M,N I L Q,P E F M,P E F J,N D L R,N D L M,N B E F],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k K I O,k D E J,k A A J,k D S K,k E B Q,k E F R,k D O M,k D O S,k B K Q,k I D Q,k I K Q,k B T F,k D D R,k D G D,k G Q S,k I F D,k B E D,k K L B,k D Q A,k J K D,k E O D,k F J K,k F R K,k J O I,k D G T,k E B I,k I D A]),
  ([N G I M,N D L Q,P E J O,N J M O,P E F J,P J K M],[k A A K,k A A M,k K I O,k I J J,k I J L,k B E L,k D E G,k E B L,k I D B]), ([N F J M,N A D E,N D L Q,P E J O,N F M O,N J M O,N F I J],[k A A L,k A A M,k A A R,k K I O,k B E K,k E E Q,k B B L,k E B L,k E A R,k I D B,k I D Q,k D A L,k I K R]),
  ([P L M O,N K M O,N A B F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k B O R,k K K L,k A A J,k B Q K,k E B Q,k E D L,k E D S,k E E B,k E E Q,k E F K,k A K B,k D B R,k D D S,k D O K,k D O S,k B Q A,k B Q E,k B E R,k B J I,k B L B,k B Q M,k B O E,k F E O,k A M J,k E F J,k E F Q,k B I Q,k A Q O,k A Q Q,k A K E,k K J F,k A O R,k B T Q,k F F F,k J G J,k I K B,k K K O,k B T R,k A B D,k E G T,k K K R,k D A T,k E R I,k F B K,k F L I,k J M S,k G I T,k G R J,k A G E,k G D S,k D F L,k A B R,k A L L,k F I O,k D B Q,k K L D,k E I M,k E I Q,k K L E,k K L F,k G B T,k A D L,k K L G,k G Q S,k D A I,k I K Q,k F J T,k I D Q,k B M R,k J I D,k D Q J,k E B E,k E B F,k K K Q]), ([P G I O,P A B D,P E F G,N L M T,P M S T,P G L M,N D M O,P B F I,N D L Q],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A R,k K A S,k K I O,k B G J,k A A J,k D L J,k E D S,k E E B,k E E Q,k A M M,k I D Q,k A K B,k A M J,k F J T,k I A O,k A O J,k D R O,k E A R,k J I D,k F K G,k B M R,k D O R,k A T A,k G J T,k E E S,k J G D,k D Q J,k E J D,k J J I,k E L T,k I G K,k I G L,k J O A,k E A D,k J L I,k G T G,k E B F,k D A G,k I I M])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N D L Q,P E J O,N A B F,N F G I,P G L M,P B F I,P I L M],[k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k D L K,k D T J,k A A J,k E E B,k E E Q,k D B R,k A M J,k E M T,k E S B,k F J D,k F J E,k G R I,k A O J,k A M I,k A D L,k E F G,k A O E,k I A J,k B T A,k E I D,k K L J,k D Q G,k I K R,k I Q S,k D A L,k B T R,k I D B,k E B L,k G J K,k G K A,k I G M,k E J D]), ([N E F J,P A B D,P I L M,P D L Q,P E J O,N G I O,N I L Q,P B F J,P E F G],[k A A A,k A A E,k A A G,k A A I,k A A R,k K I O,k A I G,k K E S,k D O S,k G K M,k J G Q,k F J D,k G I L,k I G O,k E F G,k E J D]),
  ([P E F J,N G I O,P E J O,N I L Q,P I L M,P G L M,N F I J],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k K I O,k B L L,k A Q R,k E B Q,k E E Q,k D B R,k D O S,k I K O,k E F F,k I K Q,k I K R,k A M J,k E B L,k D D R,k D E G,k F D A,k I D T,k E A L,k E Q E,k F K L,k G B K,k I M Q]), ([N G I O,P E J O,P I L M,N I L Q,P G L M,N F I J,N A B F,N F G I],[k A A L,k A A M,k A A R,k K L M,k B T Q,k D L M,k D T K,k E E Q,k K L K,k E S B,k I Q S,k B T R,k D B M,k K L L,k F Q R]),
  ([N A B D,P I L M,P M O R],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k A A J,k E E Q,k D O S,k E M T,k E S B,k A B I,k B T A,k D A B,k I A Q,k G I L,k E T I]), ([N B D M,P F J O,P G L M,P G I O,N A B F,P I L M,P B F I],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k G I J,k B G J,k A A J,k E E Q,k B D D,k E A J,k A M J,k F J B,k G I L,k I R G,k E A R,k F K K,k E F F,k D A B,k B T R,k I E B,k G K T,k E Q E,k G B J]),
  ([N E F J,P G I O,P G L M,N A B F,P I L M,P B F I,P E F G,N J O R],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k D O E,k B G J,k D D Q,k E E B,k E E Q,k K L R,k A M J,k F J B,k F B M,k E F F,k E T J,k I E B,k I E D,k J I D,k I R B,k D M T]), ([P B D M,P B F J,P A B D,N I L Q,P G I O,P E F G,N L M T,P M S T,P G L M,P B F I,P M Q R,P M O R],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A R,k K A S,k K I O,k A B M,k E J D,k E J B,k E J A,k A A J,k E D S,k E E B,k E E Q,k I E B,k E L O,k F J T,k I A O,k J I D,k G L G,k B M R,k D O R,k E E S,k E B F,k D Q J,k J J I,k I G K,k J O A,k J L I]),
  ([P G I O,P I L M,N J O R,N I L Q,P G L M,N A B F,P B F I,P E F G,P M O R,N E M O],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k K I O,k B L L,k K L S,k K L Q,k B G J,k A A J,k E B Q,k E E Q,k D G F,k E F F,k A M J,k F J D,k F J E,k I M G,k E F G,k B T R,k K L T,k G I I,k G I J,k G I L,k K L R,k B D D,k E A J,k E A L,k G D T,k E B L,k E A R,k F K K,k F K L,k I E B,k I L B,k I M Q,k E Q E,k B T F,k D I B,k G B L,k F R S]), ([P A B E,P M O R,P I L M,P B E J],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k F R S,k A A J,k E E Q,k D O S,k E M T,k G B L,k F R K,k E Q D,k I A Q]),
  ([N K M O,N A B F],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K L I,k A A J,k E B Q,k E D L,k E D S,k E E Q,k E F K,k D B R,k D O L,k D O S,k B L I,k E F D,k E F E,k K I G,k K J E,k B E R,k B J I,k B L B,k B O E,k J D J,k J G D,k A M J,k D Q A,k B R T,k I S D,k I S E,k B I Q,k E M T,k E S B,k F J D,k K L Q,k B T O,k B T Q,k K J F,k A D L,k E F G,k F A I,k F J Q,k D L K,k J K F,k K M A,k D Q G,k I K Q,k K L O,k J I T,k D A I,k D I B,k D S K,k F B M,k K M B,k J K E,k B T F,k E F S,k F K M,k I S I,k D O E,k G D S,k G D T,k I A Q,k G I L,k E I T]), ([N D G J,P J O Q,P D E M,P E F J,P A E F,P I K M,P K M R,P B E F],[k A A D,k A A G,k A A I,k A A K,k A A R,k K A S,k K I O,k F R M,k G D S,k A A J,k D O L,k D O S,k E G T,k E O A,k E O D,k F S R,k F R F,k J G S,k J J R,k J J T,k E L L,k D T B,k G M G,k I E L]),
  ([P D G J,P F G I,N A B F,P L O R],[k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k K I O,k A A J,k E E Q,k G O I,k D O S,k I A J,k F I J,k E T E,k I R R,k G F I,k B T O]), ([N A B D,P D E M,P G O Q,P D E K,P I O R,P F G I,N A B F,P F J K,P K M R,P I K M],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k J G O,k A A J,k D S Q,k E E Q,k D O S,k K M F,k I R G,k A M F,k B T A,k B T B,k E S D,k G F Q,k E S S,k J G S,k F A T,k G T E,k I R R,k I R T,k B S S,k B T O,k B T Q,k E R M,k F A Q,k D A R,k G R L,k G R Q,k G M K,k F S Q,k E L L]),
  ([N E F J,P A B D,N A B F,N G I O],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k A B D,k A B F,k K M D,k J G E,k D D Q,k A A J,k D S Q,k E D L,k E E Q,k A S D,k D O S,k I K S,k J D K,k A T R,k B G B,k I K R,k D R E,k E G T,k D M R,k D O Q,k D B T,k D R R,k D R S,k I Q S,k A E O,k J G O,k F B L,k A B O,k B T L,k G E K,k G J E,k F I J,k I R R,k B T O,k D A R,k F A J,k F A K,k G F I,k J G S,k J K Q,k E I L,k E I S,k I D G,k I G I,k D M D]), ([P A B D,N D G J,N A B F,N G I O],[k A A I,k A A L,k A A M,k A A Q,k A A R,k K I O,k K M D,k K M I,k E B Q,k D O S,k J D K,k I K O,k B E Q,k I K Q,k E G T,k B E J,k G D S,k B D R,k D G B])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P E F J,N D G J,P D E M,P K M R,P B E F,N J O R,N G I O],[k A A L,k A A M,k K I O,k E B Q,k E D L,k I K O,k I K Q,k B G B,k E B L,k I T I,k D O Q,k D B O,k K M E]), ([N D G J,N G I O,N A B F],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K M D,k K M J,k A A J,k E B Q,k E D L,k E E Q,k A S D,k D O L,k D O S,k D Q G,k J D K,k A B B,k B S M,k B S Q,k B T A,k I K Q,k B G B,k I K R,k D R E,k E S E,k B T F,k D O Q,k D R R,k J J R,k K M K,k D M R,k I Q S,k K M G]),
  ([N G I O,N A B F],[k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k K I O,k K M D,k K M L,k A A J,k E B Q,k E D L,k E E Q,k D O S,k J D K,k I K Q,k B G B,k I A J,k I K R,k D O Q,k D R R,k J G O,k E O T,k E T E,k K M F,k G F M,k I Q S,k I R A,k D M R,k B T T,k D B O,k G K Q,k F R G,k F T K]), ([P A E F,P B E F,P E F J,P D L O,N B D G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A Q,k A A R,k K I O,k G D T,k A A J,k E E B,k A K B,k A R M,k D O S,k F E O,k A Q A,k A Q O,k F Q R,k E I K,k G F A,k G F M,k E A J,k F R G,k E O T,k F T K]),
  ([P B E F,P E F J,P D L O,N B D G,N J K M,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k K I O,k K M O,k E T S,k E T R,k J G E,k A A J,k E B Q,k E E B,k D O K,k B D R,k E A T,k B E O,k D B O,k G F B,k E T B,k E T E,k J M G,k J G M,k E B J]), ([P B D L,P M R S,N J K M,P E F J,P D L O],[k A A B,k A A I,k A A K,k A A L,k A A M,k E E B,k E I K,k E T B,k B S J,k J M G,k F D F,k E A T]),
  ([P F J K,N F I K,P M R S,P K M O,P E F J],[k A A B,k A A I,k A A L,k A A M,k A A R,k K I O,k I J B,k E E B,k E E Q,k A K B,k I I M,k I L Q,k A K K,k F I S,k F F G,k E A E,k J M G]), ([N J M R,P E F J,P K M O,P D G J,P B F I],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A Q,k K A S,k B K D,k J G F,k B Q K,k E E B,k E E Q,k E F B,k B K B,k B Q J,k I A J,k K M R,k G F J,k K M S,k B D T,k E A T,k E B D,k E B K,k J M G,k F K E,k F L K,k J M M]),
  ([P E F J,P D G J,N A B F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k K M D,k K M M,k A A J,k E B Q,k E E Q,k E S K,k G O B,k G O J,k A K B,k D B R,k D G F,k D O K,k F K D,k F J T,k B O D,k I A J,k F E O,k K M Q,k A Q Q,k A B R,k B T Q,k K M T,k J G M,k J I E,k E O T,k E T E,k F F J,k F K K,k I I I,k F J R,k I L Q,k I L R,k E F S,k E A T,k B D R,k J M G,k D B O,k E D A,k I L B,k F S D,k F T D,k E J E,k B T G,k B T J,k I O L,k G L M]), ([P L O R,N B D L,N A B F,P D G J],[k A A B,k A A D,k A A K,k A A L,k A A M,k A A Q,k K I O,k K M D,k K M F,k K O A,k A A J,k E E Q,k G O J,k D G F,k F K D,k D L K,k I A J,k F K K,k D M R,k E O T,k I R B,k A Q J,k G E T,k A Q I,k B T E,k F T D]),
  ([N B E F,N A D L,N F I K,P M R S,N L O R,P K M O,N E F J,N F I J],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k K A S,k K I O,k D F T,k B T E,k D L B,k D R K,k E A J,k J G L,k D D Q,k B Q R,k E E B,k A K B,k D G F,k A M G,k F T E,k E E S,k F D B,k F T D,k D Q T,k D R A,k F K I,k E F S,k J M G,k F K M,k E A E,k J I Q,k F E Q,k D G O]), ([P B E F,P B F I,P K R S,P E F G,N B D G,N L O R,N F I J,N I O R,N B D L,P F I L],[k A A B,k A A I,k A A L,k A A M,k G E T,k B B K,k G E O,k G F A,k E E B,k D T T,k B K B,k D B L,k D M O,k F K I,k G F J,k F Q R,k E F S,k D M J,k J I J,k J J I,k I I B,k G L R,k E J E]),
  ([N F G I,P M R S,P D L O,N L O R,N E F J,P K R S,N B D G,N B D L,N A B F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k K I O,k K M D,k B K D,k B A D,k D L K,k B L T,k E A J,k D D Q,k B Q R,k E E B,k B K B,k B A B,k B L S,k D F Q,k B T Q,k G F J,k K O E,k D F S,k K O D,k F D B,k E O R,k E F S,k J M G,k E Q B,k E A E,k J I Q,k F I S,k D O R]), ([N B D L,P D G J,N A B F],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A M,k A A Q,k K A S,k K I O,k K M M,k K O A,k K O B,k B K D,k E E B,k E E Q,k E S K,k G O I,k D O K,k D O S,k D F O,k J G L,k B K B,k A F Q,k J G M,k E E S,k E F B,k K O F,k G F I,k A D D,k B T O,k D A B,k F G J,k I R R,k G F L,k B S R,k F I G,k D O R,k E F S,k J I J,k J J I,k I G R,k G L T,k E J E]),
  ([P F G I,P I O Q,N A B D,N A B F,P D F L],[k A A I,k A A L,k A A M,k A A Q,k K M M,k E E B,k E E Q,k F A L,k F G F,k B T O,k B S R,k I R R,k E R Q]), ([P I K R,N A B D,N B D G,N A B F,P D F L,P D E F,P F I L,N L Q S,P K R S,N O Q S,P B G I],[k A A A,k A A D,k K I K,k J J I,k F B D,k F D B,k K O I,k D L K,k I Q F,k F Q R,k D B L])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N F G I,N E F I,N A B D,N B D G],[k A A D,k B A D,k D L K,k B A B,k F Q R,k D B L]), ([P D G J,N A B F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k K I O,k K M D,k K O A,k K O G,k B K D,k A A J,k E D S,k E E B,k E E Q,k E O K,k E S K,k F K B,k G O I,k D B R,k D O K,k F K D,k D D Q,k B K B,k I A J,k A D L,k D M R,k A O J,k E I K,k E T B,k E T E,k I R G,k A A T,k A B I,k E F S,k J G L,k J G M,k B T E,k D A B,k E T G,k E E S,k E F B,k K O J,k J M F,k D O R,k F B B,k E A E,k E T Q,k K O K,k F F Q,k I R O,k B S R,k E R Q]),
  ([N A B D,N J K M,P G I O,P I M O,N D G J],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A R,k K A S,k K I O,k B T A,k B G J,k B S L,k E D S,k E E B,k E E Q,k E S G,k G E S,k E S A,k J I D,k D O Q,k D O R,k E E S,k J I F,k J J I,k D R R,k E T B,k G T S]), ([P B D L,P F G I,P G I O,N A D F,P A B D],[k A A I,k A A L,k A A M,k A A Q,k F S J,k E E B,k E E Q,k E I K,k I A B,k K G L,k D A R,k I R R]),
  ([P F G I,P I K R,N A B F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k K M D,k K M M,k K O L,k A A J,k E D S,k E E B,k E E Q,k A K B,k A O R,k D B R,k D O S,k J G F,k B L A,k F E O,k A O T,k K O M,k A E M,k A B D,k A B F,k A B O,k K O O,k B T J,k G F I,k A D D,k B T O,k D A B,k I R R,k G E L,k B F B,k F I G,k F I J,k E F S,k D R K,k J G L,k F I M,k E E S,k K I K,k J I J,k G L K,k I G R,k E J E]), ([N L O R,N B D L,N O Q S,N A B F,P I K R],[k A A A,k A A D,k A A I,k A A L,k A A R,k K A S,k K I O,k D F O,k K M D,k K O Q,k E D E,k J G L,k D O K,k J G F,k G E S,k E E S,k J G M,k F J A,k E F B,k J M G,k K O F,k E A T,k I I M]),
  ([P E F J,P L O R,N B D L,N A B F,N O Q S],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k K A S,k K I O,k K M D,k K M M,k K O A,k A A J,k E B R,k E D T,k E E R,k E F S,k A K B,k D G F,k D O K,k D O S,k J G F,k G S L,k F J T,k B L A,k B O D,k F E O,k A M J,k G E S,k A K J,k B M R,k K O M,k F K K,k G D S,k F F J,k D Q J,k A B R,k I L R,k J Q Q,k F K A,k B D R,k J I E,k J K G,k B T T,k D B O,k E D A,k G J R,k I L B,k E O T,k I I I,k F T D,k E J E,k B T G,k B T J,k I O L,k G L M]), ([N B D L,N O Q S,N A B F,P I K R],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A R,k K I O,k K M D,k K O Q,k K O R,k A A J,k E E R,k D G F,k D O S,k J G F,k D L K,k K O S,k A M J,k D M R,k F K K,k G F K,k I R B,k A D F,k A Q J,k G E T,k D A E,k A Q I,k B T E,k G J S,k F T D,k E O T]),
  ([N I O Q,N O Q S,P I K R],[k A A A,k A A M,k K A S,k J J I,k J I D,k E E S]), ([N E F J,N G L O,P E F G,P G L Q,N J K M],[k A A K,k A A L,k A A M,k D M R,k D D Q,k E E Q,k F B O,k I R B]),
  ([N O Q S,P I K R,N A B F],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A R,k K A S,k K I O,k K Q A,k K M D,k K M M,k K O L,k K O Q,k K O T,k E E D,k E B R,k E D T,k E E R,k E F S,k D B R,k D D S,k D O K,k D O S,k J G F,k A M M,k B I G,k E O G,k E S G,k I D Q,k D L K,k B L A,k B O D,k A K G,k A D L,k B T A,k A G S,k E T G,k E I K,k E J E,k K I K,k A K O,k A M R,k I A G,k I A I,k I G S,k B G L,k D O Q,k K Q B,k F R M,k I I M,k I J J,k J Q Q,k E B A,k B D R,k J J O,k J L K,k D B O,k E D A,k I I A,k G T K,k I O D,k D A J]), ([P B D L,N G L S,P A B D,P O Q S,P D G O,N I O Q,P M R T,P E F G,P D E F,P I M O],[k A A I,k A A M,k A A R,k K I O,k E E B,k E I K,k G T G,k I A I,k E A D,k D Q D,k I G G,k J L D,k E I S,k J F S]),
  ([P I K R,N A B F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k K A S,k K I O,k K M D,k K M M,k K O L,k K O Q,k K Q D,k E D S,k E E B,k E E Q,k D G F,k D O S,k J G F,k A M M,k A K S,k D L K,k F J R,k B L A,k A M J,k F G R,k E A R,k J I D,k K O M,k F K I,k B T Q,k E E S,k F J A,k D O Q,k J I F,k D R R,k E A T,k E E M,k I L D,k I I M,k I R B,k D D Q,k F B Q,k K Q E,k G E T,k G J Q,k B T E,k E O R,k F T D]), ([P O Q S,P J M O,P E F I,P K M R,N K Q S,P A B D,P D L O,P G I O],[k A A D,k A A I,k A A M,k A A R,k K I O,k B G J,k E E B,k F J R,k G S L,k A K B,k D G F,k D O K,k A M J,k E I K,k E O R,k F L K,k E A R,k A K J,k J I E,k F K I,k J M M,k B D D,k F F G,k I K T,k E B K,k G F A,k F T D,k I L R,k B T E]),
  ([N A B F],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k K M D,k K M M,k K O L,k K Q F,k B K D,k B Q K,k E D S,k E E B,k E E Q,k D O K,k J G F,k D O R,k B K B,k B Q J,k B L A,k B O D,k F I S,k I A G,k K O M,k E I K,k G F L,k D A B,k A D B,k E Q R,k B A B,k B T Q,k G F J,k D M I,k E A E,k E A F,k F I T,k K Q G,k J M G,k E F B,k I T E,k J G M,k B T S,k K O S,k G F K,k D M R]), ([P G I O,N A D L,P Q S T,N E F J,P J M R,N B D Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k K Q I,k B F O,k B G J,k J G E,k A A J,k B Q K,k D S Q,k E E Q,k D G F,k D O K,k B K L,k A M J,k F J T,k A T R,k J G M,k J I E,k D O A,k B L R,k F K K,k B I G,k I B K,k F T I,k F K A,k A G B,k J K G,k E F Q,k B Q E,k J I G,k D J A,k I R B,k F T F,k D I E,k F G F,k D E Q,k I R R,k F I J,k J B A,k G E G,k G E K,k E M Q,k I L E,k F Q T,k B T L])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P B E K,N J K M,P A B D,P D F S,P Q S T,P L O R,N B G J,N B D Q,N A D L,N B F I,N G I O],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k K I O,k K Q I,k F Q F,k A A J,k D S Q,k E D L,k E E Q,k D O S,k D Q G,k A T R,k G K I,k G K O,k B G B,k I K R,k J A E,k J A S,k G L S,k D O Q,k D R S,k B F L,k J K L,k B F K,k B R K,k E G S,k E K O,k G E K,k G K K,k F I J]), ([N J K M,P L O R,P A B D,P D F S,P Q S T,N B G J,N B D Q,N A D L,N G I O,N E F J],[k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k D M R,k A A J,k E E Q,k D O S,k B O E,k I K R,k I Q S,k I R G,k F T L,k I K S,k D G R,k F T O,k F T G,k K Q K,k B T L,k F R K,k F R Q,k G O I,k I R R,k F I J]),
  ([P J M R,P A B D,P Q S T,N E F J,P D L O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k J G E,k A A J,k B Q K,k E E B,k D O K,k D O O,k D O S,k B Q A,k E I K,k J G M,k B K O,k A M J,k E F J,k G F M,k E O T,k I F S,k I I I,k F K K,k F J I,k E J E,k K Q J,k K Q L,k B I S,k J D K,k J I G,k E F Q,k F J O,k J F Q,k J J O,k J K G,k D Q A,k J F R,k F J K,k F K A,k K D R,k B G M]), ([N D F G,P A B G,N E J K,N G L O,P D F Q,P Q S T,P I O R,P G J M,P J K M,N B D F],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K I O,k D E Q,k J G F,k A A J,k D R T,k D G F,k I Q O,k E F K,k I R M,k I S D,k F O F,k J A S,k K J E,k E M Q,k B J L,k F I F,k F O Q,k F Q T,k F S K,k D S F,k B T K,k G I F]),
  ([P L M O,P B E J,N B G I,N G I O,N J M O,N E F J,P E F G,P M O Q,P D F L,N L Q S],[k A A K,k G K R,k A I I,k A A J,k G I O,k J M S,k D S F,k E A B,k G I D,k B G T]), ([P I L Q,N G I O,N E F J,N A D G,P F J M,P Q S T,P G J M,P J K M,N B D Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k K I O,k B G I,k J G F,k A A J,k E E Q,k A K B,k D O L,k D O S,k D Q G,k D B B,k E F K,k I K R,k F E O,k B G M,k F J F,k G L S,k I B J,k I E A,k F K A,k D A B,k A G B,k A G T,k J K I,k K Q O,k D O E,k A L B,k F F T,k D L K,k I Q S,k I Q T,k D G A,k F R A,k G I G,k B T J,k B T K,k G L K,k G K M,k K Q Q,k D S K,k B J K,k D R J,k I S K,k D B D,k F J B,k F K S,k E F F]),
  ([N L M O,N G I O,N A D G,N G L Q,P F J O,N E F J,N A D L,P D M S,P A B D],[k A A A,k A A D,k A A E,k A A I,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k K J E,k E E Q,k D O S,k I K R,k I S D,k J D J,k J G D,k F J D,k G Q J,k E F G,k E J D,k A F S,k G I L,k D E Q,k F F S,k D I E,k D L K,k I Q S,k E K F,k D G A,k I S I,k F R A,k D S K,k B T K,k G K M]), ([P G I M,P D F G,P I O R,P F G I,P L M O,P M R S],[k A A K,k F G E,k G R D,k A A J,k B M L,k F L I]),
  ([P D F L,N F G J,P O R T,P B E J,N B G I,P I O R,P F G I,P L M O,P M R S,N E J K,N G L O,P Q S T,P G J M,P J K M,N J M O,P A B D,N A D L,P D L Q],[k A A I,k A A K,k A D T,k D J O,k A A J,k D A R,k F G A,k K Q T,k D J Q,k G I D,k J K D,k D S F]), ([N F G J,P O R T,P D F S,P L Q S,P Q S T,P D M O,P A B D,P B E J,N B G I,P I O R,P F G I,P L M O,P M R S,N E J K,N G L O,P G J M,P J K M,N J M O,N A D L,P D L Q],[k A A I,k B R L,k I I L,k K R A,k D J O,k B R K,k A M D,k G O F,k B F I,k D E Q,k E G S]),
  ([N B G I,P B E J,N J M O,P A B D,P D F S,P L M O,P J K M,P L Q S,P Q S T,P D M O,P M R S,P G J M,N A D L,P D L Q,P F J O,N G I O],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A Q,k A A R,k K Q I,k B R L,k E I M,k D J R,k G K M,k D J K,k B G I,k D J O,k A A J,k B R K,k G F G,k D S K,k A M J,k F J K,k F K M,k J J R,k I S I,k D S L,k F T F,k D I E,k K R B,k I Q O,k F O Q,k B M L,k D S F,k F J O,k G I D]), ([N D F L,P B G I,P D F S,P L Q S,P Q S T,P A B D,P D M O,P M O Q],[k A A I,k K I O,k I B D,k D O S,k J D E,k G E L,k E G S]),
  ([P B E J,N J M O,P L M O,P M R S,P Q S T,P L Q S,P A B D,N A D L,P D F S,P D M O,P J K M,P G J M,P D L Q,P F J O,N G I O],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A Q,k K I O,k K Q I,k B R L,k K R D,k B G I,k A A J,k E E T,k D O S,k D Q G,k B R K,k B J L,k K R E,k F T K,k F B E,k A D T,k F I F,k A D A,k I Q O,k I Q Q,k D D D,k D D F,k D A R,k D A S,k B A G,k K Q T,k F I B,k F T G,k D Q A,k B D L,k J K D,k G I A,k D S F]), ([P F G I,N F L Q,P M O Q,P A B E,N E M O,P J K R,N I L S,P I O R,P D F G,P L M O,P M R S,N A D L],[k A A I,k A A K,k K I O,k K Q T,k A A J,k D O S,k A R T,k D Q A,k F T O,k J K D,k D I D,k D R B,k G B E,k F G L]),
  ([N F G I,P A B E,N E F J,N A D G,N G I O],[k A A L,k A A M,k D L M,k E E Q,k F R A,k I Q S,k D G A]), ([P I M O,N E J K,N G L O,P Q S T,P I O R,P G J M,P J K M,N B D Q,P A B E,N A F G,N A D I,N E M O,P J K R,N I L S],[k A A D,k A A K,k A A M,k A A Q,k A A R,k K I O,k A A J,k D T A,k A E B,k D B R,k J K D,k A B T,k D I D,k J E K,k G A J,k G B E,k I B L,k F G L,k A G B,k K Q O])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N G I O,P A B D,N E F J,P Q S T,P D L O,N K M R],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k K Q I,k K Q M,k B O S,k A O A,k B G I,k A A J,k E E B,k E E Q,k E F Q,k A R M,k D B R,k D G F,k D O K,k D O L,k D O S,k D Q G,k D O D,k E F J,k A O J,k I K R,k D Q M,k B K L,k A M J,k E O O,k I F R,k I G M,k I I F,k F J I,k D E G,k D R R,k D O A,k A E B,k E J E,k B L S,k J D K,k K Q R,k E O T,k E F K,k J I T,k F T I,k J G J,k B R L,k F K M,k B R K,k F J K,k J J R,k D J F,k K Q S,k A O F,k K R F,k B T K,k D G S,k D G T,k A B T,k F T D,k K R I,k F T K,k I M R,k F T O,k K R J,k D J Q,k J I A,k K Q T,k F O Q,k F Q T,k G Q A,k A D T]), ([P M O R,P J K M,P A B D,N D F G,P G I M,P D L Q,P Q S T,P L M O],[k A A K,k A A Q,k A A R,k A A J,k F O Q,k J M S,k G Q B,k I Q O,k E I M,k D E Q,k A F Q]),
  ([P D F L,N A D L,N D F G,P L M O,P M O Q,P A B D,P J K M],[k A A Q,k A D T,k F I F,k D A R,k I Q O]), ([P L Q S,P E I M,P G I O,P K R S,N O Q S,P J K M,P D J K,P D L O,N D F G,P L M O,P M O Q,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A R,k K I O,k B R A,k B Q O,k G M R,k J G B,k E E D,k E F S,k A K B,k D B R,k A O J,k F O J,k E Q B,k K R M,k G O G,k G O T,k I F L,k D O R,k F O R,k B F F,k J J I,k J J E,k I B K,k I M M,k E M Q,k F S L]),
  ([N D F L,N J K R,P E J L,P A B D,P L M O,P G I O,N L Q S,N I M O,N O Q S,P D J K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A R,k K A S,k K I O,k B I E,k B K D,k B G J,k B L J,k A A J,k E F S,k E E S,k A K B,k D G F,k G Q B,k B K B,k A M J,k J M S,k F E O,k G O G,k A L B,k D R L,k D O R,k A S R,k J I Q,k J J B,k I B I,k J A T,k E G Q,k E M Q,k G E I,k F Q T,k B T J]), ([N I M O,P L M O,N D F G,P A B D,P G I O,N O Q S,P D L O],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A Q,k A A R,k K A S,k K I O,k B I E,k E E I,k B K D,k B F O,k E E D,k E E R,k E F S,k G S L,k A K B,k B K M,k A O J,k E I K,k A M T,k A K J,k B O B,k A G M,k F F F,k K R L,k D R L,k D S F,k J I A,k A T L,k D F K,k E E S,k K R O,k K R Q,k A F Q,k F I F,k D E Q,k I Q O]),
  ([P J K M,P D F L,P L M O,P F G J],[k A A A,k A A I,k A A M,k A A Q,k J G F,k I Q O,k E F K,k F I F]), ([P D F L,P L M O,P Q S T,P A B D,N K M R,N B D L,N D F G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k A F Q,k B K D,k A A J,k E E B,k E E Q,k A K B,k D G F,k D E Q,k B K B,k F E O,k I R R,k K R S,k B F B,k E M K,k F I J,k B O E,k B O J,k F I M,k F Q T,k D R K,k E E S,k B T J,k G F F,k D R G,k F I S,k D O R,k J I J,k J I Q,k I G R,k G L K,k E J E]),
  ([N J K M,P I M O,P F G I,P G I O,P D F Q,P Q S T,P A B D,P F O Q,N D F L,N K M R],[k A A A,k A A B,k A A I,k A A R,k K A S,k K I O,k B O J,k D D K,k D K A,k E E M,k B K D,k G S B,k E E S,k F S M,k G E M,k B K B,k E M Q,k E G L,k E G R,k G O G,k J A O,k G S S,k D O R,k D Q D,k J I J,k J L G,k J B S]), ([P B D F,P I M S,N K M O,P G I O,P F G I,P F L O,P L O S,P D F Q,P Q S T,P A B D],[k E R S,k E G R,k J A O,k J B S,k B M O,k E F M]),
  ([P L M O,N D F G,P M R S,P G J M,P G I O,P A B D,N O Q S,P D L O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k K I O,k K R R,k B K D,k D K K,k B G J,k E E D,k A A J,k E F S,k J M G,k G S L,k D G F,k B K B,k E I K,k F J T,k K R T,k B M R,k A L I,k G O G,k G S B,k I B B,k D Q J,k D O R,k B F A,k F K A,k K Q A,k J K K,k I B K,k K S A,k J G F,k E F K,k F J L,k D Q D,k D Q E,k I J L,k J I K,k K S B,k D E Q,k D E S,k G E L,k F O F,k J A R,k D S F,k E M Q,k G I D,k F Q T,k B T K]), ([N D F G,P G I O,N O Q S,P A B D,P M R S,P G J M,P D L O],[k A A D,k A A L,k A A Q,k A A R,k K I O,k K S D,k D K K,k E D T,k E E R,k K J E,k G S G,k I S B,k I S D,k D O R,k D E Q,k K Q A,k E G I,k I T A]),
  ([N L M O,P E F G,N A D G,N E F J,P F J O,P B F G,P A B G,P F J M,P D M Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k E F D,k B L I,k A A J,k E E Q,k D O S,k D Q A,k J D J,k J G D,k A M J,k A M L,k F J B,k F K R,k E F F,k E Q E,k F K S,k G B G,k G B I,k G B J,k I R F,k I S K,k A R F,k D G A,k D J B,k D S K,k A R E,k F R A,k J G L,k B T K,k F K K,k G K S]), ([P M O R,P B E J,N F G L,P F J O,N A D L,P Q S T,P D F M,P L M O],[k A A I,k A A K,k A A M,k A A R,k K I O,k K Q I,k A A J,k D O S,k F I O,k F L I,k J M S,k A M J,k G A Q,k F K M,k G K L,k I S I,k D S K]),
  ([P J K R,P J K M,P F J O,P Q S T,P L M O,P F J M,P E F G,N A D G,N B D F,N E F J,N B G I,P B F G,P D L O],[k A A A,k A A I,k A A K,k A A M,k A A R,k K Q I,k A Q E,k D J O,k J G F,k J G L,k A A J,k A B G,k D E Q,k A M J,k E F K,k E O T,k K Q M,k A D R,k F K K,k F K G,k F T F,k I E K,k I Q L,k I R D,k A R F,k D A T,k D G A,k A R E,k A L L,k F R A,k B T K,k K S G,k D S F,k J I A,k G I D,k F J L]), ([P J K M,P L M O,N F I J,N B D L,N F G I,N E F J,P F J O,P Q S T,P F J M,N A D G,N B D F,N B G I,P D L O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k K Q I,k D I E,k D L K,k D J O,k J G F,k D D Q,k E E Q,k K S I,k A M J,k E F K,k D M T,k F K G,k I Q K,k I Q L,k F J L,k F T F,k G E T,k I R J,k E O Q,k D F S,k G Q R])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N I K M,P E F G,N A D G,N F I J,P D E F,N B D L,N K M R],[k A A A,k A A B,k A A L,k A A M,k A A R,k K I O,k D R G,k E A E,k B K D,k E D S,k A K B,k B K B,k F B T,k F E O,k G F F,k D F S,k B T J,k F R A]), ([P B E F,P E I L,P I K R,P A B D,P Q S T,P L O S,P K M Q,P F J M,P J M O,N K M R,N B D L,P E F G,N A D G],[k A A A,k A A B,k A A I,k A A M,k A A R,k K I O,k G E T,k F R A,k E E B,k A K B,k D O S,k I R D,k F E O,k A M J,k B J R,k B T J,k I I B,k F K M,k E J E,k K I K,k G L K]),
  ([P I O Q,P A B D,P Q S T,N K M R,N E F J,P D L O,P D F G],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k K Q I,k K Q M,k K R K,k D D Q,k A A J,k E E B,k E E Q,k F G J,k D O O,k D O D,k E I B,k E O G,k F G F,k I D Q,k I E B,k F J T,k E I K,k B A B,k A F L,k D D D,k D I E,k D L K,k B K R,k A D A,k K S K,k D O E,k E L B,k K S F,k K S J,k B D T,k B O B,k B O E,k B O I,k D R R,k I R G,k B O Q,k F I S,k E E S,k I L I,k B R Q,k D J M,k E E K,k J I J,k K S L,k D F S,k F D B,k F D E,k J I Q,k D I T,k E Q B,k F T G]), ([P A B D,N E F J,P D L O,N O Q S],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A R,k K A S,k K I O,k B K D,k E E D,k D D Q,k A A J,k E D T,k E E R,k E F S,k A R M,k D O O,k D O S,k B K B,k A O J,k E I K,k K Q M,k E G T,k A O I,k D O D,k D Q M,k E F B,k J M G,k K R K,k F J T,k K S E,k B K R,k A F L,k A K R,k K S M,k D O E,k F G R,k K Q A,k D O R,k E M R,k F F Q,k G F L,k I A O,k D I E,k D L K,k D A B,k A O O,k K S K,k K S F,k F I S,k K S J,k B O E]),
  ([N I K R,N A B D,N E F J],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A M,k A A R,k K I O,k K Q I,k B K D,k E D S,k E E B,k D O R,k A B E,k B K B,k E M S,k G O G,k A D Q,k E M K,k D D D,k I R O]), ([P B D L,P F I L,N A B D,P I K R,P Q S T,P D L O],[k A A A,k A A I,k A A K,k A A M,k A A Q,k A A R,k K A S,k K I O,k K Q I,k A A J,k E E B,k D O S,k A B E,k E T E,k A O J,k G M B,k J G L,k E T G,k E K Q,k E E S,k K I K,k J A Q,k E M I,k E S D,k G M Q,k B T A]),
  ([N B D L,N A B D],[k A A B,k A A I,k A A Q,k A A R,k K I O,k K Q I,k D O S,k A B E,k G E S,k F S B,k B T A,k G O I]), ([N E F J,P D L O,N O Q S],[k A A I,k A A K,k A A L,k K S O,k A A J,k E F S,k K S Q,k K S S,k E T E,k K S R,k E A J]),
  ([P B D L,P I K R,P Q S T,P D L O],[k A A I,k A A K,k A A M,k A A J,k E E B,k E T E,k E I K,k E A J,k K S R]), ([P L M O,N J M O,N F J L,N L Q S],[k A A K,k B O L,k A A J,k B O M,k J M S,k B E G,k E B G]),
  ([P I L Q,P M O Q,P G J M,N A D L,N F J O,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k J G E,k A A J,k E B Q,k E E Q,k D O L,k D O S,k B E A,k B E O,k B G M,k E O A,k F J F,k B B G,k F T J,k F K A,k A J D,k J K I,k A J J,k D J F,k A J B,k F R L,k F R T,k F T I,k E K K,k F K F,k I A Q,k K T B,k E A I,k E F D,k G B L,k E Q D]), ([N L M O,P A B E,P B E J],[k A A A,k A A E,k A A L,k A A M,k E F D,k E E Q,k K M B,k J G D]),
  ([N F I L,P A B D,P E F J,P Q S T,P D L O],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k K Q I,k A O A,k D I S,k D M K,k E A J,k E A K,k A A J,k E B Q,k E D L,k E D S,k E E Q,k A K B,k D B R,k D G F,k D O L,k D O S,k A O B,k A O Q,k B R F,k E O T,k I R G,k A M J,k B A G,k A K J,k A E L,k F J I,k F T L,k F K K,k A D O,k A D A,k F T K,k G D T,k A B S,k F T D,k I L A,k I L B,k I L D,k E B L,k D G B,k D A L,k I R E,k I T F,k B J I,k B L B,k B O E,k E F K,k E F Q,k B I Q,k K T D,k E A L,k E A M,k K K T,k B R K,k F J K,k J J R,k D I B,k F R K,k K T E,k G R J,k K K R,k F L I]), ([P L Q S,P A B E,P Q S T,P E F J,P F J L,P D L Q],[k A A D,k A A G,k A A I,k A A R,k K I O,k K Q I,k B R L,k E Q B,k D G F,k D O M,k D O S,k B R K,k F T I,k F T D,k A M J,k F J K,k F K M,k J J S,k I M L,k D J G]),
  ([P I K R,P E F J,P Q S T,P D L O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k K I O,k K Q I,k K T A,k B K D,k A A J,k E B Q,k E E B,k A K B,k D G F,k D O S,k G F O,k K S S,k A O J,k F E O,k A M J,k K T F,k A Q O,k B B J,k A Q T,k G F A,k A Q S,k A B S,k K T G,k K I K,k B G M,k E K K,k E M A,k F D B,k B G L,k A J B,k D A I,k E J S,k I J A,k I L B,k D J B,k F K K,k J G L]), ([P I L Q,P E F I,N I K R,P A B E,P F I L],[k A A A,k A A B,k A A D,k K I O,k K Q I,k B D F,k B K D,k D G F,k E K K,k I M K,k B K B,k D I R,k B G L,k I I T,k E J S])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P D L O,N O Q S],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A R,k K A S,k K I O,k K Q I,k K S T,k B K D,k E E D,k J G E,k E D M,k E F S,k A K B,k A R M,k D B R,k D G F,k D O O,k B K B,k A O J,k B J E,k K T I,k F E O,k A Q A,k B K K,k D O R,k E E A,k A Q O,k A Q Q,k A E L,k A I D,k E R T,k A D A,k F Q Q,k E K R,k E I K,k K T F,k G D T,k G F E,k B B I,k A B S,k K T G,k K T J,k J I M,k E B M,k B E E,k I O E,k I J A,k J F F,k E J S]), ([P E F J,P F I L,N D G J,N I L Q,P A B E,P I O Q,P Q S T,N G I K],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k K Q I,k B K D,k A B B,k A A J,k E B Q,k E E Q,k A K B,k D B R,k D O L,k D O Q,k D O R,k I I M,k I I O,k B B J,k A B T,k K I K,k A Q O,k A R G,k E J J,k E L D,k B R L,k K T G,k A O R,k A Q S,k A J F,k B R K,k I D Q,k F E S,k I K O,k I K Q,k J J R,k D D R,k D G B,k D J F,k F D A,k I R A,k I T I,k A J B,k F R L,k J G D,k E F K,k E F Q,k K K R,k E R I,k J K D,k G B T,k D Q A]),
  ([P E F I,N G I O,N E F J,P A B E,P F I L],[k A A L,k A A M,k K I O,k E J I,k E E Q,k A O R,k D G A,k I Q S]), ([N B E F,N E F O,N E F I],[k A A D,k A A Q,k K I O,k K Q I,k D F S,k D G F,k B A B,k A I B,k E K E]),
  ([P F I J,N E J K,N G L Q,P A B E,N D G J,N D L Q,P L O R],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k I Q I,k B A B,k A A J,k D R T,k B Q S,k D G F,k D O S,k F O I,k I R R,k I S D,k B F B,k E R B,k K J E,k A L T,k F T T,k G A A,k B J L,k F R K,k A S I,k D G R,k F O E,k I Q O,k E F K,k F O Q,k I M R,k D R B,k D I D,k I B L,k G A J]), ([P M O Q,P F G I,P D E J,P L Q R,P G M O,P A B E,N M O R,N D L Q,N E G L,N G L Q,P F M O,N I L Q],[k A A D,k A A G,k A A R,k K I O,k I D R,k I M R,k I D K,k J D M,k D O K,k D I D,k J G J,k G A I,k G A J,k D S F,k E M F,k G A A,k G O L,k E R D,k I S R]),
  ([P F J K,N E G L,P A B E,P F I L,P L Q R,P G M O,N M O R,N D L Q,N G L Q,P F M O,N I L Q,N D L O,N G I O],[k A A I,k A A K,k A A L,k A A M,k A A Q,k K I O,k A B B,k A A J,k B Q R,k D S Q,k E E Q,k D O S,k D Q G,k I A F,k I A J,k I K R,k I Q S,k D E G,k K T Q,k K T R,k E F K,k I K S,k J D K,k D E K,k D G R,k F R J,k F R R,k E M F,k E Q S,k G R Q,k I R M,k E G A,k D E Q]), ([N E G L,P L Q R,P B E F,P A B E,P G M O,N M O R,N D L Q,N G L Q,P F M O,N I L Q,N E F J,P F I L,N D L O,N G I O],[k A A D,k A A K,k A A L,k A A M,k A A Q,k K I O,k K T S,k E E Q,k D M R,k I K R,k J D K,k D E G,k E F K,k I S J,k K T R,k E J F,k D L K]),
  ([P M O Q,N F L Q,N M O R,N D L Q,P D E J,P B E F,P D J O,P G M O,P A B E,P F M O,N G L Q,N I L Q],[k A A D,k K I O,k I S R,k I D K,k I S J,k J D M,k D O K,k E J F,k J G J,k D L K,k A O D,k D S F,k A K L,k G O L,k I D E,k E M F,k D I D,k G A I]), ([N F L Q,N M O R,P A B E,N D L O,N G I O,N E F J,P F I L,N D L Q,P B E F,P D J O,P G M O,P F M O,N G L Q,N I L Q],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k K I O,k A B B,k A A J,k D L G,k D S Q,k E E Q,k D O S,k D Q G,k B F B,k I K R,k I R R,k I R T,k D E G,k L A A,k E F K,k I K S,k J D K,k D E K,k D G R,k D M R,k F R R,k I A F,k I Q S,k E Q S,k F R J,k G R Q,k E M F,k E G A,k D E Q]),
  ([N M O R,N D L Q,P A B E,N I L Q,N E F J,P F I L,N D L O,N G I O,P Q S T,N E I O],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K T M,k A B B,k A A J,k E E Q,k D G F,k D O L,k D O S,k D Q G,k A R B,k I A J,k A M J,k E G T,k B M L,k J I T,k K T O,k A G F,k B M M,k B R L,k F K M,k A T B,k B R K,k A R A,k A R S,k F J K,k D O I,k D R B,k J J R,k D F M,k L A B,k E R E,k F T T,k D R A,k K T T]), ([P F M O,N F I J,P A B D,P G I M,P F I M,P M O R],[k A A K,k A A R,k K J E,k A A J,k F I O,k F O Q,k J A G,k A L J,k G Q B,k D E R,k E G F]),
  ([P L M O,P F G I,P D E J,N J O R,N D G J,P A B E,P G I M,P I O R,N F M O,P M O R],[k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k B E S,k B O O,k A B B,k A A J,k E E Q,k E F B,k E R I,k I R R,k K Q T,k G B T,k D E Q,k F R K,k G B M,k D I B,k G S F]), ([P F G I,P I O R,P D E J,P M S T,P F I L,P A B E,N J O R,N D G J,P G I M,N F M O,P M O R],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k L A F,k A A J,k E E Q,k D O S,k K T E,k I S D,k J G D,k D I B,k F F S,k G Q J,k D A R,k E M G,k E M M,k G R O,k J A J]),
  ([N D L Q,P F I L,P A B E,P Q S T,N I L Q,N D L O,P I O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k J G E,k A B B,k A A J,k B L F,k B Q K,k E E Q,k I D Q,k A K B,k D O L,k D O S,k I D L,k B Q A,k I A J,k D Q G,k I K R,k I B T,k A M J,k E F J,k K T L,k J I T,k D E G,k F J I,k K T M,k L A D,k B R L,k F K M,k B L S,k B R K,k K T Q,k F J K,k J J R,k J K D,k D M M,k D Q A,k I D O,k L A E,k J J F,k B S D,k B S B,k L A G,k K R I,k E M T,k G B T,k J G D,k E R I]), ([N F G I,N E F J,N G L O,P A B E,N A D L],[k A A D,k A A I,k A A L,k A A M,k A A R,k K Q I,k D I E,k D L K,k D T J,k E E Q,k F T F,k F T L,k I R B,k F R A,k D G A])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P L M O,P G I M,P F G I,P A B D,P D L Q,P M O R,P J K M,P Q S T,N D L O],[k K R L,k A O G,k G R D]), ([N L M O,N F G J,N B D Q,P I O Q,P F G I,P F J O,N G L Q,N A D L,N E F J,P D M S,P A B D],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k A A Q,k A A R,k K I O,k E E Q,k D O S,k J D J,k J G D,k F T L,k B J O,k G Q J,k K Q S,k E F F,k I T A,k F I Q]),
  ([N F M O,N A D L,P A B E,N D L O,P Q S T,P L Q S,N B D Q,P I O Q,N E F J,P D M S],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k K Q I,k A E J,k D B J,k B R L,k A B B,k A A J,k B Q K,k E B Q,k E B T,k E E Q,k D B R,k D G F,k D O L,k D O S,k A E G,k B R K,k B E Q,k I A J,k I S D,k A B T,k F T D,k A M J,k F T L,k F J K,k B Q E,k F T K,k F K K,k F K M,k A D L,k F R K,k F R L,k J J R,k E F Q,k I L D,k L A J,k D R A,k I M R,k D I B,k D J F,k D A L,k D G S,k L A L,k G S F,k A F B,k A O G,k G B M,k A L O,k D E Q,k F I L,k F G F,k K R G,k D J R]), ([P F I L,P A B E,N D L O,P Q S T,P I O Q,N I L Q],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k B L O,k L A I,k A B B,k A A J,k E D S,k E E Q,k D B R,k D G F,k D O S,k I A G,k I A J,k A B T,k A M J,k D O R,k K T L,k K I K,k A O M,k B R L,k E Q B,k F K M,k A O L,k B R K,k A E F,k F T D,k F T K,k B J R,k E J E,k F J K,k F R K,k D R A,k I L D,k L A J,k I G O,k D G R,k L A M,k J D L,k K J E,k E F K,k A O G,k I M R,k G A O,k D I D,k J K D,k L A K,k D J Q]),
  ([P K M O,N B D G,N D G J,P I O Q,N F I L],[k A A A,k A A I,k A A L,k A A M,k A A R,k K I O,k K Q I,k I R I,k J G F,k E B Q,k E E Q,k I R G,k D J A,k D M R,k F R L,k G D S,k E O G,k D G B,k I K Q]), ([P E F J,P L M O,P A B E,N D G J,N I L S,P B F I,P M O Q,N F J K,P I K M,N I L Q,P M R S],[k A A D,k A A K,k A A R,k K I O,k K Q I,k A B B,k A A J,k D G F,k D O L,k K K R,k J J R,k E R I,k J K D,k G B Q,k D Q A,k A M L,k G B T,k F K R,k F R L,k I L F,k D J F]),
  ([P M O R,P A D G,P L M O,N I L S],[k A A K,k A A R,k K I O,k A A J,k E R I,k J K D,k G B T,k D Q A]), ([P L M O,P M O Q,N F M O,N I L S,P A B E,P E F G,N F J K,N D G J,P B F I,P I K M,N I L Q,P M R S],[k A A I,k A A K,k A A R,k K I O,k L A R,k A B B,k D O S,k D G A,k E G T,k E J G,k F R A,k L A S,k D O I,k E A B,k G F T,k E O L]),
  ([P A B E,N I L Q,P I O Q,N D L O,P Q S T],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k K Q I,k L A O,k A B B,k A A J,k B Q K,k E B Q,k E D S,k E E Q,k D G F,k D O L,k D O S,k D I S,k D M K,k E A J,k E A L,k E A M,k I A G,k I A J,k I R G,k A M J,k B A G,k E G T,k A O Q,k B R K,k D O Q,k F K K,k F K L,k L A Q,k F J K,k B Q E,k E F K,k J J R,k E F Q,k I S J,k L A T,k D T R,k E A I,k E J R,k E M T,k I L B,k F R A,k F R L,k D D R,k D G A,k D J F,k G T J]), ([N F I L,P B E J,P I O Q,N L M O,P F J O,N E F J,P F J M,N G L O,N I L Q],[k A A D,k A A I,k A A M,k A A R,k K I O,k K Q I,k E A I,k D M L,k I S L,k D B R,k D G F,k D O S,k A O Q,k D S K,k E M T,k A E L,k A I D,k A D A,k E K S,k K S F,k G K M,k I E B]),
  ([N F G L,P B E J,N B F I,P F J O,N G L Q,P I O Q],[k A A M,k I S I,k I S G,k D S K,k G K G]), ([N F J K,P D J O,P I O Q,P F J O,N G L Q,N L M O,N E F J,P F J M,N I L Q,N A B E,N E F K,N B F J],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K I O,k K Q I,k B E B,k K J E,k D M T,k B L O,k A R E,k E F D,k A A J,k D O S,k J D J,k J G D,k I S D,k J E I,k B J R,k B T K,k B J M,k F J D,k G Q J,k K L Q,k L B B,k J E L,k E F G,k B B S,k E K J,k F I Q,k B B R,k L B D,k E K F,k D I E,k F F S,k I T A,k D A R,k D E Q,k D Q G,k E M M,k E G B,k J A J,k J A L,k G K G,k I B A,k D S K]),
  ([N L M O,N I L Q,P I O Q,P Q S T,N D L O],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k K J E,k B L O,k L B A,k E F D,k B L I,k A A J,k E B Q,k E D S,k E E Q,k D O K,k D O L,k D O S,k A B A,k A B Q,k D Q A,k I A G,k I A J,k I S D,k J D J,k J G D,k F Q J,k A M J,k D O R,k B L L,k E M T,k F J D,k G Q J,k K L Q,k K I K,k E F F,k A E E,k F R L,k F R M,k E F G,k F K M,k F I Q,k D J D,k D A G,k F J Q,k B J R,k G T K,k J K F,k D B I,k D J F,k L B E,k I R B,k I R G,k I R L,k E K F,k E K J,k D I E,k F F S,k I T A,k D A R,k D E Q,k D Q G,k I K R,k E M M,k E G B,k E G K,k B T K,k J A J,k J B M,k G K G,k I B A,k D S K]), ([P M O R,P I O R,P J O Q,P Q S T,P A B D,N F G J,P L M O,P F G I,P J K M,N D L O,P M R S,N F L M,N I L S],[k A A D,k A A K,k A A Q,k A A R,k K I O,k A O G,k L A S,k A A J,k D O L,k G R J,k E R I,k J K D,k J J R,k A E E,k D Q A,k D B I,k G Q B,k G R D,k L A K,k D E Q,k I D O,k E G G,k G B M,k J J F,k I B E,k J B G]),
  ([P G I O,N F L O,P A E F,P F G L,P Q S T,P L Q S,P I O Q],[k A A D,k A A R,k K Q I,k G S B,k I D Q,k F I M,k E Q B,k I S O,k F T F,k D I E]), ([N F G I,P M O Q,P L M O,P B E J,N B D G,N G I O,N J M O,P L Q S,P Q S T,N E F J,P F G L,N A D G],[k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k D D E,k D I G,k D L M,k B R L,k A I I,k B A F,k A A J,k E D L,k E E Q,k A K S,k A D A,k A D Q,k E K I,k F S O,k F T F,k B R K,k B I T,k I Q S,k E L G,k E Q B,k F G T,k J F O,k D A T,k G I O,k D O E,k I D J,k D S K,k A T O,k G K M,k G G A,k I D R,k E A B,k E R I,k J K D,k G B S,k D Q A])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P E J O,P D E J,P F I L,P A B D,N F G J,P I O R,P G O Q,P L Q S,P L S T,P B E J,N B F G,N D L O,N F L O],[k A A K,k K Q I,k G K E,k G J M,k G K J,k A A J,k E I M,k E K O,k I D G,k J A E,k D E Q,k G R O,k E G A]), ([N F M O,N A D G,P A B D,P L M O,N D L O,P L Q S,P F G L,P Q S T,N A B E,P I O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k K Q I,k B E S,k B R L,k A A S,k A A J,k B Q K,k E B Q,k E B T,k E E Q,k A K B,k D O K,k D O L,k D O S,k A B Q,k B E T,k B R K,k B E Q,k I A J,k I R R,k F E O,k B A G,k E G T,k F J F,k L B I,k F J K,k B O E,k B Q E,k F R M,k J G J,k A S D,k D Q G,k I K R,k J J R,k E F Q,k D R E,k B T K,k D A L,k L B J,k A O R,k E K D,k L B K,k A T Q,k D S K,k A S O,k L B G,k B M L,k D O I,k A T E,k A R A]),
  ([P M O Q,N D L Q,P A E J,N M O R,P G M O,N A D G,N I L Q],[k A A D,k K I O,k I D R,k D O K,k G A M,k J G J,k D S F]), ([N D L Q,N F G J,P A B D,P F I L,P L S T,N B F G,N D L O,N A B E,N G I O,P A E J,N M O R,N A D G,N I L Q],[k A A I,k A A K,k A A L,k A A M,k A A R,k K A S,k K I O,k A A S,k B G I,k A A J,k D S Q,k E D I,k B R M,k A K B,k A S D,k D O S,k D Q G,k D B B,k I B T,k D R E,k F J J,k B M L,k A M I,k B L S,k B M M,k A T B,k A R S,k D R B,k L B M,k E F K,k I K S,k B T L,k D A O,k G J O,k G K F,k E I S,k I D G,k I G J,k D E Q,k G J J,k E G A,k F T S,k G R Q,k E R B,k J A E,k G S A,k E G F]),
  ([P D L Q,P A E J,N I L Q,N A B E,N M O R,N D L O,N G I O,N D L M,P Q S T],[k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k A A J,k D S Q,k E E Q,k D O S,k D Q G,k I A J,k A M J,k J I T,k E Q B,k E T G,k F K M,k A E F,k G A S,k G J O,k D B A,k D S F,k B T L,k J D R,k I K S,k E F K]), ([N E J O,N B F G,N A B E,N G I O,P F I L,P A B D,N D L O,N M O R,N A D G,N I L Q,N D L M,P Q S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k B G I,k J G E,k A A J,k B Q K,k D S Q,k E E Q,k A S D,k D O L,k D O S,k D Q G,k D B B,k B Q A,k A T R,k A S B,k B M L,k J I T,k A M I,k E F J,k B M M,k B R L,k F J I,k A T B,k B R K,k B L S,k A R S,k F J K,k D R B,k J J R,k D D B,k D S L,k L B Q,k L B M,k L B O,k E F K,k I R M,k I R R,k I K S,k J D A,k E R B,k F I J,k B T L,k F T S,k G E K,k G J J,k E G S,k I F R]),
  ([N B F G,N M O R,P A B D,N D L O,P Q S T,N A B E,N G I O,P F I L,N A D G,N I L Q,N D L M],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k A A S,k L B R,k B G I,k J G E,k A A J,k B Q K,k E E Q,k A S D,k D O S,k D Q G,k D B B,k B Q A,k I K R,k D R E,k J I T,k A M I,k E F J,k B T K,k D A L,k B R L,k F J I,k G J M,k B R K,k B L S,k E I S,k I G J,k G J I,k F T S,k E R B,k I R R,k L B K]), ([N F G I,P B E J,P L M O,N B D G,N G I O,P L Q S,P Q S T,N E F J,P F G L,N A D G,N I L Q],[k A A L,k A A M,k A A Q,k F O J,k E E Q,k I Q S,k D M R,k B I S,k J D K,k E F K,k J D R,k L B J]),
  ([N G I O,P F M O,P A B D,P L M O,N D L O,P Q S T,N A B E,N A D G,N I L Q,P F G L],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k A O G,k A A J,k B Q K,k E E Q,k D O S,k D Q G,k A B Q,k I A J,k I K R,k B A G,k E G T,k J I T,k F R M,k B T K,k B R L,k L B T,k B R K,k A O R,k E K D,k F J K,k L B S,k B Q F,k F O Q,k J K D,k D R R,k D M M,k D Q A,k I Q Q,k L A E]), ([P G I O,P F G L,P Q S T,P A B D,N D L O,N I L Q,P I O Q],[k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k L B A,k L B F,k A A J,k D S Q,k E D S,k E E Q,k A M M,k E O G,k I B K,k I D Q,k D G F,k A B Q,k I A G,k I A J,k A M R,k D O R,k D B A,k K I K,k A O M,k E I M,k L B I,k L B L,k A O L,k G J O,k A L R,k K G L,k E J E,k B T L,k A L D,k A M E,k A G B,k D E Q,k D F A,k G E G,k F O Q,k I L D,k I L E,k B T K,k E F K,k G F S,k F O F,k D S F]),
  ([P M O Q,P G M O,P L Q S,P A B D,N D L M,P B E J,N M O R,N I L Q],[k A A D,k A A R,k K I O,k J D M,k D O K,k E G T,k J G J,k D S F,k G G A,k G G K,k I D R,k E I M]), ([N M O Q,N G I O,P A B D,P Q S T,N A B E,P L M O,N D L O,N I L Q,P F G L],[k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k A A S,k A A J,k B Q K,k D S Q,k E B T,k E D L,k E E Q,k E F K,k A S D,k D O S,k D Q G,k A B S,k B Q J,k L D A,k B G B,k I A J,k I K R,k I K S,k J D K,k D R E,k B A G,k E G T,k J I T,k E O B,k E O D,k F T L,k G A A,k D O Q,k D S A,k B T L,k D A O,k D R S,k G D S,k B L S,k E Q B,k E R E,k G J E,k J K Q,k D M R,k E R B,k I S Q,k E O M,k I Q S,k G K K,k E K D,k E K O,k D I M,k J A E,k I D G,k G R Q,k D E Q,k E G A]),
  ([N M O R,P B E J,P A B D,N D L M,P L Q S,P M O Q,N I L Q,P I O R],[k K I O,k L D D,k B M L,k D R B,k J E J,k A R T]), ([P F G L,P A B D,N D L O,P Q S T,N I L Q,P I O Q],[k A A I,k A A K,k A A L,k A A M,k A A R,k K I O,k L B A,k L B F,k L D B,k A A J,k E E Q,k D O S,k A O G,k D Q G,k L D E,k I K R,k J I T,k B T K,k B R L,k L D F,k B R K,k F J K,k L A S,k L B L,k L D A]),
  ([P A B D,N I L Q,P I O Q,N D L O,P Q S T],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k B L O,k L B A,k L B F,k L D G,k A A J,k E B Q,k E D S,k E E Q,k D O L,k D O S,k A A S,k A B S,k I A G,k I A J,k A M J,k B A I,k E G T,k D O R,k I A K,k D D D,k D F D,k G D S,k K I K,k B B B,k A D A,k D A G,k B R L,k F K M,k G T K,k B R K,k B J R,k E A A,k F J K,k I R B,k J J R,k A R E,k D M R,k D O E,k B T K,k J D L,k I S I,k E F K,k D S K,k J D R,k G J M,k A T O,k E I L,k G G A,k I D Q,k I D R,k G K M,k E A B,k E R I,k J K D,k G B S,k D Q A]), ([P M O Q,N M O R,N A B D,N B L M,P A E F,N I L S,N G I O,N G I Q,P L M O,P J K Q,P G M O,N F L Q,N I L Q],[k A A D,k A A K,k A A L,k A A Q,k A A R,k K A S,k K I O,k K Q I,k B R O,k K S S,k B I D,k I S R,k J D M,k B S M,k A A J,k B Q B,k D O K,k D Q I,k D Q J,k D Q K,k A B E,k E T A,k J K B,k B O F,k D S O,k J G J,k B M T,k E F S,k G R J,k G O M,k K K O,k B M F,k B O A,k B T A,k E M F,k B M D,k E S J,k D L K,k I S F,k K E S,k D O I,k J F K,k K K I,k D S R,k I F B])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N I L Q,N O Q S],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k K Q I,k K T K,k E E D,k A A J,k E D T,k E E R,k E F S,k J M I,k D O L,k D O S,k I A G,k I A J,k D O Q,k D O R,k K I K,k K Q A,k B R L,k L B A,k L B F,k L D I,k B R K,k A B Q,k A B S,k B Q M,k B S L,k B S M,k B S Q,k B T A,k B T D,k F J K,k G T S,k E S G,k G F Q,k E T G,k J J R,k D S A,k A S D,k D Q G,k A D G,k E K L,k E K M,k E K O,k D R E,k E L M,k I R R,k J A E,k A J M,k G M E,k G M F,k G I M,k D Q J,k A R T,k D Q A,k J K D,k D R B,k L D J,k E F K,k G T B,k J D K,k D R R,k J J T,k K M K,k D T B,k D M R,k I Q S,k I R G,k E K D,k K B L]), ([N G I O,P K M O,P I L Q,N D G J,P Q S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A R,k K I O,k B L Q,k J G F,k A A J,k D S Q,k E E Q,k D O S,k D Q G,k I K S,k I K R,k A M J,k E O A,k E S D,k F J G,k I D M,k D G R,k A M I,k B T A,k J O E,k F R K,k E I E,k K T K,k B T L,k G J J,k G J O,k I I F,k A G S,k E J E]),
  ([P F L O,N F Q S,N J K M,P D F Q,P Q S T,P A B D,P F O Q,P G I O,P F G I,P I M O,N D L O],[k A A I,k A A K,k A A L,k A A M,k A A R,k K I O,k A L R,k K G L,k A A J,k E D S,k K S A,k J B A,k G S R,k J G O,k D O Q]), ([N F L O,P F L Q,P A B D,N D F G,P G I O],[k A A L,k A A M,k A A Q,k A A R,k E E Q,k G S B,k I R R,k E G E,k D E Q]),
  ([N M O Q,N O Q S],[k A A A,k A A D,k A A I,k A A L,k A A Q,k A A R,k K A S,k K I O,k K Q I,k E E I,k E F L,k E F T,k K T K,k L D K,k E D T,k E E R,k D O S,k J G F,k B L M,k I A G,k I A J,k B G M,k E O A,k E S D,k I B J,k D O Q,k L D L,k B G L,k F K A,k F R L,k B T A,k L A Q,k A M M,k D J A,k B D F,k A M R,k I I M,k B D E,k B D M,k K Q B,k D L K,k F F T,k L D O,k K G L,k L D M,k K S A,k E G Q,k E K Q,k E M Q,k J K J,k A F T,k A E A,k E F B,k K Q J]), ([N B D F,P F L O,P Q S T,N L Q S,P D F Q,N G L O,N D L O,P M O Q,P G J M,N D F L],[k A A D,k A A K,k A A L,k A A M,k A A Q,k K I O,k B B D,k A L R,k A F R,k D F A,k A A J,k E E Q,k D G F,k A L E,k D F O,k G E G,k D E Q,k J B A,k I L D,k F O F,k I S D,k E M Q,k A M E,k K J E,k F Q T,k F O Q,k B T K,k D S F,k G F S]),
  ([P G I O,N D F L,N O Q S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A R,k K A S,k K I O,k K T K,k L D K,k L D Q,k B F O,k B G J,k A A J,k E E R,k E F S,k J M I,k G O I,k A M M,k G S B,k G S L,k B Q B,k B K L,k E O A,k E S D,k F J F,k I B J,k A M R,k A L I,k B Q D,k B Q G,k A E E,k D B A,k B T A,k A K S,k B O E,k E F Q,k L D R,k I S T,k E G Q,k E G I,k J B A,k G Q J,k D S E,k J E F,k J G D,k D B F,k G O S,k K R Q,k J A R,k F J L,k D Q D]), ([N D F L,N O Q S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K A S,k K I O,k K Q I,k L D K,k L D Q,k L D S,k J G E,k A A J,k E E R,k E F S,k J M I,k B Q K,k G O I,k A R M,k D D S,k D O K,k D O S,k B Q B,k D Q G,k I K R,k B Q A,k A M J,k B G M,k E O A,k E S D,k F J F,k I B J,k I E A,k B Q G,k D E G,k D R Q,k E F J,k A L B,k A M I,k F K A,k A E E,k D B A,k F R L,k B T A,k E F Q,k F J I,k A J O,k A L I,k J K G,k B L S,k A Q A,k D B G,k D J E,k K Q R,k A G A,k E J E,k E K Q,k I I K,k J A S,k J B A,k E F F,k G R R,k F J B,k J G D,k B E T,k J M S,k G Q A,k D S F]),
  ([P B D F,P G L Q,P A B D,P D F L,P D F Q,N B D G],[k E G E,k A F J,k B B E,k G L J]), ([N G I O,N L Q S,P D F L,N B G I,P M O Q,P D M Q,N A D G,P F J O,P F J M,N F G I],[k A A L,k A A M,k K I O,k D A D,k D I G,k D L M,k I Q T,k E E Q,k I K O,k I K R,k K R I,k K S F,k B T K,k K Q Q]),
  ([N M O R,N A D G,P E F G,N F J K,N B G I,P F J M,P J K M,N D L O,N J M O],[k A A A,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k D S F,k E B B,k E E T,k I A J,k F R L,k D J B,k J I A,k F J L,k G I D,k I J J,k I J L,k D G A,k B T K,k F R A]), ([N O Q S],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A R,k K A S,k K I O,k K Q I,k K T K,k L D K,k L D Q,k L D T,k A A J,k E E R,k E F S,k J M I,k D G F,k D O K,k D O L,k D O S,k B Q B,k K G L,k I A J,k B G M,k E O A,k E S D,k F J F,k I B J,k I E A,k B Q D,k B Q G,k I R R,k B G L,k F K A,k F R L,k B T A,k B O E,k E F Q,k J K I,k L E A,k J K G,k D J F,k D E Q,k D J E,k F F T,k D D D,k D I E,k D L K,k A D A,k E K G,k E K T,k L E B,k A M M,k A M R,k I R B,k I R D,k L E D,k J M S,k D T R,k K S F,k F R M,k I L A,k A B Q,k E J R]),
  ([N F J K,P G I Q,P F J O,N J K R],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k L E E,k B E B,k D J B,k E B F,k B K D,k E D S,k E E B,k G D I,k F Q G,k E R J,k B E I,k F T I,k E O R,k I A G,k I A J,k D O R,k F R L,k J L I,k E O J]), ([P J K M,P A D G,P E J K],[k A A A,k A A I,k A A L,k A A M,k A A R,k K I O,k L E E,k J G F,k E E Q,k D O S,k I J L,k E F K,k E M T,k G B T,k J G D,k E R F]),
  ([P A D G,P G I O],[k A A A,k A A D,k A A I,k A A L,k A A M,k A A R,k K I O,k L E E,k B F O,k E D S,k E E B,k E E Q,k E O G,k E O I,k G D J,k E M S,k J I D,k B M R,k E R J,k D O Q,k D O R,k D Q J,k J I F,k E O J,k J L I,k D S D,k L E G,k B O B,k E E M,k B K M,k J L J,k E O F,k D Q D]), ([P I Q S,N D L O,P G I O,P A B D,P D F L,P I M R,P M R T,P B D L],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k L E E,k L E I,k K G L,k B G J,k A A J,k E E Q,k A M M,k F J R,k F J T,k I A J,k I R R,k A M R,k E A R,k J I D,k B M R,k F R L,k B D A,k D Q J,k D J B,k B I M,k I G E,k I R B,k E I S,k J K R,k B D I,k B G O,k B D G,k E K I,k E G F,k D I E,k D E Q,k F G A])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N D L O,N J K M,P D F L,P G I O,P A B D],[k A A D,k A A I,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k L E E,k K G L,k L E I,k B F O,k D L G,k E D S,k E E Q,k A M M,k D B R,k F J R,k I A G,k B O B,k I A J,k I R R,k A M R,k A D L,k B L M,k D O Q,k B K M,k F R L,k J I F,k I A I,k D J A,k D K A,k D R R,k E E M,k D Q D,k I I M,k G J S,k I L D,k D A G,k L E J,k B M E,k J L J,k J K R,k E R J,k E Q M,k K Q E,k D L K,k I A B,k D E Q,k E G G,k G D G,k J B I,k D L A]), ([N J K M,P G I O,P A B D,P D F L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k L E E,k L E K,k B K D,k B F O,k B G J,k A A J,k E E B,k E E Q,k D O M,k F J R,k B K B,k A M J,k F J T,k E O R,k F I G,k F L K,k B O B,k B K Q,k J I D,k F K I,k B M R,k A D T,k I R R,k B K M,k E B L,k D Q J,k D A R,k L E F,k I R B,k F T F,k D I E,k F F Q,k F G D,k F G G,k D O Q,k D Q D,k J I F,k J L J,k E E M]),
  ([P D L O,P M O Q,P G I M,P F G L,P D F L,P A B D],[k A A A,k A A D,k A A I,k A A L,k A A M,k A A Q,k K I O,k K Q I,k L E E,k E E B,k E E Q,k D O S,k E O R,k F I G,k A D T,k F T F,k I R R,k D I E,k D A R,k F F S,k G R D,k J G D,k F L F]), ([N F G I,P M O Q,P D E F,P F G M,P F G L],[k A A D,k A A L,k A A M,k A A Q,k K Q I,k L E E,k D I E,k E E Q,k E K F,k G B R,k J D J,k E R F]),
  ([P G I O,P A B D,P D F L],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k L E E,k L E I,k L E L,k B G J,k A A J,k E E B,k E E Q,k G S L,k A K B,k D B R,k D O M,k F J R,k J G F,k A M J,k F J T,k F I G,k A K J,k A D L,k B K Q,k D R O,k J I D,k E F K,k F K I,k B M R,k I R R,k F F G,k E B L,k B M I,k D Q J,k D Q B,k L E F,k A M L,k I L Q,k I R B,k F K O,k D A G,k L E M,k I R F,k L E O,k I A B,k D E Q,k E G B,k E G F,k I R K,k J A F,k E R F,k G S E,k G B M]), ([P B D F,P F G I,P A B D,P D F L],[k A A D,k A A I,k A A K,k A A L,k A A M,k K I O,k L E E,k E G F,k L E Q,k E E Q,k A O R,k D O L,k D O S,k D Q F,k I K R,k D M K,k I T S,k J A D,k D E G,k E G A,k J J Q,k G R O,k D S K]),
  ([P F G I,P A B D,P D F L],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K A S,k K I O,k K Q I,k L E E,k L E Q,k L E R,k A A J,k E E B,k E E Q,k D O L,k D O S,k A S D,k D Q G,k D Q I,k F I G,k I K R,k E K D,k D R E,k B M T,k I R R,k D E Q,k F F S,k F G A,k F G I,k F G M,k J G D,k J J Q,k D S K,k G K E,k D G R,k J D K,k J E R,k E F K,k E F Q,k J K B,k K Q T,k D Q A]), ([P M O Q,P L M Q,N F G I,N G I O,P A B D,P I M O,P L M O],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k L E E,k D D E,k D I G,k D T D,k D T J,k E B Q,k E E Q,k E F R,k B R S,k F L A,k J K B,k A D A,k F Q I,k E G T,k I K Q,k I K R,k I Q S,k B R R,k E O D,k F J K,k E L A,k B O B,k A F J,k D D R,k J O I,k A G D,k G Q O,k D E T,k F R L,k D J D,k F I E,k G Q L,k D S G,k K R I,k G G E,k B T K]),
  ([P K M O,N B D G,N G I O,N F G I],[k A A A,k A A I,k A A L,k A A M,k A A Q,k K I O,k I R A,k J G F,k E B Q,k E E Q,k I K Q,k I Q S,k D B O,k D G B,k D M R,k G D S,k K M O,k I A J]), ([P L M O,N G I O,N F G I,P A B D],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k L E E,k D D E,k D T D,k D T E,k D T J,k E B Q,k E E B,k E E Q,k E F R,k A D A,k E G T,k I K Q,k B Q M,k I K R,k I Q S,k L F A,k D D R,k B O E,k E F K,k B R S,k E R F,k F L F,k F Q I,k L E T,k B R R,k G R J,k D Q A,k F J M,k G B S,k G B T,k F R L,k D J B,k D J D,k J I B,k G Q S,k J O I,k K R I,k F J K,k B T K,k J J Q,k G K M,k D S K]),
  ([P A B D,P D F L],[k A A A,k A A D,k A A E,k A A I,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k L E E,k L E Q,k L E S,k E E B,k E E Q,k D O L,k D O S,k D D D,k L F B,k B R B,k I K R,k I Q R,k A D A,k B L I,k J D J,k J G D,k B Q T,k D Q A,k E K S,k E M T,k F J D,k F J F,k E F G,k F J Q,k J K E,k D S K,k G K M,k K L M,k B T K,k K R I]), ([P D F L],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k L E E,k L F D,k E E B,k E E Q,k E F R,k D O L,k D O S,k A B B,k A B G,k B S L,k K S S,k A F O,k E T B,k A D G,k G T S,k I A J,k E L I,k B T K,k B T A,k E S B,k E S E,k G L E,k J G D,k J J Q,k A S D,k D Q I,k A J L,k D S K,k E B L,k D R E,k B M S,k G I M,k G L D,k E S I,k D Q A,k D Q J,k J K B,k J K T,k E F K,k E K O,k J D K,k J A A,k D K Q,k G K E,k I Q S,k E K D]),
  ([N A B D],[k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k K Q I,k L F E,k B S M,k D S Q,k E E B,k D O S,k G O I,k G S A,k B T A,k E K L,k G F Q]), ([N J K M,N G I O],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k L E E,k L F E,k L F F,k J G E,k B Q K,k D S Q,k E D I,k E D L,k E E B,k E E Q,k E F R,k A S D,k D O S,k G O I,k B Q J,k A T R,k J I L,k B G B,k B O E,k I K R,k D R E,k E G T,k B Q T,k D O Q,k I K S,k D G R,k D R R,k D S A,k A G F,k F J F,k D E K,k D F J,k J G S,k G S A,k I A S,k E R A,k J D D,k G A A,k F R K,k B T L,k G E K,k G J E,k E G S,k I F Q]),
  ([P L M O,P B D F,P M O Q,P D E J],[k A A B,k A A D,k A A I,k A A L,k A A M,k A A Q,k A A R,k K I O,k L E E,k L F E,k L F F,k B Q O,k E F R,k D O K,k D O S,k F O M,k J M R,k G O I,k F Q I,k E G T,k G Q A,k G Q B,k F J F,k A G F,k D S F,k D Q A,k D F L,k J G T,k J K B,k F J K,k I F M,k J O I,k E G S,k D S G,k J D D,k I A T]), ([P B D F,P D E J,P I O Q,P M O Q],[k A A A,k A A D,k A A E,k A A I,k A A L,k A A M,k A A R,k K I O,k L E E,k L F E,k L F F,k L F I,k E E Q,k D O L,k D O S,k F J R,k B L I,k J G D,k A M J,k A S D,k D Q A,k F J D,k G Q J,k A L B,k D R E,k E F G,k E G J,k F J Q,k J A I,k J K E,k G R K,k D S K])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N G I O],[k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k K I O,k L E E,k L F E,k L F G,k E D I,k E E Q,k D O S,k J D K,k I K R,k A M J,k E F K,k D E G,k A L B,k L F J,k D E Q,k D F A,k I S D,k F O M,k K J E]), ([N B D F],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A M,k A A R,k K I O,k L E E,k L F E,k L F K,k B K D,k E E B,k E E Q,k D G F,k D O M,k D O S,k F J R,k F Q G,k G E G,k A M J,k B K Q,k J I D,k F K I,k D S K,k I L D,k A T M,k D G S,k G E J]),
  ([N E J K],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A M,k A A Q,k A A R,k K I O,k L E E,k L F E,k L F F,k L F K,k L F L,k A S L,k D R T,k E E B,k A K B,k G O I,k E I B,k F J R,k G S B,k D R F,k A G F,k D R O,k J I D,k J A K,k G O G,k A T A,k D F K,k D S D,k E G J,k D O Q,k D O R,k G Q I,k J I F,k J L B,k J G D,k D R R,k J Q I]), ([P J K M],[k A A A,k A A I,k A A L,k A A M,k A A R,k K I O,k L E E,k L F E,k L F F,k L F K,k L F L,k L F M,k J G F,k E E B,k E E Q,k A K B,k G S B,k I J L,k E F K,k I L I,k J A K,k G Q B,k E G J,k F O M,k G Q I,k J G D]),
  ([],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k K I O,k L E E,k L F E,k L F F,k L F K,k L F L,k L F O,k B K D,k A A J,k E E B,k E E Q,k D O L,k F J R,k G S B,k B K B,k F J T,k B O B,k F O S,k J A M,k G O G,k B M R,k B K M,k E G M,k D O Q,k D Q J,k G S S,k J I F,k D Q D,k E E M,k J L D,k J L J,k J D B,k I F O,k E G S])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))) (.node (.node (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15))) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))) (.node (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21))) (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.leaf rs25)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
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
  have he9 : EvalCl fn [P K O Q] := ⟨P K O Q, List.Mem.head _, p9.1⟩
  have he10 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p9.2⟩
  have he11 : EvalCl fn [N G J K,N M O R] := by by_contra hne; exact p10 ⟨(by cases hv : fn 5 7 8 <;> first | rfl | exact absurd ⟨N G J K, by simp, hv⟩ hne), (by cases hv : fn 10 11 13 <;> first | rfl | exact absurd ⟨N M O R, by simp, hv⟩ hne)⟩
  have he12 : EvalCl fn [N G J K] := ⟨N G J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 5 7 8 <;> first | rfl | exact absurd hv p11⟩
  have he13 : EvalCl fn [N D G I] := ⟨N D G I, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 2 5 6 <;> first | rfl | exact absurd hv p12⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4.main
