import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H4`

Verified kernel-checked V16 Trie-LRAT refutation (1753 original clauses, 249
learned clauses, 8355 unit-propagation hints, max 103 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [N K O Q,N O Q R], [N K O Q], [N K O R], [N M O R,N E F G], [N M O R], [N B D F]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m2F A B D F, .m3F A B D F, .m3F A B D G, .m2F A B E F, .m1F A B F L, .m3T A D F G, .m1F A D F I,
  .m1F A D F L, .m2F A D F L, .m3F A D F L, .m1T A D I J, .m1F A D I L, .m3T A E F G, .m3T A E F J, .m3T A E F M,
  .m3T A E F O, .m3T A E G J, .m3T A E G M, .m3T A E I J, .m3F A F I L, .m3F A I J K, .m1T B D E F, .m3T B D E F,
  .m1T B D E G, .m2F B D E G, .m3T B D E G, .m1T B D E I, .m3T B D E I, .m3T B D E J, .m1F B D F G, .m2T B D F G
]
private def sp1 : List (OrigSpec) := [
  .m3F B D F G, .m1F B D F I, .m2F B D F I, .m3F B D F I, .m1F B D F J, .m1F B D F K, .m1F B D F L, .m2F B D F L,
  .m3F B D F L, .m3T B D G J, .m1F B D I K, .m1T B D I K, .m1F B D I L, .m3F B F I Q, .m3F B G I L, .m1F B I J K,
  .m2F B I J K, .m1T D E F G, .m2F D E F I, .m3F D E F J, .m2F D E F K, .m2F D E F L, .m3F D E F L, .m2F D E F M,
  .m2F D E G I, .m2F D E G L, .m1T D E I J, .m2F D E I L, .m3T D E I L, .m2F D E I M, .m2F D E L M, .m1F D F G I
]
private def sp2 : List (OrigSpec) := [
  .m2F D F G I, .m2T D F G I, .m3F D F G I, .m2T D F G J, .m3T D F G J, .m1T D F G L, .m3F D F G L, .m3T D F G L,
  .m2T D F G O, .m1T D F I J, .m2T D F I J, .m3T D F I J, .m1F D F I K, .m1F D F I L, .m3F D F I L, .m3T D F I L,
  .m3T D F I M, .m3T D F J L, .m1F D F L M, .m2T D G I J, .m3T D G I J, .m2F D G I L, .m3F D G I L, .m3F D G L M,
  .m3F D I J K, .m2T D I J O, .m3T D I J O, .m2T D I K O, .m2F D I L M, .m3F D I L M, .m2T D I L O, .m3T D I L O
]
private def sp3 : List (OrigSpec) := [
  .m3F D I L Q, .m3T D J K O, .m3F D L M Q, .m2F E F G I, .m1T E F G J, .m2F E F G J, .m2T E F G J, .m2T E F G O,
  .m2T E F I J, .m1F E F I K, .m1T E F I K, .m2T E F J K, .m2T E F J O, .m3F E F K L, .m2T E F K O, .m3T E F K O,
  .m2T E F L M, .m3F E F L M, .m3T E F L M, .m1T E F L Q, .m1T E F M O, .m2T E F M O, .m1T E G I J, .m2T E G I J,
  .m3T E G I J, .m1T E G I K, .m1T E G J K, .m2T E G J K, .m1T E G J O, .m2T E G J O, .m3T E G J O, .m1T E I J K
]
private def sp4 : List (OrigSpec) := [
  .m2F E I J K, .m2F E I J L, .m2F E I J O, .m2T E I J O, .m3T E I J O, .m3F E I K L, .m1T E I K M, .m2T E I L O,
  .m2T E I M O, .m2F E J K L, .m1T E J K M, .m3T E J K M, .m1T E J K O, .m2T E J K O, .m3T E J K O, .m3T E J O R,
  .m3F E K M Q, .m2T E L M O, .m1F F G I J, .m2T F G I J, .m3T F G I J, .m1F F G I K, .m2F F G I K, .m3F F G I K,
  .m1F F G I L, .m2F F G I L, .m3F F G I L, .m1T F G I S, .m2F F G I S, .m3F F G I S, .m3F F G J K, .m2F F G J M
]
private def sp5 : List (OrigSpec) := [
  .m3F F G J M, .m2F F G K L, .m2F F G K M, .m1F F I J K, .m1T F I J K, .m2F F I J K, .m3F F I J K, .m2F F I J L,
  .m2F F I J M, .m2F F I K L, .m3F F I K L, .m2F F I K M, .m1F F I L M, .m2F F I L M, .m2T F I L M, .m3F F I L M,
  .m3T F I L M, .m3F F I L Q, .m2F F I L S, .m3F F I L S, .m3F F I M S, .m2F F I Q S, .m2F F J K L, .m3F F J K L,
  .m1T F J K O, .m2F F J O R, .m2T F K L M, .m2F F K L T, .m3F F K L T, .m1F F K M Q, .m3F F K M Q, .m2F F K M S
]
private def sp6 : List (OrigSpec) := [
  .m3F F K M S, .m2F F K Q S, .m2T F L M O, .m3F F L M Q, .m2F F L M S, .m3F F L M S, .m3F F L M T, .m3F F L Q S,
  .m2F F L S T, .m3F F L S T, .m1T G I J K, .m2F G I J K, .m1T G I J L, .m3T G I J M, .m2T G I J O, .m3T G I J O,
  .m1F G I K L, .m2F G I K L, .m3F G I K L, .m3T G I K L, .m1F G I K M, .m2F G I K M, .m2T G I K M, .m3F G I K M,
  .m2T G I K O, .m3T G I K O, .m2T G I L M, .m3F G I L M, .m3T G I L M, .m2T G I L O, .m3T G I L O, .m1F G I L S
]
private def sp7 : List (OrigSpec) := [
  .m2F G I L S, .m3F G I L S, .m2T G I M O, .m1F G I M Q, .m1F G I M S, .m2F G I M S, .m2F G I Q S, .m2F G J K L,
  .m3F G J K L, .m2F G J K M, .m1T G J K O, .m2T G J K O, .m3T G J K O, .m2F G J K Q, .m3F G J K Q, .m1T G J L M,
  .m1T G J M Q, .m2T G J O R, .m3T G J O R, .m1T G K L M, .m2T G K L M, .m3T G K L M, .m1F G K L O, .m2F G K L Q,
  .m2F G K L T, .m3F G K L T, .m2T G K M O, .m2F G K M Q, .m3F G K M Q, .m3F G L M Q, .m2F G L M S, .m3F G L M S
]
private def sp8 : List (OrigSpec) := [
  .m3T G M Q S, .m2F I J K L, .m3F I J K L, .m1F I J K M, .m2F I J K M, .m2T I J K M, .m3F I J K M, .m1F I J K O,
  .m2F I J K O, .m3F I J K O, .m1F I J K S, .m1F I J L M, .m2F I J L M, .m2F I J L S, .m1T I J M O, .m2F I J M Q,
  .m2F I J O Q, .m2T I K L M, .m3T I K L M, .m1F I K M O, .m2T I K M O, .m3T I K M O, .m3F I K M Q, .m2F I K M S,
  .m3F I K M S, .m2F I K O R, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1F I L M Q, .m2F I L M R, .m3F I L M R
]
private def sp9 : List (OrigSpec) := [
  .m1T I L M S, .m2F I L M S, .m3F I L M S, .m3F I L M T, .m3T I L O S, .m2F I L Q S, .m3F I L Q S, .m2F I L S T,
  .m2T I M Q R, .m3T I M Q S, .m2T I O Q R, .m3T I O Q R, .m1F J K L M, .m1F J K L O, .m2F J K L S, .m3F J K L S,
  .m2F J K L T, .m3F J K L T, .m2T J K M O, .m3F J K M O, .m1T J K M Q, .m2T J K M Q, .m3F J K M Q, .m1T J K O Q,
  .m2F J K O Q, .m2T J L M O, .m3T J L M Q, .m2F J L M S, .m3F J L M S, .m2F J M O R, .m2T J O Q R, .m2T K L M O
]
private def sp10 : List (OrigSpec) := [
  .m3T K L M O, .m1T K L M Q, .m2T K L M Q, .m3T K L M Q, .m3T K L M R, .m1T K L M S, .m2T K L O Q, .m2T K L Q R,
  .m1T K L Q S, .m2F K L Q S, .m3F K L Q S, .m1F K M O Q, .m2T K M O Q, .m1F K M Q R, .m2T K M Q R, .m3T K M Q R,
  .m2T K M R T, .m2F K O Q R, .m2F K O R S, .m3F K O R S, .m2T K Q R T, .m1F L M O Q, .m3F L M O Q, .m2F L M O R,
  .m3F L M O R, .m1F L M Q R, .m2F L M Q S, .m2F L M S T, .m3F L M S T, .m3T L O Q R, .m2F L O R S, .m3F L Q R T
]
private def sp11 : List (OrigSpec) := [
  .m2F L Q S T, .m1T M O Q R, .m2F M O Q R, .m3T M O Q R, .m2F M O R S, .m3F M O R S, .m2F M Q R S, .m3F M Q R S,
  .m2F M Q R T, .m2T M Q R T, .m3F M Q R T, .m3T M Q R T, .m2F M Q S T, .m2T M Q S T, .m3F M Q S T, .m2T O Q R T,
  .m3T O Q R T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K,
  .k5 A B D E M, .k5 A B D E O, .k5 A B D G I, .k5 A B D G J, .k5 A B D G M, .k5 A B D G O, .k5 A B D I J, .k5 A B D I K
]
private def sp12 : List (OrigSpec) := [
  .k5 A B D J O, .k5 A B D K O, .k5 A B D L M, .k5 A B D L O, .k5 A B E G J, .k5 A B E G O, .k5 A B E I J, .k5 A B E J O,
  .k5 A B E K O, .k5 A B F G J, .k5 A B F G O, .k5 A B F J O, .k5 A B G I J, .k5 A B I L O, .k5 A D E G J, .k5 A D F G J,
  .k5 A D F G O, .k5 A D F I J, .k5 A D F J O, .k5 A D F K O, .k5 A D G I J, .k5 A D G J O, .k5 A D G M O, .k5 A D I J O,
  .k5 A D I K O, .k5 A D I L O, .k5 A D J K O, .k5 A E F I J, .k5 A E F K O, .k5 A E G I J, .k5 A E G J O, .k5 A E G K O
]
private def sp13 : List (OrigSpec) := [
  .k5 A E G M O, .k5 A E J K M, .k5 A E J K O, .k5 A E J M O, .k5 A E J O R, .k5 A E M O Q, .k5 A E O Q R, .k5 A F G I J,
  .k5 A F I J M, .k5 A F I J O, .k5 A F I L O, .k5 A F I M O, .k5 A F L M O, .k5 A F L M Q, .k5 A G I J O, .k5 A I L M O,
  .k5 B D E F J, .k5 B D E F K, .k5 B D E G J, .k5 B D E G K, .k5 B D E G O, .k5 B D E I J, .k5 B D E J K, .k5 B D E J L,
  .k5 B D E J M, .k5 B D E J O, .k5 B D E K M, .k5 B D E K O, .k5 B D E L M, .k5 B D E L O, .k5 B D E M O, .k5 B D E O R
]
private def sp14 : List (OrigSpec) := [
  .k5 B D G I J, .k5 B D G I K, .k5 B D G J O, .k5 B D G K M, .k5 B D G K O, .k5 B D G L O, .k5 B D G O R, .k5 B D I J O,
  .k5 B D I J R, .k5 B D I K O, .k5 B D I L O, .k5 B D I O R, .k5 B D J K M, .k5 B D J K O, .k5 B D J M O, .k5 B D J O R,
  .k5 B D K M O, .k5 B E G K O, .k5 B E I K O, .k5 B E I M O, .k5 B E I O R, .k5 B F G I J, .k5 B F G I K, .k5 B F G J O,
  .k5 B F G K O, .k5 B F G M O, .k5 B F G O R, .k5 B F I J O, .k5 B F I L O, .k5 B F I M O, .k5 B F I O R, .k5 B F J K O
]
private def sp15 : List (OrigSpec) := [
  .k5 B F K M O, .k5 B F L M O, .k5 B I K M O, .k5 B I L M O, .k5 B I M Q T, .k5 B J K M O, .k5 B J K M Q, .k5 D E G J O,
  .k5 D F G I J, .k5 D F G I K, .k5 D F G J K, .k5 D F G J M, .k5 D F G J O, .k5 D F G J R, .k5 D F G K M, .k5 D F G K O,
  .k5 D F G L M, .k5 D F G L O, .k5 D F G M O, .k5 D F G O R, .k5 D F I J M, .k5 D F I J O, .k5 D F I J Q, .k5 D F I K M,
  .k5 D F I K O, .k5 D F I L M, .k5 D F I L O, .k5 D F I L S, .k5 D F I M O, .k5 D F J K M, .k5 D F J K O, .k5 D F J L M
]
private def sp16 : List (OrigSpec) := [
  .k5 D F J L O, .k5 D F J M O, .k5 D F J O R, .k5 D F K M O, .k5 D F K M S, .k5 D F K O T, .k5 D F L M O, .k5 D F L M Q,
  .k5 D F M O Q, .k5 D F M Q T, .k5 D G I J O, .k5 D G I K M, .k5 D G I K O, .k5 D G I L M, .k5 D G I L O, .k5 D G I O R,
  .k5 D G I Q R, .k5 D G J K M, .k5 D G J K O, .k5 D G J L M, .k5 D G J O R, .k5 D G K M O, .k5 D G K Q R, .k5 D G L M O,
  .k5 D I J M O, .k5 D I K M O, .k5 D I K M Q, .k5 D I L M O, .k5 D I L O Q, .k5 D I L O R, .k5 D J K M O, .k5 D J K M Q
]
private def sp17 : List (OrigSpec) := [
  .k5 D J K Q R, .k5 D J L M O, .k5 D J O R T, .k5 D L M Q T, .k5 D L M S T, .k5 D L Q R T, .k5 E F G I J, .k5 E F G J M,
  .k5 E F G J O, .k5 E F G K O, .k5 E F G L O, .k5 E F I J M, .k5 E F I J O, .k5 E F I K M, .k5 E F I K O, .k5 E F I L M,
  .k5 E F I L O, .k5 E F J K M, .k5 E F J K O, .k5 E F J K Q, .k5 E F J L O, .k5 E F J O R, .k5 E F K L M, .k5 E F K M O,
  .k5 E F L M Q, .k5 E F M O Q, .k5 E F O R T, .k5 E F Q R T, .k5 E G I J M, .k5 E G I J O, .k5 E G I J R, .k5 E G I K M
]
private def sp18 : List (OrigSpec) := [
  .k5 E G I K O, .k5 E G I K R, .k5 E G I L M, .k5 E G I L O, .k5 E G I M O, .k5 E G I O Q, .k5 E G I O R, .k5 E G I Q R,
  .k5 E G J K M, .k5 E G J K O, .k5 E G J K Q, .k5 E G J M O, .k5 E G J O Q, .k5 E G J O R, .k5 E G J Q R, .k5 E G K L M,
  .k5 E G K M O, .k5 E G K Q R, .k5 E G L M O, .k5 E G M O Q, .k5 E G M O T, .k5 E G M Q R, .k5 E G O Q R, .k5 E G O R T,
  .k5 E G Q R T, .k5 E I J M O, .k5 E I J O R, .k5 E I J Q R, .k5 E I K M O, .k5 E I K M Q, .k5 E I K Q R, .k5 E I L M O
]
private def sp19 : List (OrigSpec) := [
  .k5 E I M O Q, .k5 E I O Q R, .k5 E I O R T, .k5 E J K M O, .k5 E J K M Q, .k5 E J K M R, .k5 E J K O T, .k5 E J K Q R,
  .k5 E J K R T, .k5 E J M O Q, .k5 E J M O T, .k5 E J M Q R, .k5 E J O Q R, .k5 E J O Q S, .k5 E J O Q T, .k5 E J O R T,
  .k5 E J Q R T, .k5 E J R S T, .k5 E K L M O, .k5 E K L M Q, .k5 E K L M R, .k5 E K M Q R, .k5 E K M R T, .k5 E K Q S T,
  .k5 E M O Q T, .k5 E M Q S T, .k5 E O Q R T, .k5 E O Q S T, .k5 F G I J M, .k5 F G I J O, .k5 F G I J R, .k5 F G I K M
]
private def sp20 : List (OrigSpec) := [
  .k5 F G I K O, .k5 F G I L M, .k5 F G I L O, .k5 F G I M O, .k5 F G J K O, .k5 F G K M O, .k5 F G K Q R, .k5 F G L M O,
  .k5 F G L Q R, .k5 F G M S T, .k5 F I K M O, .k5 F I K M Q, .k5 F I K Q R, .k5 F I L M O, .k5 F I L Q T, .k5 F I M O Q,
  .k5 F J K M O, .k5 F J L M O, .k5 F K L M O, .k5 F K L M Q, .k5 F K L M R, .k5 F L M Q T, .k5 F L Q R T, .k5 G I J M O,
  .k5 G I J M Q, .k5 G I J O Q, .k5 G I J O R, .k5 G I J Q R, .k5 G I K L M, .k5 G I K M O, .k5 G I K Q R, .k5 G I L M O
]
private def sp21 : List (OrigSpec) := [
  .k5 G I L M Q, .k5 G I L M T, .k5 G I L O R, .k5 G I L S T, .k5 G I M Q R, .k5 G I O Q R, .k5 G I Q R T, .k5 G J K M O,
  .k5 G J K M Q, .k5 G J K O T, .k5 G J K Q R, .k5 G J K R T, .k5 G J L M O, .k5 G J M O Q, .k5 G J M O T, .k5 G J M Q R,
  .k5 G J O Q R, .k5 G J O Q T, .k5 G J O R T, .k5 G J Q R T, .k5 G J R S T, .k5 G K L M O, .k5 G K L M Q, .k5 G K L M R,
  .k5 G K L Q R, .k5 G K M O Q, .k5 G K M O T, .k5 G K M Q R, .k5 G K M S T, .k5 G K Q R T, .k5 G K Q S T, .k5 G O Q R T
]
private def sp22 : List (OrigSpec) := [
  .k5 I K L M O, .k5 I K L M Q, .k5 I K L M R, .k5 I K M O Q, .k5 I K M O S, .k5 I K M Q R, .k5 I K Q R T, .k5 I L M O S,
  .k5 I L M Q T, .k5 I L M R T, .k5 I L M S T, .k5 I L O Q R, .k5 I L Q R T, .k5 I M Q R T, .k5 I M Q S T, .k5 J K M O Q,
  .k5 J K M O T, .k5 J K M Q R, .k5 J K M R T, .k5 J K M S T, .k5 J K Q R T, .k5 J K Q S T, .k5 J L M O Q, .k5 J L M R T,
  .k5 J L Q R T, .k5 J M O Q T, .k5 J M Q R T, .k5 J M Q S T, .k5 J M R S T, .k5 J O Q R T, .k5 K L M O Q, .k5 K L M O S
]
private def sp23 : List (OrigSpec) := [
  .k5 K L M Q R, .k5 K L M Q T, .k5 K L M R T, .k5 K L Q R T, .k5 K M Q R T, .k5 K M Q S T, .k5 M O Q R T, .k6 A B D F G I,
  .k6 A B D F G L, .k6 A B D F G Q, .k6 A B D F G S, .k6 A B D F G T, .k6 A B D F I L, .k6 A B D F I M, .k6 A B D F I Q, .k6 A B D F I S,
  .k6 A B D F I T, .k6 A B D F J K, .k6 A B D F J L, .k6 A B D F J M, .k6 A B D F J O, .k6 A B D F K L, .k6 A B D F K S, .k6 A B D F L M,
  .k6 A B D F L O, .k6 A B D F L Q, .k6 A B D F L R, .k6 A B D F L S, .k6 A B D F L T, .k6 A B D F M S, .k6 A B D F Q R, .k6 A B D F Q S
]
private def sp24 : List (OrigSpec) := [
  .k6 A B D F Q T, .k6 A B D F S T, .k6 A B D G I K, .k6 A B D G I L, .k6 A B D G J L, .k6 A B D G K L, .k6 A B D G L M, .k6 A B D G L S,
  .k6 A B D I K L, .k6 A B D I L M, .k6 A B D I L Q, .k6 A B D I L S, .k6 A B D I M S, .k6 A B D J K L, .k6 A B D L M S, .k6 A B D L Q S,
  .k6 A B E I K L, .k6 A B E I L T, .k6 A B F G K L, .k6 A B F G S T, .k6 A B F I K L, .k6 A B F I S T, .k6 A B F L M S, .k6 A B F L S T,
  .k6 A B F Q S T, .k6 A B G L M S, .k6 A B I M R S, .k6 A B L M Q R, .k6 A B L M Q S, .k6 A B L Q R S, .k6 A B L Q S T, .k6 A D E I K L
]
private def sp25 : List (OrigSpec) := [
  .k6 A D E K L S, .k6 A D F G I T, .k6 A D F G K L, .k6 A D F G L S, .k6 A D F G L T, .k6 A D F G S T, .k6 A D F I Q T, .k6 A D F I S T,
  .k6 A D F J L S, .k6 A D F J L T, .k6 A D F L Q S, .k6 A D F L S T, .k6 A D G K L S, .k6 A D G K M S, .k6 A D G K Q S, .k6 A D G L Q S,
  .k6 A D G L S T, .k6 A D I K M S, .k6 A D I L M Q, .k6 A D I L M S, .k6 A D I L R S, .k6 A D I L S T, .k6 A D I Q R S, .k6 A D L M Q S,
  .k6 A D L M S T, .k6 A E F G I S, .k6 A E F G I T, .k6 A E F G L S, .k6 A E F G L T, .k6 A E F G M S, .k6 A E F G Q S, .k6 A E F G Q T
]
private def sp26 : List (OrigSpec) := [
  .k6 A E F G S T, .k6 A E F I Q S, .k6 A E F I S T, .k6 A E F J K L, .k6 A E F J L S, .k6 A E F K L S, .k6 A E F L M Q, .k6 A E F L M S,
  .k6 A E F L S T, .k6 A E F O R S, .k6 A E G I K L, .k6 A E G I L S, .k6 A E G I L T, .k6 A E G I M S, .k6 A E G I Q S, .k6 A E G I S T,
  .k6 A E G J L T, .k6 A E G L Q S, .k6 A F G I L S, .k6 A F G L Q S, .k6 A F I K L S, .k6 A F I L M Q, .k6 A F I L M S, .k6 A F I L Q S,
  .k6 A F I L S T, .k6 A F L M Q S, .k6 A F L M R S, .k6 A F L M S T, .k6 A F L Q R S, .k6 A F L Q S T, .k6 A G I K L T, .k6 A G I K M Q
]
private def sp27 : List (OrigSpec) := [
  .k6 A G I K M S, .k6 A G I L M S, .k6 A G I L Q S, .k6 A G I L S T, .k6 A G L M O R, .k6 A G L M Q S, .k6 A G L M R S, .k6 A G L M S T,
  .k6 A G L Q R S, .k6 A I J K L S, .k6 A I J L M S, .k6 A I K O R S, .k6 A I L M Q S, .k6 A I L M R S, .k6 A I L M S T, .k6 A I L Q R S,
  .k6 A L M O R S, .k6 A L M Q R S, .k6 A L M Q S T, .k6 B D F G I L, .k6 B D F G I M, .k6 B D F G I Q, .k6 B D F G I S, .k6 B D F G K L,
  .k6 B D F G L M, .k6 B D F G L Q, .k6 B D F G L S, .k6 B D F G L T, .k6 B D F G M Q, .k6 B D F G M S, .k6 B D F G Q S, .k6 B D F G S T
]
private def sp28 : List (OrigSpec) := [
  .k6 B D F I K L, .k6 B D F I K M, .k6 B D F I L M, .k6 B D F I L S, .k6 B D F I L T, .k6 B D F I M S, .k6 B D F I Q S, .k6 B D F I S T,
  .k6 B D F J K L, .k6 B D F J M S, .k6 B D F K L S, .k6 B D F K L T, .k6 B D F L M Q, .k6 B D F L M S, .k6 B D F L Q R, .k6 B D F L Q S,
  .k6 B D F L S T, .k6 B D F O R S, .k6 B D G I K L, .k6 B D G I L M, .k6 B D G I L S, .k6 B D G I L T, .k6 B D G I M S, .k6 B D G I S T,
  .k6 B D G J K L, .k6 B D G J L S, .k6 B D G K L S, .k6 B D G K M Q, .k6 B D G K M S, .k6 B D G L M S, .k6 B D G L Q S, .k6 B D G M Q S
]
private def sp29 : List (OrigSpec) := [
  .k6 B D I J K L, .k6 B D I K L S, .k6 B D I K M Q, .k6 B D I K M S, .k6 B D I K Q S, .k6 B D I L M S, .k6 B D I L Q S, .k6 B D I L R S,
  .k6 B D I L S T, .k6 B D I O R S, .k6 B D I Q R S, .k6 B D J K L S, .k6 B D J K M S, .k6 B D J L M S, .k6 B D K M Q S, .k6 B D L M O R,
  .k6 B D L M Q S, .k6 B D L M R S, .k6 B D L M S T, .k6 B D L Q R S, .k6 B D L Q S T, .k6 B E F G I L, .k6 B E F I K L, .k6 B E F J K L,
  .k6 B E F K L T, .k6 B E F L M S, .k6 B E G I K L, .k6 B E G I L Q, .k6 B E G I L S, .k6 B E G I L T, .k6 B E G I Q S, .k6 B E G I S T
]
private def sp30 : List (OrigSpec) := [
  .k6 B E G J K L, .k6 B E G J L S, .k6 B E G K Q S, .k6 B E I K L T, .k6 B E I L M S, .k6 B E I L Q S, .k6 B E I L S T, .k6 B E J K L S,
  .k6 B E K L S T, .k6 B E K Q R S, .k6 B F G I K L, .k6 B F G J K L, .k6 B F G L M Q, .k6 B G I K L S, .k6 B G I L M S, .k6 B G L M Q S,
  .k6 B I J K L S, .k6 B I J O R S, .k6 B I K O R S, .k6 B I K Q R S, .k6 B I L M R S, .k6 B I L Q R S, .k6 B L M O R S, .k6 B L M Q R S,
  .k6 B L M Q S T, .k6 D E F G I L, .k6 D E G I K L, .k6 D E G I L Q, .k6 D E G I L S, .k6 D E G I L T, .k6 D E G I Q S, .k6 D E G I S T
]
private def sp31 : List (OrigSpec) := [
  .k6 D E G J K L, .k6 D E G J K M, .k6 D E G J L S, .k6 D E G K L T, .k6 D E I J K L, .k6 D E I K L Q, .k6 D E I K L S, .k6 D E I K L T,
  .k6 D E I L M S, .k6 D E I L S T, .k6 D E I O R S, .k6 D E J K L Q, .k6 D E J K L S, .k6 D E J K L T, .k6 D E J L M Q, .k6 D E J O R S,
  .k6 D E K M O R, .k6 D E K O R S, .k6 D E L O R S, .k6 D E L Q R S, .k6 D E M O R S, .k6 D G I K L S, .k6 D G I Q R S, .k6 D G J K L S,
  .k6 D G L M Q S, .k6 D G M O R S, .k6 D I J K L S, .k6 D I K O R S, .k6 D I L M Q T, .k6 D I L M R S, .k6 D I L Q R S, .k6 D J K L Q S
]
private def sp32 : List (OrigSpec) := [
  .k6 D L M O R S, .k6 E G J K L S, .k6 E G K O R S, .k6 E I J K L S, .k6 E I J K L T, .k6 E J K L S T, .k6 E J M O R S, .k6 E K M O R S,
  .k6 E L M O R S, .k6 F G I K L Q, .k6 F G I K L S, .k6 F G I K L T, .k6 F G I K M Q, .k6 F G I K M R, .k6 F G I K M S, .k6 F G I K Q S,
  .k6 F G I L M Q, .k6 F G I L M S, .k6 F G I L Q S, .k6 F G I L S T, .k6 F G I M Q S, .k6 F G I M R S, .k6 F G I Q R S, .k6 F G I Q S T,
  .k6 F G J K L Q, .k6 F G J K L S, .k6 F G J K L T, .k6 F G J K M S, .k6 F G K M Q S, .k6 F G K O R S, .k6 F G K Q R S, .k6 F G L M Q S
]
private def sp33 : List (OrigSpec) := [
  .k6 F G L M R S, .k6 F G L M S T, .k6 F G L Q R S, .k6 F I J K L S, .k6 F I J K L T, .k6 F I J K M Q, .k6 F I J K M S, .k6 F I J K Q S,
  .k6 F I J L M S, .k6 F I J O R S, .k6 F I K L Q S, .k6 F I K M Q T, .k6 F I K M R S, .k6 F I K O R S, .k6 F I K Q R S, .k6 F I L M Q S,
  .k6 F I L M Q T, .k6 F I L M R S, .k6 F I L M S T, .k6 F I L Q R S, .k6 F I M O R S, .k6 F I M Q R S, .k6 F J K M R S, .k6 F J K O R S,
  .k6 F K M O R S, .k6 F K O Q R S, .k6 F K O R S T, .k6 F L M O R S, .k6 F L M Q R S, .k6 F L M Q S T, .k6 F L M R S T, .k6 G I K L Q S
]
private def sp34 : List (OrigSpec) := [
  .k6 G I K L S T, .k6 G I K M O R, .k6 G I K M Q T, .k6 G I K M R S, .k6 G I K O R S, .k6 G I K Q R S, .k6 G I L M Q S, .k6 G I L M R S,
  .k6 G I L M S T, .k6 G I L Q R S, .k6 G I M Q R S, .k6 G J K L Q S, .k6 G J K L S T, .k6 G J K M O R, .k6 G J K M Q S, .k6 G J K O R S,
  .k6 G J M O R S, .k6 G J O Q R S, .k6 G K M O R S, .k6 G K M Q R S, .k6 G K O R S T, .k6 G L M O R S, .k6 G L M Q R S, .k6 G L M Q S T,
  .k6 G L M R S T, .k6 I J K L Q S, .k6 I J K L R S, .k6 I J K L S T, .k6 I J K M O R, .k6 I J K M Q R, .k6 I J K M Q S, .k6 I J K M Q T
]
private def sp35 : List (OrigSpec) := [
  .k6 I J K M R S, .k6 I J K O Q R, .k6 I J K O R S, .k6 I J K Q R S, .k6 I J L M Q S, .k6 I J L M R S, .k6 I J L M S T, .k6 I J L O R S,
  .k6 I J L Q R S, .k6 I J M O R S, .k6 I J M Q R S, .k6 I J O Q R S, .k6 I K M O R S, .k6 I K M Q R S, .k6 I K O Q R S, .k6 I K O R S T,
  .k6 I L M Q R S, .k6 I L M Q S T, .k6 I L M R S T, .k6 K M O Q R S, .k6 K O Q R S T, .k6 L M O Q R S, .k6 L M O R S T, .j44 A I B D E G,
  .j35 A I F B D G, .j35 A I G B D F, .j44 A J B D E G, .j44 A J F G B D, .j44 A J F I B D, .j44 A J F I E G, .j44 A J G I B D, .j35 A J I B D F
]
private def sp36 : List (OrigSpec) := [
  .j35 A J I B D G, .j44 A K B D E G, .j44 A K F G B D, .j35 A K I B D F, .j35 A L B D F I, .j35 A L B E F K, .j35 A L B E G I, .j35 A L B E G K,
  .j35 A L B E J K, .j35 A L F B D G, .j35 A L F B D I, .j35 A L F B E I, .j35 A L F E G I, .j35 A L F E I K, .j35 A L G B D F, .j35 A L I B D F,
  .j35 A L I D F G, .j35 A L I E J K, .j35 A M L B D F, .j35 A M L B D K, .j35 A M L B D L, .j35 A M L D F K, .j35 A M L F G K, .j35 A M L F I K,
  .j35 A M L G I K, .j35 A M L I J K, .j44 B I D E D F, .j44 B J D E D F, .j44 B J D E E F, .j44 B J G I D F, .j44 B J G I E F, .j35 B J I D F G
]
private def sp37 : List (OrigSpec) := [
  .j35 B J I E F G, .j44 B L D E J K, .j44 B L F G D F, .j44 B L F G E K, .j35 B L D D F I, .j35 B L F E G J, .j35 B L F E I K, .j35 B L G D F I,
  .j35 B L G F J K, .j35 B L I D F G, .j35 B L I D F K, .j35 B L I D G K, .j35 B L I E F J, .j44 B M I L D K, .j35 B M L D F G, .j35 B M L D F I,
  .j35 B M L D F J, .j35 B M L D F K, .j35 B M L D G I, .j35 B M L D G K, .j35 B M L D I K, .j35 B M L D J K, .j35 B M L E F I, .j35 B M L E G I,
  .j35 B M L E G J, .j35 B M L E G K, .j35 B M L G I K, .j35 B M L I J K, .j35 B Q L D G K, .j35 B Q L D K M, .j35 B Q L E G K, .j44 D J F I E G
]
private def sp38 : List (OrigSpec) := [
  .j44 D J G I E F, .j35 D J I E F G, .j44 D K F G E J, .j44 D K F I E J, .j44 D K F I G J, .j44 D K G I E J, .j35 D K F E G J, .j44 D L F G E K,
  .j44 D L F G J K, .j44 D L I J F I, .j35 D L F E G I, .j35 D L F E G K, .j35 D L F E I K, .j35 D L F E J K, .j35 D L F G I K, .j35 D L F G J K,
  .j35 D L F I J K, .j35 D L G E F I, .j35 D L G E F J, .j35 D L G E I K, .j35 D L G E J K, .j35 D L I E F G, .j35 D L I E F J, .j35 D L I E F K,
  .j35 D L I E G J, .j35 D L I E G K, .j35 D L I E J K, .j35 D L I G J K, .j35 D L I I J K, .j44 D M F I E G, .j44 D M F I J K, .j44 D M F K E G
]
private def sp39 : List (OrigSpec) := [
  .j44 D M F L E I, .j44 D M F L E K, .j44 D M F L G I, .j44 D M F L G K, .j44 D M F L J K, .j44 D M G I E K, .j44 D M G L E K, .j44 D M I K E F,
  .j44 D M I K E G, .j35 D M F E F K, .j35 D M F E G I, .j35 D M F E G K, .j35 D M F E I K, .j35 D M F G I L, .j35 D M L E F G, .j35 D M L E F I,
  .j35 D M L E F K, .j35 D M L E G I, .j35 D M L E G J, .j35 D M L E G K, .j35 D M L E I K, .j35 D M L E J K, .j35 D M L G I K, .j35 D M L I J K,
  .j44 D O F I E G, .j44 D O F I E J, .j44 D O F K E F, .j44 D O F K E G, .j44 D O F K E I, .j44 D O F K E J, .j44 D O F K I J, .j44 D O F L E F
]
private def sp40 : List (OrigSpec) := [
  .j44 D O F M E F, .j44 D O F M E G, .j44 D O F M G I, .j44 D O G I E J, .j44 D O G K E J, .j44 D O I J E F, .j44 D O I J E G, .j44 D O I K E G,
  .j44 D O I K E J, .j44 D O I L E F, .j44 D O I L E G, .j44 D O I L E I, .j44 D O I L E J, .j44 D O I L E K, .j44 D O J K E G, .j44 D O K M E I,
  .j44 D O K M E J, .j44 D O L M E F, .j44 D O L M E G, .j44 D O L M E J, .j44 D Q F G E O, .j44 D Q F J E O, .j44 D Q F K G O, .j44 D Q F K I O,
  .j44 D Q F K J O, .j44 D Q F L E O, .j44 D Q F L G M, .j44 D Q F L J M, .j44 D Q F L K M, .j44 D Q F M E K, .j44 D Q F M G I, .j44 D Q F M G K
]
private def sp41 : List (OrigSpec) := [
  .j44 D Q F M G O, .j44 D Q F M I J, .j44 D Q F M J K, .j44 D Q F M J O, .j44 D Q G I E O, .j44 D Q G K E J, .j44 D Q G K E O, .j44 D Q G L E M,
  .j44 D Q G L E O, .j44 D Q G L K M, .j44 D Q I J E O, .j44 D Q I K E O, .j44 D Q I L E O, .j44 D Q I M G K, .j44 D Q J K E G, .j44 D Q J K E O,
  .j44 D Q J L E O, .j44 D Q K M E O, .j44 D Q L M E O, .j44 D Q L M G K, .j44 D Q L M G O, .j44 D Q L M J O, .j35 D Q F E G O, .j35 D Q F E I L,
  .j35 D Q F E I M, .j35 D Q F E I O, .j35 D Q F G I L, .j35 D Q F G I M, .j35 D Q F G K M, .j35 D Q F G L M, .j35 D Q F I K M, .j35 D Q F J K M
]
private def sp42 : List (OrigSpec) := [
  .j35 D Q I E G K, .j35 D Q I E J M, .j35 D Q I E K M, .j35 D Q L E G I, .j35 D Q L E G J, .j35 D Q L E G O, .j35 D Q L E I K, .j35 D Q L E J K,
  .j35 D Q L E J O, .j35 D Q L I J M, .j35 D Q L I J O, .j44 D S F I I L, .j35 D S F E G I, .j35 D S F E I L, .j35 D S F E I M, .j35 D S F E L M,
  .j35 D S F G I L, .j35 D S F G I M, .j35 D S F G K M, .j35 D S F G K Q, .j35 D S F I L M, .j35 D S F J K L, .j35 D S F J K M, .j35 D S F J K Q,
  .j44 E L F J J K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L I G J K, .j44 E M F K G J, .j44 E M F L I K, .j44 E M F L J K, .j35 E M L G J K
]
private def sp43 : List (OrigSpec) := [
  .j35 E M L I J K, .j44 E O F I G J, .j44 E O F K G J, .j44 E O F K I J, .j44 E O I L J K, .j44 E Q F K G O, .j44 E Q F K J O, .j44 E Q F L G O,
  .j44 E Q F L J O, .j44 E Q G I J O, .j44 E Q G L J O, .j44 E Q G L K O, .j44 E Q G L M O, .j44 E Q I K G O, .j44 E Q I L G O, .j44 E Q I L J O,
  .j44 E Q I M J K, .j44 E Q I M J O, .j44 E Q J K G O, .j44 E Q K M J O, .j44 E Q L M G K, .j44 E R F J J O, .j44 E R I O G J, .j44 E S K M O R,
  .j35 F L I G J K, .j35 F L K G I K, .j44 F M G L I K, .j44 F M G L J K, .j44 F M I L G K, .j44 F M I L J K, .j35 F M I G I L, .j35 F M L G I K
]
private def sp44 : List (OrigSpec) := [
  .j35 F M L G J K, .j35 F M L I J K, .j44 F O I K G J, .j44 F O I L G I, .j44 F O K M G I, .j44 F O K M G J, .j44 F O L M G I, .j44 F O L M G J,
  .j44 F O L M I J, .j44 F Q G K J O, .j44 F Q G L I K, .j44 F Q G L I M, .j44 F Q G L I O, .j44 F Q G L J K, .j44 F Q G L J M, .j44 F Q G L J O,
  .j44 F Q G L K M, .j44 F Q G M J K, .j44 F Q G M J O, .j44 F Q I L G K, .j44 F Q I L G M, .j44 F Q I L G O, .j44 F Q I L J K, .j44 F Q I L J M,
  .j44 F Q I L J O, .j44 F Q I L K M, .j44 F Q I M G J, .j44 F Q I M G K, .j44 F Q I M G O, .j44 F Q I M J K, .j44 F Q I M J O, .j44 F Q J L G M
]
private def sp45 : List (OrigSpec) := [
  .j44 F Q J L G O, .j44 F Q J M G K, .j44 F Q L M G J, .j44 F Q L M G K, .j44 F Q L M G O, .j44 F Q L M I K, .j44 F Q L M I O, .j44 F Q L M J K,
  .j44 F Q L M J O, .j44 F Q L M K O, .j35 F Q G I K M, .j35 F Q G J K L, .j35 F Q G J K M, .j35 F Q I G K M, .j35 F Q I G L M, .j35 F Q I J K L,
  .j35 F Q I J K M, .j35 F Q L G I K, .j35 F Q L G I L, .j35 F Q L G I M, .j35 F Q L G I O, .j35 F Q L G J K, .j35 F Q L G J M, .j35 F Q L G J O,
  .j35 F Q L G K M, .j35 F Q L I K M, .j35 F Q L I L M, .j35 F Q L J K L, .j35 F Q L J K M, .j35 F Q M G I O, .j35 F Q M I J K, .j44 F R I K G O
]
private def sp46 : List (OrigSpec) := [
  .j44 F R I L G Q, .j44 F R I L J Q, .j44 F R L M J Q, .j35 F R L G I L, .j44 F S G L K M, .j35 F S G I K L, .j35 F S G I K M, .j35 F S G I K Q,
  .j35 F S G I L M, .j35 F S G I L Q, .j35 F S G I M Q, .j35 F S G J K L, .j35 F S G J K M, .j35 F S G J K Q, .j35 F S G K M Q, .j35 F S G K M R,
  .j35 F S G K O R, .j35 F S G L M Q, .j35 F S G L M R, .j35 F S G L O R, .j35 F S G L Q R, .j35 F S I G K M, .j35 F S I G K Q, .j35 F S I G L M,
  .j35 F S I J K L, .j35 F S I J K M, .j35 F S I J K Q, .j35 F S I J K R, .j35 F S I J L M, .j35 F S I J O R, .j35 F S I K M R, .j35 F S I K O R
]
private def sp47 : List (OrigSpec) := [
  .j35 F S I L M Q, .j35 F S I L M R, .j35 F S I L Q R, .j35 F S I M O R, .j35 F S I M Q R, .j35 F S K J K L, .j35 F S L G I L, .j35 F S L G I M,
  .j35 F S L G I Q, .j35 F S L G J M, .j35 F S L G K M, .j35 F S L G K Q, .j35 F S L G L Q, .j35 F S L G M Q, .j35 F S L G O R, .j35 F S L I J M,
  .j35 F S L I K M, .j35 F S L I K Q, .j35 F S L I L M, .j35 F S L I M Q, .j35 F S L I O R, .j35 F S L J K L, .j35 F S L J K Q, .j35 F S L J O R,
  .j35 F S L J Q R, .j35 F S L K M Q, .j35 F S L K M R, .j35 F S L K O R, .j35 F S L K Q R, .j35 F S L M O R, .j35 F S L M Q R, .j35 F S M I L M
]
private def sp48 : List (OrigSpec) := [
  .j35 F S M K O R, .j35 F S Q G I L, .j35 F S Q G L M, .j35 F S Q I L M, .j35 F S Q J K L, .j35 F S Q J K M, .j35 F S Q L M R, .j35 F T G I L S,
  .j35 F T G J K L, .j35 F T G K M Q, .j35 F T G L M S, .j35 F T I G K L, .j35 F T I J K Q, .j35 F T I L M S, .j35 F T L I M S, .j35 F T L J M Q,
  .j35 F T L K M Q, .j35 F T L K M S, .j35 F T L K Q S, .j35 F T L M Q R, .j35 F T L M Q S, .j35 F T Q L M S, .j35 F T S G L M, .j35 F T S I L M,
  .j35 F T S I L R, .j35 F T S I Q R, .j35 F T S L M Q, .j35 F T S L M R, .j35 F T S L Q R, .j35 F T S M Q R, .j44 G M I L J K, .j44 G O I K K M
]
private def sp49 : List (OrigSpec) := [
  .j44 G O I L J M, .j44 G Q I K J O, .j44 G Q I L J M, .j44 G Q I L J O, .j44 G Q I L K M, .j44 G Q I L K O, .j44 G Q I L L M, .j44 G Q I L M O,
  .j44 G Q I M J K, .j44 G Q I M J O, .j44 G Q I M K O, .j44 G Q J L M O, .j44 G Q K M J O, .j44 G Q L M I K, .j44 G Q L M J O, .j44 G Q L M K O,
  .j35 G Q I J K L, .j35 G Q I J K M, .j35 G Q L I K M, .j35 G Q L J K L, .j35 G Q L J K M, .j44 G R I L K Q, .j44 G R I L M O, .j44 G R I Q K O,
  .j44 G R J L M O, .j44 G R L M J O, .j44 G R L M K O, .j44 G R L Q J K, .j44 G R L Q K O, .j44 G R M Q J K, .j44 G S I L K M, .j44 G S I L O R
]
private def sp50 : List (OrigSpec) := [
  .j44 G S I M O R, .j44 G S J M O R, .j44 G S K L O R, .j44 G S K M O R, .j44 G S K Q J R, .j44 G S M Q O R, .j35 G S I J K L, .j35 G S I J K M,
  .j35 G S I J K R, .j35 G S I J L M, .j35 G S I J O R, .j35 G S I K O R, .j35 G S I L M Q, .j35 G S I L M R, .j35 G S I L Q R, .j35 G S I M O R,
  .j35 G S I M Q R, .j35 G S L I K L, .j35 G S L I K Q, .j35 G S L J K L, .j35 G S L K M Q, .j35 G S L K O R, .j35 G S L K Q R, .j35 G S M I L M,
  .j35 G S Q I L M, .j35 G S Q J K M, .j35 G T I J K L, .j35 G T I L M S, .j35 G T L I Q S, .j35 G T L K M Q, .j35 G T L K Q S, .j35 G T L M Q S
]
private def sp51 : List (OrigSpec) := [
  .j35 G T Q L M S, .j35 G T S I L M, .j35 G T S L M Q, .j35 G T S L M R, .j35 G T S L Q R, .j35 G T S M Q R, .j44 I M K L J K, .j44 I O K M J K,
  .j44 I O L M J K, .j44 I O L M J M, .j35 I O J J K L, .j35 I O L J K L, .j35 I O L J K M, .j44 I Q K M J K, .j44 I Q K M J O, .j44 I Q L M J K,
  .j44 I Q L M J O, .j44 I Q L M K O, .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J K O, .j44 I R K M J O, .j44 I R K Q J O, .j44 I R L M K O,
  .j44 I R L O K O, .j44 I R L Q J O, .j44 I R L Q K O, .j44 I R M Q J O, .j44 I R M Q K O, .j35 I R L J K M, .j44 I S K M O R, .j44 I S K Q J R
]
private def sp52 : List (OrigSpec) := [
  .j44 I S K Q O R, .j44 I S M Q J R, .j35 I S L J K L, .j35 I S L J K M, .j35 I S L J K Q, .j35 I S L J K R, .j35 I S L J M Q, .j35 I S L J O Q,
  .j35 I S L J O R, .j35 I S L J Q R, .j35 I S L K M Q, .j35 I S L K O R, .j35 I S L K Q R, .j35 I S L M O R, .j35 I S L M Q R, .j35 I S M J K L,
  .j35 I S M J L M, .j35 I S Q J K M, .j35 I S Q J L M, .j35 I S Q J O R, .j35 I S Q K O R, .j35 I S Q L M R, .j44 I T L Q K O, .j44 I T L S K R,
  .j44 I T M R K O, .j44 I T M S Q R, .j44 I T Q R K O, .j44 I T Q R M O, .j44 I T Q S O R, .j35 I T L J K L, .j35 I T L J M S, .j35 I T L K M S
]
private def sp53 : List (OrigSpec) := [
  .j35 I T L K Q S, .j35 I T L M Q S, .j35 I T Q L M S, .j35 I T S J K L, .j35 I T S J K M, .j35 I T S J L M, .j35 I T S J L R, .j35 I T S L M Q,
  .j35 I T S L M R, .j35 I T S L M S, .j35 I T S L Q R, .j35 I T S M Q R, .j44 J S K M O R, .j44 J S M Q O R, .j35 J S L M O R, .j44 J T L S O R,
  .j44 J T L S Q R, .j44 J T M S O R, .j44 J T M S Q R, .j44 K Q L M M O, .j44 K R L M M O, .j44 K R L M O Q, .j44 K R L Q M O, .j44 K S L M O R,
  .j44 K S L M Q R, .j44 K S L Q O R, .j44 K S M Q O R, .j35 K S L M O R, .j35 K S L M Q R, .j35 K S L O Q R, .j35 K S M O Q R, .j44 K T L M Q R
]
private def sp54 : List (OrigSpec) := [
  .j44 K T L R O Q, .j44 K T L S O R, .j44 K T L S Q R, .j44 K T M Q O R, .j44 K T M R O Q, .j44 K T M S O R, .j44 K T M S Q R, .j44 K T Q R M O,
  .j44 K T Q S O R, .j35 K T L M Q S, .j35 K T L O R S, .j35 L S Q M O R, .j35 L S R M O R, .j35 L S R M Q R, .j44 L T Q R M O, .j44 L T Q S M R,
  .j35 L T S M O R, .j35 L T S M Q R, .j35 L T S M Q S, .j35 L T S O Q R, .j35 M S Q O Q R, .j35 M S R O Q R, .j44 M T Q S O R, .j35 M T Q O R S,
  .j35 M T S O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.leaf sp3) (.node (.leaf sp4) (.leaf sp5)))) (.node (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))) (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.leaf sp12))))) (.node (.node (.node (.leaf sp13) (.node (.leaf sp14) (.leaf sp15))) (.node (.node (.leaf sp16) (.leaf sp17)) (.node (.leaf sp18) (.leaf sp19)))) (.node (.node (.leaf sp20) (.node (.leaf sp21) (.leaf sp22))) (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.leaf sp26)))))) (.node (.node (.node (.node (.leaf sp27) (.node (.leaf sp28) (.leaf sp29))) (.node (.node (.leaf sp30) (.leaf sp31)) (.node (.leaf sp32) (.leaf sp33)))) (.node (.node (.leaf sp34) (.node (.leaf sp35) (.leaf sp36))) (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40))))) (.node (.node (.node (.leaf sp41) (.node (.leaf sp42) (.leaf sp43))) (.node (.node (.leaf sp44) (.leaf sp45)) (.node (.leaf sp46) (.leaf sp47)))) (.node (.node (.leaf sp48) (.node (.leaf sp49) (.leaf sp50))) (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.leaf sp54))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P L M R,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A R,k A A S,k B B B,k A A J,k B B A,k B J F,k F F L,k F J S,k F K G,k I R L,k B J E,k D M B,k D Q F,k I M Q,k F F R,k F I J,k F K B,k A Q O,k E L M,k B A K,k D B G,k D L I,k D M S,k A Q M,k B M D,k B A J,k E A O,k E E E,k B K E,k B T J,k E S Q,k F B M,k D F T]), ([N A B D,P F G I,N G L O,P Q S T,P M Q T,P K L T,P M S T,N O Q R,N K M O,N L M O,N F K O,P E G I],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A S,k B B B,k B F A,k I M Q,k I O D,k D M B,k D Q F,k B K E,k B K G,k A A J,k B E T,k E L M,k E S Q,k E S S,k E T D,k E T Q,k F J B,k I Q I,k B M D,k G A Q,k D M S,k I G M,k D J D,k F J G,k D J O,k B M S,k F I S,k D O O,k I Q L,k E G T,k F K A,k D G K,k F D L,k I I L,k E E A,k B T O,k D A A,k I E R,k F E A]),
  ([N G I K,N F K O,N O Q R,P Q S T,N L M O,P M S T,P M Q T,N I K O,N G L O,P K L T,N K M O],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k A S K,k D F T,k D K T,k D M Q,k F B E,k F E E,k I M Q,k D M B,k D M O,k D Q F,k A A J,k A D G,k A S J,k I S L,k B Q F,k A Q O,k I Q I,k E Q J,k D T I,k E T I,k A Q M,k B T S,k B S B,k E A O,k I B M,k D B G,k D T T,k D A F,k D A J,k D A L,k F E M,k F F B,k I Q L,k D I S,k D M S,k F F Q,k E D A,k E Q Q,k I J T,k B L E,k D O T,k G J B]), ([P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I S K,k B B B,k B K B,k A A J,k F K E,k B I J,k D M E,k D Q I,k D R B,k I Q E,k B K A,k F F L,k F I E,k F J B,k F J S,k I Q I,k I R L,k I S I,k I S J,k B A G,k B A K,k B F A,k E L M,k F B E,k F J G,k I S M,k B A J,k B E T,k B M D,k B Q F,k D M A,k A R T,k E I R,k F B M,k E T I,k E E K,k F G J,k B O R,k B T J,k D I O,k D A R,k E E E,k F G B,k I B J,k D L I,k I Q L,k D T M,k F I I,k B K G,k I J T,k G A Q,k D J O]),
  ([N G S T,P G L M,P I J O,N I L Q,N K M Q,P L M Q,N E J O],[k A A G,k A A O,k B A Q,k I J B,k F I G,k I R D,k D T E,k D J S,k I J E,k I K K]), ([P G L M,N K M Q,N Q S T,P D F G,P I J O,N I L Q,N E J O,P L M Q,P M Q S,N I M O,P D E J,P F I L,P B D G],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A S,k I E G,k I S Q,k E R S,k F A J,k F I G,k I K E,k E K S,k A E R,k F O I,k F S E,k B G S,k F M Q,k D A O,k B G R,k D A R,k G R L,k D J I,k I K M,k G R Q,k D J S,k I R J]),
  ([N I L S,N G L T,N F G K,P J O Q,N E I K,N G L S,N Q S T,N D L M,P I K M,N E J O,N F G I],[k A A D,k A A E,k A A G,k A A K,k A A O,k A A S,k B S F,k D K Q,k B D B,k A A J,k A D I,k A D R,k I L J,k I L M,k D J S,k D K T,k I R J,k E M B,k I I B,k F Q T,k D I R,k D F F,k I I G,k G L K]), ([N K M Q,P J O Q,P G I L,N Q S T,N D L M,N F G I,N L M O,N I L Q,P L M Q,P M Q S,P D E J,P F I L,P D E I],[k A A D,k A A E,k A A I,k A A S,k G D D,k B S F,k B T J,k D K Q,k D Q F,k B D M,k A D R,k I J R,k E K I,k I S R,k G A E,k D L I,k E K L,k E K M,k I S S,k A S T,k A T A]),
  ([P L M Q,N O Q R,P D E J,P M Q S,P G I L,N Q S T,N F G I,N I L Q,P F I L,P D E I,N L M O,P B D L],[k A A A,k A A B,k A A D,k A A E,k A A M,k A A S,k E O T,k A M E,k B S F,k B T J,k B F T,k D Q F,k I K E,k G D D,k A D R,k B F S,k E K I,k D L E,k D J O,k D L F,k I S T,k B A O,k F G R,k I I E,k B A M,k D J D,k E K L,k E M S,k F S E,k D L I,k A I I]), ([N O Q R,P M Q S,P B D L,N L M O,N E K O,N F G I,N Q S T,N I L M,P D E J,N I L Q,P D E I],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A S,k D L A,k D L Q,k B S F,k B T J,k D K Q,k B F T,k D Q F,k D Q T,k A A J,k I T A,k A D R,k B F S,k E K I,k I Q I,k I J S,k I J T,k I K A,k D L F,k D S F,k D J O,k D S Q,k D K T,k A L O,k G D D,k E M B,k F S E,k E Q B,k B M E,k E M Q,k I E S,k G B E,k E E Q,k E E R,k I R G,k D L G]),
  ([P O Q R,P B D L,P F I L,P D E J,P D E I,N L M O,N F G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k A A S,k A M E,k B T J,k D K Q,k B F T,k D M B,k D Q T,k D S R,k F F K,k F J A,k F J R,k I Q F,k I Q Q,k F J M,k B F S,k I S F,k D L E,k D K T,k E L L,k E T G,k I L B,k I I D,k B M D,k G A Q,k D I O,k E L D,k E K L,k D J R,k F G D,k D A J,k D L I,k I R E,k G R F,k I J D,k E E F]), ([P M Q S,N Q S T,P B D L,N L M O,N E K O,N F G I,N I L M,P D E J,P B E I,P D E I],[k A A E,k A A K,k A A O,k D I S,k D L Q,k A A J,k I T D,k I Q I,k I T B,k B I L,k E R F]),
  ([N Q S T,P G I S,N E J O,P J K M,P F J K,P B D L,N L M O,N E K O,N F G I,N I L M,P D E J,P B E I,P D E I],[k A A D,k A A K,k A A R,k A A S,k I T E,k B T J,k D K Q,k A A J,k D T F,k I S G,k G O O,k D J S,k E K R,k I M D,k A T G]), ([P G L M,N E J O,P B D L,N L M O,N E K O,N F G I,N I L M,P D E J,P B E I,P D E I],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A S,k D L A,k D L Q,k I J J,k B B B,k A M E,k B S F,k D E G,k D K Q,k B F T,k A A J,k A D I,k I T D,k A O I,k A M D,k D L E,k A D R,k B F S,k I Q I,k D J O,k B A S,k E M Q,k I J T,k A S S,k F S A,k F S B,k F S E,k B M M,k D F B,k D J D,k I T F,k F I I,k I Q L,k G O O,k E F R,k E F S,k A T G,k I I K,k I I T,k I M D,k I R F,k D J S]),
  ([P Q S T,P K M Q,N K M O,N G L Q,P D E I,N F G I,N E J O,N G L T,P G K Q,P B D L,P G I Q],[k A A D,k A A K,k A A O,k I S O,k B A I,k I I R,k I I O,k D K Q,k D K R,k A A J,k I M D,k I M E,k I Q K,k A L S,k D K T,k E Q E,k D K A,k I F B,k I K S,k D I O,k G G G]), ([N M Q S,N G L S,P D E J,N E J O,P G I M,N K M O,N G L Q,P D E I,N F G I,N G L T,P B D L,P G K M,N I L Q],[k A A D,k A A K,k A A O,k A A R,k A A S,k B T J,k D K Q,k A A J,k I Q L,k B A O,k I I Q,k B A M,k A T D,k E K O,k I T I,k B J Q,k I S G,k D L K,k D J S,k A T E,k I L J,k A S T])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N E J O,P B D L,P B E I,N L M O,N E K O,N F G I,N I L M,P D E J,P D E I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A S,k D D M,k D I S,k D L A,k D L Q,k I T G,k I J J,k A M E,k B S F,k B T J,k D E G,k D K Q,k B F T,k D Q F,k B D M,k A A J,k A D I,k I T D,k D L I,k D L E,k A D R,k B F S,k E K I,k D L D,k D J O,k D T J,k E K K,k E K L,k E K M,k E M J,k D L F,k I J T,k I F D,k A I D,k I Q K,k B K R,k E R F,k I T J,k E O T,k I T A,k F T R,k E S J,k I I S,k I S B,k F Q B,k G M B,k E O J,k F Q T,k I L J,k D F F]), ([N F G I,N L M O,N I L M,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A S,k B T D,k D D M,k D L Q,k D R I,k I J J,k A M E,k B S F,k B T J,k B F T,k D Q F,k A A T,k B K F,k B K G,k B K I,k A A J,k D L E,k A D R,k B F S,k E K I,k E T E,k B J E,k F A A,k I Q I,k E M J,k D L F,k B L G,k A I D,k B K R,k A E O,k I T D,k I T K,k A L O,k G D D,k E T M,k F R Q,k F S E,k E Q A,k E Q B,k I Q K,k E L Q,k E M Q,k E O G,k I F L,k G B E,k E M M,k I Q L,k E O T,k I T B,k D M F,k B J O]),
  ([P E J O,P Q S T,N J L M,P D E J,N L M O,N E K O],[k A A B,k A A E,k A A K,k A A O,k A A S,k G D D,k A L O,k A A J,k E T M,k F R Q,k I Q I,k I Q K,k A E J,k E L Q,k E Q B,k E Q E,k B J O,k A J B,k D M F]), ([P I J O,N F L M,P J O Q,P F G I,P B E G,P M Q R,N E G J,N K M Q,N I L M,N I L S],[k A A G,k A A K,k A A O,k I J R,k I J T,k I L R,k A A J,k G K S,k E S I,k I L J,k I L M,k D G Q,k D F T,k I E K,k F Q I]),
  ([P E J K,P B E G,P G I L,N K M O,P D E G,N E I J,P J O Q,P F G I,N I L M,N I L S,P M Q S,P Q S T,P D E J,N D L M],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A S,k B J R,k G A F,k B B B,k E T Q,k F R Q,k A A J,k B J O,k D O I,k B B A,k I R K,k I Q I,k E Q T,k D S A,k E L Q,k I T O,k D F Q,k D I L,k E Q L,k E Q Q,k I O O,k D M Q,k I M S]), ([N I J O,P G O Q,N D F G,P D E G,N D L M,P J K M,P Q S T,P M Q S,P I J M,P G I L,P B E G],[k A A A,k A A D,k A A E,k A A K,k A A O,k A A S,k A F A,k B J R,k B B K,k A R S,k D F Q,k A A J,k B J O,k A R R,k E Q Q,k F R L,k I Q I,k B T O,k I M R,k I O A,k E L Q,k G K T,k G L A,k D G K,k D E O,k G A B,k F T S,k I G A,k G M O,k D A D]),
  ([P M Q S,P B D L,P F G I,N I L M,P Q S T,N E I J,P D E J,N E J O,N A B E,N L M O,P D E G],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k B J R,k B L G,k D I S,k D M S,k I J J,k B F T,k D K B,k A A J,k B J O,k E K D,k A L Q,k B E Q,k B F S,k I Q I,k B L J,k B F K,k B I O,k E Q B,k D I K,k B I M,k G D B,k E R G,k E R J,k B L F,k I L M,k I Q Q,k D I G,k D J O,k I T Q,k A K S,k D J D,k D I O,k F I R,k I T R,k I J T,k I L J,k E S J,k F F Q,k G K S,k G L A,k D F T,k E Q Q,k F Q I,k I O A,k D O E,k I E K,k I T O,k B A B,k F Q S,k B A A,k F O S,k D A D,k G M O]), ([P E G J,P K M Q,N K M O,P G I L,P D E G,N E I J],[k A A A,k A A B,k A K G,k E S T,k E S M,k D O I,k I K D]),
  ([P E G I,P I J O,P Q S T,N D F G,P K M Q,N L M O,N E G J,N E J O,P B E G,P G I L,P D E G,P I O Q],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A S,k I S O,k E Q M,k E Q O,k E Q Q,k F R L,k B F T,k D Q T,k B Q K,k A A J,k I K B,k I K D,k B F S,k E Q L,k I L J,k I Q I,k I Q K,k D J D,k D M Q,k A L S,k B O E,k D G Q,k E L Q,k E L S,k F R B,k B D G,k D K A,k F L J,k G L I,k G Q J,k I M T,k E D R,k B T Q,k D G T,k I G E,k F Q R]), ([P I J O,N M Q S,P F G I,P D E I,N E J O,P Q S T,N L M O,P B E G,P G I L,P D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k I S O,k A L B,k E T E,k B F T,k D Q T,k D S R,k D S S,k B J I,k B D M,k A A J,k E K D,k B F S,k I S E,k B J E,k I Q L,k D J A,k I T T,k J A A,k D F R,k D G E,k F D F,k B E J,k D G I,k F D I,k I M D,k I M E,k A L S,k B O E,k D F T,k D K A,k A D D,k F B K,k F B O,k I L A,k I Q K,k D I O,k G Q D,k F L Q,k E I Q]),
  ([N B D L,P B I L,N A B D],[k A A A,k A A B,k A A S,k A E O,k A E J,k B K R,k F R T]), ([P D L M,P G J M,P F G J,P D F L,N M S T,N J L S,N O Q R,N D I J,P D E O,N I L M,N E G J,P B D L,P M Q S],[k A A A,k A A B,k A A G,k A A R,k A A S,k D R L,k A J F,k A E I,k E O T,k B J G,k E O S,k E L Q,k I J S,k E Q A,k G L I,k G O B,k D F D,k D G L,k A K R,k D G R,k E L J,k E R M,k D I G,k G R B,k G O E,k G D F,k B L L,k D K L,k I O T,k I Q B,k E D I,k G T K]),
  ([N L M Q,P G J M,P F G J,P D F L,N M S T,N J L S,N O Q R,N E G J,N D L M,P D E O],[k A A I,k A A K,k A A S,k D E E,k G F B,k D R M,k A D I,k E L Q,k B O G,k D K L,k B I F,k D F J,k G O B,k G D A,k D G R,k A B T,k I O T,k I Q B,k E G J,k G T K]), ([N F L S,N D I J,P D E O,N M S T,N I L S,N E G J,N I M Q,P F G J,N B L M,N I K O,P I K M,P K M S,P G J M],[k A A A,k A A B,k A A G,k A A M,k A A S,k B D J,k G T T,k A M T,k G T K,k I L B,k B D I,k D A J,k A M S,k I Q Q,k E L F,k F O T,k G M L,k D G R,k I A J,k I Q B,k G D F,k D K L]),
  ([N E G J,P F G J,N I K O,P I K M,N I L M,P B D L,P J O R,P E G I,P G I L,N A B D,N F L Q,N G J O,N J M O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k B M R,k B T I,k D G M,k B K K,k A A J,k E G M,k E G O,k F K I,k F L G,k F R L,k G Q G,k F J B,k I Q I,k I L B,k I L J,k E M T,k I O Q,k D G K,k E L Q,k I Q Q,k B M I,k I L L,k G Q F,k G K T,k D S A,k I O O,k I L R,k B D J,k E F A,k I M S,k B B L,k B B Q,k J A E,k J A F,k E D M,k J A G,k E L T,k I S A,k D K L,k D S E,k G E M,k I L O]), ([P L M Q,N L S T,P F G K,P D E O,N I L S,N J M Q,P G K M,P B D G,P E F I,P D E G,P E G J,P M Q S,P A B L,P A D L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A S,k A D K,k E D O,k I L B,k A D G,k F Q D,k F Q J,k I Q Q,k F Q G,k D O S,k I L R,k I S A,k G M M,k D K L,k G E G])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N L S T,N I L S,N D I J,N F L M,P F G J,N I L M,P F G K,N J M Q,P E F I,P E G J,P M Q S,P A D L,N A B D,P D F I,P F I L,N D F G,N K M S,N E G O,N E F O,P J O R,N J L S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k F R K,k I O S,k I L B,k B K E,k B K K,k A A J,k I Q R,k B B A,k D F L,k D I I,k E S T,k B I D,k E K T,k E M A,k I G D,k B I B,k I L F,k D O M,k I M I,k G Q S,k A G J,k B L T,k B K Q,k F L E,k J A J,k G O B,k I J S,k D O L,k I R B,k D K L,k D Q D,k G E L,k I L K]), ([N Q R T,N G J Q,N D I J,P D E O,N I L S],[k A A A,k A A B,k A A G,k A A M,k D Q D,k I L B,k I L K,k I Q Q,k G E L,k D K L]),
  ([N L M Q,P E G J,P D E G,P I J M,N I L T,P B D L,N K M S,N D I J,P D E O,N I L S,N D F G,N F L M,P F G J,P G O Q,N I L M],[k A A A,k A A B,k A A E,k A A K,k A A O,k B O Q,k G O B,k G O E,k I J S,k E S T,k A A J,k J A L,k B L T,k D A D,k D O L,k I Q I,k A B J,k I R G,k E F J,k I M R,k G A B,k I G A]), ([N I J O,N L M O,N I L M,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k B O S,k B T D,k D L Q,k D M S,k I T L,k B B I,k B B K,k I J L,k A R S,k D F Q,k D M L,k D Q T,k B D M,k A A T,k B K D,k B K E,k B K F,k B K G,k B K K,k A A J,k J A D,k A R O,k E K D,k B E Q,k B F S,k A R R,k A S J,k A T B,k E S L,k E S M,k E S O,k E S Q,k F R L,k E T E,k E T S,k I Q I,k B F K,k B T O,k B T S,k D A B,k D M Q,k I K B,k I L B,k E L Q,k D I K,k I Q K,k I Q Q,k E L S,k J A I,k E S T,k E T B,k I T T,k D O I,k I Q L,k G L A,k I L D,k I L G,k I T S,k B S M,k D A F,k D E O,k A E A,k E M T,k A I L,k B M I,k G B F,k G B G,k A I K,k A B O,k D I G,k B K T,k J A K,k J A M,k E L T,k E F I,k G T Q,k F T S,k G A B,k A T T,k D O S,k J A L,k E S I,k I L R,k F Q F,k G M M,k G M O,k D Q R,k D A D,k I L E,k I G A,k D D T,k I M R,k I R G]),
  ([P E G J,P L M Q,P D E G,N L M O,P B D L,N D F G,P I J O,P G I L,N E I J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k A F A,k A K G,k E S T,k B F T,k D Q T,k B D M,k A A J,k E S O,k F R L,k B F S,k B B R,k F J B,k I L B,k I L J,k I L M,k E L O,k I T T,k A T O,k I Q Q,k G L J,k I Q L,k B A B,k F Q S,k E O T,k I L G,k B A A,k E K T,k G A B,k G D B,k D A D,k D E R,k D O S,k D I G,k F T S,k I L R,k G M O]), ([N E G I,P E O Q,N F L S,P F G I,P D E O,P O R T,N Q S T,P B D G,N G I O,N I K O],[k A A A,k A A B,k D G G,k D F T,k B B B,k I M O,k B B A,k G T J,k E M B,k G E E]),
  ([P M Q S,P A E G,P B D G,N I L S,P L M Q,P G J O,P D E G,N F L S,P F G I,P D E O,P O R T,N G I O,N O Q S,N I L M,P B D L,N E I J,P D E J,N E J O,N A B E,N L M O],[k A A E,k A A K,k A A O,k A A S,k D J Q,k D M S,k I T S,k B F T,k D Q T,k A A J,k E K D,k D K M,k I R J,k B F S,k I L M,k A S J,k J A R,k B T S,k E G L,k F L G,k G T M,k D M Q,k E D O,k G E G,k I L L,k F Q D,k I E O]), ([N E J O,P B D G,P D E I,P I J O,N L M O,P D E G,P F G I,N I L S,P L M Q,P D E O,N G I O,N I L M,P B D L,P D E J,N A B E,P D F L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k A D K,k D M S,k E T E,k I L B,k A A J,k E K D,k I Q Q,k I L J,k J A Q,k D J O,k B O E,k D J S,k D G Q,k I L I,k A D A,k I R A,k E L T,k J A S,k I S G,k J A B]),
  ([N F L M,N I L S,N L M O,P L M Q,N I L M,N A B D],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A S,k B O O,k B T A,k D B G,k D I S,k D M S,k I T L,k J A O,k I J J,k B B B,k B F T,k D Q T,k A A T,k B K D,k B K E,k B K F,k B K G,k B K I,k B K K,k A A J,k A E G,k E K D,k G L G,k G L J,k A L A,k B F S,k E S K,k E T E,k F A A,k I L J,k I L M,k E T R,k J A Q,k A J E,k D G Q,k D F B,k G L I,k E L J,k B L S,k A G D,k A G L,k A B J,k B K M,k B K R,k J A T,k G B D,k G B J,k G D D,k I T M,k E M B,k E F I,k D M Q,k D T F,k E O B]), ([N I L S,P L M Q,N L M O,N I L M,N A B D],[k A A B,k A A E,k A A G,k A A K,k A A O,k A A S,k D M S,k I T L,k J A O,k J B A,k B F T,k D Q T,k B K E,k B K F,k B K G,k B K I,k A A J,k E L O,k F F O,k B F S,k F A A,k I L J,k I L M,k F R L,k F R O,k F R Q,k D F T,k D I O,k A L O,k F B O,k F B Q,k D J S,k I Q L,k B G R,k F F Q,k D I R,k I R J,k F B S]),
  ([P M Q S,N L S T,P F G I,N E G I,P I J O,N M Q R,P D E J,N L M O,P B D L,P L M Q],[k A A E,k A A I,k A A O,k E O T,k D Q T,k B D M,k G D D,k D G E,k F D E,k I K M,k I K O,k D J S,k D F T,k I R A,k F B L]), ([P G I K,P F L Q,P D E I,N K M O,P F G I,P K M Q],[k A A A,k A A B,k A A K,k A A O,k A A S,k F B O,k B B B,k A A J,k D I O,k B B A,k E T F,k F R O,k I Q K,k E L S]),
  ([P L M Q,P Q R T,N L M O,N I L M,N A B D],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A O,k A A S,k B T D,k D L Q,k D M S,k D R I,k I T L,k J A O,k J B B,k I J J,k B F T,k B D M,k B K E,k B K F,k B K G,k A A J,k J A D,k A M J,k A T A,k B D T,k E L D,k F D D,k B F S,k E S O,k B J E,k A T F,k I S A,k A K J,k B M Q,k D G E,k J B D,k D G K,k F D F,k B A T,k B E K,k I Q L,k A T D,k G Q D,k J B E,k D F T,k F E Q,k I K I,k I M E,k F R D,k F D T,k F D I,k D J D,k D J G,k D I B,k I F E,k I M J,k E I A,k I R S]), ([N G I K,P Q R T,N A B D,N D F G,N J K Q,P B D L,N L M Q,N L M O,N I K O,N J L M,N J O Q,P G I L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k A S K,k D F T,k D S G,k A S D,k B K E,k B K G,k B K I,k A A J,k A S J,k I Q D,k E S O,k F R L,k F A A,k I Q I,k B T S,k D M Q,k I L B,k E L Q,k I Q Q,k G O D,k D J O,k D O F,k G B J,k G D D,k I T M,k G O G,k E Q B,k D Q R,k G A K,k A E D,k E K T,k E O D,k E O E,k I R G,k D L O]),
  ([P Q R T,N L M O,N A B D,N I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k B T D,k D M S,k I T L,k J A O,k J B F,k D Q T,k B D M,k B K E,k B K G,k B K I,k A A J,k J A D,k E K D,k I J S,k I J T,k I K A,k B B R,k F A A,k I Q I,k B B O,k J B G,k A M I,k E S L,k F B L,k A M G,k I Q Q,k E K T,k D J O,k A L O,k G A K,k F R Q,k E L Q,k G L G,k G O G,k D G F]), ([P D F L,P G I M,P I J O,P F G I,N Q R T,P G I K],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k B B B,k A A J,k B B A,k I Q I,k F B K,k F B L,k E L Q,k D T D,k I Q Q,k G K S,k E L R,k D S Q,k G Q D,k I J R,k D R Q,k I Q O])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P G I K,N Q R T,P D E I,P F G I,P D E O,N L M O,P I J O,N I L M,P D E G],[k A A E,k A A G,k A A I,k A A M,k B F T,k D Q T,k B D M,k B F S,k E S L,k F B L,k D G E,k I Q Q,k J B J,k D K L,k D S Q,k D B G,k G D K,k I J T,k J B E,k F F O,k D T E]), ([P L M Q,N L M O,N A B D,N I L M],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k A A S,k D L Q,k D M S,k I T L,k J A O,k J B B,k J B F,k I J J,k B K E,k B K F,k B K G,k B K K,k A A J,k E L D,k E S O,k J B K,k A K J,k D F T,k D G K,k F E Q,k F J R,k F R D,k F R E,k D K L,k D J G,k B K M,k I M L,k E M E,k F D G,k G E E]),
  ([N L M O,N A B D,N I L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k D M S,k I T L,k J A O,k J B I,k J B L,k B K E,k B K F,k B K K,k I J T,k I K A,k J B K,k D S Q,k D F T,k I Q Q,k E S O,k I L B]), ([N I L S,P I J O,N D L Q,N Q R T,P D E J],[k A A A,k A A B,k A A G,k A A K,k A A M,k I L B,k A A J,k I Q Q,k I L J,k B J T,k D S Q,k B J S,k G G J,k D J S]),
  ([P J K M,N M S T,N Q R T,P D E G,N I L R,N I L Q,N I L M,P E O Q,P D E O,N G K O,P I L S,N B I J,N F I J,N G I L],[k A A A,k A A G,k A A M,k A A S,k I D R,k I K E,k D G K,k D L E,k F Q S,k F M S,k E L D,k B T S,k G D E,k G K Q,k G K O,k G M D,k G Q T,k B S S,k D Q O,k D Q Q,k D I J,k A E E,k F J D,k E O O,k G E R]), ([P M Q R,N K M O,N B L M,P G K L,P I L S,P D E O,P E O Q,N I K O,N G I L,N Q R T,P D E G,N I L M,N G K O,N B I J,N F I J,P B D I,P J O Q,P L Q R,P B D K,P I K M],[k A A A,k A A B,k A A G,k A A S,k D M T,k D O A,k F Q E,k B B D,k F J Q,k E K A,k I R Q,k B M J,k G E M,k F J L,k G F A,k F M D,k F O Q,k E S F,k G E O,k I E D,k E F E,k E F F,k B I M,k J B Q,k B F E,k D L T,k D O I,k D S D,k D S E,k E L J,k F E R,k I F F,k D A J,k G E G,k E L D,k G K J,k A G D,k B T O,k B K M,k E K I,k E M O,k D L F]),
  ([N K L S,P B E J,N G I L,N I K O,N D L Q,P D E G,N Q R T,P D E J,P D E K,N B L M,P I L S,P D E O,P E O Q,N I L M,N G K O,N B I J,N F I J,P B D I,P J O Q,P L Q R,P B D K,N G I K,P G O R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k D G B,k A A J,k G G D,k B J F,k F J B,k I G B,k I Q M,k D O G,k B J E,k B F B,k D M Q,k E O L,k J B R,k B J M,k D S L,k D T E,k B J K,k G G A,k G G B,k B O D,k D K G,k F E O,k F I T,k D A J,k D J D,k D L T,k E L D,k F M A,k E L J,k E J S,k D B A,k G M I]), ([P G J K,P E O Q,N Q R T,N G K O,P K L S,N A B D,P F G I,N I L M,N G I L],[k A A B,k A A G,k A A K,k A A R,k A A S,k I D R,k A T J,k F A I,k F D K,k I G G,k B K G,k B K K,k A A J,k A T I,k B K M,k E K G,k E T O,k E M L,k B T M,k B T S,k A L M,k D J D,k G E G,k F G T,k F D R,k D J L,k I R I]),
  ([P K M O,P E O Q,P K L S,N Q R T,N A B D,P E G J,N G M O,N D I K],[k A A A,k A A B,k A A G,k A A K,k A A R,k B K E,k B K K,k A A J,k F J O,k F T J,k B M T,k D I E,k F K L,k I R I,k E O M,k F J D,k G E S]), ([N O Q R,N G I L,N I L M,N A B D,N G K O,P F G I,N Q R T,N I K O,N G I K,P I J O,P I Q R],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A R,k A A S,k D M S,k B J T,k D K L,k D Q S,k D S Q,k D T G,k B B J,k B E L,k B B B,k D M O,k A A T,k B K E,k B K G,k B K I,k B K K,k A A J,k B J S,k E S G,k F A T,k I R M,k B L B,k F I K,k D T D,k E Q D,k F J J,k G G F,k G G J,k G G L,k J B O,k B L F,k D I I,k B L I,k D J S,k B K R,k E S A,k F E K,k E O K,k A I M,k B L A,k J B S,k B E S,k B G J,k E O A,k E R I,k J B T,k B E R,k D G K,k D L E,k E R A,k F Q S,k F M S,k I E M,k E L D,k B T S,k J D A,k G K O,k D J D,k D G T,k G K Q,k E R B,k B S S,k D Q Q,k A E E,k F J D,k E O M,k G E S]),
  ([P I J O,N I K O,P E G I,N A B D,N I L M,N Q R T,P F G I,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k J B M,k A S K,k B B B,k D M O,k A A T,k B K D,k B K E,k B K G,k B K I,k B K J,k A A J,k A S J,k F A A,k F A E,k F A T,k I R M,k I R O,k B L J,k B L B,k F I K,k F I L,k D T D,k E Q D,k G G D,k J B O,k D O G,k E S O,k J D B,k B I A,k B J B,k F K F,k I Q Q,k E R K,k F J D,k B G O,k B O F,k D K J,k B E S,k E T O,k F A L,k F E D,k A L T,k B F G,k F J Q,k I Q T,k B E R,k B K R,k A L L,k E O A,k D J K,k F T I,k F T J,k F G T,k F J K,k A B S,k D F K,k D I D,k D E M,k G T D,k F A K,k I G S,k E G B,k B K O,k E F K,k I O G,k D E I,k I F J,k F D K,k E M K,k D D A]), ([N M O Q,N G J L,P E G I,N E G M,N E M O],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A R,k D I D,k B O F,k D K J,k B B B,k D S R,k A A J,k I F J,k A D B,k I G S,k I R O,k E G S,k F I L,k I O G,k I Q T]),
  ([P E G J,P K M O,N Q R T,N A B D,P K L S,P L M O,P E G I],[k A A A,k A A B,k A A G,k A A K,k A A R,k B B B,k B E S,k F A L,k B K E,k B K J,k A A J,k B B A,k B E R,k B K R,k F A E,k F J O,k I R M,k E T B,k E O A,k F I K,k F T J,k D T D,k J D E,k F J J,k F K D,k I E M,k D K L,k J D A]), ([P G J K,P K L S,P F G I,N G J O],[k A A B,k A A S,k F D K,k I G G,k B T O,k E K G]),
  ([P K L S,N G K O,N I L M,N Q R T,N A B D,P E G I,P F G I,N I J O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A R,k A A S,k J B M,k B B I,k B B K,k E R T,k F A L,k F E D,k I L B,k I L S,k A R S,k A A T,k B K E,k B K K,k A A J,k A I L,k D A F,k A R R,k G B G,k I R M,k A I K,k E L D,k E L F,k J D G,k B L F,k B G K,k B K T,k D G K,k D L E,k E O M,k J D F,k F M S,k B D E,k B T S,k D L S,k G K O,k F K F,k D G T,k D K L,k E R B,k G E S,k D Q Q,k F J D]), ([N G J K,N I K O,N A B D,N Q R T,N K L S,N I L M,N G I K,P E G I,N I J O],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A R,k J B M,k A S K,k B B K,k D M K,k D M L,k A A T,k B K E,k B K G,k B K I,k B K K,k A A J,k I Q Q,k A S J,k D G K,k E S G,k E T S,k F A T,k F F M,k I Q M,k I R M,k B J T,k D K L,k B L I,k B L B,k D O I,k B G L,k B J S,k F Q M,k G A I,k G L A,k D T D,k A I L,k B K R,k G B G,k E Q D,k A I M,k B L F,k D I I,k G G E,k B L A,k J A L,k E Q O,k J B S])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P I L S,N K M O,N B L M,P G K L,P D E O,P E O Q,N I K O,P B D K,N Q R T,P D E G,N I L M,N G K O,P B D I,P J O Q,P I K M,P L Q S,P D E J,N D L Q,P G J K,P E G I],[k A A A,k A A B,k A A G,k A A K,k A A R,k F Q E,k D E F,k E S O,k G G D,k B B D,k E S T,k A A J,k B M J,k G E M,k I D R,k D O G,k F J K,k B T F,k D J D,k D L T,k E F G,k D G M,k F S L,k G G I,k A I T,k D S E,k I E B,k E S D,k F E R,k D S L,k A E S,k A O D,k J B R]), ([N I K O,P E G I,N Q R T,P F G I,N I L M,N A B D,N G I K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k A A S,k J B M,k A S K,k J D D,k B K E,k B K F,k B K G,k B K K,k A A J,k A S J,k A R R,k D M K,k D M L,k E T E,k E S G,k F A T,k I R M,k J D I,k E T S,k A L E,k B L B,k F I K,k I Q M,k I Q Q,k J D J,k D T D,k D M Q,k B J T,k D K L,k A T J,k E S T,k E Q D,k B J S,k A T I,k A K O,k B M R,k D J B,k D I I,k F K I,k E O K,k F Q E,k A I M,k G E M,k B L A,k J D K,k I F S,k I L O,k E K D,k F L O,k D S E,k B T O,k E I O,k G Q F]),
  ([P G J K,N K M O,N A B D,P E O Q,N G I L,P J O Q,P I L S,N Q R T,P B D I,N F I K,N I L M],[k A A B,k A A I,k A A K,k A A R,k A A S,k D M S,k D O A,k I D R,k A T J,k B E E,k B K G,k B K K,k A A J,k D J D,k D L T,k A T I,k B I R,k I R M,k F R D,k F S L,k E L J,k E L D,k E O G,k E O I,k E O J,k G D F,k G K J,k G M G,k G M J,k I E D,k B I M,k G R A,k A G D,k D S E,k B M B,k B T O,k D S D,k D J T,k B M F,k I F F,k E E B,k G E F,k D L F,k E E Q]), ([N K M O,P E O Q,N Q R T,N I L M,P I L S,N D I J,N A B D,N G I L,P J O Q,P B D I,N F I K],[k A A A,k A A G,k A A K,k A A O,k A A R,k A A S,k J B M,k A S O,k D G B,k D L A,k D L L,k J D M,k A O G,k B K E,k B K K,k A A J,k A S I,k D O I,k E S G,k F J B,k J D L,k F Q M,k A T O,k D G K,k D L E,k D O K,k A T M,k F Q S,k F M S,k I M L,k E L D,k B T S,k E O L,k G K Q,k G K O,k B S S,k D G T,k A E E,k G F T,k F Q F,k D Q Q,k G E S,k F J D]),
  ([P E G I,N Q R T,P F G I,N A B D,N I L M,N G I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k J B M,k J D L,k B K E,k A A J,k F J R,k F A M,k F E Q,k F J B,k I L M,k D K L,k D S Q,k A I J,k B K S,k E S O,k J D O,k B F D,k F I B,k I Q M,k J D F,k D G J,k I G G,k J B T,k E K G,k F D Q,k B T R]), ([N Q R T,P F G I,N A B D,N G I K,N I L M],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k A A S,k J D Q,k B K G,k B K K,k A A J,k A J D,k A K J,k D F T,k D G B,k F J B,k D E S,k F E Q,k F J R,k I L M,k D G K,k D K L,k E L D,k F R D,k F R E,k D J G,k B K M,k I M L,k E M E,k F D G,k G E E]),
  ([P G I L,N K M O,P I L S,P F G I,N A B D,P G J K,N G I K,P L M Q,P Q R T,P L Q S],[k A A G,k A A K,k A A O,k A A S,k A M L,k F D D,k F D B,k B K E,k B K G,k B K I,k A A J,k A M K,k I S A,k E S O,k E L D,k D F T,k F E Q,k I K L,k I K O,k F R D,k F R E,k B I S,k F E B,k D J D,k B K M,k B I T,k I F E,k E M E,k D K F,k D T F,k F T F,k F D E]), ([P D F I,N G I L,P D E J,N K M O,N J K M,P Q R T,P L M O,P G J M,P I L S,P G J K],[k A A B,k A A G,k A A I,k A A K,k A A R,k A A S,k D J D,k D L T,k D R S,k A T J,k I D T,k A A J,k A E D,k E L D,k F S L,k E L J,k B I G,k F K F,k A T I,k I R M,k G K J,k E O J,k D B A,k E O G,k I S A,k D L R,k G M I,k D S A,k B I T,k G M K,k I E E,k D S M,k B S T,k D L F,k A E F,k E K I,k E O R,k B T O,k G B T,k I E D,k D J O]),
  ([N K M O,P G J K,P I L S,N I L M,P F G I,N A B D,N G I K],[k A A A,k A A B,k A A K,k A A M,k A A R,k A A S,k J B M,k D M Q,k J D R,k B K E,k B K G,k A A J,k B B D,k E S T,k I R M,k F J K,k F G M,k D G M,k B G G,k B I F,k J D S,k I D R,k D J D,k J D T,k F R Q,k F S L,k F R D,k E L S,k G G M,k G Q K,k A Q B,k D S A,k E L T,k I S A]), ([P G J K,P I L S,N A B D,P F G I,N G I K,N I L M],[k A A B,k A A K,k A A M,k A A R,k A A S,k J B M,k J D R,k J E A,k A A T,k B K E,k B K G,k B K I,k A A J,k B G M,k E S T,k E T T,k F J O,k I Q M,k I R M,k B L E,k D F S,k E T O,k F D K,k F G O,k I G G,k F G M,k E Q O,k A L L,k E K G,k E Q S,k B G B,k I Q G,k B T M,k I S A,k I O L,k D J M,k I E B]),
  ([P K M O,P I L S,P Q R T,P E G J,N A B D,P F G J,P L M Q,N K L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A R,k A A S,k B B B,k I J O,k B K E,k A A J,k I Q G,k A D G,k B B A,k F J O,k I Q M,k F J J,k B E S,k E R T,k F A L,k F E D,k F I M,k B E R,k F M S,k F M T,k B K R,k F Q S,k I S A,k E T B,k E O A,k E K T,k E L D,k B J A,k F T J,k D E Q,k I E M,k D I F,k B M T,k D A B,k A B Q,k G M E,k G M S,k I O L,k E G E,k E G B,k D F A,k G S J]), ([N L S T,P F G M,P D E G,P E G K,P E F J,P B D I,P J K M,N G K M,N E G O,P Q R T,P L M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A R,k A A S,k B B B,k I J O,k A A J,k I R T,k A D I,k D Q K,k I R M,k D I I,k B I G,k F I K,k I S A,k D Q M,k F I R,k I K D,k I G F,k E O G,k F S G,k F S K,k G M S,k D Q J,k F J J]),
  ([P I L S,P F G I,N A B D,N I L M,N G I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k J B M,k J D R,k J E B,k B B B,k B K D,k B K E,k A A J,k E J T,k E S G,k F A T,k F F M,k F J B,k I R M,k A T O,k D G K,k D L E,k F I K,k A T M,k G A B,k B G G,k B I F,k J E D,k B A L,k B F B,k D O I,k D O Q,k F M K,k F Q M,k G A I,k G L A,k F K F,k F M S,k B K R,k F Q S,k B T S,k D A B,k E L D,k G K O,k G K Q,k D G T,k B S S,k D F B,k A E E,k F Q F,k B M L,k G B R,k A B M,k D I G,k J E E,k E F F,k F I M,k F S G,k F S K,k D Q J,k I G B,k F J J,k D A D,k G M T]), ([N G J K,N F I M,P D G I,N D L M,N A B D,N I L S,P Q R T,P G O Q,N G K O,N I L Q,N B L M,N D I J],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k B K R,k A R M,k I L B,k A A T,k B K D,k B K E,k A A J,k I K E,k I L M,k I Q M,k D G K,k D L E,k D F T,k B F B,k D M Q,k D O I,k G A B,k F R A,k D D J,k F Q E,k F Q M,k I K D,k I L D,k D E K,k G B I,k F M S,k I Q L,k B L F,k I L G,k D O S,k I L R,k G M M,k G M O,k D A D,k I F S,k I G A,k I G D,k E Q Q,k F Q K,k I M R,k D I A,k I R G]),
  ([P J K M,N E J O,N I L S,N G I K,P D E G,P L S T,P F G I,N I L Q,N F L M,P G J K,N I L M,P D E J,N D L M],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A S,k E T A,k G K T,k I D R,k G A F,k I K D,k I L D,k A A J,k E K D,k A K L,k I Q R,k I L M,k I Q L,k B L S,k B T O,k D J O,k A S K,k D F T,k I E A,k A R R,k A S J,k E S Q,k F R L,k G A A,k I L O,k I L J,k B T S,k E E M,k I E K,k D I A,k D J S,k I O A,k G T M,k I R J]), ([N F G J,N D F G,P L Q S,N I L S,N J K M,N E J O,N G I M,N G I K,N A B D,P B D L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k I S O,k A G E,k B L S,k B T O,k B T Q,k B E G,k I L B,k B K G,k A A J,k A G D,k I Q Q,k I L M,k I Q M,k B K M,k D J O,k A S K,k D B O,k D J D,k D M Q,k I E A,k I E D,k I E K,k A R R,k F R B,k F R Q,k E M F,k I L R,k I L J,k E E L,k D S A,k A L S,k B O E,k D J S,k G Q J,k I L L,k D K A,k F L J,k D D F,k I S G,k E D R,k I M T,k F Q O,k I G E])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P F G J,N J K M,N I L S,P I K M,N I L M,P E G I,N A B D,P D F I,P G J K,N F L S],[k A A B,k A A K,k A A O,k A A R,k A A S,k B B F,k J B M,k F D J,k G K J,k B K E,k A A J,k A E D,k E L A,k E L E,k F O E,k E S T,k E S G,k F J K,k I L M,k I Q K,k F Q E,k D G M,k G L B,k A R I,k G B I,k G T K,k D G Q,k I O O,k J A I,k I M S,k I F S,k I Q A,k D I I]), ([P D F I,P L S T,N G I K,N A B D,N I L M,P F G I],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k J B M,k A F T,k J D R,k J E F,k F I M,k D M O,k B K E,k B K G,k A A J,k A E D,k I Q Q,k E K T,k E S G,k F A T,k F F M,k I L M,k I Q M,k I R M,k E M T,k F O S,k B L B,k A S K,k D F T,k D L L,k B E G,k A S J,k G A A,k F Q E,k G B I,k G B J,k D I G,k D J O,k J E G,k A T J,k J E I,k A T I,k D J D,k D L T,k F R Q,k E L J,k E L T,k J E K,k A G D,k J E J,k E K D,k E K I,k I E D,k D L F,k D D E,k I F R,k I O O]),
  ([N F G J,P L S T,N A B D,N G I K,P F G I,N I L M],[k A A A,k A A B,k A A K,k A A O,k A A R,k A M B,k J B M,k J E F,k J E L,k F I M,k A A T,k B K E,k B K G,k A A J,k A G B,k A G M,k F Q S,k E S G,k F A T,k F F M,k I L M,k I Q M,k I R M,k B T L,k A G L,k B L E,k B L B,k D F T,k D M Q,k B E G,k B K R,k F Q I,k F Q E,k G B J,k J E I,k J E J]), ([P G J K,P F I M,N O Q R,N G I M,P D E J,N D F K,P F I K,P I K M,P L S T,P L Q S,N K M O,N F L M,P F G J,P D E G],[k A A B,k A A K,k A A O,k A A S,k G K T,k F R G,k A A J,k D J D,k F R Q,k E L S,k E L T,k G T T,k I A M,k I O O,k G A Q,k D G Q,k D J O,k G Q I]),
  ([P L S T,P F G I,N G I K,N A B D,N I L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k J B M,k J E F,k J E L,k J E M,k F I M,k B K E,k B K G,k A A J,k I Q Q,k E S G,k F A T,k F F M,k F J B,k I L M,k I L Q,k I Q M,k I R M,k D A J,k D F T,k D A O,k D M Q,k G A A,k A O M,k F Q A,k J E O,k D G K,k D O I,k F Q S,k G L A]), ([P E G J,N I L S,N M Q R,P G I L,P D E G,N E I J,N D L M],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k G A B,k I L B,k A R O,k A A J,k D O S,k E T B,k I Q M,k I O R,k I T T,k D I K,k I Q L,k I L G]),
  ([P F G J,N O R T,N I L S,P I K M,N F L Q,N M Q R,P G J M,N F L M,P G J K],[k A A K,k A A O,k G Q G,k G K T,k A A J,k D S A,k I L M,k G Q K,k I L L,k G L B,k I O Q,k D Q B]), ([P F G I,N G I K,N A B D,N I L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k J B M,k J D R,k J E F,k J E Q,k B K E,k B K F,k B K G,k A A J,k A D G,k B I J,k I L B,k D O D,k I R T,k E T E,k E S G,k F A T,k F F M,k F J B,k I L M,k I R M,k B I I,k I Q M,k I Q Q,k E K D,k E Q F,k A S K,k D F T,k B F B,k D M Q,k B I Q,k F R L,k B I F,k E L S,k I S A,k J E R,k A J E,k D G K,k D G M,k D F B,k J E S,k E L J,k A M B,k B T O,k A G L,k A R R,k B K R,k I L J,k F Q E,k D J S,k G B J]),
  ([N G I K,N A B D,N I L M],[k A A A,k A A D,k A A K,k A A O,k A A R,k A A S,k J B M,k J E T,k B K D,k B K G,k A A J,k B S F,k B T J,k D K S,k D K T,k D L A,k F I F,k F J B,k A D R,k F J O,k I L M,k A T A,k E M E,k A S T,k F Q T,k F R F,k E K L,k D F B,k D J D,k G K M]), ([P I K M,P I L S,P G I K,P L M O,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k A R M,k B D B,k B K G,k B K K,k A A J,k F G A,k A S B,k E S G,k F A T,k F F M,k F G S,k F I F,k I R M,k A T A,k F Q L,k G A G,k G K S,k F F S,k A S T,k F M Q,k A I E,k B M E,k B T J,k B G G,k D A R,k A I D,k E K L,k B I F,k B K R,k G K M,k F Q E,k D J D,k D R S,k F S E,k F K F,k E E S,k E E T,k G L Q,k I F B,k D S A,k I S A,k D K L,k D S E,k G E M,k F G F]),
  ([P M Q R,N O Q R,N I K M,P I J O,P L M Q,N L S T,N K L S],[k A A G,k I S A,k I Q O,k D S Q,k I J R]), ([N Q R T,N G L Q,P G L S,P F J M,P G I K,P I J O,P G I M,P D F L,N M Q R],[k A A D,k A A S,k J B J,k D S L,k B T J,k G L R,k E K L]),
  ([N F G L,N K M O,P D E J,P B D K,P K M Q,N O R T,P I M S,P I J O,N K Q R,P F I M,N G L Q,P F I K],[k G L M,k G L L,k B E K,k I K G,k E O R,k D J S,k G B T]), ([N K M O,P I M S,P G I K,N A B D,P L M O,N F G J,P I L S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k J F B,k B B B,k A M D,k B K E,k B K F,k B K G,k A A J,k B D F,k B T B,k D I O,k D L L,k D R D,k I J I,k B B A,k I R M,k B D E,k A O E,k B I G,k F K F,k B F B,k A L F,k A S B,k E K T,k E S L,k E T G,k F R O,k F S D,k E L J,k E T K,k A T A,k B M A,k D A F,k D A O,k D G E,k E L S,k A G D,k A G L,k D B A,k I R A,k A S T,k J F D,k B K M,k B K R,k D R F,k E M R,k A E L,k J F E,k I R B,k J F F,k E E D,k B T J,k G Q A,k G Q D,k I K G,k B E K,k D J S,k E O R,k G B T]),
  ([N Q R T,N D I K,P D E O,P G I K,P K M O,P M O T,N O Q R],[k A A G,k I R I,k D K L,k F G F,k G E M]), ([P I L S,N F G J,N A B D,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k A A S,k B D T,k J B M,k J F A,k B B B,k B K E,k B K G,k B K I,k B K K,k A A J,k A D G,k A R L,k J F G,k B B A,k I R M,k B G M,k E T T,k F G Q,k I Q M,k E S L,k F F S,k E R Q,k E T O,k F A L,k F B L,k F F T,k I I A,k D F O,k B G B,k I Q G,k F M Q,k F M R,k A L L,k B O A,k B K R,k B T J,k D E G,k F J K,k D A Q,k A B R,k E O A,k E K L,k D B A,k D J K,k D J L,k G R M,k F K D,k E F T,k J F I,k I J E,k I S A,k G L R,k D J M])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N F G L,P K M Q,P B D K,P D E J,N K M O,P A E F,P F K L,N O Q R,P F J O,N G L Q],[k A A G,k D L J,k G L S,k G L T,k D J O,k D F I,k G B T,k F L F,k F Q Q,k E D Q]), ([P K M Q,N F G I,P G I M,N G L Q,N K M O,P D E I,P D E J,P B D L,P G K M,N I L Q,N D G K,P B D K,P A E F,P F K L,N O Q R,P F J O],[k A A D,k A A K,k A A O,k A A S,k J F K,k B T J,k A A J,k E K L,k E K M,k I I E,k I I F,k I T J,k G B E]),
  ([N F G I,P B D G,P D E J,P L M Q,P Q R T,N O Q R,N J K M,N I K M,P I J O,P G I M,N G L Q,N K M O,P D E I,P B D L,N I L Q,P B D K,P A E F,P F J O,N B L M,P G K L],[k A A B,k A A D,k A A K,k A A O,k A A S,k D J D,k D L T,k F Q B,k B T J,k A A J,k F S E,k A Q I,k B M E,k E K I,k A Q G,k D L F,k F Q D,k J F L,k D R F,k I J R,k I S A,k D J O,k E E T,k G B E,k I I F]), ([N K M Q,P F G I,N B L M,N K M O,P D E J,P D F L,N D G I,P L M Q,P Q R T,N O Q R,N J K M,N I K M,P I J O],[k A A D,k A A G,k A A K,k A A O,k A A S,k A F T,k D S A,k I J R,k B M E,k A A J,k A G B,k E K A,k I S A,k D J O,k A B G,k E L T,k G B D,k I A M,k G L E,k G A Q,k F M F]),
  ([P D K M,P A B L,P L Q S,N J M Q,P K M Q,P B D K],[k E O R,k F Q Q,k D S M,k E D R]), ([N I K M,P Q R T,N J O R,P L Q S,N B L M,P L M Q,N K L S,N F G J,P G I M,P B D L,N I L Q,P G I K,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I S O,k A R M,k B B B,k A M D,k A R Q,k D M L,k A A T,k B K E,k B K F,k B K G,k A A J,k I Q Q,k B F Q,k A D G,k A T J,k B B A,k B B E,k E T E,k I Q M,k B F R,k D S O,k A T I,k E S L,k B L G,k B T B,k D I O,k D L L,k D L T,k D I M,k D F R,k E R D,k F O G,k F R O,k F S D,k E K T,k E Q G,k E L J,k E L S,k B M A,k B M M,k A G D,k A G L,k D B B,k A B L,k B K M,k B K R,k A B K,k E M B,k E M R,k A E L,k J F M,k E R L,k F D F,k G Q D,k J F O,k B L K,k B B S,k I Q O,k A B F,k B E J,k J F Q,k D B T,k G B S,k G B T,k D J A,k A L S,k D J S,k G Q E,k D K A,k I R A,k D B S,k I L A,k E D I,k I R K,k G T J,k I M O]),
  ([P K M Q,P B D G,N K M O,P L Q S,P D E J,N I L Q,P G I K,P I K M],[k A A A,k A A B,k I F B,k I K D,k E M R,k D J D,k F S E]), ([P G L Q,P I K M,N G L M,N I K O,P F I L,P A F G,P L Q S,P B D G],[k A A K,k A A S,k E I D,k E M R,k A D I,k G K L,k F S A,k D E R]),
  ([P I K M,N I L S,N D L M,N G L M,P L Q S,P G I K,N B L M,N A B D,N A L M,N F L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k B E G,k A S I,k G A G,k F Q L,k G K S,k I L B,k B K D,k B K F,k B K G,k A A J,k F G A,k A S F,k A I E,k B K L,k D B L,k F M Q,k B O I,k B T J,k D E G,k I Q Q,k F Q T,k G A E,k F G E,k A I D,k J F S,k I L J,k F M G,k F O R,k B K R,k I Q L,k D B B,k F Q E,k G B J,k B O E,k D J O,k A B R,k G M B,k G M J,k J F T,k G L S,k E F M,k E F O,k I I S,k I S S]), ([N F G J,N A B D,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k J B M,k J F A,k J F J,k B B B,k B K E,k B K G,k A A J,k B I J,k I L B,k B B A,k E J T,k E S G,k F A T,k F F M,k F I F,k I L Q,k I R M,k B I I,k I Q Q,k E S L,k B L B,k B E G,k J G A,k B I Q,k D F Q,k D G E,k B I F,k I L J,k J F R,k D R O,k J B O,k E Q D]),
  ([N K M Q,P D E J,N B L M,P D F L,P F G J,N K M O,P L M Q,P Q R T,N E G J,N O Q R,N I K M,P I J O],[k A A K,k A A O,k A A S,k D R F,k I J R,k A A J,k I S A,k D G O,k D J O,k E L T,k G L F,k I A M,k F Q A,k G A Q]), ([N A B D,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k J B M,k J F A,k J G B,k B B B,k B K E,k B K F,k B K G,k A A J,k A R L,k A M E,k B B A,k E S G,k F F M,k F G E,k F J B,k I R M,k A M R,k A T J,k E S T,k F D J,k F D K,k E S L,k G K S,k A T I,k B G G,k I Q M,k I Q Q,k B M Q,k D F Q,k B I F,k B D E,k B F B,k D I O,k D G E,k D G M,k F R O,k E L S,k J B J,k G Q D,k G Q G,k J G D,k G Q J,k I Q O,k D G T,k I K M,k F L A,k F L I,k D G Q,k J F Q,k G Q I,k G B T,k D J O]),
  ([P I J O,N F L T,P F K Q,N M Q S,N D L Q,P E I K,N B D I,P D E J,N K M R,N I K M,N D F K,N F K O],[k A A R,k I S O,k I K F,k G A Q,k G A R,k A L S,k D J S,k A F L,k B R J,k D K A,k I S G,k G G G,k I D B,k I K S]), ([N K M O,P K M Q,N I K M,P D E J,P A B D],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A S,k D D K,k D I O,k D L L,k D R E,k I J I,k B B B,k A A J,k A K T,k A O F,k B F B,k B B A,k B J E,k E T M,k F R Q,k A Q I,k D M I,k E B J,k I Q K,k A E J,k E A M,k E A O,k A Q G,k E B S,k I A M,k E A F,k D B D,k A Q R,k I A K,k I A L,k J G F,k B R I,k D M L,k G G K,k I O Q]),
  ([P K M Q,P D E J,P A B D,N I K M,P Q R T],[k A A A,k A A B,k A A I,k A A K,k A A R,k A A S,k J G G,k B B B,k I J M,k A A J,k F I O,k B B A,k B F S,k F B I,k I Q M,k I R M,k E J K,k E T O,k F E D,k F I M,k F I K,k F K S,k A L L,k B G B,k I Q G,k D A Q,k I S A,k G S J,k I A F,k D J M,k D T S,k E A M,k D A E,k D A I,k F J K,k E I E,k F K O,k B R O,k B R R,k G I F,k G D M,k E B A,k I D O]), ([P D E J,N I K M,P Q R T,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A S,k J G I,k B B B,k A A J,k A B B,k B G M,k D D L,k D I Q,k D L M,k D R F,k I J Q,k B B A,k A K T,k B F F,k A O L,k E B J,k E D E,k E T O,k F R Q,k D M J,k A O K,k I Q Q,k E A M,k E A O,k B B E,k E A F,k I A M,k I A R,k D B D,k G A Q,k D J O,k I J R,k B R I,k B S M,k D M L,k G T S,k I O O,k A Q T,k I D A,k A Q S,k I Q B,k E A Q,k D M M,k G E A])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N I J O,P E J O,P A B D,N E F J],[k A A A,k A A B,k A A D,k A A K,k A A S,k A L D,k D M L,k B O T,k A A J,k A B B,k A D G,k A L E,k G K F,k A B E,k G I L,k A Q K,k A F G,k E G K,k A F F,k A J O,k E A M,k I A I]), ([P F G I,N E G I,N F L S,N J O Q,P Q R T,P M Q T,N F L T,P F K M,N I K M,P G I M,N F M Q,P I O Q],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A S,k I B T,k D F S,k G T I,k G Q Q,k B B B,k B D A,k D G D,k A A J,k B G M,k A M I,k D G G,k B B A,k J G E,k I K R,k A S A,k A Q T,k G T L,k I D A,k A Q S,k D D F,k I M K,k E A Q,k E B F,k D G I,k B Q T,k G D R]),
  ([N F G I,N D F I,N I K M,P F K M,P I O Q,P A B D,P D G L,P L Q S],[k A A A,k A A B,k A A D,k A A K,k A A S,k A G A,k D A I,k B B B,k B T J,k A A J,k A B B,k B M E,k B Q T,k B B A,k D T J,k E E S,k E B I,k E D E,k G L O,k G R E,k B S R,k I K R]), ([N F M Q,N D F M,P F G I,P Q R T,N F L T,P F K M,N I K M,P I O Q,N I M O,P G I K,N E F K,N O Q R,P D J O,N F L S],[k A A A,k A A B,k A A K,k A A O,k D B K,k G E D,k B B B,k A A J,k D O T,k B B A,k I A M,k G J B,k B Q B,k E S L,k D G E,k J G L]),
  ([P I O R,N D L Q,N F L Q,N F L S,N F L T,P Q R T,N I K M,N E F K,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k J G J,k B B B,k D F G,k B Q A,k A A J,k A D Q,k B Q G,k B Q K,k B B A,k E A F,k A F D,k I A E,k I A M,k I K R,k A J M,k J G K,k A J S,k G Q M,k I A F,k G J D,k A J O,k I Q K,k I Q M,k I Q Q,k B Q F,k I A I,k B D F,k D B D,k D D K,k D I O,k D L L,k D M Q,k B E M,k B R S,k B D E,k A Q T,k A G O,k A J K,k E D S,k F S D,k G G G,k A S B,k A Q S,k J G M,k I K T,k A S A,k E A Q,k A M F,k A R A,k J G O,k G T L,k E A S,k A Q Q,k I A R,k D D F,k I D B,k D Q M,k E B F,k I A K,k B Q T,k D R R,k I S G,k G F M,k D Q B,k D G E,k G J A,k E S L,k B L R]), ([P D F L,N I K M,P Q R T,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I S O,k J G J,k B B B,k A A J,k A D G,k A D I,k A E J,k E A K,k E A M,k E A O,k B Q K,k F M M,k B B A,k F J B,k I Q I,k F M O,k I A M,k A I A,k D A R,k E B R,k J G K,k A Q G,k G Q M,k I A F,k E A F,k I Q K,k I Q M,k I Q Q,k G A R,k E B S,k D B D,k D D K,k D I O,k D M Q,k F T T,k A G O,k E B J,k G J D,k J G Q,k B R J,k B Q F,k B R M,k F S D,k G A O,k G G G,k B S E,k D J A,k D J B,k E B T,k G D I,k J G M,k G Q E,k D G G,k E Q L,k B L E,k G J B,k G K G,k D O T,k D Q E,k I J R,k I K S,k I A K,k I D B,k I S G]),
  ([N K M O,N D F L,P A B D,N I K M],[k A A A,k A A B,k A A K,k B T B,k D I O,k B B B,k A E T,k B B A,k F O A,k F R O,k A F F,k B Q F,k G I L]), ([N I K M,P Q R T,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k J G J,k J G R,k B B B,k B D A,k I J M,k A A J,k A B B,k A D G,k A D Q,k B Q G,k B Q I,k B Q J,k F M M,k J G S,k B B A,k F J B,k A B E,k F M O,k A L K,k F B G,k B F S,k F B I,k F F J,k F I B,k I Q M,k B R Q,k D A R,k G I J,k B R R,k F F M,k F I F,k I R M,k B Q L,k F B F,k I L B,k G I F,k G R M,k G S J,k G T F,k A Q G,k D B I,k F A S,k E D T,k E B A,k D T L,k D T S,k E A G,k E G F,k I S A,k I Q G,k B T J,k D A I,k D A K,k B J A,k I D O,k F B L,k E I E,k F F D,k G D M,k D B M,k D F S,k D O S,k F K J,k A T S,k G I O,k B R D,k A T I,k B L R,k E E O,k E S O,k F S S,k I E I,k D I F,k B M G,k G D L]),
  ([P G K O,P F G S,P A B D,P D E G,P E G I,P Q R T,N G I Q,N G I L],[k A A I,k A A K,k A A M,k A A O,k A A S,k A A J,k I E F,k I F I,k I G M,k A M O,k G G O,k D T S,k E B A,k D A L,k I D K,k A Q A]), ([N G K O,N J K M,P Q R T,P G K M,N G I L,P D G I,N I L M,N D G K,N D F G],[k A A K,k A A O,k A A R,k A A S,k A S O,k D M S,k D M T,k J G E,k B R E,k B T S,k A A J,k A S G,k F K J,k G K O,k E J T,k I R M,k D T O,k F M I,k E I I,k D A J,k I E E,k I L M,k D S A,k E I J,k I S A]),
  ([P E G I,P F G I,P Q R T,P D E G,P G K M,N I L M,N D F L,P G J K,P D E I],[k A A I,k A A K,k A A O,k A A R,k A A S,k J G E,k F R L,k A F J,k A A J,k D T I,k A S R,k D M S,k I D R,k F F M,k F T D,k J I B,k A S J,k I G M,k I M E,k A M Q,k E S R,k J I A]), ([P D G I,N M Q R,N D F L,N D F I,P Q R T,P A B D,N E G I,P I K O,P G I L,N D G J,N D F Q],[k A A A,k A A K,k A A M,k A A O,k A A R,k A A S,k J G T,k A I G,k E B D,k G F L,k A A J,k I K O,k A I F,k A E K,k I K E,k I K L,k E S B,k F J O,k I L M,k G F M,k B R Q,k E B M,k G G T,k D G E,k A E M,k E B A,k F F E,k B R T,k I D O,k F S R,k G D O,k D S A]),
  ([P F G I,P G K M,N D F L,P Q R T,P D E I,N I L M,N G I K,P D E G,P G J K],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k J G E,k J I D,k F R S,k A A J,k A J D,k D F T,k D G A,k D G B,k B J F,k F I B,k D E S,k F J R,k I K A,k I K I,k I L M,k B D K,k A M L,k B J E,k A G R,k B J D,k A T A,k E I B,k F D D,k I B A,k E T L,k F D T,k A S T,k I S A,k E A S,k A L I,k J I E,k B Q Q,k B Q T,k E B I,k A F K,k D D I,k F F M,k I R M,k F D B,k I K L,k B I S,k F E B,k B I T,k G J M,k G J O,k B Q M,k B Q R,k F T A,k G E I,k D K F,k D K K,k G E K,k F D O,k B R T,k F L B]), ([P F I L,N F G S,P F K M,P D J M,N D F L,N E K M,P Q R T,N F G T,P L M Q,P I K O,P K O T,P L Q S],[k A A G,k A A K,k A A O,k G R K,k A A J,k I K L,k I M G,k I L M,k G S E,k I B I,k G D M,k B I T,k I S A,k D S M,k D K F,k G R R]),
  ([N F G I,N G I K,N D F L,N I L M,P Q R T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k B S G,k B T K,k D K S,k D K T,k D L A,k J F A,k D K O,k A A J,k A D I,k A D R,k A G G,k I K A,k I K I,k I K J,k D T L,k D T M,k B J F,k E J M,k F J B,k F J K,k F J O,k I L M,k E B D,k G R T,k G S D,k B J E,k F L D,k F Q T,k G A S,k G S B,k D B D,k D B F,k D F B,k A J R,k D B G,k B Q M,k F I F,k I R M,k F T A,k G K M,k D D R,k E B Q,k B R R,k J I G,k D A K,k F K K,k E J B,k E J D,k G M K,k I S A,k D K F]), ([P G J K,P E G I,P F G I,P Q R T,N I L M,N D F L,P D E I,N E F L],[k A A B,k A A K,k A A R,k J G E,k A T J,k G I K,k A A J,k J G T,k A T I,k B Q B,k F J O,k F R M,k J I D,k D G T])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N F I L,P F G I,N I L M,P Q R T,N D F L],[k A A A,k A A K,k A A O,k A A R,k A A S,k D A K,k D E S,k D L Q,k J G E,k A A J,k F M L,k A J D,k J G T,k E J T,k F B J,k F J B,k F J O,k B Q O,k A F F,k J I J,k D O I,k F M K,k G K Q,k F K S,k D A R]), ([P L M O,P L M Q,P Q R T,P J K M,P F I L,P I L S,P A B D,N F I J,N D F L,P D G K],[k A A A,k A A K,k A A O,k A A R,k A A J,k F F M,k F J B,k I R M,k F T D,k F T E,k B R Q,k F K O,k E I I,k E I J,k I K D,k I S A,k D Q M]),
  ([P I K O,N G K O,P D E I,N D F L,N I L M,P J K M,P F I L,P Q R T,P D G J],[k A A A,k A A K,k A A M,k A A O,k A A S,k J G E,k A A J,k I K A,k E J M,k F E Q,k I L M,k I M E,k A D F,k A O G,k A Q D,k F K T,k A Q F,k B R E,k E A S,k J I L,k D B G,k D I S,k A R D,k G F I,k G G Q,k I K L,k E B A,k I D O]), ([P I L S,N I L Q,N G J O,N K M Q,P Q R T,P F L M,N I L M,N D I J,P E I L,P D E I,P D I L],[k A A A,k A A B,k A A M,k A A O,k A A S,k J G E,k E T K,k G G Q,k I K B,k E B M,k E B A,k B G G,k B R I,k I S D,k D O T,k I J T,k A R D,k I D L,k I D O,k I R D,k I K K,k D Q B]),
  ([P L M Q,N I L S,N D I J,N G J K,P A B D,P D I L,N K M R,P M Q S,P F L M],[k A A A,k A A G,k A A K,k A A O,k E I K,k F F Q,k F F O,k A A J,k F L L,k B G R,k F J B,k B R I,k D O L,k A T O,k I L J,k I L E,k D Q B,k I R J]), ([N I L Q,P F L M,P D I L,P Q R T,N D I J,N G J K,N I L M,P J K M,P E I L,P D E I],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k J G E,k I K D,k A A J,k I K E,k B J F,k I Q I,k I Q L,k A T O,k B J E,k J I O,k F I T,k I L B,k I L D,k J I Q,k I Q Q,k I J S,k D O T,k D O L,k I J T,k I R G,k B R I,k E I M,k F L L]),
  ([N L M O,N G J K,P D E I,P Q R T,P F G I,N I L M,P J K M,N D F L],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A S,k D D M,k D I S,k D M S,k J B I,k D B G,k I J J,k F R T,k A A J,k A G Q,k A T O,k J I R,k I Q I,k A G K,k E B L,k G F I,k D A R,k B R I,k E A S,k E A T,k I B A,k I B F,k I D F,k I L J,k I R F,k D Q B]), ([N G J K,P J K M,N D F L,P D E I,P Q R T,P F G I,N I L M],[k A A A,k A A K,k A A O,k A A R,k J G E,k J I K,k J I S,k A A J,k J G T,k A G R,k E J T,k F F M,k F J B,k F T E,k G L A,k A T O,k D D B,k B R Q,k A T M,k F K O,k J I M,k F M I,k D A J]),
  ([P E F L,N D F L],[k A A K,k A A S,k A F F,k A D I,k A F G]), ([P J K M,N F L M,P Q R T,N I L M,N D F L],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k J G E,k D B G,k F T E,k J J A,k G L A,k A A J,k J G T,k G I L,k E J T,k F J B,k B Q F,k F M K,k B R Q,k F K S,k F K O,k F K R,k D A R,k F M I,k F M J,k G K Q,k J I I,k A G R,k J I T,k D A J,k G K T,k I D R,k I L M,k F K M,k E I B]),
  ([P F G I,N F L M,P Q R T,N I L M,N D F L],[k A A A,k A A B,k A A K,k A A R,k J G E,k J J A,k J J B,k A A J,k J G T,k G I L,k F J O,k G I Q,k G K S,k B Q F,k D O I,k G I K,k J I J,k B Q B,k A K K,k J I F,k D G T]), ([N F L M,N D F L,N I L M,P Q R T],[k A A D,k A A K,k A A O,k A A R,k A A S,k D B G,k J G E,k J J D,k A A J,k J G T,k B T J,k J I I,k E J T,k F I F,k A G G,k F G E,k F M J,k G K L,k F K K,k D A J]),
  ([N F G I,P I J O,N I L M,P Q R T,N D F L],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A S,k J G E,k J I I,k J J A,k J J E,k B B B,k B T J,k A A J,k J G T,k G I L,k A O R,k B B A,k D T K,k D T L,k D T M,k F G E,k I Q I,k B Q F,k D T Q,k I B L,k F R O,k D A J,k G O L,k G R G,k I Q L,k I R G,k G S A,k D I R,k D R J,k I J S,k G R I,k B J O,k D S F]), ([N M S T,N J K Q,P F G I,P G I K,N E I K,P M Q T,N K M S,P Q R T],[k B J O,k I R G,k D S F,k D I R,k F B S]),
  ([P M S T,P B D G,P A B D,P F L M,P F G L],[k A A E,k A A K,k A A O,k A A R,k A A J,k F F M,k I Q I,k E I M,k F E A,k F L K,k D D I]), ([N G L M,P M Q S,P F L M,P A B D,P B D G,P I K Q,P G I K],[k A A K,k A A R,k I E Q,k A A J,k E I K,k F F M,k F L K,k D D I])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P G J K,N D F L,N I L M,P Q R T],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k J J A,k J G E,k J J E,k A T J,k B B B,k A A J,k G I K,k G I L,k J G T,k A O R,k A T I,k B B A,k F F M,k B Q B,k B Q F,k F J O,k A O T,k D M S,k F R M,k F R O,k F R L,k D G T,k D F Q,k J J F,k A M J,k J I F,k F B O,k F B R,k F R R,k I Q L,k B Q T,k J J I,k I R G,k D I R,k J J J,k F D S,k D R J,k I J S,k J J G]), ([N D F L,P Q R T,N I L M],[k A A A,k A A B,k A A D,k A A K,k A A R,k J J A,k J G E,k J J E,k J J K,k A A J,k G I L,k J G T,k A R L,k F F M,k B Q F,k F J O,k J I I,k D O I,k J I S]),
  ([N F G I,N G I K,N I L M,P Q R T],[k A A K,k A A M,k A A O,k A A R,k A A S,k B S G,k B T K,k D K S,k D K T,k D L A,k J F A,k J I I,k A A J,k A D I,k A D R,k I K A,k I K I,k D T J,k D T L,k E A M,k F L R,k B J F,k E J M,k F J O,k I L M,k G R T,k B J E,k F L D,k A Q B,k A T A,k E J G,k D B D,k G A L,k A Q D,k A S T,k D L I,k A J R,k A G S,k E B I,k I R M,k B Q M,k F K K,k F T G,k E J B,k E J D,k G M K,k I S A,k D K F]), ([P G I L,P B D G,P A B D,N G I K,N F L S,P F G I],[k A A K,k A A O,k E B D,k G T G,k A A J,k D B O,k I L M]),
  ([N G J L,P B D G,P A B D,N A L M,N K M O,N J L M],[k A A A,k A A B,k D D D,k A T J,k F K T,k D O I,k F M K]), ([P B D G,N A L M,N I L M,P Q R T,N G I K],[k A A A,k A A B,k A A K,k A A O,k A A R,k A A S,k J G E,k J J L,k J J M,k A A J,k J G T,k E A M,k D T I,k F J B,k B B D,k F J O,k J J O,k A G F,k B B O,k D B Q,k E B I,k J J Q,k I I F,k A T I,k E B E,k E B F,k D D B,k D D F,k I D R,k J I B]),
  ([N I K O,P G K M,N O Q R,N B D G,N G I M,P Q R T,N J K M,N D F M,N I L M,N D F G],[k A A B,k A A E,k A A G,k A A K,k A A O,k A A S,k A S E,k A S G,k A S L,k J G E,k J J L,k A D S,k B A F,k A A J,k A D I,k A S K,k I D S,k B D D,k B T T,k E A K,k E A M,k E A O,k A S J,k D D R,k A T B,k A O A,k I A M,k B S J,k E B Q,k B S K,k E A F,k G K O,k G Q J,k G T L,k A O B,k D T O,k D S A,k D S D,k I O O,k F T K,k D A O,k I A R,k B R S,k I B R,k G E D,k I F T,k D O T,k B R G,k G J B,k G D T,k B Q B,k D I G,k G A M]), ([P G K O,N G I L,N G L Q,P A I L],[k A A G,k A A M,k A A O,k I E F,k I F O,k E J S]),
  ([P G K M,P F G K,N I L M,N O Q R,N B D G,N G I M,P Q R T,N J K M,N D F M,N D F G],[k A A K,k A A O,k A A S,k G K O,k J G E,k J J L,k J J S,k A A J,k E A M,k I L M,k A Q B,k A Q D]), ([P I L S,P E G K,P A B D,N E F J,P G J K,N F L S],[k A A B,k A A I,k A A K,k A A S,k A Q B,k A T J,k A Q D,k A T I,k B S O,k G K J,k A E A,k A J G,k E B M,k B Q B,k F S K]),
  ([N F I L,N I L Q,N D F K,N O Q R,N E F J,N F K O,P F G O,P G J K],[k A A B,k A A K,k G M F,k G K J,k D I G,k A J G,k G A M,k B Q B]), ([N G I L,N J K M,N D F M,P Q R T,N O Q R,N B D G,N D F G,P L Q S,N I L M],[k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k A D S,k A S O,k J G E,k J J L,k A A J,k A D G,k A D I,k A B B,k J G T,k A G I,k E A K,k E A M,k F L S,k A B E,k F J O,k G T O,k I A M,k I A Q,k D D R,k D L T,k D O I,k J J T,k G A T,k E B Q,k A Q I,k E G D,k B S J,k A J R,k A Q G,k J K A,k B Q M,k E A F,k D G T,k A F E,k J K B,k B E G,k I F S,k I L M,k B R G,k B S L,k J K D,k D T O,k D A J,k G Q K,k G T T,k D Q M,k I O O,k I A R,k B R S,k G D T,k G E D,k D I G,k D O T,k G A M,k G J B,k B Q B]),
  ([N J K M,N B D G,N D F M,N O Q R,P Q R T,N G I K,P L Q S,N I L M],[k A A B,k A A E,k A A G,k A A K,k A A O,k A A R,k A A S,k J F A,k J J L,k J J M,k D M O,k A A J,k A D I,k A D R,k A D T,k J G T,k E A K,k E A M,k E A O,k F O B,k J K E,k F J O,k I A M,k I A Q,k A M K,k G T G,k D D R,k G A T,k A O K,k D T O,k I L M,k I L Q,k E B Q,k A J R,k E A F,k D A J,k D F T,k D A O,k B Q M,k G Q K,k G T T,k A F E,k D S A,k D S D,k I O O,k I A R,k I B R,k B R S,k G E D,k D O T,k G J B,k B Q B,k F T L,k G A M,k I F T,k D I G,k B R G,k G D T]), ([P D E G,P F I M,N F L T,N K M S,P Q R T,N B D G,N D F M,P D G K,N D L M,P J K M,N I M Q,N J M O,N O Q R,P E G I,N D F I,N F I J,N F M O],[k A A K,k F T L,k F Q S,k G B A,k A A J,k D O E,k D G M,k D I G,k I D D,k A T K,k G D S,k G D T,k F T M,k B R G,k D I A,k I F T,k I R G,k I B R]),
  ([N I L S,P M Q S,P B D L,N F L T,P Q R T,P A B D,N O Q R,N E L M,P J K M,N B D G,N D F I,N F I J,N F L S,N A L M,N G I K],[k A A A,k A A E,k A A G,k A A K,k A A O,k A A R,k A A S,k J G T,k D A M,k D A E,k D A F,k F M E,k B R A,k G I T,k I L D,k D M O,k A A J,k F M B,k B Q F,k A O K,k F J K,k I A M,k I A Q,k I L J,k I L M,k I L Q,k A F B,k F T O,k E A F,k G B B,k D A J,k D F T,k D A O,k A J L,k A S J,k F M I,k I A D,k B R E,k F K O,k J K G,k B R S,k B Q B,k G J B,k D O T,k D Q B,k G D J,k G E D,k I A O,k I D E,k D I R,k I R J,k I A A]), ([P L M O,N G I K,P Q R T,N I L M],[k A A A,k A A G,k A A K,k A A O,k A A R,k A A S,k J F A,k J J L,k A A J,k A E J,k E A I,k E A K,k E A M,k E A O,k E J T,k F B J,k F J B,k I R M,k I A Q,k F M B,k J J R,k D B J,k F K F,k J K F,k F M K,k G L A,k F K S,k D A R,k G K Q,k G Q O,k D T O,k I Q L,k J K I,k A Q B,k A Q D])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P E G J,P A L M,N F L T,P F I M,P M Q S,N K M R,N K M S,P I J O,N I L M,N J O R,N O Q R,N E L M,P J K M,N F K O,N E F K],[k A A A,k A A E,k A A G,k A A K,k A A O,k A A S,k J G E,k G I S,k G J B,k B B G,k B G F,k A A J,k D O T,k D Q B,k A O J,k F J B,k I J T,k I R A,k E A D,k E K A,k E K B,k A R K,k D A R,k B G R,k I R J,k D O L,k I A G]), ([P J K M,N G I K,N I L M,P Q R T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k J F A,k J J L,k J J M,k J K J,k B B G,k I J O,k A A J,k A D I,k A E J,k E A I,k E A J,k E A K,k E A L,k E A M,k E A O,k B D M,k D L Q,k D M B,k D M S,k I J K,k I Q I,k G L A,k G L G,k A R B,k I A M,k D T O,k E A F,k G Q B,k G R D,k G T G,k J J O,k E B R,k D A F,k D A O,k D B D,k G A L,k I K D,k I K Q,k I L B,k I L D,k I L M,k I L J,k F T T,k A K F,k I Q L,k I Q Q,k A S J,k D F T,k B Q R,k I A D,k B R E,k A F R,k J K I,k J K K,k B Q B,k D G M,k G A A,k G A M,k A T K,k D O E,k D I G,k G A D,k E K A,k G F D,k G F E,k D I A,k B R G,k I R G,k I F T,k I B R]),
  ([N G I K,P Q R T,N I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k J F A,k J J L,k J J M,k J K J,k J K L,k I J M,k A A J,k A D I,k J G T,k A E J,k E A I,k E A K,k E A M,k E A O,k B D M,k D L Q,k D M B,k D M S,k B F S,k I Q I,k G L G,k D T O,k E A F,k G Q B,k G T G,k J J O,k D D R,k E B R,k D A O,k I K B,k I L B,k I L M,k E B Q,k F T S,k I Q K,k I Q Q,k D A J,k D F T,k D O F,k J K F,k G Q K,k G T T,k F M B,k D S A,k D S D,k I O O,k E K A,k I B R,k B R S,k G O F,k G O G,k G F F,k D M R,k D O T,k I A O,k G J A,k B Q B,k G A A,k G A J,k I F T,k D I G,k B R G,k G D G]), ([N G L M,P I K M,P A B D,P G I K,N F G L],[k A A K,k A A O,k A A R,k A A S,k D L I,k G K L,k A A J,k E J T,k F G E,k F M J,k D A J,k F K K]),
  ([P Q R T,N I L M],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A R,k A A S,k J G E,k J J L,k J K M,k B B B,k A A J,k A D I,k J G T,k A E J,k E A I,k F L R,k B B A,k F G E,k I Q I,k G K S,k E B R,k A M E,k B S F,k B T J,k G A G,k A M D,k A D R,k D T J,k D T K,k D T L,k F Q T,k J K O,k A J J,k E B G,k E J E,k E J I,k B Q F,k D L Q,k F S D,k D T O,k D A J,k G O L,k G R G,k I Q L,k I R G,k E J F,k D I R,k G O F]), ([N F L S,P L M Q,N Q R T,P A B D,P F J K,P G I K,N K M S,P D E I,N D F K],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k A A J,k I Q R,k I A M,k I Q I,k B J T,k G A O,k A R F,k B J S,k D J B,k I K R,k G K S,k B T J,k D T J,k D T K,k J K O,k G O M,k B A Q,k F I F,k D T D,k D B G,k E J J,k F L R]),
  ([P G L M,P I K M,P G I K,N I L M,P L M Q,P A B G],[k A A D,k A A G,k A A K,k A A O,k A A S,k J G E,k J K Q,k F I G,k A A J,k D T E,k F G E,k E I S,k F B O,k F K K,k B T J,k D A J,k D T K,k G O L]), ([N K M S,P A B G,N I L M,P G I K,P F J K,P D E I,N D F K,P I J O],[k A A D,k A A G,k A A K,k A A M,k A A R,k A A S,k J G E,k J K Q,k D B E,k A A J,k I Q R,k F F J,k D S Q,k I J T,k J K R,k E A M,k J G S,k J K S,k J K O,k A G G,k B T J,k F B O,k G K S,k D T E,k F F O]),
  ([P I K M,P K M S,P A B D,P G I K],[k A A D,k A A K,k A A O,k A A S,k E I T,k F B R,k A A J,k F K K,k B T J,k F G E,k D T L,k D A J,k G R G]), ([P D F G,P B D G,P A B D,P D E I,P K M S,N I K M,N D F K,P F J K],[k A A A,k A A B,k A A K,k A A R,k A A S,k B B B,k A A J,k D T J,k D T L,k B B A,k G R M,k I Q M,k D B D,k D I O,k G R E,k F S D,k E B I]),
  ([P B D G,P G I K,N I L M],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k J G E,k A R M,k B B B,k A D J,k A A J,k A D I,k A B D,k E B B,k A T J,k B B A,k E Q T,k F G S,k D B L,k F Q T,k A T I,k A K I,k B E Q,k D F B,k E B F,k B Q F,k D F E,k A Q G,k E A F,k J K T,k J L A,k J L B,k B T J,k A M I,k F B L,k I Q M,k D D F,k J G S,k G T L,k E A M]), ([P G I K,N I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k J G E,k J K Q,k J L D,k B B B,k A A J,k A D I,k A D R,k B Q T,k B B A,k B J F,k I Q I,k B S F,k F A F,k F R R,k B J E,k G K K,k I Q M,k I Q Q,k A E J,k E A I,k E A K,k E A M,k E A F,k D Q S,k D S Q,k E B R,k G K S,k G Q A,k D B D,k D R G,k F T T,k I A L,k I A O,k B G Q,k G J F,k I J R,k B Q E,k D F Q,k E S L]),
  ([P D E G,P J O Q,P F G I,P K L S,N I L Q,P E G I,N D F L,N D F I],[k A A A,k A A B,k A A M,k F R L,k F E D,k I K E,k I E D,k F Q S,k J D G,k D G K]), ([N O Q R,P K M O,N Q R T,P F I K,P F G I,P E G I,N D F L,N D F I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A R,k D Q S,k D S Q,k J J A,k A O F,k B B B,k D A L,k I J M,k A A J,k G I L,k A Q I,k B B A,k B F S,k F F J,k I Q M,k B Q F,k A Q G,k I R M,k E I E,k F E D,k E T G,k A J Q,k F E L,k B O J,k D T D,k F J K,k F F D,k J L F,k B Q B,k B Q E,k G I O,k G J Q,k D O R,k F E R,k I R I]),
  ([N I K M,N Q R T,P A B D,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k D F S,k D K S,k D M Q,k B D A,k D M O,k I J M,k A A J,k A B B,k A D G,k F I O,k B F S,k F B I,k F F J,k I Q M,k A B E,k B E O,k I R O,k E J K,k F B D,k F E D,k I L B,k F I L,k F K S,k B Q F,k D A Q,k D A S,k E T G,k G S J,k I A F,k A Q G,k A L G,k D T S,k E A M,k E G F,k D A E,k D A I,k D A K,k F J K,k E I E,k J L G,k F K O,k F K D,k B R O,k D I T,k D O Q,k D S K,k G I F,k F F E,k G I O,k I Q T,k E B A,k B Q B,k I D J,k E S O,k F S Q,k I F G,k D I D]), ([P E G I,P D E G,P K L S,P F G I,N D F L,N I L M],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k F R L,k J G E,k J J L,k J L E,k E J K,k F E D,k A A J,k D M S,k J L I,k F K S,k F J B,k I R M,k F J O,k D A R,k F I K,k G S J,k D T D,k D T S,k D A K,k F Q S,k F F D,k D G K,k J L F,k I D R,k D S Q,k D R S,k F K F])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N F L M,N E G I,N D F L,N Q R T,P A B D,P D E L,P F G I,P J O Q,P K L S,N K M O,P D J K],[k A A B,k A A D,k A A G,k A A I,k A A K,k D B G,k F T E,k D G D,k D J D,k D O I,k D R T,k A M L,k E T O,k I I D,k I R R,k B Q K,k F E B,k G J K,k G J L,k F D G,k A F K,k I M M,k E B I,k D G E,k B Q T,k F T B]), ([P D E G,P K L S,N D F L,P F G I,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k J G E,k J J L,k J L E,k J L J,k F B D,k I L B,k A A J,k J L I,k A J D,k A K J,k D F T,k D G A,k D G B,k B Q F,k B J F,k F J B,k F J O,k D E S,k F J R,k I K A,k I K I,k B D K,k A M L,k A T A,k E I B,k I B A,k B J E,k D G K,k D S Q,k E T L,k A S T,k E A S,k F D T,k F D K,k A L I,k F K M,k B Q Q,k B R Q,k J L K,k A O O,k F F M,k F F O,k F F E,k D D I,k D R Q,k D G E,k E B I,k G F M,k B Q T]),
  ([P F L M,P L M Q,N D F Q,P D E I,N I L M,P J K M],[k A A A,k A A G,k A A K,k A A R,k J K Q,k F F O,k A A J,k D T E,k F F M,k I K D,k D I S,k G F I]), ([P J O Q,P F I L,N F I J,P J K M,N D F L,P D G K,N D F Q,N I L M,P E G O,P I J O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k J J A,k J G E,k J J L,k I J T,k F J M,k I J O,k A A J,k G I L,k D Q S,k F J B,k B Q F,k G J I,k J L M,k D B G,k F T D,k F T E,k D Q L,k B R Q,k I R R,k F K O,k E I O,k A D E]),
  ([P K L S,N D F L,N I L M,P F G I],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k J G E,k J J L,k J L E,k J L L,k E J K,k F B D,k F E D,k I L B,k A A J,k J L I,k A D L,k B Q B,k B Q D,k B Q E,k F K S,k B Q F,k B J F,k F J B,k F J O,k F B A,k F B B,k B J E,k D A R,k A T O,k D O I,k B R E,k G S J,k I B E,k F F G,k G K Q,k D T S,k E A S,k D A F,k J L O,k B F I,k D O T,k D Q A,k B F G,k I Q F,k I R E,k B G O,k F K F,k D B G,k D I S,k I D M,k G G Q,k E B A]), ([N L M Q,P G I L,P G O Q,N D F L,N D F I,N I L M,P J O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k J J A,k J J L,k I J T,k I J S,k D R A,k I K A,k G I L,k D F Q,k D S E,k D A J,k B Q F,k F R L,k F E R,k F R O,k B Q E,k G J Q]),
  ([P F L M,N D F L,N I L M,P F G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k J J A,k A O R,k J G E,k J J L,k J L E,k J L Q,k A Q L,k A A J,k G I L,k A O T,k D T Q,k J L I,k I Q Q,k B J F,k F F E,k F F J,k F F M,k B Q F,k A M J,k D Q S,k D S Q,k B J E,k D D M,k D I S,k D M S,k J L R,k F F O,k B J M,k D R Q,k D T E,k B J K,k D R K,k E I L,k F D T,k I B G,k F L L,k D D I,k E A S,k F L K,k G F J,k G F R,k J L M,k B Q T,k B S D,k B R K,k D O I,k G F M,k F L M,k I L M,k G I K,k D G E,k B L E,k E Q O]), ([N J K M,P J O Q,N Q R T,P F G I,N D F L,P L Q R,P A B D,P D E L,N G L Q,N E I M,P G O Q,N K M O],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A S,k J J A,k D J D,k D O I,k D R T,k F A D,k F R Q,k G I K,k A K D,k B Q K,k B Q B,k D F M,k G J J,k G J L,k G K A,k E A R,k E I O,k G T B,k A F K,k G F G,k D T S,k F L K,k A K Q,k D A L,k B Q T,k F F D,k G F M,k I E D,k F R L,k D G E,k G J K,k I M M,k F A G]),
  ([N D F L,P F G I,N I L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k J J A,k J G E,k J J L,k J L Q,k J L S,k A A J,k G I L,k D T I,k I Q Q,k A K B,k D B G,k F J B,k I Q M,k B Q F,k B J T,k D K L,k D Q S,k D S Q,k A J T,k E J T,k F I F,k I R M,k F S T,k B J S,k B Q O,k B T T,k B G L,k D T D,k F E B,k J L T,k F M K,k F T E,k G I R,k G L A,k F K S,k A J A,k B R Q,k A L R,k D A R,k D E B,k F K O,k A L Q,k G K Q,k B Q M,k A D E,k A G R,k F T A,k E I O,k D A F,k G D K,k G J I,k I L J,k B Q S,k B Q E,k G K I,k F Q S,k D G K,k F D M,k I D R,k F K M,k E I B]), ([N D F I,P D E G,P F G I,N I L M,P J K M,P J O Q],[k A A A,k A A E,k A A G,k A A K,k A A O,k A A R,k A A S,k J G E,k J K Q,k J M A,k B B G,k A A J,k A E J,k E A I,k E A K,k E A M,k F L S,k F J B,k F J K,k I Q I,k G L A,k D M G,k E B R,k D A F,k D A G,k F Q S,k E J S,k B B T,k D G K,k D G M,k I K D,k G Q E,k I D R,k A T K,k D T E,k G T G,k G A D,k I L M,k I T O,k A S J,k B S A]),
  ([N F I L,P J K M,N I L M],[k A A A,k A A K,k A A O,k A A R,k A A S,k D L Q,k G K Q,k J G E,k A A J,k E J T,k F J B,k F M K,k D A R,k F K S]), ([P J K M,P J O Q,N I L M,P F G I],[k A A A,k A A E,k A A G,k A A K,k A A O,k A A S,k J G E,k J K Q,k J M D,k J M A,k I J G,k A A J,k A D I,k D T O,k E A I,k E A K,k E A M,k F L S,k A O K,k J M B,k G L A,k D M G,k I A M,k E A F,k A D L,k B Q E,k D A F,k E J S,k G A L,k F J M,k I J T,k I K D,k A J I,k D Q S,k D T E,k G T R,k E K A,k I A R,k B R G,k F M B,k G D T]),
  ([P J O Q,P F G I,N I L M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A R,k A A S,k J G E,k J K Q,k J L E,k J M A,k J M E,k A A J,k A D I,k A B B,k D T I,k J L I,k A E J,k E A M,k E A O,k B J F,k I Q I,k B B D,k F J O,k B J E,k E B R,k F J K,k D D R,k D J D,k D L T,k D O I,k E B Q,k A Q I,k E A A,k A T J,k A Q G,k D B A,k A T I,k E A F,k D B D,k F T T,k I A L,k D S B,k B J K,k I B S,k I B T,k B F E,k D S E,k I A O,k G D J,k G J G,k B R S,k B Q K,k I O O,k F R B,k G T T,k E D B,k G T L,k F R D,k I E O,k D T O,k B S I,k G K J]), ([P F G I,N I L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k J G E,k J K Q,k J M A,k J M F,k A A J,k E A M,k D S Q,k F J B,k I Q Q,k E J K,k I A F,k F K S,k D A R]),
  ([N J K M,N D G L,P D E K,P L M Q,P J O Q,N F G T,P F K M,N Q R T,N G I K,N D G I,N K M R,N K M O],[k A A G,k A A K,k D J F,k D S B,k F R F,k B J K,k B Q K,k B J M,k I B K,k F I G,k G K D,k F T G]), ([N I L M],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k J G E,k J K Q,k J L E,k J M G,k A A J,k A D I,k J L I,k B S F,k B T J,k D K T,k D L A,k B J F,k F J B,k F J O,k A D R,k D T J,k D T K,k D T L,k D T M,k E J M,k F J R,k I K A,k I L M,k B J E,k E B D,k G R T,k F L D,k D S Q,k A T A,k F Q T,k D B D,k G A L,k A S T,k D F B,k G R S,k A J R,k E B I,k B Q M,k J M I,k G K M,k G O O,k F I G,k D T E])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N F G I,P A B D],[k A A D,k A A E,k A A I,k A A K,k A A O,k A A S,k J M J,k B T J,k D L B,k A A J,k D T L,k I Q I,k E J A,k G R J,k F K K,k D A L]), ([P F J K,N E J K,P G O Q,N F I T,N D I L,N Q R T,N G J K,N F I S],[k A A B,k A A E,k A A I,k A A K,k A A O,k J M J,k A Q I,k A A J,k B D O,k B I D,k F F I,k I Q I,k B I B,k D G K,k G S O,k G S M,k D O O,k D J J,k F S J,k B I E,k B Q E,k I B O,k G K B]),
  ([P D F J,P A B D],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k J M J,k B B B,k A A J,k E A B,k F K S,k B D O,k I Q I,k D M A,k E J L]), ([N F I L,P A B D,N Q R T,P J O Q,P J K M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k J M J,k J M K,k J M M,k B S O,k D A L,k A A J,k A D I,k D T I,k G L D,k A E A,k D T R,k D T S,k D T T,k F J B,k I Q I,k A S Q,k E B K,k D A R,k D A A,k G B K,k G O T,k G S J,k G S I,k D T E,k I Q Q,k F J T,k B J T,k D Q S,k I E R,k B J S,k B T O,k D Q B,k G K J,k G S Q,k J M L,k A J O,k F S L,k B Q K]),
  ([P A B D,P J K M,N Q R T,P J O Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k J M J,k J M K,k J M O,k B B B,k A A J,k A B B,k A D G,k B D O,k A O S,k B J F,k F J B,k I Q I,k A B E,k D Q F,k A O Q,k B J E,k E I G,k F D A,k E A I,k E D G,k E G I,k F F A,k D B R,k G I L,k D T B,k I Q F,k F K J,k B Q F,k B J K,k D Q S,k E T J,k F E T,k B G D,k D T D,k F F D,k G J R,k I E D,k I E F,k B Q E,k B R B,k F R M,k F R S,k B M S,k B S A,k D G K,k F K Q,k F O F,k F E J,k D O O]), ([P F I L,N A B D,N Q R T,P J K M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k J M J,k B K K,k A A J,k A O S,k B J F,k I Q I,k A O Q,k B J E,k E L Q,k F F A,k F R T,k D T B,k I Q F,k B K R,k B J K,k D K L,k E O F,k F E T,k G E O,k B G D,k F F D,k D T D]),
  ([N G J K,P D J L,N A B D,N D I L],[k A A A,k A A E,k A A I,k A A K,k A A O,k J M J,k B K E,k A A J,k B D O,k F J B,k I Q I,k D Q F,k A T O,k D G K,k F S K,k A T M,k F S J,k B M S,k D O O,k F K L,k E O Q]), ([N D F G,P B D G,P D E O,P E O Q,P J O Q,N L M Q,P L Q R,N F G J,P D E K],[k A A E,k A A G,k A A K,k A A O,k B T O,k D K D,k A A J,k I E R,k F R I,k I Q I,k F E B,k E M Q,k G E J]),
  ([N K M Q,P E O Q,N Q R T,P J O Q,P J K M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k J M J,k D T E,k J M Q,k B B B,k B G A,k A A J,k B D O,k F J T,k B K I,k B K K,k J M R,k D T D,k I Q I,k B S O,k F J J,k A E A,k G E T,k E O F,k G E O,k J M S,k E S F,k F G K,k F S M,k G K J,k D L B,k B K M,k J M T,k E K G,k F O K,k I G R,k D L I,k G E J,k E M Q]), ([P K M Q,P A D I,N Q R T,P D F I,P D E K,P J K M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A R,k A A S,k J M J,k B F G,k F I Q,k F I S,k B B B,k A A J,k B D O,k E L B,k B F J,k D S T,k B J K,k B J F,k J M O,k E F B,k D T B,k B J E,k B K E,k F G I,k F J F,k I M F,k D G D,k D E A,k E S R,k J M S,k I F A]),
  ([P J K M,P J O Q,N Q R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k J M J,k J M Q,k B B B,k A A J,k B D O,k B K I,k J M R,k B J F,k I Q I,k B S O,k D A L,k B J E,k A E A,k E O F,k B M K,k J O B,k J O A,k D K L,k F I A,k F J M,k I Q F,k I Q Q,k D K Q,k F J F,k J D G,k D E A,k J M S]), ([P D E J,P E J K],[k A A B,k A A E,k A A K,k A A O,k A A S,k J M J,k F R Q,k F S L,k A A J,k A I Q,k I Q I,k A I O,k E L Q,k E O F,k A I B,k A O Q,k A E D,k A G T]),
  ([P D I L,P J O Q,N Q R T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k J M J,k J O D,k A A J,k A D G,k B D A,k B D L,k B E O,k B J F,k I Q I,k F J O,k B J E,k E O F,k D J D,k F A Q,k A E A,k J O E,k D S I,k B S Q,k B Q K,k B J K,k A O Q,k F A O,k E Q K,k B F L,k G I L,k D S J,k B Q F,k F A R,k E T J,k G J S]), ([P M Q R,P A B D,P F G L,P J O Q,P G J O,P I M Q],[k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k J M J,k F F F,k A A J,k B D L,k F J T,k I Q I,k D A O,k I E R,k D T S,k G S I]),
  ([P J O Q,N Q R T],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k J M J,k J O D,k J O F,k A A J,k A D I,k B D A,k B D L,k B D O,k B E O,k B R L,k B J F,k I Q I,k F J O,k D M B,k A D M,k A D O,k B J E,k B E B,k D D R,k D J D,k D O I,k F S I,k E R E,k G B M,k B E A,k F S L,k D F I,k G I M,k A L J,k B K G,k B Q K,k B Q B,k B Q R,k E B O,k J M K,k G B L,k A F Q,k D T I,k A K Q,k G K A,k F R J,k J O G,k B J M,k B J K,k D S B,k D S I,k G S R,k F F A,k D T S,k D A L]), ([N Q R T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k J M J,k J O I,k B B B,k A A J,k B D A,k B D O,k D S Q,k B J F,k F J B,k F J O,k D M B,k F F K,k I Q F,k I Q Q,k B J E,k B E S,k E L L,k F F A,k F J F,k B E R,k B M D,k D A L,k D M A,k E E J,k D A R,k G S J,k D T S,k E E I,k B K G,k I O J,k E T O,k G A Q,k D J D,k D J R,k F F G,k I R E])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P O Q R,P L O Q],[k A A A,k A A B,k A A G,k A A M,k J O J,k I Q Q,k I S D,k F I M]), ([P I S T,P M Q S,N K M R,N E G K,N E J O,P J O Q,N F G J,P L M R,P D F I,P B E G],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k J M J,k D G S,k B J G,k A A J,k E L I,k B D O,k E J Q,k E S E,k F A Q,k F G I,k F J B,k G S S,k G T A,k D M B,k D G D,k D L E,k D B G,k F O L,k E Q S,k F S M,k F L S,k B M D,k I G M,k I G Q,k B K M,k D L I,k F O M,k F L T,k B T O,k B T S,k I E R,k I G L,k F J T,k F K A,k D J S,k B G R,k I R J,k D D G,k G S G]),
  ([P L M R,P D F I,N A B D,N D I L],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k J M J,k J O J,k B B B,k A I S,k D D O,k A A T,k B K E,k B K G,k A A J,k A D G,k B D A,k B D L,k B D O,k B D S,k E L B,k A I R,k J O K,k G B L,k F S L,k G B O,k B I D,k B J F,k F J B,k F J O,k D Q F,k B D R,k B L D,k B L F,k D J O,k B I B,k B J E,k B O B,k D J D,k F S K,k E Q A,k E S E,k F G I,k F J F,k I M F,k F I T,k B L Q,k A S R,k D G D,k D L B,k D E A,k D M A,k E D L,k A S Q,k A T B,k E Q R,k J M S,k F O O,k F S M,k G K J,k I E T,k I F A,k A B R,k B K M,k I Q K,k I Q L,k J O L,k I O E,k I O J,k B G T,k B J J,k D J J,k B J L,k B T E,k D E D,k I G J,k I F Q,k B D Q,k E F K,k E M S,k I O L,k D E L,k B M G,k I F M,k F D S,k E E S,k D D I]), ([N I S T,P F G K,P D F I,P G K M,P J K M,P O R T,P L M Q],[k A A A,k A A E,k A A K,k A A O,k A A S,k J M J,k A A J,k I O I,k I Q I,k I R D,k I O K,k G O Q,k I R F,k E L G,k I M A]),
  ([N G L M,P L M Q,P G J K,P D G I,P B D G,P J K M,P J K Q,P E G I,P B E G,P D F I,P G K M,N E J O,N E F G,N L M R],[k A A B,k A A E,k A A K,k A A O,k A A S,k J M J,k A T R,k B A D,k A A J,k I F L,k E L B,k A T Q,k I Q I,k D E K,k G K J,k E K I,k D E J,k B L S,k I F K,k D J S,k J O O,k E E I,k G S F,k G S G,k I R F,k I R J,k I O B,k F K A,k E E G,k I Q L,k G O Q]), ([P L M Q,P A E F,P D F I,P F G L,P G J K,P B D G,P B E G,P G K M,N E F G,N L M R,N E J K],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k J M J,k B I K,k D E G,k B G E,k A A J,k I Q E,k A E D,k E L B,k A F T,k F B T,k B G I,k F G S,k I Q I,k D J D,k A E B,k D E T,k G K J,k G L D,k D G D,k D J I,k A L R,k D E J,k J O Q,k A R R,k E R O,k F D S,k G O R,k I B B,k B L K,k A E Q,k E G A,k E D J,k I M D,k I S G,k D J S]),
  ([P F G L,P G J K,P J O Q,P D F I,P B D G,P B E G,P G K M,N L M R,N E J K,P A E G,N D I L],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k J M J,k J O J,k A A J,k A D I,k E L B,k I Q I,k F S F,k A M K,k D E T,k G K J,k B E B,k A B Q,k D G D,k D E J,k B E A,k J O R,k E G Q,k D S T,k I E R,k I E K,k G S I,k I O M,k E G B]), ([N E F G,N F G L,N F I L],[k A A D,k A A I,k D E L,k D E G,k A S Q,k G L D]),
  ([N D G I,N F I S,N F I M,N E J K,P M Q R],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k J M J,k J O J,k D B R,k A A J,k A D I,k B D A,k A S M,k G K R,k F J B,k I Q I,k F Q T,k F J O,k F G L,k A M M,k F G J,k D F B,k D J D,k G M Q,k G R O,k D J I,k I R G]), ([P I S T,P M Q R,N D I L,P G L M,P D F G,N E J K,P G J K,P B D G,P D F I],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k J M J,k J O J,k A T J,k B A E,k F I G,k A A J,k A D I,k E K J,k E L I,k B D O,k E L B,k F I D,k D M D,k F G S,k I Q I,k G S S,k J O T,k D J E,k F S I,k B A S,k B E B,k E M Q,k B M O,k B A R,k B E A,k E F Q,k A Q E,k J Q A,k A I G,k E M I,k D L B,k I G I,k I G K,k I G T,k E F L,k D M A,k I I M,k F S B,k I R G,k D F B,k D J I,k G M A]),
  ([P D G I,N I S T,P G L M,N E J K,P D F G,P G J K,N I M Q,P B D G],[k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k J M J,k J O J,k B A E,k A A J,k E M D,k F I B,k I Q I,k D L B,k D J D,k I O K,k E K E,k E K G,k I E J,k I G I,k D J I,k I R G]), ([P M Q R,P B F G,N E J K,P G L M,P D F G,P G J K,P B D G,P J O Q,N D I L,P D F I],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k J M J,k J O J,k J Q B,k B A E,k A A J,k A D I,k I O M,k F I D,k F G S,k I Q I,k J Q D,k D J E,k B E B,k I O K,k D B R,k F Q T,k B E A,k E R R,k D F B,k E L F,k B L O,k G M Q,k G M R,k E D K,k D J I,k F O J,k I Q S,k I R G,k B L M,k I J A,k G R O,k E D D]),
  ([N D G I,P D F G,P J K M,P L M Q],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A O,k A A S,k J M J,k D B R,k A A J,k A D I,k F G G,k F J B,k I Q I,k F Q T,k I Q L,k I I J,k D F B,k E K R,k G O O]), ([P G J K,P D F I,N D I L,N A B D],[k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k J M J,k J O M,k F S M,k A A T,k B K E,k B K G,k B K I,k A A J,k B D O,k D K E,k D Q I,k I Q E,k I Q F,k B K M,k E S T,k F S L,k G B O,k G B Q,k F G S,k I Q I,k F S K,k A D J,k D J D,k D J O,k B L J,k B O B,k D G T,k A D A,k J O S,k D L I,k F O D,k F R I,k E M Q,k J Q E,k D S T,k J Q F,k A I G,k D L B,k E K F,k E K G,k I F A,k I G O,k I Q L]),
  ([N I S T,N F I M,N E G K,P F G K,P J L M,P M Q R],[k A A A,k A A B,k A A E,k J O J,k B B B,k I O M,k I O F,k G M M,k I Q S,k D I A]), ([P D F I,N D I L,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k J M J,k J O J,k J O M,k J Q G,k B B B,k F S O,k D D Q,k B K D,k B K E,k A A J,k B D O,k E L B,k D Q I,k I Q E,k J M S,k B B M,k F J B,k F J I,k I Q I,k D E T,k F S K,k D E A,k A T O,k D L E,k D G T,k B F O,k F J G,k I L T,k I M B,k A T M,k F R A,k B F M,k E L F,k E L G,k B M S,k D E K,k A B Q,k G O Q,k I Q L,k F J E,k D S T,k F J L,k J Q I,k E G B,k G S F,k G S O,k I R G,k D A T,k D I A,k E L K,k G O A])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N G J K,N D I L,N A B D],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k J M J,k J M S,k J Q J,k B B B,k B K E,k A A J,k B D O,k F J B,k I Q I,k D E A,k D G K,k F E J,k F Q S]), ([N D G I,P F J K,N E J K,P F G S],[k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k J M J,k J O J,k D B R,k A A J,k B D A,k I Q I,k F J O,k F D A,k I I I,k D J D,k B T J,k E K Q,k E K S,k J Q F,k I J A,k D S T,k I Q S,k I J F,k D J I,k G M A]),
  ([N I M Q,N M S T,P G J K,N E J K,N D F G,N G I M,P J O Q],[k A A E,k A A K,k A A R,k J M J,k J O J,k I E J,k I E K,k A A J,k B D A,k D J I,k B T O,k F J O,k I R G,k D J D,k F D M]), ([N D I L,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k J M J,k J Q J,k J Q K,k F S O,k D D O,k B K E,k B K G,k A A J,k B D A,k B D L,k D A L,k F S M,k A G K,k J O K,k E S T,k F S L,k G B O,k F G S,k I Q I,k F J O,k D A O,k B K M,k D J O,k B O B,k D A R,k B E B,k E I G,k F F B,k G R J,k D J D,k A D A,k B E A,k J Q L,k A F S,k E M D,k E M G,k D G D,k J Q M,k F F F,k D S T,k F E S,k I Q L,k F E F,k I F A,k B O K,k E G R,k I M A,k I M D,k I R F,k D J S]),
  ([N A B D],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k J M J,k J Q O,k A A J,k B D L,k I Q I,k E O F,k A E A,k B K R,k B S Q,k F R T,k A O Q,k E L Q]), ([P F I L,P L M Q,P J K M],[k A A A,k A A E,k A A K,k A A O,k A A S,k J M J,k J Q Q,k A A J,k E I F,k F E S,k F J B,k I Q I,k I Q L,k I B D,k F E F,k E A S,k F K O,k G F S,k B R Q]),
  ([P L M Q,P J K M],[k A A A,k A A I,k A A K,k A A O,k A A S,k J M J,k J Q Q,k J Q R,k A A J,k B D O,k J M M,k D A L,k F J B,k D T R,k D T S,k D A R,k G O T,k I Q L,k E J O,k G S T,k F L S,k D B G]), ([P F L M,N E J K,N F M Q,P D E K,N F I S,N K M S,P M Q T,N F I T],[k A A A,k A A E,k A A K,k A A O,k A A S,k J O J,k J Q Q,k A A J,k J M M,k F J B,k I Q I,k D A R,k A R F,k I B Q,k A R E,k B J O,k I R G,k E A Q,k D J I,k G D Q,k G S L,k D K I]),
  ([N E J K,N K M S,N L M Q,P D E K,N F I S,N F I T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k J M J,k J O J,k J Q Q,k D S T,k D T A,k A A J,k B D O,k J M M,k G T E,k F J B,k I Q I,k J Q T,k D A R,k D B G,k G O I,k F L S,k D J I,k E J R,k I R G]), ([N F L M,N K M S,N G K O,N L M Q,P F J O],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k J M J,k J O J,k J Q Q,k D B I,k G O J,k A A J,k G O K,k I Q R,k A D G,k J M K,k E A M,k F L S,k I Q I,k A Q J,k D O T,k D T I,k B E B,k E J R,k E Q I,k A T L,k B T S,k I R G,k J K B,k G O D,k D I A]),
  ([P D F I,P J K M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k J M J,k J O J,k J Q Q,k J Q S,k A A J,k A D I,k A E D,k E L B,k D T S,k D T T,k J M K,k J M M,k D M D,k D Q G,k D S T,k D T A,k F J B,k I Q I,k E B K,k G S S,k D T I,k G L D,k G T E,k D A R,k F S I,k G B K,k A S Q,k G S K,k A J R,k D A A,k B Q M,k G S I,k J R A,k I E S,k F S L,k B T S,k B Q K,k A J O,k G S Q,k J R B,k A R F,k E A I,k I B Q,k A R E,k B J O,k I R F,k I R G,k E A Q,k D Q B,k G D Q,k G J B,k D K I,k B Q B,k G S G,k F R M,k D I A]), ([N E G K,P E J K,N D F M,N B D G,N Q S T,N I M Q,P M Q R,N K Q R],[k A A D,k A A I,k A A K,k A A M,k A A S,k J M J,k J O J,k J Q Q,k A K M,k D I A,k B Q T,k B Q D,k F T Q,k D G D,k F T L,k I E J,k I E L,k D S F,k B R E,k G D S,k G I D,k I D Q,k E B A]),
  ([P E J K,N K Q R,N E F M,N L M Q,N E I L,N D F L,N D F M,N B D G,N Q S T,N I M Q,P D E L],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k J M J,k J O J,k J Q Q,k J O E,k J J A,k A F O,k D Q G,k D S T,k G J E,k A A J,k A D Q,k J R E,k I Q I,k B R Q,k F R M,k B E B,k B Q B,k B E A,k G I K,k D O L,k G E B,k G J T,k I D Q,k G G R,k E B A]), ([N D F S,P E G K,P J K Q,N Q S T,N L M Q,N A F I,P D E L],[k A A A,k A A E,k A A K,k A A O,k J Q Q,k A A J,k F J B,k I Q I,k G G S,k G K E,k D Q R,k F E I,k G I I,k F K O,k B R Q]),
  ([N F M Q,P J K Q,N D F M,N A F I],[k A A A,k A A K,k A A O,k J Q Q,k G E B,k G Q R,k A A J,k F K O,k F J B,k B R Q]), ([N K Q R,N I M Q,N L M Q,N Q S T,N A F I,P D E L,N D F M,N E F M,N E I L,N D F L],[k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k J M J,k J O J,k J Q Q,k D S T,k A A J,k J M K,k I Q I,k B E B,k F D A,k B E A,k D B R,k F K J,k J R F,k D J I,k J R I,k I D Q,k E B A,k G I A,k G I E,k J R G,k I E L,k B R L,k D I A,k B R E,k E B O,k G E Q])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P J K M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k J M J,k J O J,k J Q Q,k J Q S,k J R D,k A A J,k A D G,k B D L,k A B B,k J M K,k B G D,k D S T,k D T A,k D A L,k F J B,k I Q I,k D A O,k A B E,k B G G,k E I G,k F D A,k F F B,k I A B,k I A S,k I B D,k A O Q,k F F F,k J O K,k A S R,k B J O,k E A M,k E A Q,k E A S,k E G I,k D O F,k G I L,k B Q F,k E T J,k G F K,k A L I,k A L J,k B Q Q,k B Q R,k A F I,k J R J,k I Q S,k I R G,k I D I,k F E G,k E B A,k F K O,k G I G,k B R Q]), ([N A F I,N D F S,N G K O],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k J M J,k J Q Q,k J R K,k B O L,k A A J,k A D G,k B D A,k B D O,k A B B,k J M K,k A O S,k I Q I,k F J O,k D Q F,k A B E,k A O Q,k F D A,k F F B,k D O I,k E A I,k E G I,k D B R,k D S D,k G I K,k F K J,k B Q B,k B R E,k F R M,k G I B,k D G T]),
  ([N D F S,P K Q R,P F J O,N L M Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k J M J,k J O J,k J Q Q,k J R K,k B G D,k D Q G,k I Q J,k A A J,k B D A,k I Q S,k A B B,k J M K,k B G B,k G I E,k F J O,k B E D,k D T I,k F D A,k B T G,k D D S,k D O J,k D G D,k F O A,k G I F,k A F M,k I R B,k G I M,k B E I,k B Q B,k E S S,k F S K,k I G M,k D G T,k B T S,k J R L,k E I G,k B S O,k D A L,k E D F,k D T T,k G S F,k D S D,k J R B,k I B Q]), ([P K Q R,P F J O,N L M Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k J M J,k J O J,k J Q Q,k J R K,k J R M,k B G D,k D Q G,k I Q J,k A A J,k A D G,k B D A,k I Q S,k A B B,k E A E,k J M K,k E B A,k B G B,k F J O,k A B A,k A B E,k D A Q,k D T I,k I D I,k D D S,k D O J,k E G D,k B O L,k D A L,k F R J,k G K J,k A B I,k D T S,k I D G,k A J G,k E F D,k G S J,k I E S,k B Q B,k I R B,k B T S,k F S K,k A R J,k D G T,k A R G,k G S F,k J R B]),
  ([P A F I,N K Q R,N L M Q],[k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k J M J,k J Q Q,k J R K,k B G D,k D Q G,k A A J,k A D G,k B D A,k A B B,k J M K,k J M M,k B G B,k I Q I,k F J O,k A B A,k A B E,k D T I,k D A Q,k D D S,k D O J,k E I G,k A B I,k E G D,k F R J,k D A L,k G K J,k E F D,k D T S,k D T T,k A J G,k G S I,k B Q B,k I E S,k F S K,k B T S,k D G T,k D I A,k G S F,k G O D,k D S D,k I B Q]), ([N D F M,N L M Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k J M J,k J Q Q,k J R K,k B G D,k D Q G,k D S T,k D T A,k A A J,k B D L,k B D O,k J M K,k B G B,k I Q I,k B T G,k D J E,k D O J,k F D A,k F O A,k J O E,k D B R,k D O B,k B Q K,k F A B,k A M A,k B Q R,k A F I,k A K E,k A J O,k J R O,k J R Q,k B O L,k B O M,k F K J,k F F B,k I A B,k A O Q,k F F F,k B J O,k E A M,k A K A,k J R E,k G I K,k F R M,k B Q B]),
  ([N L M Q],[k A A E,k A A I,k A A K,k A A O,k A A S,k J M J,k J Q Q,k J R K,k J R R,k B G D,k D M D,k A A J,k A D I,k E A Q,k B G B,k E A F,k I Q I,k I A T,k D J E,k I A S,k G A L,k J O E,k B O L,k B Q K,k J R Q,k A J O,k J R O]), ([P A F I],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k J M J,k J O J,k J Q Q,k J R K,k J R S,k A A J,k A D G,k B D A,k B D O,k A B B,k J M K,k J M M,k E I F,k F J T,k I Q I,k F J O,k D Q F,k A B A,k A B E,k D T I,k F B T,k D A Q,k D A L,k D S A,k B E B,k D O I,k A B I,k D G D,k E G D,k D T R,k G K J,k E F B,k G O S,k A J G,k I Q K,k B Q B,k B E F,k F S K,k E S R,k D G T,k G O Q,k B T S,k I G M,k J I A,k A M Q]),
  ([],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k J M J,k J Q Q,k J R K,k J R S,k J R T,k A A J,k A D G,k B D A,k B D L,k B D O,k A B B,k J M K,k F J T,k B O L,k B J F,k I Q I,k F J O,k B O M,k D Q F,k A B E,k F B T,k D S A,k G Q L,k B J E,k I B D,k D O I,k A O Q,k A S R,k D B R,k E A K,k F F A,k E A S,k E G G,k A S Q,k F K J,k G I K,k B R F,k B Q B,k G F Q,k F R M,k I F L,k D G T,k B R E,k G F O])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.leaf rs7)))) (.node (.node (.node (.leaf rs8) (.leaf rs9)) (.node (.leaf rs10) (.leaf rs11))) (.node (.node (.leaf rs12) (.leaf rs13)) (.node (.leaf rs14) (.leaf rs15))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have he11 : EvalCl fn [N K O R] := ⟨N K O R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 11 13 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [N M O R,N E F G] := by by_contra hne; exact p12 ⟨(by cases hv : fn 10 11 13 <;> first | rfl | exact absurd ⟨N M O R, by simp, hv⟩ hne), (by cases hv : fn 3 4 5 <;> first | rfl | exact absurd ⟨N E F G, by simp, hv⟩ hne)⟩
  have he13 : EvalCl fn [N M O R] := ⟨N M O R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 10 11 13 <;> first | rfl | exact absurd hv p13⟩
  have he14 : EvalCl fn [N B D F] := ⟨N B D F, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 4 <;> first | rfl | exact absurd hv p14⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4.main
