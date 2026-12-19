import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1939 original clauses, 385
learned clauses, 11968 unit-propagation hints, max 87 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [P B D E], [P O R S], [N I L Q,N E F G], [N I L Q], [N E F G], [N F G I]]

private def sp0 : List (OrigSpec) := [
  .m1T A B D E, .m3T A B D E, .m1F A B D I, .m2F A B D I, .m3F A B D I, .m1T A B E F, .m3T A B E F, .m1T A B E G,
  .m3F A B I L, .m3F A B I M, .m3F A B I Q, .m2T A D E F, .m3T A D E F, .m1F A D E I, .m3F A D E I, .m3F A D F I,
  .m1F A D G I, .m3F A D G I, .m3F A D I M, .m3F A D I Q, .m3F A D L Q, .m3T A E F J, .m3T A E F K, .m1F A E G I,
  .m3T A F G J, .m3T A F G K, .m3T A F G M, .m1T A F I J, .m3F A I J L, .m3F A I L M, .m3F A I L Q, .m1T B D E F
]
private def sp1 : List (OrigSpec) := [
  .m2T B D E F, .m3T B D E F, .m1T B D E G, .m1T B D E I, .m3T B D E I, .m1F B D F I, .m1T B D F I, .m3F B D F I,
  .m1F B D G I, .m3F B D G I, .m1F B D G J, .m3T B D G J, .m3T B D G L, .m2T B D I J, .m3T B D I J, .m2F B D I L,
  .m3F B D I L, .m2F B D I M, .m3F B D I M, .m3F B D I Q, .m3F B D L M, .m3F B D L Q, .m3F B D M Q, .m1F B E F G,
  .m2F B E F G, .m3F B E F G, .m2F B E F I, .m1F B E G I, .m1T B E I J, .m3F B E I M, .m2F B F G I, .m3F B F G I
]
private def sp2 : List (OrigSpec) := [
  .m2F B F G J, .m3F B F G J, .m3T B F G J, .m3T B F G M, .m3F B I L M, .m3F B I L Q, .m1T D E F G, .m2F D E F G,
  .m3F D E F G, .m2F D E F I, .m3F D E F I, .m1F D E F J, .m2F D E F J, .m2F D E G J, .m2F D E G L, .m1F D E I L,
  .m2F D E I L, .m3F D E I L, .m1F D E I M, .m1T D E I M, .m2F D E I M, .m1F D E I Q, .m2F D E I Q, .m2F D E J L,
  .m1F D E J M, .m2F D E J M, .m1F D E L M, .m2F D E L M, .m1F D E L Q, .m2F D F G I, .m3F D F G I, .m1T D F G J
]
private def sp3 : List (OrigSpec) := [
  .m2F D F G J, .m2F D F G L, .m3T D F G M, .m3T D F I M, .m2T D F J O, .m3T D F J O, .m2T D G I L, .m3F D G J L,
  .m3F D I J L, .m1T D I J M, .m3F D I J Q, .m3F D I K L, .m1F D I L M, .m1T D I L M, .m2F D I L M, .m3F D I L M,
  .m3T D I L M, .m2T D I L O, .m3T D I L O, .m2F D I L Q, .m3F D I L Q, .m2F D I L R, .m3F D I L R, .m3F D I M Q,
  .m3T D I M Q, .m3F D I M R, .m2F D I Q R, .m3F D I Q R, .m3F D M O Q, .m2F D M Q R, .m3F D M Q R, .m2F E F G I
]
private def sp4 : List (OrigSpec) := [
  .m3F E F G I, .m1F E F G J, .m2F E F G J, .m3F E F G J, .m1F E F G K, .m3F E F G L, .m3F E F G O, .m1F E F I L,
  .m1F E F I O, .m2T E F J K, .m2T E F J M, .m2T E F J O, .m2T E G I J, .m2T E G I L, .m2F E G J L, .m2T E G J O,
  .m3T E G J O, .m2F E I J M, .m3F E I K L, .m2T E I K M, .m2F E I L M, .m2T E I L M, .m3F E I L M, .m3T E I L M,
  .m2T E I L O, .m3T E I L O, .m1F E I L Q, .m2F E I L Q, .m3F E I L Q, .m3F E I L R, .m2T E I M O, .m2T E J K M
]
private def sp5 : List (OrigSpec) := [
  .m1F E J L Q, .m2T E L M O, .m3F E L M O, .m3F E M O Q, .m3T E O Q R, .m1F F G I J, .m2T F G I J, .m1F F G I K,
  .m1F F G I L, .m1F F G I O, .m3F F G I Q, .m1F F G J K, .m2F F G J K, .m2T F G J K, .m3T F G J K, .m1F F G J L,
  .m1T F G J L, .m3F F G J L, .m3T F G J L, .m2T F G J M, .m3T F G J M, .m2T F G J O, .m3T F G J O, .m1T F G J Q,
  .m1F F G K L, .m3F F G K L, .m2T F G K M, .m3T F G K M, .m2T F G K O, .m3T F G K O, .m2T F G L M, .m2T F G M O
]
private def sp6 : List (OrigSpec) := [
  .m3F F G M Q, .m2F F I J K, .m3F F I K L, .m2T F I L O, .m3T F I L O, .m2T F I M O, .m2F F J K L, .m3F F J K L,
  .m3T F J K M, .m2T F J K O, .m3T F J K O, .m3T F J K Q, .m3T F J O R, .m3T F K L M, .m1T F K M O, .m2F F K M O,
  .m3T F K M O, .m1T F K M R, .m3T F K O Q, .m2T F L M O, .m2F F M O Q, .m3F F M O Q, .m3T F M Q R, .m3T F O Q R,
  .m1T G I J K, .m1F G I K L, .m3F G I K L, .m2T G I K M, .m2T G I K O, .m1T G I L M, .m2F G I L M, .m2T G I L M
]
private def sp7 : List (OrigSpec) := [
  .m3T G I L M, .m2T G I L O, .m3T G I L O, .m3F G I L Q, .m2T G I Q R, .m3T G I Q R, .m2F G J K L, .m3F G J K L,
  .m1T G J K M, .m2F G J K M, .m2T G J K M, .m3T G J K M, .m2T G J K O, .m3T G J K O, .m2T G J K Q, .m2T G J K R,
  .m1T G J L M, .m2F G J L M, .m2T G J L O, .m3T G J L O, .m1F G J L Q, .m2F G J L Q, .m3F G J L Q, .m2T G J L R,
  .m2T G J M O, .m2F G J M Q, .m1F G J M R, .m2F G J O R, .m1T G J Q R, .m2T G K L M, .m3T G K L M, .m1T G K L O
]
private def sp8 : List (OrigSpec) := [
  .m1F G K L Q, .m1F G K L R, .m1F G K M R, .m3T G K M R, .m3T G K O R, .m2T G L M O, .m3F G L M O, .m3T G L M O,
  .m2F G L M Q, .m3F G L M Q, .m3F G L M R, .m3T G L M R, .m2F G L Q T, .m3F G L Q T, .m3T G M Q R, .m3T G O Q R,
  .m2F I J K L, .m3F I J K L, .m1F I J K M, .m2F I J K M, .m3F I J K M, .m1F I J K O, .m3F I J K O, .m3F I J K R,
  .m1F I J L M, .m2F I J L O, .m3F I J L O, .m1F I J L Q, .m2F I J M O, .m2F I J Q R, .m2T I K L M, .m1F I K L Q
]
private def sp9 : List (OrigSpec) := [
  .m2T I K L Q, .m1F I K L S, .m1F I K M R, .m3T I K O T, .m2F I K Q S, .m1F I K Q T, .m2F I K Q T, .m3F I K Q T,
  .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1T I L M Q, .m2F I L M Q, .m3T I L M Q, .m1F I L M R, .m1T I L M R,
  .m3F I L M R, .m2F I L M T, .m3F I L M T, .m1T I L O Q, .m3T I L O Q, .m1F I L Q R, .m2F I L Q R, .m3F I L Q R,
  .m2F I L Q T, .m3F I L Q T, .m2F I L R S, .m3F I L R S, .m2F I M Q R, .m3F I M Q R, .m3F I M Q T, .m2F I M S T
]
private def sp10 : List (OrigSpec) := [
  .m2F I O Q T, .m3F I O Q T, .m2F I Q R S, .m3F I Q R S, .m1F J K L M, .m1F J K L O, .m1F J K L Q, .m2F J K L Q,
  .m3F J K L Q, .m3F J K L R, .m1T J K M O, .m3T J K M O, .m2F J K M Q, .m3F J K M Q, .m1F J K M R, .m3T J K M S,
  .m1F J K O R, .m1T J K O R, .m1T J K Q R, .m1F J K R S, .m2T J K R S, .m3T J K R S, .m2T J L M O, .m3F J L M O,
  .m1T J L M Q, .m3F J L M Q, .m2F J L Q T, .m3F J L Q T, .m2T J L R S, .m1F J M O R, .m3F J M O R, .m2F J M R S
]
private def sp11 : List (OrigSpec) := [
  .m3F J M R S, .m3T J O Q R, .m2T K L M O, .m1T K L M Q, .m2T K L M Q, .m3T K L M Q, .m1T K L M R, .m3T K L M R,
  .m1T K L Q R, .m2T K L Q R, .m3T K L Q R, .m2T K L Q T, .m2T K L R S, .m3T K L R S, .m3F K M O R, .m1T K M Q R,
  .m2T K M Q R, .m3T K M Q R, .m2F K M R S, .m2T K M R S, .m3T K M R S, .m1T K O Q R, .m3T K O Q R, .m3T K O Q S,
  .m2F K O Q T, .m3F K O Q T, .m1T K O R S, .m2T K O R S, .m3T K O R S, .m2F K Q R S, .m1F L M O Q, .m1F L M O R
]
private def sp12 : List (OrigSpec) := [
  .m1T L M Q R, .m2F L M Q R, .m2F L M Q T, .m3F L M Q T, .m2F L M R S, .m3F L M R S, .m2F L O Q R, .m2F L O Q T,
  .m3F L Q R S, .m1T M O Q R, .m3T M O Q R, .m1T M O Q S, .m3T M O Q S, .m2F M O Q T, .m3F M O Q T, .m1T M O R S,
  .m2T M O R S, .m3T M O R S, .m1F M O S T, .m2F M O S T, .m3F M O S T, .m2F M Q R S, .m3F M Q R S, .m2F M Q S T,
  .m2F M R S T, .m3F M R S T, .m2F O Q R S, .m3F O Q R S, .m2T O Q S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F
]
private def sp13 : List (OrigSpec) := [
  .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E M, .k5 A B D E O, .k5 A B D G J, .k5 A B D G K,
  .k5 A B D I M, .k5 A B D J K, .k5 A B D J O, .k5 A B D L O, .k5 A B E F J, .k5 A B E F K, .k5 A B E F M, .k5 A B E F O,
  .k5 A B E I J, .k5 A B E J K, .k5 A B E J O, .k5 A B E L O, .k5 A B F G J, .k5 A B F G K, .k5 A B F G M, .k5 A B F G O,
  .k5 A B F J K, .k5 A B F J M, .k5 A B F J O, .k5 A B F K O, .k5 A B F L O, .k5 A B G J O, .k5 A B G K M, .k5 A B G K O
]
private def sp14 : List (OrigSpec) := [
  .k5 A B G L O, .k5 A D E F K, .k5 A D E F M, .k5 A D E F O, .k5 A D E G J, .k5 A D E G K, .k5 A D E G O, .k5 A D E I J,
  .k5 A D E J K, .k5 A D E J O, .k5 A D F G O, .k5 A D F J O, .k5 A D G J K, .k5 A D G J M, .k5 A D G J O, .k5 A D G M O,
  .k5 A D I L M, .k5 A D I L O, .k5 A E F J K, .k5 A E F J M, .k5 A E F J O, .k5 A E F K M, .k5 A E F K O, .k5 A E F M O,
  .k5 A E G J M, .k5 A E G K O, .k5 A E G L O, .k5 A E I L O, .k5 A E I L R, .k5 A E J K O, .k5 A E K M O, .k5 A E K O S
]
private def sp15 : List (OrigSpec) := [
  .k5 A F G J K, .k5 A F G J M, .k5 A F G K M, .k5 A F G K O, .k5 A F G K R, .k5 A F G L O, .k5 A F G M O, .k5 A F J K M,
  .k5 A F J K O, .k5 A F K O R, .k5 A F K O S, .k5 A F M O S, .k5 A G I L O, .k5 B D E F J, .k5 B D E F K, .k5 B D E F M,
  .k5 B D E F O, .k5 B D E G J, .k5 B D E G K, .k5 B D E G M, .k5 B D E G O, .k5 B D E I J, .k5 B D E I K, .k5 B D E I M,
  .k5 B D E I O, .k5 B D E I Q, .k5 B D E J K, .k5 B D E J L, .k5 B D E J M, .k5 B D E J O, .k5 B D E K M, .k5 B D E L M
]
private def sp16 : List (OrigSpec) := [
  .k5 B D E L O, .k5 B D E M O, .k5 B D F G J, .k5 B D F G K, .k5 B D F G M, .k5 B D F G O, .k5 B D F I J, .k5 B D F J K,
  .k5 B D F J M, .k5 B D F J O, .k5 B D F K M, .k5 B D F K O, .k5 B D F L M, .k5 B D F L O, .k5 B D F M O, .k5 B D G I J,
  .k5 B D G J K, .k5 B D G J M, .k5 B D G J O, .k5 B D G K M, .k5 B D G K O, .k5 B D G L M, .k5 B D G L O, .k5 B D G M O,
  .k5 B D I J M, .k5 B D I J O, .k5 B D I L M, .k5 B D I L O, .k5 B D I M O, .k5 B D I M R, .k5 B D J K M, .k5 B D J K O
]
private def sp17 : List (OrigSpec) := [
  .k5 B D J L O, .k5 B D K M O, .k5 B E F J K, .k5 B E F J M, .k5 B E F J O, .k5 B E F K O, .k5 B E F L O, .k5 B E F M O,
  .k5 B E G J K, .k5 B E G J M, .k5 B E G J O, .k5 B E G K M, .k5 B E G K O, .k5 B E G L M, .k5 B E G L O, .k5 B E G M O,
  .k5 B E I L M, .k5 B E I L O, .k5 B E I M O, .k5 B E J K M, .k5 B E J K O, .k5 B F G J K, .k5 B F G J M, .k5 B F G J O,
  .k5 B F G J R, .k5 B F G K M, .k5 B F G K O, .k5 B F G L M, .k5 B F G L O, .k5 B F G M O, .k5 B F I K O, .k5 B F I L M
]
private def sp18 : List (OrigSpec) := [
  .k5 B F I L O, .k5 B F J K M, .k5 B F J K O, .k5 B F J L O, .k5 B F J M O, .k5 B F J R S, .k5 B F K M O, .k5 B F K O S,
  .k5 B F M O S, .k5 B G I L M, .k5 B G I L O, .k5 B G J K M, .k5 B G J K O, .k5 B G J L O, .k5 B G J R S, .k5 B G K M O,
  .k5 B G K Q R, .k5 B J K M O, .k5 B J K Q R, .k5 B J K R S, .k5 D E F J K, .k5 D E I L O, .k5 D F G J K, .k5 D F G J M,
  .k5 D F G L M, .k5 D F G L O, .k5 D F M O S, .k5 D G I L M, .k5 D G I L O, .k5 D G J K M, .k5 D G J K O, .k5 D G J L M
]
private def sp19 : List (OrigSpec) := [
  .k5 D G J L O, .k5 D G L M O, .k5 D G L M R, .k5 D I K M O, .k5 D I L M O, .k5 D I L M R, .k5 D I L O Q, .k5 D I L O S,
  .k5 D I M R S, .k5 D J L M O, .k5 D J L M R, .k5 D J M Q R, .k5 E F J K M, .k5 E F J K O, .k5 E F J L M, .k5 E F J L O,
  .k5 E F J M O, .k5 E F J M R, .k5 E F J O S, .k5 E F J Q R, .k5 E F J R S, .k5 E F K L M, .k5 E F K M O, .k5 E F K O S,
  .k5 E F K Q R, .k5 E F K R S, .k5 E F L M O, .k5 E F M O S, .k5 E F M O T, .k5 E F M Q R, .k5 E F M R S, .k5 E G I L O
]
private def sp20 : List (OrigSpec) := [
  .k5 E G J K M, .k5 E G J K O, .k5 E G J L O, .k5 E G J M O, .k5 E G J O S, .k5 E G K O S, .k5 E G K R S, .k5 E G L M O,
  .k5 E I K M O, .k5 E I L M O, .k5 E I L M R, .k5 E I L O R, .k5 E I L O S, .k5 E I L R S, .k5 E J K M O, .k5 E J K M R,
  .k5 E J K O S, .k5 E J K Q R, .k5 E J K R S, .k5 E J L M O, .k5 E J L Q R, .k5 E J M Q R, .k5 E J O Q R, .k5 E K M O T,
  .k5 E K M Q R, .k5 E K M R S, .k5 E K O Q R, .k5 E K O R S, .k5 E M O R S, .k5 E M O S T, .k5 E O R S T, .k5 F G J K M
]
private def sp21 : List (OrigSpec) := [
  .k5 F G J K O, .k5 F G J K Q, .k5 F G J K R, .k5 F G J K S, .k5 F G J L M, .k5 F G J L O, .k5 F G J M O, .k5 F G J M R,
  .k5 F G J O S, .k5 F G J Q R, .k5 F G J R S, .k5 F G K L M, .k5 F G K M O, .k5 F G K O R, .k5 F G K O S, .k5 F G K O T,
  .k5 F G K Q R, .k5 F G K R S, .k5 F G L M O, .k5 F G L M Q, .k5 F G L Q R, .k5 F G M O S, .k5 F G M O T, .k5 F G M Q R,
  .k5 F G M R S, .k5 F G O Q S, .k5 F G O R S, .k5 F I K L M, .k5 F I K M O, .k5 F I K O S, .k5 F I L M O, .k5 F I L M S
]
private def sp22 : List (OrigSpec) := [
  .k5 F J K M O, .k5 F J K M Q, .k5 F J K M R, .k5 F J K O R, .k5 F J K O S, .k5 F J K O T, .k5 F J K Q R, .k5 F J K R S,
  .k5 F J L M O, .k5 F J L M Q, .k5 F J L M R, .k5 F J L M S, .k5 F J L Q R, .k5 F J M O S, .k5 F J M O T, .k5 F J M Q R,
  .k5 F J M R S, .k5 F J O R S, .k5 F J O S T, .k5 F K L M O, .k5 F K L M Q, .k5 F K L M R, .k5 F K L M S, .k5 F K L Q R,
  .k5 F K M O S, .k5 F K M O T, .k5 F K M Q R, .k5 F K M R S, .k5 F K M R T, .k5 F K O Q R, .k5 F K O Q S, .k5 F K O R S
]
private def sp23 : List (OrigSpec) := [
  .k5 F K R S T, .k5 F L M Q R, .k5 F M O Q R, .k5 F M O Q S, .k5 F M O Q T, .k5 F M O R S, .k5 F M O S T, .k5 F M R S T,
  .k5 F O R S T, .k5 G I K M O, .k5 G I K O S, .k5 G I K R S, .k5 G I L M O, .k5 G I L M R, .k5 G I L M S, .k5 G I L O S,
  .k5 G I L R S, .k5 G I L R T, .k5 G I M O S, .k5 G I M Q R, .k5 G I M R S, .k5 G I R S T, .k5 G J K M O, .k5 G J K M Q,
  .k5 G J K M R, .k5 G J K O S, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K R S, .k5 G J L M O, .k5 G J L M Q, .k5 G J L M R
]
private def sp24 : List (OrigSpec) := [
  .k5 G J L Q R, .k5 G J L R T, .k5 G J M O S, .k5 G J M Q R, .k5 G J M R S, .k5 G J O Q R, .k5 G J O R S, .k5 G K L M O,
  .k5 G K L M Q, .k5 G K L M R, .k5 G K L Q R, .k5 G K M O S, .k5 G K M O T, .k5 G K M Q R, .k5 G K M Q S, .k5 G K M R S,
  .k5 G K O Q R, .k5 G K O R S, .k5 G K R S T, .k5 G L M Q R, .k5 G L M Q S, .k5 G L M R S, .k5 G L R S T, .k5 G M O Q T,
  .k5 G M O R S, .k5 G M O S T, .k5 G M R S T, .k5 G O R S T, .k5 I K L Q T, .k5 I K O R S, .k5 I L M Q R, .k5 I L M R S
]
private def sp25 : List (OrigSpec) := [
  .k5 I L O R S, .k5 J K M O S, .k5 J K M Q R, .k5 J K M R S, .k5 J K O Q R, .k5 J K O Q S, .k5 J K O Q T, .k5 J K O R S,
  .k5 J K O S T, .k5 J K R S T, .k5 J L M Q R, .k5 J L M R S, .k5 J L R S T, .k5 J M O Q R, .k5 J M O Q S, .k5 J M O R S,
  .k5 J M O S T, .k5 J O R S T, .k5 K L M O Q, .k5 K L M O R, .k5 K L M O S, .k5 K L M O T, .k5 K L M Q R, .k5 K L M Q S,
  .k5 K L M Q T, .k5 K L M R S, .k5 K L M R T, .k5 K L M S T, .k5 K L Q R T, .k5 K L Q S T, .k5 K L R S T, .k5 K M O Q R
]
private def sp26 : List (OrigSpec) := [
  .k5 K M O Q S, .k5 K M O Q T, .k5 K M O R S, .k5 K M O S T, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 K O R S T,
  .k5 M O R S T, .k6 A B D F G I, .k6 A B D G I M, .k6 A B D G I Q, .k6 A B D G I S, .k6 A B D G I T, .k6 A B D G J M, .k6 A B D G J Q,
  .k6 A B D G L M, .k6 A B D G M Q, .k6 A B D I J K, .k6 A B D I K T, .k6 A B D I L M, .k6 A B D I L Q, .k6 A B D I M Q, .k6 A B D I M R,
  .k6 A B D I M S, .k6 A B D I M T, .k6 A B D I O Q, .k6 A B D I Q R, .k6 A B D I Q S, .k6 A B D I Q T, .k6 A B D I R S, .k6 A B D I S T
]
private def sp27 : List (OrigSpec) := [
  .k6 A B D J L Q, .k6 A B D J M Q, .k6 A B D L M Q, .k6 A B D L R S, .k6 A B D L R T, .k6 A B D M Q R, .k6 A B D M S T, .k6 A B D Q R S,
  .k6 A B D Q S T, .k6 A B E I L Q, .k6 A B E I Q R, .k6 A B E I Q S, .k6 A B E I Q T, .k6 A B F G I Q, .k6 A B I J K L, .k6 A B I L M Q,
  .k6 A B I L Q T, .k6 A B I L R S, .k6 A B I M Q R, .k6 A B I Q R S, .k6 A B I Q S T, .k6 A B L M O Q, .k6 A B M Q R S, .k6 A B Q R S T,
  .k6 A D E F G I, .k6 A D E I L Q, .k6 A D E L M Q, .k6 A D E L M T, .k6 A D E L Q T, .k6 A D E Q R S, .k6 A D G K L Q, .k6 A D G L M Q
]
private def sp28 : List (OrigSpec) := [
  .k6 A D G L M S, .k6 A D G L Q T, .k6 A D I J K L, .k6 A D I L M Q, .k6 A D I L M T, .k6 A D I L Q T, .k6 A D I L R S, .k6 A D I Q R S,
  .k6 A D L R S T, .k6 A D M Q R S, .k6 A D Q R S T, .k6 A E F G K L, .k6 A E F G Q T, .k6 A E G I Q S, .k6 A E G I S T, .k6 A E I Q R S,
  .k6 A E M Q R S, .k6 A E Q R S T, .k6 A F G I L Q, .k6 A F G I M T, .k6 A F G I Q R, .k6 A F G I Q S, .k6 A F G I R S, .k6 A G I Q R S,
  .k6 A I J K L Q, .k6 A I J K M Q, .k6 A I J K M R, .k6 A I J K Q T, .k6 A I J L M Q, .k6 A I J L Q T, .k6 A I J L R S, .k6 A I J O Q T
]
private def sp29 : List (OrigSpec) := [
  .k6 A I L M Q T, .k6 A I L M R S, .k6 A I L Q R S, .k6 A I M Q R S, .k6 A I M R S T, .k6 A I Q R S T, .k6 A M Q R S T, .k6 B D G J K L,
  .k6 B D G J L Q, .k6 B D G K M Q, .k6 B D G L M Q, .k6 B D I J K L, .k6 B D I L M Q, .k6 B D I L Q R, .k6 B D I L Q S, .k6 B D I L Q T,
  .k6 B D I L R S, .k6 B D I M Q R, .k6 B D I M R S, .k6 B D I Q R S, .k6 B D I Q S T, .k6 B D L M O Q, .k6 B D M Q R S, .k6 B D Q R S T,
  .k6 B E F G K L, .k6 B E F G O R, .k6 B E F J K L, .k6 B E I L M Q, .k6 B E I L Q T, .k6 B E I M S T, .k6 B E M Q R S, .k6 B F G I K Q
]
private def sp30 : List (OrigSpec) := [
  .k6 B F G I L Q, .k6 B F G I M Q, .k6 B F G I M S, .k6 B F G I O Q, .k6 B F G I Q S, .k6 B F G I R S, .k6 B F G I S T, .k6 B F G J K L,
  .k6 B F G L M Q, .k6 B F I L Q T, .k6 B I J K L Q, .k6 B I L Q R S, .k6 B I M Q R S, .k6 B I Q R S T, .k6 B M Q R S T, .k6 D E F G I K,
  .k6 D E F G I L, .k6 D E F G I M, .k6 D E F G I O, .k6 D E F G I Q, .k6 D E F G I R, .k6 D E F G I S, .k6 D E F G I T, .k6 D E F G J K,
  .k6 D E F G J L, .k6 D E F G J Q, .k6 D E F G J R, .k6 D E F G K L, .k6 D E F G K M, .k6 D E F G K O, .k6 D E F G L M, .k6 D E F G L Q
]
private def sp31 : List (OrigSpec) := [
  .k6 D E F G M Q, .k6 D E F G O Q, .k6 D E F G O R, .k6 D E F I L Q, .k6 D E F I M T, .k6 D E F J K L, .k6 D E F J L M, .k6 D E F J L Q,
  .k6 D E F J L S, .k6 D E F L M T, .k6 D E F O Q T, .k6 D E G J K L, .k6 D E G J L M, .k6 D E G J L Q, .k6 D E G J M Q, .k6 D E G J Q T,
  .k6 D E G K L Q, .k6 D E G K M Q, .k6 D E G L M Q, .k6 D E G L Q T, .k6 D E G L R S, .k6 D E I J K L, .k6 D E I J K Q, .k6 D E I K L Q,
  .k6 D E I K M Q, .k6 D E I K O Q, .k6 D E I L M O, .k6 D E I L M Q, .k6 D E I L M T, .k6 D E I L Q R, .k6 D E I L Q S, .k6 D E I L Q T
]
private def sp32 : List (OrigSpec) := [
  .k6 D E I L R S, .k6 D E I M O Q, .k6 D E I M O S, .k6 D E I Q R S, .k6 D E I Q S T, .k6 D E I R S T, .k6 D E J K L Q, .k6 D E J K M Q,
  .k6 D E J L M Q, .k6 D E J L M S, .k6 D E L M O Q, .k6 D E L M O R, .k6 D E L M O S, .k6 D E L O S T, .k6 D E L R S T, .k6 D E M Q R S,
  .k6 D E Q R S T, .k6 D F G I L Q, .k6 D F G I O Q, .k6 D F G I Q T, .k6 D F G J K L, .k6 D F G L M Q, .k6 D F I L M Q, .k6 D F I L M T,
  .k6 D F I L Q T, .k6 D F I L R S, .k6 D F J K L Q, .k6 D F J L M Q, .k6 D G J K L Q, .k6 D G J K M Q, .k6 D G J L M Q, .k6 D G J L R S
]
private def sp33 : List (OrigSpec) := [
  .k6 D G K L Q T, .k6 D G K M O S, .k6 D G K Q R S, .k6 D G L M Q S, .k6 D G L M Q T, .k6 D G L M R S, .k6 D G L Q R S, .k6 D I J K L Q,
  .k6 D I J K M Q, .k6 D I J K O Q, .k6 D I J K O R, .k6 D I J K Q T, .k6 D I J L M Q, .k6 D I J L M T, .k6 D I J L Q T, .k6 D I J L R S,
  .k6 D I J Q R S, .k6 D I L M Q S, .k6 D I L M Q T, .k6 D I L M R S, .k6 D I L M R T, .k6 D I L M S T, .k6 D I L Q R S, .k6 D I L Q S T,
  .k6 D I L R S T, .k6 D I M Q R S, .k6 D I M R S T, .k6 D I Q R S T, .k6 D J K M S T, .k6 D J K Q R S, .k6 D J Q R S T, .k6 D K Q R S T
]
private def sp34 : List (OrigSpec) := [
  .k6 D L M O Q T, .k6 D L M O S T, .k6 D L Q R S T, .k6 D M Q R S T, .k6 E F G I K L, .k6 E F G I K M, .k6 E F G I L M, .k6 E F G I L Q,
  .k6 E F G I M Q, .k6 E F G I M T, .k6 E F G I O Q, .k6 E F G I O R, .k6 E F G I Q R, .k6 E F G I Q S, .k6 E F G I Q T, .k6 E F G J K L,
  .k6 E F G J L Q, .k6 E F G J M Q, .k6 E F G J O Q, .k6 E F G J O R, .k6 E F G J Q T, .k6 E F G K L Q, .k6 E F G L M Q, .k6 E F G L M R,
  .k6 E F G L M S, .k6 E F G L M T, .k6 E F G M O Q, .k6 E F I J K L, .k6 E F I L M Q, .k6 E F I L M T, .k6 E F I L Q T, .k6 E F I M O Q
]
private def sp35 : List (OrigSpec) := [
  .k6 E F I Q R S, .k6 E F J K L Q, .k6 E F J K M Q, .k6 E F J L M Q, .k6 E F J L Q T, .k6 E F L O S T, .k6 E F M O Q T, .k6 E F M O S T,
  .k6 E G J K L Q, .k6 E I J K L Q, .k6 E I J K L R, .k6 E I J K L S, .k6 E I J K L T, .k6 E I J K M Q, .k6 E I J K M R, .k6 E I J K O Q,
  .k6 E I J K Q T, .k6 E I J K R S, .k6 E I J L M Q, .k6 E I J L M T, .k6 E I J L Q T, .k6 E I J M O R, .k6 E I K M Q T, .k6 E I K O S T,
  .k6 E I L M Q T, .k6 E I L Q R S, .k6 E I L Q S T, .k6 E I M Q R S, .k6 E I M R S T, .k6 E I Q R S T, .k6 E L M O Q T, .k6 E L M O S T
]
private def sp36 : List (OrigSpec) := [
  .k6 E L M R S T, .k6 E M Q R S T, .k6 F M Q R S T, .k6 G I L Q R S, .k6 G I Q R S T, .k6 G J K L Q T, .k6 G J Q R S T, .k6 G K M O S T,
  .k6 G K M Q R S, .k6 G L M Q R S, .k6 G L M R S T, .k6 I J K L Q T, .k6 I J K L R S, .k6 I J K M O Q, .k6 I J K M O R, .k6 I J K M O S,
  .k6 I J K M Q R, .k6 I J K M Q T, .k6 I J K M R S, .k6 I J K M S T, .k6 I J K O Q T, .k6 I J K O S T, .k6 I J K Q R S, .k6 I J K Q S T,
  .k6 I J K R S T, .k6 I J L M O S, .k6 I J L M Q T, .k6 I J L M R S, .k6 I J L M R T, .k6 I J L O Q T, .k6 I J L O S T, .k6 I J L Q R S
]
private def sp37 : List (OrigSpec) := [
  .k6 I J L R S T, .k6 I J M O Q T, .k6 I J M O S T, .k6 I J M Q R S, .k6 I J M R S T, .k6 I J Q R S T, .k6 I K M R S T, .k6 I K Q R S T,
  .k6 I L M O S T, .k6 I L M Q R S, .k6 I L M R S T, .k6 I L Q R S T, .k6 I M Q R S T, .k6 J L M O S T, .k6 L M Q R S T, .k6 M O Q R S T,
  .j44 A G B D E F, .j44 A G D E B F, .j44 A I B D B G, .j44 A I B D F G, .j44 A I B E F G, .j44 A I D E B F, .j44 A I D E B G, .j35 A I B D F G,
  .j35 A I B E F G, .j35 A I D B E G, .j35 A I D B F G, .j35 A I D E F G, .j44 A J B D E F, .j44 A J B E F G, .j44 A J D E B F, .j44 A J D E B G
]
private def sp38 : List (OrigSpec) := [
  .j44 A J D E F G, .j44 A J D I B F, .j44 A J D I B G, .j44 A J D I E G, .j44 A J D I F G, .j44 A J E I B F, .j44 A J E I F G, .j35 A J I B D G,
  .j35 A J I D E G, .j35 A J I E F G, .j44 A K B G E F, .j44 A K D E B F, .j44 A K E I F G, .j44 A K G J B D, .j35 A L D B F K, .j35 A L G E F J,
  .j35 A L I B D G, .j35 A L I B D J, .j35 A L I B E J, .j35 A L I B G J, .j35 A M B B D I, .j35 A M D B E I, .j35 A M D E I L, .j35 A M E B D I,
  .j35 A M E D I L, .j35 A M I B D G, .j35 A M I B D J, .j35 A M I B D L, .j35 A M I D E L, .j35 A M I E G L, .j35 A Q B D I L, .j35 A Q B E I L
]
private def sp39 : List (OrigSpec) := [
  .j35 A Q D B E I, .j35 A Q D B E L, .j35 A Q D E I L, .j35 A Q D F G I, .j35 A Q D F I L, .j35 A Q D I J K, .j35 A Q E D I L, .j35 A Q I B D G,
  .j35 A Q I B D J, .j35 A Q I E F G, .j35 A Q I F G J, .j35 A Q I G J L, .j35 A Q I G L M, .j35 A Q M B D I, .j35 A Q M D E L, .j35 A Q M D I L,
  .j35 A Q M I J K, .j35 A Q M I J L, .j44 B I D E F G, .j35 B I D E F G, .j44 B J D E F G, .j44 B J D G E F, .j44 B J D I E G, .j44 B J D I F G,
  .j44 B J E I F G, .j35 B J I E F G, .j44 B K D E F G, .j44 B K D I F G, .j44 B K D I F J, .j44 B K D J F G, .j44 B K E I F G, .j44 B K G J E F
]
private def sp40 : List (OrigSpec) := [
  .j44 B L D E E I, .j44 B L D E F K, .j44 B L D E G J, .j44 B L D E G K, .j44 B L D E J K, .j44 B L D J F G, .j35 B L D E F G, .j35 B L D E G J,
  .j35 B L D E G K, .j35 B L D E J K, .j35 B L D F G J, .j35 B L D F G K, .j35 B L D F J K, .j35 B L D G J K, .j35 B L I D G J, .j35 B L I D G K,
  .j35 B L I D J K, .j35 B L I E F G, .j35 B L I E F J, .j35 B L I E F K, .j35 B L I F G K, .j44 B M D E F I, .j44 B M D E G I, .j44 B M D E G K,
  .j44 B M D I E G, .j44 B M D I F G, .j44 B M D I F J, .j44 B M D I F K, .j44 B M E I F G, .j44 B M E L F J, .j44 B M I L D G, .j44 B M I L G K
]
private def sp41 : List (OrigSpec) := [
  .j35 B M D E G L, .j35 B M D E I L, .j35 B M D E J L, .j35 B M D F G I, .j35 B M D F G K, .j35 B M I D G L, .j35 B M I D J K, .j35 B M I D J L,
  .j35 B M L D G K, .j44 B Q D E E I, .j44 B Q D E F I, .j44 B Q D L G K, .j35 B Q D D I L, .j35 B Q D E G L, .j35 B Q D E G O, .j35 B Q D E I L,
  .j35 B Q D E J L, .j35 B Q D E L M, .j35 B Q D F G I, .j35 B Q D F J L, .j35 B Q D F L M, .j35 B Q D G L M, .j35 B Q I D G J, .j35 B Q I D I L,
  .j35 B Q I D J L, .j35 B Q I D L M, .j35 B Q I E J L, .j35 B Q M D I L, .j35 B Q M E I L, .j35 B Q M F G I, .j35 B R Q D G K, .j35 B R Q D G M
]
private def sp42 : List (OrigSpec) := [
  .j35 D I E E F G, .j35 D I G E F G, .j35 D J I E F G, .j44 D K G J E F, .j35 D K I E F G, .j35 D K J E F G, .j44 D L G J E F, .j44 D L G J F K,
  .j35 D L E F G K, .j35 D L E I J K, .j35 D L G E F G, .j35 D L G E F J, .j35 D L G E F K, .j35 D L G E J K, .j35 D L I E F G, .j35 D L I E F J,
  .j35 D L I E F K, .j35 D L I E G J, .j35 D L I E G K, .j35 D L I E J K, .j35 D L I F G J, .j35 D L I F G K, .j35 D L I F J K, .j35 D L I G J K,
  .j35 D L I I J K, .j44 D M G L F J, .j44 D M I L E F, .j44 D M I L E G, .j44 D M I L E J, .j44 D M I L E K, .j44 D M I L F G, .j44 D M I L F J
]
private def sp43 : List (OrigSpec) := [
  .j44 D M I L F K, .j44 D M I L G J, .j44 D M I L G K, .j44 D M I L J K, .j44 D M J L F K, .j35 D M E E I L, .j35 D M E F G L, .j35 D M E F I L,
  .j35 D M E I J K, .j35 D M I E F G, .j35 D M I E F J, .j35 D M I E F K, .j35 D M I E G J, .j35 D M I E G L, .j35 D M I E J K, .j35 D M I E J L,
  .j35 D M I F G J, .j35 D M I F G L, .j35 D M I F J L, .j35 D M I G J L, .j35 D M I I J K, .j35 D M L E F G, .j35 D M L E F J, .j35 D M L I J K,
  .j44 D O G J E F, .j44 D O G K E M, .j44 D O G L J K, .j44 D O G M E K, .j44 D O I L E F, .j44 D O I L E G, .j44 D O I L E I, .j44 D O I L E J
]
private def sp44 : List (OrigSpec) := [
  .j44 D O I L E K, .j44 D O I L E M, .j44 D O I L F J, .j44 D O I L G I, .j44 D O I L L M, .j44 D O I M E F, .j44 D O I M G I, .j35 D O I E F G,
  .j35 D O M E F G, .j35 D O M E F K, .j44 D Q F I I L, .j44 D Q G K E O, .j44 D Q G L E O, .j44 D Q G L F K, .j44 D Q G L F M, .j44 D Q G M E J,
  .j44 D Q G M E L, .j44 D Q G M E O, .j44 D Q G M F K, .j44 D Q I M E I, .j44 D Q I M E L, .j44 D Q I M E O, .j44 D Q I M F J, .j44 D Q I M F K,
  .j44 D Q I M G K, .j44 D Q I M I L, .j44 D Q J K E O, .j44 D Q L M I L, .j35 D Q E E I L, .j35 D Q E F G L, .j35 D Q E F I L, .j35 D Q E I J K
]
private def sp45 : List (OrigSpec) := [
  .j35 D Q E I L M, .j35 D Q I E F G, .j35 D Q I E F J, .j35 D Q I E F L, .j35 D Q I E G J, .j35 D Q I E G L, .j35 D Q I E G M, .j35 D Q I E I L,
  .j35 D Q I E I M, .j35 D Q I E J L, .j35 D Q I E J M, .j35 D Q I E K L, .j35 D Q I E L M, .j35 D Q I F G I, .j35 D Q I F G J, .j35 D Q I F G K,
  .j35 D Q I F G L, .j35 D Q I F G M, .j35 D Q I F J L, .j35 D Q I F J M, .j35 D Q I F K L, .j35 D Q I F K M, .j35 D Q I F L M, .j35 D Q I G J L,
  .j35 D Q I G J M, .j35 D Q I G K L, .j35 D Q I G K M, .j35 D Q I G L M, .j35 D Q I I L M, .j35 D Q I J K L, .j35 D Q I J L M, .j35 D Q J E I L
]
private def sp46 : List (OrigSpec) := [
  .j35 D Q K E I L, .j35 D Q L E I L, .j35 D Q M E F G, .j35 D Q M E F O, .j35 D Q M E G J, .j35 D Q M E G K, .j35 D Q M E G L, .j35 D Q M E G O,
  .j35 D Q M E I L, .j35 D Q M E J L, .j35 D Q M G J K, .j35 D Q M I J K, .j44 D R G K E O, .j44 D R G L E O, .j44 D R G M F J, .j44 D R G M F K,
  .j44 D R G M J K, .j44 D R G Q F J, .j44 D R G Q F K, .j44 D R G Q F M, .j44 D R G Q J K, .j44 D R G Q K M, .j44 D R I L G M, .j44 D R I M F K,
  .j44 D R I M G J, .j44 D R I M G K, .j44 D R I Q F J, .j44 D R I Q F K, .j44 D R I Q G K, .j44 D R I Q G M, .j44 D R J K E O, .j44 D R J L E O
]
private def sp47 : List (OrigSpec) := [
  .j44 D R J M G K, .j44 D R J Q G K, .j44 D R J Q G M, .j44 D R L M E O, .j35 D R L E K M, .j35 D R L I K M, .j35 D R Q E G J, .j35 D R Q E G K,
  .j35 D R Q E G L, .j35 D R Q E I K, .j35 D R Q E I L, .j35 D R Q E I M, .j35 D R Q E J K, .j35 D R Q E J M, .j35 D R Q E L O, .j35 D R Q G J K,
  .j35 D R Q G L M, .j35 D R Q I J K, .j35 D R Q I K O, .j35 D R Q I L M, .j35 D R Q I M O, .j35 D R Q L M O, .j35 D S I E I M, .j35 D S I E L M,
  .j35 D S I F L R, .j35 D S I G J R, .j35 D S I G K R, .j35 D S I G L R, .j35 D S I G M R, .j35 D S I J K R, .j35 D S I J L R, .j35 D S I L Q R
]
private def sp48 : List (OrigSpec) := [
  .j35 D S M G L R, .j35 D S M I L R, .j35 D S M I Q R, .j35 D S Q E L R, .j35 D S Q F M R, .j35 D S Q G K R, .j35 D S Q G L R, .j35 D S Q I K R,
  .j35 D S Q I L R, .j35 D S Q J K R, .j44 E J G I F G, .j35 E L G F J K, .j35 E L I F G J, .j35 E L I F G K, .j35 E L I F J K, .j35 E L I G J K,
  .j35 E L J F G K, .j44 E M G K F J, .j44 E M G L F K, .j44 E M I J F G, .j44 E M I K F G, .j44 E M I L F G, .j44 E M I L F J, .j44 E M I L F K,
  .j44 E M I L G J, .j44 E M I L G K, .j44 E M I L J K, .j35 E M I F G J, .j35 E M I F G K, .j35 E M I F G L, .j35 E M L F G I, .j35 E M L F G J
]
private def sp49 : List (OrigSpec) := [
  .j35 E M L F G K, .j35 E M L F J K, .j35 E M L I J K, .j44 E O G L J K, .j44 E O G M F K, .j44 E O I K F M, .j44 E O I L F G, .j44 E O I L F J,
  .j44 E O I L F K, .j44 E O I L F L, .j44 E O I L F M, .j44 E O I L G K, .j44 E O I L G M, .j44 E O I L J K, .j44 E O I L J M, .j44 E O I L K M,
  .j44 E O I L L M, .j44 E O I M F K, .j44 E O J K F M, .j44 E O J M F K, .j44 E O K M F J, .j35 E O I F G I, .j35 E O I F G J, .j35 E O L F G J,
  .j35 E O L F G K, .j35 E O L F G M, .j35 E O L I J M, .j35 E O M I J K, .j44 E Q G I J L, .j44 E Q G K F O, .j44 E Q G L F O, .j44 E Q I M F O
]
private def sp50 : List (OrigSpec) := [
  .j44 E Q I M G K, .j44 E Q J K F M, .j44 E Q J K F O, .j44 E Q J L F O, .j44 E Q J M F O, .j44 E Q L M F O, .j44 E Q L M I L, .j35 E Q I F G I,
  .j35 E Q I F G J, .j35 E Q I F G K, .j35 E Q I F G L, .j35 E Q I F G M, .j35 E Q I F J L, .j35 E Q I G J L, .j35 E Q I G J M, .j35 E Q I G L M,
  .j35 E Q I J K O, .j35 E Q M F G I, .j35 E Q M F G J, .j35 E Q M F G L, .j35 E Q M F G O, .j35 E Q M F I L, .j35 E Q M F J K, .j35 E Q M F J L,
  .j35 E Q M G J L, .j35 E Q M I J K, .j35 E Q M I K O, .j44 E R F L J O, .j44 E R G J F O, .j44 E R G K F O, .j44 E R G L F O, .j44 E R G M F O
]
private def sp51 : List (OrigSpec) := [
  .j44 E R I K F O, .j44 E R I L F O, .j44 E R I L G J, .j44 E R I L G K, .j44 E R I L G O, .j44 E R I M F O, .j44 E R I Q F O, .j44 E R I Q G J,
  .j44 E R I Q G K, .j44 E R I Q G M, .j44 E R J K F M, .j44 E R J K F O, .j44 E R J L F O, .j44 E R J M F O, .j44 E R J M G O, .j44 E R K L F M,
  .j44 E R K L F O, .j44 E R K M F O, .j44 E R L M F O, .j44 E R L M G J, .j44 E R L M G O, .j44 E R L Q F O, .j44 E R L Q I L, .j35 E R L F G O,
  .j35 E R L F J M, .j35 E R Q F G I, .j35 E R Q F G L, .j35 E R Q F G M, .j35 E R Q F G O, .j35 E R Q F I K, .j35 E R Q F I L, .j35 E R Q F J K
]
private def sp52 : List (OrigSpec) := [
  .j35 E R Q F J M, .j35 E R Q F K M, .j35 E R Q F L O, .j35 E R Q F M O, .j35 E R Q G J O, .j35 E R Q G K M, .j35 E R Q I J K, .j35 E R Q I J O,
  .j35 E R Q I K M, .j35 E R Q I K O, .j35 E R Q I L M, .j35 E R Q I M O, .j35 E R Q L M O, .j44 F M G L J K, .j44 F M I L G J, .j44 F M I L G K,
  .j44 F M I L J K, .j44 F M K L J K, .j44 F O G L J K, .j44 F O I L G J, .j44 F O I L G K, .j44 F O I L G M, .j44 F O I L J K, .j44 F O I L J M,
  .j44 F O I L K M, .j44 F O J K G J, .j44 F O J K G M, .j44 F O J L G I, .j44 F Q G L J K, .j44 F Q G L J O, .j44 F Q G L K M, .j44 F Q G L K O
]
private def sp53 : List (OrigSpec) := [
  .j44 F Q G L M O, .j44 F Q G M J K, .j44 F Q G M J O, .j44 F Q G M K O, .j44 F Q I M G K, .j44 F Q I M J K, .j44 F Q I M K O, .j35 F Q G J K M,
  .j44 F R G L J O, .j44 F R G M J K, .j44 F R G M K O, .j44 F R G Q J K, .j44 F R G Q J O, .j44 F R G Q K M, .j44 F R G Q K O, .j44 F R G Q L M,
  .j44 F R G Q M O, .j44 F R I L J M, .j44 F R I L J O, .j44 F R I L M O, .j44 F R I Q J M, .j44 F R J K G O, .j44 F R J Q K O, .j44 F R L M G O,
  .j44 F R L Q J O, .j44 G M I L J K, .j44 G M I L J L, .j44 G M K L J K, .j44 G O I L J K, .j44 G O I L J M, .j44 G O I L K M, .j44 G O I L L M
]
private def sp54 : List (OrigSpec) := [
  .j44 G O J K K M, .j44 G O J K L M, .j44 G O J L L M, .j44 G O L M J K, .j44 G Q I M I L, .j44 G Q I M J K, .j44 G Q I M J L, .j44 G Q I M J O,
  .j44 G Q I M K O, .j44 G Q I M L O, .j44 G Q J L K M, .j44 G Q J L K O, .j44 G Q J L M O, .j44 G Q L M J K, .j44 G Q L M J O, .j44 G Q L M K O,
  .j35 G Q I J K L, .j35 G Q I J K M, .j35 G Q I J L M, .j44 G R I L J K, .j44 G R I L J M, .j44 G R I L J O, .j44 G R I L K M, .j44 G R I L K O,
  .j44 G R I L M O, .j44 G R I M J K, .j44 G R I M J O, .j44 G R I M K L, .j44 G R I M K O, .j44 G R I M L Q, .j44 G R I Q J K, .j44 G R I Q J L
]
private def sp55 : List (OrigSpec) := [
  .j44 G R I Q J M, .j44 G R I Q J O, .j44 G R I Q K L, .j44 G R I Q K M, .j44 G R I Q K O, .j44 G R I Q L M, .j44 G R I Q M O, .j44 G R J L M O,
  .j44 G R J M K O, .j44 G R J M M O, .j44 G R J Q K M, .j44 G R J Q K O, .j44 G R J Q L M, .j44 G R J Q M O, .j44 G R K Q M O, .j44 G R L M J K,
  .j44 G R L M J O, .j44 G R L M K O, .j44 G R L Q J K, .j44 G R L Q J O, .j44 G R L Q K L, .j44 G R L Q K M, .j44 G R L Q K O, .j44 G R L Q M O,
  .j44 G R M Q J O, .j35 G R I J K L, .j35 G R I J K M, .j44 G S I Q K R, .j44 G S I Q L R, .j44 G S I R K O, .j44 G S I R M O, .j44 G S K L M O
]
private def sp56 : List (OrigSpec) := [
  .j44 G S K Q M O, .j44 G S L R J K, .j44 G S L R J O, .j44 G S L R K O, .j44 G S M R K O, .j35 G S I J K L, .j35 G S I J K R, .j35 G S I J L M,
  .j35 G S I J L R, .j35 G S I J Q R, .j35 G S I K M R, .j35 G S I K Q R, .j35 G S I L M Q, .j35 G S I L M R, .j35 G S I L Q R, .j35 G S I M Q R,
  .j44 G T I M L M, .j44 G T I M O Q, .j44 G T I Q L M, .j44 G T I S Q R, .j35 G T I J K Q, .j35 G T I J L M, .j35 G T I J L Q, .j35 G T I J M Q,
  .j35 G T I J R S, .j35 G T I K M Q, .j35 G T I K O S, .j35 G T I K R S, .j35 G T I L M Q, .j35 G T I L M S, .j35 G T I L Q S, .j35 G T I M O Q
]
private def sp57 : List (OrigSpec) := [
  .j35 G T I M O S, .j35 G T I M R S, .j35 G T I Q R S, .j44 I M K L J K, .j44 I O L M J K, .j35 I O L J K L, .j35 I O L J K M, .j35 I O L J L M,
  .j44 I Q L M J K, .j35 I Q M J K L, .j35 I Q M J K O, .j44 I R L M J K, .j44 I R L O J K, .j44 I R M Q J K, .j35 I R L J K M, .j35 I R L J K O,
  .j35 I R L J M O, .j35 I R L K M O, .j35 I R M J K L, .j35 I R M J K O, .j35 I R Q J K L, .j35 I R Q J K M, .j35 I R Q J K O, .j35 I R Q J L M,
  .j35 I R Q J L O, .j35 I R Q J M O, .j35 I R Q K M O, .j44 I S M R Q R, .j44 I S O R M R, .j44 I S O R Q R, .j35 I S M J L R, .j35 I S M L Q R
]
private def sp58 : List (OrigSpec) := [
  .j35 I S Q J K L, .j35 I S Q J K O, .j35 I S Q J K Q, .j35 I S Q J K R, .j35 I S Q J L R, .j35 I S Q L M R, .j35 I S Q L Q R, .j35 I S Q M Q R,
  .j44 I T L O O Q, .j44 I T M S Q R, .j44 I T Q S L R, .j44 I T Q S M R, .j35 I T K Q R S, .j35 I T M J L M, .j35 I T M J L Q, .j35 I T M J O S,
  .j35 I T M J R S, .j35 I T M Q R S, .j35 I T Q J K L, .j35 I T Q J L M, .j35 I T Q J L Q, .j35 I T Q J L R, .j35 I T Q J O S, .j35 I T Q J R S,
  .j35 I T Q K R S, .j35 I T Q L M Q, .j35 I T Q L M R, .j35 I T Q L R S, .j35 I T Q M R S, .j35 I T S J K O, .j35 I T S J M O, .j35 I T S J M R
]
private def sp59 : List (OrigSpec) := [
  .j35 I T S J Q R, .j35 I T S L Q R, .j35 I T S M Q R, .j44 J Q L M K O, .j44 J R K M K L, .j44 J R L M K O, .j44 J R L Q K M, .j44 J R L Q K O,
  .j44 J R L Q M O, .j44 J R M Q K O, .j44 J S L M K O, .j44 J S L Q K O, .j44 J T L M R S, .j44 J T M Q O S, .j44 J T M Q R S, .j44 J T R S M O,
  .j44 K R L M M O, .j44 K R L Q M O, .j44 K S L M Q R, .j44 K S L Q M O, .j44 K S L Q Q R, .j44 K S L R M O, .j44 K S O R Q R, .j35 K S L M Q R,
  .j44 K T L M O Q, .j44 K T L M O S, .j44 K T L M R S, .j44 K T L Q O Q, .j44 K T L Q O S, .j44 K T L Q R S, .j44 K T L R O S, .j44 K T M Q O S
]
private def sp60 : List (OrigSpec) := [
  .j44 K T M Q R S, .j44 K T M R O S, .j44 K T M R R S, .j44 K T O Q R S, .j44 K T Q R M O, .j44 K T Q S M O, .j44 K T R S M O, .j35 K T L M R S,
  .j35 K T Q M O S, .j35 K T Q Q R S, .j35 L S Q M Q R, .j44 L T Q R M O, .j44 L T Q S M O, .j44 L T R S M O, .j35 L T Q M O S, .j35 L T Q M R S,
  .j44 M T O Q Q R, .j35 O T Q Q R S, .j35 O T S Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17))) (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21)))) (.node (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.leaf sp25))) (.node (.node (.leaf sp26) (.leaf sp27)) (.node (.leaf sp28) (.leaf sp29)))))) (.node (.node (.node (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))) (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36)))) (.node (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40))) (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))))) (.node (.node (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))) (.node (.node (.leaf sp49) (.leaf sp50)) (.node (.leaf sp51) (.leaf sp52)))) (.node (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.leaf sp56))) (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.leaf sp60))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P D E F,P L M S,N L M O,P M S T,N D I L],[k A A O,k A A Q,k G G O,k E S E,k D O T,k J D M]), ([N F K O,P F K Q,N I M Q,P I M T,P D F G,N D I L,N K Q R,N G I M,N F G J,P O Q T],[k A A A,k A A B,k A A I,k A A J,k A A Q,k A R T,k D D K,k F M B,k D M R,k I R D,k D L S,k G I A,k B M T,k E G I,k E I I,k D B K,k G M F]),
  ([N D I L,N F G J,P I M T,N K Q R,N I M Q,P O Q T,N J Q R,P D E F,P F K L,P F J L],[k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k G G R,k G G Q,k D D K,k D J E,k B M J,k A G G,k G G O,k A K R,k E R S,k D K G,k D K A,k B M K,k A G F,k E T B,k I R I,k J M B,k I O E,k D M J,k E E B,k G K R,k I L T,k B O A,k E G I,k E I I,k D B F,k G M E]), ([P J K O,N B E F,N A D I,N E I L,N E G J,P O Q T],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k F M B,k B M J,k A K R,k F G F,k D S O,k A K Q,k I Q L,k I E G,k D E G,k B O M,k F Q I]),
  ([P G J Q,P I M T,N I M Q,P O Q T,N K Q R,N J Q R,P D E F,N L Q R,N J L O,N D M Q,N E M Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J E I,k B M J,k B F A,k A G G,k E S I,k A K R,k E R S,k G F R,k D S F,k E B J,k B M K,k J G G,k G R B,k D O D,k A K Q,k G R G,k E S K,k B L F,k I R E,k D O R,k D R L,k G R D,k J M D,k E L D,k E O Q,k G A A,k J M E,k D K S,k E E B,k I R D,k I R G,k D R E,k D E L,k E T D,k F Q I,k B O L]), ([P D E F,N D M Q,N J Q R,N I M Q,P O Q T,N K Q R,N L Q R,N J L O,N E M Q,N D M O],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k J E I,k B M J,k G L G,k E R S,k E B J,k D Q I,k E S K,k J B S,k D O R,k J M F,k A T O,k D O I,k G R K,k G F T]),
  ([P F G J,P I M T,P A B D,N I M Q,N K Q R,P G K L,P L Q T,N D M Q,N A M Q,P K Q T,N J K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B M J,k F G Q,k F G I,k E E D,k D I O,k E A J,k I R G,k E M K,k F E K,k F J R,k F R F,k D A D,k D D B,k F A Q,k I B M,k D F J,k D O R,k G A F,k G M G,k E I I]), ([N J K O,N L M Q,P E F J,N K Q R,N I M Q,P A B D,P G K L,N D M Q,N A M Q,P O Q T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J E I,k B M J,k B E K,k A K R,k E E D,k B K I,k J K G,k J K K,k B K G,k B E T,k F I M,k B E S,k D F R,k F G I,k J M I,k D M R,k I R D,k D G T,k D R E,k G B B,k I B O,k F A L,k I G E,k F T T,k E K K,k B Q B,k F Q D]),
  ([P M Q R,P M O Q,N J L O,P O Q T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k B B S,k E O E,k F G A,k F K S,k F O L,k F O O,k F O Q,k B F A,k F O K,k B B R,k B D K,k A K L,k A O A,k E B G,k J G G,k B D Q,k F O D,k B L F,k F O F,k J M G,k B M Q,k B T M,k B T O,k J M J,k F M B,k I F K,k D S M,k D A D,k I E G,k F A Q]), ([P E I L,P J K M,P O Q T,P M O Q,P L M Q,P M Q T],[k A A A,k A A J,k A A M,k A A O,k A A Q,k B L A,k F K G,k F G F,k B K T,k D T L,k F A Q,k F K O,k D A D,k I D T]),
  ([N I L M,P F J M,P L Q T,N E I L,N F J K,P E J M,P D E J],[k A A M,k A A O,k A A Q,k I D E,k G I L,k B R T,k E L D,k F Q K]), ([P I L M,P D E F,P L M Q,P M Q T],[k A A I,k A A O,k A A Q,k F E T,k B E J,k E S E,k G G O,k J D L,k D O T]),
  ([P J K O,N M Q R,P M Q T,N J M O,P M O Q,P O Q T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G J,k F M B,k E F E,k B M J,k A K R,k B L A,k J M L,k D S O,k B K T,k I E M,k I E G,k F I O,k D A J,k B T O,k I M E,k E S E,k J M O,k D L I,k F F R,k G K F,k G F T,k D O E,k J D F,k D M D,k D R Q,k J M M]), ([P D E F,N D L M,N J K O,N I L M,N M Q R,P M Q T,N K M O,P G K L],[k A A A,k A A O,k A A Q,k E S K,k E R R,k E S E,k D O L,k J D I,k E D T,k G K F,k I Q I,k G F T,k D M R]),
  ([P J K M,N I L M,P E F K,N M Q R,P O Q T,P M O Q,P M Q T],[k A A A,k E D O,k F L S,k J M L,k D S J,k I D F]), ([N I L M,P M Q T,N M Q R,N K M O,P O Q T,P M O Q,P G K L],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k E D O,k F G F,k B L A,k A S I,k D T L,k B K T,k D T I,k F F R,k B B T,k F M S,k J M Q,k J M R,k B T M,k B T O,k J M S,k D Q R,k E D T,k I B O,k F K E,k F A Q,k D A E])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P M R S,P M S T,P O Q T,N J L O,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B S,k B L R,k B M J,k B F A,k F O K,k A K R,k F G F,k B B R,k B L S,k B L T,k B L L,k F G J,k J G G,k D I L,k B D Q,k B L M,k J M K,k A S S,k B L F,k F O F,k E F E,k F I O,k F L K,k F M J,k A Q T,k E B J,k J J S,k D Q L,k J M T,k B B T,k B E J,k F E T,k F K G,k F O J,k J M O,k F M S,k E A M,k B M Q,k B T M,k J M Q,k I B L,k I B O,k I E F,k D M R,k D R D,k D R E,k D R S,k G I F,k B K G,k J D B,k E G M,k D B T,k D D E,k I T R,k F E B]), ([P I L M,N M R S,N L Q R,P M S T,N K Q R,P O Q T,N J L O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B S,k E F I,k B E J,k J E D,k B M J,k B F A,k F G E,k B K R,k B K S,k B I E,k E E T,k E F D,k B I T,k B M K,k F G J,k J G G,k D I L,k B L M,k A S S,k B L F,k E M R,k F K G,k F M J,k J M O,k J M Q,k D J I,k E A M,k B M Q,k B T M,k E E B,k I B L,k F R S,k I B O,k B K I,k D M R,k D D Q,k D Q R,k D R E,k B K G,k I B Q,k F F L,k J D B,k B T S,k B K A,k E G M,k D R F,k D D E,k I T T,k F E B,k F A A,k D L F]),
  ([N F M O,P M Q T,N M Q R,N I L M,P O Q T,N L Q R],[k A A A,k A A B,k A A G,k A A K,k E D O,k B M J,k D T D,k B L A,k D T A,k B K T,k F L K,k E B J,k J J S,k J M T]), ([P F M O,P K Q T,N K Q R,P E F M,P O Q T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k F J E,k I E J,k B M J,k B F A,k F G F,k E E O,k J G G,k I Q M,k B L F,k F A Q,k D A D,k F T T,k F J R,k D F E,k E A J,k F G Q]),
  ([N F M O,N M Q R,P O Q T,N I L M,N L Q R],[k A A G,k A A K,k J O D,k B M J,k B L M,k D T A,k B L O]), ([P M O Q,N M R S,N L Q R,P O Q T,N I L M],[k A A J,k A A O,k A A Q,k B L O,k E D Q,k B L M,k B K S,k J O D,k A S D,k F J E,k A S B,k B T Q,k E S E,k E T J,k J D Q,k A L E,k A Q Q]),
  ([P F G J,P K Q T,N K Q R,P D E F],[k A A A,k A A O,k E S F,k G F T,k E A J,k F E K]), ([P K Q T,N F J M,N K Q R,N J K M,P F M O,P O Q T],[k A A B,k A A I,k A A J,k A A M,k A A O,k A A Q,k J O E,k B F A,k A L J,k B T Q,k J G G,k D A L,k E S E,k J O I,k B L F,k D M Q,k J D B,k D L S,k D R E,k G I A,k E T D,k E L D,k B S A,k F Q K]),
  ([P M S T,P O Q T,N J L O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O A,k B B S,k B M J,k B F A,k F O K,k A K R,k F G F,k B M D,k B B R,k B M K,k B F S,k J G G,k B M E,k B D Q,k B F R,k B L F,k F O F,k B E D,k F I O,k J O B,k J O F,k J O G,k E E M,k E F Q,k I M F,k I M G,k I Q O,k J E E,k J O J,k B K G,k B E A,k B K I,k B D D,k D S M,k E B R,k E E B,k I M B,k I Q L,k D F I,k D M Q,k F T T,k I M A,k F A Q,k E B D,k I E G,k E M Q,k B S D,k F R I]), ([P O Q T,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B S,k B M J,k B F A,k B F B,k A K R,k F G F,k B B R,k B M K,k B F S,k J G G,k F M M,k B D Q,k B F R,k B L F,k J O K,k F O F,k B E D,k F I O,k B M A,k B L O,k D S T,k E E M,k E F Q,k I M F,k I M G,k I Q O,k J E E,k J O J,k B K G,k B E A,k B K I,k B D D,k D S M,k E B R,k E E B,k I M B,k I Q L,k D F I,k D M Q,k F T T,k I M A,k F A Q,k E B D,k I E G,k E M Q,k B S D,k F R I]),
  ([N E I L,N G K M,P F G J,N L Q R,P O S T,P F M O,N I L M],[k A A A,k A A B,k A A I,k A A J,k A A O,k A A Q,k B B S,k D L K,k I E J,k A L A,k I B L,k I D D,k B L E,k B T Q,k I B O,k E A R,k A Q J,k G F T,k E K T,k F E F,k F E O,k F Q K,k J K L,k B S D,k D R B,k I E G,k F E I,k D S M]), ([P D E F,P J K R,P R S T,P F G J,N G K M,P E I L,P G K O],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k E S M,k G F T,k G F R,k B S T,k G T S,k F A D,k E L J,k F R E,k F S T]),
  ([P D E I,P I J O,P R S T,P F G J,P E I L,N G K M,P A B D,P G K O,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A G S,k F A D,k F G F,k A G R,k D T Q,k E I D,k F B M,k I F F,k I F G,k A T L,k E B E,k B S T,k D F I,k B G R,k F R E,k G A F,k F S T,k G T S,k E L J]), ([P J K O,N G K M,P R S T,P F G J,P E I L,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B D E,k F M D,k A M L,k F G Q,k A K R,k B K K,k F K M,k F I K,k E A L,k J F E,k E B S,k J O O,k A D S,k B M Q,k D B E,k J O Q,k D A D,k F T T,k I L E,k D F I,k F B R,k I M B,k G M O]),
  ([N D E I,P E L Q,P B G J,N L Q R,P G M O,P K O S,P O S T],[k A A A,k A A B,k A A I,k A A J,k A A M,k A A O,k A A Q,k B B S,k D A D,k A K R,k F T T,k F J I,k J K L,k F I O,k F K B,k D F R,k I M D,k E A R,k B Q E,k G A T,k F Q D,k E K L]), ([N M O Q,P F M O,P F G J,P O S T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k J O L,k E E T,k F O K,k A L A,k F G Q,k F G F,k E D F,k E F S,k B E J,k D T Q,k I Q O,k J E E,k J O M,k D G K,k A M L,k J O R,k A M K,k E A I,k J O S,k A G S,k E K I,k F A Q,k A G R,k F B M,k J K L,k I F I,k F E F,k F I S,k G F T,k D F S,k B M Q,k B Q T,k E I D,k I E T,k G A F,k F B E,k B Q E,k F Q O])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N G K M,N B F G,P F M O,P R S T,P F G J,P D E I,P E I L,P O S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k J O R,k J O T,k E K I,k F A Q,k G M L,k A L A,k F G Q,k F B R,k E A I,k J K L,k F E F,k F I S,k G F T,k D F T,k B Q T,k I E T,k I L A,k F B E,k E D G,k F Q O,k F I J,k B Q E]), ([P G K M,P J M O,N I Q R,N G I M],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A Q,k A S K,k F G F,k B B T,k I Q O,k J F I,k E F T]),
  ([P E I L,P D E I,P F M O,P O S T,P R S T,P F G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k A G S,k F A D,k E D R,k A M L,k F A Q,k G M L,k G R G,k F G Q,k A K R,k F G F,k F B A,k F B R,k F G A,k A L F,k D T Q,k E F E,k I K T,k F B M,k B E L,k A S A,k F G G,k A M T,k J L O,k I D Q,k E A T,k J Q B,k J O R,k J Q A,k E A I,k G A B,k G A G,k J K L,k E J I,k E R J,k F B E,k G A I,k I E T,k B O O]), ([N E I L,P F M O,P F G J,N L Q R,P O S T,N J Q R],[k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E J,k I E E,k F G F,k B T Q,k A O I,k A Q Q,k E S I,k A R D,k I T M,k B E G,k E F T,k J O M,k I Q O]),
  ([P G K M,P D F I,P R S T,P F G J,N I L M,P E I M,N M O S,N I Q R,N G I M],[k A A G,k A A K,k A A M,k D T T,k J Q B,k E A T,k E E Q,k I L O,k I L K,k G M O,k F B R]), ([P F M O,P F G J,P R S T,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O T,k B B S,k F O K,k F G Q,k A K R,k F G F,k A S D,k B D K,k F I K,k D T Q,k F K T,k F O D,k E F E,k J Q E,k B E L,k A L F,k A M L,k J Q D,k F G G,k F J D,k A M K,k F K M,k A G J,k D A D,k D A F,k A S A,k A D S,k B T Q,k F J I,k B E J,k D B E,k F J F,k J Q F,k E B K,k J O R,k J J S,k D G L,k E A I,k E D G,k J O S]),
  ([P E I L,N D I J,P M O R,P J M O,P A B D,P R S T,P D E L],[k A A G,k A A M,k A G R,k A M L,k E I D,k F K M,k D D G,k J F I]), ([P K M O,N G J M,P F G J,P R S T,P O S T,N G I M,N K Q T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k J O L,k J Q G,k J L G,k B B S,k F O K,k A R Q,k D T B,k D T D,k B T K,k D G G,k D I J,k D T T,k E A T,k B D K,k D S Q,k J J S,k B E G,k J J G,k F O D,k F E F,k F J I,k F G R,k G F T,k D A D,k B M Q,k F A S,k A M D,k D A Q,k J Q I,k I D D,k I E O,k A D J,k A G A,k A I T,k D Q D,k D A L,k G A F,k I T F,k I T M,k F B E,k F T J,k G O O,k E O D,k E I M,k J F B,k J F E,k J I D,k D L R,k J K O]),
  ([N G K L,P M O S,P O S T,N L Q R],[k A A A,k A A B,k A A E,k E B J,k E B F,k F L K,k J L O]), ([N G K M,P F G J,P O S T,P R S T,N K Q T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k A A O,k A A Q,k B A M,k J L I,k F O K,k F G Q,k F G F,k A T G,k E A J,k A S M,k J Q J,k D G Q,k D O L,k E A E,k E B K,k J Q K,k F I D,k G B A,k I B M,k A M L,k J O R,k A M K,k E A I,k J K L,k E K L,k F A Q,k B R F,k F J M,k I I I,k E B M,k F K S]),
  ([N J K O,N K L Q,P G K M,P O S T,P R S T,P E I L,N G J K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k A T M,k E A I,k I Q R,k B B S,k B D R,k A K R,k A T L,k J K I,k J K L,k E A E,k F O F,k E Q L,k F A Q,k F I O,k E A J,k A E A,k D A D,k F T T,k D D K,k F J M,k F K A,k I I I,k D F J,k J K Q,k F K S,k I L Q,k E E J,k F E T]), ([N D E I,P J K R,P M O S,P O S T,P R S T,P J K M,P J K Q],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k A E B,k D A D,k F G F,k D D K,k I D T,k I I I,k I L E,k F K Q,k F K S,k F B R,k D T L,k E F E,k G M R]),
  ([P D E I,P M O S,P E I L,P O S T,P R S T],[k A A E,k A A G,k A A M,k A A O,k A A Q,k F A Q,k G R G,k F G F,k J L O,k F G A,k D T L,k E F E,k F A K]), ([P M O S,P E I L,P G K M,P R S T,P O S T,N G J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k F L F,k J O L,k J Q Q,k E A E,k B M L,k D A D,k F K J,k F J I,k J K B,k J Q M,k E A J,k F J Q,k J Q O,k J L A,k E A L]),
  ([P E I L,P F G J,P R S T,P G K M,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J O L,k J Q G,k A M L,k B F A,k F G Q,k A K R,k F G F,k D T B,k D T D,k F K M,k F G J,k A S G,k J Q R,k I Q O,k A S S,k D I J,k E F B,k D T I,k B B E,k B E J,k B B T,k A S M,k J F I,k D T T,k E A T,k F I Q,k I D K,k A J A,k J Q F]), ([N M O S,P F G J,N J Q R,P M O R,N E I L,N K M O],[k A A E,k A A I,k A A J,k A A O,k D S G,k E F B,k B E J,k I D D,k I D F,k D Q D,k B T O,k I T M,k E S I])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N I L M,P G K M,N J Q R,P F G J,P J L Q,P M O S,P O S T,N E I L],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k F L F,k D L I,k I D I,k B B S,k A M I,k A L A,k F G Q,k F G R,k I D D,k F O M,k J L O,k B T T,k I F E,k A K T,k E A E,k D I Q,k B I K,k E M M,k F E O,k B D B,k B I J,k F R G,k G F T,k F M T,k E T Q,k B M Q,k B Q S,k B A G,k F R F,k I E G,k B T E,k D S Q,k F R B,k I T K,k E L D,k D D B,k G I T]), ([P L Q T,P A B D,P R S T,P G K M,P O S T,P F G J,P K O R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J Q G,k J Q S,k B B S,k F L K,k B A O,k B F I,k F O K,k A L A,k F G F,k D T D,k D L L,k I B L,k B D K,k B D R,k I B M,k B F G,k I Q O,k F M O,k E A R,k F O D,k F O F,k D I R,k B I K,k E M M,k F E O,k F J B,k J G O,k J Q T,k D O R,k B I J,k F R F,k J R A,k F I B,k B E J,k I T K,k D R G,k D D B,k D F J,k D O O,k G A F,k E I I,k E I M,k G M G,k G Q J,k F O L,k J K Q,k E F E,k F M J]),
  ([N G K O,P A B D,P F G J,P F K L,P D F K,P J L M,N L Q T,P O S T,N F G K],[k A A A,k A A B,k A A E,k D F J,k D O O,k B B S,k J K I,k J K L,k F E M,k J I A,k G Q B,k G A F,k E I M]), ([N D E F,P F G J,P R S T,P O S T,P G K M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J Q G,k J Q S,k B B S,k B A O,k A D S,k B M Q,k B T O,k F G F,k D T D,k A M I,k B S K,k I B L,k B D K,k I B M,k I E G,k I Q O,k I F E,k F O D,k D B K,k D S Q,k J Q T,k J R B,k J L O,k D S A,k E A M,k J R D,k A T L,k I T K,k J F E,k I G G,k E L Q]),
  ([P F G J,N K Q T,P O S T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J Q G,k J Q L,k B B S,k J L I,k F O K,k A L A,k F G Q,k F G F,k D T D,k J Q S,k J R E,k B D K,k E A J,k I Q O,k I B L,k G F T,k F O D,k E A E,k E A R,k G R K,k J Q T,k G K F,k E T F,k F G A,k F F S,k E F E,k D R G,k F E L]), ([P J L M,P D E F,P O S T,P G J L,N F G K,P R S T,P G J M],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k J O L,k A T S,k F O K,k A G G,k A O F,k E K G,k E R S,k E R T,k E S A,k E S E,k J L S,k E S O,k E T L,k A S S,k I R T,k J D D,k D Q B,k E F E,k J K I,k E O E,k F G A,k F O L,k D O O,k D Q M,k G R E,k I R E,k I R G,k B D D,k D M B,k D R L,k D M J,k E E B,k E T E,k I E A,k I L T,k B R G,k B R T,k D D T,k G J Q,k F Q K,k G A A,k F T Q,k G K Q,k G K R,k D M E,k B O A,k I R F,k E I I,k D L B,k J G Q]),
  ([P B D I,N I M Q,P I J O,P O S T,P A B D,P D F J,N J Q R,P F J L,P D E F],[k A A I,k A A M,k E I D,k G G Q,k G K T,k D K A,k D J T,k G M E,k J G Q,k E I I]), ([P M Q R,P A B D,P O S T,P D E F,N E I L,N J L M,P G K O,P G J Q,P R S T],[k A A A,k A A G,k A A I,k A A M,k A A O,k A A Q,k J O L,k B M O,k E O E,k F G A,k F L E,k F O L,k F O O,k A G G,k A K R,k E R R,k E R S,k E R T,k J L S,k J L R,k D R I,k A G F,k G R B,k A K Q,k E T A,k I R G,k A S L,k A K L,k E G I,k D S M,k E E B,k B D D,k G L I,k I M E,k I Q L,k D B F,k D E G,k J R I,k D D K,k G A A,k F T Q,k B O M,k F Q I]),
  ([P E G J,P J O S,P O S T,P L M Q,P D E F,P G J M,N E I Q,N E I L],[k I G O,k I D G,k J J M,k J M O]), ([N B D I,P L M Q,P O S T,P M O S,P D E F,P G J M,N E I L,N F G J,P G K O,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k D D K,k D E S,k A K R,k E R R,k E R T,k E S A,k G A A,k A K B,k A K Q,k E T A,k A S L,k F F K,k B D D,k I T B,k D S Q,k E E F,k I E G,k I M E,k I Q L,k B O M,k D D T,k I E F,k D R S,k I S S,k D O G,k J I E,k E J L,k J R K,k D E G,k F Q I,k E L A,k E L D,k D L I,k J L O]),
  ([N I L M,P B D I,N J M O,N K O S,P D E F,N L Q R,N G Q R,P A B D,P G J L,P M O S,P O S T],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k A B B,k B F A,k E I D,k A G G,k E R T,k E S E,k E I J,k D J B,k G G O,k G I J,k A G F,k A S S,k J D R,k G L F,k J L O,k D Q B,k E G I,k A Q Q,k E J R,k F L K,k J D E,k B B M,k B S F,k D E F,k D S F,k D R L,k B B L,k G D A,k G B T,k E L L,k D K F,k D J R,k I O O,k G I Q,k E E F,k D B F,k I L T]), ([P D F J,P F J M,P B D I,P A B D,N M Q T,P O S T,P I J O,N E F J],[k A A I,k A A M,k E I D,k G K T,k D J T,k J I E,k J J M,k E I M,k G Q A]),
  ([P A B D,P G K O,P R S T,P D E F,P O S T,N J M O,P M O S,N E I L,N F G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k D O E,k B B S,k D L L,k F O K,k A G G,k E S M,k E R T,k E S A,k E S E,k B D K,k F M O,k A G F,k A S L,k A S S,k J D J,k J D T,k F O D,k D O D,k E G I,k B D D,k D O I,k J R G,k J R J,k E E J,k J R L,k E I D,k J R M,k G G O,k B E J,k J M O,k D R G,k D S A,k G G Q,k G G R,k D J R,k D K F,k J R O,k D B F,k I L T,k E E F,k I O O,k I T B,k G M S,k E I K]), ([N D I L,P F K L,P R S T,P G K O,N K O S,P D E F,P D E K],[k A A G,k A A I,k A A K,k A A O,k A A Q,k G G R,k G K R,k E S A,k E S E,k D K F,k B S Q,k D M K,k J D T,k A D E,k I T B,k I O O,k E O D,k F T I]),
  ([P D I L,P B D I,P R S T,P M O S,P O S T],[k A A E,k A A G,k A A J,k A A M,k A E B,k E O Q,k G F K,k J Q Q,k J L O,k E R O,k D L I,k E F E,k E O L]), ([N F K L,P M O S,P O S T,N L Q R],[k A A A,k A A B,k A A E,k D S F,k D S A,k F L K,k J L O])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P D I Q,N I L M,N F G J,N K M O,N D I L,P I Q T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D D J,k D J B,k B B S,k F F K,k F G F,k E I M,k J E F,k B M R,k B M T,k B O A,k D O B,k G I A,k G K R,k G G S,k D L O,k D M K,k I Q I,k J F E,k D K S]), ([N A B D,P K O R,N I L M,N E G J,N L Q R,N K M O,P G J L,P L Q T,N D I L],[k A A B,k A A J,k A A M,k A A O,k A A Q,k B M Q,k B M T,k F G F,k E S E,k G I A,k J D E,k D L O,k J J F,k I Q I,k D K S]),
  ([P D E F,N B D F,N I L M,N D I L,P K O R,N K M O,P R S T,N D I Q,P F K L],[k A A G,k A A O,k A A Q,k G G R,k G M S,k E S E,k D K E,k J D T,k G I R,k I O O,k D B K]), ([P K O R,P L Q T,P G J L,N D G J,N F G J,N I L M,N K M O,N E I L,N D I L,P R S T,P F K L,N E G J],[k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B T S,k B F I,k F O K,k F G F,k A G F,k B F G,k J S B,k D I K,k J S A,k E G I,k J S D,k B T M,k I B O,k D Q R,k I Q I,k D B R,k D I O,k E G M,k J J F,k J D E]),
  ([N K O R,N D I L,P O S T,N J M O,P M O S,N F G J,P R S T],[k A A I,k A A J,k A A K,k D D K,k D M K,k D S Q,k E B S,k A E B,k G K R,k J Q Q,k B O A,k I E G,k J R Q,k B T O]), ([P A B D,P D E F,P R S T,P O S T,P F K M,N D I L,N J M O,P M O S,N F G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k D O E,k B B S,k A R M,k A J T,k D D K,k D J F,k A G G,k G G O,k E S A,k E S E,k G F R,k B B R,k G G R,k G L F,k F M O,k A G F,k A Q G,k J Q Q,k B D Q,k A L B,k D O D,k E G I,k J R Q,k F O F,k J R G,k A Q L,k D L D,k D K G,k D B K,k J K I,k G I R,k B E J,k B E T,k D O T,k B E S,k J B T,k E I I,k E I M,k G M F,k G Q D,k F O L,k J K Q,k E E J,k J D L]),
  ([P K O S,P I L M,P D E F,P R S T,P O S T,P J K Q,P J K M,N E G J],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A Q,k F M D,k J K I,k E R S,k E S A,k E S E,k B G D,k D K S,k D K T,k I R D,k I R S,k J D D,k F O L,k J K Q,k E E J,k J M O]), ([N K O S,P D E F,P F K L,N D I L,P R S T,P D E K,N F G K],[k J R R,k D O O]),
  ([P D E F,N D I L,P O S T,P R S T,N K M O,P M O S,N F G J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k B B S,k D J F,k F O K,k A G G,k G G O,k E R Q,k E R R,k B B R,k F M O,k J Q K,k J R T,k D T I,k B D Q,k D O D,k A Q I,k G G R,k B B T,k F O F,k G G S,k D K E,k F M T,k J S G,k B M T,k B O A,k G I A,k J S J,k D L O,k D L S,k F M D,k J S I,k D K S,k I Q I]), ([N I L M,N D I L,P O S T,N F G J,N K M O,P M O S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k D D J,k D J B,k J S K,k B B S,k F O K,k A E B,k F O M,k J L O,k B T O,k B B R,k J Q K,k J R T,k J Q Q,k D O B,k A J K,k I B M,k I E G,k D J A,k D O L,k D S Q,k B B T,k I D I,k F M T,k B T T,k D O E,k G G S,k G I S,k J S E]),
  ([P G I Q,P K O S,P I L M,P J O R,P R S T,P O S T,N D G J,P J K M,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A O,k A A Q,k B B S,k J K I,k F L B,k F G E,k F G O,k B E T,k J F D,k D I L,k J I A,k B E S,k J K S,k E G K,k F G I,k J I J,k D B T,k E E K,k I S J,k J I L]), ([P B D G,P L M Q,N L M O,P M Q T,P A B D,N A I L],[k A A I,k A A M,k A A O,k A A Q,k F R R,k F G F,k D I S,k D I L,k J D L,k E G M]),
  ([P K O S,P J O R,P A B D,P I L M,P O S T,P J K M,P R S T,P J K Q,N D I L,N E I L,N F G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k F M D,k J K I,k A M I,k B E J,k F O K,k D M R,k B E T,k I F D,k G I F,k I B Q,k B E S,k A S S,k J S M,k B T S,k F G I,k I R R,k I R S,k I R D,k J K L,k J K Q,k F O L,k E F E,k E M R,k J S O,k D B T,k D D E,k J A A,k F E B,k F A A,k D L F]), ([N D I L,N K M O,P O S T,N F G J,P R S T,P M O S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k J S K,k J S L,k B B S,k D D K,k D J F,k F O K,k A D S,k B M Q,k B T M,k B T O,k B E J,k B B R,k B D G,k A E B,k F M O,k J Q K,k D A T,k B D Q,k F M T,k J Q Q,k D O D,k G I D,k F O F,k J S F,k I B O,k I E F,k I E G,k B K D,k D Q R,k D R E,k D R S,k J S Q,k B T J,k D R B,k A D I,k I E M,k J E J,k J F E,k J J F,k D A J,k F O L,k E I K,k E M B,k E F E,k G O I,k I R T,k D M A]),
  ([P J K O,P G K M,P M O S,N B D I,P G J M,P L M Q,N F G J,P R S T,P O S T,N I Q R],[k A A A,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J F E,k F G F,k D S Q,k E B S,k I Q L,k J Q R,k I E G,k J R L,k B T O]), ([N J K O,N B D L,P A B D,P O S T,N J M O,P M O S,N F G J,N K O S,P R S T,N E Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D R B,k B B S,k E E F,k F O K,k F G F,k B B R,k J Q K,k A S J,k D T J,k I L I,k D A E,k J Q Q,k I B M,k I B O,k D O O,k B T M,k J R Q])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P L M Q,N K O S,N F G J,P R S T,P O S T,N J M O,P A B D,P M O S,P D I L,P I L M],[k A A G,k D O E,k J R S,k A J Q,k G M R,k G Q L,k A J O,k F B R,k F F K,k E I T,k J S T,k B G J,k J S S,k A T I]), ([P J K O,P A B D,P R S T,P O S T,N J M O,P M O S,N F G J,N I Q R],[k A A A,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G J,k D O E,k J F E,k F G F,k A T I,k D S Q,k E B S,k I Q L,k J Q R,k I E G,k J R Q,k B T O]),
  ([P E F J,N E I L,P D I L,P I L M,P G J K,N B D G,P R S T,N J K O,N K M O,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A J Q,k B B S,k I B O,k I E F,k A K B,k F G Q,k F G E,k B B R,k B T G,k D Q R,k D R B,k D R S,k F F K,k B T L,k B D Q,k A D G,k J K I,k J F D,k F O F,k B E T,k E L B,k J K S,k D R E,k B E S,k A B R,k F F B,k E M A,k E F I,k I R D,k F F J,k F F I,k I S J,k E F E,k B R O,k F E T,k F D M,k J K Q]), ([N E I L,P A B D,P R S T,P O S T,P I L M,P M O S,N F G J,N K M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k B M B,k F O G,k J S R,k B B S,k I E E,k A K R,k F G E,k B M A,k E B F,k A K B,k E I B,k B D G,k A O I,k A K Q,k D G J,k F F D,k I B M,k F F K,k G A A,k F M T,k A R A,k A E G,k J J T,k D O L,k J T B,k D E E,k D O R,k D M R,k I B Q,k J T D,k B T S,k B O L,k B T M,k J R Q,k D O O,k J K I,k E L B,k E T I,k F Q I,k D E L,k E T S,k G R D,k J K Q,k F G A,k F E T,k D S S]),
  ([P K O S,P E L Q,N D E I,P A B F,P D F G,P G K L,P I L M,P O S T],[k A A E,k A A I,k A A J,k A A M,k A A Q,k J K I,k D A E,k D A F,k B F A,k A I O,k F T T,k F K F,k A M B,k F B T,k F D F,k A S L,k D F R,k D F J,k F Q D,k G G G,k E K K]), ([P A B D,P I L M,N F G J,P O S T,P M O S,P R S T,N K M O],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k A A O,k A A Q,k F O G,k J O L,k J S R,k J T E,k B B S,k B D O,k E B F,k J L S,k A K B,k E I B,k A M L,k J Q Q,k B D G,k F G D,k F F K,k G A A,k A M K,k D A E,k F T T,k F M T,k A D Q,k B Q B,k J T B,k D A T,k E E B,k J T F,k D T J,k J T A,k I I J,k E F E,k F K S]),
  ([N A B D,N I Q R,N F G J,N B D I],[k A A B,k A A I,k A A J,k A A M,k A A O,k A A Q,k A A S,k B M Q,k F G F,k F Q A,k G A A,k A D G,k B S R,k B O L,k I Q L,k E T D,k B T G]), ([N E I L,N G K O,N A D I,N I L M,N B E F,N K M O,P F J K,P G K L],[k A A B,k A A O,k A A Q,k I B O,k I B M,k A K R,k B O L,k D O L,k A K Q,k I D I,k F Q I,k D E L]),
  ([P M O S,N K Q T,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J L G,k J R F,k B B S,k F O K,k F G F,k A O D,k J S R,k B B R,k J Q K,k A K B,k J R S,k A S J,k F F K,k G A A,k D T I,k J T I,k A D Q,k B B T,k J T G,k D A T,k D B E,k F M T,k D T L,k J T B,k F K Q,k J L O,k D M R,k E E F,k D A Q,k B F I,k E L D,k F D G,k I Q I,k B F G,k D F Q,k D Q R,k F D A,k I T B,k J T J,k A M L,k F A Q,k A M K,k F T T,k E K L,k B Q B,k F Q D]), ([N D E I,N M O S,N L Q R,N F G J],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k E F B,k D A D,k F G F,k F T T,k B E J,k F J I,k D F D,k D F E,k I Q I,k I Q M,k E D S,k E E Q,k J J S]),
  ([N J M O,P G J K,N L Q R,P K M O,N M O S],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A O,k A A Q,k D R M,k J E E,k E E Q,k A R G,k J J S,k F I S,k I R R,k B T M,k E S A]), ([P G I Q,N B D I,P F J K,P K O R,P I K O,N F J M,P R S T,P B F G,P A F G],[k A A G,k A A Q,k E J M,k F T A,k B Q I,k E L J,k G A L,k G T T]),
  ([P A B D,P F J K,P D L Q,P K O R,P B F G,P G K L,N I Q R,P R S T,N F J M,P A F G,N L Q T,P O S T,P D F G,P D I L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k J O L,k J F E,k E I D,k E G I,k E L T,k F T T,k E E E,k G A A,k D B G,k A S I,k D E A,k F D J,k I B O,k J K L,k D T J,k F A I,k J T O,k I T B,k D O O,k F R L,k G A K,k F S T,k G T T,k E L J]), ([P D E F,P G J K,P O S T,N I Q R,N L Q T,P G K L],[k A A B,k A A I,k A A K,k A A O,k A A Q,k E S K,k E R R,k E S A,k I Q L,k I R R,k E E F,k J K L,k I T B,k D O O]),
  ([P K M O,N L Q T,P O S T,P D L Q,N I Q R,P R S T,P D I L,N F G J,N M O S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B S,k E F B,k F F T,k J E E,k F G F,k J E F,k D M Q,k D G J,k D O B,k I Q L,k J T M,k A T E,k E E F,k I Q M,k J T R,k A Q B,k B S S,k D F E,k D I F,k B M Q,k A Q A,k E I D,k J T Q,k A E G,k D R B,k D B S,k J K L,k F D L]), ([P F G M,P D I L,P B F G,P I M O,P M O R,P L M O,P R S T,P E I L,N E I M,P A F G],[k A A G,k A A J,k A A M,k A A O,k G D L,k G E Q,k E Q F,k I A B,k G D I,k G J I,k E I D,k B M Q])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P E I L,N M O S,P R S T,N F G J,P O S T],[k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J O L,k E F B,k A M L,k F K I,k F G F,k J L S,k B E J,k F K M,k J T L,k A S R,k A G S,k F A Q,k G Q S,k D T T,k A G R,k J T S,k E D S,k E F Q,k E F T,k I Q I,k F A S,k B S R,k D F D,k J T T,k D Q D,k I S G,k I T E,k G T J,k F T A,k E L J]), ([P G I Q,N F G J,N L Q R,N M O S,N E I L],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k E F B,k E S A,k F G F,k B E J,k B M Q,k B T M,k B T O,k B T Q,k D I L,k I D E,k I D F,k I E J,k E G K,k D R M,k D S G,k D T D,k I Q M,k J E E,k J J S,k D B S,k D M Q,k F D L]),
  ([P D I L,P A B D,P B E G,P L Q T,N E F M],[k A A M,k A A O,k A A Q,k E I D,k E L D,k A K R,k G A A,k A K Q,k B O O,k F Q I]), ([P A B D,P F J L,N J K O,P B E G,P L Q T,N E F M,N F J M,P D F G],[k A A B,k A A J,k A A Q,k K A D,k B T Q,k E G I,k G G Q,k D B G,k D J M,k G I E]),
  ([P L Q T,P E M O,P A F G,N J K O,P B E G,N E F M,N F J M,P D F G,N L Q R,P G J L],[k A A I,k A A J,k A A M,k A A O,k A A Q,k B T Q,k E S E,k J D E,k D R L,k K A E,k B O B,k F Q A,k G K S,k E O Q]), ([P G J K,P G J L,P O S T,P R S T,N E I L,N M O S,N G I Q],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A T E,k I B Q,k I R R,k E F B,k A T A,k F O K,k I B M,k B T S,k B E J,k I Q L,k D S F,k A G F,k I D D,k I Q I,k E D S,k I E Q,k I Q O,k J J S,k J T M,k D A O,k B S T,k D M L,k D T D,k I Q M,k I E J,k A Q A,k D E I,k B T Q,k K A F,k J K L,k J T R,k J S J,k F F K,k A K B]),
  ([N K Q T,P O S T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R F,k J T K,k B B S,k F O K,k E F B,k K A A,k B E J,k J E F,k K A B,k I D D,k D O B,k D Q D,k K A G,k D M Q,k J E E,k D S G,k E F T,k I D F,k I T E,k B T O,k F F K,k E S E,k A K B,k G M S,k J D T,k G I J,k I O R,k D K K]), ([N K M O,N E F M,N F G Q,P O S T,P R S T,N D I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k G I G,k B T Q,k E F T,k E S E,k G F T,k J D T,k J S K,k I O R,k D K K]),
  ([N E F M,N D I Q,P R S T,N D I L,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k J O L,k B B S,k G I G,k D D K,k D J F,k B T Q,k F O K,k B M L,k A E B,k F M O,k A G G,k E S A,k E S E,k G F T,k G G O,k G M S,k G O F,k D O D,k D Q B,k K A J,k G G S,k J D O,k J E E,k D K R,k I R R,k K A G,k J K A]), ([P K M O,P M O S,P O S T,N L Q R,P M O R],[k A A A,k A A B,k A A I,k J J S,k J E D,k F L K,k B I T,k J L O]),
  ([P M O S,P M O R,P O S T,N D I L,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k G I G,k D D K,k F O K,k A E B,k J Q K,k K A L,k J Q Q,k J S R,k I B M,k G F T,k D O L,k J R E]), ([P I Q R,N D I L,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O L,k B B S,k E O D,k F F K,k F K M,k F L B,k J G S,k F O K,k J L S,k B D K,k K A K,k A M L,k F G I,k F O D,k I E J,k D S T,k D T D,k K A M,k B T K,k D T T,k B E G,k G I J,k I D D,k B T O,k A D J,k D Q D,k I D F,k I T M,k D S G,k F T J,k F L M,k J J S,k D M Q,k I R R]),
  ([N M O R,N D I L,P R S T,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k B B S,k E F A,k B L S,k D T D,k E F T,k F O K,k J E F,k J Q G,k J E E,k D O B,k K A A,k D M Q,k K A B,k K A G]), ([N D I L,P O S T,P R S T],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A M,k A A O,k A A Q,k K A I,k K A O,k K A Q,k B B S,k D D K,k K A M,k B B R,k A E B,k E F B,k B D Q,k G K O,k B E J,k B E F,k A M G,k B E E,k D A R,k F G O,k A G R,k I T E,k I D D,k D Q D]),
  ([N M O S,P M O R,P R S T,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k K A I,k K A R,k B B S,k E F B,k A K B,k B B R,k B E J,k F F K,k B D Q,k B E F,k F O F,k B E E,k F G O,k I T E,k D Q D,k I D D,k K A A,k F G Q,k J Q S,k E A J,k A T G,k F J R,k E A T,k I D A,k J F I]), ([P E I L,P M O S,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k J O L,k J Q Q,k J T K,k K A R,k A M L,k A K R,k B M L,k D A D,k F T T,k A M K,k F F F,k F J I,k F J L,k F J R,k J K B,k B J K,k D G T,k E A J,k F I O,k G B B,k F G Q,k D F R,k E K L,k B Q B,k F Q D])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N F G J,N K M O,P M O S,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S R,k J T K,k K A T,k B B S,k F O K,k F G F,k A K B,k J R S,k B B R,k J Q K,k F F K,k G A A,k A L T,k B D Q,k J T I,k A D Q,k D L G,k B E F,k J T E,k D A T,k B B T,k B E E,k D L I,k F M T,k F D A,k J L O,k J T B,k E L D,k D M R,k E E F,k I Q I,k I T B,k D Q R,k J T J]), ([P M O R,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k K A I,k K A S,k B B S,k F O K,k K A T,k B B R,k J Q K,k K A L,k B D Q,k I B M,k K B A,k F O F,k D O L,k J O I,k J R E]),
  ([P O S T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k K B B,k B B S,k F O K,k B L S,k D T D,k E F A,k E F T,k J Q G,k J E F,k J E E,k K A A,k D O B,k D M Q,k K A B,k K A G]), ([P D I L,P G K R,P E M O,P R S T,N F J M,N E I L,N K R S,N G I Q,P G J K],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k A K B,k A T A,k F F K,k I Q L,k I S O,k E E F,k D R F,k I T B,k I B O,k B S A,k D E A,k F Q K,k G A A,k F S O,k E I D,k E K F,k B O B,k F O R,k G K I,k G F O]),
  ([N F G J,N F K M,P R S T,P D F G,N G J M,P D E J,P E M O,N F J M,N E I L,N E F M,N J K M,N J L M],[k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k B S S,k D M Q,k D O B,k B T Q,k F O K,k F B S,k I B Q,k A T E,k E S A,k E S E,k I Q L,k D E I,k E S K,k I R R,k J D T,k K A F,k D S F,k J K M,k D O S,k K B E,k G G R,k G I A,k G I F,k G K S,k D K I,k D L T,k D B S,k B O B,k I S O,k E G I,k E O D,k D B J,k F T F,k G R T]), ([N E I L,N G K M,P R S T,P E M O,N J K M,N J L M,N I L M,P J M O,P G M O,P F M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k D E R,k B B S,k I E J,k I E L,k I E O,k F O K,k I D D,k A K R,k F G F,k B D K,k B T Q,k D A A,k D A L,k A Q J,k A K Q,k I Q M,k A G F,k A Q A,k K B F,k A L A,k E S G,k G F T,k E T D,k E A R,k A J J,k E K T,k E O K,k F E F,k F E O,k F F K,k G A A,k E B J,k J K M,k B O O,k E S K,k D R F,k F Q I,k D O S,k G T S,k D E K,k E L J,k I J G,k F S R]),
  ([P D E F,P G K L,P E I L,N G J K,P F G J,N G K M,P R S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k A L A,k E S K,k G F T,k G F R,k E T D,k B S T,k F E F,k F A D,k F A Q,k F R E,k J K M,k F S T,k D R F,k E L J,k G T S]), ([P B F G,P J K R,P F G J,P R S T,P A B D,P E I L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k F T T,k A G S,k F A D,k A G R,k G A G,k E I D,k G E Q,k G A F,k E J F,k G T S]),
  ([P B E I,N D Q R,P G M O,N A E F,N B F G,P E I L,N B D I],[k A A I,k A A J,k A A K,k A A M,k A A O,k G A R,k E D R,k E J I,k G T O,k A B D,k I F I,k B Q E]), ([P D E I,N D E J,N J K M,N B F G,P J K R,P E F J,P G M O,P R S T,N D Q R,P E I L],[k A A A,k A A G,k A A I,k A A M,k A A O,k A G S,k J E L,k E K I,k G M L,k G T O,k F B R,k I F I,k I K Q,k B Q E,k D F S,k F Q O]),
  ([N D Q R,P D I L,N G K M,P B G J,P G K L,P R S T,P J K R,P J M O,N J K M,N B F G,P E F J,P G M O,P E I L,N B D I],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k D F I,k G T S,k J E L,k E L K,k A E O,k D D G,k K B K,k A E M,k A F L,k D F A,k G T L,k K B L,k D A D,k I F J,k I L E,k G T O,k E L S,k G B A,k F T E,k B Q O,k F Q T]), ([N D E Q,N A D I,P B G J,N G K M,P G K L,P J K Q,P D L Q],[k A A A,k A A J,k A I L,k G M Q,k G B A,k F Q T,k B Q O]),
  ([P D I L,N B F G,P G M O,N J K M,P J K R,P E F J,P R S T,P B G J,N G K M,P G K L,P J K Q,P E I L,P J M O,P A B D],[k A A A,k A A G,k A A I,k A A M,k A K B,k E I D,k A K A,k K B M,k E L J,k A D A,k F S T,k F T D,k K B O,k F B R,k I K Q,k I L E,k B T F,k D F S,k A D K,k F R D,k F T B,k B Q E,k I M D]), ([N D I L,P E I L],[k A A I,k A A J,k A G R,k D D K,k G A R,k A E A]),
  ([P B D I,N L Q T,P E I L,P E M O,P R S T,N J K M,N J L M,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K B R,k E O K,k A E B,k A K R,k F G F,k E I D,k G E L,k B T L,k I Q M,k B M Q,k B M R,k B O B,k E Q F,k E S A,k E T A,k G F T,k G T J,k I M F,k D M Q,k D O B,k E T K,k I Q L,k I R R,k I S A,k A T E,k B S G,k E E F,k J K M,k E S K,k A D F,k I S F,k D R F,k D O S,k F S Q,k G K I,k E T D,k E K F,k B S A,k G F O,k F O R]), ([N E F J,N B E F,P J M O],[k A A I,k A A J,k A A M,k A A O,k A A Q,k D E A,k B T M,k A K R,k I M F,k E T A])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P D E F,N J K R,N L Q T,P R S T,N J K M,P E F J],[k A A A,k A A B,k A A O,k A A Q,k E T D,k E S A,k D R F,k J K M,k F E F,k I R R,k G F T,k D M Q]), ([P K R S,P E F M,N G K M,P F M O,N J K M,P D G J,P G K L,N I Q S,N L Q T,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A O,k J K M,k B K K,k F D L,k F I D,k J F S,k D M Q,k D F I,k I E T,k G A B,k F B E]),
  ([P B F J,P E F M,P F M O,P K O R,P D E I,P I K R,P R S T,P D L Q,P F J K,N B D I],[k A A B,k A A G,k G A L,k G B L,k A F D,k E Q F,k G T I,k G T T,k I E D]), ([N J K R,P G K L,P E I L,N F J M,P F M O,P D E I,P R S T,N B D I,N G K M,N J K M,N G J M,P E F J],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k B M O,k A M L,k E K I,k F A Q,k G Q S,k F G F,k B M M,k K D A,k A S I,k D G J,k F B B,k A B L,k B Q T,k A E G,k A B K,k D B S,k K D B,k D R F,k D T K,k E A L,k F G Q,k I Q L,k D F E,k E E F,k K D D,k B Q I,k A B D,k F O S,k E J I,k E T K,k A F K,k D E I]),
  ([N F G J,P J K R,P D G J,P R S T,N I Q R,N J K M,N G J M],[k A A G,k A A Q,k D M Q,k B S S,k G T Q,k I S O,k E L J,k F T A]), ([P G K L,N F J M,P E I L,P G M O,N J K M,N G K M,P J M O,P R S T,P F M O,P D E I,N B D I],[k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K B R,k A M L,k G M L,k G Q Q,k F G F,k G A A,k F B A,k F B R,k F F O,k D G J,k I Q M,k D E A,k A E G,k K D E,k D B S,k B G T,k I K Q,k K D F,k D F S,k F G Q,k A F R,k K B I,k B M Q,k K B J,k K B Q]),
  ([P D E I,P F M O,P G M O,N J K M,N J L M,P E I L,N G K M,P J M O,P R S T,P J M R,P E M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A M L,k B F A,k E K I,k F A M,k F A Q,k G M L,k A K R,k F B A,k F G J,k K B S,k F B R,k A G I,k A S S,k G A A,k A E F,k K B T,k I K R,k D B G,k K D G,k A T E,k B A Q,k E B J,k D O B,k E B S,k F D J,k F E F,k J F E,k D F S,k G A F,k G F T,k I M J,k B Q T,k B Q E,k I E T,k F Q O,k F B E]), ([N M O S,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K B D,k B B S,k E F B,k B L R,k F O K,k A K R,k F G F,k D M M,k D T E,k E D I,k E E R,k E G A,k B B R,k B E J,k J E F,k F I K,k I Q M,k I Q O,k J E E,k B D Q,k E B B,k K B G,k F O F,k A M L,k K B R,k K D I,k A M K,k A G J,k B M S,k D A D,k F T T,k J T L,k A D S,k B T M,k F J I,k F G Q,k D B E,k E B J,k D G K,k E A J,k K B Q,k E A L,k J K M,k F D G,k F K B,k D F Q,k I M D,k E A R,k B Q E,k G A T,k F Q D,k E K L]),
  ([P G K L,P K M O,P R S T,P F G J,P D G K],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k K D J,k B B S,k F O K,k B L S,k F D S,k J J R,k J J S,k B G G,k E K O,k F D R,k F E F,k F I D,k G Q I,k B G F,k J L Q,k G F T,k A Q K,k D F I,k F F K,k F G R,k B M Q,k D Q G,k G A F,k J F B,k E I D,k E I M,k J K D,k F M R,k J I K,k I T F,k G S E,k B R Q]), ([N I Q R,P D G M,P B D I,P A B D,P K M O,P R S T,P G M R],[k A A A,k A A B,k A A M,k K D J,k G S M,k J F B,k E I D,k E I M,k J K D,k G S E,k J I K]),
  ([P D G M,P B D I,P A B D,P R S T,N J K M,P K M O,P G M R],[k A A A,k A A B,k A A G,k A A K,k A A M,k K D J,k K D L,k B B S,k F O K,k B L S,k E I K,k E O D,k B D K,k J J S,k F O D,k G Q M,k G S T,k D D O,k F T G]), ([P G M O,N G K L,P R S T,N K Q S],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A O,k K D J,k D O K,k B M O,k J A Q,k J A R,k B M M,k F J K,k J F R,k I G I,k D A D,k F B B]),
  ([N D I Q,P A B D,P R S T,N J K M,P K M O,P D G M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k K D J,k J E D,k A K B,k F O K,k B L S,k B I T,k D D K,k K B R,k J J R,k J J S,k B E J,k K D M,k F L K,k I D D,k J L Q,k D Q G]), ([P F G J,N J K M,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k K D J,k B B S,k B M O,k F O K,k F G Q,k B L S,k B B R,k B M M,k A T K,k D I M,k E A E,k A T J,k J J R,k J J S,k B G G,k E M G,k F E F,k F J I,k F L K,k F M F,k G F T,k D A D,k J L Q,k B M Q,k F A F,k F R F,k D D A,k K D K,k K D O,k D D F,k K D Q,k F F K,k J F J,k I D B,k D F M,k D Q G,k G A F,k K D L]),
  ([P K M O,N B D G,P R S T,P D I L,P G J K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k A T F,k A K B,k F F E,k F G F,k B L S,k A T E,k F F K,k I Q O,k J J R,k J J S,k J F B,k F D L,k F J G,k F L D,k I R R,k J K D,k D B S,k B T S,k J L Q,k E S A,k F F G,k E T R,k B T M,k I S B,k I B S,k D R R]), ([P K L Q,P F J K,P G J K],[k A A B,k A A J,k A A O,k A A Q,k F I S,k I R R,k B T M,k E S A])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P G M O,P D E I,P R S T,P E I L,N G I R],[k A A K,k A A M,k A A O,k A A Q,k K D J,k F G F,k B L S,k J A O,k I S G,k F B D,k A M M]), ([P I L R,P K M R,N E Q R,N K M O,P G K L,N F G J,P B F K,P F K L,P K O S,P E I L,P A B D,P D L Q,P D E I,P R S T],[k A A G,k A A I,k A A M,k A A O,k A A Q,k A M M,k G T J,k G Q R,k F G F,k I K I,k F B D,k E J F,k E L J,k F F Q,k A S I,k D G J,k J A M,k G E Q,k A D B,k B J Q,k D T I,k A F K,k F R O,k F A G,k D E L,k B Q B,k I L D,k G A O,k D O L]),
  ([P B F G,P K M R,P I K M,P L R T,P A B D,N B D I,P F G K,P G K L],[k G A K,k G B K,k G T D,k E J B]), ([P D E I,P E F J,P R S T,N B D I,P E F K,N J K M],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A Q,k K B D,k K D R,k B B S,k B G B,k D D K,k F G F,k D M Q,k B B R,k D O B,k A K B,k D G J,k I Q L,k A S J,k A T E,k A I D,k A K A,k F F K,k A E G,k E E G,k F B R,k J T I,k K D S,k D Q R,k D T I,k A R F,k F I S,k I B O,k I K Q,k A R E,k E K I,k F A Q,k G R G,k J K M,k F G A,k B I D,k E E J,k B I B,k F A K,k D T M,k J L Q,k E E A,k I K S,k D G E,k K E B,k D T R,k D T S,k I S E,k D O L,k K E D,k A F T,k B Q B,k D F F,k D G D,k F R K,k F R O,k I S D,k E L G,k A R L,k G T B,k I F B]),
  ([N L Q T,P E L Q,P R S T,P D E L,N D E I,P A B F,N I K O,N E Q R,P G J R,P M R S,N K L Q],[k A A D,k A A E,k A A G,k A A J,k A A O,k A A Q,k J L Q,k E D L,k J K M,k D A D,k A K R,k F G B,k A L L,k D T K,k I K A,k I K M,k D F O,k F Q D,k E K J,k F T O,k E F E,k E O E]), ([N D E F,N B D I,N J K M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D R,k B B S,k D D K,k A D S,k B T M,k B T O,k F G F,k A O D,k D M Q,k B B R,k A K B,k K E E,k D G J,k D B E,k I Q L,k A S J,k A K A,k D A D,k D A E,k D A I,k F T T,k A E G,k E E F,k F J I,k A M K,k B Q B,k D F G,k K D S,k D G S,k D T I,k G B B,k A I L,k F B R,k I L G,k I L I,k E E A,k K E F,k E K L,k F D G,k F Q D,k D F R]),
  ([P A D I,P D I L,P R S T,P M R S],[k A A E,k A A G,k A A M,k A A O,k A A Q,k E L D,k F T Q,k F G F,k J L Q,k E O E,k D T M,k E F E,k E L A]), ([N B D I,N J K M,P R S T],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K D J,k K D R,k K E G,k B G B,k D D K,k F O K,k A K R,k F G F,k G A A,k B L S,k D M Q,k A G G,k E S A,k E S B,k D O B,k A K B,k A K Q,k I Q L,k I R R,k J A I,k A T E,k F F K,k E E F,k J J S,k B J I,k E S K,k I T B,k D Q R,k D O L,k D O R,k E T D,k I T A,k B O L,k E E A,k K E I,k F Q I,k D E L,k E T S,k G R D,k E D T,k F G A]),
  ([N L Q T,P K M Q,P R S T,P B D I,P M R S,N K M O,P G J K,P F J K,P E J K,P L M Q],[k A A B,k A A E,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J L Q,k K D T,k A E A,k B E L,k F G F,k D S D,k J K M,k D T M,k I Q L,k E O L,k E Q K,k E E F,k G I A,k I B O,k I B Q,k B M T,k B T M,k B T S,k E I E,k E S E,k G G R,k A G F,k G J I,k J D S,k D K E,k D K I,k E G I,k I O J,k D B K,k G Q D,k G S F,k E I M,k J I L]), ([N M Q R,N K M O,P M R S,P R S T,P E J K,P F J K,N J K M],[k A A B,k A A E,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G K,k E A E,k E D T,k K E J,k A R F,k E F E,k E E F,k A E A,k A R E,k B E L,k K E K,k B F I,k E O Q,k E Q L,k B F G,k G I A,k I B O,k I B Q,k B M T,k B T M,k B T S,k E I E,k E I M,k E S E,k G G R,k A G F,k G J I,k J D S,k D K E,k E G I,k I O J,k G Q D,k D B K]),
  ([N K M R,P M R S,P R S T,N J K M],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K B D,k K D J,k D L Q,k D Q T,k E A G,k K E J,k J J B,k E D R,k F O K,k F G F,k J L T,k B L S,k A R F,k A E A,k B J I,k I Q L,k B J O,k A R E,k E E B,k K E L,k B K S,k E O E,k E R O,k F O L,k B K Q,k G F K,k G F L,k G I A,k I B O,k I B Q,k I E E,k B M T,k B T M,k B T S,k F T M,k E R S,k G G O,k G G R,k A G F,k I R G,k D O T,k D K G,k E G I,k A Q L,k D B K,k G M F,k E I I,k J B R,k J G S,k J K J,k G S K,k D K I]), ([P M R S,N J K M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K D J,k K D R,k K E M,k B B S,k F O K,k F G F,k B L S,k D M Q,k F O E,k J L F,k B B R,k J G T,k A S J,k F G O,k D T I,k I R R,k J J S]),
  ([P K M O,N J K M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K D R,k K E O,k F O K,k F G F,k B L S,k D M Q,k B T L,k D I L,k J J S,k F D L,k I R R,k K D T,k E M F,k E S A,k F G O,k A R G,k J F B,k B M Q,k D R R,k J K D,k E G K,k J I K,k D B S,k I S B]), ([N D E F,P B D I,P F J K],[k A A B,k A A J,k A A M,k B M Q,k B T M,k E I D,k I B O,k K B R]),
  ([N J K M,P R S T],[k A A B,k A A G,k A A M,k A A O,k A A Q,k K D R,k K E J,k K E O,k K E Q,k B G B,k E E A,k D Q R,k D O B,k A R F,k K E R,k A T E,k A R E,k E S A,k E S E,k E S K,k J D T,k D O L,k I T A,k E Q A,k A K B,k G M S,k G G R,k I O M,k D K E]), ([P F J K,N K R S,P L M Q,P D E F,P R S T,N D I L,P L M R],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k K E S,k B R S,k A G G,k G G O,k E R T,k E S A,k E S E,k I L S,k A G F,k A O G,k I L M,k A S S,k J D T,k G G R,k I M E,k I T D,k D K I,k E E F,k E L F,k E O D,k G M S,k G Q K,k I O K,k I O O,k D D E,k D L T,k G G M,k B M T,k E G I,k F T F,k D B K,k G R T])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P K O R,P F K R,N A I Q,P L M Q,N D I Q,P A B D,P D E F,N D I L,P R S T,P F K L],[k A A A,k A A G,k A A I,k A A M,k A A O,k A A Q,k K D J,k K E S,k F O K,k A G G,k G G O,k G M S,k E R T,k E S E,k F L Q,k A G F,k D Q B,k A S S,k J D T,k E G I,k G O D,k I O O,k J S D,k D B K,k B E J,k G R T,k D L F,k F T F,k G Q K,k D D E]), ([P I L M,N J L M,P A B D,N A I Q,P R S T,P G M R,P D E F,N D I L,P L M Q,N D I Q,N F G J,P D F J,P I J O],[k A A G,k A A I,k A A O,k A A Q,k B E G,k B E J,k G G O,k E R T,k E S E,k B D L,k D R G,k D O T,k A S S,k J D T,k D O E,k G G Q,k G Q K,k B A J,k D D E,k J D G,k F T F,k D K B,k G R S]),
  ([N K O R,N D I Q,N F G J,P A B D,N A I Q,N M R S,N D I L,P D E F,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K D J,k B B S,k E F I,k B M D,k B K L,k E D M,k E E F,k F O K,k A G G,k G G O,k G M S,k E R R,k E S A,k E S E,k B L Q,k B D K,k E F F,k B K K,k B D D,k A G F,k D Q B,k I Q L,k J D T,k F O D,k K E T,k B D I,k E G I,k B B G,k I O R,k D O I,k D O D,k D B F,k A Q R,k D B O,k G O B,k I R T,k D Q G,k K F B,k G I J,k D K O,k G S A,k F T F,k D B R,k G I S,k G Q F,k D L A,k J J G]), ([N I L M,N A I Q,N F G J,P D E F,N D I L,N B D F,P R S T,N D I Q,P K O R],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A O,k A A Q,k D J B,k K D J,k K E S,k B B S,k F O K,k E R R,k F L Q,k F M I,k I Q I,k J S D,k D O B,k D M R,k D K D,k J J F,k G G A,k G Q F]),
  ([P I Q R,P A B D,P D E F,N D I L,P R S T,N F G J,N M R S],[k A A A,k A A E,k A A G,k A A I,k A A O,k A A Q,k K D J,k K E S,k B M D,k E O D,k F F K,k J F K,k J G L,k D D K,k A G G,k E S E,k F L Q,k E F F,k K F D,k E I A,k E I F,k A G F,k G G B,k G J I,k E G I,k D O L,k D Q G,k K F E,k B A T,k B E J,k J D K,k D S A,k G G R,k K F A,k D K I]), ([P A B D,N D I L,N M R S,N F G J,P D E F,P R S T],[k A A A,k A A E,k A A I,k A A O,k A A Q,k K D J,k K E S,k K F F,k E F I,k A G G,k G G O,k E S A,k B L Q,k B D B,k A G F,k I T D,k J F I,k E G I,k D O T,k I L M,k D O E,k B E J,k D B F,k I S R,k G I Q,k D R R]),
  ([N I L M,N D I L,P R S T,N M R S,N F G J,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B R R,k D J B,k K D J,k K E S,k K F G,k B B S,k F O K,k E R R,k E S A,k E S E,k F L Q,k G J A,k B O A,k F M I,k I Q I,k J D T,k G G D,k G I M,k D O B,k D O L,k D M I,k G I T,k I T A,k J J E,k B O F,k E L F,k E O G,k G M S,k G G A,k I O M,k D K E]), ([N D I L,P D E F,P R S T,N M R S,N F G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F G,k K F I,k B B S,k E F I,k B M D,k A J T,k B R S,k F O K,k G G O,k E S A,k E S E,k A A S,k B M T,k B O A,k B E J,k B D K,k E F F,k A J S,k J D T,k G I A,k G K R,k D O T,k D S A,k E B F,k F O D,k B O K,k B O S,k D M K,k B B J,k I T D,k G G R,k D O I,k B A S,k E L F,k E O D,k E R M,k J D K,k G M S,k G Q K,k F T L,k K E T,k I O O,k I O Q,k A E L,k B S E,k D K J,k G F E,k G G E,k I R T,k D M A,k D R G,k G F J,k F R Q,k J J F,k D J M]),
  ([P D E F,N M R S,P R S T,P B D I],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K E S,k E O K,k B M D,k A K R,k E R R,k E S A,k B L Q,k B D B,k G F T,k B L K,k E F F,k E T A,k K F J,k A E R,k A K B,k E I D,k E O L,k G F F,k E Q A,k B O A,k D Q O,k I L R,k I Q I,k I T E,k J F I,k E Q D,k D M R,k D O E,k G K D,k J F E,k I S R,k D Q G,k D M K,k D R R,k G K K,k G K E,k B R T,k F O R,k F Q G,k G F Q,k A B J,k E K F]), ([P G J L,P K M R,P R S T,P A B D,N G J K],[k A A A,k A A G,k A A I,k A A M,k A A O,k A A Q,k K D J,k K E S,k F O K,k F G F,k F L Q,k J F D,k J J E,k D I L,k E O D,k F F K,k F T K,k G Q F,k F R M,k D B R,k D D S,k E G M,k F T F,k J D T,k G S D]),
  ([N I L M,P A B D,P D F G,P R S T,N M R S,N D I L,P D F K],[k A A A,k A A B,k A A G,k A A M,k A A Q,k K D J,k K E S,k D D J,k D J B,k G I O,k G I R,k B B S,k F B S,k B L Q,k F L Q,k G J A,k D Q G,k D S K,k B D K,k F M I,k I Q I,k E M J,k J F D,k F O D,k K F L,k E I K,k E O D,k D I Q,k D O B,k F R F,k G O O,k I T J,k I T M,k D O L,k D D F,k D F M,k G S T,k G A M,k F T G]), ([P F G J,N D I Q,N F G K,P R S T,N M R S,P A B D,N L M O,P K O R,P D F J,N E I L,P D F G],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A O,k K D J,k K D R,k A I R,k G O O,k B B S,k E F I,k B M D,k I B L,k F L Q,k B D K,k E F F,k E A M,k D O L,k F O D,k E M L,k F M L,k G Q O,k J F F,k I T J,k I T K,k I T L,k F R F,k E O D,k J K T,k D F J,k D O T,k D D B,k D O S,k G B D,k G S S,k F T G]),
  ([N B D G,N F G J,N D I M,P J K M,P K O R,N L Q R,P J O R,P D F J,N D I Q,P D F G,N L M O,P L M Q],[k A A B,k A A D,k A A I,k A A M,k D B Q,k B E I,k A K B,k G L E,k A S S,k D D E,k G Q K,k D O T,k A O R,k G O R,k G O T,k J A A,k J J F,k D B T,k D M R,k G I F]), ([N D I Q,P A B D,P R S T,N F J K,N M R S,P K O R,P D F J,N L M O,P D F K,N D I M,P J O R,P D F G,N F G K,N E I L],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A Q,k K E S,k K F O,k B B S,k D S A,k B M D,k F O K,k A I O,k G O M,k B D K,k E F F,k A I M,k F O D,k K F Q,k D O I,k E G M,k E G Q,k J D T,k G G F,k I R T,k D J I,k D R G,k G O T,k J J E,k J J F,k B K B,k D I O,k B K A,k D R F,k I S O,k E O D,k A D O,k F T F,k F R S,k G S B,k D D Q]),
  ([N M R S,P B D I,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K B D,k K E S,k K F K,k B B S,k E F I,k B M D,k B F A,k F G F,k B D B,k A D S,k B M Q,k B T O,k K E R,k E F F,k F G J,k D I L,k B D A,k A B B,k E I D,k D B F,k B E L,k A S S,k A B A,k K B R,k G K T,k E I E,k I E E,k I E G,k D R S,k D R T,k D J G,k D B D,k D B K,k D S Q,k B D T,k K F M,k B E J,k B E O,k E B F,k G I D,k K F R,k A D A,k E I K,k E I M,k E L J,k J F E,k J F F,k J I G,k J I K,k E A M,k D R F,k G I B,k D M R,k G I F,k I B Q,k I S O,k B T S,k E G K,k D B T,k D D E,k J A T,k G T R,k G T G,k D L F]), ([N D G J,N F G K,P R S T,N D I M,P B D I,N B D G,N I Q T,P L M Q],[k A A B,k A A E,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K E S,k K F S,k B O E,k D B R,k D B T,k D O K,k B E L,k F G F,k J I L,k E I D,k F G G,k I Q I,k I Q L,k K B R,k I S J,k J I I,k E E F,k I B Q,k D R S,k I S L,k B T S,k A R J,k D D B,k G G T,k K E R,k G S I,k E S A,k D L E,k I R S,k J K R])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P A B D,N B D G,N F G J,P B D I,P R S T,P D I Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k K F S,k E I K,k E I M,k F T M,k B B S,k E D R,k E I D,k J I L,k E O E,k J F G,k K B R,k E F E,k D O D,k B E L,k A T E,k E I E,k I B M,k K F T,k G I F,k G S G,k D M T,k D O J,k B D F,k J I F]), ([P D I L,P B D I,P R S T],[k A A E,k A A G,k A A M,k A A O,k A A Q,k K F S,k E O Q,k G F K,k F G F,k J L Q,k E R O,k D T M,k E F E,k E O L]),
  ([N F G J,P D I Q,P B D I,P R S T,N B D G,N G J K],[k A A A,k A A G,k A A I,k A A J,k A A K,k K G B,k K G A,k D M R,k E Q A,k B O A,k J F E,k G K R,k D M K]), ([P D I Q,N B D G,P R S T,P B D I,P L M Q,N G J K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F S,k K G B,k K G D,k B B S,k E O K,k B E L,k F O K,k K B R,k G F T,k F G G,k I B L,k I E E,k A D S,k B M Q,k B T O,k E A R,k D B D,k E I E,k E I M,k I E G,k J I B,k J I L,k D S Q,k J L Q,k I S L,k E A Q,k E B I,k D D B,k J I A,k G I D,k G S I,k J K J,k D O S]),
  ([N F G K,P D G K,N J M R,P J M Q,P A B D,P R S T,P L M Q,N D I Q,N G L M,N G J L,N D I L,N G K O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k K D J,k K E S,k A T R,k A Q M,k D F J,k B B S,k D O K,k F O K,k F L Q,k D O F,k D Q J,k E A R,k D O L,k G A B,k G I T,k G Q J,k G O I,k G O J,k B E J,k I J O,k D M A,k D O T,k D A B,k F M J,k G Q O,k G G T,k J K R,k G B D,k D L E,k E I S,k G S R]), ([N G K L,P M R S,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A M,k E B I,k F O K,k J L Q,k E B J,k F L K]),
  ([N I L M,N B D G,N J M O,N J M R,N D I L,N D I J,P G K M,P J K M],[k A A J,k A A K,k A A M,k A A O,k A A Q,k K B R,k G I T,k E E Q,k F G F,k I D I,k D D B,k I Q I,k B T T,k D B R,k G I K,k G I S,k D O E,k I T G,k I T I,k G F T,k D S Q,k B T O,k I E B]), ([N B D G,P A B D,P R S T,P L M Q,N D I Q,N D I L,N E I M,N E L M,P M R S,N D I J],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k K D J,k K E S,k K B R,k K G G,k D B Q,k F O O,k B R S,k D D K,k B E L,k F O K,k B L S,k B D B,k F L Q,k I E E,k I B M,k G L A,k A A T,k A K F,k F O B,k D Q J,k D O L,k A S S,k B I O,k D D E,k K G I,k G Q K,k B E J,k E J Q,k F O J,k D O T,k I K B,k G B S,k G G O,k D A B,k A D Q,k B T M,k B T O,k K E R,k A G E,k I E F,k I E G,k D B F,k D R S,k D S Q,k I T S,k K F Q,k D D B,k G I B,k G J R,k K G F,k E B A]),
  ([P F G J,P A B D,P L M Q,P J K M,N D I Q,N M Q R,P B D G,N L Q R,N D I J,N E I L],[k A A A,k A A B,k A A I,k A A J,k A A O,k B B S,k A D T,k A L A,k G F T,k I B L,k A F G,k A K T,k A D S,k B T O,k E A R,k A F S,k G A B,k I E G,k A F R,k A G M,k D B K,k A E J,k F R F,k E I R,k E M I,k E M L,k D S J,k G J B]), ([P J M Q,P D J L,P A B D,N J K O,P L M Q,P R S T,N G M R,N L M R,P G J K,N F J K,P B D G,P G J M,P G J Q],[k A A E,k A A I,k A A M,k A A O,k A A Q,k K E S,k B A I,k E F I,k B E L,k F G F,k E G S,k F G G,k D I L,k D T M,k E G K,k E G M,k I R S,k J D F,k J K R,k D R F,k G R R,k I S I,k D D Q,k E O B,k F R S,k A D M]),
  ([P G L M,P D J M,P A B D,N J K O,P M R S,P R S T,P G J K,N F J K,P B D G,P L M Q],[k A A I,k A A M,k A A O,k A A Q,k K E O,k B B I,k B E L,k F G F,k B B G,k F G G,k D I L,k E G S,k E G K,k E G M,k I R S,k J D L,k J D S,k J K R,k D R F,k G R R,k I S I,k D D Q,k E O B,k F S J]), ([P I L M,N F J K,P L M Q,P R S T,P A B D,P B D G,P M R S,N F G J,P K O R,P D F K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k K E S,k F O J,k B B S,k F O I,k B E J,k F G E,k B D B,k D S D,k B D K,k D I L,k F O B,k F O D,k E G K,k E G M,k D O F,k D O I,k J D S,k E G O,k G G F,k I R T,k D J I,k J J D,k D I O,k I R S,k K G L,k D J K,k K G M,k D I S,k I T Q,k F R R,k D R F,k E M R,k J K R]),
  ([N D E F,N F G J,P R S T,P L M Q,P A B D,P B D G,P B D I],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K E S,k K E R,k K F S,k K G B,k A D S,k B T O,k B E L,k F O K,k F G F,k B D B,k K B R,k F G G,k D I L,k F O B,k I E G,k E G M,k D O F,k D B K,k D S Q,k E G O,k K G O,k A S Q,k D J D,k I Q I,k A T R,k J L Q,k D I O,k J D E,k J J F]), ([N G L M,P G J L,N D G L,P D E F,N G I T,P M R S,P R S T,P D F J,N F G L],[k A A A,k A A G,k A A M,k D I T,k K E O,k G I I,k F O K,k J L Q,k B D B,k J D E,k F O B,k D R L,k D J S,k G G K]),
  ([P G J L,P D F J,N D I Q,P R S T,N F J R,N D I L,P D E F,P L M Q,N G I T,N D G L,P M R S,N G I Q],[k A A A,k A A I,k A A K,k A A O,k K E S,k I R T,k G K T,k G G J,k B D B,k D R S,k K G R,k F O B,k F L J,k J D L,k B I M,k D R J,k G G K,k D J R,k D K B,k G Q A,k J J O]), ([P J L O],[k A A A,k A A B,k A A I,k B B S,k B D I,k B D J])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N G J L,P L M Q,P G L M,P R S T],[k A A A,k A A B,k A A J,k A A O,k K G T,k A T F,k B B S,k F I E,k B A A,k D I R,k D O D,k I Q T,k A T T,k E A M,k D F L,k E M L,k F E L,k G A F,k G F T,k B M Q,k F R F,k D D E,k K G E,k G Q K]), ([N D E F,P B D G,P L M Q,N F G J,P R S T,P B D I],[k A A J,k K G Q,k B M Q]),
  ([P D F J,N D G M,P G J L,P R S T,N D I Q,P D E F,P L M Q,N D G L,P M R S,N G I Q],[k A A M,k A A O,k A A Q,k A K B,k E S E,k J D S,k K G S,k G R O]), ([P A B D,N E F K,N M Q T,P R S T,N F I L,P G J L,N D I Q,P D E F,P L M Q,N D G L,P M R S,P G M Q,P D F G],[k A A I,k A A K,k A A O,k A A Q,k K E S,k G O S,k G G J,k G M S,k E G I,k E R T,k E S A,k E S E,k A S S,k J D S,k D D E,k E G S,k K I D,k D B F,k I L T,k I O F,k E E F,k J K R,k I O J,k D K I,k D B K,k G R Q]),
  ([N D I Q,P L M Q,P R S T,P M R S,P G L M],[k A A B,k A A E,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K E S,k B M I,k K G G,k B B I,k F L J,k G Q K,k K I A,k E D R,k A K B,k B F A,k F I E,k B M G,k B B G,k D S D,k A J F,k B K Q,k D D K,k D J D,k F G J,k A O G,k A O S,k A Q I,k A S S,k D D E,k D I I,k K I B,k G O M,k G O S,k E S E,k G G L,k J M A,k J M O,k I R T,k J D S,k K I E,k D R G,k B M T,k B O A,k G G K,k G G M,k J S J,k J J J,k D I O,k D J M,k I R S,k I O I,k J K R,k D L T]), ([N A B D,N D I L,P R S T,N I Q R,N F G J,N J L M,N L M S,N M Q T,P D E F,P F K L,N F G K],[k A A B,k A A J,k A A O,k A A Q,k K E S,k D O B,k B M R,k B M T,k B O A,k E S A,k G G S,k G I A,k J S J,k J J J,k D K S,k I R S,k I S O,k J K R,k D L T]),
  ([N D G L,N G M R,N F I L,N J L M,P R S T,P G L M,P D I Q,P G M Q,P D F G,N F G J,N L M S,N M Q T,P D E F,N F G K],[k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k D R K,k D S E,k F F K,k E S O,k E S R,k E R R,k E R T,k E S A,k G G K,k G G L,k A J E,k A S S,k D D K,k K I G,k D D E,k E G I,k E I M,k E G S,k J B T,k J J L,k J K J,k D K B,k D K I,k G R O,k G R Q,k D B F,k D B K,k I L T,k I O J,k E E F]), ([N B D I,N M Q T,P R S T,N I Q R,N F G J,N L Q S,P D E F,P F J L,N E I L,P B E G,P M R S],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k K E J,k D D K,k A K R,k E S A,k G A A,k G F S,k K E I,k A K Q,k A B S,k F Q I,k B O L,k B O M,k E T D,k I E F,k I E G,k D R S,k D S Q,k I S S,k J F E,k B R O,k D M R,k F D M,k I S O,k J K R,k D R F]),
  ([P D E F,P L M Q,P M R S,P G L M,P R S T],[k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k B B I,k B M I,k F L J,k K G G,k K I A,k K I F,k B M O,k E D R,k A G G,k E S O,k E R R,k E R T,k E S A,k E S E,k B B G,k B M G,k D S D,k E S K,k E S G,k F F K,k B M M,k B K Q,k A G F,k E T T,k A O G,k D T M,k A S S,k I R T,k J D L,k J D S,k J D M,k J D O,k A L M,k D E O,k D R G,k K I I,k K I J,k E O J,k E O L,k K G A,k K I G]), ([P L M Q,P M R S,P R S T,P G L M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K E O,k F L J,k K I A,k K I F,k K I K,k E D R,k B E L,k B F A,k F I E,k F G F,k F F K,k A D S,k B M Q,k B T M,k B T O,k B K Q,k F G G,k F G J,k A O S,k D T M,k B E I,k A S S,k D F L,k F T T,k F A K,k I B O,k I E F,k I E G,k D R S,k D B K,k D S Q,k J F E,k K G O,k D M R,k D D E,k K G A,k E K Q,k F E B,k D D L,k F F J,k I S I,k I S J,k D R F,k B R O,k J K R,k F D M]),
  ([P L M T,P G J K,N K Q R,N D M Q,N I M Q,P E F J,P G L M],[k A A B,k A A I,k A A J,k A A M,k A A O,k A A Q,k B E K,k B F A,k F I I,k B E T,k F G J,k B E S,k A S S,k F G I,k D F L,k I R D,k F T T,k D R E,k F A L,k I B O]), ([P G J K,N F G J,P B F I,N A M Q,N D M Q,P E F J,P R S T,N I M Q,P G L M,N G I Q,N I Q R],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k A A Q,k I S O,k J F B,k F O K,k B J I,k K I M,k J K J,k D I A,k D R F,k G B B,k I B O,k A M L,k G R G,k A M K,k F T T,k F T O,k B Q B,k F Q D]),
  ([N F G J,N I Q R,N D M Q,P E F K,P B F I,N A M Q,P E F J,P R S T,N I M Q,P G L M,N G I Q],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A Q,k K B D,k K I O,k J L T,k D F D,k D M R,k F T T,k J E J,k G R G,k D S M,k I E G]), ([N B D I,P E F K,P E F J,P R S T,P G L M,P M R S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k F L J,k K G G,k K I L,k D D K,k F O K,k A K R,k B J F,k E F E,k A K B,k K E I,k B J I,k E O E,k F G A,k F K S,k F O L,k F F K,k I G S,k I I D,k D F R,k K I Q,k F G Q,k E A J,k G R K,k I I I,k F R B,k D A D,k G R G,k I B M,k I E G,k B T A,k D S Q,k I T B]),
  ([P F G J,N F G K,P R S T,P B D I,P A B D,N A I J,N J K O,N L M Q,P D F J,P D F G],[k A A A,k A A B,k A A E,k A A G,k A A M,k A O K,k K G B,k A I R,k B B S,k B J D,k E F E,k I M I,k G I B,k F R F,k B D R,k E O E,k F O L,k A T L,k E A O,k F O F,k F T M,k D D B,k D O R,k G M G,k E I I,k J G M,k J G S,k J K J,k G S L,k D O S]), ([N D E F,P M R S,P G L M,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k F L J,k K B D,k K G G,k K I L,k A D S,k B M Q,k B T M,k B T O,k F O K,k B J F,k J L T,k E F E,k K I R,k B J I,k E O E,k E R O,k F G A,k F K S,k F O L,k A E A,k A E E,k K E R,k I G S,k G F L,k D B F,k D R E,k I B M,k I E G,k F T R,k D B A,k D S M,k J E J,k B T G,k K I S,k A D G,k D M R,k K I Q,k I R D,k J G S,k E M A])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P G J K,P F K Q,N I M Q,P I M T,P D F G,N D I L,N F I M,N K Q R,N G I M],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I R D,k D D K,k B M J,k I R B,k D L S,k B M K,k I Q L,k G I A,k E E B,k B M T,k I O E,k E G I,k E I I,k D B K,k G M F]), ([P I Q R,N F G J,P D E F,P R S T,P F K L,N F G K,N L Q S,N I M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K G T,k B B S,k J E I,k B L G,k F F K,k J G S,k A G G,k A K R,k E R S,k D O D,k B D K,k J K B,k A K B,k A G F,k E T B,k I R E,k F O D,k D D K,k G G R,k G G S,k D R L,k D K G,k G G Q,k K J A,k D K A,k A O M,k D K S,k J J K,k J S J,k B O A,k E G I,k E I I,k D B F,k G M E]),
  ([P B D I,P I J R,P R S T,N I M Q,N I Q R,N F J K,N A M Q,N K O S,P D E F,P F K L,N F G K,P F J L],[k A A J,k A A O,k A A Q,k K G B,k B D M,k A G G,k G G Q,k J S J,k A G F,k D K A,k B O A,k E G I,k F T M,k D B F,k G M E,k G S J,k E I I,k D K B,k J G R]), ([N G J K,N F G J,P R S T,P M R S,N I M Q,N A M Q,P D E F,P F K L,N F G K,N E I L,N L Q S,P B E G],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K G T,k D M R,k D M T,k A O M,k K J B,k B L G,k B M J,k A K R,k E R S,k D O D,k J E J,k B D F,k A K Q,k I R E,k B K F,k D S O,k D R L,k I E G,k K J D,k D D K,k G A A,k F T Q,k B O M,k F Q I]),
  ([P D I L,N E F J,P B E G,P R S T,P M R S],[k A A O,k A A Q,k K G B,k K E I,k A K R,k G A A,k A K Q,k B O L,k F Q I]), ([N F G J,P M R S,P G L M,P R S T],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k F L J,k K G G,k K I L,k K I T,k B M O,k F O K,k A K R,k F G F,k B J F,k D S D,k E F E,k A G G,k E R S,k E R T,k E S A,k E S E,k E S K,k E S O,k G F R,k B M M,k E T A,k B J I,k E O E,k F G A,k F O L,k A G F,k A S S,k J D T,k D Q B,k D F R,k G Q T,k G R G,k G R E,k J D O,k D E O,k K J B,k K J E,k I Q L,k I R D,k K I O,k E E F,k D L S,k K J F,k I O O,k D D K,k G G R,k G I A,k D K G,k B M T,k E G I,k F T M,k D B K,k G M F,k G S K,k E I I,k D K I,k J B R,k J K J]),
  ([P M R S,P R S T,P G L M],[k A A A,k A A E,k A A G,k A A M,k A A O,k F L J,k K I L,k K I T,k K J G,k F O K,k B J F,k E F E,k E S F,k G F T,k B J I,k F G A,k E A J,k G R K]), ([P R S T,P G L M],[k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k K J I,k B F A,k F G F,k E F I,k K F S,k F G J,k I Q Q,k F I F,k D D K,k A S S,k D T L,k A K B,k B T D,k I A A,k F F K,k E L J,k I T D,k F T A]),
  ([N M R S,N B D I,P G L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K G T,k K J J,k B A M,k E F I,k B M D,k D D K,k B F A,k A K R,k F G F,k G A A,k E G E,k F I F,k B M E,k E F F,k F F E,k F G J,k A K Q,k A J E,k I Q O,k I Q Q,k B J S,k A S S,k E K Q,k G T R,k D T L,k B T D,k D F L,k E L A,k F Q A,k F T T,k F Q J,k E J F,k F A K,k G E T,k G F D,k B S K,k I T A,k B Q R,k E L Q,k I G Q,k D E O,k F Q I,k B O L,k I B K,k B Q G,k D Q R,k F E G,k I R S,k J J E,k F Q T,k B R L,k G F A,k D G M,k D R G,k F D O]), ([P J K O,P G J L,N G I Q,P D I M,N L M R,P K O R],[k A A A,k A A E,k A A G,k A A K,k J J D,k B M J,k I R T,k B M K,k E F E,k B K E,k F F I,k J E J]),
  ([P L M Q,P I Q R,P G L M,N B D I],[k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J J,k K J K,k D D K,k J F M,k B E L,k B F D,k F I E,k A K R,k F G F,k G A A,k D T G,k A K B,k F G K,k F G G,k A K E,k A K Q,k A J E,k E L F,k A S S,k A S Q,k A K J,k F E D,k B T D,k D F L,k F Q A,k F T T,k E J F,k F A K,k F B A,k A M I,k I G Q,k A M G,k D E O,k F Q I,k B O Q,k B Q A,k I J T,k G E S]), ([P G I M,P B F G,P D M S,P I Q R,P Q R T,P A B D],[k A A Q,k E Q T,k G E A,k J G I,k E J E]),
  ([P B E G,P A B D,P L R S,N B D I,N J K O,N I M Q,P J O Q,P I Q R,P Q R T,P F O R,N K Q R,P G O Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B S,k D D K,k B M J,k B E L,k B F D,k A F G,k A K R,k G A A,k F F E,k E E D,k E B G,k A K E,k E L E,k I A S,k F T T,k A K Q,k A K D,k A K J,k K J O,k F A R,k F Q I,k E J A,k E J F,k I R F,k I R G,k B O L,k B O Q,k G B G,k G E O,k I B O,k B S I,k A L Q,k D R E,k B O T,k I R D,k D K S,k F R A,k G B F,k F E Q,k E A R,k I J L,k G E R]), ([P B F G,P E G J,P G O R,N B E G,P M Q R,P L R S,N B D I,N J K O,N K Q R,N I M Q,N B D Q,N G K O,P I L R,P G K L,N B D L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k A F F,k D E L,k G B K,k B B S,k D D K,k B E K,k A K S,k F T T,k B T A,k D O R,k E L E,k F F G,k B E J,k F A R,k I F R,k D T G,k D E S,k I B O,k I B Q,k D R E,k D M R,k F R B,k G B J,k F E Q,k G R K,k E A M,k A F E,k E L I,k F S D,k B O Q,k F Q M,k I J L,k G D T]),
  ([N G I M,N B E G,P G L M,P M Q R,P I L R,N A D I,N B D I,N B D Q,N B D L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S Q,k K J J,k K J K,k B A M,k B R S,k B M J,k A F I,k A K R,k E D K,k E E S,k E G F,k B A O,k A J Q,k F F A,k F F E,k B M K,k A D Q,k F I K,k F F I,k B J F,k B I S,k B K E,k D B E,k B J I,k E F O,k I R F,k I R G,k J E J,k F D I,k D E J,k D F R,k K J R,k D F F,k D F J,k F G Q,k I B M,k E A J,k F A R,k D A D,k I I I,k F B Q,k G D D,k G D F,k I O B,k D G R]), ([P A B D,P I Q R,P G L M,N B D I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J J,k K J M,k D D K,k B M J,k J F M,k B F D,k A K R,k F G F,k D T G,k E D K,k E E S,k E G F,k B E M,k B J D,k E B G,k E F E,k A K B,k F F E,k B M K,k F G K,k A K E,k F I R,k D G J,k A J Q,k E L F,k I A T,k B J J,k E F L,k B B Q,k B I S,k B K E,k A S S,k A K D,k A K J,k G L J,k F F I,k B J I,k E F O,k E J F,k A B Q,k J E J,k E J A,k K J Q,k K J S,k G D E,k K J O,k F B Q,k D F L,k I I B,k I I A,k B R J,k J A A,k J A E,k D F F,k D F J,k F D B,k I B M,k E A J,k F A R,k I I I,k D A D])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N A B D,N B D I,P G L M],[k A A I,k A A J,k A A O,k A A Q,k B M Q,k F Q A,k E R T,k E S O,k A S S,k B T D]), ([P D E I,P E I L,N B F G,P I L M,N J K O,P J K Q,P E F J,P G O Q,P M Q R,P D I M],[k A A A,k A A G,k A A M,k A A O,k G J D,k F A E,k G R G,k F B Q,k E L I,k I I B,k I I E,k F S E,k B Q F,k D F T,k F R D]),
  ([P F G J,N B F G,P G L M,P D I L,N J K O,P D I M,N K Q R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J J,k B A M,k B M J,k B F A,k A L A,k F G Q,k F G F,k E D K,k B A O,k B M K,k F G J,k A T M,k D G L,k E A J,k I Q R,k I Q S,k B B Q,k A S S,k A T L,k E A E,k D T L,k D F L,k D F J,k F I E,k I B M,k E F E,k K K B,k D A D,k I I I,k E L R,k F B Q,k F S G,k G D F,k G J G,k B Q Q,k F Q T]), ([N B F G,N B D F,P G L M,P D I L,N J K O,P D I M,N K Q R],[k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K J J,k K K D,k B F A,k F F E,k E E S,k D A T,k D F F,k F G J,k J A A,k A S S,k D F L,k F D D,k G J E,k I I A,k E F E,k F B Q]),
  ([P D M Q,P G J K,N K Q R,P B F G,N I M Q,N F J O,P I L M,P D I L,P D L M,P M Q R,P A B D],[k A A B,k A A G,k A A Q,k A J Q,k E J D,k E L I,k A F B,k G E A,k A B T,k I R D,k F Q J,k D R E,k B Q J,k G B L]), ([P G J K,P E F J,N K Q R,P D G J,P B F G,N I M Q,N F J O,P I L M,P D I L,P D L M,P M Q R,P A B D],[k A A B,k A A J,k A A M,k A A Q,k K K F,k F T T,k G R J,k G R G,k D R E,k I B O]),
  ([N B E G,P M Q R,P G L M,N B D I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J J,k K K A,k B A M,k F L I,k D D K,k A D T,k B M J,k A F I,k D T G,k E D K,k E E S,k E G F,k K J T,k B A O,k B E M,k F F E,k G M K,k B M K,k A D Q,k B F L,k J F B,k J F E,k A J Q,k B B Q,k B F M,k B J I,k E F O,k K K E,k F T T,k A G T,k F A D,k F B Q,k I G S,k I I B,k I S S,k I T B,k A Q D,k D B T,k D E J,k D E L,k D E B,k K K G,k D M R,k E A J,k G A F,k G A G,k G R K,k A K O,k E J D,k E L I,k A K M,k A F B,k G D S,k G E B,k E J F,k D O R,k K J R,k I F R,k I I S,k F S D,k B O Q]), ([P M Q R,N B D I,P G L M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J J,k K K A,k K K I,k B B S,k F L I,k D D K,k B M J,k A K R,k F G F,k G A A,k D T G,k E D K,k E E S,k E G F,k K J T,k A F G,k B E M,k F F E,k G M K,k B M K,k A K Q,k A J E,k B F L,k J F B,k J F E,k F T T,k A J Q,k B B Q,k E G R,k B F M,k B J I,k E F O,k A G T,k F B Q,k I G S,k I I B,k A T D,k I S S,k A T B,k A Q D,k D B T,k D E B,k K K G,k D K S,k D M R,k E A J,k G A E,k I G T,k E K T,k F E Q,k G R K,k B A L,k F Q I,k E J D,k B A F,k B O Q,k G D R,k I I O]),
  ([P F G J,P L M Q,N L M O,N F G L,N B D I,P B F G],[k A A A,k A A B,k A O Q,k G A F,k B B S,k D R G,k F E L]), ([N B D I,P G L M],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J J,k K J K,k K K A,k K K J,k B A M,k D D K,k B F A,k A K R,k F G F,k G A A,k D T G,k E E S,k E G F,k K J T,k E F E,k F G J,k A K Q,k A J E,k I Q O,k I Q Q,k J F B,k J F E,k B E L,k F I E,k A S S,k E K Q,k F E A,k F E D,k D T L,k E F O,k F G G,k D F L,k E F J,k E L A,k F T T,k K K K,k A B O,k F A K,k D M R,k A M I,k I B Q,k A M G,k B R B,k E T T,k B S J,k D E O,k F Q I,k B O L,k B O Q,k B Q A,k I B K,k I I O,k I J T,k D Q R,k I B E,k G E S,k E J G,k E G D,k F D M,k I R S,k B R O,k E L M,k I S J,k J G K]),
  ([P G I Q,P G L R,P B D Q,P I M R,P A B D,P L R S,P I L M,P M R S],[k A A E,k A A I,k A A K,k A A O,k A A Q,k J F L,k F G E,k F G M,k F G K,k D I L,k J G D,k A S S,k E G K,k E F J,k D D E,k J G K,k I B E,k E J G]), ([P D E F,P E F J,P L M Q,P G J L,N D I L,N L M O],[k A A O,k A A Q,k G G Q,k E S A,k D R G,k I R T]),
  ([N G I Q,P E F O,P A B D,P G L M,P L M Q,N K Q R,P G J K,P J K M],[k A A B,k A A I,k A A J,k A A K,k A A M,k K J J,k K K L,k I R S,k I R R,k A T A,k D T G,k A E B,k E I D,k B J Q,k B J G,k A S T,k D I L,k G K O,k K B R,k E G E,k E F O,k A S S,k A M G,k I B Q,k D A R,k B T S,k E T T,k I I O,k J A L,k E I L,k G O L,k G Q K,k I J T,k D D E,k J B M,k E G L]), ([P E F J,P A B D,P L M Q,P G L M,P B F G,N K Q R,P G J K,P G J L],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A K,k A A M,k A A Q,k K J J,k K K L,k E R G,k B A M,k B E L,k B F A,k E Q R,k F T T,k D T G,k E I D,k E I E,k E Q S,k E R A,k I Q O,k I Q Q,k G K O,k K B R,k A S Q,k A S S,k B E I,k K K O,k I B O,k I B Q,k B T D,k A M O,k B T R,k D Q R,k B T S,k D A S,k K K Q,k E T T,k A I B,k E M B,k G E T,k I I O,k I J D,k J F B,k J F D,k E F O,k E G E,k K K M]),
  ([P A B D,P G J K,P L M Q,P G L M,P B F G,N K Q R,P G J L],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B I,k K J J,k K K L,k E R G,k K K R,k E Q R,k E D K,k E E S,k E I D,k A O G,k A K S,k B T M,k I Q L,k I Q Q,k A R B,k B T S,k E S A,k E S B,k E S D,k E S T,k D J M,k A R A,k A G F,k E A D,k J B O,k G I E,k E G I,k E I O,k D B I,k D B M,k A Q D,k I Q G,k I S S,k A K K,k G O A,k G Q E,k D K J]), ([P G J K,N K Q R,P G L M,P G J L,P B F G,P L M Q],[k A A B,k A A E,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J J,k K K L,k K K S,k B A M,k B E L,k E Q R,k D M O,k B M Q,k B M T,k B O D,k E Q S,k I Q L,k I Q O,k I Q Q,k E S A,k E S B,k E S D,k A S Q,k J A I,k J B L,k E O L,k E F O,k A J T,k G I A,k G I F,k K K O,k A J S,k B S M,k D L O,k B O E,k B O K,k A D D,k I R S,k J A J,k E O J,k F Q G,k E G D,k E G E,k G R M,k J B M,k J A L,k G T A,k E K B,k G F I])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N G J K,N F G J,P K O R,N L M O,P A D I,N E I L,N M Q R,P G L Q],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K G T,k B S R,k D M R,k E F E,k F G F,k B I E,k D O D,k I E M,k J F E,k J J I,k D I L,k D O E,k D A J,k E L F,k E M B,k G Q G,k I R T,k D B R,k D M A,k G O I,k J J F,k J B O,k E G L,k E S D,k B M Q]), ([P K Q R,N M Q R,N K M O,P B D I,P G K Q],[k A A A,k A A G,k A A O,k A A Q,k B J R,k F M E,k J B K,k B J S,k E S D,k B G M,k K E R,k D Q R]),
  ([N D E F,N G I Q,P B F G,N M Q R,P G L M],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A K,k A A M,k K J J,k K K L,k B B S,k B A M,k E F E,k A D S,k B M Q,k B T R,k A T A,k D T G,k E G F,k K E R,k B A O,k B B I,k E R G,k A B B,k E I D,k A S T,k I Q O,k I Q Q,k D B F,k B A R,k A B A,k K B R,k A S S,k D Q R,k K L B,k K K Q,k K L A,k A I R,k A O Q,k G A B,k D R G,k E M L,k F B G,k F R F,k I J L,k D D E,k G Q K,k E I K,k E I L,k I S T,k J G B,k E F O]), ([N F G J,N M Q R,P B F G,P G L M],[k A A E,k A A I,k A A J,k A A K,k A A M,k A A Q,k K G T,k K J J,k K K L,k B A M,k E F E,k E Q R,k D O D,k E G F,k A E A,k B A O,k B B I,k I Q O,k I Q Q,k B A R,k D T L,k K L B,k E O L,k E Q K,k K K T,k B R S,k K L A]),
  ([N M Q R,P B F G,P G L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J J,k K K L,k K L E,k B B S,k E F E,k E Q R,k D T G,k E O K,k G A B,k E R G,k B T L,k I Q Q,k G F T,k A O Q,k B T R,k K L D,k D R G,k E M F,k E R B,k F B G,k J F B,k I J L,k E F O,k J G B]), ([P G I Q,P M Q R,P B D I,N J M Q,P B F G],[k A A G,k A A J,k A A O,k A A Q,k A E B,k E R B,k E S A,k G F M,k I G F,k J G F,k B M Q,k E K E,k G M A,k F S B]),
  ([P E I Q,N D I Q,P B E I],[k A A J,k A I E,k G E I]), ([N E J L,P A B D,P B D I,P L R S,P D J M,P M Q R,P F O R,P E F O,N K L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k K G T,k I J L,k B B S,k D A K,k B M J,k J F O,k A I G,k B M K,k E I G,k A S F,k A I B,k I G A,k I F Q,k F M Q,k E O A,k E F L,k F S J,k J I T,k D D R,k E I Q,k I A O]),
  ([P D E J,P J L M,P M Q R,P A B D,P E J L,P B D I,P J L Q],[k G J Q,k G R I,k A E T,k E J D]), ([P D I M,P G L R,P L R S,P A B D,P I Q R,P Q R T,P J O R,P G J O,P B D I,P M R S],[k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A E T,k E I F,k E I G,k J F M,k F G F,k I S J,k J G I,k F G K,k D I L,k E J E,k A S S,k E G J,k I A R,k D D E]),
  ([P J L Q,P Q R T,P L R S,P M Q R,P B D I,P A B D,P J O R,P F O R,P E F O,N L Q R,N E M Q,P B F G,P E J L,N J M Q,P E F J],[k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k K G T,k B K S,k I K D,k B I G,k K L G,k I I F,k A E B,k E I D,k E F I,k K L K,k I F L,k I M K,k G K O,k K B R,k D A M,k G A B,k A S S,k A M G,k I I S,k A O R,k D O D,k D A R,k B F K,k D Q B,k I I G,k B F J,k B T S,k E I O,k G K M,k A L Q,k I S S,k A K K,k G O D,k B S J,k I I O,k K L L,k G M B,k E O A,k J I T,k E I Q,k E L O,k I A K,k J B Q,k D D E,k G L R,k F S I]), ([P G J O,P Q R T,P L R S,P M Q R,P B D I,P A B D,P J O R,P F O R,P E F O,P D E G,N G I Q,N L Q R],[k A A E,k A A G,k A A I,k A A J,k A A M,k I S S,k B K S,k I K D,k J A A,k A E B,k A T A,k E I D,k E I K,k E F I,k A S T,k D K Q,k G K O,k G O D,k A S S,k A M G,k I I O,k B S J,k D A R,k K L L,k G M B,k E O A,k J I T,k E I Q,k E L O,k I A K,k J B Q,k D D E,k G L R,k F S I]),
  ([N L Q R,P A B D,P M Q R,P L R S,P B D I,P J O R,P F O R,P E F O,P D F G,P K O R,N E M Q,P B F G,P E J L,N J M Q,P E F J,N F J K,N K L R,N K L Q],[k A A B,k A A G,k A A I,k A A J,k A A M,k A A Q,k I K D,k K L G,k B J I,k E F L,k E I D,k A I O,k A M R,k D R E,k K L M,k K B R,k A I M,k E A R,k J J F,k G I B,k D M R,k G I F,k I B Q,k B T S,k G K M,k K L O,k A L Q,k D B T,k D A M,k E G J,k E G L,k I R D,k J B Q,k E O A,k G L Q,k F S I]), ([P D E J,N B E J,P K O R,N L M R,P E J L,N D I M,N D I L],[k A A B,k G J Q,k G I A,k J J D,k D F B]),
  ([P I S T,P E J L,P B F G,P G L M,P E F O,P L Q R,P A B D],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K J J,k K K L,k K L F,k B A M,k B M J,k E M T,k E R K,k F F E,k F K I,k F L A,k J F Q,k E R E,k F T T,k D T G,k E G F,k E I Q,k B M E,k F L I,k B A O,k B M K,k A M I,k I Q Q,k E I G,k J B O,k I A E,k I A Q,k B M D,k G D B,k A S F,k A M G,k J B M,k I F O,k I F Q,k I G D,k A M S,k D A R,k G J M,k E O A,k D A S,k I A F,k B T S,k B T T,k F S L,k F S M,k A I K,k J J T,k I B Q,k I E K,k F S K,k D O R,k G E K,k B Q Q,k A B F,k F R T,k K L R,k B R G,k F Q Q,k I E M,k D G L]), ([P G L Q,P A B D,P L Q R],[k A A G,k A A I,k A A M,k A A O,k A A Q,k F E E,k J B O,k B F A,k F L A,k F G J,k D I L,k A S S,k E G L,k D D E])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N D E F,N F J K,P G L M,P B F G],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D I B,k K J J,k K K L,k K L F,k B B S,k B A M,k A D S,k B M Q,k B T R,k B M J,k B F A,k E Q R,k F T T,k D T G,k E E S,k E G F,k B M E,k F L I,k B A O,k F L G,k E I D,k B M K,k E R A,k I Q Q,k B M D,k B E M,k B J D,k E F G,k D Q S,k G K O,k K B R,k A S F,k A S S,k B E I,k B D G,k F L T,k A M G,k I B M,k I G D,k A M O,k F O A,k B J E,k D A R,k D B A,k D A S,k I G B,k E F O,k F B Q,k A I I,k K L J,k K L Q,k J F Q,k K L S,k K L T,k E I G,k I F O,k A I B,k G J S,k G J M,k I F Q,k B T D,k B T S,k B T T,k B F O,k E O A,k I B Q,k I E K,k B F Q,k F S L,k D O Q,k E F K,k J I M,k D M R,k A O Q,k F Q R,k D R G,k F B I]), ([N J L M,P B E F,N F J K,N B I L,N L M R,P K O R,N L M O],[k D R J,k J J D,k G B T,k D J M]),
  ([N G L Q,P A B D,P G L M,N E F K,P G J L,N G I S,N F J K,N L M R,N B D F,N F G L],[k A A E,k A A G,k A A I,k A A K,k A A M,k K G T,k K J J,k K K L,k D B F,k D Q B,k B M J,k E D R,k E G F,k E R K,k J F Q,k B M K,k B K Q,k E I G,k B K E,k I M Q,k D B K,k D E D,k K M B,k G J T,k G K A,k J B F,k D J Q,k J J T,k G A D,k D K G,k E G R,k G L M]), ([N D I M,P J L M,P M Q R,P F K Q,P G J L,N E F K,N L Q R,P K O Q,P A B D,P D F J,P D E F],[k A A G,k A A O,k A A Q,k K G T,k G K A,k G J T,k G J I,k E R S,k E S D,k A I Q,k D J Q,k D R L,k J B Q,k E G I,k I R E,k I O A,k E O A,k D B K,k D E D,k G L T,k G A D,k F S I]),
  ([P D I M,P J K Q,N G I M,N F G J,N L M R,N G I Q,P K O R,P B D I,P M Q R],[k K G T,k E O S,k D O D,k I R D,k K J L,k D M R]), ([P A B D,N F J K,P D E F,P M Q R,N G I Q,P G L M],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K G T,k K J J,k K K J,k B A M,k B M E,k F L I,k B M J,k A T A,k A G G,k E S O,k E R S,k E S D,k E G F,k E G T,k E I D,k B A O,k B M D,k D S B,k B M K,k I Q Q,k A G F,k G F T,k J B M,k G G R,k B K E,k E G I,k D O D,k A L I,k D B F,k K M D,k B A R,k J B O,k J B K,k D K G,k D L S,k K M F,k K M E,k D R G,k J J A,k G G Q,k D J M]),
  ([N D I M,N F J K,N A B D,P G L M,P M Q R,P D E F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k B O G,k K J J,k B A M,k B M E,k F L I,k A A S,k B O D,k B M J,k B F B,k G J I,k E R T,k E S D,k E O K,k D M O,k E G F,k B M D,k B E M,k D S B,k B M K,k B K O,k A S S,k J B Q,k G F T,k J B J,k J B M,k A J Q,k A O B,k B K E,k D O D,k B J E,k G G R,k G M D,k I O A,k E F O,k B O M,k E R L,k B S E,k J B G,k A G B,k F O R,k G S Q,k K M B,k G E D,k G E F,k B O I,k F Q L,k G K J,k D J M]), ([N F J K,P B F G,P G L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K G T,k K J J,k K K L,k K L F,k K M A,k B A M,k B M J,k E Q R,k D T G,k E G F,k E O K,k B M E,k E K G,k E R S,k E S A,k E S D,k B M K,k I Q Q,k G F T,k B M D,k K M G,k A S F,k D O D,k J B J,k J B M,k A A R,k K M I,k B J E,k A E T,k K M F,k E Q E,k D R E,k G R A,k B J I,k J J T,k B O Q,k E R K,k J B F,k K M B]),
  ([P D I M,P F J K,P G L M,P M Q R,N G I Q],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J J,k K K L,k B A M,k B M E,k B M J,k D M O,k E D K,k E E S,k E G F,k A E T,k E O K,k K E R,k B A O,k B M D,k B M K,k A E S,k E Q E,k A G G,k E K G,k E R S,k E S D,k E S L,k E S T,k E T D,k G F T,k E O T,k A O B,k B B Q,k A G F,k J B M,k A O M,k I S J,k I S K,k G R F,k K M F,k A Q D,k A L Q,k B S B,k B R I,k F Q G,k A B I,k E K E,k G F K,k G I A,k G I E,k G I F,k D L S,k D B I,k B R O,k B J I,k J J T,k E G I,k I S M,k E K R,k B O D,k G L L]), ([P B F G,P G L M],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J J,k K K L,k K L F,k K M J,k B A M,k B M J,k E Q R,k D M O,k E E S,k F L I,k K E R,k B M K,k I Q O,k I Q Q,k B E M,k A G G,k E K G,k E S A,k E S D,k A O B,k B I S,k B E I,k A G F,k K M K,k J B Q,k A J Q,k G J I,k G L D,k G I E,k I M S,k I M T,k A J D,k A L K,k B R K,k D B I,k A J B,k B R I,k F Q F,k E G I,k G I A,k B O D,k B O J,k D L O,k G M D,k G M J,k E J T,k G E E]),
  ([P G L M],[k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J J,k K K L,k K M L,k B A M,k B F A,k F G F,k E G F,k A E A,k B A O,k F G J,k I Q Q,k A S S,k D T L,k D F L,k E S O,k F I E,k F I G,k I D M,k B M Q,k E F E,k E F K,k A F M,k E I B,k E Q M,k E Q O,k K B R,k J F Q,k I I A,k I B M,k J A E,k D F J]), ([N R S T,P B D I,P E F O,P D J M,P M Q R,N E J L,P A B D,N K L Q,N K L R],[k A A K,k E F O,k D T G,k K L J]),
  ([P B D I,P M Q R,P A B D,P D I M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M M,k A E T,k E I E,k E I F,k E I G,k F S F,k E G T,k B M J,k E I D,k F G F,k E J D,k B E L,k J E I,k J E T,k J F Q,k E L R,k A J I,k B M K,k K B R,k A S M,k D Q A,k E B G,k B J I,k B K R,k I G S,k G G O,k I B M,k A D S,k B T O,k B T R,k K E R,k D B A,k I E G,k D B F,k D R E,k D S M,k D S Q,k I R G,k J E J,k K M F,k D F J,k G I B,k G A B,k E A R,k G R I,k K M O,k E O E,k K I S,k F T R]), ([N E J L,P E F O,N K L R,P M Q R,P J K Q,N B D I,P F G J,N G K O,P G K L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k K M M,k B B S,k D D K,k I B R,k F F E,k D F J,k B K S,k G A F,k B B K,k G R K,k F G A,k D T G,k E D E,k I J L,k F E Q]),
  ([P B F G,P E I M,P F G J,N L M Q,N G K O,P D L M,P E J L,P M Q R,P A B D,P J K Q,N B D I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A Q,k G A F,k J E G,k E B G,k F T T,k G R K,k B E J,k F A D,k E J D,k E L I,k G A G,k A F B,k F S D,k G B J,k G B K,k E A M,k B T A,k G D T,k F Q M]), ([N R S T,P E F O,P B F J,P J K M,P M Q R,P J K Q,N J K O,P E F J,P D I M,N G K O,P A B D,N F K O],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k K M M,k K M Q,k F L R,k F F I,k F M E,k B M J,k D T G,k E D K,k D D K,k B J A,k B E K,k B E L,k B M K,k B J G,k A J O,k D S B,k E B G,k I R M,k A S F,k B B Q,k D M R,k I F Q,k K M R,k K M S,k D F J,k I B M,k K K B,k D A D,k I I I,k E L R,k F B Q,k F S G,k A I J,k G J G,k G A S,k F Q S,k B Q K])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P R S T,N G K O,P G K L,N B D I,P F G J,P J K Q,P M Q R],[k A A A,k A A G,k A A J,k A A M,k A A O,k F G A,k F K S,k G R K,k I I I,k G A F,k D A D,k D F J,k G R G,k I B M]), ([P K O R,N F J K,P D I M,P A B D,P M Q R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M M,k K M Q,k B M E,k F F I,k B M J,k A K R,k F G F,k D D K,k G A A,k B M D,k B E K,k B E L,k J E I,k B M K,k A K Q,k A S M,k F F E,k D D T,k F F A,k E B G,k B J B,k B K E,k B J J,k I T S,k D Q S,k J E J,k B J I,k A R J,k D F T,k D R E,k A R I,k I R D,k D M R,k K O A,k K M T,k A L G,k B O Q,k B T R,k D A G,k E S K,k G F T,k F A D,k D F J,k D O R,k E K T,k G R K,k G A G,k F Q I,k E L I,k D E L,k F S D,k I F R]),
  ([N F J K,P M Q R,P D I M,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M Q,k K O B,k B B S,k B M E,k A K R,k F G F,k D D K,k G A A,k D R A,k D S Q,k E B S,k E G F,k J K E,k B D K,k B M D,k A K Q,k I Q L,k F G A,k F K S,k D R E,k F O D,k K E I,k G R K,k I I I,k D A D,k A B O,k G R G,k I E G,k I E K,k B O M,k B Q S,k B R D,k F Q I,k G F T,k D E G,k D O I,k G R B]), ([N E I L,P G J K,N G K O,P D I L,P R S T,P M R S,N K Q R,N D M Q,P F J K,P G K L],[k A A B,k A A J,k A A O,k I B O,k I B Q,k I B M,k K J F,k B T S,k D O R,k D E L,k G R D]),
  ([N F G J,P B F I,N A M Q,N D M Q,P D I L,P R S T,P M R S,P F J K,N I M Q,N J K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K M M,k K G G,k D M R,k J E I,k B M J,k B E L,k B D R,k E E D,k I R M,k F O F,k I R Q,k D G T,k K O E,k G B B,k A M L,k G R G,k A M K,k F T T,k F T O,k B Q B,k F Q D]), ([P R S T,N B D I,P M Q R,P F J K,N I M Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k K M M,k K B D,k J E I,k B M E,k E O E,k F G A,k F K S,k F O O,k D D K,k B E K,k A K R,k J L T,k B D R,k B M D,k E B G,k A S O,k I I D,k F O F,k D F R,k I M E,k E E B,k K O F,k I R G,k F G Q,k K O A,k E A J]),
  ([P F G J,P D F I,P M Q R,P F J K,N I M Q,N K Q R],[k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k B E K,k A L A,k F G Q,k E A J,k I I E,k I O D,k F B Q,k G D D,k G J F,k D F R]), ([P M Q R,P A B D,P D I M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M M,k K M Q,k K O D,k B M E,k F F I,k B M J,k A K R,k F G F,k D D K,k G A A,k B M D,k B E K,k J E I,k K O G,k B M K,k F I K,k D G J,k F F E,k A D Q,k A J O,k F F A,k E E S,k E G F,k A E G,k B J J,k D B E,k I T R,k B K E,k B J I,k D B T,k J E J,k K O I,k A Q E,k D F F,k D M R,k A Q D,k D E B,k K K G]),
  ([P F G K,P Q S T,P A B D,P I K R,P K R S,P D L Q,N B D I,P B F G,P G K L],[k G A K,k G B K,k I B F,k A F D,k E J G]), ([N D Q S,P B F G,N A D E,P K M Q,P G K M,N F J O,P F O R,P E F O,N B D I,P F J K,P K R S,P D G K,P I K R],[k I B D,k I B F,k I I M,k G A L,k E T S,k B Q J,k F O S]),
  ([P B F G,N G K O,P F J K,P E I L,P D L Q,P A B D,P F O R,P E F O,N B D I,P K R S,N K M O,N F G J,N M Q R,P J O R,P G J K,P L R S],[k A A B,k A A E,k A A J,k A A M,k A A Q,k K D T,k A T F,k E F E,k A F Q,k E Q R,k F T T,k B D R,k A T E,k A F O,k E K I,k F A K,k F A O,k F A R,k E Q Q,k A E G,k I Q I,k E F M,k I S D,k D T I,k D D B,k E D T,k A Q E,k F A G,k A Q D,k I I R,k K O K,k D O L,k K O L,k E J G,k A F D,k G E Q,k G B L,k A F K,k B Q J,k D E J,k F O S,k E T K]), ([N E F J,P L R S,P J O R,P D I L,P G O Q,N B E F],[k A A G,k A A J,k A A M,k A A O,k A A Q,k K M M,k B O L,k D E B,k B T M,k F F E,k A K R,k A G G,k E S S,k A K Q,k E T A,k A Q D,k I O T,k J A A,k E L E,k E S Q,k F Q I,k I O G,k D E M,k F A B]),
  ([P I L R,P E I L,N R S T,P F J K,P G J K,N K M O,P D F G,P L R S,N F G J,P D F I],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K M M,k F A R,k F D I,k E E S,k F K I,k D A D,k F T T,k D F R,k A L L,k B Q B,k D F F,k D F K,k F Q D,k I L B,k J A A,k E K M,k G M M]), ([P G J K,P F J K,P D L Q,P A B D,N B D I,N F G J,N M Q R,N R S T],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D T,k A O E,k D D K,k B M J,k D T G,k E D K,k E E S,k E G F,k E G G,k F G F,k G A A,k F F E,k B M K,k A D Q,k B J J,k J J S,k B B Q,k D A T,k D B E,k E F O,k K O O,k E T D,k I B O,k B T R,k K O Q,k I S A,k I S D,k I S F,k E E I,k D F F,k K O M]),
  ([P F J K,N R S T,P D L Q,P A B D,N B D I,N M Q R,N F G J],[k K O R,k A O M,k A O O]), ([N G J K,N R S T,P A B D,P D I M,N F G J],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K M M,k K O J,k A O O,k B S R,k D F D,k D M Q,k D M R,k D M S,k D M T,k D T G,k E G F,k A K R,k F G F,k D O D,k E D A,k A O M,k F T T,k J E E,k F M E,k J E M,k J F A,k J F E,k A K Q,k D G J,k B K D,k A K F,k E I E,k A K I,k E M B,k F B A,k E L F,k A E G,k D D K,k G A A,k A K J,k I R T,k I G R,k F Q J,k D B R,k F F E,k E J F,k B Q G,k J J F,k B A E,k G F A,k I G M,k B A D,k D R G,k D E G,k F Q I,k G E M,k B O M,k B O Q,k B O S,k I B T,k G E R,k D S I,k I J L,k J L M,k F D Q])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N L M R,P I L R,N B E F,P L R S,P F O R,N A D I,N E G J,N B G J,P G J K,P J O R],[k A A B,k A A I,k A A M,k A A O,k A A Q,k K M M,k B R S,k A K R,k F G F,k I T Q,k I T R,k A K E,k E O R,k A K Q,k D G J,k A L R,k B Q M,k D E J,k A K D,k A L Q,k F O T,k F Q I,k E J A,k B O Q,k B O T,k I J K,k G B I]), ([P J K M,P L M R,P D I L,N R S T,P G J K,N G I R],[k A A M,k A A O,k A A Q,k J A J,k F G F,k E G E,k I Q I,k F F A]),
  ([P I L R,P L R S,P B F G,N B D G,P G J K,N F J K,P D I L,N R S T,N B E F,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k B F K,k A K E,k E L E,k I B G,k A Q S,k E R F,k D B Q,k D T G,k E E S,k E G G,k F F E,k E Q R,k F T T,k B F J,k A K D,k D Q K,k A B S,k I Q L,k F A R,k E R D,k E J A,k B D S,k B T G,k I B Q,k G B M,k A D G,k K Q A,k K Q B,k A R G,k D Q R,k J J S,k F D L,k I R R,k B R M,k E M D,k G E T,k I Q M,k B E B,k E J G,k D R O,k J L D]), ([N I L R,P F O R,N B E F,P G J K,P L M Q,P D I L,P D E I,N F J K,P M O R,N B D G,P J O R],[k A A B,k A A M,k A A O,k A A Q,k B F F,k A K R,k F G F,k A K Q,k I S D,k D B T,k F D L,k J J S,k D Q R,k I Q I,k E L A,k F A K,k I B Q,k I I S,k D E J,k B O Q,k F Q I]),
  ([N R S T,N F G J,P A B D,P D I M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M M,k K O J,k K O T,k D T G,k E E S,k E G G,k F G F,k E D A,k D G J,k I Q L,k B E L,k A K F,k E I E,k A K A,k A E G,k D D K,k G A A,k K O R,k F F E,k B T G,k D F T,k A D G,k A F T,k F T T,k K Q E,k K Q D,k E F O,k B J J,k J F B,k I R R,k E M B]), ([N F J K,P G J K,P D I L,P R S T,N G K O,N K R S,N F G J],[k A A G,k A A M,k A A O,k A A Q,k K M M,k A O L,k K E S,k K G B,k D R F,k A K B,k F G F,k B T A,k D F J,k I T Q,k F F K,k I Q I,k F Q A,k I S O,k I A A,k G E T,k E J F]),
  ([N E F J,P J O R,N I Q R,N F G O,N B E F],[k A A J,k A A O,k A A Q,k D E B,k B T M,k A Q D,k E S A,k I S S]), ([P J O R,P I L M,N F G J,N E Q R,P L M Q,P F J K,N I Q R,N B E F,P G J R],[k A A B,k A A J,k A A O,k A A Q,k K M M,k B A K,k I K L,k K Q I,k I B O,k F A K,k I L J,k F T T,k I T R,k D F F]),
  ([N D E I,P D E L,P L M Q,N F G J,P I L R,P I L M,N E Q R],[k A A I,k A A J,k A A O,k A A Q,k D A F,k A K R,k F T T,k A M B,k F I L,k B Q B,k E K J,k D F R,k F Q D]), ([P G J K,P I L R,N I Q R,N B E F,P L M Q,N F G J,P R S T,P D I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K M M,k K B D,k K E S,k F F G,k K G B,k J F B,k A K R,k F G F,k I Q K,k J T I,k B J M,k A K Q,k I Q I,k I Q L,k B J L,k A J Q,k B E J,k E L A,k G M R,k E E G,k A J O,k D O T,k F B R,k E I T,k I K J,k G B M,k J A S,k J B A,k B I B,k K Q G,k D G O,k K Q J,k B G S,k D I A,k G B B,k K Q K,k A B O,k F A K,k D E S,k I B M,k I B O,k I B Q,k D O S,k B O L,k B R B,k F Q I,k D E L,k G T F,k I J G,k E L J,k F S R]),
  ([P I L M,N L R S,N I Q R,N F G J,P R S T,N B E F,N E Q R,P G K O,P F K O,P E F J,P L M Q,P D E I,P D I L],[k A A G,k A A I,k A A J,k A A O,k A A Q,k K M M,k F A K,k E L A,k B E J,k A K R,k D E S,k D L M,k I E G,k I E K,k D O T,k A K Q,k K Q L,k B O M,k B T O,k B T T,k A O R,k F Q I,k E T G,k D E G,k B I L,k D O J,k G T E,k I J F,k E L J,k F S R]), ([N E I L,N M R S,P G J M,N I Q R,P E F J,N I L M,P F K O],[k A A I,k A A J,k A A O,k A A Q,k I D E,k I E G,k D R R,k B T O,k I S R,k E S A]),
  ([P I L R,P R S T,P D I Q,P A B D,N F G J,N B E F,P L M Q,P D I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K E S,k F F G,k F F K,k B M J,k F F E,k A K R,k B L S,k B D B,k K Q L,k B L L,k J F I,k A O O,k D F D,k D M R,k D O E,k A O M,k F T T,k J F E,k D D T,k A G Q,k A I D,k F A D,k D O M,k D S Q,k F B R,k I K O,k K Q M,k D Q O,k D Q Q,k F B J,k B L B,k K Q O,k G T J,k I K E,k E J F,k E L J,k G E Q,k G E T,k A D A,k B O R,k I S R,k F Q J,k F S S,k D R R,k B Q G,k G D M]), ([N A B E,P I M R,P F K O,P D E I,P D I M,P R S T,P E I L,N B E F,P A F G],[k A A G,k A A M,k A A Q,k F F J,k K D J,k B O M,k F Q B,k B L Q,k G E Q,k E Q F,k G T K,k I A B,k I E S]),
  ([N D Q R,N B E I,P I M R,P D E I,P D I M,P M O R],[k G T K,k I A B,k D E T]), ([P E I L,N F J K,N E L M,P B F G,P D I Q,P R S T,P D I M,P F K O,N B E F,P A F G,N J M R,P J K S,P L M R],[k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k A M L,k F T T,k I D O,k B L S,k A M K,k F A Q,k J L Q,k D R R,k E A B,k K Q R,k E J I,k K Q S,k E L J,k A D A,k F S S,k F Q J,k G D M,k B Q G])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N I L M,P R S T,P D I L,N B E F,P D I Q,P D I M,N J M R,N F G J],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K E S,k K G B,k D O F,k F F K,k B M J,k B E M,k A K R,k F G F,k F L Q,k J T I,k B L L,k A K Q,k D T L,k D T M,k I Q I,k K Q Q,k A O O,k B S R,k D F D,k D M R,k D O A,k A O M,k F T T,k J E Q,k D D T,k A G Q,k D S Q,k F B J,k A R R,k K Q T,k I D F,k I D G,k K Q O,k B O M,k D E G,k K E I,k F Q I]), ([P E G K,N F G K,P R S T,N M Q T,N I L R,N E I L,P G K M],[k A A I,k A A J,k A A K,k A A O,k I J A,k I E E,k D O S,k D Q J,k J K R,k I J B,k E T S,k D A B]),
  ([N B E G,N E G J,N I L R,N E G K],[k A A I,k A A K,k A A M,k A A O,k A A Q,k D E G,k D E L,k F G F,k I Q L,k I S F,k E E F]), ([P B E G,N E I L,N M Q T,P D I L,N F G J,N B D G,N L M R,N I Q R,N I L R,P R S T,N B E F,N A D I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k K G T,k D L J,k K E S,k K G B,k D B Q,k E F G,k E F I,k A K R,k F G F,k D O D,k A J Q,k J T I,k A B S,k K J F,k A K Q,k A J O,k I B O,k I E F,k F Q I,k E I T,k D R S,k B O M,k G B F,k I S D,k I E G,k B R O,k D S Q,k I S F,k J E Q,k D K S,k F D M,k K Q G,k J K R]),
  ([N E I L,P R S T,N M Q T,N F G J,N I M R,P I M Q,N I L R,P D I L,N B D G,N L M R,N I Q R,N B E F,N A D I],[k A A A,k A A E,k A A I,k A A K,k A A O,k K D J,k K E S,k B S L,k K R E,k E B I,k E F I,k I E E,k B D B,k F L Q,k A B M,k I B M,k D Q J,k F O B,k D O L,k I J B,k D O F,k K R B,k B R E,k K R D,k E T O,k I I T,k J J O,k D O J]), ([N F G J,P A B D,P D I M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M M,k K O J,k K Q F,k A O E,k F G F,k E D A,k K D J,k K E S,k D G J,k B E L,k B L S,k B D B,k A K F,k E I E,k F F K,k A E G,k D D K,k G A A,k J F I,k A D Q,k K Q Q,k D O E,k D B E,k I S B,k K R A,k B E O,k B E R,k E L A,k F D E,k F E T,k G M R,k D F R,k K R F,k F B R,k A M E,k F A K,k A M B,k D A D,k F T T,k F J M,k I L E,k B Q B,k J K R,k F Q D,k D I A,k E K J,k G B B]),
  ([P I L M,P J K R,P R S T,P L M Q,P E I L,P D I L],[k A A A,k A A G,k A A J,k F A K,k G M R,k D A D,k F B R,k I L E]), ([P E I J,N B F G,N A D I,N J M O,N M Q R,N B D F,N I L M,P F G J,N I L R,P J K R,P R S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k K D R,k F J S,k I L E,k J E K,k F G Q,k A K R,k F J M,k I D T,k B K M,k F B R,k F I K,k E B M,k F K R,k E A K,k D B E,k G M Q,k G M O,k I L O,k I L Q,k E B B,k B Q D,k I O S,k F Q S,k D G B]),
  ([P J K R,N A D I,P E I L,P R S T,P F G J,P D I Q,P D I L,N M Q R,N B D F,N I L R,P A B D],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K E S,k K B J,k E F E,k B M J,k A L A,k F G F,k B L S,k B D B,k J E O,k K R I,k B L L,k D T R,k J E R,k D T L,k D T M,k K R J,k D A D,k A G Q,k F A Q,k F B J,k F B O,k J L Q,k I D Q,k E B Q,k E B B,k I D R,k I K G,k B Q D,k D G B,k F Q S,k F R D,k G T S,k F S T,k E L J]), ([N J K R,N M Q T,P E I L,P L M Q,P F G J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K D R,k B G I,k F K I,k F G Q,k F G F,k B G O,k B J I,k E A L,k E A J,k J K R,k B G L,k F J M,k F G S,k D A D,k E B B,k F A K,k F A Q,k D T M,k J L Q]),
  ([P J K R,N I L R,P D I M,P R S T,P E I L,P A B D],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M M,k K D J,k K E S,k K B R,k K O J,k K R G,k F G F,k B L S,k J E O,k A K B,k E I D,k E D A,k K B J,k A S M,k G A A,k K R I,k A D Q,k D T L,k K R K,k A D A,k F T E,k K E I,k E L J,k E L S,k E A B,k E B Q,k I L E,k I L L,k D A D,k I D R,k K Q S,k B Q D,k E J I,k A B E]), ([N J K R,P E I L,N M Q R,P D I L,P R S T,P F G J],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k A A O,k A A Q,k K E S,k E F E,k B M O,k F G Q,k F G F,k K R L,k B M M,k E A L,k B L A,k F E T,k B M F,k B K T,k D T M,k F M A,k F A Q,k B K A,k D A D,k F K R,k I D T]),
  ([P E I J,N B F G,N I Q R,N M R S,N I L M,P F G J,P D F I,P D I L,P R S T,P J K R],[k A A A,k A A G,k A A J,k A A M,k K D J,k K D R,k B D F,k I L E,k B M D,k B L Q,k B D B,k F J M,k B D M,k E L S,k F B R,k F K D,k E B O,k B G T,k F T E,k G M O,k G M Q,k D F Q,k I L O,k I L Q,k G E J,k E B B,k B Q D,k I Q B,k F Q S,k D G B]), ([P E I L,P R S T,P D I M,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M M,k K B R,k K D J,k K E S,k K O J,k K R G,k B M J,k A M L,k A K R,k F G F,k A K B,k E I D,k B L S,k B D B,k E D A,k A L A,k K R O,k B L L,k F K M,k F I K,k G A A,k K B J,k K R I,k K R M,k J F D,k J F I,k A D Q,k D T L,k B E Q,k D B E,k F F J,k E B Q,k K R Q,k D A D,k A G Q,k A I D,k G T J,k F B J,k F B R,k E L J,k I D Q,k I D R,k F S T,k E B B,k B Q D,k I K R,k F R D,k D G B]),
  ([N I L M,N I Q R,N E I L,P R S T,N M Q R,N B D I,P F G J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k D E R,k D L I,k D L J,k K D J,k K E S,k B B S,k A M I,k F O K,k I B J,k I B L,k I D D,k G A A,k B L S,k B D B,k I F E,k E A R,k J F I,k B A G,k D F M,k G A F,k E K T,k F E G,k F E O,k G K F,k D S J,k J L Q,k I A D,k I D F,k D Q G,k E L J,k B O M,k F Q I,k F S R,k D E Q,k I J I]), ([P R S T,P A B D,P D I M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k K G T,k K M M,k K O J,k K R G,k K R R,k B B S,k A K R,k E D A,k A L A,k D E S,k I B L,k B E L,k I B O,k A F J,k A K F,k E I E,k F F K,k A E D,k D D K,k K R S,k D B F,k B E J,k E L A,k E A M,k E B F,k F D K,k F E L,k I B M,k D G A,k G A F,k F Q S,k B Q D])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N E I L,N B F G,P L M Q,N L M O,N B D F,N A D I,P F G J],[k A A A,k A A B,k A A I,k A A O,k K G T,k B B S,k A L A,k I B L,k I E E,k E A M,k B Q F,k F E L,k F J A,k F Q S,k D G A]), ([N B F G,P I L M,P L M Q,P D I L,P A B D,N R S T,N B D F,P F G J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k E L A,k F E S,k B B S,k B E J,k J E D,k B M J,k E D K,k E G F,k F G Q,k A K R,k K S A,k B I T,k B M K,k F I L,k A M E,k F A K,k E A E,k B K E,k A R B,k D F R,k A M B,k D A D,k A R A,k F J J,k F J M,k F J O,k F J Q,k F J T,k E F O,k E G D,k E G E,k D G L,k E A M,k F F A,k G A T,k E K J,k F Q D,k B Q F,k B Q L,k I K F,k I Q F,k I B A,k G F B,k E J G]),
  ([P I L M,P A B D,P D I M],[k A A A,k A A B,k A A I,k A A J,k A A O,k K M M,k A J O,k K O J,k K R G,k K R T,k B B S,k B E J,k A S O,k E D A,k D O T,k E A A,k E I T,k E I E,k G B E,k D D K,k A D Q,k K S B,k G A F,k G B J,k F E L,k E A M]), ([P B F G,N I L M,P A B D,N M Q R,P M O R,P F G J,P K O R,N B D I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B L I,k D D J,k G A F,k E R F,k A L A,k E Q R,k F T T,k F F E,k E K T,k F E F,k F E J,k G G I,k D T L,k F A D,k F Q K,k J J S,k F B J,k G A G,k E A E,k F E G,k G K F,k I D S,k D S J,k I A D,k A R J,k E J F,k A R I,k G E Q,k B S E,k I D F]),
  ([N E I L,N R S T,N L Q R,N B E F,N B F G,N I L M,P F G J],[k A A A,k A A B,k A A K,k A A O,k K M M,k D E R,k B B S,k E G G,k I B L,k I D D,k D F K,k B Q E,k D F M,k A B E,k I T F,k J A F,k I G J,k E J J,k E J K,k J F B,k J G B,k E F O]), ([P D I J,P K M Q,N L Q R,P M O R,N G J K],[k A A A,k A A B,k F E G,k F E F,k E A E,k J J S]),
  ([P K M O,P F G M,P D E I,P M O R,N I L R,N L Q R],[k A A A,k A A B,k A A O,k J E S,k J J S,k B B S,k I D B,k B B R,k F A F]), ([P D E I,N B F G,N R S T,P F G J,P L M O,P E I L,P L M S,P D I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A G S,k F A J,k D T G,k E D K,k E E S,k E G F,k E G G,k A M L,k E K I,k F A M,k F A O,k A L A,k F G Q,k F G F,k B E M,k F I A,k F B K,k F B A,k J L J,k J F B,k J F E,k E F O,k A T L,k F A R,k D F J,k I S G,k I D R,k D F M,k E B M,k K S I,k K S G,k E A E,k E B L,k G F T,k F I T,k J E O,k J L L,k B R A,k D F T,k B B A,k F B B,k E B T,k J G A,k I J K,k I Q D,k F B F,k B Q F,k F Q O]),
  ([P A B D,P D I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O J,k K R G,k K R T,k K S D,k B M J,k A K R,k F G F,k F G Q,k E E S,k E G F,k E G G,k A J R,k B M K,k F I K,k D G I,k D T L,k D T O,k F I A,k B L I,k E I D,k F F E,k B K E,k G A A,k K S E,k A D Q,k K S F,k D B E,k K S J,k D A D,k F J I,k F J Q,k E B J,k J J S,k A T L,k E A E,k D F J,k F J M,k I D T,k E B M,k F B J,k I L L,k I L Q,k G B A,k G M O,k B Q Q,k E K M,k F Q E]), ([P F G J,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B S,k A A S,k B M Q,k B M S,k B D K,k E S I,k E S J,k G F T,k F A D,k A J G,k E O K,k F E F,k F E R,k B O R,k F F E,k F Q A,k G A A,k E B J,k B O M,k E S K,k A D I,k B T A,k B T B,k I T K,k A T Q,k B T I,k E G F,k G T S,k I E G,k E Q F,k G E Q]),
  ([N B D I,N A B D],[k A A B,k A A I,k A A J,k A A M,k A A O,k A A Q,k K S L,k A A S,k B M Q,k F G F,k F Q A,k G A A,k A D G,k B S R,k B O L,k I Q L,k E T D,k B T G]), ([N B E F,P D E I,P B D I,P D E F,N F G J,N A B E],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K G T,k K M M,k B O L,k B O Q,k E S A,k D O D,k E T D,k G K L,k A T E,k A K B,k E O M,k K G B,k E Q A,k D T G,k E E S,k E G F,k E G G,k I S Q,k I S T,k I S S,k J F E,k E E L,k B J I,k G K G,k D M R,k E O R,k D R E,k E O F,k I R M,k K Q E]),
  ([N F J K,P D I L,P B D I,P G J K,N K M O,N K Q R],[k A A M,k A A O,k A A Q,k K M M,k D Q R,k D R E,k F G F,k I R M,k I Q I,k E O L]), ([P D I L,N L Q R,P D I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K M M,k K S K,k B M J,k A K B,k A K R,k F G F,k A A S,k B M Q,k B M S,k B O D,k K S L,k K S M,k B M K,k E S A,k E T A,k D O D,k A E R,k A E T,k E O O,k E Q A,k G F K,k K G B,k K S O,k A T E,k A E Q,k A E S,k I S Q,k J F B,k D M O,k E D K,k E E S,k E G F,k E G G,k E Q G,k E E L,k B J I,k E Q I,k I S S,k J F E,k B L J,k E O R,k A Q D,k D M R,k I R R,k I S A,k E F M,k J J S,k E E I,k E Q B,k D O L,k K S Q,k J A K,k E Q J,k G R L,k B S B,k F O R,k F Q G,k G E G,k A B G,k A B I,k E K D,k E K E,k D Q O,k E D A,k E J Q]),
  ([N D I L,P D I M],[k A A I,k A A J,k A A O,k K M M,k A J M,k K S K,k G L B,k B M Q,k D O T,k G G O]), ([P D I M],[k A A G,k A A M,k K S S,k F F E,k K S R])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P B D I,N F G J,P D E F,P D I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K S T,k K G B,k A E B,k A K B,k E I D,k E O M,k E O O,k E R R,k E S A,k D O D,k A J L,k A J Q,k G J I,k D M O,k E D K,k E E S,k E G F,k E G G,k E Q A,k A A S,k B O D,k A T E,k G M K,k D T L,k E S T,k I S S,k I T E,k J F E,k K S O,k E S K,k J L J,k A Q D,k D Q E,k D M R,k J L L,k I Q I,k I R R,k I S O,k E Q B,k E D T,k J J S,k E E I,k D O L,k D Q R,k J A K,k E Q J,k G R L,k B S B,k E O I,k F O R]), ([P G J K,N F J K,N L Q R,P M O R,N I L M,N G I Q],[k A A B,k A A M,k I R R,k A T A,k J J S,k I Q I,k D Q R]),
  ([N R S T,N F G J,P D E F,P D I Q,N L Q R,N D L M,N I L M,N B D I],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K S T,k D D J,k K S M,k B M J,k D T G,k E G F,k E G G,k A K A,k A G G,k A K R,k E R R,k E S A,k G A A,k G F S,k D O D,k B M K,k A K Q,k D T L,k D T M,k A D Q,k A E I,k B L J,k B K S,k K O S,k D B F,k K T B,k A G K,k D B R,k D M Q,k D M R,k F L M,k G J O,k J E Q,k J F E,k J J F,k A K E,k E L F,k E T M,k A K J,k D E G,k E J F,k F Q I,k B O M,k B O Q,k B O S,k G J K,k G E R,k D S I,k I J L,k J L M,k F D Q]), ([N F G J,P D E F,P D I L],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A Q,k K S T,k K T A,k A K B,k F F E,k A G G,k A K R,k E R R,k A J L,k A J Q,k B O G,k G A A,k A K Q,k E T A,k G M K,k K T D,k K D J,k K E J,k K Q Q,k B L S,k B D B,k I L R,k I Q I,k I Q A,k J E R,k D D T,k D M R,k D O E,k G J J,k J E Q,k G J L,k I S B,k D S Q,k D E G,k D R R,k A R O,k K E I,k G J K,k F Q I,k B O M]),
  ([P D E F,P D I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K S T,k K T E,k F F E,k A L A,k G F T,k E T D,k F E F,k G K B,k D Q R,k K D R,k J J S,k E G G]), ([N G J K,N J K M,P D I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K S T,k D M Q,k E A E,k E A F,k K E S,k K T F,k J E D,k F F E,k F G F,k A J Q,k K S L,k E G G,k A D S,k B I T,k D T O,k E I D,k J J S,k K S G,k A D R,k F J I,k G A F,k D A D,k K S F,k K S J]),
  ([N J K M,P D I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K S T,k K E S,k K T F,k K T G,k A K B,k F F E,k F G F,k A J L,k A J Q,k D T G,k E E S,k E G G,k A D S,k B M Q,k F G Q,k A K A,k B T L,k D G J,k G M K,k D T M,k A D R,k E I D,k B K S,k A E G,k K O R,k D F S,k K T B,k A F T,k E M F,k F T T,k J F B,k K Q E,k E F O,k K Q D]), ([N F G J,N R S T,P D G J,P E F O,N K M O,N G J K,N I L M,P E F K,P A B D,P D I Q,N L Q R],[k A A A,k A A G,k A A J,k A A K,k A A O,k A A Q,k K G T,k D F D,k D M R,k D M S,k D T G,k E G F,k A K R,k D O D,k F T T,k J E B,k F M E,k I K D,k J F E,k J J F,k A K Q,k B K D,k A K K,k E L F,k F B A,k A K J,k A M J,k I G M,k I G R,k E J F,k I D F,k D E G,k D S I,k F Q I,k J L M,k B O S,k F D Q,k G E R,k I J L]),
  ([N R S T,P D I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K S T,k K T F,k K T I,k B M J,k E E S,k E G F,k A K B,k F F E,k A K R,k F G F,k A J Q,k A D S,k B M Q,k B T O,k B T R,k G K B,k J E E,k B M K,k F I K,k D G J,k D T L,k D T M,k D T O,k I Q I,k A D R,k E I D,k B I S,k B K E,k D B E,k B K S,k A E G,k D D I,k D B R,k K T J,k F G T,k G A F,k K S F,k K S J,k A I A,k D A D,k F J M,k F J Q,k I L F,k E B M,k A T L,k G D F,k D F J,k B Q Q,k I L Q,k F Q E,k G M O,k E K M]), ([N D E I,P F G J,P D I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K S T,k K T F,k K T K,k D I D,k A E B,k D A D,k D A F,k D A I,k A K R,k F T T,k A J Q,k G M I,k A D S,k D D M,k F K M,k F I K,k F K K,k F K L,k D B E,k K R O,k K R Q]),
  ([P F G J,P D I L],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K S T,k K S L,k K T F,k K T I,k K T K,k K T L,k A K B,k A L A,k F G F,k A J Q,k G M I,k E I D,k B T O,k B D B,k G K B,k J E E,k K D J,k A G Q,k A I D,k F F K,k D T L,k D T M,k F O L,k D D L,k G A F,k E F T,k F B R,k J F D,k F B L,k K R S,k F A T,k J F I,k I K I,k I D Q,k E K I,k F A Q,k K E A,k J L Q,k D F M,k D S K,k E B B,k E B Q,k I K K,k G D K,k I K R,k I D L,k D G B,k B Q D,k D F J,k F Q O,k F Q S,k J B B,k A D A,k D G F,k E L J,k I F A,k G T M]), ([P D I L],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K S T,k K T F,k K T I,k K T K,k K T M,k A K B,k F G F,k A J L,k A J Q,k A D S,k B M Q,k B T O,k B D B,k J E E,k K G B,k F F K,k G M K,k D T M,k I Q I,k A D R,k E F T,k A O O,k D F D,k D M R,k K Q Q,k J F I,k A O M,k F T T,k J F E,k I S G,k D O E,k D S Q,k I S B,k I E B,k I E G,k G D G,k E K I,k F A Q,k D E G,k J L Q,k G J L,k D R R,k F O S,k G D J,k B Q G]),
  ([N I L M,N F G J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K T O,k K D J,k K E S,k B E K,k B E M,k F O K,k A K R,k F G F,k D O D,k D D J,k D J D,k G I G,k K B R,k B L S,k B D B,k F L Q,k F O L,k I Q I,k A E A,k K F S,k I D D,k I D J,k A O O,k D I E,k D M T,k A F J,k F O B,k J L Q,k D Q F,k D A J,k D O L,k F M G,k B I O,k D O F,k B F I,k E R I,k F L K,k G I L,k D O S,k K G I,k G I S,k I D G,k B F G,k D S F,k D M D,k K I B,k B R L,k J S A,k J S E,k E S E,k G G A,k G G O,k B B B,k B K J,k J D F,k D Q B,k J R R,k E K S,k B O A,k K I E]), ([N F G J,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k K G T,k K M M,k K T O,k K E S,k K T Q,k D D K,k K B R,k J E A,k B E J,k K F S,k B D Q,k B I E,k D O T,k F O J,k F O F,k D O E,k G G O,k A T S,k A D S,k B M Q,k B T M,k B T O,k K E R,k I E F,k I E G,k D R E,k D R S,k D B K,k D S Q,k I T R,k J J D,k D M R,k G I F,k I R M,k D B T,k K G O]),
  ([P L M Q,N D I Q,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K T O,k K E S,k K T R,k F O O,k B E L,k F O K,k D D K,k G I G,k K B R,k K S L,k A E B,k K F S,k A M I,k K G K,k G O G,k A M G,k K G J,k D A R,k G O L]), ([N L M Q,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k K M M,k K T O,k K B D,k K T R,k B B S,k E B G,k E F E,k F O K,k D Q A,k D D K,k K B R,k J L T,k A L A,k K S L,k E O E,k F O L,k G G O,k I B L,k I B M,k I B O,k A D S,k B T O,k E A R,k D B A,k D B F,k I E G,k F T S,k D S M,k K I S,k J E J])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P R S T],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k K G T,k K T O,k K T R,k K T T,k B B S,k F O K,k D D K,k K B R,k F G Q,k K S L,k K T S,k K F S,k I B L,k E I M,k K G E,k D G M,k D I R,k E A R,k A E J,k F R F,k J I B,k E I R,k E M L,k J L Q,k D J J]), ([N L M O,N G K O,P F G J,P E J L],[k A A E,k A A J,k A A O,k K S T,k K T O,k E B F,k K B R,k I B L,k I B M,k E A M,k D F J,k G J Q,k G A B]),
  ([P D I Q,P M R S,P F G J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k K T O,k L A A,k K S L,k B B S,k A L A,k B R S,k D D K,k G I G,k K B R,k D T G,k E E S,k E G F,k A A T,k E L F,k A F A,k E I L,k G F T,k A M I,k I B L,k I E F,k F I A,k E J O,k J F B,k J F E,k J G E,k A D S,k B T Q,k B T R,k A M G,k G A I,k E F O,k A R I,k A T L,k E A R,k I E J,k I I S,k D A R,k J G B,k D B K,k D B O,k E A S,k I J L,k J G J,k A I F,k L A B,k E J G,k E I R,k B E J,k I B B,k D D Q,k G I R,k K S F,k A R S,k G A B,k D S R,k G I A,k I B I,k I J K]), ([P D E K,N L Q R,P M R S,N F J K,P E F O,N D I Q,P E K L,N I L M],[k A A A,k A A K,k K T O,k L A A,k G O K,k G I M,k D T G,k E G G,k I J S,k J J S,k F L T,k D Q R]),
  ([N L Q R,P B F G,P L R S,N D I Q,P A B D,N F K M,N I L M,P M R S,N E I M,P E F O,N F J K,P D E J,N G J L],[k A A A,k A A B,k A A I,k A A J,k A A K,k K G T,k K M M,k K T O,k L A A,k E A R,k B B S,k F L L,k D I R,k D D J,k G I L,k K B R,k D T G,k E G F,k G O I,k I J M,k I J R,k I J L,k L A E,k E M O,k D A O,k G A J,k F R F,k A M A,k A M Q,k I E Q,k D D D,k B B T,k F L T,k D O L,k D S L,k G I T,k I D I,k J I Q,k D D B,k B T T,k E I Q,k J A E,k I A K,k G O D,k I I O]), ([P J K M,N B D J,P B F G,N G K M,N I L M],[k A A A,k A A I,k K T O,k J E E,k G J A,k D O L,k G A M]),
  ([P B F G,N I L M,P L R S,P M R S,N E I M,P F G J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K T O,k L A A,k A M D,k K S L,k L A D,k B B S,k G A B,k B L R,k B M J,k A L A,k D D J,k G I G,k K B R,k D T G,k E G F,k D A Q,k G I A,k G I L,k B L L,k B M K,k A G L,k G F T,k I B L,k I B O,k I D D,k A S F,k B K E,k A I R,k B T O,k B T R,k I D F,k I F T,k I J K,k I J M,k L A F,k F M E,k B I R,k E M T,k F M Q,k B I Q,k A D L,k I G A,k I R K,k I R L,k B I A,k F R F,k A I F,k D Q E,k D D B,k F R S,k G I T,k L A G,k B G Q,k D D O,k D L O,k B J T,k J L B,k I A M,k J I S,k E I Q]), ([P M R S,P L M Q,P F G J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k K T O,k L A A,k K S L,k L A D,k B B S,k B L R,k B M J,k B E L,k B R S,k D D K,k G I G,k K B R,k D T G,k B L L,k A A T,k A E B,k G F T,k A M I,k I B L,k I E E,k E J O,k G O G,k A D S,k B T R,k A M G,k G A I,k D B D,k D A R,k G O L,k I J T,k B L D,k F M K,k B L B,k E A M,k B E J,k G I O,k L A I,k D F M,k K S F,k I R L,k F M Q]),
  ([P L Q R,P L M Q,P F G J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k K T O,k L A A,k K S L,k L A J,k B B S,k B M J,k B F F,k E M T,k F K I,k A L A,k D D K,k G I G,k D T G,k E G G,k B M D,k D T F,k E D J,k E G E,k F M Q,k B M K,k B F E,k A M I,k B S K,k I B L,k I B O,k G F T,k B M E,k B I I,k A S F,k B L J,k A M G,k E L Q,k B T Q,k B T R,k A S E,k B B O,k B J S,k E A M,k I R L,k D A R,k I G A,k I G K,k I R J,k B E J,k A I F,k D F M,k D Q E,k F R S,k G A B,k L A G,k G I A,k D D O,k D Q R,k I F S,k I J J,k J L E,k F F M,k I A M,k J L B,k E I Q,k J I S]), ([N D I Q,P K L Q,N K Q R,P L M O,P D F G,P E F M,P F M R,N F G M,P D G K,P D E K],[k A A A,k A A B,k A A E,k A A K,k L A A,k G Q I,k G O K,k E G G,k D O K,k I J Q,k G O Q,k F L L,k I T O,k J L M,k D Q E]),
  ([N J K M,N F G M,N G J L,P J K R,P A B D,P L M O,P D F G,P E F M,P F M R,N L Q R,N E J M,N G J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k K T O,k L A A,k E A R,k A M Q,k A T K,k D I M,k E A E,k B B S,k D D K,k E G G,k B G E,k D A O,k A T J,k J J S,k F M E,k E M G,k F R F,k D D A,k L A L,k E I K,k E I L,k J F B,k J G A,k E F O,k J L E,k J G B,k D Q E,k I T F]), ([P G K M,P L R S,P D G L,P E F O,P A B D,N D I Q,P Q R T,P K M R,N L Q R,N G J Q,N I L M],[k A A A,k A A B,k A A J,k A A K,k A A M,k K T O,k L A A,k J A D,k I T J,k B B S,k D D J,k K B R,k D T G,k B D K,k I D I,k J I R,k B T T,k E I Q,k G O D,k I A K,k I I O]),
  ([N I L M,N L Q R,P F M R,P K M R,P F G J,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K G T,k K M M,k K T O,k L A A,k K S L,k B M J,k F G Q,k B R R,k D D J,k D J B,k G I G,k K B R,k E G G,k B M K,k A A T,k B I F,k G F T,k I B L,k I D D,k B L J,k E J O,k A D S,k B T O,k B T Q,k B T R,k D I Q,k G A I,k D B B,k I D F,k K S F,k G A B,k G I A,k G I L,k I J J,k L A M,k E M I,k F L M,k J F D,k F R F,k D S I,k E I K,k E K A,k D D D,k J L K,k J L M,k G O O,k A G D,k F L L,k L A O,k I J Q,k D O L,k G A J,k G D B,k G O K,k E B J]), ([P L M Q,P F G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A O,k K M M,k K T O,k L A A,k K S L,k L A J,k L A K,k B B S,k J E D,k D D K,k G I G,k K B R,k B M D,k D T F,k E D D,k E G E,k G F T,k I B L,k I E E,k B M E,k A D S,k B J S,k D B D,k L A Q,k B E J,k B I T,k D O T,k E A M,k E B F,k J F F,k G I D,k E I K,k D O L,k G O R,k J A D]),
  ([P F G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k K M M,k K T O,k L A A,k K S L,k L A R,k B B S,k B M J,k B F B,k D D K,k G I G,k K B R,k D T G,k E G F,k B E M,k B J D,k E D A,k E D B,k B M K,k B K O,k G F T,k A M I,k I B L,k B D G,k B E G,k B M D,k A S F,k B K E,k B T R,k E A M,k F O A,k A M O,k I R Q,k F M K,k I G B,k D A S,k L A B,k B J F,k A I I,k K M O]), ([N D I Q,N L Q R,P J K M,N E I M,P F G L],[k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M M,k K T O,k L A A,k L A S,k D A F,k A L D,k F G F,k D D K,k G G O,k K B R,k D T G,k E E S,k E G F,k A O R,k A O T,k G K O,k A E A,k A D S,k B M Q,k B T M,k B T R,k K E R,k I E I,k A T E,k A M G,k K L I,k D B M,k D A R,k I G J,k I G L,k A I S,k J A A,k J A B,k J J E,k J J F,k B J I,k E G E,k D M R,k D R E,k G I F,k I Q I,k I R M,k D B T,k G O L,k F R R,k I J T,k E M S])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P D I Q,P I L M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k K M M,k K S T,k K T O,k L A A,k L A S,k B E J,k J E D,k A K G,k B R S,k D D K,k K B R,k D T G,k E E S,k E G F,k D O T,k B I T,k E L F,k A M I,k G G O,k J F E,k A M G,k B M Q,k B T R,k K E R,k D M R,k D A R,k E I L,k D Q R,k I B Q,k J G F,k J F D,k B T S,k E D A,k E G E,k G K M,k J G D,k I J T,k I T Q,k I T R,k E K J,k I J K,k A L Q,k G I A,k B R I]), ([P G J K,P I L M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M M,k K S T,k K T O,k L A A,k L A S,k L B A,k B E G,k B E J,k J E D,k B M J,k D D K,k G I F,k K B R,k D T G,k E E S,k B B F,k D I S,k D O T,k I R A,k B I T,k B M K,k A E A,k A M I,k I B Q,k B B D,k G G O,k B I S,k K L I,k A M O,k B T S,k B M Q,k B T R,k K E R,k I G F,k D A S,k I J E,k B T G,k D Q R,k A I B,k B G A,k A D G,k I R S,k L A T,k B F T,k E M T,k E M E,k F R R,k J A J,k D B T,k D D F,k E G E,k I R O,k F O I,k E G B,k J A G,k J I S,k G O E,k E I Q,k I I Q,k I A L]),
  ([P I L M],[k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k K G T,k K M M,k K T O,k L A A,k L A S,k L B A,k L B B,k B E J,k B M J,k K B R,k E G F,k D O D,k D M R,k B I E,k D I S,k D L F,k D O T,k B M K,k I E M,k D O E,k A L O,k G G O,k B K E,k D A J,k A T S,k B M Q,k G O I,k J J A,k J J F,k F O I,k E M T,k J J I,k F R R,k G Q G,k D B R]), ([P E F O,P I J M,P A B D,N D I Q,N G J K,N K M O,N A I L,N E J M,N G L Q],[k A A G,k A A I,k A A J,k A A K,k K G T,k K T O,k L A A,k L A S,k L B D,k A L S,k B M J,k D D K,k G K L,k K B R,k D T G,k A O O,k D O D,k A M D,k B M K,k B T O,k D O L,k D A Q,k A S F,k I D F,k I D I,k I F O,k D S I,k B T T,k A G O,k G G S,k F R R,k I I L,k D B R,k G I S,k D L A,k J I O,k J J Q,k E I Q,k I A I]),
  ([P J K M,N G L Q,P A B D,N D I Q,N A I L],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K T O,k L A A,k L A S,k L B D,k B D B,k J E E,k B M J,k F G F,k B R S,k K B R,k E G F,k D O D,k B M K,k E F R,k I Q I,k A A T,k I D J,k B K E,k A O O,k D I E,k D M R,k D A J,k D O L,k E G I,k J F E,k G I L,k E K A,k L B E,k A G D,k B T R,k G D Q,k G G O,k G I J,k I M Q,k I M R,k D B K,k B S F,k D E F,k G I R,k D K E,k F R J,k G A Q,k F S A]), ([P D E F,N G L Q,N A I L,P A B D,N J K M],[k A A B,k A A G,k A A K,k A A O,k A A Q,k K T O,k L A A,k L A S,k L B D,k B M J,k A G G,k E S D,k G G O,k E E S,k E G G,k D M Q,k G I J,k B M K,k A G F,k G I F,k J B D,k B I S,k B L J,k E G I,k I M M,k I M R,k D B I,k D B O,k D E F,k G I E,k D J L,k D Q S,k G A D,k J K F,k F R R,k D K M,k G L O]),
  ([P L Q R,P A B D,N D I Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k K G T,k K T O,k L A A,k L A S,k L B D,k K L T,k B M J,k E M T,k F K I,k F L A,k D D K,k D T G,k D O D,k D J B,k B M K,k L B F,k A T E,k I E R,k A S F,k D M Q,k L B G,k D A Q,k G I F,k I B Q,k B T M,k B T R,k K E R,k B T S,k I D E,k I F O,k D Q R,k G G T,k A G O,k I Q O,k I F M,k I I M,k F R R,k D B S,k D D A,k I Q M,k F D T,k D R O,k J L B,k J L E,k J I S,k I A J,k E I Q]), ([P F G L,N L Q R,N D I Q],[k A A I,k A A J,k A A K,k A A O,k A A Q,k K T O,k L A A,k L A S,k L B D,k D D K,k G G O,k K B R,k E G G,k A E A,k K E R,k A M F,k K L I,k L A T,k I G F,k D M Q,k K T B]),
  ([N J K M,P A B D,N D I Q],[k A A B,k A A I,k A A K,k A A O,k A A Q,k K M M,k K T O,k L A A,k L A S,k L B D,k L B I,k D D K,k K B R,k E E S,k E G G,k D M Q,k L B J,k I D D,k D I G,k A Q O,k E G I,k G O M,k D B L,k I R R,k K T B,k B J J,k E F L,k J J S,k G I E,k K E R,k E F O,k D L O,k D B I,k E K G,k E S D,k G M S,k G I A,k I Q G,k I O L,k B R I,k G O A,k J D A,k I I K,k E I Q,k I A G]), ([P D E F,N B D F,N J Q R,N K M O,P E F J,N D I Q,N D G J,N G J K],[k A A K,k K T O,k L A A,k L B D,k G M T,k G G A,k E G F,k D K E,k I Q E,k G I R,k D B K]),
  ([P A B D,N D I Q],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K M M,k K T O,k L A A,k L A S,k L B D,k L B I,k L B K,k F G F,k K B R,k D T G,k E G F,k D O D,k D J B,k L B J,k J E E,k D I K,k I Q I,k I D J,k I Q J,k D I G,k D Q B,k I L M,k D M R,k D A J,k E G I,k B A B,k J J F,k D B F,k G O I,k G Q F,k G O T,k A L O,k D B R,k D J O,k E G L,k J B I,k L B L,k B T O,k B T R,k I B T,k I J L,k D S I,k J B G,k J L M]), ([N D G J,P B D J,N E K M,P I Q R,P D E O,P D E F,N G J K],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K G T,k K T O,k L A A,k L B D,k A E K,k D I M,k D I O,k G G A,k B M J,k B F D,k E S D,k D I R,k G G O,k D M O,k E G F,k D J B,k J E E,k B M K,k B S O,k D K E,k D M F,k A O B,k A D E,k J L M,k F Q G,k J B G,k E J S,k E K A,k G S Q,k G D O,k G F G,k G L S,k J J F,k J B Q,k J B O,k D M G,k I M O]),
  ([N G J K,N D I Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k K G T,k K T O,k L A A,k L A S,k L B D,k L B M,k E G F,k E G G,k A O O,k D M Q,k D M R,k D O D,k B M Q,k B O A,k B O D,k F L O,k G J A,k J F E,k G I M,k D O L,k B O I,k G I T,k L B O,k B O F,k G Q F,k G B O,k J J F,k E R K]), ([N D I Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K T O,k L A A,k L A S,k L B D,k L B M,k L B Q,k B M J,k F G F,k D M O,k E G G,k D O D,k B M Q,k B M T,k B O D,k G I F,k B M K,k I Q I,k A T E,k E S A,k E S D,k G G O,k G I J,k G I A,k B O E,k A O B,k B L J,k I R R,k D L O,k J J S,k E R K,k J B O,k G B Q,k I M R,k G L K,k B S F,k D K L,k J B K,k J L E,k D L S,k J B E,k I M L,k G S O,k D J L,k G B R,k F Q L]),
  ([P L Q R],[k A A G,k A A I,k A A M,k K T O,k L B R,k B F F,k B R S,k B F E,k E L F]), ([N G I Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k K T O,k L A A,k L A S,k L B D,k L B R,k L B S,k A T A,k B R S,k K B R,k E E S,k E G F,k E G G,k E L F,k I S S,k J F E,k D M R,k I B Q,k I Q I,k I R R,k A L R,k J J S,k A L Q,k D L O,k D A M,k G I A])
]
private def rs24 : List (List Lit × List Cid) := [
  ([],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k K T O,k L A A,k L A S,k L B D,k L B R,k L B T,k F G F,k D D K,k K B R,k D T G,k E G F,k D O D,k A O J,k E S A,k F G L,k F G M,k D I K,k A F A,k A T E,k A Q F,k B M Q,k B T M,k B T R,k K E R,k J F E,k E G K,k I D E,k A R K,k D M R,k J F T,k G I F,k I B Q,k I Q I,k D B S,k B T S,k D Q R,k I Q M,k G G T,k I Q O,k D R O,k I I M,k D D A,k J L D,k J L E,k E J G,k I B D])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.leaf rs9) (.node (.leaf rs10) (.leaf rs11))))) (.node (.node (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14))) (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17)))) (.node (.node (.leaf rs18) (.node (.leaf rs19) (.leaf rs20))) (.node (.node (.leaf rs21) (.leaf rs22)) (.node (.leaf rs23) (.leaf rs24)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have he12 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 5 6 <;> first | rfl | exact absurd hv p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2.main
