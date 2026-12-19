import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (905 original clauses, 104
learned clauses, 4092 unit-propagation hints, max 102 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [P F J K], [N Q R S,N K M R], [P Q R S], [N E J R,N D E F], [P E J R]]

private def sp0 : List (OrigSpec) := [
  .m1F A B E F, .m1F A B F J, .m1F A D F J, .m3F B D E F, .m1F B D E G, .m1F B D E J, .m1F B D G I, .m3F B F G I,
  .m1F B F J K, .m1T B J K M, .m3F B J K M, .m3F B J K O, .m3F B J K Q, .m3F B J K R, .m3F B J M O, .m3F B J O Q,
  .m3F B J O R, .m3F B K L M, .m1F D E F J, .m1F D E F L, .m1F D E F M, .m2T D E G L, .m3T D E G L, .m2T D E G O,
  .m2T D E I L, .m2T D E I O, .m3T D E I O, .m2T D E L O, .m2F D F G I, .m2T D F G L, .m2T D F G O, .m3T D F G O
]
private def sp1 : List (OrigSpec) := [
  .m2T D F I L, .m1T D F I M, .m3T D F I M, .m2T D F K L, .m1T D G I M, .m1T D G M O, .m3T D G M O, .m2F E F G I,
  .m2T E F G L, .m2T E F I L, .m3T E F I L, .m1T E F I M, .m3T E F I M, .m1T E F K M, .m3T E F K M, .m3T E F K Q,
  .m2T E F M Q, .m2F E G I K, .m2T E G I L, .m3T E G I L, .m1T E G K M, .m3F E I L M, .m2T E J K L, .m3T E J K L,
  .m3F E J K R, .m3F E J M R, .m3F E J Q R, .m2F F G I K, .m3F F G I K, .m1F F G I M, .m2T F G I M, .m3F F G I M
]
private def sp2 : List (OrigSpec) := [
  .m2F F G J K, .m2F F G J R, .m1F F I K M, .m1F F I K Q, .m1F F I K R, .m1T F I L M, .m2F F I L M, .m3F F I L M,
  .m1F F I M Q, .m1T F I M Q, .m3F F I M Q, .m3T F I M R, .m2T F J K L, .m3T F J K L, .m1T F J K Q, .m1T F J K R,
  .m1T F K L R, .m2F F K M R, .m3F F K M R, .m3F F K O Q, .m2F F K O R, .m2F F K Q R, .m3F F K Q R, .m3F F M O Q,
  .m1F F O Q R, .m3T G I J K, .m2T G I J L, .m2T G I K L, .m1T G I K M, .m3T G I K M, .m2T G I K O, .m3T G I K O
]
private def sp3 : List (OrigSpec) := [
  .m3T G I K Q, .m2T G I L Q, .m1T G I M O, .m3T G I M O, .m2T G I M Q, .m3T G I M Q, .m3T G I M R, .m2T G I O Q,
  .m2T G J K L, .m3F G K M O, .m3F G K M R, .m3F G K O R, .m2T G K R S, .m1T G L M O, .m3T G L M O, .m1T G L M Q,
  .m1T G L O Q, .m3F G M O Q, .m2T I J K L, .m3T I J K L, .m2T I J K O, .m3T I J K O, .m1T I J K Q, .m1T I J K R,
  .m2T I J M O, .m2T I K M O, .m2F I K M Q, .m2T I K M Q, .m3F I K M Q, .m3T I K M Q, .m2F I K M R, .m3F I K M R
]
private def sp4 : List (OrigSpec) := [
  .m2T I K O S, .m3T I K O S, .m2T I K Q S, .m3T I K Q S, .m2T I K R S, .m2F I L O R, .m2F I M O Q, .m2T I M O Q,
  .m3F I M O Q, .m2F I M O R, .m1F I M Q R, .m2F I M Q R, .m3F I M Q R, .m2T I M Q S, .m3T I M Q S, .m2F I M R S,
  .m3F I M R S, .m2F I O Q R, .m2T I Q R S, .m1F J K M O, .m3F J K M O, .m2F J K M Q, .m3F J K M Q, .m2F J K M R,
  .m3F J K M R, .m3T J K O S, .m3F J K Q R, .m3F J M O Q, .m1F J O Q R, .m2F K L O Q, .m2F K L O R, .m2F K L R S
]
private def sp5 : List (OrigSpec) := [
  .m1F K M O Q, .m1T K M O Q, .m2F K M O Q, .m2T K M O Q, .m3F K M O Q, .m2F K M O R, .m1T K M Q R, .m2F K M Q R,
  .m2F K M Q S, .m3F K M Q S, .m2F K M R S, .m3F K M R S, .m2F K O R S, .m2F K O S T, .m2T K Q R S, .m1T L M O Q,
  .m2T L M O Q, .m3T L M O Q, .m2F L M O R, .m2T L M O R, .m3T L M O R, .m2T L M O S, .m3T L M O S, .m3F L O Q R,
  .m1F M O Q R, .m2F M O Q R, .m3F M O Q R, .m1F M O Q S, .m1T M O Q S, .m2T M O Q S, .m3F M O Q S, .m2F M O R S
]
private def sp6 : List (OrigSpec) := [
  .m1F M Q R S, .m3T M Q R S, .m2F M Q R T, .m3F M Q R T, .m3T M Q R T, .m2T M Q S T, .m3T O Q R S, .m3T O Q R T,
  .m2T O Q S T, .m1T Q R S T, .m3T Q R S T, .k5 A B D G L, .k5 A B D G M, .k5 A B D G O, .k5 A B D G Q, .k5 A B D I L,
  .k5 A B D I O, .k5 A B D K L, .k5 A B D L O, .k5 A B D L Q, .k5 A B E M O, .k5 A B E M Q, .k5 A B F G L, .k5 A B F I O,
  .k5 A B J K L, .k5 A D E G L, .k5 A D E G O, .k5 A D E G Q, .k5 A D E I L, .k5 A D E I O, .k5 A D E K L, .k5 A D E L O
]
private def sp7 : List (OrigSpec) := [
  .k5 A D E L Q, .k5 A D F G L, .k5 A D G M Q, .k5 A E F I M, .k5 A E F K L, .k5 A F J K L, .k5 B E G I L, .k5 B E G I M,
  .k5 B E G K L, .k5 B E G O Q, .k5 B E L O Q, .k5 B F G L O, .k5 B F G M Q, .k5 B F I L O, .k5 B F J K L, .k5 B G I M Q,
  .k5 B J K L O, .k5 B J K L Q, .k5 B J K L R, .k5 B J K M O, .k5 B J K M Q, .k5 B J Q R S, .k5 D E F K M, .k5 D E F K Q,
  .k5 D E F M O, .k5 D E G I L, .k5 D E G I M, .k5 D E G K L, .k5 D E G L O, .k5 D E G L Q, .k5 D E G M O, .k5 D E G M Q
]
private def sp8 : List (OrigSpec) := [
  .k5 D E I L O, .k5 D E I L Q, .k5 D E I M Q, .k5 D E I Q S, .k5 D E L M O, .k5 D E L O Q, .k5 D E L O S, .k5 D E L Q S,
  .k5 D E M O Q, .k5 D E M Q S, .k5 D F G K O, .k5 D F G L Q, .k5 D F G R S, .k5 D F I K L, .k5 D F I L O, .k5 D F I M O,
  .k5 D F I M Q, .k5 D F I R S, .k5 D F J K L, .k5 D F K O Q, .k5 D F M O Q, .k5 D F M O S, .k5 D G I J K, .k5 D G I K L,
  .k5 D G I K O, .k5 D G I L O, .k5 D G I L R, .k5 D G I M O, .k5 D G I M Q, .k5 D G I O Q, .k5 D G I O R, .k5 D G I O S
]
private def sp9 : List (OrigSpec) := [
  .k5 D G I Q S, .k5 D G I R S, .k5 D G L M O, .k5 D G M O Q, .k5 D G M Q S, .k5 D G M R S, .k5 D G O Q S, .k5 D G O R S,
  .k5 D I L M O, .k5 D I L Q S, .k5 D I M O Q, .k5 D I M R S, .k5 D L M O Q, .k5 D L M O R, .k5 D L M Q S, .k5 D L M R S,
  .k5 D M O Q S, .k5 E F G K L, .k5 E F G L Q, .k5 E F G M O, .k5 E F I K L, .k5 E F I L O, .k5 E F I L Q, .k5 E F I M O,
  .k5 E F I M Q, .k5 E F I M R, .k5 E F I O Q, .k5 E F I Q S, .k5 E F J K L, .k5 E F K M O, .k5 E F K M Q, .k5 E F K O Q
]
private def sp10 : List (OrigSpec) := [
  .k5 E F K O R, .k5 E F K Q S, .k5 E F K R S, .k5 E F L O Q, .k5 E F L Q S, .k5 E F M O S, .k5 E F M Q S, .k5 E F O Q S,
  .k5 E G I K L, .k5 E G I K Q, .k5 E G I K R, .k5 E G I L O, .k5 E G I L Q, .k5 E G I M O, .k5 E G I M Q, .k5 E G I M S,
  .k5 E G I O Q, .k5 E G I O S, .k5 E G I Q S, .k5 E G I R S, .k5 E G K M O, .k5 E G K M Q, .k5 E G K O Q, .k5 E G K Q S,
  .k5 E G L M O, .k5 E G L O Q, .k5 E G M O Q, .k5 E G M O S, .k5 E G M Q S, .k5 E I K M O, .k5 E I K M Q, .k5 E I K Q S
]
private def sp11 : List (OrigSpec) := [
  .k5 E I L Q S, .k5 E I M R S, .k5 E J K M O, .k5 E J R S T, .k5 E K M O Q, .k5 E K Q R S, .k5 E L M O Q, .k5 E L M O R,
  .k5 E L M O S, .k5 E O Q R S, .k5 F I J K L, .k5 F I J K M, .k5 F I J K O, .k5 F I M O Q, .k5 F I M O S, .k5 F J K M O,
  .k5 F J K M Q, .k5 F J K M S, .k5 F J K O Q, .k5 F J M O Q, .k5 F J M O S, .k5 F J M Q S, .k5 F J O Q S, .k5 F J O R S,
  .k5 F J Q R S, .k5 F K Q R S, .k5 F L M O R, .k5 F L M O S, .k5 G I J K L, .k5 G I J K M, .k5 G I J K O, .k5 G I K M O
]
private def sp12 : List (OrigSpec) := [
  .k5 G I K M Q, .k5 G I K O Q, .k5 G I K O R, .k5 G I K O S, .k5 G I K Q S, .k5 G I K R S, .k5 G I L M O, .k5 G I L O Q,
  .k5 G I L R S, .k5 G I M O Q, .k5 G I M O S, .k5 G I M O T, .k5 G I M Q R, .k5 G I M Q S, .k5 G I M Q T, .k5 G I M R S,
  .k5 G I O Q S, .k5 G I O Q T, .k5 G I O R S, .k5 G I Q R S, .k5 G K M O Q, .k5 G K M Q S, .k5 G K O Q T, .k5 G L M O Q,
  .k5 G L M O R, .k5 G L M O S, .k5 G L M R S, .k5 G L M S T, .k5 G L O Q S, .k5 G L O Q T, .k5 G L O R S, .k5 G L O S T
]
private def sp13 : List (OrigSpec) := [
  .k5 G L Q R S, .k5 G L Q S T, .k5 G M O R S, .k5 G M Q R S, .k5 G O Q R S, .k5 G O Q R T, .k5 G O Q S T, .k5 G Q R S T,
  .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L S, .k5 I J K M Q, .k5 I J K O Q, .k5 I J K O T, .k5 I J K R S,
  .k5 I J L M O, .k5 I J Q R S, .k5 I K M O Q, .k5 I K M O S, .k5 I K M Q S, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T,
  .k5 I K R S T, .k5 I M O R S, .k5 I M Q R S, .k5 I M Q R T, .k5 I M R S T, .k5 I O Q R S, .k5 I Q R S T, .k5 K M Q R S
]
private def sp14 : List (OrigSpec) := [
  .k5 K M Q S T, .k5 K O Q R S, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T,
  .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M O R S T,
  .k5 M Q R S T, .k5 O Q R S T, .k6 A B D E F J, .k6 A B F K R S, .k6 A B J K M Q, .k6 A B J K M R, .k6 A B J K O R, .k6 A B J K O T,
  .k6 A B J K Q R, .k6 A B J K R S, .k6 A B J K R T, .k6 A B J M Q R, .k6 A B J O Q R, .k6 A B J O R S, .k6 A B J O R T, .k6 A B J Q R T
]
private def sp15 : List (OrigSpec) := [
  .k6 A B J Q S T, .k6 A B J R S T, .k6 A D E F I J, .k6 A D E F J R, .k6 A D E F J T, .k6 A D E G I J, .k6 A D F G I J, .k6 A D J K R S,
  .k6 A F J Q R T, .k6 A J K M Q R, .k6 A J K Q S T, .k6 A J K R S T, .k6 A J O R S T, .k6 B D E F G I, .k6 B D E F I J, .k6 B D E F J M,
  .k6 B D E F J O, .k6 B D E F J Q, .k6 B D E F J R, .k6 B D E F J S, .k6 B D E F J T, .k6 B D E F K Q, .k6 B D E F L M, .k6 B D E F M R,
  .k6 B D E F Q R, .k6 B D E G I J, .k6 B D E I K R, .k6 B D E I L M, .k6 B D E I M Q, .k6 B D E J L M, .k6 B D E K M R, .k6 B D F G I J
]
private def sp16 : List (OrigSpec) := [
  .k6 B D F I M R, .k6 B D F K M R, .k6 B D F K Q R, .k6 B D F L O R, .k6 B D J K R S, .k6 B D K R S T, .k6 B E G O Q R, .k6 B F G I R S,
  .k6 B F I L M R, .k6 B F I L Q R, .k6 B F K M O Q, .k6 B J K M O R, .k6 B J K M O S, .k6 B J K M O T, .k6 B J K M Q R, .k6 B J K M Q T,
  .k6 B J K M R S, .k6 B J K M R T, .k6 B J K O Q R, .k6 B J K O Q S, .k6 B J K O R S, .k6 B J K O S T, .k6 B J K Q R T, .k6 B J K Q S T,
  .k6 B J K R S T, .k6 B J M O Q R, .k6 B J M Q S T, .k6 B J O Q S T, .k6 B J O R S T, .k6 B K M O Q R, .k6 B K M Q S T, .k6 B K M R S T
]
private def sp17 : List (OrigSpec) := [
  .k6 E G I L O R, .k6 E L M Q R T, .k6 F G I J R S, .k6 F G I K M R, .k6 F I K R S T, .k6 F I M O Q R, .k6 F I M O R S, .k6 F K M Q S T,
  .k6 F K O R S T, .k6 J K M O Q R, .k6 J K M O R S, .k6 J K M Q R T, .k6 J K M Q S T, .k6 J K M R S T, .k6 J K O Q R T, .k6 J K O Q S T,
  .k6 J K O R S T, .k6 J M O Q S T, .k6 K L O Q S T, .k6 K M O Q R T, .k6 K M O Q S T, .k6 K M O R S T, .j44 A G B F D E, .j44 A I B F D E,
  .j35 A J B D E F, .j35 A J B D F I, .j35 A J B D G I, .j35 A K J B F I, .j44 A M B F D E, .j35 A O J B F K, .j35 B J D D E F, .j35 B K F D G I
]
private def sp18 : List (OrigSpec) := [
  .j35 B K J D E F, .j35 B K J D E G, .j35 B K J D E I, .j35 B K J D F I, .j35 B K J D G I, .j35 B K J E G I, .j35 B K J F G I, .j44 B L F I D G,
  .j44 B L J K D E, .j44 B L J K D G, .j44 B L J K D I, .j35 B L K D E F, .j44 B M E G D L, .j44 B M F G D E, .j44 B M F G D L, .j44 B M F I D E,
  .j44 B M F I D G, .j44 B M F I D L, .j44 B M F K D G, .j44 B M F K D I, .j44 B M F K D L, .j44 B M J K D E, .j44 B M J K D G, .j44 B M J K D I,
  .j44 B M J K D L, .j44 B M J K E G, .j44 B M J K E L, .j44 B M J K F G, .j44 B M J K F I, .j35 B M J D E G, .j35 B M J D E I, .j35 B M J D G I
]
private def sp19 : List (OrigSpec) := [
  .j35 B M K D E I, .j35 B M K D F L, .j35 B O J D E F, .j35 B O J D G I, .j35 B O J D G M, .j35 B O J F I K, .j35 B O J F K M, .j35 B Q J D E F,
  .j35 B Q J D E K, .j35 B Q J D E O, .j35 B Q J D G I, .j44 B R E J J K, .j35 B R J D F Q, .j35 B R J D G I, .j35 B R J D I K, .j35 B R J D I M,
  .j35 B R J D K M, .j35 B R J E M O, .j35 B R J E M Q, .j35 B R J F I K, .j35 B R J F I M, .j35 B R J F K Q, .j35 B R J F M O, .j35 B R J F M Q,
  .j44 D M E K G L, .j44 D M F I E L, .j44 D M F I G L, .j44 D M F K G L, .j44 D M J K E I, .j44 D M J K E L, .j44 D Q E I G L, .j44 D Q E M G O
]
private def sp20 : List (OrigSpec) := [
  .j44 D Q F K G O, .j44 D Q F M M O, .j44 D Q G I L M, .j44 D Q G I L O, .j44 D Q I K G M, .j44 D Q I K G O, .j44 D Q I M G O, .j44 D Q K M G O,
  .j35 D Q F G L M, .j44 D R G I L O, .j44 D R G I L Q, .j44 D R I M G Q, .j35 D R K I M Q, .j44 E M F I G L, .j44 E M F K G I, .j44 E M F K G L,
  .j44 E M F K I L, .j44 E M J K I L, .j44 E O F I G L, .j44 E O F K G L, .j44 E O F K G M, .j44 E O F M G I, .j44 E O F M G L, .j44 E O F M I L,
  .j44 E O I M G L, .j44 E O J K I M, .j44 E Q F I G L, .j44 E Q F I L M, .j44 E Q F I L O, .j44 E Q F K G I, .j44 E Q F K G L, .j44 E Q F K G O
]
private def sp21 : List (OrigSpec) := [
  .j44 E Q F K L M, .j44 E Q F K L O, .j44 E Q F K M O, .j44 E Q F M G I, .j44 E Q F M G L, .j44 E Q F M I O, .j44 E Q F O G I, .j44 E Q G I L O,
  .j44 E Q G K L O, .j44 E Q I K G O, .j44 E Q J M G L, .j44 E Q J M I O, .j44 E Q K M G L, .j44 E Q K M G O, .j35 E Q F G L O, .j35 E Q F K M O,
  .j35 E Q J G L M, .j35 E Q J G L O, .j35 E Q J I L M, .j44 E R F K G M, .j44 E R F K G O, .j44 E R F K L M, .j44 E R F K L O, .j44 E R F K M O,
  .j44 E R F K M Q, .j44 E R F O G I, .j44 E R F O G M, .j44 E R F O I L, .j44 E R F O I M, .j44 E R F O I Q, .j44 E R F O L Q, .j44 E R F O M Q
]
private def sp22 : List (OrigSpec) := [
  .j44 E R G I L O, .j44 E R G I L Q, .j44 E R I M G Q, .j35 E R J G I J, .j35 E R J G I K, .j35 E R J G I M, .j35 E R J G I Q, .j35 E R J G K M,
  .j35 E R J G M O, .j35 E R J G M Q, .j35 E R J G O Q, .j35 E R J I L M, .j35 E R J I L O, .j35 E R J I M Q, .j35 E R J I O Q, .j35 E R J J K M,
  .j35 E R J K M Q, .j35 E R J L M Q, .j44 F L J K G I, .j44 F M J K G I, .j44 F M J K G L, .j44 F M J K I L, .j35 F M J G I J, .j44 F O J K G I,
  .j44 F O J K I L, .j44 F O J K I M, .j44 F O J M G I, .j44 F O J M I L, .j35 F O J G I J, .j35 F O J G I K, .j35 F O J G I M, .j44 F Q J K I M
]
private def sp23 : List (OrigSpec) := [
  .j44 F Q J K I O, .j44 F Q J K M O, .j44 F Q J M G I, .j44 F Q J M I O, .j44 F Q J O G I, .j44 F Q J O G L, .j35 F Q J G I J, .j35 F Q J G I K,
  .j35 F Q J G I M, .j35 F Q J G I O, .j35 F Q J G L M, .j35 F Q J G M O, .j35 F Q J I K M, .j35 F Q J I K O, .j35 F Q J I L M, .j35 F Q J I M O,
  .j35 F Q J K M O, .j44 F R J K I O, .j44 F R J O G I, .j44 F R J O G M, .j44 F R J O I L, .j44 F R J O I M, .j44 F R J O I Q, .j44 F R J O K M,
  .j44 F R J O K Q, .j44 F R J O L Q, .j35 F R J G I J, .j35 F R J G I K, .j35 F R J G I M, .j35 F R J G I O, .j35 F R J G I Q, .j35 F R J G K M
]
private def sp24 : List (OrigSpec) := [
  .j35 F R J G K O, .j35 F R J G K Q, .j35 F R J G L O, .j35 F R J G M O, .j35 F R J G M Q, .j35 F R J G O Q, .j35 F R J I K M, .j35 F R J I K O,
  .j35 F R J I K Q, .j35 F R J I L M, .j35 F R J I L Q, .j35 F R J I M O, .j35 F R J I M Q, .j35 F R J I O Q, .j35 F R J K M O, .j35 F R J K M Q,
  .j35 F R J K O Q, .j35 F R J M O Q, .j35 F R K G I J, .j44 F S J R K Q, .j35 F S J G I J, .j35 F S J G I K, .j35 F S J G I R, .j35 F S J G K R,
  .j35 F S J G M O, .j35 F S J I K R, .j35 F S J I M O, .j35 F S J I M R, .j35 F S J K M O, .j35 F S J K M R, .j35 F S J K O R, .j35 F T J G I J
]
private def sp25 : List (OrigSpec) := [
  .j35 F T J G K O, .j35 F T J G K S, .j35 F T J I K O, .j35 F T J I K R, .j35 F T J I M O, .j35 F T J I M R, .j35 F T J I Q R, .j35 F T J I Q S,
  .j35 F T J I R S, .j35 F T J K M O, .j35 F T J K M R, .j35 F T J K O R, .j35 F T J K Q R, .j35 F T J K Q S, .j35 F T J K R S, .j35 F T J L R S,
  .j35 F T J M Q R, .j35 F T J M Q S, .j35 F T J M R S, .j35 F T J O Q R, .j35 F T J O Q S, .j35 F T J O R S, .j44 G Q I K L M, .j44 G Q I K L O,
  .j44 G Q I M L O, .j44 G R I K L O, .j44 G R I K L Q, .j44 G R I K M O, .j44 G R I K M Q, .j44 G R I K O Q, .j44 G R I M L Q, .j44 G R I O M Q
]
private def sp26 : List (OrigSpec) := [
  .j44 G R J K L Q, .j44 G R M O L Q, .j35 G R K K L O, .j44 G S I R M Q, .j44 G S M Q K L, .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O,
  .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K L Q, .j44 I R J K M O, .j44 I R J K M Q, .j44 I R J K O Q, .j44 I R J O L Q, .j44 I R J O M Q,
  .j44 I R K O L Q, .j44 I R K O M Q, .j44 I R M O L O, .j44 I R M O L Q, .j35 I R J L M Q, .j35 I R J L O Q, .j35 I R J M O Q, .j44 I S J K M Q,
  .j44 I S J Q M O, .j44 I S J R L Q, .j44 I S J R M O, .j44 I S J R M Q, .j44 I S K Q L O, .j44 I S K Q M O, .j44 I S K R L M, .j44 I S K R L O
]
private def sp27 : List (OrigSpec) := [
  .j44 I S K R L Q, .j44 I S K R M O, .j44 I S K R M Q, .j44 I S K R O Q, .j44 I S M R L O, .j44 I S Q R M Q, .j35 I S J M O R, .j44 I T K O Q S,
  .j44 I T M O Q S, .j44 I T M R Q S, .j44 I T O R Q S, .j44 I T Q R O S, .j44 I T R S O Q, .j35 I T J M Q R, .j35 I T J M Q S, .j35 I T J M R S,
  .j35 I T J O Q S, .j35 I T J O R S, .j35 J R O K M Q, .j35 J S R K M O, .j35 J S R K M Q, .j44 K S M O O Q, .j44 K S Q R M O, .j35 K S R L O Q,
  .j35 K S R M O Q, .j44 K T O R Q S, .j44 K T Q R O S, .j44 K T Q R R S, .j44 K T R S M O, .j44 K T R S O Q, .j35 K T O M Q S, .j35 K T O M R S
]
private def sp28 : List (OrigSpec) := [
  .j35 K T R M Q S, .j35 K T R O Q S, .j44 L T M O Q S, .j44 L T M R Q S, .j44 M T Q R O S, .j44 M T R S O Q, .j35 M T R O Q S, .j35 M T R O R S,
  .j44 O T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.leaf sp7) (.node (.leaf sp8) (.leaf sp9))) (.node (.node (.leaf sp10) (.leaf sp11)) (.node (.leaf sp12) (.leaf sp13))))) (.node (.node (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16))) (.node (.node (.leaf sp17) (.leaf sp18)) (.node (.leaf sp19) (.leaf sp20)))) (.node (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.leaf sp24))) (.node (.node (.leaf sp25) (.leaf sp26)) (.node (.leaf sp27) (.leaf sp28)))))

private def rs0 : List (List Lit × List Cid) := [
  ([P M R S,P O Q R,P Q R T,N I M Q,N F M Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K A,k B J J,k B K L,k B O G,k A A F,k B F L,k D R T,k A A L,k A A O,k A J T,k B L E,k D D Q,k D E M,k E K Q,k A B A,k B R T,k B T O,k D A B,k A B S,k B J Q,k D S A,k D S D,k B F B,k B F G,k D G K,k D F A,k B D L,k B G O,k E D T,k A G D,k B L I,k B M F,k D A I,k D I S,k D S I,k D S B,k D E O,k A D M,k A E G,k B K S,k A R K,k A S I,k D G B,k D F G,k B S F]), ([P O Q S,P Q R T,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B J J,k B K L,k B O I,k A A F,k B F L,k A R E,k A A L,k A A O,k D E T,k B T O,k D A B,k A O Q,k E D Q,k B R E,k A R A,k E E R,k E J M,k A Q T,k B F G,k E L I,k E E J,k E E D,k B L Q,k D S A,k D B S,k D E K,k D F R,k B F O]),
  ([P G I M,N E F K,P Q R T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B F L,k D S A,k A A L,k A A O,k B T S,k D A B,k D T G,k B Q J,k A R A,k D E K,k A Q T,k B F O,k E E J]), ([N I M Q,P I M R,P Q R T,N G I M],[k A A A,k A A B,k A A J,k A A K,k A A Q,k B L O,k B J J,k B F L,k A A O,k A Q T,k B T O,k D A B,k B F G,k E E D]),
  ([P L M Q,N B J Q,P M O Q,P Q R T,N E F K,P E L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D D S,k D M R,k A K A,k B J J,k A A F,k A T D,k B F L,k B A D,k A A O,k B Q Q,k A J T,k B T G,k B R T,k B T O,k D A B,k D J F,k B F B,k D M K,k E E L,k D T L,k E E E,k B J D,k B Q D,k B M A,k D J G,k D T F,k B D F,k B K Q,k D J J,k D O Q,k E K E,k A R K,k B M I,k D K G]), ([N B J K,P Q R T,N O Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K A,k A S G,k B J J,k B K L,k A A F,k D G G,k B F L,k D R T,k A R J,k A A L,k A A O,k A J T,k B Q T,k B B B,k B L E,k A B A,k B R T,k B T O,k B T R,k B T S,k D A B,k D F R,k B F B,k B K E,k B K G,k E D Q,k E L K,k D G A,k B S Q,k A B Q,k E L M,k D I T,k B R E,k B G F,k A O F,k A R A,k E J M,k E F A,k E E L,k A Q T,k B B R,k B G O,k E L L,k B J I,k B O B,k B R J,k E E J,k D A I,k B L Q,k D J I,k D M Q,k E F G,k D E M,k A D F,k B A L,k D I L,k D S D,k A R M,k D L Q,k D G F,k B D T]),
  ([P M Q R,P M O Q,P Q R T,P B J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A R A,k B J J,k A A F,k D R T,k A A L,k A A O,k A Q T,k B L E,k A O F,k B T O,k D B S,k D D E,k B J Q,k D S D,k D F A,k B F D,k B R J,k E G E]), ([P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L J,k A K A,k B J J,k B K L,k A A F,k A T O,k B F L,k D R T,k A A L,k A A O,k E L O,k A J T,k B Q T,k B L E,k B T O,k B T S,k B T T,k A B G,k E L Q,k B F B,k B K G,k B R E,k E B E,k E G D,k A B L,k D D E,k B S Q,k B K I,k B Q D,k D F G,k D A D,k D T F,k B G G,k B K Q,k D A I,k D B J,k E K E,k A S I,k B M I,k D L Q]),
  ([N K Q R,N I K O,N Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B Q E,k A K A,k B J J,k A A F,k B F L,k A A L,k A A O,k A J T,k A O E,k B T O,k B T S,k B F B,k D T F,k D T L,k B L A,k B K Q,k E K J,k E K E,k B R D]), ([N M O S,N I Q S,N Q R T,N G I O,N A D E,P L M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k B K L,k A A F,k B F L,k A A O,k B K K,k B M I,k B R D,k B T S,k B T T,k D A E,k D T J,k A E G,k A S I,k D A I,k B G S,k B G T,k E J K,k E A O]),
  ([P B J K,N M Q R,N Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B Q K,k B R F,k A K A,k B J J,k B K L,k B O J,k A A F,k B F L,k D R T,k A A O,k A J T,k A O Q,k A O S,k B L E,k B T O,k B T S,k B T T,k A M M,k A L E,k E G D,k B F B,k B K G,k D T G,k D T O,k D T I,k D D F,k D T M,k A F J,k B F D,k E L S,k D O T,k B S G,k E B G,k D F G,k A L A,k E I L,k A S L,k A K T,k D A L,k E L T,k E I M,k E L B,k B G M,k B M Q,k D A I,k D M G,k A S I]), ([P M O S,N B J K,N K Q S,N M Q R,N Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B Q K,k B R F,k E L B,k A K A,k A T S,k B J J,k A A F,k D G G,k B F L,k D R T,k A O O,k A A O,k A J T,k A O Q,k B L E,k B R T,k B T O,k B T S,k B T T,k D F R,k A M M,k B F B,k D T G,k D T O,k B F T,k D T M,k B F D,k E L S,k A I D,k E B G,k D A G,k B L B,k E I L,k E I M,k B M Q,k B D K,k D O O,k D G B,k A D D,k A R K]),
  ([N M Q R,N Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k B Q K,k B R F,k E M A,k A K A,k B J J,k B O J,k A A F,k B F L,k D R T,k A A O,k D G G,k A J T,k A O Q,k A O S,k A B A,k B R T,k B T M,k B T O,k B T S,k B T T,k D A B,k D F R,k B B B,k A I K,k A M M,k A L E,k B F B,k D T G,k D M K,k D M R,k B E S,k D T I,k D G A,k D T M,k E E F,k E E M,k E L S,k E M B,k E A S,k E B G,k B L J,k B M I,k B R D,k B I F,k B L B,k D T Q,k D F S,k D K J,k B A I,k A R K,k D G B,k B D Q,k B D R,k E J K,k D R E]), ([P L O Q,N B J K,P M Q R,N M O S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K A,k A T R,k B J J,k A A F,k D G G,k B F L,k D R T,k A A L,k A A O,k A J T,k D E T,k A Q E,k B M I,k A O F,k A B A,k B R T,k B T M,k B T O,k B T S,k B T T,k D A B,k D F R,k A I K,k A Q M,k B Q T,k A Q D,k B F B,k B E S,k A Q R,k B B E,k E B E,k E B G,k E A S,k D M L,k D M S,k B Q A,k D O G,k E E F,k D A T,k E E M,k D T R,k D F S,k B L B,k D K K,k B A I,k A R K,k D L O,k D G B,k B L Q,k B D R,k A L K,k D R E]),
  ([P G I Q,N F O Q,P A B J,P O Q R,P E G I],[k A A B,k A A G,k A A J,k A A K,k A A Q,k D O E,k B F L,k A A O,k B T R,k D I T,k D T B,k B S L]), ([N K Q S,P G I K,N B J K,P R S T,P Q S T,N M O S],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k A S G,k A F L,k A A F,k B F L,k D R T,k A O O,k A A L,k A A O,k E M D,k B M I,k D E A,k A B A,k B R T,k B T R,k B T S,k B T T,k D A A,k D A B,k D F R,k A O F,k E M E,k B Q A,k D T F,k E D D,k B F S,k B F T,k E A S,k B R J,k B I Q,k A K T,k D A T,k E A G,k A G S,k B I F,k D F T,k D A F,k D F S,k B B A,k B G D,k B A I,k E B S,k B Q T,k E F B,k E M F,k B D R,k B M A,k D G B,k A R K,k D K K,k E B O,k B R B,k B S M,k E F D,k D I T,k D Q M])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P E G L,N F K Q,P R S T,P Q S T,P K M O,N D E L,N E F K,P G L M],[k A A B,k A A G,k A A J,k A A K,k A A M,k B A F,k D M O,k D L Q,k A A F,k B F L,k A A L,k B M R,k B T R,k B T T,k D A B,k E A F,k E B O,k E E I,k B R B,k E K T,k D D L,k E F D,k B B F,k D I T,k D Q O]), ([P F K M,P I Q S,N D G I,P Q S T,P M Q R,P K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k A K A,k A D L,k B F L,k A A O,k A J T,k B T R,k D A B,k B B M,k E E F,k E E I,k A F T,k E J G,k A G J,k D S O,k B D L]),
  ([P I Q S,N D G I,N I K O,P M Q R,N B J K,P Q S T,N M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B D G,k E J F,k E M E,k B D E,k A A F,k B F L,k D R T,k A A L,k A A O,k A F L,k B R J,k D E A,k B T T,k D A B,k D F R,k B Q A,k E D Q,k E D R,k E M J,k A E O,k B G D,k E B S,k B Q T,k E J R,k B D M,k D S F,k E A M,k D E Q,k E J J,k B F Q,k B I E,k E E K,k D F S,k E G S,k B A I,k B D L,k D L O]), ([P G I K,N B J K,P Q S T,N M O S,P R S T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k E M G,k A S G,k A F L,k A A F,k D G G,k B F L,k D R T,k A A L,k A A O,k E M D,k A F K,k B M I,k D E A,k A B A,k B R T,k B T Q,k B T R,k B T T,k D A B,k D F R,k E M E,k B Q A,k D G A,k D S M,k E A Q,k E E M,k B R J,k E M I,k A D D,k A R K,k D G B,k E M K,k A L T,k B D R,k B B S,k B D S,k D M M,k D S T,k D T B,k E A O,k B A I,k B S K,k B S L,k A L K,k D F S,k D I M,k A G K,k A J E,k B I D,k B I K,k A F M,k D S A,k D J B,k E B B,k D E L,k B E B]),
  ([P K O Q,P F I Q,N G I K,P M Q R,P Q S T,P B D G,N B J K,P I M O,P J M O,P O Q S],[k A A A,k A A B,k A A J,k A A K,k A A Q,k D E Q,k E K S,k A K A,k B J J,k B F L,k A A O,k A M A,k D S I,k A J T,k B T O,k D A B,k D I E,k A G I,k B F B,k E E S,k E E A,k B E B,k E F L]), ([P F I Q,N G I K,P Q S T,P R S T,P B D G,N B J K,P I M O,P J M O,P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k A K A,k A S G,k B J J,k A A F,k B F L,k A R E,k A A L,k A A O,k E M D,k A J T,k B T O,k B T R,k B T T,k D A B,k A O F,k E M M,k B G G,k B F B,k D S O,k E F B,k B K S,k E B E,k E B G,k E M F,k E B F,k E D T,k B K R,k B L B,k B M A,k A O D,k E K O,k E K I,k E A E,k B R B,k B L M,k B S O,k E F D,k E B L,k D I T,k D J D,k D Q Q,k D G Q,k B B I]),
  ([P I K O,N M Q S,N F I M,P R S T,P J O R,P A B J,P K Q S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k A K A,k B J J,k A A F,k B F L,k A A L,k A A O,k E M D,k A J T,k B T O,k B T T,k D A B,k B F B,k E B F,k A O D,k E K I,k B R B,k B S O,k E F D,k D I T,k D J D,k D Q Q,k D G Q,k B B I]), ([N F I M,N G I K,P B D G,N B J K,P J M O,P O Q S,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k D E S,k E L J,k A K A,k A S G,k B J J,k B K L,k B F L,k A A O,k B J M,k E M D,k A J T,k B T O,k B T R,k D A B,k D F R,k E M O,k B F B,k B F G,k D S L,k E D Q,k A G A,k E G Q,k E J O,k B F S,k E M Q,k B K S,k D E Q,k E K S,k A M A,k E E A,k D I E,k E F L,k B E B]),
  ([N B J K,N M O S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k E M L,k A K A,k B J J,k B K L,k A A F,k D G G,k B F L,k A A L,k A A O,k E M D,k A J T,k B M I,k B R T,k B T O,k B T Q,k B T T,k D A B,k D F R,k E M E,k B F B,k B K B,k E A J,k B R J,k E B E,k A I M,k B K R,k B L J,k D R R,k E B Q,k E I E,k A E M,k D L Q,k B Q T,k A D D,k A R K,k E M O,k E M R,k A G G,k D S I,k B G E,k D E Q,k E K O,k B K S,k E D T]), ([P I K O,P M Q S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K A,k B J J,k B F L,k A A L,k A A O,k A J T,k B T O,k B T R,k B T T,k D A B,k B F B,k D S M,k E B E,k E D T,k B K R,k E K O]),
  ([N G I K,P O Q S,P F I M,P Q S T,N M O S,N I K O],[k A A K,k A Q O,k A I Q,k B K S,k A I O,k D E Q,k E K D,k D S I,k A J I,k B L I,k A I L]), ([P K O Q,N M O Q,P F I M,P M Q R,P B J K,P O Q S,P Q S T,P K M O],[k A A G,k A A K,k A O A,k D D A,k D B O,k D S I,k D S A,k B L I]),
  ([N G I M,P J K O,P R S T,P I Q R,P F I M,N I K O,P Q S T,N M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k B L J,k E M S,k B J J,k B K L,k A A F,k B F L,k A A L,k A A O,k E M D,k A B K,k B K K,k B T O,k B T R,k B T T,k D A B,k D A E,k E B K,k E B L,k E E B,k B R B,k B G O,k E K T,k D D L,k D A I,k B G B,k E A D,k E A E,k E A I,k B L Q,k B M R,k E K Q,k D M J,k B S F,k A S I,k D F G]), ([P M Q S,P F I M,P Q S T,P R S T,N M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E M T,k A Q K,k A Q M,k E M S,k B J J,k B F L,k A Q S,k A A L,k A A O,k E O A,k B T O,k B T R,k D E A,k B O T,k E O B,k B J T,k A B K,k D D K,k D T B,k B M A,k E O D,k D S A,k D S O,k D B K,k D B M,k B Q I,k E J G,k D D L,k B F K,k E A E]),
  ([P F I M,N M O S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k E M S,k E O E,k A K A,k B J J,k B F L,k A A L,k A A O,k E M D,k A J T,k B T O,k B T T,k B F B,k E B L,k E B E,k B L M,k B Q B,k D S A,k D B O]), ([P J K O,N I K O,P I M R,N E G L,P B J K,P K O R,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k B S E,k D D B,k D D D,k B K L,k A A F,k B F L,k A A O,k A K S,k B R B,k B T T,k D F G,k A K R,k A L I,k A S I,k E A M,k D A I,k B G S])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N A B J,N G J R,P Q S T,N M O S,N G I O,N G I Q,N F I M,P A D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B J J,k B K L,k A A F,k B F L,k A A O,k D F I,k B J G,k B M I,k B T O,k B T T,k D A B,k D F G,k A D T,k D K I,k D L M,k E D Q,k B D D,k A S Q,k A S I,k D A I,k B G R,k D O F,k E J R,k B R J,k B Q T,k E B S]), ([N J K O,P B J K,P Q S T,P J K R,P K Q R,N M O S,N G I Q,N F I M,P A D F,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k B J O,k A K D,k B J L,k B K O,k B O M,k B O O,k A A F,k B F L,k D S F,k A F G,k A A O,k A K B,k B T E,k B R D,k D M I,k B T O,k B T T,k D A B,k A I O,k A O M,k A E K,k B B J,k B G D,k E D S,k A J L,k B B L,k A F S,k E O I,k B S G,k B S J,k D S S,k E K S,k B Q T]),
  ([N M O S,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k E M S,k E O F,k A K A,k B J J,k B K L,k A A F,k B F L,k A A L,k A A O,k E M D,k A J T,k B M I,k B R D,k A B A,k B T O,k B T R,k B T T,k A O F,k D A Q,k B F B,k B F G,k B F I,k D L M,k D S L,k E B G,k E G L,k A L K,k E G Q,k A K K,k D D G,k E A O,k D B O,k D S B,k A S S,k E O J,k A B K,k D D L,k B R B,k A O D,k E B F,k E O G]), ([N F I M,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k E O K,k A K A,k B J J,k B K L,k A A F,k B F L,k D R T,k A A L,k A A O,k E M D,k A J T,k B L E,k B R T,k B T O,k B T S,k B T T,k D A B,k A O F,k A E L,k A T A,k B F B,k B F F,k B F G,k D T E,k E A J,k E D Q,k E B G,k E I G,k E I B,k E I J,k E J O,k E I M,k A Q L,k B E O,k B G E,k E E M,k E G F,k E I E,k B T J,k D D F,k B J I,k B R J,k A S G,k D F R,k D G G,k B S R,k B S S,k D M S,k D M T,k D J I,k D K F,k A S Q,k A D K,k A R T,k D G S,k D F K,k A A R,k D F L,k A S B,k B B I,k D J T]),
  ([N M Q S,P B D G,N B J M,N G I Q,N I M Q],[k A L O,k B L M,k A L M,k D I Q,k B D R]), ([N E G L,N D M O,N O Q S,N I M Q,N B J K,N I K R,N I M O,P K M Q,P Q S T,N B J M,N G I Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B E R,k A J B,k A A F,k D G G,k B F L,k A A O,k A J S,k B I G,k A D D,k B R T,k B T M,k A R K,k B F A,k E O M,k D E L,k D I E,k D I K,k D S A,k D S B,k A E D,k B D K,k A T K,k B E E,k D G B,k E F G,k E F M,k B R J]),
  ([N M Q S,N E F K,P M Q R,P A B J,N G M Q,N I M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B I L,k B L M,k B O K,k B F L,k D R T,k A A L,k A A O,k E G B,k B T M,k B T Q,k B T T,k B E S,k B K D,k E A Q,k B S K,k B M D,k D I M,k E B Q,k B A I,k D L O]), ([P K M Q,N B J K,N I M Q,N I M O,P Q S T,P M Q S,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A O I,k D D O,k D E F,k D E L,k E K R,k A K A,k B J J,k B K L,k A A F,k B F L,k D R T,k A A O,k A O G,k A B I,k B A A,k D I D,k D S A,k A J T,k B L E,k B R T,k B T O,k B T T,k D A B,k D F R,k A D B,k A J D,k B L I,k D S D,k B F B,k B F F,k E A J,k E E M,k E E S,k A M T,k D F B,k B F D,k E E A,k D I L,k A E Q,k D K S,k A I A,k A E R,k E O O,k D L Q,k D M A,k B D T,k B M L,k D G F,k E I D,k A R M,k B O B,k D K Q]),
  ([P E G L,N D I L,N M R T,P Q S T,N K M Q,N O Q S,N E F M,N F M O,N F M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B A G,k D M E,k D O B,k A K A,k B J J,k A A F,k B F L,k A A L,k B M L,k B M R,k A J T,k B T O,k B E G,k B T T,k B F B,k E B E,k E G I,k B F D,k E B I,k E B J,k E L A,k B E I]), ([N B J K,P Q S T,N I M Q,P M O S,N I M O,P M Q R,N G M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K A,k A S G,k B J J,k D G G,k B F L,k D R T,k A A L,k A A O,k A J T,k B R T,k B T M,k B T O,k B T T,k D A A,k D A B,k D F R,k A I K,k B F B,k E O Q,k B E S,k E B E,k E E S,k E O R,k E A Q,k B F O,k B I O,k B K R,k B I D,k A G T,k E D L,k E E J,k D F T,k D F S,k A G S,k B M B,k B A I,k D A F,k A I F,k E L E,k D O A,k D M D,k B L R,k D O D,k A D J,k A D I,k A R R,k D G J,k E O S,k A D D,k A R K,k D G B,k B D K,k B D R,k D R D,k E J I]),
  ([N E G I,N M R T,P Q S T,N I M Q,N G I Q],[k A A B,k A A G,k A A J,k A A K,k A A Q,k B G O,k B G T,k B F L,k A A O,k E J I,k B T T,k E A L]), ([N K M Q,P Q S T,N I M Q,P B J K,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B O L,k A K A,k B J J,k B K L,k A A F,k A T D,k B F L,k D R T,k A A L,k A A O,k A B J,k D B L,k A J T,k B L E,k A M G,k B S D,k D B S,k B T O,k B T Q,k B T T,k A M F,k A A S,k D F G,k B F B,k D S E,k A F I,k E B E,k B O T,k B Q B,k E L E,k D D J,k A M K,k D S T,k D S J,k E Q A,k B L R,k D A I,k D O K,k D T A,k A S I,k A S M,k A S F,k D L T,k D O J,k D A K,k B M L,k B M R,k E G G,k B F D,k D B G,k D B I,k E L A,k B I R]),
  ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k E O K,k E O L,k B J J,k B K L,k A A F,k B F L,k D R T,k A A O,k E M D,k A F M,k B L E,k B T O,k B T T,k D A A,k E B B,k E B L,k E D G,k E D J,k E O T,k E Q B,k D B O,k B J Q,k B J S,k D S A,k D S D,k A I T,k B G M,k B L I,k B L M,k B F D,k D A I,k D F B,k A O G,k E K R,k B L R,k D D F,k D S R,k E G E,k B M L,k B R J,k D L T,k E G M,k A S I,k B S J,k D F G]), ([P E G I,P L O Q,N F K M,N I M Q,N E G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B K L,k B F L,k A A L,k A A O,k D A I,k A S I,k B A L,k D F G,k E F G,k D L O,k D S A,k D F R,k B S D]),
  ([P L O Q,N E G L,P R S T,N I M Q,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K J,k A K A,k B F L,k D R T,k B Q J,k A A L,k A A O,k B Q D,k A J T,k B T M,k B T T,k A I K,k E B Q,k B E S,k E Q E,k E A S,k B A I,k B G K,k B G O,k D S A,k E A L,k D B O,k D E M,k D F S,k D G G,k E J B,k D O G,k B B E]), ([N E G I,N E I L,P R S T,P O Q R,P O Q S,P K M Q,N I M Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K J,k B G O,k B F L,k D R T,k B Q J,k A A L,k A A O,k B G I,k A F Q,k D S A,k B A I,k D R R,k B R T,k B T R,k B T T,k A M E,k D B O,k D E M,k E J T,k D S O,k E A L,k E B Q,k A M D,k A S G,k D F R,k D F S,k D G E,k D G G,k B E K,k B I S,k B S K,k B F M,k A F B,k A D G,k D I O,k A M B,k D E I,k A R Q,k A S L,k B I J,k D I A,k D F E,k E B A,k B Q I,k B T L,k D E R,k D F M,k B F R])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P J K M,N E F K,P A D E,N I M Q,P B D G,P E G M,P R S T,N G I M,P O Q R,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A T Q,k B D L,k B L L,k B L M,k A K J,k B J J,k A A F,k B F L,k A A L,k A A O,k A B E,k D B O,k E J T,k E K B,k A K L,k D E M,k B S T,k B T A,k B T B,k D F G,k D G B,k B L Q,k B F G,k E B Q,k B S S,k B K Q,k A B R,k D J Q,k D K B,k A M B,k D E I,k D I T,k B E J,k E B K,k B R B,k B T L,k D E R,k E F D,k B F R,k D Q J,k D Q L,k B E D,k B A T,k D G T,k D F F,k D F M]), ([N M O Q,N D G M,P E G M,P F I M,P R S T,N G I M,N G I K,P O Q R,N E F K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B E A,k A F O,k A K A,k B J J,k B K L,k A A F,k B F L,k A A L,k A A O,k D M B,k D R G,k A J T,k A O S,k B T O,k B T R,k B T T,k D A B,k B R B,k B D F,k B R E,k B F B,k E B R,k E F D,k D R I,k B K S,k A S T,k E D T,k D F J,k E K Q,k B E D,k D Q J,k E A A,k D I T,k B S M]),
  ([N B J K,P O Q R,P R S T,P O Q S,P B D G,P A D E,N I M Q,P K M Q,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K A,k B J J,k B K L,k B F L,k B Q J,k A A O,k A J T,k B T D,k B S T,k B T A,k B T B,k D F R,k B F B,k B F G,k E B Q,k A F M,k B F M,k D L O,k E B B,k B D L,k B A Q,k D G B,k E Q I,k D I E,k D I I,k E Q J,k A J S,k A Q G,k E K G,k A E E,k D F D,k D E B,k E E O,k B E F,k E F M,k D Q B,k A T I]), ([P M O Q,P O Q R,P B J K,P R S T,N G I M,P K M O,P O Q S,P F I M,P M Q R],[k A A A,k A A B,k A A J,k A A K,k A A Q,k A Q J,k E K G,k D E D,k B J J,k A A O,k D F D,k D D G,k A J A,k B T O,k E G M,k B L T,k B F J,k D T S]),
  ([N E G L,P K M Q,P R S T,N I M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E Q F,k B J J,k B K L,k A A F,k B F L,k D R T,k B Q J,k A A L,k A A O,k B R J,k B R L,k A E T,k B R T,k B T O,k B T R,k B T T,k E Q G,k B F G,k D A I,k A D E,k A S I,k A D D,k D F G,k A R K,k E Q K,k B S B,k B J Q,k D S A,k E Q L,k B L I,k D S I,k E B K,k A B K,k B S F,k B R B,k E K Q,k B S M,k B L Q,k E A D]), ([P G L M,P K M Q,P M Q R,P F G L,P E G L],[k A A B,k A A J,k A A K,k A A Q,k B F L,k D S B,k A A O,k D B O,k B T T,k D F R,k E B Q,k D L Q]),
  ([P B J K,P K M Q,P R S T,N I M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k A K J,k E Q M,k B J J,k B K L,k A A F,k B F L,k D R T,k B Q J,k A A O,k A F A,k B L E,k D B O,k B T O,k D A I,k D R A,k B J Q,k D S A,k D S D,k A J D,k A E J,k B F E,k A J B,k A E G,k A E I,k D S B,k A J Q,k B M F,k B M R,k B M S,k E G J,k E I I,k A B M,k D D G,k B S S,k E I R,k E K G,k D F G,k B O E,k A S J,k A S L,k D O I,k D A J]), ([N J K M,P L O R,P R S T,P M O Q,P K M O,N I M Q,P D G O,N B J K,P B D I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k A L G,k D I F,k B J K,k B K M,k D G J,k A A F,k D G G,k B F L,k D S A,k A A O,k D L E,k B E G,k B B B,k B G M,k B T O,k D A B,k D F R,k B O B,k B O E,k D S D,k D I J,k D R A,k E K G,k B F D,k E E O,k E I D,k D Q E,k A T J]),
  ([P K M Q,N I M Q,P R S T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q M,k E Q Q,k A A F,k B F L,k D R T,k B Q J,k A A L,k A A O,k A S G,k D G G,k A F A,k B L E,k B R T,k B T T,k D F R,k E B Q,k B F M,k D L O,k D L Q,k D L R,k A J O,k B D T,k B M F,k B M G,k B M I,k A D G,k D G I,k D F D,k A R Q,k A R M,k B M O,k E Q R,k D E I,k D E M,k E K A,k B O B,k B L Q,k B S S,k D L E,k D J Q]), ([N O Q R,N B J K,P K Q S,N K M Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K A,k A S G,k B J J,k D G G,k A G M,k B F L,k D R T,k B O B,k B Q S,k B R J,k A A L,k A A O,k A J T,k A G L,k A M R,k A B A,k A D A,k B R T,k B T O,k B T T,k D F R,k A E A,k B F B,k B F M,k A R S,k E B E,k D A S,k B K Q,k E G I,k B D I,k D G B,k A R M,k D K R,k D L F,k E D A,k D J R,k B S S]),
  ([P G O Q,N G I Q,N K M Q,N Q S T,N K R S,P O Q R,N B J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A J F,k A K A,k B J J,k B K L,k B F L,k D R T,k A A L,k A A O,k A J T,k A B A,k B R T,k B T O,k B T T,k D A Q,k B F B,k E B D,k E B E,k A D Q,k B K R,k A D O,k E A K,k A R M,k E J A,k D G B,k B R L,k B D I,k E G I]), ([P M O Q,N B J K,N K M Q,P O Q R,P R S T,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A O B,k B A B,k E Q D,k A K A,k A T R,k B J J,k D G G,k B F L,k D R T,k A A L,k A A O,k B Q R,k A J T,k D E M,k B R T,k B T M,k B T O,k B T T,k D A B,k D F R,k A Q K,k A I K,k B F B,k E B S,k B F M,k A Q Q,k B E S,k E B E,k A G T,k E A Q,k B I M,k B K Q,k A G S,k E E O,k B I B,k D F T,k E A K,k D A F,k D F S,k B A I,k D M D,k B L T,k A L S,k D R E,k E R A,k B O E,k E J A,k E K F,k B D M,k B L F,k D G B,k D M F,k A R K,k B A S,k A D D,k E I R,k D M E,k B M S,k A J R]),
  ([N B J K,N I M Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E Q S,k A K A,k A S G,k B J J,k A A F,k A G M,k B F L,k D R T,k B Q J,k A A L,k A A O,k A J T,k A G L,k A O E,k A B A,k B R T,k B T M,k B T O,k B T R,k B T T,k D A B,k D F R,k A I K,k B F B,k B F O,k B E S,k E B E,k E B G,k A G T,k D A S,k E A F,k E A Q,k B I O,k B K R,k B Q F,k A G B,k A G R,k A I D,k B I D,k D F T,k D S M,k E Q T,k E E G,k E E Q,k D F S,k E R B,k B L G,k B A I,k A O A,k B M B,k B D A,k E B O,k B R B,k B S M,k D E G,k E F D,k D I T,k D J E,k A I G,k D Q I,k D Q K,k D O E,k B D S,k B A S,k B M A,k D F Q,k E G R,k D Q M,k A R K,k B M R,k D K O]), ([N B E G,P O Q R,P R S T,P B J K,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k B O L,k A K A,k B J J,k B K L,k B O I,k B O K,k A A F,k B F L,k D R T,k A A L,k A A O,k A B J,k A J T,k A T E,k A M G,k B S D,k D R Q,k B T O,k B T Q,k B T R,k B T T,k D A I,k D D G,k D F G,k A F F,k B F B,k A M Q,k A S I,k A S J,k A F E,k E B E,k B L G,k D R J,k A S O,k B K R,k B O E,k D A O,k D R B,k E K F,k D O L,k B L F,k B M S,k E I R,k B F E,k D S G,k D S K,k E A B,k A B K,k D D I,k D D L,k B J B,k B R B,k D B K]),
  ([N J O R,N A D E,N I R S,P I L R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B J J,k B K L,k B F L,k A A O,k B T O,k B T R,k B T S,k D S L,k D T T,k E A B,k B K G,k B I A,k A E J,k B F E,k A M L,k D A I,k E G O,k A S I,k B M R,k A E G,k D T D]), ([P G I O,P O Q R,P B J K,P J O R,P R S T,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A B J,k A K A,k B J J,k A A F,k B F L,k D S F,k A A L,k A A O,k A J T,k A B K,k B T O,k B T Q,k B T T,k D D L,k B F B,k D S J,k B R B,k E B E,k D D I,k D B K,k B O T])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N M O Q,P J O R,P R S T,P J K M,P B J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A B J,k A K A,k B J J,k A A F,k B F L,k A A L,k A A O,k A J T,k B T O,k B T Q,k B T T,k B F B,k B K A,k E B E,k A B O,k B O T,k D D L,k D B K,k B R B]), ([N E G I,N G I O,N K R S,N K M Q,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B G R,k A K A,k A E F,k B F L,k D R T,k A A L,k A A O,k A J T,k B G K,k B T T,k B F B,k B G G,k E B E,k E A K,k E G I,k E J A,k B R L]),
  ([P O Q R,N O R S,N K M Q,P B J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R E,k B O L,k A K A,k B J J,k B K L,k B O I,k A A F,k B F L,k D R T,k A A L,k A A O,k A B J,k A J T,k B R B,k A M G,k B S D,k D R Q,k B T O,k B T Q,k B T R,k B T T,k D B K,k D D G,k D F G,k A F F,k B F B,k B K F,k A F E,k E B E,k E R G,k E R I,k A S O,k B K Q,k E R J,k D D I,k D A O,k E A K,k D A I,k A S I,k A S J,k D O L,k D B E,k B M S,k B O E,k E I R,k E K F,k B F E,k B L F,k D S K]), ([N I M Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E Q S,k E R D,k A K A,k B J J,k B K L,k B O K,k A A F,k B B T,k B F L,k D R T,k B Q J,k A A L,k A A O,k B J R,k A J T,k B O R,k A B T,k B T O,k B T S,k B T T,k D A A,k A M G,k B S D,k D B S,k D A M,k B F B,k D D G,k D F G,k A F E,k E B E,k A M Q,k A S O,k B K R,k B L G,k D A O,k E D D,k A L B,k E R F,k E R I,k A Q G,k E L F,k E R K,k B O B,k B Q M,k D O M,k D T I,k A S J,k E R J,k D A I]),
  ([N K M Q,P I M Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k A K K,k A K A,k B J J,k B F L,k A A L,k A A O,k A K M,k A J T,k B T O,k B T T,k B F B,k E B E]), ([P J K M,N O S T,P I M Q,N K R S,N Q S T,P M O R,P B J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E R M,k D B K,k A K A,k B J J,k B K L,k A A F,k B F L,k D R T,k A A O,k B S B,k D B O,k D B Q,k A M S,k A J T,k B L E,k B T O,k B T S,k B T T,k D F G,k B R E,k A R D,k B F B,k B K G,k D T G,k D T L,k D T M,k A F J,k B K Q,k A K I,k E A K,k B G M,k E I O,k D A I,k B M K,k A S I,k D O R]),
  ([N D E G,P I L O,N K R S,P D E I,N O S T,P G O Q,N I K Q,P L O Q,N A D E],[k A A A,k A A J,k A A M,k A A Q,k A S I,k A S J,k A K E,k D O I,k B O S,k D A J,k A F J,k E I Q,k D O S,k B M Q]), ([N O Q R,N K R S,P B J K,P I M Q,N Q S T,P M O R,N Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A R F,k B O D,k B R K,k B O Q,k A K A,k B J J,k B K L,k A A F,k B F L,k D R T,k A A O,k A R G,k A F G,k A J T,k B L E,k B T O,k B T S,k B T T,k B R D,k E R O,k B F B,k D T G,k B I T,k D L S,k D S D,k E K E,k B F D,k E B G,k E G E,k B S G,k D F G,k A S L,k E R Q,k D A I,k B G G,k B G M,k E A K,k E I S]),
  ([N K R S,P M O R,P B J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k B O Q,k A K A,k B J J,k B K L,k A A F,k B F L,k D R T,k A A O,k A R I,k A B M,k A J T,k B L E,k B T O,k B T T,k E R R,k E A J,k A Q I,k E B L,k E I B,k B F F,k B R G,k E I E,k E I K,k E I T,k B M F,k B S S,k E A K,k D L M,k D F G,k B G G,k A S I,k D A I]), ([P M O R,P B J K,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k E R S,k B J J,k A A O,k A R I,k D D G,k B T O,k E K K,k E G K,k A M J,k B F F,k D S Q]),
  ([P B J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k E R T,k B K L,k A A F,k B F L,k A A O,k A R I,k A Q B,k B R B,k B T R,k A Q A,k E L G,k D S L,k A Q F,k A O Q,k B R E,k B R G,k E G L,k E G Q,k E I F,k D D G,k D D L,k A O L,k A B K,k A M I]), ([N M O R,P F K R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k E S A,k A K A,k B J J,k B K L,k A A F,k B F L,k A A L,k A A O,k A R I,k A S G,k A J T,k A Q B,k B M G,k B R B,k A G S,k A B A,k B R T,k B T O,k B T R,k B T T,k D A B,k A Q A,k E L G,k B F B,k D S L,k E D Q,k E E T,k E F D,k A Q F,k D G A,k E J S,k A I B,k A O Q,k B R E,k E B L,k E G Q,k E G S,k D K J,k B S M,k D S M,k A R K,k D I T,k D J D,k B D F,k B G G,k D G R,k D J A,k D A I,k B E D,k E F Q,k D Q J,k B A Q]),
  ([P O Q R,N K R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k E Q D,k E R L,k E S A,k A K A,k B J J,k B K L,k A A F,k B F L,k A A O,k A S G,k D G G,k A J T,k A B A,k B R T,k B T O,k B T T,k D A B,k D F R,k B B B,k B F B,k E A J,k B F T,k D G A,k A G B,k E S B,k E E G,k A Q I,k D R S,k E B L,k B R G,k B B Q,k E I K,k E I T,k E I E,k B S S,k E A K,k B M F,k D K A,k B D F,k D K J,k A B F,k A R K,k D G R,k D J M,k B E A,k E G A,k E B A,k A T L]), ([P M Q R,N K R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k E S A,k E S D,k A K A,k B J J,k B K L,k A A F,k B F L,k D R T,k A A L,k A A O,k A R I,k D R M,k A S G,k D G G,k B O B,k B R J,k A J T,k B L E,k A O F,k B R T,k B T O,k B T T,k A R F,k A F D,k B F B,k E A J,k E B L,k A R G,k A D G,k E B G,k A G F,k B F F,k B R D,k A R Q,k E I J,k E I S,k B S S,k E A K,k D J O,k D K A,k B G G,k E F F,k D L D,k D A I,k A R M,k B A L,k D G F,k D L M,k B D T]),
  ([N G I K,P G M Q,N I K Q,N B J K,N B J R,N K R S,P L M Q],[k A A B,k A A G,k A A J,k A A K,k A A Q,k B L D,k E F E,k A A F,k D G G,k B F L,k D R T,k A A O,k B D T,k B L E,k A D A,k B R T,k B T S,k D G I,k D T O,k A R L,k A D R,k D L B,k A R Q,k D J O]), ([N K R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k E S A,k E S D,k E S E,k A K A,k B J J,k A A F,k B F L,k D R T,k A A O,k A R I,k A S G,k D G G,k B Q S,k B O A,k B R E,k A J T,k B L E,k A B A,k B R T,k B T O,k B T S,k B T T,k D F R,k A R B,k A R F,k B B B,k B F B,k D T G,k B F T,k A R D,k A R G,k D M R,k D T M,k B R D,k E L S,k E M B,k A I D,k E B G,k E D A,k B S S,k D J L,k D K D,k E S F,k E A K,k E I O,k E I S,k B M K,k B D K,k D L G,k D F Q,k A R K])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P L O Q,P M O R,N B F G,N E G M,N A J K,P D L M,N F I M,N D E L,N D G I,N G I Q,N F K Q,N E F K],[k A A A,k A A B,k A A G,k A A J,k A A K,k D K T,k D L A,k B A F,k D M S,k A K A,k A D L,k A G O,k A O R,k A A D,k A S Q,k A J T,k A R T,k B B M,k D G O,k D G S,k D T K,k D F K,k B A O,k D F E]), ([P M O R,N B F G,N D G M,N E G M,N A J K,P D L M,N F I M,N D E L,N D G I,N G I Q,N F K Q,N E F K,N F K R],[k A A A,k A A G,k A A J,k A A K,k A A M,k E S I,k D Q F,k B D E,k A D L,k A G Q,k B R J,k E B T,k B B Q,k E I E,k B B G,k B E A,k D G M,k E B A]),
  ([P G I K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k E S A,k E S G,k A I I,k A F L,k A A F,k A G M,k B F L,k A A O,k A R I,k D G E,k D G G,k A F K,k A G L,k A B A,k B R T,k B T R,k B T T,k D A B,k D F R,k E K K,k A D A,k B B B,k D G A,k D S M,k E D Q,k E E O,k A E A,k A I E,k D Q D,k A R S,k D M R,k D B D,k B R E,k B R G,k A L L,k D L L,k E B L,k E G L,k E G S,k E J D,k E J Q,k B T K,k E A O,k B E Q,k B M J,k D K J,k A R K,k D G B,k A E B,k B E D,k D Q A,k E S J,k B R B,k D E R,k E J S,k D S F,k B D O]), ([P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k E S A,k E S G,k E S K,k A K A,k B J J,k B K L,k A A F,k A G M,k B F L,k A A O,k A R I,k E R M,k A S G,k D G G,k A J T,k A G L,k A B A,k B R T,k B T O,k B T R,k B T S,k B T T,k D A B,k D F R,k E K K,k A D A,k B B B,k B G G,k B F B,k D S L,k E A J,k E D Q,k E E O,k A T B,k A E A,k D A I,k D E B,k D G A,k D T L,k E B G,k A I E,k D Q D,k A R S,k B K Q,k A I R,k D M R,k D B D,k B M A,k B R E,k B R G,k A L J,k D L L,k D Q G,k E B L,k E F L,k E G L,k E G Q,k E I K,k E J Q,k A D S,k B B Q,k B A Q,k B T K,k B S S,k B M J,k A K G,k D Q A,k A B R,k D K J,k D L M,k B E D,k A R K,k A S I,k B A L,k D G R,k D I E,k D J B,k E F F,k D F K,k D J D,k A M A,k B R J,k A A R,k B K T,k D E I,k A S D,k D E R,k B D B,k B M T,k D J S,k D K E,k B B G,k D F L]),
  ([N G I K,P O Q T,P L O R,P G L O,N I K O],[k A A A,k A A B,k A A J,k A A K,k A A Q,k E S L,k E F I,k B K S,k A K A,k B J J,k B F L,k A A O,k E K M,k A J T,k B T O,k D A A,k B F B,k E D I]), ([N B J K,N E F K,N F K M,P D L M,P O Q T,P L O R,N G I O,N F G L,N L O Q,P G I K,P B D G],[k A A B,k A A G,k A A J,k A A K,k E S L,k B A E,k D G B,k D G E,k D G G,k B F L,k A A D,k B D M,k A S E,k B B D,k B T T,k D A A,k E J L,k D Q E,k E A K,k E D E,k B Q G,k D L I,k B S A,k A R T,k D I B]),
  ([P B J K,P O Q T,P L O R,N G I O,N E G L,N F G L,P E L M,P K M Q,P K R S,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k B S I,k B K L,k A T D,k B F L,k D J K,k A A O,k B R R,k A A S,k A B D,k D F G,k D B O,k A S E,k D B B,k A S I,k D K M,k D A I,k A S Q,k B G R,k D Q R,k E J L,k D B F]), ([N F I M,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k A K A,k B J J,k B K L,k A A F,k B F L,k D R T,k A A L,k A A O,k B J A,k B R S,k A J T,k B L E,k A O D,k A B A,k B R T,k B T O,k B T T,k D A A,k D D T,k A G F,k B F B,k B F F,k B F G,k B F I,k E D B,k A E J,k B F D,k A F T,k E B F,k E G K,k E I E,k E R M,k A L I,k E J E,k E I D,k B E L,k B J E,k B M F,k B R A,k E A M,k B R M,k B G A,k D L M,k D B A,k B I I,k E A T,k E S M,k A D M,k E A K,k A R K,k B Q G,k E S Q,k D F R,k E S O]),
  ([N D G I,P L O R,N B J K,N G K R,N I M Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k B D L,k B F L,k D R T,k A A L,k A A O,k B R S,k D S A,k B D J,k B T T,k D A A,k D F R,k A L D,k E A L,k E A M,k B Q L,k B D M,k E D M,k A L F,k B F M,k D E I]), ([N F K M,P B D I,N B J K,P D G Q,P F I M,P O Q T,N I M O,P E G I],[k A A B,k A A J,k A A K,k A A M,k A A Q,k E S L,k B F L,k A A O,k B O F,k B R S,k D A A,k D F R,k B F M,k D L O,k B L I,k D E I,k E L D,k D I F,k E D K,k D L K]),
  ([P I L O,P D G Q,N B J K,P O Q T,P F I M,N I M O,P E G I,P L O R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k E S L,k D D R,k E G T,k A K A,k B K L,k D G G,k B F L,k A A L,k D R L,k A A O,k A I J,k D A I,k A D G,k B R T,k B T T,k D A A,k A J G,k A R Q,k B A K,k E S T,k D R F,k E B O,k E D M,k B M B,k E L D]), ([P L O R,P O Q T,N B J K,P F I M,N I M O,P G I K,N G K R],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k A T R,k A F L,k A A F,k B F L,k D R T,k A A L,k A A O,k B R R,k E F T,k A F K,k B L E,k A B A,k B R T,k B T T,k D A A,k D F R,k D G A,k E B L,k E S S,k D G B,k A B B,k A R O,k A T E,k A T G,k E T A,k A E S,k B B O,k D F T,k E B I,k B A R,k B R I,k D L R,k E D M]),
  ([N L O R,P G I K,N B J K,P M O R],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k A O T,k E S R,k A A F,k D G G,k B F L,k D R T,k A A L,k A A O,k B O F,k B R M,k B R I,k B L E,k B R T,k D A A,k D F R,k D E E,k E D K,k E D M,k B F M,k D L R,k D E J,k A D G,k D S A,k A R Q,k B D K,k D I F,k D G B,k D L K,k A R O]), ([P G I K,N B J K,N G K R,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E S R,k E T D,k A I I,k A T R,k A T T,k A A F,k D G G,k B F L,k D R T,k A A L,k A A O,k B J A,k B R R,k B R S,k E F T,k A M O,k B L E,k B R T,k B T T,k D A A,k D F R,k D D T,k A J K,k E B K,k E B L,k E T B,k E S S,k B M E,k D G B,k E B R,k A B B,k A R K,k A T G,k A D D,k A E S,k D M A,k D F T,k B M M,k E I D,k B A R,k D L R,k D R K,k E D M,k B R I]),
  ([N B J K,N I K R,P M O R,N G K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E S R,k E T E,k A K F,k B K L,k A A F,k D G G,k B F L,k D R T,k A A L,k A A O,k B R O,k B R R,k B R S,k B G J,k E F K,k B L E,k A J J,k A K Q,k B R T,k B T M,k B T T,k D F R,k E F J,k D A I,k A I L,k B K Q,k B K R,k E B K,k B E T,k B A M,k E B O,k B L I,k E Q O,k D L R,k D E I,k A J M,k B D T,k A D G,k D I L,k D S D,k D G I,k A R Q,k A T M,k A R O,k E I D,k E S T,k B M M]), ([N M R S,P O Q T,N I M O],[k A A B,k A A G,k A A J,k A A K,k A A Q,k E S L,k B F L,k A A O,k B Q L,k E L D,k B T T,k B L I,k E A L])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P O Q T,P B J K,N I M O,P F I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E T G,k B J J,k B K L,k A A F,k B F L,k D R T,k A A L,k A A O,k B O F,k B R O,k B R S,k B L E,k A O K,k D B R,k B T O,k D A A,k A G E,k A O J,k B J Q,k D S A,k D S D,k E D K,k D A E,k B G M,k B L I,k B F E,k A E I,k D A I,k D D M,k E G J,k B S I,k D F G,k A S K,k A S L,k D Q T,k D I R]), ([P M R S,N A D E,P D E I,N D J K,P B J K,P F I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k B K L,k B F L,k A A L,k A A O,k B O F,k B R R,k D B R,k B T T,k D A A,k D K L,k D S A,k E B L,k E D K,k B G O,k D Q T,k D A I,k A S K]),
  ([P K R S,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E S R,k A K A,k B J J,k B K L,k A A F,k A T D,k B F L,k D R T,k A A L,k A A O,k B J A,k B R S,k A J T,k B L E,k A O D,k A B A,k B T M,k B T O,k B T T,k D A A,k D F O,k D D T,k A I K,k B F B,k E B K,k B E S,k E D I,k E A R,k E D F,k E T F,k E T I,k B M E,k D B T,k D S F,k B L S,k D R O,k E B M,k E G M,k B S I,k D B B,k A A S,k D F G,k A S F,k A S M,k E T J,k B Q L,k B R I,k D A R,k E A L,k D B G,k B G M,k B B O,k D A I,k E I D,k A S I,k B M M,k D L T]), ([P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E S R,k E T K,k A K A,k B J J,k B F L,k A A L,k A A O,k B Q G,k A J T,k B T O,k B T T,k A K O,k B F B,k E A K,k E B K,k E A L,k E B E,k B L K,k B K Q,k E K L]),
  ([P G I M],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E T L,k A A F,k B F L,k D R T,k D S A,k A A L,k A A O,k B R O,k A Q B,k B T R,k D A A,k B R I,k D S O,k D B R,k E D M,k E I A,k D F R,k B G L,k D L O]), ([P E G I,N B J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E T L,k E T M,k A K A,k B J J,k B K L,k A A F,k D G G,k B F L,k A A L,k A A O,k B Q O,k B R O,k B R Q,k A J T,k D A I,k A Q B,k B E M,k B M G,k B R T,k B T O,k B T R,k D A A,k D F R,k D R E,k B R I,k B F B,k A O K,k E D M,k A O J,k D L Q,k E D I,k A D D,k B A M,k A R K,k A I S,k E F J,k E F O,k E F S,k D G B,k D G D,k D S M,k A L R,k E G R,k A L Q,k E D O,k E D E,k D M B,k D L J,k D G L,k A S A]),
  ([N B J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E T L,k E T M,k E T O,k A K A,k A A F,k D G G,k B F L,k A A O,k B R O,k B R R,k A E F,k A T F,k B A J,k B G O,k B G Q,k A J T,k A Q B,k B E M,k B R T,k B T T,k D A A,k A B B,k E R M,k B F B,k B G G,k B R I,k E B L,k D G B,k D G E,k A L Q,k E D E,k D L J,k D Q S,k A S A,k A S R,k D G S,k D I G,k D F E,k B T I,k D F K]), ([],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E T L,k E T M,k E T Q,k A K A,k B K L,k A A F,k A T D,k B F L,k D R T,k A A L,k A A O,k B R O,k A J T,k A Q B,k B J F,k B K J,k B M G,k A B A,k B T M,k D A A,k A I K,k B R I,k D A E,k D A Q,k B E S,k A O K,k D B R,k A F R,k A O J,k D S B,k A E G,k A S S,k B B K,k A A T,k E F O,k E F R,k A L R,k B S I,k B T F,k A L Q,k D F G,k D K M,k E D E,k A S I,k A S R,k D A I,k D Q S])
]

private def rupSteps : StepTree := .node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have he8 : EvalCl fn [P F J K] := ⟨P F J K, List.Mem.head _, p8⟩
  have he9 : EvalCl fn [N Q R S,N K M R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 8 10 13 <;> first | rfl | exact absurd ⟨N K M R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [P Q R S] := ⟨P Q R S, List.Mem.head _, p10⟩
  have he11 : EvalCl fn [N E J R,N D E F] := by by_contra hne; exact p11 ⟨(by cases hv : fn 3 7 13 <;> first | rfl | exact absurd ⟨N E J R, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨N D E F, by simp, hv⟩ hne)⟩
  have he12 : EvalCl fn [P E J R] := ⟨P E J R, List.Mem.head _, p12⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2.main
