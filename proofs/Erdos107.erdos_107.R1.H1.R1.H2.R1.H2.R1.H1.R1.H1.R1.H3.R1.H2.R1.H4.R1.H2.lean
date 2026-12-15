import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1554 original clauses, 229
learned clauses, 8000 unit-propagation hints, max 96 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [N K O Q,N O Q R], [N K O Q], [N K O R], [N M O R,N E F G], [P M O R]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m3F A B D F, .m1F A B D G, .m1T A B D G, .m3F A B D G, .m3T A B D G, .m3F A B D K, .m1T A B E F,
  .m3T A B E F, .m1T A B F J, .m3F A B I L, .m3F A D E G, .m3F A D E L, .m1F A D F G, .m2F A D F G, .m2F A D G I,
  .m3F A D G I, .m3F A D G L, .m3F A D I L, .m1F A E F G, .m3T A E F J, .m3T A F G M, .m3T A F I J, .m3T A F J M,
  .m3F A G I K, .m3F A G I L, .m3T A J K M, .m1T B D E F, .m2T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G
]
private def sp1 : List (OrigSpec) := [
  .m1T B D E I, .m3T B D E I, .m3T B D E L, .m1F B D F G, .m1F B D F I, .m3F B D F K, .m3F B D G I, .m3F B D G K,
  .m3F B D G L, .m1T B D I J, .m3T B D I J, .m3F B D I K, .m2F B D I L, .m3F B D I L, .m1F B D I M, .m2T B D I M,
  .m3T B D I M, .m3F B D K L, .m3T B D K M, .m1F B E F G, .m1F B E G I, .m1T B E I M, .m3T B E K M, .m3T B F G M,
  .m3T B F K M, .m3T B G I J, .m3F B G I K, .m3T B G K M, .m3T B J K M, .m1F D E F G, .m2F D E F G, .m3F D E F G
]
private def sp2 : List (OrigSpec) := [
  .m1F D E F I, .m3F D E F I, .m1F D E F J, .m3F D E F J, .m1F D E F K, .m1F D E F M, .m1F D E G I, .m2F D E G I,
  .m3F D E G I, .m2F D E G K, .m2F D E G L, .m1F D E G M, .m2F D E I K, .m3F D E I K, .m1F D E I L, .m2F D E I L,
  .m3F D E I L, .m1F D F G I, .m2F D F G I, .m3F D F G I, .m3T D F G I, .m2F D F G J, .m1F D F G K, .m2T D F G K,
  .m2F D F G L, .m3T D F G M, .m1T D F I J, .m3T D F I J, .m2F D F I L, .m3F D F I L, .m1F D F I M, .m2T D F J M
]
private def sp3 : List (OrigSpec) := [
  .m3T D F J M, .m3T D F K M, .m2T D G I J, .m3T D G I J, .m1F D G I K, .m2F D G I K, .m3F D G I K, .m1F D G I L,
  .m2F D G I L, .m3F D G I L, .m3F D G I M, .m3F D G I Q, .m3F D G J K, .m2T D G J M, .m3F D G K L, .m3T D G K M,
  .m2F D G L Q, .m3F D I J K, .m2F D I K L, .m3F D I K L, .m2F D I L S, .m3F D I L S, .m2F D J K L, .m3T D J K M,
  .m3T D J L M, .m3F D L M O, .m3F D L O Q, .m1F E F G I, .m2F E F G I, .m3F E F G I, .m1F E F G J, .m3F E F G J
]
private def sp4 : List (OrigSpec) := [
  .m1F E F G K, .m2F E F G L, .m3F E F G L, .m1F E F G M, .m2T E F G M, .m3F E F G M, .m3T E F G M, .m1T E F I J,
  .m2T E F I J, .m3T E F I J, .m1F E F I M, .m3T E F I M, .m1F E F J K, .m1T E F J K, .m1F E F J M, .m2T E F J M,
  .m3T E F J M, .m3T E F J O, .m1T E F K M, .m2F E F K M, .m2T E F K M, .m3T E F K M, .m3F E F M O, .m2T E G I J,
  .m3T E G I J, .m1F E G I K, .m1F E G I L, .m2F E G I L, .m3F E G I L, .m1F E G J K, .m3F E G J K, .m2T E G J M
]
private def sp5 : List (OrigSpec) := [
  .m1F E G K L, .m3F E G K L, .m2T E G K M, .m3T E G K O, .m2F E G L Q, .m1T E I K M, .m3F E I K Q, .m2T E I L M,
  .m2F E I L Q, .m3F E I L Q, .m2F E J K L, .m3T E J K M, .m1T E J K O, .m3T E J K O, .m3T E J L M, .m3F E K M O,
  .m3T E M O Q, .m3T E M O R, .m2T F G I J, .m3T F G I J, .m2F F G I K, .m3F F G I K, .m1F F G I M, .m3T F G I M,
  .m1T F G J K, .m1F F G J M, .m1T F G J M, .m2T F G J M, .m3T F G J M, .m1F F G J O, .m1T F G J O, .m1T F G K M
]
private def sp6 : List (OrigSpec) := [
  .m2T F G K M, .m3T F G K M, .m1T F G K O, .m2T F G K O, .m3T F G K O, .m2F F G M O, .m2T F G M O, .m3F F G M O,
  .m2T F G O R, .m2F F I J K, .m1T F I J M, .m1T F I J O, .m2F F I J O, .m3F F I K L, .m3T F I K L, .m3T F I K M,
  .m2F F J K L, .m3F F J K L, .m1T F J K M, .m2T F J K M, .m3T F J K M, .m1T F J K O, .m3T F J K O, .m1T F J L M,
  .m3T F J L M, .m1T F J L O, .m3T F J L O, .m1F F J M O, .m2F F J M O, .m2T F J M O, .m3F F J M O, .m3T F J M R
]
private def sp7 : List (OrigSpec) := [
  .m2T F K L M, .m2T F K L O, .m3F F K M O, .m3T F M O Q, .m3T F M O R, .m1T G I J K, .m2F G I J K, .m1T G I J M,
  .m1T G I J O, .m3T G I J T, .m2F G I K L, .m1T G I K M, .m1T G I K O, .m2T G I K O, .m3T G I K O, .m1F G I K Q,
  .m1T G I K T, .m2T G I L M, .m2F G I L Q, .m2T G I L Q, .m3F G I L Q, .m3T G I L Q, .m2F G I L S, .m3F G I L S,
  .m2T G I M O, .m2F G I O Q, .m2T G I O Q, .m2F G I Q S, .m3F G I S T, .m2F G J K L, .m3F G J K L, .m1F G J K M
]
private def sp8 : List (OrigSpec) := [
  .m2T G J K M, .m3F G J K M, .m3T G J K M, .m1T G J K O, .m3T G J K O, .m1T G J L M, .m3T G J L M, .m1T G J L O,
  .m2T G K L M, .m1F G K L O, .m2T G K L O, .m2T G K L Q, .m2F G K L S, .m3T G K L T, .m3F G K M O, .m2F G K O Q,
  .m3F G K O Q, .m2F G K O R, .m3F G K O R, .m2F G K O T, .m3F G K Q S, .m1F G L O Q, .m3F G L O Q, .m2F G L Q S,
  .m3F G L Q S, .m2F G L S T, .m3F G L S T, .m2F G M O Q, .m3F G M O Q, .m2T G M O R, .m3T G O Q R, .m3T G O Q T
]
private def sp9 : List (OrigSpec) := [
  .m2F I J K L, .m3F I J K L, .m2F I J L O, .m1F I J M O, .m2F I J M O, .m2F I J M T, .m2F I J O R, .m1F I K M O,
  .m3F I K M O, .m2F I K M Q, .m2F I K O Q, .m3F I K O Q, .m2F I K O R, .m1F I L M O, .m3F I L M O, .m1T I L O Q,
  .m3T I L O S, .m2T I L Q R, .m3F I L Q S, .m3F I L Q T, .m2F I L S T, .m3F I L S T, .m2T I M O R, .m2T I O Q R,
  .m1F J K L O, .m1F J K L Q, .m2F J K L Q, .m3F J K L Q, .m2F J K L S, .m3F J K L S, .m2F J K L T, .m3F J K L T
]
private def sp10 : List (OrigSpec) := [
  .m1F J K M O, .m3F J K M O, .m1F J K O Q, .m2F J K O Q, .m3F J K O Q, .m2F J L M O, .m1F J M O Q, .m2F J M O Q,
  .m3F J M O Q, .m3T J M O Q, .m1F J M O R, .m2T J M O R, .m3T J M O R, .m2T K L M R, .m2T K L O Q, .m2T K L O R,
  .m1T K L Q R, .m2T K L Q R, .m2T K L Q S, .m1F K L R S, .m1F K M O Q, .m2T K M O Q, .m3T K M O Q, .m2T K M O R,
  .m3T K M O R, .m2F K O Q R, .m2F K O Q S, .m3F K O Q S, .m3F K O Q T, .m3F K O R S, .m2F K O R T, .m3F K O R T
]
private def sp11 : List (OrigSpec) := [
  .m2F K Q R S, .m2F K Q S T, .m3F K Q S T, .m1F L O Q R, .m2F L O R S, .m2F L O S T, .m2F L Q R S, .m3F L Q R S,
  .m3F L Q R T, .m1F L Q S T, .m2F L Q S T, .m2T L Q S T, .m3F L Q S T, .m3T L Q S T, .m2T L R S T, .m1T M O R S,
  .m2T M O R T, .m3T M O R T, .m2T O Q S T, .m3T O Q S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F, .k5 A B D E G,
  .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E M, .k5 A B D F J, .k5 A B D G I, .k5 A B D G J, .k5 A B D G K
]
private def sp12 : List (OrigSpec) := [
  .k5 A B D G M, .k5 A B D I J, .k5 A B D J M, .k5 A B E F J, .k5 A B E F M, .k5 A B E G J, .k5 A B E I J, .k5 A B E J M,
  .k5 A B F G J, .k5 A B F G M, .k5 A B F I J, .k5 A B F J M, .k5 A B G I J, .k5 A B J O R, .k5 A D E F M, .k5 A D E G J,
  .k5 A D E J M, .k5 A D F I J, .k5 A D F J M, .k5 A D F M Q, .k5 A D G I J, .k5 A E F I J, .k5 A E F J M, .k5 A E F K M,
  .k5 A E G I J, .k5 A E G J M, .k5 A E J K O, .k5 A F G I J, .k5 A F G J M, .k5 A F G O R, .k5 A F J M Q, .k5 A F J M R
]
private def sp13 : List (OrigSpec) := [
  .k5 A F M O R, .k5 A G I K O, .k5 A G I L O, .k5 A J M O R, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K,
  .k5 B D E F M, .k5 B D E F O, .k5 B D E G J, .k5 B D E G K, .k5 B D E G M, .k5 B D E I J, .k5 B D E I K, .k5 B D E I M,
  .k5 B D E I O, .k5 B D E J M, .k5 B D E J O, .k5 B D E K M, .k5 B D E L M, .k5 B D E L Q, .k5 B D F G J, .k5 B D F G M,
  .k5 B D F I J, .k5 B D F J M, .k5 B D F J O, .k5 B D F K M, .k5 B D F M Q, .k5 B D F M R, .k5 B D F O R, .k5 B D G I J
]
private def sp14 : List (OrigSpec) := [
  .k5 B D G J M, .k5 B D G K M, .k5 B D G K O, .k5 B D G L M, .k5 B D G M O, .k5 B D G M Q, .k5 B D G M R, .k5 B D G O R,
  .k5 B D I J L, .k5 B D I J M, .k5 B D I J O, .k5 B D I K M, .k5 B D I K O, .k5 B D I L M, .k5 B D I L O, .k5 B D I M R,
  .k5 B D J K M, .k5 B D J K O, .k5 B D J L M, .k5 B D J M Q, .k5 B D J M R, .k5 B D J O R, .k5 B D M O R, .k5 B E F I J,
  .k5 B E F J M, .k5 B E F K M, .k5 B E G I J, .k5 B E G J M, .k5 B E G K M, .k5 B E G M R, .k5 B E G O R, .k5 B E I K O
]
private def sp15 : List (OrigSpec) := [
  .k5 B E J K M, .k5 B E J O R, .k5 B E M O R, .k5 B F G I J, .k5 B F G J M, .k5 B F G J R, .k5 B F G K M, .k5 B F G O R,
  .k5 B F I J M, .k5 B F I J O, .k5 B F I K M, .k5 B F I K O, .k5 B F I L M, .k5 B F J K M, .k5 B F J K O, .k5 B F J M R,
  .k5 B F J O R, .k5 B F M O R, .k5 B G I K O, .k5 B G I L O, .k5 B G I M R, .k5 B G J K M, .k5 B G J K O, .k5 B G J O R,
  .k5 B G M O R, .k5 B I M O R, .k5 B J M O R, .k5 D F G I J, .k5 D F G J M, .k5 D F I K O, .k5 D F I L M, .k5 D F I L O
]
private def sp16 : List (OrigSpec) := [
  .k5 D F J K O, .k5 D F K Q R, .k5 D F M O R, .k5 D G I J M, .k5 D G I J R, .k5 D G I K M, .k5 D G I K O, .k5 D G I L O,
  .k5 D G J K M, .k5 D G J K O, .k5 D G K L M, .k5 D G K Q S, .k5 D G M O R, .k5 D I M O R, .k5 D J M O R, .k5 D J M R T,
  .k5 E F G I J, .k5 E F G J M, .k5 E F G K O, .k5 E F I K M, .k5 E F I K O, .k5 E F I O R, .k5 E F I Q R, .k5 E F J K M,
  .k5 E F J K O, .k5 E F J K Q, .k5 E F J L M, .k5 E F J L O, .k5 E F J L Q, .k5 E F J M R, .k5 E F J M T, .k5 E F J O R
]
private def sp17 : List (OrigSpec) := [
  .k5 E F K L M, .k5 E F K Q R, .k5 E F M O Q, .k5 E F M O R, .k5 E F O Q R, .k5 E G I J M, .k5 E G I K O, .k5 E G I L O,
  .k5 E G I M R, .k5 E G I O R, .k5 E G I Q R, .k5 E G J K O, .k5 E G J O R, .k5 E G M O R, .k5 E G O Q R, .k5 E I K L M,
  .k5 E I K Q R, .k5 E I K Q S, .k5 E I L Q R, .k5 E I M O R, .k5 E J K Q R, .k5 E J M O R, .k5 E J O Q R, .k5 E J O R T,
  .k5 E J R S T, .k5 E K M O R, .k5 E M O Q R, .k5 E M O R T, .k5 E M Q R T, .k5 E M R S T, .k5 F G I J M, .k5 F G I J O
]
private def sp18 : List (OrigSpec) := [
  .k5 F G I J R, .k5 F G I K M, .k5 F G I K O, .k5 F G I K Q, .k5 F G I K R, .k5 F G I L M, .k5 F G I L O, .k5 F G I L Q,
  .k5 F G I M R, .k5 F G I O R, .k5 F G I Q R, .k5 F G J K M, .k5 F G J K O, .k5 F G J K Q, .k5 F G J K T, .k5 F G J L M,
  .k5 F G J L O, .k5 F G J L Q, .k5 F G J M O, .k5 F G J M R, .k5 F G J O R, .k5 F G J Q R, .k5 F G K L M, .k5 F G K Q R,
  .k5 F G L Q R, .k5 F G L S T, .k5 F G M O R, .k5 F G O Q R, .k5 F I J O R, .k5 F I K Q R, .k5 F I K Q S, .k5 F I L Q T
]
private def sp19 : List (OrigSpec) := [
  .k5 F I M O R, .k5 F I O Q R, .k5 F I O R T, .k5 F J K Q R, .k5 F J L Q R, .k5 F J M O Q, .k5 F J M O R, .k5 F J M R S,
  .k5 F J M R T, .k5 F J O Q R, .k5 F J O Q S, .k5 F J O R T, .k5 F J O S T, .k5 F J R S T, .k5 F K L O R, .k5 F K L Q R,
  .k5 F K L S T, .k5 F M O Q R, .k5 F M O R T, .k5 F M O S T, .k5 F M Q R T, .k5 F M R S T, .k5 F O Q S T, .k5 G I K L M,
  .k5 G I K Q R, .k5 G I K Q S, .k5 G I L O R, .k5 G I L O T, .k5 G I L Q R, .k5 G I L S T, .k5 G I M O R, .k5 G I O Q R
]
private def sp20 : List (OrigSpec) := [
  .k5 G I O R T, .k5 G I R S T, .k5 G J K Q R, .k5 G J L Q R, .k5 G J M O R, .k5 G J O Q R, .k5 G J O R T, .k5 G K L O R,
  .k5 G K L Q R, .k5 G K L S T, .k5 G L Q S T, .k5 G M O Q R, .k5 G M O R T, .k5 G O Q S T, .k5 I L O Q R, .k5 I L O R T,
  .k5 I L Q S T, .k5 I O Q S T, .k5 J K Q S T, .k5 J L Q S T, .k5 J M O Q R, .k5 J M O Q T, .k5 J M O R T, .k5 J M Q R T,
  .k5 J M R S T, .k5 J O Q S T, .k5 K L M O Q, .k5 K L M O R, .k5 K L Q S T, .k5 K M O R T, .k5 M O Q R T, .k5 M O Q S T
]
private def sp21 : List (OrigSpec) := [
  .k6 A B D F G I, .k6 A B D F G L, .k6 A B D F G Q, .k6 A B D F G S, .k6 A B D F G T, .k6 A B D F K L, .k6 A B D G I K, .k6 A B D G I L,
  .k6 A B D G I Q, .k6 A B D G I S, .k6 A B D G I T, .k6 A B D G J L, .k6 A B D G K L, .k6 A B D G L O, .k6 A B D G L Q, .k6 A B D G L S,
  .k6 A B D G O Q, .k6 A B D G Q S, .k6 A B D G Q T, .k6 A B D G S T, .k6 A B D I K L, .k6 A B D I L Q, .k6 A B D I L S, .k6 A B D I Q S,
  .k6 A B D I Q T, .k6 A B D I R S, .k6 A B D I S T, .k6 A B D L Q R, .k6 A B D L Q S, .k6 A B D L S T, .k6 A B D Q S T, .k6 A B E G K L
]
private def sp22 : List (OrigSpec) := [
  .k6 A B E I K L, .k6 A B E I L S, .k6 A B E J K L, .k6 A B F J K L, .k6 A B G I K L, .k6 A B G I L Q, .k6 A B G J K L, .k6 A B G L Q S,
  .k6 A B G L S T, .k6 A B K Q R S, .k6 A B L Q R S, .k6 A B L Q S T, .k6 A D E I K L, .k6 A D E I L Q, .k6 A D E I L S, .k6 A D E J K L,
  .k6 A D E L Q S, .k6 A D E L S T, .k6 A D F G S T, .k6 A D F K L S, .k6 A D G I K L, .k6 A D G I L Q, .k6 A D G I L S, .k6 A D G K L S,
  .k6 A D G K Q S, .k6 A D G L Q S, .k6 A D G L S T, .k6 A D G M O Q, .k6 A D I J K L, .k6 A D I L Q S, .k6 A D I L S T, .k6 A D L O R S
]
private def sp23 : List (OrigSpec) := [
  .k6 A D L Q R S, .k6 A D L Q S T, .k6 A E F G L S, .k6 A E F G Q S, .k6 A E F G S T, .k6 A E F I L Q, .k6 A E F I L T, .k6 A E F J K L,
  .k6 A E G I L S, .k6 A E G K L T, .k6 A E G L S T, .k6 A E G M O Q, .k6 A E L Q S T, .k6 A F G I K L, .k6 A F G I L T, .k6 A F G I S T,
  .k6 A F G J L S, .k6 A F G J L T, .k6 A F G K L S, .k6 A F G L S T, .k6 A F I L S T, .k6 A F J K L S, .k6 A F J K L T, .k6 A G I K L Q,
  .k6 A G I K L S, .k6 A G I L Q S, .k6 A G I L S T, .k6 A G I Q S T, .k6 A G K O R S, .k6 A G K Q R S, .k6 A G L O R S, .k6 A G L Q R S
]
private def sp24 : List (OrigSpec) := [
  .k6 A G L Q S T, .k6 A I J K L Q, .k6 A I J K L S, .k6 A I J K Q S, .k6 A I L Q S T, .k6 A J K L Q S, .k6 A J K L S T, .k6 B D F I L S,
  .k6 B D G I K L, .k6 B D G I L S, .k6 B D G J K L, .k6 B D G K L Q, .k6 B D G K L S, .k6 B D G K Q S, .k6 B D G L O Q, .k6 B D G L S T,
  .k6 B D G M O S, .k6 B D G O R S, .k6 B D I J K L, .k6 B D I K Q S, .k6 B D I L Q S, .k6 B D I L S T, .k6 B D I O R S, .k6 B D J K L S,
  .k6 B D K O R S, .k6 B D L M R S, .k6 B D L O R S, .k6 B D L Q R S, .k6 B D L Q S T, .k6 B E F G I L, .k6 B E F G I T, .k6 B E F G K L
]
private def sp25 : List (OrigSpec) := [
  .k6 B E F G L S, .k6 B E F G M O, .k6 B E F G Q S, .k6 B E F I K L, .k6 B E F J K L, .k6 B E G I K L, .k6 B E G J K L, .k6 B E G L S T,
  .k6 B E I J K L, .k6 B E I K L T, .k6 B E I L S T, .k6 B F G I K L, .k6 B F G I L S, .k6 B F G I S T, .k6 B F G J K L, .k6 B F I L Q S,
  .k6 B G I K Q S, .k6 B G I L Q S, .k6 B G I O R S, .k6 B G K O R S, .k6 B G L O R S, .k6 B I J O R S, .k6 D E F G I K, .k6 D E F G I L,
  .k6 D E F G I O, .k6 D E F G I Q, .k6 D E F G I R, .k6 D E F G I S, .k6 D E F G I T, .k6 D E F G J K, .k6 D E F G J L, .k6 D E F G J M
]
private def sp26 : List (OrigSpec) := [
  .k6 D E F G K L, .k6 D E F G K T, .k6 D E F G L Q, .k6 D E F G L S, .k6 D E F G L T, .k6 D E F G M O, .k6 D E F G O Q, .k6 D E F G Q S,
  .k6 D E F G Q T, .k6 D E F G S T, .k6 D E F I K L, .k6 D E F I L S, .k6 D E F I L T, .k6 D E F J K L, .k6 D E F K L Q, .k6 D E F K L S,
  .k6 D E F K L T, .k6 D E F M O Q, .k6 D E F Q S T, .k6 D E G I K L, .k6 D E G I L Q, .k6 D E G I L S, .k6 D E G J K L, .k6 D E G K L S,
  .k6 D E G K Q S, .k6 D E G L S T, .k6 D E G O R S, .k6 D E I J K L, .k6 D E I K L Q, .k6 D E I K L S, .k6 D E I K L T, .k6 D E I K Q S
]
private def sp27 : List (OrigSpec) := [
  .k6 D E I L Q R, .k6 D E I L Q S, .k6 D E I L S T, .k6 D E I M O Q, .k6 D E I O R S, .k6 D E I Q S T, .k6 D E J K L Q, .k6 D E J K L S,
  .k6 D E J K L T, .k6 D E J K Q S, .k6 D E K M R S, .k6 D E K O R S, .k6 D E L O Q S, .k6 D E L O R S, .k6 D E L Q R S, .k6 D E L Q S T,
  .k6 D F G I L S, .k6 D F G J K L, .k6 D F I J K L, .k6 D F I K L Q, .k6 D F I K L S, .k6 D F I K L T, .k6 D F I K Q S, .k6 D F I L Q S,
  .k6 D F I L S T, .k6 D F J K L Q, .k6 D F J K L S, .k6 D F J K L T, .k6 D F J K Q S, .k6 D F J O R S, .k6 D F K O R S, .k6 D G I K L Q
]
private def sp28 : List (OrigSpec) := [
  .k6 D G I K L S, .k6 D G I K L T, .k6 D G I K Q S, .k6 D G I L Q S, .k6 D G I L R T, .k6 D G I L S T, .k6 D G I O Q S, .k6 D G I O R S,
  .k6 D G I Q S T, .k6 D G J K L Q, .k6 D G J K L S, .k6 D G J K L T, .k6 D G J K Q S, .k6 D G K M O Q, .k6 D G K O R S, .k6 D G K Q R S,
  .k6 D G K Q S T, .k6 D G L O R S, .k6 D G L Q R S, .k6 D G L Q S T, .k6 D I J K L Q, .k6 D I J K L S, .k6 D I J K L T, .k6 D I J K Q S,
  .k6 D I J L Q S, .k6 D I J L S T, .k6 D I J M O Q, .k6 D I J O Q S, .k6 D I J O R S, .k6 D I K O Q S, .k6 D I K O R S, .k6 D I L Q R S
]
private def sp29 : List (OrigSpec) := [
  .k6 D I L Q S T, .k6 E F G I K L, .k6 E F G I K Q, .k6 E F G I L Q, .k6 E F G I L S, .k6 E F G I L T, .k6 E F G I M Q, .k6 E F G I M T,
  .k6 E F G J K L, .k6 E F G J L Q, .k6 E F G J L T, .k6 E F G L S T, .k6 E F G M O Q, .k6 E F G M R S, .k6 E F G Q S T, .k6 E F I J K L,
  .k6 E F I L Q S, .k6 E F I L S T, .k6 E F J K L Q, .k6 E F J K L S, .k6 E F J K L T, .k6 E F J K Q S, .k6 E F J M O Q, .k6 E F J O R S,
  .k6 E F K M R S, .k6 E F K O Q S, .k6 E F K O R S, .k6 E G I L S T, .k6 E G J K L Q, .k6 E G J K L S, .k6 E G J K L T, .k6 E G K O R S
]
private def sp30 : List (OrigSpec) := [
  .k6 E G L O R S, .k6 E G L Q S T, .k6 E I J K L Q, .k6 E I J K L S, .k6 E I J K L T, .k6 E I J K Q S, .k6 E I J L S T, .k6 E I J M O Q,
  .k6 E I J O Q S, .k6 E I J O R S, .k6 E I K O R S, .k6 E I K Q R S, .k6 E I L Q S T, .k6 E J K O R S, .k6 E K O Q R S, .k6 E K O R S T,
  .k6 F G I O Q S, .k6 F I J K L Q, .k6 F I J K L S, .k6 F I J K L T, .k6 F I L Q S T, .k6 F J K L R S, .k6 F J K O R S, .k6 F K O Q R S,
  .k6 F K O R S T, .k6 G I K L S T, .k6 G I K O Q S, .k6 G I K O R S, .k6 G I K Q S T, .k6 G I L Q R S, .k6 G I L Q S T, .k6 G J K L Q T
]
private def sp31 : List (OrigSpec) := [
  .k6 G J K L R S, .k6 G J K L S T, .k6 G J K O R S, .k6 G K O Q R S, .k6 G K O R S T, .k6 G L Q R S T, .k6 I J K L Q R, .k6 I J K L Q S,
  .k6 I J K L Q T, .k6 I J K L R S, .k6 I J K L R T, .k6 I J K L S T, .k6 I J K M R S, .k6 I J K O Q S, .k6 I J K O R S, .k6 I J K O R T,
  .k6 I J K Q R S, .k6 I J K Q S T, .k6 I J L M O Q, .k6 I J L Q R S, .k6 I J L Q S T, .k6 I J M Q R S, .k6 I J O Q S T, .k6 I J O R S T,
  .k6 I K O Q R S, .k6 I K O R S T, .k6 K O Q R S T, .j44 A G B D E F, .j44 A G D E B F, .j35 A G D B E F, .j44 A I B D E G, .j44 A I B D F G
]
private def sp32 : List (OrigSpec) := [
  .j44 A I D E B F, .j35 A I B E F G, .j35 A I D B E G, .j35 A I D E F G, .j35 A I G B D F, .j44 A J D E B F, .j44 A J D G B E, .j44 A J D I B F,
  .j44 A J D I F G, .j44 A J E I B F, .j44 A J G I B D, .j44 A J G I B E, .j35 A J I B D G, .j44 A L B D J K, .j35 A L B D G K, .j35 A L B E G K,
  .j35 A L D B E G, .j35 A L D B E I, .j35 A L D B E K, .j35 A L D B F K, .j35 A L D E F G, .j35 A L D E G K, .j35 A L D E I K, .j35 A L D F G I,
  .j35 A L D F G K, .j35 A L D F J K, .j35 A L D G I K, .j35 A L E D I K, .j35 A L G B D F, .j35 A L G B D I, .j35 A L G B D K, .j35 A L G B F I
]
private def sp33 : List (OrigSpec) := [
  .j35 A L G D F K, .j35 A L G E F I, .j35 A L G F J K, .j35 A L I B D G, .j44 A M D E B F, .j44 A M D G B E, .j44 A M I L B D, .j44 B I D E F G,
  .j35 B I D E F G, .j44 B J D E F G, .j44 B J D G E F, .j44 B J D I E F, .j44 B J D I F G, .j44 B J E I F G, .j44 B J G I E F, .j44 B K D E E G,
  .j44 B K D E F G, .j44 B K D I E J, .j44 B K D I F J, .j44 B K G I D J, .j44 B L D E E I, .j44 B L D E F G, .j44 B L D E F I, .j44 B L D E G I,
  .j44 B L D E G J, .j44 B L D E G K, .j44 B L D E J K, .j44 B L D F F G, .j35 B L D E F G, .j35 B L D E F I, .j35 B L D E F K, .j35 B L D E G K
]
private def sp34 : List (OrigSpec) := [
  .j35 B L D E I K, .j35 B L D E J K, .j35 B L D F G I, .j35 B L D F G K, .j35 B L D F I K, .j35 B L D F J K, .j35 B L D G I K, .j35 B L G D F K,
  .j35 B L G D I K, .j35 B L G E F I, .j44 B M D E F G, .j44 B M D G E F, .j44 B M D I E G, .j44 B M D I F G, .j44 B M E I F G, .j44 B O D I E J,
  .j44 B O D I F G, .j44 B O D I F J, .j44 B O D K F G, .j44 B O E I F G, .j44 B O E J F G, .j44 B Q D K J O, .j35 B Q D J K L, .j35 B Q K F J O,
  .j35 B Q L D G K, .j35 B Q L D G O, .j35 B Q L D I M, .j35 B Q L D I O, .j35 B Q L D M O, .j35 D I E E F G, .j35 D I G E F G, .j44 D J G I E F
]
private def sp35 : List (OrigSpec) := [
  .j44 D J G I E G, .j44 D J G I F G, .j35 D J I E F G, .j44 D K G I F J, .j35 D K I E F G, .j35 D L E F G I, .j35 D L E F G K, .j35 D L E F I K,
  .j35 D L E F J K, .j35 D L E G I K, .j35 D L E G J K, .j35 D L E I J K, .j35 D L F E J K, .j35 D L G E F G, .j35 D L G E F I, .j35 D L G E F J,
  .j35 D L G E F K, .j35 D L G E I K, .j35 D L G E J K, .j35 D L G F G K, .j35 D L G F I K, .j35 D L G F J K, .j35 D L I E F G, .j35 D L I E F J,
  .j35 D L I E F K, .j35 D L I E G K, .j35 D L I E J K, .j35 D L I F J K, .j35 D L I G J K, .j35 D L I I J K, .j44 D M F I E J, .j44 D M G I E F
]
private def sp36 : List (OrigSpec) := [
  .j44 D M G I E J, .j44 D M G J E F, .j44 D M G K E F, .j44 D M G K E I, .j44 D M G K E J, .j44 D M G K F G, .j44 D M I L E F, .j44 D M I L E J,
  .j44 D M J K E F, .j35 D M G E F I, .j35 D M L E F G, .j44 D O F K E J, .j44 D O F K E M, .j44 D O F K J M, .j44 D O G I E M, .j44 D O G K E F,
  .j44 D O G K E J, .j44 D O G K E M, .j44 D O G K F J, .j44 D O G K F M, .j44 D O G K J M, .j44 D O G L E M, .j44 D O I J E M, .j44 D O I K E J,
  .j44 D O I K E M, .j44 D O I K F G, .j44 D O I K G M, .j44 D O I L E F, .j44 D O I L E M, .j44 D O I L F G, .j44 D O I L G M, .j44 D O J K E M
]
private def sp37 : List (OrigSpec) := [
  .j35 D O G E I M, .j35 D O G I J M, .j35 D O I E F M, .j35 D O K E F J, .j35 D O K I J M, .j35 D O L E F G, .j35 D O L E F J, .j35 D O L E F M,
  .j35 D O L G I M, .j35 D O L I J M, .j44 D Q F K J O, .j44 D Q F K M O, .j44 D Q F L I K, .j44 D Q F L J K, .j44 D Q G K F O, .j44 D Q G L F K,
  .j44 D Q G L F O, .j44 D Q G L J K, .j44 D Q G L J O, .j44 D Q G L M O, .j44 D Q I K G O, .j44 D Q I K J O, .j44 D Q I L M O, .j35 D Q G E I L,
  .j35 D Q G F K L, .j35 D Q G J K L, .j35 D Q G K M O, .j35 D Q I F G K, .j35 D Q I G K L, .j35 D Q K I J O, .j35 D Q L E F I, .j35 D Q L E G O
]
private def sp38 : List (OrigSpec) := [
  .j35 D Q L E I K, .j35 D Q L E I O, .j35 D Q L E J O, .j35 D Q L E M O, .j35 D Q L F I K, .j35 D Q L F I O, .j35 D Q L F J K, .j35 D Q L F J O,
  .j35 D Q L F M O, .j35 D Q L G I K, .j35 D Q L G I O, .j35 D Q L G J K, .j35 D Q L G J O, .j35 D Q L G M O, .j35 D Q L I J O, .j35 D Q L I M O,
  .j44 D R G O E M, .j44 D R I O E M, .j44 D R L Q I O, .j44 D R M O E J, .j35 D R I E F G, .j35 D S G E I L, .j35 D S G F I L, .j35 D S G F K L,
  .j35 D S G F K Q, .j35 D S G J K Q, .j35 D S G K M R, .j35 D S G K Q R, .j35 D S I F K Q, .j35 D S I G K L, .j35 D S I G K Q, .j35 D S L E F G
]
private def sp39 : List (OrigSpec) := [
  .j35 D S L E L Q, .j35 D S L F I Q, .j35 D S L G I Q, .j35 D S L G J Q, .j35 D S L G L Q, .j35 D S L I O Q, .j35 D S L I O R, .j35 D S L K O R,
  .j35 D S L K Q R, .j35 D S Q J K L, .j44 E J G I F G, .j44 E K G I F J, .j35 E L G F J K, .j35 E L I F G J, .j35 E L I F J K, .j44 E M G I F J,
  .j44 E M G K F J, .j44 E M I J F G, .j44 E M I K F G, .j44 E M I K F J, .j44 E M I L F G, .j44 E M I L F J, .j44 E O F K J M, .j44 E O G I F M,
  .j44 E O G I J M, .j44 E O G J F M, .j44 E O G K F J, .j44 E O G K F M, .j44 E O G K J M, .j44 E O G K K M, .j44 E O I J F G, .j44 E O I J F M
]
private def sp40 : List (OrigSpec) := [
  .j44 E O I K F G, .j44 E O I K F M, .j44 E O I K J M, .j44 E O I L F G, .j44 E O I L F M, .j44 E O I L G M, .j44 E O I L J M, .j44 E O J K F G,
  .j44 E O J K F M, .j44 E O K L F M, .j35 E O G F J M, .j35 E O I F G J, .j35 E O I F G M, .j35 E O K F J M, .j35 E O L F G I, .j35 E O L F G M,
  .j35 E O L F J M, .j35 E O L G J M, .j35 E O L I J M, .j44 E Q F K K O, .j44 E Q G K F O, .j44 E Q G K J O, .j44 E Q G L J K, .j44 E Q G L M O,
  .j44 E Q I K J O, .j44 E Q I L G O, .j44 E Q I L M O, .j44 E Q J K F O, .j35 E Q F J K L, .j35 E Q G K M O, .j35 E Q I J K L, .j35 E Q L F G I
]
private def sp41 : List (OrigSpec) := [
  .j35 E Q L F G J, .j35 E Q L F G O, .j35 E Q L F J K, .j35 E Q L F J O, .j35 E Q L F M O, .j35 E Q L G I K, .j35 E Q L G I M, .j35 E Q L G I O,
  .j35 E Q L G J K, .j35 E Q L G J O, .j35 E Q L G M O, .j35 E Q L I J M, .j35 E Q L I J O, .j35 E Q L I M O, .j35 E Q L K M O, .j44 E R I O F M,
  .j44 E R M O F J, .j44 E R M O G J, .j35 E S L I K Q, .j35 E S L I L Q, .j35 E S L I O Q, .j35 E S L I O R, .j35 E S L J O R, .j44 F L G J J K,
  .j35 F L G I J K, .j44 F M I L G J, .j44 F O G K I M, .j44 F O G K J M, .j44 F O G K K M, .j44 F O G L J M, .j44 F O I J G M, .j44 F O I K J M
]
private def sp42 : List (OrigSpec) := [
  .j44 F O I L G M, .j44 F O I L J M, .j44 F O I L K M, .j44 F O J K G M, .j44 F O J K K M, .j44 F O K L J M, .j44 F Q G I M O, .j44 F Q G K I O,
  .j44 F Q G K J O, .j44 F Q G K M O, .j44 F Q G L J K, .j44 F Q G L J O, .j44 F Q G L M O, .j44 F Q I K G O, .j44 F Q I K J O, .j44 F Q I K M O,
  .j44 F Q I L J O, .j44 F Q I L M O, .j44 F Q J L M O, .j35 F Q G J K L, .j35 F Q G J M O, .j35 F Q G K M O, .j35 F Q L J K O, .j44 F R I K M Q,
  .j44 F R M O K M, .j44 F S G I I L, .j44 F S G L K Q, .j44 F S I L M R, .j44 F S I Q M R, .j44 F S J K O R, .j44 F S J L O Q, .j44 F S J L O R
]
private def sp43 : List (OrigSpec) := [
  .j35 F S G I K Q, .j35 F S G I L Q, .j35 F S G J K L, .j35 F S G J K Q, .j35 F S G J O R, .j35 F S G K M R, .j35 F S G K O R, .j35 F S G K Q R,
  .j35 F S G L Q R, .j35 F S G M O Q, .j35 F S Q K M R, .j44 F T J M G I, .j44 F T K O G I, .j35 F T G I L S, .j35 F T G J K L, .j35 F T G L Q S,
  .j44 G O I K J M, .j44 G O I K L M, .j44 G O I L J M, .j44 G O I L K M, .j44 G O I L L M, .j44 G Q I J M O, .j44 G Q I K J O, .j44 G Q I K K O,
  .j44 G Q I K M O, .j44 G Q I L J K, .j44 G Q I L J O, .j44 G Q I L K O, .j44 G Q I L M O, .j44 G Q J K K O, .j44 G Q J K M O, .j44 G Q J L M O
]
private def sp44 : List (OrigSpec) := [
  .j44 G Q K L M O, .j35 G Q I J K L, .j35 G Q K J K O, .j35 G Q L I K O, .j35 G Q L I M O, .j35 G Q L J M O, .j35 G Q L K M O, .j44 G R J K M Q,
  .j44 G R M O I M, .j44 G R M O K M, .j44 G S I L M O, .j44 G S I L M R, .j44 G S I L O Q, .j44 G S I L O R, .j44 G S I Q M R, .j44 G S J L M R,
  .j44 G S J L O Q, .j44 G S J L O R, .j44 G S J Q M R, .j44 G S J Q O R, .j44 G S K L I L, .j44 G S K L M R, .j44 G S K Q M O, .j35 G S I J K L,
  .j35 G S I J K Q, .j35 G S I J L Q, .j35 G S I J O R, .j35 G S I K O Q, .j35 G S I K O R, .j35 G S I K Q R, .j35 G S I L Q R, .j35 G S I M O Q
]
private def sp45 : List (OrigSpec) := [
  .j35 G S I M Q R, .j35 G S L I K Q, .j35 G S L I L Q, .j35 G S L I M R, .j35 G S L I O R, .j35 G S L I Q R, .j35 G S L J O Q, .j35 G S L K O R,
  .j35 G S L M O Q, .j35 G S Q J K L, .j35 G S Q K O R, .j35 G T I J K L, .j35 G T I J K S, .j35 G T I J L S, .j35 G T I K Q S, .j35 G T I L Q S,
  .j35 G T I O Q S, .j35 G T K J K L, .j35 G T L I Q S, .j35 G T L J K L, .j35 G T L K Q S, .j35 G T Q I L S, .j35 G T Q L Q S, .j35 G T S I K R,
  .j35 G T S I L Q, .j35 G T S I L S, .j35 G T S J K L, .j35 G T S K O R, .j35 G T S K Q R, .j35 G T S L Q R, .j35 G T S L Q S, .j35 I O K J L M
]
private def sp46 : List (OrigSpec) := [
  .j35 I O L J K L, .j35 I O L J K M, .j35 I O L J L M, .j35 I Q K J K L, .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J K O, .j35 I Q L J M O,
  .j35 I Q L K M O, .j35 I Q M J K L, .j44 I R K Q J M, .j44 I R L O K M, .j44 I R L Q J M, .j44 I R L Q J O, .j44 I R L Q K M, .j44 I R L Q K O,
  .j44 I R O Q J M, .j44 I R O Q K O, .j44 I S K Q M R, .j44 I S L O J K, .j44 I S M Q J R, .j44 I S O Q J R, .j44 I S O Q M R, .j35 I S L J K L,
  .j35 I S L J K Q, .j35 I S L J L M, .j35 I S L J M O, .j35 I S L J M R, .j35 I S L J O Q, .j35 I S L J O R, .j35 I S L J Q R, .j35 I S L K O Q
]
private def sp47 : List (OrigSpec) := [
  .j35 I S L K O R, .j35 I S L K Q R, .j35 I S L L Q R, .j35 I S Q J K L, .j35 I S Q J O R, .j35 I S Q K M R, .j35 I S Q K O R, .j44 I T L Q J M,
  .j44 I T L S J K, .j44 I T L S J M, .j44 I T O R J M, .j44 I T Q S M R, .j44 I T Q S O R, .j35 I T L J K L, .j35 I T L J Q S, .j35 I T L K Q S,
  .j35 I T Q J L S, .j35 I T S J K R, .j35 I T S J L Q, .j44 J Q M O K L, .j44 J R M O K L, .j44 J R M O K M, .j44 J R M O K O, .j44 J S K Q M R,
  .j44 J S K Q O R, .j44 J S O Q M R, .j44 J T Q S O R, .j44 K S L M Q R, .j44 K S L O O R, .j44 K S L O Q R, .j44 K S L Q M R, .j44 K S L Q O R
]
private def sp48 : List (OrigSpec) := [
  .j35 K S L M O Q, .j35 K S L O Q R, .j44 K T L O O R, .j44 K T L Q O R, .j44 K T L Q Q R, .j44 K T L Q Q S, .j44 K T L S M R, .j44 K T L S O R,
  .j44 K T L S Q R, .j44 K T Q S O R, .j35 K T L M O Q, .j35 K T L M Q S, .j35 K T L O Q R, .j35 K T L O Q S, .j35 K T L O R S, .j44 L T Q S O R,
  .j35 L T Q O R S, .j35 L T S O Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.leaf sp3) (.node (.leaf sp4) (.leaf sp5)))) (.node (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))) (.node (.leaf sp9) (.node (.leaf sp10) (.leaf sp11))))) (.node (.node (.node (.leaf sp12) (.node (.leaf sp13) (.leaf sp14))) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))) (.node (.node (.leaf sp18) (.node (.leaf sp19) (.leaf sp20))) (.node (.leaf sp21) (.node (.leaf sp22) (.leaf sp23)))))) (.node (.node (.node (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26))) (.node (.leaf sp27) (.node (.leaf sp28) (.leaf sp29)))) (.node (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))) (.node (.leaf sp33) (.node (.leaf sp34) (.leaf sp35))))) (.node (.node (.node (.leaf sp36) (.node (.leaf sp37) (.leaf sp38))) (.node (.leaf sp39) (.node (.leaf sp40) (.leaf sp41)))) (.node (.node (.leaf sp42) (.node (.leaf sp43) (.leaf sp44))) (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N J O Q,P K L T,P L Q S,P Q S T,N O Q R,N I K O,N G K O,N F L O,N F K O,N E K O],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k D F F,k D J J,k D L E,k B D T,k E R D,k E S B,k G T O,k B I G,k D M L,k A A Q,k A O M,k A S E,k A S J,k B B B,k B D S,k B O O,k B I I,k B E Q,k E J I,k E Q D,k G J Q,k A R S,k E Q Q,k G O L,k E I Q,k A O R,k A T A,k B E I,k B K J,k B O T,k B O F,k B O K,k G B A,k E F M,k E G S,k A F Q,k D M D,k D G E,k A M A,k B M G,k D O D,k E S Q,k D E B,k B Q I,k G G T,k E K E,k D T F,k D D B]), ([P D E F,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B D T,k B K E,k G Q S,k A A J,k F A K,k B I G,k D M L,k A A Q,k B D S,k B K D,k E R R,k E S I,k E T D,k E T Q,k F A J,k I A M,k I B Q,k B I I,k B E Q,k A F R,k A S T,k B J D,k E M F,k E R D,k E S B,k G T O,k A O R,k B E I,k B F T,k A F Q,k E T J,k F J A,k B O O,k B G R,k D G L,k E I Q,k I B S,k G O L,k G O T,k G Q B,k A O E,k E S R,k E F M,k E F T,k E G D,k D F B,k I A R,k D F Q,k D F R,k D F T,k D G E,k G F K,k I D A,k F A G,k E K T,k E S Q,k F I R,k D D G,k D D R,k E A F,k G J Q,k G G L,k G G S,k E T E,k E G M,k G R M,k D D B,k B M R,k E K E,k G F L,k B Q I,k D F E,k D O D,k F K Q,k B K J]),
  ([N F G I,P L Q S,P Q S T,P J M O,P M O Q],[k A A D,k A A I,k D F Q,k D G F,k G R G,k E S Q]), ([P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I D B,k B D T,k B K E,k G Q S,k A A J,k F A K,k B I G,k A A Q,k A D O,k B K F,k B O E,k B O F,k B O I,k B D S,k B K D,k E S I,k E T Q,k F A J,k I A M,k I B Q,k B I I,k E O R,k B J D,k B F R,k E Q D,k E R D,k A T A,k B E I,k B F T,k B Q I,k E T J,k B F Q,k B O O,k A S A,k B G R,k E I Q,k D J F,k I B S,k G A A,k G A T,k E T I,k D I K,k B M S,k D J T,k I A R,k A D E,k F A D,k I D D,k G K R,k A I A,k D T O,k D T T,k G J S,k D G L,k E L L,k G O L,k B Q S,k D O K]),
  ([P K L T,P D G J,P M O Q,N J L Q,P J M O],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k B F R,k E L L,k E R D,k A A J,k D M L,k A A Q,k B F Q,k B O O,k E T Q,k B E Q,k D G M,k E O K,k D L B,k G K R,k D I K,k F T T,k G A D,k G R G,k E I S]), ([N E I L,P F G J,P M O Q,N J L Q],[k A A E,k A A I,k A A R,k D M L,k A A Q,k B E Q,k F T O,k G A D,k G K R,k D I K]),
  ([N G M O,N I J M,P M O Q,P L Q S,P Q S T,P G K L,P I M O,N G K M],[k A A A,k A A B,k A A K,k A A R,k D A I,k D I K,k A A Q,k A F L,k F T T,k F F J,k E I L,k E J R,k B O R,k G E O]), ([N G J K,N B D G,P M O Q,P L Q S,P Q S T,P G O Q,P E F M,P F G I,P G K L,P I M O,N G K M,P J M O],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k I D E,k B D T,k A A J,k A A Q,k F A D,k E T Q,k D A F,k D G M,k A F J,k I D G,k E R M,k G R G,k I D I,k G K E,k G K M,k E O E,k F F G,k G T Q,k E J R,k G D S,k G D T,k G E D,k G M B,k A T D,k B M O,k D K E,k F D G,k G M A,k D S T,k B R F,k F R O]),
  ([P G I T,P E F M,P Q S T,P F G I,P M O Q,P L Q S,N F J M,P J M O,P A B D,P D G I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k I D E,k G J L,k D O K,k B D T,k A T J,k A A J,k B I G,k D M L,k A A Q,k B D S,k F A D,k B E E,k B I I,k B E Q,k E F M,k E M T,k E O G,k B O G,k A T S,k A T T,k D K Q,k E Q K,k B R B,k G J M,k E M B,k B D B,k G L E,k G L F,k B Q S,k I D F,k B B O,k I B K,k B D R,k I D J,k E O I,k F J K,k F K M,k A Q K,k B M M,k D I B,k E J R,k E M S,k D I K,k G E D,k G K I,k G K M,k A T D,k D T Q,k F D G,k D K E,k G T R,k D S T,k I A G,k F R L]), ([P G I L,P G J K,P J M R,P M R S,P L Q S,P Q S T,N G J M,P I K Q,P A F G,P F G I,P A B D,P D G I,N G I T],[k D T Q,k F D G,k D O G,k G T R,k D S T,k B Q S,k I A G,k F R L]),
  ([N F G J,P G M O,P M O Q,N G J M,P L Q S,P Q S T,P A B D,P F G I,P D G I,N G I T,P E F M,P I M O],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k I D E,k B M M,k B T D,k D I B,k G O R,k B D T,k B E O,k A A J,k F E G,k B D S,k E T Q,k E J B,k D T O,k D G M,k A O G,k G K I,k B Q D,k E J R,k G E D,k A T D,k D K E,k I D L,k G K M,k E B D,k E M S,k F E F,k F K M,k B S F,k B Q S,k F Q B,k F E B]), ([P G M O,P A B D,P M O Q,P L Q S,P Q S T,P E F M,P F G I,P I M O,P J M O,P D F J,N G I T,N B D F],[k A A A,k A A B,k A A O,k A A R,k B D M,k G O R,k B D T,k E T G,k B I G,k A A Q,k B D L,k G L E,k F A D,k G K S,k B I I,k A K O,k E O M,k G K R,k G L F,k E O R,k B Q G,k A I L,k A I A,k I D M,k A I E,k E J T,k D O L,k I D J]),
  ([N D E F,P M O Q,P L Q S,P Q S T,P J M O,P F G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k E T G,k A D O,k B K F,k B O D,k B O E,k B O F,k B O I,k B I G,k D M L,k E O R,k E Q F,k B I I,k B E Q,k B Q I,k A R K,k B Q J,k A I A,k D I S,k I D K,k G O R,k I D O,k G L F,k D I K,k G A D,k E R M,k G R G,k F T T,k I D I,k E E I,k E I L,k D L I,k A D S,k B O R,k B R J,k G E O,k F J L,k E J Q]), ([P F G M,P M O Q,P J M O,P D E F,N E I J,N G J M],[k A A R,k A Q M,k A A Q,k F J A,k F T T,k E M K]),
  ([P M O Q,P L Q S,P Q S T,P J M O,P F G I],[k A A A,k A A B,k A A E,k A A I,k A A R,k I D Q,k D M L,k A A Q,k B E Q,k E F G,k E F M,k F I O,k G K A,k G O R,k E I L,k I D R,k D I K,k G K M,k E M S,k F K F,k F L F,k G G M,k D E B]), ([P I L Q,P D E F,N G J M,N G I T,P F G I,P D F G,P E M O,P D E J,P L Q S,P Q S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B J M,k E B D,k E M S,k E S D,k G O R,k B D T,k A A J,k D L D,k D M L,k A A Q,k B J K,k F K O,k F M L,k F M M,k E T Q,k G F T,k G R A,k E T L,k F J A,k B K L,k B F S,k I A T,k D G M,k D G R,k D M S,k D E D,k F K M,k G O O,k B Q J,k B Q S,k F K L,k F E B,k D D G,k F O S,k F J R,k B Q Q,k G I R])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P B D G,P A B D,P D F J,N G I L,N B D F,N G I T,P Q S T,N F G J,N I L Q,P D E F,N O Q R,P I R S,N G K O,P D G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k A B D,k D K M,k A G A,k A E F,k B D T,k A A J,k G R F,k A A Q,k D Q J,k F A B,k D G M,k F S D,k D G T,k D R F,k G K J,k B A O,k D O M,k F L R,k F L S,k D E D,k D F F,k G K K,k D A G,k I A I,k B J A,k G O Q,k B I T,k F O Q,k G O M,k B Q Q,k A R I,k G I O,k G L O,k F K L,k D Q F]), ([P B D I,P K Q R,P G O Q,N G I L,N B D G,P D I L,P L S T,P A B D],[k A A A,k A A B,k A A G,k A A K,k E D E,k B D T,k A A J,k G S T,k B D S,k G L O,k D Q D,k B R G,k F Q D]),
  ([P J O R,P D I L,P L S T,P B E G,N E F M,P F G I,N B D G,P A B D,N F G K,P D G K,P Q S T,N J K Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A I G,k E T L,k B O I,k A A J,k A A Q,k I A T,k E K Q,k I A I,k A K O,k E F G,k A R A,k E L S,k A K M,k D I L,k D I G,k I E B,k F E I,k B L D,k F B A,k D S M,k D S Q,k B R K,k G S O]), ([P A B D,N F G J,P F G I,N F J M,N I L Q,P L S T,N E F M,P Q S T,N G J M,N G I T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k I D E,k A L R,k D A M,k D B T,k D I A,k B D T,k E T L,k B O I,k A A J,k G R F,k B O T,k D M S,k B D S,k I A T,k A F O,k E F G,k E F K,k F I Q,k B F I,k B F S,k D G M,k B Q J,k G K L,k D K T,k D G S,k A S B,k B A S,k E I F,k G K J,k I E A,k B A O,k B Q L,k B S L,k B Q S,k B Q T,k E F S,k E K Q,k F K M,k I E D,k D E M,k G K K,k D F F,k D J J,k A S E,k E G O,k B M F,k B S I,k F B B,k F E I,k D S Q,k D Q D,k G S S,k F M G]),
  ([N F G J,N E F M,P Q S T,P F G I,N F J M,P E M O,P L Q S,N G J M,N G I T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k I D E,k A L R,k B J M,k B M M,k D A M,k D B T,k D I B,k B D T,k B O I,k A A J,k B O T,k B J K,k F A D,k A F O,k E F G,k E F L,k E T Q,k I D T,k E T L,k D G T,k G M M,k D G M,k D K M,k I E E,k I A T,k B A O,k E I F,k G O L,k B K L,k F A R,k E F S,k I B O,k F M M,k E D A,k A R D,k A E O,k E D E,k F M F,k D I L,k A E M,k G L O,k G S S,k G S O,k F M I,k D E M,k A E L,k G K K,k E D I,k D J J,k I A J,k F O B,k D F O,k B M F,k F R S,k F A L,k F A T,k F I J,k A B K,k D R K]), ([P G O Q,N A D L,P F G J,N E I J,P A B E,N G O R,P E G O,N I L Q,P D E F],[k A A R,k G D J,k A A Q,k F B T,k E G F,k F E O,k B T G]),
  ([N A D L,N E I J,N F G M,P F G J,P A B E,N O Q R,N G O R,P E G O,N I L Q,P D E F],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A Q J,k I E G,k B D T,k A A J,k G R F,k A A Q,k D J F,k D I L,k B D S,k A K R,k F J A,k B F S,k G B B,k E G O,k A J T,k F B T,k B T O,k E M Q,k F E O,k B S R,k B L J,k F D F,k F B J]), ([N E F M,N G I T,P Q S T,N F G M,P F G I,P E M O,N G J M,P L Q S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A L D,k A Q L,k B J M,k B D T,k B J F,k B O I,k A A J,k A A Q,k A M R,k B O M,k I E F,k B J K,k F A D,k E T J,k F I O,k B O T,k A F Q,k E F Q,k F J A,k F T K,k E T L,k B G R,k E I L,k I D T,k D L B,k D S M,k E D A,k E M J,k I A T,k F E I,k G L T,k B L D,k F B A,k B S Q,k I E I,k D S R,k D S S,k F O E,k F Q R,k D I L]),
  ([P D E F,N G O R,P E F M,N F G M,N O Q R,P F M O,P E G O,N I L Q,P F G K,P E F J,P E F I],[k A A A,k A A B,k A A I,k A A K,k A A O,k A L F,k F O G,k A F T,k B D T,k E G O,k G Q S,k A A J,k E F S,k F J D,k E I L,k B D S,k A Q I,k D L G,k E M Q,k D S R,k E D K,k G A T,k I E I,k F F S,k B L F]), ([P F G J,P I J O,N D K Q,N O Q R,P B F G,N B D I,N E I O],[k A A R,k F E M,k A A Q,k F Q O,k G B L,k D L E]),
  ([N A B E,P I O Q,P E F M,N G J M,P F G O,P A B D,P L Q S,P Q S T,P D F G,P F M O,P F G I,N F G M,N B E F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k I D E,k B J M,k A L F,k A Q L,k A B I,k B D T,k G B D,k A A J,k B J K,k B L J,k B L L,k B D S,k E T L,k F E G,k E E L,k I A T,k E I L,k E J A,k B L F,k G A Q,k G S S,k F M J,k G A S,k D Q D,k E E J,k F F S,k F G S,k I B O,k D Q M,k D Q O,k F Q S,k F Q T,k F T F,k F T G,k D K I,k G E R,k F I A,k F T I,k D K E,k A B F,k I E L,k D R J,k A Q Q,k D I B,k F I G,k I A J]), ([N F G J,P A B E,P I O Q,N G J M,P L Q S,P Q S T,N F J M,P E I L,P E G K,P F G K,P F G I,P F G O],[k A A A,k A A B,k A A K,k A A O,k B M M,k B T D,k D B T,k B J M,k A Q I,k B D T,k A A J,k F E G,k B J K,k G F G,k B D S,k E J A,k B A O,k G S S,k F D I,k G A S,k D S T,k D Q S,k F Q T,k F I B]),
  ([P B F G,P A B E,P E I L,P L Q S,P Q S T,P F G J,P J O Q,P F G O,N B E J,P F G I],[k A A A,k A A B,k A A K,k F I D,k F E G,k F E J,k E I L,k F R A,k F E O,k D S T,k F B T]), ([P D E I,N A D L,P A B F,P J O Q,P E F J,P F M O,P E F M,P L Q S,P Q S T],[k A A A,k A A B,k A A I,k A A K,k A A O,k B J M,k B D T,k E I L,k G B D,k A A J,k B J K,k B D S,k G A R,k A G S,k E J A,k E J R,k G S O,k G S S,k G E B,k G A T,k B T S,k F D F,k F B J]),
  ([N D E L,N A D I,P A B F,P D F J],[k A A A,k A A B,k A A K,k A A O,k F J I,k F J L,k A A J,k F B G,k E T Q,k B T Q]), ([N A D L,P A B F,N F I J,P J M O,P D F J,P J O Q,P E F J,P F M O,P E F M,P L Q S,P Q S T,P D I L],[k A A K,k B G F,k I E R,k A D A,k B O O,k I E S,k A B M,k E J R,k F A S,k G E L,k B T I])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P D E L,N D E I,P A B F,P E J K,N F I J,P J O Q,P J M O,P L Q S,P Q S T],[k A A B,k A A K,k B G F,k B J M,k E J R,k B O O,k A A J,k B J K,k G E L,k G E M,k B T I,k D I M,k F A S,k D R R,k D R T,k B Q A,k G F F]), ([N D E I,P A B F,P D F J,P E J K,N F I J,P J O Q,P J M O,P L Q S,P Q S T,P F G O,P D F G],[k A A A,k A A B,k A A K,k A A O,k I F A,k B D T,k A D T,k B O Q,k A A J,k B Q E,k I E S,k B D S,k E R K,k D T M,k B R M,k F D L]),
  ([N G O Q,P E F M,P J M O,P L Q S,P Q S T,N F G M,P F G I,N G J M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k B J M,k A L F,k I D S,k A Q L,k B D T,k A A J,k B B R,k B J K,k A K O,k A L S,k B D S,k E T Q,k B B S,k E T L,k E O R,k E M T,k I A T,k A T M,k B D Q,k D E Q,k D I L,k D J T,k D K R,k A O B,k A R D,k G B B,k G B G,k E R M,k I E K,k A D O,k B K F,k A D M,k B Q G,k B Q J,k F M O,k I E M,k D R A,k I E O,k E J T,k B B B,k D L E,k I E Q,k B L J,k I E T,k I F B,k D S T,k E I L,k E J A,k F R G,k G A Q,k G S S,k G S O,k G A S,k B S T,k B T S,k D R M,k F R A,k F B E]), ([P J O Q,P A B F,P F M O,P E F M,P L Q S,P Q S T,P D E I,P E F J],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k B J M,k I E R,k B D T,k E I L,k E T G,k G B D,k A A J,k B J K,k D S T,k B D S,k G A R,k B G Q,k A G S,k E T Q,k E J A,k A K K,k E J R,k G B I,k G S O,k G S S,k F O G,k G E B,k G A T,k A D O,k B T S,k D R M,k A D M,k F B E,k A B I,k F R A,k D R A,k B S T]),
  ([P A B F,N G K O,P E F J,N G L O,N G J M,N F G O,N F K O,P F M O,P E F M,P L Q S,P Q S T,P D E I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k G A L,k B J M,k I F E,k B D T,k G B D,k A A J,k B J K,k B D S,k E J A,k E T L,k G S S,k I A T,k G A T,k D J J,k D L E,k D R M,k A Q O,k A S E,k B B B,k B B G,k B T D,k D T G,k B A O,k F A M,k A B G,k E I F,k D Q R,k B S L]), ([N J O Q,P B F J,P E F M,P D E I,P I O Q,P D I K,N O Q S,P L Q S,P Q S T,N G J M,P E F J,N F G O,N F K O],[k A A A,k A A B,k A A K,k I D E,k D J K,k B J M,k B D T,k A A J,k A Q O,k A S E,k B J K,k B D S,k D I B,k E G O,k F G E,k I A J,k B K F,k E D M,k D K E,k D Q D,k D Q O,k F Q T,k F G T,k G E R,k F T F]),
  ([N F G J,P E I K,P Q S T,P L Q S,P D E I,P F G I,P J O Q,N I L Q,N J O R,N G J M],[k A A A,k A A B,k D I D,k B M M,k B D T,k G K K,k B D S,k F D G,k D T O,k D S T,k G K F,k F Q S]), ([P D E I,P E F M,P F M O,P L Q S,P Q S T,P F G I,N G J M,N O Q S,N F G M,N G L O,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k B J M,k A L F,k A Q L,k B D T,k E I L,k B J F,k G B D,k A A J,k B J K,k A L S,k B D S,k G A R,k E T J,k A G S,k E I T,k E T Q,k E J A,k E M T,k B G R,k E J R,k G B I,k G S O,k G S S,k G D R,k G D T,k A L M,k A T Q,k G A T,k B A K,k E Q K,k A T O,k A G O,k I F F,k A G M,k B L J,k B L L,k I F G,k I F I,k F E O,k F F S,k E D K,k E D M,k F O G,k F R Q,k B K F,k F E M,k D Q D]),
  ([N G I T,N G J M,P L Q S,P Q S T,N F G M,P J M O,P F G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k B J M,k G O R,k A Q L,k I D S,k B D T,k E T G,k A A J,k A A Q,k B J K,k B G Q,k E T Q,k A K O,k E T L,k B D F,k B F S,k A K M,k E O R,k I A T,k D F K,k D J T,k I E J,k G B I,k I F D,k G O S,k I F J,k A F T,k A G I,k B O O,k F E G,k A D O,k B O L,k E R F,k B L J,k B T D,k B Q G,k B Q J,k E Q R,k E O I,k B B B,k D A E,k D L E,k I F A,k I F B,k F F I,k B T G,k G L T]), ([N D E I,P J O Q,P D F G,P E J K,P J M O,P L Q S,P Q S T,P G K T,N F G M,N G K M,P F G I],[k A A A,k A A B,k A A K,k A I B,k B O O,k F E G,k E K A,k E R D,k B L J,k B T F,k B B O,k I F A,k F J F]),
  ([P J O Q,N G J M,P Q S T,P F G I,P L Q S,N F G M,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B J M,k I D S,k I F K,k B D T,k B J F,k A A J,k A A Q,k B J K,k B D S,k E T J,k E T Q,k A K O,k E D Q,k E F M,k E T L,k E M T,k B G R,k B F S,k A K M,k A D L,k B O I,k I A T,k A T S,k B A S,k B Q G,k I F D,k D J T,k G B D,k G B I,k A M K,k I F L,k E Q S,k E I L,k I F J,k G A R,k F A F]), ([N G J M,N F G M,P L Q S,P Q S T,P F G I,P J M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A Q L,k B J M,k I D S,k I F K,k I F M,k B J F,k A A J,k A A Q,k B J K,k E T J,k E T Q,k E D Q,k E F M,k E T L,k B G R,k A D L,k B O G,k B O I,k I A T,k B Q G,k B Q J,k E Q K,k I F D,k D J J,k D J T,k D L E,k A S E,k B B D,k E K L,k F K E,k E J T,k I B O,k E L T,k B T D,k I F J,k F E G]),
  ([P G J M,P L S T,P E G I,P J M O,N G I K],[k A A I,k A A K,k A A O,k G J S,k G K A,k A A J,k E Q L,k G S S]), ([P L Q S,P Q S T,P F G I,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B J M,k I D S,k B D T,k B J F,k A A J,k A A Q,k B J K,k B D S,k E T J,k A K O,k E T L,k E M T,k B G R,k A K M,k E O R,k I A T,k I F Q,k D L L,k I F O,k E D T,k G B R,k G F S,k A D L,k E J O,k E O T,k B Q I,k F F F,k G S S,k F J G,k B T L]),
  ([P F G M,P L S T,P D E I,P I M O,N E I K],[k A A I,k A A K,k A A O,k A A R,k B E O,k A A J,k A A Q,k G A A,k G A D,k B E G,k E J A,k G S S]), ([P D E F,P K L Q,P F G I],[k A A A,k A A B,k A A K,k A A O,k A A R,k E M D,k A A J,k A A Q,k E T Q,k E F J,k F J A,k G K T,k D G M])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P B D G,P K L Q,P A B D,P D G I],[k A A A,k A A B,k A A K,k A A O,k D O I,k E A T,k A A J,k G K T,k F B M,k E T Q,k D B J]), ([N I L S,N B D G,N G I L,P A B D,N D I J,P F G J,N E I K,P E F M,P D E I,P I M O],[k A A E,k A A K,k A A O,k A A R,k I D E,k D K O,k D E R,k A A J,k A A Q,k I F S,k G L O,k G S S,k D I K,k G A S,k G A T,k B T G,k A T D,k F E M,k D K E,k D Q D,k G L L,k F M K,k B R F]),
  ([P L S T,P A B D,P K L Q,P D G K,N B D G,P I L S,P F G J,P E F M,P I M O],[k A A A,k A A B,k A A I,k A A K,k A A R,k I D E,k B D T,k B F L,k E M D,k E R A,k E T L,k A A Q,k B D S,k B F K,k B O O,k E O J,k E I M,k E J A,k I F S,k G B D,k D I K,k A T D,k B M S,k B T T,k D K E,k A D E,k A F G,k F B I,k F E M,k D S Q,k F M Q,k B R F,k G L R,k G M E,k G T S,k F Q M,k D Q I]), ([N F M O,N F G M,P D G K,P A B D,P Q S T,P F G J,N L S T,P K L Q,N O S T],[k A A A,k A A B,k A A E,k A A O,k A A R,k D K B,k B F L,k E M D,k B T T,k D B A,k D I K,k D K A,k E T T,k A F G,k A I J,k I B G,k G M F,k F E M,k G T B,k D Q G,k F Q L,k F Q M,k D I F]),
  ([P F M O,P Q S T,P K L Q,P E F M],[k A A A,k A A B,k A A I,k A A K,k A A O,k B D T,k E R A,k G R D,k G B D,k A A J,k B D S,k B O O,k A O J,k E I M,k E J E,k G A T,k G T F]), ([P Q S T,P F G I,P J M O],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k I F R,k B D T,k A A J,k B I G,k D M L,k A A Q,k B D S,k E T Q,k I A R,k B I I,k B E Q,k A K O,k B F S,k E M D,k E R A,k G R D,k G R J,k I F T,k A K M,k B O O,k E O B,k E O F,k B K F,k B O I,k A G G,k E I M,k D K L,k G K A,k G K B,k D K Q,k I G F,k I G A,k D K A,k B Q S,k B Q T,k E L J,k D G L,k I G B,k I G D,k B J E,k I B G,k I G E,k G T B,k G A D,k E J E,k A O J]),
  ([P F G M,N E I K,P J M O,P I M O,P L Q S,N F M O,N E I J],[k A A G,k A A I,k A A K,k A A M,k A A R,k B E O,k B O O,k A A Q,k F T T,k G A A,k G A D,k B E G,k E I T,k F A I,k G R G,k D J T]), ([P M O Q,P A B D,P B D I,P D G K,P K L S,P L Q T,N K L Q,P G M O,N G J L],[k A A A,k A A B,k G K S,k G K R,k B D T,k F S O,k I A A,k D Q K]),
  ([N B D G,N L S T,P F G I,N F M O,N K L Q,P G M O,P B F G,N G J M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A R E,k B Q S,k A A J,k B G Q,k B M S,k D K A,k D L D,k A A Q,k A R G,k E T Q,k B I R,k I B B,k I B G,k A D E,k B F S,k B I Q,k B F O,k E L K,k E M E,k G S G,k B A S,k B F M,k D G L,k B Q T,k D T S,k F E M,k F J A,k B K F,k D Q F,k I G J,k F M Q,k A T B,k D J T,k B R E,k I B T,k D K D,k G L G,k G M S,k G T T,k D T R]), ([P A B D,P K L S,P B D G,P D G I],[k A A A,k A A B,k A A K,k A A O,k D O J,k E B A,k A A J,k G M G,k F B M,k E T Q,k D B J]),
  ([N L S T,N F M O,P F G I,P J M O],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k A S M,k I G G,k B D T,k G Q S,k A A J,k B T T,k D B A,k D E B,k D K A,k A A Q,k A S Q,k B D S,k E T Q,k I A M,k I B A,k I B G,k A I S,k B F S,k B J D,k B J E,k E M E,k E R B,k E S A,k G S G,k E T J,k D K B,k A I K,k B O O,k A R K,k E O D,k B G R,k A I A,k E I O,k D I S,k G K A,k I B R,k E T G,k I G I,k A F G,k D I K,k I G K,k E B S,k I G L,k A J O,k B K F,k B L A,k F L I,k E D G]), ([N A B D,P L Q S,P F G I,P M O Q,P A F M,P J M O,N G J M,P E F M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A R,k B K F,k B K I,k D M L,k A A Q,k E I L,k B E Q,k E F G,k I D R,k F L F,k A D E,k D I K,k F A R,k G K M,k E D D]),
  ([P D E F,P G M O,P M O Q,P K Q S,P E F J,P E F M,P F G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k E G T,k I F T,k E G O,k G Q S,k A A J,k B I G,k D M L,k A A Q,k B M S,k E T Q,k I A M,k I A R,k B I I,k G I I,k B E Q,k E F G,k E G E,k B J D,k B F T,k A S A,k F L F,k G K M,k A D E,k E T J,k D J F,k D S O,k E M R,k G K A,k B G T,k F K T,k D J B,k E L M,k E M G,k D G L,k F B I]), ([P D I L,N G I S,P K Q S,P B F G,N F J K,P I L Q,P A B D,P I L S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k D Q E,k E M R,k B E S,k A A J,k B I G,k B J D,k E T Q,k B I I,k E T J,k B F T,k B G T,k D J B,k E M G,k G M I,k F E M,k D G L]),
  ([N G I L,P E F O,P K Q S,P A B D,P B F G,P F G I,P E F J,P G M O,P J M O,P L S T,P L Q S,P L Q T,P M O S,P M O Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k I G G,k G L K,k G K M,k E T G,k E T L,k F E G,k B I G,k B J R,k D M L,k B F E,k G K S,k E I T,k B I I,k E T M,k B E Q,k B F D,k F T Q,k G B E,k G B F,k G K B,k I A S,k E E O,k B O M,k B O T,k D K F,k I G R,k B R O,k F K J,k F K K,k D Q K,k G D D,k G D L,k F S Q,k E B B,k G M I,k B Q T,k D B I,k F B M]), ([N F G M,P O R T,P J O S,P M O Q,P L S T,P A B D,P D G I,P F G I,P E F J,P J M O,P M O S,P E F M,P B F M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A Q F,k B G I,k I G G,k A F G,k B D T,k D I K,k A L L,k B G G,k B J L,k I B J,k B D S,k G K E,k A K M,k B J O,k I G Q,k E E L,k B O J,k I F Q,k I G S,k D O G,k E E M,k F G A,k B Q S,k G S I,k G S Q,k D Q M,k D Q O,k G K Q,k F R M,k E E Q,k D I D,k D I E,k I A K,k F T B])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N I L S,P I M O,P M O Q,N G J K,P F G M,P K Q S,P J M O,P M O S],[k A A A,k A A B,k A A G,k A A K,k A A R,k G S K,k G S I,k G S G,k B I S,k A A Q,k D L A,k B I B,k F T T,k B G T,k E E I,k E I L,k A D S,k B O R,k B R J,k G E O,k F J L,k E J Q]), ([N F M O,P F G I,P J M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I D E,k A S M,k I G G,k I G M,k B D T,k A T D,k B I G,k B M S,k B T T,k D B A,k D E B,k D K A,k D M L,k A A Q,k A S Q,k B J L,k E T L,k B D S,k D K E,k B I I,k I B J,k B E Q,k A K O,k A D G,k A I S,k A L S,k B J O,k I A T,k E M T,k A K M,k E O R,k D J T,k I F Q,k A D F,k A I L,k A R K,k I A S,k I G O,k A I A,k D I S,k B K B,k D L O,k B K A,k D J M,k D K B,k I G T,k A Q K,k E O O,k G A D,k E O I,k B D O,k I I A,k E A D,k E J A,k A R O,k B O O,k B O Q,k F E G,k E R E,k B T G,k D L A,k G G O,k E R L]),
  ([N D E I,P E L Q,P I L Q,N F J M,N F G M,P J M O,P M O Q,P F G I],[k A A A,k A A B,k A A K,k A A R,k I G G,k A D T,k B O O,k F E G,k A A Q,k E R A,k E R G,k B L J,k A K O,k D M M,k B R J,k E O R,k F J L,k B T I,k D R S,k F A S]), ([P G M O,P E I L,P A B D,P I L S,P E F J,P F G I,P F G J,P J M O,P M O Q],[k A A A,k A A B,k A A K,k A A O,k A A R,k I G G,k I I B,k E Q F,k A A J,k A A Q,k E T Q,k E O D,k E O M,k B F S,k G K M,k A O J,k A O I,k I I D,k A G S,k D R O,k E I T,k A G R,k D M M,k D Q E,k E M D,k E Q A,k I F T,k F E M,k B T O,k B L Q,k B L J,k G B I,k F B E,k E J F]),
  ([P E I L,P J K Q,P M O Q,P J M O,P A B D,P I L S,P E F J,P F G I,P F G J],[k A A A,k A A I,k A A K,k A A O,k A A R,k I G G,k I I E,k A A Q,k D I K,k D L M,k E O D,k I B J,k D K K,k E R E,k I B R,k B O O,k F T T,k E I T,k G R G]), ([N E I L,P M O Q,P F G I,P F G J,P F M O],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k I D G,k B D T,k G B D,k A A J,k A A Q,k B O I,k F J A,k I F T,k E M I,k I A R]),
  ([P D E I,P L Q S,P M O Q,N G J K,P J M O,P F G I],[k A A A,k A A B,k A A K,k A A O,k A A R,k I D S,k I I B,k E I L,k A A J,k A A Q,k E T Q,k B B D,k D G M,k I I G,k E I T,k G R G,k F T T,k D I K,k G K M,k G K Q,k E F G,k E O D,k B O I,k G S I,k G A R,k I B J,k G S O,k D L F]), ([P L Q S,P M O Q,N G J K,P J M O,P F G I],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k I D S,k I I B,k I I I,k B J F,k A A Q,k A D T,k B O O,k B O R,k F E G,k E T J,k A K O,k E R G,k A L K,k E O R,k B R J,k G E D,k B T I,k F J L,k D R S,k E J Q,k F A S,k B G T,k B L J,k D L A,k E O M,k E M G,k D L M,k I B J]),
  ([P M O Q,N G J K,P J M O,P F G I],[k A A A,k A A B,k A A K,k A A O,k A A R,k I G G,k I I B,k I I J,k A A J,k A A Q,k B J O,k D L S,k D M B,k D M M,k E T Q,k B J L,k E O B,k B F J,k I F T,k D G M,k D K O,k B K F,k B O F,k I I G,k I I F]), ([P J K Q,N A D E,P A B F,P E F J,P K Q S,P E J K],[k A A K,k A A O,k E Q E,k E J J,k A A J,k F B E,k E R O,k B T Q]),
  ([N K L S,N L S T,N M O Q,P K Q R],[k A A G,k A A M,k I B I,k I A T,k D M Q]), ([P D E I,P D F J,N M O Q,N G J K,P K Q S,P A B D,P J O R,P G M O,P F M O,P E F M,P I O R],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A M F,k E I L,k G B D,k A A J,k B I E,k A A Q,k G A R,k A G S,k E J D,k E K O,k E T Q,k B I F,k E M M,k G S O,k A G R,k G B M,k A L T,k D G M,k G B I,k B F T,k D R Q,k E J A,k D Q F,k F E M,k B L J,k I I L,k D L A,k I I M,k E J G,k E K K,k F B E,k B T O]),
  ([N O R T,P G M O,N M O Q,N G J K,P K Q S,P F G I,P A B D,P F M O,P E F M,N B D F],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A J,k A A Q,k E T Q,k A K O,k B B D,k D E L,k E O R,k A T I,k D L F,k A K Q,k D K S,k E Q G,k B Q K,k I I O,k A D T,k B O O,k B O S,k F E G,k E R B,k E R E,k E R J,k G F E,k D L A,k B R K,k B T J,k G F Q,k I I M,k F J L,k B L J,k D R T,k F A S]), ([N D E I,P L S T,P G M O,P O Q S,P I O Q,P J O Q,P F G I],[k A A A,k A A B,k A A K,k A A R,k E R S,k A D T,k B O O,k B O S,k F E G,k A A Q,k B A I,k E R I,k G F D,k A K O,k B E B,k B R K,k E O R,k F J L,k B T I,k G F Q,k D R T,k B L J,k F A S]),
  ([P L S T,P G M O,P F M O,P E F M,P O Q S,P F G I,N G J O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k E T L,k A T I,k G B D,k I A T,k D K R,k D L E,k I I R,k E I L,k E J A,k G A R,k G S M]), ([P G M O,P E F M,P F M O,P O Q S,P F G I,N M O Q,N G J K,P A B D,N B D F],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k G B D,k B I E,k B I L,k E T O,k A A Q,k B I F,k B I K,k B B D,k D E L,k D G M,k G B I,k B F T,k I I Q,k I I S,k A K Q,k I B G,k E J G,k E Q B,k E R B,k G S G,k F E J,k B T O,k G G B,k B O O,k B L J,k D R Q,k F B E])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N D E F,N M O Q,P F M O,P O Q S,P F G I,N G J K],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A T F,k A D O,k B K F,k B O D,k B O I,k D K G,k I I T,k A R F,k D L L,k F A I,k I A T,k G A S,k E R B,k E I O,k B O O]), ([N G J K,P F G I,P J M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k I G G,k I I B,k I I K,k B D T,k A A J,k A A Q,k D M R,k B I O,k E T Q,k A K O,k I J A,k B I K,k D E L,k D G M,k A F T,k A K Q,k E F Q,k F J A,k E I L,k E G O,k E M E,k E M G,k A S F,k I A T,k D J B,k D J J,k I I M,k E M L,k E M J,k G A Q,k G L S,k D I L]),
  ([N D I L,P D E F,N F J M,P F G I,P D F G,P O Q S,N J L S,N O Q R,P E M O],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A R,k F M L,k F M M,k E T O,k D J F,k D E D,k B K L,k B F S,k G I Q,k D M S,k F K G,k B Q J,k D D G,k F K L]), ([N E F M,P O Q S,P L S T,P F G I,P E M O,N G J M,P G J K],[k A A B,k A A G,k A A K,k A A M,k A A R,k B A Q,k E S T,k B O I,k A A Q,k B A O,k I A T,k A F R,k A K O,k A L E,k E F G,k E F L,k E F M,k E F S,k A F Q,k E I F,k A K M,k A Q L,k G M L,k G O O,k B S L,k A R D,k I J D,k D I L,k G L M,k D S Q,k E D E,k F B A,k F E I,k B L D]),
  ([P A B F,P E G K,P G J K,N G J M,N A D E,N B E F],[k A A B,k A A R,k A B I,k B A Q,k A A Q,k B A O,k E O I,k D Q R,k B T D,k B S L,k F A M,k E I F]), ([N M O Q,P L S T,P G J K,N G J M,P F M O,P F G I,N Q S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k B A R,k B J L,k D M R,k B D T,k E S T,k A A Q,k E S R,k B D S,k I A T,k A K O,k E O I,k B G Q,k D F K,k A K M,k A Q M,k B T D,k I J E,k A Q L,k A Q S,k F E G,k G B D,k A L S,k A M E,k E I L,k A G S,k E J A,k E Q J,k G A R,k E J M,k G S R,k G S M,k G B Q,k G A T,k D J J,k D K R,k A G O,k A M J,k D R M,k A S E,k A G M,k E E D,k E G O,k I J F,k B K F,k B L L,k D Q D,k F G E,k F G T,k D Q O,k F T E]),
  ([P E F M,P A B D,P F G I,P L S T,P B F G,P M O Q,P G M O,P L Q S,P D E L,P F M O],[k A A G,k A A I,k A A K,k G E D,k G B D,k F E G,k E J Q,k F S S,k E I T,k D Q O,k D K M,k F G A]), ([P F J K,P I L Q,P L Q S,P F G I,N F J M,P D F J,P D E F],[k A A B,k A A R,k E G O,k F K L,k A A Q,k B M F,k D S O,k F B B]),
  ([P A B D,P L Q S,P F G I,P F M O,P M O Q,N G J M,P L Q T,P G J K,P L S T],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A R,k B A T,k B A Q,k A T G,k D M L,k A A Q,k D K Q,k B E Q,k A K O,k E O I,k A K M,k A Q M,k B T D,k D A M,k A Q L,k D I K,k F E G,k D M S,k E J B,k B Q J,k A O G,k B Q D,k I J I,k A L B,k B O I,k B O M,k E F G,k E F L,k E I F,k G K M,k G M J,k B S L,k I J J,k G I A,k D D G,k F K G,k D Q E,k D S O,k F E I,k F B A,k B L D]), ([P L S T,P F G I,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k I G G,k I I B,k I J B,k B D T,k A A Q,k B J L,k B A Q,k B D S,k A K O,k E O I,k B J O,k B A O,k E M T,k A K M,k I F Q,k A Q M,k B M M,k I J G,k D I K,k I J K,k B K F,k B K J,k B K L,k F A R,k E F G,k E F L,k E F S,k G K M,k G G J,k E D D,k G M O,k F K K,k F M M,k D F D,k D F L,k G M I,k I B J]),
  ([N A B D,N F J M,P D E F,N Q S T,N L S T,P G J K,P F M O,P F G I],[k A A B,k A A I,k A A K,k A A O,k A A R,k I F T,k B A Q,k A A S,k B K G,k B K L,k A A J,k D J F,k A A Q,k D M M,k B A O,k E I F,k A K O,k E F G,k E F I,k E F L,k E F S,k A K M,k D K O,k G K A,k G M G,k G M M,k E G L,k B M J,k I B G,k F A Q,k D F L,k D K S,k F L T,k F M M,k E D F,k E D D,k F O A,k G G T,k G K J,k B L D,k I I M,k D M A,k D I G,k D J B,k E B O,k E E D,k F A L,k B M F]), ([P F J K,P I L S,P F G I,P A B D,N F J M,P D E F],[k A A B,k A A R,k E G O,k A A Q,k B S I,k A F R,k F E I,k A F Q,k D Q F,k D M S,k F K L,k B Q J]),
  ([P D I L,N F J K,N L S T,N K L S,P G J K,N G I L,P L Q S,P B E G,N E F M,P F G I,P A B D],[k A A I,k A A O,k A A R,k D K O,k D A B,k D E G,k I B G,k A A Q,k D Q F,k A F D,k D F L,k F E I,k B L D,k D Q T,k F B A,k D S O,k G D K,k G K J,k I I M,k D J B]), ([P D E F,P F G I,P J M O],[k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k I F T,k I G G,k I I B,k I J B,k I J L,k A A J,k B I G,k A A Q,k D M M,k B A Q,k E T A,k B I I,k A F R,k E F G,k E F L,k B A O,k B F S,k A F Q,k E I F,k D K O,k G K A,k G M G,k G M J,k G M M,k E F S,k B S L,k D J S,k I B G,k A R D,k G F L,k G F M,k A R B,k I J M,k D M S,k I J O,k B Q L,k A S E,k D D G,k D J L,k G M K,k G A J,k I J Q,k F K F,k F K G,k F K I,k F K M,k D I J,k D J D,k G I A,k B Q S,k G M Q,k I I M,k D O R,k D D T,k F O R]),
  ([N D I L,P E I L],[k A A I,k A A K,k A G R,k B R Q,k F F D,k A D S]), ([P B D I,P F M O,P E F M,P A B D],[k A A A,k A A B,k A A I,k A A K,k A A O,k B D T,k G B D,k A D T,k A A J,k B D S,k I J S,k D Q D,k D Q F,k G S S,k G A T,k A G M,k A G O])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N I L S,P I K Q,P F G I,P J M O],[k A A B,k A A K,k A A O,k A A R,k I G G,k I I B,k I J B,k I J L,k I J R,k A A J,k A A Q,k D K O,k B K F,k B O I,k G S S,k E O A,k E O I,k E O B,k G A T,k G J S,k D L S,k B T D,k F E G,k F G A,k F Q S,k D Q M]), ([N K Q R,P F G I,P J M O],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k I G G,k I I B,k I J B,k I J R,k B D T,k A A J,k B I G,k A A Q,k A D O,k B K F,k B O E,k B O I,k B D S,k B I I,k E O I,k A D M,k E O R,k G B D,k I J T,k E M T,k B Q F,k B Q I,k D K I,k A I A,k I K A,k A E F,k E J S,k G K A,k G K B,k A Q M,k B Q S,k B T D,k B Q T,k A Q L,k D I K,k E L J,k F E G,k E L Q,k D M M,k D R Q,k G A L,k E I T,k I J F,k G K J,k G K M,k B L L,k D J B,k D M A,k D M R,k F F A,k E I R,k E M O,k G A T]),
  ([N G I L,N L S T,P K Q R,N I L Q,P G J K,N B D G,P J M O],[k A A B,k A A G,k A A I,k A A K,k D G G,k D K M,k G K A,k I G M,k I J R,k B Q S,k B O I,k E L K,k F J K,k I I M,k E J Q,k G E D]), ([P F G I,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A R,k I I B,k I J B,k I J L,k I J R,k I K B,k G Q S,k A A J,k A A Q,k A D O,k B K F,k B O E,k B O I,k I A O,k E O I,k E O R,k G B D,k I J T,k B J D,k B Q F,k B Q I,k I J S,k E S S,k A I A,k B G T,k A E F,k E M R,k I K D,k E J S,k F J E,k G S G,k E J Q,k I I M,k G E D]),
  ([P E F M,P F M O,N M O Q,P K L S,N E G K,P K Q R,N E G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k G A L,k G A G,k B D T,k E R B,k E T L,k G S G,k E T S,k G B D,k B B S,k E T B,k B D S,k B O O,k B F L,k B G D,k D M Q,k E I O,k F S E,k G B I,k G Q M,k I B D,k G A T,k E J G,k B J K,k G R T,k B K J,k D M R,k D Q B,k E L F,k B Q R]), ([N B D G,P A B D,P K L S,N E F M,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k I K E,k B D T,k G S G,k B Q R,k B O I,k A A J,k B I G,k A A Q,k A Q B,k B M L,k D G F,k B D S,k E T Q,k A F R,k A J J,k B A G,k D S F,k E K S,k B F S,k D G M,k E I E,k B A F,k A B L,k A B O,k D F T,k D G D,k E L K,k E G B,k G R L,k B E M,k E L T,k E L G,k G F O,k G A I,k B M A,k B L S,k E K K,k E J G,k D D G,k B S S,k F E K,k F B F,k B L D]),
  ([P A B D,N E F M,P J M O,P K L S,P K Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k I K E,k I K G,k B D T,k B F O,k E T S,k B O I,k A A J,k A A Q,k A Q B,k B M L,k D A L,k D F Q,k D G F,k I G L,k B D S,k G S B,k B G D,k D G O,k F I R,k A T K,k B J D,k D D I,k E A A,k E S S,k E K K,k G J A,k B G T,k D O B,k E G J,k E S O,k B Q J,k G R G,k G F L,k B B S,k E T B,k G Q M,k D M Q]), ([P G K O,N G S T,P K Q R,N M O Q],[k A A G,k A A M,k B B S,k E T B,k G Q M,k D M Q]),
  ([N E F M,P K L S,P K Q R,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k I K E,k I K I,k B D T,k B F O,k G S G,k E T S,k B O I,k A A J,k A A Q,k A Q B,k B M L,k D F Q,k D G F,k B K J,k B K L,k B D S,k G S B,k B G D,k D G O,k E J G,k A T K,k B J D,k B F S,k E L K,k B M K,k E A A,k E S S,k B K Q,k B G T,k E B J,k E B M,k E S O,k F I R,k G R G,k A D D,k D D G,k E A E,k G J A,k D T D,k G Q K,k I K J,k F L T,k G F L,k A O S,k D F K,k B M Q,k I B M,k F A E,k D F M]), ([N L S T,P K Q R,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k I K E,k B D T,k E T S,k G Q S,k A A J,k A Q B,k D F Q,k D G F,k B D S,k B F L,k I A O,k D G O,k A T K,k B G Q,k B J D,k E S S,k B G T,k E S O,k G R G,k I I M,k E Q O,k G S G,k I K K,k B O K,k E I E,k E I G,k I K F,k A S M,k A T B,k D J T,k A S Q,k E T B,k F A I,k I B T,k A L S,k D E F,k D K D,k E A I,k E K S,k F A E,k B M D,k F I R,k D S G,k B K F,k F M D,k F B K,k B S B]),
  ([P I L S,P A B D,P E G K,P G I L,P L S T],[k A A A,k A A B,k A A D,k B A G,k E Q L,k E T L,k B A F,k B M I,k G M D,k D T K,k A M T]), ([P B D G,P A B D,P G K L,P E G K],[k A A K,k D O M,k A D Q,k A G J,k F E R]),
  ([N E G I,N F J M,N F G I,P I M O,P L S T,P A B D,P L Q R,P E G K,P F M O,P E F M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k G A G,k B D T,k E T F,k E T L,k B M I,k B S K,k D E E,k D E G,k G Q S,k A A J,k B D S,k B G Q,k I A T,k G B J,k A T K,k B J B,k A M S,k D T J,k F D E,k F F R,k I K O,k D T K,k D S R,k D S S,k D Q O,k B Q R,k G O D,k F O I,k F R K,k B F G,k D E I,k G R S,k D E K,k D J G,k D J I,k F T A,k G S F,k G T L,k I B O]), ([N F J M,P A B D,P L S T,P J M O,P L Q R,P E G K,P E F M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I J L,k B D T,k E T F,k E T L,k A A J,k A A Q,k A Q B,k B T B,k D F Q,k D F R,k D G F,k B D S,k B G Q,k I A T,k A K S,k B E D,k E S O,k I K M,k A T K,k B J B,k E Q K,k G R G,k G S O,k G S S,k I K O,k D J T,k D I D,k D G A,k B Q R,k G A T,k I J T,k I K Q,k F J J,k E I B,k E J O,k E J Q,k B O K,k G D A,k G B T,k G E J,k B O O,k D I B,k D J J,k D R M,k G R S,k A S E,k F A M,k G E G,k B L L,k D G J,k F G E,k F G T,k D Q O,k F T F]),
  ([P A B D,P E F M,N G K O,P L S T,P L Q R,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I J L,k B D T,k E T L,k A A J,k A A Q,k B T B,k D F Q,k D G F,k B D S,k I A T,k E S O,k A T K,k G R G,k D J T,k G A L,k I K R,k G F L,k E F S,k F E S,k B O F,k E J L,k G B O]), ([P E F M,N G K O,P L S T,P L Q R,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k I J L,k I K S,k B D T,k E T F,k E T L,k A A J,k A Q B,k D F Q,k D G F,k A A S,k B K F,k B K G,k B D S,k B G Q,k I A T,k E T Q,k E S O,k A T K,k B J B,k D G M,k G R G,k E I F,k D J T,k B L E,k F O G,k G A L,k E D K,k F F R])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N B D G,N D L O,P D E F,N O Q R,P G J O,N D L Q,N F J M,N A B D],[k A A R,k B K Q,k A A Q,k F R M,k F A L,k D J J,k B M F,k F O F]), ([P E G K,N A B D,P D E F,N F J M,P L Q R,P D E G,P J M O,P L S T,P B E G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k I D E,k I J R,k B D T,k E T F,k E T L,k A A S,k B K I,k B K L,k A A J,k A Q B,k D F Q,k D F R,k D G F,k B D S,k B G Q,k I A T,k E I L,k E T Q,k E S O,k A T K,k B J B,k B L F,k D G M,k G R G,k A M T,k F F R,k E E F,k D F K,k A M L,k E E G,k E D K,k E D L,k E E K,k F O J,k G S O,k G S S,k B K T,k D E M,k D G A,k I L A,k E E E,k E B I,k B M I,k F I R,k F L Q,k F B R,k D D O,k G O D,k D R K,k G R S,k G S L,k F I L,k D F O,k F R T]),
  ([P B D G,P D G K,N F J M,P L Q R,P D E F,P E M O,N F G I,P L S T,N A B D,P D G L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I D E,k A E G,k E B R,k B D T,k E T L,k D F Q,k D G F,k B K L,k A A J,k D J F,k B D S,k I A T,k A J I,k E D I,k A T K,k F O D,k B K T,k E D E,k G S S,k D G A,k E B I,k B M D,k F I R,k F L Q,k F B Q,k D D O,k G O D,k D R K,k G R S,k G S L,k F I L,k D F O,k F R T]), ([N A B D,N G K O,P L Q R,P L S T,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I J L,k I K T,k B D T,k E T L,k G Q S,k A A S,k B K F,k B K G,k B K L,k A A J,k A A Q,k A Q B,k B T B,k D F Q,k D F R,k D G F,k B D S,k I A T,k B B K,k B L D,k E T Q,k E S O,k A T K,k A F B,k D G M,k G R G,k E D R,k E E F,k D F K,k G F L,k F L T,k F M E,k I L B,k I L D,k A B E,k B K O,k B K Q,k F A L,k B L M,k E L E,k B M F,k G S O,k G S S,k G A K,k D E M,k D G A,k D J J,k F G F,k F R M,k E D L]),
  ([P B D L,P B E J,N A D G,N E F M,N B D I,P E F J,P J O Q,P G J O,P J M O,P L Q R],[k A A D,k A A G,k B M D,k E D L,k A E F,k F R M,k F B F,k F E K,k B L D]), ([P B E J,P J O Q,P L Q R,P G J O,P G I K,N A D G,N E F M,P E F J,N B D I,P J M O],[k A A A,k A A B,k A A D,k A A G,k I L F,k B D T,k B D S,k F G F,k F E Q,k B L D,k F B F,k F B L,k F R M,k F D K,k D S S]),
  ([P E F J,N G K Q,N J O R,N E J M,P L Q R,P G I K,N A D G,N E F M,N B D I,P J M O,N O Q R],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A R,k I K E,k A T F,k B D T,k B O I,k A A Q,k A Q B,k B A Q,k G L A,k B D S,k E G O,k A F R,k D I D,k B A O,k A S F,k E I B,k D J J,k B S K,k I L G,k B L G,k B S T,k D Q R,k G D E]), ([N B D G,N G K O,P K Q R,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I D E,k B R A,k I K E,k I K L,k B D T,k B Q R,k A A J,k B I G,k A A Q,k E L R,k D A L,k D F Q,k D F R,k D G F,k B J Q,k E T L,k B D S,k B I I,k A I F,k E L E,k E T K,k I A T,k A T K,k E K Q,k G S O,k G S S,k B G T,k A T A,k D G A,k I K T,k I L E,k A J E,k D S D,k A L B,k A M D,k B O I,k D Q D,k B O M,k B Q B,k E F S,k E I B,k E J L,k G F L,k A L R,k I L I,k B S I,k D D O,k D D R,k F A O,k G R S,k G G I,k B L G,k D F F,k A O M,k F G R,k F F T,k D Q L,k D Q O,k F R K,k F T F,k D E J]),
  ([P F J O,N F K Q,P J O Q,P A B D,P F K L,N B D J,N F J M,N F G S,N D G K,N G K O],[k A A K,k F M A,k A A J,k B Q J,k G J D,k D O E,k B S E,k F O K]), ([N D L S,P D I L,P I J O,N E F J,P J O Q,P A B D,N B D J,N F J M,N D G K,N G K O,P K Q R,P D E F],[k A A B,k A A G,k A A I,k A A K,k A A R,k B E A,k A A J,k A A Q,k D D L,k F S R,k A R S,k G J G,k I L K,k D D R,k G S O,k A K D,k A K E]),
  ([N B D I,P J O Q,P L S T,P I J O,P K Q R,P A B D,P D F G,P B F G,N F J M,P B D G,N E F J,N D G K,N G K O,P D E F,N D I J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A R,k A E K,k B R I,k E T S,k B R Q,k A A J,k D M L,k B D S,k D D J,k I L L,k B E Q,k A K A,k D Q O,k A E I,k A E T,k F K E,k B Q J,k A E D,k A E E,k D O B,k D O D,k B T M,k G J G,k G J O,k F O K,k G S O,k B S E]), ([P I L S,P A B D,P L S T,P D F G,N F J M,P F J K,P G I L,P B D I],[k A A B,k A A E,k A A I,k A A R,k E A K,k D Q F,k D M L,k F K L,k B E Q,k B Q J,k D O D,k F B D,k G J O,k D A Q]),
  ([N G K O,P K Q R,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I D E,k I K E,k I K L,k I L J,k B D T,k E T S,k A A J,k A A Q,k A Q B,k B T B,k D A L,k D F R,k D G F,k B J Q,k E T L,k B D S,k B G D,k D G O,k E T K,k I A T,k A T K,k B F S,k E B K,k B G T,k A J A,k I K T,k I L E,k B O I,k D O G,k D O M,k I K O,k E F S,k F I R,k G A M,k G F L,k D D G,k B O T,k F L S,k D F F,k I L M,k D Q D,k I L O,k G S O,k G S S,k G S T,k D D R,k D B F,k F Q E,k G G I,k B S E,k E A O,k F B K,k A D I]), ([N I L S,P J O Q,P A B D,N A G K,N F J M,P K Q R,P G S T,P F M O,P D E I,P L S T,P G L S,N D G K,N F G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A R,k I D E,k B D T,k D B S,k D F R,k E T S,k G S T,k I A L,k A A J,k D J F,k B J Q,k B D S,k B G A,k B E L,k D G B,k G S J,k G S O,k E T K,k B F S,k A D I,k A J F,k B G T,k F B K,k B M D,k B S A,k B S E,k D S K,k A K F,k F J T,k F Q A,k G A T,k E A R,k B O I,k F D Q,k E G J,k F I R,k G J G,k D D G,k F O K,k F K E,k A E E,k B Q J]),
  ([P I L S,N F J M,P A B D,P D F G,P L S T,P G L S,P F M O,P G I L,P D E I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k E L E,k E J A,k A A J,k D J F,k D M L,k B M D,k G B D,k E T Q,k B E Q,k D S K,k B O I,k B F S,k F I R,k D D G,k F K E,k I L O,k B Q J,k A E D,k D O D,k B T M,k G J O]), ([N F J M,P A B D,P G L S,N E G L,N D G K,N F G I,P L S T,N A G K,P K Q R,P G S T,P F M O,P D E I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k E T L,k D A L,k E T S,k D G F,k A A J,k I A T,k B G D,k A M M,k I L S,k G S S,k I L R,k D E F,k D F F,k D J J,k A J F,k A O O,k A S F,k B M D,k F T M,k D S K,k A L S,k F K A,k A L R,k B O T])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P A B D,P K Q R,P J M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I D E,k I K E,k I K L,k I L Q,k B D T,k E T S,k G Q S,k A A J,k D M L,k A A Q,k A Q B,k B M L,k D F Q,k D G F,k B J Q,k B D A,k E T B,k B D S,k B G D,k G K O,k E A M,k E L Q,k E Q R,k G O G,k G R A,k A Q A,k E T K,k B B T,k B F S,k A M Q,k B O L,k B D K,k E A B,k B G R,k B G T,k A M G,k E I J,k E I K,k B D J,k E S O,k B O O,k G R G,k D J T,k I L T,k A S D,k A S L,k G B K,k G F O,k G F T,k G G E,k B O F,k E A Q,k E L T,k E G J,k A D J,k F E A,k A J J,k F J S,k G J D,k G J F,k G J G,k F B K,k B Q R,k G A F,k G D B,k B S A,k B S E,k D Q B,k B O T,k A K F,k F S L,k F K A,k F D Q,k A O M,k D F F,k F I E,k F O K,k B L O,k A E E,k A B J,k B Q I,k F D R,k E K I,k F K D,k G S S,k B T L]), ([P K Q R,P J M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I D E,k I K E,k I K L,k I L Q,k I M A,k E T S,k A A J,k A A Q,k D F Q,k D G F,k B J Q,k E T B,k B K F,k B K J,k B K L,k B G D,k E L Q,k G O G,k E T K,k B F S,k B K R,k B D K,k B G R,k B G T,k E B R,k B D J,k E S O,k A J J,k F K A,k E G J,k G R G,k F I R,k G J F,k D F K,k A L O,k D D G,k F L M,k F M E,k D D S,k F K E,k E F D,k B K M,k F G G]),
  ([P F J M,P B D I,P D E M,N I K O,P L S T,P J M O,P D E F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k G F R,k I J L,k I M B,k B D T,k A A J,k A A Q,k A Q B,k D G A,k D G F,k B I J,k B D S,k A Q A,k A T K,k E G K,k E F S,k B M E,k G F L,k E F B,k G O G,k G O K,k A F K,k D T B,k B L M,k G I D,k D R I,k D F K,k F G I,k F M I]), ([N D G K,P L S T,N I L S,P J M O,N A B D],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k I D E,k I J L,k B D T,k B K F,k B K L,k A A J,k A Q B,k D F Q,k B D S,k E T Q,k G S S,k D G M,k D G A,k A J M,k A J F,k A J A,k F I R,k B K T,k I M D,k D D O,k G S L,k D F O,k A O T,k F L T,k F M I,k E F B,k G O G,k F G I,k A F K,k D R I,k B L M]),
  ([P E F J,P G I K,P G J K,N I L S,N J O R,N A B D,N K Q R],[k A A A,k A A B,k A A D,k A A K,k A A O,k B D T,k B K F,k A A J,k B D S,k E G O,k F I R,k E T A,k A R J,k D J B,k D S D,k E K R,k A S F,k D I O,k G S I,k A B B,k I A R,k D J L,k F R J,k B L M,k I B J,k F G F,k E D M]), ([P L S T,N I L S,P J M O,N A B D],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k I J L,k I M B,k I M E,k B D T,k B K F,k A A J,k A A Q,k A Q B,k D F Q,k D F R,k D G F,k B D S,k E L Q,k E T Q,k G S S,k G S O,k A T K,k I L E,k D G M,k D G A,k E F S,k I M F,k G F L,k B M F,k D D O,k F A L,k G R M,k E B L,k B F A,k I A R]),
  ([N I L S,N A B D,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k I K E,k I M B,k I M G,k G S G,k A A S,k B K F,k B K J,k B K K,k A A J,k A A Q,k A Q B,k D F Q,k D F R,k G T I,k D L J,k I B G,k E J L,k G S S,k G T J,k G S O,k D G Q,k E F S,k D L R,k D G A,k D F G,k I M F,k A O M,k B L B,k D D Q,k F K A,k G F L,k E L T,k G O G,k G F O,k E D S]), ([P F J M,P F K L,N A B D,P J M O,P F J K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k I K E,k I M B,k I M I,k B D T,k G F T,k B K F,k B K L,k A A J,k A A Q,k A Q B,k D A L,k D G F,k B I J,k B E S,k B D S,k G I J,k E G L,k E S F,k A Q A,k D L Q,k B J D,k A T K,k B A F,k D G M,k B M E,k E S E,k E F S,k E G B,k F A L,k B G R,k G F L,k G F O,k E B K,k G O K,k B D F,k E B Q,k E F D,k A J A,k D T B,k F K E,k B K T,k G I B,k G I D,k B K M,k F G I,k I A R,k D F K,k D M Q,k E B G,k F G G,k F M I,k F M M,k B L T,k F L M,k E D D,k G J F,k G R R,k D S A,k G Q O]),
  ([P O R T,N L S T,P F J K,P G K O,P D E F],[k A A B,k A A O,k A A R,k G Q L,k I B G,k A A Q,k G J A,k E G J]), ([N L S T,P G K O,N A B D,N D G I,P F J K,P B D I,P I K Q,P J M T,P J M O,N F J M],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k D B B,k B K F,k B K L,k A A J,k A A Q,k I M K,k B I O,k E S F,k G O K,k D F L,k G T K,k E G G,k F L Q,k F M M,k F M R,k G I B,k E F A,k I A R,k E D D,k G R G,k G T G,k B J K,k D M R,k B I K,k E D B,k F M I,k E S K,k F F B,k F J B,k B L A,k A I S,k A I R]),
  ([P G K O,P F J K,P J M O,P B D G,N A B D,P I K Q,P J M T,N F J M],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I K E,k I M B,k I M I,k B K F,k B K J,k B K L,k A A J,k E T B,k B D A,k A A Q,k D F Q,k D G F,k E G O,k G O G,k G O K,k B B T,k E B J,k B M F,k E G G,k E B T,k B M D,k G I B,k F M T,k I A R,k B K T,k I M L,k D S K,k E D E,k G Q J,k F K A,k F M M,k D T D,k D F D,k D F K,k D F L,k G J B,k I D D,k I B J]), ([P L S T,P F J K,N A B D,N G K O,P J M O,P B D G],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k I J L,k I L E,k I L Q,k I M G,k G Q S,k B K F,k B K I,k B K J,k B K L,k A A J,k A A Q,k D G F,k B B K,k E J A,k B A G,k G Q E,k G Q J,k D F A,k B A F,k E G I,k E G J,k E B R,k G I B,k F K A,k F M E,k I A R,k D F D,k D F L,k E S Q,k G J B,k I B J]),
  ([P K L Q,N L S T,P G J K,P B E F,P D E M,N G K O,P F J K,P G K L,P B D G],[k A A B,k A A O,k A A R,k E B L,k G I B,k A A Q,k F L T,k E E A,k D F L,k G O J,k I B G]), ([P O R T,N G K O,P D E F,P D E M,P J M O,P F J K,P A D G,N L S T,N K L Q],[k A A A,k A A B,k A A D,k A A I,k A A O,k A A R,k I J R,k I L Q,k B D T,k I B B,k I B G,k A A Q,k D F Q,k D G F,k B I J,k B D S,k G J A,k A T K,k E G J,k D S G,k G Q I,k F L T,k G R G,k D F K]),
  ([N E F J,N A B D,P J M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k I K E,k I M B,k I M I,k B D T,k A A S,k B K F,k B K L,k A A J,k D M L,k A A Q,k A Q B,k D F Q,k D G F,k B D S,k B L B,k E T Q,k G R A,k B A G,k A T K,k D D I,k D G M,k D D K,k B A F,k E D R,k A R S,k E D S,k D I G,k I M J,k B M F,k D D O,k D D Q,k F A L,k G R K,k E B J,k I M M,k B M D,k B B J,k I M O,k I M Q,k I A R,k I M R,k D F L,k F L T,k F M E,k F B Q,k F I I,k D S J,k D R K,k D I I]), ([N A B D,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k I K E,k I M B,k I M I,k I M S,k B K F,k B K I,k A A J,k A Q B,k D F Q,k D G F,k E G O,k F I R,k E I L,k B I O,k E T Q,k D J B,k D S F,k E B J,k E L E,k A L G,k D G M,k A B B,k B K Q,k E G L,k B L M,k E L J,k E L M,k I A R,k B I K,k E E T,k D I R,k G R G,k B J K,k D M R])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N O R T,N M O Q,P J K Q,P G J K,N L S T,P F M O,P E F J,P Q R T,P D G I,P G I L,P A B D,P D E G,P I J O,N I L Q,N F J O,N F I O],[k A A A,k A A K,k A A M,k A A O,k A J J,k A S O,k D J L,k D J A,k A A J,k B I E,k A J I,k G R O,k B I O,k E L G,k E M M,k G S O,k G R E,k B J I,k D Q F,k D S F,k E I E,k B J K,k F E L,k A B L,k G A G,k G A I,k D M R,k B L D,k B L S,k B I K,k E J J,k E L M,k B S S,k F B F]), ([N I L Q,P D E J,P J M O,N L S T,P J K Q,P E F J,P D G I,P D E G,N F J O],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A O,k I K E,k I M B,k I M T,k G R F,k A Q B,k D F Q,k D F R,k D G F,k B I J,k D G M,k G R G,k A R M,k D O G,k D J T,k D M Q,k I O A,k I B G,k E J G,k I K G,k G B I]),
  ([P D E F,P E F J,P J M O,N L S T,P J K Q,N F J O,P D F J],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A G B,k I J R,k I M T,k B D T,k F I R,k G Q S,k A A J,k A A Q,k A Q B,k D G F,k B D S,k E T Q,k I A M,k A F R,k D O G,k B F S,k D G M,k B J D,k I O B,k E S S,k B A D,k D S E,k E I D,k E L B,k B G R,k I A R,k E J F,k E K R,k E L J,k B S S,k D E F,k F E K,k F B F,k G T F,k B L D,k E L I,k G B I,k I B R,k D K A]), ([P I L Q,P I L S,P J M O,P I O R,P E J K,P G Q S,P E I L,P D E I],[k A A B,k A A D,k A A I,k A A K,k A A O,k I K E,k I M T,k D R O,k E I T,k F Q G,k A A J,k A Q B,k D G F,k D O T,k E R O,k I A R,k B Q R,k D G M,k E J F,k E L G,k E Q M,k B L S,k B L R,k G A I,k E I D]),
  ([N O R T,P J K Q,N L S T,P E F J,N F J O,P J M O,P E F M],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k D J L,k I K E,k I K L,k I M T,k A A J,k D K A,k D M O,k B G K,k A Q B,k D F Q,k D F R,k D F S,k D G F,k B I J,k E T Q,k G B D,k I J T,k G Q T,k A R M,k E F E,k E R J,k G S O,k G T D,k B E F,k D G M,k G B I,k I J S,k A E J,k B O O,k B A G,k B R S,k A G Q,k D R Q,k F S E,k B A F,k B A L,k I O E,k G R G,k G R M,k D M Q,k E J Q,k G E I,k B L R,k I O A,k B Q R,k D O R,k D Q B,k F O T,k G Q O]), ([N I L Q,P O R T,P I O Q,P E F M,N L S T,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k I K E,k I K L,k I M T,k B D T,k G R D,k G R F,k I B G,k A Q B,k D F Q,k D G F,k B I J,k B D S,k I B B,k E R B,k G S G,k D G M,k G R G,k A T K,k B J K,k B O O,k E Q O,k D J T,k D M R,k B O K,k G B D,k E I E,k E I G,k F S E,k G A G,k G A L,k E L F,k G Q L,k B Q R,k D Q B]),
  ([N K L Q,P B D G,P A B D,P D F K,P K L S,P G I L,P I L Q,P O R T],[k A A G,k A A O,k E S O,k I B B,k D J R,k G Q I,k F S G,k D Q B]), ([P B D G,P O R T,P A B D,P D F K,P K L S,P G I L,P I L Q,P G Q S],[k A A A,k A A B,k A A D,k A A I,k A A O,k B A D,k I O I,k D O T,k G T B,k G Q S,k E T R,k E T G,k F Q I,k F Q J,k D J Q,k B R T,k I B R,k F B K,k E A L]),
  ([N F J K,N L S T,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k I K E,k I K L,k I M T,k A R J,k G Q S,k A A J,k B I G,k A Q B,k D G F,k D J B,k D I O,k E T Q,k I A M,k B I I,k B E K,k A S F,k D A S,k D D I,k D G M,k B J D,k G G D,k I O D,k E S S,k A D O,k B O I,k B G R,k B Q L,k I O F,k I B G,k I O G,k G O J,k G T B,k B A D,k I O J,k B Q R,k E L B,k E L I,k I B R]), ([P O R T,N L S T,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k I K E,k I M T,k I O K,k B D T,k I B G,k B M L,k D A L,k D G F,k B D S,k E K K,k E Q B,k G J A,k A T K,k B O F,k D O B,k E A A,k I M K,k B Q J,k G F L]),
  ([P D G I,P I L Q,P F J K,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k I K E,k G Q S,k A A J,k A A Q,k B M L,k D G F,k I A M,k A J J,k B A D,k D S E,k E L B,k B J D,k B A A,k A B O,k I A R,k E S E,k E K J,k E Q A,k B G R,k B M A,k B O F,k E L T,k E G A,k G F O]), ([P F G Q,N F G K,P J M O,N D F J,P D E F],[k A A D,k A A K,k A A O,k A A R,k I K E,k I M T,k A A J,k A A Q,k D A L,k E G G,k D O A,k G O K,k B Q J,k G F L]),
  ([P B D F,P L Q S,P I L Q,P D F G,P A B D,N A G I],[k A A I,k D O B,k F B D,k G I T,k D A R]), ([P I L Q,P F J K,P J M O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k I K E,k I M T,k I O M,k B D T,k B E R,k A A J,k D M L,k A Q B,k D A L,k D F R,k D G F,k B Q R,k B D S,k B E Q,k A Q A,k B E D,k B A D,k A D R,k A T K,k B A A,k B A J,k F I S,k D O Q,k D O S,k A M G,k F K B,k F K E,k B O O,k F M S,k A O G,k B Q D,k A G K,k F T M,k B O F,k I O O,k G I B,k I A R,k E A J,k I O Q,k B Q I,k B Q J,k E K G,k G F T]),
  ([P F J M,P D E F,N I L Q,P J M O,P D F I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k I J R,k I M B,k I M T,k B D T,k G R D,k G F T,k A A J,k B I G,k A A Q,k D F Q,k D G F,k B I J,k B D S,k B G S,k A I O,k G R G,k A T K,k B G R,k A I M,k D M Q,k E F S,k D I G,k G F L,k B B R,k G O G,k E G B,k G F O,k B D E,k E L T,k A J G,k F J Q,k F K D,k B Q R,k D D B,k D D D,k G R Q,k G S S,k G Q O,k F S F,k D Q B]), ([P D E F,N B D F,N L S T,P J M O],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k I J R,k I K L,k I M T,k I O K,k A A J,k A A Q,k A Q B,k B M L,k D F Q,k D G F,k E G O,k I O R,k B I O,k A Q A,k G R G,k B Q I,k I O S,k A L S,k B M F,k B Q J,k B S I,k D D O,k D D Q,k A L R,k A D B,k F K E,k F K L,k G R K,k G T G,k G T J,k B J K,k B A G,k D Q F,k D T I,k D M R,k B A F,k B I K,k D O R,k E K M,k B Q R,k D F D,k D S F,k E L A,k F A O,k D E F,k B L G,k E M O,k F E T])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N F J M,N B D F,P J M O,N L S T],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B Q J,k I K E,k I M B,k I M T,k I O K,k I O L,k I O T,k A A J,k B I G,k B T B,k D F Q,k D G F,k B I J,k E K K,k F J I,k I O R,k D K A,k D L R,k B O F,k B O I,k I B F,k G R G,k E J O,k F T Q,k I J T,k D J I,k D M Q,k G D A,k G R K,k G R M,k B O O,k B J I,k E J Q,k B J K,k G E A,k D M R,k D M A,k E I R,k G A T,k E M O,k E S K,k G S R,k F F A,k F T L,k D R Q,k B L L,k E I E,k F A M]), ([N B D F,N L S T,P J M O],[k A A B,k A A D,k A A I,k A A K,k I K E,k I O K,k I O L,k I O T,k I Q A,k A A J,k B T B,k D L R,k B O F,k F T M,k G B S,k E Q S,k E J O,k G F O,k F F E]),
  ([N L S T,P J M O],[k A A B,k A A D,k A A K,k A A O,k A A R,k I K E,k I K L,k I M T,k I O K,k I O L,k I Q B,k A A J,k B T B,k D A L,k D F Q,k B I J,k A R T,k I O R,k B J T,k A D O,k B I O,k A E B,k D M T,k D O B,k A R S,k G R G,k B J S,k D I J,k G J F,k D O E,k D M Q,k D O R,k F L O,k F J S,k D B R,k G A F,k G R M,k B O T,k B J I,k F K A,k B J K,k D F D,k D M R,k G J B,k B I K]), ([P F J M,P B D F,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k I D E,k A S Q,k I K E,k I M B,k I M T,k I Q D,k G Q S,k A D O,k A A J,k B T B,k D A L,k D F Q,k D G F,k B J Q,k G G E,k E T Q,k A E B,k D M T,k D O B,k E T K,k D O E,k A S F,k B F S,k G F O,k G J F,k B G R,k I O R,k D O O,k F L O,k E A Q,k F J S,k A D J,k F D M,k G A F,k F B K,k B O T,k B R S,k B S D,k F J M,k G R M,k D F D,k G J I,k F O O]),
  ([P J K Q,N F L Q,P A B D,P B D F,P G I L,P L Q R,P F J K,N F G L],[k A A D,k A A G,k A A M,k A A O,k A A R,k G G K,k G I F,k B I G,k E A R,k B I I,k A D J,k F D M,k B F T,k F B K,k F O O,k B R S]), ([P B D F,P J M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k I K E,k I M B,k I M T,k I Q E,k B D T,k A D O,k A A J,k D M L,k B T B,k D A L,k D F Q,k D G F,k B I J,k A A T,k E T Q,k G R A,k A E B,k D M T,k D O B,k B F S,k D O G,k G J F,k F I R,k A L S,k D D G,k D D K,k D D O,k A L R,k D R B,k I O R,k A R S,k B O T,k G R M,k D O E,k G J I,k D A T,k F L L,k I Q F,k D F F,k D F D,k F K A,k D O Q,k D O R,k G G L,k G I K,k B T S,k I A I]),
  ([P D G I,N A G I,P A B D,P L Q S,N E J M,P I K Q,P B E F,N F G I,P E J K,P L S T],[k A A B,k A A D,k A A I,k A A K,k A A O,k A B R,k D B S,k B O A,k A A J,k A B S,k E L E,k F A O,k G S S,k B L G,k B M T,k F F T,k F R J,k D Q M]), ([N D G I,N G L S,N J K Q,P D F J,P I K Q,N E F J,P G K L,P A B D,P F J K],[k A A D,k A A K,k A A O,k F J B,k B Q R,k A A J,k G M T,k D O M,k G O G,k I A I,k F M A,k D D R]),
  ([P D G I,P I K Q,P L Q R,N F G I,P A B D,P L Q S,N E J M,P B E F,P E J K,P L S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k I Q I,k B D T,k D G F,k A A J,k B D S,k E A K,k G S S,k D G A,k F D K,k F R J,k D S S]), ([N E F J,N J K Q,P L S T,P D F J,P A B D,P F J K,P L Q R,N F G I,N K Q R,N F J M],[k A A B,k A A D,k A A G,k D F D,k D L A,k A L S,k B S I,k D D O,k F K E,k D F Q,k B J G,k B A Q,k A L R,k G R K,k B A O,k I Q K,k B M D,k I Q J,k D S K]),
  ([P L Q R,P F J K,N F J M,P J M O,N F G L],[k A A B,k A A G,k A A K,k A A O,k I K E,k I M B,k I M T,k I Q D,k I Q G,k A A J,k B Q J,k F K E,k E M A,k G G K,k I Q L,k E G O,k F T M,k B O I,k I K R,k I K S,k B O L,k G O G,k E I J]), ([P F J K,N F J M,N F G L,P J M O],[k A A A,k A A B,k A A D,k A A K,k A A O,k I K E,k I M T,k I O R,k I Q D,k I Q G,k I Q M,k A A J,k D F Q,k G R D,k B Q J,k D I I,k G R M,k I A R,k F K E,k B T R,k F T D,k F G E,k D Q O]),
  ([P D G L,P G L Q,N F J O,N F G I,P J K Q,P L S T,P A B D],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k D O Q,k B D T,k D F R,k D G F,k A A J,k B Q R,k B D S,k E L E,k G S I,k G S O,k G S S,k D J L,k D G A,k I B J,k E K R,k E M B,k I A R]), ([N I L Q,P E F M,N E I K,N L Q R,P J M O],[k A A D,k A A O,k I K E,k I M B,k G R R,k D F Q,k B I J,k G A T,k G R G,k D J T]),
  ([P L Q S,P B D G,P A B D,P J K Q,P D F G,P L S T,N F J M,P G I L,P D E I,P I L Q,P G L Q],[k A A A,k A A D,k A A K,k A A O,k A A R,k B J J,k B F A,k E A J,k E S Q,k G O A,k A A J,k G Q I,k F B K,k I L S,k E T Q,k D Q B,k D K A,k B R T,k I B J,k F S J]), ([P I L S,P K L Q,P A B D,P B D G,P G I L,P L S T],[k A A A,k A A B,k A A D,k A A K,k A A O,k E A K,k G Q E,k A A J,k F B K,k D Q A,k E T Q,k F Q J,k B R T])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N L Q R,N F J M,P J M O,N F G L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k I D E,k I K E,k I M B,k I M T,k I Q D,k D I I,k I Q O,k B D T,k A A J,k A Q B,k D A L,k D F Q,k D G F,k D J B,k B D S,k E T Q,k A T K,k A S F,k B F S,k D D I,k D G M,k I Q Q,k A J J,k A J Q,k B M D,k B Q R,k F I R,k A B A,k A D Q,k B O I,k E E F,k A M G,k B O O,k F J T,k I Q R,k D R E,k I Q S,k I A R,k E S R,k I Q T,k B J L,k G S S,k I G F,k D A A,k A T D,k E A G,k D K E,k F B K,k G S L,k B R S,k B S D,k F Q J,k F M D,k D O T,k G O K]), ([P B D G,N I K O,P L Q R,P J M O,P E F J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k I K E,k I M B,k I M T,k I Q D,k B D T,k A D Q,k A A J,k D F Q,k D G A,k D G F,k B I J,k B D S,k A T E,k D O F,k E S O,k E E F,k F I R,k G R G,k A M G,k B O I,k D J T,k B O O,k I K S,k G A T,k G O G,k F J T,k D O R]),
  ([N I L S,P J K Q,P L Q R,P E F J,P J M O,P I K Q,N F J O,P G K Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k I K E,k I M I,k I Q D,k B D T,k G T A,k A A J,k B G B,k A Q B,k D F R,k D G F,k B D S,k G R F,k G S S,k G S O,k B F S,k D G A,k I R B,k D I D,k B Q R,k A J F,k A J J,k D S D,k F J J,k F R J,k A J E,k E L Q,k E M A,k E J Q,k D S S,k D Q D,k I K S,k G E E,k A L Q,k I L G,k B S K,k B L G,k B S S,k F B S,k G D F]), ([N F J M,N F G L,P J M O],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A O,k I K E,k I M B,k I M T,k I Q D,k I Q O,k I R A,k A A J,k A Q B,k D A L,k D F Q,k D G F,k B I J,k A R J,k D J B,k E T Q,k A Q I,k E S O,k D I O,k A S F,k D D I,k D I G,k G R G,k I R D,k D J T,k B A G,k E Q L,k B A F,k A M I,k I L S,k A M G,k B O O]),
  ([N F G L,P J M O],[k A A A,k A A B,k A A I,k A A K,k A A O,k I D E,k I Q D,k I Q G,k I R E,k B D T,k G F I,k A A J,k B J Q,k G F O,k G F T,k B D S,k B Q I,k E T K,k E K I,k B G R,k G S S,k E L T,k G F R,k F K D]), ([N E F J,N I L Q,P J M O],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k I K E,k I M B,k I M S,k I Q D,k I Q G,k I R F,k G R D,k B O F,k A A J,k G R F,k A A Q,k A Q B,k D F Q,k I A R,k D D I,k A Q A,k B Q I,k I O S,k B Q J,k B S I,k D D O,k F F M,k G R M,k D Q M,k I Q L,k F R F]),
  ([P F J O,P D G I,P J M O,N B D I,N I L Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k I D E,k I K E,k I M B,k I M T,k I Q D,k I R F,k I R G,k G R D,k A A J,k G R F,k A A Q,k B T B,k D F Q,k D F R,k D F S,k D G F,k B J Q,k B G S,k I A R,k A S F,k E O L,k F F E,k B E D,k E L D,k B G R,k E G O,k E Q D,k G O G,k E J O,k B O I,k G B S,k I K S,k B E T,k G R M,k D G K,k A S R,k B M R,k B T R,k D J I,k D J O,k F D J,k F G E,k F G T,k D S R,k D Q M,k D Q O,k F O I,k F S A,k F T A,k D G I,k D G J,k G T L,k F R K,k I B O,k G S E]), ([P E F M,P Q S T,P L Q S,P D G I,P I O Q,P G K L,P F M O,N E G I,N G K O],[k A A D,k G A G,k G A L,k B M I,k F R K,k F D E,k D S T]),
  ([N B D G,N I L Q,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k I K E,k I M B,k I M T,k I Q D,k I R F,k I R G,k B D T,k G R D,k B Q R,k A A J,k A A Q,k A Q B,k B T B,k D F Q,k D F R,k D G F,k B I J,k B D S,k I A R,k A L A,k E O L,k A Q A,k F F E,k G R G,k E L E,k A T K,k A K T,k G O G,k A L J,k D J T,k G S O,k G S S,k B R A,k D I D,k D G A,k A J E,k D S D,k D Q D,k I R I,k A R L,k D J J,k D I T,k G O F,k D M R,k E J R,k G E J,k B O K,k A B L,k E I B,k B S K,k I R J,k B L Q,k E G K,k D I O,k F R J,k D Q M,k D S T,k F F M,k F B S,k B L D]), ([N I L Q,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k I K E,k I M B,k I M T,k I Q D,k I R F,k I R G,k I R K,k B D T,k A A J,k A A Q,k D F Q,k D G F,k B I J,k B D S,k E O L,k G R G,k D O G,k A T K,k G O G,k D J T,k F I R,k I K O,k B O I,k G A L]),
  ([P J M O],[k A A A,k A A D,k A A I,k A A K,k A A O,k I K E,k I M B,k I M T,k I Q D,k I Q G,k I R F,k I R L,k A A J,k B T B,k D G F,k I O R,k E T Q,k F F L,k B A D,k D J B,k A S F,k A I I,k B A A,k I Q Q]), ([N I L S,P D E F,P I L Q,N D G L,N D F M,P D F G,P A B D],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A R,k I D E,k I R M,k B F A,k B D T,k G S G,k A A J,k B I G,k D B A,k D M L,k B G M,k D F E,k D J F,k D M F,k B D S,k B I A,k G S S,k I A R,k B I I,k I A E,k A S O,k B G E,k D M I,k I B J,k E R T,k B E I,k A O L,k A S D,k A S K,k G D M,k G I B,k A R S,k E I A,k D O A,k E G Q,k G J K,k B Q I,k B Q O,k B M G,k E K B,k G I L,k D D B,k D T E]),
  ([N L Q S,P A D G,P D E K,P A B D,P B D G,P G I L,P I L S],[k A A B,k A A K,k A A O,k A A R,k I R M,k A A J,k B I G,k D A K,k D B Q,k D M F,k I A D,k I A R,k I A E,k B G R,k I Q T,k A F M,k A K G,k I B R,k I B G,k F I F,k F T J,k D Q Q]), ([N D G I,N G K O,P I L Q,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k I R M,k B D T,k B M D,k B Q R,k D B G,k B I G,k D M L,k A A Q,k B O B,k D J F,k D M F,k I A D,k B D S,k A D R,k B A D,k E S O,k B I I,k I A E,k G R A,k A T K,k A F Q,k B A A,k B G T,k B B Q,k A D K,k A S I,k D O M,k I K O,k D O Q,k A R S,k F L E,k F T S,k G A O,k A Q S,k B O F,k B Q B,k F J S,k F L A,k D D T,k D E B,k F M B,k I R O,k I R Q,k E A J,k E B E,k E S Q,k I O Q,k I B B,k I B J,k B Q L,k G Q I,k F S I,k D Q B]),
  ([P B D G,N G I T,P D F K,P L Q S,P M O Q,P D E F,P A B D,P I S T,P I L S,N G K M,P D G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A O,k A A R,k I R M,k B A M,k A E F,k D O F,k B D T,k D M L,k A A Q,k D J F,k D M F,k D Q F,k D Q K,k D K G,k B E Q,k F A A,k F K F,k A K B,k F L F,k A S I,k F J D,k D E B,k A R S,k G G J,k G G M,k F K I,k G M O,k G O R,k D D T,k I B J,k F S M]), ([N Q S T,N E F J,P L Q S,P I L Q,N G K O,P A B D,P I S T,P D E G,P D G K,N F G K,N O Q S],[k A A E,k A A I,k A A O,k A A R,k I R M,k I R R,k D D A,k D M J,k B I G,k D M L,k B G M,k D M F,k E L B,k B I I,k B E Q,k B G L,k I B J,k D E G,k D G F,k B B Q,k D D R,k G G I,k E I I,k F S Q,k B S M,k D Q K,k B R O,k F E I,k D S O,k B L B,k F B A])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P D E F,P D F K,P L Q S,N G K O,P A B D,P I L Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A R,k I R M,k B F A,k I R R,k B D T,k E T G,k B I G,k D M L,k A A Q,k D J F,k D L D,k D M F,k E L B,k B I I,k I A E,k B E Q,k G R A,k A F R,k I B B,k D G F,k G K D,k B B Q,k A S D,k B B A,k B B F,k A G F,k B F B,k E F L,k E F M,k E G O,k B A O,k E I T,k G M G,k E F S,k G A D,k I A T,k I B G,k D I K,k D M D,k B F D,k G M R,k I R S,k B Q T,k B R B,k I R T,k E M B,k E M S,k F K F,k F L F,k G G M,k D E B]), ([P E F J,P B F I,P F G I,P L Q S,P I L Q],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k I R M,k E E R,k B I G,k D M L,k D A K,k D J F,k D L D,k D M F,k I A E,k B E Q,k A F M,k A S D,k G A E,k G F J,k F F K,k E Q B,k E I T,k G F B,k I B G,k F E G,k D R T,k B L I,k F A S]),
  ([P L Q S,N G K O,P A B D,P I L Q],[k A A E,k A A I,k A A K,k A A O,k A A R,k I R R,k B I G,k D M L,k A A Q,k E L B,k B I I,k B E Q,k D E G,k D G F,k A K L,k E O S,k B T M,k G G A,k I S B,k A K Q,k B O F,k B O K,k I S A,k A F Q,k B Q L,k D M S]), ([N G K O,P A B D,P I L Q],[k A A A,k A A B,k A A K,k A A O,k A A R,k I D E,k I R M,k I R R,k I S D,k B D T,k A A J,k B I G,k A A Q,k B G M,k D F E,k D J F,k D L D,k D M F,k I A D,k B D S,k I A R,k I A E,k D M I,k B G R,k E K R,k E R A,k A O L,k A S D,k B B A,k I B R,k B O O,k G D Q,k E Q A,k G K T,k E J E,k B O F,k G T E,k E F J,k D F T]),
  ([N L Q S,P G Q S],[k A A B,k A A K,k A A O,k A A R,k I R M,k A A J,k B I G,k A A Q,k D J F,k D M F,k I A D,k I A R,k I A E,k B G R,k A S D,k I B R,k G I B,k E O Q]), ([P A B D,P I L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I R M,k I S E,k B D T,k A A J,k B I G,k D M L,k A A Q,k D F E,k D J F,k D M F,k I A D,k E T B,k E Q R,k G M M,k G O K,k B I I,k I A E,k B E Q,k G R A,k G Q L,k D M D,k B O L,k I S F,k A O L,k A S D,k A S I,k A F Q,k A M O,k A R S,k A M G,k B O O,k E I T,k F T Q,k B O F,k E F L,k E G G,k D G E,k G I E,k B A D,k E A J,k E L B,k E S O,k E S Q,k B A A,k I O Q,k B M D,k B Q R,k B G T,k I B J,k B Q L,k D S J,k D Q B,k F J S,k F S I,k D D T]),
  ([P I L Q],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k I D E,k I R M,k I S G,k B I G,k D M L,k A A Q,k B G M,k D F E,k D J F,k A A S,k B K F,k B K J,k I A E,k B E Q,k D M I,k A O L,k A S D,k F L G,k E J F,k E G O,k I A Q,k B L B,k E D D,k B K T,k F E I,k A J A,k D G E,k A J B,k E L B]), ([P D G I,N A B D,P D E F,P F J O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k I D E,k I R M,k I S I,k B D T,k A A S,k B K J,k A A J,k B I G,k A A Q,k B G M,k B O B,k D F E,k D L D,k D M F,k I A D,k I A F,k G R D,k B D S,k B I I,k I A E,k D M I,k E F R,k B G O,k A S F,k I A R,k A D K,k A O L,k A Q A,k E G O,k F B O,k E J G,k B L B,k E D J,k I A T,k F L K,k D M D,k D I K,k G R I,k G K M,k E D O,k D F T,k D S D,k E B I,k A B B,k B K S,k F A L,k B L M,k F R O,k B M E,k E D L,k E D M,k E E B,k B G T,k I B J,k D I O,k E E S]),
  ([N Q S T,P F I O,N F G K,P A D G,P D G K,N O Q S],[k A A O,k A A R,k I R M,k D L T,k D M F,k G G G,k I B J,k D S I]), ([N A B D,P D E I,P D E F,P F J O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I D E,k I R M,k I S I,k I S J,k B D T,k A A S,k B K J,k A A J,k B I G,k A A Q,k B G M,k B O B,k D F E,k D M F,k I A D,k G R D,k A J B,k B M D,k D B D,k D B G,k F I R,k B D S,k B I I,k I A E,k D M I,k F K S,k B G O,k I A R,k A J A,k B L B,k A T K,k B I D,k A D K,k A O L,k B K T,k E D R,k F B O,k E J G,k E J I,k F K A,k E D J,k I A T,k I B G,k D S J,k F L K,k D M D,k D S K,k D I K,k G L D,k G L F,k I A S,k G O B,k D S L,k D A J,k D B O,k D I S,k F L D,k B F F,k A E Q,k F L J,k F B Q,k D D E,k I S K,k D R L,k I B L,k F I K,k F I M,k G S D,k F S B,k D F I]),
  ([N G L Q,P K Q S,P Q S T,P D E F,N D G K],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A O,k A A R,k I R M,k I S I,k D B K,k B I G,k A A Q,k B O B,k D M F,k G R D,k B I I,k I A E,k E F S,k I B B,k A D K,k B J K,k E B F,k I A T,k D M D,k G L F,k F L A,k D E B,k G G J,k G G M,k G Q D,k E G D]), ([P K Q S,P B D G,P A B D,P D E F,P D E I,P Q S T,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I R M,k I S I,k D O F,k E S M,k A T F,k E T T,k B D T,k A A J,k B I G,k D M L,k A A Q,k B O B,k D A K,k D B Q,k D M F,k G R D,k F I R,k B A Q,k B F J,k B D S,k B I I,k I A E,k G R A,k E F O,k I A R,k I B B,k B A O,k D D M,k A D K,k A F M,k A K I,k A Q A,k B J K,k D O M,k A R S,k F F K,k A K F,k E B F,k I S M,k E J R,k I A T,k D O Q,k E A S,k G Q F,k G Q Q,k A O D,k D M D,k F J S,k F J T,k F D Q,k D Q A,k E G J,k G D O,k D E S,k F Q K,k A M A,k G J G,k A F A,k D E B,k B S F,k G G R,k F O L,k F K D,k F D S,k B L T]),
  ([P G L Q,N I K O,P A B D,P D F G,P Q S T,P B D G,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k I D E,k I R M,k I S I,k D O Q,k B D T,k A A J,k B I G,k D M L,k A A Q,k B G M,k B O B,k D B Q,k D J F,k D M F,k B A B,k G R D,k B D S,k B I I,k I A E,k G Q R,k E G A,k D M I,k D O I,k I A R,k I B B,k B E I,k A D K,k A K I,k A S I,k G F I,k D B F,k F I R,k E A S,k G Q Q,k B J K,k A K F,k A R S,k A L I,k D Q B,k E G J,k E B F,k F D Q,k F J S,k B O O,k F S K,k G J E,k I A T,k F J T,k I S O,k A F A,k A M E,k B M G,k D M D,k D E T,k B S F,k D E B,k F Q F,k G G T,k F D O,k F D T,k B R L,k D D B,k F K D,k B Q I,k D O D,k F D M,k G J R,k F O M]), ([N D G I,P Q S T,P D E F,P D F G,P A B D,P D E I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I D E,k I R M,k I S I,k B D T,k B M D,k B Q R,k F I T,k D B G,k A A J,k B I G,k A A Q,k B G M,k B O B,k D M F,k G R D,k B D S,k A B A,k A B Q,k A Q A,k B I I,k I A E,k D M I,k I A R,k I B B,k A T K,k A D K,k B J K,k D O M,k E B F,k I A T,k D M D,k G R I,k D B E,k D R D,k E S L,k I S O,k I S Q,k D B L,k G L F,k A T R,k F L A,k F L B,k D E B,k D F B,k G G M,k G L D,k D M T,k E A B,k E G D,k F J O,k D A D,k B Q I,k G O G,k G Q A,k A B T,k G S A,k F M B,k D S T,k B Q O,k F R D,k G I M,k D D B,k F Q Q]),
  ([N F I K,P E G L,N E F J,P F I L,P Q S T,P G I K,N K Q S,N I K O],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k I R M,k I S I,k A R Q,k A Q D,k D I Q,k D A O,k D D D,k B O F,k A A J,k A A Q,k B G M,k G R D,k A Q E,k A F S,k A F R,k B G L,k I A R,k A I D,k E I B,k D D R,k B S K,k I S L,k I S R,k F R J,k D Q M,k D S T,k F F O,k F B S,k B L B]), ([P F M O,N G L Q,N E F J,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I D E,k I R M,k I S I,k B D T,k B O F,k A A J,k B I G,k D M L,k A A Q,k A S O,k B G M,k B O B,k D L D,k D M F,k G R D,k B D S,k B I I,k I A E,k G R A,k A F R,k A K Q,k A K R,k D M I,k I A R,k I B B,k A D K,k B B F,k A F Q,k A M G,k A Q A,k B J K,k B A O,k B O O,k E B F,k E F S,k I S L,k I A T,k I S R,k D M D,k A G T,k E G T,k G G J,k G G M,k G G T,k G L F,k G R I,k A L B,k A L A,k E G D,k E K I,k D E O,k A K T,k G Q D,k G S S,k G K M,k D O G,k E F G,k B Q T,k D F T,k A J E,k I S S,k D Q D,k E G K,k B M E,k F D D,k D S T,k F R D,k F R I,k G S A,k A I Q,k B R R])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P D L Q,N G L Q,N E F J,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I D E,k I R M,k I S I,k I S T,k B D T,k B O F,k A A J,k B I G,k D M L,k A A Q,k B G M,k B O B,k D F E,k D L D,k D M F,k G R D,k D B A,k D E B,k B D S,k B I I,k G I I,k I A E,k B G E,k G R A,k A F R,k D M I,k I A R,k I B B,k A I T,k A M E,k A D K,k D D L,k A O Q,k B B F,k D S T,k E D M,k B J K,k A G D,k A R S,k A O K,k B A O,k E B F,k E J K,k F F Q,k E F S,k I A T,k B L B,k A Q R,k D J T,k F D A,k D I K,k G R I,k A F F,k G K M,k B T A,k E F G,k G D G,k D F T,k F B S,k E I B,k B S K]), ([N G L Q,P Q S T,N E F J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k I R M,k I S I,k I S T,k I T A,k B D T,k B O F,k B I G,k D M L,k A A Q,k B G M,k B O B,k D M F,k G R D,k D B A,k D E B,k B D S,k B I I,k I A E,k A F R,k A K Q,k B G L,k B G Q,k I B B,k A G E,k A D K,k A F Q,k A M G,k D D R,k A K K,k B J K,k B O O,k A K J,k E B F,k I S L,k F L K,k I A T,k I S R,k D I K,k D J T,k F R B,k F R O,k G K M,k G R I,k B T A,k D O G,k E F G,k F G L,k D F T,k B L B,k D S D,k F E E]),
  ([P Q S T,N E F J],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k I R M,k I S I,k I T B,k B O F,k A A J,k A A Q,k B G M,k G R D,k B A B,k A F R,k A K Q,k B G L,k I A R,k B A E,k A F Q,k A M G,k D D R,k E M B,k B O O,k A J J,k I S L,k I S R]), ([P D G I,P G I K,P D E F,P A B D,P G L Q,N E I J,P K Q S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k I S I,k A J F,k E L A,k A T F,k B D T,k A A J,k A A Q,k B A B,k G R D,k B D S,k E F O,k A J L,k B B L,k I A R,k D S D,k A Q A,k A J S,k E L R,k D Q M,k D E S,k D I O,k F F S,k E G K,k B L F,k B S G,k F A O]),
  ([P M O Q,P G L Q,P D F G,P A B D,P D E F,N Q S T,N E I J],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A R,k I R M,k I S I,k B D T,k B O O,k B I G,k D M L,k A A Q,k D F E,k D J F,k D M F,k B A B,k D L S,k B D S,k B I I,k I A E,k F A A,k E G A,k I B J,k E F J,k B D I,k G R I,k A O L,k A S I,k G F I,k B D G,k D F T,k A R S,k E G G,k I T E,k G I E,k B M D,k A B A,k D S J,k D R G,k F J S,k F J T,k F K A,k A M E,k B S J,k B Q A,k D E B,k G G T,k F G J,k D D B,k F K D,k B Q I,k D O B,k G I S,k G J J,k G D I,k D M J]), ([P G L Q,P D E F,P D F G,P A B D,N Q S T,N E I J],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k I R M,k I S I,k I T F,k B D T,k B I G,k A A Q,k D J F,k D M F,k B A B,k G R D,k B G J,k D M D,k B D S,k B I I,k I A E,k E G A,k B I R,k E F J,k B B L,k B G Q,k B I J,k E T B,k F A I,k I A T,k A S D,k G F I,k B I Q,k E L R,k B B Q,k D G A,k E T L,k G J A,k F L A,k I B T,k D O B,k E G J,k D E A,k D M G,k B Q I,k G Q G,k F M B,k E K D,k B Q M,k G I G]),
  ([N M O Q,P G I K,P A B D,N G L O,P D E F,P D F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A R,k I R M,k I S I,k A T F,k B D T,k D M K,k B I E,k A A Q,k B G J,k D J E,k D M D,k D M E,k D M F,k I A B,k B A Q,k E J T,k B D S,k G R A,k B I F,k G R E,k E R Q,k E S G,k E T B,k I A T,k B I M,k B G Q,k B A O,k A Q A,k A S I,k A S D,k A O R,k A T A,k E K S,k E S J,k B I Q,k A R S,k G J A,k B M D,k I B T,k E G R,k D O B,k E G J,k D S G,k D M G,k A M A,k B Q I,k B Q L,k G Q G,k D E A,k E K D,k D S B,k F M B,k G I G,k B M B]), ([P F M O,N F I K,P G I K,P D E F,P M O Q,P K Q S,N G L Q],[k A A R,k G G R,k G G M,k A A Q,k G M T,k E G B]),
  ([N F I K,P M O Q,P F J O,N Q S T,P G I K,P D E F,N E K M,N G L Q],[k A A B,k A A E,k A A M,k A A O,k A A R,k I R M,k G L B,k D F J,k D M L,k D M F,k B E I,k B G E,k I B J,k A R R,k A S K,k I T J,k D I S,k A R S,k D E B,k G L D,k A M A,k F K R,k E G R,k E L A,k I A S,k G G Q,k D M J]), ([P E F M,P M O Q,P B E F,P A B D,N G K M,P D E F,N E K M],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A R,k I R M,k I S I,k F L A,k A M A,k A M B,k B B I,k A A J,k A A Q,k D J F,k D L D,k G R D,k A S S,k B B E,k I A R,k A S G,k B A O,k A R S,k D O M,k E D R,k F F Q,k F G L,k A Q R,k D Q M,k D I K,k F R O]),
  ([P G I K,N Q S T,P A B D,P D E F,N G L Q,P F J O,P D E G],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k I R M,k I S I,k D L K,k A T F,k B D T,k B I G,k A A Q,k D M F,k G R D,k B A Q,k B D S,k B I I,k A F Q,k E F F,k E F O,k I B J,k B G Q,k B A O,k E I B,k A Q A,k B D F,k E F S,k B M I,k I T I,k G L F,k A Q T,k D I K,k D T L,k A O A,k I T K,k E G K,k B M E,k B S G,k I T L,k D E B,k G G F,k G G J,k G G M,k B D D,k D M T,k D T A,k F F M,k B Q I,k B B M,k G O E,k G O I,k D Q M,k I B G,k D D F,k D L T,k D Q O,k F R E,k F S T,k D D E,k G T M]), ([P M O Q,P D E F,N G I K,N G L Q],[k A A A,k A A B,k A A E,k A A O,k A A R,k I R M,k I S I,k B D T,k B I G,k D M L,k A A Q,k D L D,k B I I,k F A A,k G L F,k G R I,k B B F,k D F T,k B A O,k E F G,k E F S,k G K M,k A Q T,k D I K]),
  ([N E F J],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k I R M,k I T D,k B O F,k B I G,k A A Q,k B G M,k D L D,k I A E,k A F R,k A K Q,k B G L,k B B A,k A F Q,k A M G,k D D R,k B O O,k I S L,k I T G,k I T M,k I T O,k D M D,k F A I,k I A T,k D G A,k G M G,k E F L]), ([N Q S T,N G I K],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k I R M,k I S I,k I T Q,k B I G,k A A Q,k B G M,k D A K,k D J F,k D L D,k D M F,k B I I,k I A E,k B G L,k I B J,k A F M,k A S D,k B B A,k F F K,k E E D,k E Q B,k E O I,k A D L,k I A T,k I B G,k A Q A,k D I D,k D M D,k B Q I,k G R I,k I A S,k D F T,k G A B,k D M J,k G K F,k E I R,k E K F,k G F A,k F E G,k B T K,k D R T,k B L I,k F A S]),
  ([N D L Q,P E G J,P B F M,N A D E,P F G M,N B D I,P I M O],[k A A B,k A A G,k A A M,k A A O,k A A R,k I R M,k I T Q,k B I G,k A A Q,k D J F,k D L D,k I A E,k A S D,k B B A,k E Q B,k E O I,k I A T,k D M D,k F R R,k F G O,k B L I,k B T E,k F E D,k G E T,k F R B]), ([P D L Q,P F G K,P B F K,P L Q R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A O,k A A R,k I R M,k B D T,k D S S,k E D L,k B I G,k D M L,k A A Q,k D J F,k D L D,k I A E,k G R A,k B B A,k A S I,k B B F,k E O I,k A R S,k B A O,k F D B,k F G B,k B L I])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N I K Q,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k I D E,k I R M,k I T Q,k D K I,k D K J,k I T R,k G R B,k D K G,k B E L,k G K G,k B I G,k D M L,k B G M,k D A K,k D F E,k D J F,k D L D,k I A D,k I B E,k B I I,k I A E,k G J T,k D M I,k A L Q,k B G T,k B J K,k B B Q,k B E I,k A F M,k A O L,k A S D,k B B E,k E T L,k A T L,k F T S,k G A B,k F F K,k A L M,k E G O,k B A O,k I A T,k D K Q,k E J Q,k E Q I,k B K F,k D M D,k I K O,k G E D,k G E O,k G E Q,k G K I,k B T T,k B O R,k B Q B,k B R D,k D E O,k D I K,k A F I,k D R M,k A G M,k A Q R,k D Q D,k I T T,k F R R,k I T S,k A E S,k F G M,k B L R,k A E R,k B L E,k A G L,k D Q S,k F R B,k A F E,k B T A]), ([N G I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I D E,k I R M,k I S I,k I T Q,k I T R,k J A A,k B D T,k D K G,k A A J,k B I G,k D M L,k A A Q,k B G M,k D A K,k D F E,k D J F,k D L D,k G R D,k B I I,k I A E,k G R A,k D M I,k A L Q,k I A R,k B I D,k A F M,k A O L,k A S D,k B B A,k A S I,k B B F,k B E J,k F F K,k A L M,k E G O,k E Q B,k F T L,k F T M,k E O I,k A R S,k B A O,k E J R,k E Q I,k B K F,k I A T,k E Q T,k G E F,k D M D,k D K Q,k G E D,k G L F,k G R I,k G E O,k B T T,k F T S,k D F T,k G A B,k B O R,k A F I,k G D R,k A O F,k F Q S,k E J E,k D Q M,k D S T,k G L Q,k F F R,k F F S,k F D B,k B S O,k B L I,k G E K,k F G Q,k D I K]),
  ([N B D L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k I D E,k I R M,k I S I,k I T Q,k J A B,k B D T,k A A J,k B I G,k D M L,k A A Q,k B G M,k D A K,k D F E,k D J F,k D M F,k I A D,k G R D,k A T E,k B D S,k E S L,k B I I,k I A E,k B E Q,k D M I,k I A R,k B A Q,k E O I,k E M T,k B E I,k A F M,k A O L,k A S D,k G A E,k B A O,k A Q A,k B T B,k F F K,k A L M,k E Q B,k F T M,k I J S,k F G B,k E Q I,k I A T,k A G K,k A E O,k A Q R,k D M D,k A E I,k B R L,k D I K,k B Q R,k A J D,k E L O,k F T S,k F F R,k B S K,k E I B,k B O M,k G E K,k D R S,k E J Q,k E J R,k F A M,k B G T,k I B J,k B L K,k E L A,k F G D,k D I O]), ([P G M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k I R M,k I S I,k I T Q,k J A B,k J A D,k B D T,k A A J,k B I G,k D J F,k D M F,k G R D,k A T E,k A E A,k B D S,k B I I,k I A E,k I A R,k B A Q,k A S D,k B A O,k E G O,k E Q B,k F T M,k B K F,k I A T,k I B G,k A G K,k D Q M,k D M D,k D Q O,k F R O,k F S S,k F T D,k G E K,k G L F,k B O M,k F T S,k E I B,k I K O,k F T R,k B Q R,k A J K]),
  ([],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k I D E,k I R M,k I S I,k I T Q,k J A B,k J A D,k J A E,k B D T,k A A J,k B I G,k A A Q,k D J F,k G R D,k A T E,k D B M,k D I K,k B D S,k B I I,k G L J,k I A E,k I A R,k B A Q,k E M T,k A J R,k A S D,k B A O,k A Q G,k B T B,k D F S,k E G O,k E Q B,k G L I,k F G K,k B K F,k I A T,k B F F,k D O M,k D Q M,k D L L,k D G J,k B Q R,k F R B,k I A S,k F R K,k G E S,k G S E,k D J O])
]

private def rupSteps : StepTree := .node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.node (.leaf rs7) (.leaf rs8)) (.node (.leaf rs9) (.leaf rs10))) (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.leaf rs14))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have he10 : EvalCl fn [N K O Q] := ⟨N K O Q, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 11 12 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [N K O R] := ⟨N K O R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 11 13 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [N M O R,N E F G] := by by_contra hne; exact p12 ⟨(by cases hv : fn 10 11 13 <;> first | rfl | exact absurd ⟨N M O R, by simp, hv⟩ hne), (by cases hv : fn 3 4 5 <;> first | rfl | exact absurd ⟨N E F G, by simp, hv⟩ hne)⟩
  have he13 : EvalCl fn [P M O R] := ⟨P M O R, List.Mem.head _, p13⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2.main
